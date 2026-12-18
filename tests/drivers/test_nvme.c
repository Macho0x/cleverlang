/* End-to-end NVMe 2.0 SQE/CQE & Doorbell Emulator Test Harness. */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef struct {
  uint64_t base;
  uint64_t size;
  uint64_t ops;
} MmioRegion;

typedef struct {
  _Alignas(64) uint8_t bytes[64];
} NvmeSqeRaw;
_Static_assert(sizeof(NvmeSqeRaw) == 64, "NVMe SQE must be 64 bytes");

typedef struct {
  _Alignas(16) uint8_t bytes[16];
} NvmeCqeRaw;
_Static_assert(sizeof(NvmeCqeRaw) == 16, "NVMe CQE must be 16 bytes");

typedef struct {
  uint8_t opcode;
  uint8_t flags;
  uint16_t cid;
  uint32_t nsid;
  uint64_t prp1;
  uint64_t prp2;
  uint32_t cdw10;
  uint32_t cdw11;
  uint32_t cdw12;
  uint32_t cdw13;
  uint32_t cdw14;
  uint32_t cdw15;
} NvmeSqe;

typedef struct {
  uint32_t dw0;
  uint16_t sqHead;
  uint16_t sqId;
  uint16_t cid;
  uint8_t phase;
  uint8_t statusCode;
  uint8_t statusCodeType;
  uint8_t crd;
  uint8_t more;
  uint8_t dnr;
} NvmeCqe;

typedef struct {
  uint16_t head;
  uint8_t phase;
} NvmeCqCursor;

extern void nvme_build_identify(uint8_t *sret, uint16_t cid, uint32_t nsid, uint64_t prp1, uint32_t cns);
extern void nvme_build_rw(uint8_t *sret, bool isWrite, uint16_t cid, uint32_t nsid,
                          uint64_t prp1, uint64_t prp2, uint64_t slba, uint16_t nlb0, bool fua);
extern void nvme_build_flush(uint8_t *sret, uint16_t cid, uint32_t nsid);
extern void nvme_decode_sqe(uint8_t *sret, const uint8_t *raw);
extern uint64_t nvme_sqe_slba(const uint8_t *cmd);
extern uint16_t nvme_sqe_nlb0(const uint8_t *cmd);
extern bool nvme_sqe_fua(const uint8_t *cmd);
extern void nvme_encode_cqe(uint8_t *sret, const uint8_t *cqe);
extern void nvme_decode_cqe(uint8_t *sret, const uint8_t *raw);
extern bool nvme_cqe_is_ready(const uint8_t *raw, bool expectedPhase);
extern bool nvme_cqe_is_ok(const uint8_t *cqe);
extern void nvme_cq_advance(uint8_t *sret, uint8_t *cur, uint16_t qDepth);
extern bool nvme_ring_doorbell(uint8_t *mmio, uint64_t doorbellIdx, uint16_t val16);

static uint32_t rd32_le(const uint8_t *p) {
  return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static uint64_t rd64_le(const uint8_t *p) {
  return (uint64_t)rd32_le(p) | ((uint64_t)rd32_le(p + 4) << 32);
}

int main(void) {
  /* 1. Admin Identify (CNS = 1 Controller) exact wire bytes */
  NvmeSqeRaw raw;
  nvme_build_identify((uint8_t *)&raw, 0x1234u, 0u, 0x0000000080001000ULL, 1u);
  assert(raw.bytes[0] == 0x06u); /* opcode */
  assert(raw.bytes[1] == 0x00u); /* flags */
  assert(raw.bytes[2] == 0x34u && raw.bytes[3] == 0x12u); /* cid LE */
  assert(rd32_le(&raw.bytes[4]) == 0u); /* nsid */
  assert(rd64_le(&raw.bytes[24]) == 0x0000000080001000ULL); /* prp1 */
  assert(rd32_le(&raw.bytes[40]) == 1u); /* cdw10 = CNS */

  /* 2. NVM Write & Read exact wire bytes + decode roundtrip */
  nvme_build_rw((uint8_t *)&raw, true, 0xBEEFu, 1u,
                0xCAFE00001000ULL, 0xCAFE00002000ULL,
                0x0000000512345678ULL, 7u, true);
  assert(raw.bytes[0] == 0x01u); /* NVM Write */
  assert(rd32_le(&raw.bytes[40]) == 0x12345678u); /* SLBA low */
  assert(rd32_le(&raw.bytes[44]) == 0x00000005u); /* SLBA high */
  assert(rd32_le(&raw.bytes[48]) == (0x40000000u | 7u)); /* FUA | NLB */

  NvmeSqe dec;
  nvme_decode_sqe((uint8_t *)&dec, (const uint8_t *)&raw);
  assert(dec.opcode == 0x01u && dec.cid == 0xBEEFu && dec.nsid == 1u);
  assert(dec.prp1 == 0xCAFE00001000ULL && dec.prp2 == 0xCAFE00002000ULL);
  assert(nvme_sqe_slba((const uint8_t *)&dec) == 0x0000000512345678ULL);
  assert(nvme_sqe_nlb0((const uint8_t *)&dec) == 7u);
  assert(nvme_sqe_fua((const uint8_t *)&dec));

  /* 3. NVM Flush */
  nvme_build_flush((uint8_t *)&raw, 0x0042u, 1u);
  assert(raw.bytes[0] == 0x00u && raw.bytes[2] == 0x42u && rd32_le(&raw.bytes[4]) == 1u);

  /* 4. Emulated 16-entry NVMe Completion Queue across 4 full phase-bit wraparounds (64 cmds) */
  static _Alignas(64) uint32_t bar0[0x1100 / 4];
  memset(bar0, 0, sizeof bar0);
  MmioRegion mmio = { (uint64_t)(uintptr_t)bar0, sizeof bar0, 0ULL };

  NvmeCqeRaw cq[16];
  memset(cq, 0, sizeof cq); /* Initial phase = 0 */
  NvmeCqCursor cur = { 0u, 1u }; /* Controller starts writing phase = 1 */

  for (uint32_t i = 0; i < 64; i++) {
    uint16_t slot = (uint16_t)(i & 15u);
    assert(cur.head == slot);
    /* Before controller writes entry, phase does not match */
    assert(!nvme_cqe_is_ready((const uint8_t *)&cq[slot], cur.phase != 0u));

    /* Controller posts CQE (every 17th entry injects an error status to test decoding) */
    NvmeCqe posted = {
      .dw0 = 0x1000u + i,
      .sqHead = (uint16_t)((i + 1u) & 15u),
      .sqId = 1u,
      .cid = (uint16_t)(0x100u + i),
      .phase = cur.phase,
      .statusCode = (i % 17u == 0u && i > 0u) ? 0x02u : 0x00u,
      .statusCodeType = (i % 17u == 0u && i > 0u) ? 0x01u : 0x00u,
      .crd = (uint8_t)(i & 3u),
      .more = (uint8_t)((i & 1u) != 0 ? 1u : 0u),
      .dnr = (uint8_t)((i % 17u == 0u && i > 0u) ? 1u : 0u)
    };
    nvme_encode_cqe((uint8_t *)&cq[slot], (const uint8_t *)&posted);

    /* Driver polls CQE and validates every field */
    assert(nvme_cqe_is_ready((const uint8_t *)&cq[slot], cur.phase != 0u));
    NvmeCqe got;
    nvme_decode_cqe((uint8_t *)&got, (const uint8_t *)&cq[slot]);
    assert(got.dw0 == posted.dw0 && got.sqHead == posted.sqHead && got.sqId == posted.sqId);
    assert(got.cid == posted.cid && got.phase == posted.phase);
    assert(got.statusCode == posted.statusCode && got.statusCodeType == posted.statusCodeType);
    assert(got.crd == posted.crd && got.more == posted.more && got.dnr == posted.dnr);
    assert(nvme_cqe_is_ok((const uint8_t *)&got) == (posted.statusCode == 0u && posted.statusCodeType == 0u));

    /* Advance CQ cursor (flips phase on wrap) and ring CQ0 head doorbell (idx=1 -> 0x1004) */
    NvmeCqCursor nextCur;
    NvmeCqCursor curCopy = cur;
    nvme_cq_advance((uint8_t *)&nextCur, (uint8_t *)&curCopy, 16u);
    cur = nextCur;
    assert(nvme_ring_doorbell((uint8_t *)&mmio, 1ULL, cur.head));
    assert(bar0[(0x1000 + 4) / 4] == cur.head);
  }
  assert(cur.head == 0u && cur.phase == 1u); /* 4 wraparounds -> phase flipped 4 times -> 1 */

  /* Undersized BAR safely rejected */
  MmioRegion smallBar = { (uint64_t)(uintptr_t)bar0, 0x1000ULL, 0ULL };
  assert(!nvme_ring_doorbell((uint8_t *)&smallBar, 0ULL, 1u));

  printf("nvme_sqe: 64-byte SQE, 16-byte CQE, 4-wrap phase polling & doorbell checks passed\n");
  return 0;
}
