"""A lookup as a program's first network call, answered over UDP, then over TCP."""
import os
import socket
import struct
import subprocess
import sys

QUERY = b"\x05first\x04test\0"


def answer(q):
    a = q[:2] + b"\x81\x80\0\1\0\1" + q[8:]
    return a + struct.pack("!HHHIH4s", 0xC00C, 1, 1, 60, 4, bytes((127, 0, 0, 1)))


for truncated in (False, True):
    with socket.socket() as tcp, socket.socket(type=socket.SOCK_DGRAM) as udp:
        tcp.bind(("127.0.0.1", 0))
        tcp.listen()
        udp.bind(tcp.getsockname())
        tcp.settimeout(8)
        udp.settimeout(8)
        port = str(tcp.getsockname()[1])
        env = dict(os.environ, CLEVER_DNS="127.0.0.1", CLEVER_DNS_PORT=port)
        with subprocess.Popen([*sys.argv[1:], port], env=env, stdout=subprocess.PIPE) as client:
            try:
                for _ in range(2):
                    q, addr = udp.recvfrom(512)
                    assert q[12:-4] == QUERY, q
                    if q[-4:] == struct.pack("!HH", 1, 1):
                        udp.sendto(q[:2] + b"\x83\x80" + q[4:] if truncated else answer(q), addr)
                    elif truncated:
                        udp.sendto(q[:2] + b"\x81\x80" + q[4:], addr)
                if truncated:
                    conn, _ = tcp.accept()
                    with conn:
                        conn.settimeout(4)
                        request = conn.makefile("rb")
                        q = request.read(struct.unpack("!H", request.read(2))[0])
                        a = answer(q)
                        for part in (struct.pack("!H", len(a)), a[:5], a[5:]):
                            conn.sendall(part)
                tcp.accept()[0].close()
                out = client.communicate(timeout=5)[0]
                assert (client.returncode, out) == (0, b"connected\n"), (client.returncode, out)
            finally:
                if client.poll() is None:
                    client.kill()
print("dns_first ok")
