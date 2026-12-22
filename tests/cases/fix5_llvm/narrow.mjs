const { instantiate } = await import(process.argv[2]);
const env = { getn: () => 259, geti: () => -1, geth: () => -1 };
const { exports: x, api } = instantiate({ env });
const got = [x.h(259), x.h(1e8), x.h(3), x.h16(65541, 511, 0, 0, 0), x.nar(9), x.sg(0), x.sh(0), api.h(259)].join();
const want = [1, 7, 1, 100005, 9, 1, 1, 1].join();
console.log(got === want ? "narrow: ok" : `narrow: FAIL got ${got}, want ${want}`);
process.exit(got === want ? 0 : 1);
