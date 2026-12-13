#if defined(__aarch64__) && __has_include("../.lake/natir/backend.s") && __has_include("../.lake/natir/run.s")
.include ".lake/natir/backend.s"
#endif
