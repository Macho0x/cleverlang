#!/bin/bash
# Rosetta does not forward Landlock. Run the identical amd64 ELF on an
# x86_64 Linux kernel under TCG in an unprivileged Docker container.
set -euo pipefail
cd "$(dirname "$0")/../.."
base=${1:-out/race}
dir=$PWD/$base/guest
mkdir -p "$dir"
if [ ! -s "$dir/boot/vmlinuz-virt" ] || [ ! -x "$dir/bin/busybox.static" ]; then
  docker run --rm --platform linux/amd64 -v "$dir:/w" alpine:3.22 sh -ec '
    cd /w
    apk fetch --no-cache linux-virt busybox-static
    tar xzf linux-virt-*.apk boot/vmlinuz-virt
    tar xzf busybox-static-*.apk bin/busybox.static
    test -s boot/vmlinuz-virt && test -x bin/busybox.static'
fi
docker run --rm --platform linux/arm64 -v "$dir:/guest:ro" \
  -v "$PWD/$base/x86_64:/t:ro" -v "$PWD/tests/cleverlibc:/src:ro" alpine:3.22 sh -ec '
  apk add --no-cache qemu-system-x86_64 >/dev/null
  mkdir -p root/bin root/proc root/dev root/tmp
  cp /guest/bin/busybox.static root/bin/busybox
  ln -s busybox root/bin/sh
  cp /t/sandbox root/test
  cp /src/tree.sh root/tree.sh
  cat >root/init << "INIT"
#!/bin/sh
/bin/busybox --install -s /bin
mount -t proc proc /proc
cd /tmp
sh /tree.sh
uname -m
/test >result
rc=$?
cat result
CLEVER_ROOT=/ /test
if [ "$?" = 70 ] && [ "$rc" = 0 ] && [ "$(cat result)" = 6144 ]; then echo LANDLOCK_OK; fi
poweroff -f
INIT
  chmod +x root/init
  (cd root && find . | cpio -o -H newc | gzip >../initrd)
  timeout 90 qemu-system-x86_64 -machine accel=tcg -cpu max -m 256 -no-reboot -nographic \
    -kernel /guest/boot/vmlinuz-virt -initrd initrd -append "console=ttyS0 quiet panic=-1"
' | tee "$dir/serial.log"
grep -q LANDLOCK_OK "$dir/serial.log"
