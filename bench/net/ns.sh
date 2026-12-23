#!/bin/sh
# ns.sh CMD..: CMD in a network namespace of its own, one timed run at a time on the host. The
# host's firewall and connection tracking (Docker's, say) are not in the measurement, and the
# limits below are the namespace's: nothing of the host changes. No privileges are needed.
ulimit -n "$(ulimit -Hn)"
exec flock -w "${LOCK_WAIT:-30}" /tmp/bvc.lock unshare -rn sh -c '
  ip link set lo up && sysctl -qw net.ipv4.ip_local_port_range="1024 65000" net.ipv4.ip_local_reserved_ports=7300-7999 net.ipv4.tcp_max_syn_backlog=65536 net.core.somaxconn=65535 2>/dev/null
  exec "$@"' sh "$@"
