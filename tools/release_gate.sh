#!/usr/bin/env bash
# The release gate: the full test tier on this machine and, at the same time, the full
# differential run on an x86-64 Linux host, both on the commit checked out here.
#
#   tools/release_gate.sh                   # both sides; exits nonzero if any stage fails
#   tools/release_gate.sh --since v0.4.2    # name the previous release (see below)
#   tools/release_gate.sh --skip-remote     # this machine only
#   tools/release_gate.sh --cores 12        # child processes here (default: every core)
#   tools/release_gate.sh --dry-run         # print the plan; runs, builds and connects to nothing
#
# local   tests/run.sh --tier full; tools/run_sections.py starts the longest sections first,
#         by the times recorded in out/test-times.json.
# remote  pushes the commit over ssh into a repository only this script uses, then runs
#         `lake build clever` and tools/difftest.py --tier full there, on every core of the
#         host. The .lake of that repository stays, so later builds are incremental.
#
# --since REV: REV must exist; goes to tests/run.sh as both --base and --since so unchanged
# `tier: full` sections (matching `inputs:` in tests/run.sh) can be skipped cleanly.
#
# The tree must be clean, or the two sides would test different sources. To queue behind other
# heavy work on this machine, run it as `tools/heavy.sh tools/release_gate.sh`.
#
# Environment: CLEVER_GATE_REMOTE (ssh host, default clevergcp), CLEVER_GATE_DIR (repository on
# that host, relative to its home directory, default .cache/clever-release-gate).
# The host needs git, flock, python3, clang, node and elan.
# Logs: out/release-gate/local.log and remote.log.
set -euo pipefail
cd "$(dirname "$0")/.."

die() { echo "release_gate: $*" >&2; exit 2; }
usage() { echo "usage: tools/release_gate.sh [--dry-run] [--since REV] [--skip-remote] [--cores N]"; }

dry_run=0
skip_remote=0
since=
cores=$(getconf _NPROCESSORS_ONLN)
while [[ $# -gt 0 ]]; do
  case "$1" in
    --dry-run) dry_run=1; shift ;;
    --skip-remote) skip_remote=1; shift ;;
    --since|--cores)
      [[ $# -ge 2 && -n $2 ]] || die "$1 needs a value"
      if [[ $1 == --since ]]; then since=$2; else cores=$2; fi
      shift 2 ;;
    --since=?*) since=${1#--since=}; shift ;;
    --cores=?*) cores=${1#--cores=}; shift ;;
    -h|--help) usage; exit 0 ;;
    *) usage >&2; die "unknown argument: $1" ;;
  esac
done
[[ $cores =~ ^[1-9][0-9]*$ ]] || die "--cores is a positive number, not $cores"

remote=${CLEVER_GATE_REMOTE:-clevergcp}
remote_dir=${CLEVER_GATE_DIR:-.cache/clever-release-gate}
# both go into remote command lines
[[ $remote =~ ^[A-Za-z0-9_][A-Za-z0-9_.@-]*$ ]] || die "bad CLEVER_GATE_REMOTE: $remote"
[[ $remote_dir =~ ^[A-Za-z0-9_./][A-Za-z0-9_./-]*$ ]] || die "bad CLEVER_GATE_DIR: $remote_dir"

sha=$(git rev-parse --verify HEAD)
local_cmd=(tests/run.sh --tier full --jobs "$cores")
if [[ -n $since ]]; then
  base=$(git rev-parse --verify --quiet --end-of-options "$since^{commit}") ||
    die "--since: no such revision: $since"
  local_cmd+=(--base "$base" --since "$base")
fi

# .lake may be a symlink, which the .gitignore entry `.lake/` does not match
changes() { git status --porcelain -- . ':(exclude).lake'; }
dirty=$(changes)

echo "release gate: commit $sha"
[[ -z $since ]] || echo "  since   $since ($base); unchanged tier: full sections skipped via inputs:"
echo "  local   $(printf '%q ' "${local_cmd[@]}")"
if ((skip_remote)); then
  echo "  remote  skipped (--skip-remote)"
else
  echo "  remote  $remote:$remote_dir: lake build clever, then tools/difftest.py --tier full --no-cache --jobs \$(nproc)"
fi

if ((dry_run)); then
  [[ -z $dirty ]] || printf 'a real run would refuse this tree, which has changes:\n%s\n' "$dirty"
  echo "dry run: nothing was started"
  exit 0
fi
[[ -z $dirty ]] || die "commit or remove these changes first:
$dirty"

logs=out/release-gate
mkdir -p "$logs"
rm -f "$logs"/*.log "$logs"/*.rows

# record FILE STAGE STATUS SECONDS: one row of the summary table
record() { printf '%s\t%s\t%s\n' "$2" "$3" "$4" >> "$logs/$1.rows"; }

# timed FILE STAGE CMD...: run CMD, record its row, return its status
timed() {
  local file=$1 stage=$2 t0=$SECONDS rc=0
  shift 2
  "$@" || rc=$?
  record "$file" "$stage" "$( ((rc == 0)) && echo ok || echo "FAIL ($rc)" )" $((SECONDS - t0))
  return "$rc"
}

ssh_opts=(-o BatchMode=yes -o ConnectTimeout=15 -o ServerAliveInterval=30)

remote_sync() {
  ssh "${ssh_opts[@]}" "$remote" "git init -q $remote_dir" </dev/null &&
    GIT_SSH_COMMAND="ssh ${ssh_opts[*]}" git push -q --no-verify \
      "$remote:$remote_dir" "+$sha:refs/gate/$sha"
}

# One ssh session, holding a lock on the repository, checks out, builds and tests, so two
# gates never change each other's sources. bash reads all of `gate` before it runs.
remote_test() {
  ssh "${ssh_opts[@]}" "$remote" bash -s -- "$remote_dir" "$sha" <<'REMOTE'
gate() {
  set -euo pipefail
  export PATH="$HOME/.elan/bin:$PATH"
  export CLEVER_TV=strict
  cd "$1"
  [[ $(uname -sm) == "Linux x86_64" ]] || { echo "not x86-64 Linux: $(uname -sm)"; exit 1; }
  for tool in flock python3 clang node lake; do
    command -v "$tool" >/dev/null || { echo "missing on this host: $tool"; exit 1; }
  done
  exec 9>.git/release-gate.lock
  flock -n 9 || { echo "another release gate is running here"; exit 1; }
  git checkout -q --force --detach "$2"
  git clean -fdq -e .lake
  [[ $(git rev-parse HEAD) == "$2" ]] || { echo "the checkout is not at $2"; exit 1; }
  local t0=$SECONDS rc=0
  lake build clever || rc=$?
  echo "@gate build $rc $((SECONDS - t0))"
  ((rc == 0)) || exit "$rc"
  t0=$SECONDS
  python3 tools/difftest.py --tier full --no-cache --slowest 15 --jobs "$(nproc)" || rc=$?
  echo "@gate difftest $rc $((SECONDS - t0))"
  exit "$rc"
}
gate "$@" </dev/null
REMOTE
}

run_local() { timed local "local: tests/run.sh --tier full" "${local_cmd[@]}"; }

run_remote() {
  local rc=0 name status secs
  timed remote "remote: sync commit" remote_sync || return
  remote_test > "$logs/remote-test.log" 2>&1 || rc=$?
  cat "$logs/remote-test.log"
  while read -r _ name status secs; do
    [[ $status == 0 ]] && status=ok || status="FAIL ($status)"
    record remote "remote: $name" "$status" "$secs"
  done < <(grep -E '^@gate (build|difftest) [0-9]+ [0-9]+$' "$logs/remote-test.log")
  # the difftest row is there only if the session got that far
  if ! grep -q '^remote: difftest' "$logs/remote.rows"; then
    ((rc != 0)) || rc=1
    record remote "remote: difftest" "not run" 0
  fi
  return "$rc"
}

# each side is a process group of its own (set -m), so an interrupt can end all of it
pids=()
cleanup() {
  trap - INT TERM
  local p
  for p in "${pids[@]}"; do kill -TERM -- "-$p" 2>/dev/null || true; done
  echo "release_gate: interrupted" >&2
  exit 130
}
trap cleanup INT TERM

start=$SECONDS
set -m
run_local </dev/null > "$logs/local.log" 2>&1 &
local_pid=$!
pids+=("$local_pid")
if ((!skip_remote)); then
  run_remote </dev/null > "$logs/remote.log" 2>&1 &
  remote_pid=$!
  pids+=("$remote_pid")
fi
set +m
echo "  logs    $logs/local.log$( ((skip_remote)) || echo " $logs/remote.log, $logs/remote-test.log")"

local_rc=0
remote_rc=0
wait "$local_pid" || local_rc=$?
((skip_remote)) || wait "$remote_pid" || remote_rc=$?
trap - INT TERM

failed=0
for side in local remote; do
  rc=${side}_rc
  if [[ ${!rc} != 0 ]]; then
    failed=1
    printf '\n== %s failed (exit %s); the end of %s:\n' "$side" "${!rc}" "$logs/$side.log"
    tail -n 60 "$logs/$side.log"
  fi
done
# the local side tests the working tree: it must still be the commit
if [[ $(git rev-parse HEAD) != "$sha" || -n $(changes) ]]; then
  failed=1
  printf '\n== the working tree changed during the run: the local result is not for %s\n' "$sha"
fi

printf '\n== release gate %s\n  %-34s %-11s %8s\n' "${sha:0:12}" stage result time
for side in local remote; do
  [[ -f $logs/$side.rows ]] || continue
  while IFS=$'\t' read -r stage status secs; do
    printf '  %-34s %-11s %7ss\n' "$stage" "$status" "$secs"
  done < "$logs/$side.rows"
done
((!skip_remote)) || printf '  %-34s %-11s %8s\n' "remote: difftest" skipped -
printf '  %-34s %-11s %7ss\n' "total (wall)" "$( ((failed)) && echo FAIL || echo PASS )" $((SECONDS - start))
exit "$failed"
