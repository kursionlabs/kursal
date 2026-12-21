#!/bin/sh
# Bootstrap the self-hosted compiler into bin/.
#
#   scripts/bootstrap.sh [--check] [--keep-stage0]
#
# Stage 0: the reference compiler builds compiler/ into bin/stage0/kursal; with --keep-stage0, a
# bin/stage0/kursal already there is used instead, as a cache does that keys it by every input of
# stage 0 (.github/workflows/release.yml).
# Stage 1: that compiler builds compiler/ again into bin/kursal.
# With --check, bin/kursal builds compiler/ once more into bin/stage2/kursal, and the C of stages 1
# and 2 (their split C, in bin/kursal.build and bin/stage2/kursal.build) must be identical.
#
# Every stage compiles its C with $KURSAL_CC, else clang (reference-compiler/kursal/cc.py), at -O3
# but stage 0, at -O1: stage 0 runs once, to build stage 1, which it does as fast at -O1, and its
# one file of C compiles in about two thirds of the time (-O0 compiles fastest, but its stage 0
# builds stage 1 five times slower). How stage 0 is optimized cannot change the C it writes, which
# the fixpoint checks. Stages 1 and 2 split it into a file per module and link with link-time optimization.
# Every run of a Kursal-built compiler is capped at 6 GB of address space and 10 minutes, where
# the system can (not macOS's `ulimit -v`, nor its missing `timeout`).
set -eu

root=$(cd "$(dirname "$0")/.." && pwd)
bin="$root/bin"
check=false
keep_stage0=false
for arg in "$@"; do
    case "$arg" in
        --check) check=true ;;
        --keep-stage0) keep_stage0=true ;;
        *) echo "usage: scripts/bootstrap.sh [--check] [--keep-stage0]" >&2; exit 2 ;;
    esac
done

export KURSAL_LIB="$root/lib"

# macOS has neither `timeout` (unless coreutils' gtimeout is installed) nor a working `ulimit -v`.
if command -v timeout >/dev/null 2>&1; then limit_time="timeout 600"
elif command -v gtimeout >/dev/null 2>&1; then limit_time="gtimeout 600"
else limit_time=""; fi

kursal() {
    (ulimit -v 6000000 2>/dev/null || true; exec $limit_time "$@")
}

mkdir -p "$bin/stage0"

if $keep_stage0 && [ -x "$bin/stage0/kursal" ]; then
    echo "stage 0: kept bin/stage0/kursal" >&2
else
    echo "stage 0: the reference compiler builds compiler/" >&2
    (cd "$root/reference-compiler" && uv run python tools/build.py "$root/compiler" "$bin/stage0/kursal" --times -O 1)
fi

echo "stage 1: bin/stage0/kursal builds compiler/" >&2
kursal "$bin/stage0/kursal" build "$root/compiler" -o "$bin/kursal" --times

if $check; then
    mkdir -p "$bin/stage2"
    echo "stage 2: bin/kursal builds compiler/" >&2
    kursal "$bin/kursal" build "$root/compiler" -o "$bin/stage2/kursal" --times
    if diff -rq --exclude='*.o' "$bin/kursal.build" "$bin/stage2/kursal.build" >/dev/null; then
        echo "fixpoint: stages 1 and 2 make the same C" >&2
    else
        echo "error: stages 1 and 2 make different C" >&2
        exit 1
    fi
fi

echo "built $bin/kursal" >&2
