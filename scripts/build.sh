#!/bin/bash
# Compile spec/ (Rocq 9.2, switch opam riscv-verified).  Sous WSL ou sur build-host.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="${ROCQ_BIN:-$HOME/.opam/riscv-verified/bin}:$PATH" TERM=dumb
cd "$root"
python3 scripts/rocq-guard.py "${GUARD_KB:-6000000}" bash -c "rocq compile -Q spec AizelinMatching spec/Matching.v && rocq compile -Q spec AizelinMatching spec/TestMatching.v && rocq compile -Q spec AizelinMatching spec/MatchingImpl.v"
