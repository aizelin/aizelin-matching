#!/bin/bash
# Usage : bash tools/match-test/run.sh  (WSL ; riscv64-unknown-elf-gcc, qemu-system-riscv32, python3 présents)
# Prérequis : src/match.gen.c (engendré par proofs/MatchC.v, redirection match_c_out).
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
d=$(mktemp -d)
mkdir -p "$d/tools/match-test" "$d/src"
cp "$root"/tools/match-test/{crt0.S,link.ld,harness.c} "$d/tools/match-test/"; cp "$root"/src/match.gen.c "$d/src/"
cd "$d/tools/match-test"
mkdir -p stub; echo "void *memcpy(void *, const void *, unsigned long);" > stub/string.h; echo "#define static_assert _Static_assert" > stub/assert.h
riscv64-unknown-elf-gcc -march=rv32im_zicsr -mabi=ilp32 -O1 -ffreestanding -nostdlib -static -Istub -Wl,-T,link.ld crt0.S harness.c -o test.elf 2>&1 | grep -v "warning: " || true
timeout 600 qemu-system-riscv32 -machine virt -nographic -bios none -kernel test.elf -serial stdio -monitor none > got.txt
python3 "$root"/tools/match-test/ref.py > want.txt
if cmp -s got.txt want.txt; then echo "APPARIEMENT CROISE : $(wc -l < got.txt) evenements identiques (bedrock2 RV32IM sous QEMU = specification)"; else echo "ECART"; diff got.txt want.txt | head; exit 1; fi
rm -rf "$d"
