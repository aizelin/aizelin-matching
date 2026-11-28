#!/bin/bash
# Exécute le binaire compilé par le compilateur prouvé de bedrock2 (book_step, 5 308 octets) sur le RTL du processeur Aizelin
# (Verilator, système complet system.v + mkTop) et compare à la spécification Python (tools/match-test/ref.py).
# Prérequis (build-host/WSL) : riscv64-unknown-elf-gcc, verilator, python3 ; proofs/MatchSize.v compilé (match-code.out, match-finfo.out : CODE_DIR) ;
#   dépôt RISC-V (RV : system.v, fix-system-ram.py), Verilog engendré avec IADDR=12 (GEN : mkTop.v, mkBramInst.v), bibliothèque bsc (BSC_LIB).
# Usage : NEV=150 CODE_DIR=~/am-impl RV=~/main-neuf2 GEN=~/gen12/generated-iaddr12 bash tools/match-rtl/run.sh
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
NEV=${NEV:-150}; CODE_DIR=${CODE_DIR:-$HOME/am-impl}; RV=${RV:-$HOME/main-neuf2}; GEN=${GEN:-$HOME/gen12/generated-iaddr12}
BSC_LIB=${BSC_LIB:-$HOME/bsc-src/inst/lib/Verilog}
w=$(mktemp -d); cp "$root"/tools/match-rtl/{crt0.S,link.ld,harness.c,tb.v} "$w/"; cd "$w"
python3 - "$CODE_DIR" <<'PY'
import re, struct, sys
d = sys.argv[1]
ws = [int(x) for x in re.findall(r'\d+', open(d + '/match-code.out').read().split('=', 1)[1].split(':')[0])]
open('match.bin', 'wb').write(b''.join(struct.pack('<I', x) for x in ws))
fi = open(d + '/match-finfo.out').read().replace('\n', ' ')
off = int(re.search(r'"book_step"\s*,\s*(\d+)', fi).group(1))
open('off.txt', 'w').write(str(off))
print(len(ws), 'instructions ; book_step en', off)
PY
riscv64-unknown-elf-gcc -march=rv32im_zicsr -mabi=ilp32 -O1 -ffreestanding -nostdlib -static -DNEV=$NEV -DBOOK_STEP_OFF=$(cat off.txt) -Wl,-T,link.ld crt0.S harness.c -o t.elf
riscv64-unknown-elf-objcopy -O binary t.elf t.bin
python3 - <<'PY'
b = open('t.bin', 'rb').read(); b += b'\0' * ((-len(b)) % 4)
print('image', len(b), 'octets')
for k in range(4):
    open(f'program{k}.hex', 'w').write(''.join(f'{b[i+k]:02x}\n' for i in range(0, len(b), 4)))
PY
flag=$(( 16#$(nm t.elf | awk '$3=="done_flag"{print $1}') / 4 ))
cp "$RV/deps/bedrock2/processor/integration/system.v" sys0.v
python3 "$RV/scripts/fix-system-ram.py" sys0.v system.v > /dev/null
sed -i "s/parameter integer LGSZW = 13;/parameter integer LGSZW = 15;/" system.v
verilator --binary --timing -Wno-fatal -Wno-lint -Wno-style -Wno-WIDTH -Wno-UNOPTFLAT -Wno-MULTIDRIVEN -Wno-CASEINCOMPLETE \
  --x-assign 0 --x-initial 0 -DSYNTHESIS -j 4 --top-module tb -Mdir obj -o sim tb.v system.v "$GEN/mkTop.v" "$GEN/mkBramInst.v" \
  "$BSC_LIB/FIFO2.v" "$BSC_LIB/SizedFIFO.v" "$BSC_LIB/RegFile.v" > build.log 2>&1 || { tail -20 build.log; exit 1; }
./obj/sim +flag=$flag +lo=$((0x10000/4)) +hi=$((0x10000/4 + 15000)) +cycles=${CYCLES:-400000000} > sim.out
grep CYCLES sim.out
python3 - <<'PY'
ws = [l[2:].strip() for l in open('sim.out') if l.startswith('S ')]
by = b''.join(bytes.fromhex(w)[::-1] for w in ws)
n = int.from_bytes(by[:4], 'little'); open('got.txt', 'wb').write(by[4:4+n])
PY
python3 "$root"/tools/match-test/ref.py $NEV > want.txt
if cmp -s got.txt want.txt; then echo "RTL : $(wc -l < got.txt) evenements identiques a la specification (binaire du compilateur prouve sur le RTL Aizelin)"; rm -rf "$w"
else echo ECART; diff got.txt want.txt | head -6; echo "(dossier $w conserve)"; exit 1; fi
