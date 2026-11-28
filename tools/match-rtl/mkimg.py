#!/usr/bin/env python3
"""Usage : mkimg.py harnais.bin code.out sortie_dir [base=0x2000]
Superpose les mots machine du binaire prouvé (sortie Rocq de MatchSize.v : « = [n; n; ...] ») à BASE dans l'image du harnais
et écrit program0..3.hex (un octet par ligne et par banque, comme les tests d'architecture)."""
import re, sys
b = bytearray(open(sys.argv[1], "rb").read())
words = [int(x) for x in re.findall(r"\d+", open(sys.argv[2]).read().split(":")[0])]
base = int(sys.argv[4], 0) if len(sys.argv) > 4 else 0x2000
assert len(b) >= base and all(x == 0 for x in b[base:base + 4 * len(words)]), "zone du code occupée"
b[base:base + 4 * len(words)] = b"".join(w.to_bytes(4, "little") for w in words)
b += b"\0" * ((-len(b)) % 4)
for k in range(4):
    with open(f"{sys.argv[3]}/program{k}.hex", "w") as f:
        for i in range(0, len(b), 4):
            f.write(f"{b[i + k]:02x}\n")
print(f"{len(words)} instructions ({4 * len(words)} octets) à 0x{base:x}, image de {len(b)} octets")
