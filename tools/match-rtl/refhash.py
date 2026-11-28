#!/usr/bin/env python3
"""Condensés de contrôle de la spécification (lignes de tools/match-test/ref.py sur stdin), mêmes que ceux de harness.c."""
import sys
B = int(sys.argv[1]) if len(sys.argv) > 1 else 0  # lot : événements, puis échanges du lot, puis état
pend = []
h = 2166136261
def feed(w):
    global h
    h = ((h ^ w) * 16777619) & 0xFFFFFFFF
cps = []
for n, line in enumerate(sys.stdin, 1):
    ev, res, trades, b, a = [s.strip() for s in line.rstrip("\n").split("|")[:5]]
    for w in ev.split(): feed(int(w))
    if B:
        pend.extend(trades.split())
        if n % B: continue
        for t in pend:
            for w in t.split(","): feed(int(w))
        pend = []
    else:
        for w in res.split(): feed(int(w))
        for t in trades.split():
            for w in t.split(","): feed(int(w))
    for side in (b, a):
        os_ = [tuple(map(int, o.split(":"))) for o in side.split()[1:]]
        feed(len(os_))
        for o in os_:
            for w in o: feed(w)
    if n % 100 == 0: cps.append(h)
for c in cps: print(f"{c:08x}")
print("00c0ffee")
