# Référence : la spécification (Matching.step) en Python, mêmes événements pseudo-aléatoires que harness.c.
CAP = 16
lcg = 12345
def rnd(n):
    global lcg
    lcg = (lcg * 1103515245 + 12345) & 0xFFFFFFFF
    return (lcg >> 16) % n

bids, asks = [], []  # [(id, price, qty)], meilleur en premier

def insert(side, o):
    better = (lambda a, b: a >= b) if side == 'B' else (lambda a, b: a <= b)  # a reste devant b
    L = bids if side == 'B' else asks
    i = 0
    while i < len(L) and better(L[i][1], o[1]):
        i += 1
    L.insert(i, o)

def match(opp, taker, q, cross):
    trades = []
    while opp and q > 0 and cross(opp[0][1]):
        m = opp[0]
        f = min(q, m[2])
        trades.append((taker, m[0], m[1], f))
        q -= f
        if f == m[2]:
            opp.pop(0)
        else:
            opp[0] = (m[0], m[1], m[2] - f)
    return trades, q

def step(kind, side, i, p, q):
    buy = side == 1
    if kind == 0:
        same, opp = (bids, asks) if buy else (asks, bids)
        if len(same) >= CAP:
            return [], 0, q, 2
        live = any(o[0] == i for o in bids + asks)
        if q == 0 or live:
            return [], 0, q, 0
        cross = (lambda a: a <= p) if buy else (lambda a: a >= p)
        trades, rest = match(opp, i, q, cross)
        if rest:
            insert('B' if buy else 'A', (i, p, rest))
        return trades, rest, 0, 0
    if kind == 1:
        opp = asks if buy else bids
        trades, rest = match(opp, i, q, lambda a: True)
        return trades, 0, rest, 0
    dropped = 0
    for L in (bids, asks):
        for j, o in enumerate(L):
            if o[0] == i:
                dropped += o[2]
                del L[j]
                break
    return [], 0, dropped, 0

next_id = 1
import sys
for ev in range(int(sys.argv[1]) if len(sys.argv) > 1 else 4000):
    k = rnd(100); side = rnd(2); price = 95 + rnd(11); qty = 1 + rnd(20); r10 = rnd(10); rid = rnd(next_id)
    kind = 0 if k < 55 else (1 if k < 75 else 2)
    if kind == 2:
        i = 1 + rid
    elif r10 == 0 and next_id > 1:
        i = 1 + (rid % (next_id - 1))
    else:
        i = next_id; next_id += 1
    if kind == 2:
        price = 0; qty = 0
    if kind == 1:
        price = 0
    trades, rested, dropped, status = step(kind, side, i, price, qty)
    s = f"{kind} {side} {i} {price} {qty} | {len(trades)} {rested} {dropped} {status} |"
    for t in trades:
        s += " " + ",".join(map(str, t))
    s += " | B" + "".join(f" {o[0]}:{o[1]}:{o[2]}" for o in bids) + " | A" + "".join(f" {o[0]}:{o[1]}:{o[2]}" for o in asks)
    print(s)
