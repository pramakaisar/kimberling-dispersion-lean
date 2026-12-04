#!/usr/bin/env python3
"""Exact-integer illustration of the arrays (NOT part of the formal proof).

Builds the fixed-j and fixed-k arrays for Q = 13 straight from the floor formula, using integer
arithmetic only (no floating point), and compares them with the terms listed in OEIS A120862 and
A120863. It also checks, entry by entry, that j (resp. k) is constant along each row.

Run:  python3 examples/arrays.py        Expected last line:  OK
"""
from math import isqrt

Q, U, Y = 13, 11, 3          # u^2 - Q y^2 = 4

A120862 = [1, 2, 10, 3, 20, 109, 4, 30, 218, 1189, 5, 43, 327, 2378, 12970, 6, 53, 469, 3567,
           25940, 141481, 7, 63, 578, 5116, 38910, 282962, 1543321, 8, 76, 687, 6305, 55807,
           424443, 3086642, 16835050, 9, 86, 829, 7494, 68777, 608761, 4629963, 33670100,
           183642229]
A120863 = [1, 2, 13, 3, 23, 142, 4, 33, 251, 1549, 5, 46, 360, 2738, 16897, 6, 56, 502, 3927,
           29867, 184318, 7, 66, 611, 5476, 42837, 325799, 2010601, 8, 79, 720, 6665, 59734,
           467280, 3553922, 21932293, 9, 89, 862, 7854, 72704, 651598, 5097243, 38767343,
           239244622]


def floor_half(a, b, n):
    """floor((a + b*sqrt(Q)) * n / 2) for integers a, b >= 0, n >= 1, exactly."""
    return (a * n + isqrt(b * b * Q * n * n)) // 2


def step(n, c):
    """floor(r n) - floor(y * frac(w n)) + c, with r = (U + Y sqrt Q)/2, w = (1 + sqrt Q)/2."""
    # y*frac(w n) = y*w*n - y*floor(w n); floor of it = floor(y w n) - y*floor(w n)
    return floor_half(U, Y, n) - (floor_half(Y, Y, n) - Y * floor_half(1, 1, n)) + c


def jk(n):
    """The unique positive (j, k) with (j+k+1)^2 - 4k = Q n^2."""
    s = isqrt(Q * n * n - 1)             # largest s with s^2 < Q n^2 (Q n^2 is not a square)
    if (s - n) % 2:
        s -= 1                           # same parity as n
    j, k = (Q * n * n - s * s) // 4, ((s + 2) ** 2 - Q * n * n) // 4
    assert j > 0 and k > 0 and (j + k + 1) ** 2 - 4 * k == Q * n * n
    return j, k


def array(c, rows, cols):
    used, out, nxt = set(), [], 1
    for _ in range(rows):
        while nxt in used:
            nxt += 1
        row = [nxt]
        while len(row) < cols:
            row.append(step(row[-1], c))
        # safe to mark only `cols` entries: later entries exceed every seed we will need
        used.update(row)
        out.append(row)
    return out


def antidiagonals(a, count):
    out, d = [], 0
    while len(out) < count:
        out += [a[d - h][h] for h in range(d + 1)]
        d += 1
    return out[:count]


ok = True
for name, c, data, which in (("A120862 (fixed j)", 0, A120862, 0), ("A120863 (fixed k)", Y, A120863, 1)):
    a = array(c, 12, 12)
    print(name)
    for row in a[:6]:
        print("  ", ", ".join(map(str, row[:5])) + ", ...   (%s = %d)" % ("jk"[which], jk(row[0])[which]))
    ok &= antidiagonals(a, len(data)) == data
    ok &= all(len({jk(n)[which] for n in row}) == 1 for row in a)
    ok &= all(row[h + 2] == U * row[h + 1] - row[h] for row in a for h in range(len(row) - 2))
print("OK" if ok else "MISMATCH")
