"""Exact-rational examples for the four-offer design and the fifth match."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

A, B, C = 1, 2, 4
GIFTS = A, B, C
BUNDLES = A, A | B, A | C, B | C


def values(a, b, c, ac=0, bc=0):
    """Three positive singleton values and two possible pair discounts."""
    return tuple(sum(v for v, i in zip((a, b, c), GIFTS) if s & i)
                 - (ac if s & A and s & C else 0) - (bc if s & B and s & C else 0)
                 for s in range(8))


def check_gain(W, gamma):
    assert W[0] == 0
    for i in GIFTS:
        for t in range(8):
            if t & i:
                continue
            m = W[t | i] - W[t]
            assert m > 0 and m >= gamma * W[i]
            for s in range(8):
                if s | t == t:
                    assert W[s | i] - W[s] >= m


def levels(W):
    return tuple(W[bundle] for bundle in BUNDLES)


def delta(H):
    x, y, z, k = H
    assert 0 < x < y < z < k
    return Q(y - x - (k - z), x)


def binary_witness(H, pattern):
    """Weak fit for feasible patterns at the stated heights."""
    x, y, z, k = H
    if pattern == "YNNY":
        m = min(x, y - x - k + z)
        return values(x, k - z + m, z - m, ac=x - m)
    if pattern == "NYYN":
        return values(x, y - x, z - x, bc=max(0, y - x - k + z - x))
    if pattern == "NNNY":
        a = min(x / 2, (y + z - k) / 4)
        return values(a, y - a, z - a)
    e = min(x, y - x) / 4
    if pattern == "YYYN":
        return values(y, e, z - y)
    b, c = (2 * k, 2 * k) if pattern[-1] == "Y" else (y - x, z - x)
    return values(x, b if pattern[1] == "Y" else e, c if pattern[2] == "Y" else e)


# Fix two intervals in advance. The same negative contrast works for 15 patterns.
patterns = ["".join(p) for p in product("YN", repeat=4)]
negative = tuple(map(Q, (4, 5, 6, 8)))
positive = tuple(map(Q, (1, 3, 4, 5)))
assert delta(negative) == -Q(1, 4)
for pat in patterns:
    direction = tuple(1 if b == "Y" else -1 for b in pat)
    if pat != "YNNY":
        shifted = tuple(x + s * Q(1, 32) for x, s in zip(negative, direction))
        W = binary_witness(shifted, pat)
        check_gain(W, 1)
        assert all(s * (v - h) > 0 for v, h, s in zip(levels(W), negative, direction))
    W = values(1, 2, 3)
    check_gain(W, 1)
    H = tuple(x - s * Q(1, 32) for x, s in zip(positive, direction))
    assert delta(H) > 0 and all(s * (v - h) > 0 for v, h, s in zip(levels(W), H, direction))
print("Strict additive witnesses for 15 negative and 16 positive contrasts.")

# The first and reverse weak patterns coincide at a four-way tie.
for gamma, d, b in ((Q(0), Q(1, 4), Q(1, 2)), (Q(1, 2), Q(1, 2), Q(3, 4)),
                    (Q(1, 2), Q(1, 2), Q(1)), (Q(1), Q(1), Q(2)),
                    (Q(9999, 10000), Q(2), Q(10000))):
    H = (Q(1), 1 + b, 2 + b, 2 + b + b - d)
    W = binary_witness(H, "YNNY" if d <= 1 else "NYYN")
    check_gain(W, gamma)
    assert levels(W) == H and delta(H) == d
    assert gamma <= d <= 1 + (1 - gamma) * b and d < b
    assert W[B] == b and W[A] == 1
    if b <= 1:
        assert d < 1 and W[B | C] > W[A | C]
    if d == 2:
        assert d == 1 + (1 - gamma) * b
    print(f"gamma={gamma}, Delta={d}, W(B)/W(A)={b}.")

# Figure 1. Each list of increasing knots defines a piecewise-linear loss.
W = values(2, 4, 6)
check_gain(W, 1)
assert levels(W) == (2, 6, 8, 10)
for m in (Q(9, 4), Q(11, 4)):
    knots = [(0, 0), (2, 2), (m, 4), (3, 6), (4, 8), (6, 10)]
    assert all(t < u and v < w for (t, v), (u, w) in zip(knots, knots[1:]))
    L = dict(knots)
    assert tuple(L[t] for t in (2, 3, 4, 6)) == levels(W)
    assert L[m] == W[B] and L[m] - L[2] == L[6] - L[4] == 2
    print(f"Figure 1. Equal increment at m={m}, L(m)={L[m]}.")
