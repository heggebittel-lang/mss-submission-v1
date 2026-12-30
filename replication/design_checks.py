"""Exact checks of examples and boundary cases for Sections 4, 6, 7 and Appendix G.

These finite tests use the standard library and the exact elimination routine
in finite_checks.py. They do not establish any of the universal results.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod

from finite_checks import fm

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def secants(t, y):
    """Slopes on consecutive intervals from zero."""
    assert len(t) == len(y)
    return tuple(Q(v - u, b - a)
                 for a, b, u, v in zip((0, *t), t, (0, *y), y))


def monotone(slopes, sign):
    return all(sign * (b-a) >= 0 for a, b in zip(slopes, slopes[1:]))


def switches(slopes, first):
    """Least count with an assigned first sign, or None for an incompatible start.

    The initial entry is the unit gain. Zero differences accept either sign.
    """
    if first not in (-1, 1):
        raise ValueError("A prescribed sign must be +1 or -1")
    if len(slopes) >= 2 and first * (slopes[1] - slopes[0]) < 0:
        return None
    seq = [first]
    for a, b in zip(slopes, slopes[1:]):
        if a != b:
            seq.append(1 if b > a else -1)
    return sum(a != b for a, b in zip(seq, seq[1:]))


def grid_examples():
    # A finite grid with a forced change beyond the last observation.
    for start, heights in [(1, (2, Q(5, 2))), (-1, (Q(1, 4), Q(7, 4)))]:
        a = Q(1)
        s = secants((1, 2), heights)
        assert all(start * (y - t*a) >= 0 for t, y in enumerate(heights, 1))
        assert switches([a, *s], start) == 1
        assert switches([a, *s, a], start) == 2
        assert switches([a], start) == 0
        assert switches([a, a, a], start) == 0
        assert switches([a, a-start*Q(1, 2)], start) is None
        # The first difference may be zero even under a prescribed sign.
        assert switches([a, a, a-start*Q(1, 2)], start) == 1
    # Check the shortcut against the assigned-sign definition on short lists.
    for size in range(5):
        for rest in product((Q(1, 2), Q(1), Q(3, 2)), repeat=size):
            sequence = (Q(1), *rest)
            differences = tuple(b-a for a, b in zip(sequence, sequence[1:]))
            for first in (-1, 1):
                valid = (labels for labels in product((-1, 1), repeat=size)
                         if (not labels or labels[0] == first)
                         and all(x*s >= 0 for x, s in zip(differences, labels)))
                minimum = min((sum(p != q for p, q in zip(z, z[1:])) for z in valid),
                              default=None)
                assert switches(sequence, first) == minimum
    # Two payment rows sharing two heights, once consistent and once inconsistent.
    for ratio in (2, 3):
        labels = ((1, 2), (3, 3*ratio))
        (a, b), (c, d) = labels
        heights = (a, b)
        scaled = [[Q(x, t) for x, t in zip(heights, row)] for row in labels]
        assert (a*d == b*c) == all(p == q for p, q in scaled)
    print("All-grid tail, assigned zero sign and two cycle examples passed.")


def W_values(r, rho, middle):
    # Bits 1, 2, 4 stand for A, B, C. Only A and C interact.
    z = 1 + middle + (1-rho)*r
    W = {s: sum(v for i, v in zip((1, 2, 4), (r, 1, z)) if i & s)
         - ((1-rho)*r if s & 5 == 5 else 0) for s in range(8)}
    assert W[0] == 0 and (W[7]-W[6])/W[1] == rho
    for i in (1, 2, 4):
        for t in range(8):
            if i & t:
                continue
            d = W[t | i] - W[t]
            assert d >= rho*W[i] > 0
            for b in range(8):
                if b & t == b:
                    assert W[b | i] - W[b] >= d
    return tuple(W[j] for j in (1, 3, 5, 6))


def plateau_fit(t, rho, sign):
    a, b, c, d = t
    q, p, v = b-a, c-b, d-c
    if sign == 1:
        assert rho == 1 and q > v
        r = min(Q(a, q), 1-Q(v, q))/2
    elif sign == -1:
        assert q > rho*a
        r = (1/rho + max(Q(a, q), (1-Q(v, q))/rho))/2
    else:
        r = Q(1, 2)
    y = W_values(r, rho, Q(p, q))
    s = secants(t, y)
    assert min(s) > 0 and (not sign or monotone(s, sign))
    return s


def local_retention():
    for i in range(1, 50):
        plateau_fit((2, 3, 4, 6), Q(i, 100), -1)
    # Variables g1, g2, g3, g4. Test existence under the local inequality
    # and ordered secants rather than feeding the cutoff into the solver.
    for rho in (Q(1, 3), Q(499, 1000), Q(1, 2), Q(501, 1000), Q(1)):
        rows = [(tuple(int(j == i) for j in range(4)), True) for i in range(4)]
        rows.append(((-rho, 1, 0, -1), False))
        rows.extend((row, False) for row in ((1, -2, 0, 0), (0, 1, -1, 0), (0, 0, 2, -1)))
        assert fm(rows) == (rho < Q(1, 2))
    assert secants((2, 3, 4, 6), W_values(Q(5, 2), Q(1, 3), Q(1))) == (
        Q(5, 4), 1, 1, Q(1, 12))
    print("Local retention at (2,3,4,6): 49 concave witnesses and five boundary checks passed.")


def additive_alternative(prices, answers):
    """Exhibit a strict monotone-slope fit for each non-target pattern."""
    u, w, h, k = prices
    if answers == 'NNNY':
        x, y, z = Q(1, 8), Q(3, 4), Q(3, 4)
        costs = tuple(1 + Q(t-u, 4*k) for t in prices)
    else:
        x = Q(u+w, 2) if answers[0] == 'Y' else Q(u, 2)
        y = k+1 if answers[1] == 'Y' else Q(w-x, 2)
        z = k+1 if answers[2] == 'Y' else Q(h-x, 2)
        last = k if answers[-1] == 'Y' else max(k, y+z+1)
        costs = (u, w, h, last)
    values = (x, x+y, x+z, y+z)
    s = secants(prices, costs)
    assert min(s) > 0 and (monotone(s, 1) or monotone(s, -1))
    assert min(x, y, z) > 0
    assert all(v != c for v, c in zip(values, costs))
    assert ''.join('Y' if v > c else 'N' for v, c in zip(values, costs)) == answers


def permits_target(prices, gamma, sign):
    # Necessary inequalities for YNNY in the four secant slopes at the
    # posted prices. A false answer here is an infeasibility certificate.
    u, w, h, k = prices
    rows = [(tuple(int(i == j) for i in range(4)), True) for j in range(4)]
    for j in range(3):
        rows.append((tuple(sign * ((i == j+1) - (i == j)) for i in range(4)), False))
    rows.append(((-gamma*u, w-u, 0, h-k), False))
    return fm(rows)


def posted_prices():
    count, reject, alternatives = 0, 0, 0
    for prices in combinations(range(1, 10), 4):
        u, w, h, k = prices
        for choices in product("YN", repeat=4):
            ans = ''.join(choices)
            if ans != 'YNNY':
                additive_alternative(prices, ans)
                alternatives += 1
        for gamma in (Q(1, 8), Q(1, 3), Q(1, 2), Q(3, 4), Q(1)):
            count += 1
            x, v = w-u, k-h
            cv = permits_target(prices, gamma, 1)
            cc = permits_target(prices, gamma, -1)
            assert (cv, cc) == (x > v, x > gamma*u)
            reject += not (cv or cc)
            delta = min(Q(x, 4), Q(x-v, 8) if cv else Q(x, 4),
                        (x-gamma*u)/(4+2*gamma) if cc else Q(x, 4))
            t = (u+delta, w-delta, h-delta, k+delta)
            assert all(b > a for a, b in zip(t, t[1:]))
            assert ''.join('Y' if a > b else 'N' for a, b in zip(t, prices)) == 'YNNY'
            plateau_fit(t, Q(1), 0)
            if cv:
                plateau_fit(t, Q(1), 1)
            if cc:
                plateau_fit(t, gamma, -1)
    assert not any(permits_target((2, 3, 4, 5), Q(1, 2), s) for s in (-1, 1))
    assert all(a > b for a, b in zip((3, 4, 5, 7), (2, 3, 4, 5)))
    print(f"Strict additive fits for the other 15 patterns: {alternatives}.")
    print(f"YNNY price/floor tests: {count}, excluding both shapes: {reject}.")


def other_designs():
    for g in (Q(1, 20), Q(1, 3), Q(1, 2), Q(1)):
        for prices, heights, pattern in [
            ((1, 1+1/g, 2+1/g), (2, 4, 6), "NYN"),
            ((1, Q(3, 2), Q(5, 2)), (1, 4, 5), "YNY"),
            ((Q(3, 2), Q(3, 2)), (1, 2), "NY"),
        ]:
            times = ((1, 2) if len(heights) == 2 else
                     tuple(t + (1 if a == 'Y' else -1)*Q(1, 8)
                           for t, a in zip(prices, pattern)))
            assert min(secants(times, heights)) > 0
            assert all((t-p)*(1 if a == 'Y' else -1) > 0
                       for t, p, a in zip(times, prices, pattern))
        # X,Y,Z and two triples of slopes. Each shape is chosen separately.
        # These are relaxed necessary inequalities at the posted prices.
        for left, right in product((1, -1), repeat=2):
            rows = [(tuple(int(i == j) for i in range(9)), True) for j in range(9)]
            for offset, sign in ((3, left), (6, right)):
                for j in (offset, offset+1):
                    rows.append((tuple(sign*((i == j+1)-(i == j)) for i in range(9)), False))
            rows.extend((r, False) for r in [
                (0,-1,0,1,0,0,0,0,0), (0,-g,g,0,-1,0,0,0,0),
                (0,-g,0,0,0,1,0,0,0), (1,0,0,0,0,0,-1,0,0),
                (2,0,-2,0,0,0,0,1,0), (1,0,0,0,0,0,0,0,-1),
                (-1,1,0,0,0,0,0,0,0)])
            assert not fm(rows)
        delta = g/8
        for first, last in [(1-delta, 3+delta), (1+delta, 1+g/2-delta)]:
            assert min(secants((first, last), (1, 2))) > 0
        assert 3 > 2 and 1+g > 1+g/2
    print("Appendix G: strict fits and four directions for the eight offers passed.")


def det4(a):
    def sign(p):
        return (-1)**sum(x > y for x, y in combinations(p, 2))
    return sum(sign(p)*prod(a[i][p[i]] for i in range(4)) for p in permutations(range(4)))


def volume_share(g, e, T):
    # Raw threshold coordinates (a,b,c,d). The bounding half-spaces:
    # b-a >= 2e, c-b >= 2e, (1+g)a-b >= (2+g)e, a-b-c+d >= 4e.
    # The first and third imply a>e and the first and fourth imply d-c>2e.
    # Compute all five vertices by solving the four active equations.
    planes = [((-1,1,0,0),2*e), ((0,-1,1,0),2*e),
              ((1+g,-1,0,0),(2+g)*e), ((1,-1,-1,1),4*e),
              ((0,0,0,-1),e-T)]
    vertices = []
    for rows in combinations(planes, 4):
        a, b = zip(*rows)
        base = det4(a)
        vertex = tuple(Q(det4([[b[i] if j == k else a[i][j] for j in range(4)]
                               for i in range(4)]), base) for k in range(4))
        if all(sum(x*y for x, y in zip(w, vertex)) >= rhs for w, rhs in planes):
            vertices.append(vertex)
    if len(vertices) < 5:
        return Q(0)
    return abs(det4([[x-y for x, y in zip(v, vertices[0])] for v in vertices[1:]]))/T**4


def coverage():
    for g in (Q(1, 12), Q(1, 3), Q(1, 2), Q(3, 4), Q(1)):
        for radius in (0, Q(1, 100), Q(1, 40), g/(12*g+4), Q(1, 8)):
            actual = volume_share(g, radius, 1)
            assert actual == max(0, 1-(12+4/g)*radius)**4 / (2+1/g)
    assert volume_share(Q(1, 2), Q(1, 40), 1) == Q(1, 64)
    print("Corollary 2: 25 exact volume checks via vertices in threshold coordinates passed.")
    for g, T, prices, binary, ratio in [
        (Q(1), 16, (3, 6, 9, 12), Q(27, 1024), Q(81, 1024)),
        (Q(1, 2), 44, (12, 18, 27, 33), Q(27, 1936), Q(27, 484)),
    ]:
        best = 0
        optimizers = []
        for u, w, h, k in combinations(range(1, T), 4):
            x = w-u
            if x*g.denominator > g.numerator*u or x > k-h:
                continue
            # Partition at c=w. Either a,b,c share a bin or only a,b do.
            scaled = (4*x**3 + 12*x**2*(h-w))*(T-k)
            if scaled > best:
                best, optimizers = scaled, [(u,w,h,k)]
            elif scaled == best:
                optimizers.append((u,w,h,k))
        assert optimizers == [prices] and Q(best,T**4) == binary
        H = 2 + 1/g
        assert binary == 3/(16*(H-Q(1,3))**2)
        assert binary / volume_share(g, 0, 1) == ratio
        print(f"Table 4: gamma={g}, prices={prices}/{T}, share={binary}, coverage={ratio}.")


if __name__ == '__main__':
    grid_examples()
    local_retention()
    posted_prices()
    other_designs()
    coverage()
