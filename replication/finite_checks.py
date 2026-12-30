"""Finite checks for What can compensation questions reveal about loss curvature?

Run with Python 3.10+ using only the standard library. All inequalities are
rational, with weak/strict flags. This does not verify every reduction lemma.
Graph counts use the source and target restrictions in Appendix H.
The objects counted are labelled sets of directed edges.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import factorial, gcd, lcm


def check(test, label):
    if not test:
        raise AssertionError(label)


def count_graphs(k, extra):
    """Assign edges directly, pruning only targets that cannot cover the evens."""
    m = k + 2
    even = set(range(2, m + 1, 2))
    tally = Counter()
    answer = []
    odd = list(range(3, m + 1, 2))

    def assign(head, sources, still_needed, used_targets):
        if len(still_needed) > len(sources):
            return
        if not sources:
            if still_needed:
                return
            by_target = defaultdict(list)
            for i, j in answer:
                by_target[j].append(i)
            duplicate = [z for z in by_target.values() if len(z) > 1]
            if duplicate:
                check(len(duplicate) == 1 and len(duplicate[0]) == 2, "double")
                leaf = "U.double" if head == 1 else (
                    "F.double.J" if 0 in duplicate[0] else "F.double.other"
                )
            else:
                leaf = "U.single" if head == 1 else (
                    "Hard" if 1 in used_targets else "F.single"
                )
            tally[leaf] += 1
            return
        source = sources[0]
        targets = still_needed if len(still_needed) == len(sources) else range(1, m + extra + 1)
        for z in targets:
            if z == source:
                continue
            answer.append((source, z))
            assign(head, sources[1:], still_needed - {z}, used_targets | {z})
            answer.pop()

    for head in (0, 1):
        assign(head, [head] + odd, even, set())
    return tally


def graph_audit():
    print("Graph enumeration. Columns are extra=0,1,2")
    total = 0
    for k in range(1, 13):
        sizes = []
        for extra in range(3):
            seen = count_graphs(k, extra)
            t = (k + 1) // 2
            if k % 2:
                expect = (3*t*t + 3*t + 1 + 2*extra*(t+1)) * factorial(t)
                detail = {
                    "U.single": (t + 1)*(t + extra),
                    "F.single": t*t + extra*(t + 1),
                    "Hard": t + 1,
                    "U.double": (t + 1)*t//2,
                    "F.double.other": t*(t - 1)//2,
                    "F.double.J": t,
                }
                detail = Counter({a: b*factorial(t) for a, b in detail.items()})
            else:
                expect = 2*factorial(t+1)
                detail = Counter({"U.single": factorial(t+1), "F.single": factorial(t+1)})
            check(seen == detail and sum(seen.values()) == expect, (k, extra, seen, detail))
            if k == 3 and extra == 0:
                print("K=3, no extra good:", dict(seen))
                # Each graph admits two formal start labels. With a J-double
                # route to J-first, J-second or a tie. No feasibility claim.
                routes = sum(v * 2 * (3 if z == "F.double.J" else 1)
                             for z, v in seen.items())
                check(routes == 92, "routing count")
                print("K=3, no extra good, formal signed routes:", routes)
            sizes.append(sum(seen.values()))
            total += sizes[-1]
        print(k, *sizes)
    print("36 graph-count checks passed, total over parameter cells:", total)


# Homogeneous linear inequalities. A row (a, strict) means a*x > 0 or >= 0.
def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))


def mul(c, x):
    return tuple(c*a for a in x)


def primitive(x):
    d = lcm(*(F(a).denominator for a in x))
    z = tuple(int(a*d) for a in x)
    g = gcd(*z) or 1
    return tuple(a//g for a in z)


def fm(rows):
    """Exact Fourier-Motzkin elimination with strict inequalities."""
    system = {}
    for a, strict in rows:
        z = primitive(a)
        if not any(z):
            if strict:
                return False
            continue
        system[z] = strict or system.get(z, False)
    while system:
        n = len(next(iter(system)))
        positive = [sum(a[j] > 0 for a in system) for j in range(n)]
        negative = [sum(a[j] < 0 for a in system) for j in range(n)]
        j = min(range(n), key=lambda i: positive[i]*negative[i])
        pos, neg, nxt = [], [], {}
        for a, strict in system.items():
            b = a[:j] + a[j+1:]
            if a[j] > 0:
                pos.append((b, strict, a[j]))
            elif a[j] < 0:
                neg.append((b, strict, -a[j]))
            else:
                nxt[b] = strict or nxt.get(b, False)
        for a, sa, u in pos:
            for b, sb, v in neg:
                z = tuple(v*x+u*y for x, y in zip(a, b))
                if not any(z):
                    if sa or sb:
                        return False
                    continue
                d = gcd(*z)
                z = tuple(x//d for x in z)
                nxt[z] = sa or sb or nxt.get(z, False)
        system = nxt
    return True


def rows_by_good(n, records):
    zero = (0,)*n
    basis = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    base = [(a, True) for a in basis]
    data = defaultdict(lambda: defaultdict(list))
    asked = set()
    for source, j, t in records:
        gifts = (source,) if isinstance(source, int) else source
        check(isinstance(j, int) and 0 <= j < n, (source, j, t))
        check(gifts and len(set(gifts)) == len(gifts), (source, j, t))
        check(all(isinstance(i, int) and 0 <= i < n for i in gifts), (source, j, t))
        check(j not in gifts and t > 0, (source, j, t))
        key = (j, frozenset(gifts))
        check(key not in asked, ("repeated exact question", source, j))
        asked.add(key)
        data[j][F(t)].append(tuple(int(i in gifts) for i in range(n)))
    stars = []
    for j, group in sorted(data.items()):
        y0, t0 = zero, 0
        slopes = []
        for t in sorted(group):
            y = group[t][0]
            for dup in group[t][1:]:
                base.extend([(sub(y, dup), False), (sub(dup, y), False)])
            inc = sub(y, y0)
            base.append((inc, True))
            slopes.append(mul(1/(t-t0), inc))
            y0, t0 = y, t
        stars.append((basis[j], slopes))
    return base, stars


def branches(star, kind, start, cap):
    anchor, slopes = star
    seq = slopes if kind in {"loss", "convex", "concave"} else [anchor] + slopes
    diff = [sub(y, x) for x, y in zip(seq, seq[1:])]
    for sig in product((1, -1), repeat=len(diff)):
        if kind in {"convex", "concave"} and any(sign != start for sign in sig):
            continue
        if start and sig and sig[0] != start:
            continue
        if sum(a != b for a, b in zip(sig, sig[1:])) > cap:
            continue
        yield [(mul(s, d), False) for s, d in zip(sig, diff)]


def possible(n, records, kind, cap=0):
    base, stars = rows_by_good(n, records)
    if kind == "order":
        return fm(base)
    starts = {"plus": (1,), "minus": (-1,), "common": (1, -1),
              "free": (None,), "loss": (None,), "convex": (1,), "concave": (-1,)}
    for start in starts[kind]:
        slots = [tuple(branches(star, kind, start, cap)) for star in stars]
        for rows in product(*slots):
            if fm(base + [r for block in rows for r in block]):
                return True
    return False


def minimum(n, records, kind, maximum=3):
    for k in range(maximum+1):
        if possible(n, records, kind, k):
            return k
    return None


def grid_design(k):
    m = k+2
    h = m//2
    core = [(i, 0, i) for i in range(1, m+1)]
    core += [(1, 2*h, F(3, 4*3**(h-1)))]
    core += [(2*u+1, 2*u, 3) for u in range(1, h)]
    if m % 2:
        core.append((m, 2*h-1, 2))
    return core, core + ([(1, 3, F(1, 4))] if m == 3 else [(2, 1, 1)])


def slopes_for_vector(n, records, gains):
    base, stars = rows_by_good(n, records)
    def score(row):
        return sum(c*g for c, g in zip(row, gains))
    for row, strict in base:
        check(score(row) > 0 if strict else score(row) >= 0, "strict order/tie")
    return [[score(anchor)] + [score(slope) for slope in slopes]
            for anchor, slopes in stars]


def make_completion(k, short):
    """An explicit full table for the sharp local unknown-common example."""
    n = k+3
    gains = [F(1), F(6)]
    for i in range(2, n):
        gains.append(3*gains[-1] if i % 2 else gains[-1]+1)
    slopes = gains.copy()
    paid = set()
    for i, j, t in short:
        if j != 0:
            check(j not in paid, "different outside compensators")
            paid.add(j)
            slopes[j] = gains[i]/t
    table = [(i, j, F(i) if j == 0 else gains[i]/slopes[j])
             for i in range(n) for j in range(n) if i != j]
    check(set(short) <= set(table) and len(table) == n*(n-1), "completion")
    before = slopes_for_vector(n, table, gains)
    check(all(r[1] >= r[0] for r in before), "initial +")
    check(all(all(s == r[1] for s in r[1:]) for r in before[1:]), "linear outside")
    focal = before[0]
    check(all((b-a)*(-1)**i > 0 for i, (a, b) in enumerate(zip(focal, focal[1:]))),
          "strict alternation")
    ratio = F(1, 100) if k == 3 else F(1, 1+int(gains[-1]))
    fitted = [F(1), F(6)]
    for i in range(2, n):
        fitted.append(fitted[-1]+ratio**(i-1))
    after = slopes_for_vector(n, table, fitted)
    check(all(r[1] >= r[0] and all(b <= a for a, b in zip(r[1:], r[2:]))
              for r in after), "one common-positive turn")
    if k == 3:
        print("K=3 complete table: rows are gains, columns are payments")
        cells = {(i,j): str(t) for i,j,t in table}
        for i in range(n):
            print(" ".join(cells.get((i,j), "-") for j in range(n)))
        print("K=3 before:", [str(x) for x in gains], "focal:", [str(x) for x in focal])
        print("K=3 after: ", [str(x) for x in fitted], "focal:", [str(x) for x in after[0]])
    return table


def gap_audit():
    for n in range(2, 31):
        for q in range(n*(n-1)+1):
            # Numerical inversion of both budget sequences, conditional on
            # a finite local order. The general budget formulas come from the article.
            for common in (True, False):
                bound = (2*q+1)//3 - 2 if common else (2*q)//3 - 1
                top = max(0, min(n-2, bound))
                direct = max([0] + [r for r in range(1, n-1)
                                    if r+1+(r+2)//2+int(common) <= q])
                check(top == direct, ("inversion", n, q, common))
    # With no local sign feasibility, the error can be infinite.
    bad = [(1,0,1), (2,0,2), (2,1,F(1,2)), (1,2,2)]
    complete = bad + [(0,1,F(1,4)), (0,2,F(1,4))]
    check(not possible(3, bad, "common", 2), "no local common first sign")
    check(minimum(3, complete, "common") == 1, "completed common sign")
    check(slopes_for_vector(3, complete, [1,2,3]) ==
          [[1,2,1], [2,4,8], [3,4,F(4,7)]], "six-entry certificate")
    fixed = [(0,1,2), (1,0,2)]
    full = fixed + [(2,0,F(1,8)), (2,1,F(1,8)), (0,2,4), (1,2,4)]
    check(not possible(3, fixed, "plus", 2), "no local plus")
    check(minimum(3, full, "plus") == 1, "full plus")
    print("Budget inversion and unbounded local failure examples passed.")


def records_audit():
    for k in range(7):
        core, full = grid_design(k)
        n = k+3
        make_completion(k, full)
        check(len(core) == (k+2) + (k+3)//2, "B(K)")
        for q, kind in ((core, "plus"), (full, "common")):
            check(not possible(n, q, kind, k), ("lower cap survives", k, kind))
            check(possible(n, q, kind, k+1), ("higher cap fails", k, kind))
        check(possible(n, core, "common", k), ("return not needed", k))
        check(possible(n, full, "loss", 0), ("loss-only", k))
        print(f"K={k}: observed-grid B={len(core)}, E={len(full)}, loss-only cap zero feasible")

    six = grid_design(1)[1]
    twelve = [(0, 1, F(2, 21)), (0, 2, F(1, 8)), (0, 3, F(1, 24)),
              (1, 0, 1), (1, 2, F(3, 4)), (1, 3, F(1, 4)),
              (2, 0, 2), (2, 1, F(2, 3)), (2, 3, F(7, 24)),
              (3, 0, 3), (3, 1, 2), (3, 2, F(21, 8))]
    check(set(six) <= set(twelve), "identical six")
    free6 = [(1, 0, 1), (2, 0, 2), (0, 1, 1), (2, 1, 2), (1, 2, 1), (0, 2, 2)]
    print("Report: common initial sign / independent initial signs / loss curvature")
    for name, n, data, expected in [
            ("six-query report", 4, six, (2, 0, 0)),
            ("completed table", 4, twelve, (1, 1, 0)),
            ("six-query gain-loss test", 3, free6, (None, 1, 0))]:
        result = tuple(minimum(n, data, mode) for mode in ("common", "free", "loss"))
        print(name, result, flush=True)
        check(result == expected, (name, result, expected))
    for i in range(len(free6)):
        check(possible(3, free6[:i]+free6[i+1:], "free", 0), ("delete", i))
    bundle3 = [(1, 0, 1), (2, 0, 2), ((1, 2), 0, 4)]
    check(minimum(3, bundle3, "loss") == 0, "three bundles")
    check(not possible(3, bundle3, "convex") and possible(3, bundle3, "concave"), "convex rejection")
    short_third = [*bundle3[:2], ((1, 2), 0, F(5,2))]
    check(possible(3, short_third, "convex") and not possible(3, short_third, "concave"), "concave rejection")
    tied = [(1, 0, 1), (2, 0, 1), ((1,2), 0, 2)]
    check(len(tied) == 3 and len(rows_by_good(3, tied)[1][0][1]) == 2, "ties count as questions")
    check(possible(3, tied, "convex") and possible(3, tied, "concave"), "tied singleton gains")
    # A tie at one payment axis and strict order at another must conflict.
    same = [(1, 0, F(1)), (2, 0, F(1))]
    strict = [(1, 3, F(1)), (2, 3, F(2))]
    check(possible(4, same, "order") and possible(4, strict, "order"), "individual rows")
    check(not possible(4, same + strict, "order"), "one shared gain vector")
    # In Appendix E a four-trade projection has no common start at any cap.
    partial = [(1, 0, 1), (2, 0, 2), (2, 1, F(1, 2)), (1, 2, 2)]
    whole = partial + [(0, 1, F(1, 4)), (0, 2, F(1, 4))]
    check(possible(3, partial, "order") and not possible(3, partial, "common", 1),
          "opposite first signs")
    check(minimum(3, whole, "plus", 1) == 1, "start after completion")
    print("Three-question fixed directions and exact ties passed.")
    bundle4 = [(1, 0, 2), ((1, 2), 0, 3), ((1, 3), 0, 4), ((2, 3), 0, 6)]
    bundle8 = [(1, 0, 1), (2, 0, 2), ((1, 2), 0, 3), (0, 1, 1),
               (2, 1, F(3, 2)), ((0, 2), 1, F(5, 2)), (0, 2, 1), (1, 2, 2)]
    for n, d in ((4, bundle4), (3, bundle8)):
        print(f"Manuscript design: {len(d)} questions, {n} goods")
        check(minimum(n, d, "loss") == 1, ("bundle turn", n))
        for i in range(len(d)):
            check(possible(n, d[:i]+d[i+1:], "loss", 0), ("bundle delete", n, i))
    for n, design in ((4, bundle4), (3, bundle8)):
        for changes in product((-1, 1), repeat=len(design)):
            perturbed = [(gift, pay, t + F(change, 100))
                         for (gift, pay, t), change in zip(design, changes)]
            check(possible(n, perturbed, "loss", 1), ("consistent corner", n, changes))
            check(not possible(n, perturbed, "loss", 0), ("reject at corner", n, changes))
        print(f"{len(design)}-question design: {2**len(design)} rational corners checked")


if __name__ == "__main__":
    graph_audit()
    gap_audit()
    records_audit()

