"""Independent rational checks for the figures. Run with Python 3.10+."""
from fractions import Fraction as F
from finite_checks import grid_design, slopes_for_vector, minimum


def check(condition, label):
    if not condition:
        raise AssertionError(label)


def integral(coeffs, left, right):
    return sum(F(c)/(i+1) * (right**(i+1) - left**(i+1))
               for i, c in enumerate(coeffs))


def completion():
    short = grid_design(1)[1]
    whole = [(0, 1, F(2, 21)), (0, 2, F(1, 8)), (0, 3, F(1, 24)),
             (1, 0, 1), (1, 2, F(3, 4)), (1, 3, F(1, 4)),
             (2, 0, 2), (2, 1, F(2, 3)), (2, 3, F(7, 24)),
             (3, 0, 3), (3, 1, 2), (3, 2, F(21, 8))]
    check(len(short) == 6 and len(whole) == 12 and set(short) < set(whole),
          "same six trades and thresholds")
    for report, gains, first, orders in [
            (short, [1, 6, 7, 21], [1, 6, 1, 14], (2, 0, 0)),
            (whole, [1, 6, F(25, 4), F(101, 16)],
             [1, 6, F(1, 4), F(1, 16)], (1, 1, 0))]:
        slopes = slopes_for_vector(4, report, gains)
        check(slopes[0] == first, "good 0, including its unit gain")
        vals = tuple(minimum(4, report, mode) for mode in ("common", "free", "loss"))
        check(vals == orders, "minimum switch counts")
        print("Figure 1:", len(report), "queries,", tuple(map(str, first)), vals)


def sam():
    a, b, c = 2, 3, 4
    A, B, C = 2, 4, 6
    cutoff = c + b - a
    check(cutoff == 5 and b-a <= a, "strict upper bound under additivity")
    for d, last in [(cutoff, 2), (6, 1)]:
        v = [0, A, A+B, A+C, B+C]
        t = [0, a, b, c, d]
        slopes = [F(v[i]-v[i-1], t[i]-t[i-1]) for i in range(1, 5)]
        check(slopes == [1, 4, 2, last], "average losses")
        print("Abstract" if d == 5 else "Figure 2", "d =", d, tuple(map(str, slopes)))
    for g, radius in [(F(1, 2), 0), (F(3, 4), F(2, 11)),
                      (F(6, 7), F(1, 4)), (F(1), F(1, 4))]:
        change = (2*g - 1)/(2 + g)
        check(min(change, F(1, 4)) == radius, "radius")
        check((change == F(1, 4)) == (g == F(6, 7)), "breakpoint")
        check(1 + 2*radius == min(g*(2-radius), 2-2*radius), "closed boundary")
        print("Figure 3:", g, "radius in minutes", 60*radius)


def areas():
    # Exact rejection at s=b/T: 4[(1-s)^3 - (1-3s/2)_+^3].
    def cube_area(k):
        return integral([1, -3*k, 3*k*k, -k**3], F(0), 1/k)
    exact = 4*(cube_area(F(1))-cube_area(F(3, 2)))
    u, w, h, k = [F(i, 16) for i in (3, 6, 9, 12)]
    # Price profile is zero off [u,w], and 24*(s-u)*(h-s)*(1-k) on it.
    binary = 24*(1-k)*integral([-u*h, u+h, -1], u, w)
    check(exact == F(1, 3) and binary == F(27, 1024), "area normalization")
    check(binary/exact == F(81, 1024), "coverage")
    check(24*(1-k)*(w-u)*(h-w) == F(27, 128), "left limit at w")
    print("Figure 4: exact", exact, "binary", binary, "ratio", binary/exact,
          "percentage", 100*binary/exact)


if __name__ == "__main__":
    completion()
    sam()
    areas()
    print("All figure checks passed.")
