"""Exact comparison at base e, k = 3. Run with Python 3, no packages required."""
from fractions import Fraction as Q


def derivative(p):
    return [i * p[i] for i in range(1, len(p))]


def dot(p, q):
    """Integral on [0,1] of two polynomials in ascending coefficient order."""
    return sum(x * y / (i + j + 1) for i, x in enumerate(p) for j, y in enumerate(q))


def energy(p):
    d = derivative(p)
    dd = derivative(d)
    assert p[0] == sum(p) == 1
    assert sum(d) - d[0] == 1
    assert sum(dd) - dd[0] == d[0]
    q = derivative(dd)
    w = [Q(2), Q(-1), Q(1)]
    assert dot(w, q) == -1
    return dot(q, q), 1 / dot(w, w)


if __name__ == "__main__":
    p = [Q(x, 11) for x in (11, -6, 7, -1)]
    g = [Q(x, 404) for x in (404, -220, 257, -40, 5, -2)]
    ep, lower = energy(p)
    eg, _ = energy(g)
    assert eg == lower < ep
    assert ep - eg == Q(6, 12221)
    print(f"E(P3) = {ep}, E(G3) = {eg}, difference = {ep - eg}")
