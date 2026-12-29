"""Exact finite crossing games. Run in this directory with Python 3.14."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import factorial, pi, sin, cos, sqrt
from pathlib import Path
from time import perf_counter
import json

ZERO, ONE = F(0), F(1)


def axis(k, i, y):
    return (ZERO,) * i + (y,) + (ZERO,) * (k - i - 1)


def replace(t, i, z):
    return t[:i] + (z,) + t[i + 1:]


def mean(p, a, b):
    return tuple(y + p * (x - y) for x, y in zip(a, b))


def simes(v):
    return any(i * a >= 1 for i, a in enumerate(sorted(v, reverse=True), 1))


def covers(v, x):
    return bool(x) and all(a >= b for a, b in zip(sorted(v, reverse=True), x))


def solve(k, x=()):
    """Find both witnesses. Costs are paired with binary martingale trees."""
    levels = sorted({ZERO, *x, *(F(1, j) for j in range(1, k + 1))})
    unit = [(axis(k, i, ONE), (i, ONE)) for i in range(k)]
    cuts = {}
    rows = {}

    @cache
    def edges(m):
        moves = []
        for i, t in enumerate(m):
            h = replace(m, i, t + 1)
            v = tuple(levels[j] for j in h)
            moves.append((i, v[i], h, simes(v) or covers(v, x)))
            if not t:   # only the next unused label
                break
        return moves

    def visit(m, b, g):
        # Return (violating cost, tree) or (None, index of a feasible rule).
        row = []
        for i, y, h, end in edges(m):
            d = g - y * b[i]
            if d <= 0:   # omitted move means spend all and finish
                continue
            if end:
                return axis(k, i, y), (i, y)

            # Intersect the interval for the unspent budget u with known cuts.
            # The singleton cost e_i supplies a strictly positive lower bound.
            pool = cuts.setdefault(h, [])
            low, high = d / (1 - y), b[i]
            left, right = unit[i], None
            j = 0
            a = replace(b, i, ZERO)
            while True:
                for witness in pool[j:]:
                    c, _ = witness
                    rhs = d - sum(s*t for s, t in zip(a, c) if s and t)
                    if c[i] == y:
                        if rhs > 0:
                            return witness
                    else:
                        u = rhs / (c[i] - y)
                        if c[i] > y and u > low:
                            low, left = u, witness
                        if c[i] < y and u < high:
                            high, right = u, witness
                    if low > high:
                        break
                if low > high:
                    if right is None:
                        return left
                    c, A = left
                    f, B = right
                    p = (y - f[i]) / (c[i] - f[i])
                    return mean(p, c, f), (p, A, B)
                j = len(pool)
                c, child = visit(h, replace(b, i, low), d + y * low)
                if c is None:
                    if record:
                        w = b[i] - low
                        row.append((i, w.numerator, w.denominator, child))
                    break
                pool.append((c, child))
        key = tuple(row)
        return None, rows.setdefault(key, len(rows)) if record else None

    g, primal = ONE, unit[0][1]
    record = False
    start = (0,) * k
    while True:
        c, result = visit(start, (ONE,) * k, g)
        if c is None:
            break
        assert sum(c) < g
        g, primal = sum(c), result
    record = True
    c, root = visit(start, (ONE,) * k, g)
    assert c is None
    return g, primal, list(rows), root, levels


def encode(k, g, tree, rows, root):
    # Postorder indices. A leaf is a single nonzero coordinate.
    nodes = {}

    def code(t):
        if len(t) == 2:
            i, y = t
            entry = (i, y.numerator, y.denominator)
        else:
            p, a, b = t
            entry = (p.numerator, p.denominator, code(a), code(b))
        return nodes.setdefault(entry, len(nodes))

    top = code(tree)
    return dict(K=k, kappa=[g.denominator, g.numerator], primal=list(nodes),
                primal_root=top, dual=rows, dual_root=root)


def verify_primal(cert, x=()):
    k = cert['K']
    g = 1 / F(*cert['kappa'])
    values, branches = [], []
    for node in cert['primal']:
        if len(node) == 3:
            i, n, d = node
            v = axis(k, i, F(n, d))
            branches.append(None)
        else:
            n, d, a, b = node
            p = F(n, d)
            assert 0 < p < 1
            v = mean(p, values[a], values[b])
            branches.append((p, a, b))
        assert len(v) == k and min(v) >= 0
        values.append(v)
    root = cert['primal_root']
    assert sum(values[root]) == g
    scale = k / g
    assert sum(values[root]) * scale / k == ONE

    def walk(j, peak):
        v = values[j]
        peak = tuple(map(max, peak, v))
        if branches[j] is None:
            scaled = sorted((u*scale for u in peak), reverse=True)
            assert max(i*u for i, u in enumerate(scaled, 1)) >= scale or covers(peak, x)
            return 1
        p, a, b = branches[j]
        for s, t, r in zip(v, values[a], values[b]):
            assert s == p*t + (1-p)*r
        return walk(a, peak) + walk(b, peak)

    count = walk(root, (ZERO,) * k)
    if x:
        return count, None

    # Check the branch criterion and build the actual perturbation at a
    # rational point close to all K faces. Reuse the same martingale replay.
    target = tuple(F(999, 1000*i) for i in range(1, k+1))

    @cache
    def tree(j):
        if branches[j] is None:
            i, n, d = cert['primal'][j]
            return i, F(n, d)
        p, a, b = branches[j]
        return p, tree(a), tree(b)

    def splice(j, i):
        if i == k:
            if values[j] == axis(k, k-1, F(1, k)) and branches[j] is None:
                return ONE, (k-1, target[-1])
            return None
        if branches[j] is None or values[j][-1] >= F(1, k):
            return None
        p, a, b = branches[j]
        h = F(1, i+1)
        if (values[j][i-1] == h and values[a] == axis(k, i-1, F(1, i))
                and branches[a] is None and values[b][i-1] == 0):
            assert p == F(i, i+1)
            mass, modified = splice(b, i+1)
            q = h/max(h, target[i-1])
            intermediate = (p/q, tree(a), modified)
            return (1-p)*mass, (q, intermediate, tree(b))
        left = splice(a, i)
        if left:
            mass, modified = left
            return p*mass, (p, modified, tree(b))
        right = splice(b, i)
        if right:
            mass, modified = right
            return (1-p)*mass, (p, tree(a), modified)
        return None

    prob, modified = splice(root, 1)
    saving = gain(k, prob, target)
    assert 0 < saving < g
    verify_primal(encode(k, g-saving, modified, [], 0), target)
    return count, prob


def verify_dual(cert, levels, x=()):
    k = cert['K']
    g = 1 / F(*cert['kappa'])
    rules = [{i: (F(n, d), child) for i, n, d, child in row}
             for row in cert['dual']]

    # Independent suffix count. Sorting a profile does not identify the labels
    # in this recursion. Each index still contributes its own summand.
    @cache
    def suffix(m):
        v = tuple(levels[a] for a in m)
        if simes(v) or covers(v, x):
            return 1, 1
        canonical = labeled = 0
        for i, j in enumerate(m):
            h = tuple(sorted(replace(m, i, j+1), reverse=True))
            c, n = suffix(h)
            if j or i == 0 or m[i-1]:
                canonical += c
            labeled += n
        return canonical, labeled

    canonical = labeled = 0

    def walk(m, b, total, used, node):
        nonlocal canonical, labeled
        row = rules[node]
        for i in range(min(used + 1, k)):
            h = replace(m, i, m[i]+1)
            y = levels[h[i]]
            w, child = row.get(i, (b[i], None))
            assert 0 <= w <= b[i]
            paid = total + w*y
            z = max(used, i+1)
            v = tuple(levels[a] for a in h)
            if child is None:
                assert paid >= g and k*paid >= k*g
                c, n = sum_by_orbits(h, z)
                canonical += c
                labeled += n
            else:
                assert not (simes(v) or covers(v, x))
                walk(h, replace(b, i, b[i]-w), paid, z, child)

    # Every extension after stopping gets zero weights. For Simes itself,
    # visit every first-hit word even when the policy has already finished.
    def sum_by_orbits(h, used):
        v = tuple(levels[a] for a in h)
        if simes(v) or covers(v, x):
            return 1, factorial(k) // factorial(k-used)
        children = [sum_by_orbits(replace(h, i, h[i]+1), max(used, i+1))
                    for i in range(min(k, used+1))]
        return tuple(map(sum, zip(*children)))

    if x:   # expanded grids can have billions of suffixes
        sum_by_orbits = cache(sum_by_orbits)

    start = (0,) * k
    walk(start, (ONE,) * k, ZERO, 0, cert['dual_root'])
    assert (canonical, labeled) == suffix(start)
    return canonical, labeled


def run(k, x=()):
    start = perf_counter()
    g, tree, rows, root, levels = solve(k, x)
    data = encode(k, g, tree, rows, root)
    if not x:
        path = Path(f'kappa{k}_cert.json')
        path.write_text(json.dumps(data, separators=(',', ':')) + '\n')
        data = json.loads(path.read_text())
    leaves, prob = verify_primal(data, x)
    counts = verify_dual(data, levels, x)
    if not x:
        print(f'K={k} kappa={1/g} g={g} primal leaves={leaves} spine mass={prob} '
              f'dual rows={len(rows)} canonical/labeled={counts[0]}/{counts[1]} '
              f'PASS ({perf_counter()-start:.3f}s)', flush=True)
    else:
        print(f"K={k} x=({','.join(map(str,x))}) c={1/g} ({float(1/g):.12f}) PASS",flush=True)
    return g, prob


def potential(k, a):
    """Triangular LP in the polynomial form used in the report."""
    h = {}
    det = ONE
    for i in range(k, int(a), -1):
        u = 1 - a/i
        diagonal = (1 - u**i)/a
        det *= diagonal
        tail = sum(v * ((1-a/j)**(j-i) - (1-a/j)**j)/a for j, v in h.items())
        h[i] = (1-tail) / diagonal
    return a + sum((1-a/i)**i*v for i, v in h.items()), det


def exact_pot(k):
    t, _ = potential(k, ONE)
    assert t < 2
    for base in (0, 1):
        d = 1 + sum(i-1 for i in range(base+1, k+1))
        # Substitute a = base + r/(1+r) and clear (1+r)^d.
        # Interpolate the resulting polynomial exactly at d+1 positive integers.
        coeffs = [ZERO] * (d+1)
        for j in range(1, d+2):
            value, det = potential(k, base + F(j, 1+j))
            poly = [(value-t)*det*(1+j)**d]
            for i in range(1, d+2):
                if i != j:
                    poly = [(b-i*c)/(j-i) for b, c in zip([0]+poly, poly+[0])]
            coeffs = [u+v for u, v in zip(coeffs, poly)]
        assert min(coeffs) >= 0
    return t


@cache
def lottery(k):
    if k == 1:
        return ONE
    return max(z / (1 - (1-z/b)**b) if z <= b else F(b)
               for b in range(2, k+1) for z in (lottery(k // b),))


def comparisons(values):
    for k, rate in [(2,1), (3,1), (4,1), (5,1), (8,1), (16,F(4,3)), (32,F(12,7))]:
        upper = exact_pot(k) if k <= 5 else potential(k, F(rate))[0]
        lower = lottery(k)
        if k <= 5:
            assert lower <= 1/values[k][0] <= upper
            print(f'K={k} best composition={lower} optimal potential={upper}')
        else:
            print(f'K={k} best composition={float(lower):.9f} '
                  f'potential(a={rate})={float(upper):.9f}')


def gain(k, mass, x):
    """Exact starting-cost reduction from the distinguished branch."""
    saving = mass * (F(1, k) - x[-1])
    for i, xi in enumerate(x[:-1], 1):
        h, p = F(1, i+1), F(i, i+1)
        q = h / max(xi, h)
        assert p < q <= 1
        saving *= (q-p)/(1-p)
    return saving


def tests(values):
    # Cartesian grid at K=3. The remaining rows include the requested probes.
    points = list(product([F(1,2), F(3,4), F(99,100)],
                          [F(1,3), F(4,9)], [ZERO, F(1,4)]))
    points += [tuple(map(F, line.split())) for line in [
        '9/10 4/9 0', '5/6 5/12 1/4', '99/100 49/100 33/100',
        '1/2 1/3 1/4 0', '3/4 1/3 1/4 0', '99/100 1/3 1/4 0',
        '9/10 4/9 1/4 0', '1/2 1/3 1/4 1/5',
        '5/6 5/12 7/24 0', '99/100 49/100 33/100 0']]
    for x in points:
        k = len(x)
        g, mass = values[k]
        h, _ = run(k, x)
        assert h <= g - gain(k, mass, x) < g
        if x == (F(5,6), F(5,12), F(7,24), ZERO):
            # The looser region supplies the upper bound. A saved primal for
            # the smaller region avoids a second, much larger search.
            y = x[:-1] + (F(1,5),)
            cert = json.loads(Path('corner.json').read_text())
            assert cert['K'] == k and F(*cert['kappa']) == 1/h
            leaves, _ = verify_primal(cert, y)
            assert h <= g - gain(k, mass, y) < g
            print(f'K=4 x=(5/6,5/12,7/24,1/5) c={1/h} leaves={leaves} PASS', flush=True)
    for k in (3, 4, 5):
        g, mass = values[k]
        x = tuple(F(999, 1000*i) for i in range(1,k+1))
        delta = gain(k, mass, x)
        assert 0 < delta < g
        print(f'K={k} x_i=999/(1000i) perturbed tree PASS saving={delta}')


def means():
    # Uniform upper bound for q=2. Integrate polynomial pieces exactly.
    h = F(1099, 1000)
    assert sum(h**i / factorial(i) for i in range(9)) > 3
    cuts = [F(i, 100000) for i in (100000, 66667, 42265, 30664, 24016, 19726,
                                   16732, 14525, 12831, 11491, 10404, 9505, 8749)]
    assert all(a < b for a, b in zip(cuts[1:], cuts))
    r = cuts[-1]
    integral = 2*h*(r - r*r/4)
    for i, (a, b) in enumerate(zip(cuts[1:], cuts)):
        integral += i*(b*b-a*a) + (1-b)**2 - (1-a)**2
        integral += 6*((1-a)**(i+2) - (1-b)**(i+2))/(i+2)
    assert 9*integral < 4*F(1773,1000)**2
    # The two-process formula is proved analytically. Only displays use floats.
    theta = 0.4
    for _ in range(6):
        theta -= (theta + sin(theta)*cos(theta)-pi/4) / (2*cos(theta)**2)
    c2 = 1/(2*sin(theta))
    print(f'G1 K=2 {1+1/sqrt(2):.10f}, G2 K=2 {c2:.10f}')
    print(f'G2 limit lower approx {sqrt(c2*c2+pi*pi/6-1.25):.10f}, '
          f'upper < 1.773 (rational integral check PASS)')


if __name__ == '__main__':
    values = {k: run(k) for k in range(2,6)}
    comparisons(values)
    tests(values)
    means()
    print('PASS  Exact Simes certificates, enlargement tests, potential and G2 bounds')
