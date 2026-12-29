"""Exact checks for the common-filtration Simes paper. Run with assertions enabled."""
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stdout
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement
from math import comb, factorial, isqrt, prod

HERE = Path(__file__).resolve().parent
CARDS = HERE.parent / 'cards'
sys.dont_write_bytecode = True
sys.path.insert(0, str(CARDS / 'c13_crush_practical_k'))
from probe_c13 import anytime_simes, stopping_rule, correction, small

ZERO, ONE = F(0), F(1)
KAPPA = [0, ONE, F(4, 3), F(3, 2), F(1920, 1193), F(79293900000, 46996167149),
         F(73277119707822000, 41811696974956223),
         F(150219648354324849279377956331165761524259947243539865493175432100,
           83208136158551896258199691434094236763426686805233122138761291109)]


def replace(t, i, a):
    return t[:i] + (a,) + t[i+1:]


def entry_counts(k):
    """Count all pre-entry words by multinomials, then append the pivotal move."""
    counts = Counter()
    for a in combinations_with_replacement(range(k), k):
        if any(t > j for j, t in enumerate(a)):
            continue
        sizes = Counter(a)
        labels = factorial(k) // prod(factorial(n) for n in sizes.values())
        orders = factorial(sum(a)) // prod(factorial(t) for t in a)
        for t, number in sizes.items():
            if sum(h > t for h in a) == k-t-1:
                counts[k-sizes[0]+(t == 0)] += labels*orders*number
    return counts


def check_rule(k, g, rows, root):
    """Check all active prefixes. Share suffix counts only after the guarantee."""
    @cache
    def suffix(a):
        if any(t > j for j, t in enumerate(a)):
            return Counter({k-a.count(0): 1})
        ans = Counter()
        for t, n in Counter(a).items():
            i = a.index(t)
            b = tuple(sorted(a[:i]+(t+1,)+a[i+1:]))
            for d, count in suffix(b).items():
                ans[d] += count*(n if t else 1)
        return ans

    table = [{i: (w, h) for i, w, h in row} for row in rows]
    # Through five the tables give weights. At six they give retained fractions.
    def charge(value, budget):
        return budget*(1-value) if k == 6 else value

    got = Counter()
    visited = set()

    def walk(a, b, due, node):
        visited.add(node)
        choices = range(min(k, k-a.count(0)+1))
        row = table[node]
        assert len(row) == len(rows[node]) and row.keys() <= set(choices)
        if a.count(0) == 1:
            assert due <= F(1, k)  # one fresh letter completes rank k
        for i in choices:
            r = k-a[i]
            new = a[:i]+(a[i]+1,)+a[i+1:]
            if i in row:
                val, h = row[i]
                rem = b[i]-charge(val, b[i])
                assert 0 <= rem <= b[i] and 0 <= h < len(rows)
                assert not any(t > j for j, t in enumerate(sorted(new)))
                walk(new, b[:i]+(rem,)+b[i+1:], due-(b[i]-rem)/r, h)
            else:
                assert b[i] >= r*due
                got.update(suffix(tuple(sorted(new))))
    walk((0,)*k, (F(1),)*k, g, root)
    assert len(visited) == len(rows)
    labeled = Counter({d: n*factorial(k)//factorial(k-d) for d, n in got.items()})
    assert labeled == entry_counts(k)
    print(f"  first-hit words {sum(got.values()):,} canonical, {sum(labeled.values()):,} labeled")

    def move(i, budget, node):
        # A missing entry redeems the arriving label and ends all spending.
        if node is None:
            return ZERO, None
        if i not in table[node]:
            return budget, None
        w, child = table[node][i]
        return charge(w, budget), child
    return move


def values(k):
    """Cache conditional means only. Past maxima belong to individual paths."""
    @cache
    def at(t):
        if len(t) == 2:
            i, y = t
            assert 0 <= i < k and y >= 0
            return replace((F(0),)*k, i, y)
        p, a, b = t
        assert 0 < p < 1
        return tuple(p*x+(1-p)*y for x, y in zip(at(a), at(b)))
    return at


def hits(v):
    return tuple(i for i, x in enumerate(sorted(v, reverse=True), 1) if i*x >= 1)


def replay(k, tree, cost, corner=()):
    at = values(k)
    assert sum(at(tree)) == cost

    def walk(t, peak):
        peak = tuple(map(max, peak, at(t)))
        if len(t) == 2:
            ordered = sorted(peak, reverse=True)
            assert hits(peak) or (corner and all(x >= y for x, y in zip(ordered, corner)))
            return
        for child in t[1:]:
            walk(child, peak)
    walk(tree, (0,)*k)


def check_pair(k, g, tree, rows, root):
    """Replay every tree path and verify both (S) and the ordered splice (O)."""
    move = check_rule(k, g, rows, root)
    deficit, node = g, root
    for i in range(k-1):
        b = F(1)
        for r in range(k, i+1, -1):
            w, node = move(i, b, node)
            b -= w
            deficit -= w/r
    assert deficit == F(1, k)
    at = values(k)
    assert sum(at(tree)) == g
    counts = [0]*k
    spines, siblings = [], []
    total = F(0)
    peaks0 = (ZERO,)*k
    if k == 3:
        # The two right turns and their siblings in the flat-leaf example.
        assert at(tree) == (F(1, 3), F(2, 9), F(1, 9))
        assert at(tree[2]) == (0, F(1, 3), F(2, 9))
        assert at(tree[2][2]) == (0, 0, F(1, 3))
        assert at(tree[1]) == (F(1, 2), F(1, 6), F(1, 18))
        assert at(tree[2][1]) == (0, F(1, 2), F(1, 6))

    def walk(t, peak, path, prob, due, budgets, names, node):
        nonlocal total
        v = at(t)
        assert sum(x*y for x, y in zip(v, budgets)) == due
        # Simulate actual crossings in time, label, increasing price order.
        for i, x in enumerate(v):
            for r in range(k, 0, -1):
                if peak[i]*r < 1 <= x*r and node is not None:
                    if i not in names:
                        names += (i,)
                    w, node = move(names.index(i), budgets[i], node)
                    assert not w or r*x == 1
                    due -= w/r
                    budgets = replace(budgets, i, budgets[i]-w)
                    assert sum(a*b for a, b in zip(v, budgets)) == due
        past = peak
        peak = tuple(map(max, peak, v))
        if len(t) == 3:
            assert not hits(peak)
            for index, weight in [(1, t[0]), (2, 1-t[0])]:
                walk(t[index], peak, path+[(t, index)], prob*weight, due, budgets, names, node)
            return
        assert due == 0 and sum(x*y for x, y in zip(v, budgets)) == 0
        ranks = hits(peak)
        assert len(ranks) == 1
        assert t[1] == F(1, ranks[0])
        counts[ranks[0]-1] += 1
        if ranks != (k,):
            return
        i, y = t
        assert y == F(1, k) and past[i] < y
        total += prob
        caps = sorted((max(at(u[3-h])[j] for u, h in path)
                       for j in range(k) if j != i), reverse=True)
        assert caps[0]*(k-1) >= 1
        if k == 3 and peak == (F(1, 3),)*3:
            assert caps == [F(1, 2), F(1, 2)]
        if all(j*x >= 1 for j, x in enumerate(caps, 1)):
            siblings.append((prob, path, i))
        designated = {}
        order = []
        for depth, (parent, index) in enumerate(path):
            side = parent[3-index]
            r = len(order)+1
            if len(side) == 2 and side[1] == F(1, r):
                j = side[0]
                if at(parent)[j] == F(1, r+1) and at(parent[index])[j] == 0:
                    designated[depth] = r
                    order.append(j)
        if sorted(order+[i]) == list(range(k)):
            spines.append((prob, path, designated, order+[i]))

    walk(tree, peaks0, [], F(1), g, (F(1),)*k, (), root)
    print(f'  leaves={sum(counts)} by rank={counts} staircase deficit of this rule={deficit}')
    print(f'  sole last mass={total} ordered={len(spines)} covers={len(siblings)}')
    x = tuple(F(999, 1000*r) for r in range(1, k+1))
    for mass, route, i in siblings:
        modified = i, x[-1]
        gain = mass*(F(1, k)-x[-1])
        for parent, index in reversed(route):
            p = parent[0] if index == 2 else 1-parent[0]
            q = min(1, p/x[0])
            gain *= (q-p)/(1-p)
            inner = p/q, parent[3-index], modified
            modified = inner if q == 1 else (q, inner, parent[index])
        assert 0 < gain < g
        replay(k, modified, g-gain, x)

    prob, path, designated, order = spines[0]
    if k == 6:
        assert at(tree)[:2] == (F(1, 6), F(1, 6))
        assert prob == F(129631, 13410335268) and order == [2, 0, 1, 3, 4, 5]
        assert total == F(1528466788461839, 12212853284637000)
    else:
        assert order == list(range(k))
        assert prob == (F(1, 2), F(1, 9), F(9, 800), F(2612271, 5286260000))[k-2]
    last = order[-1]
    pre = max(at(u)[last] for u, _ in path)
    assert pre < F(1, k)
    route = ''.join('L' if idx == 1 else 'R' for u, idx in path)
    print(f'  path={route} split depths={tuple(designated)} max before leaf={pre}')
    for scale in (ZERO, F(7, 10), F(999, 1000)):
        x = tuple(scale/r for r in range(1, k+1))
        modified = last, x[-1]
        saving = prob*(F(1, k)-x[-1])
        for depth in reversed(range(len(path))):
            parent, index = path[depth]
            if depth not in designated:
                modified = replace(parent, index, modified)
                continue
            r = designated[depth]
            p = F(r, r+1)
            q = F(1, r+1)/max(F(1, r+1), x[r-1])
            assert (parent[0] if index == 2 else 1-parent[0]) == p < q <= 1
            inner = p/q, parent[3-index], modified
            modified = inner if q == 1 else (q, inner, parent[index])
            saving *= (q-p)/(1-p)
        assert 0 < saving < g
        if k == 6 and scale == F(999, 1000):
            assert saving == prob*factorial(5)/(6000*999**5)
            assert saving == F(129631, 667170878048818279300236600)
        replay(k, modified, g-saving, x)
    print(f'  order={[i+1 for i in order]} mass={prob} splice saving at 999/1000={saving}')
    return total


def monotonic_step(k, g, tree, mass):
    """Lift the tree by reducing all sole-rank-k leaves simultaneously."""
    at = values(k)
    h = F(1, k+1)

    def reduce(t, peak):
        peak = tuple(map(max, peak, at(t)))
        if len(t) == 2:
            return (t[0], h) if hits(peak) == (k,) else t
        new = t[0], reduce(t[1], peak), reduce(t[2], peak)
        assert all(y == x or y < x < F(1, k) for x, y in zip(at(t), at(new)))
        return new

    def shift(t):
        if len(t) == 2:
            return t[0]+1, t[1]
        return t[0], shift(t[1]), shift(t[2])

    smaller = reduce(tree, (0,)*k)
    drop = mass*(F(1, k)-h)
    replay(k, smaller, g-drop, (h,)*k)
    p = h/at(tree)[0]
    assert 0 < p < 1
    cost = g-(1-p)*drop
    replay(k+1, (p, tree, shift(smaller)), cost)
    print(f'  dimension {k+1} witness g <= {cost} < {g}')
    return cost


def state_game(k):
    # Unknowns are cumulative payments, with one shared terminal value.
    target = 'T'
    constraints = set()
    profiles = set()

    def walk(counts, paid, parent):
        for i in range(min(len(counts)+1, k)):
            c = list(counts)
            if i == len(c):
                c.append(0)
            multiplier = k-c[i]
            c[i] += 1
            key = tuple(sorted(c, reverse=True))
            end = any(a >= k-j for j, a in enumerate(key))
            child = target if end else key
            profiles.add(child)
            if parent:
                constraints.add((0, frozenset(((parent, 1), (child, -1)))))
            p = list(paid)
            p[i] = p[i].copy()
            p[i][child] += multiplier
            if parent:
                p[i][parent] -= multiplier
            constraints.add((1, frozenset(p[i].items())))
            if not end:
                walk(c, p, child)
    walk((), [Counter() for _ in range(k)], None)
    rows = []
    keys = sorted(profiles, key=str)
    for rhs, terms in constraints:
        coef = dict(terms)
        rows.append([F(coef.get(x, 0)) for x in keys]+[F(rhs)])
    rows.sort()
    budget = 1/simplex(rows, [F(int(x == target)) for x in keys])
    assert budget == {2:F(4, 3), 3:F(81, 52), 4:F(384, 223)}[k]
    return budget


def simplex(rows, objective):
    nonbasic = list(range(len(objective)))
    basic = list(range(len(objective), len(objective)+len(rows)))
    rows.append([-c for c in objective]+[F(0)])
    # Rational dictionary pivots with Bland's rule, slack variables initially basic.
    while any(c < 0 for c in rows[-1][:-1]):
        _, j = min((var, j) for j, var in enumerate(nonbasic) if rows[-1][j] < 0)
        _, _, i = min((r[-1]/r[j], basic[i], i) for i, r in enumerate(rows[:-1]) if r[j] > 0)
        pivot = rows[i][j]
        rows[i][j] = ONE
        s = [x/pivot for x in rows[i]]
        for t, r in enumerate(rows):
            if t != i and r[j]:
                a, r[j] = r[j], 0
                rows[t] = [x-a*y for x, y in zip(r, s)]
        rows[i] = s
        basic[i], nonbasic[j] = nonbasic[j], basic[i]
    assert all(r[-1] >= 0 for r in rows)
    return rows[-1][-1]


def potential(k, a):
    """Solve (P) with columns scaled by (1-a/j)^j / a."""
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
    assert 9*integral < 4*F(1773, 1000)**2
    # Prove an upper bound on t via asin(t)+t sqrt(1-t^2)>pi/4.
    # Machin's identity and the alternating series give rational bounds on pi.
    def atan_inv(m, n):
        return sum(F((-1)**i, (2*i+1)*m**(2*i+1)) for i in range(n))
    pi_lo = 16*atan_inv(5, 12) - 4*atan_inv(239, 5)
    pi_hi = 16*atan_inv(5, 13) - 4*atan_inv(239, 4)
    t = F(4039727534, 10**10)
    asin_lo = sum(F(comb(2*j, j), 4**j * (2*j+1))*t**(2*j+1) for j in range(15))
    root_lo = F(isqrt(int(10**24*(1-t*t))), 10**12)
    assert asin_lo + t*root_lo > pi_hi/4
    assert 1/(4*t*t) + pi_lo**2/6 - F(5, 4) > F(13881114, 10**7)**2
    print(f'G2 t < {t} = 0.4039727534, 9 times integral < 4(1773/1000)^2')
    print('G2 limit > 1.3881114 and < 1.773 (rational bounds)')


def branches():
    kappas = KAPPA[1:]
    pots = [ONE, F(4, 3), F(30, 19), F(5872, 3325), F(1606600, 838299)]
    print('K=1 kappa=1 K*kappa=1 delta=0')
    bound = monotonic_step(1, ONE, (0, ONE), ONE)
    for k in range(2, 7):
        tree, rows, root = small(k)
        g = sum(values(k)(tree))
        assert 1/g == kappas[k-1] and g <= bound < 1/kappas[k-2]
        print(f'K={k} kappa={1/g} K*kappa={k/g} delta={1-1/(k*g)}')
        mass = check_pair(k, g, tree, rows, root)
        assert mass >= 1-g*kappas[k-2]
        bound = monotonic_step(k, g, tree, mass)
        if k <= 5:
            pot = exact_pot(k)
            assert pot == pots[k-1]
            gain = 100*(1-1/(g*pot))
            assert round(10*gain) == [0, 50, 89, 120][k-2]
            tenths = round(10*gain)
            print(f'  potential={pot} decrease={tenths//10}.{tenths%10}%')
        if k <= 4:
            print(f'  sorted-state={state_game(k)}')
    assert 1/bound == F(2021722334281125, 1152727863166888)
    assert 1/bound < KAPPA[7]
    for r, expected in [(4, F(1193, 960000)), (5, F(46996167149, 31717560000000))]:
        q = F(r, 100)*F(1, 20)/kappas[r-1]
        assert q == expected
        print(f'FDP x={r}/100 q={q}')
    # At K=2, the randomized section alone fails below alpha=8/9.
    assert 2*kappas[1] - kappas[1]**2 == F(8, 9)
    means()


def run_card(folder):
    program = CARDS / folder / ('probe_' + folder.split('_')[0] + '.py')
    return subprocess.run([sys.executable, '-B', str(program)], check=True,
                          text=True, stdout=subprocess.PIPE).stdout


def support(output, tex):
    """Match the recomputed optima and the actual live edges to the printed rows."""
    rows = re.findall(r'K=(\d) g=(\d+/\d+)\n  live word (\d+) prefix lengths \[([0-9, ]+)\]', output)
    assert [int(row[0]) for row in rows] == list(range(2, 8))
    for label, value, word, positions in rows:
        k, g = int(label), F(value)
        assert 1/g == KAPPA[k] > KAPPA[k-1]
        assert 0 < 1-g*KAPPA[k-1] <= k*g-(k-1)/KAPPA[k-1] < 1
        price = str(1/g) if k < 7 else '1/g_7'
        assert rf'{k} & ${price}$ & \texttt{{{word}}} & {positions}\\' in tex
    assert 'K=6 canonical deficit attainable at most 997/6000' in output
    assert F(1, 6) - (F(7, 10)-F(69, 100))*(F(1, 4)-F(1, 5)) == F(997, 6000)
    g = 1/KAPPA[7]
    assert rf'g_7=\frac{{{g.numerator}}}{{{g.denominator}}}' in ''.join(tex.split())
    digits = KAPPA[7]*10**12 // 1
    assert rf'\kappa_7=1.{digits % 10**12:012d}\ldots' in tex
    print(output.rstrip())
    print('Exact corrections and all six support witnesses agree with the paper.')


def practical(output, tex):
    """The card certifies unrounded numbers. Check the outward rounding in print."""
    assert '3.4943175390723, 3.3071614497744' in output
    assert 'Global rate isolation passed' in output
    assert correction(7) == F(18258899343661673258304, 10**22) > KAPPA[7]
    table = output.split('H_K up\n')[1].split('K=200')[0]
    dimensions = []
    for line in table.splitlines():
        size, _, low, high, _, pot, cut, harmonic = line.split()
        k = int(size)
        dimensions.append(k)
        row = ' & '.join((size, low, high, f'${pot}$', cut[:-1]+r'\%', harmonic))
        assert row + r'\\' in tex
        assert F(low) <= correction(k) <= F(high)
        if k <= 7:
            assert F(low) <= KAPPA[k] <= F(high)
    assert dimensions == [6, 7, 8, 10, 20, 50, 100, 200, 500, 1000]
    brackets = re.findall(r'K=(\d+)  root in \(([\d.]+), ([\d.]+)\)', output)
    assert len(brackets) == 6
    for k, left, right in brackets:
        assert ' & '.join((k, left, right)) + r'\\' in tex
    print(output.rstrip())
    print('All ten intervals, reductions, harmonic sums and six rate brackets agree with the paper.')


def lean_scope():
    """Read the supplied Lean sources and axiom report, without rebuilding."""
    base = HERE.parent / 'lean4_simes'
    modules = [base/'Simes.lean', *sorted((base/'Simes').glob('*.lean'))]
    for path in modules:
        assert not re.search(r'\b(sorry|native_decide|Mathlib)\b', path.read_text())
    assert (base/'Simes/SixData.lean').read_text().count(' : Cert 6 := certify') == 3497
    audit = re.findall(r'depends on axioms: \[(.*?)\]', (base/'build.log').read_text())
    assert len(audit) == 186
    assert set(audit) == {'propext, Classical.choice, Quot.sound', 'propext, Quot.sound'}
    print('Lean sources and existing axiom audit: 186 theorems, 3497 compressed nodes.')


def main():
    tex = (HERE/'main.tex').read_text()
    # The two long exact recursions use disjoint data. Collect results in fixed order.
    with ThreadPoolExecutor(2) as pool:
        words = pool.submit(run_card, 'c12_crack_allk_admissibility')
        bounds = pool.submit(run_card, 'c13_crush_practical_k')
        branches()
        lean_scope()
        print(run_card('c11_crack_second_order').rstrip())
        support(words.result(), tex)
        practical(bounds.result(), tex)
    print('PASS')


if __name__ == '__main__':
    log = HERE/'verify_paper1.log'
    with log.open('w') as out, redirect_stdout(out):
        main()
    print(log.read_text(), end='')
