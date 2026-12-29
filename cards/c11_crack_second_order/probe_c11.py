"""Exact rational checks for the second-order asymptotics. The limiting estimates are analytic."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product
from functools import lru_cache
from math import factorial


@lru_cache(None)
def log_unit(x):
    """Enclosure by 24 positive terms of 2 atanh((x-1)/(x+1))."""
    assert 1 <= x <= 2
    t = (x - 1) / (x + 1)
    lo = 2 * sum(t**i / i for i in range(1, 48, 2))
    return lo, lo + 2 * t**49 / (49 * (1 - t*t))


@lru_cache(None)
def log_bounds(x):
    x = F(x)
    assert x >= 1
    k = 0
    while x >= 2:
        k += 1
        x /= 2
    return tuple(k * a + b for a, b in zip(log_unit(F(2)), log_unit(x)))


def exp_bounds(x):
    assert 0 <= x < 60
    lo = sum(F(x)**k / factorial(k) for k in range(60))
    return lo, lo + F(x)**60 / factorial(60) / (1 - F(x, 61))


def profiles():
    # Algebra fixtures for (2)-(4). beta=1/2, t=u^2, and a rational cutoff.
    J, L, cap = 64, 8, F(1, 256)
    grid = [F(i, 8) for i in range(9)]

    def end(u):
        return min(J, F(u) / (1-u*u)) if u < 1 else J

    def weight(A, r):
        return sum(v*(1-u*u) for v, u in A if end(u) >= r)

    @lru_cache(None)
    def integrals(w, l, r):
        # Integrate h_r(w) and its primitive in w over [l,r].
        if not w:
            return (0, 0), (0, 0)
        l += F(1, J)
        r += F(1, J)
        b = min(max(l, cap/(L*w)), r)
        h, g = L*w*(b-l), L*w*w*(b-l)/2
        slope = log_bounds(r/b)
        return (tuple(h + cap*x for x in slope),
                tuple(g + cap*w*x - cap**2*(1/b-1/r)/(2*L) for x in slope))

    def intervals(A, u):
        pts = sorted({F(0), F(J), end(u), *(end(t) for _, t in A)})
        g, cost = [0, 0], [0, 0]
        for l, r in zip(pts, pts[1:]):
            slope, value = integrals(weight(A, r), l, r)
            for i in range(2):
                cost[i] += value[i]
                if r <= end(u):
                    g[i] += (1-u*u)*slope[i]
        return g, cost

    checks = 0
    for scale in (F(1, 100000), F(1, 1024), F(1, 64), F(1, 8)):
        A = [(scale*(i+1), t) for i, t in enumerate(grid[1:9:2])]
        prev_lo = None
        for u in grid:
            g, cost = intervals(A, u)
            assert 0 <= g[0] <= g[1] <= (1-u*u)/16
            ideal = L * sum(v*(1-u*u)*(1-t*t)*min(end(u), end(t)) for v, t in A)
            assert g[1] <= ideal
            if scale == F(1, 100000):
                assert g[0] == ideal
            if u > 0:
                assert prev_lo >= F(u-F(1, 8), u) * g[1]
            prev_lo = g[0]
            v = F(1, 20)
            new = intervals(A+[(v, u)], u)[1]
            if 0 < u < 1:
                if new[0] < cost[1] + v*g[1]:
                    # If the whole added support is capped the tangent is exact.
                    pts = sorted({F(0), end(u), *(end(t) for _, t in A if t < u)})
                    for l, r in zip(pts, pts[1:]):
                        assert L * weight(A, r) * (l + F(1, J)) >= cap
                assert new[1] <= cost[0] + v*g[0] + L*v*v/2
            for t in grid:
                k = min(t*t, u*u)*(1-max(t*t, u*u))
                kernel = (1-u*u)*(1-t*t)*min(end(u), end(t))
                assert k-F(1, J) <= kernel <= min(u, t)*(1-max(t*t, u*u))
                checks += 1
        smaller = [(v, u*F(3, 4)) for v, u in A]
        loss = intervals(A, 0)[1][1] - intervals(smaller, 0)[1][0]
        assert loss <= sum(v*(intervals(A, u)[0][0] -
                              intervals(A, u*F(3, 4))[0][1]) for v, u in A)
        assert loss <= F(1, 4)*sum(v*intervals(A, u)[0][0] for v, u in A)
    print(f"profile kernel, capped integral, tangent and dilution: {checks} pairs")


def group_moves():
    # Actual group parameters a=e^2. At four labels, all softmax laws are
    # enclosed near uniform, independently of the optimizing assignment.
    # Work in units x1.
    H, L, d = 2, 2000, F(1, 1024)
    x1 = F(1, 2**320)
    x = [0, 1, 1+d/2, 1+d]
    v = [0] + [1+(z-1)/d for z in x[1:]]
    assert x[-1]*x1*exp_bounds(F(1))[1]**200 < 1
    assert all(d*(v[j]-v[j-1]) == x[j]-x[j-1] for j in (2, 3))
    # |b-c|<=8*x1 gives probability ratios in exp(+-32*x1).
    # Marginals <=8*L*x1, and e^y<=1+2y here.
    e = F(1, 2**250)
    assert 64*x1 + 2*d*8*L*x1 < e
    assert 4*L*x1/d < F(1, 3**80)  # local eligibility errors below eta
    assert F(1, 3)-e > F(1, 2**12)  # greater than a^-6
    # At most 12 purchases. Each update adds <=e+2*x1 to the
    # distance from m/3, using max(t,S) and division by 1+x_j u.
    assert 12*(e+2*x1) <= 16*e
    # Uniform-reference objective error after subtracting log(3)/H,
    # in units x1. log E exp(Hf) / H - E f <= H E f^2 for |Hf| small.
    assert H*8**2*x1 + d*L*8**2*x1/2 + 8*16*e < 200*e
    assert 2*200*e + 2*17*e < F(1, 3**12)  # below a^-6

    p = [0, F(1, 3), F(1, 3), F(1, 3)]
    pref = [sum(p[:j+1]) for j in range(4)]
    counts, ties = 0, 0
    table = {}
    for labels in combinations_with_replacement(range(4), 4):
        opt = []
        for choice in product(*[([0]+list(range(m, 4))) if m else [0] for m in labels]):
            b = [sum(x[h] for m in labels if m >= h) for h in range(4)]
            T, direct = 0, 0
            for m, z in zip(labels, choice):
                base = sum(x[h]*p[h] for h in range(1, m+1))
                assert base == x[m]*pref[m] - sum((x[l+1]-x[l])*pref[l] for l in range(1, m))
                if not z:
                    direct += base
                    continue
                t = pref[m]
                T += x[z]*t
                direct += x[z]*t - sum((x[l+1]-x[l])*pref[l] for l in range(1, z))
                for h in range(1, 4):
                    b[h] -= x[m]*(h <= m) + sum(x[l+1]-x[l] for l in range(m, z) if h <= l)
            assert direct == T + sum(p[h]*b[h] for h in range(1, 4))
            opt.append(direct)
            counts += 1
        table[labels] = max(opt)
        ties += opt.count(max(opt)) > 1
    moves = 0
    for labels, old in table.items():
        for i, m in enumerate(labels):
            if m == 3:
                continue
            nxt = list(labels)
            nxt[i] += 1
            gain = table[tuple(sorted(nxt))]-old
            assert gain <= x[m+1]*(pref[m+1]-pref[m])
            moves += 1
    print(f"finite group: {len(table)} states, {counts} assignments, {ties} uniform-limit ties, {moves} moves")


def tied_maxima():
    # Sec. 8. At some t two assignments optimize simultaneously.
    H, L, d = 4, 4000, F(1, 4**10)
    x = F(1, 2**700)
    D = x*d
    assert (x+D)*3**400 < 1 and 3*x < F(1, H**6)
    assert 2*L*x*(1+1) < F(1, 1000*H)  # no cap
    assert 3 < 2**80  # F(t) <= 3, J=e^80
    # M(active 1)-M(inactive) changes sign across [1/2,1/2+x].
    assert F(1, 2)+x < F(2, 3) and F(H, 8)+d*L/2 < 1
    # M(active 2)-M(active 1)<0 throughout this bracket.
    assert D*x + H*D*D/8 < F(3, 2)*d*L*x*x/6
    # P1=logistic(Hx), Q1=1/2. Hx/5 <= P1-Q1 <= Hx/4.
    assert 4+2*H*x <= 5 and F(1, 2)+H*x/4 < F(2, 3)
    assert d*L < F(H, 5) and F(H, 4) < F(L, 6)
    print("two genuine maximizing assignments: both directions of (8) without additive error")


def tilts():
    # Exact law changes. Log weights are integer multiples of log(33/32).
    b = F(33, 32)
    lo, hi = log_bounds(b)
    assert 3*hi < F(1, 10) and b**6 < 2

    def tilt(p, powers):
        w = [v*b**k for v, k in zip(p, powers)]
        t = sum(w)
        return [v/t for v in w], t

    checks = 0
    for raw in permutations([1, 2, 5, 8]):
        r = [F(t, 16) for t in raw]
        for cuts in combinations_with_replacement(range(1, 4), 3):
            neg = [-sum(i < k for k in cuts) for i in range(4)]
            q, Z = tilt(r, neg)
            back, z = tilt(q, [-k for k in neg])
            assert back == r and Z*z == 1
            for j in range(1, 4):
                Q, R = sum(q[:j]), sum(r[:j])
                assert Q <= R and (1-Q)*Z <= 1-R
                rhs = Q*sum(q[i]*(b**3-b**(-neg[i])) for i in range(4))
                assert R-Q <= rhs <= 2*Q*lo*sum(r[i]*(3+neg[i]) for i in range(4))
                front = [-sum(i < k <= j for k in cuts) for i in range(4)]
                pre, mass = tilt(r, front)
                assert Q <= sum(pre[:j]) <= R
                assert (1-sum(pre[:j]))*mass == 1-R
                assert 1/mass <= (1-Q)/(1-R)
                assert tilt(q, front)[1] >= mass
                tail = [sum(i < k and k > j for k in cuts) for i in range(4)]
                part = sum(tilt(q, tail)[0][:j])
                assert Q <= part <= R
                assert Q*hi*sum(q[i]*(tail[0]-tail[i]) for i in range(4)) <= (1+lo*tail[0])*(part-Q)
                checks += 1
    print(f"prefix tilts, complementary mass and partial changes: {checks}")


def scale_checks():
    # H >= 10^12. Use only a^-1=e^-H <= H^-100, by one series term.
    H = 10**12
    assert H**100 > factorial(200)
    inv = F(1, H**100)
    d, L = F(1, H**10), 1000*H
    big = 3**20
    # cap inactive at T <= H^-4, and cap integral < 1/16
    assert L*(big*(F(2, H**4)+3*inv**19)+3*inv**19) < F(1, 1000*H)
    assert F(40*H+1, 1000*H) < F(1, 16)
    # (7) transfer and tangent errors relative to eta
    assert 10**6 * L * 3**100 * inv**18 / d < F(1, 100)
    assert (H-1)*(1+inv**100) < H-F(1, 2)
    assert 100*big*d*L + d*H**6 < F(1, 4*H)
    # (10)-(16). Bounds on the small relative coefficients and tails.
    assert H*(F(1, H**6)+3*inv**13) + F(H, L) < F(1, 10)
    assert 4*H*4 < L
    assert F(1, 4)+(1+d)/2 < F(4, 5)
    assert 10**6 * big * L * d * H**4 < F(1, 100)
    assert 10**6 * big * L * inv < F(1, 100)
    # mesh and account count. For psi >= 10^6 use log psi <= sqrt(psi),
    # a <= 2 psi, psi^103 <= exp(psi) by its 206th term.
    psi = 10**6
    assert 11**2 <= psi and psi**103 >= factorial(206)
    assert 2**102 < psi**2 * F(psi**103, factorial(206))
    assert inv**100 < inv/4 and 1 + 3*d/inv <= 1/inv**2
    assert (1-inv**100)*(1/(1+inv)-2*inv-2*inv**4) >= 1-5*inv
    # finite instance of the same integer mesh construction
    a = 32
    R = a**101
    m = 101*R
    steps = 0
    while m > R:
        r = max(R, (m*a+a)//(a+1))
        assert r < m and m*a <= (a+1)*r
        if r != R:
            assert 3*a*(m-r) >= m
        m = r
        steps += 1
    print(f"scale margins: cap, transfer, comparison, dilution, accounts; mesh edges={steps}")


def lower():
    # Direct conditional means. Each winner uses a two-label tree:
    # (1/2,1/4) -> (1,0) or (0,1/2), equiprobably.
    K = 5
    leaves = []
    prob = F(1)
    i = 0
    for b, m in enumerate((1, 2, 2)):
        rho = F(m, K)/(F(1, 2) if m == 1 else F(3, 4))
        assert 0 < rho < 1
        for swap, leaf in product(range(m), range(2)):
            v = [0]*K
            v[i+(leaf ^ swap)] = F(1, 1+leaf)
            leaves.append(((0,)*b+(1, swap, leaf), prob*rho/(2*m), v))
        prob *= 1-rho
        i += m
    leaves.append(((0,)*3, prob, [0]*K))
    assert sum(w for _, w, _ in leaves) == 1
    root = [sum(w*v[i] for _, w, v in leaves) for i in range(K)]
    assert sum(root) == F(3, 4)*(1-prob)
    for path, _, _ in leaves:
        high = [0]*K
        for length in range(len(path)+1):
            part = [(w, v) for p, w, v in leaves if p[:length] == path[:length]]
            total = sum(w for w, v in part)
            cur = [sum(w*v[i] for w, v in part)/total for i in range(K)]
            high = list(map(max, high, cur))
        assert max(j*t for j, t in enumerate(sorted(high, reverse=True), 1)) >= 1
    # Exact scaled partition including the terminal remainder and the suffix cap
    K, z = 2**80, 20
    a = groups = 0
    while a < K:
        p = K+z*a
        m = K**3//(16*z*p*p) if 8*z*(K-a)*p*p > K**3 else K-a
        n = max(m, min(K-a, z*m*K*K//(128*p*p)))
        assert 8*z*m*p*p <= K**3 <= 32*z*m*p*p
        assert 8192*n*p**4 >= K**5 and 16*n <= K and m <= n <= K-a
        if n > m:
            assert z*m*K*K >= 128*n*p*p
        a += m
        groups += 1
    assert exp_bounds(F(8))[0] > 8*16
    assert 16*F(1, 8**3)+2*F(1, 8) <= 8
    print(f"lower tree: {len(leaves)} leaves, cost={sum(root)}; rounded blocks={groups}")


def records():
    # Finite c9 window certificate with the coarse initial segment in §7.
    K, R = 512, 128
    x = [F(0)]*7 + [F(1)]*(R-6) + [F(1, 4096) for j in range(R+1, K+1)]
    x[-1] += 1
    prefix = [F(6)]
    for stake in x:
        prefix.append(prefix[-1]+stake)
    rates = [prefix[j//2+1] for j in range(K+1)]
    for l in range(7, K+1):
        assert rates[l]-sum(x[7:l//2+1]) == 6
        assert 0 < rates[l] < l
    for r in range(7, K+1):
        # Full diagonal geometric row. Exact total before scaling.
        a = rates[r]
        factor = F(r)/(r-a)
        assert x[r]*(factor**r-1) >= a
    for r in (7, 13, 64, 128, 129, 253, 510, 512):
        mass = F(0)
        for j in range(r, min(K, r+int(r//rates[r]))+1):
            assert j < 2*r
            a = rates[j]
            total = F(0)
            for h in range(1, r+1):
                zh = (x[j]+a*total)/(j-a)
                assert zh >= 0 and (j-a)*zh-a*total == x[j]
                total += zh
            assert a*total == x[j]*((j/(j-a))**r-1)
            mass += total
        assert mass >= 1
    # Growth inequality used in the asymptotic windows (R=128).
    # log(2r)<=log(512)<7 in the first band. C_R is in [120,128].
    assert log_bounds(512)[1] < 7
    assert 2**62-1 > 14*128**2
    assert 2**119 > 8*(3+128)**2
    assert log_bounds(128)[0] > 4 and log_bounds(128)[1] < 5
    # The unclipped comparison recurrence for (24), with and without discounts.
    j, r, a, stake = 37, 22, F(19, 3), F(5, 17)
    cap = balance = F(0)
    for h in range(1, r+1):
        cap = (j*cap+stake)/(j-a)
        balance += (stake*(1-F(h, 2*r))+a*balance)/(j-a)
        assert balance <= cap == stake*((j/(j-a))**h-1)/a
    print(f"c9: {K-6} diagonal certificates, 8 window recursions, record bound")


def fluid():
    # Series for the integral in (25), with the rectangle handled separately.
    count = 0
    for u in map(F, (0, 1, 2, 4, 8, 12)):
        for nu in (F(1), F(101, 100)):
            v = u*nu
            lo, hi = exp_bounds(v)
            I = sum(nu*v**k/((k+1)*factorial(k+1)) for k in range(60))
            tail = nu*v**60/(61*factorial(61)*61)/(1-v/62)
            for j in (32, 64):
                # Closed rational lower and upper sums for exp(v*t).
                rect = (hi-1)/(j*u) if u else nu/j
                sums = [F(0), F(0)]
                for r in range(1, j+1):
                    low, high = exp_bounds(v*r/j)
                    sums[0] += (low-1)/(r*u) if u else nu/j
                    sums[1] += (high-1)/(r*u) if u else nu/j
                assert I+tail <= sums[0] and sums[1] <= I+rect
                assert I+tail+rect <= 32*lo/(1+u)**2
                count += 1
    print(f"continuous and discrete column integrals: {count} enclosures")


if __name__ == "__main__":
    profiles()
    group_moves()
    tied_maxima()
    tilts()
    scale_checks()
    lower()
    records()
    fluid()
    print("PASS")

