"""Integer and rational certificates for running Gaussian evidence and copulas.

The LP solvers propose candidates. The final checks use exact arithmetic.
Simulation and exploratory quadrature are separate from the proofs.
"""
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from fractions import Fraction as Q
from functools import cache
from itertools import product, combinations, combinations_with_replacement
from math import ceil, floor, isqrt, factorial, comb, gcd, lcm, prod
from math import sqrt, log, pi as math_pi
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from scipy.special import ndtr, roots_legendre

KS = (2, 3, 4)
G = {2: Q(3,4), 3: Q(2,3), 4: Q(1193,1920)}


def reject(ranks):
    return any(x <= j for j, x in enumerate(sorted(ranks), 1))


def joint(x, y, n):
    """Through length n, upper bound for n even and lower for n odd."""
    return sum((-1)**j * (x*y)**(j*(j-1)//2) * (x**j + y**j)
               for j in range(2, n+1))


def exp_upper(x):
    # Rational upper bound on exp(-x), x>=0.
    t = s = Q(1)
    for n in range(1,161):
        t *= Q(x,n)
        s += t
    return 1/s


def fixed():
    eta,h,eps,T = Q(1,10**6), Q(1,10**16), Q(1,10**18), 256
    z = (eta/8-h/2)*10**8
    assert Q(2,5)>Q(1,4)+Q(1,8)
    # e^t-e^-t <= 2t/(1-t). Chernoff at the three Gaussian tails.
    assert 2*(2*eta/5)/(1-2*eta/5)<eta
    # For the sharper lower bound, one upper strip per distinct sign.
    assert 2*(2*eta/5)<eta
    assert 2*exp_upper(32)+4*exp_upper(eta**2/(64*eps*T))+exp_upper(z*z/2)<Q(1,10**11)
    print('Opposite Brownian groups of sizes 1 and K-1. Finite bounds include noise variance 1e-18.')
    table = iter([(50004687497,50004612456),(201199120013,201198819972),(543548017829,543547267789),
                  (50004166664,50004066573),(201065858997,201065458907),(538614438477,538613438386),
                  (50003515622,50003390462),(200899291262,200898791101),(532479464639,532478214479)])
    for k in KS:
        for a in (Q(1,20), Q(1, 5), Q(1, 2)):
            x, y = a/k, (k-1)*a/k
            lo = a + joint(a, a, 13) - joint(a, x, 12) - joint(a, y, 12)
            hi = a + joint(a, a, 12) - joint(a, x, 13) - joint(a, y, 13)
            assert 0 < hi-lo < Q(1, 10**35)
            # Mesh 10^-16, T=256. Includes optional independent noise variance 10^-18.
            grid = lo - a*(k+1)/2/10**6 - Q(k*k, 10**11)
            bm,lower = next(table)
            assert round(lo*10**12)==round(hi*10**12)==bm
            assert floor(grid*10**12)==lower and grid>Q(lower,10**12)>a
            print(f'  CERTIFIED VIOLATION K={k} a={float(a):.2f} '
                  f'BM={float(lo):.12f}  finite P>{int(grid*10**12)/10**12:.12f}')


def adapted():
    assert 8*exp_upper(Q(45,2))+Q(3,8)*exp_upper(Q(593,100))<Q(1,500)
    # Oppositely ordered bets after the common success in Example 2.4.
    for b,c in product((0,1),repeat=2):
        v = [max(Q(3,4), Q(4 if j==b else 2,4)*(2 if j==c else 1))
             for j in (0,1)]
        assert max(v)>=2 or min(v)>=1
    limits = [Q(3619,72000), Q(197,512), Q(128399,2560000), Q(25071,65536)]
    finite = ['.0502631886','.3847603747','.0501546089','.3825437251']
    examples = list(product([3,4],[Q(1,20),Q(3,8)]))
    # The bilinear coefficient is polynomial of degree at most K-1 in alpha.
    for idx,(k,a) in enumerate(examples+list(product([3,4],[Q(1,3),Q(2,3)]))):
        q = a/k
        def mass(x,i):
            return q*x if i<=k else 1-a*x
        def val(z,x,y):
            return sum(prod(mass(t,b) for t,b in zip((x,y,1),h))
                       for h in product(range(1,k+2),repeat=k-1) if reject(h+(z,)))
        # Finite differences of the actual probabilities, no signed sampling.
        d = [val(z,1,1)-val(z,1,0)-val(z,0,1)+val(z,0,0) for z in range(1,k+2)]
        assert d == ([0,-3*q*q,3*q*q,0] if k==3 else
                     [0,-3*q*q+4*q**3,3*q*q-20*q**3,16*q**3,0])
        assert sum(mass(1,z)*val(z,1,1) for z in range(1,k+2))==a
        if idx>=len(examples):
            continue
        assert 499*d[k-1]+min(d)>0
        if k==3 and a==Q(3,8):
            assert val(3,1,1)==Q(19,64)
        sync = sum(mass(1,z)*(a if z==k else val(z,1,1)) for z in range(1,k+2))
        loss = (3*k-2)*sum(j*q/10**6+Q(1,10**11) for j in range(1,k+1))
        assert sync==limits[idx] and sync-loss>=Q(finite[idx])>a
        print('Pilot K',k,'alpha',a,'limit',sync,'finite >=',finite[idx])
        if k==4:
            ladder = sync-Q(14,10**6)
            assert ladder>a
            print('  Binary ladder at rho=1-1e-12, P >=',ladder)


# Outward arithmetic on a fixed grid. All product signs treated alike.
D = 10**48


class Box:
    __slots__ = 'a','b'
    def __init__(self,a,b):
        self.a,self.b = a,b

    def __neg__(self):
        return Box(-self.b,-self.a)

    def __add__(self,x):
        if isinstance(x,int):
            return Box(self.a+x*D,self.b+x*D)
        x = box(x)
        return Box(self.a+x.a,self.b+x.b)

    __radd__ = __add__

    def __sub__(self,x):
        return self+(-x)

    def __rsub__(self,x):
        return -self+x

    def __mul__(self,x):
        if isinstance(x,int):
            return Box(self.a*x,self.b*x) if x>=0 else Box(self.b*x,self.a*x)
        x = box(x)
        ends = (self.a*x.a,self.a*x.b,self.b*x.a,self.b*x.b)
        return Box(min(ends)//D,-(-max(ends)//D))

    __rmul__ = __mul__

    def __truediv__(self,x):
        if isinstance(x,int):
            assert x>0
            return Box(self.a//x,-(-self.b//x))
        x = box(x)
        assert x.a>0
        return self*Box(D*D//x.b,-(-D*D//x.a))

    def __rtruediv__(self,x):
        return box(x)/self

    def __lt__(self,x):
        return self.b < box(x).a

    def __gt__(self,x):
        return self.a > box(x).b

    def show(self,digits=10):
        def fmt(z):
            a,b = divmod(z,10**digits)
            return f"{a}.{b:0{digits}d}"
        assert self.a>=0
        scale = D//10**digits
        return f"[{fmt(self.a//scale)}, {fmt(-(-self.b//scale))}]"

    def sqrt(self):
        return Box(isqrt(D*self.a),isqrt(D*self.b)+1)

    def inside(self,l,r):
        return Q(l)*D <= self.a <= self.b <= Q(r)*D


def box(x):
    if isinstance(x,Box):
        return x
    y = Q(x)*D
    return Box(floor(y),ceil(y))


Z,ONE = box(0),box(1)


# Exact normal integrals via integer endpoints. No floating special function
# enters a first-passage or cutoff certificate.
def atan_inv(n):
    a = sum(Q((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(40))
    return Box(floor(a*D),ceil((a+Q(1,81*n**81))*D))


pi = 16*atan_inv(5)-4*atan_inv(239)
normalizer = ONE/(2*pi).sqrt()


def taylor(u,n,cdf):
    # Horner for exp(-u), or the integral on [0,1] of exp(-u*s^2).
    # Lagrange remainder bounded by u^n/n!, inflated by two grid units.
    ans = Z
    for j in range(n-1,-1,-1):
        ans = (ONE/(2*j+1) if cdf else ONE) - (u*ans)/(j+1)
    return ans+Box(-2,2)


def phi0(x):
    assert abs(x)<=7*D
    n = 160 if abs(x)>3*D else 80
    return (ONE/2 + Box(x,x)*normalizer*taylor(Box(x*x//(2*D),-(-x*x//(2*D))),n,True))


def phi(x):
    return Box(phi0(x.a).a,phi0(x.b).b)


@cache
def ln_integer(x):
    # 2 atanh(z), z in [0,1/3].
    def series(a,b):
        z = Q(a-b,a+b)
        s = sum(2*z**j/j for j in range(1,111,2))
        return Box(floor(s*D),ceil((s+3*z**111)*D))
    m = x.bit_length()-1
    return m*series(2,1)+series(x,2**m)


assert 5**80*D < factorial(80)
assert 25**160*D < factorial(160)
assert 55*4**80*D < factorial(80)


def slot_probs(a):
    return [a,Q(2,3),Q(1,2),Q(1,4),Q(3,8),5*a/(12*(1-a))]


def seven(a,inputs):
    # Classify both terminal wins by their hit ranks, including (1,1,2).
    # A,B,C runs have lengths 0,1,2,3. Integrate the four future slots.
    g = 5*a/12/(1-a)
    A,A3,B,B3,C2,C3,D2,F2,G2 = inputs
    laws = [(a,A,A3),(ONE*2/3,B,B3),(ONE/2,C2,C3)]
    outcome = Z
    for i,j,k in product(range(4),repeat=3):
        path = ONE
        for level,(p,l,t) in enumerate(laws):
            count = sum(r>=level for r in (i,j,k))
            wins = sum(r>level for r in (i,j,k))
            # Inclusion-exclusion for this specified pattern, no binomial prefactor.
            path *= ((ONE,), (1-p,p), (1-2*p+l,p-l,l),
                     (1-3*p+3*l-t,p-2*l+t,l-t,t))[count][wins]
        p = (g,ONE*3/8,ONE/4,Z)[i]
        q = (g,ONE*3/8,ONE*3/16,Z)[j]
        both = (G2,F2,(ONE/4-D2)/4,Z)[i] if i==j else p*q
        r,s = (2,3,2,4)[i],(2,3,2,4)[j]
        prob = sum(w for u,v,w in [(r,s,both),(r,4,p-both),(4,s,q-both),(4,4,1-p-q+both)]
                   if reject([u,v,4-k]))
        outcome += path*prob
    return outcome


def quantile(p):
    lo,hi = -3*D,3*D
    assert phi0(lo).b < p*D < phi0(hi).a
    while hi-lo>10**20:
        m = (lo+hi)//2
        y = phi0(m)
        if y.a>p*D:
            hi=m
        else:
            assert y.b<p*D or (p==Q(1,2) and m==0)
            lo=m
    return Box(lo,hi)


def slot_bounds():
    # Cauchy bound on the disks, then the angle bound for rho <= .9.
    assert pi.inside('3.14','3.15')
    assert Q('1.65')**2*Q(5,4)**2*Q(41,23)<Q('2.76')**2<8
    # Tail of exp(1) from 1/6! is at most (1/6!)/(1-1/7).
    assert (Q(163,60)+Q(7,4320))**4<55
    assert 3*(Q(1,2)+Q('2.76')*55/Q('2.5'))/(Q('3.14')*Q(15,16))<64
    assert phi0(-675*D//1000).b<D//4
    x = Q('.45')
    assert 1-x*x/2+x**4/24-x**6/720>Q('.9')
    assert Q(1,4)-x*(1-Q('.675')**2/Q('1.9'))/(2*Q('3.15'))<Q(1,5)
    assert Q(5,8)+Q(1,3)+Q(1,32)==Q(95,96)
    x = Q(3,10**6)
    assert 1-x*x/2+x**4/24 < 1-Q(1,10**12)
    assert Q(128399,2560000)-Q(14,10**6)==Q('.050141859375')


def b4(a,newroot,intervals):
    ps = slot_probs(a)
    aa = box(a)
    start = [box(p) for i,p in enumerate(ps) for _ in range(2 if i<3 else 1)]
    zs = [quantile(p) for p in ps]
    assert all(z.inside('-2.1','2.1') for z in zs) and all(z.inside('-1.65','1.65') for z in zs[:3])
    def deriv(u):
        v = 1+u*u
        w = u*(v/(3-u*u)).sqrt()
        result = []
        for i,z in enumerate(zs):
            arg = z*z*v/2
            assert max(abs(arg.a),abs(arg.b))<=5*D
            d = -taylor(arg,80,False)/(pi*v)
            result.append(d)
            if i<3:
                result.append(3*d*phi(z*w))
        return result
    def advance(q,l,r,n):
        h = (r-l)/n
        total = [Z]*9
        for i in range(n+1):
            coeff = 1 if i in (0,n) else 4 if i%2 else 2
            total = [s+coeff*y for s,y in zip(total,deriv(l+h*i))]
        rem = (r-l)*h*h*h*h*(24*64*4**4)/180
        return [x+y*h/3+Box(-rem.b,rem.b) for x,y in zip(q,total)]
    def at(rho,n):
        u = ((1-box(rho))/(1+box(rho))).sqrt()
        q = advance(start,Z,u,n)
        actual = seven(aa,q)
        two_F = q[1]*(box(Q(2,3))-2*q[2]+q[3])*q[7]/2
        return actual,two_F
    def pr(b):
        return f'[{b.a//10**34},{-(-b.b//10**34)}] * 1e-14'
    assert seven(aa,start).inside(49*a/48-Q(1,10**40),49*a/48+Q(1,10**40))
    independent = [p**m for i,p in enumerate(ps) for m in ((2,3) if i<3 else (2,))]
    two_F = independent[1]*(Q(2,3)-2*independent[2]+independent[3])*independent[7]/2
    assert two_F == {Q(1,20): Q(1,1536000), Q(3,8): Q(9,32768)}[a]
    print('  alpha',a,'independent two F wins at (1,1,2)',two_F)
    for rho,n,interval in zip((Q(9,10),Q(9999,10000)),(512,96),intervals):
        value,term = at(rho,n)
        assert term.a>0 and value.inside(*interval)
        print('  alpha',a,'rho',rho,'probability',pr(value),'two F wins',pr(term))
    for rho,n in [(Q(1,2),384),(Q(99,100),64),(Q(999,1000),64)]:
        value,_ = at(rho,n)
        assert value.b < aa.a
        print('  rho',rho,'probability',pr(value))
    # Each of the nine slot variables occurs at most linearly.
    n=256
    q = start
    for i in range(n):
        l,r = box(Q(i,n)),box(Q(i+1,n))
        nxt = advance(q,l,r,2)
        cell = [Box(y.a,x.b) for x,y in zip(q,nxt)]
        if i<10:
            slope = Z
            for j,d in enumerate(deriv(Box(l.a,r.b))):
                slope += d*(seven(aa,cell[:j]+[ONE]+cell[j+1:])-seven(aa,cell[:j]+[Z]+cell[j+1:]))
            assert slope.b<0,(i,pr(slope))
        else:
            y = seven(aa,cell)
            assert y.b<aa.a,(i,pr(y))
        q=nxt
    assert all(b.a<=p*D<=b.b for b,p in zip(q,independent))
    l,r = Q(newroot)-Q(1,10**11),Q(newroot)+Q(1,10**11)
    assert at(l,128)[0].b<aa.a and at(r,128)[0].a>aa.b
    print('  verified unique rho*',newroot,'+/- 1e-11')


class LP:
    """Minimize c.x for nonnegative x and Ax <= b. HiGHS only proposes witnesses."""
    def __init__(self):
        self.c, self.A, self.b = [], [], []

    def var(self, c=0):
        self.c.append(c)
        return len(self.c)-1

    def le(self, row, b=0):
        self.A.append(dict(row))
        self.b.append(b)

    def solve(self):
        i, j, x = zip(*[(i, j, float(a)) for i, row in enumerate(self.A)
                        for j, a in row.items()])
        mat = coo_matrix((x, (i, j)), shape=(len(self.A), len(self.c)))
        r = linprog(list(map(float, self.c)), A_ub=mat, b_ub=list(map(float, self.b)),
                    bounds=(0, None), method='highs')
        assert r.success, r.message
        def recover(values):
            return [Q(float(v)).limit_denominator(10**6) for v in values]
        p, d = recover(r.x), recover(r.ineqlin.marginals)
        obj = sum(x*y for x, y in zip(p, self.c))
        assert obj == sum(x*y for x, y in zip(d, self.b))
        assert min(p) >= 0 and max(d) <= 0
        slack = self.c.copy()
        for row, y, b in zip(self.A, d, self.b):
            assert sum(a*p[j] for j, a in row.items()) <= b
            for j, a in row.items():
                slack[j] -= y*a
        assert min(slack) >= 0
        return obj


def simes(k):
    G = [(0,) + tuple(Q(1, r) for r in range(k, 0, -1))]*k
    def reject(m):
        return int(any(sum(i >= j for i in m) >= k+1-j for j in range(1, k+1)))
    return G, reject


def moves(G, m, simultaneous):
    if simultaneous:
        for r in product(*(range(i, len(g)) for i, g in zip(m, G))):
            if r != m:
                yield r
    else:
        for j, i in enumerate(m):
            if i+1 < len(G[j]):
                yield m[:j] + (i+1,) + m[j+1:]


def bellman(G, h, simultaneous=False, forced=True, steps=None, weights=None):
    """Unroll the support / cash recursion. Each child has its own decision."""
    k = len(G)
    w = weights or [1]*k
    lp = LP()
    z = lp.var(-1 if forced else 1)
    b = [lp.var(1) for _ in G] if not forced else []

    def rec(m, past, budgets, t):
        if not forced or h(m):
            lp.le([(z, 1 if forced else -1)] + past, 0 if forced else -h(m))
        if t == 0 or forced and h(m):
            return
        for r in moves(G, m, simultaneous):
            history, spent = past.copy(), budgets.copy()
            for j in range(k):
                if m[j] != r[j]:
                    o = lp.var()
                    spent[j] = spent[j] + [(o, 1)]
                    history.append((o, -G[j][r[j]]))
                    lp.le(spent[j], w[j] if forced else 0)
            rec(r, history, spent, None if t is None else t-1)

    rec((0,)*k, [], [[] if forced else [(b[j], -1)] for j in range(k)], steps)
    val = lp.solve()
    return -val if forced else val


def pairs(s):
    it = iter(s.split())
    return {p: int(v) for p, v in zip(it, it)}


LEAVES = pairs("""
1111 432  111222 216  1112233 81  1112234 27  1112333 54  111234 54
112221 96  112222 96  112233 72  112234 24  112332 144  1123333 72
11234 72  122211 160  1222133 60  1222134 20  12222 240  122331 120
1223333 60  12234 60  123333 60  1234 180
""")
SPENDS = pairs("""
1 1512  11 828  111 990  1112 1080  11122 1080  111223 1440
11123 2880  111232 4320  112 1980  1121 1980  11212 2700  112123 2160
11213 5760  1122 1890  11221 3240  112213 720  11222 180  112223 2520
11223 1440  112231 2880  112232 900  1123 3960  11231 2880  11232 3510
112321 540  11233 540  112331 2520  12 2724  121 2100  1211 656
12112 156  121123 5760  12113 5136  121132 624  121133 624  1212 1410
12121 1596  121213 2208  12122 552  121223 4296  12123 5400  1213 3232
12131 2024  12132 3036  12133 2274  121331 508  122 36  1221 2196
12211 552  122113 5040  12212 2448  122123 2208  12213 1728  122131 1416
122132 2688  1222 984  12221 648  122213 1440  12223 2400  122231 4248
122233 1584  1223 4272  12231 4104  122311 144  122312 144  12232 2880
12233 72  122332 2832  123 4320  1231 4212  123112 108  123113 108
12312 108  12313 108  1232 2394  12321 1926  123221 1926  123223 468
12323 963  123232 642  123233 312  12331 4104  123311 144  123313 144
12332 2160  123322 312  123323 1440  123331 4104  123332 468
""")


def check_four():
    G, h = simes(4)
    assert sum(LEAVES.values()) == 2400
    pay = []
    seen = set()

    def visit(path, m, b, amount):
        terminal = h(m)
        if path:
            k = int(path[-1])-1
            w = b[k] if terminal else SPENDS.get(path, 0)
            assert 0 <= w <= b[k]
            amount += w*G[k][m[k]]
            b = b.copy()
            b[k] -= w
        x = [0]*4
        p = 0
        if terminal:
            pay.append(amount)
            p = LEAVES.get(path, 0)
            seen.add(path)
        else:
            for j, i in enumerate(m):
                if not i and 0 in m[:j]:
                    continue
                q, z = visit(path+str(j+1), m[:j]+(i+1,)+m[j+1:], b, amount)
                p += q
                x = [a+c for a, c in zip(x, z)]
        if path:
            x[k] = max(x[k], p*G[k][m[k]])
        return p, x
    p, x = visit('', (0,)*4, [5760]*4, 0)
    assert LEAVES.keys() <= seen and len(seen)==322 and p==2400
    assert tuple(v/2400 for v in x)==(Q(1,4),Q(41,200),Q(29,240),Q(437,9600))
    assert min(pay)/5760 == sum(x)/2400 == Q(1193, 1920)
    print(f'K=4 integer certificate: {len(seen)} rejecting words, min {min(pay)}/5760, '
          f'root {tuple(str(z/2400) for z in x)}')


# Integer conic hulls on a bivariate grid. Levels X,Y are scaled by L.
def primitive(v):
    d = gcd(*v)
    return tuple(x//d for x in v)


def generators(X, Y):
    cells = sorted(product(range(len(X)), range(len(Y))), key=lambda p: (sum(p), p))
    @cache
    def build(i, j):
        unit = (0, 0) + tuple(int(p == (i, j)) for p in cells)
        out = {unit}
        for k, (u, v, grid) in enumerate(((i+1, j, X), (i, j+1, Y))):
            if (u, v) not in cells:
                continue
            pos, neg = [], []
            for r in build(u, v):
                d = r[k] - grid[(u, v)[k]]*sum(r[2:])
                if d > 0:
                    pos.append((d, r))
                if d < 0:
                    neg.append((-d, r))
                a = list(r)
                a[k] -= min(0, d)
                out.add(primitive(a))
            for (d, p), (e, q) in product(pos, neg):
                out.add(primitive([d*x+e*y for x, y in zip(q, p)]))
        return out

    raw = build(0, 0)
    sat = sorted(r for r in raw if all(
        r[k] == grid[i]*sum(t for t, p in zip(r[2:], cells) if p[k] >= i)
        for k, grid in enumerate((X, Y)) for i in range(1, len(grid))))
    return cells, raw, sat


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def intersect(rays, rows, dim):
    """Double description. A mask gives each ray's incident hyperplanes."""
    for g in rows:
        nz = [(j, a) for j, a in enumerate(g) if a]
        bit = 1 << max(a.bit_length() for a in rays.values())
        good, pos, neg = {}, [], []
        for h, active in rays.items():
            d = sum(a*h[j] for j, a in nz)
            if d == 0:
                good[h] = active | bit
            elif d > 0:
                good[h] = active
                pos.append((d, h, active))
            else:
                neg.append((-d, h, active))
        if not neg:
            continue
        assert pos
        hit = {}
        for i, mask in enumerate(rays.values()):
            for s in bits(mask):
                hit[s] = hit.get(s, 0) | (1 << i)
        if len(neg) > len(pos):
            pos, neg = neg, pos
        for d, h, a in neg:
            marks = sorted(((s, hit[s]) for s in bits(a)), key=lambda p: p[1].bit_count())
            for e, j, b in pos:
                common = a & b
                if common.bit_count() < dim-2:
                    continue
                # The common face must contain just these two old rays.
                z = -1
                for s, mask in marks:
                    if s & b:
                        z &= mask
                        if z.bit_count() == 2:
                            v = primitive([d*x+e*y for x, y in zip(j, h)])
                            good[v] = common | bit
                            break
        rays = good
    return rays


def dual_rays(cells, sat, X, Y):
    """First quotient out additive marginals. Then restore their increments."""
    grids = (X, Y)
    interior = [(i, j) for i, j in cells if i*j]
    idx = [cells.index(q)+2 for q in interior]
    dim = 2+len(idx)
    rows = {primitive(list(r[:2])+[-r[j] for j in idx]) for r in sat if any(r[:2])}
    order = sorted(rows, key=lambda r: (max(i for i, x in enumerate(r) if x),
                                         sum(x != 0 for x in r), r))
    piv = sp.Matrix(order).T.rref()[1]
    assert len(piv) == dim
    inv = sp.Matrix([order[i] for i in piv]).inv()
    rays = {}
    for i in range(dim):
        l = lcm(*(int(x.q) for x in inv[:, i]))
        rays[primitive([int(l*x) for x in inv[:, i]])] = (1 << dim)-1-(1 << i)
    rays = intersect(rays, [r for i, r in enumerate(order) if i not in piv], dim)
    margins = [(k, q) for q in range(1, max(len(X), len(Y))) for k in (0, 1)
               if q < len(grids[k])]
    for k, q in margins:
        active = 0
        for mask in rays.values():
            active |= mask
        new = 1 << active.bit_length()
        rays = {h+(0,): a | new for h, a in rays.items()}
        rays[(0,)*dim+(1,)] = active
        rows = []
        for j in range(1, len(grids[1-k])):
            diff = tuple(int(p[k] == q and p[1-k] == j) -
                         int(p[k] == q-1 and p[1-k] == j) for p in interior)
            rows.append((0, 0)+diff+(0,)*(dim-2-len(diff))+(1,))
        dim += 1
        rays = intersect(rays, rows, dim)
    for v in rays:
        budgets = list(v[:2])
        H = dict(zip(interior, v[2:]))
        axis = [[0], [0]]
        for (k, q), w in zip(margins, v[2+len(interior):]):
            axis[k].append(axis[k][-1]+w)
            budgets[k] += Q(w, grids[k][q])
        l = lcm(*(z.denominator for z in budgets))
        a, b = (int(l*z) for z in budgets)
        h = tuple(l*(H.get((i,j), 0)+axis[0][i]+axis[1][j]) for i, j in cells)
        assert min(a, b) >= 0 and h[0] == 0
        yield a, b, h


def slice_support(tight, L):
    """Find the smallest face containing the required cost point in the plane."""
    ds = [(r[0]-L*sum(r[2:]), r[1]-L*sum(r[2:])) for r in tight]
    u = next((d for d in ds if any(d)), None)
    if not u:
        return tight, 0
    for a, b in sorted(set(ds)):
        for c, d in ((-b, a), (a, b)):
            w = [c*x+d*y for x, y in ds]
            if min(w) >= 0 and max(w) > 0 or min(w) < 0 and max(w) <= 0:
                return slice_support([r for r, v in zip(tight, w) if not v], L)
    return tight, 1+int(any(u[0]*b != u[1]*a for a, b in ds))


def rank(rows):
    piv = {}
    for row in rows:
        for i in range(len(row)):
            if not row[i]:
                continue
            if i not in piv:
                piv[i] = row
                break
            v = piv[i]
            row = tuple(v[i]*x-row[i]*y for x, y in zip(row, v))
            if not any(row):
                break
            row = primitive(row)
    return len(piv)


def is_facet(h, tight, cells, L):
    tops = [k for k, (i, j) in enumerate(cells) if all(
        a < i or b < j or h[z] != h[k] or z == k for z, (a,b) in enumerate(cells))]
    if not all(any(r[k+2] for r in tight) for k in tops):
        return False
    face, dist = slice_support(tight, L)
    if not all(any(r[k+2] for r in face) for k in tops):
        return False
    # Equal-height moves account for all directions within a connected plateau.
    groups = [{k} for k in range(len(cells))]
    for k, (i, j) in enumerate(cells):
        for a in ((i-1, j), (i, j-1)):
            if a in cells:
                z = cells.index(a)
                if h[k] == h[z]:
                    new = groups[k] | groups[z]
                    for q in new:
                        groups[q] = new
    blocks = [g for k, g in enumerate(groups) if k == min(g)]
    rows = [r[:2]+tuple(sum(r[i+2] for i in g) for g in blocks) for r in face]
    return rank(rows)-dist == len(blocks)-1


def facets(X, Y, L):
    cells, raw, sat = generators(X, Y)
    result = set()
    for num, (a, b, h) in enumerate(dual_rays(cells, sat, X, Y), 1):
        slack = [r[0]*a+r[1]*b-sum(x*y for x,y in zip(r[2:], h)) for r in sat]
        assert min(slack) == 0
        if any(h) and is_facet(h, [r for t, r in zip(slack, sat) if not t], cells, L):
            H = dict(zip(cells, h))
            assert all(H[p] <= H[q] for p, q in product(cells, repeat=2)
                       if p[0] <= q[0] and p[1] <= q[1])
            result.add(primitive([L*(a+b)]+[H[p] for p in sorted(cells)]))
    # Retest every retained normal with the path LP, without saturation.
    G = [tuple(Q(v, L) for v in g) for g in (X, Y)]
    for r in sorted(result):
        assert bellman(G, lambda m: r[1+m[0]*len(Y)+m[1]], forced=False) == r[0]
    nonneg = len(cells)-1+int(Q(L,X[1])+Q(L,Y[1]) > 1)
    assert (len(raw),len(sat),num,nonneg) == {2:(4,4,7,3), 3:(42,10,56,9), 4:(16622,238,11720,16)}[len(X)]
    print(f'  generators {len(raw)}, saturated {len(sat)}, monotone rays {num}, '
          f'facets {len(result)} + {nonneg} nonnegativity')
    return sorted(result)


def hierarchy(n):
    """Positive-block directions in the proof of the rank-n facet."""
    rays = []
    def add(d):
        a = tuple(d.get((i, j), 0) for i,j in product(range(1, n+1), repeat=2))
        rays.extend([a, tuple(a[j*n+i] for i,j in product(range(n), repeat=2))])
    for k in range(1, n):
        base = {(t, k): 1 for t in range(1, n+1)}
        add(base)
        for i in range(1, n+1):
            if i+k < n or i == n:
                d = {p: n-k for p in base if p != (i, k)}
                d.update({(i, t): 1 for t in range(k+1, n+1)})
                add(d)
            if i+k > n and k < i < n:
                # Couple discrete uniform suffixes using the same uniform.
                d = {(t, k): n-k for t in range(1, i)}
                for u in range((n-i+1)*(n-k)):
                    p = (i+u//(n-k), k+1+u//(n-i+1))
                    d[p] = d.get(p, 0)+1
                add(d)
    matrix = [tuple(int(i+j == n)-int(max(i,j) == n)
                    for j in range(1,n+1)) for i in range(1,n+1)]
    assert rank(matrix) == n
    assert all(sum(x*y for x,y in zip(sum(matrix, ()), a)) == 0 for a in rays)
    assert rank(rays) == n*n-1


def stopping():
    for k, weights in [(2,{'1':Q(1,2)}),
                       (3,{'1':Q(1,3),'11':Q(2,9),'12':Q(2,3),'112':Q(1,3),'121':Q(1,3)})]:
        levels, hit = simes(k)
        def walk(s, b, paid):
            m = tuple(s.count(str(i+1)) for i in range(k))
            if s:
                i = int(s[-1])-1
                w = b[i] if hit(m) else weights.get(s,0)
                assert 0 <= w <= b[i]
                b = b.copy()
                b[i] -= w
                paid += w * levels[i][m[i]]
            if hit(m):
                return paid
            return min(walk(s+str(i+1),b,paid) for i in range(min(k,len(set(s))+1)))
        assert walk('',[1]*k,0)==bellman(levels,hit)==G[k]
    check_four()


def finite_laws():
    for n in range(2,9):
        hierarchy(n)
    print('Antidiagonal normals and tight spans, n=2 through 8')
    for g,L,count in [((0,2),1,2),((0,3,6),2,8),((0,4,6,12),3,637)]:
        normals = facets(g,g,L)
        assert len(normals)==count
        if len(g)==3:
            assert (8,0,3,9,3,9,9,9,9,15) in normals
            p = [Q(v,6) for v in (1,0,1,0,2,0,1,0,1)]
            assert sum(x*y for x,y in zip(p,(0,3,9,3,9,9,9,9,15)))==Q(17,2)
            pts = list(product((3,2,1),repeat=2))
            def cumulative(i,j):
                return sum(w for (a,b),w in zip(pts,p) if a<=i and b<=j)
            for u,v in product((1,2),repeat=2):
                for i,j in product(range(1,u+1),range(1,v+1)):
                    assert cumulative(i,j)<=max(Q(i,u),Q(j,v))*cumulative(u,v)
            for t in (1,2):
                assert sum(w for (a,b),w in zip(pts,p)
                           if min(2*a,2*b,max(a,b))<=t)==Q(1 if t==1 else 5,6)<=Q(4*t,9)
        if len(g)==4:
            assert [sum(len(set(h[1:]))==n for h in normals) for n in range(2,10)]==[6,11,49,87,182,204,66,32]
            assert sum(h[1:]==tuple(h[1+i+4*j] for i,j in product(range(4),repeat=2))
                       for h in normals)==27


def bounds(x):
    return Q(x.a,D), Q(x.b,D)


def ilog(x):
    x = box(x)
    assert x.a>0
    return Box(ln_integer(x.a).a,ln_integer(x.b).b)-ln_integer(D)


def iexp(x):
    x = box(x)
    if x.inside(-5,5):
        return taylor(-x,80,False) if x.b<=0 else ONE/taylor(x,80,False)
    assert x.inside(-256,256)
    y = taylor(-x/64,80,False)
    for _ in range(6):
        y = y*y
    return y


def zero(expr):
    assert sp.simplify(expr) == 0, expr


def bh(bins):
    # Rank bin 0 = forced, K+1 = miss. Ties are included.
    return max((i for i, b in enumerate(sorted(bins), 1) if b <= i), default=0)


def rank_identities():
    # Coefficients of each arbitrary increment in (2), including T=0, N, ties.
    for k in range(1, 8):
        for times in combinations_with_replacement(range(6), k):
            t = times[::-1]
            for R in range(1, k+1):
                for n in range(1, 6):
                    c = (n <= t[0]) - sum(t[r] < n <= t[r-1] for r in range(1, R))
                    assert c == (n <= t[R-1])
        for out in combinations_with_replacement(range(1,k+2),k-1):
            forced = bh(out+(0,))
            assert 1 <= forced <= k
            for entry in range(1,k+2):
                R = bh(out+(entry,))
                assert (entry <= R) == (entry <= forced)
                if entry <= R:
                    assert R == forced
        for m in range(1, k+1):
            for u in combinations_with_replacement(range(1, k+2), m):
                G = max((Q(j, max(j, b)) for j, b in enumerate(u, 1)
                         if b <= j+k-m), default=Q(0))
                f = []
                for l in range(k-m+1):
                    r = bh(u+(0,)*l+(k+1,)*(k-m-l))
                    f.append(Q(r-l, r or 1))
                    if l:
                        assert f[l]*(l+1) >= f[l-1]*l
                assert max(f) == G <= f[-1]+sum(z/(l+2) for l, z in enumerate(f[:-1]))
    # Weighted overshoots, saturated thresholds and misses.
    for q in (Q(1, 80), Q(1, 4), Q(1, 2), Q(4, 5)):
        for path in product((0, 1, 3, 41, 100), repeat=3):
            M = (1,)+path
            times = [next((n for n, v in enumerate(M) if q*r*v >= 1), 3)
                     for r in range(1, 5)]
            for r, t in enumerate(times, 1):
                assert (t == 0) == (q*r >= 1)
                assert Q(int(q*r*max(M) >= 1), r) <= q*M[t]
    print("PASS forced ranks, (2) nested-time coefficients, weighted crossings, (3)-(5) finite rank checks")

    data = {}
    for A, B in product(range(2), repeat=2):
        w = Q(1 if B else 9, 20)
        m1, m2 = Q(1, 2)+A, 5*B+A
        data[A, B] = (w, m1, m2, 2*A, Q(1)/max(Q(1), m1, m2))
    for i in (1, 2, 3):
        assert sum(row[0]*row[i] for row in data.values()) == 1
        assert all(data[a, b][i] <= data[c, d][i] for a, b in data for c, d in data
                   if a <= c and b <= d)
    for a in (0, 1):
        assert sum(2*data[a,b][0]*data[a,b][2] for b in (0, 1)) == data[a,0][1]
    for cut, value in ((Q(1, 5), Q(1, 2)), (Q(2, 3), Q(10, 11))):
        atoms = [v for v in data.values() if v[-1] <= cut]
        assert sum(v[0] for v in atoms if v[3] == 2)/sum(v[0] for v in atoms) == value
    print("PASS two-look martingales and weak PRDS reversal 1/2 < 10/11")

    # Ideal scheduled K=4 case. JPW, cited Appendix C Example 1,
    # interpreting the delayed zero as the fourth (non-null) coordinate.
    alpha = sp.symbols("alpha")
    val = 0
    for u in product(range(1,6),repeat=3):
        misses = u.count(5)
        mass = (alpha/4)**(3-misses)*(1-alpha)**misses
        r1 = bh(u+(0,))
        val += mass*(1 if bh(u+(5,)) else sp.Rational(r1-1,r1))
    zero(val-3*alpha*(6-alpha)/16)
    assert val.subs(alpha,sp.Rational(1,20)) == sp.Rational(357,6400)
    print("PASS ideal K=4 stopped FDR 3*alpha*(6-alpha)/16 = 357/6400 at .05")

    for k, m, rounded in ((4, 3, 55086914), (200, 180, 133212266)):
        q = Q(1, 20*k)
        # Minimum bin via the number exactly in that bin and all others above.
        B = sum(sum(comb(m, j)*q**j*(1-r*q)**(m-j) for j in range(1, m+1))/r
                for r in range(1, k-m+2))
        assert round(10**9*B) == rounded
        if k == 4:
            assert B == Q(56409,1024000) and 15*B/16 == Q(169227,3276800) > Q(1, 20)
            print("PASS (6) K=4", B, "15B/16 =", 15*B/16, "> 1/20")
        else:
            print("PASS (6) K=200 rounded 0.133212266")
    assert Q(2,3)*(Q(1,2)+Q(1,2)*(1-Q(3,4)**2))+Q(1,3)*Q(3,8)+Q(5,12) == Q(49,48)
    print("PASS TGD B.4 49/48")


def graph_and_pilot():
    # Actual BH pair share, including all outside-only configurations.
    for k in range(2, 8):
        for out in combinations_with_replacement(range(1, k+2), k-2):
            s, t = bh(out+(0,k+1)), bh(out+(0,0))
            assert 1 <= s < t
            for x, y in product(range(1, k+2), repeat=2):
                r = bh(out+(x,y))
                share = Q((x <= r)+(y <= r), r or 1)
                assert share == (Q(2,t) if max(x,y) <= t else Q((x <= s)+(y <= s), s))
            # Sign of the two-coin interaction for the §3 true-neighbor example.
            for win in (1,2):
                z = k+1 if k == 2 else 3
                gain = lambda a, b: int(bh(out+(a,b)) > 0)
                delta = gain(1,win)-gain(2,win)-gain(1,z)+gain(2,z)
                assert delta <= 0
                if min(out, default=k+1) > k:
                    assert delta == -1
    q,s,t,C,A,B = sp.symbols("q s t C A B", positive=True)
    zero(2*C/t + (2*q*s-(s*C/t+A)-(s*C/t+B))/s - (2*q-(A+B)/s))
    # Signed masses of the two slopes, other private bins weighted by multinomials.
    for k in range(3, 8):
        alpha = Q(3,8)
        unit = alpha/k
        weights = {i: unit for i in range(1,k+1)}
        weights[k+1] = -alpha
        for z in (k,k+1):
            coeff = 0
            for rest in combinations_with_replacement(range(1,k+2), k-3):
                n = rest.count(k+1)
                p = unit**(k-3-n)*(1-alpha)**n*factorial(k-3)
                for count in Counter(rest).values():
                    p /= factorial(count)
                coeff += p*sum(weights[i]*weights[j] for i,j in product(weights, repeat=2)
                               if bh(rest+(z,i,j)) > 0)
            assert coeff == (alpha**(k-1)/k if z == k else 0)
    print("PASS negative interaction, conditional pair share and d_K, K<=7")

    h, a = sp.symbols("h a")
    xx, yy, zeta, threshold = sp.symbols("xx yy zeta threshold", positive=True)
    zero(xx*yy-xx**2/2-threshold-xx*(yy-xx/2-threshold/xx))
    zero(2*q*(sp.Rational(1,4)+zeta)-q/2-2*q*zeta)
    zero(q*(1-h)+q*a-q*(1+a-h))  # equation (8)
    # Signal need not be exactly in the cutoff rank. Enumerate ties and all upgrades.
    for n in range(1, 9):
        for j in range(n+1):
            for b in range(1, n+3):
                null = (1,)*j+(2,)*(n-j)
                R = bh(null+(b,))
                v = Q(sum(i <= R for i in null), R or 1)
                assert v == ((Q(1,2) if b <= 2 else j) if n == 1 else
                             1-Q(int(b <= n+1), n+1))
    zero(a/2+(1-a)*h - (h+(sp.Rational(1,2)-h)*a))
    print("PASS (7) rank split, one start and multiple starts")


def algebra():
    T,D,W,X,Z,A,d = sp.symbols("T D W X Z A d", real=True)
    # X,Z are unit noises at T+1,N. A is cumulative noise at N-1 divided by N-1.
    first = (D+W)/T*(-D**2-D+X)-(D+W)**2/(2*T**2)
    last = (d+A)*(d+Z)-(d+A)**2/2
    zero(first+D**3/T+D**2*((1+W)/T+1/(2*T**2))
         -D*((X-W)/T-W/T**2)-W*X/T+W**2/(2*T**2))
    zero(last-d**2/2-d*Z-A*Z+A**2/2)
    def lead(dsq):
        expr = sp.expand(first+last-d**2/2+dsq/2)
        zero(expr.coeff(D,3))
        return sp.factor(expr.coeff(D,2))
    fixed = lead(D**2*(2*D+2+1/T)/T)
    zero(fixed+W/T)
    print("PASS repaired d^2 = D^2(2D+2+1/T)/T, coefficient", fixed)

    rho = sp.symbols("rho", positive=True)
    u,v = sp.symbols("u v", real=True)
    p = 1/(1+rho)
    zero(p*(p-1)*(u*u+v*v)/2+p*p*rho*u*v+rho*p*p*(u-v)**2/2)
    zero(2*p-1-(1-rho)/(1+rho))
    m,b,n = sp.symbols("m b n", positive=True)
    # Replace 2p by 1+e, e>0. Cancel exact polynomial and exponential factors.
    e = sp.symbols("e", positive=True)
    zero(2*b*(2*b**2)**(-(1+e)/2)-2**((1-e)/2)*b**(-e))
    loss = m*(m-1)*((m+1)/(2*b))**(1+e)
    ratio = n*(m-1)*(m+1)**(1+e)*(2*b)**(-e)
    zero(sp.expand_power_base(loss/(m/(2*b*n))-ratio).expand())
    print("PASS Theorem 5 drift and loss ratios, exponential decay exponent (1-rho)/(1+rho)")

    x,t,c,sig,y,z = sp.symbols("x t c sigma Y z", positive=True)
    ell = 2*x+sp.log(1+t)
    H = sp.sqrt((1+t)*ell)
    dot = sp.diff(H,x)
    zero(sp.diff(H,t,2)+(ell**2+1)/(4*H**3))
    zero(sp.diff(sp.log(dot/t),t)-(1/(2*(1+t))-1/t-1/(2*(1+t)*ell)))
    logw = x-(H+v-c*y)**2/(2*sig**2*t)
    raw = -sp.diff(logw,x)
    zero(raw+1-dot*(H+v-c*y)/(sig**2*t))
    avg = sp.expand(raw.subs(y,c*(H+v)-sig*sp.sqrt(t)*z)).xreplace({c**2:1-sig**2})
    zero(avg-(1/t+dot*v/t+c/sig*sp.sqrt((1+t)/(t*ell))*z))
    # Gaussian exponent and boundary prefactor after t=e^u. Verify the z Jacobian.
    zero(x-H**2/(2*t)+ell/(2*t)+sp.log(1+t)/2)
    bracket = 2-t/(1+t)*(1+1/ell)
    zero(2*(H-t*sp.diff(H,t))/sp.sqrt(1+t)-sp.sqrt(ell)*bracket)
    zz = sp.sqrt(ell/t)
    zero(-zz*bracket/(t*sp.diff(zz,t))-2*(1+1/(1+t-1/zz**2)))
    scale = dot/sp.sqrt(t)
    zero(zz*(scale+1/(2*t**2*scale))-(sp.sqrt(1+t)+ell/(2*t*sp.sqrt(1+t)))/t)
    zero(bracket-(2+t-t/ell)/(1+t))
    print("PASS Theorem 4 log derivative, Gaussian regression, H'', f, z Jacobian")


def root(x):
    return box(x).sqrt()


def normal_cdf(x):
    if x.b <= -7*D:
        return Box(0,2*D//10**12)
    if x.a >= 7*D:
        return ONE-Box(0,2*D//10**12)
    return phi(x)


def simpson_weights(n):
    return [1]+[4 if i%2 else 2 for i in range(1,n)]+[1]


def pilots():
    # Whole-disk majorants and real tails. The h cutoff never straddles 7.
    assert 2*normalizer*iexp(Q(-25,2))/5 < Q(6,10**7)
    assert normalizer*iexp(Q(-49,2))/7 < Q(2,10**12)
    a,h = Q(86,100), Q(104,100)
    assert Q(1,4)+ilog(2000)*Q(2,25) < a and Q(9,2)/root(19) < h
    for y,lim in [(h,Q("1.72")),(a,Q("1.51"))]:
        assert 1+normalizer*y*iexp(y*y/2) < lim
    assert normalizer*iexp(Q(1,8)) < Q(".46")
    assert Q(".046")*max(Q("1.72")+Q("2.22")*Q("1.51"),1+Q("1.51")/3) < 1
    err = Q(10*factorial(4)*2**4,180*32**4)
    assert factorial(4)*2**4 == 384
    print("PASS (7) disk, Mills and Simpson error",err)
    for k,r,lo,hi in [(20,9,5159,5164),(50,5,5079,5084),(200,5,5140,5145),(200,9,5350,5355)]:
        m,p = k-1,Q(1,10*k)
        w = [(1-p)**m]
        for j in range(1,5):
            w.append(w[-1]*p*(m+1-j)/(j*(1-p)))
        tail = sum(comb(m,j)*p**j*(1-p)**(m-j) for j in range(5,m+1))
        assert sum(w)+tail == 1 and 1-w[0] < Q(1,10)
        logs = [ilog(Q(20*k,j)) for j in range(2,6)]
        slope = r/root(100-r*r)
        acc = box(0)
        for j,wt in enumerate(simpson_weights(320)):
            z = Q(j-160,32)
            x = z+8
            assert abs(z)*slope < Q("6.99") or abs(z)*slope > Q("7.01")
            H = normal_cdf(slope*z)
            # A_r is the success probability at rank r. Charge n/(n+1)
            # on success and one on a miss when n>=2.
            P = [normal_cdf(logs[0]/8-z/2-u/x) for u in logs]
            g = w[1]*(H*(1-P[0])+P[0]/2)
            for n in range(2,5):
                g += w[n]*(1-P[n-1]+P[n-1]*n/(n+1))
            acc += wt*normalizer*iexp(-z*z/2)*g
        value = acc/96+Box(-box(err).b,box(err+tail+Q(6,10**7)).b)
        assert Q(lo,100000) < value < Q(hi,100000)
        print(f"PASS pilot K={k} rho=.{r}", value.show(), "binomial tail",box(tail).show(12))



def budget():
    # Build the cover backwards, then test the final dot products individually.
    scale = 10**12
    H = [(ln_integer(100*(4+i))*(4+i)/4).sqrt() for i in range(81)]
    def cell(x):
        assert x.a > 0 and x.a*scale//D == x.b*scale//D
        return x.a*scale//D
    L = {(i,j):cell(normal_cdf((H[i]-H[j])*2/root(j-i))) for j in range(1,81) for i in range(j)}
    cost = {j:1+cell(2*normal_cdf(-2*H[j]/root(j))) for j in range(1,81)}
    w = {}
    for i in range(79,-1,-1):
        need = scale**2-sum(L[i,j]*w[j] for j in range(i+2,81))
        w[i+1] = max(0,ceil(Q(need,L[i,i+1])))
    slack = [sum(w[j]*L[i,j] for j in range(i+1,81))-scale**2 for i in range(80)]
    total = Q(20*sum(cost[j]*w[j] for j in w),scale**2)
    assert min(slack) == 8320971719
    assert total == Q(3744083810985952836097,6250000000000000000000)
    assert total < Q(".5990534098") < Q(".59905341")
    print("PASS (10) 80 cells, min integer slack",min(slack),"20*cost",total,box(total).show(20))
    for k,b in zip(KS,('.03993691','.04492903','.04820550')):
        assert total/(20*G[k])<Q(b)
        print('  All PSD, K',k,'using d =',G[k],'P(.05) <',b)
    d = Q(20,39)*Q(3,5)
    glob = 2*d*Q(5,4)+25*d*d/20
    assert glob < Q(".89")
    B = 1+8*(1-1/root(root(10)))
    B8 = 1+8*(1-1/root(root(root(20))))
    assert B < Q("4.504") and B8 < Q("3.51")
    charge = lambda x: 2*d*(1+9*d*x/20)
    assert charge(Q("4.504")) < 1 and charge(Q("3.51")) < Q(".92")
    crit = root(Q(21,20)*ilog(21*500**2))
    margin = Q(".43")
    assert crit < Q("4.04") and root(20)-Q("4.04") > margin
    assert Q(1,2)-margin*normalizer*iexp(-margin**2/2) < Q(".35")
    # All conditional miss probabilities for <=7 hits across 6 blocks.
    for hits in combinations_with_replacement(range(8),6):
        if sum(hits) <= 7:
            p = Q(1)
            for j in hits:
                p *= Q(10-j,10)
            assert p >= Q(".3")
    exceptional = Q(".35")**6/Q(".3")
    stopped = Q(".92")+exceptional*sum(Q(1,j) for j in range(1,201))
    assert stopped < Q(".95602") < Q(".9561")
    print("PASS (9) factor",box(glob).show(),"(11) brackets",B.show(),B8.show())
    print("PASS blocks normalized charges",charge(B).show(),charge(B8).show(),
          "stopped critical",crit.show(),"exception <=",box(exceptional).show(),"total",box(stopped).show())


def variation():
    D = ilog(200)
    # Uniform bounds on each complex disk, using arctan(u)<=u, cos(v)>=1-v^2/2.
    a = Q("4.9")
    assert 2*ilog(20)-1 > a
    assert 1-(Q(1,2)+1/a)**2/2 > Q(3,4)
    assert normalizer*(3+1/a) < Q("1.3")
    # Upper bound on sup w^(j/2) iexp(-3w/8).
    def major(j):
        z = 4*j/(3*iexp(1))
        return root(z) if j == 1 else (z if j == 2 else z*root(z) if j == 3 else z*z)
    fmax = Q("1.3")*major(1)
    fvmax = Q("1.3")*(normalizer*(major(1)/root(a)+major(2)/a+major(4)/(2*a))+major(3)/(2*a))
    assert fmax < 4 and fvmax < 4 and factorial(4)*16*4 == 1536
    # On t<.1 both integrands <= 4 y^2 iexp(-y/2), |du|<=2|dy|/y.
    assert 20*ilog(20) > 59
    tail = (1+D)*16*61*iexp(Q(-59,2))
    assert tail < Q(1,10**8)
    print("PASS (13) disk maxima <=",fmax.show(),fvmax.show(),"derivative <=1536, tail <=",tail.show(14))

    n = 128
    h = D/n
    w = simpson_weights(n)
    s1 = s2 = box(0)
    g = iexp(h)
    t = box(Q(1,10))
    # Use the expanded fV, cancelling sqrt(y) factors analytically.
    for j in range(n+1):
        a1 = root(1+t)
        ell0 = ilog(400*(1+t))
        for i in range(n+1):
            ell = ell0+2*i*h
            base = normalizer*iexp(-ell/(2*t))*(2+t-t/ell)/(1+t)
            f = base*root(ell/t)
            fv = (f/2+base*normalizer*(a1+ell/(2*t*a1)))/t
            s2 += fv*(w[i]*w[j])
            if i == n:
                s1 += f*w[j]
        t = t*g
    end, var = s1*h/3, s2*h*h/9
    err = 1536*h*h*h*h*(D+2*D*D)/180 + Q(1,10**8)
    bound = end+var+err
    assert Q(".360092759799") < end < Q(".360092759800")
    assert Q(".625795334605") < var < Q(".625795334606")
    assert err < Q(".001539229845") and bound < Q(".987427324250") < Q(".987428")
    print("PASS (13) 128x128 end",end.show(12),"variation",var.show(12))
    print("PASS Simpson plus tail",err.show(12),"upper expression",bound.show(12),"< 0.987428")


@cache
def normal_terms(u,n):
    # Fix the abscissa, then verify its marginal error directly.
    a = quantile(u)
    m = (a.a+a.b)//2
    z = Box(m,m)
    assert z.inside(-2,2) and phi(z).inside(u-Q(1,10**27),u+Q(1,10**27))
    g,h = ONE,Z
    terms = []
    for j in range(1,n+1):
        terms.append(g)
        h,g = g,(z*g-box(j-1).sqrt()*h)/box(j).sqrt()
    return normalizer*iexp(-z*z/2),terms


def gauss(u,v,rho):
    n = 3200 if abs(rho)==Q(99,100) else 220
    a,h = normal_terms(u,n)
    b,k = normal_terms(v,n)
    r = box(rho)
    total = Z
    for j in range(n,0,-1):
        total = r*(total+h[j-1]*k[j-1]/j)
    error = ceil(D*(abs(rho)**(n+1)/4+Q(4,10**27)))
    return box(u*v)+a*b*total+Box(-error,error)


@cache
def cdf(name, t, u, v):
    if u > v:
        return cdf(name,t,v,u)
    if u == 0 or v == 1:
        return u,u
    if name == 'FGM':
        z = u*v*(1+t*(1-u)*(1-v))
        return z,z
    if name == 'AMH':
        z = u*v/(1-t*(1-u)*(1-v))
        return z,z
    if name == 'Clayton' and t == 1:
        z = 1/(1/u+1/v-1)
        return z,z
    if name == 'survival' and t == 1:
        z = u+v-1+1/(1/(1-u)+1/(1-v)-1)
        return z,z
    x,y = box(u),box(v)
    if name=='Gaussian':
        z = gauss(u,v,t)
    if name=='Frank':
        a = box(-t)
        z = ilog(1+(iexp(a*x)-1)*(iexp(a*y)-1)/(iexp(a)-1))/a if t<0 else (
            -ilog(1-(iexp(a*x)-1)*(iexp(a*y)-1)/(1-iexp(a)))/(-a))
    if name=='Gumbel':
        z = iexp(-(ilog(x)*ilog(x)+ilog(y)*ilog(y)).sqrt())
    if name=='Clayton':
        assert t==Q(1,2)
        p = ONE/x.sqrt()+ONE/y.sqrt()-1
        z = ONE/(p*p)
    if name=='MO':
        z = x*y.sqrt()
    return bounds(z)


def cells(name, t, m):
    C = {(i,j):cdf(name,t,Q(i,m),Q(j,m)) for i,j in product(range(m+1),repeat=2)}
    out = {}
    for i,j in product(range(1,m+1),repeat=2):
        out[m-i,m-j] = tuple(C[i,j][s] + C[i-1,j-1][s]
                            - C[i-1,j][1-s] - C[i,j-1][1-s] for s in range(2))
    return C,out


def separation(C,m):
    # Thirds inequality at m=3, and its two-cut extension.
    return max((C[i,i][0] - i*(2*C[1,i][1]-C[1,1][0]), i)
               for i in range(2,m))


@cache
def equations(m, turns):
    # Saturated word LP, prefix ratios, averaged with transposes.
    words = ['']
    def extend(p, left):
        words.append(p)
        for a in 'xy':
            k = int(p[-1]!=a)
            if k <= left and p.count(a)<m-1:
                extend(p+a, left-k)
    extend('x',turns)
    cells = list(combinations(range(m),2)) + [(j,j) for j in range(m)]
    groups = {ij:{} for ij in cells}
    eq = {}
    for i,w in enumerate(words):
        groups[tuple(sorted((w.count('x'),w.count('y'))))][i] = 1
        for j,a in enumerate(w,1):
            p = w[:j]
            n = m-p.count(a)
            if n>1:
                eq.setdefault(p,{})[i] = 1 if a in w[j:] else 1-n
    # The first-hit probability in one coordinate fixes the only free margin.
    root = {i: int('x' in w)+int('y' in w) for i,w in enumerate(words) if w}
    balance = list(eq.values()) + [root,dict.fromkeys(range(len(words)),1)]
    rows = list(eq.values()) + list(groups.values())
    triples = [(i,j,v) for i,row in enumerate(rows) for j,v in row.items()]
    n = len(words)
    for i,(a,b) in enumerate(cells,len(eq)):
        triples.append((i,n,1 if a==b else 2))
    i,j,z = zip(*triples)
    A = coo_matrix((z,(i,j)),shape=(len(rows),n+1)).tocsr()
    return n, groups, balance, A


def exact_balance(m, balance, z):
    # Eliminate homogeneous constraints bottom up on the proposed support.
    w = {j:Q(float(a)) for j,a in enumerate(z) if a>1e-14}
    rhs = [Q(0)]*(len(balance)-2)+[Q(2*(m-1),m),Q(1)]
    piv = {}
    for index in list(reversed(range(len(balance)-2)))+[-2,-1]:
        row = {j:Q(a) for j,a in balance[index].items() if j in w}
        b = rhs[index]
        while row:
            j = min(row)
            if j not in piv:
                d = row.pop(j)
                piv[j] = b/d,{k:a/d for k,a in row.items()}
                break
            c,rest = piv[j]
            d = row.pop(j)
            b -= d*c
            for k,a in rest.items():
                row[k] = row.get(k,0)-d*a
                if row[k]==0:
                    del row[k]
        else:
            assert b==0
    for j in sorted(piv,reverse=True):
        c,row = piv[j]
        w[j] = c-sum(a*w[k] for k,a in row.items())
    assert min(w.values())>=0
    for row,b in zip(balance,rhs):
        assert sum(a*w[j] for j,a in row.items() if j in w)==b
    return w


def primal(m, box, turns):
    n,G,E,A = equations(m,turns)
    b = [0.]*(len(E)-2)+[float(sum(box[i,j])/2)*(1+(i!=j)) for i,j in G]
    # The last variable is independent mass per cell.
    r = linprog([0.]*n+[-1.],A_eq=A,b_eq=b,method='highs-ds',
                options={'primal_feasibility_tolerance':1e-10,
                         'dual_feasibility_tolerance':1e-10})
    assert r.success, r.message
    d = Q(float(r.x[n]))*m*m
    assert 0 < d < 1
    w = exact_balance(m,E,r.x[:n]/(1-float(d)))
    worst = 0
    for (i,j),group in G.items():
        p = sum((w.get(k,0) for k in group),Q(0))/(1+(i!=j))
        for q in box[i,j]:
            worst = max(worst,abs((q-(1-d)*p)*m*m/d-1))
    # All exact residual cell densities fit the one-switch lemma.
    assert 2*m*worst < 1, float(worst)
    return float(d)


# Frank continuum certificates in the tensor Bernstein basis.
def frank_series(m, N, B):
    b,z,w,r,x,y = sp.symbols('b z w r x y')  # r,x,y stand for exp(b), exp(z), exp(w)
    T = r-1+(x-1)*(y-1)
    H = z*x*(r-1)-(x-1)*T
    def D(f):
        return sum(i*(f.diff(i)+j*f.diff(j)) for i,j in ((b,r),(z,x),(w,y)))
    C = 20*y*H if m==2 else y*((20-13*w)*H*T-13*D(H)*T+26*H*D(T))
    # Coefficients in b,z,w with factorials absorbed. Use Python integers.
    idx = np.indices((N+1,)*3)
    total = idx.sum(axis=0)
    a,d = B.numerator, B.denominator
    scale = factorial(N)*d**(N-m)
    def expand(form,h):
        arr = np.zeros(total.shape,dtype=object)
        err = Q(0)
        for (p,q,t,f,g,l),c in sp.Poly(form,b,z,w,r,x,y).terms():
            rem = N+1-p-q-t
            power = f+g+l
            # Sum absolute values of all omitted monomials on the box.
            assert B*power < rem+1
            err += abs(int(c))*B**(N+1-m)*Q(power**rem,factorial(rem))/(1-B*power/(rem+1))
            def seq(s,j):
                return np.array([0]*s+[j**i*factorial(i+s)//factorial(i)
                                      for i in range(N+1-s)], dtype=object)
            outer = np.multiply.outer
            arr += int(c)*outer(outer(seq(p,f),seq(q,g)),seq(t,l))
        assert err < (Q(1,10**9) if m==2 else Q(1,50000))
        # Substitute z=bu,w=bv. Divide by b^m u^h, then rescale b to B*beta.
        assert not arr[(total<=N)&((idx[1]<h)|(total<m))].any()
        out = np.zeros_like(arr) if m==3 else np.zeros_like(arr[0])
        for i,j,k in zip(*np.nonzero(arr*(total<=N))):
            i,j,k = int(i),int(j),int(k)
            s = i+j+k
            den = factorial(i)*factorial(j)*factorial(k)
            value = arr[i,j,k]*(factorial(N)//den)*a**(s-m)*d**(N-s)
            if m==3:
                out[s-m,j-h,k] = value
            else:
                out[j-h,k] += value
        return out
    return expand(20*T**m,0), expand(C,2), scale


@cache
def bernstein(n,l,r,d):
    # Power to degree n Bernstein coefficients on [l/d,r/d], common denominator.
    z = lcm(*(comb(n,i) for i in range(n+1)))
    mat = np.array([[sum(comb(i,h)*(z//comb(n,h))*comb(j,h)*l**(j-h)*(r-l)**h
                         for h in range(min(i,j)+1))*d**(n-j)
                     for j in range(n+1)] for i in range(n+1)],dtype=object)
    return mat,z*d**n


def convert(a,axis,interval=(0,1,1)):
    mat,den = bernstein(a.shape[axis]-1,*interval)
    return np.moveaxis(np.tensordot(mat,a,axes=(1,axis)),0,axis),den


def frank():
    A,C,scale = frank_series(2,42,Q(5,2))
    u,v = sp.symbols('u v')
    B = lambda i,x:comb(5,i)*x**i*(1-x)**(5-i)
    nums = iter([67,-425,272,517,-913,-744,-1925,-1776,100,-402])
    skew = sum(next(nums)*(B(i,u)*B(j,v)-B(j,u)*B(i,v)) for i in range(5) for j in range(i))
    L = sp.diff(v*skew,u,v)
    q = sum(x*B(i,u) for i,x in enumerate([974,2888,2899,5188,4567,10000]))
    for p,sign,shift in ((q+u*L,1,1),(q.diff(u)-L,-1,0)):
        a = np.zeros((49,49),dtype=object)
        terms = sp.Poly(p,u,v).terms()
        assert sum(abs(int(x)) for ij,x in terms)+10000 < 10**9
        for (i,j),x in terms:
            a[i:i+43,j:j+43] += A*int(x)
        a[shift:shift+43,:43] += sign*10000*C
        t,d = convert(a,0)
        for l in (0,1):
            vals,e = convert(t,1,(l,l+1,2))
            assert vals.min() > 10000*scale*d*e
    print('Frank 5/2 skew: 4 Bernstein arrays, degree 48, scaled margin > 10000 before tail < 1')

    A,C,scale = frank_series(3,62,Q(17,5))
    for axis in (0,2):
        A,d = convert(A,axis)
        C,_ = convert(C,axis)
        scale *= d
    assert not A[:,-1,:].any() and not C[:,-1,:].any()
    for l,r,c,t in ((0,1,3,145),(1,5,9,85),(5,10,3,97)):
        # q=(c+t*u)/100. Multiply both tests by 100.
        first = c*A+np.roll(t*A+100*C,1,axis=1)
        second = t*A-100*C
        for a in (first,second):
            vals,d = convert(a,1,(l,r,10))
            assert vals.min() > 50*scale*d
    print('Frank tangent [0,17/5]: 6 Bernstein arrays, degree 62, scaled margin > 50 before tail < 1/100')
    b=Q(327,100)
    def R(i,j):
        u,v=Q(i,16),Q(j,16)
        if not u*v:
            s=box(u+v)
            return bounds((iexp(box(b)*s)-1)/(s*(iexp(box(b))-1)))
        l,h=cdf('Frank',-b,u,v)
        return l/(u*v),h/(u*v)
    path=[11,11,10,9,9,8,7,6,5,3,2,0,0,0,0,0]
    assert path==sorted(path,reverse=True)
    lower=sum(R(i,j+1)[0]-R(i,j)[1] for j,i in enumerate(path))
    assert lower>Q(10012,10000)
    upper=sum(R(i,j+1)[1]-R(i,j)[0] for j,i in enumerate(path))
    assert Q('1.001247899') < lower <= upper < Q('1.001247901')
    b=box(Q(17,5))
    e=iexp(b/2)
    p=ilog(2*e/(1+e))
    assert ((e+1)*p-b).a>0 and (e*p).a>D
    print('  staircase at 3.27 in (1.001247899, 1.001247901), half-square above 3.4 OK')


def grids():
    print('Saturated LP on exact cut probabilities, m = 4 6 8 10')
    print('  IN = certified witness with independent reserve, OUT = positive dual excess at i/m')
    for name,t in [('FGM',-1),('FGM',1),('AMH',-1),('AMH',Q(1,2)),
                   ('Clayton',1),('Clayton',Q(1,2)),('survival',1),('Frank',5),
                   ('Frank',-1),('Frank',-3),('Gumbel',2),('MO',Q(1,2)),
                   ('Gaussian',Q(3,4)),('Frank',-5),('Gaussian',Q(-3,4)),
                   ('Gaussian',Q(-99,100))]:
        line=[]
        for m in [4,6,8,10]:
            C,box=cells(name,t,m)
            gap,i=separation(C,m)
            if name in ('Gaussian','Frank') and (t==-5 or -1<t<0):
                assert gap>0
                line.append(f'OUT {float(gap):.7f}@{i}')
            else:
                assert gap<=0
                turns=5 if name=='MO' and m>=8 else 4 if m==10 and name in ('Clayton','Gaussian') else 3
                d=primal(m,box,turns)
                line.append(f'IN {d:.7f}')
        print(f'  {name}({t})',*line)
    print('Thirds, signed excesses for the facet, uncorrected Simes and 4/3 Simes at level 2/3')
    signed = iter([(-36426,140486,-81736), (-7518,157695,-64528),
                   (77693,204574,-17648), (251222,292278,70055)])
    for t in (Q(-3,4),Q(-4,5),Q(-9,10),Q(-99,100)):
        C,_=cells('Gaussian',t,3)
        gap=separation(C,3)[0]
        diff=C[2,2][0]-2*C[1,2][1]
        width=sum(h-l for l,h in C.values())*5
        for x,sign in [(gap,t<=Q(-9,10)),(diff,True),(diff-Q(2,9),t<Q(-9,10))]:
            assert (x>0 if sign else x+width<0)
        vals=(gap,diff,diff-Q(2,9))
        assert all(round(z*10**6)==round((z+width)*10**6)==target
                   for z,target in zip(vals,next(signed)))
        print(' ',str(t),*(f'{float(z):+.6f}' for z in vals))


def diagnostics():
    h=lambda z: (1+z)/(1+101*z)
    assert 2*h(Q(1,10))==Q(22,111)<Q(101,201)==h(Q(1,100))
    print('  two-rate frailty fails radial test: 22/111 < 101/201')
    # Equal-rate MO at squared rational thresholds. C(x,v)=x sqrt(v) for x<=v.
    for a,b,d in combinations([Q(i,10) for i in range(1,11)],3):
        x,u,v=a*a,b*b,d*d
        def mo(z,w,root):
            assert root**2==w and z<=w
            return z*root,z/(2*root)
        assert mo(x,u,b)[0]==(x/u)*mo(u,u,b)[0]
        assert mo(x,v,d)[1]==(x/u)*mo(u,v,d)[1]
    print('  MO equal clocks (N) PASS')


def transport():
    # Replay the trials for the two-coordinate construction, including the residual state distribution.
    m=4
    X=[Q(i,m) for i in range(m+1)]
    for name in ('Clayton','survival'):
        def C(i,v):
            return cdf(name,1,X[i],v)[0]
        def states(v):
            l=[Q(0)]+[m*(C(i,v)-C(i-1,v))/v for i in range(1,m+1)]+[Q(0)]
            h=[X[i]*(l[i]-l[i+1]) for i in range(m+1)]
            assert min(h)>=0 and sum(h)==1
            return h
        v=Q(3,4)
        h=states(v)
        assert sum(v*h[j]/X[j] for j in range(1,m+1))<=1
        for k in range(11,3,-1):
            w=Q(k,16)
            delta=(v-w)/v
            N=[(C(i,v)-C(i,w))/(v-w) for i in range(m+1)]
            g=[Q(0),Q(1)]
            for i in range(1,m):
                B=N[i]-sum(h[:i+1])
                assert B>0
                g.append((N[i+1]-N[i])*sum(g)/B)
            assert g==sorted(g)
            alive=[Q(0)]*(m+1)
            dead=[Q(0)]*(m+1)
            for j in range(1,m+1):
                G=sum(g[:j+1])/m
                fail=trial=Q(0)
                for i in range(1,j+1):
                    prob=delta*X[j]*(g[i]-g[i-1])/G
                    trial+=prob
                    alive[i-1]+=h[j]*prob*X[i-1]/X[j]
                    for r in range(i,j+1):
                        dead[r]+=h[j]*prob/j
                        fail+=prob/j
                assert trial<=1 and fail==delta
                alive[j]+=h[j]*(1-trial)
            assert [sum(dead[:i+1]) for i in range(m+1)]==[delta*z for z in N]
            h=states(w)
            assert alive==[(1-delta)*z for z in h]
            v=w
    print('Exact transport replay, Clayton(1) and survival Clayton(1) PASS')


def two_steps():
    # Integrate in t=x/h1. The two analytic branches on |t|<=2 are bounded
    # by 20 exp(72); the omitted powers start at degree 180.
    assert 20*iexp(72) < 2**110
    for j, target in ((20,9317691),(5,224657202),(2,1240396824)):
        l1 = ilog(j)+ONE/2
        h = l1+ilog(2)
        h2 = h+ONE/2
        assert h < Q('4.2')
        n = 180
        def density(y,slope):
            d = [normalizer*iexp(-y*y/2)]
            b,c = -slope*y,-slope*slope
            for k in range(1,n):
                d.append((b*d[-1]+(c*d[-2] if k>1 else Z))/k)
            return d
        def cdf(y,slope):
            return [phi(y)]+[slope*f/k for k,f in enumerate(density(y,slope)[:-1],1)]
        d = density(Z,h)
        common = cdf(-h2,h)
        def integral(a,lo,hi):
            p = [x+y for x,y in zip(common,cdf(-a,-h))]
            def primitive(t):
                r = Z
                for k in reversed(range(n)):
                    r = t*(r+sum((d[i]*p[k-i] for i in range(k+1)),Z)/(k+1))
                return r
            return primitive(hi)-primitive(lo)
        t = l1/h
        tail = box(Q(2**110,2**179))
        result = 2*(phi(-h)+h*(integral(h2,Z,t)+integral(l1+ONE/2,t,ONE)+Box(-tail.b,tail.b)))
        print('PASS two-step opposite streams, alpha=1/'+str(j),result.show(16))
        assert result.inside(Q(2*target-1,2*10**10),Q(2*target+1,2*10**10))


# Numerical experiments, reported separately from the proofs.
def marginal(c, n, b, m):
    # Killed Gaussian walk on the positive half-line after folding by symmetry.
    u, w = roots_legendre(m)
    x, mass, p = np.zeros(1), np.ones(1), 0.
    for j in range(1, n+1):
        h = sqrt((c+j)*(2*log(b)+log(1+j/c)))
        p += mass@(ndtr(-h+x)+ndtr(-h-x))
        y = (u+1)*h/2
        pdf = np.exp(-.5*(y[:, None]-x)**2)+np.exp(-.5*(y[:, None]+x)**2)
        mass = pdf@mass*(w*h/(2*sqrt(2*math_pi)))
        x = y
    return p


def independent(p):
    k = len(p)-1
    return sum(np.prod(p[list(h)]) for h in product(range(k+1), repeat=k)
               if reject(tuple(j+1 for j in h)))


def quadrature():
    print('DETERMINISTIC QUADRATURE (numerical, no violation)')
    baseline = {}
    for n, c in [(2, 1), (3, 2), (5, 5), (256, 5)]:
        thresholds = sorted({20*k/j for k in KS for j in range(1, k+1)})
        small, large = (48, 80) if n < 10 else (140, 180)
        prob = {b: marginal(c, n, b, large) for b in thresholds}
        assert max(abs(prob[b]-marginal(c, n, b, small)) for b in thresholds) < 1e-11
        for k in KS:
            p = np.diff([0]+[prob[20*k/j] for j in range(1, k+1)]+[1])
            p0 = independent(p)
            assert max(p0, prob[20]) < .05
            if n == 256:
                assert round(p0,8) == {2:.02584525, 3:.02519504, 4:.02475868}[k]
                assert round(prob[20],8) == .02706830
            print(f'  M3 K={k} c0={c} N={n} rho=0 P={p0:.12g} |rank-one| P={prob[20]:.12g}')
            baseline[k] = (p0, prob[20])
    return baseline


def estimate(sigma, n, c0, seed, a):
    # Half the sampling density tilts to the lowest boundary, half to the highest.
    k = len(sigma)
    t = np.arange(1,n+1,dtype=float)
    beta = np.array([.14,.25,.4,.18])[:k]
    d, u = np.linalg.eigh(sigma)
    assert d[0] > -1e-12
    L = u * np.sqrt(np.maximum(d,0))
    low = log(1/a)
    high = log(k/a)
    levels = np.log(k/a / np.arange(1,k+1))
    if c0:
        linear = 1/(2*(c0+t))
        offset = .5*np.log1p(t/c0)
    rng = np.random.default_rng(seed)
    draws = []
    batch = 256
    rows = np.arange(batch)
    for _ in range(32):
        i = rng.integers(k, size=batch)
        target = np.where(rng.integers(2,size=batch), low, high)
        noise = L @ rng.standard_normal((batch,k,n)).cumsum(axis=-1)
        drift = rng.normal(size=batch)/sqrt(c0) if c0 else beta[i]
        trial = noise[rows,i,:] + drift[:,None]*t
        tilted = (trial**2*linear-offset if c0 else
                  trial*drift[:,None] - .5*drift[:,None]**2*t)
        hit = tilted >= target[:,None]
        stop = np.where(hit.any(1),hit.argmax(1)+1,n)
        shift = drift[:,None]*np.minimum(t,stop[:,None])
        noise += sigma[i,:,None]*shift[:,None,:]
        values = (noise**2*linear-offset if c0 else
                  noise*beta[:,None] - .5*beta[:,None]**2*t)
        v = values.max(2)
        event = (np.sort(v)[:,::-1] >= levels).any(1)
        density = 0.
        for b in (low,high):
            s = np.where(v >= b, (values>=b).argmax(2), n-1)
            stopped = np.take_along_axis(values,s[:,:,None],axis=2)[:,:,0]
            density += .5*np.exp(stopped).mean(1)
        draws.append(event/density)
    obs = np.concatenate(draws)
    assert max(obs) <= k*a + 1e-12
    return obs.mean(), obs.std(ddof=1)/sqrt(len(obs))


def matrices(k):
    edge = -1/(k-1)
    grid = sorted({edge, edge+.01, .9999, .99} |
                  {j/20 for j in range(-20, 21) if j/20 >= edge})
    for r in grid:
        yield f'eq({r:.6g})', (1-r)*np.eye(k)+r
    if k == 3:
        # Upper triangular triples, plus the two additional asymmetric examples.
        triples = combinations_with_replacement([-.9, -.6, -.3, 0., .3, .6, .9], 3)
        for x, y, z in [(.9, .9, .62), (.8, .8, .3), *triples]:
            if 1+2*x*y*z-x*x-y*y-z*z >= -1e-14 and x != z:
                yield f'({x},{y},{z})', np.array([[1,x,y],[x,1,z],[y,z,1]])
    if k == 4:
        for vec in ([.99,.9,.6,.1], [.95,.8,-.7,.4], [-1,1,1,1]):
            v = np.array(vec, dtype=float)
            yield f'factor{vec}', np.outer(v,v)+np.diag(1-v*v)
        for j in range(1, 7):
            t = np.array([0., .2, .6, 1.])*j
            yield f'cosine{j}', np.cos(t[:,None]-t)


def scan(baseline):
    print('IMPORTANCE SAMPLING  stopped-mixture IS, 8192 paths per row')
    print('  M2 constant beta=(.14,.25,.40,.18) truncated to K. M3 Robbins. U=one-sided Hoeffding upper bound.')
    print('  Model K N c0 a matrix     P_hat SE U')
    results = []

    def run(s, label, n, c, a=.05):
        k = len(s)
        p, se = estimate(s, n, c, 261226661+len(results), a)
        u = p+k*a*sqrt(64/(2*8192))
        assert u < a
        print(f'  M{3 if c else 2} {k} {n} {c or "-"} {a:g} {label}  '
              f'{p:.7f} {se:.7f} {u:.7f}')
        results.append((p/a, u/a, k, label, n, c, a))
        if n == 256 and c == 5 and a == .05 and label in ('eq(0)', 'eq(1)'):
            assert abs(p-baseline[k][label == 'eq(1)']) < 6*se

    for k in KS:
        for label, s in matrices(k):
            run(s, label, 160, 0)
            run(s, label, 256, 5)
            if label in ('eq(0.5)', 'eq(0.9)', 'eq(0.99)', 'eq(0.9999)',
                         'eq(-0.49)', 'eq(-0.45)', 'eq(-0.99)', 'eq(-0.5)',
                         '(0.9,0.9,0.62)', '(0.8,0.8,0.3)', 'cosine3'):
                for c in (1, 2):
                    run(s, label, 256, c)
                for a in (.2, .5):
                    run(s, label, 256, 5, a)
            if label in ('eq(0)', 'eq(0.5)', 'eq(0.9)'):
                run(s, label, 2000, 100)
        pairs = np.eye(k)
        for j in range(1, k, 2):
            pairs[j-1,j] = pairs[j,j-1] = -.9
        run(pairs, 'pairs(-.9)', 2000, 100)
    assert len(results) == 422
    assert f'{max(x[0] for x in results):.6f}' == '0.685011'
    assert f'{max(x[1] for x in results):.6f}' == '0.935011'
    print(f'  {len(results)} rows. Max P_hat/a={max(x[0] for x in results):.6f} '
          f'max U/a={max(x[1] for x in results):.6f} (ideal-draw joint error < 6.78e-26 < 1.61e-25).')


def simulations():
    # Stationary plug-in simulation. Reuse the specified random sample, recompute
    # raw log gains and BH counts, then do the FDP moments exactly from counts.
    rng = np.random.default_rng(416297)
    ref = [(14667,1097),(13174,595),(8083,817),(10229,717)]
    levels = np.log(1000/np.arange(1,51))
    for rho in (0.5,0.9):
        hist = {50:Counter(),40:Counter()}
        for _ in range(60):
            noise = rng.normal(size=(200,50,500))*np.sqrt(1-rho)
            noise += rng.normal(size=(200,1,500))*np.sqrt(rho)
            for m in (50,40):
                # Under the second configuration only the last ten scores change.
                X = noise if m == 50 else noise[:,40:]+0.15
                beta = np.maximum(X[:,:,:-1].cumsum(2),0)/np.arange(1,500)
                gains = beta*X[:,:,1:]-beta**2/2
                peak = gains.cumsum(2).max(2)
                if m == 50:
                    scores = peak
                else:
                    scores[:,40:] = peak
                # Count qualifying p-values separately at every rank.
                passed = scores[:,:,None] >= levels
                rank = (passed.sum(1) >= np.arange(1,51))
                R = (rank*np.arange(1,51)).max(1)
                for i,r in enumerate(R):
                    if r:
                        hist[m][Q(int(passed[i,:m,r-1].sum()),int(r))] += 1
                    else:
                        hist[m][Q(0)] += 1
        for m,counts in hist.items():
            n = sum(counts.values())
            assert n == 12000
            mu = sum(k*v for k,v in counts.items())/n
            se2 = sum((k-mu)**2*v for k,v in counts.items())/(n*(n-1))
            a,b = ref.pop(0)
            assert round(mu*10**6) == a and (2*b-1)**2 < 4*se2*10**12 < (2*b+1)**2
            print(f"PASS simulation replay only rho={rho} m={m} mean/SE in millionths {a}/{b}")


def main():
    rank_identities()
    graph_and_pilot()
    algebra()
    fixed()
    two_steps()
    pilots()
    budget()
    variation()
    stopping()
    adapted()
    slot_bounds()
    b4(Q(1,20),'0.99971814914',[('.03434879','.03434880'),('.0504190398','.0504190399')])
    b4(Q(3,8),'0.99941787713',[('.29492799','.29492800'),('.3795502776','.3795502777')])
    finite_laws()
    grids()
    diagnostics()
    transport()
    frank()
    assert Q(64,2*8192)==Q(1,16)**2
    assert 422*exp_upper(64)<Q('6.78e-26')<Q('1.61e-25')
    print('Rational and integer interval certificates complete')
    simulations()
    scan(quadrature())
    print('PASS')


if __name__ == '__main__':
    with redirect_stdout(StringIO()) as stream:
        main()
    report = stream.getvalue()
    Path(__file__).with_suffix('.log').write_text(report)
    print(report, end='')
