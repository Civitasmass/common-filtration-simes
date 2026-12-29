"""Exact crossing-game calculations and asymptotic checks."""
from fractions import Fraction as F
from functools import cache
from math import gcd
import json
from pathlib import Path


def replace(t, i, a):
    return t[:i] + (a,) + t[i+1:]


def solve6():
    # Each cost vector and its common denominator are integers. A visit
    # measures budgets and the outstanding payment in the same units.
    k = 6
    units = [(tuple(int(j == i) for j in range(k)), 1, (i, F(1))) for i in range(k)]
    pools, rules = {}, {}

    @cache
    def moves(m):
        result = []
        for i, s in enumerate(m):
            r = s-1
            h = replace(m, i, r)
            end = sum(j <= r for j in h) == r
            result.append((i, r, h, end, pools.setdefault(h, [])))
            if s == k+1:
                break
        return result

    def visit(m, b, g):
        row = []
        for i, r, h, end, pool in moves(m):
            # c_i = 1/r is the cutting plane. u is the unspent i-budget.
            d = r*g - b[i]
            if d <= 0:
                continue
            if end:
                return units[i][0], r, (i, F(1,r))
            a0,a1,a2,a3,a4,a5 = replace(b, i, 0)
            lo, ld, left = d, r-1, units[i]
            hi, hd, right = b[i], 1, None
            seen = 0
            while True:
                for witness in pool[seen:]:
                    v, n, _ = witness
                    q = r*v[i] - n
                    rhs = d*n - r*(a0*v[0]+a1*v[1]+a2*v[2]+a3*v[3]+a4*v[4]+a5*v[5])
                    if q > 0:
                        if rhs*ld > lo*q:
                            lo, ld, left = rhs, q, witness
                    elif q < 0:
                        if rhs*hd > hi*q:
                            hi, hd, right = -rhs, -q, witness
                    elif rhs > 0:
                        return witness
                if lo*hd > hi*ld:
                    if right is None:
                        return left
                    x, n, A = left
                    y, l, B = right
                    a, z = l-r*y[i], r*x[i]-n
                    t = a*n + z*l
                    v = tuple(a*p + z*q for p,q in zip(x,y))
                    f = gcd(t, *v)
                    return tuple(p//f for p in v), t//f, (F(a*n,t), A, B)
                seen = len(pool)
                f = gcd(lo,ld)
                lo, ld = lo//f, ld//f
                new_b = tuple(v*ld*r for v in replace(b,i,0))
                new_b = replace(new_b,i,lo*r)
                new_g = d*ld + lo
                f = gcd(new_g,*new_b)
                result = visit(h, tuple(v//f for v in new_b), new_g//f)
                if isinstance(result,int):
                    if record:
                        row.append((i, F(lo, ld*b[i]), result))
                    break
                pool.append(result)
        return rules.setdefault(tuple(row),len(rules)) if record else 0

    start = (k+1,)*k
    record = False
    g = F(570597, 1000000)
    while True:
        result = visit(start, (g.denominator,)*k, g.numerator)
        if isinstance(result,int):
            break
        v,n,tree = result
        assert F(sum(v),n) < g
        g = F(sum(v),n)
    record = True
    root = visit(start, (g.denominator,)*k, g.numerator)
    return g, tree, list(rules), root


def read_c3(k):
    path = Path('../c3_simes_exact_admissibility') / f'kappa{k}_cert.json'
    data = json.loads(path.read_text())
    trees = []
    for rec in data['primal']:
        if len(rec) == 3:
            i,n,d = rec
            t = i,F(n,d)
        else:
            n,d,l,r = rec
            t = F(n,d),trees[l],trees[r]
        trees.append(t)
    rows = [[(i,F(n,d),r) for i,n,d,r in row] for row in data['dual']]
    return 1/F(*data['kappa']), trees[data['primal_root']], rows, data['dual_root']


def check_rule(k, g, rows, root):
    # c3 records absolute weights. solve6 records the remaining fraction.
    table = [{i:(w,j) for i,w,j in row} for row in rows]
    def move(i, budget, node):
        if node is None or i not in table[node]:
            return (budget if node is not None else F(0)), None
        w, child = table[node][i]
        w = w if k < 6 else budget*(1-w)
        assert 0 <= w <= budget
        return w, child

    def walk(den, b, due, node):
        for i,old in enumerate(den):
            r = old-1
            w,child = move(i,b[i],node)
            d = due-w/r
            h = replace(den,i,r)
            if child is None:
                assert d <= 0
            else:
                assert sum(a<=r for a in h) < r
                walk(h,replace(b,i,b[i]-w),d,child)
            if old == k+1:  # first unseen representative
                break
    walk((k+1,)*k,(F(1),)*k,g,root)
    return move


def values(k):
    @cache
    def at(t):
        if len(t) == 2:
            i,y = t
            assert 0 <= i < k and y >= 0
            return replace((F(0),)*k,i,y)
        p,a,b = t
        assert 0 < p < 1
        return tuple(p*x+(1-p)*y for x,y in zip(at(a),at(b)))
    return at


def hits(v):
    return tuple(i for i,x in enumerate(sorted(v,reverse=True),1) if i*x>=1)


def replay(k, tree, cost, corner=()):
    at = values(k)
    assert sum(at(tree)) == cost
    def walk(t, peak):
        peak = tuple(map(max,peak,at(t)))
        if len(t)==2:
            assert hits(peak) or (corner and all(x>=y for x,y in
                    zip(sorted(peak,reverse=True),corner)))
            return
        for child in t[1:]:
            walk(child,peak)
    walk(tree,(0,)*k)


def check_pair(k, g, tree, rows, root):
    move = check_rule(k,g,rows,root)
    deficit,node = g,root
    for i in range(k-1):
        b = F(1)
        for r in range(k,i+1,-1):
            w,node = move(i,b,node)
            b -= w
            deficit -= w/r
    assert deficit <= F(1,k)
    at = values(k)
    assert sum(at(tree)) == g
    counts = [0]*k
    profiles, stairs, flat, spines, siblings = {}, 0, 0, [], []
    marked = []
    total = F(0)
    peaks0 = (F(0),)*k

    def walk(t, peak, path, prob, due, budgets, names, node):
        nonlocal stairs,flat,total
        v = at(t)
        assert sum(x*y for x,y in zip(v,budgets)) == due
        # Simulate actual crossings in time, label, increasing price order.
        for i,x in enumerate(v):
            for r in range(k,0,-1):
                if peak[i]*r < 1 <= x*r and node is not None:
                    if i not in names:
                        names += (i,)
                    w,node = move(names.index(i),budgets[i],node)
                    assert not w or r*x == 1
                    due -= w/r
                    budgets = replace(budgets,i,budgets[i]-w)
        past = peak
        peak = tuple(map(max,peak,v))
        if len(t)==3:
            for index,weight in [(1,t[0]),(2,1-t[0])]:
                walk(t[index],peak,path+[(t,index)],prob*weight,due,budgets,names,node)
            return
        assert due == 0 and sum(x*y for x,y in zip(v,budgets)) == 0
        ranks = hits(peak)
        assert len(ranks)==1
        counts[ranks[0]-1] += 1
        if ranks != (k,):
            return
        i,y = t
        assert y == F(1,k) and past[i] < y
        total += prob
        profile = tuple(next(r for r in range(1,k+1) if x*r>=1)
                        for x in sorted(peak,reverse=True))
        profiles[profile] = profiles.get(profile,0)+1
        stairs += profile == (*range(2,k+1),k)
        flat += profile == (k,)*k
        if profile == (*range(2,k+1),k):
            labels = sorted((j for j in range(k) if j!=i),key=lambda j:-peak[j])
            stamps = []
            for r,j in enumerate(labels,1):
                when = next(h for h,(u,_) in enumerate(path) if at(u)[j]*(r+1)>=1)
                stamps.append(when)
            if stamps==sorted(stamps):
                # Check the support of the terminal axis available for
                # extraction at each mark, regardless of intervening nodes.
                def exits(u,j):
                    if len(u)==2:
                        return {u[1]} if u[0]==j else set()
                    return exits(u[1],j) | exits(u[2],j)
                for r,(j,h) in enumerate(zip(labels,stamps),1):
                    assert exits(path[h][0],j)=={F(1,r)}
                marked.append(prob)
        caps = sorted((max(at(u[3-h])[j] for u,h in path)
                       for j in range(k) if j!=i),reverse=True)
        assert caps[0]*(k-1)>=1
        if k==3 and profile==(3,3,3):
            assert caps==[F(1,2),F(1,2)]
        if all(j*x>=1 for j,x in enumerate(caps,1)):
            siblings.append((prob,path,i))
        designated = {}
        order = []
        for depth,(parent,index) in enumerate(path):
            side = parent[3-index]
            r = len(order)+1
            if len(side) == 2 and side[1] == F(1,r):
                j = side[0]
                if at(parent)[j] == F(1,r+1) and at(parent[index])[j]==0:
                    designated[depth] = r
                    order.append(j)
        if sorted(order+[i]) == list(range(k)):
            spines.append((prob,path,designated,order+[i]))

    walk(tree,peaks0,[],F(1),g,(F(1),)*k,(),root)
    print(f'K={k} kappa={1/g} ({float(1/g):.12f}) g={g} rows={len(rows)} '
          f'leaves={sum(counts)} by rank={counts}')
    print(f'  canonical staircase deficit={deficit}')
    print(f'  last-only mass={total} profiles={len(profiles)} '
          f'flat={flat} staircases={stairs} ordered marks={len(marked)} spines={len(spines)} '
          f'sibling covers={len(siblings)}')
    print('  grid denominators x count:', ' '.join(
        ''.join(map(str,h))+'x'+str(n) for h,n in sorted(profiles.items())))
    x = tuple(F(999,1000*r) for r in range(1,k+1))
    for mass,route,i in siblings:
        modified = i,x[-1]
        gain = mass*(F(1,k)-x[-1])
        for parent,index in reversed(route):
            p = parent[0] if index==2 else 1-parent[0]
            q = min(1,p/x[0])
            gain *= (q-p)/(1-p)
            inner = p/q,parent[3-index],modified
            modified = inner if q==1 else (q,inner,parent[index])
        assert 0<gain<g
        replay(k,modified,g-gain,x)
    prob,path,designated,order = spines[0]
    if k==6:
        assert at(tree)[:2] == (F(1,6),F(1,6))
        assert prob==F(129631,13410335268) and order==[2,0,1,3,4,5]
    modified = order[-1],x[-1]
    saving = prob*(F(1,k)-x[-1])
    for depth in reversed(range(len(path))):
        parent,index = path[depth]
        if depth not in designated:
            modified = replace(parent,index,modified)
            continue
        r = designated[depth]
        p = F(r,r+1)
        q = F(1,r+1)/max(F(1,r+1),x[r-1])
        assert (parent[0] if index==2 else 1-parent[0]) == p < q <= 1
        modified = q,(p/q,parent[3-index],modified),parent[index]
        saving *= (q-p)/(1-p)
    assert 0<saving<g
    replay(k,modified,g-saving,x)
    print(f'  order={[i+1 for i in order]} mass={prob} splice saving={saving}')
    return total,prob


def monotonic_step(k,g,tree,mass):
    # From dimension k to k+1, reduce all last-only leaves simultaneously.
    at = values(k)
    h = F(1,k+1)
    def reduce(t, peak):
        peak = tuple(map(max,peak,at(t)))
        if len(t)==2:
            return (t[0],h) if hits(peak)==(k,) else t
        return t[0], reduce(t[1],peak), reduce(t[2],peak)

    def shift(t):
        if len(t)==2:
            return t[0]+1,t[1]
        return t[0],shift(t[1]),shift(t[2])

    smaller = reduce(tree,(0,)*k)
    drop = mass*(F(1,k)-h)
    replay(k,smaller,g-drop,(h,)*k)
    p = h/at(tree)[0]
    assert 0<p<1
    cost = g-(1-p)*drop
    replay(k+1,(p,tree,shift(smaller)),cost)
    print(f'  dimension {k+1} witness g <= {cost} < {g}')
    return cost


def finite():
    g = F(1)
    bound = monotonic_step(1,g,(0,F(1)),F(1))
    for k in range(2,7):
        result = read_c3(k) if k<6 else solve6()
        prev,g = g,result[0]
        assert g <= bound < prev
        mass,prob = check_pair(k,*result)
        assert mass >= 1-g/prev
        if k < 6:
            assert prob == [F(1,2),F(1,9),F(9,800),F(2612271,5286260000)][k-2]
        else:
            assert g == F(41811696974956223,73277119707822000)
        bound = monotonic_step(k,g,result[1],mass)


def account_algebra():
    # One group. Use unit price scale and a larger spread than in the limit.
    # Check the identities needed BEFORE using the small parameters.
    from itertools import combinations_with_replacement
    y = [F(0),F(1),F(65,64),F(33,32)]
    w = F(1,8)
    D = [F(0),y[2]-y[1],y[3]-y[2]]
    grid = [F(i,8) for i in range(9)]

    @cache
    def value(m,s,Q):
        if not m:
            return F(0)
        return (y[m]*max(s,Q[m])-sum(D[l]*(Q[l]+w) for l in range(1,m))
                + sum(D[l]*max(0,s-Q[l]-w) for l in range(m,3)))

    for a,b in combinations_with_replacement(grid[1:],2):
        Q = F(0),a,b,F(1)
        for j in range(1,4):
            for s in grid if j>1 else [F(0)]:
                for h in grid:
                    u = max(0,h-s)
                    z = s+u
                    t = z/(1+y[j]*u)
                    tail = sum(D[l]*(max(0,z-Q[l]-w)-max(0,s-Q[l]-w))
                               for l in range(j,3))
                    bound = y[j]*u + y[j]*max(0,Q[j]-z) + tail
                    change = value(j,z,Q)-value(j-1,s,Q)
                    assert change <= bound
                    if z>=Q[j] and z<=Q[j]+w:
                        assert change <= y[j]*u
                    active = y[j]*Q[j]*(t>Q[j])+sum(
                        D[l]*Q[l]*(t>Q[l]+w) for l in range(j,3))
                    assert value(j,z,Q)-value(j,t,Q) >= y[j]*u*active
    # At m=0 there is no old contribution. A change at l=j-1 is
    # the only possible positive drop of the largest slopes.
    print('Account crossing, cutoff and dilution inequalities on rational grid PASS')


def moment_test():
    # One exact arithmetic stage at a nearly full suffix. The child
    # distributions here are test inputs to (10), not asserted to be trees.
    k,z,d = 2**25,F(8),F(1,16)
    groups = []
    a = 0
    while a < k:
        s = z*a/k
        h = d/(1+s)**2
        m = k-a if z-s <= 2*h else int(h*k/z)
        assert m>0 and z*m/k<=d
        groups.append((a,m))
        a += m

    def f(t):
        return min(d,max(0,t-d))

    # Child law has half its mass in the last position of the prefix
    # and half at the far end. Test contractions by 1-n/k <= log(k/n).
    for index,(a,m) in enumerate(groups):
        n = k-a if a else k-k//8
        child = (f(z*m/n)+f(z))/2
        assert n>=m
        if index <= 2:
            head = sum(f(z*j/k) for j in range(a+1,a+m+1))/m
        else:
            assert z*(a+1)/k>=2*d
            head = d
        if index==1:
            assert head >= d/10
        parent = head if n==m else (head+f(z*(a+n)/k))/2
        # Here the child atoms obey a stronger finite bound.
        assert parent>=child + (d/20 if index==1 else 0) - 2*d*(k-n)/k
    print('Near-full suffix moment inequality on rounded partition PASS')


def two_prices():
    # Numerical check of (2) with a continuum of distributions. For two
    # prices all affine pieces are found by sorting scalar breakpoints.
    from math import exp, log, log1p, sqrt
    a = 32
    lam = a*log(a)
    w = sqrt(log(a)/a)
    low = a**-6/2
    high = low*(1+1/(128*sqrt(lam)))
    gap = high-low

    def objective(state):
        # x is p_1, P=w+(1-w)x. Every piece extends to a supporting
        # line. Maximize each line plus binary entropy analytically.
        cuts = {0.,1.}
        for m,s,n in state:
            if m==1:
                cuts.update((t-w)/(1-w) for t in [s,s-w] if w<t<1)
        pts = sorted(cuts)
        lines = []
        for l,r in zip(pts,pts[1:]):
            x = (l+r)/2
            P = w+(1-w)*x
            v = slope = 0.
            for m,s,n in state:
                if m==1:
                    v += n*(low*max(s,P)+gap*max(0,s-P-w))
                    slope += n*(low*(s<P)-gap*(s>P+w))
                elif m==2:
                    v += n*(high-gap*(P+w))
                    slope -= n*gap
            b = slope*(1-w)
            c = v-b*x
            lines.append((c,b,c+log1p(exp(lam*b))/lam))
        optimum = max(v for _,_,v in lines)
        # The upper end of the union of the near-optimal intervals.
        end = 0.
        for c,b,v in lines:
            if v < optimum-2*high:
                continue
            l,r = 1/(1+exp(-lam*b)),1.
            for _ in range(48):
                x = (l+r)/2
                h = -x*log(x)-(1-x)*log(1-x) if x<1 else 0.
                if c+b*x+h/lam >= optimum-2*high:
                    l = x
                else:
                    r = x
            end = max(end,l)
        return optimum,w+(1-w)*end

    count = 0
    for n in [0,10**4,10**6,10**7,4*10**7]:
        for s in [.01,w,.58,.91,1.]:
            base = [(1,s,n),(2,.3,2*n)]
            for j,t in [(1,0.),(2,.02),(2,.5),(2,.97)]:
                y = low if j==1 else high
                old,p = objective(base+[(j-1,t,1)])
                u = max(0,(p if j==1 else 1.)-t)
                new,_ = objective([(m,x/(1+a*y*u),k)
                                   for m,x,k in base+[(j,t+u,1)]])
                assert new-old <= y*u+1e-15
                count += 1
    print(f'Two-price numerical maximum comparison ({count} moves) PASS')


def asymptotics():
    from math import exp, log, sqrt
    account_algebra()
    two_prices()
    moment_test()
    # Worst parameter checks for the estimate (7) and the group payoff.
    for k in (12,20,32,48):
        a = 2**k
        e = F(1,a)
        assert e**2+F(2,128)+4*e**4 < 1
        assert F(1,128)+2*e**4 <= 1
        assert (1-e**5)*((1-e/64)/(1+e)-2*e) >= 1-6*e
    print('Rational group margins for a=2^12,2^20,2^32,2^48 PASS')
    # Evaluate a safe count N <= a^6+2+2 exp(psi)/delta in log coordinates.
    print('Numerical assembly with +16 in a: psi, initial account sum, '
          '(upper-psi)/log(psi)')
    for psi in (1e4,1e8,1e16,1e32):
        L = log(psi)
        diff = 1.5*L + .5*log(L) + 16
        a = psi+diff
        delta = 1/(128*sqrt(a*log(a)))
        mu = exp(6-diff)*(exp(log(a**6+2)-psi)+2/delta)
        assert 0<mu<1 and a*mu<1
        print(f'  {psi:.0e}  {mu:.6g}  {(diff+a*mu/(1-mu))/L:.8f}')


if __name__=='__main__':
    finite()
    asymptotics()
    print('PASS  K=2..6 primal/dual, splices, strict steps through 7 and asymptotic checks')
