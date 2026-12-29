"""Exact bare-game certificates and the optimal-support test."""
from fractions import Fraction as F
from functools import cache
from math import gcd, lcm


def solve(k, trial):
    labels = tuple(range(k))
    root = (k+1,)*k

    # A cut (v,n,tree) has root vector v/n. The tree itself carries
    # only axis leaves, binary splits and permutations.
    def mix(i, r, left, right):
        if right is None:
            return left
        x, n, A = left
        y, m, B = right
        u, z = m-r*y[i], r*x[i]-n
        assert u > 0 and z > 0
        t = u*n+z*m
        v = tuple(u*p+z*q for p,q in zip(x,y))
        f = gcd(t,*v)
        return tuple(p//f for p in v), t//f, (u*n,t,A,B)

    @cache
    def state(m):
        moves = []
        for i,s in enumerate(m):
            r = s-1
            j = sum(x < r for x in m)
            h = m[:j]+(r,)+m[j:i]+m[i+1:]
            # Climbing i alone first triggers at price 1/t.
            t = max(a for a in range(1,r+1) if sum(x <= a for x in m) == a-1)
            unit = tuple(int(x == i) for x in labels), t, (i,t)
            moves.append((i,r,h,j,t,unit,[]))
        moves.sort(key=lambda x: (x[4] != x[1],-x[1]))
        return moves, []

    def visit(m,b,g):
        # b and g are integers in common units. Labels are sorted by
        # (record denominator, budget). Only the scale=0 pass certifies.
        moves, proved = state(m)
        if scale:
            key = m, tuple(min(z*scale//g,(s-1)*scale) for z,s in zip(b,m))
            if key in seen:
                return
        else:
            a = tuple(min(z,(s-1)*g) for z,s in zip(b,m))
            for c,e in reversed(proved):
                for x,y in zip(a,c):
                    if x*e < y*g:
                        break
                else:
                    return

        todo = []
        for i,r,h,j,t,unit,pool in moves:
            d = r*g-b[i]
            if d <= 0:  # pay everything at the next crossing of i
                continue
            if i and m[i] == m[i-1] and b[i] == b[i-1]:
                continue
            if b[i] < t*g:
                return unit
            assert t < r and sum(x <= r for x in h) < r
            ba = b[:i]+(0,)+b[i+1:]+(0,)*(7-k)
            a0,a1,a2,a3,a4,a5,a6 = ba
            lo,ld,left = d*t,r-t,unit
            hi,hd,right = b[i],1,None
            for w in pool:
                v,n,_ = w
                q = r*v[i]-n
                rhs = d*n-r*(a0*v[0]+a1*v[1]+a2*v[2]+a3*v[3]+a4*v[4]+a5*v[5]+a6*v[6])
                if q > 0:
                    if rhs*ld > lo*q:
                        lo,ld,left = rhs,q,w
                elif q < 0:
                    if rhs*hd > hi*q:
                        hi,hd,right = -rhs,-q,w
                elif rhs > 0:
                    return w
            if lo*hd > hi*ld:
                return mix(i,r,left,right)
            todo.append((i,r,h,j,pool,lo,ld,left,hi,hd,right,ba))

        for i,r,h,j,pool,lo,ld,left,hi,hd,right,ba in todo:
            a0,a1,a2,a3,a4,a5,a6 = ba
            d = r*g-b[i]
            while True:
                assert 0 < lo <= ld*b[i]
                pos = j
                while pos < i and m[pos] == r and b[pos]*ld < lo:
                    pos += 1
                cb = tuple(v*ld*r for v in b[:i]+b[i+1:])
                cb = cb[:pos]+(lo*r,)+cb[pos:]
                cg = d*ld+lo
                f = gcd(cg,*cb)
                result = visit(h,tuple(x//f for x in cb),cg//f)
                if result is None:
                    break
                v,n,T = result
                p = labels[:pos]+labels[pos+1:i+1]+(pos,)+labels[i+1:]
                if p != labels:
                    v,T = tuple(v[x] for x in p),(p,T,None)
                v = v+(0,)*(7-len(v))
                w = v,n,T
                pool.append(w)
                q = r*v[i]-n
                rhs = d*n-r*(a0*v[0]+a1*v[1]+a2*v[2]+a3*v[3]+a4*v[4]+a5*v[5]+a6*v[6])
                assert rhs*ld > lo*q
                if q > 0:
                    lo,ld,left = rhs,q,w
                    if lo*hd <= hi*ld:
                        continue
                elif q < 0:
                    right = w
                else:
                    return w
                moves.sort(key=lambda x: x[0] != i)
                return mix(i,r,left,right)

        if scale:
            seen.add(key)
        else:
            if len(proved) == 8:
                proved.pop(0)
            proved.append((a,g))

    # Coarse buckets generate trial cuts cheaply. Every bucket table is
    # discarded. No approximate feasibility answer enters the final proof.
    G = F(trial)
    for scale in (1,2,4,8,16,24,0):
        seen = set()
        while True:
            result = visit(root,(G.denominator,)*k,G.numerator)
            if result is None:
                break
            v,n,tree = result
            assert F(sum(v),n) < G
            G = F(sum(v),n)

    if k == 6:
        # Certify each exact continuation separately, with no bucket lookup.
        b6 = F(15610741272964,20354755474395)
        g6 = G-(1-b6)/6
        for r,b in [(6,b6),(5,F(69,100)),(5,F(7,10))]:
            d = g6 if r == 6 else g6-(b6-b)/5
            n = lcm(b.denominator,d.denominator)
            assert 0 < b <= b6 < 1 and d > 0
            assert visit((r,7,7,7,7,7),(int(n*b),)+(n,)*5,int(n*d)) is None
        delta = (F(7,10)-F(69,100))*(F(1,4)-F(1,5))
        assert delta == F(1,2000)
        print('K=6 canonical deficit attainable at most',F(1,6)-delta)
    state.cache_clear()
    return G,tree


def check_tree(k,g,tree):
    # Independently reconstruct all conditional means and first crossings.
    # No costs or states from the search are used here.
    values = {}
    def mean(t):
        if id(t) not in values:
            if len(t) == 2:
                i,r = t
                assert 0 <= i < k and 1 <= r <= k
                v = tuple(F(int(i == j),r) for j in range(k))
            elif len(t) == 3:
                p,A,_ = t
                assert sorted(p) == list(range(k))
                v = tuple(mean(A)[i] for i in p)
            else:
                n,d,A,B = t
                assert 0 < n < d
                v = tuple((n*x+(d-n)*y)/d for x,y in zip(mean(A),mean(B)))
            values[id(t)] = v
        return values[id(t)]

    assert sum(mean(tree)) == g
    live = {}
    def walk(t,order,m,prefix):
        if len(t) == 3:
            p,A,_ = t
            walk(A,tuple(p[i] for i in order),m,prefix)
            return
        for i,j in enumerate(order):
            x = mean(t)[j]
            while (m[i]-1)*x >= 1:
                r = m[i]-1
                m = m[:i]+(r,)+m[i+1:]
                live.setdefault(prefix,set()).add(i)
                prefix += (i,)
                if sum(z <= r for z in m) == r:
                    return
        assert len(t) == 4
        for child in t[2:]:
            walk(child,order,m,prefix)

    walk(tree,tuple(range(k)),(k+1,)*k,())
    h = next(p for p in live if len(p) == k*(k-1)//2 and
             all(any(i in live[p[:j]] and i not in p[j:] for j in range(len(p)+1))
                 for i in range(k)))
    q = [next(j for j in range(len(h)+1) if i in live[h[:j]] and i not in h[j:])
         for i in range(k)]
    assert sorted(h.count(i) for i in range(k)) == list(range(k))
    print(f'K={k} g={g}')
    print('  live word',''.join(str(i+1) for i in h),'prefix lengths',q)
    if k <= 5:
        canonical = sum(((i,)*(k-1-i) for i in range(k-1)),())
        assert k-1 in live[canonical]
        print('  canonical final fresh edge is live')


for k,trial in enumerate(('1','1','0.63','0.60','0.570597','0.565'),2):
    check_tree(k,*solve(k,trial))
print('PASS  K=2..7 exact costs and live paths, K=6 canonical counterexample')
