"""Exact certificates for causal mergers, the FDP curve and projective closure."""
from contextlib import redirect_stdout
from fractions import Fraction as Q
from io import StringIO
from itertools import combinations, product
from pathlib import Path

Z, H, O, D = map(Q, (0, '1/2', 1, 2))
G = (Z, O, D)
DIP = (Z, H, O, D)


def add(dst, src, a):
    for j, v in src.items():
        w = dst.get(j, Z) + a*v
        if w:
            dst[j] = w
        else:
            dst.pop(j, None)


def solve(cols, rhs, pay):
    """Primal simplex for max pay*x, cols*x <= rhs, x >= 0, rhs >= 0."""
    n = len(cols)
    a = [dict() for _ in rhs]
    for j, col in enumerate(cols):
        for i, v in col.items():
            a[i][j] = v
    b = rhs.copy()
    base = [n+i for i in range(len(b))]
    cost = {j: v for j, v in enumerate(pay) if v}
    while cost and (price := max(cost.values())) > 0:
        j = next(j for j, v in cost.items() if v == price)
        _, old, i = min((b[i]/row[j], base[i], i) for i, row in enumerate(a)
                        if row.get(j, 0) > 0)
        a[i][old] = O
        scale = a[i].pop(j)
        a[i] = {k: v/scale for k, v in a[i].items()}
        b[i] /= scale
        base[i] = j
        for r, row in enumerate(a):
            if j in row:
                w = row.pop(j)
                b[r] -= b[i]*w
                add(row, a[i], -w)
        add(cost, a[i], -cost.pop(j))
    x = {j: v for j, v in zip(base, b) if j < n and v}
    y = [-cost.get(n+i, Z) for i in range(len(b))]
    assert all(v >= 0 for v in x.values()) and min(y) >= 0
    used = {}
    for j, v in x.items():
        add(used, cols[j], v)
    assert all(used.get(i, Z) <= v for i, v in enumerate(rhs))
    assert all(sum((a*y[i] for i, a in col.items()), Z) >= f
               for col, f in zip(cols, pay))
    val = sum((v*pay[j] for j, v in x.items()), Z)
    assert val == sum((v*p for v, p in zip(rhs, y)), Z)
    return val, x, y


def tree(k, T, fixed):
    roots = [(O,)*k] if fixed else product(G, repeat=k)
    level = [(r,) for r in roots]
    nodes = level.copy()
    for t in range(1, T+1):
        values = DIP if t == 1 else G
        level = [h+(v,) for h in level for v in product(values, repeat=k)]
        nodes.extend(level)
    return nodes


def matrix(nodes, k, T, mode):
    # p_h columns for payments, r_hi columns for excess Snell values.
    start = {h: 1+k*i for i, h in enumerate([()]+[h for h in nodes if len(h)<=T])}
    rhs = [O]*(1+k) + [Z]*(k*(len(start)-1))
    cols = []
    for h in nodes:
        col = {0: O}
        last = (Z,)*k
        for t, x in enumerate(h):
            for i, (u,v) in enumerate(zip(last, x)):
                if u != v:
                    col[start[h[:t]]+i] = v-u
            last = x
        cols.append(col)
    if mode == 'E':
        for h in start:
            if h:
                for i in range(k):
                    cols.append({start[h[:-1]]+i: O, start[h]+i: -O})
    offset = len(rhs)-1-k
    if mode == 'M':  # conditional equalities
        rhs += [Z]*offset
        for col in cols:
            col.update({j+offset: -a for j,a in col.items() if j>k})
    return start, offset, cols, rhs


def price(nodes, k, mode, problem, pay):
    start, offset, cols, rhs = problem
    val, x, y = solve(cols, rhs, pay + [Z]*(len(cols)-len(pay)))

    # Check the optimizer again in tree variables, independent of the tableau.
    mass, cont, stop = {}, {}, {}
    for j, p in x.items():
        if j < len(nodes):
            h = nodes[j]
            stop[h] = p
            for t in range(1, len(h)+1):
                u = h[:t]
                mass[u] = mass.get(u, Z) + p
    assert sum(stop.values()) <= O
    for h in sorted(mass, key=len, reverse=True):
        s = cont.get(h, (Z,)*k)
        v = tuple((mass[h]-stop.get(h, Z))*a for a in h[-1])
        if mode == 'M':
            assert s == v
        if mode == 'S':
            assert all(a<=b for a,b in zip(s,v))
        old = cont.get(h[:-1], (Z,)*k)
        cont[h[:-1]] = tuple(z+mass[h]*a+max(Z,b-c)
                             for z,a,b,c in zip(old,h[-1],s,v))
    assert max(cont[()]) <= O
    q = {h: y[j:j+k] for h,j in start.items()}
    if mode == 'M':
        for h,j in start.items():
            if h:
                q[h] = [a-b for a,b in zip(q[h], y[j+offset:j+offset+k])]
    wealth = {(): y[0]}
    for j,h in enumerate(nodes):
        prev = h[-2] if len(h)>1 else (Z,)*k
        wealth[h] = wealth[h[:-1]] + sum(w*(b-a) for w,a,b in zip(q[h[:-1]],prev,h[-1]))
        assert wealth[h] >= pay[j]
        if h in q and mode == 'E':
            assert all(w<=u for w,u in zip(q[h],q[h[:-1]]))
        if h in q and mode == 'S':
            assert sum(w*a for w,a in zip(q[h],h[-1])) <= wealth[h]
    return val


def switch(h):
    if len(h)<3:
        return h[-1][0] if len(h[0])>1 else O
    a = h[1][0] if len(h[0])>1 else O
    return a*h[2][-1]/h[1][-1] if h[1][-1] else Z


def hull(h):
    if len(h)<3:
        return h[-1][0]
    x, y = h[1][0], h[2][0]
    return x if x>=1 else min(O, y)


def late(h):
    w = (O+h[min(len(h)-1,1)][0])/2 if len(h[0])==2 else O
    if len(h)==4 and h[1][0]==0 and h[2][-1]>0:
        return w*h[3][-1]/h[2][-1]
    return w


def grid_gap(h):
    if len(h)<3:
        a,b = h[-1]
        return (1+2*a+2*b)/5
    a,b = h[2]
    return Q(4,5) if h[1][0]>=H and (a>=2 or b>=1) else Z


def reset(h):
    return O if len(h)==1 else h[-1][0]


def freeze(h):
    price = h[-1][0]
    for v in h[1:-1]:
        if v[-1] == H or v[0] >= D:
            price = v[0]
            break
    return price


def short(h):
    return D-h[2][0] if len(h)>2 and h[1][0]==O else O


def depart(h):
    # A single symmetric trade after date one. Unit paths never enter.
    if len(h)<3:
        return O
    returns = [y/x for a,x,y in zip(*h[:3]) if x>0 and (a!=1 or x!=1)]
    return sum(returns,Z)/len(returns) if returns else O


def erased(h):
    return h[min(1,len(h)-1)][0]


def repaired(h):
    if len(h)==1:
        return h[0][0]
    return next((v[0] for v in h[1:] if v[0]>0), Z)


def check_monotone(nodes, fixed, fn):
    for h in nodes:
        for t in range(int(fixed),len(h)):
            grid = DIP if t==1 else G
            for i,v in enumerate(h[t]):
                if v < D:
                    row = h[t][:i]+(grid[grid.index(v)+1],)+h[t][i+1:]
                    assert fn(h) <= fn(h[:t]+(row,)+h[t+1:])


def monotone_pf_bound():
    # Four necessary rows for any monotone PF dominating hull, plus u,v <= b.
    # Their multipliers form a packing LP with resource prices c,b,u,v.
    cols = [{0:O,1:D}, {0:O,1:O,3:-O}, {0:O,1:H,2:H},
            {1:H,2:-3*H,3:O}, {1:O,2:-O}, {1:O,3:-O}]
    price, _, _ = solve(cols,[O,O,Z,Z],[D,O,O,Z,Z,Z])
    primal = (Q(2,5), Q(4,5), Q(2,5), Q(1,5))
    dual = (Q(1,5), Q(1,5), Q(3,5), Q(1,5), Z, Z)
    assert all(sum(a*primal[j] for j,a in row.items()) >= bound
               for row,bound in zip(cols, (D,O,O,Z,Z,Z)))
    assert [sum(col.get(i,Z)*w for col,w in zip(cols,dual))
            for i in range(4)] == [O,O,Z,Z]
    assert price == sum(primal[:2]) == 2*dual[0]+dual[1]+dual[2] == Q(6,5)
    return price


def stopped_trees():
    total = 0
    print('Exact worst stopped expectation in order E / supermartingale / martingale')
    for k,T,fixed in product((1,2),(2,3),(True,False)):
        nodes = tree(k,T,fixed)
        print(f"K={k} T={T} start={'one' if fixed else 'mean'} histories={len(nodes)}")

        def terminal(h):
            return switch(h) if len(h)==T+1 else Z

        r = O if fixed else 3*H
        cases = [(switch, (Q(5,2) if k==1 else Q(4), O, O)),
                 (terminal, (D if k==1 else Q(4), O, O)),
                 (reset, (r,r,r)), (freeze, (O,O,O)), (hull, (O,O,O)),
                 (depart, (Q(5,2) if k==1 else Q(4), O, O)),
                 (short, (D,D,O))]
        if k==2:
            cases.append((grid_gap, (Q(16,15),O,O)))
        if T==3:
            cases.append((late, (3*H if k==1 else Q(5,4),O,O)))
        problems = {m:matrix(nodes,k,T,m) for m in 'ESM'}
        for fn, expected in cases:
            if fn in (hull,grid_gap):
                check_monotone(nodes,fixed,fn)
            pay = [fn(h) for h in nodes]
            got = tuple(price(nodes,k,m,problems[m],pay) for m in 'ESM')
            print(f'  {fn.__name__:10}', ' / '.join(map(str,got)))
            assert got == expected
            total += 3

        assert all(repaired(h)>=erased(h) for h in nodes)
        assert any(repaired(h)>erased(h) for h in nodes)
        for fn in (erased, repaired):
            assert price(nodes,k,'E',problems['E'],[fn(h) for h in nodes])==O
            total += 1
        print('  zero repair: both E prices 1, strict dominance')
        if k==2:
            for h in nodes:
                assert depart(h)==depart(tuple((b,a) for a,b in h))
                if all(b==1 for a,b in h):
                    assert depart(h)==depart(tuple((a,) for a,b in h))
            print('  depart: symmetric and neutral-padding consistent')

    one = (O,O)
    dip = (one,(O,H),one)
    assert switch(dip)==D
    print('Deterministic E dip (1,1) -> (1,1/2) -> (1,1): switch pays 2.')
    print('Monotone PF cost lower bound for hull:', monotone_pf_bound())
    print(f'{total} stopped-tree LPs + 1 bound LP: exact primal/dual checks passed.')
    assert total == 208
    # Explicit gap witness. The first branch continues with conditional
    # probabilities 1/4 and 3/4. The other two stop at the first observation.
    a, b = (H,H), (D,O)
    costs = [Q(2,3)*v + (b[i]+D)/6 for i,v in enumerate((H,Q(3,4)))]
    assert costs == [O,O]
    receipt = sum(p*grid_gap(h) for p,h in (
        (Q(1,6),(one,a,(D,Z))), (H,(one,a,(Z,O))),
        (Q(1,6),(one,b)), (Q(1,6),(one,(D,D)))))
    assert receipt == Q(16,15)
    for a, b in product(DIP, repeat=2):
        first = Q(1,3) + a/3 + 2*b/5
        current = grid_gap((one, (a,b)))
        assert first >= current
        if a >= H:
            assert Q(4,5)*min(O, a/2+b) <= current
        for y, z in product(G, repeat=2):
            gains = (y-a)/5 + 2*(z-b)/5 if a >= H else Z
            assert first + gains >= grid_gap((one, (a,b), (y,z)))
    print('Increasing grid payment: E price 16/15, S and M prices 1.')


def supfdr():
    # In a word, the successive levels of each label are 1/3, 1/2, 1.
    fan = 'X XX XXX XXY XXYX XXYY XY XYX XYXX XYXY XYY XYYX XYYY'.split()
    cuts = [Z,Q(2,3),Q(5,6),Q(7,8),Q(15,16),O]
    risks = [Z,Q(41,54),Q(8,9),Q(11,12),Q(17,18),Q(26,27)]
    lines = [(Z,Q(41,24)),(Q(13,54),Q(7,6)),(Q(1,3),O),
             (Q(19,36),Q(2,3)),(Q(2,3),Q(4,9))]
    buys = [
        [45,42,36,108,0,15,99,48,0,0,0,48,24],
        [32,16,36,36,24,48,60,48,0,0,0,48,24],
        [24,16,32,24,24,48,48,48,0,0,0,48,24],
        [12,12,24,0,24,48,18,24,12,24,12,36,18],
        [0,16,16,0,16,32,0,16,16,32,16,32,16]]
    masses = [
        (9,dict(XX=3,XXX=3,XY=1,XYY=1,XYYY=1)),
        (9,dict(XXX=3,XXY=1,XXYY=2,XY=1,XYY=1,XYYY=1)),
        (12,dict(XXX=3,XXY=1,XXYY=2,XY=2,XYYX=2,XYYY=2)),
        (24,dict(XXX=3,XXYX=3,XXYY=6,XY=4,XYYX=4,XYYY=4)),
        (9,dict(XY=1,XYXX=2,XYXY=2,XYYX=2,XYYY=2))]

    def flip(w):
        return w.translate(str.maketrans('XY','YX'))

    def quote(w):
        return Q(1,4-w.count(w[-1]))

    def prefixes(w):
        return [w[:i] for i in range(1,len(w)+1)]

    # Check the reduced fan against every unpruned prefix, including both
    # orientations. Compute the loss from the rank definition and from BH.
    loss = {}
    for length in range(7):
        for letters in product('XY',repeat=length):
            w = ''.join(letters)
            counts = sorted([w.count('X'), w.count('Y')],reverse=True)
            if counts[0] > 3:
                continue
            peaks = [Q(1,4-i) if i else Z for i in counts]
            loss[w] = max([Z]+[Q(i,r) for i in (1,2) for r in (i,i+1)
                               if r*peaks[i-1] >= 1])
            bh = []
            for false in (0,1):
                size = max([0]+[r for r in (1,2,3)
                                if false+sum(r*z>=1 for z in peaks)>=r])
                bh.append(Q(size-false, max(1,size)))
            assert max(bh) == loss[w]
    assert len(loss) == 69
    assert sorted(w for w in loss if w.startswith('X') and loss[w[:-1]] < 1) == fan

    # Columns of the packing dual, one for each path budget or payoff row.
    # The cover variables are (cash, common budget, 13 purchases).
    cols, pay = [], []
    for w in fan:
        path = prefixes(w)
        cols.append({1:O, **{2+fan.index(p):-O for p in path if p[-1]==w[-1]}})
        cols.append({0:O, **{2+fan.index(p):quote(p) for p in path}})
        pay.extend([Z,loss[w]])

    def stopped_values(law):
        pair = []
        for label in 'XY':
            # A prefix stop pays on the whole subtree, even if the word
            # happens to end there. Continuation sees no termination flag.
            values = {}
            for w in reversed(loss):
                through = sum(p for u,p in law.items() if u.startswith(w))
                now = through*quote(w) if w.endswith(label) else Z
                values[w] = max(now, sum(values.get(w+j,Z) for j in 'XY'))
            pair.append(values[''])
        return tuple(pair)

    def verify_law(law, q, risk):
        assert min(law.values()) >= 0 and sum(law.values()) == 1
        assert sum(p*loss[w] for w,p in law.items()) == risk
        assert stopped_values(law) == (q/3, q/3)

    costs = [(3,1), (3,2), (4,3), (8,7), (3,3)]
    slack = {
        'X': [90,168,192,252,288], 'XX': [0,0,24,72,120],
        'XXY': [144,0,0,0,48], 'XXYY': [45,0,0,0,0],
        'XYX': [144,144,144,72,48], 'XYY': [0,0,0,36,48],
    }

    print('SupFDR with two true hypotheses and one false hypothesis')
    left = {'':O}
    verify_law(left,Z,Z)
    for j,((cash,b),row,(den,mass)) in enumerate(zip(lines,buys,masses)):
        lo,hi = cuts[j:j+2]
        weights = dict(zip(fan,row,strict=True))
        assert min(row) >= 0 and min(cash,b) >= 0
        max_used = {'X': 0, 'Y': 0}
        for w in loss:
            oriented = flip(w) if w.startswith('Y') else w
            path = prefixes(oriented)
            for label in 'XY':
                used = sum(weights.get(p,0) for p in path if p[-1] == label)
                max_used[label] = max(max_used[label], used)
            paid = cash + sum((quote(p)*weights.get(p,0) for p in path),Z)/72
            assert paid >= loss[w]
            if oriented in fan:
                assert (paid-loss[w])*432 == slack.get(oriented,[0]*5)[j]
        assert max_used['X'] == max_used['Y'] == 72*b
        assert stopped_values(mass) == costs[j]
        right = {u:Q(z,2*den) for w,z in mass.items() for u in (w,flip(w))}
        verify_law(right,hi,risks[j+1])
        mid = {w:(left.get(w,Z)+right.get(w,Z))/2 for w in sorted(left.keys() | right.keys())}
        verify_law(mid,(lo+hi)/2,(risks[j]+risks[j+1])/2)
        for q in (lo,(lo+hi)/2,hi):
            value,_,hedge = solve(cols,[O,2*q/3]+[Z]*len(fan),pay)
            assert value == cash+2*q*b/3 == min(c+2*q*t/3 for c,t in lines)
            if lo < q < hi:
                assert hedge[:2] == [cash,b]
        print(f'  [{lo},{hi}] cash {cash}, budget {b}, risk {risks[j]} to {risks[j+1]}')
        left = right
    assert 2*lines[0][1]/3 == Q(41,36) and Q(41,24) > Q(3,2) > Q(4,3)
    assert Q(1,20)/Q(1920,1193) == Q(1193,38400)
    assert Q(1,20)/Q(79293900000,46996167149) == Q(46996167149,1585878000000)
    print('69 prefixes, 13-node fan, multiplier 41/24, slope 41/36')


def subsets(ids):
    return [frozenset(s) for n in range(len(ids)+1) for s in combinations(ids,n)]


def departure_wealth(S, paths):
    wealth = [O]
    for t in range(len(paths[0])-1):
        live = [i for i in S if paths[i][t] > 0 and
                any(x != O for x in paths[i][:t+1])]
        returns = (paths[i][t+1]/paths[i][t] for i in live)
        factor = sum(returns, Z)/len(live) if live else O
        wealth.append(wealth[-1]*factor)
    return wealth


def closure():
    alpha = H
    true, false, pair = map(frozenset, ([0], [1], [0, 1]))

    def candidates(E, t):
        sets = subsets(active[t])
        return {R for R in sets if all(len(R & S) <= alpha*E[S][t]*max(1, len(R))
                                       for S in sets if S)}

    def loss(E, t):
        return max(Q(int(0 in R), max(1, len(R))) for R in candidates(E, t))

    # Only arm zero is true. Arm two stays dormant through date two.
    total = Z
    active = [(0, 1)]*3 + [(0, 1, 2)]
    for end in (Z, O):
        paths = [[O, H, end, end], [O, D, Q(10), Q(10)], [O, O, O, D]]
        W = {S: departure_wealth(S, paths) for S in subsets(range(3))}
        assert W[true][2:] == [2*end, 2*end]
        assert W[pair][2] == (2*end+5)/2
        for S in W:
            assert W[S] == departure_wealth({2-i for i in S}, paths[::-1])
            for t, A in enumerate(active):
                assert W[S][:t+1] == W[S.intersection(A)][:t+1]
        # A(x) = 2 on [2, infinity], zero below, including at one.
        adjusted = {S: [D*int(max(w[:t+1]) >= 2) for t in range(4)]
                    for S, w in W.items()}
        for t in range(3):
            assert candidates(adjusted, t) <= candidates(adjusted, t+1)
        for E in (W, adjusted):
            for t in range(4):
                assert loss(E, t) <= alpha*E[true][t]
        total += max(loss(adjusted, t) for t in range(4))/2
    assert total == alpha
    assert departure_wealth({0}, [[O, H, O]])[-1] == D

    raw = Z
    active = [(0, 1)]*4
    for bit in (Z, O):
        paths = [[O, H, H, bit], [O, D, Q(6), Q(12)]]
        W = {S: departure_wealth(S, paths) for S in subsets(active[0])}
        assert W[true][2:] == [1, 2*bit] and W[false][2:] == [3, 6]
        assert W[pair][2:] == [2, 2*(1+bit)]
        losses = [loss(W, t) for t in range(4)]
        assert losses == [Z, Z, H, bit]
        raw += max(losses)/2
    assert raw == Q(3,4)
    print('Projectivity, symmetry, zero absorption and persistence verified.')
    print('SupFDR examples at alpha=1/2: adjusted', total, 'raw', raw)


if __name__ == '__main__':
    output = StringIO()
    with redirect_stdout(output):
        stopped_trees()
        supfdr()
        closure()
        print('208 stopped-tree LPs, 6/5 grid, 16/15 gap, 5 SupFDR pieces (41/24) and closure verified.')
        print('PASS')
    Path(__file__).with_suffix('.log').write_text(output.getvalue())
    print(output.getvalue(), end='')
