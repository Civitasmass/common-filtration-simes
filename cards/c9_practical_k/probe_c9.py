"""Recursive budgets for moderate K. Run in this directory with assertions enabled."""
import sys
from fractions import Fraction as F
from itertools import accumulate

sys.dont_write_bytecode = True
sys.path.insert(0, "../c5_allk_admissibility_asymptotics")
import probe_c5 as c5


# Each row starts at j=7. First the cutoffs m_j, then SCALE times the stakes x_j.
SCALE = 10**10
Q = 10**20
BASE = 17525507217
CORE = F(73277119707822000, 41811696974956223)
RULES = {
    8: (
        [6, 6],
        [683684307, 2813386071],
    ),
    10: (
        [6, 6, 6, 6],
        [623572567, 606987200, 596871643, 2986839468],
    ),
    20: (
        [6, 6, 6, 6, 6, 6, 6, 8, 9, 9, 10, 11, 11, 12],
        [652853189, 653063178, 635751922, 597826738, 590983199, 569950062, 443802751, 388869975,
         360521964, 353723248, 331981446, 312657403, 310170636, 2517917941],
    ),
    50: (
        [6, 6, 6, 6, 6, 6, 6, 6, 8, 9, 10, 11, 11, 12, 13, 14, 14, 15,
         15, 16, 16, 17, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25,
         25, 26, 26, 27, 27, 28, 28, 29],
        [630115106, 617202296, 587531099, 562345697, 542063421, 506591337, 491813429, 480878333,
         416344555, 379249197, 346640051, 325300677, 319237788, 296748926, 276621531, 258441223,
         250926417, 236585011, 230626822, 218919367, 214225436, 204641473, 196082167, 157420355,
         154596912, 148502932, 146094472, 140808219, 138759179, 134159832, 132427245, 128329811,
         126878866, 123294746, 122099702, 118903301, 117943570, 115152391, 114413712, 111937665,
         111409294, 109269390, 108945416, 1917904359],
    ),
    100: (
        [6, 6, 6, 6, 6, 6, 6, 6, 8, 9, 10, 11, 11, 12, 13, 14, 14, 14,
         15, 16, 16, 17, 17, 18, 19, 19, 20, 20, 21, 21, 22, 23, 23, 24, 24, 25,
         25, 26, 27, 27, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 35, 35, 36, 36,
         37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45,
         46, 46, 47, 47, 48, 48, 49, 49, 49, 50, 51, 51, 51, 52, 53, 53, 53, 54,
         55, 55, 56, 56],
        [628358764, 614625420, 584774926, 559032087, 538053535, 502886885, 487793521, 476573336,
         402082272, 375201541, 343422992, 315269118, 308230490, 285322283, 264699301, 245834829,
         240749251, 232654612, 218495337, 205705075, 201948178, 191045440, 187854742, 178488664,
         169746126, 165257332, 157625328, 155199569, 151656522, 148404621, 142745849, 137418831,
         134740466, 129968635, 127603340, 123369377, 121273773, 117501187, 113920055, 112158343,
         108948057, 105893036, 104408404, 101063477, 100304746, 97278723, 96625642, 93859646,
         93309117, 91275618, 75835960, 74989383, 73345040, 72565326, 71042856, 70324292,
         68912604, 68250219, 66927666, 66317017, 65087502, 64524789, 63370427, 62852236,
         61776784, 61300197, 60288987, 59851377, 58907992, 58507122, 57626917, 57260842,
         56432689, 56099657, 55326935, 55025484, 54304947, 54033826, 53356860, 53114956,
         52889234, 52279354, 51688933, 51503186, 51332860, 50803868, 50292592, 50160612,
         50043609, 49589590, 49151938, 49072457, 48671803, 1576274756],
    ),
    200: (
        [6, 6, 6, 6, 6, 6, 6, 6, 8, 9, 10, 11, 11, 12, 13, 14, 14, 14,
         15, 16, 16, 17, 17, 18, 19, 19, 20, 20, 21, 21, 22, 23, 23, 24, 24, 25,
         25, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 32, 32, 33, 33, 34, 35, 35,
         36, 36, 37, 37, 38, 38, 39, 39, 40, 41, 41, 42, 42, 43, 43, 44, 45, 45,
         46, 46, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 53, 53, 54, 54, 55, 55,
         56, 56, 57, 57, 58, 58, 59, 60, 60, 61, 61, 62, 64, 65, 66, 66, 66, 67,
         67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76,
         76, 76, 77, 78, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84,
         85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 90, 91, 91, 92, 92, 93,
         93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102,
         102, 103, 103, 103, 104, 105, 105, 105, 106, 106, 107, 107, 108, 108],
        [627700881, 613660465, 583605798, 557642303, 536412508, 501187580, 485835460, 474314132,
         400230713, 373273487, 341556096, 313503990, 306301280, 283478165, 262929596, 244231474,
         239050199, 231008097, 217014229, 204392014, 200608095, 189883962, 184496087, 175336502,
         166792450, 164030836, 156585467, 152726794, 147562339, 144156015, 138430327, 133015726,
         130119360, 125221868, 123530824, 119139293, 116785521, 112834159, 109802846, 107759884,
         104343475, 103122722, 99978104, 98269676, 95397815, 93824462, 91703879, 89174987,
         87778395, 85447687, 84150152, 81975554, 79894014, 79101365, 77149808, 76052661,
         74577972, 74247812, 72925400, 72345134, 70493635, 69653361, 68215934, 66825161,
         66065814, 64765719, 64055342, 62829913, 62164548, 61015572, 59701233, 59294573,
         58052870, 57481799, 56494943, 55535610, 55012779, 54107742, 53614881, 52755335,
         52290534, 51478226, 51039804, 50267336, 49383827, 48979912, 48270565, 47889029,
         47213208, 46852925, 46212189, 45872181, 45261500, 44940893, 44361840, 44059887,
         43510900, 42874852, 42697201, 42092390, 41832363, 41348571, 35879439, 35452500,
         35033849, 34811069, 34593332, 34198491, 33989740, 33608959, 33408758, 33042909,
         32850857, 32499201, 32314927, 31975362, 31798514, 31471823, 31302078, 30986381,
         30823432, 30519478, 30363044, 30069124, 29918938, 29635750, 29491568, 29350580,
         29081907, 28817823, 28685008, 28555161, 28304449, 28179889, 27937185, 27817729,
         27583630, 27469111, 27243289, 27133550, 26914869, 26809761, 26598767, 26498153,
         26293808, 26197559, 26000388, 25908386, 25717429, 25629561, 25445315, 25361479,
         25183065, 25103164, 24931059, 24855007, 24781054, 24617685, 24547476, 24389403,
         24322865, 24170527, 24107596, 23960285, 23900900, 23759041, 23703150, 23566083,
         23513635, 23381767, 23332721, 23205440, 23159758, 23037461, 22995109, 22877224,
         22838175, 22725083, 22689313, 22580484, 22547973, 22443776, 22414511, 22387051,
         22289487, 22193948, 22171160, 22150174, 22061113, 22043367, 21958303, 21943803,
         21863082, 1305986149],
    ),
}


def parameters(k):
    cuts, stakes = RULES[k]
    assert len(cuts) == len(stakes) == k-6
    m = [0]*7+cuts
    # Leave j units at each price for upward rounding of its payment.
    x = [0]*7 + [s*(Q//SCALE)-j for j,s in enumerate(stakes,7)]
    b = [BASE*(Q//SCALE)+s for s in accumulate(x)]
    a = [b[t] for t in m]
    return m,x,a


def stopping_rule(k, rows, root):
    """Return charge(label, j) for the expanded word up to first Simes entry.

    rows, root are the last two outputs of c5.solve6(). Returned weights
    are in the report's per-label budget units, with nominal target 1.
    """
    if k > 6:
        m,x,a = parameters(k)
    accounts = [0]*(k+1)
    history = [[0]*(k+1) for _ in range(k)]
    seen = []
    left = [CORE]*6
    node = root
    total = 0

    def charge(label, j):
        nonlocal node, total
        if total == Q or node is None:
            return F(0)
        old = history[label]
        if j > 6:
            free = Q-sum(old[l] for l in range(j+1,k+1) if m[l] >= j)
            p = -(-(x[j]*free+a[j]*accounts[j])//(j*Q-a[j]))
            p = min(p, Q-total)
            total += p
            accounts[j] += p
            old[j] = accounts[j]
            return F(j*p,Q)
        if j == 6:
            seen.append(label)
        i = seen.index(label)
        w = left[i]
        for child_label, fraction, child in rows[node]:
            if child_label == i:
                left[i] *= fraction
                w -= left[i]
                node = child
                break
        else:
            node = None
        return w*F(Q-sum(old),Q)

    return charge


def check_tail(k):
    m,x,a = parameters(k)
    for j in range(7, k+1):
        assert 6 <= m[j] < j and x[j] > 0 and a[j] < j*Q
    # Every entry in sums is in units of 1/Q. The columns are prefix
    # sums of the descending coefficients, not arrival positions.
    for r in range(7, k+1):
        sums = [[0]*r]
        for j in range(r, k+1):
            used = sums[max(0, m[j]-r+1)]
            row = []
            total = 0
            for debit in used:  # last arrival first
                assert 0 <= debit < Q
                z = (x[j]*(Q-debit) + a[j]*total) // (j*Q-a[j])
                row.append(z)
                total += z
            if sums[-1][-1]+total >= Q:
                break
            largest = accumulate(sorted(row, reverse=True))
            sums.append([u+v for u,v in zip(sums[-1], largest)])
        else:
            raise AssertionError((k, r))
    return F(BASE+sum(RULES[k][1]), SCALE)


def small_games():
    # Reuse only the exact parts of c5. The c3 trees provide four more
    # continuations for the lower certificate.
    roots = [[], [F(1)]]
    for k in range(2, 7):
        g, tree, rows, root = c5.solve6() if k == 6 else c5.read_c3(k)
        c5.replay(k, tree, g)
        roots.append(sorted(c5.values(k)(tree), reverse=True))
    c5.check_rule(6, g, rows, root)
    assert 1/g == CORE <= F(BASE, SCALE)
    return roots, rows, root


def lower_bounds(roots):
    # A suffix tree either wins outright or visits 1/k on its entire
    # suffix. Capital vectors, including all padding, use units of 1/Q.
    Q = 10**13
    V = [[-(-Q*v//1) for v in row] for row in roots]
    for k in range(7, 201):
        suffix = [[]]
        cost = [0]
        choices = []
        for length in range(1, k+1):
            if length < k:
                v = V[length]
                total = sum(v)
                for m,s in enumerate(accumulate(v), 1):
                    if k*s < m*Q:
                        break
                    choices.append((length, m, k*s, total))
            # Pick one eligible continuation by its unpadded cost rounded
            # down. The actual vector below is always rounded UP.
            best = None
            for n,m,t,u in choices:
                d = cost[length-m]
                score = d + m*Q*(u-d)//t
                if best is None or score < best:
                    best = score
                    chosen = n,m,t
            n,m,t = chosen
            p = m*Q
            assert 1 <= m <= n <= length and 0 < p <= t == k*sum(V[n][:m])
            win = V[n][m:] + [0]*(length-n)
            lose = suffix[length-m]
            v = [-(-Q//k)]*m
            v.extend(y - (y-x)*p//t for x,y in zip(win, lose))
            assert len(v) == length
            suffix.append(sorted(v, reverse=True))
            cost.append(sum(v))
        V.append(suffix[k])
    return {k:F(Q, sum(V[k])) for k in RULES}


# Global optimality for Definitions 4.7 and D.1. A jet encloses function,
# first and second derivatives on a closed interval. All endpoints are
# signed integers in units of 1/S. Python // rounds towards minus infinity.
S = 10**24


def times_power(x, y):
    # x,y >= 0, y' <= 0, y'' >= 0.
    a,b,c,d,e,f = x
    A,B,C,D1,E,G = y
    return (a*A//S, -(-b*B//S),
            (min(c*A,c*B)+b*C)//S, -((-max(d*A,d*B)-a*D1)//S),
            (min(e*A,e*B)+a*E+2*min(d*C,d*D1))//S,
            -((-max(f*A,f*B)-b*G-2*max(c*C,c*D1))//S))


def divide_by_sum(x, y):
    # Differentiate x=y*z twice and isolate z, z', z'' in that order.
    a,b,c,d,e,f = x
    A,B,C,D1,E,G = y
    assert a >= 0 and A > 0 and D1 <= 0 and E >= 0
    p,q = a*S//B, -(-b*S//A)
    l,r = c*S-p*D1, d*S-q*C
    t,u = min(l//A,l//B), -min(-r//A,-r//B)
    l = e*S-2*max(t*C,t*D1)-q*G
    r = f*S-2*min(u*C,u*D1)-p*E
    return p,q,t,u,min(l//A,l//B),-min(-r//A,-r//B)


def jet(k, m, left, right):
    assert m*S <= left <= right <= (m+1)*S
    num = [[0]*6 for _ in range(k+1)]
    num[k][0] = num[k][1] = S
    result = [left,right,S,S,0,0]
    for j in range(k,m,-1):
        n = S*j
        x,y = n-right,n-left
        # Successive powers of u=1-a/j have signs (+,-,+).
        a=b=S
        c=d=e=f=0
        den = [0]*6
        powers = []
        for _ in range(j):
            powers.append((a,b,c,d,e,f))
            den[0]+=a; den[1]+=b; den[2]+=c
            den[3]+=d; den[4]+=e; den[5]+=f
            e,f = (e*x-2*d*S)//n, -((-f*y+2*c*S)//n)
            c,d = (c*y-b*S)//n, -((-d*x+a*S)//n)
            a,b = a*x//n, -(-b*y//n)
        h = divide_by_sum(num[j],den)
        for i in range(m+1,j):
            term = times_power(h,powers[j-i-1])
            for s in range(6):
                num[i][s] += term[s]
        for i,v in enumerate(times_power(h,(a,b,c,d,e,f))):
            result[i] += j*v
    return result


def at_one(k):
    w = {}
    for i in range(k,1,-1):
        t = sum(z*(F(j,j-1)**i-1) for j,z in w.items())
        w[i] = (1-t)/(F(i,i-1)**i-1)
    return 1+sum(w.values())


# Left endpoints of isolating intervals in units of 10^-13.
RATES = {20:14927542541817, 50:18644645985145,
         100:20816583090837, 200:24041731303228}


def potential(k):
    # No stationary point can be a maximum. The derivative is continuous
    # across integer rates >=2 and has a possible corner at rate 1.
    def check(m,l,r):
        _,_,c,d,e,_ = jet(k,m,l,r)
        if d < 0 or c > 0 or e > 0:
            return
        s = (l+r)//2
        assert l < s < r
        check(m,l,s)
        check(m,s,r)

    if k not in RATES:
        assert jet(k,0,S,S)[3] < 0 < jet(k,1,S,S)[2]
        lo = hi = at_one(k)
        print(f"K={k}  a=1  exact potential {lo}", flush=True)
    else:
        delta = S//10**13
        l = RATES[k]*delta
        r = l+delta
        m = l//S
        p,q,c,d,_,_ = jet(k,m,l,l)
        assert d < 0 < jet(k,m,r,r)[2] and jet(k,m,l,r)[4] > 0
        lo,hi = F(p*S+c*delta,S*S), F(q,S)
        assert hi-lo < F(1,10**18)
        print(f"K={k}  unique root in ({fmt(F(l,S),13)}, {fmt(F(r,S),13)})"
              f"  potential in [{fmt(lo,17)}, {fmt(hi,17,True)}]", flush=True)
    for m in range(-(-hi//1)):
        check(m,m*S,(m+1)*S)
    return lo,hi


def fmt(x, digits=9, up=False):
    q = 10**digits
    n = -(-x*q//1) if up else x*q//1
    return f"{n//q}.{n%q:0{digits}d}"


def main():
    assert Q % SCALE == 0
    roots,rows,root = small_games()
    print(f"Six-label rule and trees verified, kappa6 = {CORE}", flush=True)
    lower = {6:CORE, **lower_bounds(roots)}
    upper = {6:CORE, **{k:check_tail(k) for k in RULES}}
    # Exercise the streaming implementation separately from the proof.
    for k,budget in upper.items():
        for r in (1, 6, min(7,k), k):
            charge = stopping_rule(k,rows,root)
            earned = F(0)
            for i in range(r):
                spent = F(0)
                for j in range(k,r-1,-1):
                    w = charge(i,j)
                    assert w >= 0
                    spent += w
                    earned += w/j
                assert spent <= budget
            assert earned >= 1
    assert lower[200] > F(23519,10000) and upper[200] < F(36,10)
    print("Tail certificates and overlapping lotteries verified", flush=True)
    pot = {k:potential(k) for k in upper}
    print("K   lower (floor) upper (ceil)   optimal pot [floor,ceil]   gain >=   H_K (ceil)")
    for k,b in upper.items():
        l,h = pot[k]
        H = sum(F(1,i) for i in range(1,k+1))
        assert lower[k] <= b < l <= h < H
        gain = 100*(1-b/l)
        print(f"{k:<3} {fmt(lower[k])}   {fmt(b,10,True)}   "
              f"[{fmt(l)},{fmt(h,9,True)}]   {fmt(gain,2):>5}%    {fmt(H,6,True)}")
    print("PASS")


if __name__ == "__main__":
    main()
