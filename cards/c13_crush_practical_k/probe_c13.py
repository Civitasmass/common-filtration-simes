"""Certified corrections. Run this file with assertions enabled. All certificate arithmetic is exact."""
import json
import sys
from bisect import bisect_left
from fractions import Fraction as F
from functools import cache
from itertools import accumulate
from math import comb, factorial, prod
from pathlib import Path

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
sys.path[:0] = [str(ROOT.parent / 'c5_allk_admissibility_asymptotics'),
                str(ROOT.parent / 'c9_practical_k')]
import probe_c5 as c5
import probe_c9 as old

KS = (6,7,8,10,20,50,100,200,500,1000)

# Upper certificates. A row of the seven-label table encodes one transition
# for each slot. Permutations map child slots to parent slots.
D=10**6
Q=10**22


@cache
def book():
    return (ROOT/'seven.txt').read_bytes().splitlines()


def edge(m, row, i):
    if row[i]==b'.':
        return None
    a=i
    while row[a]==b'=':
        a-=1
    child,j,p=map(int,row[a].split(b'/'))
    r=m[i]-1
    l=m.index(r+1)
    perm=list(range(7))
    perm[i],perm[a]=perm[a],perm[i]
    perm[l],perm[a]=perm[a],perm[l]
    perm.insert(j,perm.pop(l))
    nxt=list(m)
    nxt[l]=r
    assert m[i]==m[a] and 0<=j<=l and nxt[j]==r and 0<=p<=D
    return child,p,perm,tuple(nxt)


def verify7():
    rows=book()
    saved={}
    def check(h,m):
        if (h,m) in saved:
            return saved[h,m]
        b=[0]*7
        row=rows[h].split()
        assert len(row)==7 and row[0]!=b'='
        for i,d in enumerate(m):
            r=d-1
            move=edge(m,row,i)
            if move is None:
                b[i]=max(b[i],r*Q)
            else:
                child,p,perm,nxt=move
                assert 0<=child<h and sum(x<=r for x in nxt)<r
                for u,v in zip(perm,check(child,nxt)):
                    num=p*v+(r*(D-p)*Q if u==i else 0)
                    b[u]=max(b[u],-(-num//D))
        saved[h,m]=b
        return b
    answer=max(check(len(rows)-1,(8,)*7))
    saved.clear()
    return answer


SMALL=[0,F(1),F(4,3),F(3,2),F(1920,1193),F(79293900000,46996167149),old.CORE]
SEVEN=18258899343661673258304


@cache
def schedule(k):
    """p[j][h] is the direct gain for ordinal h, in units of 1/Q."""
    b=[-(-x*Q//1) for x in SMALL]+[SEVEN]
    p=[None]*8
    for j in range(8,k+1):
        w=[0]*(j+1)
        w[j]=Q
        for h in range(j-1,0,-1):
            w[h]=w[h+1]*(j*Q-b[h])//(j*Q)
        z=sum(w)
        w=[-(-v*Q//z) for v in w]
        assert min(w[1:])>0 and sum(w)>=Q
        # For each arrival, bound direct cost plus all child reserves.
        due=peak=0
        for h in range(j,0,-1):
            peak=max(peak,j*w[h]*Q+due)
            due+=w[h]*b[h-1]
        b.append(-(-peak//Q))
        assert b[j]<=j*Q
        p.append(w)
    return p,b


def reserve_floor(core):
    # Dual multipliers for the restricted recursion, through dimension 200.
    lower=[x*Q//1 for x in core]
    for k in range(len(core),201):
        s=0
        for b in lower:
            assert 0<=b<k*Q and b*s<Q*Q
            s=-(-(Q*Q+(k*Q-b)*s)//(k*Q))
        lower.append(Q*Q//s)
    return F(lower[-1],Q)


def correction(k):
    if k<=6:
        return SMALL[k]
    return F(schedule(k)[1][k]+(k**3 if k>7 else 0),Q)


def anytime_simes(k,alpha):
    """Feed nonnegative rational observations via update(i, x), labels 0..k-1."""
    threshold=correction(k)*k/F(alpha)
    unseen=[k]*k
    counts=[0]*(k+1)
    stopped=False
    def update(i,x):
        nonlocal stopped
        x=F(x)
        while not stopped and unseen[i] and unseen[i]*x>=threshold:
            j=unseen[i]
            unseen[i]-=1
            counts[j]+=1
            stopped=counts[j]>=j
        return stopped
    return update


@cache
def small(t):
    if t==6:
        nodes,rows=json.loads((ROOT/'six.json').read_bytes())
        ri,rw=len(nodes)-1,len(rows)-1
    else:
        path=ROOT.parent/'c3_simes_exact_admissibility'/f'kappa{t}_cert.json'
        data=json.loads(path.read_bytes())
        nodes,rows=data['primal'],data['dual']
        ri,rw=data['primal_root'],data['dual_root']
    trees=[]
    for a in nodes:
        if len(a)==3:
            i,p,q=a
            trees.append((i,F(p,q)))
        else:
            p,q,l,r=a
            trees.append((F(p,q),trees[l],trees[r]))
    return trees[ri],[[(i,F(n,d),h) for i,n,d,h in row] for row in rows],rw


def elementary(t):
    if t==1:
        return lambda i,r:F(1)
    names=[]
    if t==7:
        node=len(book())-1
        m=(8,)*7
        due=F(1)
        def seven(i,r):
            nonlocal node,m,due,names
            if node is None:
                return 0
            if r==7:
                names.append(i)
            a=names.index(i)
            assert m[a]==r+1
            move=edge(m,book()[node].split(),a)
            if move is None:
                node=None
                return r*due
            node,p,perm,m=move
            names=[names[u] for u in perm if u<len(names)]
            w=r*due*F(D-p,D)
            due*=F(p,D)
            return w
        return seven

    _,rows,node=small(t)
    left=[F(1)]*t
    def charge(i,r):
        nonlocal node
        if node is None:
            return 0
        if r==t:
            names.append(i)
        a=names.index(i)
        for u,w,child in rows[node]:
            if u==a:
                node=child
                if t==6:
                    w=left[a]*(1-w)
                left[a]-=w
                return SMALL[t]*w
        node=None
        return SMALL[t]*left[a]
    return charge


def stopping_rule(k):
    """Return charge(i, j) for tokens through the first trigger, zero-based i."""
    p,_=schedule(k)
    small_rules={t:elementary(t) for t in range(1,min(k,7)+1)}
    incoming=[[0]*k+[Q] for _ in range(k)]
    count=[0]*(k+1)
    def charge(i,j):
        v=incoming[i]
        if j<=7:
            weight=sum(v[t]*game(i,j) for t,game in small_rules.items() if t>=j)
            return F(weight,Q)
        count[j]+=1
        h=count[j]
        x=v[j]
        if not x:
            return F(0)
        row=p[j]
        # Aggregate every copy with the same child size on this label.
        for t in range(h,j):
            v[t] += -(-x*row[t+1]//Q)
        return F(-j*(-x*row[h]//Q),Q)
    return charge


# Lower certificates. A seed line gives the position and achieved denominator,
# followed on nonleaves by two child indices and their source positions.
U=10**17


def seed(k):
    rows=[list(map(int,line.split())) for line in (ROOT/f'{k}.seed').read_text().splitlines()]
    val=[]
    for index,row in enumerate(rows):
        i,r,*rest=row
        assert 0<=i<k and 1<=r<=k
        y=-(-U//r)
        if not rest:
            v=[0]*k
            v[i]=y
        else:
            l,h,ia,ib=rest
            assert 0<=l<index and 0<=h<index
            def get(z,j):
                w=val[z][:]
                w.insert(i,w.pop(j))
                return w
            a,b=get(l,ia),get(h,ib)
            if a[i]<=y or b[i]>=y:
                v=a if a[i]<=y else b
            else:
                p=y-b[i]
                t=a[i]-b[i]
                v=[z-(z-x)*p//t for x,z in zip(a,b)]
            v[i]=max(v[i],y)
        val.append(v)

    seen={}
    def check(node,m):
        i,r,*rest=rows[node]
        if not rest and r==1:
            return
        assert m[i]==r+1
        u=m[:i]+(r,)+m[i+1:]
        if not rest:
            assert sum(z<=r for z in u)>=r
            return
        if node in seen:
            assert seen[node]==m
            return
        seen[node]=m
        l,h,ia,ib=rest
        for j in (ia,ib):
            assert 0<=j<=i and all(z==r for z in u[j:i+1])
        check(l,u)
        check(h,u)
    check(len(rows)-1,(k+1,)*k)
    return sorted(val[-1],reverse=True)


def ladder(k,V):
    """Retired count a[d] at price 1/a[j]. Only build vectors used at the root."""
    h=min(k,120)
    a=[(k*i+h//2)//h for i in range(h+1)]
    choices=[[] for _ in range(k+1)]
    for n,v in V.items():
        total=sum(v)
        for m,q in enumerate(accumulate(v),1):
            p=m*U
            if p>k*q:
                break
            t=bisect_left(a,-(-p//q))
            choices[m].append((n,p,q,t,total))
    # Only search scores. The grid root itself is certified below.
    cost=[[0]*(h+2) for _ in a]
    tail=[[0]*(h+2) for _ in a]
    actions={}
    for d in range(h-1,-1,-1):
        for j in range(h,d,-1) if d else [1]:
            m=a[j]-a[d]
            best=m*U+tail[j][j+1]
            action=(j,0,a[j],1,j)
            for e in range(d+1,h+1):
                for n,p,q,t,total in choices[a[e]-a[d]]:
                    if n>k-a[d]:
                        break
                    if e>=j and p<=q*a[e]:
                        continue
                    r=max(j,t)
                    g=cost[e][r]
                    score=tail[e][r+1]+a[r]*g+(total-g)*p//q
                    if score<best:
                        best=score
                        action=(e,n,p,q,r)
            actions[d,j]=action
            cost[d][j]=-(-best//k)
            tail[d][j]=tail[d][j+1]+(a[j]-a[j-1])*cost[d][j]

    # Unnormalized sum of loss vectors over the indicated price intervals.
    @cache
    def suffix(d,j):
        if j>h:
            return [0]*(k-a[d])
        u=build(d,j)
        v=suffix(d,j+1)
        w=a[j]-a[j-1]
        return [w*x+y for x,y in zip(u,v)]

    @cache
    def build(d,j):
        e,n,p,q,r=actions[d,j]
        m=a[e]-a[d]
        assert 0<=d<j<=r<=h and d<e<=r and 0<p<=a[r]*q
        if n:
            assert e<r and m<=n<=k-a[d]
            assert p==m*U and q==sum(V[n][:m])
            win=V[n][m:]+[0]*(k-a[d]-n)
        else:
            assert e==j==r and p==a[j] and q==1
            win=[0]*(k-a[e])
        rest=suffix(e,r+1)
        loss=build(e,r) if p<a[r]*q else [0]*len(win)
        assert len(loss)==len(win)==len(rest)==k-a[e]
        result=[-(-U//k)]*m
        # Formula (3), with each coordinate rounded upwards.
        result.extend(-((p*(y-x)-(a[r]*y+z)*q)//(k*q))
                      for x,y,z in zip(win,loss,rest))
        return sorted(result,reverse=True)

    result=build(0,1)
    suffix.cache_clear()
    build.cache_clear()
    return result


def lower(roots):
    V={i:[-(-x*U//1) for x in v] for i,v in enumerate(roots) if i}
    for k in range(7,12):
        V[k]=seed(k)
    dims=set(range(12,24))
    n=23
    while n<1000:
        n=(106*n+50)//100
        if n<1000:
            dims.add(n)
    for k in sorted(dims|{50,100,200,500,1000}):
        V[k]=ladder(k,V)

    return {k:F(U,sum(v)) for k,v in V.items()}


# Global optimality of the rate. Endpoint and local derivative intervals use
# the integer jets of probe_c9. This interpolation test handles whole branches.
S=10**46
N=48


def eval_upper(k,m,i):
    # Enclose P(m+i/(N-1)) or majorize on |a-(m+1/2)|=1 for i=None
    upper=[0]*(k+1)
    lower=upper.copy()
    upper[k]=lower[k]=S
    if i is None:
        a,b=2*m-1,2
        low=0
        high=(2*m+3)*S//2
    else:
        b=N-1
        a=m*b+i
        low=a*S//b
        high=-(-a*S//b)
    for j in range(k,m,-1):
        v=j*b
        u=v-a
        # d=sum(u/v)^t, bounded using a single exact power
        z=v**j
        p=u**j
        d,den=(z-p)*v*S,z*a
        if den<0:
            d,den=-d,-den
        dl,dh=(d//den,-(-d//den)) if den else (j*S,j*S)
        if i is None:
            dc=(z-(u-2)**j)*v*S//(z*(a+2))
            dl=2*dc-dh
        assert dl>0
        x=lower[j]*S//dh
        y=-(-upper[j]*S//dl)
        low+=j*p*x//z
        high+=-(-j*p*y//z)
        for h in range(j-1,m,-1):
            lower[h]+=x
            upper[h]+=y
            x=x*u//v
            y=-(-y*u//v)
    return low,high


@cache
def matrix():
    n=N-1
    rows=[]
    for i in range(N):
        row=[1]
        for j in range(N):
            if j==i:
                continue
            row=[-j*x+(n-j)*y for x,y in zip(row+[0],[0]+row)]
        rows.append([(-1)**(n-i)*comb(n,i)*v for v in row])
    return list(zip(*rows))


def global_branch(k,m):
    """Certify a derivative sign or positive curvature on each closed piece."""
    n=N-1
    M=eval_upper(k,m,None)[1]
    d=prod(1-F(n-2*i,2*n)**2 for i in range(N//2))
    W=F(factorial(n),n**N)
    err=-(-(M*W*(2*N*N*n*n+8*N*n+16)/d)//1)
    vals=[eval_upper(k,m,i) for i in range(N)]
    lo=[]
    hi=[]
    for j,row in enumerate(matrix()):
        den=factorial(n)*comb(n,j)
        lo.append(sum(c*(l if c>=0 else h) for c,(l,h) in zip(row,vals))//den)
        hi.append(-(-sum(c*(h if c>=0 else l) for c,(l,h) in zip(row,vals))//den))

    # Derivatives on the current local [0,1] coordinate. Subdivision
    # also shrinks the analytic errors, so retaining their old bounds is safe.
    def check(x,y,e):
        a=[n*(u-v) for u,v in zip(x[1:],y)]
        b=[n*(u-v) for u,v in zip(y[1:],x)]
        if min(a)>e or max(b)<-e or min((n-1)*(u-v) for u,v in zip(a[1:],b))>e:
            return
        def split(z):
            l=[]
            r=[]
            for s in range(N):
                l.append(z[0]<<(n-s))
                r.append(z[-1]<<(n-s))
                z=[a+b for a,b in zip(z,z[1:])]
            return l,r[::-1]
        xl,xr=split(x)
        yl,yr=split(y)
        check(xl,yl,e<<n)
        check(xr,yr,e<<n)
    check(lo,hi,err)


def stream(k):
    alpha=F(1,20)
    b=correction(k)
    for r in sorted({1,2,5,min(k,6),min(k,7),k}):
        test=anytime_simes(k,alpha)
        charge=stopping_rule(k)
        total=F(0)
        for i in range(r):
            spent=F(0)
            assert not test(i,0)
            for j in range(k,r-1,-1):
                w=charge(i,j)
                assert w>=0
                spent+=w
                total+=w/j
                assert test(i,k*b/(alpha*j))==(i==r-1 and j==r)
            assert spent<=b
        assert total>=1
    r=min(4,k)
    charge=stopping_rule(k)
    spent=[F(0)]*k
    total=F(0)
    for j in range(k,r-1,-1):
        size=min(j-1,r+2) if j>r else r
        for h in range(size):
            i=h if j%2 else size-1-h
            w=charge(i,j)
            assert w>=0
            total+=w/j
            spent[i]+=w
    assert total>=1 and max(spent)<=b
    # Single-observation jumps, repeated observations, boundary and latch.
    test=anytime_simes(k,alpha)
    limit=k*b/alpha
    for i in range(k-1):
        assert not test(i,limit/k)
        assert not test(i,limit/k)
    assert test(k-1,limit/k) and test(0,0)
    test=anytime_simes(k,alpha)
    assert not test(k-1,limit*F(999,1000))
    assert test(k-1,limit)

fmt=old.fmt
RATES={**old.RATES,500:27558772106759,1000:30077806877982}


def potential(k):
    T=old.S
    if k not in RATES:
        assert old.jet(k,0,T,T)[3]<0<old.jet(k,1,T,T)[2]
        lo=hi=old.at_one(k)
        print(f'K={k}  a=1  exact potential {lo}',flush=True)
    else:
        step=T//10**13
        l=RATES[k]*step
        r=l+step
        m=l//T
        p,q,c,d,_,_=old.jet(k,m,l,l)
        assert d<0<old.jet(k,m,r,r)[2] and old.jet(k,m,l,r)[4]>0
        lo,hi=F(p*T+c*step,T*T),F(q,T)
        assert hi-lo<F(1,10**17)
        print(f'K={k}  root in ({fmt(F(l,T),13)}, {fmt(F(r,T),13)})'
              f'  potential in [{fmt(lo,17)}, {fmt(hi,17,True)}]',flush=True)
    for m in range(-(-hi//1)):
        global_branch(k,m)
    return lo,hi


def logs(x):
    # Only called with x>1. Reduce to [1,2] and use log((1+t)/(1-t)).
    def series(y):
        t=(y-1)/(y+1)
        s=sum(2*t**i/i for i in range(1,31,2))
        return s,s+2*t**31/(31*(1-t*t))
    a,b=series(F(2))
    n=0
    while x>2:
        n+=1
        x/=2
    assert 1<=x<=2
    u,v=series(x)
    return F((u+n*a)*10**12//1,10**12),F(-(-(v+n*b)*10**12//1),10**12)


def trend(k,b):
    x,y=logs(F(k))
    p,q=logs(x)[0],logs(y)[1]
    l,h=logs(p)[0],logs(q)[1]
    assert b>q and l>0
    return fmt((b-q)/h,4),fmt((b-p)/l,4,True)


def main():
    roots=[[],[F(1)]]
    for k in range(2,7):
        tree,rows,root=small(k)
        g=1/SMALL[k]
        c5.replay(k,tree,g)
        c5.check_rule(k,g,rows,root)
        roots.append(sorted(c5.values(k)(tree),reverse=True))
    assert verify7()==SEVEN
    print(f'Exact kappa6 = {SMALL[6]}. Seven-label budget = {SEVEN}/{Q}',flush=True)
    oldlo={6:SMALL[6],**old.lower_bounds(roots)}
    oldhi={6:SMALL[6],**{k:old.check_tail(k) for k in old.RULES}}
    print('c9 lower and upper rechecked',flush=True)
    lo=lower(roots)
    hi={k:correction(k) for k in KS}
    # Keep the exact checked values through 6, before padding for reuse.
    lo.update(enumerate(SMALL[1:],1))
    fixed=reserve_floor(SMALL+[F(SEVEN,Q)])
    free=reserve_floor([0]+[lo[i] for i in range(1,24)])
    assert free>F(33,10) and fixed<=hi[200]
    print(f'K=200  separate reserves, floors with fixed core 7 and optimal cores through 23: '
          f'{fmt(fixed,13)}, {fmt(free,13)}',flush=True)
    for k in KS:
        stream(k)
        if k in old.RULES:
            assert oldlo[k]<lo[k]<=hi[k]<oldhi[k]
    print('Tree certificates, schedules and streaming tests passed',flush=True)
    pot={k:potential(k) for k in KS}
    print('Global rate isolation passed')
    print('K    c9 lower    new lower   new upper    c9 upper     optimal potential enclosure   cut >=  H_K up')
    for k in KS:
        x,y=pot[k]
        H=sum(F(1,i) for i in range(1,k+1))
        assert lo[k]<=hi[k]<x<=y<H
        a=fmt(oldlo[k]) if k in oldlo else '-'
        b=fmt(oldhi[k],10,True) if k in oldhi else '-'
        print(f'{k:<4} {a:11} {fmt(lo[k])} {fmt(hi[k],10,True)} {b:12} '
              f'[{fmt(x)},{fmt(y,9,True)}]   {fmt(100*(1-hi[k]/x),2):>5}%  {fmt(H,6,True)}')
    assert hi[200]<F(35,10)
    width=1-(hi[200]-lo[200])/(oldhi[200]-oldlo[200])
    print(f'K=200  width reduction at least {fmt(100*width,2)}%')
    for k in (200,500,1000):
        a,b=trend(k,lo[k])
        c,d=trend(k,hi[k])
        print(f'K={k}  c(lower)=[{a},{b}]  c(upper)=[{c},{d}]')
    print('PASS')


if __name__=='__main__':
    main()
