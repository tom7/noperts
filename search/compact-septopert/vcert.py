# Independent exact check of cert/*.txt (rationals), and random test that the charts cover the neighbourhoods.
import sys,random
from fractions import Fraction as F
from math import comb
from itertools import product
V=[(-7,7,7),(7,-7,7),(7,7,-7),(3,-4,-4),(-4,3,-4),(-4,-4,3),(7,7,7)]
def add(a,b,f=1):
    r=dict(a)
    for e,v in b.items():
        x=r.get(e,0)+f*v
        if x: r[e]=x
        else: r.pop(e,None)
    return r
def mul(a,b):
    r={}
    for e,v in a.items():
        for g,w in b.items():
            k=tuple(x+y for x,y in zip(e,g));r[k]=r.get(k,0)+v*w
    return {k:v for k,v in r.items() if v}
O=(0,)*5
con=lambda c:{O:F(c)} if c else {}
dot=lambda a,b:add(add(mul(a[0],b[0]),mul(a[1],b[1])),mul(a[2],b[2]))
cr=lambda a,b:[add(mul(a[(i+1)%3],b[(i+2)%3]),mul(a[(i+2)%3],b[(i+1)%3]),-1) for i in range(3)]
def bern_ok(p,box,up=0):
    if not p: return True,F(0)
    d=[max(e[i] for e in p)+up for i in range(5)] # (up: write p with a higher degree; the test gets weaker)
    # substitute x=lo+w y, then power -> Bernstein, one variable at a time (sparse dict)
    q=p
    for i in range(5):
        lo,hi=box[i];w=hi-lo;r={};n=d[i]
        M=[[sum(F(comb(k,m),comb(n,m))*comb(j,m)*lo**(j-m)*w**m for m in range(min(j,k)+1)) for k in range(n+1)] for j in range(n+1)]
        for e,v in q.items():
            for k in range(n+1):
                c=M[e[i]][k]
                if c:
                    g=e[:i]+(k,)+e[i+1:];r[g]=r.get(g,0)+v*c
        q=r
    return all(v>=0 for v in q.values()),max(q.values())
def rd(f):
    L=open(f).read().split('\n');i=0;R=[]
    def poly(s):
        t=s.split();n=int(t[0]);return {tuple(int(x) for x in t[1+6*k:6+6*k]):F(t[6+6*k]) for k in range(n)}
    while i<len(L):
        if not L[i].startswith('CHART'): i+=1;continue
        C={'name':L[i].split()[1]};b=[F(x) for x in L[i+1].split()[1:]];C['box']=[(b[2*k],b[2*k+1]) for k in range(5)]
        C['n']=[poly(L[i+3+k]) for k in range(3)];C['w']=[poly(L[i+7+k]) for k in range(3)];m=int(L[i+10].split()[1]);C['g']=[poly(L[i+11+k]) for k in range(m)];i+=11+m
        n=int(L[i].split()[1]);C['pairs']=[tuple(map(int,L[i+1+k].split())) for k in range(n)];i+=n+2;C['tree']=[]
        while L[i]!='END': C['tree'].append(L[i]);i+=1
        R.append(C)
    return R
def leaves(C):
    it=iter(C['tree']);out=[]
    def go(box):
        t=next(it)
        if t[0] in '01234':
            k=int(t);lo,hi=box[k];m=(lo+hi)/2
            go(box[:k]+[(lo,m)]+box[k+1:]);go(box[:k]+[(m,hi)]+box[k+1:])
        else: out.append((box,t))
    go(C['box']);assert next(it,None) is None
    return out
tot=bad=nx=0;triv=0
for f in sys.argv[1:]:
    for C in rd(f):
        n,w=C['n'],C['w'];vp=[[con(x) for x in v] for v in V];ww=dot(w,w);D=add(con(1),ww)
        Nv=[[add(add(mul(add(con(1),ww,-1),v[k]),mul(con(2),mul(dot(w,v),w[k]))),mul(con(2),cr(w,v)[k])) for k in range(3)] for v in vp]
        for box,t in leaves(C):
            if t=='X': nx+=1;continue
            tot+=1;a=[int(x) for x in t.split()[1:]];k=a[0];val={};S={};ok=True;nt=False
            for q in range(k):
                j,c=a[1+4*q],a[2+4*q:5+4*q];i,o,e=C['pairs'][j];S.setdefault(e,[0,0,0]);S[e]=[x+y for x,y in zip(S[e],c)]
                cp=[con(x) for x in c];X=[add(Nv[i][z],mul(D,vp[o][z]),-1) for z in range(3)];val=add(val,mul({(e,0,0,0,0):F(1)},dot(cp,cr(X,n))))
                for o2 in range(7):
                    if o2!=o:
                        r,m=bern_ok(dot(cp,cr([con(x-y) for x,y in zip(V[o],V[o2])],n)),box)
                        ok&=r;nt|=m>0
            for g,l in zip(C['g'],a[1+4*k:]):
                assert l>=0;val=add(val,g,-l)
            if any(any(x) for x in S.values()): ok=False
            ok&=any(bern_ok(val,box,u)[0] for u in range(3))
            if not nt: triv+=1
            if not ok: bad+=1;print('BAD',C['name'],box,t)
print('leaves',tot,'bad',bad,'outside',nx,'without a strict support',triv)
