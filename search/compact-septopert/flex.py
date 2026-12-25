from fractions import Fraction as Fr
from itertools import combinations
V=[(-7,7,7),(7,-7,7),(7,7,-7),(3,-4,-4),(-4,3,-4),(-4,-4,3),(7,7,7)]
cx=lambda a,b:(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
dt=lambda a,b:sum(x*y for x,y in zip(a,b))
def nul(rows,n):
    M=[list(map(Fr,r)) for r in rows];piv=[];r=0
    for c in range(n):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r];q=M[r][c];M[r]=[x/q for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                f=M[i][c];M[i]=[x-f*y for x,y in zip(M[i],M[r])]
        piv.append(c);r+=1
        if r==len(M):break
    free=[c for c in range(n) if c not in piv]
    if len(free)!=1:return None
    v=[Fr(0)]*n;v[free[0]]=Fr(1)
    for i,c in enumerate(piv):v[c]=-M[i][free[0]]
    return v
def cons(n):
    # supporting edges of the shadow: directions d=n x (vi-vj) with all points on one side; all tight vertices
    C={}
    for i,j in combinations(range(7),2):
        e=[a-b for a,b in zip(V[i],V[j])];d=cx(n,e)
        if d==(0,0,0):continue
        for s in(1,-1):
            dd=tuple(s*x for x in d);h=[dt(dd,v) for v in V];m=max(h)
            if h[i]==m:
                l=max(abs(x) for x in dd);k=tuple(Fr(x)/l for x in dd)
                C[k]=[q for q in range(7) if h[q]==m]
    return C
def flex(n):
    C=cons(n);b1=cx(n,(0,0,1)) if (n[0],n[1])!=(0,0) else (1,0,0);b2=cx(n,b1)
    rows=[]
    for d,t in C.items():
        for s in t: rows.append(list(cx(V[s],d))+[dt(d,b1),dt(d,b2)]) # d.(w x s)=w.(s x d)
    rays=set()
    for q in combinations(range(len(rows)),4):
        v=nul([rows[i] for i in q],5)
        if v is None:continue
        for sg in(1,-1):
            w=[sg*x for x in v]
            if all(dt(r,w)<=0 for r in rows):
                m=max(abs(x) for x in w[:3]) or max(abs(x) for x in w);rays.add(tuple(x/m for x in w[:3]))
    return C,rays
import sys
for name,n in [('U',(1,0,0)),('arc.1',(10,0,-1)),('arc.3',(10,0,-3)),('arc4/11',(11,0,-4)),('arc.4',(10,0,-4)),('off arc',(100,1,-30)),('off arc-',(100,-1,-30)),('A',(1,1,1)),('P',(2,1,0)),('P-',(21,10,-1)),('P+',(200,103,6)),('P+.05',(100,55,10)),('P+.1',(100,60,20)),('P.8',(100,65,30)),('M',(1,0,-1)),('near P',(100,51,0)),('G',(11,4,-3))]:
    C,r=flex(tuple(map(Fr,n)));print(name,n,'edges',[t for t in C.values()],'\n   flexes',[tuple(str(x) for x in w) for w in r])
