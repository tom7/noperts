# random test: every pose of a neighbourhood (chamber q<=p) lies in a box of a local certificate (float)
import random,sys
sys.argv=['x'];exec(open('vcert.py').read().split("tot=bad=nx=0")[0])
random.seed(4)
def ev(p,x):
    s=0
    for e,v in p.items():
        t=float(v)
        for i in range(5): t*=x[i]**e[i]
        s+=t
    return s
A={k:rd('cert/%s.txt'%k) for k in ['A1','A2','P','R','G','M','U','R0']}
def inv(rows,b):
    """b = y0 r0 + y1 r1 + y2 r2"""
    c=lambda a,d:(a[1]*d[2]-a[2]*d[1],a[2]*d[0]-a[0]*d[2],a[0]*d[1]-a[1]*d[0]);dd=lambda a,d:sum(x*y for x,y in zip(a,d))
    k=[c(rows[1],rows[2]),c(rows[2],rows[0]),c(rows[0],rows[1])];D=dd(rows[0],k[0]);return [dd(z,b)/D for z in k]
def crs(a,d): return (a[1]*d[2]-a[2]*d[1],a[2]*d[0]-a[0]*d[2],a[0]*d[1]-a[1]*d[0])
def chartpts(name,view,w):
    """solve for chart coordinates directly from the definitions"""
    out=[]
    for C in A[name]:
        m=C['name'][len(name) if name!='R0' else 1:];reg,vf,rf=int(m[0]),int(m[1]),int(m[2]);out.append((C,reg,vf,rf))
    return out
B={'M':((1,0,-1),(0,1,0),(0,0,1),[(0,1,0),(1,0,1),(1,0,-1)]),'A1':((1,1,1),(1,1,-2),(2,0,-2),[(1,-1,0),(1,1,-2),(1,1,1)]),'A2':((1,1,1),(2,0,-2),(1.5,-.75,-.75),[(1,-1,0),(1,1,-2),(1,1,1)]),
 'U':((1,0,0),(0,1,0),(0,0,1),[(0,1,0),(0,0,1),(1,0,0)]),'G':((11,4,-3),(0,11,0),(0,0,11),[(1,0,0),(0,1,0),(0,0,1)])}
KA={'M':.5,'A1':1,'A2':1,'U':.5,'G':.5};SG={'M':.25,'A1':1/16,'A2':1/16,'U':.125,'G':1/16};LA={'M':4,'U':8}
def coords(name,n,w):
    if name in B:
        e,b1,b2,W=B[name];y=inv([e,b1,b2],n);t=(y[1]/y[0],y[2]/y[0]);u=[z/KA[name] for z in inv(W,w)];la=LA.get(name,0)
        d=max(abs(t[0]),abs(t[1]))
        # region 2 at s=d: weighted size
        def sc(s): return [u[0]/s,u[1]/s,u[2]/s/(la*s if la else 1)]
        z=sc(d) if d>0 else [9,9,9];r=max(map(abs,z))
        if r<=1:
            k=0 if abs(t[0])==d else 1;vf=2*k+(t[k]<0);o=t[1-k]/d;j=max(range(3),key=lambda i:abs(z[i]));q=[z[i]/r for i in range(3) if i!=j] if r else [0,0]
            return (2,vf,2*j+(z[j]<0)),(d,o,r,*q)
        s=max(abs(u[0]),abs(u[1]),abs(u[2]) if not la else (abs(u[2])/la)**.5);z=sc(s);j=max(range(3),key=lambda i:abs(z[i]));return (1,0,2*j+(z[j]<0)),(s,t[0]/s,t[1]/s,*[z[i] for i in range(3) if i!=j])
    e,b2,b1=((1,0,0),(0,0,-1),(0,1,0)) if name[0]=='R' else ((2,1,0),(-1,2,5),(1,-2,1));ka=.5 if name[0]=='R' else 1
    y=inv([e,b2,b1],n);t=y[1]/y[0];x=y[2]/y[0];u=[z/ka for z in w];m=max(map(abs,u));d=abs(x);j=max(range(3),key=lambda i:abs(u[i]))
    if m<=d: r=m/d;return (2,int(x<0),2*j+(u[j]<0)),(d,t,r,*[u[i]/m for i in range(3) if i!=j])
    return (1,0,2*j+(u[j]<0)),(m,t,x/m,*[u[i]/m for i in range(3) if i!=j])
D={}
for k,cs in A.items():
    for C in cs:
        m=C['name'][-3:];D[k,(int(m[0]),int(m[1]),int(m[2]))]=(C,[([(float(a),float(b)) for a,b in bx],t) for bx,t in leaves(C)])
def look(name,n,w):
    key,x=coords(name,n,w)
    if (name,key) not in D: return 'nochart '+str(key)
    C,L=D[name,key]
    nn=[ev(p,x) for p in C['n']];ww=[ev(p,x) for p in C['w']]
    assert max(map(abs,crs(nn,n)))<1e-9 and max(abs(a-b) for a,b in zip(ww,w))<1e-9,(name,key,x)
    for bx,t in L:
        if all(a-1e-9<=y<=b+1e-9 for (a,b),y in zip(bx,x)): return 'X' if t=='X' else 'ok'
    return 'miss %s %s'%(key,x)
from collections import Counter
U=random.uniform
def sz(): return 10**U(-3,0)
for k in range(5):
    c=Counter()
    for _ in range(20000):
        a=sz();b=sz() if random.random()<.7 else 1
        if k==0: p,q=U(-1,1)*a/4,-1+U(0,1)*a/4;z=[U(-1,1)*b/8 for _ in range(3)];w=(z[1]+z[2],z[0],z[1]-z[2])
        elif k==1:
            t1,t2=U(0,1)*a/16,U(0,1)*a/16;n=(1+t1+t2,1-t1+t2,1-2*t2);p,q=n[1]/n[0],n[2]/n[0];z=[U(-1,1)*b/16 for _ in range(3)];w=(z[0]+z[1]+z[2],-z[0]+z[1]+z[2],-2*z[1]+z[2])
        elif k==2: p,q=U(-1,1)*a/8,U(-3/8,1/8)*(a if random.random()<.5 else 1);w=[U(-1,1)*b/16 for _ in range(3)]
        elif k==3: t,x=U(-1/32,1/8),U(-1,1)*a/16;n=(2-t+x,1+2*t-2*x,5*t+x);p,q=n[1]/n[0],n[2]/n[0];w=[U(-1,1)*b/16 for _ in range(3)]
        else: p,q=4/11+U(-1,1)*a/16,-3/11+U(-1,1)*a/16;w=[U(-1,1)*b/32 for _ in range(3)]
        if not(-1<=q<=p<=1): continue
        n=(1,p,q);w=tuple(w)
        if k==0: r=look('M',n,w)
        elif k==1: r=look('A1' if p+0*q>=0 and 1-2*p+q<=1e-15*0+0 else 'A2',n,w)
        elif k==2:
            if q<-1/8: r=look('R',n,w)
            else:
                r=look('U',n,w)
                if r.startswith('nochart (2, 3, 3)'): r='R0:'+look('R0',n,w)
        elif k==3: r=look('P',n,w)
        else: r=look('G',n,w)
        c[r if len(r)<30 else r[:30]]+=1
    print(k,c.most_common(6))
