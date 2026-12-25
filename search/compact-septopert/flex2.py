exec(open('flex.py').read().split("import sys")[0])
def flexR(n,face,keep):
    C=cons(n);b1=cx(n,(0,0,1)) if (n[0],n[1])!=(0,0) else (1,0,0);b2=cx(n,b1);rows=[]
    for d,t in C.items():
        for s in t:
            if set(t)==set(face) and s not in keep: continue
            rows.append(list(cx(V[s],d))+[dt(d,b1),dt(d,b2)])
    rays=set()
    for q in combinations(range(len(rows)),4):
        v=nul([rows[i] for i in q],5)
        if v is None:continue
        for sg in(1,-1):
            w=[sg*x for x in v]
            if all(dt(r,w)<=0 for r in rows):
                m=max(abs(x) for x in w[:3]) or max(abs(x) for x in w);rays.add(tuple(x/m for x in w[:3]))
    return rays
S=lambda r:[tuple(str(x) for x in w) for w in r]
for t in [Fr(1,100),Fr(1,10),Fr(2,10),Fr(3,10),Fr(4,11),Fr(38,100)]:
    n=(Fr(1),Fr(0),-t)
    for k in combinations((0,2,6),2): print('arc t=%s keep %s'%(t,k),S(flexR(n,(0,2,6),k)))
for ps in [Fr(0),Fr(1,50),Fr(1,20),Fr(8,100),Fr(1,10),Fr(12,100),Fr(15,100),Fr(1,5)]:
    # views with n.(1,-2,1)=0: n = (2,1,0)+psi*(-1,2,5)
    n=(2-ps,1+2*ps,5*ps)
    for k in combinations((0,2,4),2): print('P psi=%s'%ps,'p,q=%.3f %.3f'%(float(n[1]/n[0]),float(n[2]/n[0])),k,S(flexR(n,(0,2,4),k)))
