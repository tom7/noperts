exec(open('flex2.py').read().split("S=lambda")[0])
S=lambda r:[tuple(str(x) for x in w) for w in r]
for ps in [Fr(-1,20),Fr(-1,100),Fr(1,1000),Fr(1,100),Fr(1,50),Fr(1,40),Fr(3,100),Fr(1,30),Fr(35,1000),Fr(36,1000),Fr(4,100),Fr(45,1000)]:
    n=(2-ps,1+2*ps,5*ps)
    r=flexR(n,(0,2,4),(0,2));print('psi',ps,'q=%.4f'%float(n[2]/n[0]),S(r),[tuple(round(float(x),4) for x in w) for w in r],'n.w',[str(dt(n,w)) for w in r])
for t in [Fr(-1,20),Fr(0)]:
    n=(Fr(1),Fr(0),-t);print('arc t',t,[ (k,S(flexR(n,f,k))) for f in ((0,2,6),(0,1,6)) for k in combinations(f,2)])
