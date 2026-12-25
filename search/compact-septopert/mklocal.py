"""cert/*.txt (the exact local charts, from local.cc) -> proof/CompactSeptopert/LocalCert.lean, on standard output.

The polynomials N, W and MULT of each chart are compared with the charts of proof/CompactSeptopert/LocalCharts.lean (the table S has the same data).
A summary goes to standard error."""
import os, sys
from fractions import Fraction as F
CD=os.path.join(os.path.dirname(os.path.abspath(__file__)),'cert','')
def toks(f):
    return iter(open(CD+f+'.txt').read().split())
def poly(t):
    d={}
    for _ in range(int(next(t))):
        e=tuple(int(next(t)) for _ in range(5)); d[e]=F(next(t))
    return d
def parse(f):
    t=toks(f); out=[]
    for w in t:
        assert w=='CHART'; c={'name':next(t)}
        assert next(t)=='BOX'; c['box']=[(F(next(t)),F(next(t))) for _ in range(5)]
        assert next(t)=='N'; c['N']=[poly(t) for _ in range(3)]
        assert next(t)=='W'; c['W']=[poly(t) for _ in range(3)]
        assert next(t)=='MULT'; c['M']=[poly(t) for _ in range(int(next(t)))]
        assert next(t)=='PAIRS'; c['P']=[tuple(int(next(t)) for _ in range(3)) for _ in range(int(next(t)))]
        assert next(t)=='TREE'
        def tree():
            w=next(t)
            if w=='X': return 'X'
            if w=='L':
                n=int(next(t)); cs=[tuple(int(next(t)) for _ in range(4)) for _ in range(n)]
                return ('L',cs,[int(next(t)) for _ in c['M']])
            return (int(w),tree(),tree())
        c['T']=tree(); assert next(t)=='END'; out.append(c)
    return out
def add(p,e,v):
    if v: p[e]=p.get(e,0)+v
    if e in p and p[e]==0: del p[e]
def mul(p,q):
    r={}
    for a,x in p.items():
        for b,y in q.items(): add(r,tuple(i+j for i,j in zip(a,b)),x*y)
    return r
def lin(*ps):
    r={}
    for c,p in ps:
        for e,v in p.items(): add(r,e,c*v)
    return r
# e B1 B2 W0 W1 W2 k l q E  (as in LocalCharts.lean), scale of n
S={'M':((1,0,-1),(0,1,0),(0,0,1),(0,1,0),(1,0,1),(1,0,-1),1,4,2,1,1),
'A1':((1,1,1),(1,1,-2),(2,0,-2),(1,-1,0),(1,1,-2),(1,1,1),0,1,1,1,1),
'A2':((4,4,4),(8,0,-8),(6,-3,-3),(1,-1,0),(1,1,-2),(1,1,1),0,1,1,1,4),
'U':((1,0,0),(0,1,0),(0,0,1),(0,1,0),(0,0,1),(1,0,0),1,8,2,1,1),
'R':((1,0,0),(0,1,0),(0,0,-1),(1,0,0),(0,1,0),(0,0,1),0,1,2,1,1),
'P':((2,1,0),(1,-2,1),(-1,2,5),(1,0,0),(0,1,0),(0,0,1),0,1,1,1,1),
'G':((11,4,-3),(0,11,0),(0,0,11),(1,0,0),(0,1,0),(0,0,1),0,1,2,1,1)}
def expect(sp,reg,vf,rf):
    e,B1,B2,W0,W1,W2,k,l,q,E,sc=S[sp]; sgn=-1 if vf&1 else 1; r=reg-1
    if sp in 'RP':
        t=[(e,(0,)*5,1),(B2,(0,1,0,0,0),1),(B1,(1,0,1,0,0) if reg==1 else (1,0,0,0,0),1 if reg==1 else sgn)]
    elif reg==1: t=[(e,(0,)*5,1),(B1,(1,1,0,0,0),1),(B2,(1,0,1,0,0),1)]
    elif vf<2: t=[(e,(0,)*5,1),(B1,(1,0,0,0,0),sgn),(B2,(1,1,0,0,0),1)]
    else: t=[(e,(0,)*5,1),(B1,(1,1,0,0,0),1),(B2,(1,0,0,0,0),sgn)]
    N=[{} for _ in range(3)]
    for v,m,c in t:
        for i in range(3): add(N[i],m,F(c*v[i],sc))
    W=[{} for _ in range(3)]; j=0
    for i,(v,p,ll) in enumerate(((W0,1,1),(W1,1,1),(W2,1+k,l))):
        if rf//2==i: m=(p,0,r,0,0); c=-1 if rf&1 else 1
        else: m=(p,0,r,1,0) if j==0 else (p,0,r,0,1); c=1; j+=1
        for a in range(3): add(W[a],m,F(c*ll*v[a],q))
    return N,W
def gpoly(N,W):
    Y=[N[1],lin((-1,N[0]),(-1,N[2])),N[1]]; wy=lin(*[(1,mul(W[i],Y[i])) for i in range(3)]); nm=lin((1,N[0]),(-1,N[2]))
    return lin(*[(1,mul(y,y)) for y in Y],(-2,mul(nm,wy)),(-1,mul(wy,wy)))
def conv(f,sp):
    res={}; dep=[0]*5; nl=0; cbs=[]
    for c in parse(f):
        nm=c['name'][-3:]; reg,vf,rf=map(int,nm)
        N,W=expect(sp,reg,vf,rf); assert N==c['N'] and W==c['W'],c['name']
        if c['M']:
            g=gpoly(N,W); assert c['M'][0]==g
            if reg==2: assert c['M'][1]==mul(g,{(0,0,1,0,0):F(1)})
        need={'M':(0,1,2),'U':(0,3),'A1':(0,2),'A2':(0,2)}.get(sp,(0,1,2,3))
        if reg==2 and vf not in need: continue
        root=c['box']
        def go(T,bx,d):
            nonlocal nl
            for i in range(5): dep[i]=max(dep[i],d[i])
            if T=='X':
                if sp=='M': i=2 if reg==1 else 1; assert bx[i][1]<=0<root[i][1]
                else: assert sp=='U'; i=1; assert bx[i][1]<root[i][1]
                return '.out 0 %d'%i
            if T[0]=='L':
                nl+=1; E=S[sp][9]; L=[[] for _ in range(E+1)]
                nums=[abs(x) for q in T[1] for x in q[1:]]+T[2]; cb=0
                while 2**cb<max(nums): cb+=1
                cbs.append(cb)
                for k,a,b,cc in T[1]:
                    i,j,e=c['P'][k]
                    if (a,b,cc)!=(0,0,0): L[e].append('⟨%d, %d, %d, %d, %d⟩'%(i,j,a,b,cc))
                l=T[2]+[0,0]
                return '.leaf %d %d %d [%s]'%(cb,l[0],l[1],', '.join('['+', '.join(q)+']' for q in L))
            i,l,r=T; m=(bx[i][0]+bx[i][1])/2; d2=list(d); d2[i]+=1
            bl=list(bx); bl[i]=(bx[i][0],m); br=list(bx); br[i]=(m,bx[i][1])
            return '.split %d (%s) (%s)'%(i,go(l,bl,d2),go(r,br,d2))
        res[nm]=(root,go(c['T'],root,[0]*5))
    print('--',f,'charts',len(res),'leaves',nl,'max depth per coordinate',dep,'max cb',max(cbs),file=sys.stderr)
    return res

# denominators of s and x1, as in LocalCharts.lean; the others are 16
DEN={'M':(4,16),'A1':(16,16),'A2':(16,16),'U':(8,16),'R':(8,8),'P':(64,256),'G':(16,16)}
WHAT={'G':'the view along the edge 0-4','R':'the arc, `1/8 ≤ t ≤ 3/8`','R0':'the arc at `(1, 0, 0)`, `0 ≤ t ≤ 1/8`; only the rotation face 5','U':'the view `(1, 0, 0)`',
 'P':'the strip','M':'the mirror','A1':'the axis, first wedge','A2':'the axis, second wedge'}
print("""module

public import CompactSeptopert.LocalCharts
public import Mathlib.Tactic

@[expose] public section

/-!
# The certificates of the local charts

Made by `search/compact-septopert/local.cc` and `mklocal.py`; this file is generated. A theorem `cG_212` is for region 2, view face 1, rotation face 2 of the charts `G`.
-/

namespace CompactSeptopert.Local

set_option maxRecDepth 100000

""")
for f,sp in (('G','G'),('R','R'),('R0','R'),('U','U'),('P','P'),('M','M'),('A1','A1'),('A2','A2')):
    res=conv(f,sp); D=DEN[sp]+(16,16,16); groups={}
    print('/-! ### %s: %s -/\n'%(f,WHAT[f]))
    for nm,(root,t) in sorted(res.items()):
        reg,vf,rf=nm; fam='cv' if sp in 'RP' else 'pt'
        ch='spec%s.%s'%(sp,fam+'1' if reg=='1' else fam+'2 '+vf)
        def q(s):
            v=[root[i][s]*D[i] for i in range(5)]; assert all(x.denominator==1 for x in v)
            return '⟨'+', '.join(map(str,v))+'⟩'
        print('theorem c%s_%s : Ok (%s %s) %s %s :=\n  ⟨%s, by decide +kernel⟩\n'%(f,nm,ch,rf,q(0),q(1),t))
        groups.setdefault((reg,vf,ch,q(0),q(1)),[]).append(int(rf))
    if f=='R0': continue
    for (reg,vf,ch,lo,hi),rfs in groups.items():
        name='c%s_%s'%(f,'1' if reg=='1' else '2'+vf)
        if len(rfs)==6:
            print('theorem %s : ∀ (i : Fin 3) (e : Fin 2), Ok (%s (2 * i + e)) %s %s := by\n  intro i e; fin_cases i <;> fin_cases e\n  exacts [%s]\n'%(name,ch,lo,hi,
              ', '.join('c%s_%s%s%d'%(f,reg,vf,r) for r in range(6))))
        else:
            assert (f,vf,sorted(rfs))==('U','3',[0,1,2,4,5])
            print('/-- All rotation faces but `-z`; this one is in `R0`. -/\ntheorem %s : ∀ (i : Fin 3) (e : Fin 2), ¬(i = 1 ∧ e = 1) → Ok (%s (2 * i + e)) %s %s := by\n  intro i e h; fin_cases i <;> fin_cases e\n  exacts [%s]\n'%(name,ch,lo,hi,
              ', '.join('(h ⟨rfl, rfl⟩).elim' if r==3 else 'c%s_%s%s%d'%(f,reg,vf,r) for r in range(6))))
print('end CompactSeptopert.Local\n\nend')
