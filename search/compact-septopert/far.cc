// Search with exact verification: LP leaves on boxes in the coordinates of Check.lean.
#include "lpleaf.h"
#include "check.h"
#include <cstdio>
#include <cstdlib>
#include <atomic>
#include <mutex>
#include <thread>
#include <string>
#include <memory>
#include <map>
#include <unordered_map>
using namespace std;using chk::IBox;using chk::Cert;using chk::Bits;
static const V3 V[7]={{-7,7,7},{7,-7,7},{7,7,-7},{3,-4,-4},{-4,3,-4},{-4,-4,3},{7,7,7}};
static const V3 MI[3]={{0,1,-1},{-1,0,1},{1,-1,0}};static const double S=16384;
static int MAXD=30;static double LKW=4.5;
struct DB{double lo[5],hi[5];};static DB dbl(const IBox&b){DB d;for(int i=0;i<5;i++){double o=i<4?1:0;d.lo[i]=b.x[i][0]/S-o;d.hi[i]=b.x[i][1]/S-o;}return d;}
static void quat(const IBox&b,double a,double e,double r,double*Q){double t=b.kind?r:1,s=(b.kind?1:r)*(b.neg?-1:1);Q[0]=t;Q[1]=s;Q[2]=s*a;Q[3]=s*e;}
static V3 rotN(const double*Q,const V3&v){V3 q={Q[1],Q[2],Q[3]};double s=Q[0]*Q[0]-dt(q,q),d=2*dt(q,v);V3 c=cx(q,v);return{s*v[0]+d*q[0]+2*Q[0]*c[0],s*v[1]+d*q[1]+2*Q[0]*c[1],s*v[2]+d*q[2]+2*Q[0]*c[2]};}
static void corners(const IBox&b,const DB&d,double pq[4][2]){double p0=d.lo[0],p1=d.hi[0],q0=d.lo[1],q1=d.hi[1];if(p0<=q0&&q1<=p1){double z[4][2]={{q0,q0},{p1,q0},{q1,q1},{p1,q1}};memcpy(pq,z,sizeof z);}else if(q0<=p0&&p1<=q1){double z[4][2]={{p0,q0},{p1,q0},{p0,p0},{p1,p1}};memcpy(pq,z,sizeof z);}else{double z[4][2]={{p0,q0},{p1,q0},{p0,q1},{p1,q1}};memcpy(pq,z,sizeof z);}}
struct MulId{int t;double sg,sc;};
static double viol(const V3&nn,double pmq,int t,double sg,const double*Q){if(t==0)return sg*(Q[1]+Q[2]+Q[3])-Q[0];if(t<=3){const V3&m=MI[t-1];return sg*(Q[0]*dt(nn,m)+dt({Q[1],Q[2],Q[3]},cx(m,nn)))-sqrt(2*dt(nn,nn))*Q[0];}return -pmq;}
static void build(const IBox&ib,const DB&b,Leaf&L,vector<MulId>&ids){L.clear();ids.clear();L.np=2;bool zero=ib.kind==0&&ib.x[4][0]==0;double pq[4][2];corners(ib,b,pq);V3 nv[4];for(int c=0;c<4;c++){double e[3]={1,pq[c][0],pq[c][1]};for(int i=0;i<3;i++)nv[c][i]=e[(i+ib.f)%3];}
 for(int c=0;c<4;c++){LView v;v.contact=zero;for(int j=0;j<NV;j++)v.Z[j]=cx(V[j],nv[c]);L.views.push_back(v);}double h1=(b.hi[2]-b.lo[2])/2,h2=(b.hi[3]-b.lo[3])/2;
 for(int c=0;c<4;c++)for(int p=0;p<2;p++){LPen P;int i=p+1;V3 e={0,0,0};e[i]=1;P.p=p;P.v=c;P.gh=-1;V3 en=cx(e,nv[c]);for(int s=0;s<NV;s++)P.Gc[s]=ad(sm(en,2*V[s][i]),L.views[c].Z[s],-1);L.pens.push_back(P);}
 double QQ[8][4],F[8],RR[8];for(int r=0;r<8;r++){double a=r&1?b.hi[2]:b.lo[2],e=r&2?b.hi[3]:b.lo[3],rho=r&4?b.hi[4]:b.lo[4];RR[r]=rho;V3 X[NV];double ka,pw;double*Q=QQ[r];if(zero&&!(r&4)){double q[4];quat(ib,a,e,1,q);V3 u={q[1],q[2],q[3]};for(int s=0;s<NV;s++)X[s]=sm(cx(u,V[s]),2);ka=pw=0;quat(ib,a,e,0,Q);F[r]=0;}else{quat(ib,a,e,rho,Q);double f=ib.kind==0?1/rho:1;F[r]=f;for(int s=0;s<NV;s++)X[s]=sm(rotN(Q,V[s]),f);ka=(Q[0]*Q[0]+Q[1]*Q[1]+Q[2]*Q[2]+Q[3]*Q[3])*f;pw=ib.kind==0?rho:1;}
  for(int c=0;c<4;c++){LRow R;for(double&x:R.P)x=0;for(int s=0;s<NV;s++)R.Y[s]=cx(X[s],nv[c]);R.ka=ka;R.v=c;R.P[0]=pw*h1*h1;R.P[1]=pw*h2*h2;L.rows.push_back(R);}}
 auto add=[&](int t,double sg){double E[32],mx=-1e9,ma=0;for(int r=0;r<8;r++)for(int c=0;c<4;c++){double v;if(t<=3)v=viol(nv[c],0,t,sg,QQ[r])*F[r];else{double g=-(pq[c][0]-pq[c][1]);v=t==4?(ib.kind==0?g:g*RR[r]):(ib.kind==0?g*F[r]:g);}E[r*4+c]=v;mx=max(mx,v);ma=max(ma,fabs(v));}if(ma<1e-12||(t<=3&&mx<=1e-12))return;for(int r=0;r<32;r++)L.rows[r].P[L.np]=-E[r]/ma;L.np++;ids.push_back({t,sg,1/ma});};
 if(!zero)for(int t=0;t<4;t++)for(int g=1;g>=-1;g-=2)add(t,g);add(4,1);if(!zero&&L.np<11)add(5,1);}
// ---- local neighbourhoods
struct Loc{int kind;double sg,tilt,spin,t0,t1;};static vector<Loc> LOC={{0,.25,.125,.125,0,0},{1,.0625,.0625,.0625,0,0},{2,.125,.0625,.0625,0,.375},{3,.0625,.0625,.0625,-.03125,.125},{4,.0625,.03125,.03125,0,0}};
static bool inLoc(const IBox&ib,const DB&b,const Loc&L){double w1=0,w2=0,w3=0;for(int c=0;c<8;c++){double Q[4];quat(ib,c&1?b.hi[2]:b.lo[2],c&2?b.hi[3]:b.lo[3],c&4?b.hi[4]:b.lo[4],Q);double u[3];for(int i=0;i<3;i++)u[(i+ib.f)%3]=Q[i+1];double x=u[0],y=u[1],z=u[2],a1,a2,a3;if(L.kind==0){a1=y;a2=(x+z)/2;a3=(x-z)/2;}else if(L.kind==1){a1=(x-y)/2;a2=(x+y-2*z)/6;a3=(x+y+z)/3;}else{a1=y;a2=z;a3=x;}w1=max(w1,fabs(a1));w2=max(w2,fabs(a2));w3=max(w3,fabs(a3));}
 const double ep=1e-12;if(w1>L.tilt+ep||w2>L.tilt+ep||w3>L.spin+ep)return false;double pq[4][2];corners(ib,b,pq);
 for(auto&z:pq){double p=z[0],q=z[1];if(L.kind==0){if(fabs(p)>L.sg||fabs(q+1)>L.sg)return false;}else if(L.kind==1){double al=(1+p+q)/3,t1=(1-p)/2,t2=(1+p-2*q)/6;if(al<=0||max(fabs(t1),fabs(t2))>L.sg*al)return false;}else if(L.kind==2){if(fabs(p)>L.sg||q<-L.t1||q>L.sg)return false;}else if(L.kind==3){double al=(2+p)/5,t=(-1+2*p+5*q)/30/al,x=(1-2*p+q)/6/al;if(t<L.t0||t>L.t1||fabs(x)>L.sg)return false;}else if(fabs(p-4/11.)>L.sg||fabs(q+3/11.)>L.sg)return false;}return true;}
static int special(const IBox&b,const DB&d){if(b.kind)return -1;for(size_t i=0;i<LOC.size();i++)if(inLoc(b,d,LOC[i]))return i;return -1;}
static bool chamberOut(const IBox&b){return b.x[0][1]<=b.x[1][0]&&b.x[1][0]+1<=32768;}
static atomic<long> nlp{0},nfail{0},nrf{0},nex{0};static atomic<long> eh[20];
static bool lpOf(const IBox&ib,const DB&b,V3*c,double*pen,vector<MulId>&ids,double&t){static thread_local Leaf L;build(ib,b,L,ids);nlp++;t=solveLeaf(L,c,pen);if(t<-1e8)nfail++;return t>1e-9;}
static bool roundCert(const IBox&ib,const DB&b,const V3*c,const double*pen,const vector<MulId>&ids,Cert&best){double mc=0,ml=0;for(int s=0;s<7;s++)for(double x:c[s])mc=max(mc,fabs(x));double v[4]={0,0,0,0},l8=0,l9=0;for(size_t i=0;i<ids.size();i++){double x=max(0.,pen[i+2])*ids[i].sc;if(ids[i].t<=3)v[ids[i].t]+=x*ids[i].sg;else(ids[i].t==4?l8:l9)+=2*x;}for(double x:v)ml=max(ml,fabs(x));ml=max(ml,max(l8,l9));
 bool con=mc>1e-6*(mc+ml);double top=max(con?mc:0,ml);double pq[4][2];corners(ib,b,pq);double nm=0;for(auto&z:pq)nm+=sqrt(1+z[0]*z[0]+z[1]*z[1])/4;
 for(int e=2;e<=14;e++)for(int hf=0;hf<2;hf++){double K=ldexp(hf?1.45:1.,e)/top;Cert C;C.ia=min(15l,max(0l,lround((S/(sqrt(2)*nm)-6656)/320)));for(int i=0;i<4;i++)C.v[i]=lround(K*v[i]);C.l8=lround(K*l8);C.l9=lround(K*l9);C.mul=C.v[0]||C.v[1]||C.v[2]||C.v[3]||C.l8||C.l9;if(con){double bg=-1;for(int s=0;s<7;s++){double z=dt(c[s],c[s]);if(z>bg){bg=z;C.l=s;}}for(int s=0;s<7;s++)if(s!=C.l)for(int i=0;i<3;i++){C.c[s][i]=lround(K*c[s][i]);C.c[C.l][i]-=C.c[s][i];if(C.c[s][i])C.con=true;}}if(!C.con&&!C.mul)continue;if(!C.con){for(auto&r:C.c)for(long&x:r)x=0;}nex++;if(chk::fits(C)&&chk::test(ib,C)){best=C;eh[e]++;return true;}}
 nrf++;return false;}
struct Node{int kind=-1;Cert C;int sp=0;unique_ptr<Node> a,b;IBox box;double t=0;}; // 0-4 split, 5 leaf, 6 outside, 7 local, 9 open
static double wt(const IBox&b,const DB&d,int i){double r=b.kind==0?max(.25,d.hi[4]):1,w[5]={1,1,r,r,1};return w[i]*(d.hi[i]-d.lo[i]);}
// ---- cheaper certificate for a closed leaf: all supports of the witness, with and without multipliers, all scales; exact test
static long T00=time(0);static atomic<long> sb0{0},sb1{0},nmu0{0},nmu1{0};static bool SHR=true;static atomic<long> nl2{0},nt2{0},nlv{0};
static int costOf(const Cert&C){Bits b;chk::emit(C,b);return b.b.size();}
static bool rnd(const V3*c,const double*pen,const vector<MulId>&ids,int mask,int l,double K,double nm,Cert&C){C=Cert();C.ia=min(15l,max(0l,lround((S/(sqrt(2)*nm)-6656)/320)));double v[4]={0,0,0,0},l8=0,l9=0;for(size_t i=0;i<ids.size();i++){double x=max(0.,pen[i+2])*ids[i].sc;if(ids[i].t<=3)v[ids[i].t]+=x*ids[i].sg;else(ids[i].t==4?l8:l9)+=2*x;}
 for(int i=0;i<4;i++)C.v[i]=lround(K*v[i]);C.l8=lround(K*l8);C.l9=lround(K*l9);C.mul=C.v[0]||C.v[1]||C.v[2]||C.v[3]||C.l8||C.l9;C.l=l;for(int s=0;s<7;s++)if(s!=l&&mask>>s&1)for(int i=0;i<3;i++){C.c[s][i]=lround(K*c[s][i]);C.c[l][i]-=C.c[s][i];if(C.c[s][i])C.con=true;}
 for(double x:v)if(!(fabs(K*x)<30000))return false;if(!(K*l8<30000&&K*l9<30000))return false;if(max(C.l8,C.l9)>30000)return false;for(auto&r:C.c)for(long x:r)if(labs(x)>16000)return false;return C.con;}
static void shrink(Node&N){if(N.kind!=5||!N.C.con)return;const IBox&ib=N.box;DB b=dbl(ib);Leaf L;vector<MulId>ids;double pq[4][2];corners(ib,b,pq);double nm=0;for(auto&z:pq)nm+=sqrt(1+z[0]*z[0]+z[1]*z[1])/4;int best=costOf(N.C);sb0+=best;nmu0+=N.C.mul;
 for(int mu=0;mu<2;mu++){build(ib,b,L,ids);if(!mu){L.np=2;ids.clear();}else if(ids.empty())continue;
  bool ok[128]={};ok[127]=true;for(int k=7;k>=2;k--)for(int m=0;m<128;m++)if(__builtin_popcount(m)==k){bool sup=k==7;for(int s=0;s<7&&!sup;s++)if(!(m>>s&1)&&ok[m|1<<s])sup=true;if(!sup)continue;ok[m]=false;V3 c[7];double pen[12];nl2++;double t=solveLeaf(L,c,pen,127&~m);if(!(t>1e-9&&t<1e6))continue;ok[m]=true;bool fin=true;for(auto&r:c)for(double x:r)if(!(fabs(x)<1e6))fin=false;for(size_t i=0;i<ids.size();i++)if(!(fabs(pen[i+2]*ids[i].sc)<1e9))fin=false;if(!fin)continue;if(3+13+3*(k-1)*2+(mu?7+6:0)>=best)continue;double mc=0;for(int s=0;s<7;s++)if(m>>s&1)for(double x:c[s])mc=max(mc,fabs(x));if(mc<1e-7)continue;
   for(int l=0;l<7;l++)if(m>>l&1)for(int e=4;e<=100;e++){double K=exp2(e/8.)/mc;Cert C;if(!rnd(c,pen,ids,m,l,K,nm,C))continue;int z=costOf(C);if(z>=best){if(z>best+30)break;continue;}nt2++;if(!chk::fits(C)||!chk::test(ib,C))continue;best=z;N.C=C;break;}}}
 sb1+=best;nmu1+=N.C.mul;if(++nlv%500==0){printf("%ld leaves, bits %ld -> %ld, LPs %ld, tests %ld, %ld s\n",nlv.load(),sb0.load(),sb1.load(),nl2.load(),nt2.load(),(long)time(0)-T00);fflush(stdout);}}

// quick cost: drop vertices greedily, bisect the scale; no multipliers if that works. Returns the bits, or 0.
static int quick(const IBox&ib,const DB&b,Cert&out){static thread_local Leaf L;vector<MulId>ids;double pq[4][2];corners(ib,b,pq);double nm=0;for(auto&z:pq)nm+=sqrt(1+z[0]*z[0]+z[1]*z[1])/4;int best=0;
 for(int mu=0;mu<2&&!best;mu++){build(ib,b,L,ids);if(!mu){L.np=2;ids.clear();}else if(ids.empty())continue;int m=127;V3 c[7];double pen[12];double t=solveLeaf(L,c,pen,0);nlp++;
  while(t>1e-9&&t<1e6){double mc=0;int l=0;bool fin=true;for(int s=0;s<7;s++)if(m>>s&1){double q=0;for(double x:c[s]){q=max(q,fabs(x));if(!(fabs(x)<1e6))fin=false;}if(q>mc){mc=q;l=s;}}for(size_t i=0;i<ids.size();i++)if(!(fabs(pen[i+2]*ids[i].sc)<1e9))fin=false;
   if(fin&&mc>1e-7){int lo=3,hi=101;Cert C,B;while(hi-lo>1){int e=(lo+hi)/2;nex++;if(rnd(c,pen,ids,m,l,exp2(e/8.)/mc,nm,C)&&chk::fits(C)&&chk::test(ib,C)){hi=e;B=C;}else lo=e;}if(hi<101){int z=costOf(B);if(!best||z<best){best=z;out=B;}}}
   if(__builtin_popcount(m)<=2)break;double bt=0;int bs=-1;V3 bc[7];double bp[12];for(int s=0;s<7;s++)if(m>>s&1){V3 c2[7];double p2[12];nlp++;double u=solveLeaf(L,c2,p2,127&~(m&~(1<<s)));if(u>bt&&u<1e6){bt=u;bs=s;copy(c2,c2+7,bc);copy(p2,p2+12,bp);}}if(bs<0)break;m&=~(1<<bs);t=bt;copy(bc,bc+7,c);copy(bp,bp+12,pen);}}
 return best;}
static bool BITS=false;static double LC=0;static double nodeCost(const Node&N){return N.kind==7?17:N.kind==6?5:costOf(N.C)+LC;}
static bool closeBox(const IBox&b,const DB&d,Node&N,double&t){N.box=b;if(chamberOut(b)){N.kind=6;return true;}int s=special(b,d);if(s>=0){N.kind=7;N.sp=s;return true;}V3 c[7];double pen[12];vector<MulId>ids;if(!lpOf(b,d,c,pen,ids,t))return false;bool ok=roundCert(b,d,c,pen,ids,N.C);if(BITS&&(!ok||N.C.con)){Cert Q;int z=quick(b,d,Q);if(z&&(!ok||z<costOf(N.C))){N.C=Q;ok=true;}}if(ok){N.kind=5;return true;}return false;}

// ---- memoized boxes and rollout: size[L] = leaves of the tree that policy L finds; policy L+1 picks the axis with the least size[L]
struct Key{uint64_t a,b;bool operator==(const Key&o)const{return a==o.a&&b==o.b;}};struct KH{size_t operator()(const Key&k)const{uint64_t x=k.a*0x9E3779B97F4A7C15ull^(k.b+0x632BE59BD9B4E019ull)*0xD6E8FEB86659FD93ull;return x^x>>31;}};
static Key keyOf(const IBox&b){uint64_t a=b.f*4+b.kind*2+b.neg,c=0;for(int i=0;i<5;i++){uint64_t lo=b.x[i][0],w=__builtin_ctzl(b.x[i][1]-b.x[i][0]);uint64_t v=lo<<4|w;if(i<3)a=a<<20|v;else c=c<<20|v;}return{a,c};} // width is a power of 2
struct Info{float t=0;bool closed=false,done=false;float sz[4]={0,0,0,0};signed char ax[4]={-1,-1,-1,-1};};
static const int SH=256;static unordered_map<Key,Info,KH> MEM[SH];static mutex MM[SH];static int LEV=1;static float FREE=.15;
static Info getI(const IBox&b){Key k=keyOf(b);int h=KH()(k)>>7&(SH-1);{lock_guard<mutex>g(MM[h]);auto it=MEM[h].find(k);if(it!=MEM[h].end())return it->second;}Info I;DB d=dbl(b);Node N;double t=0;I.closed=closeBox(b,d,N,t);I.t=min(t,0.);if(I.closed){I.t=N.kind==5?min(t,.01):.01;float c=BITS?nodeCost(N):N.kind==5?1:FREE;for(float&x:I.sz)x=c;}I.done=true;lock_guard<mutex>g(MM[h]);return MEM[h].emplace(k,I).first->second;}
static void putI(const IBox&b,int L,float sz,int ax){Key k=keyOf(b);int h=KH()(k)>>7&(SH-1);lock_guard<mutex>g(MM[h]);auto&I=MEM[h][k];I.sz[L]=sz;I.ax[L]=ax;}
static void halves(const IBox&b,int i,IBox&l,IBox&h){l=h=b;long m=(b.x[i][0]+b.x[i][1])/2;l.x[i][1]=m;h.x[i][0]=m;}
static float size(const IBox&b,int L,int dep,int*axo=nullptr){Info I=getI(b);if(I.closed)return I.sz[0];if(I.ax[L]>=0){if(axo)*axo=I.ax[L];return I.sz[L];}if(dep>=MAXD)return BITS?5000:50;DB d=dbl(b);double bw=0;for(int i=0;i<5;i++)bw=max(bw,wt(b,d,i));int ax=0;IBox l,h;
 if(L==0){double bs=-1e300;for(int i=0;i<5;i++){if(wt(b,d,i)<bw/LKW||b.x[i][1]-b.x[i][0]<2)continue;halves(b,i,l,h);double sc=getI(l).t+getI(h).t;if(sc>bs){bs=sc;ax=i;}}}
 else{float bs=1e30;for(int i=0;i<5;i++){if(wt(b,d,i)<bw/9||b.x[i][1]-b.x[i][0]<2)continue;halves(b,i,l,h);float sc=size(l,L-1,dep+1)+size(h,L-1,dep+1);if(sc<bs){bs=sc;ax=i;}}}
 halves(b,ax,l,h);float r=size(l,L,dep+1)+size(h,L,dep+1)+(BITS?3:0);putI(b,L,r,ax);if(axo)*axo=ax;return r;}
static unique_ptr<Node> solve(const IBox&b,int dep){auto N=make_unique<Node>();DB d=dbl(b);double t=-1;if(closeBox(b,d,*N,t))return N;N->t=t;if(dep>=MAXD){N->kind=9;return N;}int ax=0;size(b,LEV,dep,&ax);IBox l,h;halves(b,ax,l,h);N->kind=ax;N->a=solve(l,dep+1);N->b=solve(h,dep+1);return N;}
struct Task{IBox b;Node*n;int dep;};
static void expand(Node*N,const IBox&b,int dep,int upto,vector<Task>&q){if(dep>=upto){q.push_back({b,N,dep});return;}DB d=dbl(b);double t;if(closeBox(b,d,*N,t))return;int ax=0;double bw=0;for(int i=0;i<5;i++)if(wt(b,d,i)>bw){bw=wt(b,d,i);ax=i;}IBox l=b,h=b;long m=(b.x[ax][0]+b.x[ax][1])/2;l.x[ax][1]=m;h.x[ax][0]=m;N->kind=ax;N->a=make_unique<Node>();N->b=make_unique<Node>();expand(N->a.get(),l,dep+1,upto,q);expand(N->b.get(),h,dep+1,upto,q);}
struct Cnt{long l=0,lc=0,o=0,out=0,loc=0,z=0,kc[8]={},mu=0;};
static void count(const Node&N,Cnt&c){if(N.kind<5){count(*N.a,c);count(*N.b,c);}else if(N.kind==5){if(N.C.con){c.l++;int k=0;for(auto&r:N.C.c)if(r[0]||r[1]||r[2])k++;c.kc[k]++;if(N.C.mul)c.mu++;if(N.box.kind==0&&N.box.x[4][0]==0)c.z++;}else c.lc++;}else if(N.kind==6)c.out++;else if(N.kind==7)c.loc++;else c.o++;}
static void emitTree(const Node&N,Bits&o){if(N.kind<5){o.put(N.kind,3);emitTree(*N.a,o);emitTree(*N.b,o);}else if(N.kind==5)chk::emit(N.C,o);else if(N.kind==6){o.put(7,3);o.put(1,2);}else if(N.kind==7){o.put(7,3);o.put(2,2);o.put(N.sp,12);}else{o.put(7,3);o.put(2,2);o.put(4095,12);}}
static void leaves(Node&N,vector<Node*>&o){if(N.kind<5){leaves(*N.a,o);leaves(*N.b,o);}else if(N.kind==5)o.push_back(&N);}
int main(int c,char**v){int th=16,up=6;string out;for(int i=1;i<c;i++){string a=v[i];auto val=[&]{return atof(v[++i]);};if(a=="-d")MAXD=val();else if(a=="-t")th=val();else if(a=="-w")LKW=val();else if(a=="-o")out=v[++i];else if(a=="-up")up=val();else if(a=="-lev")LEV=val();else if(a=="-bits")BITS=true;else if(a=="-lc")LC=val();else if(a=="-nos")SHR=false;}
 vector<unique_ptr<Node>>roots;vector<Task>q;for(int f=0;f<3;f++)for(int k=0;k<2;k++)for(int s=0;s<2;s++){IBox b{f,k,s==1,{{0,32768},{0,32768},{0,32768},{0,32768},{0,16384}}};roots.push_back(make_unique<Node>());expand(roots.back().get(),b,0,up,q);}
 atomic<size_t>nx{0};vector<thread>ts;for(int t=0;t<th;t++)ts.emplace_back([&]{for(;;){size_t i=nx++;if(i>=q.size())break;auto r=solve(q[i].b,q[i].dep);*q[i].n=move(*r);}});for(auto&t:ts)t.join();
 if(SHR){vector<Node*>lv;for(auto&r:roots)leaves(*r,lv);atomic<size_t>ny{0};vector<thread>t2;for(int t=0;t<th;t++)t2.emplace_back([&]{for(;;){size_t i=ny++;if(i>=lv.size())break;shrink(*lv[i]);}});for(auto&t:t2)t.join();printf("leaf bits %ld -> %ld, with multipliers %ld -> %ld\n",sb0.load(),sb1.load(),nmu0.load(),nmu1.load());}

 Cnt T;size_t bits=0;FILE*fo=out.size()?fopen(out.c_str(),"w"):nullptr;for(size_t i=0;i<roots.size();i++){Cnt C;count(*roots[i],C);count(*roots[i],T);Bits B;emitTree(*roots[i],B);bits+=B.b.size();const IBox&b=roots[i]->box;(void)b;if(fo){Z x=0;for(size_t j=0;j<B.b.size();j++)if(B.b[j])mpz_setbit(x.get_mpz_t(),j);fprintf(fo,"%zu %zu %zu 0x%s\n",i/4,i/2%2,i%2,x.get_str(16).c_str());}}if(fo)fclose(fo);
 printf("leaves %ld (at identity %ld, with multipliers %ld), outside cell %ld, chamber %ld, local %ld, OPEN %ld; bits %zu; LPs %ld failed %ld; rounding failed %ld, exact tests %ld\n contacts:",T.l,T.z,T.mu,T.lc,T.out,T.loc,T.o,bits,nlp.load(),nfail.load(),nrf.load(),nex.load());for(long x:T.kc)printf(" %ld",x);printf("; exponent:");for(auto&x:eh)printf(" %ld",x.load());printf("\n");}
