// Search with optimal LP leaves on ordinary boxes.
#include "lpleaf.h"
#include <cstdio>
#include <cstdlib>
#include <atomic>
#include <mutex>
#include <thread>
#include <string>
#include <random>
using namespace std;
static const V3 V[7]={{-7,7,7},{7,-7,7},{7,7,-7},{3,-4,-4},{-4,3,-4},{-4,-4,3},{7,7,7}};
static int MAXD=20,LOOK=0;static double NEAR=0;static bool noM=false;
struct Box{int rc;double lo[5],hi[5];};
static void quat(int rc,double a,double b,double r,double*Q){if(rc<6){int k=rc/2,j=0;double u[2]={r*a,r*b};Q[0]=1;for(int i=0;i<3;i++)Q[i+1]=i==k?(rc&1?-r:r):u[j++];}else{int k=rc-6;Q[0]=a;double u[2]={b,r};int j=0;for(int i=0;i<3;i++)Q[i+1]=i==k?1:u[j++];}}
static V3 rotN(const double*Q,const V3&v){V3 q={Q[1],Q[2],Q[3]};double s=Q[0]*Q[0]-dt(q,q),d=2*dt(q,v);V3 c=cx(q,v);return{s*v[0]+d*q[0]+2*Q[0]*c[0],s*v[1]+d*q[1]+2*Q[0]*c[1],s*v[2]+d*q[2]+2*Q[0]*c[2]};}
static const double M[3][3]={{1,-1,0},{0,1,-1},{1,0,-1}};
static bool cellm=true;static double pviol(const Box&b,int i,const V3&nn,const double*Q){ // violation functions, <=0 in the cell; affine or concave as needed
 double sg=b.rc<6?1:(b.lo[2]>=0?1:-1),q0=Q[0]*sg;if(i<2)return (i?-1:1)*(Q[1]+Q[2]+Q[3])-q0;if(i==8)return nn[2]-nn[1];
 const double*m=M[(i-2)/2];V3 mm={m[0],m[1],m[2]};V3 k=cx(mm,nn);double Lq=Q[0]*dt(nn,mm)+Q[1]*k[0]+Q[2]*k[1]+Q[3]*k[2];return ((i&1)?-Lq:Lq)-sqrt(2*dt(nn,nn))*q0;}
static void build(const Box&b,Leaf&L){L.clear();L.np=2;bool zero=b.rc<6&&b.lo[4]==0;V3 nv[4];for(int c=0;c<4;c++)nv[c]={1,c&1?b.hi[0]:b.lo[0],c&2?b.hi[1]:b.lo[1]};
 for(int c=0;c<4;c++){LView v;v.contact=zero;for(int j=0;j<NV;j++)v.Z[j]=cx(V[j],nv[c]);L.views.push_back(v);}
 int i1,i2;double h1,h2;if(b.rc<6){int k=b.rc/2;i1=k==0?1:0;i2=k==2?1:2;h1=(b.hi[2]-b.lo[2])/2;h2=(b.hi[3]-b.lo[3])/2;}else{int k=b.rc-6;i1=k==0?1:0;i2=k==2?1:2;h1=(b.hi[3]-b.lo[3])/2;h2=(b.hi[4]-b.lo[4])/2;}
 for(int c=0;c<4;c++)for(int p=0;p<2;p++){LPen P;int i=p?i2:i1;V3 e={0,0,0};e[i]=1;P.p=p;P.v=c;P.gh=-1;V3 en=cx(e,nv[c]);for(int s=0;s<NV;s++)P.Gc[s]=ad(sm(en,2*V[s][i]),L.views[c].Z[s],-1);L.pens.push_back(P);}
 for(int r=0;r<8;r++){double a=r&1?b.hi[2]:b.lo[2],e=r&2?b.hi[3]:b.lo[3],rho=r&4?b.hi[4]:b.lo[4];V3 X[NV];double ka,pw;if(zero&&!(r&4)){double Q[4];quat(b.rc,a,e,1,Q);V3 q={Q[1],Q[2],Q[3]};for(int s=0;s<NV;s++)X[s]=sm(cx(q,V[s]),2);ka=0;pw=0;}else{double Q[4];quat(b.rc,a,e,rho,Q);double f=b.rc<6?1/rho:1;for(int s=0;s<NV;s++)X[s]=sm(rotN(Q,V[s]),f);ka=(Q[0]*Q[0]+Q[1]*Q[1]+Q[2]*Q[2]+Q[3]*Q[3])*f;pw=b.rc<6?rho:1;}
  for(int c=0;c<4;c++){LRow R;for(double&x:R.P)x=0;for(int s=0;s<NV;s++)R.Y[s]=cx(X[s],nv[c]);R.ka=ka;R.v=c;R.P[0]=pw*h1*h1;R.P[1]=pw*h2*h2;L.rows.push_back(R);}}
 if(cellm&&(b.rc<6||b.lo[2]>=0||b.hi[2]<=0)){for(int i=zero?8:0;i<9;i++){double E[32],mx=-1e9,ma=0;for(int r=0;r<8;r++){double a=r&1?b.hi[2]:b.lo[2],e=r&2?b.hi[3]:b.lo[3],rho=r&4?b.hi[4]:b.lo[4],Q[4];bool z0=zero&&!(r&4);double rh=z0?1e-3*b.hi[4]:rho;quat(b.rc,a,e,rh,Q);double f=b.rc<6&&i<8?1/rh:1;for(int c=0;c<4;c++){E[r*4+c]=pviol(b,i,nv[c],Q)*f;mx=max(mx,E[r*4+c]);ma=max(ma,fabs(E[r*4+c]));}}if(mx<=1e-12)continue;for(int r=0;r<32;r++)L.rows[r].P[L.np]=-E[r]/ma;L.np++;}}}
static bool prune(const Box&b){if(b.hi[0]<=b.lo[1])return true;double Q[8][4],qm=0;for(int c=0;c<8;c++){quat(b.rc,c&1?b.hi[2]:b.lo[2],c&2?b.hi[3]:b.lo[3],c&4?b.hi[4]:b.lo[4],Q[c]);qm=max(qm,fabs(Q[c][0]));}for(int sg=-1;sg<=1;sg+=2){bool a=true;for(auto&q:Q){double s=sg*(q[1]+q[2]+q[3]);if(!(s>q[0]&&s>-q[0]))a=false;}if(a)return true;}
 double nm=0;for(int c=0;c<4;c++){double p=c&1?b.hi[0]:b.lo[0],q=c&2?b.hi[1]:b.lo[1];nm=max(nm,sqrt(1+p*p+q*q));}for(auto&m:M){double lo=1e9,hi=-1e9;for(int c=0;c<4;c++){double p=c&1?b.hi[0]:b.lo[0],q=c&2?b.hi[1]:b.lo[1];double k[3]={m[1]*q-m[2]*p,m[2]-m[0]*q,m[0]*p-m[1]},nd=m[0]+m[1]*p+m[2]*q;for(auto&u:Q){double v=u[0]*nd+u[1]*k[0]+u[2]*k[1]+u[3]*k[2];lo=min(lo,v);hi=max(hi,v);}}if(max(lo,-hi)>sqrt(2)*nm*qm)return true;}return false;}
static atomic<long>sbad{0},nlp{0},nfail{0};static double RM=0,RO=0;

// local charts: product neighbourhoods |view offset| <= g, rotation in a weighted box (see pt.cc)
struct Loc{int kind;double sg,tilt,spin,t0,t1;};static vector<Loc> LOC;
static bool inLoc(const Box&b,const Loc&L){double w1=0,w2=0,w3=0;for(int c=0;c<8;c++){double Q[4];quat(b.rc,c&1?b.hi[2]:b.lo[2],c&2?b.hi[3]:b.lo[3],c&4?b.hi[4]:b.lo[4],Q);double x=Q[1],y=Q[2],z=Q[3];double a1,a2,a3;if(L.kind==0){a1=y;a2=(x+z)/2;a3=(x-z)/2;}else if(L.kind==1){a1=(x-y)/2;a2=(x+y-2*z)/6;a3=(x+y+z)/3;}else{a1=y;a2=z;a3=x;}w1=max(w1,fabs(a1));w2=max(w2,fabs(a2));w3=max(w3,fabs(a3));}
 if(w1>L.tilt+1e-12||w2>L.tilt+1e-12||w3>L.spin+1e-12)return false;
 for(int c=0;c<4;c++){double p=c&1?b.hi[0]:b.lo[0],q=c&2?b.hi[1]:b.lo[1];if(L.kind==0){if(fabs(p)>L.sg||fabs(q+1)>L.sg)return false;}else if(L.kind==1){double al=(1+p+q)/3,t1=(1-p)/2/al,t2=(1+p-2*q)/6/al;if(al<=0||max(fabs(t1),fabs(t2))>L.sg)return false;}else if(L.kind==4){if(fabs(p-4/11.)>L.sg||fabs(q+3/11.)>L.sg)return false;}else if(L.kind==2){if(fabs(p)>L.sg||q<-L.t1||q>L.sg)return false;}else{double al=(2+p)/5,t=(-1+2*p+5*q)/30/al,x=(1-2*p+q)/6/al;if(t<L.t0||t>L.t1||fabs(x)>L.sg)return false;}}return true;}
static bool special(const Box&b){if(b.rc>=6)return false;for(auto&L:LOC)if(inLoc(b,L))return true;if(b.hi[4]<=NEAR)return true;double p=max(fabs(b.lo[0]),fabs(b.hi[0])),q=b.hi[1]+1;return p<=RM&&q<=RM&&b.hi[4]<=RO;}
static void sample(const Box&b,const V3*c){static thread_local mt19937_64 rg(5);uniform_real_distribution<double>U(0,1);for(int r=0;r<4;r++){double x[5];for(int i=0;i<5;i++)x[i]=b.lo[i]+U(rg)*(b.hi[i]-b.lo[i]);V3 nn={1,x[0],x[1]};double Q[4];quat(b.rc,x[2],x[3],x[4],Q);double L=sqrt(Q[1]*Q[1]+Q[2]*Q[2]+Q[3]*Q[3]);if(L==0)continue;double a=2*atan2(L,Q[0]),C=cos(a),S=sin(a);V3 k={Q[1]/L,Q[2]/L,Q[3]/L};double tot=0;for(int e=0;e<NV;e++){const V3&v=V[e];V3 o=ad(ad(sm(v,C),cx(k,v),S),k,dt(k,v)*(1-C));V3 d=cx(nn,c[e]);double h=-1e300;for(auto&u:V)h=max(h,dt(d,u));tot+=dt(d,o)-h;}if(tot<-1e-11){bool in=true;double Qs[4];double nq=Q[0];(void)nq;for(int i=0;i<4;i++)Qs[i]=Q[i];Box bb=b;if(Q[0]<0){bb.lo[2]=-1;bb.hi[2]=0;}else{bb.lo[2]=0;}for(int i=0;i<9;i++)if(pviol(bb,i,nn,Qs)>-1e-12)in=false;if(in)sbad++;}}}
struct St{long l=0,f=0,p=0,z=0,sp=0;int md=0;long kk[8]={};long rh[12]={};void add(const St&o){l+=o.l;f+=o.f;p+=o.p;z+=o.z;sp+=o.sp;md=max(md,o.md);for(int i=0;i<8;i++)kk[i]+=o.kk[i];for(int i=0;i<12;i++)rh[i]+=o.rh[i];}long tot()const{return l+p+sp;}};
static int bucket(const Box&b){return b.rc>=6?11:b.lo[4]<=0?10:min(9,(int)-floor(log2(b.lo[4])));}
static double wt(const Box&b,int i){double r=b.rc<6?max(.25,b.hi[4]):1,w[5]={1,1,r,r,1};return w[i]*(b.hi[i]-b.lo[i]);}
static bool tryLeaf(const Box&b,V3*c,double&t){static thread_local Leaf L;build(b,L);nlp++;t=solveLeaf(L,c);if(t<-1e8)nfail++;return t>1e-9;}
static St solve(const Box&b,int d,int lk){St R;if(prune(b)){R.p=1;return R;}if(special(b)){R.sp=1;return R;}V3 c[NV];double t;if(tryLeaf(b,c,t)){double nn=0;for(int i=0;i<NV;i++)nn+=dt(c[i],c[i]);if(nn<1e-14){R.p=1;return R;}sample(b,c);R.l=1;R.md=d;R.z=b.rc<6&&b.lo[4]==0;int k=0;for(auto&x:c)if(dt(x,x)>1e-16)k++;R.kk[k]=1;R.rh[bucket(b)]=1;return R;}if(d>=MAXD){R.f=1;static mutex mm;lock_guard<mutex>g(mm);printf("F %d %.7f %.6f %.6f %.6f %.5f %.5f %.5f %.5f %.7f %.7f %.3g\n",b.rc,b.lo[0],b.hi[0],b.lo[1],b.hi[1],b.lo[2],b.hi[2],b.lo[3],b.hi[3],b.lo[4],b.hi[4],t);return R;}
 int ax=0;double bw=0;for(int i=0;i<5;i++)if(wt(b,i)>bw){bw=wt(b,i);ax=i;}
 if(LOOK){ // choose the axis whose halves have the best LP values
  double bs=-1e300;for(int i=0;i<5;i++){if(wt(b,i)<bw/(LOOK==2?17:4.5))continue;double sc=0;for(int h=0;h<2;h++){Box x=b;double m=(b.lo[i]+b.hi[i])/2;(h?x.lo[i]:x.hi[i])=m;if(prune(x)||special(x)){sc+=.02;continue;}double tt;V3 cc[NV];tryLeaf(x,cc,tt);sc+=min(tt,0.01);}if(sc>bs){bs=sc;ax=i;}}}
 Box l=b,h=b;double m=(b.lo[ax]+b.hi[ax])/2;l.hi[ax]=m;h.lo[ax]=m;R.add(solve(l,d+1,lk));R.add(solve(h,d+1,lk));return R;}
int main(int c,char**v){int th=20;for(int i=1;i<c;i++){string a=v[i];auto val=[&]{return atof(v[++i]);};if(a=="-d")MAXD=val();else if(a=="-t")th=val();else if(a=="-near")NEAR=val();else if(a=="-look")LOOK=val();else if(a=="-loc"){Loc L;sscanf(v[++i],"%d,%lf,%lf,%lf,%lf,%lf",&L.kind,&L.sg,&L.tilt,&L.spin,&L.t0,&L.t1);LOC.push_back(L);}else if(a=="-nocell")cellm=false;else if(a=="-rm")RM=val();else if(a=="-ro")RO=val();}
 vector<Box>q;for(int r=0;r<9;r++){Box b{r,{-1,-1,-1,-1,-1},{1,1,1,1,1}};if(r<6)b.lo[4]=0;q.push_back(b);}for(int k=0;k<7;k++){vector<Box>r;for(auto&b:q){int ax=0;double bw=0;for(int i=0;i<5;i++)if(wt(b,i)>bw){bw=wt(b,i);ax=i;}Box l=b,h=b;double m=(b.lo[ax]+b.hi[ax])/2;l.hi[ax]=m;h.lo[ax]=m;r.push_back(l);r.push_back(h);}q.swap(r);}
 atomic<size_t>nx{0};mutex mu;St T;vector<thread>ts;for(int t=0;t<th;t++)ts.emplace_back([&]{for(;;){size_t i=nx++;if(i>=q.size())break;St s=solve(q[i],7,0);lock_guard<mutex>g(mu);T.add(s);}});for(auto&t:ts)t.join();
 printf("LPs %ld failed %ld; contacts:",nlp.load(),nfail.load());for(int i=0;i<8;i++)printf(" %ld",T.kk[i]);printf("; -log2 rho_lo:");for(int i=0;i<12;i++)printf(" %ld",T.rh[i]);printf("\nleaves %ld (zero %ld) prunes %ld special %ld OPEN %ld maxdepth %d bad samples %ld\n",T.l,T.z,T.p,T.sp,T.f,T.md,sbad.load());}
