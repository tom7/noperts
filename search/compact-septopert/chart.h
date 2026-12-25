// Generic LP leaf on a box of a polynomial chart: view n(x), rotation w(x), x in R^5.
#pragma once
#include "lpleaf.h"
#include <cstdio>
#include <cstdlib>
#include <string>
#include <map>
#include <functional>
#include <memory>
using namespace std;
static const int NX=5;typedef array<int,NX> Ex;
struct Poly{map<Ex,double>t;Poly(){}Poly(double c){if(c!=0)t[Ex{}]=c;}static Poly var(int i){Poly p;Ex e{};e[i]=1;p.t[e]=1;return p;}};
static Poly operator+(const Poly&a,const Poly&b){Poly r=a;for(auto&[e,v]:b.t){double&x=r.t[e];x+=v;if(fabs(x)<1e-13)r.t.erase(e);}return r;}
static Poly operator*(const Poly&a,const Poly&b){Poly r;for(auto&[e,v]:a.t)for(auto&[f,w]:b.t){Ex g;for(int i=0;i<NX;i++)g[i]=e[i]+f[i];double&x=r.t[g];x+=v*w;if(fabs(x)<1e-13)r.t.erase(g);}return r;}
static Poly operator*(double c,const Poly&a){return Poly(c)*a;}static Poly operator-(const Poly&a,const Poly&b){return a+(-1.0)*b;}
typedef array<Poly,3> PV;static PV operator+(const PV&a,const PV&b){return{a[0]+b[0],a[1]+b[1],a[2]+b[2]};}static PV operator-(const PV&a,const PV&b){return{a[0]-b[0],a[1]-b[1],a[2]-b[2]};}static PV operator*(const Poly&p,const PV&a){return{p*a[0],p*a[1],p*a[2]};}static PV pv(const V3&v){return{Poly(v[0]),Poly(v[1]),Poly(v[2])};}static Poly pdot(const PV&a,const PV&b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}static PV pcx(const PV&a,const PV&b){return{a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
static const V3 V[7]={{-7,7,7},{7,-7,7},{7,7,-7},{3,-4,-4},{-4,3,-4},{-4,-4,3},{7,7,7}};
struct XBox{double lo[NX],hi[NX];};
// dense tensor with fixed degrees
struct Ten{Ex d;vector<double>c;};
static size_t tsz(const Ex&d){size_t s=1;for(int i=0;i<NX;i++)s*=d[i]+1;return s;}
static void toBern(const Poly&p,const Ex&d,const XBox&b,vector<double>&out,bool norm){ // Bernstein coefficients on the box; norm: if lo=0 scale coefficient i by hi^-i
 size_t N=tsz(d);out.assign(N,0);for(auto&[e,v]:p.t){size_t k=0;for(int i=NX-1;i>=0;i--)k=k*(d[i]+1)+e[i];out[k]=v;}size_t st=1;static thread_local vector<double>tmp;double C[12][12]={};for(int i=0;i<12;i++){C[i][0]=1;for(int j=1;j<=i;j++)C[i][j]=C[i-1][j-1]+(j<i?C[i-1][j]:0);}
 for(int v=0;v<NX;v++){int n=d[v];double lo=b.lo[v],w=b.hi[v]-lo;double M[12][12];for(int j=0;j<=n;j++){double q[12];for(int i=0;i<=n;i++)q[i]=i<=j?C[j][i]*pow(lo,j-i)*pow(w,i):0;for(int i=0;i<=n;i++){double s=0;for(int k=0;k<=i;k++)s+=C[i][k]/C[n][k]*q[k];if(norm&&lo==0)s/=pow(w,i);M[i][j]=s;}}
  if(n>0)for(size_t o=0;o<N;o+=st*(n+1))for(size_t p0=0;p0<st;p0++){double x[12],y[12];for(int j=0;j<=n;j++)x[j]=out[o+p0+j*st];for(int i=0;i<=n;i++){y[i]=0;for(int j=0;j<=n;j++)y[i]+=M[i][j]*x[j];}for(int i=0;i<=n;i++)out[o+p0+i*st]=y[i];}
  st*=n+1;}}
struct Col{int s,j,an;Poly Y[3];Poly T[7][3];}; // force pair: inner s, outer j, coefficient monomial an
struct Chart{string name;PV n,w;vector<Poly> anz;vector<array<int,3>> pairs;vector<Poly> mult; // mult: g>=0 in the cell; f - lambda g >= 0
 Ex need{};          // order of vanishing allowed (rows with lower Bernstein index in a lo=0 variable only need >= 0)
 XBox root;V3 nref;double ww[NX]={1,1,1,1,1};function<bool(const XBox&)> dom;
 vector<Col>cols;Ex df{},dt_{};
 void finish(){Poly D=Poly(1)+pdot(w,w);Poly one2=Poly(1)-pdot(w,w);for(auto&pr:pairs){Col c;c.s=pr[0];c.j=pr[1];c.an=pr[2];PV sv=pv(V[c.s]);PV N=one2*sv+(2.0*pdot(w,sv))*w+Poly(2)*pcx(w,sv);PV X=N-D*pv(V[c.j]);PV Yv=pcx(X,n);for(int i=0;i<3;i++){c.Y[i]=anz[c.an]*Yv[i];upd(df,c.Y[i]);}for(int j=0;j<7;j++){V3 df0=ad(V[c.j],V[j],-1);PV Tv=pcx(pv(df0),n);for(int i=0;i<3;i++){c.T[j][i]=Tv[i];upd(dt_,c.T[j][i]);}}cols.push_back(c);}for(auto&g:mult)upd(df,g);}
 static void upd(Ex&d,const Poly&p){for(auto&[e,v]:p.t)for(int i=0;i<NX;i++)d[i]=max(d[i],e[i]);}
};
struct CWit{vector<double>c;double t;}; // 3 per column, then multipliers
static thread_local Simplex GS;static double pt(int r){unsigned h=r*2654435761u;h^=h>>13;h*=0x5bd1e995;h^=h>>15;return 1e-5*(1+(h%10007)/10007.);}
// maximize t: rows A z >= w t ; z free for the first nf, >=0 after; E z = 0; norm.z = 1
static double solveGen(int nz,int nf,const vector<vector<double>>&A,const vector<double>&wt,const vector<vector<double>>&E,const vector<double>&norm,vector<double>&z){int m=nz+1,nr=A.size(),ne=E.size(),ns=nz-nf,nc=nr+ns+2*ne+2;Simplex&S=GS;S.init(m,nc);int rh=nc+m;auto a=[&](int r,int c)->double&{return S.a[r*(size_t)S.W+c];};for(int r=0;r<nr;r++){double mx=0;for(double x:A[r])mx=max(mx,fabs(x));double f=1/mx;a(0,r)=wt[r]*f;for(int i=0;i<nz;i++)a(1+i,r)=A[r][i]*f;}for(int i=0;i<ns;i++)a(1+nf+i,nr+i)=1;for(int e=0;e<ne;e++)for(int i=0;i<nz;i++){a(1+i,nr+ns+2*e)=E[e][i];a(1+i,nr+ns+2*e+1)=-E[e][i];}int zc=nr+ns+2*ne;for(int i=0;i<nz;i++){a(1+i,zc)=-norm[i];a(1+i,zc+1)=norm[i];}
 for(int r=0;r<m;r++){a(r,rh)=(r==0?1:0)+pt(r);a(r,nc+r)=1;S.bas[r]=nc+r;}double*O=S.row(m),*O1=S.row(m+1);O[zc]=1;O[zc+1]=-1;for(int r=0;r<m;r++){double*R=S.row(r);for(int j=0;j<nc;j++)O1[j]-=R[j];O1[rh]-=R[rh];}
 int k1=S.run(1,nc,3000);double p1=S.row(m+1)[rh];if(k1<0||p1<-1e-7){if(getenv("DBG"))printf("phase1 k %d val %.3g m %d nc %d\n",k1,p1,m,nc);return -1e9;}k1=S.run(0,nc,3000);if(k1==-1){if(getenv("DBG"))printf("phase2 k %d obj %.3g\n",k1,-S.row(m)[rh]);return -1e9;}z.resize(nz);for(int i=0;i<nz;i++)z[i]=S.row(m)[nc+1+i];return -S.row(m)[rh];}
static double chartLeaf(const Chart&C,const XBox&b,CWit&W){int nc=C.cols.size(),nm=C.mult.size(),nz=3*nc+nm;static thread_local vector<vector<double>>F;F.resize(nz);for(int k=0;k<nc;k++)for(int i=0;i<3;i++)toBern(C.cols[k].Y[i],C.df,b,F[3*k+i],true);for(int g=0;g<nm;g++)toBern(-1.0*C.mult[g],C.df,b,F[3*nc+g],true);
 vector<vector<double>>A;vector<double>wt;size_t N=tsz(C.df);for(size_t r=0;r<N;r++){double mx=0;for(auto&f:F)mx=max(mx,fabs(f[r]));if(mx<1e-9)continue;size_t q=r;bool low=false;for(int i=0;i<NX;i++){int e=q%(C.df[i]+1);q/=C.df[i]+1;if(b.lo[i]==0&&e<C.need[i])low=true;}vector<double>R(nz);for(int i=0;i<nz;i++){R[i]=F[i][r];if(fabs(R[i])<1e-9)R[i]=0;}A.push_back(R);wt.push_back(low?0:1);}
 size_t Nt=tsz(C.dt_);vector<double>u[3];for(int k=0;k<nc;k++)for(int j=0;j<7;j++)if(j!=C.cols[k].j){for(int i=0;i<3;i++)toBern(C.cols[k].T[j][i],C.dt_,b,u[i],true);for(size_t r=0;r<Nt;r++){double mx=max(fabs(u[0][r]),max(fabs(u[1][r]),fabs(u[2][r])));if(mx<1e-9)continue;vector<double>R(nz,0);for(int i=0;i<3;i++)R[3*k+i]=fabs(u[i][r])<1e-9?0:u[i][r];bool dup=false;for(int q=max(0,(int)A.size()-(int)Nt);q<(int)A.size()&&!dup;q++)if(wt[q]==0&&A[q]==R)dup=true;if(!dup){A.push_back(R);wt.push_back(0);}}}
 vector<vector<double>>E;for(size_t an=0;an<C.anz.size();an++)for(int i=0;i<3;i++){vector<double>R(nz,0);bool any=false;for(int k=0;k<nc;k++)if(C.cols[k].an==(int)an){R[3*k+i]=1;any=true;}if(any)E.push_back(R);}
 vector<double>nr(nz,0);auto pe=[&](const Poly&p,const double*x){double q=0;for(auto&[e,v]:p.t){double t=v;for(int i=0;i<NX;i++)for(int z=0;z<e[i];z++)t*=x[i];q+=t;}return q;};
 vector<V3>nvw;for(int m=0;m<4;m++){double x[NX];for(int i=0;i<NX;i++)x[i]=(b.lo[i]+b.hi[i])/2;x[0]=b.lo[0];x[1]=m&1?b.hi[1]:b.lo[1];x[2]=m&2?b.hi[2]:b.lo[2];V3 q;for(int i=0;i<3;i++)q[i]=pe(C.n[i],x);nvw.push_back(q);}for(int m=0;m<4;m++){double x[NX];for(int i=0;i<NX;i++)x[i]=(b.lo[i]+b.hi[i])/2;x[0]=b.hi[0];x[1]=m&1?b.hi[1]:b.lo[1];x[2]=m&2?b.hi[2]:b.lo[2];V3 q;for(int i=0;i<3;i++)q[i]=pe(C.n[i],x);nvw.push_back(q);}
 double xm[NX];for(int i=0;i<NX;i++)xm[i]=b.hi[i];xm[0]=b.lo[0]==0?1:b.hi[0];
 for(int k=0;k<nc;k++)for(size_t m=0;m<nvw.size();m++){V3 q=cx(V[C.cols[k].j],nvw[m]);double f=(m<4?.25:.25/(b.lo[0]==0?b.hi[0]:1))/20;(void)xm;for(int i=0;i<3;i++)nr[3*k+i]+=f*q[i];}for(int g=0;g<nm;g++)nr[3*nc+g]=1;
 W.t=solveGen(nz,3*nc,A,wt,E,nr,W.c);return W.t;}
