// Optimal constant leaf by LP.  Unknown c_s in R^3 (s=0..6), sum c_s = 0, support bounds h[s][v] >= c_s.Z_v[j].
// Rows r: sum_s c_s.Y_r[s] - ka_r sum_s h[s][v(r)] - sum_p P_rp pen_p >= t.  Penalties pen_p >= 0, pen_p >= sum_s c_s.Gc[s] + gh sum_s h[s][v].
// Contact views: h[s][v] = c_s.Z_v[s].  Normalization sum_s h[s][0] = 1.  Maximize t.  Solved as its dual by a tableau simplex.
#pragma once
#include <array>
#include <vector>
#include <cmath>
#include <cstring>
#include <algorithm>
typedef std::array<double,3> V3;
static inline V3 cx(const V3&a,const V3&b){return{a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
static inline double dt(const V3&a,const V3&b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
static inline V3 ad(const V3&a,const V3&b,double f=1){return{a[0]+f*b[0],a[1]+f*b[1],a[2]+f*b[2]};}
static inline V3 sm(const V3&a,double f){return{a[0]*f,a[1]*f,a[2]*f};}
static const int NV=7;
struct LRow{V3 Y[NV];double ka;int v;double P[12];};
struct LPen{V3 Gc[NV];double gh;int v;int p;}; // p < 0: no penalty, 0 >= sum_s c_s.Gc[s] + gh sum_s h[s][v]
struct LView{V3 Z[NV];bool contact;};
struct Leaf{std::vector<LRow> rows;std::vector<LPen> pens;std::vector<LView> views;int np=0,nq=2;std::vector<std::array<V3,NV>> eq; // extra: contact constraints c_s.(T[s]-T[j])>=0
 void clear(){rows.clear();pens.clear();views.clear();eq.clear();np=0;}};
struct Simplex{int m,nc,W;std::vector<double>a;std::vector<int>bas;double*row(int i){return &a[i*(size_t)W];}
 void init(int m_,int nc_){m=m_;nc=nc_;W=nc+m+1;W=(W+7)/8*8;a.assign((m+2)*(size_t)W,0);bas.assign(m,0);}
 void pivot(int r,int c){double*R=row(r);double f=1/R[c];for(int j=0;j<W;j++)R[j]*=f;R[c]=1;for(int i=0;i<m+2;i++)if(i!=r){double*S=row(i);double g=S[c];if(g!=0){for(int j=0;j<W;j++)S[j]-=g*R[j];S[c]=0;}}bas[r]=c;}
 // minimize objective row k over allowed columns [0,lim)
 int run(int k,int lim,int maxit){int rh=nc+m;for(int it=0;it<maxit;it++){double*O=row(m+k);int c=-1;double b=-1e-10;for(int j=0;j<lim;j++)if(O[j]<b){b=O[j];c=j;}if(c<0)return it;int r=-1;double q=1e300,pv=0;for(int i=0;i<m;i++){double x=row(i)[c];if(x>1e-9){double t=row(i)[rh]/x;if(t<q-1e-13||(t<q+1e-13&&x>pv)){q=t;r=i;pv=x;}}}if(r<0)return -1;pivot(r,c);}return -2;}
};
// returns t (or -1e9 on failure); c filled
// off: bit s set forces c_s = 0
static double solveLeaf(const Leaf&L,V3*c,double*pen=nullptr,int off=0){
 int nv=L.views.size(),nr=L.rows.size(),npn=L.pens.size(),np=L.np;int rows=1+3*NV+NV*nv+np;
 // columns: mu[s][v][j] (or for contact views: mu>=0 for h_s - c.Z_j>=0 for all j and one free-sign: h_s <= c.Z_s), eq, nu, pi, slack(pen), y+-, z+-
 static thread_local Simplex S;int nmu=NV*nv*NV,nct=0;for(auto&v:L.views)if(v.contact)nct+=NV;int neq=L.eq.size()*NV*NV;int nc=nmu+nct+neq+nr+npn+np+6+2+6*__builtin_popcount(off);S.init(rows,nc);int rh=nc+rows;
 auto rc=[&](int s,int i){return 1+3*s+i;};auto rhh=[&](int s,int v){return 1+3*NV+s*nv+v;};auto rp=[&](int p){return 1+3*NV+NV*nv+p;};
 int col=0;auto A=[&](int r,int cc)->double&{return S.a[r*(size_t)S.W+cc];};
 for(int s=0;s<NV;s++)for(int v=0;v<nv;v++)for(int j=0;j<NV;j++,col++){for(int i=0;i<3;i++)A(rc(s,i),col)=-L.views[v].Z[j][i];A(rhh(s,v),col)=1;}
 for(int v=0;v<nv;v++)if(L.views[v].contact)for(int s=0;s<NV;s++,col++){for(int i=0;i<3;i++)A(rc(s,i),col)=L.views[v].Z[s][i];A(rhh(s,v),col)=-1;}
 for(auto&T:L.eq)for(int s=0;s<NV;s++)for(int j=0;j<NV;j++,col++)for(int i=0;i<3;i++)A(rc(s,i),col)=T[s][i]-T[j][i];
 int nu0=col;for(auto&R:L.rows){A(0,col)=1;for(int s=0;s<NV;s++){for(int i=0;i<3;i++)A(rc(s,i),col)=R.Y[s][i];A(rhh(s,R.v),col)=-R.ka;}for(int p=0;p<np;p++)A(rp(p),col)=-R.P[p];col++;}
 for(auto&G:L.pens){for(int s=0;s<NV;s++){for(int i=0;i<3;i++)A(rc(s,i),col)=-G.Gc[s][i];A(rhh(s,G.v),col)=-G.gh;}if(G.p>=0)A(rp(G.p),col)=1;col++;}
 for(int p=0;p<np;p++,col++)A(rp(p),col)=1; // sum <= 0  -> slack
 for(int i=0;i<3;i++)for(int sg=1;sg>=-1;sg-=2,col++)for(int s=0;s<NV;s++)A(rc(s,i),col)=sg;
 for(int s=0;s<NV;s++)if(off>>s&1)for(int i=0;i<3;i++)for(int sg=1;sg>=-1;sg-=2,col++)A(rc(s,i),col)=sg;
 int zc=col;for(int sg=1;sg>=-1;sg-=2,col++){for(int s=0;s<NV;s++)A(rhh(s,0),col)=-sg;for(int p=L.nq;p<np;p++)A(rp(p),col)=-sg;}
 (void)nu0;
 // disallow inner vertices: drop rows for c_s? emulate by a free column: c_s = 0
 // rhs with perturbation
 static const double pt[8]={1.37,2.11,.73,1.91,1.13,.57,2.39,1.71};for(int r=0;r<rows;r++){A(r,rh)=(r==0?1:0)+1e-9*pt[r&7]*(1+r%11*.07);A(r,nc+r)=1;S.bas[r]=nc+r;}
 double*O=S.row(rows),*O1=S.row(rows+1);O[zc]=1;O[zc+1]=-1;for(int r=0;r<rows;r++)for(int j=0;j<S.W;j++)if(j<nc||j==rh)O1[j]-=S.row(r)[j];
 int k=S.run(1,nc,1500);if(k<0)return -1e9;if(S.row(rows+1)[rh]<-1e-7)return -1e9;
 // drive: forbid artificials; run phase 2
 k=S.run(0,nc,1500);if(k==-1)return -1e9;double t=-S.row(rows)[rh];
 // multipliers: reduced cost of artificial r = -y_r  => primal variable
 for(int s=0;s<NV;s++)for(int i=0;i<3;i++)c[s][i]=S.row(rows)[nc+rc(s,i)];
 if(pen)for(int p=0;p<np;p++)pen[p]=S.row(rows)[nc+rp(p)];
 return t;}
