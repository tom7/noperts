// Generic LP leaf on a box of a polynomial chart: view n(x), rotation w(x), x in R^5.
#pragma once
#include "lp.h"
#include <cstdio>
#include <cstdlib>
#include <string>
#include <map>
#include <functional>
#include <gmpxx.h>
typedef mpq_class Qq;typedef mpz_class Z;
#include <atomic>
#include <memory>
using namespace std;
static const int NX=5;typedef array<int,NX> Ex;
struct Poly{map<Ex,Qq>t;Poly(){}Poly(const Qq&c){if(c!=0)t[Ex{}]=c;}Poly(int c){if(c)t[Ex{}]=c;}Poly(double c){if(c!=0)t[Ex{}]=Qq(c);}static Poly var(int i){Poly p;Ex e{};e[i]=1;p.t[e]=1;return p;}};
static Poly operator+(const Poly&a,const Poly&b){Poly r=a;for(auto&[e,v]:b.t){Qq&x=r.t[e];x+=v;if(x==0)r.t.erase(e);}return r;}
static Poly operator*(const Poly&a,const Poly&b){Poly r;for(auto&[e,v]:a.t)for(auto&[f,w]:b.t){Ex g;for(int i=0;i<NX;i++)g[i]=e[i]+f[i];Qq&x=r.t[g];x+=v*w;if(x==0)r.t.erase(g);}return r;}
static Poly operator*(double c,const Poly&a){return Poly(c)*a;}static Poly operator-(const Poly&a,const Poly&b){return a+Poly(-1)*b;}
typedef array<Poly,3> PV;static PV operator+(const PV&a,const PV&b){return{a[0]+b[0],a[1]+b[1],a[2]+b[2]};}static PV operator-(const PV&a,const PV&b){return{a[0]-b[0],a[1]-b[1],a[2]-b[2]};}static PV operator*(const Poly&p,const PV&a){return{p*a[0],p*a[1],p*a[2]};}static PV pv(const V3&v){return{Poly(v[0]),Poly(v[1]),Poly(v[2])};}static Poly pdot(const PV&a,const PV&b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}static PV pcx(const PV&a,const PV&b){return{a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
// The vertices times SCALE, which is a power of 2 (then the numbers stay exact), less than 1 if they are large.
static std::array<V3,7> V;
static double SCALE = 1.0;
// A multiplier counts for so many units, as in Lean (`Solid.unit`).
static double UNIT = 1.0;
// Reads the lines `vertex X Y Z` and `multiplier_unit K` of ../compact/solids/*.txt.
static void readSolid(const char *file) {
  FILE *f = fopen(file, "r");
  if (f == nullptr) {
    fprintf(stderr, "Can't read %s\n", file);
    exit(1);
  }
  char line[1000];
  int n = 0;
  double x = 0, y = 0, z = 0, size = 0;
  while (fgets(line, sizeof line, f) != nullptr) {
    sscanf(line, "multiplier_unit %lf", &UNIT);
    if (n < 7 && sscanf(line, "vertex %lf %lf %lf", &x, &y, &z) == 3) {
      V[n++] = {x, y, z};
      size = max({size, fabs(x), fabs(y), fabs(z)});
    }
  }
  fclose(f);
  if (n != 7) {
    fprintf(stderr, "%s doesn't have 7 vertices\n", file);
    exit(1);
  }
  if (size > 1024) SCALE = 1.0 / (1 << 17);
  for (V3 &v : V) v = sm(v, SCALE);
}
struct XBox{double lo[NX],hi[NX];};
// dense tensor with fixed degrees
struct Ten{Ex d;vector<double>c;};
static size_t tsz(const Ex&d){size_t s=1;for(int i=0;i<NX;i++)s*=d[i]+1;return s;}
static void toBern(const Poly&p,const Ex&d,const XBox&b,vector<double>&out,bool norm){ // Bernstein coefficients on the box; norm: if lo=0 scale coefficient i by hi^-i
 size_t N=tsz(d);out.assign(N,0);for(auto&[e,v]:p.t){size_t k=0;for(int i=NX-1;i>=0;i--)k=k*(d[i]+1)+e[i];out[k]=v.get_d();}size_t st=1;double C[12][12]={};for(int i=0;i<12;i++){C[i][0]=1;for(int j=1;j<=i;j++)C[i][j]=C[i-1][j-1]+(j<i?C[i-1][j]:0);}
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
static thread_local Simplex GS;static thread_local double PTB=1e-5;static double pt(int r){unsigned h=r*2654435761u;h^=h>>13;h*=0x5bd1e995;h^=h>>15;return PTB*(1+(h%10007)/10007.);}
// maximize t: rows A z >= w t ; z free for the first nf, >=0 after; E z = 0; norm.z = 1
static thread_local vector<double> GY; // dual solution (rows, then bounds)
static double solveGen(int nz,int nf,const vector<vector<double>>&A,const vector<double>&wt,const vector<vector<double>>&E,const vector<double>&norm,vector<double>&z){int m=nz+1,nr=A.size(),ne=E.size(),ns=nz-nf,nc=nr+ns+2*ne+2;Simplex&S=GS;S.init(m,nc);int rh=nc+m;auto a=[&](int r,int c)->double&{return S.a[r*(size_t)S.W+c];};for(int r=0;r<nr;r++){double mx=0;for(double x:A[r])mx=max(mx,fabs(x));double f=1/mx;a(0,r)=wt[r]*f;for(int i=0;i<nz;i++)a(1+i,r)=A[r][i]*f;}for(int i=0;i<ns;i++)a(1+nf+i,nr+i)=1;for(int e=0;e<ne;e++)for(int i=0;i<nz;i++){a(1+i,nr+ns+2*e)=E[e][i];a(1+i,nr+ns+2*e+1)=-E[e][i];}int zc=nr+ns+2*ne;for(int i=0;i<nz;i++){a(1+i,zc)=-norm[i];a(1+i,zc+1)=norm[i];}
 for(int r=0;r<m;r++){a(r,rh)=(r==0?1:0)+pt(r);a(r,nc+r)=1;S.bas[r]=nc+r;}double*O=S.row(m),*O1=S.row(m+1);O[zc]=1;O[zc+1]=-1;for(int r=0;r<m;r++){double*R=S.row(r);for(int j=0;j<nc;j++)O1[j]-=R[j];O1[rh]-=R[rh];}
 int k1=S.run(1,nc,3000);double p1=S.row(m+1)[rh];if(k1<0||p1<-1e-7){if(getenv("DBG"))printf("phase1 k %d val %.3g m %d nc %d\n",k1,p1,m,nc);return -1e9;}k1=S.run(0,nc,3000);if(k1==-1){if(getenv("DBG"))printf("phase2 k %d obj %.3g\n",k1,-S.row(m)[rh]);return -1e9;}z.resize(nz);for(int i=0;i<nz;i++)z[i]=S.row(m)[nc+1+i];GY.assign(nr+ns,0);for(int r=0;r<m;r++)if(S.bas[r]<nr+ns)GY[S.bas[r]]=S.row(r)[rh];return -S.row(m)[rh];}
static double normVec(const Chart&C,const XBox&b,vector<double>&nr){int nc=C.cols.size(),nm=C.mult.size(),nz=3*nc+nm;nr.assign(nz,0);auto pe=[&](const Poly&p,const double*x){double q=0;for(auto&[e,v]:p.t){double t=v.get_d();for(int i=0;i<NX;i++)for(int z=0;z<e[i];z++)t*=x[i];q+=t;}return q;};
 vector<V3>nvw;for(int m=0;m<4;m++){double x[NX];for(int i=0;i<NX;i++)x[i]=(b.lo[i]+b.hi[i])/2;x[0]=b.lo[0];x[1]=m&1?b.hi[1]:b.lo[1];x[2]=m&2?b.hi[2]:b.lo[2];V3 q;for(int i=0;i<3;i++)q[i]=pe(C.n[i],x);nvw.push_back(q);}for(int m=0;m<4;m++){double x[NX];for(int i=0;i<NX;i++)x[i]=(b.lo[i]+b.hi[i])/2;x[0]=b.hi[0];x[1]=m&1?b.hi[1]:b.lo[1];x[2]=m&2?b.hi[2]:b.lo[2];V3 q;for(int i=0;i<3;i++)q[i]=pe(C.n[i],x);nvw.push_back(q);}
 double xm[NX];for(int i=0;i<NX;i++)xm[i]=b.hi[i];xm[0]=b.lo[0]==0?1:b.hi[0];
 for(int k=0;k<nc;k++)for(size_t m=0;m<nvw.size();m++){V3 q=cx(V[C.cols[k].j],nvw[m]);double f=(m<4?.25:.25/(b.lo[0]==0?b.hi[0]:1))/20;(void)xm;for(int i=0;i<3;i++)nr[3*k+i]+=f*q[i];}for(int g=0;g<nm;g++)nr[3*nc+g]=1;
return 0;}
static double chartLeaf(const Chart&C,const XBox&b,CWit&W){int nc=C.cols.size(),nm=C.mult.size(),nz=3*nc+nm;static thread_local vector<vector<double>>F;F.resize(nz);for(int k=0;k<nc;k++)for(int i=0;i<3;i++)toBern(C.cols[k].Y[i],C.df,b,F[3*k+i],true);for(int g=0;g<nm;g++)toBern(-1.0*C.mult[g],C.df,b,F[3*nc+g],true);
 vector<vector<double>>A;vector<double>wt;size_t N=tsz(C.df);for(size_t r=0;r<N;r++){double mx=0;for(auto&f:F)mx=max(mx,fabs(f[r]));if(mx<1e-9)continue;size_t q=r;bool low=false;for(int i=0;i<NX;i++){int e=q%(C.df[i]+1);q/=C.df[i]+1;if(b.lo[i]==0&&e<C.need[i])low=true;}vector<double>R(nz);for(int i=0;i<nz;i++){R[i]=F[i][r];if(fabs(R[i])<1e-9)R[i]=0;}A.push_back(R);wt.push_back(low?0:1);}
 size_t Nt=tsz(C.dt_);vector<double>u[3];for(int k=0;k<nc;k++)for(int j=0;j<7;j++)if(j!=C.cols[k].j){for(int i=0;i<3;i++)toBern(C.cols[k].T[j][i],C.dt_,b,u[i],true);for(size_t r=0;r<Nt;r++){double mx=max(fabs(u[0][r]),max(fabs(u[1][r]),fabs(u[2][r])));if(mx<1e-9)continue;vector<double>R(nz,0);for(int i=0;i<3;i++)R[3*k+i]=fabs(u[i][r])<1e-9?0:u[i][r];bool dup=false;for(int q=max(0,(int)A.size()-(int)Nt);q<(int)A.size()&&!dup;q++)if(wt[q]==0&&A[q]==R)dup=true;if(!dup){A.push_back(R);wt.push_back(0);}}}
 vector<vector<double>>E;for(size_t an=0;an<C.anz.size();an++)for(int i=0;i<3;i++){vector<double>R(nz,0);bool any=false;for(int k=0;k<nc;k++)if(C.cols[k].an==(int)an){R[3*k+i]=1;any=true;}if(any)E.push_back(R);}
 vector<double>nr;normVec(C,b,nr);
 W.t=solveGen(nz,3*nc,A,wt,E,nr,W.c);return W.t;}

typedef array<array<Qq,2>,NX> QBox;
static void toBernQ(const Poly&p,const Ex&d,const QBox&b,vector<Qq>&out){size_t N=tsz(d);out.assign(N,Qq(0));for(auto&[e,v]:p.t){size_t k=0;for(int i=NX-1;i>=0;i--)k=k*(d[i]+1)+e[i];out[k]=v;}size_t st=1;long C[12][12]={};for(int i=0;i<12;i++){C[i][0]=1;for(int j=1;j<=i;j++)C[i][j]=C[i-1][j-1]+(j<i?C[i-1][j]:0);}
 for(int v=0;v<NX;v++){int n=d[v];Qq lo=b[v][0],w=b[v][1]-lo;vector<Qq>pl(n+1,Qq(1)),pw(n+1,Qq(1));for(int i=1;i<=n;i++){pl[i]=pl[i-1]*lo;pw[i]=pw[i-1]*w;}vector<vector<Qq>>M(n+1,vector<Qq>(n+1));for(int j=0;j<=n;j++)for(int i=0;i<=n;i++){Qq s=0;for(int k=0;k<=min(i,j);k++)s+=Qq(C[i][k],C[n][k])*Qq(C[j][k])*pl[j-k]*pw[k];if(lo==0)s/=pw[i];M[i][j]=s;}
  if(n>0)for(size_t o=0;o<N;o+=st*(n+1))for(size_t p0=0;p0<st;p0++){vector<Qq>x(n+1);bool any=false;for(int j=0;j<=n;j++){x[j]=out[o+p0+j*st];if(x[j]!=0)any=true;}if(!any)continue;for(int i=0;i<=n;i++){Qq y=0;for(int j=0;j<=n;j++)if(x[j]!=0&&M[i][j]!=0)y+=M[i][j]*x[j];out[o+p0+i*st]=y;}}
  st*=n+1;}}

struct QWit{vector<Z> c;vector<Z> lam;int bits=0,neq=0;}; // integer witness: 3 per column, then multipliers
static bool PACKED=false;
static int packedBits(const vector<Col> &cols, const QWit &wit) {
  size_t number_bits = 1;
  std::map<int, int> contacts_for_power;
  for (size_t k = 0; k < cols.size(); k++) {
    bool used = false;
    for (int i = 0; i < 3; i++) {
      const Z size = abs(wit.c[3 * k + i]);
      if (size == 0) continue;
      used = true;
      const Z below = size - 1;
      number_bits =
          std::max(number_bits, mpz_sizeinbase(below.get_mpz_t(), 2) + 1);
    }
    if (used) contacts_for_power[cols[k].an]++;
  }

  Z max_mult = 0;
  for (const Z &l : wit.lam) max_mult = std::max(max_mult, l);
  // The tag, the size of the numbers, the flag for the multipliers, and the
  // number of contacts for two powers of s.
  int total = 1 + 5 + 1 + 2 * 4;
  if (max_mult > 0) {
    const Z below = max_mult - 1;
    number_bits =
        std::max(number_bits, mpz_sizeinbase(below.get_mpz_t(), 2) + 1);
    total += 5 + 2 * mpz_sizeinbase(max_mult.get_mpz_t(), 2);
  }

  // The force of the last contact isn't stored.
  for (const auto &[power, count] : contacts_for_power)
    total += (count - 1) * (6 + 3 * (int)number_bits) + 6;
  return total;
}
// Size of the leaf: characters, or with PACKED the binary digits in LocalCert.lean (chart-pack.cc)
static int costW(const vector<Col>&C,const QWit&Q){if(PACKED)return packedBits(C,Q);int r=0;for(size_t k=0;k+2<Q.c.size();k+=3)if(Q.c[k]!=0||Q.c[k+1]!=0||Q.c[k+2]!=0){r+=16;for(int i=0;i<3;i++)r+=Q.c[k+i].get_str().size();}for(auto&l:Q.lam)r+=l.get_str().size();return r;}
// two vectors for the same power of s aren't parallel (then some direction isn't 0)
static bool twodirs(const vector<Col>&C,const QWit&Q){for(size_t x=0;x<C.size();x++)for(size_t y=0;y<x;y++)if(C[x].an==C[y].an)for(int i=0;i<3;i++){int j=(i+1)%3;if(Q.c[3*x+i]*Q.c[3*y+j]!=Q.c[3*x+j]*Q.c[3*y+i])return true;}return false;}
// exact leaf by facial reduction and rounding
static atomic<long> xf[6];
static bool exactLeaf(const Chart&C,const XBox&b,const QBox&qb,const CWit&W,QWit&out,bool full){int nc=C.cols.size(),nm=C.mult.size();double mx=0;for(double x:W.c)mx=max(mx,fabs(x));vector<int>K,G;for(int k=0;k<nc;k++)if(full||max({fabs(W.c[3*k]),fabs(W.c[3*k+1]),fabs(W.c[3*k+2])})>1e-6*mx)K.push_back(k);for(int g=0;g<nm;g++)if(full||W.c[3*nc+g]>1e-6*mx)G.push_back(g);int nk=K.size(),ng=G.size(),nz=3*nk+ng;
 vector<vector<Qq>>F(nz);for(int a=0;a<nk;a++)for(int i=0;i<3;i++)toBernQ(C.cols[K[a]].Y[i],C.df,qb,F[3*a+i]);for(int g=0;g<ng;g++)toBernQ(Poly(-1)*C.mult[G[g]],C.df,qb,F[3*nk+g]);
 vector<vector<Qq>>R;auto push=[&](vector<Qq>&&r){bool any=false;for(auto&x:r)if(x!=0)any=true;if(any)R.push_back(move(r));};size_t N=tsz(C.df);for(size_t r=0;r<N;r++){vector<Qq>q(nz);for(int i=0;i<nz;i++)q[i]=F[i][r];push(move(q));}
 size_t Nt=tsz(C.dt_);vector<Qq>u[3];for(int a=0;a<nk;a++)for(int j=0;j<7;j++)if(j!=C.cols[K[a]].j){for(int i=0;i<3;i++)toBernQ(C.cols[K[a]].T[j][i],C.dt_,qb,u[i]);size_t st=R.size();for(size_t r=0;r<Nt;r++){vector<Qq>q(nz,Qq(0));for(int i=0;i<3;i++)q[3*a+i]=u[i][r];bool dup=false;for(size_t z=st;z<R.size();z++)if(R[z]==q)dup=true;if(!dup)push(move(q));}}
 size_t nr=R.size();vector<vector<double>>D(nr,vector<double>(nz));for(size_t r=0;r<nr;r++){double m=0;for(int i=0;i<nz;i++){D[r][i]=R[r][i].get_d();m=max(m,fabs(D[r][i]));}for(double&x:D[r])x/=m;}
 vector<vector<double>>E0;vector<vector<Qq>>EQ;for(size_t an=0;an<C.anz.size();an++)for(int i=0;i<3;i++){vector<double>e(nz,0);vector<Qq>q(nz,Qq(0));bool any=false;for(int a=0;a<nk;a++)if(C.cols[K[a]].an==(int)an){e[3*a+i]=1;q[3*a+i]=1;any=true;}if(any){E0.push_back(e);EQ.push_back(q);}}
 int ef=0;vector<double>nf,nn(nz);normVec(C,b,nf);for(int a=0;a<nk;a++)for(int i=0;i<3;i++)nn[3*a+i]=nf[3*K[a]+i];for(int g=0;g<ng;g++)nn[3*nk+g]=1;
 vector<char>eq(nr,0);vector<char>lz(ng,0);vector<double>z;double t=0;double save=PTB;PTB=1e-8;bool ok=false;for(int it=0;it<40;it++){vector<vector<double>>A,E=E0;vector<double>wt;vector<int>id;for(size_t r=0;r<nr;r++)if(eq[r])E.push_back(D[r]);else{A.push_back(D[r]);wt.push_back(1);id.push_back(r);}for(int g=0;g<ng;g++)if(lz[g]){vector<double>e(nz,0);e[3*nk+g]=1;E.push_back(e);}
  // reduce E to independent rows (floating point elimination)
  {vector<vector<double>>B;vector<int>pc;for(auto e:E){for(size_t i=0;i<B.size();i++){double f=e[pc[i]];if(f!=0)for(int j=0;j<nz;j++)e[j]-=f*B[i][j];}int p=0;for(int j=0;j<nz;j++)if(fabs(e[j])>fabs(e[p]))p=j;if(fabs(e[p])<1e-9)continue;double f=1/e[p];for(double&x:e)x*=f;for(auto&q:B){double g=q[p];if(g!=0)for(int j=0;j<nz;j++)q[j]-=g*e[j];}B.push_back(e);pc.push_back(p);}E=B;vector<vector<double>>A2;vector<double>w2;vector<int>i2;for(size_t r=0;r<A.size();r++){auto e=A[r];for(size_t i=0;i<B.size();i++){double f=e[pc[i]];if(f!=0)for(int j=0;j<nz;j++)e[j]-=f*B[i][j];}double m=0;for(double x:e)m=max(m,fabs(x));if(m<1e-9){eq[id[r]]=1;continue;}A2.push_back(A[r]);w2.push_back(wt[r]);i2.push_back(id[r]);}A=A2;wt=w2;id=i2;}
  t=solveGen(nz,3*nk,A,wt,E,nn,z);if(t<-1e8){xf[0]++;break;}if(t>2e-6){ok=true;break;}if(t<-1e-6){xf[1]++;break;}int add=0;for(size_t i=0;i<A.size();i++)if(GY[i]>1e-6){eq[id[i]]=1;add++;}for(int g=0;g<ng;g++)if(GY[A.size()+g]>1e-6&&!lz[g]){lz[g]=1;add++;}if(!add){xf[2]++;break;}}PTB=save;if(!ok){xf[4]++;return false;}
 for(size_t r=0;r<nr;r++)if(eq[r]){EQ.push_back(R[r]);}for(int g=0;g<ng;g++)if(lz[g]){vector<Qq>q(nz,Qq(0));q[3*nk+g]=1;EQ.push_back(q);}
 // exact elimination, pivots from the right
 vector<vector<Qq>>B;vector<int>pc;for(auto&e0:EQ){vector<Qq>e=e0;for(size_t i=0;i<B.size();i++)if(e[pc[i]]!=0){Qq f=e[pc[i]];for(int j=0;j<nz;j++)if(B[i][j]!=0)e[j]-=f*B[i][j];}int p=-1;for(int j=0;j<nz;j++)if(e[j]!=0)p=j;if(p<0)continue;Qq f=1/e[p];for(auto&x:e)x*=f;for(auto&q:B)if(q[p]!=0){Qq g=q[p];for(int j=0;j<nz;j++)if(e[j]!=0)q[j]-=g*e[j];}B.push_back(e);pc.push_back(p);}
 vector<char>isp(nz,0);for(int p:pc)isp[p]=1;double zm=0;for(double x:z)zm=max(zm,fabs(x));
 int bc=1<<30;for(int e4=0;e4<=88;e4++){if(bc<1<<30&&e4>ef+8)break;double sc=exp2(e4/4.);vector<Qq>x(nz,Qq(0));bool any=false;for(int i=0;i<nz;i++)if(!isp[i]){x[i]=Qq((long)llround(z[i]/zm*sc));if(x[i]!=0)any=true;}if(!any)continue;for(size_t i=0;i<B.size();i++){Qq s=0;for(int j=0;j<nz;j++)if(!isp[j]&&B[i][j]!=0)s-=B[i][j]*x[j];x[pc[i]]=s;}
  bool good=true;for(int g=0;g<ng&&good;g++)if(x[3*nk+g]<0)good=false;for(size_t r=0;r<nr&&good;r++){Qq s=0;for(int j=0;j<nz;j++)if(R[r][j]!=0&&x[j]!=0)s+=R[r][j]*x[j];if(s<0)good=false;}if(!good)continue;
  Z l=1,g=0;for(auto&q:x)mpz_lcm(l.get_mpz_t(),l.get_mpz_t(),q.get_den_mpz_t());QWit O;vector<Z>v(nz);for(int i=0;i<nz;i++){Qq q=x[i]*l;v[i]=q.get_num();mpz_gcd(g.get_mpz_t(),g.get_mpz_t(),v[i].get_mpz_t());}O.c.assign(3*nc,Z(0));O.lam.assign(nm,Z(0));O.bits=0;for(int i=0;i<nz;i++){v[i]/=g;O.bits=max(O.bits,(int)mpz_sizeinbase(v[i].get_mpz_t(),2));}for(int a=0;a<nk;a++)for(int i=0;i<3;i++)O.c[3*K[a]+i]=v[3*a+i];for(int h=0;h<ng;h++)O.lam[G[h]]=v[3*nk+h];O.neq=B.size();if(!twodirs(C.cols,O))continue;int z=costW(C.cols,O);if(z<bc){if(bc==1<<30)ef=e4;bc=z;out=O;}}
 if(bc<1<<30)return true;
 xf[3]++;return false;}
