// Writes the certificate of a cube as Lean data for SeptopertFamilyKernel/Check.lean, for make_modules.py.
//   write-kernel-data X Y Z IN.cube OUT.txt      (IN.cube is a file written by make-cubes)
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <fstream>
#include <iterator>
#include <map>
#include <string>
#include <vector>
#include "cone.h"
#include "family.h"
using namespace family; using namespace std;
using U128=unsigned __int128;
vector<uint8_t> B; size_t pos;
int64_t PI(){uint64_t z=0;int s=0;for(;;){uint8_t b=B.at(pos++);z|=(uint64_t)(b&127)<<s;s+=7;if(b<128)break;}return z&1?-(int64_t)(z/2)-1:(int64_t)(z/2);}
struct Bits{vector<bool> b;void put(uint64_t x,int n){if(n<64&&(x>>n)){fprintf(stderr,"bits %lu %d\n",x,n);exit(1);}for(int i=0;i<n;i++)b.push_back(x>>i&1);}
  string hex(){string s;size_t n=(b.size()+3)/4;for(size_t i=n;i-->0;){int d=0;for(int j=0;j<4;j++)if(4*i+j<b.size()&&b[4*i+j])d|=1<<j;if(s.empty()&&d==0)continue;s+="0123456789abcdef"[d];}return s.empty()?"0":"0x"+s;}};
struct R{Ray v;U128 n;};
Int Ab(Int x){return x<0?-x:x;}
Int G(Int a,Int b){a=Ab(a);b=Ab(b);while(b){Int c=a%b;a=b;b=c;}return a;}
long nleaf,nray,nfail,npair,ncut,nnew,fleft; int maxd; double mS,mE,mGG; double lowrel=1e9;
// all 27 Bernstein coefficients of u.v positive
bool Pos(const Affine3&u,const Affine3&v){
  Int c[4][4]={};for(int k=0;k<3;k++)for(int i=0;i<4;i++)for(int j=0;j<4;j++)c[i][j]+=u[k][i]*v[k][j];
  for(int x=0;x<27;x++){int a[4]={1,x/9-1,x/3%3-1,x%3-1};Int s=0;for(int i=0;i<4;i++)for(int j=0;j<4;j++)s+=c[i][j]*a[i]*a[j];
    for(int i=1;i<4;i++)if(a[i]==0)s-=c[i][i];if(s<=0)return false;}
  return true;}
Cube*C;
Affine3 Edge(int a,int b){Affine3 e;for(int k=0;k<3;k++)for(int i=0;i<4;i++)e[k][i]=C->x[b][k][i]-C->x[a][k][i];return e;}
Affine3 Side(const int64_t*w,int a,int b){Affine3 e=Edge(a,b),n;for(int k=0;k<3;k++){int p=(k+1)%3,q=(k+2)%3;for(int i=0;i<4;i++)n[k][i]=w[p]*e[q][i]-w[q]*e[p][i];}return n;}
map<vector<int>,int> types; vector<vector<int>> tylist;
string Walk(const vector<R>&L,const Cone&c,int d){
  int t=B.at(pos++);
  if(t==0){fprintf(stderr,"empty\n");exit(1);}
  if(t==1){nleaf++;int64_t w[3];for(auto&x:w)x=PI();vector<int>h(7);for(int&x:h)x=PI();
    if(!types.count(h)){types[h]=tylist.size();tylist.push_back(h);}
    auto Left=[&](int c0,int a,int b){return Pos(Side(w,a,b),Edge(a,c0));};
    for(int v=0;v<7;v++){int a=h[v]%7,b=h[v]/7%7,e=h[v]/49;bool ok=h[v]>=343?Left(b,v,a):Left(e,a,b)&&Left(v,a,b)&&Left(v,b,e)&&Left(v,e,a);if(!ok)fleft++;}
    int n=PI();struct M{int k,e,g;int64_t w[6];};map<Ray,M> ms;for(int i=0;i<n;i++){M m;m.k=PI();m.e=PI();m.g=PI();for(auto&x:m.w)x=PI();ms[c.Rays()[i]]=m;}
    if(ms.size()!=L.size()){fprintf(stderr,"number of rays %zu %zu\n",ms.size(),L.size());exit(1);}
    Bits D;D.put(types[h],8);for(auto x:w)D.put(x+32768,16);
    for(auto&r:L){nray++;if(!ms.count(r.v)){fprintf(stderr,"ray\n");exit(1);}M m=ms[r.v];
      Int S=0;for(Int x:r.v)S+=Ab(x);int b=0;for(auto x:m.w)while(x<-(1LL<<b)||x>=(1LL<<b))b++;
      mS=max(mS,log2((double)S)+m.k);mE=max(mE,(double)b+m.e);mGG=max(mGG,(double)b+m.g);
      bool ok=log2((double)S)+m.k<=60&&b+m.e<=33&&b+m.g<=60;
      for(int v=0;v<7&&ok;v++)if(h[v]>=343){int a=h[v]%7,bb=h[v]/7%7;auto dd=Displacement(r.v,v);Affine3 ve;Int o[3]={(Int)m.w[0]<<m.e,(Int)m.w[1]<<m.e,(Int)m.w[2]<<m.e};
        for(int k=0;k<3;k++){int p=(k+1)%3,q=(k+2)%3;for(int i=0;i<4;i++)ve[k][i]=o[p]*C->x[v][q][i]-o[q]*C->x[v][p][i];ve[k][0]+=(dd[k]<<m.k)+((Int)m.w[3+k]<<m.g);}
        ok=ok&&Pos(Side(w,v,a),ve)&&Pos(Side(w,bb,v),ve);}
      if(!ok)nfail++;
      D.put(m.k,6);D.put(m.e,6);D.put(m.g,6);D.put(b,5);for(auto x:m.w)D.put(x+(1LL<<b),b+1);}
    return "(.l "+D.hex()+")";}
  ncut++;maxd=max(maxd,d+1);Row a;for(auto&x:a)x=PI();Bits D;for(auto x:a)D.put(x+32768,16);
  struct A{const R*r;Int x;};vector<A>P,N,Z;
  for(auto&r:L){Int x=Dot(a,r.v);A y{&r,Ab(x)};auto&V=x>0?P:x<0?N:Z;V.insert(V.begin(),y);}
  for(auto&r:L)for(auto&s:L)if(&r!=&s&&(s.n|r.n)==r.n){fprintf(stderr,"irr\n");exit(1);}
  vector<R> New;npair+=P.size()*N.size();
  for(auto&i:P)for(size_t jj=0;jj<N.size();jj++){auto&j=N[jj];U128 u=i.r->n|j.r->n;bool adj=true;for(auto&k:L)if(&k!=i.r&&&k!=j.r&&(k.n|u)==u){adj=false;break;}
    if(!adj)continue;Ray v;Int g=0;for(int k=0;k<6;k++){v[k]=j.x*i.r->v[k]+i.x*j.r->v[k];g=G(g,v[k]);}for(auto&x:v)x/=g;{int l=0;while((U128)g>>l)l++;D.put(l,7);for(int z=0;z<l;z++)D.put((uint64_t)((U128)g>>z&1),1);}New.insert(New.begin(),R{v,2*u});nnew++;}
  auto Ch=[&](vector<A>&Q){vector<R> r=New;for(auto&q:Q)r.insert(r.begin(),R{q.r->v,2*q.r->n+1});for(auto&q:Z)r.insert(r.begin(),R{q.r->v,2*q.r->n});return r;};
  Cone b=c,e=c;b.Clip(Negate(a));e.Clip(a);
  string s1=Walk(Ch(N),b,d+1),s2=Walk(Ch(P),e,d+1);
  return "(.c "+D.hex()+"\n"+s1+" "+s2+")";
}
vector<string> trees(32);
void Top(const Cone&c,int k,int s){ // s: digits of nonnegative coordinates
  if(k==6){vector<R>L;for(int i=0;i<6;i++){Ray v={};v[i]=(s>>i&1)?1:-1;L.push_back(R{v,(U128)1<<i});}trees[s>>1]=Walk(L,c,6);return;}
  if(B.at(pos++)!=2){fprintf(stderr,"top\n");exit(1);}Row a;for(auto&x:a)x=PI();for(int i=0;i<6;i++)if(a[i]!=(i==k)){fprintf(stderr,"top cut\n");exit(1);}
  Cone b=c,e=c;b.Clip(Negate(a));e.Clip(a);Top(b,k+1,s);Top(e,k+1,s|1<<k);}
int main(int n,char**v){
  Center ce={atoi(v[1]),atoi(v[2]),atoi(v[3])};C=new Cube(ce);
  ifstream f(v[4],ios::binary);B.assign(istreambuf_iterator<char>(f),{});
  Row h;for(auto&x:h)x=PI();Cone c;c.Clip(h);Top(c,1,1);
  if(n>5){FILE*o=fopen(v[5],"w");for(size_t i=0;i<tylist.size();i++){fprintf(o,"%s[",i?",\n":"");for(int j=0;j<7;j++){int x=tylist[i][j];fprintf(o,"%s",j?", ":"");if(x<343)fprintf(o,".inner %d %d %d",x%7,x/7%7,x/49);else fprintf(o,".corner %d %d",x%7,x/7%7);}fprintf(o,"]");}
    fprintf(o,"\n%%\n");for(auto&t:trees)fprintf(o,"%s\n%%\n",t.c_str());fclose(o);}
  printf("%d %d %d leaves %ld rays %ld fail %ld left fail %ld cuts %ld pairs %ld new %ld maxd %d types %zu bits kS %.1f e %.1f g %.1f\n",ce[0],ce[1],ce[2],nleaf,nray,nfail,fleft,ncut,npair,nnew,maxd,tylist.size(),mS,mE,mGG);
}
