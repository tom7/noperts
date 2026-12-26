// Small vectors, and a tableau simplex for the linear programs in chart.h.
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
struct Simplex{int m,nc,W;std::vector<double>a;std::vector<int>bas;double*row(int i){return &a[i*(size_t)W];}
 void init(int m_,int nc_){m=m_;nc=nc_;W=nc+m+1;W=(W+7)/8*8;a.assign((m+2)*(size_t)W,0);bas.assign(m,0);}
 void pivot(int r,int c){double*R=row(r);double f=1/R[c];for(int j=0;j<W;j++)R[j]*=f;R[c]=1;for(int i=0;i<m+2;i++)if(i!=r){double*S=row(i);double g=S[c];if(g!=0){for(int j=0;j<W;j++)S[j]-=g*R[j];S[c]=0;}}bas[r]=c;}
 // minimize objective row k over allowed columns [0,lim)
 int run(int k,int lim,int maxit){int rh=nc+m;for(int it=0;it<maxit;it++){double*O=row(m+k);int c=-1;double b=-1e-10;for(int j=0;j<lim;j++)if(O[j]<b){b=O[j];c=j;}if(c<0)return it;int r=-1;double q=1e300,pv=0;for(int i=0;i<m;i++){double x=row(i)[c];if(x>1e-9){double t=row(i)[rh]/x;if(t<q-1e-13||(t<q+1e-13&&x>pv)){q=t;r=i;pv=x;}}}if(r<0)return -1;pivot(r,c);}return -2;}
};
