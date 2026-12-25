// Literal port (GMP) of proof/CompactSeptopert/Check.lean: the exact test of one leaf.  All numbers are natural numbers.
#pragma once
#include <gmpxx.h>
#include <vector>
#include <cstdint>
typedef mpz_class Z;
namespace chk{
static inline Z shl(const Z&x,unsigned long b){Z r;mpz_mul_2exp(r.get_mpz_t(),x.get_mpz_t(),b);return r;}
static inline Z shr(const Z&x,unsigned long b){Z r;mpz_fdiv_q_2exp(r.get_mpz_t(),x.get_mpz_t(),b);return r;}
static inline Z lowb(const Z&x,unsigned long b){Z r;mpz_fdiv_r_2exp(r.get_mpz_t(),x.get_mpz_t(),b);return r;}
static inline Z L(int i){return shl(Z(1),112ul*i);}
static inline Z sub(const Z&x,const Z&y){if(x<=y)return Z(0);return Z(x-y);}
struct K{Z S=16384,SS=268435456,S2=32768,X1=L(1),X2=L(2),X3=L(3),X4=L(4),X8=L(8),M1=L(32),N1=M1-1,one4=1+X1+X2+X3,oneab=(1+X4)*(1+X8),one16=one4*oneab,one32=one16*(1+L(16)),oneabS=S*oneab,oneabS2=SS*oneab,E4=S*one4,nE4=N1*E4,nS=N1*S,p0c=1+X2,p1c=X1*p0c,q0c=1+X1,q1c=X2*q0c,a0c=1+X8,a1c=X4*a0c,b0c=1+X4,b1c=X8*b0c,beta32=Z("17179869184")*one32;
 Z J(int j)const{return L(32*j);}Z K0,K1,K2,Kc,I0,I1,I2,T4,T32,T64,T128,hoff,woff,R1=L(16),R2=L(32),TA=SS*(1+R1+2*R2),Y1=L(48),Y2=L(96),V4=2*((1+Y1)*(1+Y2)),y1c=Y1*(1+Y2),y2c=Y2*(1+Y1),Be16=Z("302231454903657293676544")*one16,ones=one16*((1+R1+R2)*((1+Y1)*(1+Y2))),TOP=shl(ones,111),TOP1=TOP-ones;
 K(){K0=14*J(1)+14*J(2)+10*J(3)+3*J(4)+3*J(5)+14*J(6)+14*J(7);K1=14*J(0)+14*J(2)+3*J(3)+10*J(4)+3*J(5)+14*J(6)+14*J(7);K2=14*J(0)+14*J(1)+3*J(3)+3*J(4)+10*J(5)+14*J(6)+14*J(7);Kc=beta32*(14*J(0)+14*J(1)+14*J(2)+26*J(3)+26*J(4)+26*J(5));
  I0=14*L(24)+14*L(20)+10*L(16)+3*L(12)+3*L(8)+14*L(4)+14*L(0);I1=14*L(28)+14*L(20)+3*L(16)+10*L(12)+3*L(8)+14*L(4)+14*L(0);I2=14*L(28)+14*L(24)+3*L(16)+3*L(12)+10*L(8)+14*L(4)+14*L(0);
  T4=shl(one4,111);T32=shl(one32,111);T64=T32*(1+L(32));T128=T64*(1+L(64));hoff=N1*(Z("5772436045824")*one4);woff=N1*(Z("1236950581248")*one4);}};
static const K k;
static Z sb(const Z&x,const Z&y){return Z(x+k.N1*y);}
static Z mx(const Z&x,const Z&y,const Z&T){Z u=sub(Z(x|T),y);Z t=Z(u&T);Z m=sub(t,shr(t,111));return Z(y+Z(u&m));}
static Z half(const Z&v,unsigned long b,const Z&T){return mx(shr(v,b),lowb(v,b),T);}
static Z hadd(const Z&v,unsigned long b){return Z(shr(v,b)+lowb(v,b));}
static Z supp(const Z&D0,const Z&D1,const Z&D2){Z v=D0*k.K0+D1*k.K1+D2*k.K2+k.Kc;return hadd(hadd(hadd(half(half(half(v,14336,k.T128),7168,k.T64),3584,k.T32),1792),896),448);}
static Z crb(const Z&n1,const Z&C2,const Z&n2,const Z&C1){Z t=sb(Z(n1*C2),Z(n2*C1))+k.beta32;return lowb(t,3584);}
static Z wext(const Z&D,const Z&I){Z t=D*I;return Z(lowb(shr(t,3136),448)+k.woff);}
static Z bi(const Z&x){Z t=x+k.Be16;return lowb(t,3584);}
static bool last(const Z&T,const Z&t2,const Z&tr,const Z&r2,const Z&Ut,const Z&Ur,const Z&Us,const Z&P2,const Z&P3,const Z&wa,const Z&wb){
 Z a=T+(k.V4*(t2*Ut+tr*Ur+r2*Us)+r2*(P2*(wa*k.y1c)+P3*(wb*k.y2c)));Z b=k.Be16*(k.V4*(t2+tr+r2)+r2*(wa*k.y1c+wb*k.y2c));Z d=sub(a,b);return Z(d&k.TOP)==k.TOP;}
struct Mult{Z x2=0,xr=0,y2=0;};
struct Views{Z P,Q,R;};
static Z dist2(long x,long o){long d=x>o?x-o:o-x;return Z(d*d);}
static Z pack(long x0,long x1,const Z&c0,const Z&c1){return Z(k.nE4+Z(x0)*c0+Z(x1)*c1);}
static Z packsq(long x0,long x1,const Z&c0,const Z&c1){return Z(dist2(x0,16384)*c0+dist2(x1,16384)*c1);}
static Views views(long p0,long p1,long q0,long q1){Views v;Z one=1,zero=0;if(p0<=q0&&q1<=p1){v.P=pack(q0,q1,one,k.X2)+Z(p1)*k.p1c;v.Q=pack(q0,q1,k.q0c,k.q1c);v.R=packsq(q0,q1,one,k.X2)+packsq(p1,16384,k.p1c,zero)+packsq(q0,q1,k.q0c,k.q1c);}
 else if(q0<=p0&&p1<=q1){v.P=pack(p0,p1,k.p0c,k.p1c);v.Q=pack(p0,p1,k.X2,k.X3)+Z(q0)*k.q0c;v.R=packsq(p0,p1,k.p0c,k.p1c)+packsq(p0,p1,k.X2,k.X3)+packsq(q0,16384,k.q0c,zero);}
 else{v.P=pack(p0,p1,k.p0c,k.p1c);v.Q=pack(q0,q1,k.q0c,k.q1c);v.R=packsq(p0,p1,k.p0c,k.p1c)+packsq(q0,q1,k.q0c,k.q1c);}return v;}
struct Cert{long v[4]={0,0,0,0};long l8=0,l9=0;int al=8192;long c[7][3]={};int l=6,i=0,kk=0;bool mul=false,con=false;}; // mirrors v[1..3]
struct IBox{int f,kind;bool neg;long x[5][2];}; // p,q,a,b (offset by S), r
static void rays(int kind,long r0,long r1,Z&t2,Z&tr,Z&r2){Z RT=k.S*(Z(r0)+Z(r1)*k.R1+Z(r0+r1)*k.R2),RS=Z(r0*r0)+Z(r1*r1)*k.R1+Z(2*r0*r1)*k.R2;tr=RT;if(kind==0){t2=k.TA;r2=RS;}else{t2=RS;r2=k.TA;}}
static bool test(const IBox&b,const Cert&C){const Z sg=b.neg?k.N1:Z(1);Views vw=views(b.x[0][0],b.x[0][1],b.x[1][0],b.x[1][1]);Z n[3];{Z e[3]={k.E4,vw.P,vw.Q};for(int i=0;i<3;i++)n[i]=e[(i+b.f)%3];}
 Z a0=Z(b.x[2][0])+k.nS,a1=Z(b.x[2][1])+k.nS,b0=Z(b.x[3][0])+k.nS,b1=Z(b.x[3][1])+k.nS;Z A=a0*k.a0c+a1*k.a1c,B=b0*k.b0c+b1*k.b1c;Mult M;
 auto sz=[&](long x){return x>=0?Z(x):Z(k.N1*Z(-x));};
 if(C.mul){Z nn=2*(k.SS*k.one4+vw.R);Z v0=sz(C.v[0]),v1=sz(C.v[1]),v2=sz(C.v[2]),v3=sz(C.v[3]);Z nv0=k.N1*Z(labs(C.v[0])),nv=k.N1*Z(labs(C.v[1])+labs(C.v[2])+labs(C.v[3]));Z m0=sb(v3,v2),m1=sb(v1,v3),m2=sb(v2,v1);Z al=C.al;
  Z gt=k.oneab*(k.SS*(2*(nv0*k.E4+n[0]*m0+n[1]*m1+n[2]*m2)+nv*Z(268435456/C.al+1)*k.one4)+nv*al*nn);
  Z gs=(sg*k.S2)*((v0*k.E4)*(k.oneabS+A+B)+k.oneabS*sb(Z(m1*n[2]),Z(m2*n[1]))+A*sb(Z(m2*n[0]),Z(m0*n[2]))+B*sb(Z(m0*n[1]),Z(m1*n[0])));
  Z d=sb(vw.Q,vw.P);Z c8=k.oneabS2*(Z(C.l8)*d),c9=k.oneabS2*(Z(C.l9)*d);if(b.kind==0){M.x2=gt+c9;M.xr=gs+c8;}else{M.xr=gt+c8;M.y2=gs+c9;}}
 Z t2,tr,r2;rays(b.kind,b.x[4][0],b.x[4][1],t2,tr,r2);
 if(!C.con)return last(k.TOP1,t2,tr,r2,bi(M.x2),bi(M.xr),bi(M.y2),k.Be16,k.Be16,Z(0),Z(0));
 Z CC[3]={0,0,0};for(int s=0;s<7;s++)if(s!=C.l)for(int i=0;i<3;i++)if(C.c[s][i])CC[i]+=sz(C.c[s][i])*sb(L(4*s),L(4*C.l));
 Z D0=crb(n[1],CC[2],n[2],CC[1]),D1=crb(n[2],CC[0],n[0],CC[2]),D2=crb(n[0],CC[1],n[1],CC[0]);
 {const Z&D=C.i==0?D0:C.i==1?D1:D2;Z t=lowb(shr(D,448ul*C.kk),448)+Z("2596148429267413814265230984740863")*k.one4;if(Z(t&k.T4)!=k.T4)return false;}
 Z W00=wext(D0,k.I0),W11=wext(D1,k.I1),W22=wext(D2,k.I2),W01=wext(D0,k.I1),W10=wext(D1,k.I0),W02=wext(D0,k.I2),W20=wext(D2,k.I0),W12=wext(D1,k.I2),W21=wext(D2,k.I1);Z nh=k.N1*(supp(D0,D1,D2)+k.hoff);
 Z AB=(a0+a1*k.X4)*(b0+b1*k.X8),AA=(a0*a0)*k.a0c+(a1*a1)*k.a1c,BB=(b0*b0)*k.b0c+(b1*b1)*k.b1c;long wa=b.x[2][1]-b.x[2][0],wb=b.x[3][1]-b.x[3][0];
 Z Ut=M.x2+2*(k.oneabS2*(W00+W11+W22+nh));
 Z Ur=M.xr+2*((sg*k.S2)*(B*sb(W10,W01)+A*sb(W02,W20)+k.oneabS*sb(W21,W12)));
 Z Us=M.y2+2*(k.oneabS2*(W00+nh+k.N1*(W11+W22))+AA*(W11+nh+k.N1*(W00+W22))+BB*(W22+nh+k.N1*(W00+W11))+2*(k.S*(A*(W01+W10)+B*(W02+W20))+AB*(W12+W21)));
 Z P2=k.oneab*sb(Z(W00+W22),Z(W11+nh)),P3=k.oneab*sb(Z(W00+W11),Z(W22+nh));
 return last(k.TOP,t2,tr,r2,bi(Ut),bi(Ur),bi(Us),bi(P2),bi(P3),Z(wa*wa),Z(wb*wb));}
// find a positive direction coordinate at all corner views
static bool findPos(const IBox&b,Cert&C){Views vw=views(b.x[0][0],b.x[0][1],b.x[1][0],b.x[1][1]);long nv[4][3];for(int c=0;c<4;c++){long p=0,q=0;auto dg=[&](const Z&P){Z t=P+Z(1000000)*k.one4;return lowb(shr(t,112ul*c),112).get_si()-1000000;};Z P=vw.P,Q=vw.Q;p=dg(lowb(P,3584)),q=dg(lowb(Q,3584));long e[3]={16384,p,q};for(int i=0;i<3;i++)nv[c][i]=e[(i+b.f)%3];}
 for(int s=0;s<7;s++)for(int i=0;i<3;i++){bool ok=true;for(int c=0;c<4&&ok;c++){int j=(i+1)%3,l=(i+2)%3;__int128 d=(__int128)nv[c][j]*C.c[s][l]-(__int128)nv[c][l]*C.c[s][j];if(d<=0)ok=false;}if(ok){C.i=i;C.kk=s;return true;}}return false;}
struct Bits{std::vector<bool> b;void put(uint64_t v,int n){for(int i=0;i<n;i++)b.push_back(v>>i&1);}void app(const Bits&o){b.insert(b.end(),o.b.begin(),o.b.end());}};
static int width(long v){int w=1;while(v>=(1L<<(w-1))||v<-(1L<<(w-1)))w++;return w;}
static void emit(const Cert&C,Bits&o){o.put(C.con?(C.mul?6:5):7,3);if(!C.con)o.put(0,2);
 if(C.mul){int w=1;for(long v:C.v)w=std::max(w,width(v));for(long v:{C.l8,C.l9})while(v>=(1L<<w))w++;o.put(w-1,4);for(long v:C.v)o.put(v+(1L<<(w-1)),w);o.put(C.l8,w);o.put(C.l9,w);o.put(C.al-4096,13);}
 if(C.con){int w=1,m=0;for(int s=0;s<7;s++)if(s!=C.l)for(int i=0;i<3;i++)if(C.c[s][i]){m|=1<<s;w=std::max(w,width(C.c[s][i]));}o.put(m,7);o.put(C.l,3);o.put(w-1,4);o.put(C.i,2);o.put(C.kk,3);for(int s=0;s<7;s++)if(m>>s&1)for(int i=0;i<3;i++)o.put(C.c[s][i]+(1L<<(w-1)),w);}}
}
