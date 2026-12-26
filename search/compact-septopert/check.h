// Certificates of the main cover: the integers of a leaf, and their binary digits as proof/CompactSeptopert/Check.lean reads them. The exact test is testQ in far.cc.
#pragma once
#include <vector>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
namespace chk{
struct Cert{long v[4]={0,0,0,0};long l8=0,l9=0;int ia=5;long al()const{return 6656+320*ia;}long c[7][3]={};int l=6;bool mul=false,con=false;}; // mirrors v[1..3]
struct IBox{int f,kind;bool neg;long x[5][2];}; // p, q, x, y, z, shifted by S; kind 0: chart 0, kind 1: chart f + 1; neg isn't used
static int LMASK=0;struct Bits{std::vector<bool> b;void put(uint64_t v,int n){for(int i=0;i<n;i++)b.push_back(v>>i&1);}void app(const Bits&o){b.insert(b.end(),o.b.begin(),o.b.end());}};
static int width(long v){int w=1;while(v>=(1L<<(w-1))||v<-(1L<<(w-1)))w++;return w;}
static bool fits(const Cert&C){for(auto&r:C.c)for(long v:r)if(width(v)>16)return false;for(long v:C.v)if(width(v)>16)return false;return C.l8<65536&&C.l9<65536;}
static void emit(const Cert&C,Bits&o){o.put(C.mul?6:5,3);
 if(C.mul){int w=1;for(long v:C.v)w=std::max(w,width(v));for(long v:{C.l8,C.l9})while(v>=(1L<<w))w++;o.put(w-1,4);for(long v:C.v)o.put(v+(1L<<(w-1)),w);if(LMASK&1)o.put(C.l8,w);if(LMASK&2)o.put(C.l9,w);o.put(C.ia,4);}
 {int w=1,m=0;for(int s=0;s<7;s++)if(s!=C.l)for(int i=0;i<3;i++)if(C.c[s][i]){m|=1<<s;w=std::max(w,width(C.c[s][i]));}o.put(m,7);o.put(C.l,3);o.put(w-1,4);for(int s=0;s<7;s++)if(m>>s&1)for(int i=0;i<3;i++)o.put(C.c[s][i]+(1L<<(w-1)),w);}}
}
