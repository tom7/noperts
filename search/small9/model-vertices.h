#ifndef MV_H
#define MV_H
#include "bignum/big.h"
#include "bignum/big-vec.h"
inline constexpr int NUM_VERTICES_MODEL=9;
inline constexpr bool MODEL_EXACT=true;
inline constexpr double VERTICES_MODEL[9][3]={
{-0.47,0.26,0.61},
{-0.07,0.22,-0.93},
{-0.58,0.21,-0.78},
{0.34,-0.82,0.19},
{0.31,0.73,-0.14},
{0.71,-0.33,0.03},
{0.07,0.76,0.6},
{0.74,0.25,-0.04},
{-0.51,-0.3,0.13}};
inline BigVecQ3 VertexQModel(size_t i){static const char*v[9][6]={
{"-47","100","26","100","61","100"},
{"-7","100","22","100","-93","100"},
{"-58","100","21","100","-78","100"},
{"34","100","-82","100","19","100"},
{"31","100","73","100","-14","100"},
{"71","100","-33","100","3","100"},
{"7","100","76","100","60","100"},
{"74","100","25","100","-4","100"},
{"-51","100","-30","100","13","100"}};
auto f=[&](int k){return BigRat(BigInt(v[i][2*k]),BigInt(v[i][2*k+1]));};return BigVecQ3(f(0),f(1),f(2));}
#endif
