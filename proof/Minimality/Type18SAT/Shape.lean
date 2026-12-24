-- Generated; do not edit by hand.
module
public import Minimality.SignSAT.Rows
/-!
# Type 18: the data for the shared sign-matrix SAT bridge (`Minimality.SignSAT`)

`shape`: facets A = 014, B = 015, C = 034, D = 0356, E = 1245, F = 246, G = 256, H = 346,
line views, orientations, quadrilaterals and the two route tables; then the four checks of the data, each by the kernel.

`shape` is a local instance here; the other files of this type switch it on with
`attribute [local instance] shape`.
-/

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false
namespace Minimality.H18.SAT
open Minimality.H29.SAT Minimality.SATTree Minimality.SignSAT

/-- Routes for the determinants of three differences. -/
def tri : KT Rt :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf 25 (Rt.fac 1 0 4 1 1) .leaf) 29 (Rt.fac 0 0 8
  1 1) .leaf) 30 (Rt.fac 1 0 9 1 1) (.node .leaf 33 (Rt.b4 0 0 1 4 2 1) .leaf)) 34 (Rt.b4 1 0 1 5 2 1) (.node (.node
  (.node .leaf 35 (Rt.at (V.br 0 1 2 6) (-1)) .leaf) 45 (Rt.fac 0 0 3 2 1) .leaf) 46 (Rt.fac 1 0 4 2 1) (.node .leaf
  47 (Rt.fac 3 2 5 0 0) .leaf))) 49 Rt.zc (.node (.node (.node (.node .leaf 50 (Rt.fac 0 0 8 2 1) .leaf) 51 (Rt.fac
  1 0 9 2 1) .leaf) 52 (Rt.b4 3 0 3 6 1 (-1)) (.node .leaf 57 (Rt.fac 2 2 15 0 0) .leaf)) 58 (Rt.fac 3 2 16 0 0)
  (.node (.node (.node .leaf 59 (Rt.fac 3 2 17 0 0) .leaf) 62 (Rt.fac 3 2 20 0 0) .leaf) 67 (Rt.fac 0 0 3 4 2)
  (.node .leaf 69 (Rt.fac 0 0 3 6 2) .leaf)))) 70 (Rt.fac 0 0 3 7 2) (.node (.node (.node (.node (.node .leaf 78
  (Rt.fac 0 0 3 15 2) .leaf) 89 (Rt.fac 1 0 4 5 2) .leaf) 90 (Rt.fac 1 0 4 6 2) (.node .leaf 92 (Rt.fac 0 0 8 4 1)
  .leaf)) 93 Rt.zc (.node (.node (.node .leaf 96 (Rt.fac 1 0 4 12 2) .leaf) 97 (Rt.fac 1 0 4 13 2) .leaf) 98 (Rt.fac
  1 0 4 14 2) (.node .leaf 99 (Rt.fac 1 0 4 15 2) .leaf))) 100 (Rt.fac 1 0 4 16 2) (.node (.node (.node (.node .leaf
  101 (Rt.fac 1 0 4 17 2) .leaf) 103 (Rt.fac 1 0 4 19 2) .leaf) 104 (Rt.fac 1 0 4 20 2) (.node .leaf 121 (Rt.fac 3 5
  16 0 0) .leaf)) 122 (Rt.fac 3 5 17 0 0) (.node (.node .leaf 125 (Rt.fac 3 5 20 0 0) .leaf) 134 (Rt.fac 0 0 8 6 1)
  (.node .leaf 135 (Rt.fac 1 0 9 6 1) .leaf))))) 138 (Rt.fac 4 6 12 0 0) (.node (.node (.node (.node (.node (.node
  .leaf 139 (Rt.fac 4 6 13 0 0) .leaf) 144 (Rt.fac 4 6 18 0 0) .leaf) 177 (Rt.fac 0 0 8 9 2) (.node .leaf 180
  (Rt.fac 0 0 8 12 2) .leaf)) 181 (Rt.fac 0 0 8 13 2) (.node (.node (.node .leaf 182 (Rt.fac 0 0 8 14 2) .leaf) 183
  (Rt.fac 0 0 8 15 2) .leaf) 186 (Rt.fac 0 0 8 18 2) (.node .leaf 201 (Rt.fac 1 0 9 12 2) .leaf))) 202 (Rt.fac 1 0 9
  13 2) (.node (.node (.node (.node .leaf 207 (Rt.fac 1 0 9 18 2) .leaf) 208 (Rt.fac 1 0 9 19 2) .leaf) 209 (Rt.fac
  1 0 9 20 2) (.node .leaf 224 (Rt.at (V.br 0 1 2 6) (-1)) .leaf)) 227 (Rt.b4 3 0 3 6 1 (-1)) (.node (.node .leaf
  229 (Rt.b4 0 0 1 4 6 (-1)) .leaf) 265 (Rt.fac 4 12 13 0 0) (.node .leaf 266 (Rt.fac 5 12 14 0 0) .leaf)))) 269
  (Rt.at (V.mv 0 12 17) 1) (.node (.node (.node (.node (.node .leaf 270 (Rt.fac 4 12 18 0 0) .leaf) 271 (Rt.fac 5 12
  19 0 0) .leaf) 287 (Rt.fac 6 13 14 0 0) (.node .leaf 291 (Rt.fac 4 13 18 0 0) .leaf)) 313 (Rt.fac 5 14 19 0 0)
  (.node (.node (.node .leaf 353 (Rt.fac 3 16 17 0 0) .leaf) 356 (Rt.fac 3 16 20 0 0) .leaf) 377 (Rt.fac 3 17 20 0
  0) (.node .leaf 486 (Rt.fac 2 2 3 1 0) .leaf))) 487 (Rt.fac 3 2 4 1 0) (.node (.node (.node (.node .leaf 495
  (Rt.b4 2 0 3 4 2 (-1)) .leaf) 496 (Rt.b4 3 0 3 5 2 (-1)) .leaf) 497 (Rt.b4 3 0 3 6 2 (-1)) (.node .leaf 499
  (Rt.fac 3 2 16 1 0) .leaf)) 500 (Rt.fac 3 2 17 1 0) (.node (.node .leaf 508 (Rt.b4 4 2 4 5 0 1) .leaf) 510 (Rt.b4
  0 0 1 4 2 (-1)) (.node .leaf 512 (Rt.fac 0 3 8 1 0) .leaf)))))) 517 (Rt.b4 4 2 4 5 0 1) (.node (.node (.node
  (.node (.node (.node (.node .leaf 531 (Rt.b4 1 0 1 5 2 (-1)) .leaf) 534 (Rt.fac 1 4 9 1 0) .leaf) 537 (Rt.b4 4 2 4
  5 0 (-1)) (.node .leaf 538 Rt.zc .leaf)) 539 (Rt.b4 3 0 5 6 2 (-1)) (.node (.node (.node .leaf 542 (Rt.fac 3 4 17
  1 0) .leaf) 545 (Rt.fac 3 4 20 1 0) .leaf) 575 (Rt.fac 4 6 8 1 0) (.node .leaf 580 (Rt.fac 4 6 13 1 0) .leaf)))
  618 (Rt.fac 4 8 9 1 0) (.node (.node (.node (.node .leaf 621 (Rt.fac 4 8 12 1 0) .leaf) 622 (Rt.fac 4 8 13 1 0)
  .leaf) 642 (Rt.fac 4 9 12 1 0) (.node .leaf 643 (Rt.fac 4 9 13 1 0) .leaf)) 644 (Rt.at (V.lv 0 2 6 1 5) (-1))
  (.node (.node (.node .leaf 688 (Rt.b4 3 0 3 5 2 (-1)) .leaf) 689 (Rt.b4 3 0 3 6 2 (-1)) .leaf) 706 (Rt.fac 4 12 13
  1 0) (.node .leaf 707 (Rt.fac 5 12 14 1 0) .leaf)))) 728 (Rt.fac 6 13 14 1 0) (.node (.node (.node (.node (.node
  .leaf 730 (Rt.b4 3 0 3 5 2 (-1)) .leaf) 731 (Rt.at (V.lv 0 2 5 3 6) 1) .leaf) 752 (Rt.b4 3 0 3 6 2 (-1)) (.node
  .leaf 794 (Rt.fac 3 16 17 1 0) .leaf)) 818 (Rt.fac 3 17 20 1 0) (.node (.node (.node .leaf 949 (Rt.fac 2 2 3 4 2)
  .leaf) 952 (Rt.fac 2 2 3 7 2) .leaf) 953 (Rt.fac 0 3 8 2 0) (.node .leaf 954 (Rt.fac 2 2 3 9 2) .leaf))) 957
  (Rt.fac 2 2 3 12 2) (.node (.node (.node (.node .leaf 960 Rt.zc .leaf) 961 (Rt.fac 2 2 3 16 2) .leaf) 962 (Rt.fac
  2 2 3 17 2) (.node .leaf 964 (Rt.fac 2 2 3 19 2) .leaf)) 965 (Rt.fac 2 2 3 20 2) (.node (.node .leaf 971 (Rt.zq 3)
  .leaf) 974 (Rt.fac 3 2 4 8 2) (.node .leaf 975 (Rt.fac 1 4 9 2 0) .leaf))))) 981 (Rt.fac 2 2 15 4 1) (.node (.node
  (.node (.node (.node (.node .leaf 982 Rt.zc .leaf) 983 (Rt.zq 3) .leaf) 986 (Rt.zq 3) (.node .leaf 1007 (Rt.zq 3)
  .leaf)) 1016 (Rt.fac 4 6 8 2 0) (.node (.node (.node .leaf 1017 (Rt.fac 4 6 9 2 0) .leaf) 1037 (Rt.b4 0 0 1 4 3 1)
  .leaf) 1044 (Rt.fac 2 2 15 7 1) (.node .leaf 1045 (Rt.fac 3 2 16 7 1) .leaf))) 1046 (Rt.fac 3 2 17 7 1) (.node
  (.node (.node (.node .leaf 1049 (Rt.fac 3 2 20 7 1) .leaf) 1059 (Rt.fac 4 8 9 2 0) .leaf) 1065 (Rt.fac 2 2 15 8 1)
  (.node .leaf 1066 (Rt.fac 3 2 16 8 1) .leaf)) 1070 (Rt.fac 3 2 20 8 1) (.node (.node .leaf 1091 (Rt.fac 3 2 20 9
  1) .leaf) 1109 (Rt.fac 3 2 17 10 1) (.node .leaf 1127 (Rt.b4 3 0 3 6 2 (-1)) .leaf)))) 1129 (Rt.fac 3 2 16 11 1)
  (.node (.node (.node (.node (.node .leaf 1147 (Rt.fac 4 12 13 2 0) .leaf) 1151 (Rt.fac 3 2 17 12 1) .leaf) 1153
  (Rt.fac 5 12 19 2 0) (.node .leaf 1171 (Rt.fac 3 2 16 13 1) .leaf)) 1192 (Rt.fac 3 2 16 14 1) (.node (.node (.node
  .leaf 1193 (Rt.fac 3 2 17 14 1) .leaf) 1213 (Rt.fac 2 2 15 16 2) .leaf) 1214 (Rt.fac 2 2 15 17 2) (.node .leaf
  1235 (Rt.zq 3) .leaf))) 1238 (Rt.zq 3) (.node (.node (.node (.node .leaf 1259 (Rt.zq 3) .leaf) 1413 (Rt.at (V.lv 0
  4 5 1 2) 1) .leaf) 1415 (Rt.fac 0 3 8 4 1) (.node .leaf 1416 (Rt.fac 1 4 9 3 0) .leaf)) 1419 (Rt.b4 4 2 4 5 0
  (-1)) (.node (.node .leaf 1420 (Rt.b4 4 2 4 5 0 (-1)) .leaf) 1424 (Rt.fac 3 4 17 3 0) (.node .leaf 1425 Rt.zc
  .leaf))))))) 1427 (Rt.fac 3 4 20 3 0) (.node (.node (.node (.node (.node (.node (.node (.node .leaf 1440 (Rt.b4 5
  2 4 6 0 (-1)) .leaf) 1443 (Rt.fac 2 3 15 5 1) .leaf) 1448 (Rt.fac 3 5 20 3 0) (.node .leaf 1504 (Rt.fac 0 3 8 13
  2) .leaf)) 1505 (Rt.fac 0 3 8 14 2) (.node (.node (.node .leaf 1506 (Rt.fac 0 3 8 15 2) .leaf) 1509 (Rt.fac 0 3 8
  18 2) .leaf) 1510 (Rt.fac 0 3 8 19 2) (.node .leaf 1511 (Rt.fac 0 3 8 20 2) .leaf))) 1588 (Rt.fac 4 12 13 3 0)
  (.node (.node (.node (.node .leaf 1590 (Rt.fac 2 3 15 12 1) .leaf) 1594 (Rt.fac 5 12 19 3 0) .leaf) 1595 (Rt.at
  (V.lv 0 2 4 5 6) 1) (.node .leaf 1635 (Rt.at (V.lv 0 4 5 2 6) (-1)) .leaf)) 1636 (Rt.fac 5 14 19 3 0) (.node
  (.node (.node .leaf 1637 (Rt.fac 6 14 20 3 0) .leaf) 1657 (Rt.fac 2 3 15 19 2) .leaf) 1658 (Rt.fac 2 3 15 20 2)
  (.node .leaf 1679 (Rt.fac 3 16 20 3 0) .leaf)))) 1698 (Rt.at (V.lv 0 4 5 3 6) (-1)) (.node (.node (.node (.node
  (.node .leaf 1700 (Rt.fac 3 17 20 3 0) .leaf) 1720 (Rt.b4 3 0 5 6 4 (-1)) .leaf) 1721 (Rt.b4 3 0 5 6 4 (-1))
  (.node .leaf 1742 (Rt.b4 3 0 5 6 4 (-1)) .leaf)) 1886 (Rt.zq 3) (.node (.node (.node .leaf 1945 (Rt.fac 4 8 13 4
  0) .leaf) 1948 (Rt.fac 3 4 16 8 1) .leaf) 1964 (Rt.fac 1 4 9 11 2) (.node .leaf 1965 (Rt.fac 1 4 9 12 2) .leaf)))
  1966 (Rt.fac 1 4 9 13 2) (.node (.node (.node (.node .leaf 1967 (Rt.fac 1 4 9 14 2) .leaf) 1972 (Rt.fac 1 4 9 19
  2) .leaf) 1973 (Rt.fac 1 4 9 20 2) (.node .leaf 2008 (Rt.b4 3 0 3 5 2 (-1)) .leaf)) 2029 (Rt.fac 4 12 13 4 0)
  (.node (.node .leaf 2030 (Rt.fac 5 12 14 4 0) .leaf) 2032 (Rt.fac 3 4 16 12 1) (.node .leaf 2033 (Rt.fac 3 4 17 12
  1) .leaf))))) 2035 (Rt.fac 5 12 19 4 0) (.node (.node (.node (.node (.node (.node .leaf 2036 (Rt.fac 3 4 20 12 1)
  .leaf) 2051 (Rt.fac 6 13 14 4 0) .leaf) 2053 (Rt.fac 3 4 16 13 1) (.node .leaf 2054 (Rt.fac 3 4 17 13 1) .leaf))
  2074 (Rt.fac 3 4 16 14 1) (.node (.node (.node .leaf 2076 (Rt.at (V.lv 0 4 5 2 6) (-1)) .leaf) 2077 (Rt.fac 5 14
  19 4 0) .leaf) 2078 (Rt.fac 3 4 20 14 1) (.node .leaf 2097 (Rt.b4 2 0 3 4 5 (-1)) .leaf))) 2098 (Rt.fac 7 15 19 4
  0) (.node (.node (.node (.node .leaf 2099 (Rt.fac 3 4 20 15 1) .leaf) 2118 (Rt.fac 3 4 16 18 2) .leaf) 2120 (Rt.zq
  3) (.node .leaf 2139 (Rt.fac 3 4 17 18 2) .leaf)) 2141 (Rt.zq 3) (.node (.node .leaf 2161 (Rt.b4 3 0 5 6 4 (-1))
  .leaf) 2162 (Rt.fac 3 4 20 18 1) (.node .leaf 2183 (Rt.fac 3 4 20 19 1) .leaf)))) 2477 (Rt.fac 3 5 20 12 1) (.node
  (.node (.node (.node (.node .leaf 2540 (Rt.fac 3 5 20 15 1) .leaf) 2558 (Rt.zq 3) .leaf) 2582 (Rt.zq 3) (.node
  .leaf 2823 (Rt.zq 4) .leaf)) 2827 (Rt.zq 4) (.node (.node (.node .leaf 2832 (Rt.zq 4) .leaf) 2847 (Rt.zq 4) .leaf)
  2852 (Rt.fac 4 6 9 17 2) (.node .leaf 2911 (Rt.zq 4) .leaf))) 2915 (Rt.fac 4 6 12 17 2) (.node (.node (.node
  (.node .leaf 2916 (Rt.zq 4) .leaf) 3275 (Rt.at (V.lv 1 3 4 5 6) 1) .leaf) 3418 (Rt.b4 4 1 4 5 3 (-1)) (.node .leaf
  3419 (Rt.fac 7 15 17 7 0) .leaf)) 3729 (Rt.zq 4) (.node (.node .leaf 3730 (Rt.zq 4) .leaf) 3793 (Rt.zq 4) (.node
  .leaf 3794 (Rt.fac 4 8 12 14 2) .leaf)))))) 3795 (Rt.fac 4 8 12 15 2) (.node (.node (.node (.node (.node (.node
  (.node .leaf 3796 (Rt.fac 4 8 12 16 2) .leaf) 3798 (Rt.zq 4) .leaf) 3799 (Rt.fac 4 8 12 19 2) (.node .leaf 3817
  (Rt.fac 4 8 13 16 2) .leaf)) 3819 (Rt.zq 4) (.node (.node (.node .leaf 3841 (Rt.fac 5 14 19 8 0) .leaf) 3859
  (Rt.b4 4 1 4 5 3 (-1)) .leaf) 3860 (Rt.fac 7 15 17 8 0) (.node .leaf 3862 (Rt.fac 7 15 19 8 0) .leaf))) 3863
  (Rt.at (V.lv 1 3 4 5 6) 1) (.node (.node (.node (.node .leaf 3905 (Rt.fac 3 17 20 8 0) .leaf) 3925 (Rt.fac 4 8 18
  19 2) .leaf) 4213 (Rt.fac 4 9 13 11 1) (.node .leaf 4234 (Rt.zq 4) .leaf)) 4238 (Rt.fac 4 9 12 17 2) (.node (.node
  .leaf 4240 (Rt.fac 4 9 12 19 2) .leaf) 4256 (Rt.fac 4 9 13 14 2) (.node .leaf 4260 (Rt.zq 4) .leaf)))) 4283
  (Rt.fac 6 14 20 9 0) (.node (.node (.node (.node (.node .leaf 4345 (Rt.fac 7 17 19 9 0) .leaf) 4346 (Rt.fac 3 17
  20 9 0) .leaf) 4388 (Rt.b4 4 1 4 5 6 (-1)) (.node .leaf 4723 (Rt.fac 5 14 19 10 0) .leaf)) 5161 (Rt.b4 3 3 5 6 2
  (-1)) (.node (.node (.node .leaf 5164 (Rt.fac 5 14 19 11 0) .leaf) 5165 (Rt.fac 6 14 20 11 0) .leaf) 5182 (Rt.b4 4
  2 4 5 3 (-1)) (.node .leaf 5183 (Rt.fac 7 15 17 11 0) .leaf))) 5204 (Rt.fac 3 16 17 11 0) (.node (.node (.node
  (.node .leaf 5206 (Rt.at (V.lv 2 3 5 4 6) 1) .leaf) 5227 (Rt.fac 7 17 19 11 0) .leaf) 5228 (Rt.fac 3 17 20 11 0)
  (.node .leaf 5270 (Rt.at (V.lv 4 5 6 2 3) 1) .leaf)) 5579 (Rt.fac 4 12 13 14 2) (.node (.node .leaf 5580 (Rt.fac 4
  12 13 15 2) .leaf) 5581 (Rt.fac 4 12 13 16 2) (.node .leaf 5582 (Rt.fac 4 12 13 17 2) .leaf))))) 5603 (Rt.fac 5 12
  14 17 2) (.node (.node (.node (.node (.node (.node .leaf 5606 (Rt.fac 5 12 14 20 2) .leaf) 5623 (Rt.b4 4 2 4 5 3
  (-1)) .leaf) 5624 (Rt.fac 7 15 17 12 0) (.node .leaf 5625 (Rt.fac 4 12 18 15 1) .leaf)) 5626 (Rt.fac 5 12 19 15 1)
  (.node (.node (.node .leaf 5627 (Rt.at (V.lv 2 3 4 5 6) 1) .leaf) 5648 (Rt.fac 3 16 20 12 0) .leaf) 5668 (Rt.fac 5
  12 19 17 1) (.node .leaf 5669 (Rt.fac 3 17 20 12 0) .leaf))) 5689 (Rt.fac 4 12 18 19 2) (.node (.node (.node
  (.node .leaf 5711 (Rt.fac 5 12 19 20 2) .leaf) 6064 (Rt.b4 4 2 4 5 3 (-1)) .leaf) 6086 (Rt.fac 3 16 17 13 0)
  (.node .leaf 6088 (Rt.at (V.lv 2 3 5 4 6) 1) .leaf)) 6089 (Rt.fac 3 16 20 13 0) (.node (.node .leaf 6109 (Rt.fac 7
  17 19 13 0) .leaf) 6110 (Rt.fac 3 17 20 13 0) (.node .leaf 6152 (Rt.fac 6 13 20 19 1) .leaf)))) 6506 (Rt.fac 7 15
  17 14 0) (.node (.node (.node (.node (.node .leaf 6508 (Rt.fac 5 14 19 15 1) .leaf) 6509 (Rt.fac 6 14 20 15 1)
  .leaf) 6528 (Rt.at (V.lv 3 4 5 2 6) 1) (.node .leaf 6550 (Rt.fac 5 14 19 17 1) .leaf)) 6551 (Rt.fac 3 17 20 14 0)
  (.node (.node (.node .leaf 6572 (Rt.fac 6 14 20 18 1) .leaf) 6593 (Rt.fac 5 14 19 20 2) .leaf) 6968 (Rt.fac 3 16
  17 15 0) (.node .leaf 6990 (Rt.fac 7 15 17 18 2) .leaf))) 6992 (Rt.fac 3 17 20 15 0) (.node (.node (.node (.node
  .leaf 7012 (Rt.fac 7 15 19 18 1) .leaf) 7013 (Rt.b4 3 3 5 6 4 (-1)) .leaf) 7034 (Rt.fac 7 15 19 20 2) (.node .leaf
  7432 (Rt.fac 3 16 17 19 2) .leaf)) 7475 (Rt.fac 3 16 20 19 1) (.node (.node .leaf 7895 (Rt.fac 3 17 20 18 1)
  .leaf) 7916 (Rt.fac 3 17 20 19 1) (.node .leaf 8357 Rt.zc .leaf))))))))

/-- Routes for the determinants of three facet normals. -/
def nl : KT Nr :=
  (.node (.node (.node (.node (.node (.node .leaf 23 (Nr.rot 1 0 4 1 3) .leaf) 24 (Nr.rot 0 0 5 3 1) (.node .leaf 25
  (Nr.rot 0 1 5 2 0) .leaf)) 26 (Nr.rot 2 0 1 5 4) (.node (.node .leaf 27 (Nr.rot 2 0 1 5 4) .leaf) 28 (Nr.rot 2 0 1
  5 4) (.node .leaf 45 (Nr.rot 0 0 3 5 4) .leaf))) 46 (Nr.rot 1 1 4 0 2) (.node (.node (.node .leaf 47 (Nr.rot 2 0 4
  3 1) .leaf) 48 (Nr.rot 2 0 4 3 1) (.node .leaf 49 (Nr.rot 0 3 4 6 0) .leaf)) 67 (Nr.rot 1 1 4 0 2) (.node (.node
  .leaf 68 Nr.atom .leaf) 69 (Nr.rot 0 5 6 2 0) .leaf))) 70 (Nr.rot 0 3 6 4 0) (.node (.node (.node (.node .leaf 89
  (Nr.rot 0 2 4 6 1) .leaf) 90 (Nr.rot 0 2 5 6 1) (.node .leaf 91 (Nr.rot 2 1 4 2 0) .leaf)) 111 (Nr.rot 0 2 6 5 4)
  (.node (.node .leaf 112 (Nr.rot 0 4 6 3 2) .leaf) 133 Nr.atom .leaf)) 486 (Nr.rot 0 0 3 5 4) (.node (.node (.node
  .leaf 487 (Nr.rot 1 1 5 0 2) .leaf) 488 Nr.atom (.node .leaf 489 Nr.atom .leaf)) 490 (Nr.rot 0 3 4 6 0) (.node
  (.node .leaf 508 (Nr.rot 1 1 5 0 2) .leaf) 509 (Nr.rot 2 0 5 3 1) .leaf)))) 510 (Nr.rot 0 5 6 2 0) (.node (.node
  (.node (.node (.node .leaf 511 (Nr.rot 0 3 6 4 0) .leaf) 530 (Nr.rot 0 2 4 6 1) (.node .leaf 531 (Nr.rot 0 2 5 6
  1) .leaf)) 532 (Nr.rot 2 1 5 2 0) (.node (.node .leaf 552 (Nr.rot 0 2 6 5 4) .leaf) 553 (Nr.rot 0 4 6 3 2) .leaf))
  574 Nr.atom (.node (.node (.node .leaf 949 (Nr.rot 2 0 3 5 4) .leaf) 950 (Nr.rot 2 0 3 5 4) (.node .leaf 951
  (Nr.rot 0 5 6 2 0) .leaf)) 952 (Nr.rot 0 3 6 4 0) (.node (.node .leaf 971 (Nr.rot 0 2 4 6 1) .leaf) 972 (Nr.rot 0
  2 5 6 1) .leaf))) 973 (Nr.rot 1 3 4 0 6) (.node (.node (.node (.node .leaf 993 (Nr.rot 0 2 6 5 4) .leaf) 994
  (Nr.rot 0 4 6 3 2) (.node .leaf 1015 (Nr.rot 1 3 4 0 6) .leaf)) 1412 (Nr.rot 0 2 4 6 1) (.node (.node .leaf 1413
  (Nr.rot 0 2 5 6 1) .leaf) 1414 (Nr.rot 1 3 6 0 4) .leaf)) 1434 (Nr.rot 0 2 6 5 4) (.node (.node (.node .leaf 1435
  (Nr.rot 0 4 6 3 2) .leaf) 1456 (Nr.rot 1 3 6 0 4) (.node .leaf 1875 (Nr.rot 0 2 6 5 4) .leaf)) 1876 (Nr.rot 0 4 6
  3 2) (.node (.node .leaf 1897 (Nr.rot 2 2 5 6 1) .leaf) 2338 (Nr.rot 1 4 6 2 3) .leaf)))))

/-- The data of type 18. -/
local instance shape : Shape where
  nF := 8
  faces := [[0, 1, 4], [0, 1, 5], [0, 3, 4], [0, 3, 5, 6], [1, 2, 4, 5], [2, 4, 6], [2, 5, 6], [3, 4, 6]]
  lines := [(0, 3), (0, 5), (0, 6), (0, 7), (1, 2), (1, 5), (1, 6), (1, 7), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (4, 7), (6, 7)]
  oriTab :=
    [((0,0,1,4),1), ((1,0,1,5),-1), ((2,0,3,4),-1), ((3,0,3,5),1), ((3,0,3,6),1), ((3,0,5,6),-1), ((3,3,5,6),-1),
    ((4,1,2,4),1), ((4,1,2,5),-1), ((4,1,4,5),-1), ((4,2,4,5),1), ((5,2,4,6),-1), ((6,2,5,6),1), ((7,3,4,6),1)]
  oriPos := 0x100000000000000000004000000000000004000000000000000000000000000000000000000000000000000080000080000000000000000000000000000000000002000000000000000000000000000000000000000800000000000000000000000000800000000000000000800000000000000000000000000000000000000000000000000004009000000200000120000000000000000008800040000140000800000000000000000024000000040000020000120000000000000840800000000000000000000000000000000100001800000000000000000000000000000000000008000000000000000200000000000000000000000000000200000000000000000000000000000080000000000000000000000000000000000000000000000002000080000000000000000000000000000000000000000000020000000000000000000000000000020000000000000000800
  oriNeg := 0x4000000000000000000000000100000004000000000000000000000000000000000000000000000000002000000000000000080000000000000000000000000000080000000000000000000000000000000000000000000800000000000000000800000000000000000000000000800000000000000000000000000000000000000000000000008000140000100008800000000000000000240000020000004801000000000000000000000021000100900000800000000000000000020000000060000000000000000000000000044800000000000000000000000000000000000000000000200000200000000000000000000000000000000000008000000000000000000000000000002000000000000000000000000000000000000000080000000000000000080000000000000000000000000000000000000800000000000000000000000000000000000020000020000000
  quads := [(3, 0, 6, 3, 5), (4, 1, 2, 4, 5)]
  tri := tri
  nl := nl

instance : ShapeOK := ⟨by decide +kernel, by decide +kernel⟩
instance : OriTabOK := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
instance : TabOK := ⟨by decide +kernel, by decide +kernel⟩
instance : LinesOK := ⟨by decide +kernel⟩

end Minimality.H18.SAT
