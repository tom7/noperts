module
public import Minimality.SignSAT.Rows
/-!
# Type 21: the data for the shared sign-matrix SAT bridge (`Minimality.SignSAT`)

* `shape`: facets, line views, orientations, quadrilaterals and the two route tables;
* the four checks of the data, each by the kernel;
* `oriOK_of_chir`: one bracket with the right sign gives all orientations.  Each step goes from a
  bracket of four points to a facet triple (`brk_rev`) or back (`brk_fwd`).

`shape` is a local instance here; the other files of this type switch it on with
`attribute [local instance] shape`.
-/

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false
open scoped RealInnerProductSpace
open Classical
namespace Minimality.H21.SAT
open Minimality.H29.SAT Minimality.SATTree Minimality.SignSAT
/-- Routes for the determinants of three differences. -/
def tri : KT Rt :=
    (.node (.node (.node (.node (.node (.node (.node (.node .leaf 24 (Rt.fac 0 0 3 1 1) .leaf) 25 (Rt.fac 1 0 4 1 1)
   (.node .leaf 26 (Rt.fac 2 1 5 0 0) (.node .leaf 30 (Rt.fac 1 0 9 1 1) .leaf))) 34 (Rt.fac 2 1 13 0 0) (.node (.node
   .leaf 35 (Rt.fac 2 1 14 0 0) (.node .leaf 41 (Rt.fac 2 1 20 0 0) .leaf)) 45 (Rt.fac 0 0 3 2 1) (.node .leaf 46
   (Rt.fac 1 0 4 2 1) (.node .leaf 49 Rt.zc .leaf)))) 58 (Rt.b4 1 0 1 5 3 1) (.node (.node (.node .leaf 67 (Rt.fac 0 0
   3 4 2) .leaf) 68 (Rt.fac 0 0 3 5 2) (.node .leaf 70 (Rt.fac 0 0 3 7 2) (.node .leaf 72 (Rt.fac 0 0 3 9 2) .leaf)))
   74 (Rt.fac 0 0 3 11 2) (.node (.node .leaf 75 (Rt.fac 0 0 3 12 2) (.node .leaf 76 (Rt.fac 0 0 3 13 2) .leaf)) 77
   (Rt.fac 0 0 3 14 2) (.node .leaf 78 (Rt.fac 0 0 3 15 2) (.node .leaf 81 (Rt.fac 0 0 3 18 2) .leaf))))) 82 (Rt.fac 0
   0 3 19 2) (.node (.node (.node (.node .leaf 89 (Rt.fac 1 0 4 5 2) .leaf) 91 (Rt.fac 1 0 4 7 2) (.node .leaf 92
   (Rt.fac 0 0 8 4 1) (.node .leaf 93 Rt.zc .leaf))) 95 (Rt.fac 1 0 4 11 2) (.node (.node .leaf 97 (Rt.fac 1 0 4 13 2)
   (.node .leaf 98 (Rt.fac 1 0 4 14 2) .leaf)) 99 (Rt.fac 1 0 4 15 2) (.node .leaf 100 (Rt.fac 1 0 4 16 2) (.node
   .leaf 102 (Rt.fac 1 0 4 18 2) .leaf)))) 103 (Rt.fac 1 0 4 19 2) (.node (.node (.node .leaf 104 (Rt.fac 1 0 4 20 2)
   (.node .leaf 111 (Rt.b4 2 0 2 6 1 1) .leaf)) 113 (Rt.fac 0 0 8 5 1) (.node .leaf 114 (Rt.fac 1 0 9 5 1) (.node
   .leaf 118 (Rt.fac 2 5 13 0 0) .leaf))) 119 (Rt.fac 2 5 14 0 0) (.node (.node .leaf 124 (Rt.fac 3 5 19 0 0) (.node
   .leaf 125 (Rt.fac 2 5 20 0 0) .leaf)) 136 (Rt.b4 2 0 2 6 1 (-1)) (.node .leaf 140 (Rt.b4 2 0 2 6 1 (-1)) (.node
   .leaf 155 (Rt.fac 0 0 8 7 1) .leaf)))))) 156 (Rt.fac 1 0 9 7 1) (.node (.node (.node (.node (.node .leaf 162
   (Rt.fac 4 7 15 0 0) .leaf) 163 (Rt.fac 5 7 16 0 0) (.node .leaf 177 (Rt.fac 0 0 8 9 2) (.node .leaf 178 (Rt.fac 0 0
   8 10 2) .leaf))) 179 (Rt.fac 0 0 8 11 2) (.node (.node .leaf 182 (Rt.fac 0 0 8 14 2) (.node .leaf 183 (Rt.fac 0 0 8
   15 2) .leaf)) 186 (Rt.fac 0 0 8 18 2) (.node .leaf 187 (Rt.fac 0 0 8 19 2) (.node .leaf 204 (Rt.fac 1 0 9 15 2)
   .leaf)))) 205 (Rt.fac 1 0 9 16 2) (.node (.node (.node .leaf 207 (Rt.fac 1 0 9 18 2) .leaf) 208 (Rt.fac 1 0 9 19 2)
   (.node .leaf 209 (Rt.fac 1 0 9 20 2) (.node .leaf 224 (Rt.b4 2 0 2 6 1 (-1)) .leaf))) 229 (Rt.b4 0 0 1 4 6 (-1))
   (.node (.node .leaf 244 (Rt.fac 7 11 13 0 0) (.node .leaf 245 (Rt.fac 6 11 14 0 0) .leaf)) 246 (Rt.fac 6 11 15 0 0)
   (.node .leaf 267 (Rt.fac 6 12 15 0 0) (.node .leaf 287 (Rt.fac 2 13 14 0 0) .leaf))))) 289 (Rt.fac 7 13 16 0 0)
   (.node (.node (.node (.node .leaf 293 (Rt.fac 2 13 20 0 0) .leaf) 313 (Rt.fac 6 14 19 0 0) (.node .leaf 314 (Rt.fac
   2 14 20 0 0) (.node .leaf 334 (Rt.fac 6 15 19 0 0) .leaf))) 508 (Rt.fac 2 1 4 3 1) (.node (.node .leaf 509 (Rt.fac
   2 1 5 3 1) (.node .leaf 515 (Rt.b4 6 2 3 4 0 (-1)) .leaf)) 517 (Rt.fac 2 1 13 3 1) (.node .leaf 523 (Rt.fac 3 3 19
   1 0) (.node .leaf 524 (Rt.fac 2 1 20 3 1) .leaf)))) 530 (Rt.zq 2) (.node (.node (.node .leaf 534 (Rt.fac 1 4 9 1 0)
   (.node .leaf 539 (Rt.zq 2) .leaf)) 545 (Rt.zq 2) (.node .leaf 557 (Rt.fac 2 1 5 11 2) (.node .leaf 559 (Rt.zq 2)
   .leaf))) 560 Rt.zc (.node (.node .leaf 562 (Rt.fac 2 1 5 16 2) (.node .leaf 566 (Rt.zq 2) .leaf)) 597 (Rt.fac 5 7 9
   1 0) (.node .leaf 602 (Rt.fac 2 1 14 7 1) (.node .leaf 644 (Rt.fac 2 1 14 9 1) .leaf))))))) 646 (Rt.fac 5 9 16 1 0)
   (.node (.node (.node (.node (.node (.node .leaf 684 (Rt.fac 6 11 12 1 0) .leaf) 685 (Rt.fac 2 1 13 11 1) (.node
   .leaf 686 (Rt.fac 2 1 14 11 1) (.node .leaf 687 (Rt.fac 6 11 15 1 0) .leaf))) 688 (Rt.fac 7 11 16 1 0) (.node
   (.node .leaf 689 (Rt.fac 6 11 17 1 0) (.node .leaf 691 (Rt.fac 6 11 19 1 0) .leaf)) 707 (Rt.fac 2 1 14 12 1) (.node
   .leaf 708 (Rt.fac 6 12 15 1 0) (.node .leaf 712 (Rt.fac 6 12 19 1 0) .leaf)))) 728 (Rt.zq 2) (.node (.node (.node
   .leaf 733 (Rt.fac 2 1 13 19 2) .leaf) 750 (Rt.fac 2 1 14 15 2) (.node .leaf 751 (Rt.fac 2 1 14 16 2) (.node .leaf
   752 (Rt.fac 2 1 14 17 2) .leaf))) 754 (Rt.fac 2 1 14 19 2) (.node (.node .leaf 755 (Rt.zq 2) (.node .leaf 773
   (Rt.fac 6 15 17 1 0) .leaf)) 775 (Rt.fac 6 15 19 1 0) (.node .leaf 817 (Rt.fac 6 17 19 1 0) (.node .leaf 860
   (Rt.fac 2 1 20 19 1) .leaf))))) 952 (Rt.b4 0 0 1 4 3 (-1)) (.node (.node (.node (.node .leaf 971 (Rt.fac 2 4 5 2 0)
   .leaf) 977 (Rt.b4 2 0 2 5 3 (-1)) (.node .leaf 979 (Rt.fac 2 4 13 2 0) (.node .leaf 980 (Rt.fac 2 4 14 2 0)
   .leaf))) 982 Rt.zc (.node (.node .leaf 998 (Rt.b4 2 0 2 6 3 (-1)) (.node .leaf 1000 (Rt.fac 2 5 13 2 0) .leaf))
   1001 (Rt.fac 2 5 14 2 0) (.node .leaf 1003 (Rt.b4 2 0 5 6 3 1) (.node .leaf 1006 (Rt.fac 3 5 19 2 0) .leaf)))) 1044
   (Rt.fac 4 7 15 2 0) (.node (.node (.node .leaf 1045 (Rt.fac 5 7 16 2 0) (.node .leaf 1126 (Rt.fac 7 11 13 2 0)
   .leaf)) 1127 (Rt.fac 6 11 14 2 0) (.node .leaf 1129 (Rt.fac 7 11 16 2 0) (.node .leaf 1195 (Rt.fac 6 14 19 2 0)
   .leaf))) 1213 (Rt.at (V.br 0 3 4 5) (-1)) (.node (.node .leaf 1412 (Rt.fac 2 4 5 3 0) (.node .leaf 1415 (Rt.fac 0 3
   8 4 1) .leaf)) 1416 (Rt.fac 1 4 9 3 0) (.node .leaf 1420 (Rt.fac 2 4 13 3 0) (.node .leaf 1422 (Rt.at (V.br 0 3 4
   5) 1) .leaf)))))) 1423 (Rt.at (V.br 0 3 4 5) 1) (.node (.node (.node (.node (.node .leaf 1425 Rt.zc .leaf) 1426
   (Rt.fac 3 3 19 4 1) (.node .leaf 1435 (Rt.fac 3 3 5 7 2) (.node .leaf 1436 (Rt.fac 0 3 8 5 1) .leaf))) 1437 (Rt.fac
   3 3 5 9 2) (.node (.node .leaf 1439 (Rt.fac 3 3 5 11 2) (.node .leaf 1440 (Rt.fac 3 3 5 12 2) .leaf)) 1441 (Rt.fac
   2 5 13 3 0) (.node .leaf 1442 (Rt.fac 2 5 14 3 0) (.node .leaf 1443 (Rt.fac 3 3 5 15 2) .leaf)))) 1444 (Rt.fac 3 3
   5 16 2) (.node (.node (.node .leaf 1445 (Rt.fac 3 3 5 17 2) (.node .leaf 1447 Rt.zc .leaf)) 1448 (Rt.fac 2 5 20 3
   0) (.node .leaf 1478 (Rt.fac 0 3 8 7 1) (.node .leaf 1479 (Rt.fac 5 7 9 3 0) .leaf))) 1485 (Rt.fac 4 7 15 3 0)
   (.node (.node .leaf 1486 (Rt.fac 5 7 16 3 0) (.node .leaf 1489 (Rt.fac 3 3 19 7 1) .leaf)) 1502 (Rt.fac 0 3 8 11 2)
   (.node .leaf 1503 (Rt.fac 0 3 8 12 2) (.node .leaf 1505 (Rt.fac 0 3 8 14 2) .leaf))))) 1506 (Rt.fac 0 3 8 15 2)
   (.node (.node (.node (.node .leaf 1510 (Rt.fac 0 3 8 19 2) .leaf) 1531 (Rt.fac 3 3 19 9 1) (.node .leaf 1566
   (Rt.fac 6 11 12 3 0) (.node .leaf 1567 (Rt.fac 7 11 13 3 0) .leaf))) 1568 (Rt.fac 6 11 14 3 0) (.node (.node .leaf
   1569 (Rt.fac 6 11 15 3 0) (.node .leaf 1570 (Rt.fac 7 11 16 3 0) .leaf)) 1573 (Rt.fac 3 3 19 11 1) (.node .leaf
   1588 (Rt.b4 2 0 2 5 4 1) (.node .leaf 1590 (Rt.fac 6 12 15 3 0) .leaf)))) 1594 (Rt.fac 3 3 19 12 1) (.node (.node
   (.node .leaf 1610 (Rt.fac 2 13 14 3 0) (.node .leaf 1615 (Rt.fac 3 3 19 13 1) .leaf)) 1634 (Rt.fac 6 14 17 3 0)
   (.node .leaf 1636 (Rt.fac 3 3 19 14 1) (.node .leaf 1657 (Rt.fac 3 3 19 15 1) .leaf))) 1742 (Rt.fac 3 3 19 20 2)
   (.node (.node .leaf 1876 (Rt.fac 2 4 5 7 2) (.node .leaf 1877 (Rt.fac 2 4 5 8 2) .leaf)) 1878 (Rt.fac 1 4 9 5 1)
   (.node .leaf 1880 (Rt.fac 2 4 5 11 2) (.node .leaf 1882 (Rt.zq 2) .leaf)))))))) 1883 (Rt.zq 2) (.node (.node (.node
   (.node (.node (.node (.node .leaf 1884 (Rt.fac 2 4 5 15 2) .leaf) 1885 (Rt.fac 2 4 5 16 2) (.node .leaf 1888
   (Rt.fac 2 4 5 19 2) (.node .leaf 1919 (Rt.fac 4 7 8 4 0) .leaf))) 1920 (Rt.fac 1 4 9 7 1) (.node (.node .leaf 1924
   (Rt.fac 2 4 13 7 1) (.node .leaf 1926 (Rt.fac 4 7 15 4 0) .leaf)) 1941 (Rt.fac 1 4 9 8 1) (.node .leaf 1945 (Rt.fac
   2 4 13 8 1) (.node .leaf 1946 (Rt.fac 2 4 14 8 1) .leaf)))) 1947 (Rt.fac 4 8 15 4 0) (.node (.node (.node .leaf
   1964 (Rt.fac 1 4 9 11 2) .leaf) 1966 (Rt.fac 1 4 9 13 2) (.node .leaf 1967 (Rt.fac 1 4 9 14 2) (.node .leaf 1968
   (Rt.fac 1 4 9 15 2) .leaf))) 1969 (Rt.fac 1 4 9 16 2) (.node (.node .leaf 1972 (Rt.fac 1 4 9 19 2) (.node .leaf
   1973 (Rt.fac 1 4 9 20 2) .leaf)) 2008 (Rt.fac 2 4 13 11 1) (.node .leaf 2011 (Rt.fac 7 11 16 4 0) (.node .leaf 2051
   (Rt.zq 2) .leaf))))) 2052 (Rt.fac 2 4 13 15 2) (.node (.node (.node (.node .leaf 2053 (Rt.fac 2 4 13 16 2) .leaf)
   2055 (Rt.fac 2 4 13 18 2) (.node .leaf 2056 (Rt.fac 2 4 13 19 2) (.node .leaf 2057 (Rt.zq 2) .leaf))) 2078 (Rt.zq
   2) (.node (.node .leaf 2098 (Rt.fac 6 15 19 4 0) (.node .leaf 2161 (Rt.b4 2 0 5 6 4 (-1)) .leaf)) 2341 (Rt.b4 2 0 2
   6 1 (-1)) (.node .leaf 2342 (Rt.at (V.lv 1 2 3 0 6) 1) (.node .leaf 2344 (Rt.fac 2 5 13 6 1) .leaf)))) 2345 (Rt.fac
   2 5 14 6 1) (.node (.node (.node .leaf 2350 (Rt.fac 3 5 19 6 1) (.node .leaf 2360 (Rt.fac 4 7 8 5 0) .leaf)) 2361
   (Rt.fac 5 7 9 5 0) (.node .leaf 2363 (Rt.at (V.lv 1 2 3 0 6) 1) (.node .leaf 2366 (Rt.fac 2 5 14 7 1) .leaf))) 2367
   (Rt.fac 4 7 15 5 0) (.node (.node .leaf 2368 (Rt.fac 5 7 16 5 0) (.node .leaf 2371 (Rt.fac 3 5 19 7 1) .leaf)) 2383
   (Rt.b4 0 0 1 4 6 (-1)) (.node .leaf 2387 (Rt.fac 2 5 14 8 1) (.node .leaf 2388 (Rt.fac 4 8 15 5 0) .leaf)))))) 2392
   (Rt.fac 3 5 19 8 1) (.node (.node (.node (.node (.node .leaf 2408 (Rt.fac 2 5 14 9 1) .leaf) 2410 (Rt.fac 5 9 16 5
   0) (.node .leaf 2413 (Rt.fac 3 5 19 9 1) (.node .leaf 2428 (Rt.fac 2 5 13 10 1) .leaf))) 2429 (Rt.fac 2 5 14 10 1)
   (.node (.node .leaf 2434 (Rt.fac 3 5 19 10 1) (.node .leaf 2448 (Rt.fac 6 11 12 5 0) .leaf)) 2449 (Rt.fac 2 5 13 11
   1) (.node .leaf 2450 (Rt.fac 2 5 14 11 1) (.node .leaf 2451 (Rt.fac 6 11 15 5 0) .leaf)))) 2452 (Rt.fac 7 11 16 5
   0) (.node (.node (.node .leaf 2455 (Rt.fac 3 5 19 11 1) (.node .leaf 2472 (Rt.fac 6 12 15 5 0) .leaf)) 2492 (Rt.zq
   2) (.node .leaf 2493 (Rt.fac 2 5 13 15 2) (.node .leaf 2494 (Rt.fac 2 5 13 16 2) .leaf))) 2497 (Rt.fac 2 5 13 19 2)
   (.node (.node .leaf 2514 (Rt.fac 2 5 14 15 2) (.node .leaf 2515 (Rt.fac 2 5 14 16 2) .leaf)) 2516 (Rt.fac 2 5 14 17
   2) (.node .leaf 2518 (Rt.fac 2 5 14 19 2) (.node .leaf 2519 (Rt.zq 2) .leaf))))) 2539 (Rt.fac 3 5 19 15 1) (.node
   (.node (.node (.node .leaf 2560 (Rt.fac 3 5 19 16 1) .leaf) 2624 (Rt.fac 2 5 20 19 1) (.node .leaf 2801 (Rt.fac 4 7
   8 6 0) (.node .leaf 2804 Rt.zc .leaf))) 2805 (Rt.b4 4 1 3 4 2 (-1)) (.node (.node .leaf 2807 (Rt.b4 6 2 3 6 1 1)
   (.node .leaf 2825 (Rt.b4 4 1 3 4 2 1) .leaf)) 2869 (Rt.b4 2 2 5 6 1 (-1)) (.node .leaf 2870 Rt.zc (.node .leaf 2890
   (Rt.fac 7 11 13 6 0) .leaf)))) 2891 (Rt.fac 6 11 14 6 0) (.node (.node (.node .leaf 2896 (Rt.fac 6 11 19 6 0)
   (.node .leaf 2912 (Rt.fac 6 12 14 6 0) .leaf)) 2933 (Rt.fac 2 13 14 6 0) (.node .leaf 3264 (Rt.fac 4 7 8 9 2)
   (.node .leaf 3266 (Rt.fac 4 7 8 11 2) .leaf))) 3268 (Rt.fac 4 7 8 13 2) (.node (.node .leaf 3269 (Rt.fac 4 7 8 14
   2) (.node .leaf 3270 Rt.zc .leaf)) 3274 (Rt.fac 4 7 8 19 2) (.node .leaf 3287 (Rt.fac 5 7 9 11 2) (.node .leaf 3289
   (Rt.fac 5 7 9 13 2) .leaf))))))) 3290 (Rt.fac 5 7 9 14 2) (.node (.node (.node (.node (.node (.node .leaf 3291
   (Rt.fac 4 7 15 9 1) .leaf) 3292 Rt.zc (.node .leaf 3295 (Rt.fac 5 7 9 19 2) (.node .leaf 3308 (Rt.b4 6 2 3 6 1
   (-1)) .leaf))) 3311 (Rt.b4 6 2 3 6 1 (-1)) (.node (.node .leaf 3312 (Rt.fac 4 7 15 10 1) (.node .leaf 3331 (Rt.fac
   7 11 13 7 0) .leaf)) 3332 (Rt.fac 6 11 14 7 0) (.node .leaf 3333 (Rt.fac 4 7 15 11 1) (.node .leaf 3334 (Rt.fac 5 7
   16 11 1) .leaf)))) 3353 (Rt.fac 6 12 14 7 0) (.node (.node (.node .leaf 3354 (Rt.fac 4 7 15 12 1) .leaf) 3374
   (Rt.fac 2 13 14 7 0) (.node .leaf 3375 (Rt.fac 4 7 15 13 1) (.node .leaf 3376 (Rt.fac 5 7 16 13 1) .leaf))) 3396
   (Rt.fac 4 7 15 14 1) (.node (.node .leaf 3397 (Rt.fac 5 7 16 14 1) (.node .leaf 3400 (Rt.fac 6 14 19 7 0) .leaf))
   3418 (Rt.fac 4 7 15 16 2) (.node .leaf 3419 (Rt.fac 4 7 15 17 2) (.node .leaf 3421 (Rt.fac 4 7 15 19 2) .leaf)))))
   3440 (Rt.fac 5 7 16 17 2) (.node (.node (.node (.node .leaf 3732 (Rt.fac 4 8 15 9 1) .leaf) 3735 Rt.zc (.node .leaf
   3752 (Rt.b4 6 2 4 6 1 (-1)) (.node .leaf 3757 Rt.zc .leaf))) 3772 (Rt.fac 7 11 13 8 0) (.node (.node .leaf 3773
   (Rt.fac 6 11 14 8 0) (.node .leaf 3774 (Rt.fac 4 8 15 11 1) .leaf)) 3795 (Rt.fac 4 8 15 12 1) (.node .leaf 3815
   (Rt.fac 2 13 14 8 0) (.node .leaf 3816 (Rt.fac 4 8 15 13 1) .leaf)))) 3837 (Rt.fac 4 8 15 14 1) (.node (.node
   (.node .leaf 3841 (Rt.fac 6 14 19 8 0) (.node .leaf 3862 (Rt.fac 4 8 15 19 2) .leaf)) 4213 (Rt.fac 7 11 13 9 0)
   (.node .leaf 4214 (Rt.fac 6 11 14 9 0) (.node .leaf 4215 (Rt.fac 6 11 15 9 0) .leaf))) 4216 (Rt.fac 5 9 16 11 1)
   (.node (.node .leaf 4256 (Rt.fac 2 13 14 9 0) (.node .leaf 4258 (Rt.fac 5 9 16 13 1) .leaf)) 4262 (Rt.fac 2 13 20 9
   0) (.node .leaf 4279 (Rt.fac 5 9 16 14 1) (.node .leaf 4282 (Rt.fac 6 14 19 9 0) .leaf)))))) 4283 (Rt.fac 2 14 20 9
   0) (.node (.node (.node (.node (.node .leaf 4300 (Rt.fac 5 9 16 15 1) .leaf) 4325 (Rt.fac 5 9 16 20 2) (.node .leaf
   4655 (Rt.fac 6 11 14 10 0) (.node .leaf 4656 (Rt.fac 6 11 15 10 0) .leaf))) 4723 (Rt.fac 6 14 19 10 0) (.node
   (.node .leaf 5116 (Rt.fac 6 11 12 13 2) (.node .leaf 5117 (Rt.zq 6) .leaf)) 5118 Rt.zc (.node .leaf 5122 (Rt.zq 6)
   (.node .leaf 5123 (Rt.fac 6 11 12 20 2) .leaf)))) 5138 (Rt.fac 2 13 14 11 0) (.node (.node (.node .leaf 5139
   (Rt.fac 6 11 15 13 1) (.node .leaf 5140 Rt.zc .leaf)) 5142 (Rt.fac 7 11 13 18 2) (.node .leaf 5143 (Rt.fac 6 11 19
   13 1) (.node .leaf 5144 (Rt.fac 2 13 20 11 0) .leaf))) 5160 (Rt.zq 6) (.node (.node .leaf 5161 (Rt.fac 6 11 14 16
   2) (.node .leaf 5162 Rt.zc .leaf)) 5164 (Rt.zq 6) (.node .leaf 5165 (Rt.fac 2 14 20 11 0) (.node .leaf 5182 (Rt.fac
   6 11 15 16 2) .leaf))))) 5183 (Rt.zq 6) (.node (.node (.node (.node .leaf 5184 (Rt.fac 6 11 15 18 2) .leaf) 5185
   (Rt.zq 6) (.node .leaf 5206 (Rt.fac 6 11 19 16 1) (.node .leaf 5207 (Rt.fac 7 11 16 20 2) .leaf))) 5228 (Rt.fac 6
   11 17 20 2) (.node (.node .leaf 5601 (Rt.zq 6) (.node .leaf 5606 (Rt.fac 2 14 20 12 0) .leaf)) 5626 (Rt.zq 6)
   (.node .leaf 6043 (Rt.fac 2 13 14 16 2) (.node .leaf 6046 (Rt.fac 2 13 14 19 2) .leaf)))) 6064 (Rt.fac 7 13 16 15
   1) (.node (.node (.node .leaf 6066 (Rt.b4 6 2 3 4 5 (-1)) (.node .leaf 6067 (Rt.fac 6 15 19 13 0) .leaf)) 6089
   (Rt.fac 2 13 20 16 1) (.node .leaf 6130 (Rt.b4 2 2 5 6 4 (-1)) (.node .leaf 6506 (Rt.zq 6) .leaf))) 6508 (Rt.zq 6)
   (.node (.node .leaf 6529 (Rt.fac 6 14 19 16 1) (.node .leaf 6550 (Rt.zq 6) .leaf)) 6551 (Rt.fac 2 14 20 17 1)
   (.node .leaf 6968 (Rt.fac 6 15 17 16 1) (.node .leaf 7012 (Rt.fac 6 15 19 18 1) .leaf)))))))))
/-- Routes for the determinants of three facet normals. -/
def nl : KT Nr :=
    (.node (.node (.node (.node (.node .leaf 23 (Nr.rot 0 0 5 2 1) (.node .leaf 24 (Nr.rot 1 0 4 1 6) .leaf)) 25
   (Nr.rot 1 1 4 0 3) (.node (.node .leaf 26 (Nr.rot 0 1 5 3 0) .leaf) 27 (Nr.rot 2 0 1 5 4) (.node .leaf 28 (Nr.rot 2
   0 1 5 4) .leaf))) 45 (Nr.rot 0 0 6 4 2) (.node (.node .leaf 46 (Nr.rot 1 1 4 0 3) (.node .leaf 47 Nr.atom .leaf))
   48 (Nr.rot 0 2 6 3 0) (.node (.node .leaf 49 (Nr.rot 0 2 5 3 0) .leaf) 67 (Nr.rot 1 1 4 0 3) (.node .leaf 68
   (Nr.rot 2 0 4 6 1) .leaf)))) 69 (Nr.rot 0 4 6 2 0) (.node (.node (.node .leaf 70 (Nr.rot 2 0 4 6 1) (.node .leaf 89
   (Nr.rot 0 1 3 5 4) .leaf)) 90 (Nr.rot 0 3 4 2 1) (.node (.node .leaf 91 (Nr.rot 2 1 4 3 0) .leaf) 111 Nr.atom
   (.node .leaf 112 (Nr.rot 0 3 5 2 1) .leaf))) 133 (Nr.rot 0 2 3 5 4) (.node (.node .leaf 486 (Nr.rot 0 0 6 4 2)
   (.node .leaf 487 (Nr.rot 2 0 5 2 1) .leaf)) 488 (Nr.rot 1 1 5 0 3) (.node (.node .leaf 489 (Nr.rot 0 2 6 3 0)
   .leaf) 490 (Nr.rot 0 2 5 3 0) (.node .leaf 508 Nr.atom .leaf))))) 509 (Nr.rot 1 1 5 0 3) (.node (.node (.node
   (.node .leaf 510 (Nr.rot 0 4 6 2 0) (.node .leaf 511 Nr.atom .leaf)) 530 (Nr.rot 0 1 3 5 4) (.node (.node .leaf 531
   (Nr.rot 0 3 4 2 1) .leaf) 532 Nr.atom (.node .leaf 552 (Nr.rot 2 1 5 3 0) .leaf))) 553 (Nr.rot 0 3 5 2 1) (.node
   (.node .leaf 574 (Nr.rot 0 2 3 5 4) (.node .leaf 949 (Nr.rot 2 0 6 4 2) .leaf)) 950 (Nr.rot 2 0 6 4 2) (.node
   (.node .leaf 951 (Nr.rot 0 4 6 2 0) .leaf) 952 (Nr.rot 1 2 5 0 3) (.node .leaf 971 (Nr.rot 0 1 3 5 4) .leaf)))) 972
   (Nr.rot 0 3 4 2 1) (.node (.node (.node .leaf 973 (Nr.rot 1 2 5 0 3) (.node .leaf 993 (Nr.rot 1 2 6 0 3) .leaf))
   994 (Nr.rot 0 3 5 2 1) (.node (.node .leaf 1015 (Nr.rot 0 2 3 5 4) .leaf) 1412 (Nr.rot 0 1 3 5 4) (.node .leaf 1413
   (Nr.rot 0 3 4 2 1) .leaf))) 1414 Nr.atom (.node (.node (.node .leaf 1434 (Nr.rot 1 4 6 0 2) .leaf) 1435 (Nr.rot 0 3
   5 2 1) (.node .leaf 1456 (Nr.rot 0 2 3 5 4) .leaf)) 1875 (Nr.rot 1 3 4 1 2) (.node (.node .leaf 1876 (Nr.rot 0 3 5
   2 1) .leaf) 1897 (Nr.rot 0 2 3 5 4) (.node .leaf 2338 (Nr.rot 0 2 3 5 4) .leaf))))))
/-- The data of the type. -/
local instance shape : Shape where
  nF := 8
  faces := [[0,1,4],[0,1,5],[0,2,5,6],[0,4,6],[1,3,4],[1,3,5],[2,3,4,6],[2,3,5]]
  lines := [(0,2),(0,5),(0,6),(0,7),(1,3),(1,4),(1,6),(1,7),(2,4),(2,5),(3,4),(3,5),(3,7),(4,7),(5,6)]
  oriTab := [((2,0,2,6),-1), ((6,2,3,6),-1), ((6,2,3,4),-1), ((6,2,4,6),-1), ((6,3,4,6),-1), ((2,0,5,6),-1),
   ((2,2,5,6),1), ((2,0,2,5),1), ((3,0,4,6),1), ((7,2,3,5),1), ((4,1,3,4),1), ((0,0,1,4),1),
   ((5,1,3,5),-1), ((1,0,1,5),-1)]
  oriPos := 4394186173072231555173784399051578707152540034093083546685895603399954252924704014852637994148225109670427353379865916361161985754121708865628134340527029292273209189437837091036516016866943365502058334175449261497640345487376451282965683615525582800147942121216060120554612626464718978652827632941788317193852327949238728812689280417685314866531833712131898381521022644233111984962203366311073946954642849971433489623804583987999815409027345546030341003793617338233590446271534025936492138630922415583602035108447448148010452884227104724232761773235506584354954337619835088404234250428282637404643281379642156409083519119376184944970733743190973777537587713940776610451815304532543750213786022106865895719546400744457373427671424257894477512437843811453602758322581011512211691713310255874495414798336
  oriNeg := 281227915076622819531121271034240259317885652426820828461321816327457389609225994436037196953802672444003758658192209008495925623407786461626585825137581126633384049007325569171643794974878963170163380582968750509643253773235297905856412258602114851413326522384101066423077286571681247340156303273455890683386032102257523144832781591504453741393110226878580796744599378760592997135804438227385916173184863235771607566698977224162643598731765329961083279078002818759006092973319869559096308584951934006747022130397242655196610915165558163495422292400845439503813968261088250914963844423346549766855649360853681726378736984855306099551347783070806952261521574097697365480146287561523323946250485243276673130059527022783833068740480252479527891095661166852709170594437863444819077960916181204575519638552576
  quads := [(2,0,2,5,6),(6,2,4,3,6)]
  tri := tri
  nl := nl
instance : ShapeOK := ⟨by decide +kernel, by decide +kernel⟩
instance : OriTabOK := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
instance : TabOK := ⟨by decide +kernel, by decide +kernel⟩
instance : LinesOK := ⟨by decide +kernel⟩
private theorem ori_B_0_2_3_6 {g : Geo} (hchir : 0 < Bq g 2 0 3 6) :
    0 < (-1:ℝ) * Bq g 0 2 3 6 := by
    have e : Bq g 0 2 3 6 = - Bq g 2 0 3 6 := by bq_eq
    linarith [hchir, e]

private theorem ori_O_2_0_2_6 {g : Geo} (hF : FacOK g) (B_0_2_3_6 : 0 < (-1:ℝ) * Bq g 0 2 3 6) :
    0 < (-1:ℝ) * Ar g 2 0 2 6 := by
    have e : Bq g 0 2 6 3 = (-1:ℝ) * Bq g 0 2 3 6 := by bq_eq
    have := brk_rev hF 2 0 2 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_2_3_6])
    linarith

private theorem ori_O_6_2_3_6 {g : Geo} (hF : FacOK g) (B_0_2_3_6 : 0 < (-1:ℝ) * Bq g 0 2 3 6) :
    0 < (-1:ℝ) * Ar g 6 2 3 6 := by
    have e : Bq g 2 3 6 0 = (-1:ℝ) * Bq g 0 2 3 6 := by bq_eq
    have := brk_rev hF 6 2 3 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_2_3_6])
    linarith

private theorem ori_B_0_1_2_6 {g : Geo} (hF : FacOK g) (O_2_0_2_6 : 0 < (-1:ℝ) * Ar g 2 0 2 6) :
    0 < (1:ℝ) * Bq g 0 1 2 6 := by
    have e : Bq g 0 2 6 1 = (1:ℝ) * Bq g 0 1 2 6 := by bq_eq
    have := brk_fwd hF 2 0 2 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_2_0_2_6
    rw [e] at this
    linarith

private theorem ori_B_0_2_4_6 {g : Geo} (hF : FacOK g) (O_2_0_2_6 : 0 < (-1:ℝ) * Ar g 2 0 2 6) :
    0 < (-1:ℝ) * Bq g 0 2 4 6 := by
    have e : Bq g 0 2 6 4 = (-1:ℝ) * Bq g 0 2 4 6 := by bq_eq
    have := brk_fwd hF 2 0 2 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_2_0_2_6
    rw [e] at this
    linarith

private theorem ori_B_1_2_3_6 {g : Geo} (hF : FacOK g) (O_6_2_3_6 : 0 < (-1:ℝ) * Ar g 6 2 3 6) :
    0 < (-1:ℝ) * Bq g 1 2 3 6 := by
    have e : Bq g 2 3 6 1 = (-1:ℝ) * Bq g 1 2 3 6 := by bq_eq
    have := brk_fwd hF 6 2 3 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_6_2_3_6
    rw [e] at this
    linarith

private theorem ori_B_2_3_5_6 {g : Geo} (hF : FacOK g) (O_6_2_3_6 : 0 < (-1:ℝ) * Ar g 6 2 3 6) :
    0 < (-1:ℝ) * Bq g 2 3 5 6 := by
    have e : Bq g 2 3 6 5 = (-1:ℝ) * Bq g 2 3 5 6 := by bq_eq
    have := brk_fwd hF 6 2 3 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_6_2_3_6
    rw [e] at this
    linarith

private theorem ori_O_3_0_4_6 {g : Geo} (hF : FacOK g) (B_0_2_4_6 : 0 < (-1:ℝ) * Bq g 0 2 4 6) :
    0 < (1:ℝ) * Ar g 3 0 4 6 := by
    have e : Bq g 0 4 6 2 = (1:ℝ) * Bq g 0 2 4 6 := by bq_eq
    have := brk_rev hF 3 0 4 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_2_4_6])
    linarith

private theorem ori_O_6_2_4_6 {g : Geo} (hF : FacOK g) (B_0_2_4_6 : 0 < (-1:ℝ) * Bq g 0 2 4 6) :
    0 < (-1:ℝ) * Ar g 6 2 4 6 := by
    have e : Bq g 2 4 6 0 = (-1:ℝ) * Bq g 0 2 4 6 := by bq_eq
    have := brk_rev hF 6 2 4 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_2_4_6])
    linarith

private theorem ori_B_0_1_4_6 {g : Geo} (hF : FacOK g) (O_3_0_4_6 : 0 < (1:ℝ) * Ar g 3 0 4 6) :
    0 < (-1:ℝ) * Bq g 0 1 4 6 := by
    have e : Bq g 0 4 6 1 = (1:ℝ) * Bq g 0 1 4 6 := by bq_eq
    have := brk_fwd hF 3 0 4 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_3_0_4_6
    rw [e] at this
    linarith

private theorem ori_B_0_3_4_6 {g : Geo} (hF : FacOK g) (O_3_0_4_6 : 0 < (1:ℝ) * Ar g 3 0 4 6) :
    0 < (-1:ℝ) * Bq g 0 3 4 6 := by
    have e : Bq g 0 4 6 3 = (1:ℝ) * Bq g 0 3 4 6 := by bq_eq
    have := brk_fwd hF 3 0 4 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_3_0_4_6
    rw [e] at this
    linarith

private theorem ori_B_0_4_5_6 {g : Geo} (hF : FacOK g) (O_3_0_4_6 : 0 < (1:ℝ) * Ar g 3 0 4 6) :
    0 < (1:ℝ) * Bq g 0 4 5 6 := by
    have e : Bq g 0 4 6 5 = (-1:ℝ) * Bq g 0 4 5 6 := by bq_eq
    have := brk_fwd hF 3 0 4 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_3_0_4_6
    rw [e] at this
    linarith

private theorem ori_B_1_2_4_6 {g : Geo} (hF : FacOK g) (O_6_2_4_6 : 0 < (-1:ℝ) * Ar g 6 2 4 6) :
    0 < (-1:ℝ) * Bq g 1 2 4 6 := by
    have e : Bq g 2 4 6 1 = (-1:ℝ) * Bq g 1 2 4 6 := by bq_eq
    have := brk_fwd hF 6 2 4 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_6_2_4_6
    rw [e] at this
    linarith

private theorem ori_B_2_4_5_6 {g : Geo} (hF : FacOK g) (O_6_2_4_6 : 0 < (-1:ℝ) * Ar g 6 2 4 6) :
    0 < (-1:ℝ) * Bq g 2 4 5 6 := by
    have e : Bq g 2 4 6 5 = (-1:ℝ) * Bq g 2 4 5 6 := by bq_eq
    have := brk_fwd hF 6 2 4 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_6_2_4_6
    rw [e] at this
    linarith

private theorem ori_O_2_2_5_6 {g : Geo} (hF : FacOK g) (B_2_3_5_6 : 0 < (-1:ℝ) * Bq g 2 3 5 6) :
    0 < (1:ℝ) * Ar g 2 2 5 6 := by
    have e : Bq g 2 5 6 3 = (1:ℝ) * Bq g 2 3 5 6 := by bq_eq
    have := brk_rev hF 2 2 5 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_2_3_5_6])
    linarith

private theorem ori_O_7_2_3_5 {g : Geo} (hF : FacOK g) (B_2_3_5_6 : 0 < (-1:ℝ) * Bq g 2 3 5 6) :
    0 < (1:ℝ) * Ar g 7 2 3 5 := by
    have e : Bq g 2 3 5 6 = (1:ℝ) * Bq g 2 3 5 6 := by bq_eq
    have := brk_rev hF 7 2 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_2_3_5_6])
    linarith

private theorem ori_B_1_2_5_6 {g : Geo} (hF : FacOK g) (O_2_2_5_6 : 0 < (1:ℝ) * Ar g 2 2 5 6) :
    0 < (1:ℝ) * Bq g 1 2 5 6 := by
    have e : Bq g 2 5 6 1 = (-1:ℝ) * Bq g 1 2 5 6 := by bq_eq
    have := brk_fwd hF 2 2 5 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_2_2_5_6
    rw [e] at this
    linarith

private theorem ori_O_0_0_1_4 {g : Geo} (hF : FacOK g) (B_0_1_4_6 : 0 < (-1:ℝ) * Bq g 0 1 4 6) :
    0 < (1:ℝ) * Ar g 0 0 1 4 := by
    have e : Bq g 0 1 4 6 = (1:ℝ) * Bq g 0 1 4 6 := by bq_eq
    have := brk_rev hF 0 0 1 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_1_4_6])
    linarith

private theorem ori_B_0_2_3_5 {g : Geo} (hF : FacOK g) (O_7_2_3_5 : 0 < (1:ℝ) * Ar g 7 2 3 5) :
    0 < (1:ℝ) * Bq g 0 2 3 5 := by
    have e : Bq g 2 3 5 0 = (-1:ℝ) * Bq g 0 2 3 5 := by bq_eq
    have := brk_fwd hF 7 2 3 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_7_2_3_5
    rw [e] at this
    linarith

private theorem ori_B_1_2_3_5 {g : Geo} (hF : FacOK g) (O_7_2_3_5 : 0 < (1:ℝ) * Ar g 7 2 3 5) :
    0 < (1:ℝ) * Bq g 1 2 3 5 := by
    have e : Bq g 2 3 5 1 = (-1:ℝ) * Bq g 1 2 3 5 := by bq_eq
    have := brk_fwd hF 7 2 3 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_7_2_3_5
    rw [e] at this
    linarith

private theorem ori_B_2_3_4_5 {g : Geo} (hF : FacOK g) (O_7_2_3_5 : 0 < (1:ℝ) * Ar g 7 2 3 5) :
    0 < (1:ℝ) * Bq g 2 3 4 5 := by
    have e : Bq g 2 3 5 4 = (-1:ℝ) * Bq g 2 3 4 5 := by bq_eq
    have := brk_fwd hF 7 2 3 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_7_2_3_5
    rw [e] at this
    linarith

private theorem ori_O_6_3_4_6 {g : Geo} (hF : FacOK g) (B_0_3_4_6 : 0 < (-1:ℝ) * Bq g 0 3 4 6) :
    0 < (-1:ℝ) * Ar g 6 3 4 6 := by
    have e : Bq g 3 4 6 0 = (-1:ℝ) * Bq g 0 3 4 6 := by bq_eq
    have := brk_rev hF 6 3 4 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_3_4_6])
    linarith

private theorem ori_B_0_1_2_4 {g : Geo} (hF : FacOK g) (O_0_0_1_4 : 0 < (1:ℝ) * Ar g 0 0 1 4) :
    0 < (1:ℝ) * Bq g 0 1 2 4 := by
    have e : Bq g 0 1 4 2 = (-1:ℝ) * Bq g 0 1 2 4 := by bq_eq
    have := brk_fwd hF 0 0 1 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_0_0_1_4
    rw [e] at this
    linarith

private theorem ori_B_0_1_3_4 {g : Geo} (hF : FacOK g) (O_0_0_1_4 : 0 < (1:ℝ) * Ar g 0 0 1 4) :
    0 < (1:ℝ) * Bq g 0 1 3 4 := by
    have e : Bq g 0 1 4 3 = (-1:ℝ) * Bq g 0 1 3 4 := by bq_eq
    have := brk_fwd hF 0 0 1 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_0_0_1_4
    rw [e] at this
    linarith

private theorem ori_B_0_1_4_5 {g : Geo} (hF : FacOK g) (O_0_0_1_4 : 0 < (1:ℝ) * Ar g 0 0 1 4) :
    0 < (-1:ℝ) * Bq g 0 1 4 5 := by
    have e : Bq g 0 1 4 5 = (1:ℝ) * Bq g 0 1 4 5 := by bq_eq
    have := brk_fwd hF 0 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_0_0_1_4
    rw [e] at this
    linarith

private theorem ori_O_2_0_5_6 {g : Geo} (hF : FacOK g) (B_0_4_5_6 : 0 < (1:ℝ) * Bq g 0 4 5 6) :
    0 < (-1:ℝ) * Ar g 2 0 5 6 := by
    have e : Bq g 0 5 6 4 = (1:ℝ) * Bq g 0 4 5 6 := by bq_eq
    have := brk_rev hF 2 0 5 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_4_5_6])
    linarith

private theorem ori_B_1_3_4_6 {g : Geo} (hF : FacOK g) (O_6_3_4_6 : 0 < (-1:ℝ) * Ar g 6 3 4 6) :
    0 < (-1:ℝ) * Bq g 1 3 4 6 := by
    have e : Bq g 3 4 6 1 = (-1:ℝ) * Bq g 1 3 4 6 := by bq_eq
    have := brk_fwd hF 6 3 4 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_6_3_4_6
    rw [e] at this
    linarith

private theorem ori_B_3_4_5_6 {g : Geo} (hF : FacOK g) (O_6_3_4_6 : 0 < (-1:ℝ) * Ar g 6 3 4 6) :
    0 < (-1:ℝ) * Bq g 3 4 5 6 := by
    have e : Bq g 3 4 6 5 = (-1:ℝ) * Bq g 3 4 5 6 := by bq_eq
    have := brk_fwd hF 6 3 4 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_6_3_4_6
    rw [e] at this
    linarith

private theorem ori_B_0_1_5_6 {g : Geo} (hF : FacOK g) (O_2_0_5_6 : 0 < (-1:ℝ) * Ar g 2 0 5 6) :
    0 < (1:ℝ) * Bq g 0 1 5 6 := by
    have e : Bq g 0 5 6 1 = (1:ℝ) * Bq g 0 1 5 6 := by bq_eq
    have := brk_fwd hF 2 0 5 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_2_0_5_6
    rw [e] at this
    linarith

private theorem ori_B_0_3_5_6 {g : Geo} (hF : FacOK g) (O_2_0_5_6 : 0 < (-1:ℝ) * Ar g 2 0 5 6) :
    0 < (1:ℝ) * Bq g 0 3 5 6 := by
    have e : Bq g 0 5 6 3 = (1:ℝ) * Bq g 0 3 5 6 := by bq_eq
    have := brk_fwd hF 2 0 5 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_2_0_5_6
    rw [e] at this
    linarith

private theorem ori_O_2_0_2_5 {g : Geo} (hF : FacOK g) (B_0_2_3_5 : 0 < (1:ℝ) * Bq g 0 2 3 5) :
    0 < (1:ℝ) * Ar g 2 0 2 5 := by
    have e : Bq g 0 2 5 3 = (-1:ℝ) * Bq g 0 2 3 5 := by bq_eq
    have := brk_rev hF 2 0 2 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_2_3_5])
    linarith

private theorem ori_B_0_1_2_5 {g : Geo} (hF : FacOK g) (O_2_0_2_5 : 0 < (1:ℝ) * Ar g 2 0 2 5) :
    0 < (-1:ℝ) * Bq g 0 1 2 5 := by
    have e : Bq g 0 2 5 1 = (1:ℝ) * Bq g 0 1 2 5 := by bq_eq
    have := brk_fwd hF 2 0 2 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_2_0_2_5
    rw [e] at this
    linarith

private theorem ori_B_0_2_4_5 {g : Geo} (hF : FacOK g) (O_2_0_2_5 : 0 < (1:ℝ) * Ar g 2 0 2 5) :
    0 < (1:ℝ) * Bq g 0 2 4 5 := by
    have e : Bq g 0 2 5 4 = (-1:ℝ) * Bq g 0 2 4 5 := by bq_eq
    have := brk_fwd hF 2 0 2 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_2_0_2_5
    rw [e] at this
    linarith

private theorem ori_O_5_1_3_5 {g : Geo} (hF : FacOK g) (B_1_2_3_5 : 0 < (1:ℝ) * Bq g 1 2 3 5) :
    0 < (-1:ℝ) * Ar g 5 1 3 5 := by
    have e : Bq g 1 3 5 2 = (1:ℝ) * Bq g 1 2 3 5 := by bq_eq
    have := brk_rev hF 5 1 3 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_1_2_3_5])
    linarith

private theorem ori_B_0_1_3_5 {g : Geo} (hF : FacOK g) (O_5_1_3_5 : 0 < (-1:ℝ) * Ar g 5 1 3 5) :
    0 < (-1:ℝ) * Bq g 0 1 3 5 := by
    have e : Bq g 1 3 5 0 = (-1:ℝ) * Bq g 0 1 3 5 := by bq_eq
    have := brk_fwd hF 5 1 3 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_5_1_3_5
    rw [e] at this
    linarith

private theorem ori_B_1_3_4_5 {g : Geo} (hF : FacOK g) (O_5_1_3_5 : 0 < (-1:ℝ) * Ar g 5 1 3 5) :
    0 < (-1:ℝ) * Bq g 1 3 4 5 := by
    have e : Bq g 1 3 5 4 = (-1:ℝ) * Bq g 1 3 4 5 := by bq_eq
    have := brk_fwd hF 5 1 3 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_5_1_3_5
    rw [e] at this
    linarith

private theorem ori_B_1_3_5_6 {g : Geo} (hF : FacOK g) (O_5_1_3_5 : 0 < (-1:ℝ) * Ar g 5 1 3 5) :
    0 < (1:ℝ) * Bq g 1 3 5 6 := by
    have e : Bq g 1 3 5 6 = (1:ℝ) * Bq g 1 3 5 6 := by bq_eq
    have := brk_fwd hF 5 1 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_5_1_3_5
    rw [e] at this
    linarith

private theorem ori_O_6_2_3_4 {g : Geo} (hF : FacOK g) (B_2_3_4_5 : 0 < (1:ℝ) * Bq g 2 3 4 5) :
    0 < (-1:ℝ) * Ar g 6 2 3 4 := by
    have e : Bq g 2 3 4 5 = (1:ℝ) * Bq g 2 3 4 5 := by bq_eq
    have := brk_rev hF 6 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_2_3_4_5])
    linarith

private theorem ori_B_0_2_3_4 {g : Geo} (hF : FacOK g) (O_6_2_3_4 : 0 < (-1:ℝ) * Ar g 6 2 3 4) :
    0 < (-1:ℝ) * Bq g 0 2 3 4 := by
    have e : Bq g 2 3 4 0 = (-1:ℝ) * Bq g 0 2 3 4 := by bq_eq
    have := brk_fwd hF 6 2 3 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_6_2_3_4
    rw [e] at this
    linarith

private theorem ori_B_1_2_3_4 {g : Geo} (hF : FacOK g) (O_6_2_3_4 : 0 < (-1:ℝ) * Ar g 6 2 3 4) :
    0 < (-1:ℝ) * Bq g 1 2 3 4 := by
    have e : Bq g 2 3 4 1 = (-1:ℝ) * Bq g 1 2 3 4 := by bq_eq
    have := brk_fwd hF 6 2 3 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_6_2_3_4
    rw [e] at this
    linarith

private theorem ori_O_4_1_3_4 {g : Geo} (hF : FacOK g) (B_0_1_3_4 : 0 < (1:ℝ) * Bq g 0 1 3 4) :
    0 < (1:ℝ) * Ar g 4 1 3 4 := by
    have e : Bq g 1 3 4 0 = (-1:ℝ) * Bq g 0 1 3 4 := by bq_eq
    have := brk_rev hF 4 1 3 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_1_3_4])
    linarith

private theorem ori_O_1_0_1_5 {g : Geo} (hF : FacOK g) (B_0_1_4_5 : 0 < (-1:ℝ) * Bq g 0 1 4 5) :
    0 < (-1:ℝ) * Ar g 1 0 1 5 := by
    have e : Bq g 0 1 5 4 = (-1:ℝ) * Bq g 0 1 4 5 := by bq_eq
    have := brk_rev hF 1 0 1 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_1_4_5])
    linarith

set_option maxHeartbeats 0 in
/-- **The orientation chain**: the chirality `0 < Bq g 2 0 3 6` forces all 14 orientations. -/
theorem oriOK_of_chir {g : Geo} (hF : FacOK g) (hchir : 0 < Bq g 2 0 3 6) : OriOK g := by
  have B_0_2_3_6 : 0 < (-1:ℝ) * Bq g 0 2 3 6 :=
    ori_B_0_2_3_6 hchir
  have O_2_0_2_6 : 0 < (-1:ℝ) * Ar g 2 0 2 6 :=
    ori_O_2_0_2_6 hF B_0_2_3_6
  have O_6_2_3_6 : 0 < (-1:ℝ) * Ar g 6 2 3 6 :=
    ori_O_6_2_3_6 hF B_0_2_3_6
  have B_0_1_2_6 : 0 < (1:ℝ) * Bq g 0 1 2 6 :=
    ori_B_0_1_2_6 hF O_2_0_2_6
  have B_0_2_4_6 : 0 < (-1:ℝ) * Bq g 0 2 4 6 :=
    ori_B_0_2_4_6 hF O_2_0_2_6
  have B_1_2_3_6 : 0 < (-1:ℝ) * Bq g 1 2 3 6 :=
    ori_B_1_2_3_6 hF O_6_2_3_6
  have B_2_3_5_6 : 0 < (-1:ℝ) * Bq g 2 3 5 6 :=
    ori_B_2_3_5_6 hF O_6_2_3_6
  have O_3_0_4_6 : 0 < (1:ℝ) * Ar g 3 0 4 6 :=
    ori_O_3_0_4_6 hF B_0_2_4_6
  have O_6_2_4_6 : 0 < (-1:ℝ) * Ar g 6 2 4 6 :=
    ori_O_6_2_4_6 hF B_0_2_4_6
  have B_0_1_4_6 : 0 < (-1:ℝ) * Bq g 0 1 4 6 :=
    ori_B_0_1_4_6 hF O_3_0_4_6
  have B_0_3_4_6 : 0 < (-1:ℝ) * Bq g 0 3 4 6 :=
    ori_B_0_3_4_6 hF O_3_0_4_6
  have B_0_4_5_6 : 0 < (1:ℝ) * Bq g 0 4 5 6 :=
    ori_B_0_4_5_6 hF O_3_0_4_6
  have B_1_2_4_6 : 0 < (-1:ℝ) * Bq g 1 2 4 6 :=
    ori_B_1_2_4_6 hF O_6_2_4_6
  have B_2_4_5_6 : 0 < (-1:ℝ) * Bq g 2 4 5 6 :=
    ori_B_2_4_5_6 hF O_6_2_4_6
  have O_2_2_5_6 : 0 < (1:ℝ) * Ar g 2 2 5 6 :=
    ori_O_2_2_5_6 hF B_2_3_5_6
  have O_7_2_3_5 : 0 < (1:ℝ) * Ar g 7 2 3 5 :=
    ori_O_7_2_3_5 hF B_2_3_5_6
  have B_1_2_5_6 : 0 < (1:ℝ) * Bq g 1 2 5 6 :=
    ori_B_1_2_5_6 hF O_2_2_5_6
  have O_0_0_1_4 : 0 < (1:ℝ) * Ar g 0 0 1 4 :=
    ori_O_0_0_1_4 hF B_0_1_4_6
  have B_0_2_3_5 : 0 < (1:ℝ) * Bq g 0 2 3 5 :=
    ori_B_0_2_3_5 hF O_7_2_3_5
  have B_1_2_3_5 : 0 < (1:ℝ) * Bq g 1 2 3 5 :=
    ori_B_1_2_3_5 hF O_7_2_3_5
  have B_2_3_4_5 : 0 < (1:ℝ) * Bq g 2 3 4 5 :=
    ori_B_2_3_4_5 hF O_7_2_3_5
  have O_6_3_4_6 : 0 < (-1:ℝ) * Ar g 6 3 4 6 :=
    ori_O_6_3_4_6 hF B_0_3_4_6
  have B_0_1_2_4 : 0 < (1:ℝ) * Bq g 0 1 2 4 :=
    ori_B_0_1_2_4 hF O_0_0_1_4
  have B_0_1_3_4 : 0 < (1:ℝ) * Bq g 0 1 3 4 :=
    ori_B_0_1_3_4 hF O_0_0_1_4
  have B_0_1_4_5 : 0 < (-1:ℝ) * Bq g 0 1 4 5 :=
    ori_B_0_1_4_5 hF O_0_0_1_4
  have O_2_0_5_6 : 0 < (-1:ℝ) * Ar g 2 0 5 6 :=
    ori_O_2_0_5_6 hF B_0_4_5_6
  have B_1_3_4_6 : 0 < (-1:ℝ) * Bq g 1 3 4 6 :=
    ori_B_1_3_4_6 hF O_6_3_4_6
  have B_3_4_5_6 : 0 < (-1:ℝ) * Bq g 3 4 5 6 :=
    ori_B_3_4_5_6 hF O_6_3_4_6
  have B_0_1_5_6 : 0 < (1:ℝ) * Bq g 0 1 5 6 :=
    ori_B_0_1_5_6 hF O_2_0_5_6
  have B_0_3_5_6 : 0 < (1:ℝ) * Bq g 0 3 5 6 :=
    ori_B_0_3_5_6 hF O_2_0_5_6
  have O_2_0_2_5 : 0 < (1:ℝ) * Ar g 2 0 2 5 :=
    ori_O_2_0_2_5 hF B_0_2_3_5
  have B_0_1_2_5 : 0 < (-1:ℝ) * Bq g 0 1 2 5 :=
    ori_B_0_1_2_5 hF O_2_0_2_5
  have B_0_2_4_5 : 0 < (1:ℝ) * Bq g 0 2 4 5 :=
    ori_B_0_2_4_5 hF O_2_0_2_5
  have O_5_1_3_5 : 0 < (-1:ℝ) * Ar g 5 1 3 5 :=
    ori_O_5_1_3_5 hF B_1_2_3_5
  have B_0_1_3_5 : 0 < (-1:ℝ) * Bq g 0 1 3 5 :=
    ori_B_0_1_3_5 hF O_5_1_3_5
  have B_1_3_4_5 : 0 < (-1:ℝ) * Bq g 1 3 4 5 :=
    ori_B_1_3_4_5 hF O_5_1_3_5
  have B_1_3_5_6 : 0 < (1:ℝ) * Bq g 1 3 5 6 :=
    ori_B_1_3_5_6 hF O_5_1_3_5
  have O_6_2_3_4 : 0 < (-1:ℝ) * Ar g 6 2 3 4 :=
    ori_O_6_2_3_4 hF B_2_3_4_5
  have B_0_2_3_4 : 0 < (-1:ℝ) * Bq g 0 2 3 4 :=
    ori_B_0_2_3_4 hF O_6_2_3_4
  have B_1_2_3_4 : 0 < (-1:ℝ) * Bq g 1 2 3 4 :=
    ori_B_1_2_3_4 hF O_6_2_3_4
  have O_4_1_3_4 : 0 < (1:ℝ) * Ar g 4 1 3 4 :=
    ori_O_4_1_3_4 hF B_0_1_3_4
  have O_1_0_1_5 : 0 < (-1:ℝ) * Ar g 1 0 1 5 :=
    ori_O_1_0_1_5 hF B_0_1_4_5
  intro e he
  simp only [Shape.oriTab, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine perms6_sound g _ _ _ _ _ ?_ <;> push_cast <;> assumption


end Minimality.H21.SAT
