module
public import Minimality.SignSAT.Rows
/-!
# Type 29: the data for the shared sign-matrix SAT bridge (`Minimality.SignSAT`)

* `shape`: facets, line views, orientations, the quadrilateral and the two route tables;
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
namespace Minimality.H29.SAT
open Minimality.SATTree Minimality.SignSAT
/-- Routes for the determinants of three differences. -/
def tri : KT Rt :=
  (.node (.node (.node (.node (.node (.node (.node (.node .leaf 23 (Rt.fac 0 0 1 2 2) (.node .leaf 24 (Rt.fac 0 0 1 3
   2) .leaf)) 25 (Rt.fac 0 0 1 4 2) (.node .leaf 27 Rt.zc (.node .leaf 28 (Rt.fac 0 0 1 7 2) .leaf))) 29 (Rt.fac 0 0 1
   8 2) (.node (.node .leaf 30 (Rt.fac 0 0 1 9 2) (.node .leaf 31 (Rt.fac 0 0 1 10 2) .leaf)) 32 (Rt.fac 0 0 1 11 2)
   (.node (.node .leaf 33 (Rt.fac 0 0 1 12 2) .leaf) 34 (Rt.fac 0 0 1 13 2) (.node .leaf 36 (Rt.fac 0 0 1 15 2)
   .leaf)))) 45 (Rt.at (V.br 0 1 3 4) (-1)) (.node (.node (.node .leaf 46 (Rt.fac 1 0 4 2 1) (.node .leaf 47 (Rt.at
   (V.br 0 1 3 6) (-1)) .leaf)) 48 (Rt.fac 0 0 6 2 1) (.node (.node .leaf 49 Rt.zc .leaf) 50 (Rt.at (V.br 0 1 3 4)
   (-1)) (.node .leaf 51 (Rt.fac 1 0 9 2 1) .leaf))) 52 (Rt.at (V.br 0 1 3 6) (-1)) (.node (.node .leaf 53 (Rt.fac 2 2
   11 0 0) (.node .leaf 54 (Rt.at (V.lv 0 1 3 2 4) 1) .leaf)) 57 (Rt.at (V.br 0 1 3 4) (-1)) (.node (.node .leaf 58
   (Rt.fac 3 2 16 0 0) .leaf) 61 (Rt.at (V.lv 0 1 3 4 6) 1) (.node .leaf 67 (Rt.fac 1 0 4 3 1) .leaf))))) 75 (Rt.b4 0
   0 1 2 4 (-1)) (.node (.node (.node (.node .leaf 81 (Rt.b4 1 0 1 5 4 1) (.node .leaf 89 (Rt.fac 1 0 4 5 2) .leaf))
   90 (Rt.fac 0 0 6 4 1) (.node (.node .leaf 92 (Rt.fac 1 0 4 8 2) .leaf) 93 Rt.zc (.node .leaf 95 (Rt.fac 1 0 4 11 2)
   .leaf))) 96 (Rt.fac 1 0 4 12 2) (.node (.node .leaf 97 (Rt.fac 1 0 4 13 2) (.node .leaf 99 (Rt.fac 1 0 4 15 2)
   .leaf)) 100 (Rt.fac 1 0 4 16 2) (.node (.node .leaf 101 (Rt.fac 1 0 4 17 2) .leaf) 102 (Rt.fac 1 0 4 18 2) (.node
   .leaf 104 (Rt.fac 1 0 4 20 2) .leaf)))) 113 (Rt.b4 5 1 4 6 0 (-1)) (.node (.node (.node .leaf 114 (Rt.fac 1 0 9 5
   1) (.node .leaf 124 (Rt.b4 5 1 4 6 0 1) .leaf)) 125 (Rt.b4 1 0 1 5 6 (-1)) (.node (.node .leaf 133 (Rt.fac 0 0 6 7
   2) .leaf) 134 (Rt.fac 0 0 6 8 2) (.node .leaf 135 (Rt.fac 0 0 6 9 2) .leaf))) 137 (Rt.fac 0 0 6 11 2) (.node (.node
   .leaf 138 (Rt.fac 0 0 6 12 2) (.node .leaf 141 (Rt.fac 0 0 6 15 2) .leaf)) 155 (Rt.at (V.br 0 1 3 4) (-1)) (.node
   (.node .leaf 156 (Rt.fac 1 0 9 7 1) .leaf) 158 (Rt.b4 0 0 1 2 3 (-1)) (.node .leaf 159 (Rt.at (V.lv 0 1 3 2 4) 1)
   .leaf)))))) 166 (Rt.at (V.lv 0 1 3 4 6) 1) (.node (.node (.node (.node (.node .leaf 177 (Rt.fac 1 0 9 8 1) (.node
   .leaf 178 (Rt.fac 5 8 10 0 0) .leaf)) 180 (Rt.fac 4 8 12 0 0) (.node (.node .leaf 181 (Rt.at (V.lv 0 1 4 2 5) 1)
   .leaf) 183 (Rt.at (V.br 0 1 3 4) (-1)) (.node .leaf 186 (Rt.fac 5 8 18 0 0) .leaf))) 187 (Rt.fac 5 8 19 0 0) (.node
   (.node .leaf 188 (Rt.fac 5 8 20 0 0) (.node .leaf 199 (Rt.fac 1 0 9 10 2) .leaf)) 200 (Rt.fac 1 0 9 11 2) (.node
   (.node .leaf 201 (Rt.fac 1 0 9 12 2) .leaf) 202 (Rt.fac 1 0 9 13 2) (.node .leaf 204 (Rt.fac 1 0 9 15 2) .leaf))))
   205 (Rt.fac 1 0 9 16 2) (.node (.node (.node .leaf 207 (Rt.fac 1 0 9 18 2) (.node .leaf 208 (Rt.fac 1 0 9 19 2)
   .leaf)) 209 (Rt.fac 1 0 9 20 2) (.node (.node .leaf 229 (Rt.fac 5 10 19 0 0) .leaf) 230 (Rt.fac 5 10 20 0 0) (.node
   .leaf 246 (Rt.fac 6 11 15 0 0) .leaf))) 332 (Rt.fac 7 15 17 0 0) (.node (.node .leaf 334 (Rt.fac 7 15 19 0 0)
   (.node .leaf 355 (Rt.at (V.mv 0 16 19) 1) .leaf)) 397 (Rt.fac 5 18 19 0 0) (.node (.node .leaf 398 (Rt.fac 5 18 20
   0 0) .leaf) 419 (Rt.fac 5 19 20 0 0) (.node .leaf 486 (Rt.fac 2 1 2 3 2) .leaf))))) 487 (Rt.fac 2 1 2 4 2) (.node
   (.node (.node (.node .leaf 488 (Rt.fac 2 1 2 5 2) (.node .leaf 489 (Rt.fac 0 1 6 2 1) .leaf)) 490 (Rt.fac 2 1 2 7
   2) (.node (.node .leaf 491 (Rt.fac 2 1 2 8 2) .leaf) 492 (Rt.fac 2 1 2 9 2) (.node .leaf 493 (Rt.fac 2 1 2 10 2)
   .leaf))) 494 Rt.zc (.node (.node .leaf 495 (Rt.fac 2 1 2 12 2) (.node .leaf 496 (Rt.fac 2 1 2 13 2) .leaf)) 498
   (Rt.fac 2 1 2 15 2) (.node (.node .leaf 499 (Rt.fac 2 1 2 16 2) .leaf) 500 (Rt.fac 2 1 2 17 2) (.node .leaf 502
   (Rt.fac 2 1 2 19 2) .leaf)))) 503 (Rt.fac 2 1 2 20 2) (.node (.node (.node .leaf 508 (Rt.at (V.br 0 2 4 5) (-1))
   (.node .leaf 512 (Rt.b4 0 0 1 2 4 1) .leaf)) 516 Rt.zc (.node (.node .leaf 531 (Rt.fac 0 1 6 4 1) .leaf) 534
   (Rt.fac 1 4 9 1 0) (.node .leaf 536 (Rt.fac 2 1 11 4 1) .leaf))) 537 (Rt.at (V.br 0 2 4 5) 1) (.node (.node .leaf
   538 Rt.zc (.node .leaf 541 (Rt.fac 3 4 16 1 0) .leaf)) 543 (Rt.at (V.br 0 2 4 5) (-1)) (.node (.node .leaf 563
   (Rt.b4 2 0 2 3 6 (-1)) .leaf) 575 (Rt.fac 0 1 6 8 2) (.node .leaf 576 (Rt.fac 0 1 6 9 2) .leaf))))))) 578 (Rt.fac 0
   1 6 11 2) (.node (.node (.node (.node (.node (.node .leaf 579 (Rt.fac 0 1 6 12 2) (.node .leaf 580 (Rt.fac 0 1 6 13
   2) .leaf)) 583 (Rt.fac 0 1 6 16 2) (.node (.node .leaf 584 (Rt.fac 0 1 6 17 2) .leaf) 585 (Rt.fac 0 1 6 18 2)
   (.node .leaf 587 (Rt.fac 0 1 6 20 2) .leaf))) 618 (Rt.fac 5 8 9 1 0) (.node (.node .leaf 620 (Rt.fac 2 1 11 8 1)
   (.node .leaf 621 (Rt.fac 4 8 12 1 0) .leaf)) 625 (Rt.at (V.mv 1 8 16) 1) (.node (.node .leaf 626 (Rt.at (V.mv 1 8
   17) 1) .leaf) 627 (Rt.fac 5 8 18 1 0) (.node .leaf 629 (Rt.fac 5 8 20 1 0) .leaf)))) 641 (Rt.fac 2 1 11 9 1) (.node
   (.node (.node .leaf 642 (Rt.at (V.lv 0 2 4 1 5) (-1)) (.node .leaf 643 (Rt.b4 0 0 1 2 5 (-1)) .leaf)) 648 (Rt.fac 5
   9 18 1 0) (.node (.node .leaf 684 (Rt.fac 2 1 11 12 2) .leaf) 685 (Rt.fac 2 1 11 13 2) (.node .leaf 687 (Rt.fac 2 1
   11 15 2) .leaf))) 688 (Rt.fac 2 1 11 16 2) (.node (.node .leaf 692 (Rt.fac 2 1 11 20 2) (.node .leaf 706 (Rt.at
   (V.br 0 2 4 5) (-1)) .leaf)) 708 (Rt.fac 6 12 15 1 0) (.node (.node .leaf 711 (Rt.at (V.br 0 2 4 5) (-1)) .leaf)
   730 (Rt.b4 2 0 2 3 5 (-1)) (.node .leaf 732 (Rt.at (V.br 0 2 4 5) (-1)) .leaf))))) 773 (Rt.fac 7 15 17 1 0) (.node
   (.node (.node (.node .leaf 775 (Rt.fac 7 15 19 1 0) (.node .leaf 794 (Rt.fac 8 16 17 1 0) .leaf)) 797 (Rt.fac 8 16
   20 1 0) (.node (.node .leaf 817 (Rt.fac 7 17 19 1 0) .leaf) 949 (Rt.fac 3 2 4 3 1) (.node .leaf 950 (Rt.b4 7 3 4 6
   0 1) .leaf))) 953 (Rt.at (V.br 0 1 3 4) 1) (.node (.node .leaf 957 (Rt.b4 2 0 2 3 4 1) (.node .leaf 963 (Rt.b4 3 0
   3 5 4 1) .leaf)) 964 (Rt.b4 7 3 4 6 0 1) (.node (.node .leaf 971 (Rt.fac 3 2 4 5 2) .leaf) 972 (Rt.fac 3 2 4 6 2)
   (.node .leaf 973 (Rt.fac 3 2 4 7 2) .leaf)))) 974 (Rt.fac 3 2 4 8 2) (.node (.node (.node .leaf 975 (Rt.fac 1 4 9 2
   0) (.node .leaf 977 (Rt.fac 2 2 11 4 1) .leaf)) 978 (Rt.fac 3 2 4 12 2) (.node (.node .leaf 979 (Rt.fac 3 2 4 13 2)
   .leaf) 981 (Rt.fac 3 2 4 15 2) (.node .leaf 982 Rt.zc .leaf))) 983 (Rt.fac 3 2 4 17 2) (.node (.node .leaf 984
   (Rt.fac 3 2 4 18 2) (.node .leaf 985 (Rt.fac 3 2 4 19 2) .leaf)) 986 (Rt.fac 3 2 4 20 2) (.node (.node .leaf 995
   (Rt.at (V.lv 0 3 6 1 4) 1) .leaf) 996 (Rt.at (V.lv 0 3 6 1 5) 1) (.node .leaf 1004 Rt.zc .leaf)))))) 1006 (Rt.b4 7
   3 4 6 0 1) (.node (.node (.node (.node (.node .leaf 1015 (Rt.b4 0 0 1 2 3 (-1)) (.node .leaf 1016 (Rt.fac 4 6 8 2
   0) .leaf)) 1017 (Rt.at (V.lv 1 2 5 0 3) 1) (.node (.node .leaf 1019 (Rt.fac 2 2 11 6 1) .leaf) 1020 (Rt.fac 4 6 12
   2 0) (.node .leaf 1021 (Rt.at (V.lv 1 2 5 0 3) 1) .leaf))) 1024 (Rt.fac 3 2 16 6 1) (.node (.node .leaf 1037 (Rt.at
   (V.br 0 1 3 4) (-1)) (.node .leaf 1038 (Rt.b4 1 0 1 5 3 1) .leaf)) 1039 (Rt.at (V.br 0 1 3 6) (-1)) (.node (.node
   .leaf 1040 (Rt.fac 2 2 11 7 1) .leaf) 1044 (Rt.at (V.br 0 1 3 4) (-1)) (.node .leaf 1045 (Rt.fac 3 2 16 7 1)
   .leaf)))) 1059 (Rt.fac 5 8 9 2 0) (.node (.node (.node .leaf 1060 (Rt.fac 5 8 10 2 0) (.node .leaf 1061 (Rt.fac 2 2
   11 8 1) .leaf)) 1062 (Rt.fac 4 8 12 2 0) (.node (.node .leaf 1063 (Rt.at (V.mv 2 8 13) 1) .leaf) 1065 (Rt.at (V.br
   0 1 3 4) (-1)) (.node .leaf 1066 (Rt.fac 3 2 16 8 1) .leaf))) 1068 (Rt.fac 5 8 18 2 0) (.node (.node .leaf 1082
   (Rt.fac 2 2 11 9 1) (.node .leaf 1083 (Rt.at (V.mv 2 9 12) 1) .leaf)) 1086 (Rt.at (V.lv 0 3 4 1 5) (-1)) (.node
   (.node .leaf 1087 (Rt.fac 3 2 16 9 1) .leaf) 1088 (Rt.at (V.lv 0 3 6 1 5) (-1)) (.node .leaf 1090 (Rt.fac 5 9 19 2
   0) .leaf))))) 1091 (Rt.fac 5 9 20 2 0) (.node (.node (.node (.node .leaf 1108 (Rt.fac 3 2 16 10 1) (.node .leaf
   1125 (Rt.fac 2 2 11 12 2) .leaf)) 1126 (Rt.fac 2 2 11 13 2) (.node (.node .leaf 1127 (Rt.fac 2 2 11 14 2) .leaf)
   1128 (Rt.fac 2 2 11 15 2) (.node .leaf 1129 (Rt.fac 2 2 11 16 2) .leaf))) 1130 (Rt.fac 2 2 11 17 2) (.node (.node
   .leaf 1149 (Rt.fac 6 12 15 2 0) (.node .leaf 1150 (Rt.fac 3 2 16 12 1) .leaf)) 1171 (Rt.fac 3 2 16 13 1) (.node
   (.node .leaf 1192 (Rt.fac 3 2 16 14 1) .leaf) 1213 (Rt.fac 3 2 16 15 1) (.node .leaf 1214 (Rt.fac 7 15 17 2 0)
   .leaf)))) 1215 (Rt.b4 3 0 3 5 4 1) (.node (.node (.node .leaf 1216 (Rt.fac 7 15 19 2 0) (.node .leaf 1235 (Rt.fac 3
   2 16 17 2) .leaf)) 1238 (Rt.fac 3 2 16 20 2) (.node (.node .leaf 1258 (Rt.fac 7 17 19 2 0) .leaf) 1259 (Rt.fac 8 17
   20 2 0) (.node .leaf 1280 (Rt.fac 5 18 20 2 0) .leaf))) 1412 (Rt.b4 5 4 5 6 0 1) (.node (.node .leaf 1415 (Rt.b4 1
   0 1 5 4 (-1)) (.node .leaf 1416 (Rt.fac 1 4 9 3 0) .leaf)) 1419 (Rt.at (V.br 0 2 4 5) 1) (.node (.node .leaf 1422
   (Rt.b4 3 0 3 5 4 (-1)) .leaf) 1425 Rt.zc (.node .leaf 1426 (Rt.b4 5 4 5 6 0 1) .leaf)))))))) 1427 (Rt.b4 5 4 5 6 0
   1) (.node (.node (.node (.node (.node (.node (.node .leaf 1500 (Rt.fac 5 8 9 3 0) (.node .leaf 1503 (Rt.fac 4 8 12
   3 0) .leaf)) 1504 (Rt.at (V.lv 0 1 4 2 5) 1) (.node (.node .leaf 1506 (Rt.at (V.br 0 1 3 4) (-1)) .leaf) 1509
   (Rt.fac 5 8 18 3 0) (.node .leaf 1510 (Rt.fac 5 8 19 3 0) .leaf))) 1530 (Rt.fac 5 9 18 3 0) (.node (.node .leaf
   1531 (Rt.fac 5 9 19 3 0) (.node .leaf 1532 (Rt.fac 5 9 20 3 0) .leaf)) 1588 (Rt.at (V.br 0 2 4 5) (-1)) (.node
   (.node .leaf 1590 (Rt.fac 6 12 15 3 0) .leaf) 1593 (Rt.at (V.br 0 2 4 5) (-1)) (.node .leaf 1656 (Rt.b4 3 0 3 5 4
   1) .leaf)))) 1720 (Rt.fac 5 18 19 3 0) (.node (.node (.node .leaf 1742 (Rt.fac 5 19 20 3 0) (.node .leaf 1878
   (Rt.fac 1 4 9 5 1) .leaf)) 1879 (Rt.b4 1 0 1 5 6 1) (.node (.node .leaf 1887 (Rt.b4 5 4 5 6 0 (-1)) .leaf) 1888
   (Rt.b4 5 4 5 6 0 (-1)) (.node .leaf 1889 Rt.zc .leaf))) 1898 (Rt.fac 4 6 8 4 0) (.node (.node .leaf 1899 (Rt.fac 1
   4 9 6 1) (.node .leaf 1902 (Rt.fac 4 6 12 4 0) .leaf)) 1906 (Rt.fac 3 4 16 6 1) (.node (.node .leaf 1920 (Rt.fac 1
   4 9 7 1) .leaf) 1941 (Rt.fac 1 4 9 8 1) (.node .leaf 1944 (Rt.fac 4 8 12 4 0) .leaf))))) 1948 (Rt.fac 3 4 16 8 1)
   (.node (.node (.node (.node .leaf 1950 (Rt.fac 5 8 18 4 0) (.node .leaf 1951 (Rt.fac 5 8 19 4 0) .leaf)) 1952
   (Rt.fac 5 8 20 4 0) (.node (.node .leaf 1964 (Rt.fac 1 4 9 11 2) .leaf) 1965 (Rt.fac 1 4 9 12 2) (.node .leaf 1966
   (Rt.fac 1 4 9 13 2) .leaf))) 1968 (Rt.fac 1 4 9 15 2) (.node (.node .leaf 1969 (Rt.fac 1 4 9 16 2) (.node .leaf
   1970 (Rt.fac 1 4 9 17 2) .leaf)) 1971 (Rt.fac 1 4 9 18 2) (.node (.node .leaf 1972 (Rt.fac 1 4 9 19 2) .leaf) 1973
   (Rt.fac 1 4 9 20 2) (.node .leaf 1993 (Rt.fac 5 10 19 4 0) .leaf)))) 2007 (Rt.fac 6 11 12 4 0) (.node (.node (.node
   .leaf 2008 (Rt.b4 2 0 2 3 5 (-1)) (.node .leaf 2010 (Rt.fac 6 11 15 4 0) .leaf)) 2011 (Rt.fac 3 4 16 11 1) (.node
   (.node .leaf 2015 (Rt.at (V.lv 0 5 6 2 3) (-1)) .leaf) 2029 (Rt.at (V.br 0 2 4 5) (-1)) (.node .leaf 2031 (Rt.fac 6
   12 15 4 0) .leaf))) 2032 (Rt.fac 3 4 16 12 1) (.node (.node .leaf 2034 (Rt.at (V.br 0 2 4 5) (-1)) (.node .leaf
   2053 (Rt.fac 3 4 16 13 1) .leaf)) 2055 (Rt.at (V.br 0 2 4 5) (-1)) (.node (.node .leaf 2096 (Rt.fac 7 15 17 4 0)
   .leaf) 2097 (Rt.b4 3 0 3 5 4 1) (.node .leaf 2098 (Rt.fac 7 15 19 4 0) .leaf)))))) 2117 (Rt.fac 3 4 16 17 2) (.node
   (.node (.node (.node (.node .leaf 2118 (Rt.fac 3 4 16 18 2) (.node .leaf 2120 (Rt.fac 3 4 16 20 2) .leaf)) 2139
   (Rt.at (V.lv 0 4 5 3 6) (-1)) (.node (.node .leaf 2140 (Rt.fac 7 17 19 4 0) .leaf) 2141 (Rt.fac 8 17 20 4 0) (.node
   .leaf 2162 (Rt.fac 5 18 20 4 0) .leaf))) 2183 (Rt.fac 5 19 20 4 0) (.node (.node .leaf 2382 (Rt.fac 5 8 9 5 0)
   (.node .leaf 2390 (Rt.at (V.lv 0 3 6 1 4) (-1)) .leaf)) 2392 (Rt.fac 5 8 19 5 0) (.node (.node .leaf 2412 (Rt.fac 5
   9 18 5 0) .leaf) 2413 (Rt.fac 5 9 19 5 0) (.node .leaf 2432 (Rt.at (V.br 0 1 3 6) (-1)) .leaf)))) 2434 (Rt.fac 5 10
   19 5 0) (.node (.node (.node .leaf 2435 (Rt.fac 5 10 20 5 0) (.node .leaf 2581 (Rt.fac 7 17 19 5 0) .leaf)) 2582
   (Rt.fac 8 17 20 5 0) (.node (.node .leaf 2624 (Rt.fac 5 19 20 5 0) .leaf) 2801 (Rt.fac 4 6 8 7 1) (.node .leaf 2802
   (Rt.at (V.br 1 2 3 5) (-1)) .leaf))) 2804 Rt.zc (.node (.node .leaf 2823 (Rt.fac 4 6 8 9 2) (.node .leaf 2825
   (Rt.fac 4 6 8 11 2) .leaf)) 2826 Rt.zc (.node (.node .leaf 2828 (Rt.fac 4 6 8 14 2) .leaf) 2829 (Rt.fac 4 6 8 15 2)
   (.node .leaf 2830 (Rt.fac 4 6 8 16 2) .leaf))))) 2831 (Rt.fac 4 6 8 17 2) (.node (.node (.node (.node .leaf 2832
   (Rt.fac 4 6 8 18 2) (.node .leaf 2833 (Rt.fac 4 6 8 19 2) .leaf)) 2834 (Rt.fac 4 6 8 20 2) (.node (.node .leaf 2846
   (Rt.at (V.br 1 2 3 5) 1) .leaf) 2847 (Rt.fac 4 6 12 9 1) (.node .leaf 2849 (Rt.b4 5 1 5 6 2 (-1)) .leaf))) 2851
   (Rt.at (V.br 1 2 3 5) (-1)) (.node (.node .leaf 2855 (Rt.fac 5 9 20 6 0) (.node .leaf 2889 (Rt.fac 4 6 12 11 1)
   .leaf)) 2890 (Rt.at (V.br 1 2 3 5) (-1)) (.node (.node .leaf 2893 (Rt.at (V.br 1 2 3 5) (-1)) .leaf) 2911 (Rt.fac 4
   6 12 13 2) (.node .leaf 2914 (Rt.fac 4 6 12 16 2) .leaf)))) 2916 (Rt.fac 4 6 12 18 2) (.node (.node (.node .leaf
   2917 (Rt.fac 4 6 12 19 2) (.node .leaf 2980 (Rt.fac 7 15 19 6 0) .leaf)) 2999 (Rt.fac 8 16 17 6 0) (.node (.node
   .leaf 3021 (Rt.at (V.mv 6 17 18) 1) .leaf) 3022 (Rt.fac 7 17 19 6 0) (.node .leaf 3044 (Rt.fac 5 18 20 6 0)
   .leaf))) 3264 (Rt.fac 5 8 9 7 0) (.node (.node .leaf 3265 (Rt.fac 5 8 10 7 0) (.node .leaf 3266 (Rt.b4 4 1 2 4 3
   (-1)) .leaf)) 3267 (Rt.fac 4 8 12 7 0) (.node (.node .leaf 3271 (Rt.b4 5 1 4 5 3 (-1)) .leaf) 3272 (Rt.b4 5 1 4 6 3
   (-1)) (.node .leaf 3287 (Rt.at (V.br 1 2 3 5) 1) .leaf))))))) 3291 (Rt.b4 5 1 4 5 3 1) (.node (.node (.node (.node
   (.node (.node .leaf 3293 (Rt.b4 5 1 5 6 3 (-1)) (.node .leaf 3295 (Rt.fac 5 9 19 7 0) .leaf)) 3333 (Rt.fac 6 11 15
   7 0) (.node (.node .leaf 3334 (Rt.at (V.br 1 2 3 5) (-1)) .leaf) 3418 (Rt.b4 5 1 4 5 3 (-1)) (.node .leaf 3727
   (Rt.zq 5) .leaf))) 3728 (Rt.fac 5 8 9 11 2) (.node (.node .leaf 3729 (Rt.fac 4 8 12 9 1) (.node .leaf 3730 (Rt.fac
   5 8 9 13 2) .leaf)) 3731 (Rt.fac 5 8 9 14 2) (.node (.node .leaf 3732 (Rt.fac 5 8 9 15 2) .leaf) 3733 (Rt.fac 5 8 9
   16 2) (.node .leaf 3734 (Rt.fac 5 8 9 17 2) .leaf)))) 3735 Rt.zc (.node (.node (.node .leaf 3736 (Rt.zq 5) (.node
   .leaf 3737 (Rt.zq 5) .leaf)) 3754 (Rt.fac 5 8 10 16 2) (.node (.node .leaf 3771 (Rt.fac 4 8 12 11 1) .leaf) 3772
   (Rt.at (V.lv 2 3 5 1 4) 1) (.node .leaf 3774 (Rt.fac 6 11 15 8 0) .leaf))) 3793 (Rt.fac 4 8 12 13 2) (.node (.node
   .leaf 3794 (Rt.fac 4 8 12 14 2) (.node .leaf 3795 (Rt.fac 4 8 12 15 2) .leaf)) 3796 (Rt.fac 4 8 12 16 2) (.node
   (.node .leaf 3798 (Rt.fac 4 8 12 18 2) .leaf) 3799 (Rt.fac 4 8 12 19 2) (.node .leaf 3817 (Rt.at (V.lv 2 3 5 1 4)
   1) .leaf))))) 3818 (Rt.at (V.mv 8 13 17) 1) (.node (.node (.node (.node .leaf 3820 (Rt.fac 5 8 19 13 1) (.node
   .leaf 3821 (Rt.fac 5 8 20 13 1) .leaf)) 3840 (Rt.fac 5 8 18 14 1) (.node (.node .leaf 3859 (Rt.b4 5 1 4 5 3 (-1))
   .leaf) 3860 (Rt.fac 7 15 17 8 0) (.node .leaf 3861 (Rt.fac 5 8 18 15 1) .leaf))) 3862 (Rt.fac 5 8 19 15 1) (.node
   (.node .leaf 3881 (Rt.fac 8 16 17 8 0) (.node .leaf 3882 (Rt.fac 5 8 18 16 1) .leaf)) 3903 (Rt.fac 5 8 18 17 1)
   (.node (.node .leaf 3904 (Rt.fac 5 8 19 17 1) .leaf) 3905 (Rt.fac 5 8 20 17 1) (.node .leaf 3925 (Rt.zq 5)
   .leaf)))) 3926 (Rt.zq 5) (.node (.node (.node .leaf 4212 (Rt.fac 6 11 12 9 0) (.node .leaf 4213 (Rt.at (V.br 1 2 3
   5) (-1)) .leaf)) 4215 (Rt.fac 6 11 15 9 0) (.node (.node .leaf 4216 (Rt.at (V.br 1 2 3 5) (-1)) .leaf) 4218 (Rt.fac
   5 9 18 11 1) (.node .leaf 4220 (Rt.fac 5 9 20 11 1) .leaf))) 4234 (Rt.b4 4 1 2 4 5 (-1)) (.node (.node .leaf 4236
   (Rt.fac 6 12 15 9 0) (.node .leaf 4239 (Rt.fac 5 9 18 12 1) .leaf)) 4258 (Rt.at (V.br 1 2 3 5) (-1)) (.node (.node
   .leaf 4260 (Rt.fac 5 9 18 13 1) .leaf) 4300 (Rt.b4 5 1 4 5 3 (-1)) (.node .leaf 4301 (Rt.fac 7 15 17 9 0)
   .leaf)))))) 4303 (Rt.fac 5 9 19 15 1) (.node (.node (.node (.node (.node .leaf 4322 (Rt.fac 8 16 17 9 0) (.node
   .leaf 4323 (Rt.fac 5 9 18 16 1) .leaf)) 4324 (Rt.fac 5 9 19 16 1) (.node (.node .leaf 4325 (Rt.fac 5 9 20 16 1)
   .leaf) 4344 (Rt.fac 5 9 18 17 1) (.node .leaf 4345 (Rt.fac 5 9 19 17 1) .leaf))) 4346 (Rt.fac 5 9 20 17 1) (.node
   (.node .leaf 4366 (Rt.zq 5) (.node .leaf 4367 (Rt.zq 5) .leaf)) 4388 (Rt.zq 5) (.node (.node .leaf 4676 (Rt.b4 4 1
   2 4 6 (-1)) .leaf) 4682 (Rt.fac 5 10 20 12 1) (.node .leaf 4724 (Rt.fac 5 10 20 14 1) .leaf)))) 4763 (Rt.fac 8 16
   17 10 0) (.node (.node (.node .leaf 4765 (Rt.fac 5 10 19 16 1) (.node .leaf 4786 (Rt.fac 5 10 19 17 1) .leaf)) 4787
   (Rt.fac 5 10 20 17 1) (.node (.node .leaf 4829 (Rt.zq 5) .leaf) 5116 (Rt.fac 6 11 12 13 2) (.node .leaf 5118 Rt.zc
   .leaf))) 5119 (Rt.fac 6 11 12 16 2) (.node (.node .leaf 5121 (Rt.fac 6 11 12 18 2) (.node .leaf 5123 (Rt.fac 6 11
   12 20 2) .leaf)) 5140 Rt.zc (.node (.node .leaf 5144 (Rt.b4 8 3 5 6 2 1) .leaf) 5161 (Rt.b4 8 3 5 6 2 (-1)) (.node
   .leaf 5182 (Rt.fac 6 11 15 16 2) .leaf))))) 5183 (Rt.fac 6 11 15 17 2) (.node (.node (.node (.node .leaf 5204
   (Rt.fac 8 16 17 11 0) (.node .leaf 5205 (Rt.b4 6 2 3 4 5 (-1)) .leaf)) 5207 (Rt.fac 8 16 20 11 0) (.node (.node
   .leaf 5581 (Rt.b4 6 2 3 4 5 1) .leaf) 5585 (Rt.b4 5 4 5 6 2 1) (.node .leaf 5602 (Rt.at (V.lv 2 4 6 3 5) 1)
   .leaf))) 5603 (Rt.b4 6 2 3 4 6 1) (.node (.node .leaf 5604 (Rt.b4 5 4 5 6 2 (-1)) (.node .leaf 5606 (Rt.b4 5 4 5 6
   2 1) .leaf)) 5623 (Rt.fac 6 12 15 16 2) (.node (.node .leaf 5624 (Rt.fac 6 12 15 17 2) .leaf) 5625 (Rt.fac 6 12 15
   18 2) (.node .leaf 5626 (Rt.fac 6 12 15 19 2) .leaf)))) 5645 (Rt.fac 8 16 17 12 0) (.node (.node (.node .leaf 5646
   (Rt.b4 6 2 3 4 5 (-1)) (.node .leaf 5647 (Rt.at (V.lv 2 4 6 3 5) (-1)) .leaf)) 5689 (Rt.fac 5 18 19 12 0) (.node
   (.node .leaf 6087 (Rt.b4 6 2 3 4 5 (-1)) .leaf) 6109 (Rt.fac 7 17 19 13 0) (.node .leaf 6110 (Rt.fac 8 17 20 13 0)
   .leaf))) 6527 (Rt.fac 8 16 17 14 0) (.node (.node .leaf 6968 (Rt.fac 7 15 17 16 1) (.node .leaf 6990 (Rt.fac 7 15
   17 18 2) .leaf)) 7432 (Rt.fac 7 17 19 16 0) (.node (.node .leaf 7433 Rt.zc .leaf) 7453 (Rt.fac 5 18 19 16 0) (.node
   .leaf 7916 (Rt.fac 5 19 20 17 0) .leaf)))))))))
/-- Routes for the determinants of three facet normals. -/
def nl : KT Nr :=
  (.node (.node (.node (.node (.node (.node .leaf 23 (Nr.rot 1 0 2 1 3) .leaf) 24 (Nr.rot 0 0 5 3 1) (.node .leaf 25
   (Nr.rot 1 1 2 0 4) (.node .leaf 26 (Nr.rot 0 1 5 4 0) .leaf))) 27 (Nr.rot 2 0 1 5 2) (.node (.node .leaf 28 (Nr.rot
   2 0 1 5 2) .leaf) 29 (Nr.rot 2 0 1 5 2) (.node .leaf 45 (Nr.rot 0 0 3 5 2) (.node .leaf 46 (Nr.rot 1 1 2 0 4)
   .leaf)))) 47 (Nr.rot 2 0 2 3 1) (.node (.node (.node .leaf 48 (Nr.rot 0 2 3 4 0) .leaf) 49 (Nr.rot 2 0 2 3 1)
   (.node .leaf 50 (Nr.rot 2 0 2 3 1) (.node .leaf 67 (Nr.rot 1 1 2 0 4) .leaf))) 68 Nr.atom (.node (.node .leaf 69
   Nr.atom (.node .leaf 70 Nr.atom .leaf)) 71 (Nr.rot 0 3 5 6 0) (.node .leaf 89 (Nr.rot 0 1 4 5 2) (.node .leaf 90
   (Nr.rot 0 2 4 3 1) .leaf))))) 91 (Nr.rot 2 1 2 4 0) (.node (.node (.node (.node .leaf 92 (Nr.rot 2 1 2 4 0) .leaf)
   111 Nr.atom (.node .leaf 112 (Nr.rot 0 4 6 3 1) (.node .leaf 113 (Nr.rot 0 5 6 3 1) .leaf))) 133 (Nr.rot 0 3 4 6 2)
   (.node (.node .leaf 134 Nr.atom .leaf) 155 (Nr.rot 0 3 6 5 4) (.node .leaf 486 (Nr.rot 0 0 3 5 2) (.node .leaf 487
   Nr.atom .leaf)))) 488 (Nr.rot 1 1 5 0 4) (.node (.node (.node .leaf 489 (Nr.rot 0 2 3 4 0) .leaf) 490 Nr.atom
   (.node .leaf 491 Nr.atom (.node .leaf 508 (Nr.rot 2 0 5 3 1) .leaf))) 509 (Nr.rot 1 1 5 0 4) (.node (.node .leaf
   510 (Nr.rot 2 0 5 3 1) (.node .leaf 511 (Nr.rot 2 0 5 3 1) .leaf)) 512 (Nr.rot 0 3 5 6 0) (.node .leaf 530 (Nr.rot
   0 1 4 5 2) (.node .leaf 531 (Nr.rot 0 2 4 3 1) .leaf)))))) 532 Nr.atom (.node (.node (.node (.node (.node .leaf 533
   Nr.atom .leaf) 552 (Nr.rot 2 1 5 4 0) (.node .leaf 553 (Nr.rot 0 4 6 3 1) (.node .leaf 554 (Nr.rot 0 5 6 3 1)
   .leaf))) 574 (Nr.rot 0 3 4 6 2) (.node (.node .leaf 575 Nr.atom .leaf) 596 (Nr.rot 0 3 6 5 4) (.node .leaf 949
   (Nr.rot 2 0 3 5 2) (.node .leaf 950 (Nr.rot 2 0 3 5 2) .leaf)))) 951 (Nr.rot 1 2 3 0 4) (.node (.node (.node .leaf
   952 (Nr.rot 2 0 3 5 2) .leaf) 953 (Nr.rot 0 3 5 6 0) (.node .leaf 971 (Nr.rot 0 1 4 5 2) (.node .leaf 972 (Nr.rot 0
   2 4 3 1) .leaf))) 973 Nr.atom (.node (.node .leaf 974 Nr.atom (.node .leaf 993 (Nr.rot 1 2 3 0 4) .leaf)) 994
   (Nr.rot 0 4 6 3 1) (.node .leaf 995 (Nr.rot 0 5 6 3 1) (.node .leaf 1015 (Nr.rot 0 3 4 6 2) .leaf))))) 1016 (Nr.rot
   2 2 3 4 0) (.node (.node (.node (.node .leaf 1037 (Nr.rot 0 3 6 5 4) .leaf) 1412 (Nr.rot 0 1 4 5 2) (.node .leaf
   1413 (Nr.rot 0 2 4 3 1) (.node .leaf 1414 Nr.atom .leaf))) 1415 (Nr.rot 1 3 5 0 6) (.node (.node .leaf 1434 Nr.atom
   (.node .leaf 1435 (Nr.rot 0 4 6 3 1) .leaf)) 1436 (Nr.rot 0 5 6 3 1) (.node .leaf 1456 (Nr.rot 0 3 4 6 2) (.node
   .leaf 1457 (Nr.rot 1 3 5 0 6) .leaf)))) 1478 (Nr.rot 0 3 6 5 4) (.node (.node (.node .leaf 1875 (Nr.rot 1 2 4 1 3)
   .leaf) 1876 (Nr.rot 0 4 6 3 1) (.node .leaf 1877 (Nr.rot 0 5 6 3 1) (.node .leaf 1897 (Nr.rot 0 3 4 6 2) .leaf)))
   1898 (Nr.rot 2 2 4 3 1) (.node (.node .leaf 1919 (Nr.rot 0 3 6 5 4) (.node .leaf 2338 (Nr.rot 0 3 4 6 2) .leaf))
   2339 (Nr.rot 1 5 6 1 3) (.node .leaf 2360 (Nr.rot 0 3 6 5 4) (.node .leaf 2801 (Nr.rot 0 3 6 5 4) .leaf)))))))
/-- The data of the type. -/
local instance shape : Shape where
  nF := 9
  faces := [[0,1,2],[0,1,5],[0,2,3],[0,3,5],[1,2,4],[1,4,5,6],[2,3,4],[3,4,6],[3,5,6]]
  lines := [(0,3),(0,5),(0,6),(0,7),(0,8),(1,2),(1,4),(1,6),(1,7),(1,8),(2,4),(2,5),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(4,7),(4,8),(5,6),(6,8)]
  oriTab := [((0,0,1,2),-1), ((1,0,1,5),1), ((2,0,2,3),-1), ((3,0,3,5),-1), ((4,1,2,4),1), ((5,1,4,5),1), ((5,1,4,6),1), ((5,1,5,6),-1), ((5,4,5,6),-1), ((6,2,3,4),1), ((7,3,4,6),-1), ((8,3,5,6),1)]
  oriPos := 22693773440549122171753795441700556568797055560421406823683256429238291730524198385100956960256689979033381329944407037684566802940694932710279695711810299261131306140293468771742545530832052405712837433434794856813313308141644460711091238865252841409852524725266834302565385611814465023742287723931290016838064589731772394573838683596914050505244905573320390720214640319566871720530917673814782914721855383966733564221985399739509064645018711263023069587923188505557866947570439220324484592900296788016931421484915509136663979727836321729488209537688374479621603180475321913801554547697418096077502017389441468352716054971694588199142959101106051750719882264222565202999998700485058951295728753552869611280190923941349550392735994782322802751427215344418615280104860730064224723259253031200946564291867043204442088143343690522453528175204754571450576892701209214009102698281450585577833328491539718345988815483164937977856
  oriNeg := 92953695925919329086376519783624165238378507972736110206323652795261600881256028625135404220678379429856205878428727758549132813761256519935662700190303858688242113895282073324937483937528827575911584832172307425074222659050089693856880010917333272088712199996730842766710867724943376228148015097050217369834527513382686569629605251050256638754165302581329424194014028052735663588678964755561120022708293897956194715191489450105880786981315101281282682772380933851731294899179797205611411753059011206140937577008707627858933173949466333745452817220361592953636469234185217162301480693401907960429748673121548927841932424756381992950624499868681214164508496742419569366461024311831291139145541419633553287304282466371378243784163220901603697989758715179443554345867331964554221443768083480532634901775346608311722847509062426601157061948004982154175113014739577469510114671416525673454685395853781540935681916721423973879906816
  quads := [(5,1,6,4,5)]
  tri := tri
  nl := nl
instance : ShapeOK := ⟨by decide +kernel, by decide +kernel⟩
instance : OriTabOK := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
instance : TabOK := ⟨by decide +kernel, by decide +kernel⟩
instance : LinesOK := ⟨by decide +kernel⟩
private theorem ori_B_0_1_2_3 {g : Geo} (hchir : 0 < Bq g 0 1 2 3) :
    0 < (1:ℝ) * Bq g 0 1 2 3 := by
  linarith [hchir]

private theorem ori_O_0_0_1_2 {g : Geo} (hF : FacOK g) (B_0_1_2_3 : 0 < (1:ℝ) * Bq g 0 1 2 3) :
    0 < (-1:ℝ) * Ar g 0 0 1 2 := by
    have e : Bq g 0 1 2 3 = (1:ℝ) * Bq g 0 1 2 3 := by bq_eq
    have := brk_rev hF 0 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_1_2_3])
    linarith

private theorem ori_O_2_0_2_3 {g : Geo} (hF : FacOK g) (B_0_1_2_3 : 0 < (1:ℝ) * Bq g 0 1 2 3) :
    0 < (-1:ℝ) * Ar g 2 0 2 3 := by
    have e : Bq g 0 2 3 1 = (1:ℝ) * Bq g 0 1 2 3 := by bq_eq
    have := brk_rev hF 2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_1_2_3])
    linarith

private theorem ori_B_0_1_2_4 {g : Geo} (hF : FacOK g) (O_0_0_1_2 : 0 < (-1:ℝ) * Ar g 0 0 1 2) :
    0 < (1:ℝ) * Bq g 0 1 2 4 := by
    have e : Bq g 0 1 2 4 = (1:ℝ) * Bq g 0 1 2 4 := by bq_eq
    have := brk_fwd hF 0 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_0_0_1_2
    rw [e] at this
    linarith

private theorem ori_B_0_1_2_5 {g : Geo} (hF : FacOK g) (O_0_0_1_2 : 0 < (-1:ℝ) * Ar g 0 0 1 2) :
    0 < (1:ℝ) * Bq g 0 1 2 5 := by
    have e : Bq g 0 1 2 5 = (1:ℝ) * Bq g 0 1 2 5 := by bq_eq
    have := brk_fwd hF 0 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_0_0_1_2
    rw [e] at this
    linarith

private theorem ori_B_0_1_2_6 {g : Geo} (hF : FacOK g) (O_0_0_1_2 : 0 < (-1:ℝ) * Ar g 0 0 1 2) :
    0 < (1:ℝ) * Bq g 0 1 2 6 := by
    have e : Bq g 0 1 2 6 = (1:ℝ) * Bq g 0 1 2 6 := by bq_eq
    have := brk_fwd hF 0 0 1 2 6 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_0_0_1_2
    rw [e] at this
    linarith

private theorem ori_B_0_2_3_4 {g : Geo} (hF : FacOK g) (O_2_0_2_3 : 0 < (-1:ℝ) * Ar g 2 0 2 3) :
    0 < (1:ℝ) * Bq g 0 2 3 4 := by
    have e : Bq g 0 2 3 4 = (1:ℝ) * Bq g 0 2 3 4 := by bq_eq
    have := brk_fwd hF 2 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_2_0_2_3
    rw [e] at this
    linarith

private theorem ori_B_0_2_3_5 {g : Geo} (hF : FacOK g) (O_2_0_2_3 : 0 < (-1:ℝ) * Ar g 2 0 2 3) :
    0 < (1:ℝ) * Bq g 0 2 3 5 := by
    have e : Bq g 0 2 3 5 = (1:ℝ) * Bq g 0 2 3 5 := by bq_eq
    have := brk_fwd hF 2 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_2_0_2_3
    rw [e] at this
    linarith

private theorem ori_B_0_2_3_6 {g : Geo} (hF : FacOK g) (O_2_0_2_3 : 0 < (-1:ℝ) * Ar g 2 0 2 3) :
    0 < (1:ℝ) * Bq g 0 2 3 6 := by
    have e : Bq g 0 2 3 6 = (1:ℝ) * Bq g 0 2 3 6 := by bq_eq
    have := brk_fwd hF 2 0 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_2_0_2_3
    rw [e] at this
    linarith

private theorem ori_O_1_0_1_5 {g : Geo} (hF : FacOK g) (B_0_1_2_5 : 0 < (1:ℝ) * Bq g 0 1 2 5) :
    0 < (1:ℝ) * Ar g 1 0 1 5 := by
    have e : Bq g 0 1 5 2 = (-1:ℝ) * Bq g 0 1 2 5 := by bq_eq
    have := brk_rev hF 1 0 1 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_1_2_5])
    linarith

private theorem ori_O_3_0_3_5 {g : Geo} (hF : FacOK g) (B_0_2_3_5 : 0 < (1:ℝ) * Bq g 0 2 3 5) :
    0 < (-1:ℝ) * Ar g 3 0 3 5 := by
    have e : Bq g 0 3 5 2 = (1:ℝ) * Bq g 0 2 3 5 := by bq_eq
    have := brk_rev hF 3 0 3 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_2_3_5])
    linarith

private theorem ori_O_4_1_2_4 {g : Geo} (hF : FacOK g) (B_0_1_2_4 : 0 < (1:ℝ) * Bq g 0 1 2 4) :
    0 < (1:ℝ) * Ar g 4 1 2 4 := by
    have e : Bq g 1 2 4 0 = (-1:ℝ) * Bq g 0 1 2 4 := by bq_eq
    have := brk_rev hF 4 1 2 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_1_2_4])
    linarith

private theorem ori_O_6_2_3_4 {g : Geo} (hF : FacOK g) (B_0_2_3_4 : 0 < (1:ℝ) * Bq g 0 2 3 4) :
    0 < (1:ℝ) * Ar g 6 2 3 4 := by
    have e : Bq g 2 3 4 0 = (-1:ℝ) * Bq g 0 2 3 4 := by bq_eq
    have := brk_rev hF 6 2 3 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_2_3_4])
    linarith

private theorem ori_B_0_1_3_5 {g : Geo} (hF : FacOK g) (O_1_0_1_5 : 0 < (1:ℝ) * Ar g 1 0 1 5) :
    0 < (1:ℝ) * Bq g 0 1 3 5 := by
    have e : Bq g 0 1 5 3 = (-1:ℝ) * Bq g 0 1 3 5 := by bq_eq
    have := brk_fwd hF 1 0 1 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_1_0_1_5
    rw [e] at this
    linarith

private theorem ori_B_0_1_4_5 {g : Geo} (hF : FacOK g) (O_1_0_1_5 : 0 < (1:ℝ) * Ar g 1 0 1 5) :
    0 < (1:ℝ) * Bq g 0 1 4 5 := by
    have e : Bq g 0 1 5 4 = (-1:ℝ) * Bq g 0 1 4 5 := by bq_eq
    have := brk_fwd hF 1 0 1 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_1_0_1_5
    rw [e] at this
    linarith

private theorem ori_B_0_1_5_6 {g : Geo} (hF : FacOK g) (O_1_0_1_5 : 0 < (1:ℝ) * Ar g 1 0 1 5) :
    0 < (-1:ℝ) * Bq g 0 1 5 6 := by
    have e : Bq g 0 1 5 6 = (1:ℝ) * Bq g 0 1 5 6 := by bq_eq
    have := brk_fwd hF 1 0 1 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_1_0_1_5
    rw [e] at this
    linarith

private theorem ori_B_0_3_4_5 {g : Geo} (hF : FacOK g) (O_3_0_3_5 : 0 < (-1:ℝ) * Ar g 3 0 3 5) :
    0 < (-1:ℝ) * Bq g 0 3 4 5 := by
    have e : Bq g 0 3 5 4 = (-1:ℝ) * Bq g 0 3 4 5 := by bq_eq
    have := brk_fwd hF 3 0 3 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_3_0_3_5
    rw [e] at this
    linarith

private theorem ori_B_0_3_5_6 {g : Geo} (hF : FacOK g) (O_3_0_3_5 : 0 < (-1:ℝ) * Ar g 3 0 3 5) :
    0 < (1:ℝ) * Bq g 0 3 5 6 := by
    have e : Bq g 0 3 5 6 = (1:ℝ) * Bq g 0 3 5 6 := by bq_eq
    have := brk_fwd hF 3 0 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_3_0_3_5
    rw [e] at this
    linarith

private theorem ori_B_1_2_3_4 {g : Geo} (hF : FacOK g) (O_4_1_2_4 : 0 < (1:ℝ) * Ar g 4 1 2 4) :
    0 < (1:ℝ) * Bq g 1 2 3 4 := by
    have e : Bq g 1 2 4 3 = (-1:ℝ) * Bq g 1 2 3 4 := by bq_eq
    have := brk_fwd hF 4 1 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_4_1_2_4
    rw [e] at this
    linarith

private theorem ori_B_1_2_4_5 {g : Geo} (hF : FacOK g) (O_4_1_2_4 : 0 < (1:ℝ) * Ar g 4 1 2 4) :
    0 < (-1:ℝ) * Bq g 1 2 4 5 := by
    have e : Bq g 1 2 4 5 = (1:ℝ) * Bq g 1 2 4 5 := by bq_eq
    have := brk_fwd hF 4 1 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_4_1_2_4
    rw [e] at this
    linarith

private theorem ori_B_1_2_4_6 {g : Geo} (hF : FacOK g) (O_4_1_2_4 : 0 < (1:ℝ) * Ar g 4 1 2 4) :
    0 < (-1:ℝ) * Bq g 1 2 4 6 := by
    have e : Bq g 1 2 4 6 = (1:ℝ) * Bq g 1 2 4 6 := by bq_eq
    have := brk_fwd hF 4 1 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_4_1_2_4
    rw [e] at this
    linarith

private theorem ori_B_2_3_4_5 {g : Geo} (hF : FacOK g) (O_6_2_3_4 : 0 < (1:ℝ) * Ar g 6 2 3 4) :
    0 < (-1:ℝ) * Bq g 2 3 4 5 := by
    have e : Bq g 2 3 4 5 = (1:ℝ) * Bq g 2 3 4 5 := by bq_eq
    have := brk_fwd hF 6 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_6_2_3_4
    rw [e] at this
    linarith

private theorem ori_B_2_3_4_6 {g : Geo} (hF : FacOK g) (O_6_2_3_4 : 0 < (1:ℝ) * Ar g 6 2 3 4) :
    0 < (-1:ℝ) * Bq g 2 3 4 6 := by
    have e : Bq g 2 3 4 6 = (1:ℝ) * Bq g 2 3 4 6 := by bq_eq
    have := brk_fwd hF 6 2 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_6_2_3_4
    rw [e] at this
    linarith

private theorem ori_O_5_1_4_5 {g : Geo} (hF : FacOK g) (B_0_1_4_5 : 0 < (1:ℝ) * Bq g 0 1 4 5) :
    0 < (1:ℝ) * Ar g 5 1 4 5 := by
    have e : Bq g 1 4 5 0 = (-1:ℝ) * Bq g 0 1 4 5 := by bq_eq
    have := brk_rev hF 5 1 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_1_4_5])
    linarith

private theorem ori_O_5_1_4_6 {g : Geo} (hF : FacOK g) (B_1_2_4_6 : 0 < (-1:ℝ) * Bq g 1 2 4 6) :
    0 < (1:ℝ) * Ar g 5 1 4 6 := by
    have e : Bq g 1 4 6 2 = (1:ℝ) * Bq g 1 2 4 6 := by bq_eq
    have := brk_rev hF 5 1 4 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_1_2_4_6])
    linarith

private theorem ori_O_5_1_5_6 {g : Geo} (hF : FacOK g) (B_0_1_5_6 : 0 < (-1:ℝ) * Bq g 0 1 5 6) :
    0 < (-1:ℝ) * Ar g 5 1 5 6 := by
    have e : Bq g 1 5 6 0 = (-1:ℝ) * Bq g 0 1 5 6 := by bq_eq
    have := brk_rev hF 5 1 5 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_1_5_6])
    linarith

private theorem ori_O_7_3_4_6 {g : Geo} (hF : FacOK g) (B_2_3_4_6 : 0 < (-1:ℝ) * Bq g 2 3 4 6) :
    0 < (-1:ℝ) * Ar g 7 3 4 6 := by
    have e : Bq g 3 4 6 2 = (-1:ℝ) * Bq g 2 3 4 6 := by bq_eq
    have := brk_rev hF 7 3 4 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_2_3_4_6])
    linarith

private theorem ori_O_8_3_5_6 {g : Geo} (hF : FacOK g) (B_0_3_5_6 : 0 < (1:ℝ) * Bq g 0 3 5 6) :
    0 < (1:ℝ) * Ar g 8 3 5 6 := by
    have e : Bq g 3 5 6 0 = (-1:ℝ) * Bq g 0 3 5 6 := by bq_eq
    have := brk_rev hF 8 3 5 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_3_5_6])
    linarith

private theorem ori_B_1_3_4_5 {g : Geo} (hF : FacOK g) (O_5_1_4_5 : 0 < (1:ℝ) * Ar g 5 1 4 5) :
    0 < (-1:ℝ) * Bq g 1 3 4 5 := by
    have e : Bq g 1 4 5 3 = (1:ℝ) * Bq g 1 3 4 5 := by bq_eq
    have := brk_fwd hF 5 1 4 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_5_1_4_5
    rw [e] at this
    linarith

private theorem ori_B_0_1_4_6 {g : Geo} (hF : FacOK g) (O_5_1_4_6 : 0 < (1:ℝ) * Ar g 5 1 4 6) :
    0 < (1:ℝ) * Bq g 0 1 4 6 := by
    have e : Bq g 1 4 6 0 = (-1:ℝ) * Bq g 0 1 4 6 := by bq_eq
    have := brk_fwd hF 5 1 4 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_5_1_4_6
    rw [e] at this
    linarith

private theorem ori_B_1_3_4_6 {g : Geo} (hF : FacOK g) (O_5_1_4_6 : 0 < (1:ℝ) * Ar g 5 1 4 6) :
    0 < (-1:ℝ) * Bq g 1 3 4 6 := by
    have e : Bq g 1 4 6 3 = (1:ℝ) * Bq g 1 3 4 6 := by bq_eq
    have := brk_fwd hF 5 1 4 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_5_1_4_6
    rw [e] at this
    linarith

private theorem ori_B_1_2_5_6 {g : Geo} (hF : FacOK g) (O_5_1_5_6 : 0 < (-1:ℝ) * Ar g 5 1 5 6) :
    0 < (1:ℝ) * Bq g 1 2 5 6 := by
    have e : Bq g 1 5 6 2 = (1:ℝ) * Bq g 1 2 5 6 := by bq_eq
    have := brk_fwd hF 5 1 5 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_5_1_5_6
    rw [e] at this
    linarith

private theorem ori_B_1_3_5_6 {g : Geo} (hF : FacOK g) (O_5_1_5_6 : 0 < (-1:ℝ) * Ar g 5 1 5 6) :
    0 < (1:ℝ) * Bq g 1 3 5 6 := by
    have e : Bq g 1 5 6 3 = (1:ℝ) * Bq g 1 3 5 6 := by bq_eq
    have := brk_fwd hF 5 1 5 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_5_1_5_6
    rw [e] at this
    linarith

private theorem ori_B_0_3_4_6 {g : Geo} (hF : FacOK g) (O_7_3_4_6 : 0 < (-1:ℝ) * Ar g 7 3 4 6) :
    0 < (-1:ℝ) * Bq g 0 3 4 6 := by
    have e : Bq g 3 4 6 0 = (-1:ℝ) * Bq g 0 3 4 6 := by bq_eq
    have := brk_fwd hF 7 3 4 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_7_3_4_6
    rw [e] at this
    linarith

private theorem ori_B_3_4_5_6 {g : Geo} (hF : FacOK g) (O_7_3_4_6 : 0 < (-1:ℝ) * Ar g 7 3 4 6) :
    0 < (-1:ℝ) * Bq g 3 4 5 6 := by
    have e : Bq g 3 4 6 5 = (-1:ℝ) * Bq g 3 4 5 6 := by bq_eq
    have := brk_fwd hF 7 3 4 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_7_3_4_6
    rw [e] at this
    linarith

private theorem ori_B_2_3_5_6 {g : Geo} (hF : FacOK g) (O_8_3_5_6 : 0 < (1:ℝ) * Ar g 8 3 5 6) :
    0 < (1:ℝ) * Bq g 2 3 5 6 := by
    have e : Bq g 3 5 6 2 = (-1:ℝ) * Bq g 2 3 5 6 := by bq_eq
    have := brk_fwd hF 8 3 5 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_8_3_5_6
    rw [e] at this
    linarith

private theorem ori_O_5_4_5_6 {g : Geo} (hF : FacOK g) (B_3_4_5_6 : 0 < (-1:ℝ) * Bq g 3 4 5 6) :
    0 < (-1:ℝ) * Ar g 5 4 5 6 := by
    have e : Bq g 4 5 6 3 = (-1:ℝ) * Bq g 3 4 5 6 := by bq_eq
    have := brk_rev hF 5 4 5 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_3_4_5_6])
    linarith

private theorem ori_B_0_4_5_6 {g : Geo} (hF : FacOK g) (O_5_4_5_6 : 0 < (-1:ℝ) * Ar g 5 4 5 6) :
    0 < (-1:ℝ) * Bq g 0 4 5 6 := by
    have e : Bq g 4 5 6 0 = (-1:ℝ) * Bq g 0 4 5 6 := by bq_eq
    have := brk_fwd hF 5 4 5 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_5_4_5_6
    rw [e] at this
    linarith

private theorem ori_B_2_4_5_6 {g : Geo} (hF : FacOK g) (O_5_4_5_6 : 0 < (-1:ℝ) * Ar g 5 4 5 6) :
    0 < (-1:ℝ) * Bq g 2 4 5 6 := by
    have e : Bq g 4 5 6 2 = (-1:ℝ) * Bq g 2 4 5 6 := by bq_eq
    have := brk_fwd hF 5 4 5 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_5_4_5_6
    rw [e] at this
    linarith

set_option maxHeartbeats 0 in
/-- **The orientation chain**: the chirality `0 < Bq g 0 1 2 3` forces all 12 orientations. -/
theorem oriOK_of_chir {g : Geo} (hF : FacOK g) (hchir : 0 < Bq g 0 1 2 3) : OriOK g := by
  have B_0_1_2_3 : 0 < (1:ℝ) * Bq g 0 1 2 3 :=
    ori_B_0_1_2_3 hchir
  have O_0_0_1_2 : 0 < (-1:ℝ) * Ar g 0 0 1 2 :=
    ori_O_0_0_1_2 hF B_0_1_2_3
  have O_2_0_2_3 : 0 < (-1:ℝ) * Ar g 2 0 2 3 :=
    ori_O_2_0_2_3 hF B_0_1_2_3
  have B_0_1_2_4 : 0 < (1:ℝ) * Bq g 0 1 2 4 :=
    ori_B_0_1_2_4 hF O_0_0_1_2
  have B_0_1_2_5 : 0 < (1:ℝ) * Bq g 0 1 2 5 :=
    ori_B_0_1_2_5 hF O_0_0_1_2
  have B_0_1_2_6 : 0 < (1:ℝ) * Bq g 0 1 2 6 :=
    ori_B_0_1_2_6 hF O_0_0_1_2
  have B_0_2_3_4 : 0 < (1:ℝ) * Bq g 0 2 3 4 :=
    ori_B_0_2_3_4 hF O_2_0_2_3
  have B_0_2_3_5 : 0 < (1:ℝ) * Bq g 0 2 3 5 :=
    ori_B_0_2_3_5 hF O_2_0_2_3
  have B_0_2_3_6 : 0 < (1:ℝ) * Bq g 0 2 3 6 :=
    ori_B_0_2_3_6 hF O_2_0_2_3
  have O_1_0_1_5 : 0 < (1:ℝ) * Ar g 1 0 1 5 :=
    ori_O_1_0_1_5 hF B_0_1_2_5
  have O_3_0_3_5 : 0 < (-1:ℝ) * Ar g 3 0 3 5 :=
    ori_O_3_0_3_5 hF B_0_2_3_5
  have O_4_1_2_4 : 0 < (1:ℝ) * Ar g 4 1 2 4 :=
    ori_O_4_1_2_4 hF B_0_1_2_4
  have O_6_2_3_4 : 0 < (1:ℝ) * Ar g 6 2 3 4 :=
    ori_O_6_2_3_4 hF B_0_2_3_4
  have B_0_1_3_5 : 0 < (1:ℝ) * Bq g 0 1 3 5 :=
    ori_B_0_1_3_5 hF O_1_0_1_5
  have B_0_1_4_5 : 0 < (1:ℝ) * Bq g 0 1 4 5 :=
    ori_B_0_1_4_5 hF O_1_0_1_5
  have B_0_1_5_6 : 0 < (-1:ℝ) * Bq g 0 1 5 6 :=
    ori_B_0_1_5_6 hF O_1_0_1_5
  have B_0_3_4_5 : 0 < (-1:ℝ) * Bq g 0 3 4 5 :=
    ori_B_0_3_4_5 hF O_3_0_3_5
  have B_0_3_5_6 : 0 < (1:ℝ) * Bq g 0 3 5 6 :=
    ori_B_0_3_5_6 hF O_3_0_3_5
  have B_1_2_3_4 : 0 < (1:ℝ) * Bq g 1 2 3 4 :=
    ori_B_1_2_3_4 hF O_4_1_2_4
  have B_1_2_4_5 : 0 < (-1:ℝ) * Bq g 1 2 4 5 :=
    ori_B_1_2_4_5 hF O_4_1_2_4
  have B_1_2_4_6 : 0 < (-1:ℝ) * Bq g 1 2 4 6 :=
    ori_B_1_2_4_6 hF O_4_1_2_4
  have B_2_3_4_5 : 0 < (-1:ℝ) * Bq g 2 3 4 5 :=
    ori_B_2_3_4_5 hF O_6_2_3_4
  have B_2_3_4_6 : 0 < (-1:ℝ) * Bq g 2 3 4 6 :=
    ori_B_2_3_4_6 hF O_6_2_3_4
  have O_5_1_4_5 : 0 < (1:ℝ) * Ar g 5 1 4 5 :=
    ori_O_5_1_4_5 hF B_0_1_4_5
  have O_5_1_4_6 : 0 < (1:ℝ) * Ar g 5 1 4 6 :=
    ori_O_5_1_4_6 hF B_1_2_4_6
  have O_5_1_5_6 : 0 < (-1:ℝ) * Ar g 5 1 5 6 :=
    ori_O_5_1_5_6 hF B_0_1_5_6
  have O_7_3_4_6 : 0 < (-1:ℝ) * Ar g 7 3 4 6 :=
    ori_O_7_3_4_6 hF B_2_3_4_6
  have O_8_3_5_6 : 0 < (1:ℝ) * Ar g 8 3 5 6 :=
    ori_O_8_3_5_6 hF B_0_3_5_6
  have B_1_3_4_5 : 0 < (-1:ℝ) * Bq g 1 3 4 5 :=
    ori_B_1_3_4_5 hF O_5_1_4_5
  have B_0_1_4_6 : 0 < (1:ℝ) * Bq g 0 1 4 6 :=
    ori_B_0_1_4_6 hF O_5_1_4_6
  have B_1_3_4_6 : 0 < (-1:ℝ) * Bq g 1 3 4 6 :=
    ori_B_1_3_4_6 hF O_5_1_4_6
  have B_1_2_5_6 : 0 < (1:ℝ) * Bq g 1 2 5 6 :=
    ori_B_1_2_5_6 hF O_5_1_5_6
  have B_1_3_5_6 : 0 < (1:ℝ) * Bq g 1 3 5 6 :=
    ori_B_1_3_5_6 hF O_5_1_5_6
  have B_0_3_4_6 : 0 < (-1:ℝ) * Bq g 0 3 4 6 :=
    ori_B_0_3_4_6 hF O_7_3_4_6
  have B_3_4_5_6 : 0 < (-1:ℝ) * Bq g 3 4 5 6 :=
    ori_B_3_4_5_6 hF O_7_3_4_6
  have B_2_3_5_6 : 0 < (1:ℝ) * Bq g 2 3 5 6 :=
    ori_B_2_3_5_6 hF O_8_3_5_6
  have O_5_4_5_6 : 0 < (-1:ℝ) * Ar g 5 4 5 6 :=
    ori_O_5_4_5_6 hF B_3_4_5_6
  have B_0_4_5_6 : 0 < (-1:ℝ) * Bq g 0 4 5 6 :=
    ori_B_0_4_5_6 hF O_5_4_5_6
  have B_2_4_5_6 : 0 < (-1:ℝ) * Bq g 2 4 5 6 :=
    ori_B_2_4_5_6 hF O_5_4_5_6
  intro e he
  simp only [Shape.oriTab, shape, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine perms6_sound g _ _ _ _ _ ?_ <;> push_cast <;> assumption

end Minimality.H29.SAT
