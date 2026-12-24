-- Generated; do not edit by hand.
module
public import Minimality.SignSAT.Rows
/-!
# Type 02: the data for the shared sign-matrix SAT bridge (`Minimality.SignSAT`)

`shape`: facets A = 012, B = 0134, C = 0235, D = 1246, E = 256, F = 3456,
line views, orientations, quadrilaterals and the two route tables; then the four checks of the data, each by the kernel.

`shape` is a local instance here; the other files of this type switch it on with
`attribute [local instance] shape`.
-/

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false
namespace Minimality.H02.SAT
open Minimality.H29.SAT Minimality.SATTree Minimality.SignSAT

/-- Routes for the determinants of three differences. -/
def tri : KT Rt :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf 23 (Rt.fac 0 0 1 2 2) .leaf) 24 (Rt.fac 0 0 1
  3 2) .leaf) 25 (Rt.fac 0 0 1 4 2) (.node .leaf 26 (Rt.fac 0 0 1 5 2) .leaf)) 27 Rt.zc (.node (.node .leaf 28
  (Rt.fac 0 0 1 7 2) .leaf) 29 (Rt.fac 0 0 1 8 2) (.node .leaf 34 (Rt.fac 0 0 1 13 2) .leaf))) 36 (Rt.fac 0 0 1 15
  2) (.node (.node (.node (.node .leaf 37 (Rt.fac 0 0 1 16 2) .leaf) 38 (Rt.fac 0 0 1 17 2) .leaf) 40 (Rt.fac 0 0 1
  19 2) (.node .leaf 45 (Rt.zq 1) .leaf)) 46 (Rt.fac 1 0 2 4 2) (.node (.node .leaf 49 Rt.zc .leaf) 50 (Rt.zq 1)
  (.node .leaf 51 (Rt.fac 1 0 2 9 2) .leaf)))) 52 (Rt.fac 1 0 2 10 2) (.node (.node (.node (.node (.node .leaf 53
  (Rt.fac 1 0 2 11 2) .leaf) 55 (Rt.fac 1 0 2 13 2) .leaf) 57 (Rt.zq 1) (.node .leaf 58 (Rt.fac 1 0 2 16 2) .leaf))
  59 (Rt.fac 1 0 2 17 2) (.node (.node .leaf 60 (Rt.fac 1 0 2 18 2) .leaf) 61 (Rt.fac 1 0 2 19 2) (.node .leaf 62
  (Rt.fac 1 0 2 20 2) .leaf))) 67 (Rt.fac 1 0 3 4 2) (.node (.node (.node .leaf 69 (Rt.fac 0 0 6 3 1) .leaf) 70
  (Rt.zq 1) (.node .leaf 82 (Rt.fac 1 0 3 19 2) .leaf)) 97 (Rt.fac 2 4 13 0 0) (.node (.node .leaf 99 (Rt.fac 1 0 15
  4 1) .leaf) 100 (Rt.fac 2 4 16 0 0) (.node .leaf 103 (Rt.at (V.lv 0 1 5 4 6) 1) .leaf))))) 113 (Rt.fac 1 0 8 5 1)
  (.node (.node (.node (.node (.node (.node .leaf 133 (Rt.fac 0 0 6 7 2) .leaf) 134 (Rt.fac 0 0 6 8 2) .leaf) 136
  (Rt.fac 0 0 6 10 2) (.node .leaf 138 (Rt.fac 0 0 6 12 2) .leaf)) 140 (Rt.fac 0 0 6 14 2) (.node (.node .leaf 141
  (Rt.fac 0 0 6 15 2) .leaf) 143 (Rt.fac 0 0 6 17 2) (.node .leaf 145 (Rt.fac 0 0 6 19 2) .leaf))) 155 (Rt.zq 1)
  (.node (.node (.node .leaf 157 (Rt.fac 1 0 7 10 2) .leaf) 160 (Rt.fac 1 0 7 13 2) (.node .leaf 162 (Rt.zq 1)
  .leaf)) 166 (Rt.fac 1 0 7 19 2) (.node (.node .leaf 177 (Rt.fac 1 0 8 9 2) .leaf) 178 (Rt.fac 1 0 8 10 2) (.node
  .leaf 180 (Rt.fac 1 0 8 12 2) .leaf)))) 181 (Rt.fac 1 0 8 13 2) (.node (.node (.node (.node (.node .leaf 182
  (Rt.fac 1 0 8 14 2) .leaf) 183 (Rt.zq 1) .leaf) 184 (Rt.fac 1 0 8 16 2) (.node .leaf 187 (Rt.fac 1 0 8 19 2)
  .leaf)) 200 (Rt.at (V.lv 0 1 5 2 3) 1) (.node (.node .leaf 202 (Rt.b4 0 0 1 2 5 (-1)) .leaf) 222 (Rt.fac 3 10 12 0
  0) (.node .leaf 224 (Rt.fac 3 10 14 0 0) .leaf))) 227 (Rt.b4 1 0 1 3 6 (-1)) (.node (.node (.node .leaf 229
  (Rt.fac 3 10 19 0 0) .leaf) 247 (Rt.fac 2 11 16 0 0) (.node .leaf 265 (Rt.at (V.lv 2 4 5 0 1) 1) .leaf)) 266
  (Rt.fac 3 12 14 0 0) (.node (.node .leaf 271 (Rt.fac 3 12 19 0 0) .leaf) 289 (Rt.fac 2 13 16 0 0) (.node .leaf 291
  (Rt.at (V.lv 2 4 5 0 1) 1) .leaf)))))) 293 (Rt.fac 4 13 20 0 0) (.node (.node (.node (.node (.node (.node (.node
  .leaf 313 (Rt.fac 3 14 19 0 0) .leaf) 332 (Rt.fac 1 0 15 17 2) .leaf) 355 (Rt.fac 5 16 19 0 0) (.node .leaf 376
  (Rt.fac 5 17 19 0 0) .leaf)) 486 (Rt.fac 1 2 3 1 0) (.node (.node .leaf 487 (Rt.zq 2) .leaf) 488 (Rt.fac 2 1 2 5
  2) (.node .leaf 490 (Rt.fac 1 2 7 1 0) .leaf))) 491 (Rt.fac 1 2 8 1 0) (.node (.node (.node .leaf 496 (Rt.zq 2)
  .leaf) 497 (Rt.fac 2 1 2 14 2) (.node .leaf 498 (Rt.fac 1 2 15 1 0) .leaf)) 499 (Rt.zq 2) (.node (.node .leaf 508
  (Rt.fac 2 1 4 3 1) .leaf) 511 (Rt.fac 1 3 7 1 0) (.node .leaf 512 (Rt.fac 1 3 8 1 0) .leaf)))) 518 (Rt.b4 3 2 4 6
  0 1) (.node (.node (.node (.node (.node .leaf 519 (Rt.fac 1 3 15 1 0) .leaf) 523 (Rt.b4 3 2 4 6 0 1) .leaf) 538
  Rt.zc (.node .leaf 541 (Rt.zq 2) .leaf)) 544 (Rt.fac 2 1 4 19 2) (.node (.node .leaf 554 (Rt.at (V.lv 0 2 6 1 4)
  1) .leaf) 559 (Rt.fac 2 1 13 5 1) (.node .leaf 560 Rt.zc .leaf))) 584 (Rt.fac 0 1 6 17 2) (.node (.node (.node
  .leaf 596 (Rt.fac 1 7 8 1 0) .leaf) 603 (Rt.fac 1 7 15 1 0) (.node .leaf 620 (Rt.fac 2 1 11 8 1) .leaf)) 623
  (Rt.fac 3 8 14 1 0) (.node (.node .leaf 624 (Rt.fac 1 8 15 1 0) .leaf) 625 (Rt.fac 2 1 16 8 1) (.node .leaf 628
  (Rt.fac 3 8 19 1 0) .leaf))))) 662 (Rt.fac 2 1 11 10 1) (.node (.node (.node (.node (.node (.node .leaf 663
  (Rt.fac 3 10 12 1 0) .leaf) 684 (Rt.fac 2 1 11 12 2) .leaf) 691 (Rt.fac 2 1 11 19 2) (.node .leaf 730 (Rt.zq 2)
  .leaf)) 733 (Rt.fac 2 1 13 19 2) (.node (.node .leaf 773 (Rt.fac 5 15 17 1 0) .leaf) 775 (Rt.fac 5 15 19 1 0)
  (.node .leaf 817 (Rt.fac 5 17 19 1 0) .leaf))) 949 (Rt.fac 1 2 3 4 2) (.node (.node (.node .leaf 952 (Rt.zq 1)
  .leaf) 958 (Rt.fac 1 2 3 13 2) (.node .leaf 959 (Rt.fac 1 2 3 14 2) .leaf)) 963 (Rt.fac 1 2 3 18 2) (.node (.node
  .leaf 971 (Rt.fac 2 2 4 5 2) .leaf) 979 (Rt.zq 2) (.node .leaf 981 (Rt.fac 1 2 15 4 1) .leaf)))) 983 (Rt.fac 2 2 4
  17 2) (.node (.node (.node (.node (.node .leaf 1000 (Rt.fac 2 2 13 5 1) .leaf) 1002 (Rt.fac 1 2 15 5 1) .leaf)
  1003 (Rt.fac 2 2 16 5 1) (.node .leaf 1006 (Rt.b4 1 0 3 4 6 (-1)) .leaf)) 1020 (Rt.fac 3 6 12 2 0) (.node (.node
  .leaf 1024 (Rt.fac 2 2 16 6 1) .leaf) 1042 (Rt.fac 1 2 7 13 2) (.node .leaf 1043 (Rt.fac 1 2 7 14 2) .leaf))) 1044
  (Rt.zq 1) (.node (.node (.node .leaf 1048 (Rt.fac 1 2 7 19 2) .leaf) 1063 (Rt.fac 1 2 8 13 2) (.node .leaf 1065
  (Rt.zq 1) .leaf)) 1082 (Rt.fac 2 2 11 9 1) (.node (.node .leaf 1086 (Rt.fac 1 2 15 9 1) .leaf) 1087 (Rt.fac 2 2 16
  9 1) (.node .leaf 1109 (Rt.b4 1 0 1 3 6 (-1)) .leaf))))))) 1127 (Rt.fac 2 2 11 14 2) (.node (.node (.node (.node
  (.node (.node (.node (.node .leaf 1128 (Rt.fac 1 2 15 11 1) .leaf) 1129 (Rt.zq 2) .leaf) 1149 (Rt.fac 1 2 15 12 1)
  (.node .leaf 1150 (Rt.fac 2 2 16 12 1) .leaf)) 1153 (Rt.fac 3 12 19 2 0) (.node (.node .leaf 1170 (Rt.fac 1 2 15
  13 1) .leaf) 1171 (Rt.zq 2) (.node .leaf 1173 (Rt.fac 2 2 13 18 2) .leaf))) 1175 (Rt.fac 2 2 13 20 2) (.node
  (.node (.node .leaf 1191 (Rt.fac 1 2 15 14 1) .leaf) 1195 (Rt.fac 3 14 19 2 0) (.node .leaf 1213 (Rt.fac 1 2 15 16
  2) .leaf)) 1214 (Rt.fac 1 2 15 17 2) (.node (.node .leaf 1215 (Rt.fac 1 2 15 18 2) .leaf) 1216 (Rt.fac 1 2 15 19
  2) (.node .leaf 1217 (Rt.fac 1 2 15 20 2) .leaf)))) 1235 (Rt.fac 2 2 16 17 2) (.node (.node (.node (.node (.node
  .leaf 1236 (Rt.fac 2 2 16 18 2) .leaf) 1237 (Rt.fac 2 2 16 19 2) .leaf) 1238 (Rt.fac 2 2 16 20 2) (.node .leaf
  1257 (Rt.fac 5 17 18 2 0) .leaf)) 1258 (Rt.fac 5 17 19 2 0) (.node (.node .leaf 1259 (Rt.fac 5 17 20 2 0) .leaf)
  1279 (Rt.fac 5 18 19 2 0) (.node .leaf 1280 (Rt.fac 5 18 20 2 0) .leaf))) 1301 (Rt.fac 5 19 20 2 0) (.node (.node
  (.node .leaf 1426 (Rt.b4 5 4 5 6 0 1) .leaf) 1468 (Rt.fac 3 6 19 3 0) (.node .leaf 1506 (Rt.zq 1) .leaf)) 1614
  (Rt.b4 2 0 2 5 4 1) (.node (.node .leaf 1882 (Rt.fac 2 4 13 5 1) .leaf) 1969 (Rt.fac 2 4 16 9 1) (.node .leaf 1972
  (Rt.at (V.lv 0 1 5 4 6) 1) .leaf))))) 1989 (Rt.at (V.mv 4 10 15) 1) (.node (.node (.node (.node (.node (.node
  .leaf 1990 (Rt.fac 2 4 16 10 1) .leaf) 2052 (Rt.fac 2 4 13 15 2) .leaf) 2053 (Rt.zq 2) (.node .leaf 2056 (Rt.fac 2
  4 13 19 2) .leaf)) 2057 (Rt.fac 2 4 13 20 2) (.node (.node .leaf 2095 (Rt.fac 2 4 16 15 1) .leaf) 2096 (Rt.fac 5
  15 17 4 0) (.node .leaf 2098 (Rt.fac 5 15 19 4 0) .leaf))) 2099 (Rt.fac 5 15 20 4 0) (.node (.node (.node .leaf
  2119 (Rt.fac 2 4 16 19 2) .leaf) 2183 (Rt.fac 5 19 20 4 0) (.node .leaf 2387 (Rt.fac 3 8 14 5 0) .leaf)) 2494
  (Rt.fac 2 13 16 5 0) (.node (.node .leaf 2518 (Rt.fac 3 14 19 5 0) .leaf) 2519 (Rt.fac 4 14 20 5 0) (.node .leaf
  2539 (Rt.fac 5 15 19 5 0) .leaf)))) 2560 (Rt.fac 5 16 19 5 0) (.node (.node (.node (.node (.node .leaf 2624
  (Rt.fac 5 19 20 5 0) .leaf) 2803 (Rt.fac 3 6 10 7 1) .leaf) 2812 (Rt.fac 3 6 19 7 1) (.node .leaf 2823 (Rt.fac 3 6
  8 9 2) .leaf)) 2824 (Rt.zq 3) (.node (.node .leaf 2826 Rt.zc .leaf) 2828 (Rt.zq 3) (.node .leaf 2830 (Rt.fac 3 6 8
  16 2) .leaf))) 2833 (Rt.zq 3) (.node (.node (.node .leaf 2851 (Rt.b4 2 2 3 5 1 1) .leaf) 2911 (Rt.fac 3 6 12 13 2)
  (.node .leaf 2912 (Rt.zq 3) .leaf)) 2914 (Rt.fac 3 6 12 16 2) (.node (.node .leaf 2935 (Rt.fac 2 13 16 6 0) .leaf)
  2978 (Rt.fac 5 15 17 6 0) (.node .leaf 3022 (Rt.fac 3 6 19 17 1) .leaf)))))) 3268 (Rt.fac 1 7 8 13 2) (.node
  (.node (.node (.node (.node (.node (.node .leaf 3375 (Rt.fac 1 7 15 13 1) .leaf) 3376 (Rt.fac 2 13 16 7 0) .leaf)
  3380 (Rt.fac 4 13 20 7 0) (.node .leaf 3400 (Rt.fac 3 14 19 7 0) .leaf)) 3443 (Rt.fac 5 16 20 7 0) (.node (.node
  .leaf 3730 (Rt.b4 3 1 2 4 5 1) .leaf) 3732 (Rt.fac 1 8 15 9 1) (.node .leaf 3733 (Rt.b4 1 1 3 4 5 1) .leaf))) 3736
  (Rt.fac 3 8 19 9 1) (.node (.node (.node .leaf 3753 (Rt.fac 1 8 15 10 1) .leaf) 3754 (Rt.fac 3 8 10 16 2) (.node
  .leaf 3778 (Rt.fac 3 8 19 11 1) .leaf)) 3793 (Rt.fac 3 8 12 13 2) (.node (.node .leaf 3799 (Rt.zq 3) .leaf) 3817
  (Rt.fac 2 13 16 8 0) (.node .leaf 3820 (Rt.fac 3 8 19 13 1) .leaf)))) 3841 (Rt.zq 3) (.node (.node (.node (.node
  (.node .leaf 3859 (Rt.fac 1 8 15 16 2) .leaf) 3862 (Rt.fac 1 8 15 19 2) .leaf) 3883 (Rt.fac 3 8 19 16 1) (.node
  .leaf 4300 (Rt.fac 5 15 16 9 0) .leaf)) 4303 (Rt.fac 5 15 19 9 0) (.node (.node .leaf 4324 (Rt.fac 5 16 19 9 0)
  .leaf) 4653 (Rt.fac 3 10 12 11 1) (.node .leaf 4681 (Rt.zq 3) .leaf))) 4702 (Rt.fac 3 10 19 13 1) (.node (.node
  (.node .leaf 4703 (Rt.fac 4 13 20 10 0) .leaf) 4723 (Rt.zq 3) (.node .leaf 4741 (Rt.fac 5 15 16 10 0) .leaf)) 4829
  (Rt.fac 3 10 19 20 2) (.node (.node .leaf 5118 Rt.zc .leaf) 5123 (Rt.at (V.lv 2 3 4 5 6) 1) (.node .leaf 5139
  (Rt.fac 2 11 13 15 2) .leaf))))) 5144 (Rt.fac 2 11 13 20 2) (.node (.node (.node (.node (.node (.node .leaf 5160
  (Rt.b4 3 2 4 6 3 1) .leaf) 5186 (Rt.fac 5 15 20 11 0) .leaf) 5581 (Rt.fac 2 13 16 12 0) (.node .leaf 5623 (Rt.fac
  5 15 16 12 0) .leaf)) 5626 (Rt.fac 3 12 19 15 1) (.node (.node .leaf 5627 (Rt.fac 5 15 20 12 0) .leaf) 6042
  (Rt.fac 4 13 14 15 2) (.node .leaf 6044 (Rt.fac 4 13 14 17 2) .leaf))) 6046 (Rt.fac 3 14 19 13 0) (.node (.node
  (.node .leaf 6064 (Rt.fac 2 13 16 15 1) .leaf) 6065 (Rt.fac 5 15 17 13 0) (.node .leaf 6066 (Rt.fac 5 15 18 13 0)
  .leaf)) 6067 (Rt.fac 5 15 19 13 0) (.node (.node .leaf 6068 (Rt.fac 4 13 20 15 1) .leaf) 6088 (Rt.fac 2 13 16 19
  2) (.node .leaf 6089 (Rt.fac 2 13 16 20 2) .leaf)))) 6131 (Rt.fac 4 13 20 18 1) (.node (.node (.node (.node (.node
  .leaf 6152 (Rt.fac 4 13 20 19 1) .leaf) 6506 (Rt.fac 5 15 17 14 0) .leaf) 6508 (Rt.fac 3 14 19 15 1) (.node .leaf
  6593 (Rt.fac 3 14 19 20 2) .leaf)) 6968 (Rt.zq 5) (.node (.node .leaf 6970 (Rt.zq 5) .leaf) 6971 (Rt.zq 5) (.node
  .leaf 6991 Rt.zc .leaf))) 7012 (Rt.zq 5) (.node (.node (.node .leaf 7013 (Rt.zq 5) .leaf) 7034 (Rt.zq 5) (.node
  .leaf 7453 (Rt.zq 5) .leaf)) 7454 (Rt.zq 5) (.node (.node .leaf 7894 (Rt.zq 5) .leaf) 7895 (Rt.zq 5) (.node .leaf
  7916 (Rt.zq 5) .leaf))))))))

/-- Routes for the determinants of three facet normals. -/
def nl : KT Nr :=
  (.node (.node (.node (.node (.node .leaf 23 (Nr.rot 0 0 3 2 1) .leaf) 24 (Nr.rot 0 1 4 2 0) .leaf) 25 (Nr.rot 2 0
  1 3 2) (.node (.node .leaf 26 (Nr.rot 0 3 4 5 0) .leaf) 45 (Nr.rot 1 1 2 0 4) .leaf)) 46 (Nr.rot 0 2 5 6 0) (.node
  (.node (.node .leaf 47 (Nr.rot 0 3 5 4 0) .leaf) 67 (Nr.rot 0 2 6 5 1) .leaf) 68 (Nr.rot 0 4 6 3 1) (.node .leaf
  89 (Nr.rot 0 5 6 3 2) .leaf))) 486 (Nr.rot 1 1 4 0 2) (.node (.node (.node (.node .leaf 487 (Nr.rot 0 2 5 6 0)
  .leaf) 488 (Nr.rot 0 3 5 4 0) .leaf) 508 (Nr.rot 0 2 6 5 1) (.node .leaf 509 (Nr.rot 0 4 6 3 1) .leaf)) 530
  (Nr.rot 0 5 6 3 2) (.node (.node (.node .leaf 949 (Nr.rot 0 2 6 5 1) .leaf) 950 (Nr.rot 0 4 6 3 1) .leaf) 971
  (Nr.rot 0 5 6 3 2) (.node .leaf 1412 (Nr.rot 0 5 6 3 2) .leaf))))

/-- The data of type 02. -/
local instance shape : Shape where
  nF := 6
  faces := [[0, 1, 2], [0, 1, 3, 4], [0, 2, 3, 5], [1, 2, 4, 6], [2, 5, 6], [3, 4, 5, 6]]
  lines := [(0, 4), (0, 5), (1, 4), (2, 3)]
  oriTab :=
    [((0,0,1,2),1), ((1,0,1,3),-1), ((1,0,1,4),-1), ((1,0,3,4),1), ((1,1,3,4),1), ((2,0,2,3),1), ((2,0,2,5),1),
    ((2,0,3,5),-1), ((2,2,3,5),-1), ((3,1,2,4),-1), ((3,1,2,6),-1), ((3,1,4,6),1), ((3,2,4,6),1), ((4,2,5,6),-1),
    ((5,3,4,5),-1), ((5,3,4,6),-1), ((5,3,5,6),1), ((5,4,5,6),1)]
  oriPos := 0x50800000060008000000001000600000010a000000000000000000000000000000000000000000000000080000000000000002000000000000000000000000000002000000000000000000000000000000000000000000024400000000000000030000001000000000000000000020000140004011000000000000000000000000000000000000005000020000000000000000000100048004800200000000000000000001000028000000000000000000000000000000000000024400000c000020000000000000000000200001800001120000000000000000000000000000000000000000000000000000000000000000008000000008000000000000200
  oriNeg := 0x1800400000000040a0000005020000000002001800000000000000000000000000000000000000000000000000020000020000000000000000000000000000000000000800000000000000000000000000000000000000300001000000000000000000000204400000000000000240010000000100000050000000000000000000000000000000000001200400000000000000050000080000000040000280000000000000008012000000000000000000000000000000000000300001000000000204800000000000000009020000000004000060000000000000000000000000000000000000000000000000000000000000200000000000008000000008000
  quads := [(1, 0, 4, 1, 3), (2, 0, 5, 2, 3), (3, 1, 6, 2, 4), (5, 3, 6, 4, 5)]
  tri := tri
  nl := nl

instance : ShapeOK := ⟨by decide +kernel, by decide +kernel⟩
instance : OriTabOK := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
instance : TabOK := ⟨by decide +kernel, by decide +kernel⟩
instance : LinesOK := ⟨by decide +kernel⟩

end Minimality.H02.SAT
