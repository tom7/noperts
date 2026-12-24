-- Generated; do not edit by hand.
module
public import Minimality.SignSAT.Rows
/-!
# Type 09: the data for the shared sign-matrix SAT bridge (`Minimality.SignSAT`)

`shape`: facets A = 012, B = 0134, C = 0256, D = 046, E = 123, F = 235, G = 3456,
line views, orientations, quadrilaterals and the two route tables; then the four checks of the data, each by the kernel.

`shape` is a local instance here; the other files of this type switch it on with
`attribute [local instance] shape`.
-/

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false
namespace Minimality.H09.SAT
open Minimality.H29.SAT Minimality.SATTree Minimality.SignSAT

/-- Routes for the determinants of three differences. -/
def tri : KT Rt :=
  (.node (.node (.node (.node (.node (.node (.node (.node .leaf 23 (Rt.fac 0 0 1 2 2) .leaf) 24 (Rt.fac 0 0 1 3 2)
  (.node .leaf 25 (Rt.fac 0 0 1 4 2) .leaf)) 26 (Rt.fac 0 0 1 5 2) (.node (.node .leaf 28 (Rt.fac 0 0 1 7 2) .leaf)
  29 (Rt.fac 0 0 1 8 2) (.node .leaf 31 (Rt.fac 0 0 1 10 2) .leaf))) 34 (Rt.fac 0 0 1 13 2) (.node (.node (.node
  .leaf 35 (Rt.fac 0 0 1 14 2) .leaf) 36 (Rt.fac 0 0 1 15 2) (.node .leaf 38 (Rt.fac 0 0 1 17 2) .leaf)) 41 (Rt.fac
  0 0 1 20 2) (.node (.node .leaf 47 (Rt.fac 1 0 2 5 2) .leaf) 57 (Rt.zq 1) .leaf))) 62 (Rt.fac 1 0 2 20 2) (.node
  (.node (.node (.node .leaf 70 (Rt.zq 1) .leaf) 78 (Rt.zq 1) (.node .leaf 89 (Rt.fac 2 4 5 0 0) .leaf)) 97 (Rt.fac
  2 4 13 0 0) (.node (.node .leaf 104 (Rt.fac 2 4 20 0 0) .leaf) 111 (Rt.fac 0 0 6 5 1) (.node .leaf 112 (Rt.fac 1 0
  7 5 1) .leaf))) 115 Rt.zc (.node (.node (.node .leaf 118 (Rt.fac 2 5 13 0 0) .leaf) 119 (Rt.fac 2 5 14 0 0) (.node
  .leaf 122 (Rt.b4 1 0 1 3 6 (-1)) .leaf)) 125 (Rt.fac 2 5 20 0 0) (.node (.node .leaf 133 (Rt.fac 0 0 6 7 2) .leaf)
  135 (Rt.fac 0 0 6 9 2) .leaf)))) 139 (Rt.fac 0 0 6 13 2) (.node (.node (.node (.node (.node .leaf 142 (Rt.fac 0 0
  6 16 2) .leaf) 146 (Rt.fac 0 0 6 20 2) (.node .leaf 155 (Rt.zq 1) .leaf)) 156 (Rt.fac 1 0 7 9 2) (.node (.node
  .leaf 157 (Rt.fac 1 0 7 10 2) .leaf) 163 (Rt.fac 1 0 7 16 2) (.node .leaf 199 (Rt.b4 2 0 5 6 1 (-1)) .leaf))) 205
  (Rt.b4 1 0 1 3 5 (-1)) (.node (.node (.node .leaf 287 (Rt.fac 2 13 14 0 0) .leaf) 293 (Rt.fac 2 13 20 0 0) (.node
  .leaf 314 (Rt.fac 2 14 20 0 0) .leaf)) 486 (Rt.fac 1 2 3 1 0) (.node (.node .leaf 488 (Rt.fac 2 1 5 2 1) .leaf)
  490 (Rt.fac 1 2 7 1 0) .leaf))) 491 (Rt.fac 1 2 8 1 0) (.node (.node (.node (.node .leaf 496 (Rt.fac 2 1 13 2 1)
  .leaf) 498 (Rt.fac 1 2 15 1 0) (.node .leaf 503 (Rt.fac 2 1 20 2 1) .leaf)) 508 (Rt.fac 2 1 4 3 1) (.node (.node
  .leaf 509 (Rt.fac 2 1 5 3 1) .leaf) 511 (Rt.fac 1 3 7 1 0) (.node .leaf 512 (Rt.fac 1 3 8 1 0) .leaf))) 517
  (Rt.fac 2 1 13 3 1) (.node (.node (.node .leaf 519 (Rt.fac 1 3 15 1 0) .leaf) 521 (Rt.at (V.lv 0 2 4 3 6) 1)
  (.node .leaf 530 (Rt.zq 2) .leaf)) 540 (Rt.fac 2 1 4 15 2) (.node (.node .leaf 545 (Rt.zq 2) .leaf) 554 (Rt.fac 2
  1 5 8 2) .leaf))))) 556 (Rt.fac 2 1 5 10 2) (.node (.node (.node (.node (.node (.node .leaf 557 (Rt.fac 2 1 5 11
  2) .leaf) 559 (Rt.zq 2) (.node .leaf 561 (Rt.fac 2 1 5 15 2) .leaf)) 562 (Rt.fac 2 1 5 16 2) (.node (.node .leaf
  563 (Rt.fac 2 1 5 17 2) .leaf) 566 (Rt.zq 2) (.node .leaf 575 (Rt.fac 0 1 6 8 2) .leaf))) 576 (Rt.fac 0 1 6 9 2)
  (.node (.node (.node .leaf 578 (Rt.fac 0 1 6 11 2) .leaf) 579 (Rt.fac 0 1 6 12 2) (.node .leaf 580 (Rt.fac 0 1 6
  13 2) .leaf)) 596 (Rt.fac 1 7 8 1 0) (.node (.node .leaf 603 (Rt.fac 1 7 15 1 0) .leaf) 620 (Rt.at (V.lv 0 2 3 1
  4) (-1)) .leaf))) 621 (Rt.b4 0 0 1 2 4 (-1)) (.node (.node (.node (.node .leaf 622 (Rt.fac 2 1 13 8 1) .leaf) 624
  (Rt.fac 1 8 15 1 0) (.node .leaf 641 (Rt.at (V.lv 0 2 3 1 5) (-1)) .leaf)) 684 (Rt.b4 1 0 3 4 2 (-1)) (.node
  (.node .leaf 685 (Rt.fac 2 1 13 11 1) .leaf) 687 (Rt.b4 1 0 3 4 2 (-1)) (.node .leaf 688 (Rt.fac 5 11 16 1 0)
  .leaf))) 706 (Rt.fac 2 1 13 12 1) (.node (.node (.node .leaf 728 (Rt.zq 2) .leaf) 729 (Rt.fac 2 1 13 15 2) (.node
  .leaf 734 (Rt.zq 2) .leaf)) 958 (Rt.fac 1 2 3 13 2) (.node (.node .leaf 998 (Rt.b4 2 0 2 6 3 (-1)) .leaf) 1002
  (Rt.fac 1 2 15 5 1) .leaf)))) 1003 (Rt.b4 2 0 5 6 3 1) (.node (.node (.node (.node (.node .leaf 1007 (Rt.fac 2 5
  20 2 0) .leaf) 1019 (Rt.fac 4 6 11 2 0) (.node .leaf 1023 (Rt.fac 1 2 15 6 1) .leaf)) 1037 (Rt.zq 1) (.node (.node
  .leaf 1044 (Rt.zq 1) .leaf) 1126 (Rt.fac 5 11 13 2 0) (.node .leaf 1128 (Rt.fac 1 2 15 11 1) .leaf))) 1129 (Rt.fac
  5 11 16 2 0) (.node (.node (.node .leaf 1170 (Rt.fac 1 2 15 13 1) .leaf) 1213 (Rt.fac 1 2 15 16 2) (.node .leaf
  1214 (Rt.fac 1 2 15 17 2) .leaf)) 1215 (Rt.fac 1 2 15 18 2) (.node (.node .leaf 1216 (Rt.fac 1 2 15 19 2) .leaf)
  1217 (Rt.fac 1 2 15 20 2) .leaf))) 1235 (Rt.fac 6 16 17 2 0) (.node (.node (.node (.node .leaf 1236 (Rt.fac 6 16
  18 2 0) .leaf) 1237 (Rt.fac 6 16 19 2 0) (.node .leaf 1238 (Rt.fac 6 16 20 2 0) .leaf)) 1258 (Rt.fac 6 17 19 2 0)
  (.node (.node .leaf 1259 (Rt.fac 6 17 20 2 0) .leaf) 1279 (Rt.fac 6 18 19 2 0) .leaf)) 1280 (Rt.fac 6 18 20 2 0)
  (.node (.node (.node .leaf 1301 (Rt.fac 6 19 20 2 0) .leaf) 1422 (Rt.fac 1 3 15 4 1) (.node .leaf 1443 (Rt.fac 1 3
  15 5 1) .leaf)) 1445 (Rt.fac 3 3 5 17 2) (.node (.node .leaf 1448 (Rt.fac 2 5 20 3 0) .leaf) 1478 (Rt.zq 1)
  .leaf)))))) 1506 (Rt.zq 1) (.node (.node (.node (.node (.node (.node (.node .leaf 1654 (Rt.fac 1 3 15 16 2) .leaf)
  1657 (Rt.fac 1 3 15 19 2) (.node .leaf 1677 (Rt.fac 6 16 18 3 0) .leaf)) 1678 (Rt.fac 3 3 19 16 1) (.node (.node
  .leaf 1679 (Rt.fac 6 16 20 3 0) .leaf) 1700 (Rt.fac 6 17 20 3 0) (.node .leaf 1720 (Rt.fac 3 3 19 18 1) .leaf)))
  1742 (Rt.fac 3 3 19 20 2) (.node (.node (.node .leaf 1901 (Rt.fac 4 6 11 4 0) .leaf) 1903 (Rt.fac 2 4 13 6 1)
  (.node .leaf 1966 (Rt.fac 2 4 13 9 1) .leaf)) 1969 (Rt.b4 1 0 1 3 5 (-1)) (.node (.node .leaf 2008 (Rt.fac 2 4 13
  11 1) .leaf) 2052 (Rt.fac 2 4 13 15 2) .leaf))) 2053 (Rt.fac 2 4 13 16 2) (.node (.node (.node (.node .leaf 2057
  (Rt.zq 2) .leaf) 2095 (Rt.fac 6 15 16 4 0) (.node .leaf 2099 (Rt.fac 2 4 20 15 1) .leaf)) 2120 (Rt.fac 2 4 20 16
  1) (.node (.node .leaf 2338 (Rt.fac 4 6 7 5 0) .leaf) 2341 (Rt.b4 0 0 1 2 6 (-1)) (.node .leaf 2344 (Rt.fac 2 5 13
  6 1) .leaf))) 2351 (Rt.fac 2 5 20 6 1) (.node (.node (.node .leaf 2362 (Rt.b4 1 0 1 3 6 (-1)) .leaf) 2363 (Rt.fac
  4 7 11 5 0) (.node .leaf 2371 (Rt.fac 3 5 19 7 1) .leaf)) 2386 (Rt.fac 2 5 13 8 1) (.node (.node .leaf 2387
  (Rt.fac 2 5 14 8 1) .leaf) 2388 (Rt.fac 1 8 15 5 0) .leaf)))) 2429 (Rt.fac 2 5 14 10 1) (.node (.node (.node
  (.node (.node .leaf 2432 (Rt.b4 1 0 1 3 6 (-1)) .leaf) 2435 (Rt.fac 2 5 20 10 1) (.node .leaf 2452 (Rt.fac 5 11 16
  5 0) .leaf)) 2455 (Rt.fac 3 5 19 11 1) (.node (.node .leaf 2456 (Rt.fac 2 5 20 11 1) .leaf) 2470 (Rt.fac 2 5 13 12
  1) (.node .leaf 2476 (Rt.fac 3 5 19 12 1) .leaf))) 2493 (Rt.fac 2 5 13 15 2) (.node (.node (.node .leaf 2494
  (Rt.fac 2 5 13 16 2) .leaf) 2496 (Rt.fac 2 5 13 18 2) (.node .leaf 2497 (Rt.fac 2 5 13 19 2) .leaf)) 2498 (Rt.zq
  2) (.node (.node .leaf 2514 (Rt.fac 2 5 14 15 2) .leaf) 2516 (Rt.fac 2 5 14 17 2) .leaf))) 2518 (Rt.fac 2 5 14 19
  2) (.node (.node (.node (.node .leaf 2519 (Rt.zq 2) .leaf) 2536 (Rt.fac 6 15 16 5 0) (.node .leaf 2539 (Rt.fac 3 5
  19 15 1) .leaf)) 2559 (Rt.fac 6 16 18 5 0) (.node (.node .leaf 2561 (Rt.fac 2 5 20 16 1) .leaf) 2582 (Rt.fac 2 5
  20 17 1) (.node .leaf 2803 (Rt.fac 4 6 7 10 2) .leaf))) 2825 (Rt.fac 4 6 11 8 1) (.node (.node (.node .leaf 2846
  (Rt.fac 4 6 11 9 1) .leaf) 2851 (Rt.b4 4 1 2 3 5 (-1)) (.node .leaf 2889 (Rt.fac 4 6 11 12 2) .leaf)) 2890 (Rt.fac
  4 6 11 13 2) (.node (.node .leaf 2892 (Rt.fac 4 6 11 15 2) .leaf) 2897 (Rt.fac 4 6 11 20 2) .leaf))))) 2939
  (Rt.fac 2 13 20 6 0) (.node (.node (.node (.node (.node (.node .leaf 3286 (Rt.b4 6 3 5 6 1 1) .leaf) 3292 Rt.zc
  (.node .leaf 3334 (Rt.fac 4 7 11 16 2) .leaf)) 3337 (Rt.fac 4 7 11 19 2) (.node (.node .leaf 3338 (Rt.fac 4 7 11
  20 2) .leaf) 3376 (Rt.fac 5 13 16 7 0) (.node .leaf 3380 (Rt.fac 2 13 20 7 0) .leaf))) 3443 (Rt.fac 6 16 20 7 0)
  (.node (.node (.node .leaf 3771 (Rt.b4 1 1 3 4 2 (-1)) .leaf) 3837 (Rt.fac 1 8 15 14 1) (.node .leaf 4258 (Rt.fac
  5 13 16 9 0) .leaf)) 4262 (Rt.fac 2 13 20 9 0) (.node (.node .leaf 4300 (Rt.fac 6 15 16 9 0) .leaf) 4304 (Rt.fac 6
  15 20 9 0) .leaf))) 4325 (Rt.fac 6 16 20 9 0) (.node (.node (.node (.node .leaf 4721 (Rt.b4 4 1 2 3 6 (-1)) .leaf)
  4787 (Rt.fac 6 17 20 10 0) (.node .leaf 5116 (Rt.fac 5 11 13 12 1) .leaf)) 5122 (Rt.b4 6 3 4 6 2 1) (.node (.node
  .leaf 5138 (Rt.fac 2 13 14 11 0) .leaf) 5139 (Rt.fac 5 11 13 15 2) (.node .leaf 5142 (Rt.fac 5 11 13 18 2)
  .leaf))) 5143 (Rt.fac 5 11 13 19 2) (.node (.node (.node .leaf 5144 (Rt.fac 2 13 20 11 0) .leaf) 5160 (Rt.b4 6 3 4
  6 2 (-1)) (.node .leaf 5207 (Rt.fac 5 11 16 20 2) .leaf)) 5249 (Rt.fac 6 18 20 11 0) (.node (.node .leaf 5579
  (Rt.fac 2 13 14 12 0) .leaf) 5580 (Rt.b4 5 2 3 5 4 (-1)) .leaf)))) 5581 (Rt.fac 5 13 16 12 0) (.node (.node (.node
  (.node (.node .leaf 5584 (Rt.b4 2 2 5 6 4 (-1)) .leaf) 5585 (Rt.fac 2 13 20 12 0) (.node .leaf 5601 (Rt.b4 6 3 4 6
  2 (-1)) .leaf)) 5648 (Rt.fac 6 16 20 12 0) (.node (.node .leaf 6042 (Rt.fac 2 13 14 15 2) .leaf) 6043 (Rt.fac 2 13
  14 16 2) (.node .leaf 6046 (Rt.fac 2 13 14 19 2) .leaf))) 6064 (Rt.fac 5 13 16 15 1) (.node (.node (.node .leaf
  6067 (Rt.fac 6 15 19 13 0) .leaf) 6087 (Rt.fac 5 13 16 18 2) (.node .leaf 6089 (Rt.fac 2 13 20 16 1) .leaf)) 6131
  (Rt.fac 2 13 20 18 1) (.node (.node .leaf 6505 (Rt.fac 6 15 16 14 0) .leaf) 6508 (Rt.fac 6 15 19 14 0) .leaf)))
  6527 (Rt.fac 6 16 17 14 0) (.node (.node (.node (.node .leaf 6530 (Rt.fac 2 14 20 16 1) .leaf) 6551 (Rt.fac 2 14
  20 17 1) (.node .leaf 6968 (Rt.zq 6) .leaf)) 6970 (Rt.zq 6) (.node (.node .leaf 6971 (Rt.zq 6) .leaf) 7012 (Rt.zq
  6) .leaf)) 7013 (Rt.zq 6) (.node (.node (.node .leaf 7034 (Rt.zq 6) .leaf) 7433 Rt.zc (.node .leaf 7453 (Rt.zq 6)
  .leaf)) 7454 (Rt.zq 6) (.node (.node .leaf 7475 (Rt.zq 6) .leaf) 7916 (Rt.zq 6) .leaf)))))))

/-- Routes for the determinants of three facet normals. -/
def nl : KT Nr :=
  (.node (.node (.node (.node (.node (.node .leaf 23 (Nr.rot 1 0 2 1 5) .leaf) 24 (Nr.rot 0 0 4 6 1) .leaf) 25
  (Nr.rot 0 1 3 2 0) (.node .leaf 26 (Nr.rot 2 0 1 3 2) .leaf)) 27 (Nr.rot 0 3 4 5 0) (.node (.node .leaf 45 (Nr.rot
  0 0 6 4 2) .leaf) 46 (Nr.rot 1 1 2 0 3) (.node .leaf 47 (Nr.rot 0 2 5 3 0) .leaf))) 48 (Nr.rot 0 5 6 3 0) (.node
  (.node (.node (.node .leaf 67 (Nr.rot 1 1 2 0 3) .leaf) 68 Nr.atom .leaf) 69 (Nr.rot 0 4 6 3 0) (.node .leaf 89
  (Nr.rot 0 2 3 5 1) .leaf)) 90 (Nr.rot 2 1 2 3 0) (.node (.node .leaf 111 (Nr.rot 0 3 5 4 2) .leaf) 486 (Nr.rot 0 0
  6 4 2) (.node .leaf 487 (Nr.rot 1 1 3 0 2) .leaf)))) 488 (Nr.rot 0 2 5 3 0) (.node (.node (.node (.node (.node
  .leaf 489 (Nr.rot 0 5 6 3 0) .leaf) 508 (Nr.rot 1 1 3 0 2) .leaf) 509 (Nr.rot 2 0 4 6 1) (.node .leaf 510 (Nr.rot
  0 4 6 3 0) .leaf)) 530 (Nr.rot 0 2 3 5 1) (.node (.node .leaf 531 (Nr.rot 1 3 4 0 5) .leaf) 552 (Nr.rot 0 3 5 4 2)
  (.node .leaf 949 (Nr.rot 2 0 6 4 2) .leaf))) 950 (Nr.rot 1 2 5 0 3) (.node (.node (.node (.node .leaf 951 (Nr.rot
  0 4 6 3 0) .leaf) 971 (Nr.rot 0 2 3 5 1) .leaf) 972 (Nr.rot 1 5 6 0 3) (.node .leaf 993 (Nr.rot 0 3 5 4 2) .leaf))
  1412 (Nr.rot 0 2 3 5 1) (.node (.node .leaf 1413 (Nr.rot 1 4 6 0 3) .leaf) 1434 (Nr.rot 0 3 5 4 2) (.node .leaf
  1875 (Nr.rot 0 3 5 4 2) .leaf)))))

/-- The data of type 09. -/
local instance shape : Shape where
  nF := 7
  faces := [[0, 1, 2], [0, 1, 3, 4], [0, 2, 5, 6], [0, 4, 6], [1, 2, 3], [2, 3, 5], [3, 4, 5, 6]]
  lines := [(0, 3), (0, 5), (0, 6), (1, 2), (1, 5), (2, 4), (3, 4), (3, 5), (4, 6)]
  oriTab :=
    [((0,0,1,2),1), ((1,0,1,3),-1), ((1,0,1,4),-1), ((1,0,3,4),-1), ((1,1,3,4),-1), ((2,0,2,5),1), ((2,0,2,6),1),
    ((2,0,5,6),1), ((2,2,5,6),1), ((3,0,4,6),-1), ((4,1,2,3),-1), ((5,2,3,5),1), ((6,3,4,5),1), ((6,3,4,6),1),
    ((6,3,5,6),-1), ((6,4,5,6),-1)]
  oriPos := 0xc0020000000002050000002810000000001000c000000000000000000000000000000000000000000000000000000000000000020000000000000000000800000000000000800000000000000000000000000000000000000000000000000000000000000000000000000040000000000001000000001000000000000000000000008000000000000000000000000000008000000000000000000000000000000000000008000000000000000000800240a000000000200000000000000000000000000608000000000000000000000080000600000000000000000000000000000000000300040000000000224000000000000000008000001800005020000000000000000000000000000000000000000000000000000000000000000008000000008000000000000200
  oriNeg := 0x28400000030004000000000800300000008500000000000000000000000000000000000000000000000000000000000000000800000000000000000000000020000000800000000000000000000000000000000000000000000000000000000000000000000000000000001000000001000000000000040000000000000000000000000008000000000000008000000000000000000000000000000000000000000000000008000000000028000040000000000820200000000000000000000000000800000000060000000000000240800000000000000000000000000000000000000000020500000c000000800000000000000001220000000000100060000000000000000000000000000000000000000000000000000000000000200000000000008000000008000
  quads := [(1, 0, 3, 1, 4), (2, 0, 5, 2, 6), (6, 3, 6, 4, 5)]
  tri := tri
  nl := nl

instance : ShapeOK := ⟨by decide +kernel, by decide +kernel⟩
instance : OriTabOK := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
instance : TabOK := ⟨by decide +kernel, by decide +kernel⟩
instance : LinesOK := ⟨by decide +kernel⟩

end Minimality.H09.SAT
