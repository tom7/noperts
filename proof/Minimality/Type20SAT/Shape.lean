-- Generated; do not edit by hand.
module
public import Minimality.SignSAT.Rows
/-!
# Type 20: the data for the shared sign-matrix SAT bridge (`Minimality.SignSAT`)

`shape`: facets A = 0135, B = 016, C = 025, D = 026, E = 134, F = 146, G = 2456, H = 345,
line views, orientations, quadrilaterals and the two route tables; then the four checks of the data, each by the kernel.

`shape` is a local instance here; the other files of this type switch it on with
`attribute [local instance] shape`.
-/

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false
namespace Minimality.H20.SAT
open Minimality.H29.SAT Minimality.SATTree Minimality.SignSAT

/-- Routes for the determinants of three differences. -/
def tri : KT Rt :=
  (.node (.node (.node (.node (.node (.node (.node .leaf 23 (Rt.fac 0 0 2 1 1) .leaf) 25 (Rt.fac 0 0 4 1 1) (.node
  .leaf 26 (Rt.fac 1 0 5 1 1) .leaf)) 28 (Rt.fac 0 0 7 1 1) (.node (.node .leaf 30 (Rt.fac 0 0 9 1 1) .leaf) 31
  (Rt.fac 1 0 10 1 1) .leaf)) 37 (Rt.fac 0 0 16 1 1) (.node (.node (.node .leaf 46 (Rt.zq 0) .leaf) 47 (Rt.fac 0 0 2
  5 2) (.node .leaf 58 (Rt.zq 0) .leaf)) 67 (Rt.fac 0 0 4 3 1) (.node (.node .leaf 68 (Rt.fac 1 0 5 3 1) .leaf) 81
  (Rt.b4 0 0 1 5 4 1) .leaf))) 82 (Rt.b4 1 0 1 6 4 1) (.node (.node (.node (.node .leaf 89 (Rt.fac 0 0 4 5 2) .leaf)
  91 (Rt.zq 0) (.node .leaf 97 (Rt.fac 0 0 4 13 2) .leaf)) 100 (Rt.zq 0) (.node (.node .leaf 103 (Rt.fac 0 0 4 19 2)
  .leaf) 112 (Rt.fac 0 0 7 5 1) .leaf)) 113 (Rt.fac 1 0 5 8 2) (.node (.node (.node .leaf 115 Rt.zc .leaf) 124
  (Rt.fac 1 0 5 19 2) (.node .leaf 135 (Rt.fac 0 0 9 6 1) .leaf)) 136 (Rt.fac 1 0 10 6 1) (.node (.node .leaf 155
  (Rt.fac 0 0 7 8 2) .leaf) 156 (Rt.zq 0) .leaf)))) 157 (Rt.fac 0 0 7 10 2) (.node (.node (.node (.node (.node .leaf
  163 (Rt.zq 0) .leaf) 166 (Rt.fac 0 0 7 19 2) (.node .leaf 178 (Rt.fac 1 0 10 8 1) .leaf)) 199 (Rt.fac 0 0 9 10 2)
  (.node (.node .leaf 229 (Rt.fac 1 0 10 19 2) .leaf) 292 (Rt.fac 6 13 19 0 0) .leaf)) 397 (Rt.fac 6 18 19 0 0)
  (.node (.node (.node .leaf 487 (Rt.fac 0 2 4 1 0) .leaf) 488 (Rt.fac 3 1 5 2 1) (.node .leaf 499 (Rt.fac 0 2 16 1
  0) .leaf)) 530 (Rt.fac 2 1 4 5 2) (.node (.node .leaf 532 (Rt.fac 0 4 7 1 0) .leaf) 541 (Rt.fac 0 4 16 1 0)
  .leaf))) 554 (Rt.fac 3 1 5 8 2) (.node (.node (.node (.node .leaf 556 (Rt.fac 1 5 10 1 0) .leaf) 580 (Rt.fac 2 1
  13 6 1) (.node .leaf 581 (Rt.fac 3 1 14 6 1) .leaf)) 597 (Rt.fac 0 7 9 1 0) (.node (.node .leaf 604 (Rt.fac 0 7 16
  1 0) .leaf) 619 (Rt.fac 5 8 10 1 0) .leaf)) 622 (Rt.fac 2 1 13 8 1) (.node (.node (.node .leaf 623 (Rt.fac 3 1 14
  8 1) .leaf) 706 (Rt.fac 2 1 13 12 1) .leaf) 707 (Rt.fac 3 1 14 12 1) (.node (.node .leaf 711 (Rt.fac 6 12 18 1 0)
  .leaf) 712 (Rt.fac 6 12 19 1 0) .leaf))))) 728 (Rt.fac 2 1 13 14 2) (.node (.node (.node (.node (.node (.node
  .leaf 732 (Rt.fac 2 1 13 18 2) .leaf) 733 (Rt.fac 2 1 13 19 2) (.node .leaf 753 (Rt.fac 3 1 14 18 2) .leaf)) 754
  (Rt.fac 3 1 14 19 2) (.node (.node .leaf 755 (Rt.fac 3 1 14 20 2) .leaf) 838 (Rt.fac 6 18 19 1 0) .leaf)) 860
  (Rt.fac 6 19 20 1 0) (.node (.node (.node .leaf 1412 (Rt.b4 6 4 5 6 0 1) .leaf) 1720 (Rt.fac 6 18 19 3 0) (.node
  .leaf 1887 (Rt.b4 6 4 5 6 0 (-1)) .leaf)) 1888 (Rt.b4 6 4 5 6 0 (-1)) (.node (.node .leaf 2056 (Rt.fac 2 4 13 19
  2) .leaf) 2161 (Rt.fac 6 18 19 4 0) .leaf))) 2360 (Rt.fac 4 7 8 5 0) (.node (.node (.node (.node .leaf 2362
  (Rt.fac 1 5 10 7 1) .leaf) 2367 (Rt.fac 4 7 15 5 0) (.node .leaf 2368 (Rt.fac 0 7 16 5 0) .leaf)) 2383 (Rt.fac 1 5
  10 8 1) (.node (.node .leaf 2387 (Rt.fac 3 5 14 8 1) .leaf) 2392 (Rt.fac 5 8 19 5 0) .leaf)) 2429 (Rt.fac 1 5 10
  14 2) (.node (.node (.node .leaf 2430 (Rt.fac 1 5 10 15 2) .leaf) 2434 (Rt.fac 1 5 10 19 2) .leaf) 2518 (Rt.fac 3
  5 14 19 2) (.node (.node .leaf 2536 (Rt.fac 7 15 16 5 0) .leaf) 2602 (Rt.fac 6 18 19 5 0) .leaf)))) 2845 (Rt.b4 6
  2 5 6 1 1) (.node (.node (.node (.node (.node .leaf 2933 (Rt.fac 6 13 14 6 0) .leaf) 3265 (Rt.fac 4 7 8 10 2)
  (.node .leaf 3312 (Rt.fac 4 7 15 10 1) .leaf)) 3316 (Rt.fac 5 10 19 7 0) (.node (.node .leaf 3418 (Rt.fac 0 7 16
  15 1) .leaf) 3420 (Rt.fac 4 7 15 18 2) .leaf)) 3421 (Rt.fac 4 7 15 19 2) (.node (.node (.node .leaf 3484 (Rt.fac 6
  18 19 7 0) .leaf) 3815 (Rt.fac 6 13 14 8 0) (.node .leaf 3837 (Rt.fac 4 8 15 14 1) .leaf)) 3841 (Rt.fac 5 8 19 14
  1) (.node (.node .leaf 3861 (Rt.fac 4 8 15 18 2) .leaf) 3862 (Rt.fac 4 8 15 19 2) .leaf))) 3925 (Rt.fac 5 8 19 18
  1) (.node (.node (.node (.node .leaf 4192 (Rt.b4 6 2 5 6 1 (-1)) .leaf) 4197 (Rt.b4 5 1 4 6 5 (-1)) (.node .leaf
  4260 (Rt.fac 6 13 18 9 0) .leaf)) 4701 (Rt.fac 6 13 18 10 0) (.node (.node .leaf 4723 (Rt.fac 5 10 19 14 1) .leaf)
  5579 (Rt.zq 6) .leaf)) 5689 (Rt.zq 6) (.node (.node (.node .leaf 6130 (Rt.zq 6) .leaf) 6508 (Rt.fac 6 14 19 15 1)
  .leaf) 6571 (Rt.zq 6) (.node (.node .leaf 6593 (Rt.zq 6) .leaf) 7012 (Rt.fac 6 18 19 15 0) .leaf))))))

/-- Routes for the determinants of three facet normals. -/
def nl : KT Nr :=
  (.node (.node (.node (.node (.node (.node .leaf 23 (Nr.rot 1 0 5 1 2) .leaf) 24 (Nr.rot 0 0 6 2 1) (.node .leaf 25
  (Nr.rot 1 1 3 0 4) .leaf)) 26 (Nr.rot 0 1 6 4 0) (.node (.node .leaf 27 (Nr.rot 2 0 1 6 3) .leaf) 28 (Nr.rot 1 3 5
  0 4) (.node .leaf 45 (Nr.rot 0 0 2 6 5) .leaf))) 46 (Nr.rot 1 1 3 0 4) (.node (.node (.node .leaf 47 (Nr.rot 2 0 5
  2 1) .leaf) 48 (Nr.rot 0 2 5 4 0) (.node .leaf 49 (Nr.rot 1 3 5 0 4) .leaf)) 67 (Nr.rot 1 1 3 0 4) (.node (.node
  .leaf 68 Nr.atom .leaf) 69 (Nr.rot 0 2 6 4 0) .leaf))) 70 (Nr.rot 1 3 5 0 4) (.node (.node (.node (.node .leaf 89
  (Nr.rot 0 1 4 6 3) .leaf) 90 (Nr.rot 2 1 3 4 0) (.node .leaf 91 (Nr.rot 0 3 4 5 1) .leaf)) 111 (Nr.rot 0 4 6 2 1)
  (.node (.node .leaf 112 (Nr.rot 1 3 5 0 4) .leaf) 133 (Nr.rot 0 4 5 3 2) .leaf)) 486 (Nr.rot 0 0 2 6 5) (.node
  (.node (.node .leaf 487 Nr.atom .leaf) 488 (Nr.rot 1 1 6 0 4) (.node .leaf 489 (Nr.rot 0 2 5 4 0) .leaf)) 490
  Nr.atom (.node (.node .leaf 508 (Nr.rot 2 0 6 2 1) .leaf) 509 (Nr.rot 1 1 6 0 4) .leaf)))) 510 (Nr.rot 0 2 6 4 0)
  (.node (.node (.node (.node (.node .leaf 511 (Nr.rot 2 0 6 2 1) .leaf) 530 (Nr.rot 0 1 4 6 3) (.node .leaf 531
  Nr.atom .leaf)) 532 (Nr.rot 0 3 4 5 1) (.node (.node .leaf 552 (Nr.rot 0 4 6 2 1) .leaf) 553 (Nr.rot 2 1 6 4 0)
  .leaf)) 574 (Nr.rot 0 4 5 3 2) (.node (.node (.node .leaf 949 (Nr.rot 2 0 2 6 5) .leaf) 950 (Nr.rot 2 0 2 6 5)
  (.node .leaf 951 (Nr.rot 0 2 6 4 0) .leaf)) 952 (Nr.rot 2 0 2 6 5) (.node (.node .leaf 971 (Nr.rot 0 1 4 6 3)
  .leaf) 972 (Nr.rot 1 2 5 0 4) .leaf))) 973 (Nr.rot 0 3 4 5 1) (.node (.node (.node (.node .leaf 993 (Nr.rot 0 4 6
  2 1) .leaf) 994 Nr.atom (.node .leaf 1015 (Nr.rot 0 4 5 3 2) .leaf)) 1412 (Nr.rot 0 1 4 6 3) (.node (.node .leaf
  1413 (Nr.rot 1 2 6 0 4) .leaf) 1414 (Nr.rot 0 3 4 5 1) .leaf)) 1434 (Nr.rot 0 4 6 2 1) (.node (.node (.node .leaf
  1435 Nr.atom .leaf) 1456 (Nr.rot 0 4 5 3 2) (.node .leaf 1875 (Nr.rot 0 4 6 2 1) .leaf)) 1876 (Nr.rot 1 3 4 1 5)
  (.node (.node .leaf 1897 (Nr.rot 0 4 5 3 2) .leaf) 2338 (Nr.rot 0 4 5 3 2) .leaf)))))

/-- The data of type 20. -/
local instance shape : Shape where
  nF := 8
  faces := [[0, 1, 3, 5], [0, 1, 6], [0, 2, 5], [0, 2, 6], [1, 3, 4], [1, 4, 6], [2, 4, 5, 6], [3, 4, 5]]
  lines := [(0, 3), (0, 5), (0, 6), (1, 2), (1, 4), (1, 6), (1, 7), (2, 4), (2, 5), (2, 7), (3, 4), (3, 5), (3, 7), (4, 6), (5, 7)]
  oriTab :=
    [((0,0,1,3),-1), ((0,0,1,5),-1), ((0,0,3,5),-1), ((0,1,3,5),-1), ((1,0,1,6),1), ((2,0,2,5),1), ((3,0,2,6),-1),
    ((4,1,3,4),1), ((5,1,4,6),1), ((6,2,4,5),1), ((6,2,4,6),-1), ((6,2,5,6),-1), ((6,4,5,6),1), ((7,3,4,5),-1)]
  oriPos := 0x20000000000000800000000800000000000000000000000000000000000000000000000022400000002000000a00000088000400000000000000000c002000000000000000000000000000000000000000001000000000000000040000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000004000000100000000000000000000000004000000000000000000000000002000000000000000000000000000000000000000000000000002000000000000002000000000000000000000000000000000020000000000000000000000000000800000000000000000000000000020000000000000000400000000000000000000000000000000000000000000000000400000000000000000010000000000000000000000c001000000000000000000000008500000000000000008000000050005000400000
  oriNeg := 0x800000000800000000000020000000000000000000000000000000000000000000000080000c000008022000000024000002000000000000000000284000000000000000000000000000000000000040000000000000000000000000001000000000000000000000000000040000000000000000000000000000000000000000000000000000004000000000000004000000000000000000100000000000000000000000000000002000000000000000000000000000000000000002000000000000000000000000000002000000000000000000000000020000000000000000000000000000000000000020000000000000000800000000000000000010000000000000000000000000000000000000000000000000000000000000400400000000000000000000000000000000814000000000000000c000000010000000000000001008400000000004001400
  quads := [(0, 0, 3, 1, 5), (6, 2, 4, 5, 6)]
  tri := tri
  nl := nl

instance : ShapeOK := ⟨by decide +kernel, by decide +kernel⟩
instance : OriTabOK := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
instance : TabOK := ⟨by decide +kernel, by decide +kernel⟩
instance : LinesOK := ⟨by decide +kernel⟩

end Minimality.H20.SAT
