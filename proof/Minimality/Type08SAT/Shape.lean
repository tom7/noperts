module
public import Minimality.SignSAT.Rows
/-!
# Type 08: the data for the shared sign-matrix SAT bridge (`Minimality.SignSAT`)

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
namespace Minimality.H08.SAT
open Minimality.H29.SAT Minimality.SATTree Minimality.SignSAT
/-- Routes for the determinants of three differences. -/
def tri : KT Rt :=
    (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf 23 (Rt.zq 0) .leaf) 24 (Rt.fac 0 0 1 3 2)
   .leaf) 25 (Rt.fac 0 0 1 4 2) (.node (.node .leaf 26 (Rt.fac 0 0 1 5 2) .leaf) 27 Rt.zc .leaf)) 28 (Rt.zq 0) (.node
   (.node (.node .leaf 29 (Rt.fac 0 0 1 8 2) .leaf) 30 (Rt.fac 0 0 1 9 2) .leaf) 31 (Rt.fac 0 0 1 10 2) (.node .leaf
   32 (Rt.zq 0) .leaf))) 33 (Rt.fac 0 0 1 12 2) (.node (.node (.node (.node .leaf 34 (Rt.fac 0 0 1 13 2) .leaf) 38
   (Rt.fac 0 0 1 17 2) .leaf) 39 (Rt.fac 0 0 1 18 2) (.node .leaf 40 (Rt.fac 0 0 1 19 2) .leaf)) 41 (Rt.fac 0 0 1 20
   2) (.node (.node (.node .leaf 45 (Rt.fac 0 0 2 3 2) .leaf) 49 Rt.zc .leaf) 53 (Rt.zq 0) (.node .leaf 62 (Rt.fac 0 0
   2 20 2) .leaf)))) 67 (Rt.fac 1 0 3 4 2) (.node (.node (.node (.node (.node .leaf 68 (Rt.fac 1 0 3 5 2) .leaf) 69
   (Rt.fac 0 0 6 3 1) .leaf) 70 (Rt.fac 0 0 7 3 1) (.node .leaf 73 (Rt.fac 1 0 3 10 2) .leaf)) 74 (Rt.fac 0 0 11 3 1)
   (.node (.node (.node .leaf 75 (Rt.fac 1 0 3 12 2) .leaf) 76 (Rt.fac 1 0 3 13 2) .leaf) 78 (Rt.fac 1 0 3 15 2)
   (.node .leaf 80 (Rt.fac 1 0 3 17 2) .leaf))) 81 (Rt.fac 1 0 3 18 2) (.node (.node (.node (.node .leaf 82 (Rt.fac 1
   0 3 19 2) .leaf) 83 (Rt.fac 1 0 3 20 2) .leaf) 97 (Rt.fac 2 4 13 0 0) (.node .leaf 102 (Rt.fac 2 4 18 0 0) .leaf))
   115 Rt.zc (.node (.node (.node .leaf 116 (Rt.fac 0 0 11 5 1) .leaf) 133 (Rt.zq 0) .leaf) 134 (Rt.fac 0 0 6 8 2)
   (.node .leaf 136 (Rt.fac 0 0 6 10 2) .leaf))))) 137 (Rt.zq 0) (.node (.node (.node (.node (.node (.node .leaf 138
   (Rt.fac 0 0 6 12 2) .leaf) 140 (Rt.fac 0 0 6 14 2) .leaf) 157 (Rt.fac 0 0 7 10 2) (.node (.node .leaf 158 (Rt.zq 0)
   .leaf) 160 (Rt.fac 0 0 7 13 2) .leaf)) 162 (Rt.fac 0 0 7 15 2) (.node (.node (.node .leaf 164 (Rt.fac 0 0 7 17 2)
   .leaf) 166 (Rt.fac 0 0 7 19 2) .leaf) 167 (Rt.fac 0 0 7 20 2) (.node .leaf 178 (Rt.fac 1 0 8 10 2) .leaf))) 179
   (Rt.fac 0 0 11 8 1) (.node (.node (.node (.node .leaf 180 (Rt.fac 1 0 8 12 2) .leaf) 181 (Rt.fac 1 0 8 13 2) .leaf)
   184 (Rt.fac 1 0 8 16 2) (.node .leaf 188 (Rt.fac 1 0 8 20 2) .leaf)) 202 (Rt.b4 0 0 1 2 5 (-1)) (.node (.node
   (.node .leaf 221 (Rt.fac 0 0 11 10 1) .leaf) 224 (Rt.b4 0 0 1 2 6 (-1)) .leaf) 227 (Rt.fac 3 10 17 0 0) (.node
   .leaf 245 (Rt.fac 0 0 11 14 2) .leaf)))) 247 (Rt.fac 0 0 11 16 2) (.node (.node (.node (.node (.node .leaf 265
   (Rt.fac 2 12 13 0 0) .leaf) 270 (Rt.fac 2 12 18 0 0) .leaf) 289 (Rt.fac 5 13 16 0 0) (.node .leaf 291 (Rt.fac 2 13
   18 0 0) .leaf)) 293 (Rt.fac 5 13 20 0 0) (.node (.node (.node .leaf 353 (Rt.fac 5 16 17 0 0) .leaf) 356 (Rt.fac 5
   16 20 0 0) .leaf) 377 (Rt.fac 5 17 20 0 0) (.node .leaf 397 (Rt.fac 6 18 19 0 0) .leaf))) 398 (Rt.fac 6 18 20 0 0)
   (.node (.node (.node (.node .leaf 486 (Rt.fac 0 1 2 3 2) .leaf) 490 (Rt.zq 0) .leaf) 496 (Rt.fac 0 1 2 13 2) (.node
   .leaf 500 (Rt.fac 0 1 2 17 2) .leaf)) 508 (Rt.zq 2) (.node (.node (.node .leaf 509 (Rt.fac 2 1 3 5 2) .leaf) 510
   (Rt.fac 0 1 6 3 1) .leaf) 511 (Rt.fac 0 1 7 3 1) (.node .leaf 512 (Rt.fac 1 3 8 1 0) .leaf)))))) 514 (Rt.fac 2 1 3
   10 2) (.node (.node (.node (.node (.node (.node (.node .leaf 515 (Rt.fac 0 1 11 3 1) .leaf) 517 (Rt.zq 2) .leaf)
   521 (Rt.fac 2 1 3 17 2) (.node (.node .leaf 522 (Rt.zq 2) .leaf) 523 (Rt.fac 2 1 3 19 2) .leaf)) 524 (Rt.fac 2 1 3
   20 2) (.node (.node (.node .leaf 538 Rt.zc .leaf) 556 (Rt.b4 0 0 1 2 6 1) .leaf) 557 (Rt.fac 0 1 11 5 1) (.node
   .leaf 558 (Rt.fac 2 1 12 5 1) .leaf))) 559 (Rt.fac 2 1 13 5 1) (.node (.node (.node (.node .leaf 563 (Rt.b4 0 0 2 3
   6 (-1)) .leaf) 564 (Rt.fac 2 1 18 5 1) .leaf) 574 (Rt.zq 0) (.node .leaf 575 (Rt.fac 0 1 6 8 2) .leaf)) 577 (Rt.fac
   0 1 6 10 2) (.node (.node (.node .leaf 578 (Rt.zq 0) .leaf) 579 (Rt.fac 0 1 6 12 2) .leaf) 580 (Rt.fac 0 1 6 13 2)
   (.node .leaf 582 (Rt.fac 0 1 6 15 2) .leaf)))) 584 (Rt.fac 0 1 6 17 2) (.node (.node (.node (.node (.node .leaf 596
   (Rt.fac 0 1 7 8 2) .leaf) 599 (Rt.zq 0) .leaf) 600 (Rt.fac 0 1 7 12 2) (.node .leaf 601 (Rt.fac 0 1 7 13 2) .leaf))
   605 (Rt.fac 0 1 7 17 2) (.node (.node (.node .leaf 607 (Rt.fac 0 1 7 19 2) .leaf) 619 (Rt.fac 4 8 10 1 0) .leaf)
   620 (Rt.fac 0 1 11 8 1) (.node .leaf 621 (Rt.fac 2 1 12 8 1) .leaf))) 622 (Rt.fac 2 1 13 8 1) (.node (.node (.node
   (.node .leaf 628 (Rt.fac 4 8 19 1 0) .leaf) 641 (Rt.fac 0 1 11 9 1) .leaf) 643 (Rt.fac 2 1 13 9 1) (.node .leaf 662
   (Rt.fac 0 1 11 10 1) .leaf)) 664 (Rt.fac 2 1 13 10 1) (.node (.node (.node .leaf 665 (Rt.b4 0 0 1 2 6 (-1)) .leaf)
   668 (Rt.fac 3 10 17 1 0) .leaf) 670 (Rt.fac 4 10 19 1 0) (.node .leaf 685 (Rt.fac 0 1 11 13 2) .leaf))))) 686
   (Rt.fac 0 1 11 14 2) (.node (.node (.node (.node (.node (.node .leaf 687 (Rt.fac 0 1 11 15 2) .leaf) 688 (Rt.fac 0
   1 11 16 2) .leaf) 689 (Rt.fac 0 1 11 17 2) (.node .leaf 692 (Rt.fac 0 1 11 20 2) .leaf)) 706 (Rt.zq 2) (.node
   (.node (.node .leaf 708 (Rt.fac 2 1 12 15 2) .leaf) 710 (Rt.fac 2 1 12 17 2) .leaf) 711 (Rt.zq 2) (.node .leaf 728
   (Rt.fac 2 1 13 14 2) .leaf))) 729 (Rt.fac 2 1 13 15 2) (.node (.node (.node (.node .leaf 730 (Rt.fac 2 1 13 16 2)
   .leaf) 731 (Rt.fac 2 1 13 17 2) .leaf) 732 (Rt.zq 2) (.node .leaf 733 (Rt.fac 2 1 13 19 2) .leaf)) 734 (Rt.fac 2 1
   13 20 2) (.node (.node (.node .leaf 752 (Rt.fac 5 14 17 1 0) .leaf) 753 (Rt.fac 2 1 18 14 1) .leaf) 754 (Rt.b4 2 0
   2 4 6 (-1)) (.node .leaf 755 (Rt.fac 5 14 20 1 0) .leaf)))) 773 (Rt.at (V.lv 3 4 6 0 2) 1) (.node (.node (.node
   (.node (.node .leaf 794 (Rt.fac 5 16 17 1 0) .leaf) 797 (Rt.fac 5 16 20 1 0) .leaf) 817 (Rt.at (V.lv 3 4 6 0 2) 1)
   (.node .leaf 818 (Rt.fac 5 17 20 1 0) .leaf)) 839 (Rt.fac 2 1 18 20 2) (.node (.node (.node .leaf 860 (Rt.fac 6 19
   20 1 0) .leaf) 952 (Rt.fac 0 2 7 3 1) .leaf) 956 (Rt.fac 0 2 11 3 1) (.node .leaf 958 (Rt.fac 2 3 13 2 0) .leaf)))
   1040 (Rt.zq 0) (.node (.node (.node (.node .leaf 1042 (Rt.fac 0 2 7 13 2) .leaf) 1046 (Rt.fac 0 2 7 17 2) .leaf)
   1049 (Rt.fac 0 2 7 20 2) (.node .leaf 1171 (Rt.fac 5 13 16 2 0) .leaf)) 1172 (Rt.fac 5 13 17 2 0) (.node (.node
   (.node .leaf 1173 (Rt.fac 2 13 18 2 0) .leaf) 1236 (Rt.b4 2 0 4 5 3 (-1)) .leaf) 1420 (Rt.zq 2) (.node .leaf 1438
   (Rt.b4 1 0 1 4 6 1) .leaf))))))) 1456 (Rt.fac 0 6 7 3 0) (.node (.node (.node (.node (.node (.node (.node (.node
   .leaf 1457 (Rt.fac 1 3 8 6 1) .leaf) 1460 (Rt.fac 0 6 11 3 0) .leaf) 1480 (Rt.fac 3 7 10 3 0) (.node (.node .leaf
   1481 (Rt.fac 0 7 11 3 0) .leaf) 1483 (Rt.fac 2 3 13 7 1) .leaf)) 1485 (Rt.b4 0 0 1 3 4 (-1)) (.node (.node (.node
   .leaf 1502 (Rt.fac 1 3 8 11 2) .leaf) 1503 (Rt.fac 1 3 8 12 2) .leaf) 1508 (Rt.fac 1 3 8 17 2) (.node .leaf 1509
   (Rt.fac 1 3 8 18 2) .leaf))) 1510 (Rt.fac 1 3 8 19 2) (.node (.node (.node (.node .leaf 1511 (Rt.fac 1 3 8 20 2)
   .leaf) 1552 (Rt.fac 4 10 19 3 0) .leaf) 1588 (Rt.zq 2) (.node .leaf 1592 (Rt.fac 2 3 12 17 2) .leaf)) 1593 (Rt.zq
   2) (.node (.node (.node .leaf 1594 (Rt.fac 2 3 12 19 2) .leaf) 1610 (Rt.fac 2 3 13 14 2) .leaf) 1613 (Rt.fac 2 3 13
   17 2) (.node .leaf 1614 (Rt.zq 2) .leaf)))) 1615 (Rt.fac 2 3 13 19 2) (.node (.node (.node (.node (.node .leaf 1636
   (Rt.b4 2 0 2 4 6 (-1)) .leaf) 1720 (Rt.fac 2 3 18 19 2) .leaf) 1721 (Rt.fac 2 3 18 20 2) (.node .leaf 1742 (Rt.fac
   6 19 20 3 0) .leaf)) 2008 (Rt.fac 2 4 13 11 1) (.node (.node (.node .leaf 2015 (Rt.fac 5 11 20 4 0) .leaf) 2055
   (Rt.zq 2) .leaf) 2057 (Rt.fac 2 4 13 20 2) (.node .leaf 2426 (Rt.at (V.lv 0 1 6 2 3) 1) .leaf))) 2432 (Rt.fac 3 10
   17 5 0) (.node (.node (.node (.node .leaf 2449 (Rt.fac 5 11 13 5 0) .leaf) 2453 (Rt.fac 5 11 17 5 0) .leaf) 2475
   (Rt.fac 2 12 18 5 0) (.node .leaf 2496 (Rt.fac 2 13 18 5 0) .leaf)) 2801 (Rt.fac 0 6 7 8 2) (.node (.node (.node
   .leaf 2803 (Rt.fac 0 6 7 10 2) .leaf) 2804 Rt.zc .leaf) 2812 (Rt.fac 0 6 7 19 2) (.node .leaf 2823 (Rt.b4 2 2 4 5 1
   1) .leaf))))) 2824 (Rt.fac 4 8 10 6 0) (.node (.node (.node (.node (.node (.node .leaf 2826 Rt.zc .leaf) 2827
   (Rt.b4 2 2 4 5 1 1) .leaf) 2833 (Rt.fac 4 8 19 6 0) (.node (.node .leaf 2845 (Rt.b4 5 2 5 6 1 1) .leaf) 2867
   (Rt.fac 0 6 11 10 1) .leaf)) 2869 (Rt.b4 5 2 5 6 1 (-1)) (.node (.node (.node .leaf 2870 Rt.zc .leaf) 2873 (Rt.fac
   3 10 17 6 0) .leaf) 2876 (Rt.b4 5 2 5 6 1 1) (.node .leaf 2889 (Rt.fac 0 6 11 12 2) .leaf))) 2890 (Rt.fac 0 6 11 13
   2) (.node (.node (.node (.node .leaf 2896 (Rt.fac 0 6 11 19 2) .leaf) 2911 (Rt.fac 2 12 13 6 0) .leaf) 2913 (Rt.b4
   0 1 2 3 4 (-1)) (.node .leaf 2917 (Rt.b4 4 1 4 6 2 (-1)) .leaf)) 2918 (Rt.at (V.lv 1 2 4 5 6) 1) (.node (.node
   (.node .leaf 2937 (Rt.fac 2 13 18 6 0) .leaf) 2939 (Rt.fac 5 13 20 6 0) .leaf) 3044 (Rt.fac 6 18 20 6 0) (.node
   .leaf 3265 (Rt.fac 3 7 10 8 1) .leaf)))) 3266 (Rt.fac 0 7 11 8 1) (.node (.node (.node (.node (.node .leaf 3267
   (Rt.b4 0 1 2 3 4 1) .leaf) 3274 (Rt.fac 4 8 19 7 0) .leaf) 3275 (Rt.at (V.lv 1 3 4 5 6) 1) (.node .leaf 3308
   (Rt.fac 0 7 11 10 1) .leaf)) 3314 Rt.zc (.node (.node (.node .leaf 3317 (Rt.fac 3 7 10 20 2) .leaf) 3331 (Rt.fac 0
   7 11 13 2) .leaf) 3335 (Rt.fac 0 7 11 17 2) (.node .leaf 3336 (Rt.fac 0 7 11 18 2) .leaf))) 3337 (Rt.fac 0 7 11 19
   2) (.node (.node (.node (.node .leaf 3352 (Rt.fac 2 12 13 7 0) .leaf) 3356 (Rt.fac 3 7 17 12 1) .leaf) 3374 (Rt.fac
   5 13 14 7 0) (.node .leaf 3376 (Rt.fac 5 13 16 7 0) .leaf)) 3377 (Rt.fac 3 7 17 13 1) (.node (.node (.node .leaf
   3380 (Rt.fac 5 13 20 7 0) .leaf) 3398 (Rt.fac 3 7 17 14 1) .leaf) 3440 (Rt.fac 3 7 17 16 1) (.node .leaf 3462
   (Rt.fac 3 7 17 18 2) .leaf)))))) 3463 (Rt.fac 3 7 17 19 2) (.node (.node (.node (.node (.node (.node (.node .leaf
   3464 (Rt.fac 3 7 17 20 2) .leaf) 3727 (Rt.fac 4 8 10 9 1) .leaf) 3749 (Rt.fac 4 8 10 11 2) (.node (.node .leaf 3751
   (Rt.fac 4 8 10 13 2) .leaf) 3758 (Rt.fac 4 8 10 20 2) .leaf)) 3772 (Rt.fac 5 11 13 8 0) (.node (.node (.node .leaf
   3773 (Rt.fac 5 11 14 8 0) .leaf) 3775 (Rt.fac 5 11 16 8 0) .leaf) 3776 (Rt.fac 5 11 17 8 0) (.node .leaf 3779
   (Rt.fac 5 11 20 8 0) .leaf))) 3793 (Rt.fac 2 12 13 8 0) (.node (.node (.node (.node .leaf 3798 (Rt.fac 2 12 18 8 0)
   .leaf) 3799 (Rt.fac 4 8 19 12 1) .leaf) 3800 (Rt.at (V.lv 1 2 4 5 6) 1) (.node .leaf 3817 (Rt.fac 5 13 16 8 0)
   .leaf)) 3819 (Rt.fac 2 13 18 8 0) (.node (.node (.node .leaf 3820 (Rt.fac 4 8 19 13 1) .leaf) 3821 (Rt.fac 5 13 20
   8 0) .leaf) 3839 (Rt.fac 5 14 17 8 0) (.node .leaf 3881 (Rt.fac 5 16 17 8 0) .leaf)))) 3884 (Rt.fac 5 16 20 8 0)
   (.node (.node (.node (.node (.node .leaf 3905 (Rt.fac 5 17 20 8 0) .leaf) 3925 (Rt.fac 4 8 19 18 1) .leaf) 3926
   (Rt.fac 6 18 20 8 0) (.node .leaf 4213 (Rt.fac 5 11 13 9 0) .leaf)) 4214 (Rt.fac 5 11 14 9 0) (.node (.node (.node
   .leaf 4217 (Rt.fac 5 11 17 9 0) .leaf) 4260 (Rt.fac 2 13 18 9 0) .leaf) 4262 (Rt.fac 5 13 20 9 0) (.node .leaf 4280
   (Rt.fac 5 14 17 9 0) .leaf))) 4367 (Rt.fac 6 18 20 9 0) (.node (.node (.node (.node .leaf 4654 (Rt.fac 5 11 13 10
   0) .leaf) 4655 (Rt.fac 5 11 14 10 0) .leaf) 4658 (Rt.fac 3 10 17 11 1) (.node .leaf 4660 (Rt.fac 4 10 19 11 1)
   .leaf)) 4701 (Rt.fac 2 13 18 10 0) (.node (.node (.node .leaf 4703 (Rt.fac 5 13 20 10 0) .leaf) 4723 (Rt.fac 4 10
   19 14 1) .leaf) 4786 (Rt.fac 3 10 17 19 2) (.node .leaf 4808 (Rt.fac 6 18 20 10 0) .leaf))))) 5116 (Rt.fac 2 12 13
   11 0) (.node (.node (.node (.node (.node (.node .leaf 5121 (Rt.fac 2 12 18 11 0) .leaf) 5122 (Rt.b4 5 2 3 6 4 1)
   .leaf) 5138 (Rt.zq 5) (.node .leaf 5139 (Rt.fac 5 11 13 15 2) .leaf)) 5140 Rt.zc (.node (.node (.node .leaf 5141
   (Rt.zq 5) .leaf) 5142 (Rt.fac 2 13 18 11 0) .leaf) 5143 (Rt.fac 5 11 13 19 2) (.node .leaf 5144 (Rt.zq 5) .leaf)))
   5162 Rt.zc (.node (.node (.node (.node .leaf 5165 (Rt.zq 5) .leaf) 5183 (Rt.fac 5 11 17 15 1) .leaf) 5204 (Rt.zq 5)
   (.node .leaf 5226 (Rt.fac 5 11 17 18 2) .leaf)) 5227 (Rt.fac 5 11 17 19 2) (.node (.node (.node .leaf 5228 (Rt.zq
   5) .leaf) 5248 (Rt.fac 6 18 19 11 0) .leaf) 5582 (Rt.fac 2 12 13 17 2) (.node .leaf 5584 (Rt.fac 2 12 13 19 2)
   .leaf)))) 5585 (Rt.fac 2 12 13 20 2) (.node (.node (.node (.node (.node .leaf 5624 (Rt.b4 5 2 3 6 4 1) .leaf) 5689
   (Rt.fac 2 12 18 19 2) .leaf) 5690 (Rt.fac 2 12 18 20 2) (.node .leaf 6044 (Rt.zq 5) .leaf)) 6046 (Rt.fac 5 13 14 19
   2) (.node (.node (.node .leaf 6047 Rt.zc .leaf) 6086 (Rt.zq 5) .leaf) 6087 (Rt.fac 2 13 18 16 1) (.node .leaf 6089
   (Rt.zq 5) .leaf))) 6109 (Rt.fac 5 13 17 19 2) (.node (.node (.node (.node .leaf 6110 (Rt.zq 5) .leaf) 6130 (Rt.fac
   2 13 18 19 2) .leaf) 6131 (Rt.fac 2 13 18 20 2) (.node .leaf 6152 (Rt.fac 5 13 20 19 1) .leaf)) 6551 (Rt.zq 5)
   (.node (.node (.node .leaf 6572 (Rt.fac 5 14 20 18 1) .leaf) 7433 Rt.zc .leaf) 7916 (Rt.fac 5 17 20 19 1) (.node
   .leaf 8357 Rt.zc .leaf))))))))
/-- Routes for the determinants of three facet normals. -/
def nl : KT Nr :=
    (.node (.node (.node (.node (.node (.node .leaf 23 (Nr.rot 0 0 4 2 1) .leaf) 24 (Nr.rot 1 1 3 0 6) .leaf) 25
   (Nr.rot 0 1 4 6 0) (.node .leaf 26 (Nr.rot 1 2 3 0 5) .leaf)) 27 (Nr.rot 2 0 1 4 2) (.node (.node .leaf 45 (Nr.rot
   1 1 3 0 6) .leaf) 46 (Nr.rot 2 0 2 4 1) (.node .leaf 47 (Nr.rot 0 2 5 3 0) .leaf))) 48 (Nr.rot 0 4 5 6 0) (.node
   (.node (.node (.node .leaf 67 (Nr.rot 0 1 6 4 3) .leaf) 68 (Nr.rot 0 3 6 2 1) .leaf) 69 (Nr.rot 2 1 3 6 0) (.node
   .leaf 89 (Nr.rot 1 2 3 0 5) .leaf)) 90 (Nr.rot 0 4 6 5 1) (.node (.node .leaf 111 (Nr.rot 0 5 6 4 2) .leaf) 486
   (Nr.rot 2 0 4 2 1) (.node .leaf 487 (Nr.rot 1 1 4 0 6) .leaf)))) 488 (Nr.rot 0 2 5 3 0) (.node (.node (.node (.node
   (.node .leaf 489 (Nr.rot 0 4 5 6 0) .leaf) 508 (Nr.rot 0 1 6 4 3) .leaf) 509 (Nr.rot 0 3 6 2 1) (.node .leaf 510
   Nr.atom .leaf)) 530 (Nr.rot 2 1 4 6 0) (.node (.node .leaf 531 (Nr.rot 0 4 6 5 1) .leaf) 552 (Nr.rot 0 5 6 4 2)
   (.node .leaf 949 (Nr.rot 0 1 6 4 3) .leaf))) 950 (Nr.rot 0 3 6 2 1) (.node (.node (.node (.node .leaf 951 (Nr.rot 1
   4 5 0 6) .leaf) 971 (Nr.rot 1 2 5 0 3) .leaf) 972 (Nr.rot 0 4 6 5 1) (.node .leaf 993 (Nr.rot 0 5 6 4 2) .leaf))
   1412 (Nr.rot 1 3 6 1 2) (.node (.node .leaf 1413 (Nr.rot 0 4 6 5 1) .leaf) 1434 (Nr.rot 0 5 6 4 2) (.node .leaf
   1875 (Nr.rot 0 5 6 4 2) .leaf)))))
/-- The data of the type. -/
local instance shape : Shape where
  nF := 7
  faces := [[0,1,2,3],[0,1,4],[0,2,4,5],[1,3,6],[1,4,6],[2,3,5,6],[4,5,6]]
  lines := [(0,4),(0,6),(1,3),(1,5),(1,6),(2,3),(2,4),(3,6),(4,5)]
  oriTab := [((0,0,1,2),1), ((0,0,1,3),1), ((0,0,2,3),-1), ((0,1,2,3),-1), ((1,0,1,4),-1), ((2,0,2,4),1), ((2,0,2,5),1), ((2,0,4,5),-1), ((2,2,4,5),-1), ((3,1,3,6),-1), ((4,1,4,6),1), ((5,2,3,5),1), ((5,2,3,6),1), ((5,2,5,6),-1), ((5,3,5,6),-1), ((6,4,5,6),1)]
  oriPos := 9047730554025037483103021170229146659858402174751387410340803634382977350112063916701615167010696489872535945175726782158174488861872107894398562648053438200777162937182742873810975474743312969421599045535881844856230874800208731650248916211216174844311135902963792630507971007051744611542597097347676330499926475004299292609484811056339668551433978263905689269607770014461480163146795979129698094849008184117336556253426767429996060095512797479183940103296944192017855247846719672349176598546404970953803330821606808401893674387444187978794545796179405609753120617916423337361383926144291817496974321294756272782667593038593508613701652983150128775060367785457769907805986470938980337510934288377968335891633146955264
  oriNeg := 579054755449176075348710347686550174921010523778254889379016622532493883112721782349333269343414841945380397438234782036100884785207009234415297794611634707268668947423899714384305729411310809607119129061783234621294923834412753619303478119192198220026608302257094860631370511142971716566680335550215288257699500511277446109403149581322488695528082637182157025908675524221742454248054073747674088630181848527366110231140718689678264073310558073250947885842396582940536985675764111903841069080769532647430724829550685401862436690221297482293634877101722787412179820889580678840394639963410208908132945732608937182286032603338479314814368298994242713308310511043205594399803421536578316222049198106737980505993992422457344
  quads := [(0,0,3,1,2),(2,0,5,2,4),(5,2,6,3,5)]
  tri := tri
  nl := nl
instance : ShapeOK := ⟨by decide +kernel, by decide +kernel⟩
instance : OriTabOK := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
instance : TabOK := ⟨by decide +kernel, by decide +kernel⟩
instance : LinesOK := ⟨by decide +kernel⟩
private theorem ori_B_0_2_3_5 {g : Geo} (hchir : 0 < Bq g 2 0 5 3) :
    0 < (1:ℝ) * Bq g 0 2 3 5 := by
      have e : Bq g 2 0 5 3 = (1:ℝ) * Bq g 0 2 3 5 := by bq_eq
      linarith [hchir, e]

private theorem ori_O_0_0_2_3 {g : Geo} (hF : FacOK g) (B_0_2_3_5 : 0 < (1:ℝ) * Bq g 0 2 3 5) :
    0 < (-1:ℝ) * Ar g 0 0 2 3 := by
      have e : Bq g 0 2 3 5 = (1:ℝ) * Bq g 0 2 3 5 := by bq_eq
      have := brk_rev hF 0 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_2_3_5])
      linarith

private theorem ori_O_2_0_2_5 {g : Geo} (hF : FacOK g) (B_0_2_3_5 : 0 < (1:ℝ) * Bq g 0 2 3 5) :
    0 < (1:ℝ) * Ar g 2 0 2 5 := by
      have e : Bq g 0 2 5 3 = (-1:ℝ) * Bq g 0 2 3 5 := by bq_eq
      have := brk_rev hF 2 0 2 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_2_3_5])
      linarith

private theorem ori_O_5_2_3_5 {g : Geo} (hF : FacOK g) (B_0_2_3_5 : 0 < (1:ℝ) * Bq g 0 2 3 5) :
    0 < (1:ℝ) * Ar g 5 2 3 5 := by
      have e : Bq g 2 3 5 0 = (-1:ℝ) * Bq g 0 2 3 5 := by bq_eq
      have := brk_rev hF 5 2 3 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_2_3_5])
      linarith

private theorem ori_B_0_2_3_4 {g : Geo} (hF : FacOK g) (O_0_0_2_3 : 0 < (-1:ℝ) * Ar g 0 0 2 3) :
    0 < (1:ℝ) * Bq g 0 2 3 4 := by
      have e : Bq g 0 2 3 4 = (1:ℝ) * Bq g 0 2 3 4 := by bq_eq
      have := brk_fwd hF 0 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_0_0_2_3
      rw [e] at this
      linarith

private theorem ori_B_0_2_3_6 {g : Geo} (hF : FacOK g) (O_0_0_2_3 : 0 < (-1:ℝ) * Ar g 0 0 2 3) :
    0 < (1:ℝ) * Bq g 0 2 3 6 := by
      have e : Bq g 0 2 3 6 = (1:ℝ) * Bq g 0 2 3 6 := by bq_eq
      have := brk_fwd hF 0 0 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_0_0_2_3
      rw [e] at this
      linarith

private theorem ori_B_0_1_2_5 {g : Geo} (hF : FacOK g) (O_2_0_2_5 : 0 < (1:ℝ) * Ar g 2 0 2 5) :
    0 < (-1:ℝ) * Bq g 0 1 2 5 := by
      have e : Bq g 0 2 5 1 = (1:ℝ) * Bq g 0 1 2 5 := by bq_eq
      have := brk_fwd hF 2 0 2 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_2_0_2_5
      rw [e] at this
      linarith

private theorem ori_B_0_2_5_6 {g : Geo} (hF : FacOK g) (O_2_0_2_5 : 0 < (1:ℝ) * Ar g 2 0 2 5) :
    0 < (-1:ℝ) * Bq g 0 2 5 6 := by
      have e : Bq g 0 2 5 6 = (1:ℝ) * Bq g 0 2 5 6 := by bq_eq
      have := brk_fwd hF 2 0 2 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_2_0_2_5
      rw [e] at this
      linarith

private theorem ori_B_1_2_3_5 {g : Geo} (hF : FacOK g) (O_5_2_3_5 : 0 < (1:ℝ) * Ar g 5 2 3 5) :
    0 < (1:ℝ) * Bq g 1 2 3 5 := by
      have e : Bq g 2 3 5 1 = (-1:ℝ) * Bq g 1 2 3 5 := by bq_eq
      have := brk_fwd hF 5 2 3 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_5_2_3_5
      rw [e] at this
      linarith

private theorem ori_B_2_3_4_5 {g : Geo} (hF : FacOK g) (O_5_2_3_5 : 0 < (1:ℝ) * Ar g 5 2 3 5) :
    0 < (1:ℝ) * Bq g 2 3 4 5 := by
      have e : Bq g 2 3 5 4 = (-1:ℝ) * Bq g 2 3 4 5 := by bq_eq
      have := brk_fwd hF 5 2 3 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_5_2_3_5
      rw [e] at this
      linarith

private theorem ori_O_0_0_1_2 {g : Geo} (hF : FacOK g) (B_0_1_2_5 : 0 < (-1:ℝ) * Bq g 0 1 2 5) :
    0 < (1:ℝ) * Ar g 0 0 1 2 := by
      have e : Bq g 0 1 2 5 = (1:ℝ) * Bq g 0 1 2 5 := by bq_eq
      have := brk_rev hF 0 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_1_2_5])
      linarith

private theorem ori_O_0_1_2_3 {g : Geo} (hF : FacOK g) (B_1_2_3_5 : 0 < (1:ℝ) * Bq g 1 2 3 5) :
    0 < (-1:ℝ) * Ar g 0 1 2 3 := by
      have e : Bq g 1 2 3 5 = (1:ℝ) * Bq g 1 2 3 5 := by bq_eq
      have := brk_rev hF 0 1 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_1_2_3_5])
      linarith

private theorem ori_O_2_0_2_4 {g : Geo} (hF : FacOK g) (B_0_2_3_4 : 0 < (1:ℝ) * Bq g 0 2 3 4) :
    0 < (1:ℝ) * Ar g 2 0 2 4 := by
      have e : Bq g 0 2 4 3 = (-1:ℝ) * Bq g 0 2 3 4 := by bq_eq
      have := brk_rev hF 2 0 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_2_3_4])
      linarith

private theorem ori_O_2_2_4_5 {g : Geo} (hF : FacOK g) (B_2_3_4_5 : 0 < (1:ℝ) * Bq g 2 3 4 5) :
    0 < (-1:ℝ) * Ar g 2 2 4 5 := by
      have e : Bq g 2 4 5 3 = (1:ℝ) * Bq g 2 3 4 5 := by bq_eq
      have := brk_rev hF 2 2 4 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_2_3_4_5])
      linarith

private theorem ori_O_5_2_3_6 {g : Geo} (hF : FacOK g) (B_0_2_3_6 : 0 < (1:ℝ) * Bq g 0 2 3 6) :
    0 < (1:ℝ) * Ar g 5 2 3 6 := by
      have e : Bq g 2 3 6 0 = (-1:ℝ) * Bq g 0 2 3 6 := by bq_eq
      have := brk_rev hF 5 2 3 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_2_3_6])
      linarith

private theorem ori_O_5_2_5_6 {g : Geo} (hF : FacOK g) (B_0_2_5_6 : 0 < (-1:ℝ) * Bq g 0 2 5 6) :
    0 < (-1:ℝ) * Ar g 5 2 5 6 := by
      have e : Bq g 2 5 6 0 = (-1:ℝ) * Bq g 0 2 5 6 := by bq_eq
      have := brk_rev hF 5 2 5 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_2_5_6])
      linarith

private theorem ori_B_0_1_2_4 {g : Geo} (hF : FacOK g) (O_0_0_1_2 : 0 < (1:ℝ) * Ar g 0 0 1 2) :
    0 < (-1:ℝ) * Bq g 0 1 2 4 := by
      have e : Bq g 0 1 2 4 = (1:ℝ) * Bq g 0 1 2 4 := by bq_eq
      have := brk_fwd hF 0 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_0_0_1_2
      rw [e] at this
      linarith

private theorem ori_B_0_1_2_6 {g : Geo} (hF : FacOK g) (O_0_0_1_2 : 0 < (1:ℝ) * Ar g 0 0 1 2) :
    0 < (-1:ℝ) * Bq g 0 1 2 6 := by
      have e : Bq g 0 1 2 6 = (1:ℝ) * Bq g 0 1 2 6 := by bq_eq
      have := brk_fwd hF 0 0 1 2 6 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_0_0_1_2
      rw [e] at this
      linarith

private theorem ori_B_1_2_3_4 {g : Geo} (hF : FacOK g) (O_0_1_2_3 : 0 < (-1:ℝ) * Ar g 0 1 2 3) :
    0 < (1:ℝ) * Bq g 1 2 3 4 := by
      have e : Bq g 1 2 3 4 = (1:ℝ) * Bq g 1 2 3 4 := by bq_eq
      have := brk_fwd hF 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_0_1_2_3
      rw [e] at this
      linarith

private theorem ori_B_1_2_3_6 {g : Geo} (hF : FacOK g) (O_0_1_2_3 : 0 < (-1:ℝ) * Ar g 0 1 2 3) :
    0 < (1:ℝ) * Bq g 1 2 3 6 := by
      have e : Bq g 1 2 3 6 = (1:ℝ) * Bq g 1 2 3 6 := by bq_eq
      have := brk_fwd hF 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_0_1_2_3
      rw [e] at this
      linarith

private theorem ori_B_0_2_4_6 {g : Geo} (hF : FacOK g) (O_2_0_2_4 : 0 < (1:ℝ) * Ar g 2 0 2 4) :
    0 < (-1:ℝ) * Bq g 0 2 4 6 := by
      have e : Bq g 0 2 4 6 = (1:ℝ) * Bq g 0 2 4 6 := by bq_eq
      have := brk_fwd hF 2 0 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_2_0_2_4
      rw [e] at this
      linarith

private theorem ori_B_1_2_4_5 {g : Geo} (hF : FacOK g) (O_2_2_4_5 : 0 < (-1:ℝ) * Ar g 2 2 4 5) :
    0 < (-1:ℝ) * Bq g 1 2 4 5 := by
      have e : Bq g 2 4 5 1 = (-1:ℝ) * Bq g 1 2 4 5 := by bq_eq
      have := brk_fwd hF 2 2 4 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_2_2_4_5
      rw [e] at this
      linarith

private theorem ori_B_2_4_5_6 {g : Geo} (hF : FacOK g) (O_2_2_4_5 : 0 < (-1:ℝ) * Ar g 2 2 4 5) :
    0 < (1:ℝ) * Bq g 2 4 5 6 := by
      have e : Bq g 2 4 5 6 = (1:ℝ) * Bq g 2 4 5 6 := by bq_eq
      have := brk_fwd hF 2 2 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_2_2_4_5
      rw [e] at this
      linarith

private theorem ori_B_2_3_4_6 {g : Geo} (hF : FacOK g) (O_5_2_3_6 : 0 < (1:ℝ) * Ar g 5 2 3 6) :
    0 < (1:ℝ) * Bq g 2 3 4 6 := by
      have e : Bq g 2 3 6 4 = (-1:ℝ) * Bq g 2 3 4 6 := by bq_eq
      have := brk_fwd hF 5 2 3 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_5_2_3_6
      rw [e] at this
      linarith

private theorem ori_B_1_2_5_6 {g : Geo} (hF : FacOK g) (O_5_2_5_6 : 0 < (-1:ℝ) * Ar g 5 2 5 6) :
    0 < (-1:ℝ) * Bq g 1 2 5 6 := by
      have e : Bq g 2 5 6 1 = (-1:ℝ) * Bq g 1 2 5 6 := by bq_eq
      have := brk_fwd hF 5 2 5 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_5_2_5_6
      rw [e] at this
      linarith

private theorem ori_O_1_0_1_4 {g : Geo} (hF : FacOK g) (B_0_1_2_4 : 0 < (-1:ℝ) * Bq g 0 1 2 4) :
    0 < (-1:ℝ) * Ar g 1 0 1 4 := by
      have e : Bq g 0 1 4 2 = (-1:ℝ) * Bq g 0 1 2 4 := by bq_eq
      have := brk_rev hF 1 0 1 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_1_2_4])
      linarith

private theorem ori_O_3_1_3_6 {g : Geo} (hF : FacOK g) (B_1_2_3_6 : 0 < (1:ℝ) * Bq g 1 2 3 6) :
    0 < (-1:ℝ) * Ar g 3 1 3 6 := by
      have e : Bq g 1 3 6 2 = (1:ℝ) * Bq g 1 2 3 6 := by bq_eq
      have := brk_rev hF 3 1 3 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_1_2_3_6])
      linarith

private theorem ori_O_6_4_5_6 {g : Geo} (hF : FacOK g) (B_2_4_5_6 : 0 < (1:ℝ) * Bq g 2 4 5 6) :
    0 < (1:ℝ) * Ar g 6 4 5 6 := by
      have e : Bq g 4 5 6 2 = (-1:ℝ) * Bq g 2 4 5 6 := by bq_eq
      have := brk_rev hF 6 4 5 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_2_4_5_6])
      linarith

private theorem ori_B_0_1_3_4 {g : Geo} (hF : FacOK g) (O_1_0_1_4 : 0 < (-1:ℝ) * Ar g 1 0 1 4) :
    0 < (-1:ℝ) * Bq g 0 1 3 4 := by
      have e : Bq g 0 1 4 3 = (-1:ℝ) * Bq g 0 1 3 4 := by bq_eq
      have := brk_fwd hF 1 0 1 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_1_0_1_4
      rw [e] at this
      linarith

private theorem ori_B_0_1_4_5 {g : Geo} (hF : FacOK g) (O_1_0_1_4 : 0 < (-1:ℝ) * Ar g 1 0 1 4) :
    0 < (1:ℝ) * Bq g 0 1 4 5 := by
      have e : Bq g 0 1 4 5 = (1:ℝ) * Bq g 0 1 4 5 := by bq_eq
      have := brk_fwd hF 1 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_1_0_1_4
      rw [e] at this
      linarith

private theorem ori_B_0_1_4_6 {g : Geo} (hF : FacOK g) (O_1_0_1_4 : 0 < (-1:ℝ) * Ar g 1 0 1 4) :
    0 < (1:ℝ) * Bq g 0 1 4 6 := by
      have e : Bq g 0 1 4 6 = (1:ℝ) * Bq g 0 1 4 6 := by bq_eq
      have := brk_fwd hF 1 0 1 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_1_0_1_4
      rw [e] at this
      linarith

private theorem ori_B_0_1_3_6 {g : Geo} (hF : FacOK g) (O_3_1_3_6 : 0 < (-1:ℝ) * Ar g 3 1 3 6) :
    0 < (-1:ℝ) * Bq g 0 1 3 6 := by
      have e : Bq g 1 3 6 0 = (-1:ℝ) * Bq g 0 1 3 6 := by bq_eq
      have := brk_fwd hF 3 1 3 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_3_1_3_6
      rw [e] at this
      linarith

private theorem ori_B_1_3_4_6 {g : Geo} (hF : FacOK g) (O_3_1_3_6 : 0 < (-1:ℝ) * Ar g 3 1 3 6) :
    0 < (-1:ℝ) * Bq g 1 3 4 6 := by
      have e : Bq g 1 3 6 4 = (-1:ℝ) * Bq g 1 3 4 6 := by bq_eq
      have := brk_fwd hF 3 1 3 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_3_1_3_6
      rw [e] at this
      linarith

private theorem ori_B_1_3_5_6 {g : Geo} (hF : FacOK g) (O_3_1_3_6 : 0 < (-1:ℝ) * Ar g 3 1 3 6) :
    0 < (-1:ℝ) * Bq g 1 3 5 6 := by
      have e : Bq g 1 3 6 5 = (-1:ℝ) * Bq g 1 3 5 6 := by bq_eq
      have := brk_fwd hF 3 1 3 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_3_1_3_6
      rw [e] at this
      linarith

private theorem ori_B_0_4_5_6 {g : Geo} (hF : FacOK g) (O_6_4_5_6 : 0 < (1:ℝ) * Ar g 6 4 5 6) :
    0 < (1:ℝ) * Bq g 0 4 5 6 := by
      have e : Bq g 4 5 6 0 = (-1:ℝ) * Bq g 0 4 5 6 := by bq_eq
      have := brk_fwd hF 6 4 5 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_6_4_5_6
      rw [e] at this
      linarith

private theorem ori_B_1_4_5_6 {g : Geo} (hF : FacOK g) (O_6_4_5_6 : 0 < (1:ℝ) * Ar g 6 4 5 6) :
    0 < (1:ℝ) * Bq g 1 4 5 6 := by
      have e : Bq g 4 5 6 1 = (-1:ℝ) * Bq g 1 4 5 6 := by bq_eq
      have := brk_fwd hF 6 4 5 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_6_4_5_6
      rw [e] at this
      linarith

private theorem ori_B_3_4_5_6 {g : Geo} (hF : FacOK g) (O_6_4_5_6 : 0 < (1:ℝ) * Ar g 6 4 5 6) :
    0 < (1:ℝ) * Bq g 3 4 5 6 := by
      have e : Bq g 4 5 6 3 = (-1:ℝ) * Bq g 3 4 5 6 := by bq_eq
      have := brk_fwd hF 6 4 5 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_6_4_5_6
      rw [e] at this
      linarith

private theorem ori_O_0_0_1_3 {g : Geo} (hF : FacOK g) (B_0_1_3_4 : 0 < (-1:ℝ) * Bq g 0 1 3 4) :
    0 < (1:ℝ) * Ar g 0 0 1 3 := by
      have e : Bq g 0 1 3 4 = (1:ℝ) * Bq g 0 1 3 4 := by bq_eq
      have := brk_rev hF 0 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_1_3_4])
      linarith

private theorem ori_O_2_0_4_5 {g : Geo} (hF : FacOK g) (B_0_1_4_5 : 0 < (1:ℝ) * Bq g 0 1 4 5) :
    0 < (-1:ℝ) * Ar g 2 0 4 5 := by
      have e : Bq g 0 4 5 1 = (1:ℝ) * Bq g 0 1 4 5 := by bq_eq
      have := brk_rev hF 2 0 4 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_1_4_5])
      linarith

private theorem ori_O_4_1_4_6 {g : Geo} (hF : FacOK g) (B_0_1_4_6 : 0 < (1:ℝ) * Bq g 0 1 4 6) :
    0 < (1:ℝ) * Ar g 4 1 4 6 := by
      have e : Bq g 1 4 6 0 = (-1:ℝ) * Bq g 0 1 4 6 := by bq_eq
      have := brk_rev hF 4 1 4 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_1_4_6])
      linarith

private theorem ori_O_5_3_5_6 {g : Geo} (hF : FacOK g) (B_1_3_5_6 : 0 < (-1:ℝ) * Bq g 1 3 5 6) :
    0 < (-1:ℝ) * Ar g 5 3 5 6 := by
      have e : Bq g 3 5 6 1 = (-1:ℝ) * Bq g 1 3 5 6 := by bq_eq
      have := brk_rev hF 5 3 5 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_1_3_5_6])
      linarith

private theorem ori_B_0_1_3_5 {g : Geo} (hF : FacOK g) (O_0_0_1_3 : 0 < (1:ℝ) * Ar g 0 0 1 3) :
    0 < (-1:ℝ) * Bq g 0 1 3 5 := by
      have e : Bq g 0 1 3 5 = (1:ℝ) * Bq g 0 1 3 5 := by bq_eq
      have := brk_fwd hF 0 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_0_0_1_3
      rw [e] at this
      linarith

private theorem ori_B_0_3_4_5 {g : Geo} (hF : FacOK g) (O_2_0_4_5 : 0 < (-1:ℝ) * Ar g 2 0 4 5) :
    0 < (1:ℝ) * Bq g 0 3 4 5 := by
      have e : Bq g 0 4 5 3 = (1:ℝ) * Bq g 0 3 4 5 := by bq_eq
      have := brk_fwd hF 2 0 4 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_2_0_4_5
      rw [e] at this
      linarith

private theorem ori_B_1_2_4_6 {g : Geo} (hF : FacOK g) (O_4_1_4_6 : 0 < (1:ℝ) * Ar g 4 1 4 6) :
    0 < (-1:ℝ) * Bq g 1 2 4 6 := by
      have e : Bq g 1 4 6 2 = (1:ℝ) * Bq g 1 2 4 6 := by bq_eq
      have := brk_fwd hF 4 1 4 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_4_1_4_6
      rw [e] at this
      linarith

private theorem ori_B_0_3_5_6 {g : Geo} (hF : FacOK g) (O_5_3_5_6 : 0 < (-1:ℝ) * Ar g 5 3 5 6) :
    0 < (-1:ℝ) * Bq g 0 3 5 6 := by
      have e : Bq g 3 5 6 0 = (-1:ℝ) * Bq g 0 3 5 6 := by bq_eq
      have := brk_fwd hF 5 3 5 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_5_3_5_6
      rw [e] at this
      linarith

set_option maxHeartbeats 0 in
/-- **The orientation chain**: the chirality `0 < Bq g 2 0 5 3` ([2053]) forces all 16 orientations (generated by `mkori08.py 2 0 5 3`). -/
theorem oriOK_of_chir {g : Geo} (hF : FacOK g) (hchir : 0 < Bq g 2 0 5 3) : OriOK g := by
  have B_0_2_3_5 : 0 < (1:ℝ) * Bq g 0 2 3 5 :=
    ori_B_0_2_3_5 hchir
  have O_0_0_2_3 : 0 < (-1:ℝ) * Ar g 0 0 2 3 :=
    ori_O_0_0_2_3 hF B_0_2_3_5
  have O_2_0_2_5 : 0 < (1:ℝ) * Ar g 2 0 2 5 :=
    ori_O_2_0_2_5 hF B_0_2_3_5
  have O_5_2_3_5 : 0 < (1:ℝ) * Ar g 5 2 3 5 :=
    ori_O_5_2_3_5 hF B_0_2_3_5
  have B_0_2_3_4 : 0 < (1:ℝ) * Bq g 0 2 3 4 :=
    ori_B_0_2_3_4 hF O_0_0_2_3
  have B_0_2_3_6 : 0 < (1:ℝ) * Bq g 0 2 3 6 :=
    ori_B_0_2_3_6 hF O_0_0_2_3
  have B_0_1_2_5 : 0 < (-1:ℝ) * Bq g 0 1 2 5 :=
    ori_B_0_1_2_5 hF O_2_0_2_5
  have B_0_2_5_6 : 0 < (-1:ℝ) * Bq g 0 2 5 6 :=
    ori_B_0_2_5_6 hF O_2_0_2_5
  have B_1_2_3_5 : 0 < (1:ℝ) * Bq g 1 2 3 5 :=
    ori_B_1_2_3_5 hF O_5_2_3_5
  have B_2_3_4_5 : 0 < (1:ℝ) * Bq g 2 3 4 5 :=
    ori_B_2_3_4_5 hF O_5_2_3_5
  have O_0_0_1_2 : 0 < (1:ℝ) * Ar g 0 0 1 2 :=
    ori_O_0_0_1_2 hF B_0_1_2_5
  have O_0_1_2_3 : 0 < (-1:ℝ) * Ar g 0 1 2 3 :=
    ori_O_0_1_2_3 hF B_1_2_3_5
  have O_2_0_2_4 : 0 < (1:ℝ) * Ar g 2 0 2 4 :=
    ori_O_2_0_2_4 hF B_0_2_3_4
  have O_2_2_4_5 : 0 < (-1:ℝ) * Ar g 2 2 4 5 :=
    ori_O_2_2_4_5 hF B_2_3_4_5
  have O_5_2_3_6 : 0 < (1:ℝ) * Ar g 5 2 3 6 :=
    ori_O_5_2_3_6 hF B_0_2_3_6
  have O_5_2_5_6 : 0 < (-1:ℝ) * Ar g 5 2 5 6 :=
    ori_O_5_2_5_6 hF B_0_2_5_6
  have B_0_1_2_4 : 0 < (-1:ℝ) * Bq g 0 1 2 4 :=
    ori_B_0_1_2_4 hF O_0_0_1_2
  have B_0_1_2_6 : 0 < (-1:ℝ) * Bq g 0 1 2 6 :=
    ori_B_0_1_2_6 hF O_0_0_1_2
  have B_1_2_3_4 : 0 < (1:ℝ) * Bq g 1 2 3 4 :=
    ori_B_1_2_3_4 hF O_0_1_2_3
  have B_1_2_3_6 : 0 < (1:ℝ) * Bq g 1 2 3 6 :=
    ori_B_1_2_3_6 hF O_0_1_2_3
  have B_0_2_4_6 : 0 < (-1:ℝ) * Bq g 0 2 4 6 :=
    ori_B_0_2_4_6 hF O_2_0_2_4
  have B_1_2_4_5 : 0 < (-1:ℝ) * Bq g 1 2 4 5 :=
    ori_B_1_2_4_5 hF O_2_2_4_5
  have B_2_4_5_6 : 0 < (1:ℝ) * Bq g 2 4 5 6 :=
    ori_B_2_4_5_6 hF O_2_2_4_5
  have B_2_3_4_6 : 0 < (1:ℝ) * Bq g 2 3 4 6 :=
    ori_B_2_3_4_6 hF O_5_2_3_6
  have B_1_2_5_6 : 0 < (-1:ℝ) * Bq g 1 2 5 6 :=
    ori_B_1_2_5_6 hF O_5_2_5_6
  have O_1_0_1_4 : 0 < (-1:ℝ) * Ar g 1 0 1 4 :=
    ori_O_1_0_1_4 hF B_0_1_2_4
  have O_3_1_3_6 : 0 < (-1:ℝ) * Ar g 3 1 3 6 :=
    ori_O_3_1_3_6 hF B_1_2_3_6
  have O_6_4_5_6 : 0 < (1:ℝ) * Ar g 6 4 5 6 :=
    ori_O_6_4_5_6 hF B_2_4_5_6
  have B_0_1_3_4 : 0 < (-1:ℝ) * Bq g 0 1 3 4 :=
    ori_B_0_1_3_4 hF O_1_0_1_4
  have B_0_1_4_5 : 0 < (1:ℝ) * Bq g 0 1 4 5 :=
    ori_B_0_1_4_5 hF O_1_0_1_4
  have B_0_1_4_6 : 0 < (1:ℝ) * Bq g 0 1 4 6 :=
    ori_B_0_1_4_6 hF O_1_0_1_4
  have B_0_1_3_6 : 0 < (-1:ℝ) * Bq g 0 1 3 6 :=
    ori_B_0_1_3_6 hF O_3_1_3_6
  have B_1_3_4_6 : 0 < (-1:ℝ) * Bq g 1 3 4 6 :=
    ori_B_1_3_4_6 hF O_3_1_3_6
  have B_1_3_5_6 : 0 < (-1:ℝ) * Bq g 1 3 5 6 :=
    ori_B_1_3_5_6 hF O_3_1_3_6
  have B_0_4_5_6 : 0 < (1:ℝ) * Bq g 0 4 5 6 :=
    ori_B_0_4_5_6 hF O_6_4_5_6
  have B_1_4_5_6 : 0 < (1:ℝ) * Bq g 1 4 5 6 :=
    ori_B_1_4_5_6 hF O_6_4_5_6
  have B_3_4_5_6 : 0 < (1:ℝ) * Bq g 3 4 5 6 :=
    ori_B_3_4_5_6 hF O_6_4_5_6
  have O_0_0_1_3 : 0 < (1:ℝ) * Ar g 0 0 1 3 :=
    ori_O_0_0_1_3 hF B_0_1_3_4
  have O_2_0_4_5 : 0 < (-1:ℝ) * Ar g 2 0 4 5 :=
    ori_O_2_0_4_5 hF B_0_1_4_5
  have O_4_1_4_6 : 0 < (1:ℝ) * Ar g 4 1 4 6 :=
    ori_O_4_1_4_6 hF B_0_1_4_6
  have O_5_3_5_6 : 0 < (-1:ℝ) * Ar g 5 3 5 6 :=
    ori_O_5_3_5_6 hF B_1_3_5_6
  have B_0_1_3_5 : 0 < (-1:ℝ) * Bq g 0 1 3 5 :=
    ori_B_0_1_3_5 hF O_0_0_1_3
  have B_0_3_4_5 : 0 < (1:ℝ) * Bq g 0 3 4 5 :=
    ori_B_0_3_4_5 hF O_2_0_4_5
  have B_1_2_4_6 : 0 < (-1:ℝ) * Bq g 1 2 4 6 :=
    ori_B_1_2_4_6 hF O_4_1_4_6
  have B_0_3_5_6 : 0 < (-1:ℝ) * Bq g 0 3 5 6 :=
    ori_B_0_3_5_6 hF O_5_3_5_6
  intro e he
  simp only [Shape.oriTab, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine perms6_sound g _ _ _ _ _ ?_ <;> push_cast <;> assumption


end Minimality.H08.SAT
