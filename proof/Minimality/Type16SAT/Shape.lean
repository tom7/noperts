module
public import Minimality.SignSAT.Rows
/-!
# Type 16: the data for the shared sign-matrix SAT bridge (`Minimality.SignSAT`)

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
namespace Minimality.H16.SAT
open Minimality.H29.SAT Minimality.SATTree Minimality.SignSAT
/-- Routes for the determinants of three differences. -/
def tri : KT Rt :=
    (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf 23 (Rt.fac 0 1 2 0 0) .leaf) 24
   (Rt.fac 2 1 3 0 0) (.node .leaf 25 (Rt.fac 0 1 4 0 0) .leaf)) 26 (Rt.at (V.br 0 1 2 6) (-1)) (.node (.node .leaf 27
   Rt.zc .leaf) 28 (Rt.b4 0 0 2 3 1 (-1)) (.node .leaf 29 (Rt.b4 2 0 2 4 1 (-1)) .leaf))) 30 (Rt.b4 0 0 2 5 1 (-1))
   (.node (.node (.node .leaf 31 (Rt.at (V.br 0 1 2 6) (-1)) .leaf) 32 (Rt.fac 0 1 11 0 0) (.node .leaf 33 (Rt.fac 2 1
   12 0 0) .leaf)) 34 (Rt.fac 0 1 13 0 0) (.node (.node .leaf 35 (Rt.at (V.br 0 1 2 6) (-1)) .leaf) 37 (Rt.fac 0 1 16
   0 0) (.node .leaf 39 (Rt.at (V.lv 0 1 2 4 5) 1) .leaf)))) 41 (Rt.at (V.lv 0 1 2 5 6) 1) (.node (.node (.node (.node
   .leaf 45 (Rt.at (V.br 0 1 3 4) (-1)) .leaf) 46 (Rt.fac 0 2 4 0 0) (.node .leaf 47 (Rt.fac 3 2 5 0 0) .leaf)) 48
   (Rt.b4 0 0 2 3 1 1) (.node (.node .leaf 49 Rt.zc .leaf) 50 (Rt.at (V.br 0 1 3 4) (-1)) (.node .leaf 51 (Rt.b4 0 0 3
   5 1 (-1)) .leaf))) 52 (Rt.b4 1 1 3 6 0 1) (.node (.node (.node .leaf 53 (Rt.fac 0 2 11 0 0) .leaf) 55 (Rt.fac 0 2
   13 0 0) (.node .leaf 56 (Rt.at (V.lv 0 1 3 2 6) 1) .leaf)) 58 (Rt.fac 0 2 16 0 0) (.node (.node .leaf 59 (Rt.fac 3
   2 17 0 0) .leaf) 62 (Rt.at (V.lv 0 1 3 5 6) 1) (.node .leaf 67 (Rt.b4 5 1 4 5 0 1) .leaf))))) 68 (Rt.fac 4 3 5 0 0)
   (.node (.node (.node (.node (.node .leaf 69 (Rt.b4 2 0 2 4 1 1) .leaf) 70 (Rt.at (V.br 0 1 3 4) 1) (.node .leaf 71
   Rt.zc .leaf)) 72 (Rt.b4 5 1 4 5 0 1) (.node (.node .leaf 73 (Rt.b4 4 0 4 6 1 (-1)) .leaf) 75 (Rt.fac 2 3 12 0 0)
   (.node .leaf 81 (Rt.b4 5 1 4 5 0 1) .leaf))) 82 (Rt.fac 4 3 19 0 0) (.node (.node (.node .leaf 83 (Rt.at (V.lv 0 1
   4 5 6) 1) .leaf) 89 (Rt.b4 1 1 5 6 0 1) (.node .leaf 92 (Rt.b4 5 1 4 5 0 (-1)) .leaf)) 93 Rt.zc (.node (.node .leaf
   94 (Rt.b4 1 1 5 6 0 1) .leaf) 95 (Rt.fac 0 4 11 0 0) (.node .leaf 97 (Rt.fac 0 4 13 0 0) .leaf)))) 100 (Rt.fac 0 4
   16 0 0) (.node (.node (.node (.node .leaf 101 (Rt.at (V.lv 0 1 5 3 6) 1) .leaf) 102 (Rt.b4 5 1 4 5 0 1) (.node
   .leaf 104 (Rt.b4 1 1 5 6 0 1) .leaf)) 111 (Rt.at (V.br 0 1 2 6) 1) (.node (.node .leaf 112 (Rt.b4 1 1 3 6 0 (-1))
   .leaf) 113 (Rt.b4 4 0 4 6 1 1) (.node .leaf 114 (Rt.b4 1 1 5 6 0 (-1)) .leaf))) 115 Rt.zc (.node (.node (.node
   .leaf 117 (Rt.at (V.lv 0 1 6 2 4) 1) .leaf) 119 (Rt.at (V.br 0 1 2 6) (-1)) (.node .leaf 121 (Rt.at (V.lv 0 1 6 3
   5) 1) .leaf)) 122 (Rt.fac 3 5 17 0 0) (.node (.node .leaf 123 (Rt.at (V.lv 0 1 6 4 5) 1) .leaf) 124 (Rt.fac 4 5 19
   0 0) .leaf))))) 125 (Rt.b4 1 1 5 6 0 1) (.node (.node (.node (.node (.node (.node .leaf 133 (Rt.b4 0 0 2 3 1 (-1))
   .leaf) 134 (Rt.b4 2 0 2 4 1 (-1)) (.node .leaf 135 (Rt.b4 0 0 2 5 1 (-1)) .leaf)) 136 (Rt.at (V.br 0 1 2 6) (-1))
   (.node (.node .leaf 137 (Rt.b4 0 0 2 3 1 (-1)) .leaf) 138 (Rt.b4 2 0 2 4 1 (-1)) (.node .leaf 139 (Rt.b4 0 0 2 5 1
   (-1)) .leaf))) 140 (Rt.at (V.br 0 1 2 6) (-1)) (.node (.node (.node .leaf 142 (Rt.at (V.lv 0 1 2 3 5) 1) .leaf) 155
   (Rt.at (V.br 0 1 3 4) (-1)) (.node .leaf 156 (Rt.fac 1 7 9 0 0) .leaf)) 157 (Rt.fac 1 7 10 0 0) (.node (.node .leaf
   158 (Rt.b4 0 0 2 3 1 (-1)) .leaf) 159 (Rt.at (V.lv 0 1 3 2 4) 1) (.node .leaf 160 (Rt.at (V.lv 0 1 3 2 5) 1)
   .leaf)))) 161 (Rt.at (V.lv 0 1 3 2 6) 1) (.node (.node (.node (.node .leaf 162 (Rt.at (V.br 0 1 3 4) (-1)) .leaf)
   163 (Rt.fac 1 7 16 0 0) (.node .leaf 164 (Rt.fac 1 7 17 0 0) .leaf)) 167 (Rt.fac 1 7 20 0 0) (.node (.node .leaf
   177 (Rt.fac 5 8 9 0 0) .leaf) 178 (Rt.fac 6 8 10 0 0) (.node .leaf 179 (Rt.at (V.lv 0 1 4 2 3) 1) .leaf))) 180
   (Rt.b4 2 0 2 4 1 (-1)) (.node (.node (.node .leaf 181 (Rt.at (V.lv 0 1 4 2 5) 1) .leaf) 183 (Rt.at (V.br 0 1 3 4)
   (-1)) (.node .leaf 184 (Rt.at (V.lv 0 1 4 3 5) 1) .leaf)) 185 (Rt.at (V.lv 0 1 4 3 6) 1) (.node (.node .leaf 186
   (Rt.fac 5 8 18 0 0) .leaf) 187 (Rt.fac 6 8 19 0 0) (.node .leaf 188 (Rt.at (V.lv 0 1 4 5 6) 1) .leaf))))) 199
   (Rt.fac 1 9 10 0 0) (.node (.node (.node (.node (.node .leaf 201 (Rt.at (V.lv 0 1 5 2 4) 1) .leaf) 202 (Rt.b4 0 0 2
   5 1 (-1)) (.node .leaf 205 (Rt.fac 1 9 16 0 0) .leaf)) 206 (Rt.fac 1 9 17 0 0) (.node (.node .leaf 207 (Rt.fac 5 9
   18 0 0) .leaf) 209 (Rt.fac 1 9 20 0 0) (.node .leaf 224 (Rt.at (V.br 0 1 2 6) (-1)) .leaf))) 225 (Rt.at (V.lv 0 1 6
   3 4) 1) (.node (.node (.node .leaf 226 (Rt.fac 1 10 16 0 0) .leaf) 227 (Rt.fac 1 10 17 0 0) (.node .leaf 228 (Rt.at
   (V.lv 0 1 6 4 5) 1) .leaf)) 229 (Rt.fac 6 10 19 0 0) (.node (.node .leaf 230 (Rt.fac 1 10 20 0 0) .leaf) 244
   (Rt.fac 0 11 13 0 0) (.node .leaf 247 (Rt.fac 0 11 16 0 0) .leaf)))) 271 (Rt.at (V.lv 2 4 6 0 1) 1) (.node (.node
   (.node (.node .leaf 289 (Rt.fac 0 13 16 0 0) .leaf) 290 (Rt.at (V.mv 0 13 17) 1) (.node .leaf 310 (Rt.at (V.mv 0 14
   16) 1) .leaf)) 312 (Rt.at (V.mv 0 14 18) 1) (.node (.node .leaf 313 (Rt.at (V.lv 2 4 6 0 1) 1) .leaf) 331 (Rt.at
   (V.lv 3 4 5 0 1) 1) (.node .leaf 353 (Rt.fac 1 16 17 0 0) .leaf))) 354 (Rt.at (V.lv 3 4 5 0 1) 1) (.node (.node
   (.node .leaf 356 (Rt.fac 1 16 20 0 0) .leaf) 377 (Rt.fac 1 17 20 0 0) (.node .leaf 397 (Rt.at (V.lv 4 5 6 0 1) 1)
   .leaf)) 419 (Rt.at (V.lv 4 5 6 0 1) 1) (.node (.node .leaf 486 (Rt.fac 0 1 2 3 2) .leaf) 487 (Rt.zq 0) .leaf))))))
   488 (Rt.fac 0 1 2 5 2) (.node (.node (.node (.node (.node (.node (.node .leaf 489 (Rt.fac 0 1 2 6 2) .leaf) 490
   (Rt.fac 0 1 2 7 2) (.node .leaf 491 (Rt.fac 0 1 2 8 2) .leaf)) 492 (Rt.fac 0 1 2 9 2) (.node (.node .leaf 493
   (Rt.fac 0 1 2 10 2) .leaf) 494 Rt.zc (.node .leaf 495 (Rt.fac 0 1 2 12 2) .leaf))) 496 (Rt.zq 0) (.node (.node
   (.node .leaf 497 (Rt.fac 0 1 2 14 2) .leaf) 498 (Rt.fac 0 1 2 15 2) (.node .leaf 499 (Rt.zq 0) .leaf)) 500 (Rt.fac
   0 1 2 17 2) (.node (.node .leaf 501 (Rt.fac 0 1 2 18 2) .leaf) 502 (Rt.fac 0 1 2 19 2) (.node .leaf 503 (Rt.fac 0 1
   2 20 2) .leaf)))) 508 (Rt.fac 0 1 4 3 1) (.node (.node (.node (.node .leaf 509 (Rt.fac 2 1 3 5 2) .leaf) 510
   (Rt.fac 2 1 3 6 2) (.node .leaf 511 (Rt.fac 2 1 3 7 2) .leaf)) 512 (Rt.fac 2 1 3 8 2) (.node (.node .leaf 513
   (Rt.fac 2 1 3 9 2) .leaf) 514 (Rt.fac 2 1 3 10 2) (.node .leaf 515 (Rt.fac 0 1 11 3 1) .leaf))) 516 Rt.zc (.node
   (.node (.node .leaf 517 (Rt.fac 0 1 13 3 1) .leaf) 518 (Rt.fac 2 1 3 14 2) (.node .leaf 519 (Rt.fac 2 1 3 15 2)
   .leaf)) 520 (Rt.fac 0 1 16 3 1) (.node (.node .leaf 521 (Rt.fac 2 1 3 17 2) .leaf) 522 (Rt.fac 2 1 3 18 2) (.node
   .leaf 523 (Rt.fac 2 1 3 19 2) .leaf))))) 524 (Rt.fac 2 1 3 20 2) (.node (.node (.node (.node (.node .leaf 530
   (Rt.fac 0 1 4 5 2) .leaf) 533 (Rt.fac 0 1 4 8 2) (.node .leaf 534 (Rt.fac 0 1 4 9 2) .leaf)) 535 (Rt.fac 0 1 4 10
   2) (.node (.node .leaf 536 (Rt.zq 0) .leaf) 538 Rt.zc (.node .leaf 540 (Rt.fac 0 1 4 15 2) .leaf))) 541 (Rt.zq 0)
   (.node (.node (.node .leaf 542 (Rt.fac 0 1 4 17 2) .leaf) 543 (Rt.fac 0 1 4 18 2) (.node .leaf 552 (Rt.at (V.br 0 1
   2 6) 1) .leaf)) 554 (Rt.at (V.lv 0 2 6 1 4) 1) (.node (.node .leaf 555 (Rt.at (V.lv 0 2 6 1 5) 1) .leaf) 556 (Rt.at
   (V.br 0 1 2 6) 1) (.node .leaf 558 (Rt.fac 2 1 12 5 1) .leaf)))) 559 (Rt.fac 0 1 13 5 1) (.node (.node (.node
   (.node .leaf 560 Rt.zc .leaf) 561 (Rt.at (V.lv 0 2 6 3 4) 1) (.node .leaf 562 (Rt.fac 0 1 16 5 1) .leaf)) 563
   (Rt.fac 3 5 17 1 0) (.node (.node .leaf 564 (Rt.at (V.lv 0 2 6 4 5) 1) .leaf) 565 (Rt.fac 4 5 19 1 0) (.node .leaf
   566 (Rt.b4 0 0 2 5 6 (-1)) .leaf))) 574 (Rt.b4 0 0 2 3 1 (-1)) (.node (.node (.node .leaf 575 (Rt.b4 2 0 2 4 1
   (-1)) .leaf) 576 (Rt.b4 0 0 2 5 1 (-1)) (.node .leaf 577 (Rt.at (V.br 0 1 2 6) (-1)) .leaf)) 578 (Rt.fac 0 1 11 6
   1) (.node (.node .leaf 579 (Rt.fac 2 1 12 6 1) .leaf) 580 (Rt.fac 0 1 13 6 1) .leaf))))) 581 (Rt.at (V.br 0 1 2 6)
   (-1)) (.node (.node (.node (.node (.node (.node .leaf 583 (Rt.fac 0 1 16 6 1) .leaf) 584 (Rt.at (V.lv 0 1 2 3 6) 1)
   (.node .leaf 585 (Rt.at (V.lv 0 1 2 4 5) 1) .leaf)) 586 (Rt.at (V.lv 0 1 2 4 6) 1) (.node (.node .leaf 596 (Rt.at
   (V.lv 1 3 4 0 2) 1) .leaf) 597 (Rt.fac 1 7 9 1 0) (.node .leaf 598 (Rt.fac 1 7 10 1 0) .leaf))) 599 (Rt.fac 0 1 11
   7 1) (.node (.node (.node .leaf 600 (Rt.fac 2 1 12 7 1) .leaf) 601 (Rt.fac 0 1 13 7 1) (.node .leaf 604 (Rt.fac 0 1
   16 7 1) .leaf)) 605 (Rt.fac 1 7 17 1 0) (.node (.node .leaf 608 (Rt.fac 1 7 20 1 0) .leaf) 618 (Rt.fac 5 8 9 1 0)
   (.node .leaf 619 (Rt.fac 6 8 10 1 0) .leaf)))) 620 (Rt.fac 0 1 11 8 1) (.node (.node (.node (.node .leaf 621
   (Rt.fac 2 1 12 8 1) .leaf) 622 (Rt.fac 0 1 13 8 1) (.node .leaf 623 (Rt.at (V.lv 0 2 6 1 4) (-1)) .leaf)) 624
   (Rt.at (V.lv 1 3 4 0 2) 1) (.node (.node .leaf 625 (Rt.fac 0 1 16 8 1) .leaf) 626 (Rt.at (V.mv 1 8 17) 1) (.node
   .leaf 627 (Rt.fac 5 8 18 1 0) .leaf))) 628 (Rt.fac 6 8 19 1 0) (.node (.node (.node .leaf 640 (Rt.fac 1 9 10 1 0)
   .leaf) 641 (Rt.fac 0 1 11 9 1) (.node .leaf 642 (Rt.fac 2 1 12 9 1) .leaf)) 643 (Rt.fac 0 1 13 9 1) (.node (.node
   .leaf 644 (Rt.at (V.lv 0 2 6 1 5) (-1)) .leaf) 646 (Rt.fac 0 1 16 9 1) (.node .leaf 647 (Rt.fac 1 9 17 1 0)
   .leaf))))) 648 (Rt.fac 5 9 18 1 0) (.node (.node (.node (.node (.node .leaf 649 (Rt.at (V.mv 1 9 19) 1) .leaf) 650
   (Rt.fac 1 9 20 1 0) (.node .leaf 662 (Rt.fac 0 1 11 10 1) .leaf)) 663 (Rt.fac 2 1 12 10 1) (.node (.node .leaf 664
   (Rt.fac 0 1 13 10 1) .leaf) 665 (Rt.at (V.br 0 1 2 6) (-1)) (.node .leaf 666 (Rt.at (V.mv 1 10 15) 1) .leaf))) 667
   (Rt.fac 0 1 16 10 1) (.node (.node (.node .leaf 668 (Rt.fac 1 10 17 1 0) .leaf) 669 (Rt.at (V.mv 1 10 18) 1) (.node
   .leaf 670 (Rt.fac 6 10 19 1 0) .leaf)) 671 (Rt.fac 1 10 20 1 0) (.node (.node .leaf 684 (Rt.fac 0 1 11 12 2) .leaf)
   685 (Rt.zq 0) (.node .leaf 686 (Rt.fac 0 1 11 14 2) .leaf)))) 687 (Rt.fac 0 1 11 15 2) (.node (.node (.node (.node
   .leaf 688 (Rt.zq 0) .leaf) 689 (Rt.fac 0 1 11 17 2) (.node .leaf 690 (Rt.fac 0 1 11 18 2) .leaf)) 691 (Rt.fac 0 1
   11 19 2) (.node (.node .leaf 706 (Rt.fac 0 1 13 12 1) .leaf) 707 (Rt.fac 2 1 12 14 2) (.node .leaf 708 (Rt.fac 2 1
   12 15 2) .leaf))) 709 (Rt.fac 0 1 16 12 1) (.node (.node (.node .leaf 710 (Rt.fac 2 1 12 17 2) .leaf) 711 (Rt.fac 2
   1 12 18 2) (.node .leaf 712 (Rt.fac 2 1 12 19 2) .leaf)) 713 (Rt.fac 2 1 12 20 2) (.node (.node .leaf 728 (Rt.fac 0
   1 13 14 2) .leaf) 729 (Rt.fac 0 1 13 15 2) .leaf))))))) 730 (Rt.zq 0) (.node (.node (.node (.node (.node (.node
   (.node (.node .leaf 731 (Rt.fac 0 1 13 17 2) .leaf) 732 (Rt.fac 0 1 13 18 2) (.node .leaf 733 (Rt.fac 0 1 13 19 2)
   .leaf)) 750 (Rt.at (V.lv 0 2 6 3 4) 1) (.node (.node .leaf 751 (Rt.fac 0 1 16 14 1) .leaf) 752 (Rt.b4 0 0 2 3 6
   (-1)) (.node .leaf 753 (Rt.at (V.lv 0 2 6 4 5) 1) .leaf))) 754 (Rt.b4 2 0 2 4 6 (-1)) (.node (.node (.node .leaf
   772 (Rt.fac 0 1 16 15 1) .leaf) 773 (Rt.at (V.lv 3 4 6 0 2) 1) (.node .leaf 774 (Rt.at (V.lv 3 4 5 0 2) 1) .leaf))
   775 (Rt.at (V.lv 3 4 6 0 2) 1) (.node (.node .leaf 794 (Rt.fac 0 1 16 17 2) .leaf) 795 (Rt.fac 0 1 16 18 2) (.node
   .leaf 796 (Rt.fac 0 1 16 19 2) .leaf)))) 797 (Rt.fac 0 1 16 20 2) (.node (.node (.node (.node .leaf 816 (Rt.at
   (V.mv 1 17 18) 1) .leaf) 817 (Rt.at (V.lv 3 4 6 0 2) 1) (.node .leaf 818 (Rt.fac 1 17 20 1 0) .leaf)) 838 (Rt.at
   (V.lv 4 5 6 0 2) 1) (.node (.node .leaf 860 (Rt.at (V.lv 4 5 6 0 2) 1) .leaf) 949 (Rt.fac 0 2 4 3 1) (.node .leaf
   950 (Rt.fac 3 2 5 3 1) .leaf))) 952 (Rt.at (V.br 0 1 3 4) 1) (.node (.node (.node .leaf 953 (Rt.at (V.br 0 1 3 4)
   1) .leaf) 954 (Rt.at (V.lv 0 3 4 1 5) 1) (.node .leaf 955 (Rt.at (V.lv 0 3 4 1 6) 1) .leaf)) 956 (Rt.fac 0 2 11 3
   1) (.node (.node .leaf 957 (Rt.fac 2 3 12 2 0) .leaf) 958 (Rt.fac 0 2 13 3 1) (.node .leaf 959 (Rt.at (V.lv 0 3 4 2
   6) 1) .leaf))))) 960 Rt.zc (.node (.node (.node (.node (.node .leaf 961 (Rt.fac 0 2 16 3 1) .leaf) 962 (Rt.fac 3 2
   17 3 1) (.node .leaf 963 (Rt.b4 0 0 3 5 4 1) .leaf)) 964 (Rt.fac 4 3 19 2 0) (.node (.node .leaf 965 (Rt.at (V.lv 0
   3 4 5 6) 1) .leaf) 971 (Rt.fac 0 2 4 5 2) (.node .leaf 974 (Rt.fac 0 2 4 8 2) .leaf))) 975 (Rt.fac 0 2 4 9 2)
   (.node (.node (.node .leaf 976 (Rt.fac 0 2 4 10 2) .leaf) 977 (Rt.zq 0) (.node .leaf 978 (Rt.fac 0 2 4 12 2)
   .leaf)) 979 (Rt.zq 0) (.node (.node .leaf 982 Rt.zc .leaf) 984 (Rt.fac 0 2 4 18 2) (.node .leaf 985 (Rt.fac 0 2 4
   19 2) .leaf)))) 986 (Rt.fac 0 2 4 20 2) (.node (.node (.node (.node .leaf 993 (Rt.fac 3 2 5 6 2) .leaf) 994 (Rt.fac
   3 2 5 7 2) (.node .leaf 995 (Rt.fac 3 2 5 8 2) .leaf)) 996 (Rt.fac 3 2 5 9 2) (.node (.node .leaf 997 (Rt.fac 3 2 5
   10 2) .leaf) 999 (Rt.fac 3 2 5 12 2) (.node .leaf 1000 (Rt.fac 0 2 13 5 1) .leaf))) 1001 (Rt.fac 3 2 5 14 2) (.node
   (.node (.node .leaf 1002 (Rt.fac 3 2 5 15 2) .leaf) 1003 (Rt.fac 0 2 16 5 1) (.node .leaf 1004 Rt.zc .leaf)) 1005
   (Rt.fac 3 2 5 18 2) (.node (.node .leaf 1006 (Rt.fac 3 2 5 19 2) .leaf) 1007 (Rt.fac 3 2 5 20 2) .leaf))))) 1015
   (Rt.b4 0 0 2 3 1 (-1)) (.node (.node (.node (.node (.node (.node .leaf 1016 (Rt.at (V.lv 1 2 4 0 3) 1) .leaf) 1017
   (Rt.at (V.lv 1 2 5 0 3) 1) (.node .leaf 1019 (Rt.fac 0 2 11 6 1) .leaf)) 1020 (Rt.at (V.lv 1 2 4 0 3) 1) (.node
   (.node .leaf 1021 (Rt.fac 0 2 13 6 1) .leaf) 1024 (Rt.fac 0 2 16 6 1) (.node .leaf 1025 (Rt.fac 3 2 17 6 1)
   .leaf))) 1037 (Rt.at (V.br 0 1 3 4) (-1)) (.node (.node (.node .leaf 1038 (Rt.fac 1 7 9 2 0) .leaf) 1039 (Rt.fac 1
   7 10 2 0) (.node .leaf 1040 (Rt.fac 0 2 11 7 1) .leaf)) 1041 (Rt.at (V.lv 0 1 3 2 4) 1) (.node (.node .leaf 1042
   (Rt.fac 0 2 13 7 1) .leaf) 1043 (Rt.at (V.lv 0 1 3 2 6) 1) (.node .leaf 1044 (Rt.at (V.br 0 1 3 4) (-1)) .leaf))))
   1045 (Rt.fac 0 2 16 7 1) (.node (.node (.node (.node .leaf 1046 (Rt.fac 1 7 17 2 0) .leaf) 1049 (Rt.fac 1 7 20 2 0)
   (.node .leaf 1059 (Rt.fac 5 8 9 2 0) .leaf)) 1060 (Rt.fac 6 8 10 2 0) (.node (.node .leaf 1061 (Rt.fac 0 2 11 8 1)
   .leaf) 1062 (Rt.at (V.lv 1 2 4 0 3) 1) (.node .leaf 1063 (Rt.fac 0 2 13 8 1) .leaf))) 1064 (Rt.at (V.mv 2 8 14) 1)
   (.node (.node (.node .leaf 1065 (Rt.at (V.br 0 1 3 4) (-1)) .leaf) 1066 (Rt.fac 0 2 16 8 1) (.node .leaf 1067
   (Rt.fac 3 2 17 8 1) .leaf)) 1068 (Rt.fac 5 8 18 2 0) (.node (.node .leaf 1069 (Rt.fac 6 8 19 2 0) .leaf) 1081
   (Rt.fac 1 9 10 2 0) (.node .leaf 1082 (Rt.fac 0 2 11 9 1) .leaf))))) 1083 (Rt.at (V.mv 2 9 12) 1) (.node (.node
   (.node (.node (.node .leaf 1084 (Rt.fac 0 2 13 9 1) .leaf) 1085 (Rt.at (V.mv 2 9 14) 1) (.node .leaf 1086 (Rt.at
   (V.lv 0 3 4 1 5) (-1)) .leaf)) 1087 (Rt.fac 0 2 16 9 1) (.node (.node .leaf 1088 (Rt.fac 1 9 17 2 0) .leaf) 1089
   (Rt.fac 5 9 18 2 0) (.node .leaf 1090 (Rt.at (V.mv 2 9 19) 1) .leaf))) 1091 (Rt.fac 1 9 20 2 0) (.node (.node
   (.node .leaf 1103 (Rt.fac 0 2 11 10 1) .leaf) 1104 (Rt.at (V.mv 2 10 12) 1) (.node .leaf 1105 (Rt.fac 0 2 13 10 1)
   .leaf)) 1107 (Rt.at (V.lv 0 3 4 1 6) (-1)) (.node (.node .leaf 1108 (Rt.fac 0 2 16 10 1) .leaf) 1109 (Rt.fac 1 10
   17 2 0) (.node .leaf 1110 (Rt.at (V.mv 2 10 18) 1) .leaf)))) 1111 (Rt.fac 6 10 19 2 0) (.node (.node (.node (.node
   .leaf 1112 (Rt.fac 1 10 20 2 0) .leaf) 1125 (Rt.fac 0 2 11 12 2) (.node .leaf 1126 (Rt.zq 0) .leaf)) 1127 (Rt.fac 0
   2 11 14 2) (.node (.node .leaf 1128 (Rt.fac 0 2 11 15 2) .leaf) 1129 (Rt.zq 0) (.node .leaf 1130 (Rt.fac 0 2 11 17
   2) .leaf))) 1131 (Rt.fac 0 2 11 18 2) (.node (.node (.node .leaf 1132 (Rt.fac 0 2 11 19 2) .leaf) 1133 (Rt.fac 0 2
   11 20 2) (.node .leaf 1147 (Rt.fac 0 2 13 12 1) .leaf)) 1148 (Rt.at (V.lv 2 4 6 0 3) 1) (.node (.node .leaf 1149
   (Rt.b4 0 0 2 3 4 (-1)) .leaf) 1150 (Rt.fac 0 2 16 12 1) .leaf)))))) 1151 (Rt.fac 3 2 17 12 1) (.node (.node (.node
   (.node (.node (.node (.node .leaf 1152 (Rt.fac 7 12 18 2 0) .leaf) 1153 (Rt.at (V.lv 2 4 6 0 3) 1) (.node .leaf
   1169 (Rt.fac 0 2 13 14 2) .leaf)) 1170 (Rt.fac 0 2 13 15 2) (.node (.node .leaf 1171 (Rt.zq 0) .leaf) 1172 (Rt.fac
   0 2 13 17 2) (.node .leaf 1173 (Rt.fac 0 2 13 18 2) .leaf))) 1174 (Rt.fac 0 2 13 19 2) (.node (.node (.node .leaf
   1175 (Rt.fac 0 2 13 20 2) .leaf) 1192 (Rt.fac 0 2 16 14 1) (.node .leaf 1193 (Rt.fac 3 2 17 14 1) .leaf)) 1195
   (Rt.at (V.lv 2 4 6 0 3) 1) (.node (.node .leaf 1196 (Rt.at (V.lv 2 5 6 0 3) 1) .leaf) 1213 (Rt.fac 0 2 16 15 1)
   (.node .leaf 1214 (Rt.fac 3 2 17 15 1) .leaf)))) 1215 (Rt.b4 0 0 3 5 4 1) (.node (.node (.node (.node .leaf 1216
   (Rt.b4 3 0 3 6 4 1) .leaf) 1235 (Rt.fac 0 2 16 17 2) (.node .leaf 1236 (Rt.fac 0 2 16 18 2) .leaf)) 1237 (Rt.fac 0
   2 16 19 2) (.node (.node .leaf 1238 (Rt.fac 0 2 16 20 2) .leaf) 1257 (Rt.fac 3 2 17 18 2) (.node .leaf 1258 (Rt.fac
   3 2 17 19 2) .leaf))) 1259 (Rt.fac 1 17 20 2 0) (.node (.node (.node .leaf 1279 (Rt.at (V.lv 4 5 6 0 3) 1) .leaf)
   1280 (Rt.at (V.lv 4 5 6 0 3) 1) (.node .leaf 1301 (Rt.at (V.lv 4 5 6 0 3) 1) .leaf)) 1412 (Rt.fac 4 3 5 4 1) (.node
   (.node .leaf 1415 (Rt.b4 5 1 4 5 0 (-1)) .leaf) 1416 (Rt.b4 5 1 4 5 0 (-1)) (.node .leaf 1417 (Rt.at (V.lv 0 4 5 1
   6) 1) .leaf))))) 1418 (Rt.fac 0 4 11 3 0) (.node (.node (.node (.node (.node .leaf 1419 (Rt.fac 2 3 12 4 1) .leaf)
   1420 (Rt.fac 0 4 13 3 0) (.node .leaf 1422 (Rt.b4 0 0 3 5 4 (-1)) .leaf)) 1423 (Rt.fac 0 4 16 3 0) (.node (.node
   .leaf 1424 (Rt.at (V.lv 0 4 5 3 6) 1) .leaf) 1426 (Rt.fac 4 3 19 4 1) (.node .leaf 1427 (Rt.b4 4 0 4 6 5 1)
   .leaf))) 1434 (Rt.fac 4 3 5 6 2) (.node (.node (.node .leaf 1435 (Rt.fac 4 3 5 7 2) .leaf) 1436 (Rt.fac 4 3 5 8 2)
   (.node .leaf 1437 (Rt.fac 4 3 5 9 2) .leaf)) 1438 (Rt.fac 4 3 5 10 2) (.node (.node .leaf 1439 (Rt.fac 4 3 5 11 2)
   .leaf) 1440 (Rt.fac 2 3 12 5 1) (.node .leaf 1441 (Rt.fac 4 3 5 13 2) .leaf)))) 1442 (Rt.fac 4 3 5 14 2) (.node
   (.node (.node (.node .leaf 1443 (Rt.fac 4 3 5 15 2) .leaf) 1444 (Rt.fac 4 3 5 16 2) (.node .leaf 1445 (Rt.fac 3 5
   17 3 0) .leaf)) 1446 (Rt.fac 4 3 5 18 2) (.node (.node .leaf 1447 Rt.zc .leaf) 1448 (Rt.fac 4 3 5 20 2) (.node
   .leaf 1456 (Rt.at (V.lv 1 2 3 0 4) 1) .leaf))) 1457 (Rt.b4 2 0 2 4 1 (-1)) (.node (.node (.node .leaf 1460 (Rt.at
   (V.lv 1 2 3 0 4) 1) .leaf) 1478 (Rt.at (V.br 0 1 3 4) (-1)) (.node .leaf 1479 (Rt.fac 1 7 9 3 0) .leaf)) 1480
   (Rt.fac 1 7 10 3 0) (.node (.node .leaf 1481 (Rt.at (V.lv 1 2 3 0 4) 1) .leaf) 1482 (Rt.fac 2 3 12 7 1) .leaf)))))
   1483 (Rt.at (V.mv 3 7 13) 1) (.node (.node (.node (.node (.node (.node .leaf 1485 (Rt.at (V.br 0 1 3 4) (-1))
   .leaf) 1486 (Rt.fac 1 7 16 3 0) (.node .leaf 1487 (Rt.fac 1 7 17 3 0) .leaf)) 1490 (Rt.fac 1 7 20 3 0) (.node
   (.node .leaf 1500 (Rt.fac 5 8 9 3 0) .leaf) 1501 (Rt.fac 6 8 10 3 0) (.node .leaf 1503 (Rt.fac 2 3 12 8 1) .leaf)))
   1504 (Rt.at (V.lv 0 1 4 2 5) 1) (.node (.node (.node .leaf 1506 (Rt.at (V.br 0 1 3 4) (-1)) .leaf) 1507 (Rt.at
   (V.lv 0 1 4 3 5) 1) (.node .leaf 1508 (Rt.at (V.lv 0 1 4 3 6) 1) .leaf)) 1509 (Rt.fac 5 8 18 3 0) (.node (.node
   .leaf 1510 (Rt.fac 4 3 19 8 1) .leaf) 1511 (Rt.at (V.lv 0 1 4 5 6) 1) (.node .leaf 1522 (Rt.fac 1 9 10 3 0)
   .leaf)))) 1523 (Rt.at (V.mv 3 9 11) 1) (.node (.node (.node (.node .leaf 1524 (Rt.fac 2 3 12 9 1) .leaf) 1527
   (Rt.at (V.lv 0 3 4 1 5) (-1)) (.node .leaf 1528 (Rt.fac 1 9 16 3 0) .leaf)) 1529 (Rt.fac 1 9 17 3 0) (.node (.node
   .leaf 1530 (Rt.fac 5 9 18 3 0) .leaf) 1531 (Rt.fac 4 3 19 9 1) (.node .leaf 1532 (Rt.fac 1 9 20 3 0) .leaf))) 1545
   (Rt.fac 2 3 12 10 1) (.node (.node (.node .leaf 1546 (Rt.at (V.mv 3 10 13) 1) .leaf) 1548 (Rt.at (V.lv 0 3 4 1 6)
   (-1)) (.node .leaf 1549 (Rt.fac 1 10 16 3 0) .leaf)) 1550 (Rt.fac 1 10 17 3 0) (.node (.node .leaf 1551 (Rt.at
   (V.lv 0 4 5 1 6) (-1)) .leaf) 1552 (Rt.fac 4 3 19 10 1) .leaf)))) 1553 (Rt.fac 1 10 20 3 0) (.node (.node (.node
   (.node (.node .leaf 1566 (Rt.fac 2 3 12 11 1) .leaf) 1567 (Rt.fac 0 11 13 3 0) (.node .leaf 1569 (Rt.b4 0 0 2 3 4
   (-1)) .leaf)) 1570 (Rt.fac 0 11 16 3 0) (.node (.node .leaf 1571 (Rt.at (V.lv 2 3 6 0 4) 1) .leaf) 1588 (Rt.fac 2 3
   12 13 2) (.node .leaf 1589 (Rt.fac 2 3 12 14 2) .leaf))) 1590 (Rt.fac 2 3 12 15 2) (.node (.node (.node .leaf 1591
   (Rt.fac 2 3 12 16 2) .leaf) 1592 (Rt.fac 2 3 12 17 2) (.node .leaf 1593 (Rt.fac 2 3 12 18 2) .leaf)) 1594 (Rt.fac 2
   3 12 19 2) (.node (.node .leaf 1595 (Rt.fac 2 3 12 20 2) .leaf) 1611 (Rt.at (V.lv 0 3 4 2 5) (-1)) (.node .leaf
   1612 (Rt.fac 0 13 16 3 0) .leaf)))) 1613 (Rt.at (V.mv 3 13 17) 1) (.node (.node (.node (.node .leaf 1614 (Rt.fac 7
   13 18 3 0) .leaf) 1615 (Rt.fac 4 3 19 13 1) (.node .leaf 1632 (Rt.at (V.lv 0 3 4 2 6) (-1)) .leaf)) 1636 (Rt.fac 4
   3 19 14 1) (.node (.node .leaf 1654 (Rt.b4 0 0 3 5 4 1) .leaf) 1655 (Rt.b4 3 0 3 6 4 1) (.node .leaf 1656 (Rt.b4 0
   0 3 5 4 1) .leaf))) 1657 (Rt.fac 4 3 19 15 1) (.node (.node (.node .leaf 1676 (Rt.fac 1 16 17 3 0) .leaf) 1677
   (Rt.b4 0 0 3 5 4 1) (.node .leaf 1678 (Rt.fac 4 3 19 16 1) .leaf)) 1679 (Rt.fac 1 16 20 3 0) (.node (.node .leaf
   1698 (Rt.at (V.lv 0 4 5 3 6) (-1)) .leaf) 1699 (Rt.fac 4 3 19 17 1) .leaf)))))))) 1700 (Rt.fac 1 17 20 3 0) (.node
   (.node (.node (.node (.node (.node (.node (.node (.node .leaf 1720 (Rt.fac 4 3 19 18 1) .leaf) 1721 (Rt.b4 4 0 4 6
   5 1) (.node .leaf 1742 (Rt.fac 4 3 19 20 2) .leaf)) 1877 (Rt.at (V.lv 0 5 6 1 4) 1) (.node (.node .leaf 1878 (Rt.b4
   1 1 5 6 0 (-1)) .leaf) 1879 (Rt.b4 1 1 5 6 0 (-1)) (.node .leaf 1882 (Rt.fac 0 4 13 5 1) .leaf))) 1885 (Rt.fac 0 4
   16 5 1) (.node (.node (.node .leaf 1886 (Rt.fac 3 5 17 4 0) .leaf) 1887 (Rt.b4 4 0 4 6 5 (-1)) (.node .leaf 1888
   (Rt.fac 4 5 19 4 0) .leaf)) 1889 Rt.zc (.node (.node .leaf 1899 (Rt.b4 0 0 2 5 1 (-1)) .leaf) 1901 (Rt.fac 0 4 11 6
   1) (.node .leaf 1921 (Rt.fac 1 7 10 4 0) .leaf)))) 1922 (Rt.fac 0 4 11 7 1) (.node (.node (.node (.node .leaf 1924
   (Rt.fac 0 4 13 7 1) .leaf) 1928 (Rt.fac 1 7 17 4 0) (.node .leaf 1941 (Rt.fac 5 8 9 4 0) .leaf)) 1942 (Rt.fac 6 8
   10 4 0) (.node (.node .leaf 1948 (Rt.fac 0 4 16 8 1) .leaf) 1950 (Rt.fac 5 8 18 4 0) (.node .leaf 1951 (Rt.fac 6 8
   19 4 0) .leaf))) 1963 (Rt.fac 1 9 10 4 0) (.node (.node (.node .leaf 1964 (Rt.fac 0 4 11 9 1) .leaf) 1965 (Rt.at
   (V.lv 0 1 5 2 4) 1) (.node .leaf 1966 (Rt.fac 0 4 13 9 1) .leaf)) 1969 (Rt.fac 0 4 16 9 1) (.node (.node .leaf 1970
   (Rt.fac 1 9 17 4 0) .leaf) 1971 (Rt.fac 5 9 18 4 0) (.node .leaf 1972 (Rt.at (V.lv 0 1 5 4 6) 1) .leaf))))) 1973
   (Rt.fac 1 9 20 4 0) (.node (.node (.node (.node (.node .leaf 1987 (Rt.fac 0 4 13 10 1) .leaf) 1990 (Rt.fac 0 4 16
   10 1) (.node .leaf 1992 (Rt.at (V.lv 0 4 5 1 6) (-1)) .leaf)) 1993 (Rt.fac 6 10 19 4 0) (.node (.node .leaf 1994
   (Rt.fac 1 10 20 4 0) .leaf) 2007 (Rt.fac 0 4 11 12 2) (.node .leaf 2008 (Rt.zq 0) .leaf))) 2011 (Rt.zq 0) (.node
   (.node (.node .leaf 2012 (Rt.fac 0 4 11 17 2) .leaf) 2013 (Rt.fac 0 4 11 18 2) (.node .leaf 2029 (Rt.fac 0 4 13 12
   1) .leaf)) 2032 (Rt.fac 0 4 16 12 1) (.node (.node .leaf 2034 (Rt.fac 7 12 18 4 0) .leaf) 2053 (Rt.zq 0) (.node
   .leaf 2054 (Rt.fac 0 4 13 17 2) .leaf)))) 2055 (Rt.fac 0 4 13 18 2) (.node (.node (.node (.node .leaf 2057 (Rt.fac
   0 4 13 20 2) .leaf) 2095 (Rt.fac 0 4 16 15 1) (.node .leaf 2097 (Rt.b4 0 0 3 5 4 1) .leaf)) 2117 (Rt.fac 0 4 16 17
   2) (.node (.node .leaf 2118 (Rt.fac 0 4 16 18 2) .leaf) 2119 (Rt.fac 0 4 16 19 2) (.node .leaf 2120 (Rt.fac 0 4 16
   20 2) .leaf))) 2139 (Rt.at (V.lv 0 4 5 3 6) (-1)) (.node (.node (.node .leaf 2141 (Rt.fac 1 17 20 4 0) .leaf) 2161
   (Rt.b4 4 0 4 6 5 1) (.node .leaf 2162 (Rt.b4 4 0 4 6 5 1) .leaf)) 2183 (Rt.b4 4 0 4 6 5 1) (.node (.node .leaf 2339
   (Rt.at (V.lv 1 2 4 0 6) 1) .leaf) 2340 (Rt.at (V.lv 1 2 5 0 6) 1) .leaf))))) 2341 (Rt.at (V.br 0 1 2 6) (-1))
   (.node (.node (.node (.node (.node (.node .leaf 2343 (Rt.at (V.lv 1 2 4 0 6) 1) .leaf) 2344 (Rt.at (V.lv 1 2 5 0 6)
   1) (.node .leaf 2345 (Rt.at (V.br 0 1 2 6) (-1)) .leaf)) 2347 (Rt.at (V.mv 5 6 16) 1) (.node (.node .leaf 2348
   (Rt.fac 3 5 17 6 1) .leaf) 2350 (Rt.fac 4 5 19 6 1) (.node .leaf 2360 (Rt.at (V.lv 1 3 4 0 6) 1) .leaf))) 2361
   (Rt.fac 1 7 9 5 0) (.node (.node (.node .leaf 2362 (Rt.fac 1 7 10 5 0) .leaf) 2368 (Rt.fac 1 7 16 5 0) (.node .leaf
   2382 (Rt.fac 5 8 9 5 0) .leaf)) 2383 (Rt.fac 6 8 10 5 0) (.node (.node .leaf 2385 (Rt.at (V.lv 1 2 4 0 6) 1) .leaf)
   2389 (Rt.at (V.mv 5 8 16) 1) (.node .leaf 2390 (Rt.fac 3 5 17 8 1) .leaf)))) 2391 (Rt.fac 5 8 18 5 0) (.node (.node
   (.node (.node .leaf 2392 (Rt.fac 4 5 19 8 1) .leaf) 2404 (Rt.fac 1 9 10 5 0) (.node .leaf 2407 (Rt.at (V.lv 1 2 5 0
   6) 1) .leaf)) 2408 (Rt.at (V.lv 0 2 6 1 5) (-1)) (.node (.node .leaf 2410 (Rt.fac 1 9 16 5 0) .leaf) 2411 (Rt.fac 1
   9 17 5 0) (.node .leaf 2412 (Rt.fac 5 9 18 5 0) .leaf))) 2413 (Rt.fac 4 5 19 9 1) (.node (.node (.node .leaf 2414
   (Rt.fac 1 9 20 5 0) .leaf) 2427 (Rt.at (V.lv 0 1 6 2 4) 1) (.node .leaf 2428 (Rt.at (V.lv 0 1 6 2 5) 1) .leaf))
   2429 (Rt.at (V.br 0 1 2 6) (-1)) (.node (.node .leaf 2430 (Rt.at (V.lv 0 1 6 3 4) 1) .leaf) 2431 (Rt.fac 1 10 16 5
   0) (.node .leaf 2432 (Rt.fac 1 10 17 5 0) .leaf))))) 2433 (Rt.at (V.lv 0 1 6 4 5) 1) (.node (.node (.node (.node
   (.node .leaf 2434 (Rt.fac 4 5 19 10 1) .leaf) 2435 (Rt.fac 1 10 20 5 0) (.node .leaf 2448 (Rt.at (V.lv 2 3 4 0 6)
   1) .leaf)) 2449 (Rt.fac 0 11 13 5 0) (.node (.node .leaf 2451 (Rt.at (V.lv 2 3 4 0 6) 1) .leaf) 2452 (Rt.fac 0 11
   16 5 0) (.node .leaf 2453 (Rt.fac 3 5 17 11 1) .leaf))) 2470 (Rt.fac 7 12 13 5 0) (.node (.node (.node .leaf 2471
   (Rt.b4 2 0 2 4 6 (-1)) .leaf) 2472 (Rt.at (V.lv 2 3 4 0 6) 1) (.node .leaf 2473 (Rt.at (V.mv 5 12 16) 1) .leaf))
   2474 (Rt.fac 3 5 17 12 1) (.node (.node .leaf 2475 (Rt.fac 7 12 18 5 0) .leaf) 2476 (Rt.fac 4 5 19 12 1) (.node
   .leaf 2492 (Rt.b4 0 0 2 5 6 (-1)) .leaf)))) 2494 (Rt.fac 0 13 16 5 0) (.node (.node (.node (.node .leaf 2495
   (Rt.fac 3 5 17 13 1) .leaf) 2496 (Rt.fac 7 13 18 5 0) (.node .leaf 2497 (Rt.fac 4 5 19 13 1) .leaf)) 2498 (Rt.b4 0
   0 2 5 6 (-1)) (.node (.node .leaf 2515 (Rt.at (V.lv 0 2 6 3 5) 1) .leaf) 2516 (Rt.fac 3 5 17 14 1) (.node .leaf
   2517 (Rt.at (V.lv 0 2 6 4 5) 1) .leaf))) 2518 (Rt.fac 4 5 19 14 1) (.node (.node (.node .leaf 2519 (Rt.b4 0 0 2 5 6
   (-1)) .leaf) 2536 (Rt.at (V.lv 3 4 5 0 6) 1) (.node .leaf 2537 (Rt.fac 3 5 17 15 1) .leaf)) 2538 (Rt.at (V.lv 3 4 5
   0 6) 1) (.node (.node .leaf 2539 (Rt.fac 4 5 19 15 1) .leaf) 2558 (Rt.fac 1 16 17 5 0) .leaf)))))) 2559 (Rt.at
   (V.lv 3 4 5 0 6) 1) (.node (.node (.node (.node (.node (.node (.node .leaf 2560 (Rt.fac 4 5 19 16 1) .leaf) 2561
   (Rt.fac 1 16 20 5 0) (.node .leaf 2580 (Rt.fac 3 5 17 18 2) .leaf)) 2581 (Rt.fac 3 5 17 19 2) (.node (.node .leaf
   2582 (Rt.fac 1 17 20 5 0) .leaf) 2602 (Rt.fac 4 5 19 18 1) (.node .leaf 2603 (Rt.b4 4 0 4 6 5 1) .leaf))) 2624
   (Rt.fac 4 5 19 20 2) (.node (.node (.node .leaf 2801 (Rt.at (V.br 1 2 3 4) (-1)) .leaf) 2802 (Rt.fac 1 7 9 6 0)
   (.node .leaf 2803 (Rt.fac 1 7 10 6 0) .leaf)) 2804 Rt.zc (.node (.node .leaf 2805 (Rt.at (V.br 1 2 3 4) (-1))
   .leaf) 2806 (Rt.b4 0 2 3 5 1 1) (.node .leaf 2807 (Rt.b4 1 1 3 6 2 (-1)) .leaf)))) 2808 (Rt.at (V.br 1 2 3 4) (-1))
   (.node (.node (.node (.node .leaf 2809 (Rt.fac 1 7 16 6 0) .leaf) 2810 (Rt.fac 1 7 17 6 0) (.node .leaf 2823
   (Rt.fac 5 8 9 6 0) .leaf)) 2824 (Rt.fac 6 8 10 6 0) (.node (.node .leaf 2825 (Rt.at (V.br 1 2 3 4) 1) .leaf) 2826
   Rt.zc (.node .leaf 2827 (Rt.b4 5 1 4 5 2 (-1)) .leaf))) 2828 (Rt.b4 6 1 4 6 2 (-1)) (.node (.node (.node .leaf 2829
   (Rt.at (V.br 1 2 3 4) (-1)) .leaf) 2830 (Rt.at (V.lv 1 2 4 3 5) 1) (.node .leaf 2831 (Rt.at (V.lv 1 2 4 3 6) 1)
   .leaf)) 2832 (Rt.fac 5 8 18 6 0) (.node (.node .leaf 2833 (Rt.fac 6 8 19 6 0) .leaf) 2845 (Rt.fac 1 9 10 6 0)
   (.node .leaf 2846 (Rt.b4 0 2 3 5 1 (-1)) .leaf))))) 2847 (Rt.b4 5 1 4 5 2 1) (.node (.node (.node (.node (.node
   .leaf 2848 Rt.zc .leaf) 2849 (Rt.b4 1 1 5 6 2 (-1)) (.node .leaf 2850 (Rt.at (V.lv 1 2 5 3 4) 1) .leaf)) 2851
   (Rt.fac 1 9 16 6 0) (.node (.node .leaf 2852 (Rt.fac 1 9 17 6 0) .leaf) 2853 (Rt.fac 5 9 18 6 0) (.node .leaf 2867
   (Rt.b4 1 1 3 6 2 1) .leaf))) 2868 (Rt.b4 6 1 4 6 2 1) (.node (.node (.node .leaf 2869 (Rt.b4 1 1 5 6 2 1) .leaf)
   2870 Rt.zc (.node .leaf 2872 (Rt.fac 1 10 16 6 0) .leaf)) 2873 (Rt.fac 1 10 17 6 0) (.node (.node .leaf 2875
   (Rt.fac 6 10 19 6 0) .leaf) 2889 (Rt.at (V.br 1 2 3 4) (-1)) (.node .leaf 2890 (Rt.fac 0 11 13 6 0) .leaf)))) 2891
   (Rt.b4 1 1 3 6 2 (-1)) (.node (.node (.node (.node .leaf 2892 (Rt.at (V.br 1 2 3 4) (-1)) .leaf) 2893 (Rt.fac 0 11
   16 6 0) (.node .leaf 2894 (Rt.b4 1 1 3 6 2 (-1)) .leaf)) 2911 (Rt.fac 7 12 13 6 0) (.node (.node .leaf 2912 (Rt.b4
   6 1 4 6 2 (-1)) .leaf) 2913 (Rt.at (V.br 1 2 3 4) (-1)) (.node .leaf 2914 (Rt.at (V.lv 1 2 4 3 5) 1) .leaf))) 2915
   (Rt.at (V.lv 1 2 4 3 6) 1) (.node (.node (.node .leaf 2916 (Rt.fac 7 12 18 6 0) .leaf) 2917 (Rt.b4 6 1 4 6 2 (-1))
   (.node .leaf 2933 (Rt.b4 1 1 5 6 2 (-1)) .leaf)) 2934 (Rt.at (V.lv 1 2 5 3 4) 1) (.node (.node .leaf 2936 (Rt.at
   (V.lv 1 2 5 3 6) 1) .leaf) 2937 (Rt.fac 7 13 18 6 0) .leaf))))) 2938 (Rt.at (V.lv 1 2 5 4 6) 1) (.node (.node
   (.node (.node (.node (.node .leaf 2939 (Rt.b4 1 1 5 6 2 (-1)) .leaf) 2956 (Rt.at (V.lv 1 2 6 3 5) 1) (.node .leaf
   2957 (Rt.b4 1 1 3 6 2 (-1)) .leaf)) 2958 (Rt.at (V.lv 1 2 6 4 5) 1) (.node (.node .leaf 2959 (Rt.b4 6 1 4 6 2 (-1))
   .leaf) 2960 (Rt.b4 1 1 5 6 2 (-1)) (.node .leaf 2977 (Rt.at (V.lv 3 4 5 1 2) 1) .leaf))) 2978 (Rt.at (V.lv 3 4 6 1
   2) 1) (.node (.node (.node .leaf 2979 (Rt.at (V.lv 3 4 5 1 2) 1) .leaf) 2980 (Rt.at (V.lv 3 4 6 1 2) 1) (.node
   .leaf 2999 (Rt.fac 1 16 17 6 0) .leaf)) 3264 (Rt.fac 1 7 9 8 1) (.node (.node .leaf 3265 (Rt.fac 1 7 10 8 1) .leaf)
   3266 (Rt.at (V.br 1 2 3 4) 1) (.node .leaf 3267 (Rt.at (V.br 1 2 3 4) 1) .leaf)))) 3268 (Rt.at (V.lv 1 3 4 2 5) 1)
   (.node (.node (.node (.node .leaf 3269 (Rt.at (V.lv 1 3 4 2 6) 1) .leaf) 3270 Rt.zc (.node .leaf 3271 (Rt.fac 1 7
   16 8 1) .leaf)) 3272 (Rt.fac 1 7 17 8 1) (.node (.node .leaf 3273 (Rt.fac 5 8 18 7 0) .leaf) 3274 (Rt.fac 6 8 19 7
   0) (.node .leaf 3275 (Rt.fac 1 7 20 8 1) .leaf))) 3286 (Rt.zq 1) (.node (.node (.node .leaf 3287 (Rt.fac 1 7 9 11
   2) .leaf) 3288 (Rt.fac 1 7 9 12 2) (.node .leaf 3289 (Rt.fac 1 7 9 13 2) .leaf)) 3290 (Rt.fac 1 7 9 14 2) (.node
   (.node .leaf 3291 (Rt.fac 1 7 9 15 2) .leaf) 3292 Rt.zc (.node .leaf 3293 (Rt.zq 1) .leaf))))) 3295 (Rt.fac 1 7 9
   19 2) (.node (.node (.node (.node (.node .leaf 3296 (Rt.zq 1) .leaf) 3308 (Rt.fac 1 7 10 11 2) (.node .leaf 3309
   (Rt.fac 1 7 10 12 2) .leaf)) 3310 (Rt.fac 1 7 10 13 2) (.node (.node .leaf 3312 (Rt.fac 1 7 10 15 2) .leaf) 3313
   (Rt.zq 1) (.node .leaf 3314 Rt.zc .leaf))) 3315 (Rt.fac 1 7 10 18 2) (.node (.node (.node .leaf 3317 (Rt.zq 1)
   .leaf) 3330 (Rt.at (V.br 1 2 3 4) (-1)) (.node .leaf 3331 (Rt.fac 0 11 13 7 0) .leaf)) 3332 (Rt.b4 1 1 3 6 2 (-1))
   (.node (.node .leaf 3333 (Rt.at (V.br 1 2 3 4) (-1)) .leaf) 3334 (Rt.fac 0 11 16 7 0) (.node .leaf 3335 (Rt.fac 1 7
   17 11 1) .leaf)))) 3352 (Rt.fac 7 12 13 7 0) (.node (.node (.node (.node .leaf 3353 (Rt.at (V.lv 2 4 6 1 3) 1)
   .leaf) 3354 (Rt.at (V.br 1 2 3 4) (-1)) (.node .leaf 3355 (Rt.fac 1 7 16 12 1) .leaf)) 3356 (Rt.fac 1 7 17 12 1)
   (.node (.node .leaf 3357 (Rt.fac 7 12 18 7 0) .leaf) 3358 (Rt.at (V.lv 2 4 6 1 3) 1) (.node .leaf 3359 (Rt.fac 1 7
   20 12 1) .leaf))) 3374 (Rt.at (V.lv 2 5 6 1 3) 1) (.node (.node (.node .leaf 3375 (Rt.at (V.lv 1 3 4 2 5) (-1))
   .leaf) 3376 (Rt.fac 0 13 16 7 0) (.node .leaf 3377 (Rt.fac 1 7 17 13 1) .leaf)) 3378 (Rt.fac 7 13 18 7 0) (.node
   (.node .leaf 3396 (Rt.at (V.lv 1 3 4 2 6) (-1)) .leaf) 3397 (Rt.fac 1 7 16 14 1) .leaf))))))) 3398 (Rt.fac 1 7 17
   14 1) (.node (.node (.node (.node (.node (.node (.node (.node .leaf 3418 (Rt.fac 1 7 16 15 1) .leaf) 3419 (Rt.fac 1
   7 17 15 1) (.node .leaf 3420 (Rt.b4 1 1 3 5 4 1) .leaf)) 3421 (Rt.b4 1 1 3 6 4 1) (.node (.node .leaf 3422 (Rt.fac
   1 7 20 15 1) .leaf) 3440 (Rt.zq 1) (.node .leaf 3441 (Rt.fac 1 7 16 18 2) .leaf))) 3442 (Rt.fac 1 7 16 19 2) (.node
   (.node (.node .leaf 3443 (Rt.zq 1) .leaf) 3462 (Rt.fac 1 7 17 18 2) (.node .leaf 3464 (Rt.zq 1) .leaf)) 3485
   (Rt.fac 1 7 20 18 1) (.node (.node .leaf 3506 (Rt.fac 1 7 20 19 1) .leaf) 3727 (Rt.fac 1 9 10 8 0) (.node .leaf
   3728 (Rt.fac 5 8 9 11 2) .leaf)))) 3729 (Rt.fac 5 8 9 12 2) (.node (.node (.node (.node .leaf 3730 (Rt.fac 5 8 9 13
   2) .leaf) 3731 (Rt.fac 5 8 9 14 2) (.node .leaf 3732 (Rt.fac 5 8 9 15 2) .leaf)) 3733 (Rt.fac 1 9 16 8 0) (.node
   (.node .leaf 3734 (Rt.fac 1 9 17 8 0) .leaf) 3735 Rt.zc (.node .leaf 3736 (Rt.fac 5 8 9 19 2) .leaf))) 3749 (Rt.fac
   6 8 10 11 2) (.node (.node (.node .leaf 3750 (Rt.fac 6 8 10 12 2) .leaf) 3751 (Rt.fac 6 8 10 13 2) (.node .leaf
   3752 (Rt.fac 6 8 10 14 2) .leaf)) 3753 (Rt.fac 6 8 10 15 2) (.node (.node .leaf 3754 (Rt.fac 1 10 16 8 0) .leaf)
   3755 (Rt.fac 1 10 17 8 0) (.node .leaf 3756 (Rt.fac 5 8 18 10 1) .leaf))))) 3757 Rt.zc (.node (.node (.node (.node
   (.node .leaf 3758 (Rt.fac 1 10 20 8 0) .leaf) 3771 (Rt.at (V.br 1 2 3 4) (-1)) (.node .leaf 3772 (Rt.fac 0 11 13 8
   0) .leaf)) 3773 (Rt.at (V.lv 2 3 6 1 4) 1) (.node (.node .leaf 3774 (Rt.at (V.br 1 2 3 4) (-1)) .leaf) 3775 (Rt.fac
   0 11 16 8 0) (.node .leaf 3776 (Rt.at (V.lv 2 3 6 1 4) 1) .leaf))) 3777 (Rt.fac 5 8 18 11 1) (.node (.node (.node
   .leaf 3778 (Rt.fac 6 8 19 11 1) .leaf) 3793 (Rt.fac 7 12 13 8 0) (.node .leaf 3794 (Rt.b4 6 1 4 6 2 (-1)) .leaf))
   3795 (Rt.at (V.br 1 2 3 4) (-1)) (.node (.node .leaf 3796 (Rt.at (V.lv 1 2 4 3 5) 1) .leaf) 3797 (Rt.at (V.lv 1 2 4
   3 6) 1) (.node .leaf 3798 (Rt.fac 5 8 18 12 1) .leaf)))) 3799 (Rt.fac 6 8 19 12 1) (.node (.node (.node (.node
   .leaf 3816 (Rt.at (V.lv 1 3 4 2 5) (-1)) .leaf) 3817 (Rt.fac 0 13 16 8 0) (.node .leaf 3819 (Rt.fac 5 8 18 13 1)
   .leaf)) 3820 (Rt.fac 6 8 19 13 1) (.node (.node .leaf 3839 (Rt.at (V.lv 2 3 6 1 4) 1) .leaf) 3840 (Rt.fac 5 8 18 14
   1) (.node .leaf 3841 (Rt.fac 6 8 19 14 1) .leaf))) 3859 (Rt.b4 1 1 3 5 4 1) (.node (.node (.node .leaf 3860 (Rt.b4
   1 1 3 6 4 1) .leaf) 3861 (Rt.fac 5 8 18 15 1) (.node .leaf 3862 (Rt.fac 6 8 19 15 1) .leaf)) 3863 (Rt.at (V.lv 1 3
   4 5 6) 1) (.node (.node .leaf 3881 (Rt.fac 1 16 17 8 0) .leaf) 3882 (Rt.fac 5 8 18 16 1) .leaf))))) 3883 (Rt.fac 6
   8 19 16 1) (.node (.node (.node (.node (.node (.node .leaf 3884 (Rt.fac 1 16 20 8 0) .leaf) 3903 (Rt.fac 5 8 18 17
   1) (.node .leaf 3904 (Rt.fac 6 8 19 17 1) .leaf)) 3905 (Rt.fac 1 17 20 8 0) (.node (.node .leaf 3925 (Rt.fac 5 8 18
   19 2) .leaf) 3926 (Rt.fac 5 8 18 20 2) (.node .leaf 3947 (Rt.fac 6 8 19 20 2) .leaf))) 4191 (Rt.fac 1 9 10 12 2)
   (.node (.node (.node .leaf 4192 (Rt.fac 1 9 10 13 2) .leaf) 4193 (Rt.fac 1 9 10 14 2) (.node .leaf 4194 (Rt.fac 1 9
   10 15 2) .leaf)) 4195 (Rt.zq 1) (.node (.node .leaf 4196 (Rt.zq 1) .leaf) 4197 (Rt.fac 1 9 10 18 2) (.node .leaf
   4198 (Rt.fac 1 9 10 19 2) .leaf)))) 4199 Rt.zc (.node (.node (.node (.node .leaf 4212 (Rt.at (V.lv 2 3 4 1 5) 1)
   .leaf) 4213 (Rt.fac 0 11 13 9 0) (.node .leaf 4214 (Rt.at (V.lv 2 3 6 1 5) 1) .leaf)) 4215 (Rt.at (V.lv 2 3 4 1 5)
   1) (.node (.node .leaf 4216 (Rt.fac 0 11 16 9 0) .leaf) 4217 (Rt.fac 1 9 17 11 1) (.node .leaf 4234 (Rt.fac 7 12 13
   9 0) .leaf))) 4235 (Rt.at (V.lv 2 4 6 1 5) 1) (.node (.node (.node .leaf 4236 (Rt.at (V.lv 2 3 4 1 5) 1) .leaf)
   4237 (Rt.fac 1 9 16 12 1) (.node .leaf 4238 (Rt.fac 1 9 17 12 1) .leaf)) 4239 (Rt.fac 5 9 18 12 1) (.node (.node
   .leaf 4240 (Rt.at (V.lv 2 4 6 1 5) 1) .leaf) 4241 (Rt.fac 1 9 20 12 1) (.node .leaf 4256 (Rt.b4 1 1 5 6 2 (-1))
   .leaf))))) 4258 (Rt.fac 0 13 16 9 0) (.node (.node (.node (.node (.node .leaf 4259 (Rt.fac 1 9 17 13 1) .leaf) 4260
   (Rt.fac 5 9 18 13 1) (.node .leaf 4261 (Rt.at (V.lv 1 2 5 4 6) 1) .leaf)) 4262 (Rt.fac 1 9 20 13 1) (.node (.node
   .leaf 4279 (Rt.fac 1 9 16 14 1) .leaf) 4280 (Rt.fac 1 9 17 14 1) (.node .leaf 4281 (Rt.fac 5 9 18 14 1) .leaf)))
   4300 (Rt.fac 1 9 16 15 1) (.node (.node (.node .leaf 4301 (Rt.fac 1 9 17 15 1) .leaf) 4302 (Rt.fac 5 9 18 15 1)
   (.node .leaf 4303 (Rt.at (V.lv 3 4 6 1 5) 1) .leaf)) 4304 (Rt.fac 1 9 20 15 1) (.node (.node .leaf 4322 (Rt.zq 1)
   .leaf) 4323 (Rt.fac 1 9 16 18 2) (.node .leaf 4324 (Rt.fac 1 9 16 19 2) .leaf)))) 4325 (Rt.zq 1) (.node (.node
   (.node (.node .leaf 4344 (Rt.fac 1 9 17 18 2) .leaf) 4345 (Rt.fac 1 9 17 19 2) (.node .leaf 4346 (Rt.zq 1) .leaf))
   4366 (Rt.fac 5 9 18 19 2) (.node (.node .leaf 4367 (Rt.fac 1 9 20 18 1) .leaf) 4388 (Rt.fac 1 9 20 19 1) (.node
   .leaf 4655 (Rt.b4 1 1 3 6 2 (-1)) .leaf))) 4657 (Rt.fac 0 11 16 10 0) (.node (.node (.node .leaf 4658 (Rt.fac 1 10
   17 11 1) .leaf) 4660 (Rt.fac 6 10 19 11 1) (.node .leaf 4661 (Rt.fac 1 10 20 11 1) .leaf)) 4675 (Rt.fac 7 12 13 10
   0) (.node (.node .leaf 4676 (Rt.b4 6 1 4 6 2 (-1)) .leaf) 4678 (Rt.fac 1 10 16 12 1) .leaf)))))) 4679 (Rt.fac 1 10
   17 12 1) (.node (.node (.node (.node (.node (.node (.node .leaf 4680 (Rt.fac 7 12 18 10 0) .leaf) 4681 (Rt.fac 6 10
   19 12 1) (.node .leaf 4697 (Rt.b4 1 1 5 6 2 (-1)) .leaf)) 4698 (Rt.at (V.mv 10 13 15) 1) (.node (.node .leaf 4699
   (Rt.fac 0 13 16 10 0) .leaf) 4700 (Rt.fac 1 10 17 13 1) (.node .leaf 4701 (Rt.fac 7 13 18 10 0) .leaf))) 4702
   (Rt.fac 6 10 19 13 1) (.node (.node (.node .leaf 4703 (Rt.fac 1 10 20 13 1) .leaf) 4720 (Rt.fac 1 10 16 14 1)
   (.node .leaf 4721 (Rt.fac 1 10 17 14 1) .leaf)) 4722 (Rt.at (V.lv 1 2 6 4 5) 1) (.node (.node .leaf 4723 (Rt.fac 6
   10 19 14 1) .leaf) 4724 (Rt.fac 1 10 20 14 1) (.node .leaf 4741 (Rt.fac 1 10 16 15 1) .leaf)))) 4743 (Rt.at (V.lv 3
   4 5 1 6) 1) (.node (.node (.node (.node .leaf 4744 (Rt.fac 6 10 19 15 1) .leaf) 4745 (Rt.fac 1 10 20 15 1) (.node
   .leaf 4763 (Rt.zq 1) .leaf)) 4764 (Rt.fac 1 10 16 18 2) (.node (.node .leaf 4765 (Rt.fac 1 10 16 19 2) .leaf) 4766
   (Rt.zq 1) (.node .leaf 4785 (Rt.fac 1 10 17 18 2) .leaf))) 4786 (Rt.fac 1 10 17 19 2) (.node (.node (.node .leaf
   4787 (Rt.zq 1) .leaf) 4807 (Rt.fac 6 10 19 18 1) (.node .leaf 4808 (Rt.fac 1 10 20 18 1) .leaf)) 4829 (Rt.fac 1 10
   20 19 1) (.node (.node .leaf 5116 (Rt.fac 0 11 13 12 1) .leaf) 5117 (Rt.at (V.br 2 3 4 6) (-1)) (.node .leaf 5118
   Rt.zc .leaf))))) 5119 (Rt.fac 0 11 16 12 1) (.node (.node (.node (.node (.node .leaf 5120 (Rt.at (V.br 2 3 4 6)
   (-1)) .leaf) 5121 (Rt.fac 7 12 18 11 0) (.node .leaf 5122 (Rt.at (V.br 2 3 4 6) (-1)) .leaf)) 5138 (Rt.fac 0 11 13
   14 2) (.node (.node .leaf 5139 (Rt.fac 0 11 13 15 2) .leaf) 5140 Rt.zc (.node .leaf 5141 (Rt.fac 0 11 13 17 2)
   .leaf))) 5143 (Rt.fac 0 11 13 19 2) (.node (.node (.node .leaf 5160 (Rt.at (V.br 2 3 4 6) 1) .leaf) 5161 (Rt.fac 0
   11 16 14 1) (.node .leaf 5162 Rt.zc .leaf)) 5164 (Rt.at (V.br 2 3 4 6) (-1)) (.node (.node .leaf 5165 (Rt.b4 0 2 3
   5 6 (-1)) .leaf) 5182 (Rt.fac 0 11 16 15 1) (.node .leaf 5183 (Rt.at (V.br 2 3 4 6) (-1)) .leaf)))) 5184 (Rt.b4 0 2
   3 5 4 1) (.node (.node (.node (.node .leaf 5185 (Rt.at (V.br 2 3 4 6) (-1)) .leaf) 5204 (Rt.fac 0 11 16 17 2)
   (.node .leaf 5205 (Rt.fac 0 11 16 18 2) .leaf)) 5206 (Rt.fac 0 11 16 19 2) (.node (.node .leaf 5207 (Rt.fac 0 11 16
   20 2) .leaf) 5227 (Rt.at (V.br 2 3 4 6) (-1)) (.node .leaf 5579 (Rt.fac 7 12 13 14 2) .leaf))) 5580 (Rt.fac 7 12 13
   15 2) (.node (.node (.node .leaf 5581 (Rt.fac 0 13 16 12 0) .leaf) 5582 (Rt.fac 7 12 13 17 2) (.node .leaf 5583
   Rt.zc .leaf)) 5584 (Rt.fac 7 12 13 19 2) (.node (.node .leaf 5601 (Rt.at (V.br 2 3 4 6) 1) .leaf) 5603 (Rt.at (V.br
   2 3 4 6) 1) .leaf))))) 5604 (Rt.fac 7 12 18 14 1) (.node (.node (.node (.node (.node (.node .leaf 5605 Rt.zc .leaf)
   5606 (Rt.b4 7 2 4 5 6 (-1)) (.node .leaf 5623 (Rt.b4 0 2 3 5 4 1) .leaf)) 5624 (Rt.at (V.br 2 3 4 6) (-1)) (.node
   (.node .leaf 5625 (Rt.fac 7 12 18 15 1) .leaf) 5626 (Rt.at (V.br 2 3 4 6) (-1)) (.node .leaf 5645 (Rt.fac 1 16 17
   12 0) .leaf))) 5646 (Rt.fac 7 12 18 16 1) (.node (.node (.node .leaf 5647 (Rt.at (V.lv 2 4 6 3 5) (-1)) .leaf) 5648
   (Rt.fac 1 16 20 12 0) (.node .leaf 5667 (Rt.fac 7 12 18 17 1) .leaf)) 5668 (Rt.at (V.br 2 3 4 6) (-1)) (.node
   (.node .leaf 5669 (Rt.fac 1 17 20 12 0) .leaf) 5689 (Rt.fac 7 12 18 19 2) (.node .leaf 5690 (Rt.fac 7 12 18 20 2)
   .leaf)))) 5711 (Rt.b4 7 2 4 5 6 (-1)) (.node (.node (.node (.node .leaf 6043 (Rt.fac 0 13 16 14 1) .leaf) 6044
   (Rt.b4 0 2 3 5 6 1) (.node .leaf 6045 (Rt.fac 7 13 18 14 1) .leaf)) 6046 (Rt.b4 7 2 4 5 6 1) (.node (.node .leaf
   6047 Rt.zc .leaf) 6064 (Rt.fac 0 13 16 15 1) (.node .leaf 6065 (Rt.at (V.lv 3 4 6 2 5) 1) .leaf))) 6066 (Rt.fac 7
   13 18 15 1) (.node (.node (.node .leaf 6067 (Rt.at (V.lv 3 4 6 2 5) 1) .leaf) 6086 (Rt.fac 0 13 16 17 2) (.node
   .leaf 6087 (Rt.fac 0 13 16 18 2) .leaf)) 6088 (Rt.fac 0 13 16 19 2) (.node (.node .leaf 6089 (Rt.fac 0 13 16 20 2)
   .leaf) 6108 (Rt.fac 7 13 18 17 1) .leaf)))) 6109 (Rt.at (V.lv 3 4 6 2 5) 1) (.node (.node (.node (.node (.node
   .leaf 6110 (Rt.fac 1 17 20 13 0) .leaf) 6130 (Rt.fac 7 13 18 19 2) (.node .leaf 6131 (Rt.fac 7 13 18 20 2) .leaf))
   6152 (Rt.b4 7 2 4 5 6 (-1)) (.node (.node .leaf 6527 (Rt.fac 1 16 17 14 0) .leaf) 6528 (Rt.at (V.lv 3 4 5 2 6) 1)
   (.node .leaf 6530 (Rt.fac 1 16 20 14 0) .leaf))) 6550 (Rt.at (V.br 2 3 4 6) (-1)) (.node (.node (.node .leaf 6551
   (Rt.fac 1 17 20 14 0) .leaf) 6571 (Rt.b4 7 2 4 5 6 (-1)) (.node .leaf 6572 (Rt.b4 7 2 4 5 6 (-1)) .leaf)) 6593
   (Rt.b4 7 2 4 5 6 (-1)) (.node (.node .leaf 6968 (Rt.fac 1 16 17 15 0) .leaf) 6969 Rt.zc (.node .leaf 6970 (Rt.b4 1
   3 5 6 4 (-1)) .leaf)))) 6971 (Rt.fac 1 16 20 15 0) (.node (.node (.node (.node .leaf 6990 (Rt.b4 1 3 5 6 4 1)
   .leaf) 6991 Rt.zc (.node .leaf 6992 (Rt.fac 1 17 20 15 0) .leaf)) 7012 (Rt.b4 1 3 5 6 4 (-1)) (.node (.node .leaf
   7013 (Rt.b4 1 3 5 6 4 (-1)) .leaf) 7034 (Rt.b4 1 3 5 6 4 (-1)) (.node .leaf 7431 (Rt.fac 1 16 17 18 2) .leaf)))
   7432 (Rt.fac 1 16 17 19 2) (.node (.node (.node .leaf 7433 Rt.zc .leaf) 7453 (Rt.b4 1 3 5 6 4 (-1)) (.node .leaf
   7454 (Rt.fac 1 16 20 18 1) .leaf)) 7894 (Rt.b4 1 3 5 6 4 (-1)) (.node (.node .leaf 7895 (Rt.fac 1 17 20 18 1)
   .leaf) 7916 (Rt.fac 1 17 20 19 1) .leaf)))))))))
/-- Routes for the determinants of three facet normals. -/
def nl : KT Nr :=
    (.node (.node (.node (.node (.node .leaf 23 (Nr.rot 1 0 2 3 4) (.node .leaf 24 (Nr.rot 0 3 6 0 1) .leaf)) 25
   (Nr.rot 2 3 5 1 0) (.node (.node .leaf 26 (Nr.rot 0 1 5 4 3) .leaf) 27 (Nr.rot 0 1 6 4 3) (.node .leaf 28 (Nr.rot 1
   2 5 0 4) .leaf))) 45 (Nr.rot 1 0 3 2 6) (.node (.node .leaf 46 (Nr.rot 0 0 4 6 2) (.node .leaf 47 (Nr.rot 2 0 2 4
   3) .leaf)) 48 (Nr.rot 2 0 2 4 3) (.node (.node .leaf 49 (Nr.rot 0 2 4 5 0) .leaf) 67 (Nr.rot 0 0 6 4 3) (.node
   .leaf 68 (Nr.rot 2 0 3 6 2) .leaf)))) 69 (Nr.rot 2 0 3 6 2) (.node (.node (.node .leaf 70 (Nr.rot 1 2 5 0 4) (.node
   .leaf 89 Nr.atom .leaf)) 90 (Nr.rot 0 4 6 1 0) (.node (.node .leaf 91 (Nr.rot 1 2 5 0 4) .leaf) 111 (Nr.rot 0 1 4 6
   5) (.node .leaf 112 (Nr.rot 0 4 5 2 1) .leaf))) 133 (Nr.rot 1 2 5 0 4) (.node (.node .leaf 486 (Nr.rot 1 3 6 1 0)
   (.node .leaf 487 (Nr.rot 0 0 4 6 2) .leaf)) 488 (Nr.rot 1 1 5 3 4) (.node (.node .leaf 489 (Nr.rot 1 1 6 3 4)
   .leaf) 490 (Nr.rot 0 2 4 5 0) (.node .leaf 508 (Nr.rot 0 0 6 4 3) .leaf))))) 509 (Nr.rot 1 1 5 3 4) (.node (.node
   (.node (.node .leaf 510 (Nr.rot 1 1 6 3 4) (.node .leaf 511 (Nr.rot 2 3 6 0 1) .leaf)) 530 (Nr.rot 1 1 5 3 4)
   (.node (.node .leaf 531 (Nr.rot 0 4 6 1 0) .leaf) 532 Nr.atom (.node .leaf 552 (Nr.rot 0 1 4 6 5) .leaf))) 553
   (Nr.rot 0 4 5 2 1) (.node (.node .leaf 574 (Nr.rot 2 1 6 4 3) (.node .leaf 949 (Nr.rot 0 0 6 4 3) .leaf)) 950
   Nr.atom (.node (.node .leaf 951 Nr.atom .leaf) 952 (Nr.rot 1 2 4 0 5) (.node .leaf 971 (Nr.rot 2 0 4 6 2) .leaf))))
   972 (Nr.rot 0 4 6 1 0) (.node (.node (.node .leaf 973 (Nr.rot 1 2 4 0 5) (.node .leaf 993 (Nr.rot 0 1 4 6 5)
   .leaf)) 994 (Nr.rot 0 4 5 2 1) (.node (.node .leaf 1015 (Nr.rot 1 2 4 0 5) .leaf) 1412 (Nr.rot 2 0 6 4 3) (.node
   .leaf 1413 (Nr.rot 0 4 6 1 0) .leaf))) 1414 (Nr.rot 2 0 6 4 3) (.node (.node (.node .leaf 1434 (Nr.rot 0 1 4 6 5)
   .leaf) 1435 (Nr.rot 0 4 5 2 1) (.node .leaf 1456 Nr.atom .leaf)) 1875 (Nr.rot 0 1 4 6 5) (.node (.node .leaf 1876
   (Nr.rot 0 4 5 2 1) .leaf) 1897 (Nr.rot 2 4 6 1 0) (.node .leaf 2338 (Nr.rot 1 4 5 1 2) .leaf))))))
/-- The data of the type. -/
local instance shape : Shape where
  nF := 8
  faces := [[0,2,3,5],[1,3,5,6],[0,2,4],[0,3,6],[0,4,6],[1,4,5],[1,4,6],[2,4,5]]
  lines := [(0,4),(0,5),(0,6),(1,2),(1,4),(1,7),(2,3),(2,5),(2,6),(3,5),(3,6),(3,7),(4,5),(4,7),(6,7)]
  oriTab := [((0,0,2,3),-1), ((0,0,2,5),-1), ((0,0,3,5),1), ((0,2,3,5),1), ((1,1,3,5),-1), ((1,1,3,6),1), ((1,1,5,6),1), ((1,3,5,6),-1), ((2,0,2,4),1), ((3,0,3,6),-1), ((4,0,4,6),1), ((5,1,4,5),1), ((6,1,4,6),-1), ((7,2,4,5),-1)]
  oriPos := 35997173129807720931206093340915138888747723496495103617901215799348074839612188809291390214198511209568968699713704563903287294291659038548311371037028598545823695498581201520199483471431503896764093916765115059500298830732217302556282156598653408948632502997715484797405120884654072709375965993051160031435075722585023278597135041066934805326579486539643689092371303602631651191419911265478000305443474774768291647965910779313706926949521227591758910445597668620480100135311184672054225695485285613513014349792421225260291445626428115757648282740310892194395572978138503379670102241278202346128321263257995605640214758643522798386156059424231224110798596435875568377712944148461729947154778146334556632494030389747585087314890243492586063847884117308488066181050935858364131780365046437047599289010749440
  oriNeg := 8788372354329272670438274445959984476240495850599104361401613587240346213688755942697407264761274686849962598728308363627068460092610970778145985557221506164852707212364548842991877166853954764869494594337543512149807257847744541758156028225437140752933529307201803819429026673601299292511290971534396311060813296972100373068413178448508168448427741056569756834260923405003853346392290681422323253129941615523784453925483178153375930017291353187794373763590617473091290287314628508388959899280798744509047213734333094328063154258144630379678413234133524437820676155319397131486829569676193990591472315361614433830101395685893042589260201676047712201661631776284156995135199308775128295769646207566505454441052611757272950155793506242154210623796888616399272189774532134205045746276563540025778761236480
  quads := [(0,0,5,2,3),(1,1,3,5,6)]
  tri := tri
  nl := nl
instance : ShapeOK := ⟨by decide +kernel, by decide +kernel⟩
instance : OriTabOK := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
instance : TabOK := ⟨by decide +kernel, by decide +kernel⟩
instance : LinesOK := ⟨by decide +kernel⟩
private theorem ori_B_0_3_5_6 {g : Geo} (hchir : 0 < Bq g 3 0 5 6) :
    0 < (-1:ℝ) * Bq g 0 3 5 6 := by
    have e : Bq g 3 0 5 6 = (-1:ℝ) * Bq g 0 3 5 6 := by bq_eq
    linarith [hchir, e]

private theorem ori_O_0_0_3_5 {g : Geo} (hF : FacOK g) (B_0_3_5_6 : 0 < (-1:ℝ) * Bq g 0 3 5 6) :
    0 < (1:ℝ) * Ar g 0 0 3 5 := by
    have e : Bq g 0 3 5 6 = (1:ℝ) * Bq g 0 3 5 6 := by bq_eq
    have := brk_rev hF 0 0 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_3_5_6])
    linarith

private theorem ori_O_1_3_5_6 {g : Geo} (hF : FacOK g) (B_0_3_5_6 : 0 < (-1:ℝ) * Bq g 0 3 5 6) :
    0 < (-1:ℝ) * Ar g 1 3 5 6 := by
    have e : Bq g 3 5 6 0 = (-1:ℝ) * Bq g 0 3 5 6 := by bq_eq
    have := brk_rev hF 1 3 5 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_3_5_6])
    linarith

private theorem ori_O_3_0_3_6 {g : Geo} (hF : FacOK g) (B_0_3_5_6 : 0 < (-1:ℝ) * Bq g 0 3 5 6) :
    0 < (-1:ℝ) * Ar g 3 0 3 6 := by
    have e : Bq g 0 3 6 5 = (-1:ℝ) * Bq g 0 3 5 6 := by bq_eq
    have := brk_rev hF 3 0 3 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_3_5_6])
    linarith

private theorem ori_B_0_1_3_5 {g : Geo} (hF : FacOK g) (O_0_0_3_5 : 0 < (1:ℝ) * Ar g 0 0 3 5) :
    0 < (-1:ℝ) * Bq g 0 1 3 5 := by
    have e : Bq g 0 3 5 1 = (1:ℝ) * Bq g 0 1 3 5 := by bq_eq
    have := brk_fwd hF 0 0 3 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_0_0_3_5
    rw [e] at this
    linarith

private theorem ori_B_0_3_4_5 {g : Geo} (hF : FacOK g) (O_0_0_3_5 : 0 < (1:ℝ) * Ar g 0 0 3 5) :
    0 < (1:ℝ) * Bq g 0 3 4 5 := by
    have e : Bq g 0 3 5 4 = (-1:ℝ) * Bq g 0 3 4 5 := by bq_eq
    have := brk_fwd hF 0 0 3 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_0_0_3_5
    rw [e] at this
    linarith

private theorem ori_B_2_3_5_6 {g : Geo} (hF : FacOK g) (O_1_3_5_6 : 0 < (-1:ℝ) * Ar g 1 3 5 6) :
    0 < (-1:ℝ) * Bq g 2 3 5 6 := by
    have e : Bq g 3 5 6 2 = (-1:ℝ) * Bq g 2 3 5 6 := by bq_eq
    have := brk_fwd hF 1 3 5 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_1_3_5_6
    rw [e] at this
    linarith

private theorem ori_B_3_4_5_6 {g : Geo} (hF : FacOK g) (O_1_3_5_6 : 0 < (-1:ℝ) * Ar g 1 3 5 6) :
    0 < (1:ℝ) * Bq g 3 4 5 6 := by
    have e : Bq g 3 5 6 4 = (1:ℝ) * Bq g 3 4 5 6 := by bq_eq
    have := brk_fwd hF 1 3 5 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_1_3_5_6
    rw [e] at this
    linarith

private theorem ori_B_0_1_3_6 {g : Geo} (hF : FacOK g) (O_3_0_3_6 : 0 < (-1:ℝ) * Ar g 3 0 3 6) :
    0 < (1:ℝ) * Bq g 0 1 3 6 := by
    have e : Bq g 0 3 6 1 = (1:ℝ) * Bq g 0 1 3 6 := by bq_eq
    have := brk_fwd hF 3 0 3 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_3_0_3_6
    rw [e] at this
    linarith

private theorem ori_B_0_2_3_6 {g : Geo} (hF : FacOK g) (O_3_0_3_6 : 0 < (-1:ℝ) * Ar g 3 0 3 6) :
    0 < (1:ℝ) * Bq g 0 2 3 6 := by
    have e : Bq g 0 3 6 2 = (1:ℝ) * Bq g 0 2 3 6 := by bq_eq
    have := brk_fwd hF 3 0 3 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_3_0_3_6
    rw [e] at this
    linarith

private theorem ori_B_0_3_4_6 {g : Geo} (hF : FacOK g) (O_3_0_3_6 : 0 < (-1:ℝ) * Ar g 3 0 3 6) :
    0 < (-1:ℝ) * Bq g 0 3 4 6 := by
    have e : Bq g 0 3 6 4 = (-1:ℝ) * Bq g 0 3 4 6 := by bq_eq
    have := brk_fwd hF 3 0 3 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_3_0_3_6
    rw [e] at this
    linarith

private theorem ori_O_0_0_2_3 {g : Geo} (hF : FacOK g) (B_0_2_3_6 : 0 < (1:ℝ) * Bq g 0 2 3 6) :
    0 < (-1:ℝ) * Ar g 0 0 2 3 := by
    have e : Bq g 0 2 3 6 = (1:ℝ) * Bq g 0 2 3 6 := by bq_eq
    have := brk_rev hF 0 0 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_2_3_6])
    linarith

private theorem ori_O_0_2_3_5 {g : Geo} (hF : FacOK g) (B_2_3_5_6 : 0 < (-1:ℝ) * Bq g 2 3 5 6) :
    0 < (1:ℝ) * Ar g 0 2 3 5 := by
    have e : Bq g 2 3 5 6 = (1:ℝ) * Bq g 2 3 5 6 := by bq_eq
    have := brk_rev hF 0 2 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_2_3_5_6])
    linarith

private theorem ori_O_1_1_3_5 {g : Geo} (hF : FacOK g) (B_0_1_3_5 : 0 < (-1:ℝ) * Bq g 0 1 3 5) :
    0 < (-1:ℝ) * Ar g 1 1 3 5 := by
    have e : Bq g 1 3 5 0 = (-1:ℝ) * Bq g 0 1 3 5 := by bq_eq
    have := brk_rev hF 1 1 3 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_1_3_5])
    linarith

private theorem ori_O_1_1_3_6 {g : Geo} (hF : FacOK g) (B_0_1_3_6 : 0 < (1:ℝ) * Bq g 0 1 3 6) :
    0 < (1:ℝ) * Ar g 1 1 3 6 := by
    have e : Bq g 1 3 6 0 = (-1:ℝ) * Bq g 0 1 3 6 := by bq_eq
    have := brk_rev hF 1 1 3 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_1_3_6])
    linarith

private theorem ori_O_4_0_4_6 {g : Geo} (hF : FacOK g) (B_0_3_4_6 : 0 < (-1:ℝ) * Bq g 0 3 4 6) :
    0 < (1:ℝ) * Ar g 4 0 4 6 := by
    have e : Bq g 0 4 6 3 = (1:ℝ) * Bq g 0 3 4 6 := by bq_eq
    have := brk_rev hF 4 0 4 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_3_4_6])
    linarith

private theorem ori_B_0_1_2_3 {g : Geo} (hF : FacOK g) (O_0_0_2_3 : 0 < (-1:ℝ) * Ar g 0 0 2 3) :
    0 < (1:ℝ) * Bq g 0 1 2 3 := by
    have e : Bq g 0 2 3 1 = (1:ℝ) * Bq g 0 1 2 3 := by bq_eq
    have := brk_fwd hF 0 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_0_0_2_3
    rw [e] at this
    linarith

private theorem ori_B_0_2_3_4 {g : Geo} (hF : FacOK g) (O_0_0_2_3 : 0 < (-1:ℝ) * Ar g 0 0 2 3) :
    0 < (1:ℝ) * Bq g 0 2 3 4 := by
    have e : Bq g 0 2 3 4 = (1:ℝ) * Bq g 0 2 3 4 := by bq_eq
    have := brk_fwd hF 0 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_0_0_2_3
    rw [e] at this
    linarith

private theorem ori_B_1_2_3_5 {g : Geo} (hF : FacOK g) (O_0_2_3_5 : 0 < (1:ℝ) * Ar g 0 2 3 5) :
    0 < (1:ℝ) * Bq g 1 2 3 5 := by
    have e : Bq g 2 3 5 1 = (-1:ℝ) * Bq g 1 2 3 5 := by bq_eq
    have := brk_fwd hF 0 2 3 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_0_2_3_5
    rw [e] at this
    linarith

private theorem ori_B_2_3_4_5 {g : Geo} (hF : FacOK g) (O_0_2_3_5 : 0 < (1:ℝ) * Ar g 0 2 3 5) :
    0 < (1:ℝ) * Bq g 2 3 4 5 := by
    have e : Bq g 2 3 5 4 = (-1:ℝ) * Bq g 2 3 4 5 := by bq_eq
    have := brk_fwd hF 0 2 3 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_0_2_3_5
    rw [e] at this
    linarith

private theorem ori_B_1_3_4_5 {g : Geo} (hF : FacOK g) (O_1_1_3_5 : 0 < (-1:ℝ) * Ar g 1 1 3 5) :
    0 < (-1:ℝ) * Bq g 1 3 4 5 := by
    have e : Bq g 1 3 5 4 = (-1:ℝ) * Bq g 1 3 4 5 := by bq_eq
    have := brk_fwd hF 1 1 3 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_1_1_3_5
    rw [e] at this
    linarith

private theorem ori_B_1_2_3_6 {g : Geo} (hF : FacOK g) (O_1_1_3_6 : 0 < (1:ℝ) * Ar g 1 1 3 6) :
    0 < (-1:ℝ) * Bq g 1 2 3 6 := by
    have e : Bq g 1 3 6 2 = (1:ℝ) * Bq g 1 2 3 6 := by bq_eq
    have := brk_fwd hF 1 1 3 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_1_1_3_6
    rw [e] at this
    linarith

private theorem ori_B_1_3_4_6 {g : Geo} (hF : FacOK g) (O_1_1_3_6 : 0 < (1:ℝ) * Ar g 1 1 3 6) :
    0 < (1:ℝ) * Bq g 1 3 4 6 := by
    have e : Bq g 1 3 6 4 = (-1:ℝ) * Bq g 1 3 4 6 := by bq_eq
    have := brk_fwd hF 1 1 3 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_1_1_3_6
    rw [e] at this
    linarith

private theorem ori_B_0_1_4_6 {g : Geo} (hF : FacOK g) (O_4_0_4_6 : 0 < (1:ℝ) * Ar g 4 0 4 6) :
    0 < (-1:ℝ) * Bq g 0 1 4 6 := by
    have e : Bq g 0 4 6 1 = (1:ℝ) * Bq g 0 1 4 6 := by bq_eq
    have := brk_fwd hF 4 0 4 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_4_0_4_6
    rw [e] at this
    linarith

private theorem ori_B_0_2_4_6 {g : Geo} (hF : FacOK g) (O_4_0_4_6 : 0 < (1:ℝ) * Ar g 4 0 4 6) :
    0 < (-1:ℝ) * Bq g 0 2 4 6 := by
    have e : Bq g 0 4 6 2 = (1:ℝ) * Bq g 0 2 4 6 := by bq_eq
    have := brk_fwd hF 4 0 4 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_4_0_4_6
    rw [e] at this
    linarith

private theorem ori_B_0_4_5_6 {g : Geo} (hF : FacOK g) (O_4_0_4_6 : 0 < (1:ℝ) * Ar g 4 0 4 6) :
    0 < (1:ℝ) * Bq g 0 4 5 6 := by
    have e : Bq g 0 4 6 5 = (-1:ℝ) * Bq g 0 4 5 6 := by bq_eq
    have := brk_fwd hF 4 0 4 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_4_0_4_6
    rw [e] at this
    linarith

private theorem ori_O_2_0_2_4 {g : Geo} (hF : FacOK g) (B_0_2_3_4 : 0 < (1:ℝ) * Bq g 0 2 3 4) :
    0 < (1:ℝ) * Ar g 2 0 2 4 := by
    have e : Bq g 0 2 4 3 = (-1:ℝ) * Bq g 0 2 3 4 := by bq_eq
    have := brk_rev hF 2 0 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_2_3_4])
    linarith

private theorem ori_O_5_1_4_5 {g : Geo} (hF : FacOK g) (B_1_3_4_5 : 0 < (-1:ℝ) * Bq g 1 3 4 5) :
    0 < (1:ℝ) * Ar g 5 1 4 5 := by
    have e : Bq g 1 4 5 3 = (1:ℝ) * Bq g 1 3 4 5 := by bq_eq
    have := brk_rev hF 5 1 4 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_1_3_4_5])
    linarith

private theorem ori_O_6_1_4_6 {g : Geo} (hF : FacOK g) (B_0_1_4_6 : 0 < (-1:ℝ) * Bq g 0 1 4 6) :
    0 < (-1:ℝ) * Ar g 6 1 4 6 := by
    have e : Bq g 1 4 6 0 = (-1:ℝ) * Bq g 0 1 4 6 := by bq_eq
    have := brk_rev hF 6 1 4 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_1_4_6])
    linarith

private theorem ori_O_7_2_4_5 {g : Geo} (hF : FacOK g) (B_2_3_4_5 : 0 < (1:ℝ) * Bq g 2 3 4 5) :
    0 < (-1:ℝ) * Ar g 7 2 4 5 := by
    have e : Bq g 2 4 5 3 = (1:ℝ) * Bq g 2 3 4 5 := by bq_eq
    have := brk_rev hF 7 2 4 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_2_3_4_5])
    linarith

private theorem ori_B_0_1_2_4 {g : Geo} (hF : FacOK g) (O_2_0_2_4 : 0 < (1:ℝ) * Ar g 2 0 2 4) :
    0 < (-1:ℝ) * Bq g 0 1 2 4 := by
    have e : Bq g 0 2 4 1 = (1:ℝ) * Bq g 0 1 2 4 := by bq_eq
    have := brk_fwd hF 2 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_2_0_2_4
    rw [e] at this
    linarith

private theorem ori_B_0_2_4_5 {g : Geo} (hF : FacOK g) (O_2_0_2_4 : 0 < (1:ℝ) * Ar g 2 0 2 4) :
    0 < (-1:ℝ) * Bq g 0 2 4 5 := by
    have e : Bq g 0 2 4 5 = (1:ℝ) * Bq g 0 2 4 5 := by bq_eq
    have := brk_fwd hF 2 0 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_2_0_2_4
    rw [e] at this
    linarith

private theorem ori_B_0_1_4_5 {g : Geo} (hF : FacOK g) (O_5_1_4_5 : 0 < (1:ℝ) * Ar g 5 1 4 5) :
    0 < (1:ℝ) * Bq g 0 1 4 5 := by
    have e : Bq g 1 4 5 0 = (-1:ℝ) * Bq g 0 1 4 5 := by bq_eq
    have := brk_fwd hF 5 1 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_5_1_4_5
    rw [e] at this
    linarith

private theorem ori_B_1_2_4_5 {g : Geo} (hF : FacOK g) (O_5_1_4_5 : 0 < (1:ℝ) * Ar g 5 1 4 5) :
    0 < (-1:ℝ) * Bq g 1 2 4 5 := by
    have e : Bq g 1 4 5 2 = (1:ℝ) * Bq g 1 2 4 5 := by bq_eq
    have := brk_fwd hF 5 1 4 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_5_1_4_5
    rw [e] at this
    linarith

private theorem ori_B_1_4_5_6 {g : Geo} (hF : FacOK g) (O_5_1_4_5 : 0 < (1:ℝ) * Ar g 5 1 4 5) :
    0 < (-1:ℝ) * Bq g 1 4 5 6 := by
    have e : Bq g 1 4 5 6 = (1:ℝ) * Bq g 1 4 5 6 := by bq_eq
    have := brk_fwd hF 5 1 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_5_1_4_5
    rw [e] at this
    linarith

private theorem ori_B_1_2_4_6 {g : Geo} (hF : FacOK g) (O_6_1_4_6 : 0 < (-1:ℝ) * Ar g 6 1 4 6) :
    0 < (1:ℝ) * Bq g 1 2 4 6 := by
    have e : Bq g 1 4 6 2 = (1:ℝ) * Bq g 1 2 4 6 := by bq_eq
    have := brk_fwd hF 6 1 4 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_6_1_4_6
    rw [e] at this
    linarith

private theorem ori_B_2_4_5_6 {g : Geo} (hF : FacOK g) (O_7_2_4_5 : 0 < (-1:ℝ) * Ar g 7 2 4 5) :
    0 < (1:ℝ) * Bq g 2 4 5 6 := by
    have e : Bq g 2 4 5 6 = (1:ℝ) * Bq g 2 4 5 6 := by bq_eq
    have := brk_fwd hF 7 2 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_7_2_4_5
    rw [e] at this
    linarith

private theorem ori_O_0_0_2_5 {g : Geo} (hF : FacOK g) (B_0_2_4_5 : 0 < (-1:ℝ) * Bq g 0 2 4 5) :
    0 < (-1:ℝ) * Ar g 0 0 2 5 := by
    have e : Bq g 0 2 5 4 = (-1:ℝ) * Bq g 0 2 4 5 := by bq_eq
    have := brk_rev hF 0 0 2 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_2_4_5])
    linarith

private theorem ori_O_1_1_5_6 {g : Geo} (hF : FacOK g) (B_1_4_5_6 : 0 < (-1:ℝ) * Bq g 1 4 5 6) :
    0 < (1:ℝ) * Ar g 1 1 5 6 := by
    have e : Bq g 1 5 6 4 = (1:ℝ) * Bq g 1 4 5 6 := by bq_eq
    have := brk_rev hF 1 1 5 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_1_4_5_6])
    linarith

private theorem ori_B_0_1_2_5 {g : Geo} (hF : FacOK g) (O_0_0_2_5 : 0 < (-1:ℝ) * Ar g 0 0 2 5) :
    0 < (1:ℝ) * Bq g 0 1 2 5 := by
    have e : Bq g 0 2 5 1 = (1:ℝ) * Bq g 0 1 2 5 := by bq_eq
    have := brk_fwd hF 0 0 2 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_0_0_2_5
    rw [e] at this
    linarith

private theorem ori_B_0_2_5_6 {g : Geo} (hF : FacOK g) (O_0_0_2_5 : 0 < (-1:ℝ) * Ar g 0 0 2 5) :
    0 < (1:ℝ) * Bq g 0 2 5 6 := by
    have e : Bq g 0 2 5 6 = (1:ℝ) * Bq g 0 2 5 6 := by bq_eq
    have := brk_fwd hF 0 0 2 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_0_0_2_5
    rw [e] at this
    linarith

private theorem ori_B_0_1_5_6 {g : Geo} (hF : FacOK g) (O_1_1_5_6 : 0 < (1:ℝ) * Ar g 1 1 5 6) :
    0 < (1:ℝ) * Bq g 0 1 5 6 := by
    have e : Bq g 1 5 6 0 = (-1:ℝ) * Bq g 0 1 5 6 := by bq_eq
    have := brk_fwd hF 1 1 5 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_1_1_5_6
    rw [e] at this
    linarith

private theorem ori_B_1_2_5_6 {g : Geo} (hF : FacOK g) (O_1_1_5_6 : 0 < (1:ℝ) * Ar g 1 1 5 6) :
    0 < (-1:ℝ) * Bq g 1 2 5 6 := by
    have e : Bq g 1 5 6 2 = (1:ℝ) * Bq g 1 2 5 6 := by bq_eq
    have := brk_fwd hF 1 1 5 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_1_1_5_6
    rw [e] at this
    linarith

set_option maxHeartbeats 0 in
/-- **The orientation chain**: the chirality `0 < Bq g 3 0 5 6` ([3056]) forces all 14 orientations (generated by `mkori16.py 3 0 5 6`). -/
theorem oriOK_of_chir {g : Geo} (hF : FacOK g) (hchir : 0 < Bq g 3 0 5 6) : OriOK g := by
  have B_0_3_5_6 : 0 < (-1:ℝ) * Bq g 0 3 5 6 :=
    ori_B_0_3_5_6 hchir
  have O_0_0_3_5 : 0 < (1:ℝ) * Ar g 0 0 3 5 :=
    ori_O_0_0_3_5 hF B_0_3_5_6
  have O_1_3_5_6 : 0 < (-1:ℝ) * Ar g 1 3 5 6 :=
    ori_O_1_3_5_6 hF B_0_3_5_6
  have O_3_0_3_6 : 0 < (-1:ℝ) * Ar g 3 0 3 6 :=
    ori_O_3_0_3_6 hF B_0_3_5_6
  have B_0_1_3_5 : 0 < (-1:ℝ) * Bq g 0 1 3 5 :=
    ori_B_0_1_3_5 hF O_0_0_3_5
  have B_0_3_4_5 : 0 < (1:ℝ) * Bq g 0 3 4 5 :=
    ori_B_0_3_4_5 hF O_0_0_3_5
  have B_2_3_5_6 : 0 < (-1:ℝ) * Bq g 2 3 5 6 :=
    ori_B_2_3_5_6 hF O_1_3_5_6
  have B_3_4_5_6 : 0 < (1:ℝ) * Bq g 3 4 5 6 :=
    ori_B_3_4_5_6 hF O_1_3_5_6
  have B_0_1_3_6 : 0 < (1:ℝ) * Bq g 0 1 3 6 :=
    ori_B_0_1_3_6 hF O_3_0_3_6
  have B_0_2_3_6 : 0 < (1:ℝ) * Bq g 0 2 3 6 :=
    ori_B_0_2_3_6 hF O_3_0_3_6
  have B_0_3_4_6 : 0 < (-1:ℝ) * Bq g 0 3 4 6 :=
    ori_B_0_3_4_6 hF O_3_0_3_6
  have O_0_0_2_3 : 0 < (-1:ℝ) * Ar g 0 0 2 3 :=
    ori_O_0_0_2_3 hF B_0_2_3_6
  have O_0_2_3_5 : 0 < (1:ℝ) * Ar g 0 2 3 5 :=
    ori_O_0_2_3_5 hF B_2_3_5_6
  have O_1_1_3_5 : 0 < (-1:ℝ) * Ar g 1 1 3 5 :=
    ori_O_1_1_3_5 hF B_0_1_3_5
  have O_1_1_3_6 : 0 < (1:ℝ) * Ar g 1 1 3 6 :=
    ori_O_1_1_3_6 hF B_0_1_3_6
  have O_4_0_4_6 : 0 < (1:ℝ) * Ar g 4 0 4 6 :=
    ori_O_4_0_4_6 hF B_0_3_4_6
  have B_0_1_2_3 : 0 < (1:ℝ) * Bq g 0 1 2 3 :=
    ori_B_0_1_2_3 hF O_0_0_2_3
  have B_0_2_3_4 : 0 < (1:ℝ) * Bq g 0 2 3 4 :=
    ori_B_0_2_3_4 hF O_0_0_2_3
  have B_1_2_3_5 : 0 < (1:ℝ) * Bq g 1 2 3 5 :=
    ori_B_1_2_3_5 hF O_0_2_3_5
  have B_2_3_4_5 : 0 < (1:ℝ) * Bq g 2 3 4 5 :=
    ori_B_2_3_4_5 hF O_0_2_3_5
  have B_1_3_4_5 : 0 < (-1:ℝ) * Bq g 1 3 4 5 :=
    ori_B_1_3_4_5 hF O_1_1_3_5
  have B_1_2_3_6 : 0 < (-1:ℝ) * Bq g 1 2 3 6 :=
    ori_B_1_2_3_6 hF O_1_1_3_6
  have B_1_3_4_6 : 0 < (1:ℝ) * Bq g 1 3 4 6 :=
    ori_B_1_3_4_6 hF O_1_1_3_6
  have B_0_1_4_6 : 0 < (-1:ℝ) * Bq g 0 1 4 6 :=
    ori_B_0_1_4_6 hF O_4_0_4_6
  have B_0_2_4_6 : 0 < (-1:ℝ) * Bq g 0 2 4 6 :=
    ori_B_0_2_4_6 hF O_4_0_4_6
  have B_0_4_5_6 : 0 < (1:ℝ) * Bq g 0 4 5 6 :=
    ori_B_0_4_5_6 hF O_4_0_4_6
  have O_2_0_2_4 : 0 < (1:ℝ) * Ar g 2 0 2 4 :=
    ori_O_2_0_2_4 hF B_0_2_3_4
  have O_5_1_4_5 : 0 < (1:ℝ) * Ar g 5 1 4 5 :=
    ori_O_5_1_4_5 hF B_1_3_4_5
  have O_6_1_4_6 : 0 < (-1:ℝ) * Ar g 6 1 4 6 :=
    ori_O_6_1_4_6 hF B_0_1_4_6
  have O_7_2_4_5 : 0 < (-1:ℝ) * Ar g 7 2 4 5 :=
    ori_O_7_2_4_5 hF B_2_3_4_5
  have B_0_1_2_4 : 0 < (-1:ℝ) * Bq g 0 1 2 4 :=
    ori_B_0_1_2_4 hF O_2_0_2_4
  have B_0_2_4_5 : 0 < (-1:ℝ) * Bq g 0 2 4 5 :=
    ori_B_0_2_4_5 hF O_2_0_2_4
  have B_0_1_4_5 : 0 < (1:ℝ) * Bq g 0 1 4 5 :=
    ori_B_0_1_4_5 hF O_5_1_4_5
  have B_1_2_4_5 : 0 < (-1:ℝ) * Bq g 1 2 4 5 :=
    ori_B_1_2_4_5 hF O_5_1_4_5
  have B_1_4_5_6 : 0 < (-1:ℝ) * Bq g 1 4 5 6 :=
    ori_B_1_4_5_6 hF O_5_1_4_5
  have B_1_2_4_6 : 0 < (1:ℝ) * Bq g 1 2 4 6 :=
    ori_B_1_2_4_6 hF O_6_1_4_6
  have B_2_4_5_6 : 0 < (1:ℝ) * Bq g 2 4 5 6 :=
    ori_B_2_4_5_6 hF O_7_2_4_5
  have O_0_0_2_5 : 0 < (-1:ℝ) * Ar g 0 0 2 5 :=
    ori_O_0_0_2_5 hF B_0_2_4_5
  have O_1_1_5_6 : 0 < (1:ℝ) * Ar g 1 1 5 6 :=
    ori_O_1_1_5_6 hF B_1_4_5_6
  have B_0_1_2_5 : 0 < (1:ℝ) * Bq g 0 1 2 5 :=
    ori_B_0_1_2_5 hF O_0_0_2_5
  have B_0_2_5_6 : 0 < (1:ℝ) * Bq g 0 2 5 6 :=
    ori_B_0_2_5_6 hF O_0_0_2_5
  have B_0_1_5_6 : 0 < (1:ℝ) * Bq g 0 1 5 6 :=
    ori_B_0_1_5_6 hF O_1_1_5_6
  have B_1_2_5_6 : 0 < (-1:ℝ) * Bq g 1 2 5 6 :=
    ori_B_1_2_5_6 hF O_1_1_5_6
  intro e he
  simp only [Shape.oriTab, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine perms6_sound g _ _ _ _ _ ?_ <;> push_cast <;> assumption


end Minimality.H16.SAT
