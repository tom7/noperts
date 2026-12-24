module
public import Minimality.SignSAT.Rows
/-!
# Type 24: the data for the shared sign-matrix SAT bridge (`Minimality.SignSAT`)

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
namespace Minimality.H24.SAT
open Minimality.H29.SAT Minimality.SATTree Minimality.SignSAT
/-- Routes for the determinants of three differences. -/
def tri : KT Rt :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf 23 (Rt.fac 0 0 1 2 2) .leaf) 24 (Rt.fac
   0 0 1 3 2) (.node .leaf 25 (Rt.fac 0 0 1 4 2) (.node .leaf 26 (Rt.fac 0 0 1 5 2) .leaf))) 27 Rt.zc (.node (.node
   .leaf 28 (Rt.fac 0 0 1 7 2) .leaf) 29 (Rt.fac 0 0 1 8 2) (.node .leaf 30 (Rt.fac 0 0 1 9 2) (.node .leaf 31 (Rt.fac
   0 0 1 10 2) .leaf)))) 32 (Rt.fac 0 0 1 11 2) (.node (.node (.node .leaf 33 (Rt.fac 0 0 1 12 2) .leaf) 34 (Rt.fac 0
   0 1 13 2) (.node .leaf 35 (Rt.fac 0 0 1 14 2) (.node .leaf 36 (Rt.fac 0 0 1 15 2) .leaf))) 37 (Rt.fac 0 0 1 16 2)
   (.node (.node .leaf 38 (Rt.fac 0 0 1 17 2) .leaf) 39 (Rt.fac 0 0 1 18 2) (.node .leaf 40 (Rt.fac 0 0 1 19 2) (.node
   .leaf 41 (Rt.fac 0 0 1 20 2) .leaf))))) 45 (Rt.fac 3 2 3 0 0) (.node (.node (.node (.node .leaf 46 (Rt.fac 3 2 4 0
   0) .leaf) 47 (Rt.fac 1 0 5 2 1) (.node .leaf 48 (Rt.fac 0 0 6 2 1) (.node .leaf 49 Rt.zc .leaf))) 50 (Rt.b4 3 0 3 4
   1 (-1)) (.node (.node .leaf 51 (Rt.b4 3 0 3 5 1 (-1)) .leaf) 52 (Rt.fac 1 0 10 2 1) (.node .leaf 53 (Rt.b4 0 0 1 2
   3 (-1)) (.node .leaf 54 (Rt.at (V.lv 0 1 3 2 4) 1) .leaf)))) 55 (Rt.at (V.lv 0 1 3 2 5) 1) (.node (.node (.node
   .leaf 56 (Rt.at (V.lv 0 1 3 2 6) 1) .leaf) 57 (Rt.fac 3 2 15 0 0) (.node .leaf 58 (Rt.fac 3 2 16 0 0) (.node .leaf
   59 (Rt.b4 1 0 1 6 3 1) .leaf))) 60 (Rt.fac 3 2 18 0 0) (.node (.node .leaf 61 (Rt.at (V.lv 0 1 3 4 6) 1) (.node
   .leaf 62 (Rt.at (V.lv 0 1 3 5 6) 1) .leaf)) 67 (Rt.fac 3 3 4 0 0) (.node .leaf 68 (Rt.fac 1 0 5 3 1) (.node .leaf
   69 (Rt.fac 0 0 6 3 1) .leaf)))))) 70 (Rt.b4 3 0 3 4 1 1) (.node (.node (.node (.node (.node .leaf 71 Rt.zc .leaf)
   72 (Rt.b4 3 0 4 5 1 (-1)) (.node .leaf 73 (Rt.fac 1 0 10 3 1) (.node .leaf 74 (Rt.at (V.lv 0 1 4 2 3) 1) .leaf)))
   75 (Rt.b4 0 0 1 2 4 (-1)) (.node (.node .leaf 76 (Rt.at (V.lv 0 1 4 2 5) 1) .leaf) 77 (Rt.at (V.lv 0 1 4 2 6) 1)
   (.node .leaf 78 (Rt.fac 3 3 15 0 0) (.node .leaf 79 (Rt.fac 3 3 16 0 0) .leaf)))) 80 (Rt.at (V.lv 0 1 4 3 6) 1)
   (.node (.node (.node .leaf 81 (Rt.fac 3 3 18 0 0) .leaf) 82 (Rt.fac 4 3 19 0 0) (.node .leaf 83 (Rt.at (V.lv 0 1 4
   5 6) 1) (.node .leaf 89 (Rt.fac 1 0 5 4 1) .leaf))) 90 (Rt.fac 0 0 6 4 1) (.node (.node .leaf 91 (Rt.b4 3 0 3 5 1
   1) (.node .leaf 92 (Rt.b4 3 0 4 5 1 1) .leaf)) 93 Rt.zc (.node .leaf 94 (Rt.fac 1 0 10 4 1) (.node .leaf 95 (Rt.at
   (V.lv 0 1 5 2 3) 1) .leaf))))) 96 (Rt.at (V.lv 0 1 5 2 4) 1) (.node (.node (.node (.node .leaf 97 (Rt.fac 2 4 13 0
   0) .leaf) 98 (Rt.at (V.lv 0 1 5 2 6) 1) (.node .leaf 99 (Rt.fac 3 4 15 0 0) (.node .leaf 100 (Rt.fac 3 4 16 0 0)
   .leaf))) 101 (Rt.at (V.lv 0 1 5 3 6) 1) (.node (.node .leaf 102 (Rt.fac 3 4 18 0 0) .leaf) 103 (Rt.at (V.lv 0 1 5 4
   6) 1) (.node .leaf 104 (Rt.b4 1 0 1 6 5 1) (.node .leaf 111 (Rt.fac 0 0 6 5 1) .leaf)))) 112 (Rt.fac 1 0 5 7 2)
   (.node (.node (.node .leaf 113 (Rt.fac 1 0 5 8 2) .leaf) 114 (Rt.fac 1 0 5 9 2) (.node .leaf 115 Rt.zc (.node .leaf
   116 (Rt.fac 1 0 5 11 2) .leaf))) 117 (Rt.fac 1 0 5 12 2) (.node (.node .leaf 118 (Rt.fac 1 0 5 13 2) (.node .leaf
   119 (Rt.fac 1 0 5 14 2) .leaf)) 120 (Rt.fac 1 0 5 15 2) (.node .leaf 121 (Rt.fac 1 0 5 16 2) (.node .leaf 122
   (Rt.fac 1 0 5 17 2) .leaf))))))) 123 (Rt.fac 1 0 5 18 2) (.node (.node (.node (.node (.node (.node .leaf 124
   (Rt.fac 1 0 5 19 2) .leaf) 125 (Rt.fac 1 0 5 20 2) (.node .leaf 133 (Rt.fac 0 0 6 7 2) (.node .leaf 134 (Rt.fac 0 0
   6 8 2) .leaf))) 135 (Rt.fac 0 0 6 9 2) (.node (.node .leaf 136 (Rt.fac 0 0 6 10 2) .leaf) 137 (Rt.fac 0 0 6 11 2)
   (.node .leaf 138 (Rt.fac 0 0 6 12 2) (.node .leaf 139 (Rt.fac 0 0 6 13 2) .leaf)))) 140 (Rt.fac 0 0 6 14 2) (.node
   (.node (.node .leaf 141 (Rt.fac 0 0 6 15 2) .leaf) 142 (Rt.fac 0 0 6 16 2) (.node .leaf 143 (Rt.fac 0 0 6 17 2)
   (.node .leaf 144 (Rt.fac 0 0 6 18 2) .leaf))) 145 (Rt.fac 0 0 6 19 2) (.node (.node .leaf 146 (Rt.fac 0 0 6 20 2)
   .leaf) 155 (Rt.b4 3 0 3 4 1 (-1)) (.node .leaf 156 (Rt.b4 3 0 3 5 1 (-1)) (.node .leaf 157 (Rt.fac 1 0 10 7 1)
   .leaf))))) 158 (Rt.b4 0 0 1 2 3 (-1)) (.node (.node (.node (.node .leaf 159 (Rt.at (V.lv 0 1 3 2 4) 1) .leaf) 160
   (Rt.at (V.lv 0 1 3 2 5) 1) (.node .leaf 161 (Rt.at (V.lv 0 1 3 2 6) 1) (.node .leaf 162 (Rt.b4 3 0 3 4 1 (-1))
   .leaf))) 163 (Rt.b4 3 0 3 5 1 (-1)) (.node (.node .leaf 164 (Rt.b4 1 0 1 6 3 1) .leaf) 165 (Rt.at (V.lv 0 1 3 4 5)
   1) (.node .leaf 166 (Rt.at (V.lv 0 1 3 4 6) 1) (.node .leaf 167 (Rt.at (V.lv 0 1 3 5 6) 1) .leaf)))) 177 (Rt.b4 3 0
   4 5 1 (-1)) (.node (.node (.node .leaf 178 (Rt.fac 1 0 10 8 1) .leaf) 179 (Rt.at (V.lv 0 1 4 2 3) 1) (.node .leaf
   180 (Rt.b4 0 0 1 2 4 (-1)) (.node .leaf 181 (Rt.at (V.lv 0 1 4 2 5) 1) .leaf))) 182 (Rt.at (V.lv 0 1 4 2 6) 1)
   (.node (.node .leaf 183 (Rt.b4 3 0 3 4 1 (-1)) (.node .leaf 184 (Rt.at (V.lv 0 1 4 3 5) 1) .leaf)) 185 (Rt.at (V.lv
   0 1 4 3 6) 1) (.node .leaf 186 (Rt.b4 3 0 4 5 1 (-1)) (.node .leaf 187 (Rt.b4 1 0 1 6 4 1) .leaf)))))) 188 (Rt.at
   (V.lv 0 1 4 5 6) 1) (.node (.node (.node (.node (.node .leaf 199 (Rt.fac 1 0 10 9 1) .leaf) 200 (Rt.at (V.lv 0 1 5
   2 3) 1) (.node .leaf 201 (Rt.at (V.lv 0 1 5 2 4) 1) (.node .leaf 202 (Rt.b4 0 0 1 2 5 (-1)) .leaf))) 203 (Rt.at
   (V.lv 0 1 5 2 6) 1) (.node (.node .leaf 204 (Rt.at (V.lv 0 1 5 3 4) 1) .leaf) 205 (Rt.b4 3 0 3 5 1 (-1)) (.node
   .leaf 206 (Rt.at (V.lv 0 1 5 3 6) 1) (.node .leaf 207 (Rt.b4 3 0 4 5 1 (-1)) .leaf)))) 208 (Rt.at (V.lv 0 1 5 4 6)
   1) (.node (.node (.node .leaf 209 (Rt.b4 1 0 1 6 5 1) .leaf) 221 (Rt.fac 1 0 10 11 2) (.node .leaf 222 (Rt.fac 1 0
   10 12 2) (.node .leaf 223 (Rt.fac 1 0 10 13 2) .leaf))) 224 (Rt.fac 1 0 10 14 2) (.node (.node .leaf 225 (Rt.fac 1
   0 10 15 2) (.node .leaf 226 (Rt.fac 1 0 10 16 2) .leaf)) 227 (Rt.fac 1 0 10 17 2) (.node .leaf 228 (Rt.fac 1 0 10
   18 2) (.node .leaf 229 (Rt.fac 1 0 10 19 2) .leaf))))) 230 (Rt.fac 1 0 10 20 2) (.node (.node (.node (.node .leaf
   243 (Rt.at (V.lv 2 3 4 0 1) 1) .leaf) 244 (Rt.fac 6 11 13 0 0) (.node .leaf 245 (Rt.fac 7 11 14 0 0) (.node .leaf
   246 (Rt.at (V.lv 2 3 4 0 1) 1) .leaf))) 247 (Rt.fac 6 11 16 0 0) (.node (.node .leaf 248 (Rt.fac 7 11 17 0 0)
   .leaf) 249 (Rt.at (V.mv 0 11 18) 1) (.node .leaf 250 (Rt.at (V.mv 0 11 19) 1) (.node .leaf 251 (Rt.at (V.mv 0 11
   20) 1) .leaf)))) 265 (Rt.at (V.lv 2 4 5 0 1) 1) (.node (.node (.node .leaf 266 (Rt.at (V.lv 2 4 6 0 1) 1) .leaf)
   267 (Rt.at (V.lv 2 3 4 0 1) 1) (.node .leaf 268 (Rt.at (V.mv 0 12 16) 1) (.node .leaf 269 (Rt.at (V.mv 0 12 17) 1)
   .leaf))) 270 (Rt.at (V.lv 2 4 5 0 1) 1) (.node (.node .leaf 271 (Rt.at (V.lv 2 4 6 0 1) 1) (.node .leaf 272 (Rt.at
   (V.mv 0 12 20) 1) .leaf)) 287 (Rt.at (V.lv 2 5 6 0 1) 1) (.node .leaf 288 (Rt.at (V.mv 0 13 15) 1) (.node .leaf 289
   (Rt.fac 6 13 16 0 0) .leaf)))))))) 290 (Rt.at (V.mv 0 13 17) 1) (.node (.node (.node (.node (.node (.node (.node
   .leaf 291 (Rt.at (V.lv 2 4 5 0 1) 1) .leaf) 292 (Rt.at (V.mv 0 13 19) 1) (.node .leaf 293 (Rt.at (V.lv 2 5 6 0 1)
   1) (.node .leaf 309 (Rt.at (V.mv 0 14 15) 1) .leaf))) 310 (Rt.at (V.mv 0 14 16) 1) (.node (.node .leaf 311 (Rt.fac
   7 14 17 0 0) .leaf) 312 (Rt.at (V.mv 0 14 18) 1) (.node .leaf 313 (Rt.at (V.lv 2 4 6 0 1) 1) (.node .leaf 314
   (Rt.at (V.lv 2 5 6 0 1) 1) .leaf)))) 331 (Rt.fac 3 15 16 0 0) (.node (.node (.node .leaf 332 (Rt.fac 8 15 17 0 0)
   .leaf) 333 (Rt.fac 3 15 18 0 0) (.node .leaf 334 (Rt.fac 8 15 19 0 0) (.node .leaf 335 (Rt.at (V.mv 0 15 20) 1)
   .leaf))) 353 (Rt.at (V.lv 3 5 6 0 1) 1) (.node (.node .leaf 354 (Rt.fac 3 16 18 0 0) .leaf) 355 (Rt.at (V.mv 0 16
   19) 1) (.node .leaf 356 (Rt.at (V.lv 3 5 6 0 1) 1) (.node .leaf 375 (Rt.at (V.mv 0 17 18) 1) .leaf))))) 376 (Rt.fac
   8 17 19 0 0) (.node (.node (.node (.node .leaf 377 (Rt.at (V.lv 3 5 6 0 1) 1) .leaf) 397 (Rt.at (V.lv 4 5 6 0 1) 1)
   (.node .leaf 398 (Rt.at (V.lv 4 5 6 0 1) 1) (.node .leaf 419 (Rt.at (V.lv 4 5 6 0 1) 1) .leaf))) 486 (Rt.fac 3 2 3
   1 0) (.node (.node .leaf 487 (Rt.fac 2 1 4 2 1) .leaf) 488 (Rt.b4 7 2 3 6 0 1) (.node .leaf 489 (Rt.fac 0 1 6 2 1)
   (.node .leaf 490 (Rt.b4 0 0 1 2 3 1) .leaf)))) 491 (Rt.at (V.lv 0 2 3 1 4) 1) (.node (.node (.node .leaf 492 (Rt.at
   (V.lv 0 2 3 1 5) 1) .leaf) 493 (Rt.at (V.lv 0 2 3 1 6) 1) (.node .leaf 494 Rt.zc (.node .leaf 495 (Rt.b4 3 0 3 4 2
   (-1)) .leaf))) 496 (Rt.fac 2 1 13 2 1) (.node (.node .leaf 497 (Rt.b4 7 2 3 6 0 1) (.node .leaf 498 (Rt.fac 3 2 15
   1 0) .leaf)) 499 (Rt.fac 3 2 16 1 0) (.node .leaf 500 (Rt.b4 7 2 3 6 0 1) (.node .leaf 501 (Rt.fac 3 2 18 1 0)
   .leaf)))))) 502 (Rt.at (V.lv 0 2 3 4 6) 1) (.node (.node (.node (.node (.node .leaf 503 (Rt.at (V.lv 0 2 3 5 6) 1)
   .leaf) 508 (Rt.fac 2 1 4 3 1) (.node .leaf 509 (Rt.fac 4 3 5 1 0) (.node .leaf 510 (Rt.fac 0 1 6 3 1) .leaf))) 511
   (Rt.at (V.lv 0 2 4 1 3) 1) (.node (.node .leaf 512 (Rt.b4 0 0 1 2 4 1) .leaf) 513 (Rt.at (V.lv 0 2 4 1 5) 1) (.node
   .leaf 514 (Rt.at (V.lv 0 2 4 1 6) 1) (.node .leaf 515 (Rt.b4 3 0 3 4 2 1) .leaf)))) 516 Rt.zc (.node (.node (.node
   .leaf 517 (Rt.fac 2 1 13 3 1) .leaf) 518 (Rt.b4 4 0 4 6 2 (-1)) (.node .leaf 519 (Rt.fac 3 3 15 1 0) (.node .leaf
   520 (Rt.fac 3 3 16 1 0) .leaf))) 521 (Rt.at (V.lv 0 2 4 3 6) 1) (.node (.node .leaf 522 (Rt.fac 3 3 18 1 0) (.node
   .leaf 523 (Rt.fac 4 3 19 1 0) .leaf)) 524 (Rt.at (V.lv 0 2 4 5 6) 1) (.node .leaf 530 (Rt.fac 2 1 4 5 2) (.node
   .leaf 531 (Rt.fac 0 1 6 4 1) .leaf))))) 532 (Rt.fac 2 1 4 7 2) (.node (.node (.node (.node .leaf 533 (Rt.fac 2 1 4
   8 2) .leaf) 534 (Rt.fac 2 1 4 9 2) (.node .leaf 535 (Rt.fac 2 1 4 10 2) (.node .leaf 536 (Rt.fac 2 1 4 11 2)
   .leaf))) 537 (Rt.fac 2 1 4 12 2) (.node (.node .leaf 538 Rt.zc .leaf) 539 (Rt.fac 2 1 4 14 2) (.node .leaf 540
   (Rt.fac 2 1 4 15 2) (.node .leaf 541 (Rt.fac 2 1 4 16 2) .leaf)))) 542 (Rt.fac 2 1 4 17 2) (.node (.node (.node
   .leaf 543 (Rt.fac 2 1 4 18 2) .leaf) 544 (Rt.fac 2 1 4 19 2) (.node .leaf 545 (Rt.fac 2 1 4 20 2) (.node .leaf 552
   (Rt.fac 0 1 6 5 1) .leaf))) 553 (Rt.at (V.lv 0 2 6 1 3) 1) (.node (.node .leaf 554 (Rt.at (V.lv 0 2 6 1 4) 1)
   (.node .leaf 555 (Rt.at (V.lv 0 2 6 1 5) 1) .leaf)) 556 (Rt.fac 1 5 10 1 0) (.node .leaf 557 (Rt.b4 7 2 3 6 0 (-1))
   (.node .leaf 558 (Rt.b4 4 0 4 6 2 1) .leaf))))))) 559 (Rt.fac 2 1 13 5 1) (.node (.node (.node (.node (.node (.node
   .leaf 560 Rt.zc .leaf) 561 (Rt.at (V.lv 0 2 6 3 4) 1) (.node .leaf 562 (Rt.at (V.lv 0 2 6 3 5) 1) (.node .leaf 563
   (Rt.b4 7 2 3 6 0 1) .leaf))) 564 (Rt.at (V.lv 0 2 6 4 5) 1) (.node (.node .leaf 565 (Rt.fac 4 5 19 1 0) .leaf) 566
   (Rt.b4 2 0 2 5 6 (-1)) (.node .leaf 574 (Rt.fac 0 1 6 7 2) (.node .leaf 575 (Rt.fac 0 1 6 8 2) .leaf)))) 576
   (Rt.fac 0 1 6 9 2) (.node (.node (.node .leaf 577 (Rt.fac 0 1 6 10 2) .leaf) 578 (Rt.fac 0 1 6 11 2) (.node .leaf
   579 (Rt.fac 0 1 6 12 2) (.node .leaf 580 (Rt.fac 0 1 6 13 2) .leaf))) 581 (Rt.fac 0 1 6 14 2) (.node (.node .leaf
   582 (Rt.fac 0 1 6 15 2) .leaf) 583 (Rt.fac 0 1 6 16 2) (.node .leaf 584 (Rt.fac 0 1 6 17 2) (.node .leaf 585
   (Rt.fac 0 1 6 18 2) .leaf))))) 586 (Rt.fac 0 1 6 19 2) (.node (.node (.node (.node .leaf 587 (Rt.fac 0 1 6 20 2)
   .leaf) 596 (Rt.at (V.lv 1 3 4 0 2) 1) (.node .leaf 597 (Rt.at (V.lv 1 3 5 0 2) 1) (.node .leaf 598 (Rt.at (V.lv 1 3
   6 0 2) 1) .leaf))) 599 (Rt.b4 0 0 1 2 3 (-1)) (.node (.node .leaf 600 (Rt.at (V.lv 0 2 4 1 3) (-1)) .leaf) 601
   (Rt.fac 2 1 13 7 1) (.node .leaf 602 (Rt.at (V.lv 0 2 6 1 3) (-1)) (.node .leaf 603 (Rt.at (V.lv 1 3 4 0 2) 1)
   .leaf)))) 604 (Rt.at (V.lv 1 3 5 0 2) 1) (.node (.node (.node .leaf 605 (Rt.at (V.lv 1 3 6 0 2) 1) .leaf) 606
   (Rt.at (V.mv 1 7 18) 1) (.node .leaf 607 (Rt.at (V.mv 1 7 19) 1) (.node .leaf 608 (Rt.at (V.mv 1 7 20) 1) .leaf)))
   618 (Rt.at (V.lv 1 4 5 0 2) 1) (.node (.node .leaf 619 (Rt.at (V.lv 1 4 6 0 2) 1) (.node .leaf 620 (Rt.at (V.lv 0 2
   3 1 4) (-1)) .leaf)) 621 (Rt.b4 0 0 1 2 4 (-1)) (.node .leaf 622 (Rt.fac 2 1 13 8 1) (.node .leaf 623 (Rt.at (V.lv
   0 2 6 1 4) (-1)) .leaf)))))) 624 (Rt.at (V.lv 1 3 4 0 2) 1) (.node (.node (.node (.node (.node .leaf 625 (Rt.at
   (V.mv 1 8 16) 1) .leaf) 626 (Rt.at (V.mv 1 8 17) 1) (.node .leaf 627 (Rt.at (V.lv 1 4 5 0 2) 1) (.node .leaf 628
   (Rt.at (V.lv 1 4 6 0 2) 1) .leaf))) 629 (Rt.at (V.mv 1 8 20) 1) (.node (.node .leaf 640 (Rt.at (V.lv 1 5 6 0 2) 1)
   .leaf) 641 (Rt.at (V.lv 0 2 3 1 5) (-1)) (.node .leaf 642 (Rt.at (V.lv 0 2 4 1 5) (-1)) (.node .leaf 643 (Rt.fac 2
   1 13 9 1) .leaf)))) 644 (Rt.at (V.lv 0 2 6 1 5) (-1)) (.node (.node (.node .leaf 645 (Rt.at (V.mv 1 9 15) 1) .leaf)
   646 (Rt.at (V.lv 1 3 5 0 2) 1) (.node .leaf 647 (Rt.at (V.mv 1 9 17) 1) (.node .leaf 648 (Rt.at (V.lv 1 4 5 0 2) 1)
   .leaf))) 649 (Rt.at (V.mv 1 9 19) 1) (.node (.node .leaf 650 (Rt.at (V.lv 1 5 6 0 2) 1) (.node .leaf 662 (Rt.at
   (V.lv 0 2 3 1 6) (-1)) .leaf)) 663 (Rt.at (V.lv 0 2 4 1 6) (-1)) (.node .leaf 664 (Rt.fac 2 1 13 10 1) (.node .leaf
   665 (Rt.fac 5 10 14 1 0) .leaf))))) 666 (Rt.at (V.mv 1 10 15) 1) (.node (.node (.node (.node .leaf 667 (Rt.at (V.mv
   1 10 16) 1) .leaf) 668 (Rt.at (V.lv 1 3 6 0 2) 1) (.node .leaf 669 (Rt.at (V.mv 1 10 18) 1) (.node .leaf 670 (Rt.at
   (V.lv 1 4 6 0 2) 1) .leaf))) 671 (Rt.at (V.lv 1 5 6 0 2) 1) (.node (.node .leaf 684 (Rt.b4 3 0 3 4 2 (-1)) .leaf)
   685 (Rt.fac 2 1 13 11 1) (.node .leaf 686 (Rt.fac 7 11 14 1 0) (.node .leaf 687 (Rt.b4 3 0 3 4 2 (-1)) .leaf))))
   688 (Rt.fac 6 11 16 1 0) (.node (.node (.node .leaf 689 (Rt.fac 7 11 17 1 0) .leaf) 690 (Rt.at (V.lv 0 2 3 4 5) 1)
   (.node .leaf 691 (Rt.at (V.lv 0 2 3 4 6) 1) (.node .leaf 692 (Rt.at (V.lv 0 2 3 5 6) 1) .leaf))) 706 (Rt.fac 2 1 13
   12 1) (.node (.node .leaf 707 (Rt.b4 4 0 4 6 2 (-1)) (.node .leaf 708 (Rt.b4 3 0 3 4 2 (-1)) .leaf)) 709 (Rt.at
   (V.lv 0 2 4 3 5) 1) (.node .leaf 710 (Rt.at (V.lv 0 2 4 3 6) 1) (.node .leaf 711 (Rt.b4 2 0 2 5 4 1) .leaf)))))))))
   712 (Rt.b4 4 0 4 6 2 (-1)) (.node (.node (.node (.node (.node (.node (.node (.node .leaf 713 (Rt.at (V.lv 0 2 4 5
   6) 1) .leaf) 728 (Rt.fac 2 1 13 14 2) (.node .leaf 729 (Rt.fac 2 1 13 15 2) (.node .leaf 730 (Rt.fac 2 1 13 16 2)
   .leaf))) 731 (Rt.fac 2 1 13 17 2) (.node (.node .leaf 732 (Rt.fac 2 1 13 18 2) .leaf) 733 (Rt.fac 2 1 13 19 2)
   (.node .leaf 734 (Rt.fac 2 1 13 20 2) (.node .leaf 750 (Rt.at (V.lv 0 2 6 3 4) 1) .leaf)))) 751 (Rt.at (V.lv 0 2 6
   3 5) 1) (.node (.node (.node .leaf 752 (Rt.fac 7 14 17 1 0) .leaf) 753 (Rt.at (V.lv 0 2 6 4 5) 1) (.node .leaf 754
   (Rt.b4 4 0 4 6 2 (-1)) (.node .leaf 755 (Rt.b4 2 0 2 5 6 (-1)) .leaf))) 772 (Rt.fac 3 15 16 1 0) (.node (.node
   .leaf 773 (Rt.fac 8 15 17 1 0) .leaf) 774 (Rt.fac 3 15 18 1 0) (.node .leaf 775 (Rt.fac 8 15 19 1 0) (.node .leaf
   776 (Rt.at (V.mv 1 15 20) 1) .leaf))))) 794 (Rt.at (V.lv 3 5 6 0 2) 1) (.node (.node (.node (.node .leaf 795
   (Rt.fac 3 16 18 1 0) .leaf) 796 (Rt.at (V.mv 1 16 19) 1) (.node .leaf 797 (Rt.at (V.lv 3 5 6 0 2) 1) (.node .leaf
   816 (Rt.at (V.mv 1 17 18) 1) .leaf))) 817 (Rt.fac 8 17 19 1 0) (.node (.node .leaf 818 (Rt.at (V.lv 3 5 6 0 2) 1)
   .leaf) 838 (Rt.at (V.lv 4 5 6 0 2) 1) (.node .leaf 839 (Rt.at (V.lv 4 5 6 0 2) 1) (.node .leaf 860 (Rt.at (V.lv 4 5
   6 0 2) 1) .leaf)))) 949 (Rt.zq 3) (.node (.node (.node .leaf 950 (Rt.fac 3 2 3 5 2) .leaf) 951 (Rt.fac 3 2 3 6 2)
   (.node .leaf 952 (Rt.fac 3 2 3 7 2) (.node .leaf 953 (Rt.fac 3 2 3 8 2) .leaf))) 954 (Rt.fac 3 2 3 9 2) (.node
   (.node .leaf 955 (Rt.fac 3 2 3 10 2) (.node .leaf 956 (Rt.fac 3 2 3 11 2) .leaf)) 957 (Rt.fac 3 2 3 12 2) (.node
   .leaf 958 (Rt.fac 3 2 3 13 2) (.node .leaf 959 (Rt.fac 3 2 3 14 2) .leaf)))))) 960 Rt.zc (.node (.node (.node
   (.node (.node .leaf 961 (Rt.zq 3) .leaf) 962 (Rt.fac 3 2 3 17 2) (.node .leaf 963 (Rt.zq 3) (.node .leaf 964
   (Rt.fac 3 2 3 19 2) .leaf))) 965 (Rt.fac 3 2 3 20 2) (.node (.node .leaf 971 (Rt.fac 3 2 4 5 2) .leaf) 972 (Rt.fac
   3 2 4 6 2) (.node .leaf 973 (Rt.fac 3 2 4 7 2) (.node .leaf 974 (Rt.fac 3 2 4 8 2) .leaf)))) 975 (Rt.fac 3 2 4 9 2)
   (.node (.node (.node .leaf 976 (Rt.fac 3 2 4 10 2) .leaf) 977 (Rt.fac 3 2 4 11 2) (.node .leaf 978 (Rt.fac 3 2 4 12
   2) (.node .leaf 979 (Rt.fac 2 4 13 2 0) .leaf))) 980 (Rt.fac 3 2 4 14 2) (.node (.node .leaf 981 (Rt.zq 3) (.node
   .leaf 982 Rt.zc .leaf)) 983 (Rt.fac 3 2 4 17 2) (.node .leaf 984 (Rt.zq 3) (.node .leaf 985 (Rt.fac 3 2 4 19 2)
   .leaf))))) 986 (Rt.fac 3 2 4 20 2) (.node (.node (.node (.node .leaf 993 (Rt.at (V.lv 0 3 6 1 2) 1) .leaf) 994
   (Rt.b4 1 0 1 6 3 (-1)) (.node .leaf 995 (Rt.at (V.lv 0 3 6 1 4) 1) (.node .leaf 996 (Rt.at (V.lv 0 3 6 1 5) 1)
   .leaf))) 997 (Rt.fac 1 5 10 2 0) (.node (.node .leaf 998 (Rt.b4 7 2 3 6 0 (-1)) .leaf) 999 (Rt.at (V.lv 0 3 6 2 4)
   1) (.node .leaf 1000 (Rt.at (V.lv 0 3 6 2 5) 1) (.node .leaf 1001 (Rt.b4 7 2 3 6 0 (-1)) .leaf)))) 1002 (Rt.fac 3 2
   15 5 1) (.node (.node (.node .leaf 1003 (Rt.fac 3 2 16 5 1) .leaf) 1004 Rt.zc (.node .leaf 1005 (Rt.fac 3 2 18 5 1)
   (.node .leaf 1006 (Rt.fac 4 5 19 2 0) .leaf))) 1007 (Rt.b4 3 0 3 5 6 (-1)) (.node (.node .leaf 1015 (Rt.b4 0 0 1 2
   3 (-1)) (.node .leaf 1016 (Rt.at (V.lv 1 2 4 0 3) 1) .leaf)) 1017 (Rt.at (V.lv 1 2 5 0 3) 1) (.node .leaf 1018
   (Rt.fac 5 6 10 2 0) (.node .leaf 1019 (Rt.b4 0 0 1 2 3 (-1)) .leaf))))))) 1020 (Rt.at (V.lv 1 2 4 0 3) 1) (.node
   (.node (.node (.node (.node (.node .leaf 1021 (Rt.at (V.lv 1 2 5 0 3) 1) .leaf) 1022 (Rt.fac 5 6 14 2 0) (.node
   .leaf 1023 (Rt.fac 3 2 15 6 1) (.node .leaf 1024 (Rt.fac 3 2 16 6 1) .leaf))) 1025 (Rt.at (V.lv 0 3 6 1 2) (-1))
   (.node (.node .leaf 1026 (Rt.fac 3 2 18 6 1) .leaf) 1027 (Rt.at (V.mv 2 6 19) 1) (.node .leaf 1028 (Rt.at (V.mv 2 6
   20) 1) (.node .leaf 1037 (Rt.b4 3 0 3 4 1 (-1)) .leaf)))) 1038 (Rt.b4 3 0 3 5 1 (-1)) (.node (.node (.node .leaf
   1039 (Rt.b4 1 0 1 6 3 1) .leaf) 1040 (Rt.b4 0 0 1 2 3 (-1)) (.node .leaf 1041 (Rt.at (V.lv 0 1 3 2 4) 1) (.node
   .leaf 1042 (Rt.at (V.lv 0 1 3 2 5) 1) .leaf))) 1043 (Rt.at (V.lv 0 1 3 2 6) 1) (.node (.node .leaf 1044 (Rt.fac 3 2
   15 7 1) .leaf) 1045 (Rt.fac 3 2 16 7 1) (.node .leaf 1046 (Rt.b4 1 0 1 6 3 1) (.node .leaf 1047 (Rt.fac 3 2 18 7 1)
   .leaf))))) 1048 (Rt.at (V.lv 0 1 3 4 6) 1) (.node (.node (.node (.node .leaf 1049 (Rt.at (V.lv 0 1 3 5 6) 1) .leaf)
   1059 (Rt.at (V.lv 1 4 5 0 3) 1) (.node .leaf 1060 (Rt.at (V.lv 1 4 6 0 3) 1) (.node .leaf 1061 (Rt.at (V.lv 0 2 3 1
   4) (-1)) .leaf))) 1062 (Rt.at (V.lv 1 2 4 0 3) 1) (.node (.node .leaf 1063 (Rt.at (V.mv 2 8 13) 1) .leaf) 1064
   (Rt.at (V.mv 2 8 14) 1) (.node .leaf 1065 (Rt.fac 3 2 15 8 1) (.node .leaf 1066 (Rt.fac 3 2 16 8 1) .leaf)))) 1067
   (Rt.at (V.lv 0 3 6 1 4) (-1)) (.node (.node (.node .leaf 1068 (Rt.fac 3 2 18 8 1) .leaf) 1069 (Rt.at (V.lv 1 4 6 0
   3) 1) (.node .leaf 1070 (Rt.at (V.mv 2 8 20) 1) (.node .leaf 1081 (Rt.at (V.lv 1 5 6 0 3) 1) .leaf))) 1082 (Rt.at
   (V.lv 0 2 3 1 5) (-1)) (.node (.node .leaf 1083 (Rt.at (V.mv 2 9 12) 1) (.node .leaf 1084 (Rt.at (V.lv 1 2 5 0 3)
   1) .leaf)) 1085 (Rt.at (V.mv 2 9 14) 1) (.node .leaf 1086 (Rt.fac 3 2 15 9 1) (.node .leaf 1087 (Rt.fac 3 2 16 9 1)
   .leaf)))))) 1088 (Rt.at (V.lv 0 3 6 1 5) (-1)) (.node (.node (.node (.node (.node .leaf 1089 (Rt.fac 3 2 18 9 1)
   .leaf) 1090 (Rt.at (V.mv 2 9 19) 1) (.node .leaf 1091 (Rt.at (V.lv 1 5 6 0 3) 1) (.node .leaf 1103 (Rt.at (V.lv 0 2
   3 1 6) (-1)) .leaf))) 1104 (Rt.at (V.mv 2 10 12) 1) (.node (.node .leaf 1105 (Rt.at (V.mv 2 10 13) 1) .leaf) 1106
   (Rt.fac 5 10 14 2 0) (.node .leaf 1107 (Rt.fac 3 2 15 10 1) (.node .leaf 1108 (Rt.fac 3 2 16 10 1) .leaf)))) 1109
   (Rt.b4 1 0 1 6 3 1) (.node (.node (.node .leaf 1110 (Rt.fac 3 2 18 10 1) .leaf) 1111 (Rt.at (V.lv 1 4 6 0 3) 1)
   (.node .leaf 1112 (Rt.at (V.lv 1 5 6 0 3) 1) (.node .leaf 1125 (Rt.b4 3 0 3 4 2 (-1)) .leaf))) 1126 (Rt.fac 6 11 13
   2 0) (.node (.node .leaf 1127 (Rt.fac 7 11 14 2 0) (.node .leaf 1128 (Rt.fac 3 2 15 11 1) .leaf)) 1129 (Rt.fac 3 2
   16 11 1) (.node .leaf 1130 (Rt.fac 7 11 17 2 0) (.node .leaf 1131 (Rt.fac 3 2 18 11 1) .leaf))))) 1132 (Rt.at (V.lv
   0 2 3 4 6) 1) (.node (.node (.node (.node .leaf 1133 (Rt.at (V.lv 0 2 3 5 6) 1) .leaf) 1147 (Rt.at (V.lv 2 4 5 0 3)
   1) (.node .leaf 1148 (Rt.at (V.lv 2 4 6 0 3) 1) (.node .leaf 1149 (Rt.fac 3 2 15 12 1) .leaf))) 1150 (Rt.fac 3 2 16
   12 1) (.node (.node .leaf 1151 (Rt.at (V.lv 0 3 6 2 4) (-1)) .leaf) 1152 (Rt.fac 3 2 18 12 1) (.node .leaf 1153
   (Rt.at (V.lv 2 4 6 0 3) 1) (.node .leaf 1154 (Rt.at (V.mv 2 12 20) 1) .leaf)))) 1169 (Rt.at (V.lv 2 5 6 0 3) 1)
   (.node (.node (.node .leaf 1170 (Rt.fac 3 2 15 13 1) .leaf) 1171 (Rt.fac 3 2 16 13 1) (.node .leaf 1172 (Rt.at
   (V.lv 0 3 6 2 5) (-1)) (.node .leaf 1173 (Rt.fac 3 2 18 13 1) .leaf))) 1174 (Rt.at (V.mv 2 13 19) 1) (.node (.node
   .leaf 1175 (Rt.at (V.lv 2 5 6 0 3) 1) (.node .leaf 1191 (Rt.fac 3 2 15 14 1) .leaf)) 1192 (Rt.fac 3 2 16 14 1)
   (.node .leaf 1193 (Rt.fac 7 14 17 2 0) (.node .leaf 1194 (Rt.fac 3 2 18 14 1) .leaf)))))))) 1195 (Rt.at (V.lv 2 4 6
   0 3) 1) (.node (.node (.node (.node (.node (.node (.node .leaf 1196 (Rt.at (V.lv 2 5 6 0 3) 1) .leaf) 1213 (Rt.zq
   3) (.node .leaf 1214 (Rt.fac 3 2 15 17 2) (.node .leaf 1215 (Rt.zq 3) .leaf))) 1216 (Rt.fac 3 2 15 19 2) (.node
   (.node .leaf 1217 (Rt.fac 3 2 15 20 2) .leaf) 1235 (Rt.fac 3 2 16 17 2) (.node .leaf 1236 (Rt.zq 3) (.node .leaf
   1237 (Rt.fac 3 2 16 19 2) .leaf)))) 1238 (Rt.fac 3 2 16 20 2) (.node (.node (.node .leaf 1257 (Rt.fac 3 2 18 17 1)
   .leaf) 1258 (Rt.fac 8 17 19 2 0) (.node .leaf 1259 (Rt.b4 3 0 3 5 6 (-1)) (.node .leaf 1279 (Rt.fac 3 2 18 19 2)
   .leaf))) 1280 (Rt.fac 3 2 18 20 2) (.node (.node .leaf 1301 (Rt.at (V.lv 4 5 6 0 3) 1) .leaf) 1412 (Rt.fac 3 3 4 5
   2) (.node .leaf 1413 (Rt.fac 3 3 4 6 2) (.node .leaf 1414 (Rt.fac 3 3 4 7 2) .leaf))))) 1415 (Rt.fac 3 3 4 8 2)
   (.node (.node (.node (.node .leaf 1416 (Rt.fac 3 3 4 9 2) .leaf) 1417 (Rt.fac 3 3 4 10 2) (.node .leaf 1418 (Rt.fac
   3 3 4 11 2) (.node .leaf 1419 (Rt.fac 3 3 4 12 2) .leaf))) 1420 (Rt.fac 2 4 13 3 0) (.node (.node .leaf 1421
   (Rt.fac 3 3 4 14 2) .leaf) 1422 (Rt.zq 3) (.node .leaf 1423 (Rt.zq 3) (.node .leaf 1424 (Rt.fac 3 3 4 17 2)
   .leaf)))) 1425 Rt.zc (.node (.node (.node .leaf 1426 (Rt.fac 3 3 4 19 2) .leaf) 1427 (Rt.fac 3 3 4 20 2) (.node
   .leaf 1434 (Rt.fac 4 3 5 6 2) (.node .leaf 1435 (Rt.fac 4 3 5 7 2) .leaf))) 1436 (Rt.fac 4 3 5 8 2) (.node (.node
   .leaf 1437 (Rt.fac 4 3 5 9 2) (.node .leaf 1438 (Rt.fac 1 5 10 3 0) .leaf)) 1439 (Rt.fac 4 3 5 11 2) (.node .leaf
   1440 (Rt.fac 4 3 5 12 2) (.node .leaf 1441 (Rt.fac 4 3 5 13 2) .leaf)))))) 1442 (Rt.fac 4 3 5 14 2) (.node (.node
   (.node (.node (.node .leaf 1443 (Rt.fac 3 3 15 5 1) .leaf) 1444 (Rt.fac 3 3 16 5 1) (.node .leaf 1445 (Rt.fac 4 3 5
   17 2) (.node .leaf 1446 (Rt.fac 3 3 18 5 1) .leaf))) 1447 Rt.zc (.node (.node .leaf 1448 (Rt.fac 4 3 5 20 2) .leaf)
   1456 (Rt.at (V.lv 1 2 3 0 4) 1) (.node .leaf 1457 (Rt.b4 0 0 1 2 4 (-1)) (.node .leaf 1458 (Rt.at (V.lv 1 2 5 0 4)
   1) .leaf)))) 1459 (Rt.fac 5 6 10 3 0) (.node (.node (.node .leaf 1460 (Rt.at (V.lv 1 2 3 0 4) 1) .leaf) 1461 (Rt.b4
   0 0 1 2 4 (-1)) (.node .leaf 1462 (Rt.at (V.lv 1 2 5 0 4) 1) (.node .leaf 1463 (Rt.fac 5 6 14 3 0) .leaf))) 1464
   (Rt.fac 3 3 15 6 1) (.node (.node .leaf 1465 (Rt.fac 3 3 16 6 1) (.node .leaf 1466 (Rt.at (V.mv 3 6 17) 1) .leaf))
   1467 (Rt.fac 3 3 18 6 1) (.node .leaf 1468 (Rt.fac 4 3 19 6 1) (.node .leaf 1469 (Rt.at (V.mv 3 6 20) 1) .leaf)))))
   1478 (Rt.b4 3 0 3 4 1 (-1)) (.node (.node (.node (.node .leaf 1479 (Rt.at (V.lv 1 3 5 0 4) 1) .leaf) 1480 (Rt.at
   (V.lv 1 3 6 0 4) 1) (.node .leaf 1481 (Rt.at (V.lv 1 2 3 0 4) 1) (.node .leaf 1482 (Rt.at (V.lv 0 2 4 1 3) (-1))
   .leaf))) 1483 (Rt.at (V.mv 3 7 13) 1) (.node (.node .leaf 1484 (Rt.at (V.mv 3 7 14) 1) .leaf) 1485 (Rt.fac 3 3 15 7
   1) (.node .leaf 1486 (Rt.fac 3 3 16 7 1) (.node .leaf 1487 (Rt.at (V.lv 1 3 6 0 4) 1) .leaf)))) 1488 (Rt.fac 3 3 18
   7 1) (.node (.node (.node .leaf 1489 (Rt.fac 4 3 19 7 1) .leaf) 1490 (Rt.at (V.mv 3 7 20) 1) (.node .leaf 1500
   (Rt.b4 3 0 4 5 1 (-1)) (.node .leaf 1501 (Rt.b4 1 0 1 6 4 1) .leaf))) 1502 (Rt.at (V.lv 0 1 4 2 3) 1) (.node (.node
   .leaf 1503 (Rt.b4 0 0 1 2 4 (-1)) (.node .leaf 1504 (Rt.at (V.lv 0 1 4 2 5) 1) .leaf)) 1505 (Rt.at (V.lv 0 1 4 2 6)
   1) (.node .leaf 1506 (Rt.fac 3 3 15 8 1) (.node .leaf 1507 (Rt.fac 3 3 16 8 1) .leaf))))))) 1508 (Rt.at (V.lv 0 1 4
   3 6) 1) (.node (.node (.node (.node (.node (.node .leaf 1509 (Rt.fac 3 3 18 8 1) .leaf) 1510 (Rt.fac 4 3 19 8 1)
   (.node .leaf 1511 (Rt.at (V.lv 0 1 4 5 6) 1) (.node .leaf 1522 (Rt.at (V.lv 1 5 6 0 4) 1) .leaf))) 1523 (Rt.at
   (V.mv 3 9 11) 1) (.node (.node .leaf 1524 (Rt.at (V.lv 0 2 4 1 5) (-1)) .leaf) 1525 (Rt.at (V.lv 1 2 5 0 4) 1)
   (.node .leaf 1526 (Rt.at (V.mv 3 9 14) 1) (.node .leaf 1527 (Rt.fac 3 3 15 9 1) .leaf)))) 1528 (Rt.fac 3 3 16 9 1)
   (.node (.node (.node .leaf 1529 (Rt.at (V.mv 3 9 17) 1) .leaf) 1530 (Rt.fac 3 3 18 9 1) (.node .leaf 1531 (Rt.fac 4
   3 19 9 1) (.node .leaf 1532 (Rt.at (V.lv 1 5 6 0 4) 1) .leaf))) 1544 (Rt.at (V.mv 3 10 11) 1) (.node (.node .leaf
   1545 (Rt.at (V.lv 0 2 4 1 6) (-1)) (.node .leaf 1546 (Rt.at (V.mv 3 10 13) 1) .leaf)) 1547 (Rt.fac 5 10 14 3 0)
   (.node .leaf 1548 (Rt.fac 3 3 15 10 1) (.node .leaf 1549 (Rt.fac 3 3 16 10 1) .leaf))))) 1550 (Rt.at (V.lv 1 3 6 0
   4) 1) (.node (.node (.node (.node .leaf 1551 (Rt.fac 3 3 18 10 1) .leaf) 1552 (Rt.fac 4 3 19 10 1) (.node .leaf
   1553 (Rt.at (V.lv 1 5 6 0 4) 1) (.node .leaf 1566 (Rt.b4 3 0 3 4 2 (-1)) .leaf))) 1567 (Rt.fac 6 11 13 3 0) (.node
   (.node .leaf 1568 (Rt.fac 7 11 14 3 0) .leaf) 1569 (Rt.fac 3 3 15 11 1) (.node .leaf 1570 (Rt.fac 3 3 16 11 1)
   (.node .leaf 1571 (Rt.fac 7 11 17 3 0) .leaf)))) 1572 (Rt.fac 3 3 18 11 1) (.node (.node (.node .leaf 1573 (Rt.fac
   4 3 19 11 1) .leaf) 1574 (Rt.at (V.mv 3 11 20) 1) (.node .leaf 1588 (Rt.b4 2 0 2 5 4 1) (.node .leaf 1589 (Rt.b4 4
   0 4 6 2 (-1)) .leaf))) 1590 (Rt.fac 3 3 15 12 1) (.node (.node .leaf 1591 (Rt.fac 3 3 16 12 1) (.node .leaf 1592
   (Rt.at (V.lv 0 2 4 3 6) 1) .leaf)) 1593 (Rt.fac 3 3 18 12 1) (.node .leaf 1594 (Rt.fac 4 3 19 12 1) (.node .leaf
   1595 (Rt.at (V.lv 0 2 4 5 6) 1) .leaf)))))) 1610 (Rt.at (V.lv 2 5 6 0 4) 1) (.node (.node (.node (.node (.node
   .leaf 1611 (Rt.fac 3 3 15 13 1) .leaf) 1612 (Rt.fac 3 3 16 13 1) (.node .leaf 1613 (Rt.at (V.mv 3 13 17) 1) (.node
   .leaf 1614 (Rt.fac 3 3 18 13 1) .leaf))) 1615 (Rt.fac 4 3 19 13 1) (.node (.node .leaf 1616 (Rt.at (V.lv 2 5 6 0 4)
   1) .leaf) 1632 (Rt.fac 3 3 15 14 1) (.node .leaf 1633 (Rt.fac 3 3 16 14 1) (.node .leaf 1634 (Rt.fac 7 14 17 3 0)
   .leaf)))) 1635 (Rt.fac 3 3 18 14 1) (.node (.node (.node .leaf 1636 (Rt.fac 4 3 19 14 1) .leaf) 1637 (Rt.at (V.lv 2
   5 6 0 4) 1) (.node .leaf 1654 (Rt.zq 3) (.node .leaf 1655 (Rt.fac 3 3 15 17 2) .leaf))) 1656 (Rt.zq 3) (.node
   (.node .leaf 1657 (Rt.fac 3 3 15 19 2) (.node .leaf 1658 (Rt.fac 3 3 15 20 2) .leaf)) 1676 (Rt.fac 3 3 16 17 2)
   (.node .leaf 1677 (Rt.zq 3) (.node .leaf 1678 (Rt.fac 3 3 16 19 2) .leaf))))) 1679 (Rt.fac 3 3 16 20 2) (.node
   (.node (.node (.node .leaf 1698 (Rt.fac 3 3 18 17 1) .leaf) 1699 (Rt.fac 4 3 19 17 1) (.node .leaf 1700 (Rt.at
   (V.lv 3 5 6 0 4) 1) (.node .leaf 1720 (Rt.fac 3 3 18 19 2) .leaf))) 1721 (Rt.fac 3 3 18 20 2) (.node (.node .leaf
   1742 (Rt.fac 4 3 19 20 2) .leaf) 1875 (Rt.at (V.lv 0 5 6 1 2) 1) (.node .leaf 1876 (Rt.at (V.lv 0 5 6 1 3) 1)
   (.node .leaf 1877 (Rt.at (V.lv 0 5 6 1 4) 1) .leaf)))) 1878 (Rt.b4 1 0 1 6 5 (-1)) (.node (.node (.node .leaf 1879
   (Rt.fac 1 5 10 4 0) .leaf) 1880 (Rt.at (V.lv 0 5 6 2 3) 1) (.node .leaf 1881 (Rt.at (V.lv 0 5 6 2 4) 1) (.node
   .leaf 1882 (Rt.fac 2 4 13 5 1) .leaf))) 1883 (Rt.b4 2 0 2 5 6 1) (.node (.node .leaf 1884 (Rt.fac 3 4 15 5 1)
   (.node .leaf 1885 (Rt.fac 3 4 16 5 1) .leaf)) 1886 (Rt.b4 3 0 3 5 6 1) (.node .leaf 1887 (Rt.fac 3 4 18 5 1) (.node
   .leaf 1888 (Rt.fac 4 5 19 4 0) .leaf)))))))))) 1889 Rt.zc (.node (.node (.node (.node (.node (.node (.node (.node
   (.node .leaf 1897 (Rt.at (V.lv 1 2 3 0 5) 1) .leaf) 1898 (Rt.at (V.lv 1 2 4 0 5) 1) (.node .leaf 1899 (Rt.b4 0 0 1
   2 5 (-1)) (.node .leaf 1900 (Rt.fac 5 6 10 4 0) .leaf))) 1901 (Rt.at (V.lv 1 2 3 0 5) 1) (.node (.node .leaf 1902
   (Rt.at (V.lv 1 2 4 0 5) 1) .leaf) 1903 (Rt.fac 2 4 13 6 1) (.node .leaf 1904 (Rt.fac 5 6 14 4 0) (.node .leaf 1905
   (Rt.fac 3 4 15 6 1) .leaf)))) 1906 (Rt.fac 3 4 16 6 1) (.node (.node (.node .leaf 1907 (Rt.at (V.mv 4 6 17) 1)
   .leaf) 1908 (Rt.fac 3 4 18 6 1) (.node .leaf 1909 (Rt.at (V.mv 4 6 19) 1) (.node .leaf 1910 (Rt.at (V.lv 0 5 6 1 2)
   (-1)) .leaf))) 1919 (Rt.at (V.lv 1 3 4 0 5) 1) (.node (.node .leaf 1920 (Rt.b4 3 0 3 5 1 (-1)) .leaf) 1921 (Rt.at
   (V.lv 1 3 6 0 5) 1) (.node .leaf 1922 (Rt.at (V.lv 1 2 3 0 5) 1) (.node .leaf 1923 (Rt.at (V.mv 4 7 12) 1)
   .leaf))))) 1924 (Rt.fac 2 4 13 7 1) (.node (.node (.node (.node .leaf 1925 (Rt.at (V.mv 4 7 14) 1) .leaf) 1926
   (Rt.fac 3 4 15 7 1) (.node .leaf 1927 (Rt.fac 3 4 16 7 1) (.node .leaf 1928 (Rt.at (V.lv 1 3 6 0 5) 1) .leaf)))
   1929 (Rt.fac 3 4 18 7 1) (.node (.node .leaf 1930 (Rt.at (V.mv 4 7 19) 1) .leaf) 1931 (Rt.at (V.lv 0 5 6 1 3) (-1))
   (.node .leaf 1941 (Rt.b4 3 0 4 5 1 (-1)) (.node .leaf 1942 (Rt.at (V.lv 1 4 6 0 5) 1) .leaf)))) 1943 (Rt.at (V.mv 4
   8 11) 1) (.node (.node (.node .leaf 1944 (Rt.at (V.lv 1 2 4 0 5) 1) .leaf) 1945 (Rt.fac 2 4 13 8 1) (.node .leaf
   1946 (Rt.at (V.mv 4 8 14) 1) (.node .leaf 1947 (Rt.fac 3 4 15 8 1) .leaf))) 1948 (Rt.fac 3 4 16 8 1) (.node (.node
   .leaf 1949 (Rt.at (V.mv 4 8 17) 1) (.node .leaf 1950 (Rt.fac 3 4 18 8 1) .leaf)) 1951 (Rt.at (V.lv 1 4 6 0 5) 1)
   (.node .leaf 1952 (Rt.at (V.lv 0 5 6 1 4) (-1)) (.node .leaf 1963 (Rt.b4 1 0 1 6 5 1) .leaf)))))) 1964 (Rt.at (V.lv
   0 1 5 2 3) 1) (.node (.node (.node (.node (.node .leaf 1965 (Rt.at (V.lv 0 1 5 2 4) 1) .leaf) 1966 (Rt.fac 2 4 13 9
   1) (.node .leaf 1967 (Rt.at (V.lv 0 1 5 2 6) 1) (.node .leaf 1968 (Rt.fac 3 4 15 9 1) .leaf))) 1969 (Rt.fac 3 4 16
   9 1) (.node (.node .leaf 1970 (Rt.at (V.lv 0 1 5 3 6) 1) .leaf) 1971 (Rt.fac 3 4 18 9 1) (.node .leaf 1972 (Rt.at
   (V.lv 0 1 5 4 6) 1) (.node .leaf 1973 (Rt.b4 1 0 1 6 5 1) .leaf)))) 1985 (Rt.at (V.mv 4 10 11) 1) (.node (.node
   (.node .leaf 1986 (Rt.at (V.mv 4 10 12) 1) .leaf) 1987 (Rt.fac 2 4 13 10 1) (.node .leaf 1988 (Rt.fac 5 10 14 4 0)
   (.node .leaf 1989 (Rt.fac 3 4 15 10 1) .leaf))) 1990 (Rt.fac 3 4 16 10 1) (.node (.node .leaf 1991 (Rt.at (V.lv 1 3
   6 0 5) 1) (.node .leaf 1992 (Rt.fac 3 4 18 10 1) .leaf)) 1993 (Rt.at (V.lv 1 4 6 0 5) 1) (.node .leaf 1994 (Rt.b4 1
   0 1 6 5 1) (.node .leaf 2007 (Rt.at (V.lv 2 3 4 0 5) 1) .leaf))))) 2008 (Rt.fac 2 4 13 11 1) (.node (.node (.node
   (.node .leaf 2009 (Rt.fac 7 11 14 4 0) .leaf) 2010 (Rt.fac 3 4 15 11 1) (.node .leaf 2011 (Rt.fac 3 4 16 11 1)
   (.node .leaf 2012 (Rt.fac 7 11 17 4 0) .leaf))) 2013 (Rt.fac 3 4 18 11 1) (.node (.node .leaf 2014 (Rt.at (V.mv 4
   11 19) 1) .leaf) 2015 (Rt.at (V.lv 0 5 6 2 3) (-1)) (.node .leaf 2029 (Rt.fac 2 4 13 12 1) (.node .leaf 2030 (Rt.at
   (V.lv 2 4 6 0 5) 1) .leaf)))) 2031 (Rt.fac 3 4 15 12 1) (.node (.node (.node .leaf 2032 (Rt.fac 3 4 16 12 1) .leaf)
   2033 (Rt.at (V.mv 4 12 17) 1) (.node .leaf 2034 (Rt.fac 3 4 18 12 1) (.node .leaf 2035 (Rt.at (V.lv 2 4 6 0 5) 1)
   .leaf))) 2036 (Rt.at (V.lv 0 5 6 2 4) (-1)) (.node (.node .leaf 2051 (Rt.fac 2 4 13 14 2) (.node .leaf 2052 (Rt.fac
   2 4 13 15 2) .leaf)) 2053 (Rt.fac 2 4 13 16 2) (.node .leaf 2054 (Rt.fac 2 4 13 17 2) (.node .leaf 2055 (Rt.fac 2 4
   13 18 2) .leaf))))))) 2056 (Rt.fac 2 4 13 19 2) (.node (.node (.node (.node (.node (.node .leaf 2057 (Rt.fac 2 4 13
   20 2) .leaf) 2073 (Rt.fac 3 4 15 14 1) (.node .leaf 2074 (Rt.fac 3 4 16 14 1) (.node .leaf 2075 (Rt.fac 7 14 17 4
   0) .leaf))) 2076 (Rt.fac 3 4 18 14 1) (.node (.node .leaf 2077 (Rt.at (V.lv 2 4 6 0 5) 1) .leaf) 2078 (Rt.b4 2 0 2
   5 6 (-1)) (.node .leaf 2095 (Rt.zq 3) (.node .leaf 2096 (Rt.fac 3 4 15 17 2) .leaf)))) 2097 (Rt.zq 3) (.node (.node
   (.node .leaf 2098 (Rt.fac 3 4 15 19 2) .leaf) 2099 (Rt.fac 3 4 15 20 2) (.node .leaf 2117 (Rt.fac 3 4 16 17 2)
   (.node .leaf 2118 (Rt.zq 3) .leaf))) 2119 (Rt.fac 3 4 16 19 2) (.node (.node .leaf 2120 (Rt.fac 3 4 16 20 2) .leaf)
   2139 (Rt.fac 3 4 18 17 1) (.node .leaf 2140 (Rt.fac 8 17 19 4 0) (.node .leaf 2141 (Rt.b4 3 0 3 5 6 (-1))
   .leaf))))) 2161 (Rt.fac 3 4 18 19 2) (.node (.node (.node (.node .leaf 2162 (Rt.fac 3 4 18 20 2) .leaf) 2183 (Rt.b4
   3 0 4 5 6 (-1)) (.node .leaf 2338 (Rt.at (V.lv 1 2 3 0 6) 1) (.node .leaf 2339 (Rt.at (V.lv 1 2 4 0 6) 1) .leaf)))
   2340 (Rt.at (V.lv 1 2 5 0 6) 1) (.node (.node .leaf 2341 (Rt.fac 1 5 10 6 1) .leaf) 2342 (Rt.at (V.lv 1 2 3 0 6) 1)
   (.node .leaf 2343 (Rt.at (V.lv 1 2 4 0 6) 1) (.node .leaf 2344 (Rt.at (V.lv 1 2 5 0 6) 1) .leaf)))) 2345 (Rt.fac 5
   6 14 5 0) (.node (.node (.node .leaf 2346 (Rt.at (V.mv 5 6 15) 1) .leaf) 2347 (Rt.at (V.mv 5 6 16) 1) (.node .leaf
   2348 (Rt.at (V.lv 0 3 6 1 2) (-1)) (.node .leaf 2349 (Rt.at (V.mv 5 6 18) 1) .leaf))) 2350 (Rt.fac 4 5 19 6 1)
   (.node (.node .leaf 2351 (Rt.at (V.lv 0 5 6 1 2) (-1)) (.node .leaf 2360 (Rt.at (V.lv 1 3 4 0 6) 1) .leaf)) 2361
   (Rt.at (V.lv 1 3 5 0 6) 1) (.node .leaf 2362 (Rt.fac 1 5 10 7 1) (.node .leaf 2363 (Rt.at (V.lv 1 2 3 0 6) 1)
   .leaf)))))) 2364 (Rt.at (V.mv 5 7 12) 1) (.node (.node (.node (.node (.node .leaf 2365 (Rt.at (V.mv 5 7 13) 1)
   .leaf) 2366 (Rt.at (V.lv 0 2 6 1 3) (-1)) (.node .leaf 2367 (Rt.at (V.lv 1 3 4 0 6) 1) (.node .leaf 2368 (Rt.at
   (V.lv 1 3 5 0 6) 1) .leaf))) 2369 (Rt.b4 1 0 1 6 3 1) (.node (.node .leaf 2370 (Rt.at (V.mv 5 7 18) 1) .leaf) 2371
   (Rt.fac 4 5 19 7 1) (.node .leaf 2372 (Rt.at (V.lv 0 5 6 1 3) (-1)) (.node .leaf 2382 (Rt.at (V.lv 1 4 5 0 6) 1)
   .leaf)))) 2383 (Rt.fac 1 5 10 8 1) (.node (.node (.node .leaf 2384 (Rt.at (V.mv 5 8 11) 1) .leaf) 2385 (Rt.at (V.lv
   1 2 4 0 6) 1) (.node .leaf 2386 (Rt.at (V.mv 5 8 13) 1) (.node .leaf 2387 (Rt.at (V.lv 0 2 6 1 4) (-1)) .leaf)))
   2388 (Rt.at (V.lv 1 3 4 0 6) 1) (.node (.node .leaf 2389 (Rt.at (V.mv 5 8 16) 1) (.node .leaf 2390 (Rt.at (V.lv 0 3
   6 1 4) (-1)) .leaf)) 2391 (Rt.at (V.lv 1 4 5 0 6) 1) (.node .leaf 2392 (Rt.fac 4 5 19 8 1) (.node .leaf 2393 (Rt.at
   (V.lv 0 5 6 1 4) (-1)) .leaf))))) 2404 (Rt.fac 1 5 10 9 1) (.node (.node (.node (.node .leaf 2405 (Rt.at (V.mv 5 9
   11) 1) .leaf) 2406 (Rt.at (V.mv 5 9 12) 1) (.node .leaf 2407 (Rt.at (V.lv 1 2 5 0 6) 1) (.node .leaf 2408 (Rt.at
   (V.lv 0 2 6 1 5) (-1)) .leaf))) 2409 (Rt.at (V.mv 5 9 15) 1) (.node (.node .leaf 2410 (Rt.at (V.lv 1 3 5 0 6) 1)
   .leaf) 2411 (Rt.at (V.lv 0 3 6 1 5) (-1)) (.node .leaf 2412 (Rt.at (V.lv 1 4 5 0 6) 1) (.node .leaf 2413 (Rt.fac 4
   5 19 9 1) .leaf)))) 2414 (Rt.b4 1 0 1 6 5 1) (.node (.node (.node .leaf 2426 (Rt.fac 1 5 10 11 2) .leaf) 2427
   (Rt.fac 1 5 10 12 2) (.node .leaf 2428 (Rt.fac 1 5 10 13 2) (.node .leaf 2429 (Rt.fac 1 5 10 14 2) .leaf))) 2430
   (Rt.fac 1 5 10 15 2) (.node (.node .leaf 2431 (Rt.fac 1 5 10 16 2) (.node .leaf 2432 (Rt.fac 1 5 10 17 2) .leaf))
   2433 (Rt.fac 1 5 10 18 2) (.node .leaf 2434 (Rt.fac 1 5 10 19 2) (.node .leaf 2435 (Rt.fac 1 5 10 20 2)
   .leaf)))))))) 2448 (Rt.at (V.lv 2 3 4 0 6) 1) (.node (.node (.node (.node (.node (.node (.node .leaf 2449 (Rt.fac 6
   11 13 5 0) .leaf) 2450 (Rt.fac 7 11 14 5 0) (.node .leaf 2451 (Rt.at (V.lv 2 3 4 0 6) 1) (.node .leaf 2452 (Rt.fac
   6 11 16 5 0) .leaf))) 2453 (Rt.fac 7 11 17 5 0) (.node (.node .leaf 2454 (Rt.at (V.mv 5 11 18) 1) .leaf) 2455
   (Rt.fac 4 5 19 11 1) (.node .leaf 2456 (Rt.at (V.lv 0 5 6 2 3) (-1)) (.node .leaf 2470 (Rt.at (V.lv 2 4 5 0 6) 1)
   .leaf)))) 2471 (Rt.b4 4 0 4 6 2 (-1)) (.node (.node (.node .leaf 2472 (Rt.at (V.lv 2 3 4 0 6) 1) .leaf) 2473 (Rt.at
   (V.mv 5 12 16) 1) (.node .leaf 2474 (Rt.at (V.lv 0 3 6 2 4) (-1)) (.node .leaf 2475 (Rt.at (V.lv 2 4 5 0 6) 1)
   .leaf))) 2476 (Rt.fac 4 5 19 12 1) (.node (.node .leaf 2477 (Rt.at (V.lv 0 5 6 2 4) (-1)) .leaf) 2492 (Rt.b4 2 0 2
   5 6 (-1)) (.node .leaf 2493 (Rt.at (V.mv 5 13 15) 1) (.node .leaf 2494 (Rt.fac 6 13 16 5 0) .leaf))))) 2495 (Rt.at
   (V.lv 0 3 6 2 5) (-1)) (.node (.node (.node (.node .leaf 2496 (Rt.at (V.lv 2 4 5 0 6) 1) .leaf) 2497 (Rt.fac 4 5 19
   13 1) (.node .leaf 2498 (Rt.b4 2 0 2 5 6 (-1)) (.node .leaf 2514 (Rt.at (V.lv 0 2 6 3 4) 1) .leaf))) 2515 (Rt.at
   (V.lv 0 2 6 3 5) 1) (.node (.node .leaf 2516 (Rt.fac 7 14 17 5 0) .leaf) 2517 (Rt.at (V.lv 0 2 6 4 5) 1) (.node
   .leaf 2518 (Rt.fac 4 5 19 14 1) (.node .leaf 2519 (Rt.b4 2 0 2 5 6 (-1)) .leaf)))) 2536 (Rt.fac 3 15 16 5 0) (.node
   (.node (.node .leaf 2537 (Rt.fac 8 15 17 5 0) .leaf) 2538 (Rt.fac 3 15 18 5 0) (.node .leaf 2539 (Rt.fac 4 5 19 15
   1) (.node .leaf 2540 (Rt.at (V.lv 0 5 6 3 4) (-1)) .leaf))) 2558 (Rt.b4 3 0 3 5 6 (-1)) (.node (.node .leaf 2559
   (Rt.fac 3 16 18 5 0) (.node .leaf 2560 (Rt.fac 4 5 19 16 1) .leaf)) 2561 (Rt.b4 3 0 3 5 6 (-1)) (.node .leaf 2580
   (Rt.at (V.lv 0 3 6 4 5) 1) (.node .leaf 2581 (Rt.fac 4 5 19 17 1) .leaf)))))) 2582 (Rt.b4 3 0 3 5 6 (-1)) (.node
   (.node (.node (.node (.node .leaf 2602 (Rt.fac 4 5 19 18 1) .leaf) 2603 (Rt.b4 3 0 4 5 6 (-1)) (.node .leaf 2624
   (Rt.fac 4 5 19 20 2) (.node .leaf 2801 (Rt.at (V.br 1 2 3 4) (-1)) .leaf))) 2802 (Rt.b4 6 2 3 5 1 1) (.node (.node
   .leaf 2803 (Rt.fac 5 6 10 7 1) .leaf) 2804 Rt.zc (.node .leaf 2805 (Rt.at (V.br 1 2 3 4) (-1)) (.node .leaf 2806
   (Rt.b4 6 2 3 5 1 1) .leaf)))) 2807 (Rt.fac 5 6 14 7 1) (.node (.node (.node .leaf 2808 (Rt.at (V.br 1 2 3 4) (-1))
   .leaf) 2809 (Rt.b4 6 2 3 5 1 1) (.node .leaf 2810 (Rt.b4 5 1 2 6 3 1) (.node .leaf 2811 (Rt.at (V.lv 1 2 3 4 5) 1)
   .leaf))) 2812 (Rt.at (V.lv 1 2 3 4 6) 1) (.node (.node .leaf 2813 (Rt.at (V.lv 1 2 3 5 6) 1) (.node .leaf 2823
   (Rt.at (V.br 1 2 4 5) (-1)) .leaf)) 2824 (Rt.fac 5 6 10 8 1) (.node .leaf 2825 (Rt.at (V.br 1 2 3 4) 1) (.node
   .leaf 2826 Rt.zc .leaf))))) 2827 (Rt.at (V.br 1 2 4 5) (-1)) (.node (.node (.node (.node .leaf 2828 (Rt.fac 5 6 14
   8 1) .leaf) 2829 (Rt.at (V.br 1 2 3 4) (-1)) (.node .leaf 2830 (Rt.at (V.lv 1 2 4 3 5) 1) (.node .leaf 2831 (Rt.at
   (V.lv 1 2 4 3 6) 1) .leaf))) 2832 (Rt.at (V.br 1 2 4 5) (-1)) (.node (.node .leaf 2833 (Rt.b4 5 1 2 6 4 1) .leaf)
   2834 (Rt.at (V.lv 1 2 4 5 6) 1) (.node .leaf 2845 (Rt.fac 5 6 10 9 1) (.node .leaf 2846 (Rt.b4 6 2 3 5 1 (-1))
   .leaf)))) 2847 (Rt.at (V.br 1 2 4 5) 1) (.node (.node (.node .leaf 2848 Rt.zc .leaf) 2849 (Rt.fac 5 6 14 9 1)
   (.node .leaf 2850 (Rt.at (V.lv 1 2 5 3 4) 1) (.node .leaf 2851 (Rt.b4 6 2 3 5 1 1) .leaf))) 2852 (Rt.at (V.lv 1 2 5
   3 6) 1) (.node (.node .leaf 2853 (Rt.at (V.br 1 2 4 5) (-1)) (.node .leaf 2854 (Rt.at (V.lv 1 2 5 4 6) 1) .leaf))
   2855 (Rt.b4 5 1 2 6 5 1) (.node .leaf 2867 (Rt.fac 5 6 10 11 2) (.node .leaf 2868 (Rt.fac 5 6 10 12 2) .leaf)))))))
   2869 (Rt.fac 5 6 10 13 2) (.node (.node (.node (.node (.node (.node .leaf 2870 Rt.zc .leaf) 2871 (Rt.fac 5 6 10 15
   2) (.node .leaf 2872 (Rt.fac 5 6 10 16 2) (.node .leaf 2873 (Rt.fac 5 6 10 17 2) .leaf))) 2874 (Rt.fac 5 6 10 18 2)
   (.node (.node .leaf 2875 (Rt.fac 5 6 10 19 2) .leaf) 2876 (Rt.fac 5 6 10 20 2) (.node .leaf 2889 (Rt.at (V.br 1 2 3
   4) (-1)) (.node .leaf 2890 (Rt.fac 6 11 13 6 0) .leaf)))) 2891 (Rt.fac 5 6 14 11 1) (.node (.node (.node .leaf 2892
   (Rt.at (V.br 1 2 3 4) (-1)) .leaf) 2893 (Rt.fac 6 11 16 6 0) (.node .leaf 2894 (Rt.fac 7 11 17 6 0) (.node .leaf
   2895 (Rt.at (V.lv 1 2 3 4 5) 1) .leaf))) 2896 (Rt.at (V.lv 1 2 3 4 6) 1) (.node (.node .leaf 2897 (Rt.at (V.lv 1 2
   3 5 6) 1) (.node .leaf 2911 (Rt.at (V.br 1 2 4 5) (-1)) .leaf)) 2912 (Rt.fac 5 6 14 12 1) (.node .leaf 2913 (Rt.at
   (V.br 1 2 3 4) (-1)) (.node .leaf 2914 (Rt.at (V.lv 1 2 4 3 5) 1) .leaf))))) 2915 (Rt.at (V.lv 1 2 4 3 6) 1) (.node
   (.node (.node (.node .leaf 2916 (Rt.at (V.br 1 2 4 5) (-1)) .leaf) 2917 (Rt.b4 5 1 2 6 4 1) (.node .leaf 2918
   (Rt.at (V.lv 1 2 4 5 6) 1) (.node .leaf 2933 (Rt.fac 5 6 14 13 1) .leaf))) 2934 (Rt.at (V.lv 1 2 5 3 4) 1) (.node
   (.node .leaf 2935 (Rt.fac 6 13 16 6 0) .leaf) 2936 (Rt.at (V.lv 1 2 5 3 6) 1) (.node .leaf 2937 (Rt.at (V.br 1 2 4
   5) (-1)) (.node .leaf 2938 (Rt.at (V.lv 1 2 5 4 6) 1) .leaf)))) 2939 (Rt.b4 5 1 2 6 5 1) (.node (.node (.node .leaf
   2955 (Rt.fac 5 6 14 15 2) .leaf) 2956 (Rt.fac 5 6 14 16 2) (.node .leaf 2957 (Rt.fac 5 6 14 17 2) (.node .leaf 2958
   (Rt.fac 5 6 14 18 2) .leaf))) 2959 (Rt.fac 5 6 14 19 2) (.node (.node .leaf 2960 (Rt.fac 5 6 14 20 2) (.node .leaf
   2977 (Rt.fac 3 15 16 6 0) .leaf)) 2978 (Rt.fac 8 15 17 6 0) (.node .leaf 2979 (Rt.fac 3 15 18 6 0) (.node .leaf
   2980 (Rt.fac 8 15 19 6 0) .leaf)))))) 2981 (Rt.at (V.mv 6 15 20) 1) (.node (.node (.node (.node (.node .leaf 2999
   (Rt.at (V.lv 3 5 6 1 2) 1) .leaf) 3000 (Rt.fac 3 16 18 6 0) (.node .leaf 3001 (Rt.at (V.mv 6 16 19) 1) (.node .leaf
   3002 (Rt.at (V.lv 3 5 6 1 2) 1) .leaf))) 3021 (Rt.at (V.mv 6 17 18) 1) (.node (.node .leaf 3022 (Rt.fac 8 17 19 6
   0) .leaf) 3023 (Rt.at (V.lv 3 5 6 1 2) 1) (.node .leaf 3043 (Rt.at (V.lv 4 5 6 1 2) 1) (.node .leaf 3044 (Rt.at
   (V.lv 4 5 6 1 2) 1) .leaf)))) 3065 (Rt.at (V.lv 4 5 6 1 2) 1) (.node (.node (.node .leaf 3264 (Rt.b4 3 3 4 5 1 1)
   .leaf) 3265 (Rt.b4 8 3 4 6 1 1) (.node .leaf 3266 (Rt.at (V.br 1 2 3 4) 1) (.node .leaf 3267 (Rt.at (V.br 1 2 3 4)
   1) .leaf))) 3268 (Rt.at (V.lv 1 3 4 2 5) 1) (.node (.node .leaf 3269 (Rt.at (V.lv 1 3 4 2 6) 1) (.node .leaf 3270
   Rt.zc .leaf)) 3271 (Rt.b4 3 3 4 5 1 1) (.node .leaf 3272 (Rt.b4 8 3 4 6 1 1) (.node .leaf 3273 (Rt.b4 3 3 4 5 1 1)
   .leaf))))) 3274 (Rt.b4 8 3 4 6 1 1) (.node (.node (.node (.node .leaf 3275 (Rt.at (V.lv 1 3 4 5 6) 1) .leaf) 3286
   (Rt.at (V.br 1 3 5 6) (-1)) (.node .leaf 3287 (Rt.b4 6 2 3 5 1 (-1)) (.node .leaf 3288 (Rt.at (V.lv 1 3 5 2 4) 1)
   .leaf))) 3289 (Rt.b4 6 2 3 5 1 (-1)) (.node (.node .leaf 3290 (Rt.at (V.lv 1 3 5 2 6) 1) .leaf) 3291 (Rt.b4 3 3 4 5
   1 (-1)) (.node .leaf 3292 Rt.zc (.node .leaf 3293 (Rt.at (V.br 1 3 5 6) (-1)) .leaf)))) 3294 (Rt.b4 3 3 4 5 1 1)
   (.node (.node (.node .leaf 3295 (Rt.at (V.lv 1 3 5 4 6) 1) .leaf) 3296 (Rt.at (V.br 1 3 5 6) (-1)) (.node .leaf
   3308 (Rt.b4 5 1 2 6 3 (-1)) (.node .leaf 3309 (Rt.at (V.lv 1 3 6 2 4) 1) .leaf))) 3310 (Rt.at (V.lv 1 3 6 2 5) 1)
   (.node (.node .leaf 3311 (Rt.fac 5 10 14 7 0) (.node .leaf 3312 (Rt.b4 8 3 4 6 1 (-1)) .leaf)) 3313 (Rt.at (V.br 1
   3 5 6) 1) (.node .leaf 3314 Rt.zc (.node .leaf 3315 (Rt.at (V.lv 1 3 6 4 5) 1) .leaf))))))))) 3316 (Rt.b4 8 3 4 6 1
   1) (.node (.node (.node (.node (.node (.node (.node (.node .leaf 3317 (Rt.at (V.br 1 3 5 6) (-1)) .leaf) 3330
   (Rt.at (V.br 1 2 3 4) (-1)) (.node .leaf 3331 (Rt.fac 6 11 13 7 0) (.node .leaf 3332 (Rt.fac 7 11 14 7 0) .leaf)))
   3333 (Rt.at (V.br 1 2 3 4) (-1)) (.node (.node .leaf 3334 (Rt.fac 6 11 16 7 0) .leaf) 3335 (Rt.fac 7 11 17 7 0)
   (.node .leaf 3336 (Rt.at (V.lv 1 2 3 4 5) 1) (.node .leaf 3337 (Rt.at (V.lv 1 2 3 4 6) 1) .leaf)))) 3338 (Rt.at
   (V.lv 1 2 3 5 6) 1) (.node (.node (.node .leaf 3352 (Rt.at (V.lv 2 4 5 1 3) 1) .leaf) 3353 (Rt.at (V.lv 2 4 6 1 3)
   1) (.node .leaf 3354 (Rt.at (V.br 1 2 3 4) (-1)) (.node .leaf 3355 (Rt.at (V.lv 1 3 5 2 4) (-1)) .leaf))) 3356
   (Rt.at (V.lv 1 3 6 2 4) (-1)) (.node (.node .leaf 3357 (Rt.at (V.lv 2 4 5 1 3) 1) .leaf) 3358 (Rt.at (V.lv 2 4 6 1
   3) 1) (.node .leaf 3359 (Rt.at (V.mv 7 12 20) 1) (.node .leaf 3374 (Rt.at (V.lv 2 5 6 1 3) 1) .leaf))))) 3375
   (Rt.at (V.lv 1 3 4 2 5) (-1)) (.node (.node (.node (.node .leaf 3376 (Rt.fac 6 13 16 7 0) .leaf) 3377 (Rt.at (V.lv
   1 3 6 2 5) (-1)) (.node .leaf 3378 (Rt.at (V.lv 2 4 5 1 3) 1) (.node .leaf 3379 (Rt.at (V.mv 7 13 19) 1) .leaf)))
   3380 (Rt.at (V.lv 2 5 6 1 3) 1) (.node (.node .leaf 3396 (Rt.at (V.lv 1 3 4 2 6) (-1)) .leaf) 3397 (Rt.at (V.lv 1 3
   5 2 6) (-1)) (.node .leaf 3398 (Rt.fac 7 14 17 7 0) (.node .leaf 3399 (Rt.at (V.mv 7 14 18) 1) .leaf)))) 3400
   (Rt.at (V.lv 2 4 6 1 3) 1) (.node (.node (.node .leaf 3401 (Rt.at (V.lv 2 5 6 1 3) 1) .leaf) 3418 (Rt.fac 3 15 16 7
   0) (.node .leaf 3419 (Rt.fac 8 15 17 7 0) (.node .leaf 3420 (Rt.fac 3 15 18 7 0) .leaf))) 3421 (Rt.fac 8 15 19 7 0)
   (.node (.node .leaf 3422 (Rt.at (V.lv 1 3 4 5 6) 1) (.node .leaf 3440 (Rt.at (V.br 1 3 5 6) (-1)) .leaf)) 3441
   (Rt.fac 3 16 18 7 0) (.node .leaf 3442 (Rt.at (V.lv 1 3 5 4 6) 1) (.node .leaf 3443 (Rt.at (V.br 1 3 5 6) (-1))
   .leaf)))))) 3462 (Rt.at (V.lv 1 3 6 4 5) 1) (.node (.node (.node (.node (.node .leaf 3463 (Rt.fac 8 17 19 7 0)
   .leaf) 3464 (Rt.at (V.br 1 3 5 6) (-1)) (.node .leaf 3484 (Rt.at (V.lv 4 5 6 1 3) 1) (.node .leaf 3485 (Rt.at (V.lv
   4 5 6 1 3) 1) .leaf))) 3506 (Rt.at (V.lv 4 5 6 1 3) 1) (.node (.node .leaf 3727 (Rt.at (V.br 1 4 5 6) (-1)) .leaf)
   3728 (Rt.at (V.lv 1 4 5 2 3) 1) (.node .leaf 3729 (Rt.at (V.br 1 2 4 5) 1) (.node .leaf 3730 (Rt.at (V.br 1 2 4 5)
   1) .leaf)))) 3731 (Rt.at (V.lv 1 4 5 2 6) 1) (.node (.node (.node .leaf 3732 (Rt.b4 3 3 4 5 1 (-1)) .leaf) 3733
   (Rt.b4 3 3 4 5 1 (-1)) (.node .leaf 3734 (Rt.at (V.lv 1 4 5 3 6) 1) (.node .leaf 3735 Rt.zc .leaf))) 3736 (Rt.at
   (V.br 1 4 5 6) (-1)) (.node (.node .leaf 3737 (Rt.at (V.br 1 4 5 6) (-1)) (.node .leaf 3749 (Rt.at (V.lv 1 4 6 2 3)
   1) .leaf)) 3750 (Rt.b4 5 1 2 6 4 (-1)) (.node .leaf 3751 (Rt.at (V.lv 1 4 6 2 5) 1) (.node .leaf 3752 (Rt.fac 5 10
   14 8 0) .leaf))))) 3753 (Rt.b4 8 3 4 6 1 (-1)) (.node (.node (.node (.node .leaf 3754 (Rt.at (V.lv 1 4 6 3 5) 1)
   .leaf) 3755 (Rt.b4 8 3 4 6 1 (-1)) (.node .leaf 3756 (Rt.at (V.br 1 4 5 6) 1) (.node .leaf 3757 Rt.zc .leaf))) 3758
   (Rt.at (V.br 1 4 5 6) (-1)) (.node (.node .leaf 3771 (Rt.at (V.br 1 2 3 4) (-1)) .leaf) 3772 (Rt.fac 6 11 13 8 0)
   (.node .leaf 3773 (Rt.fac 7 11 14 8 0) (.node .leaf 3774 (Rt.at (V.br 1 2 3 4) (-1)) .leaf)))) 3775 (Rt.fac 6 11 16
   8 0) (.node (.node (.node .leaf 3776 (Rt.fac 7 11 17 8 0) .leaf) 3777 (Rt.at (V.lv 1 4 5 2 3) (-1)) (.node .leaf
   3778 (Rt.at (V.lv 1 4 6 2 3) (-1)) (.node .leaf 3779 (Rt.at (V.mv 8 11 20) 1) .leaf))) 3793 (Rt.at (V.br 1 2 4 5)
   (-1)) (.node (.node .leaf 3794 (Rt.b4 5 1 2 6 4 1) (.node .leaf 3795 (Rt.at (V.br 1 2 3 4) (-1)) .leaf)) 3796
   (Rt.at (V.lv 1 2 4 3 5) 1) (.node .leaf 3797 (Rt.at (V.lv 1 2 4 3 6) 1) (.node .leaf 3798 (Rt.at (V.br 1 2 4 5)
   (-1)) .leaf))))))) 3799 (Rt.b4 5 1 2 6 4 1) (.node (.node (.node (.node (.node (.node .leaf 3800 (Rt.at (V.lv 1 2 4
   5 6) 1) .leaf) 3815 (Rt.at (V.lv 2 5 6 1 4) 1) (.node .leaf 3816 (Rt.at (V.lv 1 3 4 2 5) (-1)) (.node .leaf 3817
   (Rt.fac 6 13 16 8 0) .leaf))) 3818 (Rt.at (V.mv 8 13 17) 1) (.node (.node .leaf 3819 (Rt.at (V.br 1 2 4 5) (-1))
   .leaf) 3820 (Rt.at (V.lv 1 4 6 2 5) (-1)) (.node .leaf 3821 (Rt.at (V.lv 2 5 6 1 4) 1) (.node .leaf 3837 (Rt.at
   (V.lv 1 3 4 2 6) (-1)) .leaf)))) 3838 (Rt.at (V.mv 8 14 16) 1) (.node (.node (.node .leaf 3839 (Rt.fac 7 14 17 8 0)
   .leaf) 3840 (Rt.at (V.lv 1 4 5 2 6) (-1)) (.node .leaf 3841 (Rt.b4 5 1 2 6 4 1) (.node .leaf 3842 (Rt.at (V.lv 2 5
   6 1 4) 1) .leaf))) 3859 (Rt.fac 3 15 16 8 0) (.node (.node .leaf 3860 (Rt.fac 8 15 17 8 0) .leaf) 3861 (Rt.fac 3 15
   18 8 0) (.node .leaf 3862 (Rt.fac 8 15 19 8 0) (.node .leaf 3863 (Rt.at (V.lv 1 3 4 5 6) 1) .leaf))))) 3881 (Rt.at
   (V.lv 3 5 6 1 4) 1) (.node (.node (.node (.node .leaf 3882 (Rt.fac 3 16 18 8 0) .leaf) 3883 (Rt.at (V.lv 1 4 6 3 5)
   (-1)) (.node .leaf 3884 (Rt.at (V.lv 3 5 6 1 4) 1) (.node .leaf 3903 (Rt.at (V.lv 1 4 5 3 6) (-1)) .leaf))) 3904
   (Rt.fac 8 17 19 8 0) (.node (.node .leaf 3905 (Rt.at (V.lv 3 5 6 1 4) 1) .leaf) 3925 (Rt.at (V.br 1 4 5 6) (-1))
   (.node .leaf 3926 (Rt.at (V.br 1 4 5 6) (-1)) (.node .leaf 3947 (Rt.at (V.br 1 4 5 6) (-1)) .leaf)))) 4190 (Rt.at
   (V.lv 1 5 6 2 3) 1) (.node (.node (.node .leaf 4191 (Rt.at (V.lv 1 5 6 2 4) 1) .leaf) 4192 (Rt.b4 5 1 2 6 5 (-1))
   (.node .leaf 4193 (Rt.fac 5 10 14 9 0) (.node .leaf 4194 (Rt.at (V.lv 1 5 6 3 4) 1) .leaf))) 4195 (Rt.at (V.br 1 3
   5 6) 1) (.node (.node .leaf 4196 (Rt.at (V.br 1 3 5 6) 1) (.node .leaf 4197 (Rt.at (V.br 1 4 5 6) 1) .leaf)) 4198
   (Rt.at (V.br 1 4 5 6) 1) (.node .leaf 4199 Rt.zc (.node .leaf 4212 (Rt.at (V.lv 2 3 4 1 5) 1) .leaf)))))) 4213
   (Rt.fac 6 11 13 9 0) (.node (.node (.node (.node (.node .leaf 4214 (Rt.fac 7 11 14 9 0) .leaf) 4215 (Rt.at (V.lv 2
   3 4 1 5) 1) (.node .leaf 4216 (Rt.fac 6 11 16 9 0) (.node .leaf 4217 (Rt.fac 7 11 17 9 0) .leaf))) 4218 (Rt.at
   (V.lv 1 4 5 2 3) (-1)) (.node (.node .leaf 4219 (Rt.at (V.mv 9 11 19) 1) .leaf) 4220 (Rt.at (V.lv 1 5 6 2 3) (-1))
   (.node .leaf 4234 (Rt.at (V.br 1 2 4 5) (-1)) (.node .leaf 4235 (Rt.at (V.lv 2 4 6 1 5) 1) .leaf)))) 4236 (Rt.at
   (V.lv 2 3 4 1 5) 1) (.node (.node (.node .leaf 4237 (Rt.at (V.lv 1 3 5 2 4) (-1)) .leaf) 4238 (Rt.at (V.mv 9 12 17)
   1) (.node .leaf 4239 (Rt.at (V.br 1 2 4 5) (-1)) (.node .leaf 4240 (Rt.at (V.lv 2 4 6 1 5) 1) .leaf))) 4241 (Rt.at
   (V.lv 1 5 6 2 4) (-1)) (.node (.node .leaf 4256 (Rt.b4 5 1 2 6 5 1) (.node .leaf 4257 (Rt.at (V.lv 1 2 5 3 4) 1)
   .leaf)) 4258 (Rt.fac 6 13 16 9 0) (.node .leaf 4259 (Rt.at (V.lv 1 2 5 3 6) 1) (.node .leaf 4260 (Rt.at (V.br 1 2 4
   5) (-1)) .leaf))))) 4261 (Rt.at (V.lv 1 2 5 4 6) 1) (.node (.node (.node (.node .leaf 4262 (Rt.b4 5 1 2 6 5 1)
   .leaf) 4278 (Rt.at (V.mv 9 14 15) 1) (.node .leaf 4279 (Rt.at (V.lv 1 3 5 2 6) (-1)) (.node .leaf 4280 (Rt.fac 7 14
   17 9 0) .leaf))) 4281 (Rt.at (V.lv 1 4 5 2 6) (-1)) (.node (.node .leaf 4282 (Rt.at (V.lv 2 4 6 1 5) 1) .leaf) 4283
   (Rt.b4 5 1 2 6 5 1) (.node .leaf 4300 (Rt.fac 3 15 16 9 0) (.node .leaf 4301 (Rt.fac 8 15 17 9 0) .leaf)))) 4302
   (Rt.fac 3 15 18 9 0) (.node (.node (.node .leaf 4303 (Rt.fac 8 15 19 9 0) .leaf) 4304 (Rt.at (V.lv 1 5 6 3 4) (-1))
   (.node .leaf 4322 (Rt.at (V.br 1 3 5 6) (-1)) (.node .leaf 4323 (Rt.fac 3 16 18 9 0) .leaf))) 4324 (Rt.at (V.lv 1 3
   5 4 6) 1) (.node (.node .leaf 4325 (Rt.at (V.br 1 3 5 6) (-1)) (.node .leaf 4344 (Rt.at (V.lv 1 4 5 3 6) (-1))
   .leaf)) 4345 (Rt.fac 8 17 19 9 0) (.node .leaf 4346 (Rt.at (V.br 1 3 5 6) (-1)) (.node .leaf 4366 (Rt.at (V.br 1 4
   5 6) (-1)) .leaf)))))))) 4367 (Rt.at (V.br 1 4 5 6) (-1)) (.node (.node (.node (.node (.node (.node (.node .leaf
   4388 (Rt.at (V.br 1 4 5 6) (-1)) .leaf) 4653 (Rt.at (V.lv 2 3 4 1 6) 1) (.node .leaf 4654 (Rt.fac 6 11 13 10 0)
   (.node .leaf 4655 (Rt.fac 5 10 14 11 1) .leaf))) 4656 (Rt.at (V.lv 2 3 4 1 6) 1) (.node (.node .leaf 4657 (Rt.fac 6
   11 16 10 0) .leaf) 4658 (Rt.fac 7 11 17 10 0) (.node .leaf 4659 (Rt.at (V.mv 10 11 18) 1) (.node .leaf 4660 (Rt.at
   (V.lv 1 4 6 2 3) (-1)) .leaf)))) 4661 (Rt.at (V.lv 1 5 6 2 3) (-1)) (.node (.node (.node .leaf 4675 (Rt.at (V.lv 2
   4 5 1 6) 1) .leaf) 4676 (Rt.fac 5 10 14 12 1) (.node .leaf 4677 (Rt.at (V.lv 2 3 4 1 6) 1) (.node .leaf 4678 (Rt.at
   (V.mv 10 12 16) 1) .leaf))) 4679 (Rt.at (V.lv 1 3 6 2 4) (-1)) (.node (.node .leaf 4680 (Rt.at (V.lv 2 4 5 1 6) 1)
   .leaf) 4681 (Rt.b4 5 1 2 6 4 1) (.node .leaf 4682 (Rt.at (V.lv 1 5 6 2 4) (-1)) (.node .leaf 4697 (Rt.fac 5 10 14
   13 1) .leaf))))) 4698 (Rt.at (V.mv 10 13 15) 1) (.node (.node (.node (.node .leaf 4699 (Rt.fac 6 13 16 10 0) .leaf)
   4700 (Rt.at (V.lv 1 3 6 2 5) (-1)) (.node .leaf 4701 (Rt.at (V.lv 2 4 5 1 6) 1) (.node .leaf 4702 (Rt.at (V.lv 1 4
   6 2 5) (-1)) .leaf))) 4703 (Rt.b4 5 1 2 6 5 1) (.node (.node .leaf 4719 (Rt.fac 5 10 14 15 2) .leaf) 4720 (Rt.fac 5
   10 14 16 2) (.node .leaf 4721 (Rt.fac 5 10 14 17 2) (.node .leaf 4722 (Rt.fac 5 10 14 18 2) .leaf)))) 4723 (Rt.fac
   5 10 14 19 2) (.node (.node (.node .leaf 4724 (Rt.fac 5 10 14 20 2) .leaf) 4741 (Rt.fac 3 15 16 10 0) (.node .leaf
   4742 (Rt.fac 8 15 17 10 0) (.node .leaf 4743 (Rt.fac 3 15 18 10 0) .leaf))) 4744 (Rt.fac 8 15 19 10 0) (.node
   (.node .leaf 4745 (Rt.at (V.lv 1 5 6 3 4) (-1)) (.node .leaf 4763 (Rt.at (V.br 1 3 5 6) (-1)) .leaf)) 4764 (Rt.fac
   3 16 18 10 0) (.node .leaf 4765 (Rt.at (V.lv 1 4 6 3 5) (-1)) (.node .leaf 4766 (Rt.at (V.br 1 3 5 6) (-1))
   .leaf)))))) 4785 (Rt.at (V.lv 1 3 6 4 5) 1) (.node (.node (.node (.node (.node .leaf 4786 (Rt.fac 8 17 19 10 0)
   .leaf) 4787 (Rt.at (V.br 1 3 5 6) (-1)) (.node .leaf 4807 (Rt.at (V.br 1 4 5 6) (-1)) (.node .leaf 4808 (Rt.at
   (V.br 1 4 5 6) (-1)) .leaf))) 4829 (Rt.at (V.br 1 4 5 6) (-1)) (.node (.node .leaf 5116 (Rt.fac 6 11 13 12 1)
   .leaf) 5117 (Rt.fac 7 11 14 12 1) (.node .leaf 5118 Rt.zc (.node .leaf 5119 (Rt.fac 6 11 16 12 1) .leaf)))) 5120
   (Rt.fac 7 11 17 12 1) (.node (.node (.node .leaf 5121 (Rt.b4 3 3 4 5 2 1) .leaf) 5122 (Rt.b4 7 2 3 6 4 1) (.node
   .leaf 5123 (Rt.at (V.lv 2 3 4 5 6) 1) (.node .leaf 5138 (Rt.fac 6 11 13 14 2) .leaf))) 5139 (Rt.fac 6 11 13 15 2)
   (.node (.node .leaf 5140 Rt.zc (.node .leaf 5141 (Rt.fac 6 11 13 17 2) .leaf)) 5142 (Rt.fac 6 11 13 18 2) (.node
   .leaf 5143 (Rt.fac 6 11 13 19 2) (.node .leaf 5144 (Rt.fac 6 11 13 20 2) .leaf))))) 5160 (Rt.fac 7 11 14 15 2)
   (.node (.node (.node (.node .leaf 5161 (Rt.fac 6 11 16 14 1) .leaf) 5162 Rt.zc (.node .leaf 5163 (Rt.fac 7 11 14 18
   2) (.node .leaf 5164 (Rt.fac 7 11 14 19 2) .leaf))) 5165 (Rt.fac 7 11 14 20 2) (.node (.node .leaf 5182 (Rt.fac 3
   15 16 11 0) .leaf) 5183 (Rt.fac 7 11 17 15 1) (.node .leaf 5184 (Rt.fac 3 15 18 11 0) (.node .leaf 5185 (Rt.fac 8
   15 19 11 0) .leaf)))) 5186 (Rt.at (V.lv 2 3 4 5 6) 1) (.node (.node (.node .leaf 5204 (Rt.fac 6 11 16 17 2) .leaf)
   5205 (Rt.fac 3 16 18 11 0) (.node .leaf 5206 (Rt.fac 6 11 16 19 2) (.node .leaf 5207 (Rt.fac 6 11 16 20 2) .leaf)))
   5226 (Rt.fac 7 11 17 18 2) (.node (.node .leaf 5227 (Rt.fac 7 11 17 19 2) (.node .leaf 5228 (Rt.fac 7 11 17 20 2)
   .leaf)) 5248 (Rt.at (V.lv 4 5 6 2 3) 1) (.node .leaf 5249 (Rt.at (V.lv 4 5 6 2 3) 1) (.node .leaf 5270 (Rt.at (V.lv
   4 5 6 2 3) 1) .leaf))))))) 5579 (Rt.at (V.br 2 4 5 6) (-1)) (.node (.node (.node (.node (.node (.node .leaf 5580
   (Rt.b4 3 3 4 5 2 (-1)) .leaf) 5581 (Rt.fac 6 13 16 12 0) (.node .leaf 5582 (Rt.at (V.lv 2 4 5 3 6) 1) (.node .leaf
   5583 Rt.zc .leaf))) 5584 (Rt.at (V.br 2 4 5 6) (-1)) (.node (.node .leaf 5585 (Rt.at (V.br 2 4 5 6) (-1)) .leaf)
   5601 (Rt.b4 7 2 3 6 4 (-1)) (.node .leaf 5602 (Rt.at (V.lv 2 4 6 3 5) 1) (.node .leaf 5603 (Rt.fac 7 14 17 12 0)
   .leaf)))) 5604 (Rt.at (V.br 2 4 5 6) 1) (.node (.node (.node .leaf 5605 Rt.zc .leaf) 5606 (Rt.at (V.br 2 4 5 6)
   (-1)) (.node .leaf 5623 (Rt.fac 3 15 16 12 0) (.node .leaf 5624 (Rt.fac 8 15 17 12 0) .leaf))) 5625 (Rt.fac 3 15 18
   12 0) (.node (.node .leaf 5626 (Rt.fac 8 15 19 12 0) (.node .leaf 5627 (Rt.at (V.lv 2 3 4 5 6) 1) .leaf)) 5645
   (Rt.at (V.lv 3 5 6 2 4) 1) (.node .leaf 5646 (Rt.fac 3 16 18 12 0) (.node .leaf 5647 (Rt.at (V.lv 2 4 6 3 5) (-1))
   .leaf))))) 5648 (Rt.at (V.lv 3 5 6 2 4) 1) (.node (.node (.node (.node .leaf 5667 (Rt.at (V.lv 2 4 5 3 6) (-1))
   .leaf) 5668 (Rt.fac 8 17 19 12 0) (.node .leaf 5669 (Rt.at (V.lv 3 5 6 2 4) 1) (.node .leaf 5689 (Rt.at (V.br 2 4 5
   6) (-1)) .leaf))) 5690 (Rt.at (V.br 2 4 5 6) (-1)) (.node (.node .leaf 5711 (Rt.at (V.br 2 4 5 6) (-1)) .leaf) 6042
   (Rt.at (V.lv 2 5 6 3 4) 1) (.node .leaf 6043 (Rt.fac 6 13 16 14 1) (.node .leaf 6044 (Rt.fac 7 14 17 13 0)
   .leaf)))) 6045 (Rt.at (V.br 2 4 5 6) 1) (.node (.node (.node .leaf 6046 (Rt.at (V.br 2 4 5 6) 1) .leaf) 6047 Rt.zc
   (.node .leaf 6064 (Rt.fac 3 15 16 13 0) (.node .leaf 6065 (Rt.fac 8 15 17 13 0) .leaf))) 6066 (Rt.fac 3 15 18 13 0)
   (.node (.node .leaf 6067 (Rt.fac 8 15 19 13 0) (.node .leaf 6068 (Rt.at (V.lv 2 5 6 3 4) (-1)) .leaf)) 6086 (Rt.fac
   6 13 16 17 2) (.node .leaf 6087 (Rt.fac 3 16 18 13 0) (.node .leaf 6088 (Rt.fac 6 13 16 19 2) .leaf)))))) 6089
   (Rt.fac 6 13 16 20 2) (.node (.node (.node (.node (.node .leaf 6108 (Rt.at (V.lv 2 4 5 3 6) (-1)) .leaf) 6109
   (Rt.fac 8 17 19 13 0) (.node .leaf 6110 (Rt.b4 6 2 3 5 6 (-1)) (.node .leaf 6130 (Rt.at (V.br 2 4 5 6) (-1))
   .leaf))) 6131 (Rt.at (V.br 2 4 5 6) (-1)) (.node (.node .leaf 6152 (Rt.at (V.br 2 4 5 6) (-1)) .leaf) 6505 (Rt.fac
   3 15 16 14 0) (.node .leaf 6506 (Rt.fac 7 14 17 15 1) (.node .leaf 6507 (Rt.fac 3 15 18 14 0) .leaf)))) 6508
   (Rt.fac 8 15 19 14 0) (.node (.node (.node .leaf 6509 (Rt.at (V.lv 2 5 6 3 4) (-1)) .leaf) 6527 (Rt.fac 7 14 17 16
   1) (.node .leaf 6528 (Rt.fac 3 16 18 14 0) (.node .leaf 6529 (Rt.at (V.lv 2 4 6 3 5) (-1)) .leaf))) 6530 (Rt.b4 6 2
   3 5 6 (-1)) (.node (.node .leaf 6549 (Rt.fac 7 14 17 18 2) (.node .leaf 6550 (Rt.fac 7 14 17 19 2) .leaf)) 6551
   (Rt.fac 7 14 17 20 2) (.node .leaf 6571 (Rt.at (V.br 2 4 5 6) (-1)) (.node .leaf 6572 (Rt.at (V.br 2 4 5 6) (-1))
   .leaf))))) 6593 (Rt.at (V.br 2 4 5 6) (-1)) (.node (.node (.node (.node .leaf 6968 (Rt.fac 3 15 16 17 2) .leaf)
   6969 Rt.zc (.node .leaf 6970 (Rt.fac 3 15 16 19 2) (.node .leaf 6971 (Rt.fac 3 15 16 20 2) .leaf))) 6990 (Rt.fac 3
   15 18 17 1) (.node (.node .leaf 6991 Rt.zc .leaf) 6992 (Rt.fac 8 15 17 20 2) (.node .leaf 7012 (Rt.fac 3 15 18 19
   2) (.node .leaf 7013 (Rt.fac 3 15 18 20 2) .leaf)))) 7034 (Rt.fac 8 15 19 20 2) (.node (.node (.node .leaf 7431
   (Rt.fac 3 16 18 17 1) .leaf) 7432 (Rt.fac 8 17 19 16 0) (.node .leaf 7433 Rt.zc (.node .leaf 7453 (Rt.fac 3 16 18
   19 2) .leaf))) 7454 (Rt.fac 3 16 18 20 2) (.node (.node .leaf 7475 (Rt.b4 3 3 4 5 6 (-1)) (.node .leaf 7894 (Rt.fac
   8 17 19 18 1) .leaf)) 7895 (Rt.b4 3 3 4 5 6 (-1)) (.node .leaf 7916 (Rt.fac 8 17 19 20 2) (.node .leaf 8357 Rt.zc
   .leaf)))))))))))
/-- Routes for the determinants of three facet normals. -/
def nl : KT Nr :=
  (.node (.node (.node (.node (.node (.node .leaf 23 (Nr.rot 1 0 2 1 5) .leaf) 24 (Nr.rot 2 0 1 6 2) (.node .leaf 25
   (Nr.rot 0 0 6 4 1) (.node .leaf 26 (Nr.rot 0 1 6 2 0) .leaf))) 27 (Nr.rot 2 0 1 6 2) (.node (.node .leaf 28 (Nr.rot
   2 0 1 6 2) .leaf) 29 (Nr.rot 2 0 1 6 2) (.node .leaf 45 (Nr.rot 0 0 5 3 2) (.node .leaf 46 (Nr.rot 2 0 2 5 1)
   .leaf)))) 47 (Nr.rot 1 1 2 0 6) (.node (.node (.node .leaf 48 (Nr.rot 0 2 5 3 0) .leaf) 49 (Nr.rot 2 0 2 5 1)
   (.node .leaf 50 (Nr.rot 2 0 2 5 1) (.node .leaf 67 (Nr.rot 0 0 4 6 3) .leaf))) 68 (Nr.rot 1 1 2 0 6) (.node (.node
   .leaf 69 (Nr.rot 0 3 5 2 0) (.node .leaf 70 Nr.atom .leaf)) 71 (Nr.rot 0 3 4 6 0) (.node .leaf 89 (Nr.rot 1 1 2 0
   6) (.node .leaf 90 Nr.atom .leaf))))) 91 Nr.atom (.node (.node (.node (.node .leaf 92 (Nr.rot 0 4 6 3 0) .leaf) 111
   (Nr.rot 2 1 2 6 0) (.node .leaf 112 (Nr.rot 0 2 6 3 1) (.node .leaf 113 (Nr.rot 2 1 2 6 0) .leaf))) 133 (Nr.rot 0 2
   3 6 5) (.node (.node .leaf 134 Nr.atom .leaf) 155 (Nr.rot 0 3 6 4 2) (.node .leaf 486 (Nr.rot 0 0 5 3 2) (.node
   .leaf 487 (Nr.rot 1 0 6 1 4) .leaf)))) 488 (Nr.rot 1 1 6 0 2) (.node (.node (.node .leaf 489 (Nr.rot 0 2 5 3 0)
   .leaf) 490 Nr.atom (.node .leaf 491 Nr.atom (.node .leaf 508 (Nr.rot 0 0 4 6 3) .leaf))) 509 (Nr.rot 1 1 6 0 2)
   (.node (.node .leaf 510 (Nr.rot 0 3 5 2 0) (.node .leaf 511 Nr.atom .leaf)) 512 (Nr.rot 0 3 4 6 0) (.node .leaf 530
   (Nr.rot 1 1 6 0 2) (.node .leaf 531 (Nr.rot 2 0 6 4 1) .leaf)))))) 532 (Nr.rot 2 0 6 4 1) (.node (.node (.node
   (.node (.node .leaf 533 (Nr.rot 0 4 6 3 0) .leaf) 552 (Nr.rot 2 1 6 2 0) (.node .leaf 553 (Nr.rot 0 2 6 3 1) (.node
   .leaf 554 (Nr.rot 2 1 6 2 0) .leaf))) 574 (Nr.rot 0 2 3 6 5) (.node (.node .leaf 575 Nr.atom .leaf) 596 (Nr.rot 0 3
   6 4 2) (.node .leaf 949 (Nr.rot 0 0 4 6 3) (.node .leaf 950 (Nr.rot 2 0 5 3 2) .leaf)))) 951 (Nr.rot 0 3 5 2 0)
   (.node (.node (.node .leaf 952 (Nr.rot 2 0 5 3 2) .leaf) 953 (Nr.rot 0 3 4 6 0) (.node .leaf 971 Nr.atom (.node
   .leaf 972 (Nr.rot 1 2 5 0 3) .leaf))) 973 Nr.atom (.node (.node .leaf 974 (Nr.rot 0 4 6 3 0) (.node .leaf 993
   (Nr.rot 1 2 5 0 3) .leaf)) 994 (Nr.rot 0 2 6 3 1) (.node .leaf 995 Nr.atom (.node .leaf 1015 (Nr.rot 0 2 3 6 5)
   .leaf))))) 1016 (Nr.rot 2 2 5 3 0) (.node (.node (.node (.node .leaf 1037 (Nr.rot 0 3 6 4 2) .leaf) 1412 (Nr.rot 2
   0 4 6 3) (.node .leaf 1413 (Nr.rot 1 3 5 0 2) (.node .leaf 1414 (Nr.rot 2 0 4 6 3) .leaf))) 1415 (Nr.rot 0 4 6 3 0)
   (.node (.node .leaf 1434 (Nr.rot 1 3 5 0 2) (.node .leaf 1435 (Nr.rot 0 2 6 3 1) .leaf)) 1436 (Nr.rot 1 3 4 0 6)
   (.node .leaf 1456 (Nr.rot 0 2 3 6 5) (.node .leaf 1457 (Nr.rot 1 3 4 0 6) .leaf)))) 1478 (Nr.rot 0 3 6 4 2) (.node
   (.node (.node .leaf 1875 Nr.atom .leaf) 1876 (Nr.rot 0 2 6 3 1) (.node .leaf 1877 (Nr.rot 1 4 6 0 3) (.node .leaf
   1897 (Nr.rot 0 2 3 6 5) .leaf))) 1898 (Nr.rot 1 4 6 0 3) (.node (.node .leaf 1919 (Nr.rot 0 3 6 4 2) (.node .leaf
   2338 (Nr.rot 0 2 3 6 5) .leaf)) 2339 Nr.atom (.node .leaf 2360 (Nr.rot 0 3 6 4 2) (.node .leaf 2801 (Nr.rot 0 3 6 4
   2) .leaf)))))))
/-- The data of the type. -/
local instance shape : Shape where
  nF := 9
  faces := [[0,1,2],[0,1,6],[0,2,5],[0,3,4,5],[0,4,6],[1,2,6],[2,3,5],[2,3,6],[3,4,6]]
  lines := [(0,3),(0,4),(0,6),(0,7),(0,8),(1,2),(1,3),(1,6),(1,7),(1,8),(2,4),(2,5),(2,7),(2,8),(3,5),(3,7),(4,5),(4,6),(4,7),(5,6),(5,8),(6,8)]
  oriTab := [((0,0,1,2),1), ((1,0,1,6),-1), ((2,0,2,5),1), ((3,0,3,4),1), ((3,0,3,5),-1), ((3,0,4,5),-1), ((3,3,4,5),1), ((4,0,4,6),1), ((5,1,2,6),-1), ((6,2,3,5),1), ((7,2,3,6),-1), ((8,3,4,6),-1)]
  oriPos := 726200749421244757857437816663215014181145434133786430670455364969117501367941548903313443956269364415965059822740337052366148250674040497375181021862770532605594454030729484261497600754125682442111651430964380469311490126516835591469248510333724318465311253733145015565584417412403637194780967772485444613792085765971685514357853088753653281232463094444035139422592771122192531899776772469663926278341899511632399673251501819775179690528347612928684334461909077510170395718897715110614876508678684358082780516722835500330347702977719803531982751996133010054549561273199469743596657823683145206330712266637340447686969796426786313564453222967937986905749577955641423797178136627412809184889576689083826263506182522683544979530660654362557680547500986821766089156018998151807035701265548376862597006552067577427837812501344929497566045400774448571328778027414883189543463251766898130821817925775196236127959582934997598732800
  oriNeg := 11346886709706949341522503429059293238560315243595480541376768445157031334623615600049936606237222500872976311512890184478795438710081086811472393737020229136709537546129956276115497993759445629200627044286837974376188381807297943949678927608175058990273378929001120743844130046321039691175222085087310220224654637999372764770216712684838809998094607407994368429284603611707806708576267425924388382567004349740536707978242242797491547069782231819561694544277647148337117085824385541094484682944040506077104733349665905820657516106930375940010003481603399824302197594338157625563270285848345008108519914633500620309798126219684512501758979520060176535990504332668651411528667990202285913863769624326434864975646580263038110019299023622305312622553756936342517887396213452736518876376417926073134855741826153678029225311663743729249485900498608024050607357483524948694144366128901070883701274353544980806159168752291017687040
  quads := [(3,0,3,4,5)]
  tri := tri
  nl := nl
instance : ShapeOK := ⟨by decide +kernel, by decide +kernel⟩
instance : OriTabOK := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
instance : TabOK := ⟨by decide +kernel, by decide +kernel⟩
instance : LinesOK := ⟨by decide +kernel⟩
private theorem ori_B_0_1_2_6 {g : Geo} (hchir : Bq g 0 1 2 6 < 0) :
    0 < (-1:ℝ) * Bq g 0 1 2 6 := by
  linarith [hchir]

private theorem ori_O_0_0_1_2 {g : Geo} (hF : FacOK g) (B_0_1_2_6 : 0 < (-1:ℝ) * Bq g 0 1 2 6) :
    0 < (1:ℝ) * Ar g 0 0 1 2 := by
    have e : Bq g 0 1 2 6 = (1:ℝ) * Bq g 0 1 2 6 := by bq_eq
    have := brk_rev hF 0 0 1 2 6 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_1_2_6])
    linarith

private theorem ori_O_1_0_1_6 {g : Geo} (hF : FacOK g) (B_0_1_2_6 : 0 < (-1:ℝ) * Bq g 0 1 2 6) :
    0 < (-1:ℝ) * Ar g 1 0 1 6 := by
    have e : Bq g 0 1 6 2 = (-1:ℝ) * Bq g 0 1 2 6 := by bq_eq
    have := brk_rev hF 1 0 1 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_1_2_6])
    linarith

private theorem ori_O_5_1_2_6 {g : Geo} (hF : FacOK g) (B_0_1_2_6 : 0 < (-1:ℝ) * Bq g 0 1 2 6) :
    0 < (-1:ℝ) * Ar g 5 1 2 6 := by
    have e : Bq g 1 2 6 0 = (-1:ℝ) * Bq g 0 1 2 6 := by bq_eq
    have := brk_rev hF 5 1 2 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_1_2_6])
    linarith

private theorem ori_B_0_1_2_3 {g : Geo} (hF : FacOK g) (O_0_0_1_2 : 0 < (1:ℝ) * Ar g 0 0 1 2) :
    0 < (-1:ℝ) * Bq g 0 1 2 3 := by
    have e : Bq g 0 1 2 3 = (1:ℝ) * Bq g 0 1 2 3 := by bq_eq
    have := brk_fwd hF 0 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_0_0_1_2
    rw [e] at this
    linarith

private theorem ori_B_0_1_2_4 {g : Geo} (hF : FacOK g) (O_0_0_1_2 : 0 < (1:ℝ) * Ar g 0 0 1 2) :
    0 < (-1:ℝ) * Bq g 0 1 2 4 := by
    have e : Bq g 0 1 2 4 = (1:ℝ) * Bq g 0 1 2 4 := by bq_eq
    have := brk_fwd hF 0 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_0_0_1_2
    rw [e] at this
    linarith

private theorem ori_B_0_1_2_5 {g : Geo} (hF : FacOK g) (O_0_0_1_2 : 0 < (1:ℝ) * Ar g 0 0 1 2) :
    0 < (-1:ℝ) * Bq g 0 1 2 5 := by
    have e : Bq g 0 1 2 5 = (1:ℝ) * Bq g 0 1 2 5 := by bq_eq
    have := brk_fwd hF 0 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_0_0_1_2
    rw [e] at this
    linarith

private theorem ori_B_0_1_3_6 {g : Geo} (hF : FacOK g) (O_1_0_1_6 : 0 < (-1:ℝ) * Ar g 1 0 1 6) :
    0 < (-1:ℝ) * Bq g 0 1 3 6 := by
    have e : Bq g 0 1 6 3 = (-1:ℝ) * Bq g 0 1 3 6 := by bq_eq
    have := brk_fwd hF 1 0 1 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_1_0_1_6
    rw [e] at this
    linarith

private theorem ori_B_0_1_4_6 {g : Geo} (hF : FacOK g) (O_1_0_1_6 : 0 < (-1:ℝ) * Ar g 1 0 1 6) :
    0 < (-1:ℝ) * Bq g 0 1 4 6 := by
    have e : Bq g 0 1 6 4 = (-1:ℝ) * Bq g 0 1 4 6 := by bq_eq
    have := brk_fwd hF 1 0 1 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_1_0_1_6
    rw [e] at this
    linarith

private theorem ori_B_0_1_5_6 {g : Geo} (hF : FacOK g) (O_1_0_1_6 : 0 < (-1:ℝ) * Ar g 1 0 1 6) :
    0 < (-1:ℝ) * Bq g 0 1 5 6 := by
    have e : Bq g 0 1 6 5 = (-1:ℝ) * Bq g 0 1 5 6 := by bq_eq
    have := brk_fwd hF 1 0 1 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_1_0_1_6
    rw [e] at this
    linarith

private theorem ori_B_1_2_3_6 {g : Geo} (hF : FacOK g) (O_5_1_2_6 : 0 < (-1:ℝ) * Ar g 5 1 2 6) :
    0 < (-1:ℝ) * Bq g 1 2 3 6 := by
    have e : Bq g 1 2 6 3 = (-1:ℝ) * Bq g 1 2 3 6 := by bq_eq
    have := brk_fwd hF 5 1 2 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_5_1_2_6
    rw [e] at this
    linarith

private theorem ori_B_1_2_4_6 {g : Geo} (hF : FacOK g) (O_5_1_2_6 : 0 < (-1:ℝ) * Ar g 5 1 2 6) :
    0 < (-1:ℝ) * Bq g 1 2 4 6 := by
    have e : Bq g 1 2 6 4 = (-1:ℝ) * Bq g 1 2 4 6 := by bq_eq
    have := brk_fwd hF 5 1 2 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_5_1_2_6
    rw [e] at this
    linarith

private theorem ori_B_1_2_5_6 {g : Geo} (hF : FacOK g) (O_5_1_2_6 : 0 < (-1:ℝ) * Ar g 5 1 2 6) :
    0 < (-1:ℝ) * Bq g 1 2 5 6 := by
    have e : Bq g 1 2 6 5 = (-1:ℝ) * Bq g 1 2 5 6 := by bq_eq
    have := brk_fwd hF 5 1 2 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_5_1_2_6
    rw [e] at this
    linarith

private theorem ori_O_2_0_2_5 {g : Geo} (hF : FacOK g) (B_0_1_2_5 : 0 < (-1:ℝ) * Bq g 0 1 2 5) :
    0 < (1:ℝ) * Ar g 2 0 2 5 := by
    have e : Bq g 0 2 5 1 = (1:ℝ) * Bq g 0 1 2 5 := by bq_eq
    have := brk_rev hF 2 0 2 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_1_2_5])
    linarith

private theorem ori_O_4_0_4_6 {g : Geo} (hF : FacOK g) (B_0_1_4_6 : 0 < (-1:ℝ) * Bq g 0 1 4 6) :
    0 < (1:ℝ) * Ar g 4 0 4 6 := by
    have e : Bq g 0 4 6 1 = (1:ℝ) * Bq g 0 1 4 6 := by bq_eq
    have := brk_rev hF 4 0 4 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_1_4_6])
    linarith

private theorem ori_O_7_2_3_6 {g : Geo} (hF : FacOK g) (B_1_2_3_6 : 0 < (-1:ℝ) * Bq g 1 2 3 6) :
    0 < (-1:ℝ) * Ar g 7 2 3 6 := by
    have e : Bq g 2 3 6 1 = (-1:ℝ) * Bq g 1 2 3 6 := by bq_eq
    have := brk_rev hF 7 2 3 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_1_2_3_6])
    linarith

private theorem ori_B_0_2_3_5 {g : Geo} (hF : FacOK g) (O_2_0_2_5 : 0 < (1:ℝ) * Ar g 2 0 2 5) :
    0 < (1:ℝ) * Bq g 0 2 3 5 := by
    have e : Bq g 0 2 5 3 = (-1:ℝ) * Bq g 0 2 3 5 := by bq_eq
    have := brk_fwd hF 2 0 2 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_2_0_2_5
    rw [e] at this
    linarith

private theorem ori_B_0_2_4_5 {g : Geo} (hF : FacOK g) (O_2_0_2_5 : 0 < (1:ℝ) * Ar g 2 0 2 5) :
    0 < (1:ℝ) * Bq g 0 2 4 5 := by
    have e : Bq g 0 2 5 4 = (-1:ℝ) * Bq g 0 2 4 5 := by bq_eq
    have := brk_fwd hF 2 0 2 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_2_0_2_5
    rw [e] at this
    linarith

private theorem ori_B_0_2_5_6 {g : Geo} (hF : FacOK g) (O_2_0_2_5 : 0 < (1:ℝ) * Ar g 2 0 2 5) :
    0 < (-1:ℝ) * Bq g 0 2 5 6 := by
    have e : Bq g 0 2 5 6 = (1:ℝ) * Bq g 0 2 5 6 := by bq_eq
    have := brk_fwd hF 2 0 2 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_2_0_2_5
    rw [e] at this
    linarith

private theorem ori_B_0_2_4_6 {g : Geo} (hF : FacOK g) (O_4_0_4_6 : 0 < (1:ℝ) * Ar g 4 0 4 6) :
    0 < (-1:ℝ) * Bq g 0 2 4 6 := by
    have e : Bq g 0 4 6 2 = (1:ℝ) * Bq g 0 2 4 6 := by bq_eq
    have := brk_fwd hF 4 0 4 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_4_0_4_6
    rw [e] at this
    linarith

private theorem ori_B_0_3_4_6 {g : Geo} (hF : FacOK g) (O_4_0_4_6 : 0 < (1:ℝ) * Ar g 4 0 4 6) :
    0 < (-1:ℝ) * Bq g 0 3 4 6 := by
    have e : Bq g 0 4 6 3 = (1:ℝ) * Bq g 0 3 4 6 := by bq_eq
    have := brk_fwd hF 4 0 4 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_4_0_4_6
    rw [e] at this
    linarith

private theorem ori_B_0_4_5_6 {g : Geo} (hF : FacOK g) (O_4_0_4_6 : 0 < (1:ℝ) * Ar g 4 0 4 6) :
    0 < (1:ℝ) * Bq g 0 4 5 6 := by
    have e : Bq g 0 4 6 5 = (-1:ℝ) * Bq g 0 4 5 6 := by bq_eq
    have := brk_fwd hF 4 0 4 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_4_0_4_6
    rw [e] at this
    linarith

private theorem ori_B_0_2_3_6 {g : Geo} (hF : FacOK g) (O_7_2_3_6 : 0 < (-1:ℝ) * Ar g 7 2 3 6) :
    0 < (-1:ℝ) * Bq g 0 2 3 6 := by
    have e : Bq g 2 3 6 0 = (-1:ℝ) * Bq g 0 2 3 6 := by bq_eq
    have := brk_fwd hF 7 2 3 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_7_2_3_6
    rw [e] at this
    linarith

private theorem ori_B_2_3_4_6 {g : Geo} (hF : FacOK g) (O_7_2_3_6 : 0 < (-1:ℝ) * Ar g 7 2 3 6) :
    0 < (-1:ℝ) * Bq g 2 3 4 6 := by
    have e : Bq g 2 3 6 4 = (-1:ℝ) * Bq g 2 3 4 6 := by bq_eq
    have := brk_fwd hF 7 2 3 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_7_2_3_6
    rw [e] at this
    linarith

private theorem ori_B_2_3_5_6 {g : Geo} (hF : FacOK g) (O_7_2_3_6 : 0 < (-1:ℝ) * Ar g 7 2 3 6) :
    0 < (-1:ℝ) * Bq g 2 3 5 6 := by
    have e : Bq g 2 3 6 5 = (-1:ℝ) * Bq g 2 3 5 6 := by bq_eq
    have := brk_fwd hF 7 2 3 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_7_2_3_6
    rw [e] at this
    linarith

private theorem ori_O_3_0_3_4 {g : Geo} (hF : FacOK g) (B_0_3_4_6 : 0 < (-1:ℝ) * Bq g 0 3 4 6) :
    0 < (1:ℝ) * Ar g 3 0 3 4 := by
    have e : Bq g 0 3 4 6 = (1:ℝ) * Bq g 0 3 4 6 := by bq_eq
    have := brk_rev hF 3 0 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_3_4_6])
    linarith

private theorem ori_O_3_0_3_5 {g : Geo} (hF : FacOK g) (B_0_2_3_5 : 0 < (1:ℝ) * Bq g 0 2 3 5) :
    0 < (-1:ℝ) * Ar g 3 0 3 5 := by
    have e : Bq g 0 3 5 2 = (1:ℝ) * Bq g 0 2 3 5 := by bq_eq
    have := brk_rev hF 3 0 3 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_2_3_5])
    linarith

private theorem ori_O_3_0_4_5 {g : Geo} (hF : FacOK g) (B_0_2_4_5 : 0 < (1:ℝ) * Bq g 0 2 4 5) :
    0 < (-1:ℝ) * Ar g 3 0 4 5 := by
    have e : Bq g 0 4 5 2 = (1:ℝ) * Bq g 0 2 4 5 := by bq_eq
    have := brk_rev hF 3 0 4 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_2_4_5])
    linarith

private theorem ori_O_6_2_3_5 {g : Geo} (hF : FacOK g) (B_0_2_3_5 : 0 < (1:ℝ) * Bq g 0 2 3 5) :
    0 < (1:ℝ) * Ar g 6 2 3 5 := by
    have e : Bq g 2 3 5 0 = (-1:ℝ) * Bq g 0 2 3 5 := by bq_eq
    have := brk_rev hF 6 2 3 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_0_2_3_5])
    linarith

private theorem ori_O_8_3_4_6 {g : Geo} (hF : FacOK g) (B_0_3_4_6 : 0 < (-1:ℝ) * Bq g 0 3 4 6) :
    0 < (-1:ℝ) * Ar g 8 3 4 6 := by
    have e : Bq g 3 4 6 0 = (-1:ℝ) * Bq g 0 3 4 6 := by bq_eq
    have := brk_rev hF 8 3 4 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) (by rw [e]; linarith [B_0_3_4_6])
    linarith

private theorem ori_B_0_1_3_4 {g : Geo} (hF : FacOK g) (O_3_0_3_4 : 0 < (1:ℝ) * Ar g 3 0 3 4) :
    0 < (-1:ℝ) * Bq g 0 1 3 4 := by
    have e : Bq g 0 3 4 1 = (1:ℝ) * Bq g 0 1 3 4 := by bq_eq
    have := brk_fwd hF 3 0 3 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_3_0_3_4
    rw [e] at this
    linarith

private theorem ori_B_0_2_3_4 {g : Geo} (hF : FacOK g) (O_3_0_3_4 : 0 < (1:ℝ) * Ar g 3 0 3 4) :
    0 < (-1:ℝ) * Bq g 0 2 3 4 := by
    have e : Bq g 0 3 4 2 = (1:ℝ) * Bq g 0 2 3 4 := by bq_eq
    have := brk_fwd hF 3 0 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_3_0_3_4
    rw [e] at this
    linarith

private theorem ori_B_0_1_3_5 {g : Geo} (hF : FacOK g) (O_3_0_3_5 : 0 < (-1:ℝ) * Ar g 3 0 3 5) :
    0 < (1:ℝ) * Bq g 0 1 3 5 := by
    have e : Bq g 0 3 5 1 = (1:ℝ) * Bq g 0 1 3 5 := by bq_eq
    have := brk_fwd hF 3 0 3 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_3_0_3_5
    rw [e] at this
    linarith

private theorem ori_B_0_3_5_6 {g : Geo} (hF : FacOK g) (O_3_0_3_5 : 0 < (-1:ℝ) * Ar g 3 0 3 5) :
    0 < (1:ℝ) * Bq g 0 3 5 6 := by
    have e : Bq g 0 3 5 6 = (1:ℝ) * Bq g 0 3 5 6 := by bq_eq
    have := brk_fwd hF 3 0 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_3_0_3_5
    rw [e] at this
    linarith

private theorem ori_B_0_1_4_5 {g : Geo} (hF : FacOK g) (O_3_0_4_5 : 0 < (-1:ℝ) * Ar g 3 0 4 5) :
    0 < (1:ℝ) * Bq g 0 1 4 5 := by
    have e : Bq g 0 4 5 1 = (1:ℝ) * Bq g 0 1 4 5 := by bq_eq
    have := brk_fwd hF 3 0 4 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_3_0_4_5
    rw [e] at this
    linarith

private theorem ori_B_1_2_3_5 {g : Geo} (hF : FacOK g) (O_6_2_3_5 : 0 < (1:ℝ) * Ar g 6 2 3 5) :
    0 < (1:ℝ) * Bq g 1 2 3 5 := by
    have e : Bq g 2 3 5 1 = (-1:ℝ) * Bq g 1 2 3 5 := by bq_eq
    have := brk_fwd hF 6 2 3 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_6_2_3_5
    rw [e] at this
    linarith

private theorem ori_B_2_3_4_5 {g : Geo} (hF : FacOK g) (O_6_2_3_5 : 0 < (1:ℝ) * Ar g 6 2 3 5) :
    0 < (1:ℝ) * Bq g 2 3 4 5 := by
    have e : Bq g 2 3 5 4 = (-1:ℝ) * Bq g 2 3 4 5 := by bq_eq
    have := brk_fwd hF 6 2 3 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_6_2_3_5
    rw [e] at this
    linarith

private theorem ori_B_1_3_4_6 {g : Geo} (hF : FacOK g) (O_8_3_4_6 : 0 < (-1:ℝ) * Ar g 8 3 4 6) :
    0 < (-1:ℝ) * Bq g 1 3 4 6 := by
    have e : Bq g 3 4 6 1 = (-1:ℝ) * Bq g 1 3 4 6 := by bq_eq
    have := brk_fwd hF 8 3 4 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_8_3_4_6
    rw [e] at this
    linarith

private theorem ori_B_3_4_5_6 {g : Geo} (hF : FacOK g) (O_8_3_4_6 : 0 < (-1:ℝ) * Ar g 8 3 4 6) :
    0 < (-1:ℝ) * Bq g 3 4 5 6 := by
    have e : Bq g 3 4 6 5 = (-1:ℝ) * Bq g 3 4 5 6 := by bq_eq
    have := brk_fwd hF 8 3 4 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) O_8_3_4_6
    rw [e] at this
    linarith

private theorem ori_O_3_3_4_5 {g : Geo} (hF : FacOK g) (B_2_3_4_5 : 0 < (1:ℝ) * Bq g 2 3 4 5) :
    0 < (1:ℝ) * Ar g 3 3 4 5 := by
    have e : Bq g 3 4 5 2 = (-1:ℝ) * Bq g 2 3 4 5 := by bq_eq
    have := brk_rev hF 3 3 4 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (-1:ℝ) (by rw [e]; linarith [B_2_3_4_5])
    linarith

private theorem ori_B_1_3_4_5 {g : Geo} (hF : FacOK g) (O_3_3_4_5 : 0 < (1:ℝ) * Ar g 3 3 4 5) :
    0 < (1:ℝ) * Bq g 1 3 4 5 := by
    have e : Bq g 3 4 5 1 = (-1:ℝ) * Bq g 1 3 4 5 := by bq_eq
    have := brk_fwd hF 3 3 4 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (1:ℝ) O_3_3_4_5
    rw [e] at this
    linarith

set_option maxHeartbeats 0 in
/-- **The orientation chain**: the chirality `Bq g 0 1 2 6 < 0` (`det3 (x 1 - x 0) (x 2 - x 0) (x 6 - x 0) < 0`) forces all 12 orientations. -/
theorem oriOK_of_chir {g : Geo} (hF : FacOK g) (hchir : Bq g 0 1 2 6 < 0) : OriOK g := by
  have B_0_1_2_6 : 0 < (-1:ℝ) * Bq g 0 1 2 6 :=
    ori_B_0_1_2_6 hchir
  have O_0_0_1_2 : 0 < (1:ℝ) * Ar g 0 0 1 2 :=
    ori_O_0_0_1_2 hF B_0_1_2_6
  have O_1_0_1_6 : 0 < (-1:ℝ) * Ar g 1 0 1 6 :=
    ori_O_1_0_1_6 hF B_0_1_2_6
  have O_5_1_2_6 : 0 < (-1:ℝ) * Ar g 5 1 2 6 :=
    ori_O_5_1_2_6 hF B_0_1_2_6
  have B_0_1_2_3 : 0 < (-1:ℝ) * Bq g 0 1 2 3 :=
    ori_B_0_1_2_3 hF O_0_0_1_2
  have B_0_1_2_4 : 0 < (-1:ℝ) * Bq g 0 1 2 4 :=
    ori_B_0_1_2_4 hF O_0_0_1_2
  have B_0_1_2_5 : 0 < (-1:ℝ) * Bq g 0 1 2 5 :=
    ori_B_0_1_2_5 hF O_0_0_1_2
  have B_0_1_3_6 : 0 < (-1:ℝ) * Bq g 0 1 3 6 :=
    ori_B_0_1_3_6 hF O_1_0_1_6
  have B_0_1_4_6 : 0 < (-1:ℝ) * Bq g 0 1 4 6 :=
    ori_B_0_1_4_6 hF O_1_0_1_6
  have B_0_1_5_6 : 0 < (-1:ℝ) * Bq g 0 1 5 6 :=
    ori_B_0_1_5_6 hF O_1_0_1_6
  have B_1_2_3_6 : 0 < (-1:ℝ) * Bq g 1 2 3 6 :=
    ori_B_1_2_3_6 hF O_5_1_2_6
  have B_1_2_4_6 : 0 < (-1:ℝ) * Bq g 1 2 4 6 :=
    ori_B_1_2_4_6 hF O_5_1_2_6
  have B_1_2_5_6 : 0 < (-1:ℝ) * Bq g 1 2 5 6 :=
    ori_B_1_2_5_6 hF O_5_1_2_6
  have O_2_0_2_5 : 0 < (1:ℝ) * Ar g 2 0 2 5 :=
    ori_O_2_0_2_5 hF B_0_1_2_5
  have O_4_0_4_6 : 0 < (1:ℝ) * Ar g 4 0 4 6 :=
    ori_O_4_0_4_6 hF B_0_1_4_6
  have O_7_2_3_6 : 0 < (-1:ℝ) * Ar g 7 2 3 6 :=
    ori_O_7_2_3_6 hF B_1_2_3_6
  have B_0_2_3_5 : 0 < (1:ℝ) * Bq g 0 2 3 5 :=
    ori_B_0_2_3_5 hF O_2_0_2_5
  have B_0_2_4_5 : 0 < (1:ℝ) * Bq g 0 2 4 5 :=
    ori_B_0_2_4_5 hF O_2_0_2_5
  have B_0_2_5_6 : 0 < (-1:ℝ) * Bq g 0 2 5 6 :=
    ori_B_0_2_5_6 hF O_2_0_2_5
  have B_0_2_4_6 : 0 < (-1:ℝ) * Bq g 0 2 4 6 :=
    ori_B_0_2_4_6 hF O_4_0_4_6
  have B_0_3_4_6 : 0 < (-1:ℝ) * Bq g 0 3 4 6 :=
    ori_B_0_3_4_6 hF O_4_0_4_6
  have B_0_4_5_6 : 0 < (1:ℝ) * Bq g 0 4 5 6 :=
    ori_B_0_4_5_6 hF O_4_0_4_6
  have B_0_2_3_6 : 0 < (-1:ℝ) * Bq g 0 2 3 6 :=
    ori_B_0_2_3_6 hF O_7_2_3_6
  have B_2_3_4_6 : 0 < (-1:ℝ) * Bq g 2 3 4 6 :=
    ori_B_2_3_4_6 hF O_7_2_3_6
  have B_2_3_5_6 : 0 < (-1:ℝ) * Bq g 2 3 5 6 :=
    ori_B_2_3_5_6 hF O_7_2_3_6
  have O_3_0_3_4 : 0 < (1:ℝ) * Ar g 3 0 3 4 :=
    ori_O_3_0_3_4 hF B_0_3_4_6
  have O_3_0_3_5 : 0 < (-1:ℝ) * Ar g 3 0 3 5 :=
    ori_O_3_0_3_5 hF B_0_2_3_5
  have O_3_0_4_5 : 0 < (-1:ℝ) * Ar g 3 0 4 5 :=
    ori_O_3_0_4_5 hF B_0_2_4_5
  have O_6_2_3_5 : 0 < (1:ℝ) * Ar g 6 2 3 5 :=
    ori_O_6_2_3_5 hF B_0_2_3_5
  have O_8_3_4_6 : 0 < (-1:ℝ) * Ar g 8 3 4 6 :=
    ori_O_8_3_4_6 hF B_0_3_4_6
  have B_0_1_3_4 : 0 < (-1:ℝ) * Bq g 0 1 3 4 :=
    ori_B_0_1_3_4 hF O_3_0_3_4
  have B_0_2_3_4 : 0 < (-1:ℝ) * Bq g 0 2 3 4 :=
    ori_B_0_2_3_4 hF O_3_0_3_4
  have B_0_1_3_5 : 0 < (1:ℝ) * Bq g 0 1 3 5 :=
    ori_B_0_1_3_5 hF O_3_0_3_5
  have B_0_3_5_6 : 0 < (1:ℝ) * Bq g 0 3 5 6 :=
    ori_B_0_3_5_6 hF O_3_0_3_5
  have B_0_1_4_5 : 0 < (1:ℝ) * Bq g 0 1 4 5 :=
    ori_B_0_1_4_5 hF O_3_0_4_5
  have B_1_2_3_5 : 0 < (1:ℝ) * Bq g 1 2 3 5 :=
    ori_B_1_2_3_5 hF O_6_2_3_5
  have B_2_3_4_5 : 0 < (1:ℝ) * Bq g 2 3 4 5 :=
    ori_B_2_3_4_5 hF O_6_2_3_5
  have B_1_3_4_6 : 0 < (-1:ℝ) * Bq g 1 3 4 6 :=
    ori_B_1_3_4_6 hF O_8_3_4_6
  have B_3_4_5_6 : 0 < (-1:ℝ) * Bq g 3 4 5 6 :=
    ori_B_3_4_5_6 hF O_8_3_4_6
  have O_3_3_4_5 : 0 < (1:ℝ) * Ar g 3 3 4 5 :=
    ori_O_3_3_4_5 hF B_2_3_4_5
  have B_1_3_4_5 : 0 < (1:ℝ) * Bq g 1 3 4 5 :=
    ori_B_1_3_4_5 hF O_3_3_4_5
  intro e he
  simp only [Shape.oriTab, shape, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine perms6_sound g _ _ _ _ _ ?_ <;> push_cast <;> assumption

end Minimality.H24.SAT
