module

public import Minimality.BoxCert

/-!
# Type 29: the certificates for the ranges on the main side

`make needle` in `search/box-certificate` writes this file. `NeedleRanges.lean` and `NeedleRangesLow.lean` have the inequalities.
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.H29.Ranges

open BoxCert

/-- The certificate for `weak_l`. -/
def treeL : Tree :=
  .split 0 (.split 2 (.split 2 (.split 2 (.leaf [216, 0, 54, 0, 5]) (.leaf [10, 0, 0, 0, 0])) (.leaf [4, 0, 0, 0, 0])) (.split 2 (.leaf [2, 0, 0, 7,
    0]) (.leaf [4, 0, 5, 37, 0]))) (.split 0 (.split 2 (.split 0 (.split 2 (.split 2 (.split 1 (.split 0 (.split 2 (.leaf [252, 48, 106, 0, 16])
    (.leaf [90, 17, 38, 0, 0])) (.leaf [0, 10, 22, 0, 0])) (.leaf [0, 0, 8, 0, 0])) (.leaf [14, 5, 9, 0, 0])) (.split 2 (.leaf [40, 40, 88, 36, 0])
    (.leaf [104, 23, 389, 736, 0]))) (.split 1 (.leaf [0, 117, 4, 0, 0]) (.split 2 (.leaf [0, 3, 8, 0, 0]) (.leaf [0, 62, 494, 539, 0])))) (.leaf [2,
    0, 44, 97, 0])) (.split 2 (.leaf [0, 188, 0, 174, 1]) (.leaf [0, 0, 0, 6, 0])))

/-- The certificate for `weak_d`. -/
def treeD : Tree :=
  .split 0 (.leaf [0, 0, 0, 0, 1]) (.split 0 (.split 2 (.split 0 (.split 2 (.split 2 (.split 1 (.split 0 (.split 0 (.leaf [110, 215, 618, 0, 14])
    (.leaf [30, 59, 170, 0, 0])) (.leaf [0, 5, 11, 0, 0])) (.leaf [0, 0, 3, 0, 0])) (.leaf [6, 2, 4, 0, 0])) (.split 2 (.leaf [13, 13, 28, 11, 0])
    (.leaf [49, 11, 181, 343, 0]))) (.split 1 (.leaf [0, 50, 2, 0, 0]) (.split 2 (.leaf [0, 1, 3, 0, 0]) (.leaf [0, 29, 231, 252, 0])))) (.leaf [1, 0,
    26, 54, 0])) (.split 2 (.leaf [0, 800, 0, 168, 0]) (.leaf [0, 0, 0, 2, 0])))

/-- The certificate for the first bound of `strong_l`. -/
def treeS : Tree :=
  .split 1 (.split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.split 1 (.split 0 (.split 0 (.leaf [26, 0, 0, 0, 0, 0, 1]) (.split 0 (.leaf [76, 1, 25,
    0, 0, 0, 2]) (.split 3 (.leaf [126, 0, 55, 0, 0, 0, 2]) (.leaf [322, 16, 288, 0, 0, 0, 5])))) (.split 0 (.split 0 (.split 2 (.split 2 (.leaf [0,
    0, 0, 0, 0, 0, 1]) (.split 3 (.leaf [116, 0, 10, 159, 0, 0, 2]) (.leaf [550, 86, 820, 276, 0, 0, 9]))) (.leaf [188, 17, 247, 75, 0, 3, 0])) (.leaf
    [0, 0, 0, 0, 0, 1, 0])) (.leaf [1, 1, 1, 1, 1, 1, 1]))) (.leaf [0, 0, 454, 0, 0, 1, 0])) (.leaf [0, 0, 237, 0, 0, 1, 0])) (.leaf [0, 0, 0, 0, 8,
    0, 0])) (.leaf [0, 0, 0, 0, 1, 0, 0])) (.leaf [0, 0, 0, 0, 1, 0, 0])) (.leaf [0, 0, 0, 0, 1, 0, 0])) (.leaf [0, 0, 157, 0, 6, 1, 0])

/-- The certificate for the second bound of `strong_l`. -/
def treeR : Tree :=
  .split 2 (.split 1 (.split 2 (.split 2 (.split 2 (.split 0 (.split 3 (.leaf [225, 0, 200, 62, 0, 0, 7]) (.leaf [279, 4, 193, 0, 0, 0, 8])) (.split 0
    (.split 0 (.split 2 (.split 1 (.split 0 (.split 3 (.leaf [62, 0, 30, 73, 0, 0, 2]) (.leaf [785, 79, 1172, 459, 0, 0, 25])) (.leaf [0, 0, 0, 0, 0,
    1, 0])) (.leaf [0, 0, 14, 0, 0, 0, 0])) (.leaf [298, 25, 437, 103, 0, 5, 0])) (.leaf [0, 0, 0, 0, 0, 1, 0])) (.leaf [1, 1, 1, 1, 1, 1, 1])))
    (.leaf [0, 0, 0, 0, 8, 0, 0])) (.leaf [0, 0, 0, 0, 1, 0, 0])) (.leaf [0, 0, 0, 0, 1, 0, 0])) (.leaf [0, 0, 138, 0, 4, 1, 0])) (.leaf [0, 0, 0, 0,
    1, 0, 0])

namespace Low

/-- The certificate for `z_lt`. -/
def treeZ : Tree :=
  .split 3 (.split 1 (.split 1 (.leaf [250, 2, 316, 531, 0, 0]) (.split 3 (.split 0 (.leaf [1, 0, 0, 10, 1, 0]) (.leaf [2, 8, 0, 15, 0, 0])) (.split 2
    (.split 4 (.leaf [13, 8, 0, 41, 25, 1]) (.leaf [13, 8, 0, 47, 0, 1])) (.split 4 (.leaf [17, 8, 0, 45, 30, 0]) (.leaf [7, 4, 0, 21, 0, 0])))))
    (.split 4 (.split 2 (.leaf [15, 9, 0, 54, 76, 1]) (.leaf [9, 6, 0, 33, 45, 0])) (.split 3 (.split 0 (.leaf [6, 13, 47, 31, 0, 0]) (.leaf [2, 22,
    18, 21, 0, 0])) (.split 1 (.split 3 (.split 4 (.split 0 (.split 2 (.leaf [63, 1, 348, 77, 1, 1]) (.leaf [219, 1, 1199, 260, 1, 1])) (.split 0
    (.split 0 (.split 1 (.split 1 (.split 3 (.leaf [18, 63, 87, 132, 3, 0]) (.split 2 (.split 4 (.split 4 (.split 1 (.leaf [168, 115, 0, 605, 73, 7])
    (.split 3 (.leaf [341, 556, 1846, 1132, 134, 0]) (.split 4 (.leaf [49, 30, 0, 168, 219, 2]) (.leaf [796, 693, 3276, 1114, 164, 18])))) (.leaf [70,
    73, 312, 117, 0, 2])) (.leaf [22, 26, 107, 41, 0, 1])) (.leaf [142, 128, 554, 227, 24, 0]))) (.leaf [9, 20, 96, 0, 5, 0])) (.leaf [0, 7, 9, 0, 0,
    0])) (.leaf [0, 80, 0, 0, 0, 1])) (.leaf [1, 45, 2, 1, 1, 1]))) (.split 2 (.leaf [15, 23, 95, 30, 0, 1]) (.leaf [10, 15, 62, 19, 0, 0]))) (.split
    2 (.leaf [47, 14, 162, 0, 0, 4]) (.leaf [10, 3, 30, 0, 0, 0]))) (.leaf [1, 4, 15, 0, 0, 0]))))) (.split 4 (.split 3 (.leaf [96, 1, 16, 60, 252,
    1]) (.leaf [16, 0, 0, 22, 58, 0])) (.split 1 (.leaf [12, 0, 0, 0, 0, 1]) (.leaf [17, 6, 69, 0, 0, 1])))

/-- The certificate for `NM`. -/
def treeNM : Tree :=
  .split 2 (.split 1 (.split 0 (.leaf [296, 0, 348, 0, 498]) (.split 3 (.leaf [8, 11, 17, 0, 3]) (.leaf [661, 0, 758, 0, 48]))) (.split 0 (.leaf [0,
    0, 0, 0, 3]) (.leaf [0, 732, 0, 0, 279]))) (.leaf [0, 0, 0, 1, 0])

/-- `1 - t < 52/100` -/
def treeT : Tree :=
  .split 1 (.split 2 (.split 1 (.leaf [11, 1, 0, 0, 5, 0, 0, 0]) (.split 0 (.split 2 (.split 1 (.leaf [2, 0, 0, 0, 3, 0, 0, 0]) (.split 3 (.leaf [39,
    1, 0, 0, 87, 0, 0, 1]) (.leaf [95, 3, 0, 0, 128, 0, 0, 2]))) (.split 3 (.leaf [72, 12, 25, 0, 138, 0, 0, 1]) (.leaf [9, 2, 0, 0, 0, 0, 0, 0])))
    (.leaf [1, 0, 20, 0, 7, 0, 0, 0]))) (.leaf [0, 0, 0, 0, 0, 0, 1, 0])) (.leaf [0, 0, 0, 0, 0, 0, 0, 1])

/-- `1 - k < 1/25` -/
def treeN : Tree :=
  .split 2 (.split 0 (.split 1 (.split 4 (.split 3 (.split 2 (.split 0 (.leaf [25, 1, 0, 72, 14, 0, 0, 0, 2]) (.split 0 (.leaf [191, 6, 0, 0, 381, 0,
    0, 0, 7]) (.leaf [0, 0, 336, 67, 46, 0, 0, 0, 1]))) (.leaf [15, 2, 10, 0, 30, 0, 0, 0, 0])) (.leaf [880, 28, 0, 0, 0, 0, 0, 1, 31])) (.leaf [0,
    1032, 0, 0, 0, 0, 0, 1, 36])) (.split 1 (.split 1 (.split 2 (.split 2 (.split 0 (.leaf [0, 0, 0, 0, 0, 0, 0, 0, 2]) (.split 3 (.leaf [228, 12,
    336, 1070, 10, 0, 0, 0, 23]) (.leaf [58, 3, 147, 198, 0, 0, 0, 0, 13]))) (.split 3 (.leaf [48, 3, 23, 195, 3, 0, 0, 0, 0]) (.leaf [17, 1, 5, 58,
    0, 0, 0, 0, 0]))) (.split 4 (.split 3 (.split 2 (.leaf [13, 1, 12, 51, 2, 0, 0, 0, 0]) (.split 2 (.leaf [20, 3, 20, 72, 5, 0, 0, 0, 0]) (.leaf
    [46, 7, 43, 148, 14, 0, 1, 0, 0]))) (.leaf [7, 0, 1, 12, 0, 0, 0, 0, 0])) (.leaf [3, 9, 1, 12, 0, 0, 0, 0, 0]))) (.split 2 (.leaf [187, 2, 12,
    749, 0, 0, 0, 0, 7]) (.leaf [51, 10, 28, 215, 0, 0, 0, 0, 0]))) (.leaf [307, 0, 0, 1228, 0, 0, 0, 0, 4]))) (.split 1 (.leaf [1, 0, 20, 0, 7, 0, 0,
    0, 0]) (.leaf [7, 0, 58, 43, 9, 0, 0, 0, 0]))) (.leaf [0, 0, 0, 0, 0, 0, 1, 0, 0])

/-- `l < 1/25` -/
def treeL : Tree :=
  .split 0 (.split 2 (.split 2 (.split 1 (.split 2 (.split 2 (.leaf [0, 0, 0, 0, 0, 0, 0, 0, 0, 2]) (.split 0 (.leaf [129, 6, 0, 156, 179, 0, 0, 0, 0,
    1]) (.split 3 (.leaf [723, 31, 164, 0, 1482, 0, 0, 0, 0, 13]) (.leaf [18, 1, 0, 0, 0, 0, 0, 0, 0, 1])))) (.leaf [560, 35, 67, 56, 1078, 0, 0, 1,
    19, 0])) (.split 1 (.split 2 (.split 1 (.split 2 (.leaf [0, 0, 0, 0, 0, 0, 0, 0, 0, 12]) (.split 2 (.split 0 (.leaf [441, 19, 0, 1766, 0, 0, 0, 0,
    0, 6]) (.split 3 (.leaf [843, 39, 237, 3487, 0, 0, 0, 0, 0, 38]) (.leaf [194, 9, 52, 777, 0, 0, 0, 0, 0, 9]))) (.leaf [331, 16, 15, 1320, 0, 0, 0,
    0, 10, 0]))) (.leaf [60, 1, 0, 242, 0, 0, 0, 0, 0, 3])) (.leaf [172, 11, 0, 687, 0, 0, 0, 0, 8, 0])) (.leaf [14, 0, 0, 57, 0, 0, 0, 0, 0, 1])))
    (.split 1 (.split 2 (.leaf [169, 25, 0, 0, 317, 0, 0, 1, 8, 0]) (.leaf [107, 27, 0, 0, 174, 0, 0, 1, 4, 0])) (.split 1 (.split 3 (.leaf [27, 5, 0,
    107, 0, 0, 0, 0, 1, 0]) (.leaf [114, 18, 0, 330, 0, 0, 0, 0, 3, 0])) (.leaf [7, 0, 0, 28, 0, 0, 0, 0, 0, 0])))) (.leaf [0, 0, 0, 0, 0, 0, 1, 0, 0,
    0])) (.split 1 (.leaf [1, 1, 555, 1, 141, 1, 1, 1, 3, 1]) (.leaf [0, 0, 78, 29, 5, 0, 0, 0, 1, 0]))

/-- `l < 79/1000 r` -/
def treeR : Tree :=
  .split 2 (.split 2 (.split 2 (.split 1 (.split 2 (.leaf [0, 0, 0, 0, 0, 71, 0, 0, 0, 0, 1]) (.split 0 (.split 2 (.split 3 (.leaf [1039, 5, 235, 0,
    2127, 0, 0, 0, 0, 0, 1]) (.leaf [548, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) (.leaf [0, 0, 4, 0, 1, 0, 0, 1, 0, 23, 0])) (.leaf [0, 0, 11, 0, 3, 0, 0, 0,
    0, 0, 0]))) (.split 0 (.split 1 (.split 1 (.split 2 (.leaf [497, 0, 57, 2012, 0, 37, 0, 0, 0, 0, 1]) (.split 2 (.split 3 (.split 2 (.leaf [934, 0,
    230, 3749, 45, 0, 0, 0, 0, 0, 1]) (.leaf [3541, 118, 906, 14342, 113, 0, 0, 0, 0, 0, 1])) (.leaf [931, 0, 203, 3464, 0, 0, 0, 0, 0, 6, 1])) (.leaf
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0]))) (.leaf [709, 0, 0, 2836, 0, 32, 0, 0, 0, 0, 1])) (.leaf [3333, 0, 0, 13349, 0, 45, 0, 0, 0, 0, 1])) (.leaf
    [0, 0, 17, 5, 2, 0, 0, 0, 0, 0, 0]))) (.leaf [0, 0, 2, 3, 0, 0, 0, 1, 2, 28, 0])) (.leaf [0, 0, 0, 0, 0, 0, 0, 1, 3, 11, 0])) (.leaf [0, 0, 0, 0,
    0, 0, 0, 1, 3, 5, 0])

/-- The bound for `w`. -/
def treeW : Tree :=
  .split 2 (.split 2 (.split 2 (.split 2 (.split 1 (.leaf [0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 3]) (.leaf [0, 0, 0, 27, 7, 0, 0, 0, 0, 0, 4])) (.split 0
    (.split 2 (.split 1 (.split 3 (.split 3 (.leaf [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0]) (.split 4 (.leaf [722, 29, 148, 0, 1510, 0, 0, 0, 0, 0, 7])
    (.leaf [0, 16, 0, 2, 1, 0, 0, 0, 0, 0, 0]))) (.leaf [21, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0])) (.split 1 (.split 0 (.leaf [400, 17, 0, 1637, 0, 0, 0, 0,
    0, 7, 4]) (.split 0 (.split 1 (.split 4 (.split 2 (.split 2 (.leaf [0, 0, 1, 200, 42, 0, 0, 0, 0, 0, 27]) (.split 3 (.split 4 (.leaf [0, 0, 0, 0,
    0, 3, 0, 0, 0, 1, 0]) (.split 3 (.leaf [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0]) (.split 3 (.leaf [0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0]) (.split 3 (.leaf [0,
    0, 0, 6, 4, 0, 0, 0, 0, 0, 0]) (.split 1 (.split 3 (.leaf [0, 0, 0, 17, 9, 0, 0, 0, 0, 0, 0]) (.split 1 (.split 3 (.leaf [0, 0, 58, 389, 206, 0,
    0, 0, 0, 0, 0]) (.split 4 (.leaf [0, 0, 0, 8, 0, 5, 0, 0, 0, 0, 0]) (.leaf [7460, 323, 1802, 28460, 1389, 0, 0, 0, 0, 0, 84]))) (.leaf [0, 0, 0,
    34, 0, 0, 0, 0, 0, 0, 0]))) (.leaf [0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0])))))) (.leaf [71, 0, 13, 234, 0, 0, 0, 0, 0, 0, 1]))) (.leaf [191, 8, 29,
    771, 0, 0, 0, 0, 0, 0, 0])) (.leaf [903, 141, 109, 3722, 0, 0, 0, 0, 0, 0, 8])) (.leaf [0, 0, 0, 9, 0, 0, 0, 0, 0, 3, 1])) (.leaf [0, 0, 543, 149,
    35, 0, 0, 0, 0, 0, 0]))) (.leaf [0, 0, 0, 7, 0, 0, 0, 0, 0, 2, 1]))) (.leaf [0, 0, 0, 0, 0, 0, 0, 1, 0, 43, 0])) (.leaf [0, 0, 1852, 736, 122, 0,
    0, 3, 14, 0, 0]))) (.leaf [0, 0, 2, 3, 0, 0, 0, 1, 2, 28, 0])) (.leaf [0, 0, 0, 0, 0, 0, 0, 1, 3, 11, 0])) (.leaf [0, 0, 0, 0, 0, 0, 0, 1, 3, 5,
    0])

/-- The certificate for `A_pos`. -/
def treeA : Tree :=
  .split 1 (.leaf [90, 3, 1, 151]) (.leaf [15, 1, 0, 29])

end Low

end Minimality.H29.Ranges
