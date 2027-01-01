module

public import MinimalityLibrary.EmptyBoxCertificate

/-!
# Two systems of inequalities for five numbers
-/

@[expose] public section

namespace MinimalityExtra.TricappedCapFive

open MinimalityLibrary.EmptyBoxCertificate

/-- Case A. The registers `0, 1, 2, 3, 4` are `q, r, ta, d, e`. -/
def sysA : Sys where
  nv := 5
  gates := [.const 1, .const 2, .const 0, .mul 1 2, .sub 5 8, .add 2 9, .mul 1 10, .mul 3 11, .div 12 9, .sub 5 1, .mul 1 9, .add 0 15, 
    .mul 0 14, .add 1 17, .add 0 13, .add 8 12, .add 4 20, .mul 8 19, .div 8 9, .sub 0 23, .mul 11 24, .mul 4 18, .mul 0 25, 
    .add 26 27, .div 28 16, .min 4 29, .mul 0 4, .mul 11 13, .sub 31 32, .mul 8 30, .sub 33 34, .add 4 11, .mul 1 36, .mul 0 9, 
    .add 12 38, .add 36 39, .mul 24 40, .sub 41 34, .div 35 42, .div 9 10, .mul 8 44, .sub 5 43, .mul 3 46, .sub 47 45, .min 9 3, 
    .sub 9 49, .add 11 37, .add 35 51, .div 35 52, .mul 1 50, .mul 53 54, .sub 3 24, .add 55 56, .add 54 56, .div 29 36, .mul 13 18, 
    .mul 0 24, .mul 0 61, .add 60 62, .mul 16 19, .div 63 64, .mul 14 53, .mul 11 66, .mul 0 67, .sub 26 68, .mul 4 16, .mul 11 15, 
    .add 70 71, .div 69 72, .min 48 7, .sub 19 5, .sub 75 2, .sub 5 13, .mul 6 8, .sub 5 78, .sub 0 4, .sub 9 4, .add 4 8, 
    .sub 82 38, .sub 7 42, .mul 48 59, .sub 57 85, .mul 48 73, .sub 57 87, .mul 48 65, .sub 57 89, .sub 58 89, .add 0 66, .mul 74 92, 
    .sub 57 93, .add 0 14, .mul 74 95, .sub 58 96, .div 5 9, .mul 11 98, .sub 18 99, .mul 0 100, .div 101 16, .mul 8 102, .add 0 103, 
    .sub 18 61, .mul 11 105, .mul 16 36, .div 106 107, .add 10 30, .add 0 11, .mul 98 110, .sub 109 111, .mul 3 102, .add 112 113, 
    .mul 44 104, .sub 114 115, .sub 7 116, .mul 3 108, .sub 118 0, .mul 3 104, .sub 120 42, .sub 7 48]
  rows := [{ reg := 76 }, { reg := 77 }, { reg := 79 }, { reg := 80 }, { reg := 81 }, { reg := 35 }, { reg := 83 }]
  alts := [[{ reg := 84 }],
    [{ reg := 86, guard := some 48 }, { reg := 88, guard := some 48 }, { reg := 90, guard := some 48 }, { reg := 91, guard := some 48 }, { reg := 94 }, { reg := 97 }],
    [{ reg := 117 }],
    [{ reg := 119 }],
    [{ reg := 121 }],
    [{ reg := 122 }]]
  clauses := [[0, 1], [2, 3, 4, 5]]

/-- Case B. The registers `0, 1, 2, 3, 4` are `q, r, ta, d, e`. -/
def sysB : Sys where
  nv := 5
  gates := [.const 1, .const 2, .const 0, .mul 1 2, .sub 5 8, .add 2 9, .mul 1 10, .mul 3 11, .div 12 9, .sub 5 1, .mul 1 9, .add 0 15, 
    .mul 0 14, .add 1 17, .add 0 13, .add 8 12, .add 4 20, .mul 8 19, .div 22 21, .sub 0 23, .mul 11 24, .mul 4 18, .mul 0 25, 
    .add 26 27, .div 28 16, .min 4 29, .mul 0 4, .mul 11 13, .sub 31 32, .mul 8 30, .sub 33 34, .add 4 11, .mul 1 36, .mul 0 9, 
    .add 12 38, .add 36 39, .mul 24 40, .sub 41 34, .div 35 42, .div 9 10, .mul 8 44, .sub 5 43, .mul 3 46, .sub 47 45, .min 9 3, 
    .sub 9 49, .add 11 37, .add 35 51, .div 35 52, .mul 1 50, .mul 53 54, .sub 3 24, .add 55 56, .add 54 56, .div 29 36, .mul 13 18, 
    .mul 0 24, .mul 0 61, .add 60 62, .mul 16 19, .div 63 64, .mul 14 53, .mul 11 66, .mul 0 67, .sub 26 68, .mul 4 16, .mul 11 15, 
    .add 70 71, .div 69 72, .min 48 7, .sub 19 5, .sub 75 2, .sub 5 13, .mul 6 8, .sub 5 78, .sub 0 4, .sub 9 4, .sub 38 8, 
    .sub 82 4, .mul 1 19, .add 1 9, .div 11 0, .add 85 86, .div 84 87, .sub 0 88, .mul 8 26, .div 90 16, .sub 33 91, .mul 40 89, 
    .sub 93 91, .div 92 94, .sub 5 95, .mul 3 96, .sub 97 45, .sub 3 89, .add 51 92, .div 92 100, .mul 54 101, .add 99 102, 
    .add 54 99, .mul 0 89, .mul 0 105, .add 60 106, .div 107 64, .min 98 7, .sub 7 94, .sub 7 42, .mul 98 108, .sub 104 112, 
    .sub 103 112, .mul 14 101, .add 0 115, .mul 109 116, .sub 103 117, .add 0 14, .mul 109 119, .sub 104 120, .mul 48 59, 
    .sub 57 122, .mul 48 73, .sub 57 124, .mul 48 65, .sub 57 126, .sub 58 126, .add 0 66, .mul 74 129, .sub 57 130, .mul 74 119, 
    .sub 58 132, .div 19 21, .mul 11 134, .sub 18 135, .mul 0 136, .div 137 16, .mul 8 138, .add 0 139, .sub 18 61, .mul 11 141, 
    .mul 16 36, .div 142 143, .add 10 30, .add 0 11, .mul 134 146, .sub 145 147, .mul 3 138, .add 148 149, .mul 44 140, .sub 150 151, 
    .sub 7 152, .mul 3 144, .sub 154 0, .mul 3 140, .sub 156 42, .sub 7 48]
  rows := [{ reg := 76 }, { reg := 77 }, { reg := 79 }, { reg := 80 }, { reg := 81 }, { reg := 35 }, { reg := 83 }, { reg := 92 }]
  alts := [[{ reg := 110 }],
    [{ reg := 111 }, { reg := 113, guard := some 98 }, { reg := 114, guard := some 98 }, { reg := 118 }, { reg := 121 }],
    [{ reg := 123, guard := some 48 }, { reg := 125, guard := some 48 }, { reg := 127, guard := some 48 }, { reg := 128, guard := some 48 }, { reg := 131 }, { reg := 133 }, { reg := 113, guard := some 98 }, { reg := 114, guard := some 98 }, { reg := 118 }, { reg := 121 }],
    [{ reg := 153 }],
    [{ reg := 155 }],
    [{ reg := 157 }],
    [{ reg := 158 }]]
  clauses := [[0, 1, 2], [3, 4, 5, 6]]


end MinimalityExtra.TricappedCapFive
