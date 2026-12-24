-- Generated; do not edit by hand.
module

public meta import Minimality.SAT.Data
public import MathlibSubset
public import Minimality.Type21SAT.Shape

@[expose] public section

/-!
Core A of type 21: untrusted data, every row is checked in Lean.

Names: terms of `V` in the prefix notation of `prefix_terms%` (Minimality/SAT/Data.lean); variable `i` of a row is name `i`,
counted from 1.  Rows: one number per clause, as `Minimality.SATRow.decRow` reads it: 16 bit digits, low digit first: family + 1,
the number of parameters, the parameters, and a code for each literal, `2 i + (1 if negated)`.
-/

set_option maxRecDepth 100000

open Minimality.SignSAT
attribute [local instance] Minimality.H21.SAT.shape
namespace Minimality.H21.SAT
open Minimality.H29.SAT

/-- Names, chunk 0. -/
def namesA0 : List V := prefix_terms% V V "
fv 1 2 6 ng fv 1 2 6 fv 2 3 4 ng fv 2 3 4 fv 3 2 5 ng fv 3 2 5 fv 3 2 3 ng fv 3 2 3 fv 6 0 5 ng fv 6 0 5 fv 7 0 6 ng
fv 7 0 6 fv 4 2 6 ng fv 4 2 6 fv 0 2 3 ng fv 0 2 3 fv 0 2 5 ng fv 0 2 5 fv 0 2 6 ng fv 0 2 6 fv 1 2 3 ng fv 1 2 3 fv 1
3 4 ng fv 1 3 4 fv 1 4 6 ng fv 1 4 6 fv 6 0 1 ng fv 6 0 1 fv 7 0 1 ng fv 7 0 1 fv 2 1 3 ng fv 2 1 3 fv 2 1 4 ng fv 2 1
4 br 0 3 4 5 ng br 0 3 4 5 fv 3 1 3 ng fv 3 1 3 fv 3 1 5 ng fv 3 1 5 fv 3 3 5 ng fv 3 3 5 fv 5 0 4 ng fv 5 0 4 fv 7 0
4 ng fv 7 0 4 fv 4 0 5 ng fv 4 0 5 fv 4 0 6 ng fv 4 0 6 fv 5 0 6 ng fv 5 0 6 fv 4 2 5 ng fv 4 2 5 fv 5 2 6 ng fv 5 2 6
fv 5 4 6 ng fv 5 4 6 fv 7 1 4 ng fv 7 1 4 fv 6 1 5 ng fv 6 1 5 nv 0 2 5 ng nv 0 2 5 nv 0 5 6 ng nv 0 5 6 nv 1 3 4 ng
nv 1 3 4 nv 1 3 7 ng nv 1 3 7 nv 1 4 7 ng nv 1 4 7 nv 3 4 7 ng nv 3 4 7 tp 0 3 tq 0 3 tp 0 4 tq 0 4 tp 0 5 tq 0 7 tq 0
8 tp 0 9 tq 0 9 tp 0 11 tq 0 11 tp 0 12 tq 0 12 tp 0 13 tq 0 13 tp 0 14 tq 0 14 tp 0 15 tq 0 15 tq 0 16 tq 0 18 tp 0
21 tq 0 21 tp 0 23 tq 0 25 tp 0 26 tq 0 26 tq 0 30 tp 0 31 tq 0 31 tp 0 34 tq 0 34 tq 0 35 tp 1 3 tp 1 4 tp 1 5 tq 1 7
tp 1 8 tq 1 9 tp 1 11 tq 1 11 tp 1 13 tq 1 13 tq 1 14 tq 1 15 tp 1 21 tq 1 21 tp 1 23 tp 1 25 tp 1 26 tp 1 27 tp 1 30
tq 1 31 tp 2 4 tp 2 8 tq 2 9 tp 2 11 tq 2 14 tq 2 15 tp 2 21 tq 2 21 tp 2 26 tq 2 31 tq 2 35 tp 3 4 tq 3 4 tp 3 5 tq 3
5 tp 3 6 tq 3 6 tp 3 7 tq 3 7 tp 3 8 tp 3 9 tq 3 9 tp 3 11 tq 3 11 tp 3 12 tq 3 12 tp 3 13 tq 3 13 tp 3 14 tq 3 14 tp
3 15 tq 3 15 tp 3 17 tq 3 17 tp 3 19 tq 3 19 tp 3 20 tq 3 20 tp 3 21 tq 3 21 tp 3 23 tq 3 23 tp 3 25 tq 3 25 tp 3 26
tq 3 26 tq 3 27 tq 3 28 tp 3 29 tp 3 30 tq 3 30 tp 3 31 tq 3 31 tq 3 34 tq 3 35 tp 4 5 tq 4 5 tq 4 6 tp 4 7 tq 4 7 tp
4 8 tq 4 8 tp 4 9 tq 4 9 tp 4 10 tq 4 10 tp 4 11 tq 4 11 tp 4 12 tq 4 12 tp 4 13 tq 4 13 tp 4 14"

/-- Names, chunk 1. -/
def namesA1 : List V := prefix_terms% V V "
tq 4 14 tp 4 15 tq 4 15 tp 4 16 tq 4 17 tp 4 18 tp 4 19 tq 4 19 tq 4 20 tp 4 21 tq 4 21 tp 4 23 tp 4 25 tq 4 25 tp 4
26 tq 4 26 tp 4 27 tp 4 28 tq 4 28 tp 4 30 tq 4 30 tq 4 31 tp 4 32 tq 4 32 tp 4 33 tp 4 34 tp 4 35 tp 5 6 tp 5 7 tq 5
7 tp 5 8 tq 5 8 tp 5 9 tq 5 9 tp 5 10 tp 5 11 tq 5 11 tq 5 12 tp 5 13 tq 5 13 tp 5 14 tq 5 14 tp 5 15 tq 5 15 tp 5 16
tq 5 16 tp 5 17 tq 5 17 tp 5 19 tq 5 19 tp 5 20 tq 5 20 tp 5 21 tq 5 21 tp 5 23 tq 5 23 tp 5 25 tq 5 25 tp 5 26 tq 5
26 tq 5 27 tp 5 28 tp 5 29 tp 5 30 tq 5 30 tp 5 31 tq 5 31 tq 5 33 tp 5 34 tq 5 34 tp 5 35 tq 5 35 tq 6 11 tq 6 13 tq
6 14 tp 6 15 tp 6 21 tp 7 8 tp 7 9 tq 7 9 tp 7 13 tq 7 13 tp 7 14 tq 7 14 tp 7 15 tq 7 15 tp 7 16 tq 7 16 tp 7 17 tq 7
17 tq 7 18 tp 7 19 tq 7 19 tp 7 20 tq 7 20 tp 7 21 tq 7 21 tq 7 23 tp 7 25 tp 7 26 tq 7 26 tp 7 30 tq 7 30 tq 7 31 tp
7 34 tp 7 35 tq 7 35 tp 8 9 tq 8 9 tp 8 11 tq 8 11 tq 8 12 tp 8 13 tq 8 13 tp 8 14 tq 8 14 tp 8 15 tq 8 15 tp 8 16 tq
8 16 tp 8 19 tp 8 20 tp 8 23 tq 8 23 tp 8 26 tq 8 26 tp 8 30 tq 8 30 tp 8 31 tq 8 31 tp 8 33 tp 9 11 tq 9 11 tq 9 12
tp 9 13 tp 9 14 tq 9 14 tp 9 15 tq 9 15 tp 9 16 tq 9 16 tp 9 17 tp 9 19 tq 9 20 tq 9 21 tq 9 23 tp 9 26 tq 9 26 tq 9
30 tq 9 31 tq 9 33 tp 9 35 tq 10 11 tq 10 13 tp 10 14 tq 10 14 tp 10 30 tq 10 31 tp 10 35 tp 11 12 tq 11 12 tp 11 13
tq 11 13 tp 11 14 tq 11 14 tp 11 15 tq 11 15 tp 11 16 tq 11 16 tq 11 17 tp 11 19 tq 11 19 tp 11 20 tq 11 20 tp 11 21
tq 11 21 tp 11 23 tp 11 25 tp 11 26 tq 11 28 tp 11 29 tq 11 29 tq 11 30 tq 11 31 tp 11 33 tq 11 33 tq 11 35 tp 12 13
tp 12 14 tp 12 15 tq 12 16 tq 12 19 tp 12 21 tp 12 23 tq 12 23 tq 12 26 tq 12 28 tq 12 29 tq 12 30 tp 12 31"

/-- Names, chunk 2. -/
def namesA2 : List V := prefix_terms% V V "
tq 12 31 tp 12 33 tp 13 14 tq 13 14 tp 13 15 tq 13 15 tp 13 16 tp 13 17 tq 13 17 tp 13 18 tp 13 19 tq 13 19 tq 13 20
tp 13 21 tq 13 21 tp 13 23 tq 13 23 tq 13 25 tp 13 26 tq 13 27 tp 13 29 tp 13 30 tp 13 31 tp 13 33 tq 13 33 tp 14 15
tq 14 15 tp 14 16 tq 14 16 tp 14 17 tq 14 18 tp 14 19 tq 14 19 tp 14 20 tq 14 20 tp 14 21 tq 14 21 tp 14 23 tq 14 23
tp 14 25 tq 14 25 tp 14 26 tq 14 26 tq 14 27 tp 14 28 tq 14 28 tp 14 29 tq 14 29 tp 14 30 tq 14 30 tp 14 31 tq 14 31
tp 14 33 tq 14 33 tq 14 34 tp 14 35 tq 14 35 tp 15 16 tp 15 17 tq 15 18 tp 15 19 tq 15 19 tp 15 20 tp 15 21 tq 15 21
tp 15 23 tq 15 23 tp 15 25 tq 15 25 tp 15 26 tq 15 27 tp 15 28 tq 15 29 tp 15 30 tq 15 30 tp 15 31 tq 15 31 tp 15 32
tq 15 32 tp 15 33 tq 15 33 tq 15 34 tp 15 35 tq 15 35 tp 16 19 tq 16 19 tp 16 21 tq 16 21 tq 16 23 tq 16 26 tq 16 28
tp 16 29 tp 16 30 tq 16 30 tq 16 33 tq 16 34 tp 16 35 tp 17 21 tq 17 25 tq 17 26 tq 17 29 tq 17 30 tp 17 33 tp 17 35
tq 17 35 tq 18 23 tp 18 26 tp 18 30 tq 18 30 tq 19 20 tp 19 23 tq 19 23 tp 19 25 tq 19 25 tp 19 26 tp 19 27 tp 19 28
tp 19 29 tq 19 29 tp 19 30 tq 19 30 tp 19 31 tq 19 31 tq 19 33 tp 19 35 tp 20 21 tq 20 23 tq 20 26 tq 20 27 tp 20 30
tq 20 30 tq 20 31 tp 20 33 tq 20 34 tq 20 35 tp 21 26 tp 23 26 tq 25 26 tp 26 34 tp 35 35 tpv 0 3 0 tpv 0 67 64 tpv 0
131 128 tpv 0 195 192 tpv 3 9 0 tpv 3 137 128 tpv 3 169 160 tpv 4 6 0 tpv 4 22 16 tpv 4 70 0 tpv 4 70 64 tpv 5 12 0
tpv 5 12 8 tpv 5 28 0 tpv 5 28 8 tpv 5 28 16 tpv 5 44 8 tpv 5 44 32 tpv 5 60 48 tpv 5 140 0 tpv 5 140 8 tpv 5 140 128
tpv 5 156 8 tpv 5 156 16 tpv 7 48 0 tpv 7 52 48 tpv 7 56 48 tpv 8 17 0 tpv 8 145 128 tpv 9 34 0 tpv 9 42 8 tpv 9 98 64
tpv 9 106 72 tpv 11 192 0 tpv 11 192 128 tpv 11 193 192 tpv 11 194 0 tpv 11 194 192 tpv 11 200 0 tpv 11 200 192 tpv 11
200 128 tpv 11 202 200 tpv 13 132 0 tpv 13 133 132 tpv 13 140 128 tpv 13 148 16 tpv 14 68 0 tpv 14 68 64 tpv 14 69 68
tpv 14 70 0 tpv 14 70 68 tpv 14 70 64 tpv 14 84 0 tpv 14 84 80 tpv 14 84 16 tpv 14 86 80 tpv 14 100 32 tpv 15 80 0 tpv
15 82 80 tpv 15 84 80"

/-- Names, chunk 3. -/
def namesA3 : List V := prefix_terms% V V "
tpv 21 5 0 tpv 21 5 4 tpv 21 21 4 tpv 21 37 32 tpv 21 133 132 tpv 21 133 128 tpv 21 149 132 tpv 23 65 0 tpv 23 65 64
tpv 23 67 64 tpv 23 97 32 tpv 23 193 192 tpv 23 193 128 tpv 23 195 192 tpv 25 10 0 tpv 25 10 8 tpv 25 26 16 tpv 25 42
8 tpv 25 138 128 tpv 26 18 0 tpv 26 18 16 tpv 26 26 8 tpv 26 82 80 tpv 26 146 128 tpv 27 66 64 tpv 28 130 0 tpv 28 130
128 tpv 28 131 128 tpv 28 138 8 tpv 29 20 0 tpv 29 20 16 tpv 29 148 0 tpv 30 36 0 tpv 30 36 32 tpv 30 37 36 tpv 30 44
8 tpv 30 44 32 tpv 30 52 48 tpv 31 24 0 tpv 31 24 16 tpv 31 26 24 tpv 31 56 48 tpv 31 152 144 tpv 31 152 16 tpv 31 152
128 tpv 32 40 32 tpv 33 136 0 tpv 33 136 128 tpv 33 137 128 tpv 33 168 160 tpv 34 144 0 tpv 34 144 128 tpv 34 145 128
tpv 34 148 16 tpv 34 152 128 tpv 35 96 0 tpv 35 96 64 tpv 35 97 96 tpv 35 98 64 tpv 35 104 96 tpv 35 104 32 yv 0 1 3 4
2 yv 0 4 2 1 3 yv 0 1 3 4 5 yv 0 4 5 1 3 yv 0 1 2 4 5 yv 0 4 5 1 2 yv 0 1 2 3 5 yv 0 3 5 1 2 yv 0 4 2 3 5 yv 0 3 5 4 2
yv 0 0 3 4 2 yv 0 4 2 0 3 yv 0 0 3 4 5 yv 0 4 5 0 3 yv 0 0 2 4 5 yv 0 4 5 0 2 yv 0 0 2 3 5 yv 0 3 5 0 2 yv 0 4 2 3 5
yv 0 3 5 4 2 yv 0 1 3 4 5 yv 0 4 5 1 3 yv 0 0 3 4 5 yv 0 4 5 0 3 yv 3 1 6 4 2 yv 3 4 2 1 6 yv 3 1 6 4 5 yv 3 4 5 1 6
yv 3 1 2 4 5 yv 3 4 5 1 2 yv 3 1 2 6 5 yv 3 6 5 1 2 yv 3 4 2 6 5 yv 3 6 5 4 2 yv 3 0 5 1 2 yv 3 1 2 0 5 yv 3 0 5 1 6
yv 3 1 6 0 5 yv 3 0 2 1 6 yv 3 1 6 0 2 yv 3 0 2 5 6 yv 3 5 6 0 2 yv 3 1 2 5 6 yv 3 5 6 1 2 yv 3 1 6 4 2 yv 3 4 2 1 6
yv 3 1 6 4 3 yv 3 4 3 1 6 yv 3 1 2 4 3 yv 3 4 3 1 2 yv 3 1 2 6 3 yv 3 6 3 1 2 yv 3 4 2 6 3 yv 3 6 3 4 2 yv 3 0 3 1 2
yv 3 1 2 0 3 yv 3 0 3 1 6 yv 3 1 6 0 3 yv 3 0 2 1 6 yv 3 1 6 0 2 yv 3 0 2 3 6 yv 3 3 6 0 2 yv 3 1 2 3 6 yv 3 3 6 1 2
yv 4 1 6 4 2 yv 4 4 2 1 6 yv 4 1 6 4 5 yv 4 4 5 1 6 yv 4 1 2 4 5 yv 4 4 5 1 2 yv 4 1 2 6 5 yv 4 6 5 1 2 yv 4 4 2 6 5
yv 4 6 5 4 2 yv 4 0 4 1 6 yv 4 1 6 0 4 yv 4 1 2 5 6 yv 4 5 6 1 2 yv 4 1 2 5 4 yv 4 5 4 1 2 yv 4 1 2 5 3 yv 4 5 3 1 2
yv 4 1 6 5 4 yv 4 5 4 1 6 yv 4 1 6 5 3 yv 4 5 3 1 6 yv 4 1 4 5 3 yv 4 5 3 1 4 yv 4 1 6 2 4 yv 4 2 4 1 6 yv 4 1 6 2 3
yv 4 2 3 1 6 yv 4 1 4 2 3 yv 4 2 3 1 4 yv 4 1 4 6 3 yv 4 6 3 1 4 yv 4 5 6 2 4 yv 4 2 4 5 6 yv 4 5 6 2 3 yv 4 2 3 5 6
yv 4 5 4 2 3 yv 4 2 3 5 4 yv 4 5 4 6 3 yv 4 6 3 5 4 yv 4 2 4 6 3 yv 4 6 3 2 4 yv 4 0 3 1 4 yv 4 1 4 0 3 yv 4 0 3 1 6
yv 4 1 6 0 3 yv 4 0 4 1 6 yv 4 1 6 0 4 yv 4 0 4 3 6 yv 4 3 6 0 4 yv 4 1 4 3 6 yv 4 3 6 1 4 yv 4 1 3 4 2 yv 4 4 2 1 3
yv 4 1 3 4 5 yv 4 4 5 1 3 yv 4 1 2 4 5 yv 4 4 5 1 2 yv 4 1 2 3 5 yv 4 3 5 1 2 yv 4 4 2 3 5 yv 4 3 5 4 2 yv 4 0 4 1 3
yv 4 1 3 0 4 yv 4 0 4 1 2 yv 4 1 2 0 4 yv 4 0 4 1 6 yv 4 1 6 0 4 yv 4 0 3 1 2 yv 4 1 2 0 3 yv 4 0 3 1 6 yv 4 1 6 0 3
yv 4 0 2 1 6 yv 4 1 6 0 2 yv 4 0 3 4 2"

/-- Names, chunk 4. -/
def namesA4 : List V := prefix_terms% V V "
yv 4 4 2 0 3 yv 4 0 3 4 6 yv 4 4 6 0 3 yv 4 0 2 4 6 yv 4 4 6 0 2 yv 4 0 2 3 6 yv 4 3 6 0 2 yv 4 1 3 4 2 yv 4 4 2 1 3
yv 4 1 3 4 6 yv 4 4 6 1 3 yv 4 1 2 4 6 yv 4 4 6 1 2 yv 4 1 2 3 6 yv 4 3 6 1 2 yv 4 4 2 3 6 yv 4 3 6 4 2 yv 4 1 2 5 3
yv 4 5 3 1 2 yv 4 0 3 1 2 yv 4 1 2 0 3 yv 4 0 3 1 6 yv 4 1 6 0 3 yv 4 0 2 1 6 yv 4 1 6 0 2 yv 4 0 2 3 6 yv 4 3 6 0 2
yv 4 1 2 3 6 yv 4 3 6 1 2 yv 5 1 6 4 2 yv 5 4 2 1 6 yv 5 1 6 4 5 yv 5 4 5 1 6 yv 5 1 2 4 5 yv 5 4 5 1 2 yv 5 1 2 6 5
yv 5 6 5 1 2 yv 5 4 2 6 5 yv 5 6 5 4 2 yv 5 1 6 4 0 yv 5 4 0 1 6 yv 5 1 6 4 5 yv 5 4 5 1 6 yv 5 1 0 4 5 yv 5 4 5 1 0
yv 5 1 0 6 5 yv 5 6 5 1 0 yv 5 4 0 6 5 yv 5 6 5 4 0 yv 5 0 1 4 5 yv 5 4 5 0 1 yv 5 1 2 5 6 yv 5 5 6 1 2 yv 5 1 2 5 4
yv 5 5 4 1 2 yv 5 1 2 5 3 yv 5 5 3 1 2 yv 5 1 6 5 4 yv 5 5 4 1 6 yv 5 1 6 5 3 yv 5 5 3 1 6 yv 5 1 4 5 3 yv 5 5 3 1 4
yv 5 1 6 2 4 yv 5 2 4 1 6 yv 5 1 6 2 3 yv 5 2 3 1 6 yv 5 1 4 2 3 yv 5 2 3 1 4 yv 5 1 4 6 3 yv 5 6 3 1 4 yv 5 5 6 2 4
yv 5 2 4 5 6 yv 5 5 6 2 3 yv 5 2 3 5 6 yv 5 5 4 2 3 yv 5 2 3 5 4 yv 5 5 4 6 3 yv 5 6 3 5 4 yv 5 2 4 6 3 yv 5 6 3 2 4
yv 5 2 4 6 3 yv 5 6 3 2 4 yv 5 2 4 6 5 yv 5 6 5 2 4 yv 5 2 3 6 5 yv 5 6 5 2 3 yv 5 2 3 4 5 yv 5 4 5 2 3 yv 5 6 3 4 5
yv 5 4 5 6 3 yv 5 0 3 5 4 yv 5 5 4 0 3 yv 5 0 3 5 6 yv 5 5 6 0 3 yv 5 0 4 5 6 yv 5 5 6 0 4 yv 5 0 4 3 6 yv 5 3 6 0 4
yv 5 5 4 3 6 yv 5 3 6 5 4 yv 5 0 3 4 5 yv 5 4 5 0 3 yv 5 1 6 4 2 yv 5 4 2 1 6 yv 5 1 6 4 3 yv 5 4 3 1 6 yv 5 1 2 4 3
yv 5 4 3 1 2 yv 5 1 2 6 3 yv 5 6 3 1 2 yv 5 4 2 6 3 yv 5 6 3 4 2 yv 5 2 4 6 3 yv 5 6 3 2 4 yv 5 0 3 4 2 yv 5 4 2 0 3
yv 5 0 3 4 6 yv 5 4 6 0 3 yv 5 0 2 4 6 yv 5 4 6 0 2 yv 5 0 2 3 6 yv 5 3 6 0 2 yv 5 4 2 3 6 yv 5 3 6 4 2 yv 7 0 3 4 5
yv 7 4 5 0 3 yv 7 0 1 4 5 yv 7 4 5 0 1 yv 7 1 6 4 0 yv 7 4 0 1 6 yv 7 1 6 4 5 yv 7 4 5 1 6 yv 7 1 0 4 5 yv 7 4 5 1 0
yv 7 1 0 6 5 yv 7 6 5 1 0 yv 7 4 0 6 5 yv 7 6 5 4 0 yv 7 2 4 6 3 yv 7 6 3 2 4 yv 7 2 4 6 5 yv 7 6 5 2 4 yv 7 2 3 6 5
yv 7 6 5 2 3 yv 7 2 3 4 5 yv 7 4 5 2 3 yv 7 6 3 4 5 yv 7 4 5 6 3 yv 8 0 3 4 5 yv 8 4 5 0 3 yv 8 0 3 1 5 yv 8 1 5 0 3
yv 8 0 3 1 2 yv 8 1 2 0 3 yv 8 0 3 1 5 yv 8 1 5 0 3 yv 8 0 2 1 5 yv 8 1 5 0 2 yv 8 0 2 3 5 yv 8 3 5 0 2 yv 8 1 2 3 5
yv 8 3 5 1 2 yv 9 0 3 4 5 yv 9 4 5 0 3 yv 9 0 3 1 4 yv 9 1 4 0 3 yv 9 0 3 5 4 yv 9 5 4 0 3 yv 9 0 3 5 6 yv 9 5 6 0 3
yv 9 0 4 5 6 yv 9 5 6 0 4 yv 9 0 4 3 6 yv 9 3 6 0 4 yv 9 5 4 3 6 yv 9 3 6 5 4 yv 9 0 3 1 4 yv 9 1 4 0 3 yv 9 0 3 1 6
yv 9 1 6 0 3 yv 9 0 4 1 6 yv 9 1 6 0 4 yv 9 0 4 3 6 yv 9 3 6 0 4 yv 9 1 4 3 6 yv 9 3 6 1 4 yv 11 0 3 5 4 yv 11 5 4 0 3
yv 11 0 3 5 6 yv 11 5 6 0 3 yv 11 0 4 5 6 yv 11 5 6 0 4 yv 11 0 4 3 6 yv 11 3 6 0 4 yv 11 5 4 3 6 yv 11 3 6 5 4 yv 11
0 3 5 2 yv 11 5 2 0 3 yv 11 0 3 5 6"

/-- Names, chunk 5. -/
def namesA5 : List V := prefix_terms% V V "
yv 11 5 6 0 3 yv 11 0 2 5 6 yv 11 5 6 0 2 yv 11 0 2 3 6 yv 11 3 6 0 2 yv 11 5 2 3 6 yv 11 3 6 5 2 yv 11 0 2 5 6 yv 11
5 6 0 2 yv 11 0 5 1 2 yv 11 1 2 0 5 yv 11 0 5 1 6 yv 11 1 6 0 5 yv 11 0 2 1 6 yv 11 1 6 0 2 yv 11 0 2 5 6 yv 11 5 6 0
2 yv 11 1 2 5 6 yv 11 5 6 1 2 yv 11 0 3 4 5 yv 11 4 5 0 3 yv 11 0 6 4 2 yv 11 4 2 0 6 yv 11 0 6 4 5 yv 11 4 5 0 6 yv
11 0 2 4 5 yv 11 4 5 0 2 yv 11 0 2 6 5 yv 11 6 5 0 2 yv 11 4 2 6 5 yv 11 6 5 4 2 yv 11 1 3 4 5 yv 11 4 5 1 3 yv 11 1 6
4 2 yv 11 4 2 1 6 yv 11 1 6 4 5 yv 11 4 5 1 6 yv 11 1 2 4 5 yv 11 4 5 1 2 yv 11 1 2 6 5 yv 11 6 5 1 2 yv 11 4 2 6 5 yv
11 6 5 4 2 yv 13 2 4 6 3 yv 13 6 3 2 4 yv 13 2 4 6 5 yv 13 6 5 2 4 yv 13 2 3 6 5 yv 13 6 5 2 3 yv 13 2 3 4 5 yv 13 4 5
2 3 yv 13 6 3 4 5 yv 13 4 5 6 3 yv 13 2 4 6 3 yv 13 6 3 2 4 yv 13 0 3 4 5 yv 13 4 5 0 3 yv 13 0 3 4 2 yv 13 4 2 0 3 yv
13 0 3 4 6 yv 13 4 6 0 3 yv 13 0 2 4 6 yv 13 4 6 0 2 yv 13 0 2 3 6 yv 13 3 6 0 2 yv 13 4 2 3 6 yv 13 3 6 4 2 yv 13 0 4
1 3 yv 13 1 3 0 4 yv 13 0 4 1 2 yv 13 1 2 0 4 yv 13 0 4 1 6 yv 13 1 6 0 4 yv 13 0 3 1 2 yv 13 1 2 0 3 yv 13 0 3 1 6 yv
13 1 6 0 3 yv 13 0 2 1 6 yv 13 1 6 0 2 yv 13 0 3 4 2 yv 13 4 2 0 3 yv 13 0 3 4 6 yv 13 4 6 0 3 yv 13 0 2 4 6 yv 13 4 6
0 2 yv 13 0 2 3 6 yv 13 3 6 0 2 yv 13 1 3 4 2 yv 13 4 2 1 3 yv 13 1 3 4 6 yv 13 4 6 1 3 yv 13 1 2 4 6 yv 13 4 6 1 2 yv
13 1 2 3 6 yv 13 3 6 1 2 yv 13 4 2 3 6 yv 13 3 6 4 2 yv 13 1 6 4 0 yv 13 4 0 1 6 yv 13 1 6 4 5 yv 13 4 5 1 6 yv 13 1 6
4 3 yv 13 4 3 1 6 yv 13 1 0 4 5 yv 13 4 5 1 0 yv 13 1 0 4 3 yv 13 4 3 1 0 yv 13 1 5 4 3 yv 13 4 3 1 5 yv 13 1 0 6 5 yv
13 6 5 1 0 yv 13 1 0 6 3 yv 13 6 3 1 0 yv 13 1 5 6 3 yv 13 6 3 1 5 yv 13 1 5 0 3 yv 13 0 3 1 5 yv 13 4 0 6 5 yv 13 6 5
4 0 yv 13 4 0 6 3 yv 13 6 3 4 0 yv 13 4 5 6 3 yv 13 6 3 4 5 yv 13 4 5 0 3 yv 13 0 3 4 5 yv 13 6 5 0 3 yv 13 0 3 6 5 yv
13 1 6 4 2 yv 13 4 2 1 6 yv 13 1 6 4 3 yv 13 4 3 1 6 yv 13 1 2 4 3 yv 13 4 3 1 2 yv 13 1 2 6 3 yv 13 6 3 1 2 yv 13 4 2
6 3 yv 13 6 3 4 2 yv 13 0 3 1 5 yv 13 1 5 0 3 yv 14 0 3 5 4 yv 14 5 4 0 3 yv 14 0 3 5 6 yv 14 5 6 0 3 yv 14 0 4 5 6 yv
14 5 6 0 4 yv 14 0 4 3 6 yv 14 3 6 0 4 yv 14 5 4 3 6 yv 14 3 6 5 4 yv 14 1 2 5 3 yv 14 5 3 1 2 yv 14 0 3 1 4 yv 14 1 4
0 3 yv 14 0 3 1 6 yv 14 1 6 0 3 yv 14 0 4 1 6 yv 14 1 6 0 4 yv 14 0 4 3 6 yv 14 3 6 0 4 yv 14 1 4 3 6 yv 14 3 6 1 4 yv
14 0 3 1 2 yv 14 1 2 0 3 yv 14 0 3 1 6 yv 14 1 6 0 3 yv 14 0 2 1 6 yv 14 1 6 0 2 yv 14 0 2 3 6 yv 14 3 6 0 2 yv 14 1 2
3 6 yv 14 3 6 1 2 yv 14 0 3 1 2 yv 14 1 2 0 3 yv 14 0 3 1 5 yv 14 1 5 0 3 yv 14 0 2 1 5 yv 14 1 5 0 2 yv 14 0 2 3 5 yv
14 3 5 0 2 yv 14 1 2 3 5 yv 14 3 5 1 2 yv 14 1 6 4 0 yv 14 4 0 1 6 yv 14 1 6 4 5 yv 14 4 5 1 6 yv 14 1 0 4 5 yv 14 4 5
1 0 yv 14 1 0 6 5 yv 14 6 5 1 0 yv 14 4 0 6 5 yv 14 6 5 4 0 yv 14 1 6 4 2 yv 14 4 2 1 6 yv 14 1 6 4 5 yv 14 4 5 1 6 yv
14 1 2 4 5 yv 14 4 5 1 2 yv 14 1 2 6 5 yv 14 6 5 1 2 yv 14 4 2 6 5"

/-- Names, chunk 6. -/
def namesA6 : List V := prefix_terms% V V "
yv 14 6 5 4 2 yv 14 1 3 4 2 yv 14 4 2 1 3 yv 14 1 3 4 5 yv 14 4 5 1 3 yv 14 1 2 4 5 yv 14 4 5 1 2 yv 14 1 2 3 5 yv 14
3 5 1 2 yv 14 4 2 3 5 yv 14 3 5 4 2 yv 14 0 4 1 6 yv 14 1 6 0 4 yv 14 0 4 1 3 yv 14 1 3 0 4 yv 14 0 4 1 2 yv 14 1 2 0
4 yv 14 0 4 1 6 yv 14 1 6 0 4 yv 14 0 3 1 2 yv 14 1 2 0 3 yv 14 0 3 1 6 yv 14 1 6 0 3 yv 14 0 2 1 6 yv 14 1 6 0 2 yv
14 0 3 4 2 yv 14 4 2 0 3 yv 14 0 3 4 6 yv 14 4 6 0 3 yv 14 0 2 4 6 yv 14 4 6 0 2 yv 14 0 2 3 6 yv 14 3 6 0 2 yv 14 1 3
4 2 yv 14 4 2 1 3 yv 14 1 3 4 6 yv 14 4 6 1 3 yv 14 1 2 4 6 yv 14 4 6 1 2 yv 14 1 2 3 6 yv 14 3 6 1 2 yv 14 4 2 3 6 yv
14 3 6 4 2 yv 14 0 3 4 2 yv 14 4 2 0 3 yv 14 0 3 4 5 yv 14 4 5 0 3 yv 14 0 2 4 5 yv 14 4 5 0 2 yv 14 0 2 3 5 yv 14 3 5
0 2 yv 14 4 2 3 5 yv 14 3 5 4 2 yv 15 1 6 4 2 yv 15 4 2 1 6 yv 15 1 6 4 5 yv 15 4 5 1 6 yv 15 1 2 4 5 yv 15 4 5 1 2 yv
15 1 2 6 5 yv 15 6 5 1 2 yv 15 4 2 6 5 yv 15 6 5 4 2 yv 15 1 2 5 3 yv 15 5 3 1 2 yv 15 0 4 1 6 yv 15 1 6 0 4 yv 15 0 4
1 2 yv 15 1 2 0 4 yv 15 0 4 1 5 yv 15 1 5 0 4 yv 15 0 6 1 2 yv 15 1 2 0 6 yv 15 0 6 1 5 yv 15 1 5 0 6 yv 15 0 2 1 5 yv
15 1 5 0 2 yv 15 0 6 4 2 yv 15 4 2 0 6 yv 15 0 6 4 5 yv 15 4 5 0 6 yv 15 0 2 4 5 yv 15 4 5 0 2 yv 15 0 2 6 5 yv 15 6 5
0 2 yv 15 1 6 4 2 yv 15 4 2 1 6 yv 15 1 6 4 5 yv 15 4 5 1 6 yv 15 1 2 4 5 yv 15 4 5 1 2 yv 15 1 2 6 5 yv 15 6 5 1 2 yv
15 4 2 6 5 yv 15 6 5 4 2 yv 15 0 3 1 2 yv 15 1 2 0 3 yv 15 0 3 1 5 yv 15 1 5 0 3 yv 15 0 2 1 5 yv 15 1 5 0 2 yv 15 0 2
3 5 yv 15 3 5 0 2 yv 15 1 2 3 5 yv 15 3 5 1 2 yv 15 1 6 4 0 yv 15 4 0 1 6 yv 15 1 6 4 5 yv 15 4 5 1 6 yv 15 1 0 4 5 yv
15 4 5 1 0 yv 15 1 0 6 5 yv 15 6 5 1 0 yv 15 4 0 6 5 yv 15 6 5 4 0 yv 15 0 1 5 3 yv 15 5 3 0 1 yv 15 0 1 5 2 yv 15 5 2
0 1 yv 15 0 1 5 6 yv 15 5 6 0 1 yv 15 0 3 5 2 yv 15 5 2 0 3 yv 15 0 3 5 6 yv 15 5 6 0 3 yv 15 0 2 5 6 yv 15 5 6 0 2 yv
15 0 3 1 2 yv 15 1 2 0 3 yv 15 0 3 1 6 yv 15 1 6 0 3 yv 15 0 2 1 6 yv 15 1 6 0 2 yv 15 0 2 3 6 yv 15 3 6 0 2 yv 15 5 3
1 2 yv 15 1 2 5 3 yv 15 5 3 1 6 yv 15 1 6 5 3 yv 15 5 2 1 6 yv 15 1 6 5 2 yv 15 5 2 3 6 yv 15 3 6 5 2 yv 15 1 2 3 6 yv
15 3 6 1 2 yv 15 0 4 1 6 yv 15 1 6 0 4 yv 15 0 3 1 2 yv 15 1 2 0 3 yv 15 0 3 1 6 yv 15 1 6 0 3 yv 15 0 2 1 6 yv 15 1 6
0 2 yv 15 0 2 3 6 yv 15 3 6 0 2 yv 15 1 2 3 6 yv 15 3 6 1 2 yv 21 0 3 1 2 yv 21 1 2 0 3 yv 21 0 3 1 6 yv 21 1 6 0 3 yv
21 0 2 1 6 yv 21 1 6 0 2 yv 21 0 2 3 6 yv 21 3 6 0 2 yv 21 1 2 3 6 yv 21 3 6 1 2 yv 21 0 3 1 2 yv 21 1 2 0 3 yv 21 0 3
1 5 yv 21 1 5 0 3 yv 21 0 2 1 5 yv 21 1 5 0 2 yv 21 0 2 3 5 yv 21 3 5 0 2 yv 21 1 2 3 5 yv 21 3 5 1 2 yv 21 0 3 4 2 yv
21 4 2 0 3 yv 21 0 3 4 6 yv 21 4 6 0 3 yv 21 0 2 4 6 yv 21 4 6 0 2 yv 21 0 2 3 6 yv 21 3 6 0 2 yv 21 4 2 3 6 yv 21 3 6
4 2 yv 21 0 3 4 2 yv 21 4 2 0 3 yv 21 0 3 4 5 yv 21 4 5 0 3 yv 21 0 2 4 5 yv 21 4 5 0 2 yv 21 0 2 3 5 yv 21 3 5 0 2 yv
21 4 2 3 5 yv 21 3 5 4 2 yv 21 0 3 1 5 yv 21 1 5 0 3 yv 21 0 3 4 5"

/-- Names, chunk 7. -/
def namesA7 : List V := prefix_terms% V V "
yv 21 4 5 0 3 yv 23 0 3 4 2 yv 23 4 2 0 3 yv 23 0 3 4 5 yv 23 4 5 0 3 yv 23 0 2 4 5 yv 23 4 5 0 2 yv 23 0 2 3 5 yv 23
3 5 0 2 yv 23 4 2 3 5 yv 23 3 5 4 2 yv 23 0 6 4 2 yv 23 4 2 0 6 yv 23 0 6 4 5 yv 23 4 5 0 6 yv 23 0 2 4 5 yv 23 4 5 0
2 yv 23 0 2 6 5 yv 23 6 5 0 2 yv 23 4 2 6 5 yv 23 6 5 4 2 yv 23 1 3 4 2 yv 23 4 2 1 3 yv 23 1 3 4 5 yv 23 4 5 1 3 yv
23 1 2 4 5 yv 23 4 5 1 2 yv 23 1 2 3 5 yv 23 3 5 1 2 yv 23 4 2 3 5 yv 23 3 5 4 2 yv 23 0 3 4 5 yv 23 4 5 0 3 yv 23 1 3
4 5 yv 23 4 5 1 3 yv 25 0 2 5 6 yv 25 5 6 0 2 yv 25 0 3 1 4 yv 25 1 4 0 3 yv 25 0 3 4 5 yv 25 4 5 0 3 yv 25 0 3 5 2 yv
25 5 2 0 3 yv 25 0 3 5 6 yv 25 5 6 0 3 yv 25 0 2 5 6 yv 25 5 6 0 2 yv 25 0 2 3 6 yv 25 3 6 0 2 yv 25 5 2 3 6 yv 25 3 6
5 2 yv 26 0 3 1 2 yv 26 1 2 0 3 yv 26 0 3 1 6 yv 26 1 6 0 3 yv 26 0 2 1 6 yv 26 1 6 0 2 yv 26 0 2 3 6 yv 26 3 6 0 2 yv
26 1 2 3 6 yv 26 3 6 1 2 yv 26 1 2 5 3 yv 26 5 3 1 2 yv 26 0 4 1 6 yv 26 1 6 0 4 yv 26 1 6 4 2 yv 26 4 2 1 6 yv 26 1 6
4 5 yv 26 4 5 1 6 yv 26 1 2 4 5 yv 26 4 5 1 2 yv 26 1 2 6 5 yv 26 6 5 1 2 yv 26 4 2 6 5 yv 26 6 5 4 2 yv 27 0 3 5 4 yv
27 5 4 0 3 yv 27 0 3 5 6 yv 27 5 6 0 3 yv 27 0 4 5 6 yv 27 5 6 0 4 yv 27 0 4 3 6 yv 27 3 6 0 4 yv 27 5 4 3 6 yv 27 3 6
5 4 yv 27 0 3 4 2 yv 27 4 2 0 3 yv 27 0 3 4 5 yv 27 4 5 0 3 yv 27 0 2 4 5 yv 27 4 5 0 2 yv 27 0 2 3 5 yv 27 3 5 0 2 yv
27 4 2 3 5 yv 27 3 5 4 2 yv 28 0 2 5 6 yv 28 5 6 0 2 yv 28 0 6 4 2 yv 28 4 2 0 6 yv 28 0 6 4 5 yv 28 4 5 0 6 yv 28 0 2
4 5 yv 28 4 5 0 2 yv 28 0 2 6 5 yv 28 6 5 0 2 yv 28 4 2 6 5 yv 28 6 5 4 2 yv 28 0 3 4 5 yv 28 4 5 0 3 yv 28 1 3 4 5 yv
28 4 5 1 3 yv 29 2 4 6 3 yv 29 6 3 2 4 yv 29 0 3 4 2 yv 29 4 2 0 3 yv 29 0 3 4 5 yv 29 4 5 0 3 yv 29 0 2 4 5 yv 29 4 5
0 2 yv 29 0 2 3 5 yv 29 3 5 0 2 yv 29 4 2 3 5 yv 29 3 5 4 2 yv 29 0 3 5 4 yv 29 5 4 0 3 yv 29 0 3 5 6 yv 29 5 6 0 3 yv
29 0 4 5 6 yv 29 5 6 0 4 yv 29 0 4 3 6 yv 29 3 6 0 4 yv 29 5 4 3 6 yv 29 3 6 5 4 yv 30 0 1 4 5 yv 30 4 5 0 1 yv 30 1 6
4 2 yv 30 4 2 1 6 yv 30 1 6 4 5 yv 30 4 5 1 6 yv 30 1 2 4 5 yv 30 4 5 1 2 yv 30 1 2 6 5 yv 30 6 5 1 2 yv 30 4 2 6 5 yv
30 6 5 4 2 yv 30 1 6 4 0 yv 30 4 0 1 6 yv 30 1 6 4 5 yv 30 4 5 1 6 yv 30 1 0 4 5 yv 30 4 5 1 0 yv 30 1 0 6 5 yv 30 6 5
1 0 yv 30 4 0 6 5 yv 30 6 5 4 0 yv 30 0 3 4 5 yv 30 4 5 0 3 yv 30 2 4 6 3 yv 30 6 3 2 4 yv 30 2 4 6 5 yv 30 6 5 2 4 yv
30 2 3 6 5 yv 30 6 5 2 3 yv 30 2 3 4 5 yv 30 4 5 2 3 yv 30 6 3 4 5 yv 30 4 5 6 3 yv 30 0 3 5 4 yv 30 5 4 0 3 yv 30 0 3
5 6 yv 30 5 6 0 3 yv 30 0 4 5 6 yv 30 5 6 0 4 yv 30 0 4 3 6 yv 30 3 6 0 4 yv 30 5 4 3 6 yv 30 3 6 5 4 yv 31 0 3 4 2 yv
31 4 2 0 3 yv 31 0 3 4 5 yv 31 4 5 0 3 yv 31 0 2 4 5 yv 31 4 5 0 2 yv 31 0 2 3 5 yv 31 3 5 0 2 yv 31 4 2 3 5 yv 31 3 5
4 2 yv 31 2 4 6 3 yv 31 6 3 2 4 yv 31 0 1 4 5 yv 31 4 5 0 1 yv 31 1 6 4 2 yv 31 4 2 1 6 yv 31 1 6 4 5 yv 31 4 5 1 6 yv
31 1 2 4 5 yv 31 4 5 1 2 yv 31 1 2 6 5 yv 31 6 5 1 2 yv 31 4 2 6 5"

/-- Names, chunk 8. -/
def namesA8 : List V := prefix_terms% V V "
yv 31 6 5 4 2 yv 31 0 3 4 5 yv 31 4 5 0 3 yv 31 2 4 6 3 yv 31 6 3 2 4 yv 31 2 4 6 5 yv 31 6 5 2 4 yv 31 2 3 6 5 yv 31
6 5 2 3 yv 31 2 3 4 5 yv 31 4 5 2 3 yv 31 6 3 4 5 yv 31 4 5 6 3 yv 32 0 3 4 5 yv 32 4 5 0 3 yv 33 1 6 4 2 yv 33 4 2 1
6 yv 33 1 6 4 5 yv 33 4 5 1 6 yv 33 1 2 4 5 yv 33 4 5 1 2 yv 33 1 2 6 5 yv 33 6 5 1 2 yv 33 4 2 6 5 yv 33 6 5 4 2 yv
33 1 6 4 2 yv 33 4 2 1 6 yv 33 1 6 4 3 yv 33 4 3 1 6 yv 33 1 2 4 3 yv 33 4 3 1 2 yv 33 1 2 6 3 yv 33 6 3 1 2 yv 33 4 2
6 3 yv 33 6 3 4 2 yv 33 0 3 4 5 yv 33 4 5 0 3 yv 34 0 3 5 4 yv 34 5 4 0 3 yv 34 0 3 5 6 yv 34 5 6 0 3 yv 34 0 4 5 6 yv
34 5 6 0 4 yv 34 0 4 3 6 yv 34 3 6 0 4 yv 34 5 4 3 6 yv 34 3 6 5 4 yv 34 0 3 1 5 yv 34 1 5 0 3 yv 34 0 3 4 5 yv 34 4 5
0 3 yv 35 0 3 1 4 yv 35 1 4 0 3 yv 35 0 3 4 5 yv 35 4 5 0 3 yv 35 0 3 1 2 yv 35 1 2 0 3 yv 35 0 3 1 6 yv 35 1 6 0 3 yv
35 0 2 1 6 yv 35 1 6 0 2 yv 35 0 2 3 6 yv 35 3 6 0 2 yv 35 1 2 3 6 yv 35 3 6 1 2 yv 35 0 3 1 4 yv 35 1 4 0 3 yv 35 0 3
1 6 yv 35 1 6 0 3 yv 35 0 4 1 6 yv 35 1 6 0 4 yv 35 0 4 3 6 yv 35 3 6 0 4 yv 35 1 4 3 6 yv 35 3 6 1 4 yv 35 0 3 5 4 yv
35 5 4 0 3 yv 35 0 3 5 6 yv 35 5 6 0 3 yv 35 0 4 5 6 yv 35 5 6 0 4 yv 35 0 4 3 6 yv 35 3 6 0 4 yv 35 5 4 3 6 yv 35 3 6
5 4 fail 0 [ 1 4 3 2 5 ] fail 0 [ 0 4 3 2 5 ] fail 0 [ 1 4 3 5 ] fail 0 [ 0 4 3 5 ] fail 3 [ 1 4 6 2 5 ] fail 3 [ 0 1
5 2 6 ] fail 3 [ 1 4 6 2 3 ] fail 3 [ 0 1 3 2 6 ] fail 4 [ 1 4 6 2 5 ] fail 4 [ 0 1 4 6 ] fail 4 [ 1 5 2 6 4 3 ] fail
4 [ 0 1 3 4 6 ] fail 4 [ 1 4 3 2 5 ] fail 4 [ 0 1 4 3 2 6 ] fail 4 [ 1 5 2 3 ] fail 4 [ 0 1 3 2 6 ] fail 5 [ 1 4 6 2 5
] fail 5 [ 1 4 6 0 5 ] fail 5 [ 0 4 1 5 ] fail 5 [ 1 5 2 6 4 3 ] fail 5 [ 2 6 4 3 5 ] fail 5 [ 0 5 3 4 6 ] fail 5 [ 0
4 3 5 ] fail 5 [ 1 4 6 2 3 ] fail 5 [ 2 6 4 3 ] fail 5 [ 0 4 3 2 6 ] fail 7 [ 0 4 3 5 ] fail 7 [ 0 4 1 5 ] fail 7 [ 1
4 6 0 5 ] fail 7 [ 2 6 4 3 5 ] fail 8 [ 0 4 3 5 ] fail 8 [ 0 1 3 5 ] fail 8 [ 0 1 3 2 5 ] fail 9 [ 0 4 3 5 ] fail 9 [
0 1 3 4 ] fail 9 [ 0 5 3 4 6 ] fail 9 [ 0 1 3 4 6 ] fail 11 [ 0 5 3 4 6 ] fail 11 [ 0 5 3 2 6 ] fail 11 [ 0 5 2 6 ]
fail 11 [ 0 1 5 2 6 ] fail 11 [ 0 4 3 5 ] fail 11 [ 0 4 6 2 5 ] fail 11 [ 1 4 3 5 ] fail 11 [ 1 4 6 2 5 ] fail 13 [ 2
6 4 3 5 ] fail 13 [ 2 6 4 3 ] fail 13 [ 0 4 3 5 ] fail 13 [ 0 4 3 2 6 ] fail 13 [ 0 1 4 3 2 6 ] fail 13 [ 1 4 6 0 5 3
] fail 13 [ 1 4 6 2 3 ] fail 13 [ 0 1 3 5 ] fail 14 [ 0 5 3 4 6 ] fail 14 [ 1 5 2 3 ] fail 14 [ 0 1 3 4 6 ] fail 14 [
0 1 3 2 6 ] fail 14 [ 0 1 3 2 5 ] fail 14 [ 1 4 6 0 5 ] fail 14 [ 1 4 6 2 5 ] fail 14 [ 1 4 3 2 5 ] fail 14 [ 0 1 4 6
] fail 14 [ 0 1 4 3 2 6 ] fail 14 [ 0 4 3 2 5 ] fail 15 [ 1 4 6 2 5 ] fail 15 [ 1 5 2 3 ] fail 15 [ 0 1 4 6 2 5 ] fail
15 [ 0 1 3 2 5 ] fail 15 [ 1 4 6 0 5 ] fail 15 [ 0 5 1 3 2 6 ] fail 15 [ 0 1 4 6 ] fail 15 [ 0 1 3 2 6 ] fail 21 [ 0 1
3 2 6 ] fail 21 [ 0 1 3 2 5 ] fail 21 [ 0 4 3 2 6 ] fail 21 [ 0 4 3 2 5 ] fail 21 [ 0 1 3 5 ] fail 21 [ 0 4 3 5 ] fail
23 [ 0 4 3 2 5 ] fail 23 [ 0 4 6 2 5 ] fail 23 [ 1 4 3 2 5 ] fail 23 [ 0 4 3 5 ] fail 23 [ 1 4 3 5 ] fail 25 [ 0 5 2 6
] fail 25 [ 0 1 3 4 ] fail 25 [ 0 4 3 5 ] fail 25 [ 0 5 3 2 6 ] fail 26 [ 0 1 3 2 6 ] fail 26 [ 1 5 2 3 ] fail 26 [ 0
1 4 6 ] fail 26 [ 1 4 6 2 5 ] fail 27 [ 0 5 3 4 6 ] fail 27 [ 0 4 3 2 5 ] fail 28 [ 0 5 2 6 ] fail 28 [ 0 4 6 2 5 ]
fail 28 [ 0 4 3 5 ] fail 28 [ 1 4 3 5 ] fail 29 [ 2 6 4 3 ] fail 29 [ 0 4 3 2 5 ] fail 29 [ 0 5 3 4 6 ] fail 30 [ 0 4
1 5 ] fail 30 [ 1 4 6 2 5 ] fail 30 [ 1 4 6 0 5 ] fail 30 [ 0 4 3 5 ] fail 30 [ 2 6 4 3 5 ] fail 30 [ 0 5 3 4 6 ] fail
31 [ 0 4 3 2 5 ] fail 31 [ 2 6 4 3 ] fail 31 [ 0 4 1 5 ] fail 31 [ 1 4 6 2 5 ] fail 31 [ 0 4 3 5 ] fail 31 [ 2 6 4 3 5
] fail 32 [ 0 4 3 5 ] fail 33 [ 1 4 6 2 5 ] fail 33 [ 1 4 6 2 3 ]"

/-- Names, chunk 9. -/
def namesA9 : List V := prefix_terms% V V "
fail 33 [ 0 4 3 5 ] fail 34 [ 0 5 3 4 6 ] fail 34 [ 0 1 3 5 ] fail 34 [ 0 4 3 5 ] fail 35 [ 0 1 3 4 ] fail 35 [ 0 4 3
5 ] fail 35 [ 0 1 3 2 6 ] fail 35 [ 0 1 3 4 6 ] fail 35 [ 0 5 3 4 6 ] gate T ng fv 0 2 5 T ng fv 1 2 3 gate T fv 0 2 5
T fv 1 2 3 gate F gate T fv 0 2 5 T fv 1 2 3 F gate T ng fv 0 2 5 T ng fv 1 2 3 gate T ng fv 0 2 6 T ng fv 1 2 3 gate
T fv 0 2 6 T fv 1 2 3 gate F gate T fv 0 2 6 T fv 1 2 3 F gate T ng fv 0 2 6 T ng fv 1 2 3 gate T fv 1 2 3 T ng fv 0 2
6 gate F gate T fv 0 2 6 T ng fv 1 2 3 F gate T fv 1 2 3 T ng fv 0 2 6 gate T fv 1 2 6 T ng fv 0 2 3 gate T fv 0 2 3 T
ng fv 1 2 6 gate F gate T fv 0 2 3 T ng fv 1 2 6 F gate T fv 1 2 6 T ng fv 0 2 3 gate T ng fv 0 2 3 T ng fv 1 3 4 gate
T fv 0 2 3 T fv 1 3 4 gate F gate T fv 0 2 3 T fv 1 3 4 F gate T ng fv 0 2 3 T ng fv 1 3 4 gate T ng fv 0 2 6 T ng fv
1 3 4 gate T fv 0 2 6 T fv 1 3 4 gate F gate T fv 0 2 6 T fv 1 3 4 F gate T ng fv 0 2 6 T ng fv 1 3 4 gate T fv 6 0 1
T ng fv 0 2 5 gate T fv 0 2 5 T ng fv 6 0 1 gate F gate T fv 0 2 5 T ng fv 6 0 1 F gate T fv 6 0 1 T ng fv 0 2 5 gate
T ng fv 0 2 6 T ng fv 7 0 1 gate F gate T fv 0 2 6 T fv 7 0 1 F gate T ng fv 0 2 6 T ng fv 7 0 1 gate T ng fv 1 2 6 T
ng fv 7 0 1 gate T fv 1 2 6 T fv 7 0 1 gate F gate T fv 1 2 6 T fv 7 0 1 F gate T ng fv 1 2 6 T ng fv 7 0 1 gate T ng
fv 0 2 6 T ng fv 7 0 4 gate T fv 0 2 6 T fv 7 0 4 gate F gate T fv 0 2 6 T fv 7 0 4 F gate T ng fv 0 2 6 T ng fv 7 0 4
gate T fv 7 0 4 T ng fv 0 2 6 gate T fv 0 2 6 T ng fv 7 0 4 gate F gate T fv 0 2 6 T ng fv 7 0 4 F gate T fv 7 0 4 T
ng fv 0 2 6 gate T ng fv 1 2 6 T ng fv 2 1 3 gate T fv 1 2 6 T fv 2 1 3 gate F gate T fv 1 2 6 T fv 2 1 3 F gate T ng
fv 1 2 6 T ng fv 2 1 3 gate T ng fv 1 3 4 T ng fv 2 1 3 gate T fv 1 3 4 T fv 2 1 3 gate F gate T fv 1 3 4 T fv 2 1 3 F
gate T ng fv 1 3 4 T ng fv 2 1 3 gate T fv 1 3 4 T ng fv 2 1 4 gate F gate T fv 1 3 4 T ng fv 2 1 4 F gate T fv 2 1 4
T ng fv 1 3 4 gate T fv 2 3 4 T ng fv 1 2 3 gate T fv 1 2 3 T ng fv 2 3 4 gate F gate T fv 1 2 3 T ng fv 2 3 4 F gate
T fv 2 3 4 T ng fv 1 2 3 gate T fv 1 4 6 T fv 2 3 4 gate F gate T fv 1 4 6 T fv 2 3 4 F gate T ng fv 1 4 6 T ng fv 2 3
4 gate T ng fv 2 1 3 T ng fv 3 1 5 gate T fv 2 1 3 T fv 3 1 5 gate F gate T fv 2 1 3 T fv 3 1 5 F gate T ng fv 2 1 3 T
ng fv 3 1 5 gate T fv 3 1 5 T ng fv 2 1 3 gate T fv 2 1 3 T ng fv 3 1 5 gate F gate T fv 2 1 3 T ng fv 3 1 5 F gate T
fv 3 1 5 T ng fv 2 1 3 gate T ng fv 2 3 4 T ng fv 3 1 3 gate T fv 2 3 4 T fv 3 1 3 gate F gate T fv 2 3 4 T fv 3 1 3 F
gate T ng fv 2 3 4 T ng fv 3 1 3 gate T ng fv 2 3 4 T ng fv 7 0 6 gate T fv 2 3 4 T fv 7 0 6 gate F gate T fv 2 3 4 T
fv 7 0 6 F gate T ng fv 2 3 4 T ng fv 7 0 6 gate T fv 7 0 6 T ng fv 2 3 4 gate T fv 2 3 4 T ng fv 7 0 6 gate F gate T
fv 2 3 4 T ng fv 7 0 6 F gate T fv 7 0 6 T ng fv 2 3 4 gate T ng fv 3 2 3 T ng fv 4 0 6 gate T fv 3 2 3 T fv 4 0 6
gate F gate T fv 3 2 3 T fv 4 0 6 F gate T ng fv 3 2 3 T ng fv 4 0 6 gate T fv 4 0 6 T ng fv 3 2 3 gate T fv 3 2 3 T
ng fv 4 0 6 gate F gate T fv 3 2 3 T ng fv 4 0 6 F gate T fv 4 0 6 T ng fv 3 2 3 gate T ng fv 4 0 5 T ng fv 5 0 6 gate
T fv 4 0 5 T fv 5 0 6 gate F gate T fv 4 0 5 T fv 5 0 6 F gate T ng fv 4 0 5 T ng fv 5 0 6 gate T fv 5 0 6 T ng fv 4 0
5 gate T fv 4 0 5 T ng fv 5 0 6 gate F gate T fv 4 0 5 T ng fv 5 0 6 F gate T fv 5 0 6 T ng fv 4 0 5 gate T fv 4 0 5 T
fv 5 2 6 gate F gate T fv 4 0 5 T fv 5 2 6 F gate T ng fv 4 0 5 T ng fv 5 2 6 gate T fv 4 2 6 T ng fv 5 0 6 gate T fv
5 0 6 T ng fv 4 2 6 gate F gate T fv 4 2 6 T ng fv 5 0 6 F gate T fv 5 0 6 T ng fv 4 2 6 gate T fv 5 2 6 T ng fv 4 0 6
gate F gate T fv 4 0 6 T ng fv 5 2 6 F gate T fv 5 2 6 T ng fv 4 0 6 gate T fv 5 4 6 T ng fv 4 0 6 gate F gate T fv 4
0 6 T ng fv 5 4 6 F gate T fv 5 4 6 T ng fv 4 0 6 gate T ng fv 4 2 5 T ng fv 5 2 6 gate T fv 4 2 5 T fv 5 2 6 gate F
gate T fv 4 2 5 T fv 5 2 6 F gate T ng fv 4 2 5 T ng fv 5 2 6 gate T fv 5 2 6 T ng fv 4 2 5 gate T fv 4 2 5 T ng fv 5
2 6 gate F gate T fv 4 2 5 T ng fv 5 2 6 F gate T fv 5 2 6 T ng fv 4 2 5 gate T ng fv 0 2 3 T ng fv 2 1 4 gate T fv 0
2 3 T fv 2 1 4 gate F gate T fv 0 2 3 T fv 2 1 4 F gate T ng fv 0 2 3 T ng fv 2 1 4 gate T fv 4 0 5 T ng fv 0 2 5 gate
F gate T fv 0 2 5 T ng fv 4 0 5 F gate T fv 4 0 5 T ng fv 0 2 5 gate T fv 4 0 6 T ng fv 0 2 6 gate T fv 0 2 6 T ng fv
4 0 6 gate F gate T fv 0 2 6 T ng fv 4 0 6 F gate T fv 4 0 6 T ng fv 0 2 6 gate T fv 7 1 4 T ng fv 0 2 6 gate F gate T
fv 0 2 6 T ng fv 7 1 4 F gate T fv 7 1 4 T ng fv 0 2 6 gate T ng fv 1 2 6 T ng fv 3 1 5 gate T fv 1 2 6 T fv 3 1 5
gate F gate T fv 1 2 6 T fv 3 1 5 F gate T ng fv 1 2 6 T ng fv 3 1 5 gate T fv 3 1 5 T ng fv 1 2 6 gate T fv 1 2 6 T
ng fv 3 1 5 gate F gate T fv 1 2 6 T ng fv 3 1 5 F gate T fv 3 1 5 T ng fv 1 2 6 gate T ng fv 3 1 5 T ng fv 5 2 6 gate
T fv 3 1 5 T fv 5 2 6 gate F gate T fv 3 1 5 T fv 5 2 6 F gate T ng fv 3 1 5 T ng fv 5 2 6 gate T ng fv 5 0 6 T ng fv
6 1 5 gate T fv 5 0 6 T fv 6 1 5 gate F gate T fv 5 0 6 T fv 6 1 5 F gate T ng fv 5 0 6 T ng fv 6 1 5 gate T fv 7 0 4
T ng fv 2 1 4 gate T fv 2 1 4 T ng fv 7 0 4 gate F gate T fv 2 1 4 T ng fv 7 0 4 F gate T fv 7 0 4 T ng fv 2 1 4 gate
T ng fv 2 3 4 T ng fv 7 1 4 gate T fv 2 3 4 T fv 7 1 4 gate F gate T fv 2 3 4 T fv 7 1 4 F gate T ng fv 2 3 4 T ng fv
7 1 4 gate T fv 2 1 3 T ng fv 0 2 6 gate T fv 0 2 6 T ng fv 2 1 3 gate F gate T fv 0 2 6 T ng fv 2 1 3 F gate T fv 2 1
3 T ng fv 0 2 6 gate T ng fv 2 3 4 T ng fv 6 0 1 gate T fv 2 3 4 T fv 6 0 1 gate F gate T fv 2 3 4 T fv 6 0 1 F gate T
ng fv 2 3 4 T ng fv 6 0 1 gate T fv 6 0 1 T ng fv 4 2 6 gate F gate T fv 4 2 6 T ng fv 6 0 1 F gate T fv 6 0 1 T ng fv
4 2 6 gate T fv 5 2 6 T ng fv 2 1 4 gate T fv 2 1 4 T ng fv 5 2 6 gate F gate T fv 2 1 4 T ng fv 5 2 6 F gate T fv 5 2
6 T ng fv 2 1 4 gate T ng fv 4 0 5 T ng fv 6 0 1 gate F gate T fv 4 0 5 T fv 6 0 1 F gate T ng fv 4 0 5 T ng fv 6 0 1
gate T fv 4 0 6 T ng fv 6 0 5 gate T fv 6 0 5 T ng fv 4 0 6 gate F gate T fv 4 0 6 T ng fv 6 0 5 F gate T fv 6 0 5 T
ng fv 4 0 6 gate T ng fv 4 0 5 T ng fv 6 1 5 gate T fv 4 0 5 T fv 6 1 5 gate F gate T fv 4 0 5 T fv 6 1 5 F gate T ng
fv 4 0 5 T ng fv 6 1 5 gate T fv 4 2 5 T fv 6 0 5 gate F gate T fv 4 2 5 T fv 6 0 5 F gate T ng fv 4 2 5 T ng fv 6 0 5
gate T ng fv 5 0 6 T ng fv 7 0 4 gate F gate T fv 5 0 6 T fv 7 0 4 F gate T ng fv 5 0 6 T ng fv 7 0 4 gate T ng fv 5 0
4 T ng fv 7 0 6 gate T fv 5 0 4 T fv 7 0 6 gate F gate T fv 5 0 4 T fv 7 0 6 F gate T ng fv 5 0 4 T ng fv 7 0 6 gate T
fv 5 2 6 T ng fv 3 3 5 gate T fv 3 3 5 T ng fv 5 2 6 gate F gate T fv 3 3 5 T ng fv 5 2 6 F gate T fv 5 2 6 T ng fv 3
3 5 gate T ng fv 3 1 3 T ng fv 6 1 5 gate F gate T fv 3 1 3 T fv 6 1 5 F gate T ng fv 3 1 3 T ng fv 6 1 5 gate T fv 6
1 5 T ng fv 3 1 3 gate T fv 3 1 3 T ng fv 6 1 5 gate F gate T fv 3 1 3 T ng fv 6 1 5 F gate T fv 6 1 5 T ng fv 3 1 3
gate T fv 1 2 6 T fv 4 0 6 gate F gate T fv 1 2 6 T fv 4 0 6 F gate T ng fv 1 2 6 T ng fv 4 0 6 gate T fv 4 0 6 T ng
fv 1 2 6 gate T fv 1 2 6 T ng fv 4 0 6 gate F gate T fv 1 2 6 T ng fv 4 0 6 F gate T fv 4 0 6 T ng fv 1 2 6 gate T ng
fv 1 2 6 T ng fv 4 2 5 gate T fv 1 2 6 T fv 4 2 5 gate F gate T fv 1 2 6 T fv 4 2 5 F gate T ng fv 1 2 6 T ng fv 4 2 5
gate T ng fv 1 2 6 T ng fv 3 2 3 gate T fv 1 2 6 T fv 3 2 3 gate F gate T fv 1 2 6 T fv 3 2 3 F gate T ng fv 1 2 6 T
ng fv 3 2 3 gate T fv 3 2 3 T ng fv 1 2 6 gate T fv 1 2 6 T ng fv 3 2 3 gate F gate T fv 1 2 6 T ng fv 3 2 3 F gate T
fv 3 2 3 T ng fv 1 2 6 gate T fv 1 2 3 T fv 3 2 5 gate F gate T fv 1 2 3 T fv 3 2 5 F gate T ng fv 1 2 3 T ng fv 3 2 5
gate T fv 3 2 5 T ng fv 1 2 3 gate T fv 1 2 3 T ng fv 3 2 5 gate F gate T fv 1 2 3 T ng fv 3 2 5 F gate T fv 3 2 5 T
ng fv 1 2 3 gate T nv 0 2 5 T ng fv 4 2 6 gate F gate T fv 4 2 6 T ng nv 0 2 5 F gate T nv 0 2 5 T ng fv 4 2 6 gate T
ng fv 4 0 5 T ng fv 7 0 6 gate F gate T fv 4 0 5 T fv 7 0 6 F gate T ng fv 4 0 5 T ng fv 7 0 6 gate T fv 4 0 5 T ng fv
7 0 6 gate F gate T fv 4 0 5 T ng fv 7 0 6 F gate T fv 7 0 6 T ng fv 4 0 5 gate T ng fv 1 4 6 T ng fv 4 2 6 gate T fv
1 4 6 T fv 4 2 6 gate F gate T fv 1 4 6 T fv 4 2 6 F gate T ng fv 1 4 6 T ng fv 4 2 6 gate T ng fv 1 4 6 T ng fv 7 0 6
gate T fv 1 4 6 T fv 7 0 6 gate F gate T fv 1 4 6 T fv 7 0 6 F gate T ng fv 1 4 6 T ng fv 7 0 6 gate T fv 1 4 6 T ng
fv 7 0 6 gate F gate T fv 1 4 6 T ng fv 7 0 6 F gate T fv 7 0 6 T ng fv 1 4 6 gate T ng fv 1 2 3 T ng fv 4 2 6 gate T
fv 1 2 3 T fv 4 2 6 gate F gate T fv 1 2 3 T fv 4 2 6 F gate T ng fv 1 2 3 T ng fv 4 2 6 gate T fv 4 2 6 T ng fv 3 2 5
gate F gate T fv 3 2 5 T ng fv 4 2 6 F gate T fv 4 2 6 T ng fv 3 2 5 gate T ng fv 0 2 6 T tp 0 5 gate F gate T fv 0 2
6 T tq 0 5 F gate T ng fv 0 2 6 T tp 0 5 gate T ng fv 6 0 1 T tp 0 3 gate T fv 6 0 1 T tq 0 3 gate F gate T fv 6 0 1 T
tq 0 3 F gate T ng fv 6 0 1 T tp 0 3"

/-- Names, chunk 10. -/
def namesA10 : List V := prefix_terms% V V "
gate T ng fv 0 2 6 T tq 0 12 gate T fv 0 2 6 T tp 0 12 gate F gate T fv 0 2 6 T tp 0 12 F gate T ng fv 0 2 6 T tq 0 12
gate T fv 1 2 6 T tq 0 5 gate T ng fv 1 2 6 T tp 0 5 gate F gate T fv 1 2 6 T tq 0 5 F gate T ng fv 1 2 6 T tp 0 5
gate T fv 1 2 6 T tp 0 5 gate T ng fv 1 2 6 T tq 0 5 gate F gate T fv 1 2 6 T tp 0 5 F gate T ng fv 1 2 6 T tq 0 5
gate T fv 1 3 4 T tq 0 7 gate F gate T fv 1 3 4 T tq 0 7 F gate T ng fv 1 3 4 T tp 0 7 gate T fv 1 3 4 T tp 0 7 gate T
ng fv 1 3 4 T tq 0 7 gate F gate T fv 1 3 4 T tp 0 7 F gate T ng fv 1 3 4 T tq 0 7 gate T ng fv 1 3 4 T tq 0 8 gate F
gate T fv 1 3 4 T tp 0 8 F gate T ng fv 1 3 4 T tq 0 8 gate T fv 7 0 1 T tq 0 4 gate T ng fv 7 0 1 T tp 0 4 gate F
gate T fv 7 0 1 T tq 0 4 F gate T ng fv 7 0 1 T tp 0 4 gate T fv 1 2 6 T tq 0 13 gate T ng fv 1 2 6 T tp 0 13 gate F
gate T fv 1 2 6 T tq 0 13 F gate T ng fv 1 2 6 T tp 0 13 gate T fv 1 2 6 T tp 0 13 gate T ng fv 1 2 6 T tq 0 13 gate F
gate T fv 1 2 6 T tp 0 13 F gate T ng fv 1 2 6 T tq 0 13 gate T fv 2 1 4 T tp 0 4 gate F gate T fv 2 1 4 T tp 0 4 F
gate T ng fv 2 1 4 T tq 0 4 gate T ng fv 2 1 4 T tp 0 4 gate T fv 2 1 4 T tq 0 4 gate F gate T fv 2 1 4 T tq 0 4 F
gate T ng fv 2 1 4 T tp 0 4 gate T ng fv 2 1 4 T tq 0 7 gate T fv 2 1 4 T tp 0 7 gate F gate T fv 2 1 4 T tp 0 7 F
gate T ng fv 2 1 4 T tq 0 7 gate T fv 2 1 4 T tq 0 14 gate F gate T fv 2 1 4 T tq 0 14 F gate T ng fv 2 1 4 T tp 0 14
gate T fv 2 1 4 T tp 0 14 gate T ng fv 2 1 4 T tq 0 14 gate F gate T fv 2 1 4 T tp 0 14 F gate T ng fv 2 1 4 T tq 0 14
gate T ng fv 2 3 4 T tp 0 8 gate T fv 2 3 4 T tq 0 8 gate F gate T fv 2 3 4 T tq 0 8 F gate T ng fv 2 3 4 T tp 0 8
gate T fv 2 1 4 T tq 0 15 gate T ng fv 2 1 4 T tp 0 15 gate F gate T fv 2 1 4 T tq 0 15 F gate T ng fv 2 1 4 T tp 0 15
gate T fv 2 1 4 T tp 0 15 gate T ng fv 2 1 4 T tq 0 15 gate F gate T fv 2 1 4 T tp 0 15 F gate T ng fv 2 1 4 T tq 0 15
gate T ng fv 2 3 4 T tq 0 11 gate T fv 2 3 4 T tp 0 11 gate F gate T fv 2 3 4 T tp 0 11 F gate T ng fv 2 3 4 T tq 0 11
gate T ng fv 2 3 4 T tp 0 11 gate T fv 2 3 4 T tq 0 11 gate F gate T fv 2 3 4 T tq 0 11 F gate T ng fv 2 3 4 T tp 0 11
gate T fv 2 3 4 T tq 0 12 gate F gate T fv 2 3 4 T tq 0 12 F gate T ng fv 2 3 4 T tp 0 12 gate T fv 2 3 4 T tp 0 19
gate T ng fv 2 3 4 T tq 0 19 gate F gate T fv 2 3 4 T tp 0 19 F gate T ng fv 2 3 4 T tq 0 19 gate T fv 3 1 5 T tq 0 14
gate F gate T fv 3 1 5 T tq 0 14 F gate T ng fv 3 1 5 T tp 0 14 gate T fv 3 1 5 T tp 0 14 gate T ng fv 3 1 5 T tq 0 14
gate F gate T fv 3 1 5 T tp 0 14 F gate T ng fv 3 1 5 T tq 0 14 gate T fv 4 0 5 T tp 0 5 gate T ng fv 4 0 5 T tq 0 5
gate F gate T fv 4 0 5 T tp 0 5 F gate T ng fv 4 0 5 T tq 0 5 gate T fv 4 0 5 T tq 0 11 gate T ng fv 4 0 5 T tp 0 11
gate F gate T fv 4 0 5 T tq 0 11 F gate T ng fv 4 0 5 T tp 0 11 gate T fv 4 2 5 T tp 0 4 gate F gate T fv 4 2 5 T tp 0
4 F gate T ng fv 4 2 5 T tq 0 4 gate T fv 4 0 5 T tq 0 13 gate T ng fv 4 0 5 T tp 0 13 gate F gate T fv 4 0 5 T tq 0
13 F gate T ng fv 4 0 5 T tp 0 13 gate T fv 4 0 5 T tp 0 13 gate T ng fv 4 0 5 T tq 0 13 gate F gate T fv 4 0 5 T tp 0
13 F gate T ng fv 4 0 5 T tq 0 13 gate T fv 4 0 5 T tq 0 14 gate T ng fv 4 0 5 T tp 0 14 gate F gate T fv 4 0 5 T tq 0
14 F gate T ng fv 4 0 5 T tp 0 14 gate T fv 4 0 5 T tp 0 14 gate T ng fv 4 0 5 T tq 0 14 gate F gate T fv 4 0 5 T tp 0
14 F gate T ng fv 4 0 5 T tq 0 14 gate T fv 4 0 5 T tq 0 7 gate F gate T fv 4 0 5 T tq 0 7 F gate T ng fv 4 0 5 T tp 0
7 gate T ng fv 4 0 5 T tp 0 8 gate T fv 4 0 5 T tq 0 8 gate F gate T fv 4 0 5 T tq 0 8 F gate T ng fv 4 0 5 T tp 0 8
gate T fv 4 0 5 T tp 0 15 gate T ng fv 4 0 5 T tq 0 15 gate F gate T fv 4 0 5 T tp 0 15 F gate T ng fv 4 0 5 T tq 0 15
gate T ng fv 6 0 5 T tq 0 14 gate T fv 6 0 5 T tp 0 14 gate F gate T fv 6 0 5 T tp 0 14 F gate T ng fv 6 0 5 T tq 0 14
gate T ng fv 4 2 6 T tq 0 11 gate T fv 4 2 6 T tp 0 11 gate F gate T fv 4 2 6 T tp 0 11 F gate T ng fv 4 2 6 T tq 0 11
gate T ng fv 4 2 6 T tp 0 11 gate F gate T fv 4 2 6 T tq 0 11 F gate T ng fv 4 2 6 T tp 0 11 gate T fv 5 2 6 T tp 0 11
gate F gate T fv 5 2 6 T tp 0 11 F gate T ng fv 5 2 6 T tq 0 11 gate T ng fv 0 2 5 T tp 1 7 gate T fv 0 2 5 T tq 1 7
gate F gate T fv 0 2 5 T tq 1 7 F gate T ng fv 0 2 5 T tp 1 7 gate T fv 1 2 6 T tp 1 9 gate T ng fv 1 2 6 T tq 1 9
gate F gate T fv 1 2 6 T tp 1 9 F gate T ng fv 1 2 6 T tq 1 9 gate T fv 1 2 6 T tq 1 11 gate T ng fv 1 2 6 T tp 1 11
gate F gate T fv 1 2 6 T tq 1 11 F gate T ng fv 1 2 6 T tp 1 11 gate F gate T fv 1 2 6 T tp 1 11 F gate T ng fv 1 2 6
T tq 1 11 gate T ng fv 1 2 3 T tq 1 14 gate F gate T fv 1 2 3 T tp 1 14 F gate T ng fv 1 2 3 T tq 1 14 gate T ng fv 0
2 6 T tp 3 5 gate T fv 0 2 6 T tq 3 5 gate F gate T fv 0 2 6 T tq 3 5 F gate T ng fv 0 2 6 T tp 3 5 gate T ng fv 0 2 6
T tq 3 11 gate T fv 0 2 6 T tp 3 11 gate F gate T fv 0 2 6 T tp 3 11 F gate T ng fv 0 2 6 T tq 3 11 gate T ng fv 0 2 6
T tp 3 11 gate T fv 0 2 6 T tq 3 11 gate F gate T fv 0 2 6 T tq 3 11 F gate T ng fv 0 2 6 T tp 3 11 gate T fv 0 2 3 T
tq 3 14 gate T ng fv 0 2 3 T tp 3 14 gate F gate T fv 0 2 3 T tq 3 14 F gate T ng fv 0 2 3 T tp 3 14 gate T fv 0 2 3 T
tp 3 14 gate F gate T fv 0 2 3 T tp 3 14 F gate T ng fv 0 2 3 T tq 3 14 gate T ng fv 0 2 6 T tq 3 13 gate T fv 0 2 6 T
tp 3 13 gate F gate T fv 0 2 6 T tp 3 13 F gate T ng fv 0 2 6 T tq 3 13 gate T ng fv 0 2 6 T tp 3 13 gate T fv 0 2 6 T
tq 3 13 gate F gate T fv 0 2 6 T tq 3 13 F gate T ng fv 0 2 6 T tp 3 13 gate T fv 0 2 5 T tp 3 14 gate T ng fv 0 2 5 T
tq 3 14 gate F gate T fv 0 2 5 T tp 3 14 F gate T ng fv 0 2 5 T tq 3 14 gate T fv 1 2 6 T tq 3 5 gate T ng fv 1 2 6 T
tp 3 5 gate F gate T fv 1 2 6 T tq 3 5 F gate T ng fv 1 2 6 T tp 3 5 gate T fv 1 2 6 T tp 3 5 gate T ng fv 1 2 6 T tq
3 5 gate F gate T fv 1 2 6 T tp 3 5 F gate T ng fv 1 2 6 T tq 3 5 gate T fv 1 3 4 T tq 3 7 gate T ng fv 1 3 4 T tp 3 7
gate F gate T fv 1 3 4 T tq 3 7 F gate T ng fv 1 3 4 T tp 3 7 gate T ng fv 1 3 4 T tp 3 8 gate F gate T fv 1 3 4 T tq
3 8 F gate T ng fv 1 3 4 T tp 3 8 gate T fv 1 3 4 T tp 3 8 gate F gate T fv 1 3 4 T tp 3 8 F gate T ng fv 1 3 4 T tq 3
8 gate T fv 6 0 1 T tq 3 4 gate F gate T fv 6 0 1 T tq 3 4 F gate T ng fv 6 0 1 T tp 3 4 gate T fv 1 2 6 T tp 3 11
gate F gate T fv 1 2 6 T tp 3 11 F gate T ng fv 1 2 6 T tq 3 11 gate T ng fv 1 2 3 T tq 3 14 gate T fv 1 2 3 T tp 3 14
gate F gate T fv 1 2 3 T tp 3 14 F gate T ng fv 1 2 3 T tq 3 14 gate T fv 1 4 6 T tq 3 14 gate F gate T fv 1 4 6 T tq
3 14 F gate T ng fv 1 4 6 T tp 3 14 gate T fv 6 0 1 T tq 3 9 gate F gate T fv 6 0 1 T tq 3 9 F gate T ng fv 6 0 1 T tp
3 9 gate T fv 7 0 1 T tq 3 9 gate T ng fv 7 0 1 T tp 3 9 gate F gate T fv 7 0 1 T tq 3 9 F gate T ng fv 7 0 1 T tp 3 9
gate T ng fv 6 0 1 T tp 3 14 gate T fv 6 0 1 T tq 3 14 gate F gate T fv 6 0 1 T tq 3 14 F gate T ng fv 6 0 1 T tp 3 14
gate T fv 6 0 1 T tp 3 15 gate F gate T fv 6 0 1 T tp 3 15 F gate T ng fv 6 0 1 T tq 3 15 gate T ng fv 6 0 1 T tp 3 15
gate T fv 6 0 1 T tq 3 15 gate F gate T fv 6 0 1 T tq 3 15 F gate T ng fv 6 0 1 T tp 3 15 gate T fv 2 1 4 T tp 3 5
gate F gate T fv 2 1 4 T tp 3 5 F gate T ng fv 2 1 4 T tq 3 5 gate T ng fv 2 1 4 T tq 3 7 gate T fv 2 1 4 T tp 3 7
gate F gate T fv 2 1 4 T tp 3 7 F gate T ng fv 2 1 4 T tq 3 7 gate T fv 2 1 3 T tq 3 9 gate T ng fv 2 1 3 T tp 3 9
gate F gate T fv 2 1 3 T tq 3 9 F gate T ng fv 2 1 3 T tp 3 9 gate T fv 2 1 4 T tq 3 11 gate T ng fv 2 1 4 T tp 3 11
gate F gate T fv 2 1 4 T tq 3 11 F gate T ng fv 2 1 4 T tp 3 11 gate T fv 2 1 4 T tq 3 14 gate T ng fv 2 1 4 T tp 3 14
gate F gate T fv 2 1 4 T tq 3 14 F gate T ng fv 2 1 4 T tp 3 14 gate T ng fv 2 3 4 T tp 3 11 gate T fv 2 3 4 T tq 3 11
gate F gate T fv 2 3 4 T tq 3 11 F gate T ng fv 2 3 4 T tp 3 11 gate T fv 2 3 4 T tq 3 17 gate T ng fv 2 3 4 T tp 3 17
gate F gate T fv 2 3 4 T tq 3 17 F gate T ng fv 2 3 4 T tp 3 17 gate T fv 2 3 4 T tq 3 19 gate F gate T fv 2 3 4 T tq
3 19 F gate T ng fv 2 3 4 T tp 3 19 gate T fv 2 3 4 T tp 3 19 gate T ng fv 2 3 4 T tq 3 19 gate F gate T fv 2 3 4 T tp
3 19 F gate T ng fv 2 3 4 T tq 3 19 gate T fv 3 1 5 T tq 3 4 gate T ng fv 3 1 5 T tp 3 4 gate F gate T fv 3 1 5 T tq 3
4 F gate T ng fv 3 1 5 T tp 3 4 gate T ng fv 3 1 3 T tp 3 15"

/-- Names, chunk 11. -/
def namesA11 : List V := prefix_terms% V V "
gate F gate T fv 3 1 3 T tq 3 15 F gate T ng fv 3 1 3 T tp 3 15 gate T fv 3 1 3 T tp 3 15 gate F gate T fv 3 1 3 T tp
3 15 F gate T ng fv 3 1 3 T tq 3 15 gate T fv 3 2 3 T tp 3 14 gate T ng fv 3 2 3 T tq 3 14 gate F gate T fv 3 2 3 T tp
3 14 F gate T ng fv 3 2 3 T tq 3 14 gate T ng fv 4 0 6 T tq 3 4 gate T fv 4 0 6 T tp 3 4 gate F gate T fv 4 0 6 T tp 3
4 F gate T ng fv 4 0 6 T tq 3 4 gate T fv 5 0 6 T tq 3 4 gate T ng fv 5 0 6 T tp 3 4 gate F gate T fv 5 0 6 T tq 3 4 F
gate T ng fv 5 0 6 T tp 3 4 gate T ng fv 7 0 6 T tq 3 4 gate T fv 7 0 6 T tp 3 4 gate F gate T fv 7 0 6 T tp 3 4 F
gate T ng fv 7 0 6 T tq 3 4 gate T fv 4 0 5 T tq 3 9 gate T ng fv 4 0 5 T tp 3 9 gate F gate T fv 4 0 5 T tq 3 9 F
gate T ng fv 4 0 5 T tp 3 9 gate T fv 4 0 6 T tq 3 9 gate T ng fv 4 0 6 T tp 3 9 gate F gate T fv 4 0 6 T tq 3 9 F
gate T ng fv 4 0 6 T tp 3 9 gate T fv 4 2 6 T tp 3 5 gate F gate T fv 4 2 6 T tp 3 5 F gate T ng fv 4 2 6 T tq 3 5
gate F gate T fv 4 0 6 T tp 3 14 F gate T ng fv 4 0 6 T tq 3 14 gate T ng fv 4 0 6 T tp 3 8 gate F gate T fv 4 0 6 T
tq 3 8 F gate T ng fv 4 0 6 T tp 3 8 gate T fv 4 0 6 T tp 3 15 gate F gate T fv 4 0 6 T tp 3 15 F gate T ng fv 4 0 6 T
tq 3 15 gate T fv 5 2 6 T tp 3 5 gate F gate T fv 5 2 6 T tp 3 5 F gate T ng fv 5 2 6 T tq 3 5 gate T ng fv 5 0 6 T tq
3 14 gate T fv 5 0 6 T tp 3 14 gate F gate T fv 5 0 6 T tp 3 14 F gate T ng fv 5 0 6 T tq 3 14 gate T ng fv 7 0 6 T tp
3 8 gate F gate T fv 7 0 6 T tq 3 8 F gate T ng fv 7 0 6 T tp 3 8 gate T fv 7 0 6 T tp 3 9 gate T ng fv 7 0 6 T tq 3 9
gate F gate T fv 7 0 6 T tp 3 9 F gate T ng fv 7 0 6 T tq 3 9 gate T ng fv 7 0 6 T tp 3 13 gate T fv 7 0 6 T tq 3 13
gate F gate T fv 7 0 6 T tq 3 13 F gate T ng fv 7 0 6 T tp 3 13 gate T fv 7 0 6 T tp 3 14 gate F gate T fv 7 0 6 T tp
3 14 F gate T ng fv 7 0 6 T tq 3 14 gate T ng fv 7 0 6 T tp 3 14 gate F gate T fv 7 0 6 T tq 3 14 F gate T ng fv 7 0 6
T tp 3 14 gate T fv 7 0 6 T tp 3 15 gate F gate T fv 7 0 6 T tp 3 15 F gate T ng fv 7 0 6 T tq 3 15 gate T ng fv 7 0 6
T tp 3 15 gate T fv 7 0 6 T tq 3 15 gate F gate T fv 7 0 6 T tq 3 15 F gate T ng fv 7 0 6 T tp 3 15 gate T fv 7 0 6 T
tq 3 19 gate T ng fv 7 0 6 T tp 3 19 gate F gate T fv 7 0 6 T tq 3 19 F gate T ng fv 7 0 6 T tp 3 19 gate T ng fv 7 0
6 T tp 3 20 gate F gate T fv 7 0 6 T tq 3 20 F gate T ng fv 7 0 6 T tp 3 20 gate T fv 5 2 6 T tq 3 13 gate F gate T fv
5 2 6 T tq 3 13 F gate T ng fv 5 2 6 T tp 3 13 gate T fv 5 2 6 T tp 3 13 gate T ng fv 5 2 6 T tq 3 13 gate F gate T fv
5 2 6 T tp 3 13 F gate T ng fv 5 2 6 T tq 3 13 gate T fv 5 4 6 T tq 3 14 gate T ng fv 5 4 6 T tp 3 14 gate F gate T fv
5 4 6 T tq 3 14 F gate T ng fv 5 4 6 T tp 3 14 gate T fv 5 2 6 T tq 3 19 gate F gate T fv 5 2 6 T tq 3 19 F gate T ng
fv 5 2 6 T tp 3 19 gate T ng fv 5 2 6 T tp 3 20 gate T fv 5 2 6 T tq 3 20 gate F gate T fv 5 2 6 T tq 3 20 F gate T ng
fv 5 2 6 T tp 3 20 gate T ng fv 0 2 5 T tq 4 5 gate T fv 0 2 5 T tp 4 5 gate F gate T fv 0 2 5 T tp 4 5 F gate T ng fv
0 2 5 T tq 4 5 gate T fv 0 2 3 T tp 4 12 gate T ng fv 0 2 3 T tq 4 12 gate F gate T fv 0 2 3 T tp 4 12 F gate T ng fv
0 2 3 T tq 4 12 gate T ng fv 0 2 6 T tq 4 11 gate T fv 0 2 6 T tp 4 11 gate F gate T fv 0 2 6 T tp 4 11 F gate T ng fv
0 2 6 T tq 4 11 gate T ng fv 0 2 3 T tq 4 14 gate F gate T fv 0 2 3 T tp 4 14 F gate T ng fv 0 2 3 T tq 4 14 gate T fv
0 2 3 T tq 4 15 gate T ng fv 0 2 3 T tp 4 15 gate F gate T fv 0 2 3 T tq 4 15 F gate T ng fv 0 2 3 T tp 4 15 gate T fv
0 2 5 T tq 4 15 gate T ng fv 0 2 5 T tp 4 15 gate F gate T fv 0 2 5 T tq 4 15 F gate T ng fv 0 2 5 T tp 4 15 gate T fv
0 2 5 T tp 4 15 gate T ng fv 0 2 5 T tq 4 15 gate F gate T fv 0 2 5 T tp 4 15 F gate T ng fv 0 2 5 T tq 4 15 gate T fv
0 2 6 T tq 4 19 gate T ng fv 0 2 6 T tp 4 19 gate F gate T fv 0 2 6 T tq 4 19 F gate T ng fv 0 2 6 T tp 4 19 gate T fv
1 2 6 T tp 4 5 gate T ng fv 1 2 6 T tq 4 5 gate F gate T fv 1 2 6 T tp 4 5 F gate T ng fv 1 2 6 T tq 4 5 gate T ng fv
1 4 6 T tp 4 5 gate F gate T fv 1 4 6 T tq 4 5 F gate T ng fv 1 4 6 T tp 4 5 gate T fv 1 3 4 T tq 4 7 gate T ng fv 1 3
4 T tp 4 7 gate F gate T fv 1 3 4 T tq 4 7 F gate T ng fv 1 3 4 T tp 4 7 gate T fv 1 3 4 T tq 4 8 gate T ng fv 1 3 4 T
tp 4 8 gate F gate T fv 1 3 4 T tq 4 8 F gate T ng fv 1 3 4 T tp 4 8 gate T fv 1 2 3 T tp 4 13 gate F gate T fv 1 2 3
T tp 4 13 F gate T ng fv 1 2 3 T tq 4 13 gate T fv 1 3 4 T tp 4 11 gate T ng fv 1 3 4 T tq 4 11 gate F gate T fv 1 3 4
T tp 4 11 F gate T ng fv 1 3 4 T tq 4 11 gate T ng fv 1 2 3 T tq 4 15 gate F gate T fv 1 2 3 T tp 4 15 F gate T ng fv
1 2 3 T tq 4 15 gate T ng fv 1 2 3 T tp 4 16 gate F gate T fv 1 2 3 T tq 4 16 F gate T ng fv 1 2 3 T tp 4 16 gate T fv
1 2 6 T tq 4 13 gate T ng fv 1 2 6 T tp 4 13 gate F gate T fv 1 2 6 T tq 4 13 F gate T ng fv 1 2 6 T tp 4 13 gate T fv
1 4 6 T tq 4 14 gate F gate T fv 1 4 6 T tq 4 14 F gate T ng fv 1 4 6 T tp 4 14 gate T ng fv 1 2 6 T tp 4 19 gate T fv
1 2 6 T tq 4 19 gate F gate T fv 1 2 6 T tq 4 19 F gate T ng fv 1 2 6 T tp 4 19 gate T ng fv 6 0 1 T tq 4 8 gate T fv
6 0 1 T tp 4 8 gate F gate T fv 6 0 1 T tp 4 8 F gate T ng fv 6 0 1 T tq 4 8 gate T ng fv 6 0 1 T tp 4 8 gate T fv 6 0
1 T tq 4 8 gate F gate T fv 6 0 1 T tq 4 8 F gate T ng fv 6 0 1 T tp 4 8 gate T ng fv 6 0 1 T tq 4 13 gate T fv 6 0 1
T tp 4 13 gate F gate T fv 6 0 1 T tp 4 13 F gate T ng fv 6 0 1 T tq 4 13 gate T ng fv 6 0 1 T tq 4 14 gate F gate T
fv 6 0 1 T tp 4 14 F gate T ng fv 6 0 1 T tq 4 14 gate T fv 7 0 1 T tq 4 14 gate T ng fv 7 0 1 T tp 4 14 gate F gate T
fv 7 0 1 T tq 4 14 F gate T ng fv 7 0 1 T tp 4 14 gate T fv 7 0 1 T tp 4 14 gate T ng fv 7 0 1 T tq 4 14 gate F gate T
fv 7 0 1 T tp 4 14 F gate T ng fv 7 0 1 T tq 4 14 gate T fv 7 0 1 T tp 4 16 gate F gate T fv 7 0 1 T tp 4 16 F gate T
ng fv 7 0 1 T tq 4 16 gate T fv 2 1 3 T tq 4 9 gate T ng fv 2 1 3 T tp 4 9 gate F gate T fv 2 1 3 T tq 4 9 F gate T ng
fv 2 1 3 T tp 4 9 gate T fv 2 1 3 T tp 4 9 gate T ng fv 2 1 3 T tq 4 9 gate F gate T fv 2 1 3 T tp 4 9 F gate T ng fv
2 1 3 T tq 4 9 gate T fv 2 1 3 T tp 4 11 gate T ng fv 2 1 3 T tq 4 11 gate F gate T fv 2 1 3 T tp 4 11 F gate T ng fv
2 1 3 T tq 4 11 gate T ng fv 2 1 3 T tp 4 16 gate F gate T fv 2 1 3 T tq 4 16 F gate T ng fv 2 1 3 T tp 4 16 gate T fv
2 1 4 T tq 4 19 gate T ng fv 2 1 4 T tp 4 19 gate F gate T fv 2 1 4 T tq 4 19 F gate T ng fv 2 1 4 T tp 4 19 gate T fv
2 1 4 T tp 4 19 gate T ng fv 2 1 4 T tq 4 19 gate F gate T fv 2 1 4 T tp 4 19 F gate T ng fv 2 1 4 T tq 4 19 gate T ng
fv 2 3 4 T tq 4 11 gate T fv 2 3 4 T tp 4 11 gate F gate T fv 2 3 4 T tp 4 11 F gate T ng fv 2 3 4 T tq 4 11 gate T fv
3 1 3 T tq 4 8 gate T ng fv 3 1 3 T tp 4 8 gate F gate T fv 3 1 3 T tq 4 8 F gate T ng fv 3 1 3 T tp 4 8 gate T fv 3 1
3 T tp 4 8 gate T ng fv 3 1 3 T tq 4 8 gate F gate T fv 3 1 3 T tp 4 8 F gate T ng fv 3 1 3 T tq 4 8 gate T ng fv 3 1
5 T tq 4 7 gate T fv 3 1 5 T tp 4 7 gate F gate T fv 3 1 5 T tp 4 7 F gate T ng fv 3 1 5 T tq 4 7 gate T ng fv 3 1 5 T
tp 4 7 gate T fv 3 1 5 T tq 4 7 gate F gate T fv 3 1 5 T tq 4 7 F gate T ng fv 3 1 5 T tp 4 7 gate T ng fv 3 1 3 T tp
4 9 gate F gate T fv 3 1 3 T tq 4 9 F gate T ng fv 3 1 3 T tp 4 9 gate T ng fv 3 1 3 T tq 4 15 gate F gate T fv 3 1 3
T tp 4 15 F gate T ng fv 3 1 3 T tq 4 15 gate T fv 3 1 5 T tq 4 14 gate F gate T fv 3 1 5 T tq 4 14 F gate T ng fv 3 1
5 T tp 4 14 gate T fv 3 1 5 T tp 4 14 gate T ng fv 3 1 5 T tq 4 14 gate F gate T fv 3 1 5 T tp 4 14 F gate T ng fv 3 1
5 T tq 4 14 gate T ng fv 3 1 5 T tq 4 15 gate F gate T fv 3 1 5 T tp 4 15 F gate T ng fv 3 1 5 T tq 4 15 gate T fv 7 0
4 T tp 4 5 gate F gate T fv 7 0 4 T tp 4 5 F gate T ng fv 7 0 4 T tq 4 5 gate T fv 3 2 3 T tq 4 14 gate T ng fv 3 2 3
T tp 4 14 gate F gate T fv 3 2 3 T tq 4 14 F gate T ng fv 3 2 3 T tp 4 14 gate T fv 3 2 3 T tp 4 14 gate T ng fv 3 2 3
T tq 4 14 gate F gate T fv 3 2 3 T tp 4 14 F gate T ng fv 3 2 3 T tq 4 14 gate T ng fv 3 3 5 T tq 4 11 gate T fv 3 3 5
T tp 4 11 gate F gate T fv 3 3 5 T tp 4 11 F gate T ng fv 3 3 5 T tq 4 11 gate T fv 5 0 6 T tq 4 8 gate T ng fv 5 0 6
T tp 4 8 gate F gate T fv 5 0 6 T tq 4 8 F gate T ng fv 5 0 6 T tp 4 8 gate T ng fv 5 0 6 T tq 4 8 gate F gate T fv 5
0 6 T tp 4 8 F gate T ng fv 5 0 6 T tq 4 8 gate T fv 4 2 5 T tp 4 5 gate F gate T fv 4 2 5 T tp 4 5 F gate T ng fv 4 2
5 T tq 4 5 gate T fv 4 0 6 T tp 4 19"

/-- Names, chunk 12. -/
def namesA12 : List V := prefix_terms% V V "
gate T ng fv 4 0 6 T tq 4 19 gate F gate T fv 4 0 6 T tp 4 19 F gate T ng fv 4 0 6 T tq 4 19 gate T ng fv 5 0 6 T tq 4
14 gate T fv 5 0 6 T tp 4 14 gate F gate T fv 5 0 6 T tp 4 14 F gate T ng fv 5 0 6 T tq 4 14 gate T ng fv 5 0 6 T tq 4
7 gate T fv 5 0 6 T tp 4 7 gate F gate T fv 5 0 6 T tp 4 7 F gate T ng fv 5 0 6 T tq 4 7 gate T ng fv 5 4 6 T tp 4 5
gate F gate T fv 5 4 6 T tq 4 5 F gate T ng fv 5 4 6 T tp 4 5 gate T fv 5 4 6 T tp 4 5 gate F gate T fv 5 4 6 T tp 4 5
F gate T ng fv 5 4 6 T tq 4 5 gate T ng fv 5 0 6 T tq 4 19 gate T fv 5 0 6 T tp 4 19 gate F gate T fv 5 0 6 T tp 4 19
F gate T ng fv 5 0 6 T tq 4 19 gate T ng fv 5 0 6 T tp 4 19 gate T fv 5 0 6 T tq 4 19 gate F gate T fv 5 0 6 T tq 4 19
F gate T ng fv 5 0 6 T tp 4 19 gate T ng fv 6 1 5 T tp 4 5 gate F gate T fv 6 1 5 T tq 4 5 F gate T ng fv 6 1 5 T tp 4
5 gate T ng fv 4 2 5 T tp 4 11 gate T fv 4 2 5 T tq 4 11 gate F gate T fv 4 2 5 T tq 4 11 F gate T ng fv 4 2 5 T tp 4
11 gate T ng fv 4 2 6 T tq 4 11 gate T fv 4 2 6 T tp 4 11 gate F gate T fv 4 2 6 T tp 4 11 F gate T ng fv 4 2 6 T tq 4
11 gate T fv 6 1 5 T tq 4 7 gate T ng fv 6 1 5 T tp 4 7 gate F gate T fv 6 1 5 T tq 4 7 F gate T ng fv 6 1 5 T tp 4 7
gate T fv 5 2 6 T tp 4 11 gate T ng fv 5 2 6 T tq 4 11 gate F gate T fv 5 2 6 T tp 4 11 F gate T ng fv 5 2 6 T tq 4 11
gate T fv 5 4 6 T tp 4 14 gate T ng fv 5 4 6 T tq 4 14 gate F gate T fv 5 4 6 T tp 4 14 F gate T ng fv 5 4 6 T tq 4 14
gate T ng fv 5 2 6 T tp 4 19 gate T fv 5 2 6 T tq 4 19 gate F gate T fv 5 2 6 T tq 4 19 F gate T ng fv 5 2 6 T tp 4 19
gate T fv 5 4 6 T tq 4 15 gate F gate T fv 5 4 6 T tq 4 15 F gate T ng fv 5 4 6 T tp 4 15 gate T ng fv 0 2 6 T tp 5 7
gate T fv 0 2 6 T tq 5 7 gate F gate T fv 0 2 6 T tq 5 7 F gate T ng fv 0 2 6 T tp 5 7 gate T ng fv 0 2 6 T tp 5 8
gate T fv 0 2 6 T tq 5 8 gate F gate T fv 0 2 6 T tq 5 8 F gate T ng fv 0 2 6 T tp 5 8 gate T ng fv 0 2 6 T tq 5 11
gate T fv 0 2 6 T tp 5 11 gate F gate T fv 0 2 6 T tp 5 11 F gate T ng fv 0 2 6 T tq 5 11 gate T ng fv 0 2 6 T tp 5 11
gate T fv 0 2 6 T tq 5 11 gate F gate T fv 0 2 6 T tq 5 11 F gate T ng fv 0 2 6 T tp 5 11 gate T fv 0 2 3 T tq 5 14
gate T ng fv 0 2 3 T tp 5 14 gate F gate T fv 0 2 3 T tq 5 14 F gate T ng fv 0 2 3 T tp 5 14 gate T ng fv 0 2 3 T tp 5
15 gate F gate T fv 0 2 3 T tq 5 15 F gate T ng fv 0 2 3 T tp 5 15 gate T ng fv 0 2 6 T tq 5 13 gate F gate T fv 0 2 6
T tp 5 13 F gate T ng fv 0 2 6 T tq 5 13 gate T ng fv 0 2 6 T tp 5 13 gate T fv 0 2 6 T tq 5 13 gate F gate T fv 0 2 6
T tq 5 13 F gate T ng fv 0 2 6 T tp 5 13 gate T fv 0 2 6 T tp 5 15 gate T ng fv 0 2 6 T tq 5 15 gate F gate T fv 0 2 6
T tp 5 15 F gate T ng fv 0 2 6 T tq 5 15 gate T fv 1 2 6 T tq 5 7 gate T ng fv 1 2 6 T tp 5 7 gate F gate T fv 1 2 6 T
tq 5 7 F gate T ng fv 1 2 6 T tp 5 7 gate T fv 1 2 6 T tp 5 7 gate T ng fv 1 2 6 T tq 5 7 gate F gate T fv 1 2 6 T tp
5 7 F gate T ng fv 1 2 6 T tq 5 7 gate T fv 1 3 4 T tq 5 7 gate T ng fv 1 3 4 T tp 5 7 gate F gate T fv 1 3 4 T tq 5 7
F gate T ng fv 1 3 4 T tp 5 7 gate T fv 1 3 4 T tp 5 7 gate T ng fv 1 3 4 T tq 5 7 gate F gate T fv 1 3 4 T tp 5 7 F
gate T ng fv 1 3 4 T tq 5 7 gate T fv 1 2 6 T tq 5 8 gate T ng fv 1 2 6 T tp 5 8 gate F gate T fv 1 2 6 T tq 5 8 F
gate T ng fv 1 2 6 T tp 5 8 gate T fv 1 2 6 T tp 5 8 gate T ng fv 1 2 6 T tq 5 8 gate F gate T fv 1 2 6 T tp 5 8 F
gate T ng fv 1 2 6 T tq 5 8 gate T fv 1 3 4 T tp 5 8 gate F gate T fv 1 3 4 T tp 5 8 F gate T ng fv 1 3 4 T tq 5 8
gate T fv 1 2 6 T tq 5 9 gate T ng fv 1 2 6 T tp 5 9 gate F gate T fv 1 2 6 T tq 5 9 F gate T ng fv 1 2 6 T tp 5 9
gate T fv 1 2 6 T tq 5 11 gate T ng fv 1 2 6 T tp 5 11 gate F gate T fv 1 2 6 T tq 5 11 F gate T ng fv 1 2 6 T tp 5 11
gate T fv 1 2 6 T tp 5 11 gate T ng fv 1 2 6 T tq 5 11 gate F gate T fv 1 2 6 T tp 5 11 F gate T ng fv 1 2 6 T tq 5 11
gate T ng fv 1 2 3 T tp 5 14 gate F gate T fv 1 2 3 T tq 5 14 F gate T ng fv 1 2 3 T tp 5 14 gate T ng fv 1 2 3 T tq 5
16 gate T fv 1 2 3 T tp 5 16 gate F gate T fv 1 2 3 T tp 5 16 F gate T ng fv 1 2 3 T tq 5 16 gate T ng fv 1 2 6 T tq 5
15 gate T fv 1 2 6 T tp 5 15 gate F gate T fv 1 2 6 T tp 5 15 F gate T ng fv 1 2 6 T tq 5 15 gate T fv 1 4 6 T tq 5 14
gate T ng fv 1 4 6 T tp 5 14 gate F gate T fv 1 4 6 T tq 5 14 F gate T ng fv 1 4 6 T tp 5 14 gate T fv 1 4 6 T tp 5 14
gate T ng fv 1 4 6 T tq 5 14 gate F gate T fv 1 4 6 T tp 5 14 F gate T ng fv 1 4 6 T tq 5 14 gate T ng fv 1 2 6 T tq 5
19 gate T fv 1 2 6 T tp 5 19 gate F gate T fv 1 2 6 T tp 5 19 F gate T ng fv 1 2 6 T tq 5 19 gate T ng fv 1 2 6 T tp 5
19 gate T fv 1 2 6 T tq 5 19 gate F gate T fv 1 2 6 T tq 5 19 F gate T ng fv 1 2 6 T tp 5 19 gate T fv 1 4 6 T tq 5 15
gate T ng fv 1 4 6 T tp 5 15 gate F gate T fv 1 4 6 T tq 5 15 F gate T ng fv 1 4 6 T tp 5 15 gate T ng fv 6 0 1 T tp 5
14 gate T fv 6 0 1 T tq 5 14 gate F gate T fv 6 0 1 T tq 5 14 F gate T ng fv 6 0 1 T tp 5 14 gate T ng fv 6 0 1 T tq 5
15 gate T fv 6 0 1 T tp 5 15 gate F gate T fv 6 0 1 T tp 5 15 F gate T ng fv 6 0 1 T tq 5 15 gate T fv 2 1 3 T tp 5 9
gate T ng fv 2 1 3 T tq 5 9 gate F gate T fv 2 1 3 T tp 5 9 F gate T ng fv 2 1 3 T tq 5 9 gate T ng fv 2 3 4 T tq 5 7
gate T fv 2 3 4 T tp 5 7 gate F gate T fv 2 3 4 T tp 5 7 F gate T ng fv 2 3 4 T tq 5 7 gate T ng fv 2 3 4 T tp 5 7
gate T fv 2 3 4 T tq 5 7 gate F gate T fv 2 3 4 T tq 5 7 F gate T ng fv 2 3 4 T tp 5 7 gate T fv 2 1 3 T tq 5 15 gate
T ng fv 2 1 3 T tp 5 15 gate F gate T fv 2 1 3 T tq 5 15 F gate T ng fv 2 1 3 T tp 5 15 gate T fv 2 1 3 T tp 5 15 gate
T ng fv 2 1 3 T tq 5 15 gate F gate T fv 2 1 3 T tp 5 15 F gate T ng fv 2 1 3 T tq 5 15 gate T fv 2 1 3 T tp 5 16 gate
T ng fv 2 1 3 T tq 5 16 gate F gate T fv 2 1 3 T tp 5 16 F gate T ng fv 2 1 3 T tq 5 16 gate T ng fv 2 3 4 T tq 5 11
gate T fv 2 3 4 T tp 5 11 gate F gate T fv 2 3 4 T tp 5 11 F gate T ng fv 2 3 4 T tq 5 11 gate T ng fv 2 3 4 T tp 5 11
gate T fv 2 3 4 T tq 5 11 gate F gate T fv 2 3 4 T tq 5 11 F gate T ng fv 2 3 4 T tp 5 11 gate T fv 2 3 4 T tq 5 17
gate T ng fv 2 3 4 T tp 5 17 gate F gate T fv 2 3 4 T tq 5 17 F gate T ng fv 2 3 4 T tp 5 17 gate T fv 2 3 4 T tq 5 19
gate T ng fv 2 3 4 T tp 5 19 gate F gate T fv 2 3 4 T tq 5 19 F gate T ng fv 2 3 4 T tp 5 19 gate T fv 2 3 4 T tp 5 19
gate F gate T fv 2 3 4 T tp 5 19 F gate T ng fv 2 3 4 T tq 5 19 gate T ng br 0 3 4 5 T tp 5 11 gate T br 0 3 4 5 T tq
5 11 gate F gate T br 0 3 4 5 T tq 5 11 F gate T ng br 0 3 4 5 T tp 5 11 gate T ng fv 4 0 6 T tp 3 5 gate T fv 4 0 6 T
tq 3 5 gate F gate T fv 4 0 6 T tq 3 5 F gate T ng fv 4 0 6 T tp 3 5 gate T fv 5 0 6 T tp 3 5 gate T ng fv 5 0 6 T tq
3 5 gate F gate T fv 5 0 6 T tp 3 5 F gate T ng fv 5 0 6 T tq 3 5 gate T fv 3 1 3 T tp 5 15 gate T ng fv 3 1 3 T tq 5
15 gate F gate T fv 3 1 3 T tp 5 15 F gate T ng fv 3 1 3 T tq 5 15 gate T fv 3 3 5 T tp 5 7 gate F gate T fv 3 3 5 T
tp 5 7 F gate T ng fv 3 3 5 T tq 5 7 gate T fv 3 1 3 T tp 5 16 gate T ng fv 3 1 3 T tq 5 16 gate F gate T fv 3 1 3 T
tp 5 16 F gate T ng fv 3 1 3 T tq 5 16 gate T fv 3 1 5 T tq 5 14 gate T ng fv 3 1 5 T tp 5 14 gate F gate T fv 3 1 5 T
tq 5 14 F gate T ng fv 3 1 5 T tp 5 14 gate T fv 3 1 5 T tp 5 14 gate T ng fv 3 1 5 T tq 5 14 gate F gate T fv 3 1 5 T
tp 5 14 F gate T ng fv 3 1 5 T tq 5 14 gate T fv 3 2 3 T tq 5 14 gate T ng fv 3 2 3 T tp 5 14 gate F gate T fv 3 2 3 T
tq 5 14 F gate T ng fv 3 2 3 T tp 5 14 gate T fv 3 2 3 T tp 5 14 gate T ng fv 3 2 3 T tq 5 14 gate F gate T fv 3 2 3 T
tp 5 14 F gate T ng fv 3 2 3 T tq 5 14 gate T ng fv 7 0 6 T tp 3 5 gate T fv 7 0 6 T tq 3 5 gate F gate T fv 7 0 6 T
tq 3 5 F gate T ng fv 7 0 6 T tp 3 5 gate T ng fv 3 3 5 T tp 5 13 gate T fv 3 3 5 T tq 5 13 gate F gate T fv 3 3 5 T
tq 5 13 F gate T ng fv 3 3 5 T tp 5 13 gate T fv 7 0 4 T tq 5 8 gate T ng fv 7 0 4 T tp 5 8 gate F gate T fv 7 0 4 T
tq 5 8 F gate T ng fv 7 0 4 T tp 5 8 gate T fv 7 0 4 T tq 5 9 gate T ng fv 7 0 4 T tp 5 9 gate F gate T fv 7 0 4 T tq
5 9 F gate T ng fv 7 0 4 T tp 5 9 gate T fv 7 0 4 T tp 5 9 gate F gate T fv 7 0 4 T tp 5 9 F gate T ng fv 7 0 4 T tq 5
9 gate T fv 7 0 4 T tq 5 14 gate T ng fv 7 0 4 T tp 5 14"

/-- Names, chunk 13. -/
def namesA13 : List V := prefix_terms% V V "
gate F gate T fv 7 0 4 T tq 5 14 F gate T ng fv 7 0 4 T tp 5 14 gate T fv 7 0 4 T tp 5 14 gate T ng fv 7 0 4 T tq 5 14
gate F gate T fv 7 0 4 T tp 5 14 F gate T ng fv 7 0 4 T tq 5 14 gate T fv 7 0 4 T tq 5 15 gate F gate T fv 7 0 4 T tq
5 15 F gate T ng fv 7 0 4 T tp 5 15 gate T fv 7 0 4 T tp 5 15 gate T ng fv 7 0 4 T tq 5 15 gate F gate T fv 7 0 4 T tp
5 15 F gate T ng fv 7 0 4 T tq 5 15 gate T fv 7 0 4 T tq 5 11 gate T ng fv 7 0 4 T tp 5 11 gate F gate T fv 7 0 4 T tq
5 11 F gate T ng fv 7 0 4 T tp 5 11 gate T fv 7 0 4 T tp 5 11 gate T ng fv 7 0 4 T tq 5 11 gate F gate T fv 7 0 4 T tp
5 11 F gate T ng fv 7 0 4 T tq 5 11 gate T ng fv 7 0 4 T tq 5 13 gate T fv 7 0 4 T tp 5 13 gate F gate T fv 7 0 4 T tp
5 13 F gate T ng fv 7 0 4 T tq 5 13 gate T ng fv 7 0 4 T tp 5 19 gate F gate T fv 7 0 4 T tq 5 19 F gate T ng fv 7 0 4
T tp 5 19 gate T fv 7 0 4 T tq 5 20 gate T ng fv 7 0 4 T tp 5 20 gate F gate T fv 7 0 4 T tq 5 20 F gate T ng fv 7 0 4
T tp 5 20 gate T fv 3 2 5 T tp 5 16 gate T ng fv 3 2 5 T tq 5 16 gate F gate T fv 3 2 5 T tp 5 16 F gate T ng fv 3 2 5
T tq 5 16 gate T ng fv 4 0 6 T tp 4 5 gate T fv 4 0 6 T tq 4 5 gate F gate T fv 4 0 6 T tq 4 5 F gate T ng fv 4 0 6 T
tp 4 5 gate T fv 5 0 6 T tq 4 5 gate T ng fv 5 0 6 T tp 4 5 gate F gate T fv 5 0 6 T tq 4 5 F gate T ng fv 5 0 6 T tp
4 5 gate T fv 4 0 5 T tq 5 9 gate T ng fv 4 0 5 T tp 5 9 gate F gate T fv 4 0 5 T tq 5 9 F gate T ng fv 4 0 5 T tp 5 9
gate T fv 4 0 5 T tp 5 9 gate T ng fv 4 0 5 T tq 5 9 gate F gate T fv 4 0 5 T tp 5 9 F gate T ng fv 4 0 5 T tq 5 9
gate T fv 4 0 5 T tp 5 13 gate T ng fv 4 0 5 T tq 5 13 gate F gate T fv 4 0 5 T tp 5 13 F gate T ng fv 4 0 5 T tq 5 13
gate T fv 4 0 6 T tp 5 19 gate T ng fv 4 0 6 T tq 5 19 gate F gate T fv 4 0 6 T tp 5 19 F gate T ng fv 4 0 6 T tq 5 19
gate T ng fv 5 0 6 T tq 5 14 gate T fv 5 0 6 T tp 5 14 gate F gate T fv 5 0 6 T tp 5 14 F gate T ng fv 5 0 6 T tq 5 14
gate T ng fv 5 0 6 T tq 5 20 gate T fv 5 0 6 T tp 5 20 gate F gate T fv 5 0 6 T tp 5 20 F gate T ng fv 5 0 6 T tq 5 20
gate T fv 5 2 6 T tp 5 8 gate F gate T fv 5 2 6 T tp 5 8 F gate T ng fv 5 2 6 T tq 5 8 gate T fv 7 1 4 T tp 5 7 gate F
gate T fv 7 1 4 T tp 5 7 F gate T ng fv 7 1 4 T tq 5 7 gate T ng fv 7 1 4 T tp 5 7 gate T fv 7 1 4 T tq 5 7 gate F
gate T fv 7 1 4 T tq 5 7 F gate T ng fv 7 1 4 T tp 5 7 gate T ng fv 4 2 6 T tq 5 11 gate T fv 4 2 6 T tp 5 11 gate F
gate T fv 4 2 6 T tp 5 11 F gate T ng fv 4 2 6 T tq 5 11 gate T ng fv 4 2 6 T tq 5 12 gate F gate T fv 4 2 6 T tp 5 12
F gate T ng fv 4 2 6 T tq 5 12 gate T fv 4 2 6 T tq 5 12 gate F gate T fv 4 2 6 T tq 5 12 F gate T ng fv 4 2 6 T tp 5
12 gate T fv 4 2 6 T tp 5 15 gate T ng fv 4 2 6 T tq 5 15 gate F gate T fv 4 2 6 T tp 5 15 F gate T ng fv 4 2 6 T tq 5
15 gate T ng fv 4 2 6 T tq 5 16 gate F gate T fv 4 2 6 T tp 5 16 F gate T ng fv 4 2 6 T tq 5 16 gate T fv 4 2 6 T tp 5
19 gate T ng fv 4 2 6 T tq 5 19 gate F gate T fv 4 2 6 T tp 5 19 F gate T ng fv 4 2 6 T tq 5 19 gate T fv 6 1 5 T tq 5
7 gate T ng fv 6 1 5 T tp 5 7 gate F gate T fv 6 1 5 T tq 5 7 F gate T ng fv 6 1 5 T tp 5 7 gate T fv 5 2 6 T tq 5 11
gate T ng fv 5 2 6 T tp 5 11 gate F gate T fv 5 2 6 T tq 5 11 F gate T ng fv 5 2 6 T tp 5 11 gate T fv 5 2 6 T tp 5 11
gate T ng fv 5 2 6 T tq 5 11 gate F gate T fv 5 2 6 T tp 5 11 F gate T ng fv 5 2 6 T tq 5 11 gate T ng fv 5 2 6 T tq 5
15 gate T fv 5 2 6 T tp 5 15 gate F gate T fv 5 2 6 T tp 5 15 F gate T ng fv 5 2 6 T tq 5 15 gate T ng fv 5 2 6 T tp 5
15 gate T fv 5 2 6 T tq 5 15 gate F gate T fv 5 2 6 T tq 5 15 F gate T ng fv 5 2 6 T tp 5 15 gate T ng fv 5 2 6 T tp 5
7 gate T fv 5 2 6 T tq 5 7 gate F gate T fv 5 2 6 T tq 5 7 F gate T ng fv 5 2 6 T tp 5 7 gate T fv 5 2 6 T tq 5 9 gate
F gate T fv 5 2 6 T tq 5 9 F gate T ng fv 5 2 6 T tp 5 9 gate T fv 5 2 6 T tp 5 9 gate T ng fv 5 2 6 T tq 5 9 gate F
gate T fv 5 2 6 T tp 5 9 F gate T ng fv 5 2 6 T tq 5 9 gate T ng fv 5 2 6 T tp 5 16 gate T fv 5 2 6 T tq 5 16 gate F
gate T fv 5 2 6 T tq 5 16 F gate T ng fv 5 2 6 T tp 5 16 gate T fv 5 4 6 T tq 5 14 gate F gate T fv 5 4 6 T tq 5 14 F
gate T ng fv 5 4 6 T tp 5 14 gate T ng fv 5 2 6 T tq 5 19 gate T fv 5 2 6 T tp 5 19 gate F gate T fv 5 2 6 T tp 5 19 F
gate T ng fv 5 2 6 T tq 5 19 gate T fv 5 2 6 T tq 5 19 gate F gate T fv 5 2 6 T tq 5 19 F gate T ng fv 5 2 6 T tp 5 19
gate T fv 5 4 6 T tq 5 15 gate T ng fv 5 4 6 T tp 5 15 gate F gate T fv 5 4 6 T tq 5 15 F gate T ng fv 5 4 6 T tp 5 15
gate T fv 5 4 6 T tp 5 15 gate T ng fv 5 4 6 T tq 5 15 gate F gate T fv 5 4 6 T tp 5 15 F gate T ng fv 5 4 6 T tq 5 15
gate T ng fv 6 1 5 T tq 5 11 gate F gate T fv 6 1 5 T tp 5 11 F gate T ng fv 6 1 5 T tq 5 11 gate T ng fv 6 1 5 T tq 5
14 gate T fv 6 1 5 T tp 5 14 gate F gate T fv 6 1 5 T tp 5 14 F gate T ng fv 6 1 5 T tq 5 14 gate T ng fv 6 1 5 T tp 5
14 gate T fv 6 1 5 T tq 5 14 gate F gate T fv 6 1 5 T tq 5 14 F gate T ng fv 6 1 5 T tp 5 14 gate T fv 0 2 6 T tq 7 19
gate T ng fv 0 2 6 T tp 7 19 gate F gate T fv 0 2 6 T tq 7 19 F gate T ng fv 0 2 6 T tp 7 19 gate T fv 1 3 4 T tq 7 9
gate T ng fv 1 3 4 T tp 7 9 gate F gate T fv 1 3 4 T tq 7 9 F gate T ng fv 1 3 4 T tp 7 9 gate T fv 1 3 4 T tp 7 9
gate F gate T fv 1 3 4 T tp 7 9 F gate T ng fv 1 3 4 T tq 7 9 gate T ng fv 1 2 6 T tp 7 13 gate F gate T fv 1 2 6 T tq
7 13 F gate T ng fv 1 2 6 T tp 7 13 gate T fv 1 2 6 T tp 7 13 gate F gate T fv 1 2 6 T tp 7 13 F gate T ng fv 1 2 6 T
tq 7 13 gate T fv 1 3 4 T tq 7 13 gate T ng fv 1 3 4 T tp 7 13 gate F gate T fv 1 3 4 T tq 7 13 F gate T ng fv 1 3 4 T
tp 7 13 gate T fv 1 3 4 T tp 7 13 gate F gate T fv 1 3 4 T tp 7 13 F gate T ng fv 1 3 4 T tq 7 13 gate T fv 1 3 4 T tq
7 14 gate T ng fv 1 3 4 T tp 7 14 gate F gate T fv 1 3 4 T tq 7 14 F gate T ng fv 1 3 4 T tp 7 14 gate T fv 1 3 4 T tp
7 14 gate T ng fv 1 3 4 T tq 7 14 gate F gate T fv 1 3 4 T tp 7 14 F gate T ng fv 1 3 4 T tq 7 14 gate T ng fv 1 3 4 T
tp 7 19 gate T fv 1 3 4 T tq 7 19 gate F gate T fv 1 3 4 T tq 7 19 F gate T ng fv 1 3 4 T tp 7 19 gate T ng fv 1 3 4 T
tq 7 20 gate T fv 1 3 4 T tp 7 20 gate F gate T fv 1 3 4 T tp 7 20 F gate T ng fv 1 3 4 T tq 7 20 gate T fv 2 1 3 T tq
7 9 gate T ng fv 2 1 3 T tp 7 9 gate F gate T fv 2 1 3 T tq 7 9 F gate T ng fv 2 1 3 T tp 7 9 gate T fv 2 1 3 T tq 7
16 gate T ng fv 2 1 3 T tp 7 16 gate F gate T fv 2 1 3 T tq 7 16 F gate T ng fv 2 1 3 T tp 7 16 gate T ng fv 2 3 4 T
tq 7 14 gate T fv 2 3 4 T tp 7 14 gate F gate T fv 2 3 4 T tp 7 14 F gate T ng fv 2 3 4 T tq 7 14 gate T ng fv 2 3 4 T
tp 7 14 gate T fv 2 3 4 T tq 7 14 gate F gate T fv 2 3 4 T tq 7 14 F gate T ng fv 2 3 4 T tp 7 14 gate T fv 2 3 4 T tp
7 17 gate T ng fv 2 3 4 T tq 7 17 gate F gate T fv 2 3 4 T tp 7 17 F gate T ng fv 2 3 4 T tq 7 17 gate T fv 2 3 4 T tq
7 19 gate T ng fv 2 3 4 T tp 7 19 gate F gate T fv 2 3 4 T tq 7 19 F gate T ng fv 2 3 4 T tp 7 19 gate T fv 3 1 5 T tq
7 14 gate T ng fv 3 1 5 T tp 7 14 gate F gate T fv 3 1 5 T tq 7 14 F gate T ng fv 3 1 5 T tp 7 14 gate T fv 4 0 5 T tq
7 9 gate T ng fv 4 0 5 T tp 7 9 gate F gate T fv 4 0 5 T tq 7 9 F gate T ng fv 4 0 5 T tp 7 9 gate T fv 4 0 5 T tp 7 9
gate F gate T fv 4 0 5 T tp 7 9 F gate T ng fv 4 0 5 T tq 7 9 gate T ng fv 5 0 6 T tq 7 14 gate T fv 5 0 6 T tp 7 14
gate F gate T fv 5 0 6 T tp 7 14 F gate T ng fv 5 0 6 T tq 7 14 gate T fv 5 2 6 T tq 7 13 gate F gate T fv 5 2 6 T tq
7 13 F gate T ng fv 5 2 6 T tp 7 13 gate T fv 5 2 6 T tq 7 17 gate F gate T fv 5 2 6 T tq 7 17 F gate T ng fv 5 2 6 T
tp 7 17 gate T ng fv 7 1 4 T tq 7 16 gate F gate T fv 7 1 4 T tp 7 16 F gate T ng fv 7 1 4 T tq 7 16 gate T ng fv 6 1
5 T tq 7 14 gate T fv 6 1 5 T tp 7 14 gate F gate T fv 6 1 5 T tp 7 14 F gate T ng fv 6 1 5 T tq 7 14 gate T ng fv 6 1
5 T tp 7 15 gate T fv 6 1 5 T tq 7 15 gate F gate T fv 6 1 5 T tq 7 15 F gate T ng fv 6 1 5 T tp 7 15 gate T ng fv 0 2
6 T tq 8 12 gate T fv 0 2 6 T tp 8 12 gate F gate T fv 0 2 6 T tp 8 12 F gate T ng fv 0 2 6 T tq 8 12 gate T fv 1 3 4
T tq 8 9 gate T ng fv 1 3 4 T tp 8 9 gate F gate T fv 1 3 4 T tq 8 9 F gate T ng fv 1 3 4 T tp 8 9 gate T fv 1 3 4 T
tq 8 11 gate T ng fv 1 3 4 T tp 8 11 gate F gate T fv 1 3 4 T tq 8 11 F gate T ng fv 1 3 4 T tp 8 11 gate T fv 1 2 6 T
tq 8 13 gate T ng fv 1 2 6 T tp 8 13"

/-- Names, chunk 14. -/
def namesA14 : List V := prefix_terms% V V "
gate F gate T fv 1 2 6 T tq 8 13 F gate T ng fv 1 2 6 T tp 8 13 gate T fv 1 3 4 T tq 8 14 gate T ng fv 1 3 4 T tp 8 14
gate F gate T fv 1 3 4 T tq 8 14 F gate T ng fv 1 3 4 T tp 8 14 gate T fv 1 3 4 T tp 8 14 gate T ng fv 1 3 4 T tq 8 14
gate F gate T fv 1 3 4 T tp 8 14 F gate T ng fv 1 3 4 T tq 8 14 gate T ng fv 6 0 1 T tq 8 11 gate T fv 6 0 1 T tp 8 11
gate F gate T fv 6 0 1 T tp 8 11 F gate T ng fv 6 0 1 T tq 8 11 gate T ng fv 6 0 1 T tq 8 14 gate T fv 6 0 1 T tp 8 14
gate F gate T fv 6 0 1 T tp 8 14 F gate T ng fv 6 0 1 T tq 8 14 gate T ng fv 6 0 1 T tp 8 14 gate F gate T fv 6 0 1 T
tq 8 14 F gate T ng fv 6 0 1 T tp 8 14 gate T ng fv 6 0 1 T tq 8 15 gate T fv 6 0 1 T tp 8 15 gate F gate T fv 6 0 1 T
tp 8 15 F gate T ng fv 6 0 1 T tq 8 15 gate T ng fv 6 0 1 T tp 8 15 gate F gate T fv 6 0 1 T tq 8 15 F gate T ng fv 6
0 1 T tp 8 15 gate T ng fv 2 1 4 T tp 3 8 gate F gate T fv 2 1 4 T tq 3 8 F gate T ng fv 2 1 4 T tp 3 8 gate T fv 2 1
3 T tq 8 9 gate T ng fv 2 1 3 T tp 8 9 gate F gate T fv 2 1 3 T tq 8 9 F gate T ng fv 2 1 3 T tp 8 9 gate T fv 2 1 3 T
tq 8 16 gate T ng fv 2 1 3 T tp 8 16 gate F gate T fv 2 1 3 T tq 8 16 F gate T ng fv 2 1 3 T tp 8 16 gate T fv 2 1 4 T
tq 8 10 gate T ng fv 2 1 4 T tp 8 10 gate F gate T fv 2 1 4 T tq 8 10 F gate T ng fv 2 1 4 T tp 8 10 gate T ng fv 2 3
4 T tq 8 13 gate T fv 2 3 4 T tp 8 13 gate F gate T fv 2 3 4 T tp 8 13 F gate T ng fv 2 3 4 T tq 8 13 gate T ng fv 2 3
4 T tq 8 14 gate T fv 2 3 4 T tp 8 14 gate F gate T fv 2 3 4 T tp 8 14 F gate T ng fv 2 3 4 T tq 8 14 gate T fv 2 3 4
T tp 8 19 gate F gate T fv 2 3 4 T tp 8 19 F gate T ng fv 2 3 4 T tq 8 19 gate T fv 3 1 3 T tq 8 13 gate F gate T fv 3
1 3 T tq 8 13 F gate T ng fv 3 1 3 T tp 8 13 gate T fv 3 1 3 T tp 8 14 gate F gate T fv 3 1 3 T tp 8 14 F gate T ng fv
3 1 3 T tq 8 14 gate T ng fv 4 0 5 T tp 8 9 gate F gate T fv 4 0 5 T tq 8 9 F gate T ng fv 4 0 5 T tp 8 9 gate T fv 4
0 5 T tp 8 9 gate F gate T fv 4 0 5 T tp 8 9 F gate T ng fv 4 0 5 T tq 8 9 gate T ng fv 5 0 6 T tq 8 14 gate T fv 5 0
6 T tp 8 14 gate F gate T fv 5 0 6 T tp 8 14 F gate T ng fv 5 0 6 T tq 8 14 gate T ng fv 4 2 6 T tq 8 11 gate T fv 4 2
6 T tp 8 11 gate F gate T fv 4 2 6 T tp 8 11 F gate T ng fv 4 2 6 T tq 8 11 gate T ng fv 4 2 6 T tp 8 11 gate T fv 4 2
6 T tq 8 11 gate F gate T fv 4 2 6 T tq 8 11 F gate T ng fv 4 2 6 T tp 8 11 gate T fv 4 2 6 T tq 8 12 gate F gate T fv
4 2 6 T tq 8 12 F gate T ng fv 4 2 6 T tp 8 12 gate T fv 2 1 3 T tq 9 14 gate T ng fv 2 1 3 T tp 9 14 gate F gate T fv
2 1 3 T tq 9 14 F gate T ng fv 2 1 3 T tp 9 14 gate T fv 2 1 3 T tp 9 14 gate T ng fv 2 1 3 T tq 9 14 gate F gate T fv
2 1 3 T tp 9 14 F gate T ng fv 2 1 3 T tq 9 14 gate T fv 2 1 3 T tp 9 15 gate T ng fv 2 1 3 T tq 9 15 gate F gate T fv
2 1 3 T tp 9 15 F gate T ng fv 2 1 3 T tq 9 15 gate T ng fv 2 3 4 T tq 9 11 gate T fv 2 3 4 T tp 9 11 gate F gate T fv
2 3 4 T tp 9 11 F gate T ng fv 2 3 4 T tq 9 11 gate T fv 2 3 4 T tq 9 17 gate T ng fv 2 3 4 T tp 9 17 gate F gate T fv
2 3 4 T tq 9 17 F gate T ng fv 2 3 4 T tp 9 17 gate T fv 2 3 4 T tq 9 19 gate T ng fv 2 3 4 T tp 9 19 gate F gate T fv
2 3 4 T tq 9 19 F gate T ng fv 2 3 4 T tp 9 19 gate T fv 3 1 5 T tp 4 9 gate T ng fv 3 1 5 T tq 4 9 gate F gate T fv 3
1 5 T tp 4 9 F gate T ng fv 3 1 5 T tq 4 9 gate T fv 3 1 3 T tp 9 14 gate T ng fv 3 1 3 T tq 9 14 gate F gate T fv 3 1
3 T tp 9 14 F gate T ng fv 3 1 3 T tq 9 14 gate T fv 3 1 3 T tp 9 15 gate T ng fv 3 1 3 T tq 9 15 gate F gate T fv 3 1
3 T tp 9 15 F gate T ng fv 3 1 3 T tq 9 15 gate T fv 3 2 3 T tp 9 14 gate T ng fv 3 2 3 T tq 9 14 gate F gate T fv 3 2
3 T tp 9 14 F gate T ng fv 3 2 3 T tq 9 14 gate T ng fv 3 3 5 T tq 9 11 gate T fv 3 3 5 T tp 9 11 gate F gate T fv 3 3
5 T tp 9 11 F gate T ng fv 3 3 5 T tq 9 11 gate T fv 3 2 3 T tq 9 16 gate T ng fv 3 2 3 T tp 9 16 gate F gate T fv 3 2
3 T tq 9 16 F gate T ng fv 3 2 3 T tp 9 16 gate T fv 4 0 5 T tq 9 11 gate F gate T fv 4 0 5 T tq 9 11 F gate T ng fv 4
0 5 T tp 9 11 gate T fv 4 0 5 T tq 9 14 gate T ng fv 4 0 5 T tp 9 14 gate F gate T fv 4 0 5 T tq 9 14 F gate T ng fv 4
0 5 T tp 9 14 gate T fv 4 0 5 T tp 9 14 gate T ng fv 4 0 5 T tq 9 14 gate F gate T fv 4 0 5 T tp 9 14 F gate T ng fv 4
0 5 T tq 9 14 gate T ng fv 4 0 6 T tp 9 19 gate F gate T fv 4 0 6 T tq 9 19 F gate T ng fv 4 0 6 T tp 9 19 gate T ng
fv 5 0 6 T tp 9 14 gate T fv 5 0 6 T tq 9 14 gate F gate T fv 5 0 6 T tq 9 14 F gate T ng fv 5 0 6 T tp 9 14 gate T ng
fv 4 2 6 T tp 9 11 gate T fv 4 2 6 T tq 9 11 gate F gate T fv 4 2 6 T tq 9 11 F gate T ng fv 4 2 6 T tp 9 11 gate T fv
6 1 5 T tp 7 9 gate F gate T fv 6 1 5 T tp 7 9 F gate T ng fv 6 1 5 T tq 7 9 gate T fv 5 2 6 T tq 9 11 gate T ng fv 5
2 6 T tp 9 11 gate F gate T fv 5 2 6 T tq 9 11 F gate T ng fv 5 2 6 T tp 9 11 gate T ng fv 6 1 5 T tp 9 16 gate F gate
T fv 6 1 5 T tq 9 16 F gate T ng fv 6 1 5 T tp 9 16 gate T fv 0 2 3 T tq 11 14 gate T ng fv 0 2 3 T tp 11 14 gate F
gate T fv 0 2 3 T tq 11 14 F gate T ng fv 0 2 3 T tp 11 14 gate T ng fv 0 2 6 T tq 11 13 gate F gate T fv 0 2 6 T tp
11 13 F gate T ng fv 0 2 6 T tq 11 13 gate T fv 0 2 5 T tp 11 14 gate T ng fv 0 2 5 T tq 11 14 gate F gate T fv 0 2 5
T tp 11 14 F gate T ng fv 0 2 5 T tq 11 14 gate T ng fv 0 2 6 T tq 11 16 gate F gate T fv 0 2 6 T tp 11 16 F gate T ng
fv 0 2 6 T tq 11 16 gate T ng fv 0 2 6 T tq 11 19 gate F gate T fv 0 2 6 T tp 11 19 F gate T ng fv 0 2 6 T tq 11 19
gate T ng fv 1 2 3 T tp 11 13 gate T fv 1 2 3 T tq 11 13 gate F gate T fv 1 2 3 T tq 11 13 F gate T ng fv 1 2 3 T tp
11 13 gate T fv 1 2 6 T tq 11 13 gate T ng fv 1 2 6 T tp 11 13 gate F gate T fv 1 2 6 T tq 11 13 F gate T ng fv 1 2 6
T tp 11 13 gate F gate T fv 1 2 6 T tq 11 20 F gate T ng fv 1 2 6 T tp 11 20 gate T fv 2 1 4 T tq 11 14 gate T ng fv 2
1 4 T tp 11 14 gate F gate T fv 2 1 4 T tq 11 14 F gate T ng fv 2 1 4 T tp 11 14 gate T ng fv 2 1 4 T tq 11 15 gate F
gate T fv 2 1 4 T tp 11 15 F gate T ng fv 2 1 4 T tq 11 15 gate T ng fv 2 3 4 T tq 11 13 gate T fv 2 3 4 T tp 11 13
gate F gate T fv 2 3 4 T tp 11 13 F gate T ng fv 2 3 4 T tq 11 13 gate T ng fv 2 3 4 T tp 11 13 gate T fv 2 3 4 T tq
11 13 gate F gate T fv 2 3 4 T tq 11 13 F gate T ng fv 2 3 4 T tp 11 13 gate T ng fv 2 3 4 T tp 11 14 gate T fv 2 3 4
T tq 11 14 gate F gate T fv 2 3 4 T tq 11 14 F gate T ng fv 2 3 4 T tp 11 14 gate T fv 2 3 4 T tq 11 16 gate T ng fv 2
3 4 T tp 11 16 gate F gate T fv 2 3 4 T tq 11 16 F gate T ng fv 2 3 4 T tp 11 16 gate T fv 7 0 6 T tp 2 11 gate F gate
T fv 7 0 6 T tp 2 11 F gate T ng fv 7 0 6 T tq 2 11 gate T fv 3 1 5 T tq 11 14 gate T ng fv 3 1 5 T tp 11 14 gate F
gate T fv 3 1 5 T tq 11 14 F gate T ng fv 3 1 5 T tp 11 14 gate T fv 3 2 3 T tq 11 12 gate T ng fv 3 2 3 T tp 11 12
gate F gate T fv 3 2 3 T tq 11 12 F gate T ng fv 3 2 3 T tp 11 12 gate T fv 3 2 3 T tq 11 14 gate T ng fv 3 2 3 T tp
11 14 gate F gate T fv 3 2 3 T tq 11 14 F gate T ng fv 3 2 3 T tp 11 14 gate T ng fv 7 0 6 T tq 3 11 gate T fv 7 0 6 T
tp 3 11 gate F gate T fv 7 0 6 T tp 3 11 F gate T ng fv 7 0 6 T tq 3 11 gate T ng fv 7 0 6 T tp 3 11 gate T fv 7 0 6 T
tq 3 11 gate F gate T fv 7 0 6 T tq 3 11 F gate T ng fv 7 0 6 T tp 3 11 gate T fv 3 2 3 T tq 11 16 gate T ng fv 3 2 3
T tp 11 16 gate F gate T fv 3 2 3 T tq 11 16 F gate T ng fv 3 2 3 T tp 11 16 gate T ng fv 3 3 5 T tp 11 12 gate T fv 3
3 5 T tq 11 12 gate F gate T fv 3 3 5 T tq 11 12 F gate T ng fv 3 3 5 T tp 11 12 gate T ng fv 3 3 5 T tp 11 14 gate T
fv 3 3 5 T tq 11 14 gate F gate T fv 3 3 5 T tq 11 14 F gate T ng fv 3 3 5 T tp 11 14 gate T fv 3 3 5 T tp 11 19 gate
T ng fv 3 3 5 T tq 11 19 gate F gate T fv 3 3 5 T tp 11 19 F gate T ng fv 3 3 5 T tq 11 19 gate T fv 3 2 5 T tq 11 14
gate T ng fv 3 2 5 T tp 11 14 gate F gate T fv 3 2 5 T tq 11 14 F gate T ng fv 3 2 5 T tp 11 14 gate T fv 3 2 5 T tp
11 14 gate T ng fv 3 2 5 T tq 11 14 gate F gate T fv 3 2 5 T tp 11 14 F gate T ng fv 3 2 5 T tq 11 14 gate T fv 3 2 5
T tq 11 15 gate T ng fv 3 2 5 T tp 11 15 gate F gate T fv 3 2 5 T tq 11 15 F gate T ng fv 3 2 5 T tp 11 15 gate T fv 4
0 6 T tq 11 14 gate T ng fv 4 0 6 T tp 11 14 gate F gate T fv 4 0 6 T tq 11 14 F gate T ng fv 4 0 6 T tp 11 14 gate T
fv 4 0 6 T tp 11 14 gate F gate T fv 4 0 6 T tp 11 14 F gate T ng fv 4 0 6 T tq 11 14 gate T ng fv 5 0 6 T tq 11 14
gate T fv 5 0 6 T tp 11 14 gate F gate T fv 5 0 6 T tp 11 14 F gate T ng fv 5 0 6 T tq 11 14 gate T fv 4 2 5 T tq 11
14"

/-- Names, chunk 15. -/
def namesA15 : List V := prefix_terms% V V "
gate T ng fv 4 2 5 T tp 11 14 gate F gate T fv 4 2 5 T tq 11 14 F gate T ng fv 4 2 5 T tp 11 14 gate T fv 4 2 5 T tq
11 15 gate F gate T fv 4 2 5 T tq 11 15 F gate T ng fv 4 2 5 T tp 11 15 gate T fv 5 2 6 T tp 11 13 gate T ng fv 5 2 6
T tq 11 13 gate F gate T fv 5 2 6 T tp 11 13 F gate T ng fv 5 2 6 T tq 11 13 gate T fv 5 2 6 T tq 11 15 gate F gate T
fv 5 2 6 T tq 11 15 F gate T ng fv 5 2 6 T tp 11 15 gate T fv 3 2 3 T tq 12 16 gate F gate T fv 3 2 3 T tq 12 16 F
gate T ng fv 3 2 3 T tp 12 16 gate T fv 4 0 6 T tq 12 19 gate F gate T fv 4 0 6 T tq 12 19 F gate T ng fv 4 0 6 T tp
12 19 gate T ng fv 0 2 5 T tq 4 13 gate T fv 0 2 5 T tp 4 13 gate F gate T fv 0 2 5 T tp 4 13 F gate T ng fv 0 2 5 T
tq 4 13 gate T ng fv 0 2 3 T tp 13 15 gate F gate T fv 0 2 3 T tq 13 15 F gate T ng fv 0 2 3 T tp 13 15 gate T ng fv 0
2 3 T tq 13 15 gate F gate T fv 0 2 3 T tp 13 15 F gate T ng fv 0 2 3 T tq 13 15 gate T fv 0 2 5 T tq 13 14 gate T ng
fv 0 2 5 T tp 13 14 gate F gate T fv 0 2 5 T tq 13 14 F gate T ng fv 0 2 5 T tp 13 14 gate T fv 0 2 6 T tq 13 15 gate
T ng fv 0 2 6 T tp 13 15 gate F gate T fv 0 2 6 T tq 13 15 F gate T ng fv 0 2 6 T tp 13 15 gate T fv 0 2 6 T tp 13 19
gate T ng fv 0 2 6 T tq 13 19 gate F gate T fv 0 2 6 T tp 13 19 F gate T ng fv 0 2 6 T tq 13 19 gate T ng fv 1 2 3 T
tp 13 14 gate T fv 1 2 3 T tq 13 14 gate F gate T fv 1 2 3 T tq 13 14 F gate T ng fv 1 2 3 T tp 13 14 gate T ng fv 1 2
3 T tq 13 15 gate T fv 1 2 3 T tp 13 15 gate F gate T fv 1 2 3 T tp 13 15 F gate T ng fv 1 2 3 T tq 13 15 gate T ng fv
6 0 1 T tq 13 14 gate T fv 6 0 1 T tp 13 14 gate F gate T fv 6 0 1 T tp 13 14 F gate T ng fv 6 0 1 T tq 13 14 gate T
fv 3 2 5 T tp 1 13 gate T ng fv 3 2 5 T tq 1 13 gate F gate T fv 3 2 5 T tp 1 13 F gate T ng fv 3 2 5 T tq 1 13 gate T
fv 2 1 4 T tq 13 15 gate T ng fv 2 1 4 T tp 13 15 gate F gate T fv 2 1 4 T tq 13 15 F gate T ng fv 2 1 4 T tp 13 15
gate T ng fv 2 3 4 T tq 13 19 gate F gate T fv 2 3 4 T tp 13 19 F gate T ng fv 2 3 4 T tq 13 19 gate T fv 3 1 3 T tq
13 15 gate F gate T fv 3 1 3 T tq 13 15 F gate T ng fv 3 1 3 T tp 13 15 gate T fv 3 2 3 T tq 13 14 gate T ng fv 3 2 3
T tp 13 14 gate F gate T fv 3 2 3 T tq 13 14 F gate T ng fv 3 2 3 T tp 13 14 gate T fv 3 2 3 T tp 13 14 gate T ng fv 3
2 3 T tq 13 14 gate F gate T fv 3 2 3 T tp 13 14 F gate T ng fv 3 2 3 T tq 13 14 gate T ng fv 3 2 3 T tp 13 15 gate F
gate T fv 3 2 3 T tq 13 15 F gate T ng fv 3 2 3 T tp 13 15 gate T fv 3 2 3 T tp 13 15 gate T ng fv 3 2 3 T tq 13 15
gate F gate T fv 3 2 3 T tp 13 15 F gate T ng fv 3 2 3 T tq 13 15 gate T fv 3 2 3 T tp 13 19 gate T ng fv 3 2 3 T tq
13 19 gate F gate T fv 3 2 3 T tp 13 19 F gate T ng fv 3 2 3 T tq 13 19 gate T ng fv 4 2 5 T tp 4 13 gate F gate T fv
4 2 5 T tq 4 13 F gate T ng fv 4 2 5 T tp 4 13 gate T fv 4 2 5 T tq 13 14 gate T ng fv 4 2 5 T tp 13 14 gate F gate T
fv 4 2 5 T tq 13 14 F gate T ng fv 4 2 5 T tp 13 14 gate T fv 4 2 6 T tq 13 19 gate F gate T fv 4 2 6 T tq 13 19 F
gate T ng fv 4 2 6 T tp 13 19 gate T fv 4 2 6 T tp 13 19 gate T ng fv 4 2 6 T tq 13 19 gate F gate T fv 4 2 6 T tp 13
19 F gate T ng fv 4 2 6 T tq 13 19 gate T ng fv 5 2 6 T tq 13 15 gate T fv 5 2 6 T tp 13 15 gate F gate T fv 5 2 6 T
tp 13 15 F gate T ng fv 5 2 6 T tq 13 15 gate T ng fv 5 2 6 T tp 13 15 gate T fv 5 2 6 T tq 13 15 gate F gate T fv 5 2
6 T tq 13 15 F gate T ng fv 5 2 6 T tp 13 15 gate T ng fv 5 2 6 T tp 13 19 gate T fv 5 2 6 T tq 13 19 gate F gate T fv
5 2 6 T tq 13 19 F gate T ng fv 5 2 6 T tp 13 19 gate T ng fv 0 2 6 T tq 5 14 gate T fv 0 2 6 T tp 5 14 gate F gate T
fv 0 2 6 T tp 5 14 F gate T ng fv 0 2 6 T tq 5 14 gate T ng fv 0 2 6 T tq 10 14 gate T fv 0 2 6 T tp 10 14 gate F gate
T fv 0 2 6 T tp 10 14 F gate T ng fv 0 2 6 T tq 10 14 gate T ng fv 0 2 6 T tq 11 14 gate T fv 0 2 6 T tp 11 14 gate F
gate T fv 0 2 6 T tp 11 14 F gate T ng fv 0 2 6 T tq 11 14 gate T ng fv 0 2 6 T tp 11 14 gate T fv 0 2 6 T tq 11 14
gate F gate T fv 0 2 6 T tq 11 14 F gate T ng fv 0 2 6 T tp 11 14 gate T fv 0 2 3 T tp 14 16 gate T ng fv 0 2 3 T tq
14 16 gate F gate T fv 0 2 3 T tp 14 16 F gate T ng fv 0 2 3 T tq 14 16 gate T ng fv 0 2 6 T tq 13 14 gate T fv 0 2 6
T tp 13 14 gate F gate T fv 0 2 6 T tp 13 14 F gate T ng fv 0 2 6 T tq 13 14 gate T ng fv 0 2 6 T tp 13 14 gate T fv 0
2 6 T tq 13 14 gate F gate T fv 0 2 6 T tq 13 14 F gate T ng fv 0 2 6 T tp 13 14 gate T ng fv 0 2 5 T tp 14 15 gate F
gate T fv 0 2 5 T tq 14 15 F gate T ng fv 0 2 5 T tp 14 15 gate T fv 0 2 6 T tp 14 19 gate T ng fv 0 2 6 T tq 14 19
gate F gate T fv 0 2 6 T tp 14 19 F gate T ng fv 0 2 6 T tq 14 19 gate T fv 1 2 6 T tp 5 14 gate T ng fv 1 2 6 T tq 5
14 gate F gate T fv 1 2 6 T tp 5 14 F gate T ng fv 1 2 6 T tq 5 14 gate T fv 1 2 6 T tp 11 14 gate T ng fv 1 2 6 T tq
11 14 gate F gate T fv 1 2 6 T tp 11 14 F gate T ng fv 1 2 6 T tq 11 14 gate T ng fv 1 2 3 T tq 14 16 gate F gate T fv
1 2 3 T tp 14 16 F gate T ng fv 1 2 3 T tq 14 16 gate T ng fv 1 2 3 T tp 14 16 gate T fv 1 2 3 T tq 14 16 gate F gate
T fv 1 2 3 T tq 14 16 F gate T ng fv 1 2 3 T tp 14 16 gate T ng fv 1 2 3 T tp 14 20 gate F gate T fv 1 2 3 T tq 14 20
F gate T ng fv 1 2 3 T tp 14 20 gate T ng fv 1 2 6 T tq 14 20 gate T fv 1 2 6 T tp 14 20 gate F gate T fv 1 2 6 T tp
14 20 F gate T ng fv 1 2 6 T tq 14 20 gate T ng fv 2 1 3 T tp 14 15 gate F gate T fv 2 1 3 T tq 14 15 F gate T ng fv 2
1 3 T tp 14 15 gate T fv 2 1 3 T tp 14 15 gate F gate T fv 2 1 3 T tp 14 15 F gate T ng fv 2 1 3 T tq 14 15 gate T fv
2 1 3 T tq 14 19 gate T ng fv 2 1 3 T tp 14 19 gate F gate T fv 2 1 3 T tq 14 19 F gate T ng fv 2 1 3 T tp 14 19 gate
T fv 2 1 4 T tp 14 15 gate F gate T fv 2 1 4 T tp 14 15 F gate T ng fv 2 1 4 T tq 14 15 gate T fv 2 3 4 T tp 14 19
gate T ng fv 2 3 4 T tq 14 19 gate F gate T fv 2 3 4 T tp 14 19 F gate T ng fv 2 3 4 T tq 14 19 gate T fv 3 2 3 T tq
14 16 gate F gate T fv 3 2 3 T tq 14 16 F gate T ng fv 3 2 3 T tp 14 16 gate T fv 3 2 3 T tp 14 16 gate T ng fv 3 2 3
T tq 14 16 gate F gate T fv 3 2 3 T tp 14 16 F gate T ng fv 3 2 3 T tq 14 16 gate T fv 3 2 3 T tq 14 19 gate T ng fv 3
2 3 T tp 14 19 gate F gate T fv 3 2 3 T tq 14 19 F gate T ng fv 3 2 3 T tp 14 19 gate T ng fv 4 2 6 T tq 5 14 gate T
fv 4 2 6 T tp 5 14 gate F gate T fv 4 2 6 T tp 5 14 F gate T ng fv 4 2 6 T tq 5 14 gate T ng fv 4 2 6 T tp 5 14 gate T
fv 4 2 6 T tq 5 14 gate F gate T fv 4 2 6 T tq 5 14 F gate T ng fv 4 2 6 T tp 5 14 gate T fv 4 0 6 T tp 14 15 gate F
gate T fv 4 0 6 T tp 14 15 F gate T ng fv 4 0 6 T tq 14 15 gate T fv 4 0 6 T tp 14 16 gate T ng fv 4 0 6 T tq 14 16
gate F gate T fv 4 0 6 T tp 14 16 F gate T ng fv 4 0 6 T tq 14 16 gate T fv 4 0 6 T tq 14 19 gate T ng fv 4 0 6 T tp
14 19 gate F gate T fv 4 0 6 T tq 14 19 F gate T ng fv 4 0 6 T tp 14 19 gate T fv 4 0 6 T tp 14 19 gate T ng fv 4 0 6
T tq 14 19 gate F gate T fv 4 0 6 T tp 14 19 F gate T ng fv 4 0 6 T tq 14 19 gate T fv 5 2 6 T tq 5 14 gate T ng fv 5
2 6 T tp 5 14 gate F gate T fv 5 2 6 T tq 5 14 F gate T ng fv 5 2 6 T tp 5 14 gate T fv 5 2 6 T tp 5 14 gate T ng fv 5
2 6 T tq 5 14 gate F gate T fv 5 2 6 T tp 5 14 F gate T ng fv 5 2 6 T tq 5 14 gate T ng fv 5 0 6 T tq 14 15 gate T fv
5 0 6 T tp 14 15 gate F gate T fv 5 0 6 T tp 14 15 F gate T ng fv 5 0 6 T tq 14 15 gate T ng fv 5 0 6 T tp 14 15 gate
T fv 5 0 6 T tq 14 15 gate F gate T fv 5 0 6 T tq 14 15 F gate T ng fv 5 0 6 T tp 14 15 gate T ng fv 5 0 6 T tp 14 16
gate T fv 5 0 6 T tq 14 16 gate F gate T fv 5 0 6 T tq 14 16 F gate T ng fv 5 0 6 T tp 14 16 gate T ng fv 5 0 6 T tq
14 19 gate T fv 5 0 6 T tp 14 19 gate F gate T fv 5 0 6 T tp 14 19 F gate T ng fv 5 0 6 T tq 14 19 gate T ng fv 5 0 6
T tp 14 19 gate T fv 5 0 6 T tq 14 19 gate F gate T fv 5 0 6 T tq 14 19 F gate T ng fv 5 0 6 T tp 14 19 gate T ng fv 4
2 6 T tp 11 14 gate T fv 4 2 6 T tq 11 14 gate F gate T fv 4 2 6 T tq 11 14 F gate T ng fv 4 2 6 T tp 11 14 gate T ng
fv 4 2 6 T tq 13 14 gate T fv 4 2 6 T tp 13 14 gate F gate T fv 4 2 6 T tp 13 14 F gate T ng fv 4 2 6 T tq 13 14 gate
T ng fv 4 2 6 T tp 13 14 gate T fv 4 2 6 T tq 13 14 gate F gate T fv 4 2 6 T tq 13 14 F gate T ng fv 4 2 6 T tp 13 14
gate T fv 5 2 6 T tq 11 14 gate T ng fv 5 2 6 T tp 11 14 gate F gate T fv 5 2 6 T tq 11 14 F gate T ng fv 5 2 6 T tp
11 14 gate T fv 5 2 6 T tq 13 14 gate T ng fv 5 2 6 T tp 13 14 gate F gate T fv 5 2 6 T tq 13 14 F gate T ng fv 5 2 6
T tp 13 14 gate T fv 5 2 6 T tp 14 19 gate F gate T fv 5 2 6 T tp 14 19 F gate T ng fv 5 2 6 T tq 14 19 gate T fv 7 1
4 T tq 14 15 gate T ng fv 7 1 4 T tp 14 15"

/-- Names, chunk 16. -/
def namesA16 : List V := prefix_terms% V V "
gate F gate T fv 7 1 4 T tq 14 15 F gate T ng fv 7 1 4 T tp 14 15 gate T ng fv 1 3 4 T tq 15 19 gate T fv 1 3 4 T tp
15 19 gate F gate T fv 1 3 4 T tp 15 19 F gate T ng fv 1 3 4 T tq 15 19 gate T fv 2 1 4 T tp 15 19 gate T ng fv 2 1 4
T tq 15 19 gate F gate T fv 2 1 4 T tp 15 19 F gate T ng fv 2 1 4 T tq 15 19 gate T ng fv 2 3 4 T tq 11 15 gate T fv 2
3 4 T tp 11 15 gate F gate T fv 2 3 4 T tp 11 15 F gate T ng fv 2 3 4 T tq 11 15 gate T fv 3 1 3 T tq 15 19 gate T ng
fv 3 1 3 T tp 15 19 gate F gate T fv 3 1 3 T tq 15 19 F gate T ng fv 3 1 3 T tp 15 19 gate T fv 4 0 6 T tq 15 19 gate
T ng fv 4 0 6 T tp 15 19 gate F gate T fv 4 0 6 T tq 15 19 F gate T ng fv 4 0 6 T tp 15 19 gate T fv 4 0 6 T tp 15 19
gate T ng fv 4 0 6 T tq 15 19 gate F gate T fv 4 0 6 T tp 15 19 F gate T ng fv 4 0 6 T tq 15 19 gate T ng fv 5 0 6 T
tq 15 19 gate F gate T fv 5 0 6 T tp 15 19 F gate T ng fv 5 0 6 T tq 15 19 gate T fv 5 0 6 T tq 15 19 gate F gate T fv
5 0 6 T tq 15 19 F gate T ng fv 5 0 6 T tp 15 19 gate T fv 4 2 6 T tq 15 19 gate T ng fv 4 2 6 T tp 15 19 gate F gate
T fv 4 2 6 T tq 15 19 F gate T ng fv 4 2 6 T tp 15 19 gate T ng fv 6 1 5 T tp 15 16 gate F gate T fv 6 1 5 T tq 15 16
F gate T ng fv 6 1 5 T tp 15 16 gate T ng fv 1 2 3 T tq 16 19 gate T fv 1 2 3 T tp 16 19 gate F gate T fv 1 2 3 T tp
16 19 F gate T ng fv 1 2 3 T tq 16 19 gate T fv 3 2 3 T tp 16 19 gate F gate T fv 3 2 3 T tp 16 19 F gate T ng fv 3 2
3 T tq 16 19 gate T ng fv 3 3 5 T tq 13 16 gate T fv 3 3 5 T tp 13 16 gate F gate T fv 3 3 5 T tp 13 16 F gate T ng fv
3 3 5 T tq 13 16 gate T fv 1 4 6 T tp 5 19 gate T ng fv 1 4 6 T tq 5 19 gate F gate T fv 1 4 6 T tp 5 19 F gate T ng
fv 1 4 6 T tq 5 19 gate T fv 1 4 6 T tp 14 19 gate T ng fv 1 4 6 T tq 14 19 gate F gate T fv 1 4 6 T tp 14 19 F gate T
ng fv 1 4 6 T tq 14 19 gate T ng fv 3 2 5 T tp 11 19 gate T fv 3 2 5 T tq 11 19 gate F gate T fv 3 2 5 T tq 11 19 F
gate T ng fv 3 2 5 T tp 11 19 gate T fv 5 4 6 T tp 14 19 gate T ng fv 5 4 6 T tq 14 19 gate F gate T fv 5 4 6 T tp 14
19 F gate T ng fv 5 4 6 T tq 14 19 gate T ng fv 0 2 6 T tq 1 21 gate F gate T fv 0 2 6 T tp 1 21 F gate T ng fv 0 2 6
T tq 1 21 gate T ng fv 2 3 4 T tp 12 21 gate T fv 2 3 4 T tq 12 21 gate F gate T fv 2 3 4 T tq 12 21 F gate T ng fv 2
3 4 T tp 12 21 gate T fv 2 3 4 T tp 17 21 gate T ng fv 2 3 4 T tq 17 21 gate F gate T fv 2 3 4 T tp 17 21 F gate T ng
fv 2 3 4 T tq 17 21 gate T fv 4 2 5 T tq 16 21 gate T ng fv 4 2 5 T tp 16 21 gate F gate T fv 4 2 5 T tq 16 21 F gate
T ng fv 4 2 5 T tp 16 21 gate T ng fv 0 2 6 T tq 12 23 gate F gate T fv 0 2 6 T tp 12 23 F gate T ng fv 0 2 6 T tq 12
23 gate T fv 1 2 6 T tq 5 23 gate T ng fv 1 2 6 T tp 5 23 gate F gate T fv 1 2 6 T tq 5 23 F gate T ng fv 1 2 6 T tp 5
23 gate T fv 2 1 4 T tq 3 23 gate T ng fv 2 1 4 T tp 3 23 gate F gate T fv 2 1 4 T tq 3 23 F gate T ng fv 2 1 4 T tp 3
23 gate T fv 3 2 3 T tp 14 23 gate T ng fv 3 2 3 T tq 14 23 gate F gate T fv 3 2 3 T tp 14 23 F gate T ng fv 3 2 3 T
tq 14 23 gate T ng fv 3 3 5 T tq 14 23 gate F gate T fv 3 3 5 T tp 14 23 F gate T ng fv 3 3 5 T tq 14 23 gate T ng fv
1 2 6 T tp 1 25 gate T fv 1 2 6 T tq 1 25 gate F gate T fv 1 2 6 T tq 1 25 F gate T ng fv 1 2 6 T tp 1 25 gate T fv 1
2 6 T tq 5 25 gate T ng fv 1 2 6 T tp 5 25 gate F gate T fv 1 2 6 T tq 5 25 F gate T ng fv 1 2 6 T tp 5 25 gate T fv 1
3 4 T tp 7 25 gate T ng fv 1 3 4 T tq 7 25 gate F gate T fv 1 3 4 T tp 7 25 F gate T ng fv 1 3 4 T tq 7 25 gate T fv 1
2 6 T tq 13 25 gate T ng fv 1 2 6 T tp 13 25 gate F gate T fv 1 2 6 T tq 13 25 F gate T ng fv 1 2 6 T tp 13 25 gate T
ng fv 2 3 4 T tq 11 25 gate T fv 2 3 4 T tp 11 25 gate F gate T fv 2 3 4 T tp 11 25 F gate T ng fv 2 3 4 T tq 11 25
gate T fv 2 3 4 T tq 17 25 gate T ng fv 2 3 4 T tp 17 25 gate F gate T fv 2 3 4 T tq 17 25 F gate T ng fv 2 3 4 T tp
17 25 gate T fv 3 2 3 T tq 14 25 gate F gate T fv 3 2 3 T tq 14 25 F gate T ng fv 3 2 3 T tp 14 25 gate T fv 3 2 3 T
tp 14 25 gate T ng fv 3 2 3 T tq 14 25 gate F gate T fv 3 2 3 T tp 14 25 F gate T ng fv 3 2 3 T tq 14 25 gate T ng fv
1 4 6 T tp 3 26 gate T fv 1 4 6 T tq 3 26 gate F gate T fv 1 4 6 T tq 3 26 F gate T ng fv 1 4 6 T tp 3 26 gate T ng fv
0 2 6 T tp 5 26 gate T fv 0 2 6 T tq 5 26 gate F gate T fv 0 2 6 T tq 5 26 F gate T ng fv 0 2 6 T tp 5 26 gate T ng fv
6 0 1 T tq 3 26 gate T fv 6 0 1 T tp 3 26 gate F gate T fv 6 0 1 T tp 3 26 F gate T ng fv 6 0 1 T tq 3 26 gate T fv 4
2 5 T tq 16 26 gate T ng fv 4 2 5 T tp 16 26 gate F gate T fv 4 2 5 T tq 16 26 F gate T ng fv 4 2 5 T tp 16 26 gate T
fv 1 3 4 T tp 7 30 gate T ng fv 1 3 4 T tq 7 30 gate F gate T fv 1 3 4 T tp 7 30 F gate T ng fv 1 3 4 T tq 7 30 gate T
ng fv 1 3 4 T tp 8 30 gate F gate T fv 1 3 4 T tq 8 30 F gate T ng fv 1 3 4 T tp 8 30 gate T fv 1 2 6 T tp 13 30 gate
T ng fv 1 2 6 T tq 13 30 gate F gate T fv 1 2 6 T tp 13 30 F gate T ng fv 1 2 6 T tq 13 30 gate T ng fv 2 3 4 T tq 11
30 gate T fv 2 3 4 T tp 11 30 gate F gate T fv 2 3 4 T tp 11 30 F gate T ng fv 2 3 4 T tq 11 30 gate T fv 2 3 4 T tq
17 30 gate T ng fv 2 3 4 T tp 17 30 gate F gate T fv 2 3 4 T tq 17 30 F gate T ng fv 2 3 4 T tp 17 30 gate T fv 2 3 4
T tp 19 30 gate T ng fv 2 3 4 T tq 19 30 gate F gate T fv 2 3 4 T tp 19 30 F gate T ng fv 2 3 4 T tq 19 30 gate T br 0
3 4 5 T tp 8 30 gate F gate T br 0 3 4 5 T tp 8 30 F gate T ng br 0 3 4 5 T tq 8 30 gate T ng fv 4 0 5 T tp 3 30 gate
T fv 4 0 5 T tq 3 30 gate F gate T fv 4 0 5 T tq 3 30 F gate T ng fv 4 0 5 T tp 3 30 gate T ng fv 4 0 6 T tp 3 30 gate
T fv 4 0 6 T tq 3 30 gate F gate T fv 4 0 6 T tq 3 30 F gate T ng fv 4 0 6 T tp 3 30 gate T fv 7 0 4 T tp 5 30 gate T
ng fv 7 0 4 T tq 5 30 gate F gate T fv 7 0 4 T tp 5 30 F gate T ng fv 7 0 4 T tq 5 30 gate T ng fv 3 2 3 T tq 14 30
gate F gate T fv 3 2 3 T tp 14 30 F gate T ng fv 3 2 3 T tq 14 30 gate T ng fv 7 0 6 T tp 3 30 gate T fv 7 0 6 T tq 3
30 gate F gate T fv 7 0 6 T tq 3 30 F gate T ng fv 7 0 6 T tp 3 30 gate T ng fv 3 3 5 T tq 11 30 gate F gate T fv 3 3
5 T tp 11 30 F gate T ng fv 3 3 5 T tq 11 30 gate T fv 3 2 3 T tp 16 30 gate T ng fv 3 2 3 T tq 16 30 gate F gate T fv
3 2 3 T tp 16 30 F gate T ng fv 3 2 3 T tq 16 30 gate T ng fv 7 0 4 T tq 14 30 gate F gate T fv 7 0 4 T tp 14 30 F
gate T ng fv 7 0 4 T tq 14 30 gate T fv 5 0 6 T tq 4 30 gate T ng fv 5 0 6 T tp 4 30 gate F gate T fv 5 0 6 T tq 4 30
F gate T ng fv 5 0 6 T tp 4 30 gate T fv 4 0 5 T tq 9 30 gate T ng fv 4 0 5 T tp 9 30 gate F gate T fv 4 0 5 T tq 9 30
F gate T ng fv 4 0 5 T tp 9 30 gate T fv 4 0 5 T tp 9 30 gate T ng fv 4 0 5 T tq 9 30 gate F gate T fv 4 0 5 T tp 9 30
F gate T ng fv 4 0 5 T tq 9 30 gate T fv 5 2 6 T tq 5 30 gate F gate T fv 5 2 6 T tq 5 30 F gate T ng fv 5 2 6 T tp 5
30 gate T ng fv 5 0 6 T tp 14 30 gate T fv 5 0 6 T tq 14 30 gate F gate T fv 5 0 6 T tq 14 30 F gate T ng fv 5 0 6 T
tp 14 30 gate T ng fv 7 0 6 T tq 14 30 gate T fv 7 0 6 T tp 14 30 gate F gate T fv 7 0 6 T tp 14 30 F gate T ng fv 7 0
6 T tq 14 30 gate T fv 5 0 4 T tq 0 31 gate T ng fv 5 0 4 T tp 0 31 gate F gate T fv 5 0 4 T tq 0 31 F gate T ng fv 5
0 4 T tp 0 31 gate T fv 1 2 6 T tq 5 31 gate F gate T fv 1 2 6 T tq 5 31 F gate T ng fv 1 2 6 T tp 5 31 gate T fv 1 2
6 T tp 5 31 gate T ng fv 1 2 6 T tq 5 31 gate F gate T fv 1 2 6 T tp 5 31 F gate T ng fv 1 2 6 T tq 5 31 gate T fv 2 3
4 T tq 19 31 gate T ng fv 2 3 4 T tp 19 31 gate F gate T fv 2 3 4 T tq 19 31 F gate T ng fv 2 3 4 T tp 19 31 gate T ng
br 0 3 4 5 T tq 19 31 gate F gate T br 0 3 4 5 T tp 19 31 F gate T ng br 0 3 4 5 T tq 19 31 gate T fv 6 0 5 T tq 3 31
gate T ng fv 6 0 5 T tp 3 31 gate F gate T fv 6 0 5 T tq 3 31 F gate T ng fv 6 0 5 T tp 3 31 gate T fv 3 1 3 T tp 15
31 gate F gate T fv 3 1 3 T tp 15 31 F gate T ng fv 3 1 3 T tq 15 31 gate T fv 3 2 3 T tq 13 33 gate T ng fv 3 2 3 T
tp 13 33 gate F gate T fv 3 2 3 T tq 13 33 F gate T ng fv 3 2 3 T tp 13 33 gate T fv 3 2 5 T tq 11 33 gate F gate T fv
3 2 5 T tq 11 33 F gate T ng fv 3 2 5 T tp 11 33 gate T fv 5 2 6 T tq 13 33 gate T ng fv 5 2 6 T tp 13 33 gate F gate
T fv 5 2 6 T tq 13 33 F gate T ng fv 5 2 6 T tp 13 33 gate T ng fv 4 0 5 T tp 0 34 gate T fv 4 0 5 T tq 0 34 gate F
gate T fv 4 0 5 T tq 0 34 F gate T ng fv 4 0 5 T tp 0 34 gate T fv 1 3 4 T tp 7 35 gate T ng fv 1 3 4 T tq 7 35 gate F
gate T fv 1 3 4 T tp 7 35 F gate T ng fv 1 3 4 T tq 7 35 gate T ng br 0 3 4 5 T tp 7 35 gate T br 0 3 4 5 T tq 7 35
gate F gate T br 0 3 4 5 T tq 7 35 F gate T ng br 0 3 4 5 T tp 7 35 gate T fv 5 2 6 T tq 11 35"

/-- Names, chunk 17. -/
def namesA17 : List V := prefix_terms% V V "
gate F gate T fv 5 2 6 T tq 11 35 F gate T ng fv 5 2 6 T tp 11 35"

/-- Rows, chunk 0. -/
noncomputable def rowsA0 : List Nat := nats% "
0x9000700000016 0xd000b00000016 0x11000f00000016 0x15001300000016 0x14000300050000000600020001000000060009
0x12000500050000000600020001000000060009 0x2001500050000000600020001000000060009
0x18000b00060000000700030002000000060009 0x16000d00060000000700030002000000060009
0xc001700060000000700030002000000060009 0xa001900060000000700030002000000060009
0x1c000900060002000600040003000200060009 0x1a000700060002000600040003000200060009
0x6001b00060002000600040003000200060009 0x8001d00060002000600040003000200060009 0x21001f00000016 0x25002300000016
0x2d002b00000016 0x31002f00000016 0x35003300000016 0x39003700000016 0x2002700060002000300020001000000060009
0x2002800060002000300020001000000060009 0x2c0e2500000015 0x220e2700000015 0x10008a0f6a00030002000700030002000100060009
0x7e002200050002000500020001000000060009 0xe450f13000500040003000600020001000000060009
0x88005000050001000400030001000000060009 0x8c0018005d00060000000700030001000000060009
0x8a005c001900060000000700030001000000060009 0x20e450f1600060002000600040001000000060009
0x7c008200030001000600050001000000060009 0x2c001e0036003b00020000000700060001000000060009 0x7f001d0f7200000015
0xf730f7500000015 0xf0d0f1d0f7400060002000500040002000000060009 0x7800440024006b00030000000700040002000000060009
0xf670034002b00030002000600030002000100060009 0xf610032002d00030002000600030002000100060009
0x3c008a00050000000700030001000000060009 0x8a004e00050001000700030002000100060009
0x1c0e670eb400060002000500040002000100060009 0x3000020f2000010000000600040002000100060009
0x2e0006005e000300020001000600040002000100060009 0x2e0e77000300030002000600040002000100060009
0x40e77003100030002000600040002000100060009 0x600004002e000700030000000600040002000100060009 0x6100190f7600000015
0xf770f7900000015 0x10a010a210a400000015 0x13410a700000015 0x2610a900000015 0x10a610a810aa00000015 0x13810ad00000015
0x2410af00000015 0x13b002510ae00000015 0x10af10b100000015 0x10ac10ae10b000000015 0x210b300000015 0x11a10b500000015
0x10b210b410b600000015 0x210b900000015 0x11c10bb00000015 0x10b810ba10bc00000015
0x13a10bd0117000e00050004000000030005000e 0x13810b70119000e00050004000000030005000e 0x12410bf00000015 0x3010c100000015
0x12210c100000015 0x10be10c010c200000015 0x127003110c400000015 0x10c510c700000015 0x127002f10c800000015
0x10c910cb00000015 0x1299129b00000015 0x16f005b129c00000015 0x129d129f00000015 0xe12a100000015 0x193000f12a000000015
0x19012a300000015 0x12a112a500000015 0x12a012a212a400000015 0x19012a700000015 0x1012a900000015 0x193001112a800000015
0x12a912ab00000015 0x12a612a812aa00000015 0x18612ad00000015 0x5212af00000015 0x12ac12ae12b000000015
0x1a012a501850013000e000b000300040005000e 0x19e018412a40013000e000b000300040005000e
0x1a0018612aa0013000e000b000300040005000e 0x12ab018401a10013000e000b000300040005000e
0x12a50186019f0013000e000b000300040005000e 0x6612b300000015 0x17812b500000015 0x12b212b412b600000015
0x17b006912b800000015 0x14141416141800000015 0x1419005814091412001000070005000300050005000e
0x1e801ce1403000f00080005000300050005000e 0x4e141b00000015 0x1e2141d00000015 0x141a141c141e00000015 0x1e2142100000015
0x50142300000015 0x14201422142400000015 0xe142700000015 0x1e4142700000015 0x10142900000015 0x1e2142900000015
0x14261428142a00000015 0xe142d00000015 0x1e2142d00000015 0x10142f00000015 0x1e4142f00000015 0x142c142e143000000015
0x11a143300000015 0x16143500000015 0x14321434143600000015 0x1de143900000015 0x52143b00000015 0x1438143a143c00000015
0x238026615ba00010011000e0001002300070006000f 0x27a022c00040003000100080004000d 0x2760274028500060005000200080004000d
0x17a00e001cf000500040001000000080005000e 0x268017a00a3000900040001000000080005000e
0x28001780103001000040002000000080005000e 0x27015cd00000015 0x2615cf00000015 0x15cc15ce15d000000015
0x27813670179000e00050004000000080005000e 0x2761361017b000e00050004000000080005000e
0x278017a1360000e00050004000000080005000e 0x27601781366000e00050004000000080005000e
0x1367017a0277000e00050004000000080005000e 0x26a15d300000015 0x3015d500000015 0x269003115d400000015 0x15d515d700000015
0x15d215d415d600000015 0x2e15d900000015 0x26c15db00000015 0x15d815da15dc00000015 0x27415df00000015 0x415e100000015
0x15de15e015e200000015 0x2e402d800140011000e000b000b0005000e 0xa802ee012d00010003000000000015000b0006000f
0x110d02f0026f00010008000300000015000b0006000f 0x18401da02f100010005000400010015000b0006000f
0x18402ee01d900010005000400010015000b0006000f 0x132902d802ef0001000e000500010015000b0006000f
0x132302ee02d90001000e000500010015000b0006000f 0x2d802f013220001000e000500010015000b0006000f
0x16db02ee16d403e7000e000d00010015000b0006000f 0xa815f502f300010008000000000017000b0006000f
0x12c026e02f300010008000300000017000b0006000f 0x16d102f200290001000e000b00010017000b0006000f
0x2d802f216e200010013000e00010017000b0006000f 0x102b02f6018503e7000400000000001a000b0006000f
0x29a02f600a903e7000900000000001a000b0006000f 0x18602f616a003e7000900040000001a000b0006000f
0x15dd02f602df03e7000f00080001001a000b0006000f 0x2e002f802d503e70010000d0001001c000b0006000f
0x14c9176502fb03e7000e00050000001d000b0006000f 0x14c902fc176803e7000e00050000001d000b0006000f
0x14ed176f02ff03e7000e00050000001e000b0006000f 0x177f02d802ff0001000e000d0000001e000b0006000f
0x1735146f030300010005000300000021000b0006000f 0x17350304146800010005000300000021000b0006000f
0x2da0306006f0001000e000b00010023000b0006000f 0x36002a2153f004f0013000e00090005000e0005000e
0x5002a2153f03630013000e00090005000e0005000e 0x36201e402c90013000e000a0005000e0005000e
0x358001802d801e50010000e000b0005000e0005000e 0x35802d801e200170010000e000b0005000e0005000e
0x35a02da01e400190010000e000b0005000e0005000e 0x1802d801e2035b0010000e000b0005000e0005000e
0x2d802380227000b000800070006000e0005000e 0x1c18dd00000015 0x2da18df00000015 0x18dc18de18e000000015 0x1c18e300000015
0x32618e500000015 0x18e218e418e600000015 0x32618e900000015 0x1a18eb00000015 0x18e818ea18ec00000015 0x2da18ef00000015
0x7018f100000015 0x18ee18f018f200000015 0x32818f500000015 0x7018f700000015 0x18f418f618f800000015
0x361006f18fa00000015 0x18fb18fd00000015 0xf6199300000015 0x2199500000015 0x19921994199600000015
0x1aa19970373000e00040001000000190005000e 0x2199900000015 0x202199b00000015 0x1998199a199c00000015
0x199d01aa0373000e00050004000000190005000e 0x256199f00000015 0x3019a100000015 0x199e19a019a200000015 0x34419a500000015
0x419a700000015 0x19a419a619a800000015 0x19a901ac0371000e000d0004000000190005000e 0x819ab00000015 0x2f419ad00000015
0x19aa19ac19ae00000015 0x3e619b100000015 0x819b300000015 0x19b019b219b400000015
0x3aa19af0373000f000e000b000100190005000e 0x19b503aa03730011000f000e000100190005000e
0x3e60370040500130011000e000100190005000e 0x373000f19b600000015 0x19305b90005000600020001000400050010
0x17d05bb0002000100050006000400050010 0x18d05bb0002000100050006000400050010 0x19305bd0005000600020004000400050010
0x19f05bf0002000400050006000400050010 0x19d05bf0002000400050006000400050010 0x18d05bf0002000400050006000400050010
0x5be05bc05ba05b805b605b405b205b005ae05ac0d3d00000011 0xd3c0449001500610006000f000400030012
0x17905c10006000100040000000400050010 0x1a105c10006000100040000000400050010 0x9b05c30004000000060001000400050010
0x16f05c30004000000060001000400050010 0x5c205c00d3f00000011 0xd3e04490015006100060009000400030012
0x19305c50006000500020001000400050010 0x17d05c70002000100060005000400050010 0x18d05c70002000100060005000400050010
0x17b05c90004000500020001000400050010 0x17d05cb0002000100040005000400050010 0x18d05cb0002000100040005000400050010
0x17705cd0003000500020001000400050010 0x17d05cf0002000100030005000400050010 0x18d05cf0002000100030005000400050010
0x17b05d10004000500060001000400050010 0x1e9073b0002000400060003000500050010 0x1d9073b0002000400060003000500050010
0x73a07380736073407320730072e072c072a07280d5f00000011 0xd5a04610018001600670065008c00af000500030012
0xd5e046700180016006700640062009c00b7000500030012 0xd5a046900180016006700640062009c00af000500030012
0xd58046900180016006700640062009c0033000500030012 0xd5c04610018001600670063008c00bf000500030012
0xd5e04630018001600670063008c00b7000500030012 0xd5404650018001600670063008c003f000500030012
0xd5604630018001600670063008c003b000500030012 0xd5804610018001600670063008c0033000500030012
0xd5a0451001700670065000c00af000500030012 0xd5c04550017006700640062001c00bf000500030012
0xd5e04570017006700640062001c00b7000500030012 0xd5a04590017006700640062001c00af000500030012
0xd5c0451001700670063000c00bf000500030012 0xd5e0453001700670063000c00b7000500030012
0x23d073d0005000400030000000700050010 0x241073d0005000400030000000700050010 0x123073f0003000000050004000700050010
0x175073f0003000000050004000700050010 0x23f073f0003000000050004000700050010 0x73e073c0d6100000011
0xd60046b004d004100300033000700030012 0x23308bb0005000100030000000d00050010 0x1e108bd0005000600000004000d00050010
0x33708bf000400050006000d00040010 0x1e108c10003000600000004000d00050010 0x33708c3000400030006000d00040010
0x32f08c50003000600050004000d00050010 0x33708c70005000400030006000d00050010 0x32f08c90003000000050004000d00050010
0x13708cb0005000400030000000d00050010 0x32f08cd0003000000050006000d00050010 0x1e108cf0005000600030000000d00050010
0x8ce08cc08ca08c808c608c408c208c008be08bc08ba08b808b608b408b208b008ae08ac08aa08a808a608a408a208a0089e089c089a0898089608940d9100000011
0x27508d10002000400060001000d00050010 0x32908d30006000100020004000d00050010 0x27508d50003000400060001000d00050010
0x23308d70006000100030004000d00050010 0x27508d90003000400020001000d00050010 0x23308db0002000100030004000d00050010
0x32908dd0003000600020001000d00050010 0x23308df0002000100030006000d00050010 0x32908e10003000600020004000d00050010
0x33708e30002000400030006000d00050010 0x8e208e008de08dc08da08d808d608d408d208d00d9300000011
0xb308e50005000100030000000d00050010 0x18d08e70003000000050001000d00050010 0x2a50a4f0001000000020005000f00050010
0x1970a510006000500010000000f00050010 0x2a50a530001000000060005000f00050010 0x1970a550002000500030000000f00050010
0x3950a570003000000020005000f00050010 0x1970a590006000500030000000f00050010 0x3950a5b0003000000060005000f00050010
0x1970a5d0006000500020000000f00050010 0x3550a5f0002000000060005000f00050010 0xbb0a610002000100030000000f00050010
0x23d0a630003000000020001000f00050010 0xbb0a650006000100030000000f00050010 0x23d0a670003000000060001000f00050010
0xbb0a690006000100020000000f00050010 0x3550a6b0002000000060001000f00050010 0x10b0a6d0006000300020000000f00050010
0x3550a6f0002000000060003000f00050010 0x2a50a710002000100030005000f00050010 0x23d0a730003000500020001000f00050010
0x2a50a750006000100030005000f00050010 0x23d0a770003000500060001000f00050010 0x2a50a790006000100020005000f00050010
0x3550a7b0002000500060001000f00050010 0x3950a7d0006000300020005000f00050010 0x3550a7f0002000500060003000f00050010
0x3d70bcd0005000400030001001c00050010 0x3b10bcf0003000100050004001c00050010 0xbce0bcc0ded00000011
0xdea04e7002b0091008b003d00820033001c00030012 0xdea04e9002b0091008b003c003a00830033001c00030012
0xdec04e5002b0091008b003b00820030001c00030012 0x3810bd10003000600040002001d00050010
0x3b30bd30004000200030006001d00050010 0xbd20bd00def00000011 0x3b30bd50002000400030000001d00050010
0x2fd0bd70003000000020004001d00050010 0x3b30bd90005000400030000001d00050010 0x3d90bdb0003000000050004001d00050010
0x31d0bdd0005000400020000001d00050010 0x34b0bdf0002000000050004001d00050010 0x2fd0be10005000300020000001d00050010
0x34b0be30002000000050003001d00050010 0x2fd0be50005000300020004001d00050010 0x3b30be70002000400050003001d00050010
0xbe60be40be20be00bde0bdc0bda0bd80bd60bd40df100000011 0xdf004ef006d0009003f0063005f00450014004c001d00030012
0x3b30be90004000500030000001d00050010 0x1610beb0003000000040005001d00050010 0x3eb0bed0006000500030000001d00050010
0x20f0bef0003000000060005001d00050010 0x478002003e7000700400062000900060014 0x67047a000803e700050048006a000900060014
0x680066047a002803e700050048006a000900060014 0x6f0003047a004003e7000e0048006a000900060014
0x47c004003e7000c000000c0000b00060014 0x47e00400001000c008000c0000b00060014 0x48000400001000c00c000c1000b00060014
0x150482000200010004000000c2000b00060014 0x48400800001000d00c000c2000b00060014 0xb0486008003e7000d000000c8000b00060014
0x48800400001000c00c000c8000b00060014 0x48a00400001000c008000c8000b00060014 0x19048c000803e7000500c800ca000b00060014
0x48e00040001000100000084000d00060014 0x490000403e7000100840085000d00060014 0x492000403e700010080008c000d00060014
0x494008003e7000b00100094000d00060014 0x49600040001000100000044000e00060014 0x498000403e7000100400044000e00060014
0x49a000403e7000100440045000e00060014 0x7d049c00020001000900000046000e00060014 0x49e000403e7000100440046000e00060014
0x4a0000403e7000100400046000e00060014 0x4104a200100001000700000054000e00060014 0x4a4004003e7000b00500054000e00060014"

/-- Rows, chunk 1. -/
noncomputable def rowsA1 : List Nat := nats% "
0xe240e260e2800000015 0x2c0e2b00000015 0x260e2d00000015 0xe2a0e2c0e2e00000015 0x2b00290e3000000015 0xe310e3300000015
0x20e3500000015 0x40e3700000015 0x1e0e3700000015 0xe340e360e3800000015 0xe3900360e3200030002000600020001000000060009
0xe390e2f003900030002000600020001000000060009 0x200e3b00000015 0x3100210e3a00000015 0x2e0e3d00000015 0xe3b0e3f00000015
0xe3a0e3c0e3e00000015 0x300e4100000015 0x260e4300000015 0xe400e420e4400000015
0x320036003100040003000600030001000000060009 0x340038002f00040003000600030001000000060009
0x28002300020000000700060002000000060009 0x360e4700000015 0x380e4900000015 0x5f00190f7a00000015 0xf7b0f7d00000015
0x6c00640f7800060000000700040002000100060009 0x6a00620f7c00060000000700040002000100060009
0xf5b005e001d00060002000700040002000100060009 0x1c00600f5a00060002000700040002000100060009
0x4001300050000000600020001000000060009 0x4c008800030001000400030001000000060009
0x88002e00040003000400030001000000060009 0x340f7f00000015 0x1a0f8100000015 0xf7e0f800f8200000015
0x2e0f83000300060002000600040003000100060009 0x340f8500000015 0x3500190f8400000015 0x160f8700000015 0xf850f8900000015
0xf840f860f8800000015 0x3300190f8a00000015 0xf8b0f8d00000015 0xf89008c001100060000000700060003000100060009
0x10008a0f8800060000000700060003000100060009 0xe008c0f8c00060000000700060003000100060009 0x2c0f8f00000015
0x1a0f9100000015 0x119003710cc00000015 0x10cd10cf00000015 0x12d000310d000000015 0x10d110d300000015 0x13a10d500000015
0x2a10d700000015 0x10d410d610d800000015 0x13b003310da00000015 0x10db10dd00000015
0x148013a011b0014000e0005000000030005000e 0x13a011c014b0014000e0005000000030005000e
0x13c0128009610ca000f00090008000000030005000e 0x12b003710de00000015 0x10df10e100000015 0x3a10e300000015
0x12810e500000015 0x10e210e410e600000015 0x3810e900000015 0x13a10eb00000015 0x10e810ea10ec00000015
0x13d003710ee00000015 0x10ef10f100000015 0x3810f300000015 0x3610f500000015 0x10f210f410f600000015 0x12b912bb00000015
0x16f006b12bc00000015 0x12bd12bf00000015 0x6212c100000015 0x1a012c300000015 0x12c012c212c400000015 0x6812c700000015
0x19012c900000015 0x12c612c812ca00000015 0x6812cd00000015 0x17612cd00000015 0x17412cf00000015 0x12cc12ce12d000000015
0x16f007512d200000015 0x12d312d500000015 0x16f007312d600000015 0x12d712d900000015 0x1a012db00000015 0x6612dd00000015
0x19e12dd00000015 0x12da12dc12de00000015 0x6812e100000015 0x1a012e300000015 0x1a1006712e200000015 0x12e312e500000015
0x1f2011a001400130005000300050005000e 0x1d0143f00000015 0x5c144100000015 0x143e1440144200000015 0x1d4144500000015
0x5c144700000015 0x14441446144800000015 0x1d3005b144a00000015 0x144b144d00000015 0x1e4144f00000015 0x5c145100000015
0x144e1450145200000015 0x1e2145500000015 0x1e4145700000015 0x14541456145800000015 0x1e9005b145a00000015
0x145b145d00000015 0x1e6145f00000015 0x5c146100000015 0x1e8146100000015 0x145e1460146200000015 0x5a146500000015
0x1db005b146400000015 0x1d8146700000015 0x1465146900000015 0x15e3017a0277000e000d0004000000080005000e 0x2e15e500000015
0x27615e700000015 0x15e415e615e800000015 0x2e15eb00000015 0x27815ed00000015 0x15ea15ec15ee00000015
0x284027801cf0014000e0005000000080005000e 0x3815f100000015 0x26c15f300000015 0x15f015f215f400000015 0x27815f700000015
0x3615f900000015 0x15f615f815fa00000015 0x277003915fc00000015 0x15fd15ff00000015 0x27c160100000015 0x36160300000015
0x16001602160400000015 0x27b0039160600000015 0x1607160900000015 0x1270045160a00000015 0x160b160d00000015
0x3e160f00000015 0x268161100000015 0x30f000f178400000015 0x1785178700000015 0x3110063178800000015 0x1789178b00000015
0x1dc0322178a0001001300050000001f000c0006000f 0x17410324178603e70010000b00010021000c0006000f
0x232022402d5000300020001000d0004000d 0x2c403260225000600020001000d0004000d 0x32e02d4000500030002000d0004000d
0x1e000e8033b0014000500010000000d0005000e 0x32800e9000e000d00010000000d0005000e 0x32800ea000e000d00010000000d0005000e
0x18e178d00000015 0x22178f00000015 0x178c178e179000000015 0x326133d00b00135000e000500030000000d0005000e
0x32b0021179200000015 0x1793179500000015 0x32d0021179600000015 0x1797179900000015 0x22179b00000015 0x326179d00000015
0x179a179c179e00000015 0x2617a100000015 0x32a17a300000015 0x7202a015c518fc0013000e00090007000e0005000e
0x328177502380355000f000d000b0007000e0005000e 0x35418e1000f000e000b0007000e0005000e
0x35a18f302380010000e000b0007000e0005000e 0x78032616f70279000e000d000b0008000e0005000e
0x32616f702760077000e000d000b0008000e0005000e 0x35618ff00000015 0x78190100000015 0x18fe1900190200000015
0x30a02da0014000e000c000b000e0005000e 0x35c02d800140011000e000b000e0005000e
0xb60138036900010003000000000015000e0006000f 0xfed0278036b00010008000000000015000e0006000f
0xfed0368027700010008000000000015000e0006000f 0x27803680fe600010008000000000015000e0006000f
0x11130276036900010008000300000015000e0006000f 0x181903680001000e000500010015000e0006000f
0x18370024036903e7000e000d00010015000e0006000f 0x183d0368002503e7000e000d00010015000e0006000f
0xb4036e15fe00010008000000000017000e0006000f 0x15fb036e00b700010008000000000017000e0006000f
0x182b036e00210001000e000b00010017000e0006000f 0x1847036d00010013000e00010017000e0006000f
0xb60370019303e70004000000000019000e0006000f 0x101f02a2037103e70009000000000019000e0006000f 0x19b719b900000015
0x37019bb00000015 0x1019bd00000015 0x19ba19bc19be00000015 0x40202f419b80013000e000b000300190005000e
0x19bf02f404050013000e000b000300190005000e 0x19a3043403a903e7000f00070001001a00190006000f
0x11000ca0259000300010000001a0004000d 0x20800f80377000600020000001a0004000d 0x3f6028a02b7000500040001001a0004000d
0x37403180407000600040002001a0004000d 0x206015a00c801af0005000400030000001a0005000e 0x15819c100000015 0x3219c300000015
0x19c019c219c400000015 0x20619c700000015 0x2619c900000015 0x19c619c819ca00000015 0x3819cd00000015 0x15819cf00000015
0x19cc19ce19d000000015 0x42001b003470014000d00040000001a0005000e 0x3e803ac02f70011000f000b0001001a0005000e
0x3d419d300000015 0x6c19d500000015 0x17d05d30006000100040005000400050010 0x1a305d30006000100040005000400050010
0x17705d50003000500060001000400050010 0x17d05d70006000100030005000400050010 0x1a305d70006000100030005000400050010
0x17705d90003000500040001000400050010 0x19705db0004000100030005000400050010 0x17b05dd0004000200060001000400050010
0x19305df0006000100040002000400050010 0x17705e10003000200060001000400050010 0x19305e30006000100030002000400050010
0x17705e50003000200040001000400050010 0x19705e70004000100030002000400050010 0x17705e90003000600040001000400050010
0x19705eb0004000100030006000400050010 0x18d05ed0004000200060005000400050010 0x19d05ed0004000200060005000400050010
0x19305ef0006000500040002000400050010 0x18d05f10003000200060005000400050010 0x19905f10003000200060005000400050010
0x19305f30006000500030002000400050010 0x18d05f50003000200040005000400050010 0x19905f50003000200040005000400050010
0x19705f70004000500030002000400050010 0x1a305f90003000600040005000400050010 0x12507410005000400010000000700050010
0x17707410005000400010000000700050010 0x22d07430001000000050004000700050010 0x22f07430001000000050004000700050010
0x74207400d6300000011 0xd62046b004d004100300003000700030012 0xd60046d004d0040003e00340033000700030012
0xd60046f004c004a004100380033000700030012 0x1cb0745000400060001000700040010 0x22d07470006000100000004000700050010
0xa107470006000100000004000700050010 0x24d07490005000400060001000700050010 0x22d074b0006000100050004000700050010
0x22f074b0006000100050004000700050010 0x177074d0005000400000001000700050010 0x22d074f000100050004000700040010
0x22f074f000100050004000700040010 0x17707510005000600000001000700050010 0x1cb0753000100050006000700040010
0x17707550005000600000004000700050010 0x1cb0757000400050006000700040010
0x756075407520750074e074c074a0748074607440d6500000011 0xd64046f004c004a00410038000b000700030012
0x23907590003000600040002000700050010 0x23d075b0004000200030006000700050010 0x8e608e40d9500000011
0xd8a0495006c006a000b0025009400cc000d00030012 0xd90048f006b000d0025008400d4000d00030012
0xd92048f006b000d002500840050000d00030012 0xd94048f006b000b0023008400dd000d00030012
0x19308e90004000500030000000e00050010 0x35508eb0003000000040005000e00050010 0x19308ed0006000500030000000e00050010
0x35d08ef0003000000060005000e00050010 0x19308f10006000500040000000e00050010 0x1e308f30004000000060005000e00050010
0x36108f30004000000060005000e00050010 0x35508f50006000300040000000e00050010 0x1e308f70004000000060003000e00050010
0x36108f70004000000060003000e00050010 0x35508f90006000300040005000e00050010 0x36508fb0004000500060003000e00050010
0x8fa08f808f608f408f208f008ee08ec08ea08e80d9700000011 0xd9604ab0070006e001d00050029006400c4000e00030012
0x2a308fd0003000500020001000e00050010 0x23908fd0003000500020001000e00050010 0x32908fd0003000500020001000e00050010
0x2db08fd0003000500020001000e00050010 0x2a108ff0002000100030005000e00050010 0x32708ff0002000100030005000e00050010
0x23d0a810006000300020001000f00050010 0x3550a830002000100060003000f00050010
0xa820a800a7e0a7c0a7a0a780a760a740a720a700a6e0a6c0a6a0a680a660a640a620a600a5e0a5c0a5a0a580a560a540a520a500a4e0a4c0a4a0a480db700000011
0x27b0a850006000100040000000f00050010 0x39d0a850006000100040000000f00050010 0xb90a870004000000060001000f00050010
0x1e70a870004000000060001000f00050010 0x39b0a870004000000060001000f00050010 0xa860a840db900000011
0xbb0a890002000100030000000f00050010 0xef0a890002000100030000000f00050010 0x23d0a8b0003000000020001000f00050010
0x2df0a8b0003000000020001000f00050010 0xbb0a8d0006000100030000000f00050010 0x1e90a8d0006000100030000000f00050010
0x23d0a8f0003000000060001000f00050010 0x3970a8f0003000000060001000f00050010 0xbb0a910006000100020000000f00050010
0x1e90a910006000100020000000f00050010 0x3550a930002000000060001000f00050010 0x10b0a950006000300020000000f00050010
0x1e90a950006000300020000000f00050010 0x2df0a950006000300020000000f00050010 0x3550a970002000000060003000f00050010
0x23d0a990006000300020001000f00050010 0x40f0bf10006000500040000001d00050010 0x20f0bf30004000000060005001d00050010
0x40f0bf50006000300040000001d00050010 0x3b30bf70004000000060003001d00050010 0x40f0bf90006000300040005001d00050010
0x3b30bfb0004000500060003001d00050010 0xbfa0bf80bf60bf40bf20bf00bee0bec0bea0be80df300000011
0xdf204ef006d000700410063006100430014003b001d00030012 0xdee04f1006c006a00070041006300610043009400bf001d00030012
0xdee04ed006b00070041006300610043001400bf001d00030012 0x4f30071003f0067007f0024007f001e00030012
0x1bb0bfd0005000400010000001e00050010 0x2bb0bfd0005000400010000001e00050010 0x1630bff0001000000050004001e00050010
0x28f0bff0001000000050004001e00050010 0xbfe0bfc0df500000011 0x4110c010002000400060001001e00050010
0x3850c030006000100020004001e00050010 0x4110c050005000400060001001e00050010 0x28f0c070006000100050004001e00050010
0x31f0c090005000400020001001e00050010 0x28f0c0b0002000100050004001e00050010 0x3850c0d0005000600020001001e00050010
0x2cb0c0f0002000100050006001e00050010 0x3850c110005000600020004001e00050010 0x4a6004003e7000b00100054000e00060014
0x6b04a800040001000d00500056000e00060014 0x3f04a8001003e7000700500056000e00060014
0x40003e04a8001403e7000700500056000e00060014 0x4aa000403e7000d00200064000e00060014
0x4ac00100001000700000050000f00060014 0x4ae001003e7000700500052000f00060014 0x4b0004003e7000b00500054000f00060014
0x4b2000103e7000000000005001500060014 0x4b400010001000000040005001500060014 0x4b600010001000000040015001500060014
0x4b8000103e7000000200025001500060014 0x4ba000403e7000100840085001500060014 0x4bc000403e7000100800085001500060014
0x5f04be000403e7000400840095001500060014 0x4c000010001000300000041001700060014 0x4c2000103e7000300400041001700060014
0x4c4000103e7000300400043001700060014 0x4c600010001000800200061001700060014 0x4c800400001000c00c000c1001700060014
0x4ca00400001000c008000c1001700060014 0x40002002904cc00420001000e00c000c3001700060014
0x2504cc00800001000d00c000c3001700060014 0x4ce000203e700000000000a001900060014 0x4d00002000100000008000a001900060014"

/-- Rows, chunk 2. -/
noncomputable def rowsA2 : List Nat := nats% "
0xe460e480e4a00000015 0x3d00290e4c00000015 0xe4d0e4f00000015 0xe29001e003b00030002000700020001000000060009
0x36002c0e3e00030002000600040001000000060009 0x380e3f002d00030002000600040001000000060009
0x2a0e3f003700030002000600040001000000060009 0x36002e003500040003000600030001000000060009 0x3c0e5100000015
0x20e5300000015 0xe500e520e5400000015 0x2a0e55003700010000000700060002000100060009 0x41003f00000016 0x45004300000016
0x4d004b00000016 0x51004f00000016 0x20000e00030002000600040003000000060009 0x5d005b00000016
0x28001f00040002000700060002000000060009 0xa002400050002000300020001000000060009 0x5c0e5700000015 0x5d00290e5600000015
0x260e5900000015 0xe570e5b00000015 0xe560e580e5a00000015 0xf8e0f900f9200000015
0x300f93000500060002000700060004000100060009 0x40004a0062006700010000000500040003000200060009
0x4c00400062006900050004000500040003000200060009 0x4a003e0064006700050004000500040003000200060009 0x1b000d0f9400000015
0xf950f9700000015 0x6a00620f9600060002000700040003000200060009 0x64000c0092006b00030000000700040003000200060009
0x62006a0092000b00040002000700040003000200060009 0xe990062006d00060000000700060004000200060009
0xe930064006b00060000000700060004000200060009 0xe99006a006500060000000700060004000200060009
0xe93006c006300060000000700060004000200060009 0x12006e00050000000700060005000200060009
0x92004a00040003000700050004000300060009 0x1600920ea400060000000700060004000300060009
0x920e9f001900060000000700060004000300060009 0x940ea5001700060000000700060004000300060009 0x990097000300000002000c
0x9d009b000400000002000c 0xa700a5000900000002000c 0xb300b1000d00000002000c 0xb700b5000e00000002000c
0xbb00b9000f00000002000c 0x11b004310f800000015 0x10f910fb00000015 0x12410fd00000015 0x4210ff00000015
0x10fc10fe110000000015 0x12a110300000015 0x40110500000015 0x11021104110600000015 0x42110900000015 0x12c110b00000015
0x1108110a110c00000015 0x42110f00000015 0x138111100000015 0x110e1110111200000015 0x8111500000015 0x12c111500000015
0x6111700000015 0x11141116111800000015 0x142111b00000015 0x8111d00000015 0x111a111c111e00000015 0x1470007112000000015
0x1121112300000015 0x6112500000015 0x146112700000015 0x12e012e212e400000015
0x126701920178016f0013000e0008000500040005000e 0x1261017a016e01930013000e0008000500040005000e
0x12c501960178016f0013000f0008000500040005000e 0x16f007d12e600000015 0x12e712e900000015
0x1a01297017c12e80013000e0009000500040005000e 0x6c12eb00000015 0x18612ed00000015 0x12ea12ec12ee00000015
0x18612f100000015 0x1a12f300000015 0x12f012f212f400000015 0x17612f700000015 0x7c12f900000015 0x175007d12f800000015
0x12f912fb00000015 0x12f612f812fa00000015 0x18412fd00000015 0x7012ff00000015 0x12fc12fe130000000015 0x190130300000015
0x74130500000015 0x13021304130600000015 0x70130900000015 0x14641466146800000015 0x1d8146b00000015 0x5c146d00000015
0x146a146c146e00000015 0x5c147100000015 0x1de147300000015 0x14701472147400000015 0x1f3005d147600000015
0x1477147900000015 0x1f8147b00000015 0x5c147d00000015 0x147a147c147e00000015 0x1f2143101db0013000e000b000300050005000e
0x1f4142b01d90013000e000b000300050005000e 0x142b01da01f30013000e000b000300050005000e 0x1ea148100000015 0xc148300000015
0x14801482148400000015 0x16e148700000015 0x62148900000015 0x14861488148a00000015 0x170148d00000015 0x68148f00000015
0x148c148e149000000015 0x5e149300000015 0x160e1610161200000015 0x3e161500000015 0x27e161700000015
0x16141616161800000015 0x42161b00000015 0x44161d00000015 0x161a161c161e00000015 0x8162100000015 0x272162300000015
0x16201622162400000015 0x8162700000015 0x276162900000015 0x16261628162a00000015 0x2830007162c00000015
0x162d162f00000015 0x27c0276162e0013000f000e000100080005000e 0x2820276010201cf0013000e0005000200080005000e
0x275004b163000000015 0x1631163300000015 0x277004b163400000015 0x1635163700000015
0x276131d160c000e00080005000300080005000e 0x2690061163800000015 0x1639163b00000015 0x269005f163c00000015
0x17a017a217a400000015 0x2617a700000015 0x33817a900000015 0x17a617a817aa00000015
0x232018e103502730008000700040000000d0005000e 0x32617ad00000015 0x2a17af00000015 0x17ac17ae17b000000015
0x2c17b300000015 0x32a17b500000015 0x17b217b417b600000015 0x3260002018f000e000d00040000000d0005000e
0x3280004018d000e000d00040000000d0005000e 0x326018c0005000e000d00040000000d0005000e
0x2018c0329000e000d00040000000d0005000e 0x33a018e0014000d00040000000d0005000e
0x32a02740235000f000800070000000d0005000e 0x32a029e00b01560000f000900070000000d0005000e 0x3817b900000015
0x32617bb00000015 0x17b817ba17bc00000015 0xe817bf00000015 0xc17c100000015 0x17be17c017c200000015
0x338013617c30013000d00030001000d0005000e 0x2a20372129003e70009000400000019000e0006000f
0x362037210dc03e70013000300010019000e0006000f 0x13990362037103e70013000500010019000e0006000f
0x10470376019303e7000400000000001a000e0006000f 0xb602a2037703e7000900000000001a000e0006000f
0x2a0037600b703e7000900000000001a000e0006000f 0x19216ad037703e7000900040000001a000e0006000f
0x16a70376019303e7000900040000001a000e0006000f 0x2360376027703e7000800070001001a000e0006000f
0x156d0376035503e7000f00070001001a000e0006000f 0x15e90354037703e7000f00080001001a000e0006000f
0x15ef0376035503e7000f00080001001a000e0006000f 0x105d0378123403e7000400000000001b000e0006000f
0x1853002c03790001000e000b0001001b000e0006000f 0x2a2037a019303e7000900040000001c000e0006000f
0x2da17b1037b03e7000d000b0001001c000e0006000f 0x2da037c185603e70010000b0001001c000e0006000f
0x18950380006303e7000e00050000001d000e0006000f 0x189b037e006503e7000e00050000001d000e0006000f
0x18e7006c03810001000e000d0000001d000e0006000f 0x18ed006a037f0001000e000d0000001d000e0006000f
0x162b0380187803e7000f00080001001d000e0006000f 0x12cb038401e503e7000500040000001e000e0006000f
0x18bd0068038303e7000e00050000001e000e0006000f 0x18b70066038503e7000e00050000001e000e0006000f 0x19d219d419d600000015
0xc80430015900010003000000000015001a0006000f 0x19cb037404310001000e000500010015001a0006000f
0xc819d1043300010003000000000017001a0006000f 0x19c50406043503e70013000300010019001a0006000f
0x258028b03e7000800070001001a001a0006000f 0x28c025b03e7000800070001001a001a0006000f
0x34619d7043703e70010000d00010022001a0006000f 0x37a031a02f9000e000c000b0001001c0005000e
0x31c02fa0381000e000c000b0001001d0005000e 0x40c03ea038100130011000e0001001d0005000e
0x21200fc0385000600020000001e0004000d 0x21201620413000600040000001e0004000d 0x41001620211000600040000001e0004000d
0x3fa029002bb000500040001001e0004000d 0x2ca02900411000600040001001e0004000d 0x412031e0385000600040002001e0004000d
0x3f803b403db000500040003001e0004000d 0x1b8016200cc00fd0004000300010000001e0005000e 0x2e19d900000015 0x3019db00000015
0x19d819da19dc00000015 0x28f003119de00000015 0x19df19e100000015 0x34c19e300000015
0x19905f90003000600040005000400050010 0x19705fb0004000500030006000400050010 0x19305fd0003000600040002000400050010
0x19705ff0004000200030006000400050010
0x5fe05fc05fa05f805f605f405f205f005ee05ec05ea05e805e605e405e205e005de05dc05da05d805d605d405d205d005ce05cc05ca05c805c605c40d4100000011
0x19706010004000100030000000400050010 0x9b06030003000000040001000400050010 0x19b06050006000100030000000400050010
0x9b06070003000000060001000400050010 0x1a106090006000100040000000400050010 0x9b060b0004000000060001000400050010
0x1a1060d0006000300040000000400050010 0x197060f0004000000060003000400050010 0x1a106110006000300040001000400050010
0x19706130004000100060003000400050010 0x6120610060e060c060a060806060604060206000d4300000011
0xd42044b00150060005e00160019000400030012 0xd3c044b00150060005e0016000f000400030012
0xd4004490015005f0006001f000400030012 0xd4204490015005f00060019000400030012 0x19706150002000400030001000400050010
0x18706170003000100020004000400050010 0x19706190005000400030001000400050010 0x17d061b0003000100050004000400050010
0x199061b0003000100050004000400050010 0x239075d0005000600040002000700050010 0x233075f0004000200050006000700050010
0x23907610005000600030002000700050010 0x23307630003000200050006000700050010 0x23d07650005000400030002000700050010
0x23307670003000200050004000700050010 0x23d07690005000400030006000700050010 0x24f076b0003000600050004000700050010
0x76a07680766076407620760075e075c075a07580d6700000011 0xd64046b004b00410030000b000700030012
0xd66046b004b003f0030003f000700030012 0x17b076d0005000400030000000800050010 0x281076d0005000400030000000800050010
0x127076f0003000000050004000800050010 0x27b076f0003000000050004000800050010 0x27f076f0003000000050004000800050010
0x76e076c0d6900000011 0xd6804710079004500110033000800030012 0xa307710005000100030000000800050010
0x22d07710005000100030000000800050010 0x17907730003000000050001000800050010 0x27f07730003000000050001000800050010
0x77207700d6b00000011 0xd6a04710079004500110022000800030012 0xa307750002000100030000000800050010
0x23708ff0002000100030005000e00050010 0x2d908ff0002000100030005000e00050010 0x8fe08fc0d9900000011
0xd9804ab0070006e001d00050029006400a0000e00030012 0xb709010004000100030000000e00050010
0x23709010004000100030000000e00050010 0x13909030003000000040001000e00050010 0x35509030003000000040001000e00050010
0xb709050006000100030000000e00050010 0x23709050006000100030000000e00050010 0x1e309070003000000060001000e00050010
0x35d09070003000000060001000e00050010 0xb709090006000100040000000e00050010 0x27709090006000100040000000e00050010
0x1e3090b0004000000060001000e00050010 0x361090b0004000000060001000e00050010 0x355090d0006000300040000000e00050010
0x363090d0006000300040000000e00050010 0x1e3090f0004000000060003000e00050010 0x361090f0004000000060003000e00050010
0x35509110006000300040001000e00050010 0x36309110006000300040001000e00050010 0x23709130004000100060003000e00050010
0x2c709130004000100060003000e00050010 0x36109130004000100060003000e00050010 0x2df0a990006000300020001000f00050010
0x3550a9b0002000100060003000f00050010 0xa9a0a980a960a940a920a900a8e0a8c0a8a0a880dbb00000011
0xdb004b100080006002f005400f2000f00030012 0xdba04b100080006002f005400a6000f00030012
0xdb404ad00070031005000f4000f00030012 0xdb604ad00070031005000a4000f00030012 0xdb404af00070030002e005200f4000f00030012
0xdba04af00070030002e005200a6000f00030012 0xdb804ad0007002f005000f6000f00030012 0xdba04ad0007002f005000a6000f00030012
0xc30a9d0002000100030000001500050010 0x2510a9d0002000100030000001500050010 0x2f10a9f0003000000020001001500050010
0xc30aa10006000100030000001500050010 0x2510aa10006000100030000001500050010 0x1fb0aa30003000000060001001500050010
0xc30aa50006000100020000001500050010 0x22b0aa50006000100020000001500050010 0x1fb0aa70002000000060001001500050010
0x2f10aa90006000300020000001500050010 0x1fb0aab0002000000060003001500050010 0x2f10aad0006000300020001001500050010
0x3690aaf0002000100060003001500050010 0xaae0aac0aaa0aa80aa60aa40aa20aa00a9e0a9c0dbd00000011
0x4110c130002000400050006001e00050010 0xc120c100c0e0c0c0c0a0c080c060c040c020c000df700000011
0x2110c15000400060001001e00040010 0x28f0c170006000100000004001e00050010 0x4130c170006000100000004001e00050010
0x2bb0c190005000400060001001e00050010 0x4250c190005000400060001001e00050010 0x28f0c1b0006000100050004001e00050010
0x4130c1b0006000100050004001e00050010 0x2bb0c1d0005000400000001001e00050010 0x1bb0c1d0005000400000001001e00050010
0x28f0c1f000100050004001e00040010 0x1630c1f000100050004001e00040010 0x2bb0c210005000600000001001e00050010
0x1bb0c210005000600000001001e00050010 0x2110c23000100050006001e00040010 0x4130c250005000600000004001e00050010
0x3fb0c250005000600000004001e00050010 0x1bb0c250005000600000004001e00050010 0x2110c27000400050006001e00040010
0xc260c240c220c200c1e0c1c0c1a0c180c160c140df900000011 0x1650c290005000400030000001e00050010
0x1bb0c290005000400030000001e00050010 0x3b70c290005000400030000001e00050010 0x3dd0c290005000400030000001e00050010
0x4d2000203e700000010001a001900060014 0x4d40002000100000008002a001900060014 0x4d6000203e700040080008a001900060014
0x4d800020001000000000012001a00060014 0x4da000203e7000000100012001a00060014 0x4dc0002000100000008001a001a00060014
0x4de001003e7000700500052001a00060014 0x4e0000203e7000900800092001a00060014 0x304e2004003e7000e00400042001b00060014
0x504e200400001000e00400042001b00060014 0x4e400020001000400000082001c00060014 0x4e6000203e7000400800082001c00060014
0x4e8000203e7000400800083001c00060014 0x4ea0002000100040008008a001c00060014 0x6104ec00040001000400000014001d00060014
0x6d04ee000403e7000d00100014001d00060014 0x704f0001003e7000f00000094001d00060014 0x4f200040001000400000024001e00060014
0x4f4000403e7000400200024001e00060014 0x4f6000403e7000400240025001e00060014 0x4f80004000100040008002c001e00060014
0x4fa000403e700040020002c001e00060014 0x4fc00200001000900300034001e00060014 0x4fe00080001000300000018001f00060014
0x500000803e7000300100018001f00060014"

/-- Rows, chunk 3. -/
noncomputable def rowsA3 : List Nat := nats% "
0x5a0e5d00000015 0x5b00290e5c00000015 0x260e5f00000015 0xe5d0e6100000015 0xe5c0e5e0e6000000015
0x24001e0e6000040000000700060002000000060009 0x2200200e5a00040000000700060002000000060009
0x240e5b002100040000000700060002000000060009 0x1e0e5b002300040000000700060002000000060009
0x200e61002500040000000700060002000000060009 0x10005a000d00040000000700060003000200060009
0xe005c000b00040000000700060003000200060009 0x61005f00000016 0x600044004100030001000400020001000000060009
0x5e0040004500030001000400020001000000060009 0x420040006100030001000400020001000000060009 0x400e6300000015
0x20e6500000015 0xe620e640e6600000015 0x300e6900000015 0x3e0e6b00000015 0xe680e6a0e6c00000015
0x600e6d000700040003000500040002000100060009 0x45002f0e6e00000015 0xe6f0e7100000015 0xc300c1001500000002000c
0xcb00c9001a00000002000c 0x1190117000400030002000c 0x11d011b000500030002000c 0x1250123000700030002000c
0x13b0139000e00030002000c 0x13f013d000f00030002000c 0x1470145001300030002000c 0x15b0159001a00030002000c
0x171016f000500040002000c 0x1770175000700040002000c 0x17b0179000800040002000c 0x17f017d000900040002000c
0x1870185000b00040002000c 0x18f018d000d00040002000c 0x1930191000e00040002000c 0x1970195000f00040002000c
0x1a1019f001300040002000c 0x1b101af001a00040002000c 0x1bb01b9001e00040002000c 0x1cd01cb000700050002000c
0x1d101cf000800050002000c 0x1d501d3000900050002000c 0x1db01d9000b00050002000c 0x1e101df000d00050002000c
0x11241126112800000015 0x13c11190139000f000e000b000100030005000e 0x13e012c01430011000f000b000100030005000e
0x144013e01330013000f000c000100030005000e 0x111f013e013b0011000f000e000100030005000e
0x1129013c01390013000f000e000100030005000e 0x13c013a11220013000f000e000100030005000e
0x1440142013b00130011000e000100030005000e 0x118112b00000015 0x50112d00000015 0x1170051112c00000015 0x112d112f00000015
0x112a112c112e00000015 0x13d004d113000000015 0x1131113300000015 0x13d004b113400000015 0x1135113700000015
0x138113900000015 0x10113b00000015 0x1138113a113c00000015 0x113d012c01470013000e000b000300030005000e 0x64113f00000015
0x116114100000015 0x113e1140114200000015 0x66114500000015 0x1a0130b00000015 0x1308130a130c00000015
0x130d1307017c12fa0013000e0009000700040005000e 0x1970073130e00000015 0x130f131100000015
0x190018601740181000e000b000a000700040005000e 0x19212570176018d000e000d000b000700040005000e
0x19612f50193000f000e000b000700040005000e 0x1981301017401930010000e000b000700040005000e
0xfdd01a6017b0001000800000000001500040006000f 0x17a01a40fdc0001000800000000001500040006000f
0x17801a60fd60001000800000000001500040006000f 0x16e01a60001000500040001001500040006000f
0x24018c01a703e7000d00040001001500040006000f 0x18c01a4002303e7000d00040001001500040006000f
0x122b01a8009b0001000800000000001700040006000f 0x116017a01a90001000800030000001700040006000f
0x18411c501a90001000c000b0001001700040006000f 0x11cb01a811ce0001000e000b0001001700040006000f
0x11e701a8019300010013000e0001001700040006000f 0x9a01ac03e7000400000000001900040006000f
0x1a001ac11f003e7001300050001001900040006000f 0x11f701ae019703e7000f00070001001a00040006000f
0x11fd01ae019703e7000f00080001001a00040006000f 0x120701b2120a0001000f000b0001001b00040006000f 0x60149500000015
0x14921494149600000015 0x5e149900000015 0x1d4149b00000015 0x1498149a149c00000015 0x5e149f00000015 0x1e014a100000015
0x149e14a014a200000015 0x13d514a313c912be000f000d0007000400050005000e 0x6214a500000015 0x1f414a700000015
0x14a414a614a800000015 0x6814ab00000015 0x1e214ad00000015 0x14aa14ac14ae00000015 0x1f814b100000015 0x6614b300000015
0x14b014b214b400000015 0x1f4142501d2007d0013000e0009000500050005000e 0x1f2141f01d4007b0013000e0009000500050005000e
0x1e201de01c801db000e000d000b000600050005000e 0x1cf006f14b600000015 0x14b714b900000015 0x1cb007714ba00000015
0x14bb14bd00000015 0x163d163f00000015 0x68164100000015 0x276164300000015 0x16401642164400000015
0x276161f01ce000e000a0008000500080005000e 0x1c164700000015 0x1a164900000015 0x16461648164a00000015 0x1c164d00000015
0x1a164f00000015 0x164c164e165000000015 0x271001b165200000015 0x1653165500000015
0x27a16510277000f000e000b000700080005000e 0x276164b027b000f000e000b000700080005000e
0x27c02761654000f000e000c000700080005000e 0xa2028600370001000800000000001700080006000f
0x12602880001000800030000001700080006000f 0x15d1027602890001000e000c0001001700080006000f
0x1051017a028d03e7000400000000001a00080006000f 0x178028c105003e7000400000000001a00080006000f
0x178028c163e03e7000900040000001a00080006000f 0x17a028a163a03e7000900040000001a00080006000f
0x22c028c03e7000800070001001a00080006000f 0x30027a028d03e7000f00080001001a00080006000f 0x32c17c500000015
0x4417c700000015 0x17c417c617c800000015 0x339000917ca00000015 0x17cb17cd00000015
0x328030802d5000e000c000b0001000d0005000e 0x32a17070327000f000e000b0001000d0005000e
0x32c17010329000f000e000b0001000d0005000e 0x3261701032b000f000e000b0001000d0005000e
0x332032a02d50011000f000b0001000d0005000e 0x33002d4032b0011000f000b0001000d0005000e
0x32c02d403330011000f000b0001000d0005000e 0x3360308032b0013000f000c0001000d0005000e
0x32c032617cc0013000f000e0001000d0005000e 0x3360332032900130011000e0001000d0005000e
0x3360326033100130011000e0001000d0005000e 0x3380328033300130011000e0001000d0005000e 0x32d004b17ce00000015
0x17cf17d100000015 0x32817d300000015 0x1017d500000015 0x17d217d417d600000015 0x32617d900000015 0x1017db00000015
0x17d817da17dc00000015 0x18bd0384006703e7000e00050000001e000e0006000f 0x18f903840001000e000d0000001e000e0006000f
0x238165b03850001000900070001001e000e0006000f 0x236166103830001000900070001001e000e0006000f
0x2360384165a0001000900070001001e000e0006000f 0x1661038402390001000900070001001e000e0006000f
0x2a20382035b0001001000090001001e000e0006000f 0x1e4038811600001000500030000001f000e0006000f
0x1e218ab03890001001300050000001f000e0006000f 0x1e418b103870001001300050000001f000e0006000f
0x1e4038818aa0001001300050000001f000e0006000f 0x18ab038601e50001001300050000001f000e0006000f
0x2380388163603e7000800070001001f000e0006000f 0x2760356038903e7000f00080001001f000e0006000f
0x2760386035503e7000f00080001001f000e0006000f 0x1453038a118a00010005000300000021000e0006000f
0x1459038c118600010005000300000021000e0006000f 0x175917d7038b03e7000d000b00010021000e0006000f
0x175317dd038d03e7000d000b00010021000e0006000f 0x17471889038d03e70010000b00010021000e0006000f
0x1747038a188203e70010000b00010021000e0006000f 0x326038e177403e7000d000b00010022000e0006000f
0x15c502a0039103e70009000700000023000e0006000f 0x2da035603910001000f000b00010023000e0006000f
0x2da039203550001000f000b00010023000e0006000f 0x419e500000015 0x19e219e419e600000015
0x19e701b80385000e000d00040000001e0005000e 0x426021003850014000e00050000001e0005000e 0x2fe19e900000015 0x619eb00000015
0x19e819ea19ec00000015 0x3ec19ef00000015 0x819f100000015 0x19ee19f019f200000015 0x619f500000015 0x41219f700000015
0x19f419f619f800000015 0x3b619ed0385000f000e000b0001001e0005000e 0x19f303b603850011000f000e0001001e0005000e
0x19f9038403b70013000f000e0001001e0005000e 0x3ec0382041300130011000e0001001e0005000e 0x28f004719fa00000015
0x19fb19fd00000015 0x6019ff00000015 0x1641a0100000015 0x19fe1a001a0200000015
0x3b601ba1a0319fc000f000800040003001e0005000e 0x641a0500000015 0x1641a0700000015 0x18b061d0005000400020001000400050010
0x17d061f0002000100050004000400050010 0x18d061f0002000100050004000400050010 0x18706210005000300020001000400050010
0x17d06230002000100050003000400050010 0x18d06230002000100050003000400050010 0x18706250005000300020004000400050010
0x19706270002000400050003000400050010 0x626062406220620061e061c061a0618061606140d4500000011
0x17906290003000100040000000400050010 0x9b062b0004000000030001000400050010 0x197062b0004000000030001000400050010
0x179062d0002000100040000000400050010 0x9b062f0004000000020001000400050010 0xdb062f0004000000020001000400050010
0x17906310006000100040000000400050010 0x9b06330004000000060001000400050010 0x16f06330004000000060001000400050010
0x17506350002000100030000000400050010 0x18506350002000100030000000400050010 0x9b06370003000000020001000400050010
0xdb06370003000000020001000400050010 0x17506390006000100030000000400050010 0x19b06390006000100030000000400050010
0x9b063b0003000000060001000400050010 0x22d07750002000100030000000800050010 0xe107770003000000020001000800050010
0xa307790005000100030000000800050010 0x22d07790005000100030000000800050010 0x179077b0003000000050001000800050010
0x275077d0005000100020000000800050010 0x179077f0002000000050001000800050010 0x27507810005000300020000000800050010
0x17907830002000000050003000800050010 0x27507850005000300020001000800050010 0x22d07870002000100050003000800050010
0x26907870002000100050003000800050010 0x786078407820780077e077c077a0778077607740d6d00000011
0xd6c0473007800760045009100a2000800030012 0xd68047300780076004500910033000800030012
0xd6c047100770045001100a2000800030012 0x12b07890005000400030000000900050010 0x17f07890005000400030000000900050010
0x2a707890005000400030000000900050010 0x17d078b0003000000050004000900050010 0x2a9078b0003000000050004000900050010
0x78a07880d6f00000011 0xd6e0475007d005100220033000900030012 0xa7078d0004000100030000000900050010
0x22f078d0004000100030000000900050010 0x9120910090e090c090a090809060904090209000d9b00000011
0xb709150002000100030000000e00050010 0xed09150002000100030000000e00050010 0x23909170003000000020001000e00050010
0x2db09170003000000020001000e00050010 0xb709190006000100030000000e00050010 0x1e509190006000100030000000e00050010
0x239091b0003000000060001000e00050010 0x35d091b0003000000060001000e00050010 0xb7091d0006000100020000000e00050010
0x1e5091d0006000100020000000e00050010 0x91f0002000000060001000e00050010 0x10909210006000300020000000e00050010
0x1e509210006000300020000000e00050010 0x2db09210006000300020000000e00050010 0x9230002000000060003000e00050010
0x23909250006000300020001000e00050010 0x2db09250006000300020001000e00050010 0x9270002000100060003000e00050010
0x926092409220920091e091c091a0918091609140d9d00000011 0xed09290002000100030000000e00050010
0x2d909290002000100030000000e00050010 0xb5092b0003000000020001000e00050010 0x239092b0003000000020001000e00050010
0x193092d0005000100030000000e00050010 0x2510ab10002000100030000001500050010 0x2ef0ab10002000100030000001500050010
0xc10ab30003000000020001001500050010 0xf10ab30003000000020001001500050010 0x1a70ab50005000100030000001500050010
0x2510ab50005000100030000001500050010 0x3d10ab50005000100030000001500050010 0xc10ab70003000000050001001500050010
0x1a50ab70003000000050001001500050010 0x1a70ab90005000100020000001500050010 0x33f0ab90005000100020000001500050010
0xc10abb0002000000050001001500050010 0x1a50abb0002000000050001001500050010 0x1a70abd0005000300020000001500050010
0x33f0abd0005000300020000001500050010 0x10d0abf0002000000050003001500050010 0x2ef0abf0002000000050003001500050010
0x2b30ac10005000300020001001500050010 0x33f0ac10005000300020001001500050010 0x2510ac30002000100050003001500050010
0x2ef0ac30002000100050003001500050010 0xac20ac00abe0abc0aba0ab80ab60ab40ab20ab00dbf00000011
0x14f0ac50002000400030000001500050010 0x3a10ac70003000000020004001500050010 0x2f10ac70003000000020004001500050010
0x1630c2b0003000000050004001e00050010 0x3b50c2b0003000000050004001e00050010 0x1b90c2b0003000000050004001e00050010
0x3db0c2b0003000000050004001e00050010 0xc2a0c280dfb00000011 0x3850c2d0003000600040002001e00050010
0x3b70c2f0004000200030006001e00050010 0x3850c310005000600040002001e00050010 0x3f90c330004000200050006001e00050010
0x3850c350005000600030002001e00050010 0x3db0c370003000200050006001e00050010 0x3b70c390005000400030002001e00050010
0x3db0c3b0003000200050004001e00050010 0x3b70c3d0005000400030006001e00050010 0x3db0c3f0003000600050004001e00050010
0xc3e0c3c0c3a0c380c360c340c320c300c2e0c2c0dfd00000011 0x3b70c410004000500030000001e00050010
0x1b90c430003000000040005001e00050010 0x1630c430003000000040005001e00050010 0x2130c450006000500030000001e00050010
0x3ed0c450006000500030000001e00050010 0x1b90c470003000000060005001e00050010 0x2110c470003000000060005001e00050010
0x2130c490006000500040000001e00050010 0x4130c490006000500040000001e00050010 0x502000803e700030018001a001f00060014
0x50400100001000800300038001f00060014 0x50600100001000f00900098001f00060014 0xf0508008003e7000b00100098001f00060014
0x50a00100001000f00800098001f00060014 0x67050c00080001000500200028002000060014
0x73050c00080001001300200028002000060014 0xf050e008003e7000b00000088002100060014
0x190510000803e7000500800088002100060014 0x190512000803e7000500800089002100060014
0xf0514008003e7000b00a000a8002100060014 0x51600100001000700000090002200060014 0x518001003e7000700800090002200060014
0x51a001003e7000700800091002200060014 0x51c008003e7000b00100094002200060014 0x51e00100001000f00800098002200060014
0x52000200001000700000060002300060014 0x522002003e7000700400060002300060014 0x524002003e7000700600061002300060014
0x526002003e7000700400062002300060014 0x52800400001000f00600068002300060014 0x52a00400001000f00200068002300060014
0xc000a0010000e0000001f"

/-- Rows, chunk 4. -/
noncomputable def rowsA4 : List Nat := nats% "
0x60e7300000015 0x2c0e7300000015 0x80e7500000015 0x2a0e7500000015 0xe720e740e7600000015 0x3300070e7800000015
0xe790e7b00000015 0x800600e7000040003000400020001000000060009 0x65006300000016 0x69006700000016 0x500e7d00000015
0x3e0e7f00000015 0x4f003f0e7e00000015 0xe7f0e8100000015 0xe7c0e7e0e8000000015 0x400e8300000015 0x4e0e8300000015
0x3e0e8500000015 0x500e8500000015 0xe820e840e8600000015 0xe87004c006900030001000500030002000100060009
0xe870066004b00030001000500030002000100060009 0xe810068004d00030001000500030002000100060009
0x4c00660e8000030001000500030002000100060009 0x80e8900000015 0x1e501e3000e00050002000c 0x1e901e7000f00050002000c
0x1ed01eb001000050002000c 0x1f501f3001300050002000c 0x20101ff001700050002000c 0x2090207001a00050002000c
0x2130211001e00050002000c 0x2170215001f00050002000c 0x231022f000900070002000c 0x2390237000e00070002000c
0x23d023b000f00070002000c 0x241023f001000070002000c 0x24b0249001300070002000c 0x2530251001500070002000c
0x25f025d001e00070002000c 0x26f026d000b00080002000c 0x2790277000e00080002000c 0x27d027b000f00080002000c
0x2890287001700080002000c 0x28d028b001a00080002000c 0x291028f001e00080002000c 0x29b0299000b00090002000c
0x2a302a1000e00090002000c 0x2a702a5000f00090002000c 0x2d702d5000d000b0002000c 0x116114700000015 0x11441146114800000015
0x18114b00000015 0x116114d00000015 0x114a114c114e00000015 0x12a115100000015 0x60115300000015 0x11501152115400000015
0x12a115700000015 0x64115900000015 0x11561158115a00000015 0x11b001b115c00000015 0x115d115f00000015
0x1270065116200000015 0x1163116500000015 0x13d0063116600000015 0x1167116900000015 0x11b006f116a00000015
0x116b116d00000015 0x13a116f00000015 0x66117100000015 0x116e1170117200000015 0x1270019117400000015 0x1175117700000015
0x16117900000015 0x121f01b2121800010013000e0001001b00040006000f 0x17c01b603e7000900040000001c00040006000f
0x18601b6120003e7000d000b0001001c00040006000f 0x18401b4120e03e70010000b0001001c00040006000f
0x6801b8016f03e7000500040000001e00040006000f 0x16e01ba006903e7000500040000001e00040006000f
0x18c01b80001000d00040000001e00040006000f 0x176124b01bb0001000900070001001e00040006000f
0x174125101b90001000900070001001e00040006000f 0x17601b812500001000900070001001e00040006000f
0x124b01b801750001000900070001001e00040006000f 0x17401ba125a0001001000070001001e00040006000f
0x1143016e01bd0001000500030000001f00040006000f 0x12c501bc016f0001001300050000001f00040006000f
0x174127901bd03e7000800070001001f00040006000f 0x127301bc017503e7000800070001001f00040006000f
0x17601bc128c03e7000f00070001001f00040006000f 0x12e501be12d40001001300050000002000040006000f
0x12df01c012d80001001300050000002000040006000f 0x128501c012880001000900070001002000040006000f
0x114f01c2129e0001000500030000002100040006000f 0x17401c401970001000f00070000002200040006000f
0x12ef01c4018d03e7000d000b0001002200040006000f 0x12fb01c6017d03e7000900070000002300040006000f
0x130101c601930001000e000b0001002300040006000f 0x7814bf00000015 0x1cc14c100000015 0x14be14c014c200000015
0x1da14c500000015 0x1a14c700000015 0x14c414c614c800000015 0x1dd001d14ca00000015 0x14cb14cd00000015
0x1dd001b14ce00000015 0x14cf14d100000015 0x1e614d300000015 0x1e814d500000015 0x14d214d414d600000015
0x1ed001d14d800000015 0x14d914db00000015 0x1f214dd00000015 0x1f414df00000015 0x14dc14de14e000000015 0x1cc14e300000015
0x7c14e500000015 0x14e214e414e600000015 0x1da14e900000015 0x7014eb00000015 0x14e814ea14ec00000015 0x1d814ef00000015
0x2e028c027b03e7000f00080001001a00080006000f 0x27a028a002f03e7000f00080001001a00080006000f
0x12b7028e01cf03e7000500040000001e00080006000f 0x1d0028e12ba03e7000500040000001e00080006000f
0x1645028e14b803e7000e00050000001e00080006000f 0x1613028e022d0001000900070001001e00080006000f
0x1619028e022d0001001000070001001e00080006000f 0x1ce029211640001000500030000001f00080006000f
0x27a029303e7000f00080001001f00080006000f 0x27a029403e7000f00080001001f00080006000f
0x1443029611760001000500030000002100080006000f 0x12a02a4010500040003000000090004000d
0x17c010402a900050003000000090004000d 0x2a4022e026900040003000100090004000d 0x2a8022e00050003000100090004000d
0x1d4017e00e3000500040001000000090005000e 0x2a21077017d000e00040001000000090005000e
0x22e010400a7000700030002000000090005000e 0x2a01371017f000e00050004000000090005000e
0x1371017c02a3000e00050004000000090005000e 0x2b002a001d50014000e0005000000090005000e
0x26a022e00a6000900080007000000090005000e 0x3e165700000015 0x2a2165700000015 0x2a3003f165600000015
0x17dd02d4013601e1000e000b00050003000d0005000e 0x32b001117de00000015 0x17df17e100000015 0x32a17e300000015
0x1017e500000015 0x17e217e417e600000015 0xe17e900000015 0x33817eb00000015 0x17e817ea17ec00000015
0x32a01e001340309000f000c00050003000d0005000e 0x17dd02d403390013000e000b0003000d0005000e 0x18d006d17ee00000015
0x17ef17f100000015 0x17c90060162517f0000f000d00080004000d0005000e 0x6a17f300000015 0x32617f500000015
0x17f217f417f600000015 0x339001b17f800000015 0x17f917fb00000015 0x1a17fd00000015 0x337001b17fc00000015
0x1c17ff00000015 0x17fd180100000015 0x17fc17fe180000000015 0x70180300000015 0x10a023a00bb000300010000000f0004000d
0x13c00ba027b000400010000000f0004000d 0x27a00b8013d000400010000000f0004000d 0x2a600ba0197000500010000000f0004000d
0x196032a00ef000500020000000f0004000d 0x19400ee032b000500020000000f0004000d 0x1e600ee0355000600020000000f0004000d
0x2a60228032d000500020001000f0004000d 0x27a023c000400030001000f0004000d 0x2a6027a0399000500040001000f0004000d
0x32a02de0395000500030002000f0004000d 0x39402dc032b000500030002000f0004000d 0x39c01e6013d0013000500030000000f0005000e
0x138d01960355000e000500040000000f0005000e 0x39e032a01970014000d00040000000f0005000e 0x39c190500000015
0x2e190700000015 0x19041906190800000015 0x35413b700b8039d0013000e00050000000f0005000e
0x39e01e803550014000e00050000000f0005000e 0x39802a4027b0012000900080000000f0005000e 0x39a190b00000015 0x44190d00000015
0x190a190c190e00000015 0x2de191100000015 0x1a041a061a0800000015 0x3b6028e1a090211000f000800050003001e0005000e
0x5a1a0b00000015 0x2121a0d00000015 0x1a0a1a0c1a0e00000015 0x38500111a1000000015 0x1a111a1300000015 0x1621a1500000015
0x161a1700000015 0x1a141a161a1800000015 0x2ff00551a1a00000015 0x1a1b1a1d00000015 0x3da1a1f00000015 0x101a2100000015
0x1a1e1a201a2200000015 0x1a231a0f1a191a1c0010000b00050003001e0005000e 0x385005d1a2400000015 0x1a251a2700000015
0x34c02fe01621a26000e000d000b0003001e0005000e 0x41202fe1a120013000e000b0003001e0005000e 0x1bb00671a2800000015
0x1b900691a2a00000015 0x1a2b1a2d00000015 0x1a291a2d00000015 0x5e1a2f00000015 0x16f063b0003000000060001000400050010
0x193063d0006000100020000000400050010 0x9b063f0002000000060001000400050010 0x16f063f0002000000060001000400050010
0x19706410002000400030000000400050010 0x18506410002000400030000000400050010 0x11706430003000000020004000400050010
0xdb06430003000000020004000400050010 0x19706450006000400030000000400050010 0x19b06450006000400030000000400050010
0x11706470003000000060004000400050010 0x16f06470003000000060004000400050010 0x19306490006000400020000000400050010
0x117064b0002000000060004000400050010 0x16f064b0002000000060004000400050010 0x193064d0006000300020000000400050010
0x185064f0002000000060003000400050010 0x16f064f0002000000060003000400050010 0x19706510002000400030001000400050010
0x18506510002000400030001000400050010 0x17906530003000100020004000400050010 0x19706550006000400030001000400050010
0x19b06550006000400030001000400050010 0x17906570003000100060004000400050010 0x19306590006000400020001000400050010
0x2a5078f0003000000040001000900050010 0x78e078c0d7100000011 0xd700475007d005100220011000900030012
0x12b07910004000500030000000900050010 0x17d07930003000000040005000900050010 0x1d507950006000500030000000900050010
0x17d07970003000000060005000900050010 0x1d507990006000500040000000900050010 0x2af079b0004000000060005000900050010
0x1d5079d0006000300040000000900050010 0x2af079f0004000000060003000900050010 0x2b107a10006000300040005000900050010
0x2af07a30004000500060003000900050010 0x7a207a0079e079c079a079807960794079207900d7300000011
0xd6e0477007d0050004e002a0033000900030012 0xa707a50004000100030000000900050010 0x23107a70003000000040001000900050010
0x2a507a70003000000040001000900050010 0xa707a90006000100030000000900050010 0x23107ab0003000000060001000900050010
0x2ad07ab0003000000060001000900050010 0xa707ad0006000100040000000900050010 0x26b07af0004000000060001000900050010
0x2af07af0004000000060001000900050010 0x10507b10006000300040000000900050010 0x35b092d0005000100030000000e00050010
0xb5092f0003000000050001000e00050010 0x239092f0003000000050001000e00050010 0x19309310005000100020000000e00050010
0x32909310005000100020000000e00050010 0xb509330002000000050001000e00050010 0x22709330002000000050001000e00050010
0x32709330002000000050001000e00050010 0x19309350005000300020000000e00050010 0x32909350005000300020000000e00050010
0x2d909370002000000050003000e00050010 0x32709370002000000050003000e00050010 0x23909390005000300020001000e00050010
0x2a309390005000300020001000e00050010 0x32909390005000300020001000e00050010 0x2d9093b0002000100050003000e00050010
0x327093b0002000100050003000e00050010 0x93a09380936093409320930092e092c092a09280d9f00000011
0x361093d000400060001000e00040010 0x1e3093d000400060001000e00040010 0x277093f0006000100000004000e00050010
0xb7093f0006000100000004000e00050010 0x36109410005000400060001000e00050010 0x36509410005000400060001000e00050010
0x27709430006000100050004000e00050010 0x14f0ac90006000400030000001500050010 0x3a10acb0003000000060004001500050010
0x3e50acb0003000000060004001500050010 0x14f0acd0006000400020000001500050010 0x3690acf0002000000060004001500050010
0x10f0ad10006000300020000001500050010 0x2f10ad10006000300020000001500050010 0x3690ad30002000000060003001500050010
0x3a10ad50006000300020004001500050010 0x2f10ad50006000300020004001500050010 0x3690ad70002000400060003001500050010
0xad60ad40ad20ad00ace0acc0aca0ac80ac60ac40dc100000011 0x2ef0ad90002000400030000001500050010
0x3a10adb0003000000020004001500050010 0x1a70add0005000400030000001500050010 0x3d10add0005000400030000001500050010
0x3a10adf0003000000050004001500050010 0x1a70ae10005000400020000001500050010 0x33f0ae10005000400020000001500050010
0x3130ae30002000000050004001500050010 0x1a70ae50005000300020000001500050010 0x33f0ae50005000300020000001500050010
0x2ef0ae70002000000050003001500050010 0x3a10ae90005000300020004001500050010 0x2ef0aeb0002000400050003001500050010
0x1b90c4b0004000000060005001e00050010 0x2110c4b0004000000060005001e00050010 0x2130c4d0006000300040000001e00050010
0x4130c4d0006000300040000001e00050010 0x3b70c4f0004000000060003001e00050010 0x4270c510006000300040005001e00050010
0x4130c510006000300040005001e00050010 0x3b70c530004000500060003001e00050010
0xc520c500c4e0c4c0c4a0c480c460c440c420c400dff00000011 0x4f3006f00410069008100240002001e00030012
0xdf404f7006f004100690080007e00250003001e00030012 0xdf404f3006f00410069007f00240003001e00030012
0xdf804f9006f004100680066007f002c000b001e00030012 0xdf604f5006f00410067007f0024000f001e00030012
0xdf804f3006f00410067007f0024000b001e00030012 0xdfa04fd006f0040003e0069007f00340033001e00030012
0xdfe04fd006f0040003e0067007f0034003b001e00030012 0xdfa04f5006f003f0069007f00240033001e00030012
0xdfa04fb006f003f00680066007f002c0033001e00030012 0xdfc04f3006f003f0067007f0024003f001e00030012
0xdfe04f5006f003f0067007f0024003b001e00030012 0xff0c550002000400030000001f00050010
0x3b90c570003000000020004001f00050010 0x1690c590005000400030000001f00050010 0x1bd0c590005000400030000001f00050010"

/-- Rows, chunk 5. -/
noncomputable def rowsA5 : List Nat := nats% "
0x4d00090e8800000015 0x60e8b00000015 0xe890e8d00000015 0xe880e8a0e8c00000015
0x3e0e8d006300040003000500040003000200060009 0x620044000900040003000400030002000000060009
0x500052006900050003000500030002000100060009 0x4000620e8c00040003000500040003000200060009
0x420064000700040003000400030002000000060009 0x660052004f00050003000500030002000100060009
0x68004e005300050003000500030002000100060009 0x54004e006700050003000500030002000100060009 0x80e8f00000015
0x180e8f00000015 0x60e9100000015 0x160e9100000015 0xe8e0e900e9200000015 0x80e9500000015 0x160e9500000015
0x60e9700000015 0x180e9700000015 0xe940e960e9800000015 0x100e9b00000015 0x620e9d00000015 0xe9a0e9c0e9e00000015
0x2db02d9000e000b0002000c 0x2df02dd000f000b0002000c 0x2e902e70013000b0002000c 0x2f102ef0015000b0002000c
0x3290327000e000d0002000c 0x32d032b000f000d0002000c 0x33903370013000d0002000c 0x33f033d0015000d0002000c
0x3570355000f000e0002000c 0x35b03590010000e0002000c 0x36303610013000e0002000c 0x36703650014000e0002000c
0x36b03690015000e0002000c 0x3770375001a000e0002000c 0x3850383001e000e0002000c 0x39d039b0013000f0002000c
0x3a303a10015000f0002000c 0x3a703a50017000f0002000c 0x3ab03a90019000f0002000c 0x3b703b5001e000f0002000c
0x3bb03b9001f000f0002000c 0x3c903c70023000f0002000c 0x4130411001e00130002000c 0x9600a200040001000000000004000d
0x9a00be009700050004000000000004000d 0x12a117b00000015 0x1178117a117c00000015 0x134117f00000015 0x16118100000015
0x117e1180118200000015 0x1390017118400000015 0x1185118700000015 0x1390019118800000015 0x1189118b00000015
0x13d0017118c00000015 0x118d118f00000015 0x18119100000015 0x16119300000015 0x13e119300000015 0x11901192119400000015
0x16119700000015 0x18119900000015 0x11961198119a00000015 0x1490019119c00000015 0x119d119f00000015
0x138013201200125000e000c0007000600030005000e 0x137006f11a000000015 0x11a111a300000015 0x13411a500000015
0x7011a700000015 0x1a001c6131000010013000f0001002300040006000f 0x1e200dc00060002000000050004000d
0x16e01f900060005000000050004000d 0x1f6016e00060005000000050004000d 0x1ce01e801cb00040003000100050004000d
0x1d601f401cf00060004000100050004000d 0x1ec01da01e100050003000200050004000d 0x1e401ee01db00060003000200050004000d
0x1e201da01ef00060003000200050004000d 0x16e011a009f000500040003000000050005000e 0x1ca131300000015
0x1cb0029131200000015 0x26131500000015 0x1313131700000015 0x13121314131600000015 0x1ce131900000015 0x26131b00000015
0x1318131a131c00000015 0x1da131f00000015 0x1db0029131e00000015 0x26132100000015 0x131f132300000015
0x131e1320132200000015 0x1d8132500000015 0x26132700000015 0x7014f100000015 0x14ee14f014f200000015 0x7014f500000015
0x1e614f700000015 0x14f414f614f800000015 0x7014fb00000015 0x1e814fd00000015 0x14fa14fc14fe00000015 0x70150100000015
0x1cc150300000015 0x15001502150400000015 0x1d5006f150600000015 0x1507150900000015 0x1d2150b00000015 0x70150d00000015
0x150a150c150e00000015 0x70151100000015 0x1ec151300000015 0x1ed006f151200000015 0x1513151500000015
0x15101512151400000015 0x1e50073151600000015 0x1517151900000015 0x70151b00000015 0x1f2151d00000015 0x40165900000015
0x2a0165900000015 0x1657165b00000015 0x16561658165a00000015 0x3e165d00000015 0x2a0165d00000015 0x40165f00000015
0x165c165e166000000015 0x2a4166300000015 0x40166500000015 0x16621664166600000015 0x29a166900000015 0x6166b00000015
0x1668166a166c00000015 0x6166f00000015 0x2ac167100000015 0x166e1670167200000015 0x6167500000015 0x8167700000015
0x2ae167700000015 0x16741676167800000015 0x2a0029c029b000e000c000b000100090005000e
0x2a6166d02a3000f000e000b000100090005000e 0x167302a602a30011000f000e000100090005000e
0x167902a602a30013000f000e000100090005000e 0x32a180500000015 0x18021804180600000015 0x70180900000015 0x32c180b00000015
0x1808180a180c00000015 0x70180f00000015 0x338181100000015 0x339006f181000000015 0x1811181300000015
0x180e1810181200000015 0x1801032a03270013000f000e0007000d0005000e 0x32c032618000013000f000e0007000d0005000e
0x32a032817fa0013000f000e0007000d0005000e 0x334032a033700130012000f000d000d0005000e
0x136033c00b300010003000000000015000d0006000f 0x1791033d03e7000d000400010015000d0006000f
0x326033e13360001000e000500010015000d0006000f 0x179f033e002903e7000e000d00010015000d0006000f
0x2d6034017980001000f000b00010017000d0006000f 0x2d4034217940001000f000b00010017000d0006000f
0x17ab0342032700010013000e00010017000d0006000f 0x10350346018d03e7000400000000001a000d0006000f
0x155d0346032d03e7000f00070001001a000d0006000f 0x32a0346156003e7000f00070001001a000d0006000f
0x16ef034817b00001000e000b0001001b000d0006000f 0x6191300000015 0x19101912191400000015
0x3541915000f000e000b0001000f0005000e 0x39602dc0011000f000b0001000f0005000e 0x39a030c0013000f000c0001000f0005000e
0x4a191700000015 0x39a191900000015 0x19161918191a00000015 0x39c02de000f0013000f000b0003000f0005000e
0xe02dc039d0013000f000b0003000f0005000e 0x62191d00000015 0x39a191f00000015 0x191c191e192000000015 0x62192300000015
0x39c192500000015 0x39d0065192400000015 0x1925192700000015 0x19221924192600000015 0x39d0069192800000015
0x1929192b00000015 0x39d0067192c00000015 0x192d192f00000015 0x1921023c01e6004b0013000f00070005000f0005000e
0x190f027a01e803550013000e00080005000f0005000e 0x39c193100000015 0x601a3100000015 0x1a2e1a301a3200000015
0x5e1a3500000015 0x2ba1a3700000015 0x1a341a361a3800000015 0x1a33028e025e01bb0009000800070004001e0005000e
0x3b61a3919dd01b9000f000900070004001e0005000e 0x3b61a3901ba19e0000f000900080004001e0005000e 0x213006f1a3a00000015
0x1a3b1a3d00000015 0x3821a3f00000015 0x661a4100000015 0x1a3e1a401a4200000015 0x3841a4500000015 0x161a4700000015
0x1a441a461a4800000015 0x3dc1a4902fe02110010000e000b0005001e0005000e 0x3dc03b6025e03ed00110010000f0007001e0005000e
0x2101a2c03e7000500040000001e001e0006000f 0x1b8034d0001000d00040000001e001e0006000f
0x1b8042703e7001400040000001e001e0006000f 0x42401bb03e7001400040000001e001e0006000f
0x1a431a3c03e7000e00050000001e001e0006000f 0x3dc02bb0001001000090001001e001e0006000f
0x1bc034e00ff000500020000001f0004000d 0x179065b0002000100060004000400050010 0x193065d0006000300020001000400050010
0x175065f0002000100060003000400050010 0x185065f0002000100060003000400050010 0x19306610006000300020004000400050010
0x19706630002000400060003000400050010 0x18506630002000400060003000400050010
0x6620660065e065c065a06580656065406520650064e064c064a06480646064406420640063e063c063a06380636063406320630062e062c062a06280d4700000011
0x17f06650003000500020001000400050010 0x17706650003000500020001000400050010 0x18706650003000500020001000400050010
0x17d06670002000100030005000400050010 0x18d06670002000100030005000400050010 0x66606640d4900000011
0x17506690002000100030000000400050010 0x18506690002000100030000000400050010 0x9b066b0003000000020001000400050010
0xdb066b0003000000020001000400050010 0x175066d0006000100030000000400050010 0x19b066d0006000100030000000400050010
0x9b066f0003000000060001000400050010 0x16f066f0003000000060001000400050010 0x19306710006000100020000000400050010
0x9b06730002000000060001000400050010 0x16f06730002000000060001000400050010 0x2a507b10006000300040000000900050010
0x2a707b30004000000060003000900050010 0x2af07b30004000000060003000900050010 0x23107b50006000300040001000900050010
0x2a507b50006000300040001000900050010 0x2a707b70004000100060003000900050010 0x2af07b70004000100060003000900050010
0x7b607b407b207b007ae07ac07aa07a807a607a40d7500000011 0xd740477007d0050004e002a0019000900030012
0xd720475007d004f0022003b000900030012 0xd740475007d004f00220019000900030012 0xd6e0479007c007a005100620033000900030012
0xd6e047b007c007a0050004e006a0033000900030012 0x2df07b90004000500030000000b00050010
0x18507bb0003000000040005000b00050010 0x2e507bd0006000500030000000b00050010 0x18507bf0003000000060005000b00050010
0x2e907c10006000500040000000b00050010 0x18507c30004000000060005000b00050010 0x2e907c50006000300040000000b00050010
0x2df07c70004000000060003000b00050010 0x2e907c90006000300040005000b00050010 0x2df07cb0004000500060003000b00050010
0x7ca07c807c607c407c207c007be07bc07ba07b80d7700000011 0xd76047d0011002d002100c000c4000b00030012
0x2a109430006000100050004000e00050010 0x13b09450005000400000001000e00050010 0x19309450005000400000001000e00050010
0x2770947000100050004000e00040010 0x2a10947000100050004000e00040010 0x1e509490005000600000001000e00050010
0x19309490005000600000001000e00050010 0x2c7094b000100050006000e00040010 0x2a1094b000100050006000e00040010
0x1e5094d0005000600000004000e00050010 0x193094d0005000600000004000e00050010 0x361094f000400050006000e00040010
0x1e3094f000400050006000e00040010 0x94e094c094a09480946094409420940093e093c0da100000011
0x9510002000400060001000e00050010 0x27709530006000100020004000e00050010 0x36309530006000100020004000e00050010
0x2a309550005000400060001000e00050010 0x36509550005000400060001000e00050010 0x27709570006000100050004000e00050010
0x36309570006000100050004000e00050010 0x2a309590005000400020001000e00050010 0x32909590005000400020001000e00050010
0x277095b0002000100050004000e00050010 0x30b095b0002000100050004000e00050010
0xaea0ae80ae60ae40ae20ae00ade0adc0ada0ad80dc300000011 0xdbc04b500250029007f0045000500a6001500030012
0xdbe04b300250029007f0045000500a2001500030012 0xdc204b700250029007f00440042001500b3001500030012
0xdc004b300250029007f0043000500b7001500030012 0xdc204b500250029007f0043000500b3001500030012
0x1a70aed0005000100030000001500050010 0x2510aed0005000100030000001500050010 0x3d10aed0005000100030000001500050010
0xc10aef0003000000050001001500050010 0x1a50aef0003000000050001001500050010 0xaee0aec0dc500000011
0x1a70af10005000400030000001500050010 0x14d0af30003000000050004001500050010 0x3a10af30003000000050004001500050010
0x3cf0af30003000000050004001500050010 0xaf20af00dc700000011 0xdbc04bb002400220029007f0045008500a6001500030012
0xdbe04bd002400220029007f0045008500a2001500030012 0xdc604bf002400220029007f0044004200950033001500030012
0xdc604bb002400220029007f004300850033001500030012 0xdc404b9002300290080007e004500250022001500030012
0xdc404b300230029007f004500050022001500030012 0xdc604b700230029007f0044004200150033001500030012
0xdc604b500230029007f004300050033001500030012 0x3b90c5b0003000000050004001f00050010
0x1690c5d0005000400020000001f00050010 0x1bd0c5d0005000400020000001f00050010 0x34f0c5f0002000000050004001f00050010
0x1130c610005000300020000001f00050010 0x1bd0c610005000300020000001f00050010 0x34f0c630002000000050003001f00050010
0x3b90c650005000300020004001f00050010 0x34f0c670002000400050003001f00050010
0xc660c640c620c600c5e0c5c0c5a0c580c560c540e0100000011 0x3890c690003000600040002001f00050010
0x3010c690003000600040002001f00050010 0x4150c6b0004000200030006001f00050010 0x3bb0c6b0004000200030006001f00050010
0xc6a0c680e0300000011 0xe0005010095004b006500890018004c001f00030012 0xe0204ff0095004b0063008900180040001f00030012
0x1bd0c6d0005000400010000001f00050010 0x1670c6f0001000000050004001f00050010 0x2930c6f0001000000050004001f00050010
0xc6e0c6c0e0500000011 0x3870c710002000400060001001f00050010 0x4170c730006000100020004001f00050010
0x2950c750005000400060001001f00050010 0x4170c770006000100050004001f00050010"

/-- Rows, chunk 6. -/
noncomputable def rowsA6 : List Nat := nats% "
0x100ea100000015 0x640ea300000015 0x65000f0ea200000015 0xea30ea500000015 0xea00ea20ea400000015 0x6d006b00000016
0x71006f00000016 0x75007300000016 0x58004a007300060004000500040003000000060009 0x680ea700000015 0x5e0ea900000015
0xea60ea80eaa00000015 0x600ead00000015 0x660ead00000015 0x5e0eaf00000015 0x680eaf00000015 0xeac0eae0eb000000015
0xeb10064004100060000000500040002000100060009 0xeab0062003f00060000000500040002000100060009
0xeb1003e006300060000000500040002000100060009 0x400eab006500060000000500040002000100060009
0x6a003e005f00050002000500040002000100060009 0x6f005f0eb200000015 0xeb30eb500000015 0x1a0eb700000015
0xa200b800a100040003000100000004000d 0xba00a000a300040003000100000004000d 0xac00aa00b900040003000200000004000d
0xbc00b800bf00050004000300000004000d 0x9f00290f9800000015 0xf990f9b00000015 0x380f9d00000015 0x980f9f00000015
0xf9c0f9e0fa000000015 0xae0fa300000015 0x260fa500000015 0xfa20fa40fa600000015 0xba00ac0fa1000f000c0003000000000005000e
0x20fa900000015 0x40fab00000015 0x9e0fab00000015 0xfa80faa0fac00000015 0x20faf00000015 0x9e0faf00000015
0x40fb100000015 0xfae0fb00fb200000015 0xb60fb3009b000e00050004000000000005000e
0xfad009a00b7000e00050004000000000005000e 0xa1002f0fb400000015 0xfb50fb700000015 0x11a411a611a800000015
0x13a11ab00000015 0x7411ad00000015 0x11aa11ac11ae00000015 0x147006f11b000000015 0x11b111b300000015 0x7011b500000015
0x14a11b700000015 0x11b411b611b800000015 0x96014c0001000300000000001500030006000f
0x10890138014d0001000e00050001001500030006000f 0x1089014e013b0001000e00050001001500030006000f
0x10ab10b1014f03e7000e000d0001001500030006000f 0x10a5014e10b003e7000e000d0001001500030006000f
0x10b1014c10a403e7000e000d0001001500030006000f 0x12601500001000800030000001700030006000f
0x108f0150109e0001000e000b0001001700030006000f 0x10950152109a0001000e000b0001001700030006000f
0x109b015010940001000e000b0001001700030006000f 0x13c0150014700010013000f0001001700030006000f
0x1160154009703e7000400000000001900030006000f 0x112f0154012b03e7000900040000001900030006000f
0x12a0156112e03e7000900040000001900030006000f 0x11a015403e7000500030001001900030006000f
0x96015a012b03e7000900000000001a00030006000f 0x13241326132800000015 0x1e4132b00000015 0x20132d00000015
0x132a132c132e00000015 0x1e70021133000000015 0x1331133300000015 0x1e10029133400000015 0x1335133700000015
0x1de133900000015 0x26133b00000015 0x1338133a133c00000015 0x26133f00000015 0x1e8134100000015 0x133e1340134200000015
0x1e40002016f000e00050004000000050005000e 0x1e401700005000e00050004000000050005000e
0x1e2016e0003000e00050004000000050005000e 0x4016e01e5000e00050004000000050005000e 0x2134500000015 0x4134700000015
0x1ca134700000015 0x1cb0005134600000015 0x1347134900000015 0x13441346134800000015 0x2134b00000015
0x1f3006f151c00000015 0x151d151f00000015 0x151a151c151e00000015 0x1f5006f152000000015 0x1521152300000015
0x1e8152500000015 0x1e6152700000015 0x15241526152800000015 0x1e6152b00000015 0x74152d00000015 0x152a152c152e00000015
0x1e601e414cc000f000e000c000700050005000e 0x1e801e214d0000f000e000c000700050005000e
0x1ee01ec01e801cb00110010000f000700050005000e 0x1db007d153000000015 0x1531153300000015 0x7c153500000015
0x1e5007d153400000015 0x1e2153700000015 0x1535153900000015 0x15341536153800000015 0x1e2153b00000015 0x7a153d00000015
0x1e4153d00000015 0x153a153c153e00000015 0x4e167b00000015 0x17e167d00000015 0x167a167c167e00000015
0x1d2167f012a000900050004000300090005000e 0x2a0168100000015 0x2a2168300000015 0x16801682168400000015 0x2a4168700000015
0x4c168900000015 0x16861688168a00000015 0x2a601d4115b026b000f00080005000300090005000e 0x2a0168d00000015
0x10168f00000015 0x168c168e169000000015 0x54169300000015 0x298169500000015 0x16921694169600000015 0x2aa169900000015
0x10169b00000015 0x1698169a169c00000015 0x169d1697117d144c0010000b0005000300090005000e
0x2a60268012a029d000f000c0008000300090005000e 0x2ae1691029b0013000e000b000300090005000e 0x29b005f169e00000015
0x169f16a100000015 0x17f7034a001d0001000e000d0000001d000d0006000f 0x232034e163203e7000800070001001f000d0006000f
0x232034e17d003e7000f00070001001f000d0006000f 0x11831475035100010005000300000021000d0006000f
0x13a027600b7000400010000000e0004000d 0x27800b6013b000400010000000e0004000d 0x27600b40139000400010000000e0004000d
0x2a200b60193000500010000000e0004000d 0x1e402c600b7000600010000000e0004000d 0x1e200ec000600020000000e0004000d
0x1e40360013b000600040000000e0004000d 0x1e2013a0361000600040000000e0004000d 0x1e401380363000600040000000e0004000d
0x362013a01e5000600040000000e0004000d 0x2da02260239000300020001000e0004000d 0x328022602a3000500020001000e0004000d
0x27602380355000400030001000e0004000d 0x2a002380359000500030001000e0004000d 0x2a20236035b000500030001000e0004000d
0x358023602a1000500030001000e0004000d 0x2a20276035f000500040001000e0004000d 0x35e027802a3000500040001000e0004000d
0x32602da0359000500030002000e0004000d 0x32802d8035b000500030002000e0004000d 0x35a02da0329000500030002000e0004000d
0x1c193300000015 0x19301932193400000015 0x32c02a4023c02df000d000b00090007000f0005000e
0x2de02a615cb000f000b00090007000f0005000e 0x3940354023a17820010000e000b0007000f0005000e
0x2de023c03950010000f000b0007000f0005000e 0x193503540013000f000e0007000f0005000e
0x1903032a027a16fa000e000d000b0008000f0005000e 0x395007d193600000015 0x1937193900000015
0x354180702a403950010000e000d0009000f0005000e 0x39a0398032a00130012000f000d000f0005000e
0xba013c03a100010003000000000015000f0006000f 0xb803a0013d00010003000000000015000f0006000f
0xba03a2013f00010003000000000015000f0006000f 0xfff03a0027b00010008000000000015000f0006000f
0xff903a2027d00010008000000000015000f0006000f 0x27a03a20ffe00010008000000000015000f0006000f
0x19601e603a100010005000400010015000f0006000f 0x11e1032c03a103e7000d000400010015000f0006000f
0x11db032a03a303e7000d000400010015000f0006000f 0x134303a003550001000e000500010015000f0006000f
0x17a503a0184003e7000e000d00010015000f0006000f 0xba10f703a700010003000000000017000f0006000f
0xba03a410f000010003000000000017000f0006000f 0x38800fe0217000600020000001f0004000d
0x3ba01120169000400030000001f0004000d 0x41601680217000600040000001f0004000d 0x2cc02920417000600040001001f0004000d
0x21401bc016800d10005000400030000001f0005000e 0x1bc016800ce02170005000400030000001f0005000e 0xd01a4b00000015
0x581a4d00000015 0x1a4a1a4c1a4e00000015 0x2bc01681a4f02610009000700030000001f0005000e 0x21700031a5000000015
0x1a511a5300000015 0x21a5500000015 0x2161a5700000015 0x1a541a561a5800000015 0x38801bc1a52000e000500040000001f0005000e
0x1a5901bc0387000e000500040000001f0005000e 0x428038602170014000e00050000001f0005000e 0x61a5b00000015 0x4141a5d00000015
0x1a5a1a5c1a5e00000015 0x38803000323000e000c000b0001001f0005000e 0x3ba032004170013000f000c0001001f0005000e
0x1a5f03ba03890013000f000e0001001f0005000e 0x41700491a6000000015 0x19306750006000300020000000400050010
0x10106770002000000060003000400050010 0x18506770002000000060003000400050010 0x16f06770002000000060003000400050010
0x19306790006000300020001000400050010 0x175067b0002000100060003000400050010 0x185067b0002000100060003000400050010
0x67a06780676067406720670066e066c066a06680d4b00000011 0xd48044d00140012005f0046005f000400030012
0xd4a044f00140012005f00460059000400030012 0xd40044f00140012005f0046001f000400030012
0xd440449001300610006004f000400030012 0xd4604490013006100060049000400030012 0xd4a044b00130060005e00160059000400030012
0xd44044b00130060005e0016004f000400030012 0xd4804490013005f0006005f000400030012 0xd4a04490013005f00060059000400030012
0x1f3067d0002000400060001000500050010 0x1e3067d0002000400060001000500050010 0x1cf067f0006000100020004000500050010
0x1e5067f0006000100020004000500050010 0x1f306810005000400060001000500050010 0x1f706810005000400060001000500050010
0x1cf06830006000100050004000500050010 0x1d306830006000100050004000500050010 0x7cd0002000500030000000b00050010
0x18507cf0003000000020005000b00050010 0xe507cf0003000000020005000b00050010 0x2e507d10006000500030000000b00050010
0x18507d30003000000060005000b00050010 0x1d907d30003000000060005000b00050010 0x1db07d50006000500020000000b00050010
0x2db07d50006000500020000000b00050010 0x18507d70002000000060005000b00050010 0x1d907d70002000000060005000b00050010
0x1db07d90006000300020000000b00050010 0x2db07d90006000300020000000b00050010 0x7db0002000000060003000b00050010
0x2ed07dd0006000300020005000b00050010 0x2db07dd0006000300020005000b00050010 0x7df0002000500060003000b00050010
0x7de07dc07da07d807d607d407d207d007ce07cc0d7900000011 0xd78047f0011002d002100c00084000b00030012
0x18707e10006000500020000000b00050010 0x1db07e10006000500020000000b00050010 0x2d507e30002000000060005000b00050010
0x2d907e30002000000060005000b00050010 0x7e207e00d7b00000011 0xd7a047d0011002d002100c00004000b00030012
0xe707e50002000100050000000b00050010 0x2a3095d0005000600020001000e00050010 0x329095d0005000600020001000e00050010
0x95f0002000100050006000e00050010 0x36309610005000600020004000e00050010 0x35f09610005000600020004000e00050010
0x32909610005000600020004000e00050010 0x9630002000400050006000e00050010
0x9620960095e095c095a095809560954095209500da300000011 0x27909650002000400030001000e00050010
0x22709650002000400030001000e00050010 0x35509670003000100020004000e00050010 0x2db09670003000100020004000e00050010
0x27909690005000400030001000e00050010 0x2a309690005000400030001000e00050010 0x355096b0003000100050004000e00050010
0x359096b0003000100050004000e00050010 0x279096d0005000400020001000e00050010 0x2a3096d0005000400020001000e00050010
0x30b096f0002000100050004000e00050010 0x327096f0002000100050004000e00050010 0x23909710005000300020001000e00050010
0x2d909730002000100050003000e00050010 0x32709730002000100050003000e00050010 0x35509750005000300020004000e00050010
0x2db09750005000300020004000e00050010 0x3a70af50002000400030000001700050010 0x2f30af50002000400030000001700050010
0xf50af70003000000020004001700050010 0x3a70af90005000400030000001700050010 0x3d30af90005000400030000001700050010
0x1a90afb0003000000050004001700050010 0x3430afd0005000400020000001700050010 0x1a90aff0002000000050004001700050010
0x3430b010005000300020000001700050010 0x1a90b030002000000050003001700050010 0x3430b050005000300020004001700050010
0x3a70b070002000400050003001700050010 0x2f30b070002000400050003001700050010
0xb060b040b020b000afe0afc0afa0af80af60af40dc900000011 0x1530b090002000400060000001700050010
0x36f0b0b0006000000020004001700050010 0x1530b0d0005000400060000001700050010 0x41f0b0f0006000000050004001700050010
0x1530b110005000400020000001700050010 0x3410b130002000000050004001700050010 0x36f0b150005000600020000001700050010
0x3410b170002000000050006001700050010 0x36f0b190005000600020004001700050010 0x3410b1b0002000400050006001700050010
0xb1a0b180b160b140b120b100b0e0b0c0b0a0b080dcb00000011 0x2950c790005000400020001001f00050010
0x3210c7b0002000100050004001f00050010 0x2cd0c7d0005000600020001001f00050010 0x3870c7f0002000100050006001f00050010
0x4170c810005000600020004001f00050010 0x3870c830002000400050006001f00050010
0xc820c800c7e0c7c0c7a0c780c760c740c720c700e0700000011 0x1690c850005000400030000001f00050010
0x1bd0c850005000400030000001f00050010 0x3bb0c850005000400030000001f00050010 0x1670c870003000000050004001f00050010
0x3b90c870003000000050004001f00050010 0xc860c840e0900000011 0x3890c890003000600040002001f00050010
0x4150c8b0004000200030006001f00050010 0x3bb0c8b0004000200030006001f00050010 0x3890c8d0005000600040002001f00050010
0x34f0c8f0004000200050006001f00050010 0x3890c910005000600030002001f00050010 0x34f0c930003000200050006001f00050010
0x3230c950005000400030002001f00050010 0x3bb0c950005000400030002001f00050010 0x34f0c970003000200050004001f00050010
0x4150c990005000400030006001f00050010 0x3bb0c990005000400030006001f00050010"

/-- Rows, chunk 7. -/
noncomputable def rowsA7 : List Nat := nats% "
0x660eb900000015 0xeb60eb80eba00000015 0x6f00650ebc00000015 0xebd0ebf00000015
0x400ebb0ebe00060002000500040003000200060009 0x7300650ec000000015 0xec10ec300000015
0x4a00680ec200060004000500040003000200060009 0x6e001c00060002000700060005000400060009
0x6e003e00050003000600050004000200060009 0x700ec500000015 0x6a0ec700000015 0xec40ec60ec800000015 0x6c0ecb00000015
0x700ecd00000015 0xeca0ecc0ece00000015 0xecf001c003f00060002000700050004000200060009
0xec9001a004100060002000700050004000200060009 0x200ed100000015 0x420ed300000015 0xed00ed20ed400000015
0x5f00250ed600000015 0xed70ed900000015 0x6c00440ed800050002000400020001000000060009 0x620edb00000015 0x2e0fb900000015
0x300fbb00000015 0xa00fbb00000015 0xfb80fba0fbc00000015 0xa300310fbe00000015 0xfbf0fc100000015 0x9c0fc300000015
0x3c0fc500000015 0xfc20fc40fc600000015 0xb20fc900000015 0x40fcb00000015 0xfc80fca0fcc00000015 0x20fcf00000015
0xb20fd100000015 0xfce0fd00fd200000015 0xb60fcd009b000e000d0004000000000005000e
0xfd3009a00b7000e000d0004000000000005000e 0xbc0fc700b30010000d0004000000000005000e 0x9b00430fd400000015
0xfd50fd700000015 0x440fd900000015 0x9b00450fd800000015 0x9c0fdb00000015 0xfd90fdd00000015 0xfd80fda0fdc00000015
0x980158012903e7000900000000001a00030006000f 0x12a0158009703e7000900000000001a00030006000f
0x1161155015903e7000900040000001a00030006000f 0x10c3013c015b03e7000f00070001001a00030006000f
0x13e015a10c603e7000f00080001001a00030006000f 0x10d9015c10d20001000e000b0001001b00030006000f
0x10e7015e009703e7000900000000001c00030006000f 0x11610160115e03e7000e00050000001d00030006000f
0x11490162011b03e7000500040000001e00030006000f 0x11730162116c03e7000e00050000001e00030006000f
0x11a90162013b0001000e000d0000001e00030006000f 0x138016211a20001000e000d0000001e00030006000f
0x136014a016300010014000d0000001e00030006000f 0x11b90162013b00010014000e0000001e00030006000f
0x1107016201230001000900070001001e00030006000f 0x11a016600650001000500030000001f00030006000f
0x14601680001001300030000001f00030006000f 0x1240168113603e7000f00070001001f00030006000f
0x1220166113203e7000f00070001001f00030006000f 0x13c0168012703e7000f00080001001f00030006000f
0x124016a013d0001000f00070000002200030006000f 0x11af016c11b200010013000e0001002300030006000f
0x116009c017900040001000000040004000d 0x178009a011700040001000000040004000d 0x180009a016f00060001000000040004000d
0x1ca134b00000015 0x1cb0003134a00000015 0x4134d00000015 0x134b134f00000015 0x134a134c134e00000015 0x2e135100000015
0x1cc135100000015 0x30135300000015 0x1ca135300000015 0x13501352135400000015 0x2e135700000015 0x1cc135900000015
0x13561358135a00000015 0x2135d00000015 0x4135f00000015 0x1ce135f00000015 0x1cf0005135e00000015 0x135f136100000015
0x135c135e136000000015 0x2136300000015 0x1ce136300000015 0x1cf0003136200000015 0x4136500000015 0x1d0136500000015
0x1363136700000015 0x1ce01fc10fa0001000800030000001500050006000f 0x11bf01e001fb03e7000d00040001001500050006000f
0x1e401fa00290001000e00050001001500050006000f 0x1ce01fe011b0001000800030000001700050006000f
0x1323132f02010001000e000b0001001700050006000f 0x1d8020013320001000f000b0001001700050006000f
0x1e601f2020100010013000f0001001700050006000f 0x1e801f401ff00010013000f0001001700050006000f
0x11a020403e7000500030001001900050006000f 0x1025016e020703e7000400000000001a00050006000f
0x16e1497020703e7000900040000001a00050006000f 0x149d0206016f03e7000900040000001a00050006000f
0x1ce020601cb03e7000800070001001a00050006000f 0x135b01e8020703e7000f00070001001a00050006000f
0x1355020601e903e7000f00070001001a00050006000f 0x1e60206136a03e7000f00080001001a00050006000f
0x1377020a13800001000e000b0001001b00050006000f 0x1387020c01db03e70010000b0001001c00050006000f
0x148b020e006103e7000500040000001d00050006000f 0x13c313cf020f03e7000f00070001001d00050006000f
0x13d5020e13c203e7000f00070001001d00050006000f 0x1491021003e7000500040000001e00050006000f
0x7014af021303e7000e00050000001e00050006000f 0x14af0210006f03e7000e00050000001e00050006000f
0x14b5021003e7001400050000001e00050006000f 0x5e16a300000015 0x2a016a500000015 0x16a216a416a600000015 0x5e16a900000015
0x2a216ab00000015 0x16a816aa16ac00000015 0x2af006516ae00000015 0x16af16b100000015 0x6816b300000015 0x2a216b500000015
0x16b216b416b600000015 0x168b022e01d416b00013000f0007000500090005000e 0x2a816b7150f0010000e0009000500090005000e
0x1c16b900000015 0x1a16bb00000015 0x16b816ba16bc00000015 0x22f007b16be00000015 0x16bf16c100000015 0x29a16c300000015
0x7016c500000015 0x16c216c416c600000015 0x2a216c716c0000e000b0009000700090005000e
0x2a216bd02a7000f000e000b000700090005000e 0x2a9007d16c800000015 0x16c916cb00000015
0x35802d80327000500030002000e0004000d 0x360030a000600040002000e0004000d 0x3640326000600050002000e0004000d
0x32800ec000e000d00010000000e0005000e 0x236010800b70007000300020000000e0005000e 0x1e4181500000015 0x26181700000015
0x18141816181800000015 0x36201e201390013000500030000000e0005000e 0x2c8181b00000015 0x26181d00000015
0x181a181c181e00000015 0x2da182100000015 0x26182300000015 0x18201822182400000015 0x2d8182700000015
0x2d90029182600000015 0x26182900000015 0x1827182b00000015 0x18261828182a00000015
0x1e182b10ed00b5000e000b00030000000e0005000e 0x1e182d00000015 0x35a182f00000015 0x182c182e183000000015
0x328183300000015 0xb803a6160800010008000000000017000f0006000f 0x160503a600bb00010008000000000017000f0006000f
0x13c03a6027b00010008000300000017000f0006000f 0x2de03a4001f0001000f000b00010017000f0006000f
0x39c03a600010013000f00010017000f0006000f 0xba03a8019703e70004000000000019000f0006000f
0x2a403a8129a03e70009000400000019000f0006000f 0x1e603a8013d03e70005000300010019000f0006000f
0x13ab03a8039d03e70013000500010019000f0006000f 0x1057019403ad03e7000400000000001a000f0006000f
0x190903ae003300010013000f0001001b000f0006000f 0x2a603b0019703e7000900040000001c000f0006000f
0x17b703b002df03e7000d000b0001001c000f0006000f 0x14d703b2189e03e7000e00050000001d000f0006000f
0x14f918c903b503e7000e00050000001e000f0006000f 0x14ff18c303b703e7000e00050000001e000f0006000f
0x14f903b618c203e7000e00050000001e000f0006000f 0x14ff03b418c803e7000e00050000001e000f0006000f
0x180d03b603550001000e000d0000001e000f0006000f 0x166703b6023d0001000900070001001e000f0006000f
0x2a6039403b70001001000090001001e000f0006000f 0x2a403b603950001001000090001001e000f0006000f
0x39403b402a50001001000090001001e000f0006000f 0x1e803ba11680001000500030000001f000f0006000f
0x1e8192703b90001001300050000001f000f0006000f 0x1a611a6300000015 0x1681a6500000015 0x141a6700000015
0x1a641a661a6800000015 0x3ba01bc1a691a620013000f00040003001f0005000e 0x3b9004b1a6a00000015 0x1a6b1a6d00000015
0x2601a6c03e7000f00070001001f001f0006000f 0x3ee0302038b00060003000200210004000d 0x42a0350038b00060005000200210004000d
0x3521a6f00000015 0x101a7100000015 0x1a6e1a701a7200000015 0x305000b1a7400000015 0x1a751a7700000015 0x3521a7900000015
0x701a7b00000015 0x1a781a7a1a7c00000015 0x38c1a7d02be03df0010000e000d000900210005000e
0x1a731a7603e7000d000b0001002100210006000f 0x601a7f00000015 0xd41a8100000015 0x1a7e1a801a8200000015
0x42c021a038f0014000e0005000000220005000e 0x1a83043601c503e7000400000000001a00220006000f
0x1dd06850005000400020001000500050010 0x1e106850005000400020001000500050010 0x1cf06870002000100050004000500050010
0x1d306870002000100050004000500050010 0x1e506890005000600020001000500050010 0x1e106890005000600020001000500050010
0x1d7068b0002000100050006000500050010 0x1e3068b0002000100050006000500050010 0x1d3068b0002000100050006000500050010
0x1e5068d0005000600020004000500050010 0x1e1068d0005000600020004000500050010 0x1f3068f0002000400050006000500050010
0x1e3068f0002000400050006000500050010 0x68e068c068a06880686068406820680067e067c0d4d00000011
0xd4c0451001900690065000c000f000500030012 0x691000400060001000500040010 0x1f506930006000100000004000500050010
0x1d506950005000400060001000500050010 0x1f506970006000100050004000500050010 0x1d506990005000400000001000500050010
0x11b069b000100050004000500040010 0x1d5069d0005000600000001000500050010 0x69f000100050006000500040010
0x1f506a10005000600000004000500050010 0x6a3000400050006000500040010 0x2d507e50002000100050000000b00050010
0xa907e70005000000020001000b00050010 0x29b07e70005000000020001000b00050010 0x1db07e90006000100050000000b00050010
0xa907eb0005000000060001000b00050010 0x29b07eb0005000000060001000b00050010 0x1db07ed0006000100020000000b00050010
0xa907ef0002000000060001000b00050010 0x22307ef0002000000060001000b00050010 0x2d907ef0002000000060001000b00050010
0x1db07f10006000500020000000b00050010 0x2d507f30002000000060005000b00050010 0x2d907f30002000000060005000b00050010
0x29b07f50006000500020001000b00050010 0x2c307f50006000500020001000b00050010 0x2d507f70002000100060005000b00050010
0x2d907f70002000100060005000b00050010 0x7f607f407f207f007ee07ec07ea07e807e607e40d7d00000011
0xd7c04850011002c002a002100c20006000b00030012 0xd7c047d0011002b002100c00006000b00030012
0x12f07f90005000400030000000b00050010 0x18707f90005000400030000000b00050010 0x2df07f90005000400030000000b00050010
0x2e307f90005000400030000000b00050010 0x12d07fb0003000000050004000b00050010 0x2d909770002000400050003000e00050010
0x32709770002000400050003000e00050010 0x976097409720970096e096c096a0968096609640da500000011
0xb709790006000100040000000e00050010 0x1e509790006000100040000000e00050010 0x27709790006000100040000000e00050010
0x36309790006000100040000000e00050010 0xb5097b0004000000060001000e00050010 0x279097b0004000000060001000e00050010
0x1e3097b0004000000060001000e00050010 0x361097b0004000000060001000e00050010 0x97a09780da700000011
0x355097d0003000100040000000e00050010 0x279097f0004000000030001000e00050010 0xed09810002000100040000000e00050010
0x27909830004000000020001000e00050010 0x1e509850006000100040000000e00050010 0x27909870004000000060001000e00050010
0xed09890002000100030000000e00050010 0x239098b0003000000020001000e00050010 0x1e5098d0006000100030000000e00050010
0x239098f0003000000060001000e00050010 0x1e509910006000100020000000e00050010 0x9930002000000060001000e00050010
0xed09950002000400030000000e00050010 0x2f30b1d0002000400030001001700050010 0x2870b1f0003000100020004001700050010
0x3a50b1f0003000100020004001700050010 0x2b50b210005000400030001001700050010 0x2870b230003000100050004001700050010
0x3a50b230003000100050004001700050010 0x2b50b250005000400020001001700050010 0x2870b270002000100050004001700050010
0x3150b270002000100050004001700050010 0x2b50b290005000300020001001700050010 0x2f30b2b0002000100050003001700050010
0x3a50b2d0005000300020004001700050010 0x3f50b2d0005000300020004001700050010 0x2f30b2f0002000400050003001700050010
0xb2e0b2c0b2a0b280b260b240b220b200b1e0b1c0dcd00000011 0xdc804c300210083002900390041004c001700030012
0xdca04c100210083002900390041000c001700030012 0xdc804c5002100830029003800360043004c001700030012
0xdcc04c100210083002900370041004f001700030012 0x3a70b310005000400030000001700050010
0x3d30b310005000400030000001700050010 0x1510b330003000000050004001700050010 0x1a90b330003000000050004001700050010
0xb320b300dcf00000011 0x2b50b350005000400030001001700050010 0x4290c9b0003000600050004001f00050010
0xc9a0c980c960c940c920c900c8e0c8c0c8a0c880e0b00000011 0xe08050900940092004b00650089009800cc001f00030012
0xe00050700940092004b006500890098004c001f00030012 0xe0a050b00940092004b00630089009800c0001f00030012
0xe0404ff0093004d00650089001800fc001f00030012 0xe0405030093004d006500880086001a00fc001f00030012
0xe0605010093004d00630089001800f0001f00030012 0xe0805050093004c004a00650089003800cc001f00030012
0xe0805010093004b00650089001800cc001f00030012 0xe0a04ff0093004b00630089001800c0001f00030012
0x1c10c9d0005000400030000002000050010 0x3bf0c9d0005000400030000002000050010 0x3bd0c9f0003000000050004002000050010
0x1bf0c9f0003000000050004002000050010 0xc9e0c9c0e0d00000011 0xe0c050d00550075004b00670051005700280033002000030012
0xe0c050d00530073004d0069004f0059002800cc002000030012 0x38b0ca10002000400060001002100050010
0x2970ca30006000100020004002100050010 0x4190ca30006000100020004002100050010 0x42b0ca50005000400060001002100050010
0x2970ca70006000100050004002100050010 0x4190ca70006000100050004002100050010 0x3530ca90005000400020001002100050010"

/-- Rows, chunk 8. -/
noncomputable def rowsA8 : List Nat := nats% "
0x260edd00000015 0xeda0edc0ede00000015 0x1a0edf004300060002000400030002000000060009 0x7700290ee000000015
0xee10ee300000015 0x240ed50ee200040001000700060002000000060009 0x7d007b00000016
0x580066004f00060000000500030001000000060009 0x4e0068005900060000000500030001000000060009 0x40ee500000015
0x4e0ee700000015 0xee40ee60ee800000015 0x40eeb00000015 0x20eed00000015 0xeea0eec0eee00000015
0x4e0056006700060000000500030001000000060009 0x2e007a002d00030002000600050004000100060009 0x700ef100000015
0x4e0ef300000015 0xef00ef20ef400000015 0x66006e00060005000600050003000200060009 0x7c0ef700000015 0x660ef900000015
0xef60ef80efa00000015 0xefb0ef5007300050001000600050003000200060009 0xa00fdf00000015 0x420fe100000015
0xfde0fe00fe200000015 0xb700430fe400000015 0xfe50fe700000015 0xb40fe900000015 0x440feb00000015 0xfe80fea0fec00000015
0x80fef00000015 0xa20ff100000015 0xfee0ff00ff200000015 0xba0ff500000015 0x440ff700000015 0xff40ff60ff800000015
0xb80ffb00000015 0x440ffd00000015 0xba0ffd00000015 0xbb00450ffc00000015 0xffd0fff00000015 0xffa0ffc0ffe00000015
0x8100100000015 0xa8100300000015 0x10001002100400000015 0x8100700000015 0xa8100700000015
0x16e0118019f00060004000000040004000d 0x19e0116016f00060004000000040004000d 0x17c0172018d00050002000100040004000d
0x1780196017500040003000100040004000d 0x17a0174019700040003000100040004000d 0x1960176017b00040003000100040004000d
0x17c0176019900050003000100040004000d 0x1980174017d00050003000100040004000d 0x19c0178017d00050004000100040004000d
0x1a0017a018300060004000100040004000d 0x18c0186019900050003000200040004000d 0x1980184018d00050003000200040004000d
0x190019a018500060003000200040004000d 0x190018a019f00060004000200040004000d 0x17000da000500040001000000040005000e
0x1760100009b000700030002000000040005000e 0x16e0118009a000500040003000000040005000e 0x2411bb00000015 0x16e11bd00000015
0x11ba11bc11be00000015 0x18811c100000015 0x2011c300000015 0x11c011c211c400000015 0x18611c700000015 0x2611c900000015
0x13621364136600000015 0x1cf002f136800000015 0x1369136b00000015 0x2136d00000015 0x1d4136d00000015 0x4136f00000015
0x1d2136f00000015 0x136c136e137000000015 0x2137300000015 0x1da137300000015 0x1db0003137200000015 0x4137500000015
0x1d8137500000015 0x1d90005137400000015 0x1375137700000015 0x1373137700000015 0x13721374137600000015 0x2137900000015
0x1d8137900000015 0x1d90003137800000015 0x4137b00000015 0x1da137b00000015 0x1379137d00000015 0x1378137a137c00000015
0x1e3002d137e00000015 0x1e0021201f700010014000d0000001e00050006000f 0x1ca13bd02110001000900070001001e00050006000f
0x13db021201cd0001001000070001001e00050006000f 0x1d201ec02110001001000090001001e00050006000f
0x1ec021201d50001001000090001001e00050006000f 0x140302160001000500030000001f00050006000f
0x14a902160001001300050000001f00050006000f 0x1ca140f021703e7000f00070001001f00050006000f
0x1e6021601cf03e7000f00080001001f00050006000f 0x14370218005d0001000500030000002100050006000f
0x143d1485021903e70010000d0001002100050006000f 0x14c301d0021b0001000800070000002200050006000f
0x1d0021c14bc0001000800070000002200050006000f 0x14e701d4022103e7000900070000002300050006000f
0x1ca022001ed03e7001000070000002300050006000f 0x14f301e202210001000e000b0001002300050006000f
0x14ed01e4021f0001000e000b0001002300050006000f 0x14ed022001e30001000e000b0001002300050006000f
0x1e6021e01db0001000f000b0001002300050006000f 0x1e8022001f100010011000f0001002300050006000f
0x176023200df00050002000000070004000d 0x1760122024700050004000000070004000d 0x248012201cb00060004000000070004000d
0x24c017401cb00060005000000070004000d 0x22e024000050003000100070004000d 0x2a6029a16ca0010000f000b000900090005000e
0xa402b410e00001000300000000001700090006000f 0xa602b603e7000900000000001a00090006000f
0x17c006002b703e7000900040000001a00090006000f 0x154b02b602a703e7000f00070001001a00090006000f
0x2a402b6154e03e7000f00070001001a00090006000f 0x15d702b602a703e7000f00080001001a00090006000f
0x2a602b815d603e7000f00080001001a00090006000f 0x16b702ba150803e7000e00050000001e00090006000f
0x22e02ba00410001000900070001001e00090006000f 0x22e168b02bd03e7000f00070001001f00090006000f
0x117d144902bf0001000500030000002100090006000f 0x23002c002a903e7001000070000002300090006000f
0x29800a80185000500010000000b0004000d 0x2da00e601db000600020000000b0004000d 0x2d60222029b000500020001000b0004000d
0x2d802ec02d5000600050002000b0004000d 0x2d80184107e000e000400010000000b0005000e
0x184107d02db000e000400010000000b0005000e 0x1e16cd00000015 0x2d816cf00000015 0x16cc16ce16d000000015
0x2d7002916d200000015 0x16d316d500000015 0x2d816d700000015 0x26183500000015 0x18321834183600000015 0x326183900000015
0x26183b00000015 0x1838183a183c00000015 0x22183d00b6013b000e000d00030000000e0005000e 0x3550025183e00000015
0x183f184100000015 0x26184300000015 0x362184500000015 0x18421844184600000015 0x1e2184900000015 0x4184b00000015
0x1848184a184c00000015 0x184d0192000e000500040000000e0005000e 0x2360192104102770008000700040000000e0005000e
0x354156710470193000f000700040000000e0005000e 0x356019210411566000f000700040000000e0005000e 0x2d8184f00000015
0x4185100000015 0x184e1850185200000015 0x35b002d185400000015 0x1855185700000015 0x2c185900000015 0x35a185b00000015
0x1e603b819260001001300050000001f000f0006000f 0x23c004c03b903e7000f00070001001f000f0006000f
0x27a03b803e7000f00080001001f000f0006000f 0x152f03bc192a00010013000500000020000f0006000f
0x152903be192e00010013000500000020000f0006000f 0x1195146303c100010005000300000021000f0006000f
0x119503c2145c00010005000300000021000f0006000f 0x146303c2118e00010005000300000021000f0006000f
0x175f17e703c303e7000d000b00010021000f0006000f 0x175f03c017e003e7000d000b00010021000f0006000f
0x23c03c40001000f000700000022000f0006000f 0x32a03c4177803e7000d000b00010022000f0006000f
0x2a403c815ca03e70009000700000023000f0006000f 0x2a603c6193803e70010000900000023000f0006000f
0x2de03c80001000f000b00010023000f0006000f 0x72039c03c900010013000f00010023000f0006000f
0x2a8024000050003000100100004000d 0x3cc193b00000015 0x2a193d00000015 0x193a193c193e00000015
0x394030e02e3000f000c000b000100100005000e 0x39417130359000f000e000b000100100005000e 0x3cb000f194000000015
0x1941194300000015 0x54194500000015 0x2641a8500000015 0x301a8700000015 0x1a841a861a8800000015
0x42e039002210014000e0005000000230005000e 0x3c81a8900d602c1000f00090007000000230005000e
0x41a039003f100130011000e000100230005000e 0x2641a8b00000015 0x461a8d00000015 0x1a8a1a8c1a8e00000015
0x3c81a8f011403e30010000f0007000200230005000e 0x3f2021e016c03930011000e0005000300230005000e 0x307006f1a9000000015
0x1a911a9300000015 0x3c802ce02660307000f000b000a000700230005000e 0x39004381a920001000e000b0001002300230006000f
0x3c803f0043900010011000f0001002300230006000f 0x3c803f300010011000f0001002300230006000f
0x3f003c700010011000f0001002300230006000f 0xa9052d0002000400030001000000050010 0xb9052f0003000100020004000000050010
0xa705310005000400030001000000050010 0xb905330003000100050004000000050010 0xa705350005000400020001000000050010
0xad05370002000100050004000000050010 0xa705390005000300020001000000050010
0x6a206a0069e069c069a069806960694069206900d4f00000011 0x1d106a50005000400010000000500050010
0x1d506a50005000400010000000500050010 0x11b06a70001000000050004000500050010 0x16f06a70001000000050004000500050010
0x6a606a40d5100000011 0xd500451001900690065000c0003000500030012 0x1e106a90006000500020001000500050010
0x1e506a90006000500020001000500050010 0x1d306ab0002000100060005000500050010 0x1dd06ad0004000500020001000500050010
0x1d306af0002000100040005000500050010 0x1db06b10003000500020001000500050010 0x1d306b30002000100030005000500050010
0x1f306b50004000500060001000500050010 0x1d306b70006000100040005000500050010 0x1ef06b90003000500060001000500050010
0x1d306bb0006000100030005000500050010 0x1e706bd0003000500040001000500050010 0x1d306bf0004000100030005000500050010
0x1f306c10004000200060001000500050010 0x1c906c30006000100040002000500050010 0x1e506c30006000100040002000500050010
0x1ef06c50003000200060001000500050010 0x1c906c70006000100030002000500050010 0x2dd07fb0003000000050004000b00050010
0x18507fb0003000000050004000b00050010 0x2e107fb0003000000050004000b00050010 0x7fa07f80d7f00000011
0xd7e04870010000e002d002100c800cc000b00030012 0xd7604890010000e002d002100c800c4000b00030012
0xd78048b0010000e002d002100c80084000b00030012 0xe707fd0002000400060000000b00050010
0x2d907fd0002000400060000000b00050010 0x2e907ff0006000000020004000b00050010 0x18708010005000400060000000b00050010
0x2eb08010005000400060000000b00050010 0x2e908030006000000050004000b00050010 0x18708050005000400020000000b00050010
0x2d708050005000400020000000b00050010 0x2d108070002000000050004000b00050010 0x18708090005000600020000000b00050010
0x2d708090005000600020000000b00050010 0x2d9080b0002000000050006000b00050010 0x2d5080b0002000000050006000b00050010
0x2e9080d0005000600020004000b00050010 0x2d9080f0002000400050006000b00050010 0x2d5080f0002000400050006000b00050010
0x80e080c080a0808080608040802080007fe07fc0d8100000011 0xd8004890010000e002d002100c8000c000b00030012
0x35509970003000000020004000e00050010 0x1e509990006000400030000000e00050010 0x355099b0003000000060004000e00050010
0x1e5099d0006000400020000000e00050010 0x99f0002000000060004000e00050010 0x1e509a10006000300020000000e00050010
0x9a30002000000060003000e00050010 0x27909a50002000400030001000e00050010 0x35509a70003000100020004000e00050010
0x27909a90006000400030001000e00050010 0x35509ab0003000100060004000e00050010 0x27909ad0006000400020001000e00050010
0x9af0002000100060004000e00050010 0x23909b10006000300020001000e00050010 0x9b30002000100060003000e00050010
0x35509b50006000300020004000e00050010 0x9b70002000400060003000e00050010
0x9b609b409b209b009ae09ac09aa09a809a609a409a209a0099e099c099a09980996099409920990098e098c098a09880986098409820980097e097c0da900000011
0xed09b90002000400030000000e00050010 0x35509bb0003000000020004000e00050010 0x19309bd0005000400030000000e00050010
0x35509bf0003000000050004000e00050010 0x19309c10005000400020000000e00050010 0x30b09c30002000000050004000e00050010
0x19309c50005000300020000000e00050010 0x2870b370003000100050004001700050010 0x3a50b370003000100050004001700050010
0xb360b340dd100000011 0xdce04c90020001e00830029003900c100cc001700030012
0xdce04cd0020001e008300290038003600c300cc001700030012 0xdcc04cb0020001e00830029003700c1004f001700030012
0xdd004c7001f0084008200290037006100cf001700030012 0xdce04c3001f008300290039004100cc001700030012
0xdce04c5001f0083002900380036004300cc001700030012 0xdd004c1001f008300290037004100cf001700030012
0x1ad0b390006000500020000001900050010 0x3450b390006000500020000001900050010 0x3730b390006000500020000001900050010
0x1ab0b3b0002000000060005001900050010 0x2030b3b0002000000060005001900050010 0x3710b3b0002000000060005001900050010
0xb3a0b380dd300000011 0xdd204cf008d0033004f0089000a0004001900030012 0xc70b3d0004000100030000001900050010
0x1570b3d0004000100030000001900050010 0x3a90b3f0003000000040001001900050010 0xb3e0b3c0dd500000011
0x1ad0b410005000400030000001900050010 0x1550b430003000000050004001900050010 0x3a90b430003000000050004001900050010
0x2970cab0002000100050004002100050010 0x3250cab0002000100050004002100050010 0x3530cad0005000600020001002100050010
0x38b0caf0002000100050006002100050010 0x3530cb10005000600020004002100050010 0x38b0cb30002000400050006002100050010
0xcb20cb00cae0cac0caa0ca80ca60ca40ca20ca00e0f00000011 0x38b0cb50002000400060001002100050010
0x2970cb70006000100020004002100050010 0x3ef0cb90003000400060001002100050010 0x2970cbb0006000100030004002100050010
0x3050cbd0003000400020001002100050010 0x2970cbf0002000100030004002100050010 0x3050cc10003000600020001002100050010
0x38b0cc30002000100030006002100050010 0x3050cc50003000600020004002100050010 0x38b0cc70002000400030006002100050010
0xcc60cc40cc20cc00cbe0cbc0cba0cb80cb60cb40e1100000011 0x3c30cc90005000400030000002100050010
0x1c30ccb0003000000050004002100050010 0xcca0cc80e1300000011 0xe12050f000f00550095000d008b005b00880033002100030012
0xe10050f000f00550093000b008b005b008800af002100030012 0xe0e0515000f005400520093000b008b005b00a8000f002100030012
0xe0e0513000f00530093000b008b005c005a0089000f002100030012"

/-- Rows, chunk 9. -/
noncomputable def rowsA9 : List Nat := nats% "
0x18005a000f00060000000700060003000000060009 0x16005c001100060000000700060003000000060009
0x2a0014007d00050000000700060005000100060009 0x5c0024003d00040000000700020001000000060009
0x5a0022003b00040000000700020001000000060009 0x440efd00000015 0x5c0eff00000015 0xefc0efe0f0000000015
0x760f01002500040001000700030002000000060009 0x6c0040000700040003000700050004000200060009 0x80f0300000015
0x60f0500000015 0xf020f040f0600000015 0xf070044006b00040003000700040002000000060009 0x3e0f0900000015 0x260f0b00000015
0xf080f0a0f0c00000015 0x7c0038000300050001000600020001000000060009 0x7a0036000500050001000600020001000000060009
0x80f0f00000015 0x60f1100000015 0xf0e0f100f1200000015 0x37001d0f1400000015 0xf150f1700000015 0x440f1900000015
0x6100900000015 0xab0007100800000015 0x1009100b00000015 0x10061008100a00000015 0xaf0007100c00000015 0x100d100f00000015
0x6101100000015 0x8101300000015 0x10101012101400000015 0xb400a800ad000e000c000b000100000005000e
0xba00b4100a000f000e000b000100000005000e 0xba100500b7000f000e000b000100000005000e
0xb6100b00bb000f000e000b000100000005000e 0xba00b4100e000f000e000c000100000005000e
0x101500b800b50013000f000e000100000005000e 0xb7004f101600000015 0x1017101900000015 0xb4101b00000015 0x50101d00000015
0x101a101c101e00000015 0x9e102100000015 0x60102300000015 0x10201022102400000015 0x5e102700000015 0xa8102900000015
0x11c611c811ca00000015 0x193002111cc00000015 0x11cd11cf00000015 0x1e11d100000015 0x19411d300000015
0x11d011d211d400000015 0x11d50186009a10ce000f000b0003000000040005000e 0x2211d700000015 0x19411d900000015
0x11d611d811da00000015 0x19411dd00000015 0x2411df00000015 0x11dc11de11e000000015 0x2611e300000015 0x19e11e500000015
0x11e211e411e600000015 0x16e11e900000015 0x411eb00000015 0x11e811ea11ec00000015 0x19211ed000e00050004000000040005000e
0x16f003511ee00000015 0x11ef11f100000015 0x17611f300000015 0x3011f500000015 0x11f211f411f600000015 0x137f138100000015
0x1ec138300000015 0x2a138500000015 0x13821384138600000015 0x4138900000015 0x1e8138900000015 0x2138b00000015
0x1e6138b00000015 0x1388138a138c00000015 0x32138f00000015 0x1e2139100000015 0x138e1390139200000015 0x32139500000015
0x1e2139500000015 0x34139700000015 0x1e4139700000015 0x13941396139800000015 0x1f4139b00000015 0x2139d00000015
0x139a139c139e00000015 0x413a100000015 0x1f213a100000015 0x213a300000015 0x1f413a300000015 0x1f5000313a200000015
0x246023c024100050004000300070004000d 0x22e017600a1000900040001000000070005000e
0x174012200a001cb000500040003000000070005000e 0x26154100000015 0x248154300000015 0x15401542154400000015
0x238134f0175000e00050004000000070005000e 0x23613490177000e00050004000000070005000e
0x23801761348000e00050004000000070005000e 0x2360174134e000e00050004000000070005000e
0x134f01760237000e00050004000000070005000e 0x134901740239000e00050004000000070005000e 0x230154700000015
0x30154900000015 0x15461548154a00000015 0x22f002f154c00000015 0x154d154f00000015 0x2330005155000000015
0x1551155300000015 0x2330003155400000015 0x1555155700000015 0x23601741552000e000d0004000000070005000e
0x23801761556000e000d0004000000070005000e 0x234155900000015 0x30155b00000015 0x2da16d900000015 0x16d616d816da00000015
0x2e3002916dc00000015 0x16dd16df00000015 0x2e9002916e000000015 0x16e116e300000015
0x2da137d0185000e000500040000000b0005000e 0x2d813770187000e000500040000000b0005000e
0x2da01861376000e000500040000000b0005000e 0x2d80184137c000e000500040000000b0005000e
0x137d018602d9000e000500040000000b0005000e 0x1377018402db000e000500040000000b0005000e 0x2c16e500000015
0x2a16e700000015 0x16e416e616e800000015 0x216eb00000015 0x2d616eb00000015 0x416ed00000015 0x2d416ed00000015
0x2d5000516ec00000015 0x16ed16ef00000015 0x16ea16ec16ee00000015 0x2da16ef0185000e000d00040000000b0005000e
0x2d8018416ee000e000d00040000000b0005000e 0x16ef018602d9000e000d00040000000b0005000e 0x1858185a185c00000015
0x365002d185e00000015 0x185f186100000015 0x328019203650014000d00040000000e0005000e 0x366186300000015 0x2186500000015
0x18621864186600000015 0x22601e200b6000e000600050000000e0005000e 0x36002a2139310180013000900050000000e0005000e
0x36213b100b60013000e00050000000e0005000e 0x36401e40014000e00050000000e0005000e
0x181f027600b6000e000a00080000000e0005000e 0x36202c602770013000a00080000000e0005000e
0x20182515fb00b7000e000b00080000000e0005000e 0x20182500b415fe000e000b00080000000e0005000e
0x2015fb00b4182a000e000b00080000000e0005000e 0x3a17bd00b602db000e000d000b0000000e0005000e
0x17bd02d800b6003d000e000d000b0000000e0005000e 0x3550041186800000015 0x1869186b00000015 0x355003f186c00000015
0x186d186f00000015 0x3e187100000015 0x363003f187000000015 0x360187300000015 0x32e194700000015 0x19441946194800000015
0x3ca188902e30013000e000b000300100005000e 0x188902e003cd0013000e000b000300100005000e
0x32e02e200140010000d000b00100005000e 0x183103d216de0001000e000b0001001700100006000f
0x240027e03d503e7000800070001001a00100006000f 0xbc03d6124403e7000400000000001c00100006000f
0x18a503d814da03e7000e00050000001d00100006000f 0x19803dc032f0001000d00040000001e00100006000f
0x151503da18ce03e7000e00050000001e00100006000f 0x18cf03dc151403e7000e00050000001e00100006000f
0x2a803dc0001001000090001001e00100006000f 0x3dc02ab0001001000090001001e00100006000f
0x194903de000b03e70010000d0001002100100006000f 0x28003e015be0001000800070000002200100006000f
0x24003e203e7001000070000002300100006000f 0x7a03e202a903e7001000090000002300100006000f
0x1f2014600060004000000130004000d 0x360031000060004000200130004000d 0x362139f019f000e00050004000000130005000e
0x36013a501a1000e00050004000000130005000e 0x36201a013a4000e00050004000000130005000e
0x13a5019e0363000e00050004000000130005000e 0x1f2194b00000015 0xa9053b0002000100050003000000050010
0xb9053d0005000300020004000000050010 0xa9053f0002000400050003000000050010
0x53e053c053a05380536053405320530052e052c0d2d00000011 0xa905410002000400030000000000050010
0x9705430003000000020004000000050010 0xbd05450005000400030000000000050010 0x9705470003000000050004000000050010
0xb305490005000400020000000000050010 0x97054b0002000000050004000000050010 0xb3054d0005000300020000000000050010
0xa9054f0002000000050003000000050010 0xb305510005000300020004000000050010 0xa905530002000400050003000000050010
0x5520550054e054c054a054805460544054205400d2f00000011 0xd2e043d003d003800360043004c000000030012
0xd2c043b003d00370003004f000000030012 0xd2e043b003d00370003004c000000030012 0xa305550005000400030001000000050010
0xa705550005000400030001000000050010 0xb905570003000100050004000000050010 0x55605540d3100000011
0x9d05590005000400030000000000050010 0xbb05590005000400030000000000050010 0xbd05590005000400030000000000050010
0x1e506c70006000100030002000500050010 0x1e706c90003000200040001000500050010 0x1dd06cb0004000100030002000500050010
0x1e706cd0003000600040001000500050010 0x1f306cf0004000100030006000500050010 0x1f306d10004000200060005000500050010
0x1e106d30006000500040002000500050010 0x1e506d30006000500040002000500050010 0x1ef06d50003000200060005000500050010
0x1e106d70006000500030002000500050010 0x1e506d70006000500030002000500050010 0x1e706d90003000200040005000500050010
0x1dd06db0004000500030002000500050010 0x1e706dd0003000600040005000500050010 0x1f306df0004000500030006000500050010
0x1e706e10003000600040002000500050010 0x1f306e30004000200030006000500050010
0x6e206e006de06dc06da06d806d606d406d206d006ce06cc06ca06c806c606c406c206c006be06bc06ba06b806b606b406b206b006ae06ac06aa06a80d5300000011
0xd4c04590019006900640062001c000f000500030012 0xd520451001900690063000c001f000500030012
0xd4c045d0019006800660065002c000f000500030012 0xd4e045b0019006800660065002c000b000500030012
0x1e706e50003000600040002000500050010 0x1e306e70004000200030006000500050010 0x1f306e70004000200030006000500050010
0xd7a04870010000e002d002100c80004000b00030012 0xd7e048d0010000e002c002a002100ca00cc000b00030012
0xd7c048d0010000e002c002a002100ca0006000b00030012 0x2df08110005000400030001000b00050010
0x26d08130003000100050004000b00050010 0x29908130003000100050004000b00050010 0x81208100d8300000011
0x22308150002000400060001000b00050010 0x2db08170006000100020004000b00050010 0x29b08190005000400060001000b00050010
0x2ed081b0006000100050004000b00050010 0x29b081d0005000400020001000b00050010 0x2d5081f0002000100050004000b00050010
0x29b08210005000600020001000b00050010 0x2d508230002000100050006000b00050010 0x2db08250005000600020004000b00050010
0x2d508270002000400050006000b00050010 0x826082408220820081e081c081a0818081608140d8500000011
0xd7c04870010000e002b002100c80006000b00030012 0xd7e047d000f002d002100c000cc000b00030012
0xd80047d000f002d002100c0000c000b00030012 0xd7e0481000f002d0020001e00c100cc000b00030012
0xd7e0485000f002c002a002100c200cc000b00030012 0xd800483000f002c002a002100c2000c000b00030012
0xd82047d000f002b001f00c000cf000b00030012 0x2d909c70002000000050003000e00050010 0x32709c70002000000050003000e00050010
0x35509c90005000300020004000e00050010 0x2d909cb0002000400050003000e00050010 0x32709cb0002000400050003000e00050010
0x9ca09c809c609c409c209c009be09bc09ba09b80dab00000011 0xd980497006f001d00050029004400a0000e00030012
0xd9a049d006f001d000400020029004600e6000e00030012 0xd9e049f006f001d000400020029004600a2000e00030012
0xd9a0497006f001d00030029004400e6000e00030012 0xd9c0499006f001d00030029004400a6000e00030012
0xd9e0497006f001d00030029004400a2000e00030012 0xda004a3006f001c001a00050029005400f4000e00030012
0xda204a5006f001c001a00050029005400f0000e00030012 0xda404a7006f001c001a00050029005400b0000e00030012
0xd9804a3006f001c001a00050029005400a0000e00030012 0xda204a9006f001c001a000400020029005600f0000e00030012
0xd9c04a9006f001c001a000400020029005600a6000e00030012 0xda604a3006f001c001a00030029005400f6000e00030012
0xd9a04a7006f001c001a00030029005400e6000e00030012 0xd9c04a5006f001c001a00030029005400a6000e00030012
0xd9e04a3006f001c001a00030029005400a2000e00030012 0xda00497006f001b00050029004400f4000e00030012
0xda20499006f001b00050029004400f0000e00030012 0xda40497006f001b00050029004400b0000e00030012 0xb420b400dd700000011
0x2f50b450002000500030000001900050010 0x1ab0b470003000000020005001900050010 0xf70b470003000000020005001900050010
0x2050b490006000500030000001900050010 0x3e70b490006000500030000001900050010 0x1ab0b4b0003000000060005001900050010
0x2030b4b0003000000060005001900050010 0x3730b4d0006000500020000001900050010 0x1ab0b4f0002000000060005001900050010
0x2030b4f0002000000060005001900050010 0x3730b510006000300020000001900050010 0x2f50b530002000000060003001900050010
0x3730b550006000300020005001900050010 0x2f50b570002000500060003001900050010
0xb560b540b520b500b4e0b4c0b4a0b480b460b440dd900000011 0xdd804d7008c008a0033004f0089008a0084001900030012
0xdd404cf008b003500510089000a00ee001900030012 0xdd404d3008b0035005100880086001a00ee001900030012
0xdd604d5008b00350050004e0089002a00cc001900030012 0xdd604d1008b0035004f0089000a00cc001900030012
0xdd804cf008b0033004f0089000a0084001900030012 0x2590b590002000100030000001a00050010
0x2f70b590002000100030000001a00050010 0xc90b5b0003000000020001001a00050010
0xe0e0511000f00530093000b008b005b0088000f002100030012 0x3c50ccd0004000500030000002200050010
0x1c50ccf0003000000040005002200050010 0x21d0cd10006000500030000002200050010 0x1c50cd30003000000060005002200050010
0x21d0cd50006000500040000002200050010 0x1c50cd70004000000060005002200050010 0x21d0cd90006000300040000002200050010
0x3c50cdb0004000000060003002200050010 0x42d0cdd0006000300040005002200050010 0x3c50cdf0004000500060003002200050010
0xcde0cdc0cda0cd80cd60cd40cd20cd00cce0ccc0e1500000011 0xe1405190095006b00910077009000c4002200030012
0xd50ce10005000100030000002200050010 0x2630ce10005000100030000002200050010 0x3e10ce10005000100030000002200050010
0x1c50ce30003000000050001002200050010 0xce20ce00e1700000011 0x16b0ce50005000400030000002200050010
0x3c50ce50005000400030000002200050010 0x1c50ce70003000000050004002200050010 0xce60ce40e1900000011
0xe14051f00940092006b00910077009800c4002200030012 0xe18051d0093006c006a00910077009400cc002200030012
0xe1605170093006b00910079009000dd002200030012"

/-- Rows, chunk 10. -/
noncomputable def rowsA10 : List Nat := nats% "
0x700f1b00000015 0xf180f1a0f1c00000015 0x6100390f1e00000015 0xf1f0f2100000015 0x140f2300000015 0x620f2300000015
0x120f2500000015 0x640f2500000015 0xf220f240f2600000015 0xf270060000700050000000600040003000200060009
0xf270008005f00050000000600040003000200060009 0x7c0f2900000015 0x7d00610f2800000015 0x5e0f2b00000015 0xf290f2d00000015
0xf280f2a0f2c00000015 0x12002e0f2c00050000000600050004000100060009 0x300f2d001300050000000600050004000100060009
0x6b00130f2e00000015 0xf2f0f3100000015 0x66001800060000000700050002000100060009 0x69005d0f3200000015 0xf330f3500000015
0x580f3700000015 0x160f3900000015 0x10261028102a00000015 0x9b006b102c00000015 0x102d102f00000015 0xb2103100000015
0x60103300000015 0x10301032103400000015 0x5e103700000015 0xb2103900000015 0x10361038103a00000015 0xb6103d00000015
0x60103f00000015 0x103c103e104000000015 0xb4104300000015 0x60104500000015 0xb6104500000015 0x10421044104600000015
0xa1005f104800000015 0x1049104b00000015 0x60104d00000015 0xa2104f00000015 0xa3005f104e00000015 0x104f105100000015
0x104c104e105000000015 0x5e105300000015 0xba105500000015 0x2e11f900000015 0x17811fb00000015 0x11f811fa11fc00000015
0x17c009a001400090004000000040005000e 0x18d002b11fe00000015 0x11ff120100000015 0x2e120300000015 0x186120500000015
0x12021204120600000015 0x197002d120800000015 0x1209120b00000015 0x199002d120c00000015 0x120d120f00000015
0x2121100000015 0x18c121300000015 0x12101212121400000015 0x1921215000e000d0004000000040005000e
0x1a2018e0014000d0004000000040005000e 0x1930033121600000015 0x1217121900000015 0x4121b00000015 0x1a0121d00000015
0x121a121c121e00000015 0x19001820173000e000a0006000000040005000e 0x38122100000015 0x13a313a500000015
0x13a013a213a400000015 0x3213a700000015 0x1e813a700000015 0x1e613a900000015 0x13a613a813aa00000015
0x1f601e40014000e0005000000050005000e 0x1e401f90014000e0005000000050005000e 0x3813ad00000015 0x1e213ad00000015
0x3613af00000015 0x1e413af00000015 0x13ac13ae13b000000015 0x3813b300000015 0x1e613b500000015 0x13b213b413b600000015
0x3e13b900000015 0x1d413bb00000015 0x13b813ba13bc00000015 0x813bf00000015 0x1ca13c100000015 0x1cb000713c000000015
0x13c113c300000015 0x13be13c013c200000015 0x813c500000015 0x1558155a155c00000015 0x233002f155e00000015
0x155f156100000015 0x238156300000015 0x239002f156200000015 0x30156500000015 0x1563156700000015 0x15621564156600000015
0x236156900000015 0x30156b00000015 0x1568156a156c00000015 0x30156f00000015 0x24a157100000015 0x156e1570157200000015
0x30157500000015 0x24c157700000015 0x15741576157800000015 0x24c023801cb0014000e0005000000070005000e
0x23601ca024d0014000e0005000000070005000e 0x23801cc024f0014000e0005000000070005000e 0x230157b00000015 0x40157d00000015
0x157a157c157e00000015 0x3e158100000015 0x23e158300000015 0x2d4018402ed0014000d00040000000b0005000e
0x2da018616f00014000e00040000000b0005000e 0x2ec02d801db0014000e00050000000b0005000e
0x2ea01da02d90014000e00050000000b0005000e 0x2da01da02ed0014000e00050000000b0005000e 0x4216f300000015 0x2d816f500000015
0x16f216f416f600000015 0x2df004516f800000015 0x16f916fb00000015 0x816fd00000015 0x2d616fd00000015 0x616ff00000015
0x16fc16fe170000000015 0x2d4170300000015 0x6170500000015 0x17021704170600000015 0x2d8170900000015 0x6170b00000015
0x1708170a170c00000015 0x2e2170f00000015 0x8171100000015 0x170e1710171200000015 0x2da02d0000e000c000b0001000b0005000e
0x2de02d80009000f000e000b0001000b0005000e 0x1871187500000015 0x18701872187400000015 0x3550043187600000015
0x1877187900000015 0x6187b00000015 0x360187b00000015 0x8187d00000015 0x362187d00000015 0x187a187c187e00000015
0x354170d000f000e000b0001000e0005000e 0x187f03540013000f000e0001000e0005000e 0x362035c00130011000e0001000e0005000e
0x2a21297013a01e50009000500040003000e0005000e 0x35b000f188000000015 0x1881188300000015 0x358188500000015
0x10188700000015 0x18841886188800000015 0xe188b00000015 0x360188d00000015 0x188a188c188e00000015
0x1e182b02760139000e000b00080003000e0005000e 0x20182501380277000e000b00080003000e0005000e
0x5a032802d80139000e000d000b0003000e0005000e 0x5c02da01380329000e000d000b0003000e0005000e 0x34194d00000015
0x194a194c194e00000015 0x360195100000015 0x362195300000015 0x19501952195400000015
0x3fc01f203630014000e0005000000130005000e 0xc195700000015 0xa195900000015 0x19561958195a00000015
0x188f02e70013000e000b000300130005000e 0x360195d00000015 0x74195f00000015 0x195c195e196000000015
0x1c039c03630013000f000e000700130005000e 0x1c0360039b0013000f000e000700130005000e
0x39c0360001b0013000f000e000700130005000e 0x3620400002900010013000e0001001700130006000f
0x14401f4040303e7000500030001001900130006000f 0x1f40404014703e7000500030001001900130006000f
0x194f040403e7001300050001001900130006000f 0x15730406039d03e7000f00070001001a00130006000f
0x19550408000300010013000e0001001b00130006000f 0x193f040a02e903e70010000b0001001c00130006000f
0x14e118ab040d03e7000e00050000001d00130006000f 0x14e1040e18b003e7000e00050000001d00130006000f
0x97055b0003000000050004000000050010 0x9b055b0003000000050004000000050010 0x55a05580d3300000011
0xd320441003c003a0038003600c300cc000000030012 0xd32043f003c003a0037008300cc000000030012
0xd2c043f003c003a00370083004f000000030012 0xd32043d003b00380036004300cc000000030012
0xd30043b003b0037000300cf000000030012 0xd32043b003b0037000300cc000000030012 0x121055d0002000400060001000300050010
0x139055d0002000400060001000300050010 0x147055f0006000100020004000300050010 0x13b055f0006000100020004000300050010
0x12b05610005000400060001000300050010 0x14905610005000400060001000300050010 0x14705630006000100050004000300050010
0x14b05630006000100050004000300050010 0x12b05650005000400020001000300050010 0x13705650005000400020001000300050010
0x13105670002000100050004000300050010 0x13505670002000100050004000300050010 0x12b05690005000600020001000300050010
0x13705690005000600020001000300050010 0x139056b0002000100050006000300050010 0x135056b0002000100050006000300050010
0x1e506e90005000600040002000500050010 0x1e106e90005000600040002000500050010 0x1e306eb0004000200050006000500050010
0x1f306eb0004000200050006000500050010 0x1e506ed0005000600030002000500050010 0x1e106ed0005000600030002000500050010
0x1e306ef0003000200050006000500050010 0x1ef06ef0003000200050006000500050010 0x1dd06f10005000400030002000500050010
0x1e106f10005000400030002000500050010 0x1e706f30003000200050004000500050010 0x1f306f50005000400030006000500050010
0x1f706f50005000400030006000500050010 0x1e706f70003000600050004000500050010
0x6f606f406f206f006ee06ec06ea06e806e606e40d5500000011 0x17106f90004000500030000000500050010
0x1ed06f90004000500030000000500050010 0x11b06fb0003000000040005000500050010 0x1e706fb0003000000040005000500050010
0x17106fd0006000500030000000500050010 0x1f106fd0006000500030000000500050010 0x6ff0003000000060005000500050010
0x17107010006000500040000000500050010 0x1f507010006000500040000000500050010 0x7030004000000060005000500050010
0xd84047d000f002b001f00c0000f000b00030012 0x32908290003000600040002000d00050010 0x32d082b0004000200030006000d00050010
0x329082d0005000600040002000d00050010 0x82f0004000200050006000d00050010 0x32908310005000600030002000d00050010
0x8330003000200050006000d00050010 0x32d08350005000400030002000d00050010 0x8370003000200050004000d00050010
0x32d08390005000400030006000d00050010 0x339083b0003000600050004000d00050010
0x83a08380836083408320830082e082c082a08280d8700000011 0x339083d0003000600040002000d00050010
0x32b083d0003000600040002000d00050010 0x327083f0004000200030006000d00050010 0x83e083c0d8900000011
0xd88048f006d000d002500840040000d00030012 0x13708410005000400030000000d00050010 0x18f08410005000400030000000d00050010
0x32d08410005000400030000000d00050010 0x13508430003000000050004000d00050010 0x32b08430003000000050004000d00050010
0x18d08430003000000050004000d00050010 0x32f08430003000000050004000d00050010 0x84208400d8b00000011
0xda6049d006f001b000400020029004600f6000e00030012 0xda0049f006f001b000400020029004600f4000e00030012
0xda204a1006f001b000400020029004600f0000e00030012 0xda804a1006f001b000400020029004600b6000e00030012
0xda60497006f001b00030029004400f6000e00030012 0xda6049b006f001b000300280026004500f6000e00030012
0xdaa049b006f001b000300280026004500b3000e00030012 0x497006f001b00030027004400f7000e00030012
0x35509cd0002000400060001000f00050010 0x27b09cf0006000100020004000f00050010 0x39d09cf0006000100020004000f00050010
0x22909cf0006000100020004000f00050010 0x2a709d10005000400060001000f00050010 0x39f09d10005000400060001000f00050010
0x27b09d30006000100050004000f00050010 0x39d09d30006000100050004000f00050010 0x2a509d30006000100050004000f00050010
0x2a709d50005000400020001000f00050010 0x32d09d50005000400020001000f00050010 0x27b09d70002000100050004000f00050010
0x30d09d70002000100050004000f00050010 0x2a509d70002000100050004000f00050010 0x2a709d90005000600020001000f00050010
0x32d09d90005000600020001000f00050010 0x35509db0002000100050006000f00050010 0xf90b5b0003000000020001001a00050010
0x2590b5d0006000100030000001a00050010 0x3e90b5d0006000100030000001a00050010 0xc90b5f0003000000060001001a00050010
0x2070b5f0003000000060001001a00050010 0x3770b610006000100020000001a00050010 0xc90b630002000000060001001a00050010
0x2070b630002000000060001001a00050010 0x3770b650006000300020000001a00050010 0x1110b670002000000060003001a00050010
0x2f70b670002000000060003001a00050010 0x2070b670002000000060003001a00050010 0x3770b690006000300020001001a00050010
0x2590b6b0002000100060003001a00050010 0x2f70b6b0002000100060003001a00050010
0xb6a0b680b660b640b620b600b5e0b5c0b5a0b580ddb00000011 0xdda04db009100310089006100120059001a00030012
0x2b90b6d0003000500020001001a00050010 0x25b0b6d0003000500020001001a00050010 0x3470b6f0002000100030005001a00050010
0x2f70b6f0002000100030005001a00050010 0xb6e0b6c0ddd00000011 0xddc04d9009100310089005f0012005f001a00030012
0xdda04df00910030002e0089006100520059001a00030012 0xcb0b710006000100040000001a00050010
0xe18051b0093006b009100780076009100cc002200030012 0xe1805190093006b00910077009000cc002200030012
0xd70ce90004000100030000002300050010 0x3c70ceb0003000000040001002300050010 0xcea0ce80e1b00000011
0x3c90ced0005000400030000002300050010 0x1c70cef0003000000050004002300050010 0x3e30cef0003000000050004002300050010
0xcee0cec0e1d00000011 0x5210075006f007d008500600010002300030012 0xe1a05250075006f007d0084008200610011002300030012
0xe1a05210075006f007d008300600011002300030012 0xe1c05230075006f007b008300600033002300030012
0xd70cf10002000100030000002300050010 0x2650cf10002000100030000002300050010 0x3070cf30003000000020001002300050010
0xd70cf50006000100030000002300050010 0x2650cf50006000100030000002300050010 0x21f0cf70003000000060001002300050010
0x3930cf90006000100020000002300050010 0x21f0cfb0002000000060001002300050010 0x3930cfd0006000300020000002300050010
0x21f0cff0002000000060003002300050010 0x3930d010006000300020001002300050010 0x2650d030002000100060003002300050010"

/-- Rows, chunk 11. -/
noncomputable def rowsA11 : List Nat := nats% "
0xf360f380f3a00000015 0x540f3d00000015 0x700f3f00000015 0xf3c0f3e0f4000000015
0xf410072006700050003000600050003000200060009 0x320036001300050000000600030001000000060009 0x7d004d0f4200000015
0xf430f4500000015 0x4c0f4700000015 0x7a0f4700000015 0x4a0f4900000015 0x7c0f4900000015 0xf460f480f4a00000015
0xf4b0050007500030001000600050003000100060009 0xf4b0072004f00030001000600050003000100060009
0x5000720f4400030001000600050003000100060009 0x200e4b0e4e00010000000700060002000000060009
0xeef007c003500050001000600030002000100060009 0xee90034007d00050001000600030002000100060009
0x7c002c000300050001000700060002000100060009 0x6005e0f3000050000000700060004000200060009
0x540f3b0f3400060000000700050003000000060009 0x4a0050005500050003000500040003000100060009
0x52000e000b00030002000700050003000200060009 0x54000a000f00030002000700050003000200060009 0x10521054105600000015
0xfff103b0ff3102e000f000d0008000400000005000e 0xb6105900000015 0x12105b00000015 0x1058105a105c00000015
0x1c105f00000015 0x1a106100000015 0x105e1060106200000015 0xa9001d106400000015 0x1065106700000015 0xa9006f106800000015
0x1069106b00000015 0xba00b41066000f000e000b000700000005000e 0xba106300b7000f000e000b000700000005000e
0x9600c20001000300000000001500000006000f 0xa200c000450001000800000000001500000006000f
0x9a00c0009f0001000500040001001500000006000f 0xb600c00f9a0001000e00050001001500000006000f
0xfa700c400b70001000e000c0001001700000006000f 0x9a00c703e7000400000000001900000006000f
0xa600c6005103e7000900000000001900000006000f 0x5e009a00c903e7000400000000001a00000006000f
0x6000c8009b03e7000400000000001a00000006000f 0xa600c803e7000900000000001a00000006000f
0xa200ca00a103e7000800070001001a00000006000f 0x17a122100000015 0x36122300000015 0x178122300000015
0x12201222122400000015 0x178122700000015 0x36122900000015 0x12261228122a00000015
0x19e1225009a01970013000f0008000000040005000e 0x18e122d00000015 0x36122f00000015 0x18d0037122e00000015
0x122f123100000015 0x122c122e123000000015 0x1930039123200000015 0x1233123500000015 0x3a123700000015 0x190123900000015
0x12361238123a00000015 0x190123d00000015 0x3c123f00000015 0x123c123e124000000015
0x124112310184009b000e000d000b000000040005000e 0x123b0186009a1230000e000d000b000000040005000e 0x199003b124200000015
0x1243124500000015 0x1cc13c700000015 0x13c413c613c800000015 0x3e13cb00000015 0x1e613cd00000015 0x13ca13cc13ce00000015
0x1e613d100000015 0x1e813d300000015 0x13d013d213d400000015 0x1ea13d700000015 0x4013d900000015 0x13d613d813da00000015
0x813dd00000015 0x1da13dd00000015 0x1db000913dc00000015 0x613df00000015 0x1d813df00000015 0x1d9000713de00000015
0x13df13e100000015 0x13dd13e100000015 0x13dc13de13e000000015 0x813e300000015 0x1d813e300000015 0x1d9000913e200000015
0x613e500000015 0x1da13e500000015 0x15801582158400000015 0x238158700000015 0x6158900000015 0x15861588158a00000015
0x236158d00000015 0x6158f00000015 0x158c158e159000000015 0x6159300000015 0x2430007159200000015 0x244159500000015
0x1593159700000015 0x15921594159600000015 0x6159900000015 0x24a159900000015 0x8159b00000015 0x2490009159a00000015
0x159b159d00000015 0x1598159a159c00000015 0x15970238023d0011000f000e000100070005000e
0x23c023615960011000f000e000100070005000e 0x159d023c02390013000f000e000100070005000e
0x23a0238159c0013000f000e000100070005000e 0x4e159f00000015 0x23615a100000015 0x159e15a015a200000015
0x2d801da0106000e000b00050002000b0005000e 0x1070017171400000015 0x1715171700000015
0x2e201da17160010000b00050002000b0005000e 0x2e213fd12b1012d0010000500040003000b0005000e 0x2da171900000015
0x50171b00000015 0x1718171a171c00000015 0x2d2171f00000015 0x10172100000015 0x171e1720172200000015 0xe172500000015
0x2d8172700000015 0x17241726172800000015 0x12e172b00000015 0x16172d00000015 0x172a172c172e00000015 0x12c173100000015
0x16173300000015 0x17301732173400000015 0x2e2173700000015 0x10173900000015 0x17361738173a00000015
0x173b1469172f00550010000b00050003000b0005000e 0x54173d00000015 0x32802d8013a005d000e000d000b0003000e0005000e
0x360000e02db0013000e000b0003000e0005000e 0x362001002d90013000e000b0003000e0005000e
0x36002d800110013000e000b0003000e0005000e 0x36202da000f0013000e000b0003000e0005000e
0xe02d803630013000e000b0003000e0005000e 0x1002da03610013000e000b0003000e0005000e
0x36003260138000d0013000e000d0003000e0005000e 0x185d02da02a201930010000b00090004000e0005000e
0x186701920014000e00090004000e0005000e 0x360035e0326019300130012000d0004000e0005000e 0x1e4189100000015
0x1a189300000015 0x18901892189400000015 0x1e2189700000015 0x1a189900000015 0x18961898189a00000015
0x3550063189c00000015 0x189d189f00000015 0x35818a100000015 0x6418a300000015 0x18a018a218a400000015 0x6218a700000015
0x363006318a600000015 0x36018a900000015 0x12df01f2041103e7000500040000001e00130006000f
0x1f2041212e403e7000500040000001e00130006000f 0x19e041203370001000d00040000001e00130006000f
0x151f18db041103e7000e00050000001e00130006000f 0x151f041218d403e7000e00050000001e00130006000f
0x18db0412152203e7000e00050000001e00130006000f 0x18d50410151e03e7000e00050000001e00130006000f
0x1813036204110001000e000d0000001e00130006000f 0x1813041203610001000e000d0000001e00130006000f
0x360041018120001000e000d0000001e00130006000f 0x336041003fd00010014000d0000001e00130006000f
0x1f4006204150001001300050000001f00130006000f 0x1f2041400630001001300050000001f00130006000f
0x191b0416024903e7000f00070001001f00130006000f 0x119b041814780001000500030000002100130006000f
0x195b17ed041903e7000d000b0001002100130006000f 0x174d0418194203e70010000b0001002100130006000f
0x1961041a006f00010013000e0001002300130006000f 0x15790420039f03e7000f00070001001a00140006000f
0x16f1042218600001000e000b0001001b00140006000f 0x147f042a119e0001000500030000002100140006000f
0x2b200c201a700050001000000150004000d 0x3a2010e014f00040003000000150004000d 0x2ee022a025100030002000100150004000d
0x33c03d002ef00050003000200150004000d 0x147056d0005000600020004000300050010 0x13b056d0005000600020004000300050010
0x139056f0002000400050006000300050010 0x135056f0002000400050006000300050010
0x56e056c056a05680566056405620560055e055c0d3500000011 0xd340443005d00590009000f000300030012
0x12905710002000100050000000300050010 0x13505710002000100050000000300050010 0x9705730005000000020001000300050010
0xd905730005000000020001000300050010 0x12905750006000100050000000300050010 0x14b05750006000100050000000300050010
0x9705770005000000060001000300050010 0x11b05770005000000060001000300050010 0x11f05790006000100020000000300050010
0x13b05790006000100020000000300050010 0x97057b0002000000060001000300050010 0x11b057b0002000000060001000300050010
0x137057d0006000500020000000300050010 0x13b057d0006000500020000000300050010 0x135057f0002000000060005000300050010
0x11b057f0002000000060005000300050010 0x13705810006000500020001000300050010 0x13b05810006000500020001000300050010
0x12905830002000100060005000300050010 0x1e707050006000300040000000500050010 0x1f507050006000300040000000500050010
0x7070004000000060003000500050010 0x1e707090006000300040005000500050010 0x1f507090006000300040005000500050010
0x1f7070b0004000500060003000500050010 0x70a0708070607040702070006fe06fc06fa06f80d5700000011
0x11d070d0005000400030000000500050010 0x171070d0005000400030000000500050010 0x1e9070d0005000400030000000500050010
0x1ed070d0005000400030000000500050010 0x11b070f0003000000050004000500050010 0x1e7070f0003000000050004000500050010
0x16f070f0003000000050004000500050010 0x1eb070f0003000000050004000500050010 0x70e070c0d5900000011
0xd58045f00190068006600640062003c0033000500030012 0xd4c045f00190068006600640062003c000f000500030012
0xd58045d0019006800660063002c0033000500030012 0xd52045d0019006800660063002c001f000500030012
0xd5404550019006700640062001c003f000500030012 0xd5804590019006700640062001c0033000500030012
0xd540451001900670063000c003f000500030012 0xd580451001900670063000c0033000500030012
0x1d107110002000400060001000500050010 0xd860493006d000c000a0025008c00c0000d00030012
0xeb08450002000400030000000d00050010 0x32b08470003000000020004000d00050010 0x1e108490006000400030000000d00050010
0x32b084b0003000000060004000d00050010 0x1e1084d0006000400020000000d00050010 0x309084f0002000000060004000d00050010
0x1e108510006000300020000000d00050010 0x2d508530002000000060003000d00050010 0x32708530002000000060003000d00050010
0x32b08550006000300020004000d00050010 0x2d508570002000400060003000d00050010 0x32708570002000400060003000d00050010
0x856085408520850084e084c084a0848084608440d8d00000011 0x32b08590003000100040000000d00050010
0xb1085b0004000000030001000d00050010 0x309085d0002000100040000000d00050010 0xb1085f0004000000020001000d00050010
0x1e108610006000100040000000d00050010 0x33908610006000100040000000d00050010 0xb108630004000000060001000d00050010
0x2d508650002000100030000000d00050010 0xb108670003000000020001000d00050010 0x1e108690006000100030000000d00050010
0x33308690006000100030000000d00050010 0x39d09dd0005000600020004000f00050010 0x39909dd0005000600020004000f00050010
0x32d09dd0005000600020004000f00050010 0x35509df0002000400050006000f00050010
0x9de09dc09da09d809d609d409d209d009ce09cc0dad00000011 0xdac04ad00090031005000f0000f00030012
0x2df09e10003000500020001000f00050010 0x2a509e30002000100030005000f00050010 0x32b09e30002000100030005000f00050010
0x23b09e30002000100030005000f00050010 0x9e209e00daf00000011 0xdae04ad00090031005000a0000f00030012
0x27b09e50006000100040000000f00050010 0xb909e70004000000060001000f00050010 0x27b09e90002000100040000000f00050010
0xb909eb0004000000020001000f00050010 0x27b09ed0005000100040000000f00050010 0xb909ef0004000000050001000f00050010
0x35509f10002000100060000000f00050010 0xb909f30006000000020001000f00050010 0x19709f50005000100060000000f00050010
0xb909f70006000000050001000f00050010 0x19709f90005000100020000000f00050010 0xb909fb0002000000050001000f00050010
0x35509fd0002000400060000000f00050010 0x28b0b710006000100040000001a00050010 0x2070b730004000000060001001a00050010
0x4070b730004000000060001001a00050010 0xb720b700ddf00000011 0x28d0b750002000400060001001a00050010
0x4070b750002000400060001001a00050010 0x3770b770006000100020004001a00050010 0x28d0b790005000400060001001a00050010
0x4070b790005000400060001001a00050010 0x2b70b7b0006000100050004001a00050010 0x4210b7b0006000100050004001a00050010
0x28d0b7d0005000400020001001a00050010 0x3190b7d0005000400020001001a00050010 0x2b70b7f0002000100050004001a00050010
0x3470b7f0002000100050004001a00050010 0x3770b810005000600020001001a00050010 0x2b70b830002000100050006001a00050010
0x3470b830002000100050006001a00050010 0x3770b850005000600020004001a00050010 0x4070b870002000400050006001a00050010
0x3f70b870002000400050006001a00050010 0x3470b870002000400050006001a00050010
0xb860b840b820b800b7e0b7c0b7a0b780b760b740de100000011 0xde004df00910030002e0089005f0052000f001a00030012
0xdde04d90091002f0089006100120009001a00030012 0x2cf0d030002000100060003002300050010
0xd020d000cfe0cfc0cfa0cf80cf60cf40cf20cf00e1f00000011 0xd70d050004000100030000002300050010
0x16d0d050004000100030000002300050010 0x2670d070003000000040001002300050010 0x3c70d070003000000040001002300050010
0xd70d090006000100030000002300050010 0x2210d090006000100030000002300050010 0x2670d0b0003000000060001002300050010
0x3f10d0b0003000000060001002300050010 0xd70d0d0006000100040000002300050010 0x2210d0d0006000100040000002300050010
0x41b0d0f0004000000060001002300050010 0x1150d110006000300040000002300050010 0x2210d110006000300040000002300050010
0x3c70d110006000300040000002300050010 0x41b0d130004000000060003002300050010 0x2670d150006000300040001002300050010
0x3c70d150006000300040001002300050010 0x41b0d170004000100060003002300050010
0xd160d140d120d100d0e0d0c0d0a0d080d060d040e2100000011 0x16d0d190004000500030000002300050010
0x3c90d190004000500030000002300050010 0x1c70d1b0003000000040005002300050010 0x2210d1d0006000500030000002300050010"

/-- Rows, chunk 12. -/
noncomputable def rowsA12 : List Nat := nats% "
0xc000e005500030002000700050003000200060009 0x7c0012003700050000000600050001000000060009
0x7a0014003900050000000600050001000000060009 0x380012007b00050000000600050001000000060009
0x44007e00040001000500020001000000060009 0x82003600040001000600050001000000060009
0x88006000050000000400030001000000060009 0x90003a00050001000700040001000000060009
0x4e008d00050001000700030002000100060009 0x5e009000050001000700040002000100060009
0x68007e00060000000500020001000000060009 0x6300030f4c00000015 0xf4d0f4f00000015 0x40f5100000015 0x20f5300000015
0x640f5300000015 0xf500f520f5400000015 0xf550006006100060000000600040002000100060009
0xf55005e000900060000000600040002000100060009 0x6005e0f4e00060000000600040002000100060009 0x6c0f5700000015
0x6d00050f5600000015 0x20f5900000015 0xf570f5b00000015 0xf560f580f5a00000015
0xfbd00ba00c903e7000f00070001001a00000006000f 0xba00ca0fb603e7000f00070001001a00000006000f
0xb800c80fc003e7000f00080001001a00000006000f 0x9c00b000cd0001000d00040000001e00000006000f
0xa200b800cf03e7000f00080001001f00000006000f 0xa000ba00d30001000f00070000002200000006000f
0xbc00d200a903e70010000b0001002200000006000f 0xb600d6106a0001000e000b0001002300000006000f 0x24106d00000015
0xde106f00000015 0x106c106e107000000015 0x2107300000015 0xe2107500000015 0x10721074107600000015 0x2107900000015
0xe4107b00000015 0x1078107a107c00000015 0xed002d108000000015 0x1081108300000015
0x107f00fa10820001000e000b0001001b00010006000f 0x126009600040001000000030004000d 0x13800d8011b00060002000000030004000d
0x11a014600060004000000030004000d 0x1280120013500050002000100030004000d 0x12a011e013700050002000100030004000d
0x17e124700000015 0x40124900000015 0x12461248124a00000015 0x3e124d00000015 0x17c124d00000015 0x17d003f124c00000015
0x40124f00000015 0x17e124f00000015 0x124d125100000015 0x124c124e125000000015 0x3e125300000015 0x186125500000015
0x12521254125600000015 0x1990041125800000015 0x1259125b00000015 0x42125d00000015 0x19e125f00000015
0x125c125e126000000015 0x42126300000015 0x1a0126500000015 0x12621264126600000015 0x8126900000015 0x184126b00000015
0x1268126a126c00000015 0x19001840189000e000c000b000100040005000e 0x1db000713e400000015 0x13e513e700000015
0x13e313e700000015 0x13e213e413e600000015 0x1f013e900000015 0x813eb00000015 0x13e813ea13ec00000015 0x613ef00000015
0x1f413ef00000015 0x1f5000713ee00000015 0x1f213f100000015 0x13ef13f300000015 0x13ee13f013f200000015
0x1f3000713f400000015 0x13f513f700000015 0x1e201dc01db000e000c000b000100050005000e
0x1e601e413e0000f000e000b000100050005000e 0x1e801e213e6000f000e000b000100050005000e
0x1e613e701e3000f000e000b000100050005000e 0x1e813e101e5000f000e000b000100050005000e
0x1e413e701e9000f000e000b000100050005000e 0x1e213e101e7000f000e000b000100050005000e
0x1f001e601d90011000f000b000100050005000e 0x1ee01d801e70011000f000b000100050005000e
0x1f401dc01e90013000f000c000100050005000e 0x248023a0122022d0013000f0008000300070005000e 0x5e15a500000015
0x22e15a700000015 0x22f006115a600000015 0x15a715a900000015 0x15a415a615a800000015 0x22f005f15aa00000015
0x15ab15ad00000015 0x15a9022c0174000900080007000400070005000e 0x6815af00000015 0x23615b100000015
0x15ae15b015b200000015 0x235006f15b400000015 0x15b515b700000015 0x245006f15b800000015 0x15b915bb00000015
0x2420240023c00110010000f000700070005000e 0x241007915bc00000015 0x15bd15bf00000015 0x7c15c100000015 0x23615c300000015
0x15c015c215c400000015 0x7c15c700000015 0x23c15c900000015 0x23d007b15c800000015 0x2d2173f00000015
0x173c173e174000000015 0x54174300000015 0x2da174500000015 0x17421744174600000015 0x2e6174900000015 0x54174b00000015
0x1748174a174c00000015 0x2e817230013000c000b0003000b0005000e 0x2e817290013000e000b0003000b0005000e 0xa174f00000015
0x2d8175100000015 0x174e1750175200000015 0x2d8175500000015 0xc175700000015 0x17541756175800000015 0xa175b00000015
0xc175d00000015 0x2dc175d00000015 0x175a175c175e00000015 0x16e9029a0187000d000b00090004000b0005000e 0x2da176100000015
0x64176300000015 0x17601762176400000015 0x2d90063176600000015 0x18a718ab00000015 0x18a618a818aa00000015
0x6218ad00000015 0x36018ad00000015 0x6418af00000015 0x36218af00000015 0x18ac18ae18b000000015 0x1e418b300000015
0x7018b500000015 0x18b218b418b600000015 0x1e218b900000015 0x1e3006f18b800000015 0x7018bb00000015 0x18b918bd00000015
0x18b818ba18bc00000015 0x661661023618bc000e000900070005000e0005000e 0x35618bf00000015 0x6618c100000015
0x355006718c000000015 0x18c118c300000015 0x18be18c018c200000015 0x6818c500000015 0x355006918c400000015
0x35618c700000015 0x18c518c900000015 0xf30029196200000015 0x1963196500000015 0x252010c00c1000700030002000000150005000e
0x33e01a6041d0014000d0004000000150005000e 0x41c036a01fb0014000e0005000000150005000e 0x8196700000015 0x6196900000015
0x19661968196a00000015 0x3e4196d00000015 0x8196f00000015 0x196c196e197000000015
0x36a031202ef000e000c000b000100150005000e 0x3a002f003e50011000f000b000100150005000e
0x3a0196b0369000f000e000c000100150005000e 0x197103a003690011000f000e000100150005000e 0x6a197300000015
0x3ce197500000015 0x19721974197600000015 0x197703a00250033f0010000f000d000700150005000e
0xf001a503e7000400010001001500150006000f 0xf201fd0001000500010001001500150006000f
0x36819640001000e00010001001500150006000f 0x20001a8041f00060005000000170004000d 0x3f4028802b500050004000100170004000d
0x20000f401a9000500040001000000170005000e 0x13505830002000100060005000300050010
0x5820580057e057c057a057805760574057205700d3700000011 0xd360443005d005900090006000300030012
0xd340445005c005a00590089000f000300030012 0x12105850002000400060001000300050010 0x13905850002000400060001000300050010
0x14705870006000100020004000300050010 0x12505890003000400060001000300050010 0x14105890003000400060001000300050010
0x147058b0006000100030004000300050010 0x125058d0003000400020001000300050010 0x12f058d0003000400020001000300050010
0x131058f0002000100030004000300050010 0x12505910003000600020001000300050010 0x12f05910003000600020001000300050010
0x13905930002000100030006000300050010 0x12d05930002000100030006000300050010 0x14705950003000600020004000300050010
0x13905970002000400030006000300050010 0x12d05970002000400030006000300050010
0x596059405920590058e058c058a0588058605840d3900000011 0x12d05990002000100030000000300050010
0x97059b0003000000020001000300050010 0xd9059b0003000000020001000300050010 0x143059d0006000100030000000300050010
0x1f307110002000400060001000500050010 0x1e307110002000400060001000500050010 0x1cf07130006000100020004000500050010
0x1c907130006000100020004000500050010 0x1e507130006000100020004000500050010 0x1d107150003000400060001000500050010
0x1f307150003000400060001000500050010 0x1ef07150003000400060001000500050010 0x1cf07170006000100030004000500050010
0x1cb07170006000100030004000500050010 0x1d107190003000400020001000500050010 0x1dd07190003000400020001000500050010
0x1db07190003000400020001000500050010 0x1cf071b0002000100030004000500050010 0x1cb071b0002000100030004000500050010
0x1e5071d0003000600020001000500050010 0x1db071d0003000600020001000500050010 0x1d7071f0002000100030006000500050010
0x1e3071f0002000100030006000500050010 0x1cb071f0002000100030006000500050010 0x1e507210003000600020004000500050010
0x1db07210003000600020004000500050010 0x1f307230002000400030006000500050010 0x1e307230002000400030006000500050010
0x1e907230002000400030006000500050010 0xb1086b0003000000060001000d00050010 0x1e1086d0006000100020000000d00050010
0x329086d0006000100020000000d00050010 0xb1086f0002000000060001000d00050010 0x2d508710002000400030000000d00050010
0x13508730003000000020004000d00050010 0x1e108750006000400030000000d00050010 0x33308750006000400030000000d00050010
0x13508770003000000060004000d00050010 0x1e108790006000400020000000d00050010 0x32908790006000400020000000d00050010
0x135087b0002000000060004000d00050010 0x1e1087d0006000300020000000d00050010 0x329087d0006000300020000000d00050010
0x2d5087f0002000000060003000d00050010 0x2d508810002000400030001000d00050010 0x32b08830003000100020004000d00050010
0x2c508850006000400030001000d00050010 0x32b08870003000100060004000d00050010 0x2c508890006000400020001000d00050010
0x309088b0002000100060004000d00050010 0x2c5088d0006000300020001000d00050010 0x2d5088f0002000100060003000d00050010
0x32b08910006000300020004000d00050010 0x2d508930002000400060003000d00050010 0x13d09ff0006000000020004000f00050010
0x1970a010005000400060000000f00050010 0x13d0a030006000000050004000f00050010 0x1970a050005000400020000000f00050010
0x13d0a070002000000050004000f00050010 0x1970a090005000600020000000f00050010 0x3550a0b0002000000050006000f00050010
0x3550a0d0002000400060001000f00050010 0x27b0a0f0006000100020004000f00050010 0x2a70a110005000400060001000f00050010
0x27b0a130006000100050004000f00050010 0x2a70a150005000400020001000f00050010 0x27b0a170002000100050004000f00050010
0x2a70a190005000600020001000f00050010 0x3550a1b0002000100050006000f00050010 0x3990a1d0005000600020004000f00050010
0x3550a1f0002000400050006000f00050010
0xa1e0a1c0a1a0a180a160a140a120a100a0e0a0c0a0a0a080a060a040a020a0009fe09fc09fa09f809f609f409f209f009ee09ec09ea09e809e609e40db100000011
0xdac04af00090030002e005200f0000f00030012 0xef0a210002000100030000000f00050010 0x2df0a230003000000020001000f00050010
0x1970a250005000100030000000f00050010 0x3950a270003000000050001000f00050010 0x1970a290005000100020000000f00050010
0x32b0a2b0002000000050001000f00050010 0xde004db0091002f0089005f0012000f001a00030012
0xdde04dd0091002f008800860061001a0009001a00030012 0x4d90091002f0087006100120001001a00030012
0xddc04e10090008e00310089005f0092005f001a00030012 0x4d9008f00310089005f001200df001a00030012
0x15d0b890004000500030000001b00050010 0x1b30b8b0003000000040005001b00050010 0x20b0b8d0006000500030000001b00050010
0x1b30b8f0003000000060005001b00050010 0x20b0b910006000500040000001b00050010 0x1b30b930004000000060005001b00050010
0x20b0b950006000300040000001b00050010 0x4090b970004000000060003001b00050010 0x4230b990006000300040005001b00050010
0x4090b9b0004000500060003001b00050010 0xb9a0b980b960b940b920b900b8e0b8c0b8a0b880de300000011
0xde204e3002d007d002f0033000300390042003b001b00030012 0x3af0b9d0002000400030000001b00050010
0xfb0b9f0003000000020004001b00050010 0x3af0ba10005000400030000001b00050010 0x1b30ba30003000000050004001b00050010
0x3490ba50005000400020000001b00050010 0x1b30ba70002000000050004001b00050010 0x3490ba90005000300020000001b00050010
0x1b30bab0002000000050003001b00050010 0x1c70d1f0003000000060005002300050010 0x2210d210006000500040000002300050010
0x1c70d230004000000060005002300050010 0x2210d250006000300040000002300050010 0x3c90d270004000000060003002300050010
0x41b0d270004000000060003002300050010 0x42f0d290006000300040005002300050010 0x3c90d2b0004000500060003002300050010
0x41b0d2b0004000500060003002300050010 0xd2a0d280d260d240d220d200d1e0d1c0d1a0d180e2300000011
0xe1e052b00740072006f007d008300680059002300030012 0xe20052900740072006f007d008300680019002300030012
0xe1c052b00740072006f007b008300680033002300030012 0xe1e05230073006f007d008300600059002300030012
0xe2005210073006f007d008300600019002300030012 0xe2205270073006f007c007a00830062003b002300030012
0xe2205230073006f007b00830060003b002300030012 0x43a000103e7000300000003000000060014
0x43c000103e7000300400043000000060014 0x43e000203e7000400800083000000060014
0x50029044000400001000e00c000c3000000060014 0x442000103e7000000000009000300060014
0x190444000803e7000500800089000300060014 0x3c003a0446008103e7000000a000a9000300060014
0x448000203e7000000000006000400060014"

/-- Rows, chunk 13. -/
noncomputable def rowsA13 : List Nat := nats% "
0x90007800030001000700040001000000060009 0x90007700030001000700040001000000060009
0x92007900040003000700040003000000060009 0x76009200040003000700040003000000060009
0x30009000040003000700050004000100060009 0x4a009500040003000700050004000300060009
0x7e004000030001000500020001000000060009 0x28000600040003000600030002000000060009
0x6002700040003000600030002000000060009 0x82007400040003000600050003000000060009
0x1e008200030002000600050004000000060009 0x200300e7a00040003000600030002000100060009 0x100f5d00000015 0x20f5f00000015
0xf5c0f5e0f6000000015 0x40f6300000015 0x100f6500000015 0xf620f640f6600000015 0xe007200030002000600050004000300060009
0x2b000b0f6800000015 0xf690f6b00000015 0x2c0f6d00000015 0xc0f6f00000015 0xf6c0f6e0f7000000015
0xf71008a000f00030002000700030002000100060009 0x13c0122012700040003000100030004000d
0x13a0140012f00060003000200030004000d 0x13a0130014700060004000200030004000d 0x11a108500000015 0x26108700000015
0x10841086108800000015 0x12e108b00000015 0x26108d00000015 0x108a108c108e00000015 0x12c109100000015
0x12d0029109000000015 0x26109300000015 0x1091109500000015 0x10901092109400000015 0x13a109700000015 0x20109900000015
0x1390021109800000015 0x1099109b00000015 0x10961098109a00000015 0x139001f109c00000015 0x109d109f00000015
0x13610a100000015 0x137002910a000000015 0x2610a300000015 0x10a110a500000015 0x18a01840193000e000c000b000100040005000e
0x196126d0193000f000e000b000100040005000e 0x19a019001a100130011000e000100040005000e 0x17a126f00000015 0x4c127100000015
0x126e1270127200000015 0x178127500000015 0x4c127700000015 0x12741276127800000015 0x176127b00000015 0x4e127d00000015
0x127a127c127e00000015 0x50128100000015 0x176128300000015 0x12801282128400000015 0x17d004d128600000015
0x1287128900000015 0x197004d128a00000015 0x128b128d00000015 0x193004f128e00000015 0x128f129100000015 0x190129300000015
0x50129500000015 0x12921294129600000015 0x1970051129800000015 0x1e601dc01f30013000f000c000100050005000e
0x13ed01e801e50011000f000e000100050005000e 0x13f301e801e50013000f000e000100050005000e
0x1e801e213f60013000f000e000100050005000e 0x1e601e413f20013000f000e000100050005000e
0x1f401e401f100130011000e000100050005000e 0x4813f900000015 0x1da13fb00000015 0x13f813fa13fc00000015 0x6413ff00000015
0x11a13ff00000015 0x62140100000015 0x11c140100000015 0x13fe1400140200000015 0x11a140500000015 0x68140700000015
0x14041406140800000015 0x1e6140b00000015 0x4c140d00000015 0x1e8140d00000015 0x140a140c140e00000015
0x1cb0053141000000015 0x1411141300000015 0x1ea141500000015 0x4c141700000015 0x15c915cb00000015 0x15c615c815ca00000015
0xfe30250022d0001000800000000001500070006000f 0x11010250022d0001000800030000001500070006000f
0x10710250023503e7000d00010001001500070006000f 0x1317023602510001000e00050001001500070006000f
0x238025013160001000e00050001001500070006000f 0x2361545025500010013000e0001001700070006000f
0x127f0230025703e7000900040000001900070006000f 0x174025a104a03e7000400000000001a00070006000f
0x174025a15ac03e7000900040000001a00070006000f 0x176025815a803e7000900040000001a00070006000f
0x22c025803e7000800070001001a00070006000f 0x2e023c025903e7000f00070001001a00070006000f
0x12d101ca025d03e7000500040000001e00070006000f 0x1760232025f0001000d00040000001e00070006000f
0x174024c025d03e7001400040000001e00070006000f 0x150515b3025f03e7000e00050000001e00070006000f
0x236025c15b60001000e000d0000001e00070006000f 0x234025e024d00010014000d0000001e00070006000f
0x24e025e023300010014000d0000001e00070006000f 0x157f025c0001000900070001001e00070006000f
0x1585025c0001001000070001001e00070006000f 0x22c026200790001000800070000002200070006000f
0x22e0266007d03e7000900070000002300070006000f 0x1767176900000015 0x68176b00000015 0x2da176b00000015 0x66176d00000015
0x2d8176d00000015 0x176a176c176e00000015 0x2e6171d029a15320013000e00090005000b0005000e
0x2e602d802c201db0013000e000a0005000b0005000e 0x2da177100000015 0x2db006b177000000015 0x6c177300000015
0x1771177500000015 0x17701772177400000015 0x2df006b177600000015 0x1777177900000015 0x2d4177b00000015 0x70177d00000015
0x177a177c177e00000015 0x2df006f178000000015 0x1781178300000015 0x2dc001c02d9000f000e000b0007000b0005000e
0x2da001c02df000f000e000b0007000b0005000e 0x2de001a02db000f000e000b0008000b0005000e
0x2d8001a02dd000f000e000b0008000b0005000e 0x2da02d30014000e000c000b000b0005000e 0x18c418c618c800000015
0x35818cb00000015 0x6618cd00000015 0x35b006718cc00000015 0x18cd18cf00000015 0x18ca18cc18ce00000015 0x6818d100000015
0x36018d300000015 0x361006718d200000015 0x18d318d500000015 0x18d018d218d400000015 0x6818d700000015 0x36018d700000015
0x6618d900000015 0x36218d900000015 0x18d618d818da00000015 0x18db168515a315180013000900070005000e0005000e
0x6415911895186a000f000e00070005000e0005000e 0x62158b189b186e000f000e00070005000e0005000e
0x1875004c023801e50013000e00070005000e0005000e 0x1875004c01e202370013000e00070005000e0005000e
0x1875023801e2004b0013000e00070005000e0005000e 0x4a023601e418740013000e00070005000e0005000e
0x360005002a215380013000e00090005000e0005000e 0x362004e153902a30013000e00090005000e0005000e 0x3170029197800000015
0x1979197b00000015 0x200197d00000015 0x4197f00000015 0x197c197e198000000015 0x198101a8036f000e00050004000000170005000e
0x41e01fe036f0014000e0005000000170005000e 0x42198300000015 0x150198500000015 0x19821984198600000015
0x28601a8198701ff000800050004000300170005000e 0x36c198900000015 0x10198b00000015 0x1988198a198c00000015
0x3160200015003a7000f000c0005000300170005000e 0x36f0055198e00000015 0x198f199100000015
0x198d02f204010013000e000b000300170005000e 0x3fe03d20200199000130010000e000500170005000e
0x3d203a6025402f30010000f000b000700170005000e 0x15002870001000800030000001700170006000f
0x36e197a0001000e000c0001001700170006000f 0x31403a50001000f000c0001001700170006000f
0x3a603ff00010013000f0001001700170006000f 0x2b4043200c503e7000900000000001a00170006000f
0x97059f0003000000060001000300050010 0x11b059f0003000000060001000300050010 0x13b05a10006000100020000000300050010
0x9705a30002000000060001000300050010 0x11b05a30002000000060001000300050010 0x13b05a50006000300020000000300050010
0x12d05a70002000000060003000300050010 0x13b05a90006000300020001000300050010 0x12d05ab0002000100060003000300050010
0x5aa05a805a605a405a205a0059e059c059a05980d3b00000011 0xd3a0447005c005a0058005600a900a6000300030012
0xd3a0445005c005a0057008900a6000300030012 0xd380443005b0057000900af000300030012 0xd3a0443005b0057000900a6000300030012
0x17b05ad0002000400060001000400050010 0x19f05ad0002000400060001000400050010 0x19305af0006000100020004000400050010
0x17b05b10005000400060001000400050010 0x19f05b10005000400060001000400050010 0x17d05b30006000100050004000400050010
0x1a305b30006000100050004000400050010 0x17b05b50005000400020001000400050010 0x18b05b50005000400020001000400050010
0x17d05b70002000100050004000400050010 0x18d05b70002000100050004000400050010
0x7220720071e071c071a071807160714071207100d5b00000011 0x1e507250003000600040002000500050010
0x1db07250003000600040002000500050010 0x1f507250003000600040002000500050010 0x1e707250003000600040002000500050010
0x1e307270004000200030006000500050010 0x1f307270004000200030006000500050010 0x1d907270004000200030006000500050010
0x1e907270004000200030006000500050010 0x72607240d5d00000011 0x1e907290002000400030000000500050010
0x1d907290002000400030000000500050010 0xdd072b0003000000020004000500050010 0x1db072b0003000000020004000500050010
0x1e9072d0006000400030000000500050010 0x1f1072d0006000400030000000500050010 0x72f0003000000060004000500050010
0x1dd07310006000400020000000500050010 0x1e507310006000400020000000500050010 0x7330002000000060004000500050010
0x1db07350006000300020000000500050010 0x1e507350006000300020000000500050010 0x7370002000000060003000500050010
0x1db07390006000300020004000500050010 0x1e507390006000300020004000500050010
0x8920890088e088c088a08880886088408820880087e087c087a08780876087408720870086e086c086a08680866086408620860085e085c085a08580d8f00000011
0xd8a048f006d000b0025008400cc000d00030012 0xd8c048f006d000b002500840048000d00030012
0xd8a0491006d000b00240022008500cc000d00030012 0xd8e0491006d000b0024002200850049000d00030012
0xd8e048f006d000b002300840049000d00030012 0x3370895000400060001000d00040010 0x1e108970006000100000004000d00050010
0x33708990005000400060001000d00050010 0x29f089b0006000100050004000d00050010 0x337089d0003000400060001000d00050010
0x233089f0006000100030004000d00050010 0x13708a10005000400000001000d00050010 0x29f08a3000100050004000d00040010
0x13708a50003000400000001000d00050010 0x23308a7000100030004000d00040010 0x33508a90003000400050001000d00050010
0x23308ab0005000100030004000d00050010 0x1e108ad0005000600000001000d00050010 0x29f08af000100050006000d00040010
0x1e108b10003000600000001000d00050010 0x23308b3000100030006000d00040010 0x32f08b50003000600050001000d00050010
0x23308b70005000100030006000d00050010 0x32f08b90003000000050001000d00050010 0x1970a2d0005000300020000000f00050010
0x32b0a2f0002000000050003000f00050010 0x2df0a310005000300020001000f00050010 0x32b0a330002000100050003000f00050010
0xa320a300a2e0a2c0a2a0a280a260a240a220a200db300000011 0xdb204af00090030002e005200a2000f00030012
0xdb004ad0009002f005000f2000f00030012 0xdb204ad0009002f005000a2000f00030012 0x1e70a35000400060001000f00040010
0x27b0a370006000100000004000f00050010 0x39d0a370006000100000004000f00050010 0x39f0a390005000400060001000f00050010
0x27b0a3b0006000100050004000f00050010 0x39d0a3b0006000100050004000f00050010 0x1970a3d0005000400000001000f00050010
0x27b0a3f000100050004000f00040010 0x13d0a3f000100050004000f00040010 0x1970a410005000600000001000f00050010
0x1e70a43000100050006000f00040010 0x1970a450005000600000004000f00050010 0x1e70a47000400050006000f00040010
0xa460a440a420a400a3e0a3c0a3a0a380a360a340db500000011 0x23d0a490003000500010000000f00050010
0x2a50a4b0001000000030005000f00050010 0x1970a4d0002000500010000000f00050010 0x3490bad0005000300020004001b00050010
0x3af0baf0002000400050003001b00050010 0xbae0bac0baa0ba80ba60ba40ba20ba00b9e0b9c0de500000011
0xde404e3002d007b00310033000500370042004c001b00030012 0x37d0bb10006000500020000001c00050010
0x1b50bb30002000000060005001c00050010 0xbb20bb00de700000011 0xde604e5002d0091008d003d008200fb001c00030012
0x40b0bb50002000400060000001c00050010 0x37d0bb70006000000020004001c00050010 0x40b0bb90005000400060000001c00050010
0x1b50bbb0006000000050004001c00050010 0x31b0bbd0005000400020000001c00050010 0x1b50bbf0002000000050004001c00050010
0x37d0bc10005000600020000001c00050010 0x20d0bc30002000000050006001c00050010 0x37d0bc50005000600020004001c00050010
0x40b0bc70002000400050006001c00050010 0xbc60bc40bc20bc00bbe0bbc0bba0bb80bb60bb40de900000011
0xde804eb002d0091008c008a003d008a00f3001c00030012 0xde804e5002d0091008b003d008200f3001c00030012
0x15f0bc90005000400030000001c00050010 0x1b70bc90005000400030000001c00050010 0x3b10bcb0003000000050004001c00050010
0xbca0bc80deb00000011 0x44a000203e7000000100016000400060014 0x37044c000203e7000000000046000400060014
0x44e000403e7000100400046000400060014 0x450000403e700010000000c000500060014 0x4520004000100010008000c000500060014
0x9045400100001000f0000001c000500060014 0x70456001003e7000f0008001c000500060014 0x458000803e700030010001c000500060014
0x45a0004000100040008002c000500060014 0x45c000403e700040020002c000500060014
0x6f001b045e00040001000e0030003c000500060014 0x9045e00100001000f0030003c000500060014
0x80006045e00140001000f0030003c000500060014 0xf0460008003e7000b0000008c000500060014
0x4620004000100010008008c000500060014 0x464000403e700010080008c000500060014 0x70466001003e7000f0008009c000500060014
0xf0468008003e7000b0010009c000500060014 0x46a001003e7000800000030000700060014 0x46c00200001000900300034000700060014
0x46e00100001000800300038000700060014 0x47000010001000000000011000800060014 0x472001003e7000700800091000800060014
0x47400020001000000000022000900060014 0x4760002000100000008002a000900060014"

/-- Packed rows of core A, in chunks. -/
noncomputable def rowsA : List (List Nat) := [rowsA0, rowsA1, rowsA2, rowsA3, rowsA4, rowsA5, rowsA6, rowsA7, rowsA8, rowsA9, rowsA10, rowsA11, rowsA12,
  rowsA13]

end Minimality.H21.SAT
