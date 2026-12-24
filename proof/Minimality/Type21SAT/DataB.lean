-- Generated; do not edit by hand.
module

public meta import Minimality.SAT.Data
public import MathlibSubset
public import Minimality.Type21SAT.Shape

@[expose] public section

/-!
Core B of type 21: untrusted data, every row is checked in Lean.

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
def namesB0 : List V := prefix_terms% V V "
kv 2 4 14 fv 1 2 6 ng fv 1 2 6 fv 2 3 4 ng fv 2 3 4 fv 3 2 5 ng fv 3 2 5 kv 2 5 13 ng kv 2 5 13 fv 3 2 3 ng fv 3 2 3
kv 6 11 19 ng kv 6 11 19 fv 6 0 5 ng fv 6 0 5 fv 7 0 6 ng fv 7 0 6 fv 4 2 6 ng fv 4 2 6 fv 7 4 6 ng fv 7 4 6 fv 0 2 3
ng fv 0 2 3 fv 0 2 5 ng fv 0 2 5 fv 0 2 6 ng fv 0 2 6 fv 0 3 5 ng fv 0 3 5 fv 1 2 3 ng fv 1 2 3 fv 1 3 4 ng fv 1 3 4
fv 1 4 6 ng fv 1 4 6 fv 7 0 1 ng fv 7 0 1 fv 2 1 3 ng fv 2 1 3 fv 2 1 4 ng fv 2 1 4 fv 4 0 2 ng fv 4 0 2 fv 3 1 2 ng
fv 3 1 2 fv 3 1 3 ng fv 3 1 3 fv 3 1 5 ng fv 3 1 5 fv 3 3 5 ng fv 3 3 5 fv 5 0 4 ng fv 5 0 4 fv 7 0 4 ng fv 7 0 4 fv 4
0 5 ng fv 4 0 5 lv 1 2 3 0 6 ng lv 1 2 3 0 6 fv 4 0 6 ng fv 4 0 6 fv 5 0 6 ng fv 5 0 6 fv 4 2 5 ng fv 4 2 5 fv 5 2 6
ng fv 5 2 6 fv 7 1 4 ng fv 7 1 4 nv 0 2 5 nv 0 5 6 ng nv 1 3 4 nv 1 3 7 ng nv 1 3 7 ng nv 1 4 7 nv 3 4 7 ng nv 3 4 7
tp 0 3 tp 0 4 tp 0 5 tp 0 7 tq 0 7 tp 0 11 tq 0 11 tp 0 13 tp 0 14 tq 0 14 tp 0 19 tp 0 21 tq 0 21 tp 1 3 tp 1 4 tq 1
4 tp 1 5 tp 1 8 tp 1 9 tq 1 9 tp 1 11 tq 1 11 tq 1 14 tq 1 15 tq 1 18 tp 1 21 tq 1 22 tp 1 25 tp 1 26 tq 1 31 tp 2 4
tp 2 5 tq 2 5 tp 2 11 tq 2 11 tp 2 13 tq 2 13 tq 2 14 tp 2 25 tq 2 31 tp 3 4 tq 3 4 tp 3 5 tq 3 5 tq 3 9 tp 3 11 tq 3
11 tp 3 12 tq 3 13 tp 3 14 tq 3 14 tp 3 15 tq 3 15 tp 3 16 tq 3 17 tp 3 19 tq 3 19 tp 3 20 tp 3 21 tq 3 21 tp 3 25 tq
3 28 tp 3 31 tq 3 31 tp 4 5 tq 4 5 tp 4 7 tq 4 7 tp 4 8 tq 4 8 tp 4 9 tp 4 11 tq 4 11 tq 4 12 tp 4 13 tq 4 13 tp 4 14
tq 4 14 tq 4 15 tp 4 16 tq 4 17 tp 4 19 tq 4 19 tp 4 20 tp 4 21 tq 4 21 tp 4 25 tq 4 25 tq 4 28 tq 4 30 tq 4 31 tp 4
34 tp 5 7 tq 5 7 tp 5 8 tq 5 8 tp 5 9 tq 5 9 tp 5 11 tq 5 11 tp 5 12 tq 5 12 tp 5 13 tq 5 13 tp 5 14 tq 5 14 tp 5 15
tq 5 15 tp 5 16 tq 5 16 tp 5 17 tp 5 18 tq 5 18 tp 5 19 tq 5 19 tp 5 20 tp 5 21 tq 5 21 tp 5 22 tq 5 22 tp 5 25 tp 5
26 tp 5 28"

/-- Names, chunk 1. -/
def namesB1 : List V := prefix_terms% V V "
tp 5 29 tp 5 31 tq 5 31 tq 5 34 tp 6 8 tp 6 11 tq 6 14 tp 6 21 tp 7 8 tp 7 9 tp 7 10 tp 7 11 tq 7 11 tp 7 13 tq 7 13
tp 7 14 tq 7 14 tq 7 15 tp 7 19 tp 7 20 tq 7 20 tp 7 21 tq 7 22 tp 7 26 tq 7 28 tq 7 30 tp 8 11 tq 8 11 tp 8 14 tq 8
14 tp 8 16 tq 8 19 tp 8 20 tp 8 21 tp 8 30 tq 9 11 tp 9 14 tq 9 14 tp 9 16 tq 9 16 tp 9 22 tq 9 30 tp 10 11 tp 10 14
tp 10 21 tp 11 12 tp 11 13 tq 11 13 tp 11 14 tq 11 14 tp 11 15 tq 11 15 tq 11 16 tq 11 17 tq 11 18 tp 11 19 tq 11 19
tp 11 20 tq 11 20 tp 11 21 tq 11 21 tp 11 22 tq 11 22 tp 11 25 tq 11 25 tq 11 28 tq 11 29 tq 11 30 tp 11 31 tq 11 31
tp 12 14 tq 12 19 tq 12 22 tp 12 25 tq 12 30 tp 12 31 tp 13 14 tq 13 14 tp 13 15 tq 13 15 tp 13 16 tq 13 20 tq 13 21
tp 13 22 tq 13 25 tp 13 28 tq 13 28 tq 13 30 tp 14 15 tp 14 16 tq 14 16 tp 14 17 tp 14 18 tq 14 18 tp 14 19 tq 14 19
tp 14 20 tp 14 21 tq 14 21 tp 14 22 tq 14 22 tp 14 25 tq 14 25 tq 14 26 tp 14 29 tq 14 29 tp 14 30 tq 14 30 tp 14 31
tq 14 31 tp 15 19 tq 15 19 tp 15 20 tq 15 21 tp 15 25 tp 15 28 tq 15 29 tp 15 31 tq 15 34 tq 16 20 tq 16 21 tq 16 22
tp 16 25 tq 16 25 tp 16 30 tp 16 31 tp 17 18 tp 17 22 tp 17 25 tq 17 25 tp 17 31 tq 18 25 tp 19 21 tq 19 21 tp 19 22
tp 19 25 tq 19 25 tp 19 28 tp 19 29 tp 19 30 tp 19 31 tq 19 31 tp 19 33 tq 20 22 tp 20 25 tp 20 28 tp 20 30 tp 20 31
tq 20 34 tq 28 30 tpv 3 137 128 tpv 3 169 160 tpv 4 6 0 tpv 4 22 16 tpv 5 140 8 tpv 5 140 128 tpv 5 156 8 tpv 5 156
144 tpv 5 156 24 tpv 5 156 128 tpv 7 48 0 tpv 7 52 48 tpv 8 17 0 tpv 8 21 4 tpv 11 200 192 tpv 11 200 128 tpv 11 202 8
tpv 11 202 192 tpv 11 202 72 tpv 13 140 8 tpv 13 140 128 tpv 14 68 0 tpv 14 68 64 tpv 14 69 68 tpv 14 70 0 tpv 14 70
68 tpv 14 70 64 tpv 14 84 0 tpv 14 84 80 tpv 14 84 16 tpv 14 86 80 tpv 14 100 32 tpv 15 80 0 tpv 15 82 80 tpv 21 5 0
tpv 21 5 4 tpv 21 21 4 tpv 22 33 32 tpv 25 138 8 tpv 25 138 128 tpv 25 202 72 tpv 26 18 16 tpv 28 138 8 tpv 28 138 128
tpv 29 20 0 tpv 30 36 0 tpv 30 36 32 tpv 31 152 144 tpv 31 152 128 tpv 34 152 128"

/-- Names, chunk 2. -/
def namesB2 : List V := prefix_terms% V V "
yv 3 1 6 4 2 yv 3 4 2 1 6 yv 3 1 6 4 5 yv 3 4 5 1 6 yv 3 1 2 4 5 yv 3 4 5 1 2 yv 3 1 2 6 5 yv 3 6 5 1 2 yv 3 4 2 6 5
yv 3 6 5 4 2 yv 3 0 3 1 2 yv 3 1 2 0 3 yv 3 0 3 1 6 yv 3 1 6 0 3 yv 3 0 2 1 6 yv 3 1 6 0 2 yv 3 0 2 3 6 yv 3 3 6 0 2
yv 3 1 2 3 6 yv 3 3 6 1 2 yv 4 1 6 4 2 yv 4 4 2 1 6 yv 4 1 6 4 5 yv 4 4 5 1 6 yv 4 1 2 4 5 yv 4 4 5 1 2 yv 4 1 2 6 5
yv 4 6 5 1 2 yv 4 4 2 6 5 yv 4 6 5 4 2 yv 4 0 4 1 6 yv 4 1 6 0 4 yv 4 0 3 1 4 yv 4 1 4 0 3 yv 4 0 3 1 6 yv 4 1 6 0 3
yv 4 0 4 1 6 yv 4 1 6 0 4 yv 4 0 4 3 6 yv 4 3 6 0 4 yv 4 1 4 3 6 yv 4 3 6 1 4 yv 4 1 3 4 2 yv 4 4 2 1 3 yv 4 1 3 4 5
yv 4 4 5 1 3 yv 4 1 2 4 5 yv 4 4 5 1 2 yv 4 1 2 3 5 yv 4 3 5 1 2 yv 4 4 2 3 5 yv 4 3 5 4 2 yv 4 1 2 5 3 yv 4 5 3 1 2
yv 4 0 3 1 2 yv 4 1 2 0 3 yv 4 0 3 1 6 yv 4 1 6 0 3 yv 4 0 2 1 6 yv 4 1 6 0 2 yv 4 0 2 3 6 yv 4 3 6 0 2 yv 4 1 2 3 6
yv 4 3 6 1 2 yv 5 1 6 4 2 yv 5 4 2 1 6 yv 5 1 6 4 5 yv 5 4 5 1 6 yv 5 1 6 4 3 yv 5 4 3 1 6 yv 5 1 2 4 5 yv 5 4 5 1 2
yv 5 1 2 4 3 yv 5 4 3 1 2 yv 5 1 5 4 3 yv 5 4 3 1 5 yv 5 1 2 6 5 yv 5 6 5 1 2 yv 5 1 2 6 3 yv 5 6 3 1 2 yv 5 1 5 6 3
yv 5 6 3 1 5 yv 5 1 5 2 3 yv 5 2 3 1 5 yv 5 4 2 6 5 yv 5 6 5 4 2 yv 5 4 2 6 3 yv 5 6 3 4 2 yv 5 4 5 6 3 yv 5 6 3 4 5
yv 5 4 5 2 3 yv 5 2 3 4 5 yv 5 6 5 2 3 yv 5 2 3 6 5 yv 5 2 4 6 3 yv 5 6 3 2 4 yv 5 2 4 6 5 yv 5 6 5 2 4 yv 5 2 3 6 5
yv 5 6 5 2 3 yv 5 2 3 4 5 yv 5 4 5 2 3 yv 5 6 3 4 5 yv 5 4 5 6 3 yv 5 0 3 5 4 yv 5 5 4 0 3 yv 5 0 3 5 6 yv 5 5 6 0 3
yv 5 0 4 5 6 yv 5 5 6 0 4 yv 5 0 4 3 6 yv 5 3 6 0 4 yv 5 5 4 3 6 yv 5 3 6 5 4 yv 5 0 1 4 3 yv 5 4 3 0 1 yv 5 0 1 4 2
yv 5 4 2 0 1 yv 5 0 1 4 6 yv 5 4 6 0 1 yv 5 0 3 4 2 yv 5 4 2 0 3 yv 5 0 3 4 6 yv 5 4 6 0 3 yv 5 0 2 4 6 yv 5 4 6 0 2
yv 5 0 3 1 2 yv 5 1 2 0 3 yv 5 0 3 1 6 yv 5 1 6 0 3 yv 5 0 2 1 6 yv 5 1 6 0 2 yv 5 0 2 3 6 yv 5 3 6 0 2 yv 5 4 3 1 2
yv 5 1 2 4 3 yv 5 4 3 1 6 yv 5 1 6 4 3 yv 5 4 2 1 6 yv 5 1 6 4 2 yv 5 4 2 3 6 yv 5 3 6 4 2 yv 5 1 2 3 6 yv 5 3 6 1 2
yv 5 0 3 4 2 yv 5 4 2 0 3 yv 5 0 3 4 6 yv 5 4 6 0 3 yv 5 0 2 4 6 yv 5 4 6 0 2 yv 5 0 2 3 6 yv 5 3 6 0 2 yv 5 4 2 3 6
yv 5 3 6 4 2 yv 5 0 3 4 2 yv 5 4 2 0 3 yv 5 0 3 4 5 yv 5 4 5 0 3 yv 5 0 2 4 5 yv 5 4 5 0 2 yv 5 0 2 3 5 yv 5 3 5 0 2
yv 5 4 2 3 5 yv 5 3 5 4 2 yv 7 1 6 4 0 yv 7 4 0 1 6 yv 7 1 6 4 5 yv 7 4 5 1 6 yv 7 1 0 4 5 yv 7 4 5 1 0 yv 7 1 0 6 5
yv 7 6 5 1 0 yv 7 4 0 6 5 yv 7 6 5 4 0 yv 7 1 6 4 2 yv 7 4 2 1 6 yv 7 1 6 4 5 yv 7 4 5 1 6 yv 7 1 2 4 5 yv 7 4 5 1 2
yv 7 1 2 6 5 yv 7 6 5 1 2 yv 7 4 2 6 5 yv 7 6 5 4 2 yv 8 0 3 1 2 yv 8 1 2 0 3 yv 8 0 3 1 6 yv 8 1 6 0 3 yv 8 0 2 1 6
yv 8 1 6 0 2 yv 8 0 2 3 6 yv 8 3 6 0 2 yv 8 1 2 3 6 yv 8 3 6 1 2 yv 11 0 3 5 4 yv 11 5 4 0 3 yv 11 0 3 5 6 yv 11 5 6 0
3 yv 11 0 4 5 6 yv 11 5 6 0 4"

/-- Names, chunk 3. -/
def namesB3 : List V := prefix_terms% V V "
yv 11 0 4 3 6 yv 11 3 6 0 4 yv 11 5 4 3 6 yv 11 3 6 5 4 yv 11 0 3 5 2 yv 11 5 2 0 3 yv 11 0 3 5 6 yv 11 5 6 0 3 yv 11
0 2 5 6 yv 11 5 6 0 2 yv 11 0 2 3 6 yv 11 3 6 0 2 yv 11 5 2 3 6 yv 11 3 6 5 2 yv 11 0 5 1 3 yv 11 1 3 0 5 yv 11 0 5 1
4 yv 11 1 4 0 5 yv 11 0 5 1 6 yv 11 1 6 0 5 yv 11 0 3 1 4 yv 11 1 4 0 3 yv 11 0 3 1 6 yv 11 1 6 0 3 yv 11 0 4 1 6 yv
11 1 6 0 4 yv 11 0 3 5 4 yv 11 5 4 0 3 yv 11 0 3 5 6 yv 11 5 6 0 3 yv 11 0 4 5 6 yv 11 5 6 0 4 yv 11 0 4 3 6 yv 11 3 6
0 4 yv 11 1 3 5 4 yv 11 5 4 1 3 yv 11 1 3 5 6 yv 11 5 6 1 3 yv 11 1 4 5 6 yv 11 5 6 1 4 yv 11 1 4 3 6 yv 11 3 6 1 4 yv
11 5 4 3 6 yv 11 3 6 5 4 yv 11 0 3 4 2 yv 11 4 2 0 3 yv 11 0 3 4 5 yv 11 4 5 0 3 yv 11 0 2 4 5 yv 11 4 5 0 2 yv 11 0 2
3 5 yv 11 3 5 0 2 yv 11 4 2 3 5 yv 11 3 5 4 2 yv 11 0 6 4 2 yv 11 4 2 0 6 yv 11 0 6 4 5 yv 11 4 5 0 6 yv 11 0 2 4 5 yv
11 4 5 0 2 yv 11 0 2 6 5 yv 11 6 5 0 2 yv 11 4 2 6 5 yv 11 6 5 4 2 yv 11 0 5 1 2 yv 11 1 2 0 5 yv 11 0 5 1 6 yv 11 1 6
0 5 yv 11 0 5 1 4 yv 11 1 4 0 5 yv 11 0 2 1 6 yv 11 1 6 0 2 yv 11 0 2 1 4 yv 11 1 4 0 2 yv 11 0 6 1 4 yv 11 1 4 0 6 yv
11 0 2 5 6 yv 11 5 6 0 2 yv 11 0 2 5 4 yv 11 5 4 0 2 yv 11 0 6 5 4 yv 11 5 4 0 6 yv 11 0 6 2 4 yv 11 2 4 0 6 yv 11 1 2
5 6 yv 11 5 6 1 2 yv 11 1 2 5 4 yv 11 5 4 1 2 yv 11 1 6 5 4 yv 11 5 4 1 6 yv 11 1 6 2 4 yv 11 2 4 1 6 yv 11 5 6 2 4 yv
11 2 4 5 6 yv 13 0 3 5 4 yv 13 5 4 0 3 yv 13 0 3 5 6 yv 13 5 6 0 3 yv 13 0 4 5 6 yv 13 5 6 0 4 yv 13 0 4 3 6 yv 13 3 6
0 4 yv 13 5 4 3 6 yv 13 3 6 5 4 yv 13 0 3 4 2 yv 13 4 2 0 3 yv 13 0 3 4 5 yv 13 4 5 0 3 yv 13 0 2 4 5 yv 13 4 5 0 2 yv
13 0 2 3 5 yv 13 3 5 0 2 yv 13 4 2 3 5 yv 13 3 5 4 2 yv 14 1 2 5 3 yv 14 5 3 1 2 yv 14 0 3 1 4 yv 14 1 4 0 3 yv 14 0 3
1 6 yv 14 1 6 0 3 yv 14 0 4 1 6 yv 14 1 6 0 4 yv 14 0 4 3 6 yv 14 3 6 0 4 yv 14 1 4 3 6 yv 14 3 6 1 4 yv 14 0 3 1 2 yv
14 1 2 0 3 yv 14 0 3 1 6 yv 14 1 6 0 3 yv 14 0 2 1 6 yv 14 1 6 0 2 yv 14 0 2 3 6 yv 14 3 6 0 2 yv 14 1 2 3 6 yv 14 3 6
1 2 yv 14 0 3 1 2 yv 14 1 2 0 3 yv 14 0 3 1 5 yv 14 1 5 0 3 yv 14 0 2 1 5 yv 14 1 5 0 2 yv 14 0 2 3 5 yv 14 3 5 0 2 yv
14 1 2 3 5 yv 14 3 5 1 2 yv 14 1 6 4 0 yv 14 4 0 1 6 yv 14 1 6 4 5 yv 14 4 5 1 6 yv 14 1 0 4 5 yv 14 4 5 1 0 yv 14 1 0
6 5 yv 14 6 5 1 0 yv 14 4 0 6 5 yv 14 6 5 4 0 yv 14 1 6 4 2 yv 14 4 2 1 6 yv 14 1 6 4 5 yv 14 4 5 1 6 yv 14 1 2 4 5 yv
14 4 5 1 2 yv 14 1 2 6 5 yv 14 6 5 1 2 yv 14 4 2 6 5 yv 14 6 5 4 2 yv 14 1 3 4 2 yv 14 4 2 1 3 yv 14 1 3 4 5 yv 14 4 5
1 3 yv 14 1 2 4 5 yv 14 4 5 1 2 yv 14 1 2 3 5 yv 14 3 5 1 2 yv 14 4 2 3 5 yv 14 3 5 4 2 yv 14 0 4 1 6 yv 14 1 6 0 4 yv
15 1 2 5 3 yv 15 5 3 1 2 yv 15 1 6 4 0 yv 15 4 0 1 6 yv 15 1 6 4 5 yv 15 4 5 1 6 yv 15 1 0 4 5 yv 15 4 5 1 0 yv 15 1 0
6 5 yv 15 6 5 1 0 yv 15 4 0 6 5 yv 15 6 5 4 0 yv 15 0 4 1 6 yv 15 1 6 0 4 yv 15 0 3 1 2 yv 15 1 2 0 3 yv 15 0 3 1 6 yv
15 1 6 0 3 yv 15 0 2 1 6 yv 15 1 6 0 2 yv 15 0 2 3 6 yv 15 3 6 0 2"

/-- Names, chunk 4. -/
def namesB4 : List V := prefix_terms% V V "
yv 15 1 2 3 6 yv 15 3 6 1 2 yv 18 0 3 1 2 yv 18 1 2 0 3 yv 18 0 3 1 6 yv 18 1 6 0 3 yv 18 0 2 1 6 yv 18 1 6 0 2 yv 18
0 2 3 6 yv 18 3 6 0 2 yv 18 1 2 3 6 yv 18 3 6 1 2 yv 21 0 3 1 2 yv 21 1 2 0 3 yv 21 0 3 1 6 yv 21 1 6 0 3 yv 21 0 2 1
6 yv 21 1 6 0 2 yv 21 0 2 3 6 yv 21 3 6 0 2 yv 21 1 2 3 6 yv 21 3 6 1 2 yv 21 0 3 1 2 yv 21 1 2 0 3 yv 21 0 3 1 5 yv
21 1 5 0 3 yv 21 0 2 1 5 yv 21 1 5 0 2 yv 21 0 2 3 5 yv 21 3 5 0 2 yv 21 1 2 3 5 yv 21 3 5 1 2 yv 21 0 3 4 2 yv 21 4 2
0 3 yv 21 0 3 4 6 yv 21 4 6 0 3 yv 21 0 2 4 6 yv 21 4 6 0 2 yv 21 0 2 3 6 yv 21 3 6 0 2 yv 21 4 2 3 6 yv 21 3 6 4 2 yv
22 0 3 1 2 yv 22 1 2 0 3 yv 22 0 3 1 6 yv 22 1 6 0 3 yv 22 0 2 1 6 yv 22 1 6 0 2 yv 22 0 2 3 6 yv 22 3 6 0 2 yv 22 1 2
3 6 yv 22 3 6 1 2 yv 22 1 6 4 2 yv 22 4 2 1 6 yv 22 1 6 4 5 yv 22 4 5 1 6 yv 22 1 2 4 5 yv 22 4 5 1 2 yv 22 1 2 6 5 yv
22 6 5 1 2 yv 22 4 2 6 5 yv 22 6 5 4 2 yv 25 0 3 4 2 yv 25 4 2 0 3 yv 25 0 3 4 5 yv 25 4 5 0 3 yv 25 0 2 4 5 yv 25 4 5
0 2 yv 25 0 2 3 5 yv 25 3 5 0 2 yv 25 4 2 3 5 yv 25 3 5 4 2 yv 25 0 6 4 2 yv 25 4 2 0 6 yv 25 0 6 4 5 yv 25 4 5 0 6 yv
25 0 2 4 5 yv 25 4 5 0 2 yv 25 0 2 6 5 yv 25 6 5 0 2 yv 25 4 2 6 5 yv 25 6 5 4 2 yv 25 0 3 5 4 yv 25 5 4 0 3 yv 25 0 3
5 6 yv 25 5 6 0 3 yv 25 0 4 5 6 yv 25 5 6 0 4 yv 25 0 4 3 6 yv 25 3 6 0 4 yv 25 5 4 3 6 yv 25 3 6 5 4 yv 25 0 3 5 2 yv
25 5 2 0 3 yv 25 0 3 5 6 yv 25 5 6 0 3 yv 25 0 2 5 6 yv 25 5 6 0 2 yv 25 0 2 3 6 yv 25 3 6 0 2 yv 25 5 2 3 6 yv 25 3 6
5 2 yv 26 0 3 1 2 yv 26 1 2 0 3 yv 26 0 3 1 6 yv 26 1 6 0 3 yv 26 0 2 1 6 yv 26 1 6 0 2 yv 26 0 2 3 6 yv 26 3 6 0 2 yv
26 1 2 3 6 yv 26 3 6 1 2 yv 28 0 3 5 4 yv 28 5 4 0 3 yv 28 0 3 5 6 yv 28 5 6 0 3 yv 28 0 4 5 6 yv 28 5 6 0 4 yv 28 0 4
3 6 yv 28 3 6 0 4 yv 28 5 4 3 6 yv 28 3 6 5 4 yv 28 0 3 4 2 yv 28 4 2 0 3 yv 28 0 3 4 5 yv 28 4 5 0 3 yv 28 0 2 4 5 yv
28 4 5 0 2 yv 28 0 2 3 5 yv 28 3 5 0 2 yv 28 4 2 3 5 yv 28 3 5 4 2 yv 29 0 3 4 2 yv 29 4 2 0 3 yv 29 0 3 4 6 yv 29 4 6
0 3 yv 29 0 2 4 6 yv 29 4 6 0 2 yv 29 0 2 3 6 yv 29 3 6 0 2 yv 29 4 2 3 6 yv 29 3 6 4 2 yv 30 1 6 4 2 yv 30 4 2 1 6 yv
30 1 6 4 5 yv 30 4 5 1 6 yv 30 1 2 4 5 yv 30 4 5 1 2 yv 30 1 2 6 5 yv 30 6 5 1 2 yv 30 4 2 6 5 yv 30 6 5 4 2 yv 30 2 4
6 3 yv 30 6 3 2 4 yv 30 2 4 6 5 yv 30 6 5 2 4 yv 30 2 3 6 5 yv 30 6 5 2 3 yv 30 2 3 4 5 yv 30 4 5 2 3 yv 30 6 3 4 5 yv
30 4 5 6 3 yv 31 0 3 4 2 yv 31 4 2 0 3 yv 31 0 3 4 5 yv 31 4 5 0 3 yv 31 0 2 4 5 yv 31 4 5 0 2 yv 31 0 2 3 5 yv 31 3 5
0 2 yv 31 4 2 3 5 yv 31 3 5 4 2 yv 31 0 3 4 2 yv 31 4 2 0 3 yv 31 0 3 4 6 yv 31 4 6 0 3 yv 31 0 2 4 6 yv 31 4 6 0 2 yv
31 0 2 3 6 yv 31 3 6 0 2 yv 31 4 2 3 6 yv 31 3 6 4 2 yv 31 0 3 5 4 yv 31 5 4 0 3 yv 31 0 3 5 6 yv 31 5 6 0 3 yv 31 0 4
5 6 yv 31 5 6 0 4 yv 31 0 4 3 6 yv 31 3 6 0 4 yv 31 5 4 3 6 yv 31 3 6 5 4 yv 34 0 3 5 4 yv 34 5 4 0 3 yv 34 0 3 5 6 yv
34 5 6 0 3 yv 34 0 4 5 6 yv 34 5 6 0 4 yv 34 0 4 3 6 yv 34 3 6 0 4"

/-- Names, chunk 5. -/
def namesB5 : List V := prefix_terms% V V "
yv 34 5 4 3 6 yv 34 3 6 5 4 ltl 5 3 1 2 5 ltl 5 3 1 6 5 ltl 5 3 1 3 2 ltl 5 3 1 4 3 ltl 5 3 1 6 3 ltl 5 3 1 4 2 ltl 5
3 1 6 2 ltl 5 3 1 4 6 ltl 5 3 1 6 4 ltl 5 11 0 0 5 ltl 5 11 0 6 0 ltl 5 11 0 6 5 ltl 5 11 0 4 3 ltl 11 3 1 3 5 ltl 11
3 1 5 0 ltl 11 3 1 0 6 ltl 11 3 1 6 0 ltl 11 3 1 5 6 ltl 11 13 1 0 5 ltl 11 13 1 3 5 ltl 11 13 1 3 4 ltl 11 13 1 5 0
ltl 11 13 1 4 0 ltl 11 13 1 3 6 ltl 11 13 1 4 5 ltl 11 13 1 4 6 ltl 11 16 0 0 5 ltl 11 16 0 0 6 ltl 11 16 0 4 6 ltl 11
3 1 3 2 ltl 11 3 1 2 0 ltl 11 3 1 2 5 ltl 11 3 1 2 6 ltl 11 3 1 5 2 ltl 11 13 1 3 2 ltl 11 16 0 0 2 ltl 11 16 0 5 2
ltl 11 13 1 4 2 ltl 13 3 1 0 4 ltl 13 3 1 5 3 ltl 13 3 1 4 3 ltl 13 3 1 0 3 ltl 13 3 1 5 2 ltl 25 3 0 4 3 ltl 25 3 0 6
3 ltl 25 3 0 6 4 ltl 25 3 0 0 5 ltl 31 3 1 6 0 ltl 31 3 1 4 6 ltl 31 3 1 6 5 ltl 31 3 1 0 5 ltl 31 3 1 0 3 ltl 31 3 1
4 3 ltl 31 3 1 6 3 fail 3 [ 1 4 6 2 5 ] fail 3 [ 0 1 3 2 6 ] fail 4 [ 1 4 6 2 5 ] fail 4 [ 0 1 4 6 ] fail 4 [ 0 1 3 4
6 ] fail 4 [ 1 4 3 2 5 ] fail 4 [ 1 5 2 3 ] fail 4 [ 0 1 3 2 6 ] fail 5 [ 1 4 6 2 5 3 ] fail 5 [ 2 6 4 3 5 ] fail 5 [
0 5 3 4 6 ] fail 5 [ 0 4 1 3 2 6 ] fail 5 [ 0 4 3 2 6 ] fail 5 [ 0 4 3 2 5 ] fail 7 [ 1 4 6 0 5 ] fail 7 [ 1 4 6 2 5 ]
fail 8 [ 0 1 3 2 6 ] fail 11 [ 0 5 3 4 6 ] fail 11 [ 0 5 3 2 6 ] fail 11 [ 0 1 5 3 4 6 ] fail 11 [ 0 4 3 2 5 ] fail 11
[ 0 4 6 2 5 ] fail 11 [ 0 1 5 2 6 4 ] fail 13 [ 0 5 3 4 6 ] fail 13 [ 0 4 3 2 5 ] fail 14 [ 1 5 2 3 ] fail 14 [ 0 1 3
4 6 ] fail 14 [ 0 1 3 2 6 ] fail 14 [ 0 1 3 2 5 ] fail 14 [ 1 4 6 0 5 ] fail 14 [ 1 4 6 2 5 ] fail 14 [ 1 4 3 2 5 ]
fail 14 [ 0 1 4 6 ] fail 15 [ 1 5 2 3 ] fail 15 [ 1 4 6 0 5 ] fail 15 [ 0 1 4 6 ] fail 15 [ 0 1 3 2 6 ] fail 18 [ 0 1
3 2 6 ] fail 21 [ 0 1 3 2 6 ] fail 21 [ 0 1 3 2 5 ] fail 21 [ 0 4 3 2 6 ] fail 22 [ 0 1 3 2 6 ] fail 22 [ 1 4 6 2 5 ]
fail 25 [ 0 4 3 2 5 ] fail 25 [ 0 4 6 2 5 ] fail 25 [ 0 5 3 4 6 ] fail 25 [ 0 5 3 2 6 ] fail 26 [ 0 1 3 2 6 ] fail 28
[ 0 5 3 4 6 ] fail 28 [ 0 4 3 2 5 ] fail 29 [ 0 4 3 2 6 ] fail 30 [ 1 4 6 2 5 ] fail 30 [ 2 6 4 3 5 ] fail 31 [ 0 4 3
2 5 ] fail 31 [ 0 4 3 2 6 ] fail 31 [ 0 5 3 4 6 ] fail 34 [ 0 5 3 4 6 ] faill 5 3 1 [ 2 6 4 3 5 ] yl 5 3 1 [ 2 6 4 3 5
] 2 4 6 3 yl 5 3 1 [ 2 6 4 3 5 ] 6 3 2 4 yl 5 3 1 [ 2 6 4 3 5 ] 2 4 6 5 yl 5 3 1 [ 2 6 4 3 5 ] 6 5 2 4 yl 5 3 1 [ 2 6
4 3 5 ] 2 3 6 5 yl 5 3 1 [ 2 6 4 3 5 ] 6 5 2 3 yl 5 3 1 [ 2 6 4 3 5 ] 2 3 4 5 yl 5 3 1 [ 2 6 4 3 5 ] 4 5 2 3 yl 5 3 1
[ 2 6 4 3 5 ] 6 3 4 5 yl 5 3 1 [ 2 6 4 3 5 ] 4 5 6 3 faill 5 11 0 [ 0 5 3 4 6 ] yl 5 11 0 [ 0 5 3 4 6 ] 0 3 5 4 yl 5
11 0 [ 0 5 3 4 6 ] 5 4 0 3 yl 5 11 0 [ 0 5 3 4 6 ] 0 3 5 6 yl 5 11 0 [ 0 5 3 4 6 ] 5 6 0 3 yl 5 11 0 [ 0 5 3 4 6 ] 0 4
5 6 yl 5 11 0 [ 0 5 3 4 6 ] 5 6 0 4 yl 5 11 0 [ 0 5 3 4 6 ] 0 4 3 6 yl 5 11 0 [ 0 5 3 4 6 ] 3 6 0 4 yl 5 11 0 [ 0 5 3
4 6 ] 5 4 3 6 yl 5 11 0 [ 0 5 3 4 6 ] 3 6 5 4 faill 11 13 1 [ 0 5 3 4 6 ] yl 11 13 1 [ 0 5 3 4 6 ] 0 3 5 4 yl 11 13 1
[ 0 5 3 4 6 ] 5 4 0 3 yl 11 13 1 [ 0 5 3 4 6 ] 0 3 5 6 yl 11 13 1 [ 0 5 3 4 6 ] 5 6 0 3 yl 11 13 1 [ 0 5 3 4 6 ] 0 4 5
6 yl 11 13 1 [ 0 5 3 4 6 ] 5 6 0 4 yl 11 13 1 [ 0 5 3 4 6 ] 0 4 3 6 yl 11 13 1 [ 0 5 3 4 6 ] 3 6 0 4 yl 11 13 1 [ 0 5
3 4 6 ] 5 4 3 6 yl 11 13 1 [ 0 5 3 4 6 ] 3 6 5 4 faill 11 3 1 [ 0 5 3 2 6 ] yl 11 3 1 [ 0 5 3 2 6 ] 0 3 5 2 yl 11 3 1
[ 0 5 3 2 6 ] 5 2 0 3 yl 11 3 1 [ 0 5 3 2 6 ] 0 3 5 6 yl 11 3 1 [ 0 5 3 2 6 ] 5 6 0 3 yl 11 3 1 [ 0 5 3 2 6 ] 0 2 5 6
yl 11 3 1 [ 0 5 3 2 6 ] 5 6 0 2 yl 11 3 1 [ 0 5 3 2 6 ] 0 2 3 6 yl 11 3 1 [ 0 5 3 2 6 ] 3 6 0 2 yl 11 3 1 [ 0 5 3 2 6
] 5 2 3 6 yl 11 3 1 [ 0 5 3 2 6 ] 3 6 5 2 faill 11 13 1 [ 0 4 3 2 5 ] yl 11 13 1 [ 0 4 3 2 5 ] 0 3 4 2 yl 11 13 1 [ 0
4 3 2 5 ] 4 2 0 3 yl 11 13 1 [ 0 4 3 2 5 ] 0 3 4 5 yl 11 13 1 [ 0 4 3 2 5 ] 4 5 0 3 yl 11 13 1 [ 0 4 3 2 5 ] 0 2 4 5
yl 11 13 1 [ 0 4 3 2 5 ] 4 5 0 2 yl 11 13 1 [ 0 4 3 2 5 ] 0 2 3 5 yl 11 13 1 [ 0 4 3 2 5 ] 3 5 0 2 yl 11 13 1 [ 0 4 3
2 5 ] 4 2 3 5 yl 11 13 1 [ 0 4 3 2 5 ] 3 5 4 2 faill 11 16 0 [ 0 4 6 2 5 ] yl 11 16 0 [ 0 4 6 2 5 ] 0 6 4 2 yl 11 16 0
[ 0 4 6 2 5 ] 4 2 0 6 yl 11 16 0 [ 0 4 6 2 5 ] 0 6 4 5 yl 11 16 0 [ 0 4 6 2 5 ] 4 5 0 6 yl 11 16 0 [ 0 4 6 2 5 ] 0 2 4
5 yl 11 16 0 [ 0 4 6 2 5 ] 4 5 0 2 yl 11 16 0 [ 0 4 6 2 5 ] 0 2 6 5 yl 11 16 0 [ 0 4 6 2 5 ] 6 5 0 2 yl 11 16 0 [ 0 4
6 2 5 ] 4 2 6 5 yl 11 16 0 [ 0 4 6 2 5 ] 6 5 4 2 faill 13 3 1 [ 0 4 3 2 5 ] yl 13 3 1 [ 0 4 3 2 5 ] 0 3 4 2 yl 13 3 1
[ 0 4 3 2 5 ] 4 2 0 3 yl 13 3 1 [ 0 4 3 2 5 ] 0 3 4 5 yl 13 3 1 [ 0 4 3 2 5 ] 4 5 0 3 yl 13 3 1 [ 0 4 3 2 5 ] 0 2 4 5
yl 13 3 1 [ 0 4 3 2 5 ] 4 5 0 2 yl 13 3 1 [ 0 4 3 2 5 ] 0 2 3 5 yl 13 3 1 [ 0 4 3 2 5 ] 3 5 0 2 yl 13 3 1 [ 0 4 3 2 5
] 4 2 3 5 yl 13 3 1 [ 0 4 3 2 5 ] 3 5 4 2 faill 25 3 0 [ 0 5 3 4 6 ] yl 25 3 0 [ 0 5 3 4 6 ] 0 3 5 4 yl 25 3 0 [ 0 5 3
4 6 ] 5 4 0 3 yl 25 3 0 [ 0 5 3 4 6 ] 0 3 5 6 yl 25 3 0 [ 0 5 3 4 6 ] 5 6 0 3 yl 25 3 0 [ 0 5 3 4 6 ] 0 4 5 6 yl 25 3
0 [ 0 5 3 4 6 ] 5 6 0 4 yl 25 3 0 [ 0 5 3 4 6 ] 0 4 3 6 yl 25 3 0 [ 0 5 3 4 6 ] 3 6 0 4 yl 25 3 0 [ 0 5 3 4 6 ] 5 4 3
6"

/-- Names, chunk 6. -/
def namesB6 : List V := prefix_terms% V V "
yl 25 3 0 [ 0 5 3 4 6 ] 3 6 5 4 faill 31 3 1 [ 0 5 3 4 6 ] yl 31 3 1 [ 0 5 3 4 6 ] 0 3 5 4 yl 31 3 1 [ 0 5 3 4 6 ] 5 4
0 3 yl 31 3 1 [ 0 5 3 4 6 ] 0 3 5 6 yl 31 3 1 [ 0 5 3 4 6 ] 5 6 0 3 yl 31 3 1 [ 0 5 3 4 6 ] 0 4 5 6 yl 31 3 1 [ 0 5 3
4 6 ] 5 6 0 4 yl 31 3 1 [ 0 5 3 4 6 ] 0 4 3 6 yl 31 3 1 [ 0 5 3 4 6 ] 3 6 0 4 yl 31 3 1 [ 0 5 3 4 6 ] 5 4 3 6 yl 31 3
1 [ 0 5 3 4 6 ] 3 6 5 4 gate T fv 2 1 4 T kv 2 4 14 gate F gate T fv 2 1 4 T kv 2 4 14 F gate T ng fv 2 1 4 T ng kv 2
4 14 gate T ng fv 1 2 3 T ng fv 2 3 4 gate T fv 1 2 3 T fv 2 3 4 gate F gate T fv 1 2 3 T fv 2 3 4 F gate T ng fv 1 2
3 T ng fv 2 3 4 gate T fv 2 3 4 T ng fv 1 2 3 gate T fv 1 2 3 T ng fv 2 3 4 gate F gate T fv 1 2 3 T ng fv 2 3 4 F
gate T fv 2 3 4 T ng fv 1 2 3 gate T ng fv 2 3 4 T ng kv 2 5 13 gate T fv 2 3 4 T kv 2 5 13 gate F gate T fv 2 3 4 T
kv 2 5 13 F gate T ng fv 2 3 4 T ng kv 2 5 13 gate T fv 2 3 4 T ng kv 2 5 13 gate T kv 2 5 13 T ng fv 2 3 4 gate F
gate T fv 2 3 4 T ng kv 2 5 13 F gate T kv 2 5 13 T ng fv 2 3 4 gate T fv 3 2 3 T ng fv 2 1 3 gate T fv 2 1 3 T ng fv
3 2 3 gate F gate T fv 2 1 3 T ng fv 3 2 3 F gate T fv 3 2 3 T ng fv 2 1 3 gate T fv 2 3 4 T fv 3 1 3 gate F gate T fv
2 3 4 T fv 3 1 3 F gate T ng fv 2 3 4 T ng fv 3 1 3 gate T fv 3 2 3 T ng fv 2 1 4 gate T fv 2 1 4 T ng fv 3 2 3 gate F
gate T fv 2 1 4 T ng fv 3 2 3 F gate T fv 3 2 3 T ng fv 2 1 4 gate T ng fv 5 0 2 T ng fv 7 0 4 gate T fv 5 0 2 T fv 7
0 4 gate F gate T fv 5 0 2 T fv 7 0 4 F gate T ng fv 5 0 2 T ng fv 7 0 4 gate T fv 7 0 4 T ng fv 5 0 2 gate T fv 5 0 2
T ng fv 7 0 4 gate F gate T fv 5 0 2 T ng fv 7 0 4 F gate T fv 7 0 4 T ng fv 5 0 2 gate T fv 4 0 6 T ng fv 1 2 6 gate
T fv 1 2 6 T ng fv 4 0 6 gate F gate T fv 1 2 6 T ng fv 4 0 6 F gate T fv 4 0 6 T ng fv 1 2 6 gate T ng fv 3 2 5 T ng
fv 4 0 5 gate T fv 3 2 5 T fv 4 0 5 gate F gate T fv 3 2 5 T fv 4 0 5 F gate T ng fv 3 2 5 T ng fv 4 0 5 gate T fv 4 0
5 T ng fv 3 2 5 gate T fv 3 2 5 T ng fv 4 0 5 gate F gate T fv 3 2 5 T ng fv 4 0 5 F gate T fv 4 0 5 T ng fv 3 2 5
gate T ng fv 2 3 4 T ng nv 3 4 7 gate T fv 2 3 4 T nv 3 4 7 gate F gate T fv 2 3 4 T nv 3 4 7 F gate T ng fv 2 3 4 T
ng nv 3 4 7 gate T fv 3 2 3 T ng fv 1 2 6 gate T fv 1 2 6 T ng fv 3 2 3 gate F gate T fv 1 2 6 T ng fv 3 2 3 F gate T
fv 3 2 3 T ng fv 1 2 6 gate T ng fv 4 0 6 T ng fv 7 4 6 gate T fv 4 0 6 T fv 7 4 6 gate F gate T fv 4 0 6 T fv 7 4 6 F
gate T ng fv 4 0 6 T ng fv 7 4 6 gate T fv 7 4 6 T ng fv 4 0 6 gate T fv 4 0 6 T ng fv 7 4 6 gate F gate T fv 4 0 6 T
ng fv 7 4 6 F gate T fv 7 4 6 T ng fv 4 0 6 gate T ng fv 0 2 6 T tp 0 5 gate F gate T fv 0 2 6 T tq 0 5 F gate T ng fv
0 2 6 T tp 0 5 gate T fv 1 2 6 T tp 0 5 gate T ng fv 1 2 6 T tq 0 5 gate F gate T fv 1 2 6 T tp 0 5 F gate T ng fv 1 2
6 T tq 0 5 gate T ng fv 2 1 4 T tq 0 14 gate F gate T fv 2 1 4 T tp 0 14 F gate T ng fv 2 1 4 T tq 0 14 gate T kv 6 11
19 T tq 0 12 gate T ng kv 6 11 19 T tp 0 12 gate F gate T kv 6 11 19 T tq 0 12 F gate T ng kv 6 11 19 T tp 0 12 gate T
fv 3 1 5 T tq 0 14 gate T ng fv 3 1 5 T tp 0 14 gate F gate T fv 3 1 5 T tq 0 14 F gate T ng fv 3 1 5 T tp 0 14 gate T
ng fv 5 0 4 T tp 0 11 gate T fv 5 0 4 T tq 0 11 gate F gate T fv 5 0 4 T tq 0 11 F gate T ng fv 5 0 4 T tp 0 11 gate T
ng fv 5 0 4 T tq 0 19 gate T fv 5 0 4 T tp 0 19 gate F gate T fv 5 0 4 T tp 0 19 F gate T ng fv 5 0 4 T tq 0 19 gate T
ng fv 1 2 6 T tq 1 4 gate T fv 1 2 6 T tp 1 4 gate F gate T fv 1 2 6 T tp 1 4 F gate T ng fv 1 2 6 T tq 1 4 gate T ng
fv 1 2 6 T tp 1 11 gate F gate T fv 1 2 6 T tq 1 11 F gate T ng fv 1 2 6 T tp 1 11 gate T kv 2 5 13 T tp 1 15 gate T
ng kv 2 5 13 T tq 1 15 gate F gate T kv 2 5 13 T tp 1 15 F gate T ng kv 2 5 13 T tq 1 15 gate T fv 3 2 3 T tq 1 4 gate
T ng fv 3 2 3 T tp 1 4 gate F gate T fv 3 2 3 T tq 1 4 F gate T ng fv 3 2 3 T tp 1 4 gate T fv 3 2 3 T tp 1 4 gate T
ng fv 3 2 3 T tq 1 4 gate F gate T fv 3 2 3 T tp 1 4 F gate T ng fv 3 2 3 T tq 1 4 gate T fv 7 0 4 T tq 1 4 gate T ng
fv 7 0 4 T tp 1 4 gate F gate T fv 7 0 4 T tq 1 4 F gate T ng fv 7 0 4 T tp 1 4 gate T fv 7 0 4 T tp 1 4 gate T ng fv
7 0 4 T tq 1 4 gate F gate T fv 7 0 4 T tp 1 4 F gate T ng fv 7 0 4 T tq 1 4 gate T fv 3 2 3 T tq 1 14 gate T ng fv 3
2 3 T tp 1 14 gate F gate T fv 3 2 3 T tq 1 14 F gate T ng fv 3 2 3 T tp 1 14 gate T fv 3 2 3 T tp 1 14 gate T ng fv 3
2 3 T tq 1 14 gate F gate T fv 3 2 3 T tp 1 14 F gate T ng fv 3 2 3 T tq 1 14 gate T fv 3 2 3 T tp 1 15 gate T ng fv 3
2 3 T tq 1 15 gate F gate T fv 3 2 3 T tp 1 15 F gate T ng fv 3 2 3 T tq 1 15 gate T fv 3 2 3 T tp 1 3 gate T ng fv 3
2 3 T tq 1 3 gate F gate T fv 3 2 3 T tp 1 3 F gate T ng fv 3 2 3 T tq 1 3 gate T ng fv 3 2 3 T tq 1 5 gate T fv 3 2 3
T tp 1 5 gate F gate T fv 3 2 3 T tp 1 5 F gate T ng fv 3 2 3 T tq 1 5 gate T ng fv 3 2 3 T tp 1 5 gate T fv 3 2 3 T
tq 1 5 gate F gate T fv 3 2 3 T tq 1 5 F gate T ng fv 3 2 3 T tp 1 5 gate T fv 7 0 4 T tp 1 11 gate T ng fv 7 0 4 T tq
1 11 gate F gate T fv 7 0 4 T tp 1 11 F gate T ng fv 7 0 4 T tq 1 11 gate T ng fv 4 0 5 T tp 1 9 gate F gate T fv 4 0
5 T tq 1 9 F gate T ng fv 4 0 5 T tp 1 9 gate T ng fv 7 0 6 T tq 1 14 gate T fv 7 0 6 T tp 1 14 gate F gate T fv 7 0 6
T tp 1 14 F gate T ng fv 7 0 6 T tq 1 14 gate T fv 5 2 6 T tp 1 9 gate T ng fv 5 2 6 T tq 1 9 gate F gate T fv 5 2 6 T
tp 1 9 F gate T ng fv 5 2 6 T tq 1 9 gate T ng kv 2 5 13 T tp 2 11 gate T kv 2 5 13 T tq 2 11 gate F gate T kv 2 5 13
T tq 2 11 F gate T ng kv 2 5 13 T tp 2 11 gate T ng fv 0 2 6 T tq 3 5 gate T fv 0 2 6 T tp 3 5 gate F gate T fv 0 2 6
T tp 3 5 F gate T ng fv 0 2 6 T tq 3 5 gate T ng fv 1 4 6 T tp 3 4 gate T fv 1 4 6 T tq 3 4 gate F gate T fv 1 4 6 T
tq 3 4 F gate T ng fv 1 4 6 T tp 3 4 gate T fv 1 4 6 T tq 3 11 gate T ng fv 1 4 6 T tp 3 11 gate F gate T fv 1 4 6 T
tq 3 11 F gate T ng fv 1 4 6 T tp 3 11 gate T fv 1 4 6 T tq 3 14 gate T ng fv 1 4 6 T tp 3 14 gate F gate T fv 1 4 6 T
tq 3 14 F gate T ng fv 1 4 6 T tp 3 14 gate T fv 1 4 6 T tp 3 14 gate T ng fv 1 4 6 T tq 3 14 gate F gate T fv 1 4 6 T
tp 3 14 F gate T ng fv 1 4 6 T tq 3 14 gate T ng fv 2 1 4 T tp 3 4 gate F gate T fv 2 1 4 T tq 3 4 F gate T ng fv 2 1
4 T tp 3 4 gate T ng fv 2 1 4 T tp 3 5 gate T fv 2 1 4 T tq 3 5 gate F gate T fv 2 1 4 T tq 3 5 F gate T ng fv 2 1 4 T
tp 3 5 gate T fv 2 1 4 T tq 3 11 gate T ng fv 2 1 4 T tp 3 11 gate F gate T fv 2 1 4 T tq 3 11 F gate T ng fv 2 1 4 T
tp 3 11 gate T fv 2 1 4 T tq 3 14 gate T ng fv 2 1 4 T tp 3 14 gate F gate T fv 2 1 4 T tq 3 14 F gate T ng fv 2 1 4 T
tp 3 14 gate T fv 2 1 4 T tq 3 19 gate T ng fv 2 1 4 T tp 3 19 gate F gate T fv 2 1 4 T tq 3 19 F gate T ng fv 2 1 4 T
tp 3 19 gate T ng fv 2 3 4 T tp 3 11 gate T fv 2 3 4 T tq 3 11 gate F gate T fv 2 3 4 T tq 3 11 F gate T ng fv 2 3 4 T
tp 3 11 gate F gate T kv 6 11 19 T tp 3 4 F gate T ng kv 6 11 19 T tq 3 4 gate F gate T kv 6 11 19 T tq 3 4 F gate T
ng kv 6 11 19 T tp 3 4 gate F gate T kv 6 11 19 T tp 3 5 F gate T ng kv 6 11 19 T tq 3 5 gate F gate T kv 6 11 19 T tq
3 5 F gate T ng kv 6 11 19 T tp 3 5 gate F gate T kv 6 11 19 T tq 3 12 F gate T ng kv 6 11 19 T tp 3 12 gate F gate T
kv 6 11 19 T tq 3 14 F gate T ng kv 6 11 19 T tp 3 14 gate F gate T kv 6 11 19 T tp 3 14 F gate T ng kv 6 11 19 T tq 3
14 gate T fv 3 2 3 T tq 3 13 gate T ng fv 3 2 3 T tp 3 13 gate F gate T fv 3 2 3 T tq 3 13 F gate T ng fv 3 2 3 T tp 3
13 gate T fv 3 2 3 T tp 3 13 gate T ng fv 3 2 3 T tq 3 13 gate F gate T fv 3 2 3 T tp 3 13 F gate T ng fv 3 2 3 T tq 3
13 gate T ng fv 3 2 5 T tq 3 11 gate T fv 3 2 5 T tp 3 11 gate F gate T fv 3 2 5 T tp 3 11 F gate T ng fv 3 2 5 T tq 3
11 gate T ng fv 3 2 5 T tp 3 11 gate T fv 3 2 5 T tq 3 11 gate F gate T fv 3 2 5 T tq 3 11 F gate T ng fv 3 2 5 T tp 3
11 gate T fv 7 0 4 T tq 3 19 gate T ng fv 7 0 4 T tp 3 19 gate F gate T fv 7 0 4 T tq 3 19 F gate T ng fv 7 0 4 T tp 3
19 gate T fv 7 0 4 T tp 3 19 gate T ng fv 7 0 4 T tq 3 19 gate F gate T fv 7 0 4 T tp 3 19 F gate T ng fv 7 0 4 T tq 3
19 gate T ng fv 7 0 6 T tq 3 14 gate T fv 7 0 6 T tp 3 14 gate F gate T fv 7 0 6 T tp 3 14 F gate T ng fv 7 0 6 T tq 3
14 gate T fv 7 0 6 T tp 3 19 gate T ng fv 7 0 6 T tq 3 19 gate F gate T fv 7 0 6 T tp 3 19 F gate T ng fv 7 0 6 T tq 3
19 gate T ng fv 1 4 6 T tp 4 5 gate F gate T fv 1 4 6 T tq 4 5 F gate T ng fv 1 4 6 T tp 4 5 gate T ng fv 1 2 3 T tq 4
13 gate T fv 1 2 3 T tp 4 13 gate F gate T fv 1 2 3 T tp 4 13 F gate T ng fv 1 2 3 T tq 4 13"

/-- Names, chunk 7. -/
def namesB7 : List V := prefix_terms% V V "
gate T ng fv 1 2 3 T tp 4 13 gate T fv 1 2 3 T tq 4 13 gate F gate T fv 1 2 3 T tq 4 13 F gate T ng fv 1 2 3 T tp 4 13
gate T fv 1 2 6 T tq 4 13 gate T ng fv 1 2 6 T tp 4 13 gate F gate T fv 1 2 6 T tq 4 13 F gate T ng fv 1 2 6 T tp 4 13
gate T ng fv 1 2 6 T tq 4 20 gate T fv 1 2 6 T tp 4 20 gate F gate T fv 1 2 6 T tp 4 20 F gate T ng fv 1 2 6 T tq 4 20
gate T ng kv 2 5 13 T tq 4 11 gate T kv 2 5 13 T tp 4 11 gate F gate T kv 2 5 13 T tp 4 11 F gate T ng kv 2 5 13 T tq
4 11 gate T ng kv 2 5 13 T tp 4 11 gate T kv 2 5 13 T tq 4 11 gate F gate T kv 2 5 13 T tq 4 11 F gate T ng kv 2 5 13
T tp 4 11 gate T kv 2 5 13 T tq 4 15 gate T ng kv 2 5 13 T tp 4 15 gate F gate T kv 2 5 13 T tq 4 15 F gate T ng kv 2
5 13 T tp 4 15 gate T ng kv 2 5 13 T tp 4 16 gate F gate T kv 2 5 13 T tq 4 16 F gate T ng kv 2 5 13 T tp 4 16 gate T
kv 2 5 13 T tp 4 16 gate F gate T kv 2 5 13 T tp 4 16 F gate T ng kv 2 5 13 T tq 4 16 gate T fv 7 0 1 T tq 4 7 gate T
ng fv 7 0 1 T tp 4 7 gate F gate T fv 7 0 1 T tq 4 7 F gate T ng fv 7 0 1 T tp 4 7 gate T ng fv 7 0 1 T tq 4 7 gate F
gate T fv 7 0 1 T tp 4 7 F gate T ng fv 7 0 1 T tq 4 7 gate T ng fv 7 0 1 T tp 4 13 gate F gate T fv 7 0 1 T tq 4 13 F
gate T ng fv 7 0 1 T tp 4 13 gate T ng fv 2 1 4 T tp 4 7 gate T fv 2 1 4 T tq 4 7 gate F gate T fv 2 1 4 T tq 4 7 F
gate T ng fv 2 1 4 T tp 4 7 gate T fv 2 1 3 T tp 4 11 gate T ng fv 2 1 3 T tq 4 11 gate F gate T fv 2 1 3 T tp 4 11 F
gate T ng fv 2 1 3 T tq 4 11 gate T ng fv 2 3 4 T tp 4 11 gate T fv 2 3 4 T tq 4 11 gate F gate T fv 2 3 4 T tq 4 11 F
gate T ng fv 2 3 4 T tp 4 11 gate T kv 6 11 19 T tq 4 12 gate T ng kv 6 11 19 T tp 4 12 gate F gate T kv 6 11 19 T tq
4 12 F gate T ng kv 6 11 19 T tp 4 12 gate T kv 6 11 19 T tp 4 12 gate T ng kv 6 11 19 T tq 4 12 gate F gate T kv 6 11
19 T tp 4 12 F gate T ng kv 6 11 19 T tq 4 12 gate T fv 3 1 5 T tp 4 11 gate T ng fv 3 1 5 T tq 4 11 gate F gate T fv
3 1 5 T tp 4 11 F gate T ng fv 3 1 5 T tq 4 11 gate T fv 3 1 5 T tq 4 14 gate F gate T fv 3 1 5 T tq 4 14 F gate T ng
fv 3 1 5 T tp 4 14 gate T fv 3 1 5 T tp 4 14 gate T ng fv 3 1 5 T tq 4 14 gate F gate T fv 3 1 5 T tp 4 14 F gate T ng
fv 3 1 5 T tq 4 14 gate T fv 3 1 5 T tp 4 16 gate T ng fv 3 1 5 T tq 4 16 gate F gate T fv 3 1 5 T tp 4 16 F gate T ng
fv 3 1 5 T tq 4 16 gate T ng fv 3 1 5 T tp 4 5 gate T fv 3 1 5 T tq 4 5 gate F gate T fv 3 1 5 T tq 4 5 F gate T ng fv
3 1 5 T tp 4 5 gate T fv 3 2 3 T tp 4 12 gate T ng fv 3 2 3 T tq 4 12 gate F gate T fv 3 2 3 T tp 4 12 F gate T ng fv
3 2 3 T tq 4 12 gate T fv 3 2 3 T tq 4 13 gate T ng fv 3 2 3 T tp 4 13 gate F gate T fv 3 2 3 T tq 4 13 F gate T ng fv
3 2 3 T tp 4 13 gate T fv 3 2 3 T tp 4 13 gate T ng fv 3 2 3 T tq 4 13 gate F gate T fv 3 2 3 T tp 4 13 F gate T ng fv
3 2 3 T tq 4 13 gate T ng fv 3 2 5 T tq 4 5 gate T fv 3 2 5 T tp 4 5 gate F gate T fv 3 2 5 T tp 4 5 F gate T ng fv 3
2 5 T tq 4 5 gate T ng fv 3 2 5 T tq 4 11 gate T fv 3 2 5 T tp 4 11 gate F gate T fv 3 2 5 T tp 4 11 F gate T ng fv 3
2 5 T tq 4 11 gate T ng fv 3 2 5 T tp 4 11 gate T fv 3 2 5 T tq 4 11 gate F gate T fv 3 2 5 T tq 4 11 F gate T ng fv 3
2 5 T tp 4 11 gate T fv 7 0 4 T tq 4 19 gate T ng fv 7 0 4 T tp 4 19 gate F gate T fv 7 0 4 T tq 4 19 F gate T ng fv 7
0 4 T tp 4 19 gate T fv 7 0 4 T tp 4 19 gate T ng fv 7 0 4 T tq 4 19 gate F gate T fv 7 0 4 T tp 4 19 F gate T ng fv 7
0 4 T tq 4 19 gate T lv 1 2 3 0 6 T tq 4 14 gate T ng lv 1 2 3 0 6 T tp 4 14 gate F gate T lv 1 2 3 0 6 T tq 4 14 F
gate T ng lv 1 2 3 0 6 T tp 4 14 gate T ng fv 4 0 6 T tp 4 11 gate F gate T fv 4 0 6 T tq 4 11 F gate T ng fv 4 0 6 T
tp 4 11 gate T ng fv 4 0 6 T tq 4 19 gate F gate T fv 4 0 6 T tp 4 19 F gate T ng fv 4 0 6 T tq 4 19 gate T ng fv 5 0
6 T tp 4 19 gate T fv 5 0 6 T tq 4 19 gate F gate T fv 5 0 6 T tq 4 19 F gate T ng fv 5 0 6 T tp 4 19 gate T ng fv 7 0
6 T tq 4 13 gate T fv 7 0 6 T tp 4 13 gate F gate T fv 7 0 6 T tp 4 13 F gate T ng fv 7 0 6 T tq 4 13 gate T ng fv 7 0
6 T tp 4 13 gate T fv 7 0 6 T tq 4 13 gate F gate T fv 7 0 6 T tq 4 13 F gate T ng fv 7 0 6 T tp 4 13 gate T ng fv 7 0
6 T tq 4 14 gate T fv 7 0 6 T tp 4 14 gate F gate T fv 7 0 6 T tp 4 14 F gate T ng fv 7 0 6 T tq 4 14 gate T ng fv 4 2
5 T tp 4 11 gate T fv 4 2 5 T tq 4 11 gate F gate T fv 4 2 5 T tq 4 11 F gate T ng fv 4 2 5 T tp 4 11 gate T kv 2 5 13
T tp 1 5 gate T ng kv 2 5 13 T tq 1 5 gate F gate T kv 2 5 13 T tp 1 5 F gate T ng kv 2 5 13 T tq 1 5 gate T ng fv 0 2
6 T tp 5 7 gate T fv 0 2 6 T tq 5 7 gate F gate T fv 0 2 6 T tq 5 7 F gate T ng fv 0 2 6 T tp 5 7 gate T ng fv 0 3 5 T
tp 5 7 gate T fv 0 3 5 T tq 5 7 gate F gate T fv 0 3 5 T tq 5 7 F gate T ng fv 0 3 5 T tp 5 7 gate T fv 0 2 3 T tp 5
15 gate T ng fv 0 2 3 T tq 5 15 gate F gate T fv 0 2 3 T tp 5 15 F gate T ng fv 0 2 3 T tq 5 15 gate T fv 0 2 6 T tq 5
19 gate T ng fv 0 2 6 T tp 5 19 gate F gate T fv 0 2 6 T tq 5 19 F gate T ng fv 0 2 6 T tp 5 19 gate T ng fv 0 2 6 T
tq 5 19 gate F gate T fv 0 2 6 T tp 5 19 F gate T ng fv 0 2 6 T tq 5 19 gate T fv 1 2 6 T tq 5 7 gate F gate T fv 1 2
6 T tq 5 7 F gate T ng fv 1 2 6 T tp 5 7 gate T fv 1 2 6 T tp 5 7 gate T ng fv 1 2 6 T tq 5 7 gate F gate T fv 1 2 6 T
tp 5 7 F gate T ng fv 1 2 6 T tq 5 7 gate T ng fv 1 2 6 T tq 5 8 gate F gate T fv 1 2 6 T tp 5 8 F gate T ng fv 1 2 6
T tq 5 8 gate T ng fv 1 2 3 T tq 5 13 gate T fv 1 2 3 T tp 5 13 gate F gate T fv 1 2 3 T tp 5 13 F gate T ng fv 1 2 3
T tq 5 13 gate T fv 1 2 3 T tq 5 13 gate F gate T fv 1 2 3 T tq 5 13 F gate T ng fv 1 2 3 T tp 5 13 gate T fv 1 2 6 T
tq 5 11 gate T ng fv 1 2 6 T tp 5 11 gate F gate T fv 1 2 6 T tq 5 11 F gate T ng fv 1 2 6 T tp 5 11 gate T fv 1 2 6 T
tp 5 11 gate T ng fv 1 2 6 T tq 5 11 gate F gate T fv 1 2 6 T tp 5 11 F gate T ng fv 1 2 6 T tq 5 11 gate T fv 1 4 6 T
tq 5 11 gate T ng fv 1 4 6 T tp 5 11 gate F gate T fv 1 4 6 T tq 5 11 F gate T ng fv 1 4 6 T tp 5 11 gate T fv 1 4 6 T
tq 5 12 gate T ng fv 1 4 6 T tp 5 12 gate F gate T fv 1 4 6 T tq 5 12 F gate T ng fv 1 4 6 T tp 5 12 gate T ng fv 1 2
6 T tq 5 15 gate T fv 1 2 6 T tp 5 15 gate F gate T fv 1 2 6 T tp 5 15 F gate T ng fv 1 2 6 T tq 5 15 gate T fv 1 4 6
T tq 5 14 gate T ng fv 1 4 6 T tp 5 14 gate F gate T fv 1 4 6 T tq 5 14 F gate T ng fv 1 4 6 T tp 5 14 gate T fv 1 2 6
T tq 5 19 gate F gate T fv 1 2 6 T tq 5 19 F gate T ng fv 1 2 6 T tp 5 19 gate T ng fv 1 4 6 T tq 5 15 gate F gate T
fv 1 4 6 T tp 5 15 F gate T ng fv 1 4 6 T tq 5 15 gate T ng kv 2 5 13 T tq 5 11 gate T kv 2 5 13 T tp 5 11 gate F gate
T kv 2 5 13 T tp 5 11 F gate T ng kv 2 5 13 T tq 5 11 gate T ng kv 2 5 13 T tp 5 11 gate T kv 2 5 13 T tq 5 11 gate F
gate T kv 2 5 13 T tq 5 11 F gate T ng kv 2 5 13 T tp 5 11 gate T kv 2 5 13 T tq 5 16 gate F gate T kv 2 5 13 T tq 5
16 F gate T ng kv 2 5 13 T tp 5 16 gate T ng kv 2 5 13 T tq 5 16 gate F gate T kv 2 5 13 T tp 5 16 F gate T ng kv 2 5
13 T tq 5 16 gate T fv 2 1 4 T tp 5 7 gate F gate T fv 2 1 4 T tp 5 7 F gate T ng fv 2 1 4 T tq 5 7 gate T fv 2 1 3 T
tp 5 8 gate T ng fv 2 1 3 T tq 5 8 gate F gate T fv 2 1 3 T tp 5 8 F gate T ng fv 2 1 3 T tq 5 8 gate T fv 2 3 4 T tq
5 7 gate F gate T fv 2 3 4 T tq 5 7 F gate T ng fv 2 3 4 T tp 5 7 gate T fv 2 1 3 T tq 5 15 gate T ng fv 2 1 3 T tp 5
15 gate F gate T fv 2 1 3 T tq 5 15 F gate T ng fv 2 1 3 T tp 5 15 gate T ng fv 2 1 3 T tp 5 19 gate F gate T fv 2 1 3
T tq 5 19 F gate T ng fv 2 1 3 T tp 5 19 gate T ng fv 2 3 4 T tp 5 11 gate T fv 2 3 4 T tq 5 11 gate F gate T fv 2 3 4
T tq 5 11 F gate T ng fv 2 3 4 T tp 5 11 gate T ng fv 7 0 6 T tp 1 5 gate T fv 7 0 6 T tq 1 5 gate F gate T fv 7 0 6 T
tq 1 5 F gate T ng fv 7 0 6 T tp 1 5 gate F gate T kv 6 11 19 T tq 5 12 F gate T ng kv 6 11 19 T tp 5 12 gate F gate T
kv 6 11 19 T tp 5 12 F gate T ng kv 6 11 19 T tq 5 12 gate T fv 3 1 3 T tq 5 8 gate T ng fv 3 1 3 T tp 5 8 gate F gate
T fv 3 1 3 T tq 5 8 F gate T ng fv 3 1 3 T tp 5 8 gate T fv 3 1 3 T tp 5 14 gate T ng fv 3 1 3 T tq 5 14 gate F gate T
fv 3 1 3 T tp 5 14 F gate T ng fv 3 1 3 T tq 5 14 gate T fv 3 1 3 T tp 5 15 gate T ng fv 3 1 3 T tq 5 15 gate F gate T
fv 3 1 3 T tp 5 15 F gate T ng fv 3 1 3 T tq 5 15 gate T fv 3 2 3 T tq 5 12 gate T ng fv 3 2 3 T tp 5 12 gate F gate T
fv 3 2 3 T tq 5 12 F gate T ng fv 3 2 3 T tp 5 12 gate T fv 3 2 3 T tq 5 13 gate T ng fv 3 2 3 T tp 5 13 gate F gate T
fv 3 2 3 T tq 5 13 F gate T ng fv 3 2 3 T tp 5 13"

/-- Names, chunk 8. -/
def namesB8 : List V := prefix_terms% V V "
gate T fv 3 2 3 T tp 5 13 gate T ng fv 3 2 3 T tq 5 13 gate F gate T fv 3 2 3 T tp 5 13 F gate T ng fv 3 2 3 T tq 5 13
gate T fv 5 0 4 T tp 5 8 gate T ng fv 5 0 4 T tq 5 8 gate F gate T fv 5 0 4 T tp 5 8 F gate T ng fv 5 0 4 T tq 5 8
gate T ng fv 3 2 5 T tq 5 11 gate T fv 3 2 5 T tp 5 11 gate F gate T fv 3 2 5 T tp 5 11 F gate T ng fv 3 2 5 T tq 5 11
gate T ng fv 3 2 5 T tp 5 11 gate T fv 3 2 5 T tq 5 11 gate F gate T fv 3 2 5 T tq 5 11 F gate T ng fv 3 2 5 T tp 5 11
gate T fv 7 0 4 T tq 5 19 gate T ng fv 7 0 4 T tp 5 19 gate F gate T fv 7 0 4 T tq 5 19 F gate T ng fv 7 0 4 T tp 5 19
gate F gate T fv 7 0 4 T tp 5 19 F gate T ng fv 7 0 4 T tq 5 19 gate T ng fv 4 0 6 T tp 4 5 gate T fv 4 0 6 T tq 4 5
gate F gate T fv 4 0 6 T tq 4 5 F gate T ng fv 4 0 6 T tp 4 5 gate T ng fv 4 0 5 T tp 5 9 gate F gate T fv 4 0 5 T tq
5 9 F gate T ng fv 4 0 5 T tp 5 9 gate T fv 4 0 5 T tq 5 11 gate T ng fv 4 0 5 T tp 5 11 gate F gate T fv 4 0 5 T tq 5
11 F gate T ng fv 4 0 5 T tp 5 11 gate F gate F gate T fv 2 1 4 T kv 2 4 14 F gate T ng fv 2 1 4 T ng kv 2 4 14 T tp 5
7 gate F gate F gate F gate T fv 2 1 4 T kv 2 4 14 F gate T ng fv 2 1 4 T ng kv 2 4 14 T tp 5 7 F gate F gate F gate T
fv 2 1 4 T ng kv 2 4 14 F gate T kv 2 4 14 T ng fv 2 1 4 T tq 5 7 gate T fv 4 0 5 T tp 5 19 gate T ng fv 4 0 5 T tq 5
19 gate F gate T fv 4 0 5 T tp 5 19 F gate T ng fv 4 0 5 T tq 5 19 gate T ng fv 7 0 6 T tq 5 13 gate T fv 7 0 6 T tp 5
13 gate F gate T fv 7 0 6 T tp 5 13 F gate T ng fv 7 0 6 T tq 5 13 gate T ng fv 7 0 6 T tp 5 13 gate T fv 7 0 6 T tq 5
13 gate F gate T fv 7 0 6 T tq 5 13 F gate T ng fv 7 0 6 T tp 5 13 gate T ng fv 7 0 6 T tq 5 14 gate T fv 7 0 6 T tp 5
14 gate F gate T fv 7 0 6 T tp 5 14 F gate T ng fv 7 0 6 T tq 5 14 gate T ng fv 4 2 6 T tq 5 11 gate T fv 4 2 6 T tp 5
11 gate F gate T fv 4 2 6 T tp 5 11 F gate T ng fv 4 2 6 T tq 5 11 gate T fv 4 2 6 T tq 5 11 gate F gate T fv 4 2 6 T
tq 5 11 F gate T ng fv 4 2 6 T tp 5 11 gate T fv 5 2 6 T tp 5 11 gate T ng fv 5 2 6 T tq 5 11 gate F gate T fv 5 2 6 T
tp 5 11 F gate T ng fv 5 2 6 T tq 5 11 gate T fv 5 2 6 T tp 5 12 gate T ng fv 5 2 6 T tq 5 12 gate F gate T fv 5 2 6 T
tp 5 12 F gate T ng fv 5 2 6 T tq 5 12 gate T kv 2 5 13 T tq 6 16 gate T ng kv 2 5 13 T tp 6 16 gate F gate T kv 2 5
13 T tq 6 16 F gate T ng kv 2 5 13 T tp 6 16 gate T fv 3 2 3 T tq 6 19 gate T ng fv 3 2 3 T tp 6 19 gate F gate T fv 3
2 3 T tq 6 19 F gate T ng fv 3 2 3 T tp 6 19 gate T ng fv 0 3 5 T tq 7 13 gate T fv 0 3 5 T tp 7 13 gate F gate T fv 0
3 5 T tp 7 13 F gate T ng fv 0 3 5 T tq 7 13 gate T fv 0 3 5 T tq 7 20 gate T ng fv 0 3 5 T tp 7 20 gate F gate T fv 0
3 5 T tq 7 20 F gate T ng fv 0 3 5 T tp 7 20 gate T ng fv 1 2 3 T tq 7 13 gate T fv 1 2 3 T tp 7 13 gate F gate T fv 1
2 3 T tp 7 13 F gate T ng fv 1 2 3 T tq 7 13 gate T fv 1 2 6 T tq 7 13 gate F gate T fv 1 2 6 T tq 7 13 F gate T ng fv
1 2 6 T tp 7 13 gate T ng fv 1 2 6 T tq 7 20 gate F gate T fv 1 2 6 T tp 7 20 F gate T ng fv 1 2 6 T tq 7 20 gate T fv
2 1 3 T tp 7 11 gate T ng fv 2 1 3 T tq 7 11 gate F gate T fv 2 1 3 T tp 7 11 F gate T ng fv 2 1 3 T tq 7 11 gate F
gate T fv 2 1 4 T tq 7 14 F gate T ng fv 2 1 4 T tp 7 14 gate T fv 2 1 4 T tp 7 14 gate T ng fv 2 1 4 T tq 7 14 gate F
gate T fv 2 1 4 T tp 7 14 F gate T ng fv 2 1 4 T tq 7 14 gate T ng fv 2 3 4 T tp 7 11 gate T fv 2 3 4 T tq 7 11 gate F
gate T fv 2 3 4 T tq 7 11 F gate T ng fv 2 3 4 T tp 7 11 gate T ng fv 4 0 5 T tp 7 9 gate F gate T fv 4 0 5 T tq 7 9 F
gate T ng fv 4 0 5 T tp 7 9 gate T fv 5 2 6 T tp 7 13 gate F gate T fv 5 2 6 T tp 7 13 F gate T ng fv 5 2 6 T tq 7 13
gate T fv 5 2 6 T tq 7 20 gate F gate T fv 5 2 6 T tq 7 20 F gate T ng fv 5 2 6 T tp 7 20 gate T fv 7 1 4 T tq 7 14
gate T ng fv 7 1 4 T tp 7 14 gate F gate T fv 7 1 4 T tq 7 14 F gate T ng fv 7 1 4 T tp 7 14 gate T fv 1 3 4 T tq 8 14
gate T ng fv 1 3 4 T tp 8 14 gate F gate T fv 1 3 4 T tq 8 14 F gate T ng fv 1 3 4 T tp 8 14 gate T ng fv 1 2 6 T tp 8
20 gate F gate T fv 1 2 6 T tq 8 20 F gate T ng fv 1 2 6 T tp 8 20 gate T fv 2 1 3 T tq 8 14 gate T ng fv 2 1 3 T tp 8
14 gate F gate T fv 2 1 3 T tq 8 14 F gate T ng fv 2 1 3 T tp 8 14 gate T fv 2 1 3 T tq 8 16 gate T ng fv 2 1 3 T tp 8
16 gate F gate T fv 2 1 3 T tq 8 16 F gate T ng fv 2 1 3 T tp 8 16 gate T fv 2 1 4 T tq 8 19 gate T ng fv 2 1 4 T tp 8
19 gate F gate T fv 2 1 4 T tq 8 19 F gate T ng fv 2 1 4 T tp 8 19 gate T kv 6 11 19 T tp 8 12 gate T ng kv 6 11 19 T
tq 8 12 gate F gate T kv 6 11 19 T tp 8 12 F gate T ng kv 6 11 19 T tq 8 12 gate T fv 3 1 3 T tq 8 11 gate T ng fv 3 1
3 T tp 8 11 gate F gate T fv 3 1 3 T tq 8 11 F gate T ng fv 3 1 3 T tp 8 11 gate T fv 3 1 3 T tp 8 14 gate T ng fv 3 1
3 T tq 8 14 gate F gate T fv 3 1 3 T tp 8 14 F gate T ng fv 3 1 3 T tq 8 14 gate T ng fv 7 0 6 T tq 8 14 gate T fv 7 0
6 T tp 8 14 gate F gate T fv 7 0 6 T tp 8 14 F gate T ng fv 7 0 6 T tq 8 14 gate T fv 4 2 6 T tq 8 19 gate T ng fv 4 2
6 T tp 8 19 gate F gate T fv 4 2 6 T tq 8 19 F gate T ng fv 4 2 6 T tp 8 19 gate T ng fv 2 1 3 T tq 9 14 gate F gate T
fv 2 1 3 T tp 9 14 F gate T ng fv 2 1 3 T tq 9 14 gate T ng fv 5 0 2 T tq 9 14 gate T fv 5 0 2 T tp 9 14 gate F gate T
fv 5 0 2 T tp 9 14 F gate T ng fv 5 0 2 T tq 9 14 gate T ng fv 5 0 2 T tp 9 14 gate T fv 5 0 2 T tq 9 14 gate F gate T
fv 5 0 2 T tq 9 14 F gate T ng fv 5 0 2 T tp 9 14 gate T kv 2 5 13 T tp 10 16 gate T ng kv 2 5 13 T tq 10 16 gate F
gate T kv 2 5 13 T tp 10 16 F gate T ng kv 2 5 13 T tq 10 16 gate T kv 2 5 13 T tq 11 15 gate T ng kv 2 5 13 T tp 11
15 gate F gate T kv 2 5 13 T tq 11 15 F gate T ng kv 2 5 13 T tp 11 15 gate T ng fv 2 3 4 T tp 11 14 gate T fv 2 3 4 T
tq 11 14 gate F gate T fv 2 3 4 T tq 11 14 F gate T ng fv 2 3 4 T tp 11 14 gate T ng fv 7 0 6 T tp 1 11 gate T fv 7 0
6 T tq 1 11 gate F gate T fv 7 0 6 T tq 1 11 F gate T ng fv 7 0 6 T tp 1 11 gate T fv 3 1 2 T tq 11 19 gate F gate T
fv 3 1 2 T tq 11 19 F gate T ng fv 3 1 2 T tp 11 19 gate T fv 3 1 2 T tp 11 19 gate T ng fv 3 1 2 T tq 11 19 gate F
gate T fv 3 1 2 T tp 11 19 F gate T ng fv 3 1 2 T tq 11 19 gate T fv 3 2 3 T tq 11 12 gate T ng fv 3 2 3 T tp 11 12
gate F gate T fv 3 2 3 T tq 11 12 F gate T ng fv 3 2 3 T tp 11 12 gate T ng fv 3 3 5 T tq 11 12 gate T fv 3 3 5 T tp
11 12 gate F gate T fv 3 3 5 T tp 11 12 F gate T ng fv 3 3 5 T tq 11 12 gate T ng fv 3 3 5 T tp 11 12 gate T fv 3 3 5
T tq 11 12 gate F gate T fv 3 3 5 T tq 11 12 F gate T ng fv 3 3 5 T tp 11 12 gate F gate T fv 3 3 5 T tp 11 19 F gate
T ng fv 3 3 5 T tq 11 19 gate T ng fv 3 2 5 T tp 11 12 gate T fv 3 2 5 T tq 11 12 gate F gate T fv 3 2 5 T tq 11 12 F
gate T ng fv 3 2 5 T tp 11 12 gate T fv 3 2 5 T tq 11 14 gate T ng fv 3 2 5 T tp 11 14 gate F gate T fv 3 2 5 T tq 11
14 F gate T ng fv 3 2 5 T tp 11 14 gate T fv 3 2 5 T tp 11 14 gate T ng fv 3 2 5 T tq 11 14 gate F gate T fv 3 2 5 T
tp 11 14 F gate T ng fv 3 2 5 T tq 11 14 gate T fv 4 0 6 T tq 11 19 gate T ng fv 4 0 6 T tp 11 19 gate F gate T fv 4 0
6 T tq 11 19 F gate T ng fv 4 0 6 T tp 11 19 gate T fv 5 0 6 T tp 11 14 gate F gate T fv 5 0 6 T tp 11 14 F gate T ng
fv 5 0 6 T tq 11 14 gate T fv 4 2 5 T tq 11 14 gate T ng fv 4 2 5 T tp 11 14 gate F gate T fv 4 2 5 T tq 11 14 F gate
T ng fv 4 2 5 T tp 11 14 gate T fv 4 2 5 T tp 11 14 gate T ng fv 4 2 5 T tq 11 14 gate F gate T fv 4 2 5 T tp 11 14 F
gate T ng fv 4 2 5 T tq 11 14 gate T fv 4 2 5 T tq 11 15 gate F gate T fv 4 2 5 T tq 11 15 F gate T ng fv 4 2 5 T tp
11 15 gate T kv 6 11 19 T tq 12 14 gate T ng kv 6 11 19 T tp 12 14 gate F gate T kv 6 11 19 T tq 12 14 F gate T ng kv
6 11 19 T tp 12 14 gate T kv 6 11 19 T tp 12 14 gate T ng kv 6 11 19 T tq 12 14 gate F gate T kv 6 11 19 T tp 12 14 F
gate T ng kv 6 11 19 T tq 12 14 gate T kv 6 11 19 T tq 12 15 gate T ng kv 6 11 19 T tp 12 15 gate F gate T kv 6 11 19
T tq 12 15 F gate T ng kv 6 11 19 T tp 12 15 gate T fv 3 2 3 T tp 12 13 gate T ng fv 3 2 3 T tq 12 13 gate F gate T fv
3 2 3 T tp 12 13 F gate T ng fv 3 2 3 T tq 12 13 gate T fv 3 2 3 T tp 12 14 gate T ng fv 3 2 3 T tq 12 14 gate F gate
T fv 3 2 3 T tp 12 14 F gate T ng fv 3 2 3 T tq 12 14 gate T fv 3 2 3 T tq 12 16 gate T ng fv 3 2 3 T tp 12 16 gate F
gate T fv 3 2 3 T tq 12 16 F gate T ng fv 3 2 3 T tp 12 16 gate T fv 3 2 3 T tp 12 16 gate T ng fv 3 2 3 T tq 12 16
gate F gate T fv 3 2 3 T tp 12 16 F gate T ng fv 3 2 3 T tq 12 16 gate T ng fv 7 0 4 T tq 12 13 gate T fv 7 0 4 T tp
12 13 gate F gate T fv 7 0 4 T tp 12 13 F gate T ng fv 7 0 4 T tq 12 13 gate T fv 7 0 4 T tp 12 19 gate T ng fv 7 0 4
T tq 12 19 gate F gate T fv 7 0 4 T tp 12 19 F gate T ng fv 7 0 4 T tq 12 19"

/-- Names, chunk 9. -/
def namesB9 : List V := prefix_terms% V V "
gate T fv 5 0 6 T tp 12 14 gate F gate T fv 5 0 6 T tp 12 14 F gate T ng fv 5 0 6 T tq 12 14 gate T fv 7 0 6 T tq 12
19 gate T ng fv 7 0 6 T tp 12 19 gate F gate T fv 7 0 6 T tq 12 19 F gate T ng fv 7 0 6 T tp 12 19 gate T fv 7 0 6 T
tp 12 19 gate T ng fv 7 0 6 T tq 12 19 gate F gate T fv 7 0 6 T tp 12 19 F gate T ng fv 7 0 6 T tq 12 19 gate T ng fv
0 2 5 T tq 13 14 gate F gate T fv 0 2 5 T tp 13 14 F gate T ng fv 0 2 5 T tq 13 14 gate T ng fv 1 2 3 T tq 13 15 gate
T fv 1 2 3 T tp 13 15 gate F gate T fv 1 2 3 T tp 13 15 F gate T ng fv 1 2 3 T tq 13 15 gate T fv 1 2 3 T tq 13 20
gate F gate T fv 1 2 3 T tq 13 20 F gate T ng fv 1 2 3 T tp 13 20 gate T ng kv 2 5 13 T tp 11 13 gate T kv 2 5 13 T tq
11 13 gate F gate T kv 2 5 13 T tq 11 13 F gate T ng kv 2 5 13 T tp 11 13 gate T kv 2 5 13 T tp 13 16 gate F gate T kv
2 5 13 T tp 13 16 F gate T ng kv 2 5 13 T tq 13 16 gate T fv 3 2 3 T tq 13 14 gate T ng fv 3 2 3 T tp 13 14 gate F
gate T fv 3 2 3 T tq 13 14 F gate T ng fv 3 2 3 T tp 13 14 gate T fv 3 2 3 T tp 13 14 gate T ng fv 3 2 3 T tq 13 14
gate F gate T fv 3 2 3 T tp 13 14 F gate T ng fv 3 2 3 T tq 13 14 gate T ng fv 5 2 6 T tq 13 16 gate T fv 5 2 6 T tp
13 16 gate F gate T fv 5 2 6 T tp 13 16 F gate T ng fv 5 2 6 T tq 13 16 gate T ng fv 0 2 6 T tq 5 14 gate T fv 0 2 6 T
tp 5 14 gate F gate T fv 0 2 6 T tp 5 14 F gate T ng fv 0 2 6 T tq 5 14 gate T ng fv 0 2 6 T tp 11 14 gate T fv 0 2 6
T tq 11 14 gate F gate T fv 0 2 6 T tq 11 14 F gate T ng fv 0 2 6 T tp 11 14 gate T fv 1 2 6 T tp 5 14 gate T ng fv 1
2 6 T tq 5 14 gate F gate T fv 1 2 6 T tp 5 14 F gate T ng fv 1 2 6 T tq 5 14 gate T fv 1 2 6 T tq 13 14 gate T ng fv
1 2 6 T tp 13 14 gate F gate T fv 1 2 6 T tq 13 14 F gate T ng fv 1 2 6 T tp 13 14 gate T fv 7 0 4 T tq 14 19 gate T
ng fv 7 0 4 T tp 14 19 gate F gate T fv 7 0 4 T tq 14 19 F gate T ng fv 7 0 4 T tp 14 19 gate T fv 7 0 4 T tp 14 19
gate T ng fv 7 0 4 T tq 14 19 gate F gate T fv 7 0 4 T tp 14 19 F gate T ng fv 7 0 4 T tq 14 19 gate T fv 4 0 6 T tq
14 19 gate T ng fv 4 0 6 T tp 14 19 gate F gate T fv 4 0 6 T tq 14 19 F gate T ng fv 4 0 6 T tp 14 19 gate T fv 4 0 6
T tp 14 19 gate T ng fv 4 0 6 T tq 14 19 gate F gate T fv 4 0 6 T tp 14 19 F gate T ng fv 4 0 6 T tq 14 19 gate T fv 5
2 6 T tp 5 14 gate T ng fv 5 2 6 T tq 5 14 gate F gate T fv 5 2 6 T tp 5 14 F gate T ng fv 5 2 6 T tq 5 14 gate T ng
fv 4 2 6 T tp 11 14 gate T fv 4 2 6 T tq 11 14 gate F gate T fv 4 2 6 T tq 11 14 F gate T ng fv 4 2 6 T tp 11 14 gate
T fv 5 2 6 T tq 11 14 gate T ng fv 5 2 6 T tp 11 14 gate F gate T fv 5 2 6 T tq 11 14 F gate T ng fv 5 2 6 T tp 11 14
gate T fv 2 3 4 T tq 15 19 gate T ng fv 2 3 4 T tp 15 19 gate F gate T fv 2 3 4 T tq 15 19 F gate T ng fv 2 3 4 T tp
15 19 gate F gate F gate T fv 2 3 4 T kv 2 5 13 F gate T ng fv 2 3 4 T ng kv 2 5 13 T tq 11 15 gate F gate F gate T fv
2 3 4 T ng kv 2 5 13 F gate T kv 2 5 13 T ng fv 2 3 4 T tp 11 15 gate F gate F gate F gate T fv 2 3 4 T kv 2 5 13 F
gate T ng fv 2 3 4 T ng kv 2 5 13 T tq 11 15 F gate F gate F gate T fv 2 3 4 T ng kv 2 5 13 F gate T kv 2 5 13 T ng fv
2 3 4 T tp 11 15 gate T fv 3 2 3 T tq 16 19 gate T ng fv 3 2 3 T tp 16 19 gate F gate T fv 3 2 3 T tq 16 19 F gate T
ng fv 3 2 3 T tp 16 19 gate T fv 3 2 3 T tp 16 19 gate T ng fv 3 2 3 T tq 16 19 gate F gate T fv 3 2 3 T tp 16 19 F
gate T ng fv 3 2 3 T tq 16 19 gate T ng fv 5 2 6 T tp 16 20 gate T fv 5 2 6 T tq 16 20 gate F gate T fv 5 2 6 T tq 16
20 F gate T ng fv 5 2 6 T tp 16 20 gate F gate T kv 6 11 19 T tp 5 19 F gate T ng kv 6 11 19 T tq 5 19 gate T ng fv 7
4 6 T tp 5 19 gate T fv 7 4 6 T tq 5 19 gate F gate T fv 7 4 6 T tq 5 19 F gate T ng fv 7 4 6 T tp 5 19 gate T ng fv 0
2 5 T tp 4 21 gate F gate T fv 0 2 5 T tq 4 21 F gate T ng fv 0 2 5 T tp 4 21 gate T ng fv 1 4 6 T tq 3 21 gate T fv 1
4 6 T tp 3 21 gate F gate T fv 1 4 6 T tp 3 21 F gate T ng fv 1 4 6 T tq 3 21 gate T ng fv 2 1 4 T tq 3 21 gate F gate
T fv 2 1 4 T tp 3 21 F gate T ng fv 2 1 4 T tq 3 21 gate T ng fv 3 2 3 T tp 1 21 gate T fv 3 2 3 T tq 1 21 gate F gate
T fv 3 2 3 T tq 1 21 F gate T ng fv 3 2 3 T tp 1 21 gate F gate T kv 6 11 19 T tp 3 21 F gate T ng kv 6 11 19 T tq 3
21 gate T fv 2 1 3 T tp 19 21 gate T ng fv 2 1 3 T tq 19 21 gate F gate T fv 2 1 3 T tp 19 21 F gate T ng fv 2 1 3 T
tq 19 21 gate T fv 3 1 3 T tp 8 21 gate T ng fv 3 1 3 T tq 8 21 gate F gate T fv 3 1 3 T tp 8 21 F gate T ng fv 3 1 3
T tq 8 21 gate T fv 3 1 3 T tp 14 21 gate T ng fv 3 1 3 T tq 14 21 gate F gate T fv 3 1 3 T tp 14 21 F gate T ng fv 3
1 3 T tq 14 21 gate T fv 3 2 3 T tq 13 21 gate T ng fv 3 2 3 T tp 13 21 gate F gate T fv 3 2 3 T tq 13 21 F gate T ng
fv 3 2 3 T tp 13 21 gate T ng fv 3 3 5 T tp 14 21 gate T fv 3 3 5 T tq 14 21 gate F gate T fv 3 3 5 T tq 14 21 F gate
T ng fv 3 3 5 T tp 14 21 gate T ng fv 3 2 5 T tq 11 21 gate T fv 3 2 5 T tp 11 21 gate F gate T fv 3 2 5 T tp 11 21 F
gate T ng fv 3 2 5 T tq 11 21 gate T fv 7 0 4 T tq 19 21 gate T ng fv 7 0 4 T tp 19 21 gate F gate T fv 7 0 4 T tq 19
21 F gate T ng fv 7 0 4 T tp 19 21 gate T fv 2 1 3 T tp 11 22 gate T ng fv 2 1 3 T tq 11 22 gate F gate T fv 2 1 3 T
tp 11 22 F gate T ng fv 2 1 3 T tq 11 22 gate T lv 1 2 3 0 6 T tp 14 22 gate F gate T lv 1 2 3 0 6 T tp 14 22 F gate T
ng lv 1 2 3 0 6 T tq 14 22 gate T ng fv 7 0 6 T tp 14 22 gate T fv 7 0 6 T tq 14 22 gate F gate T fv 7 0 6 T tq 14 22
F gate T ng fv 7 0 6 T tp 14 22 gate T ng fv 1 2 6 T tq 1 25 gate T fv 1 2 6 T tp 1 25 gate F gate T fv 1 2 6 T tp 1
25 F gate T ng fv 1 2 6 T tq 1 25 gate T ng fv 1 2 6 T tp 1 25 gate T fv 1 2 6 T tq 1 25 gate F gate T fv 1 2 6 T tq 1
25 F gate T ng fv 1 2 6 T tp 1 25 gate T fv 1 2 6 T tq 5 25 gate T ng fv 1 2 6 T tp 5 25 gate F gate T fv 1 2 6 T tq 5
25 F gate T ng fv 1 2 6 T tp 5 25 gate T fv 1 2 6 T tp 5 25 gate T ng fv 1 2 6 T tq 5 25 gate F gate T fv 1 2 6 T tp 5
25 F gate T ng fv 1 2 6 T tq 5 25 gate T kv 6 11 19 T tp 12 25 gate T ng kv 6 11 19 T tq 12 25 gate F gate T kv 6 11
19 T tp 12 25 F gate T ng kv 6 11 19 T tq 12 25 gate T ng fv 4 2 6 T tp 11 25 gate T fv 4 2 6 T tq 11 25 gate F gate T
fv 4 2 6 T tq 11 25 F gate T ng fv 4 2 6 T tp 11 25 gate T fv 1 2 3 T tp 13 28 gate F gate T fv 1 2 3 T tp 13 28 F
gate T ng fv 1 2 3 T tq 13 28 gate T ng fv 3 2 3 T tp 1 28 gate T fv 3 2 3 T tq 1 28 gate F gate T fv 3 2 3 T tq 1 28
F gate T ng fv 3 2 3 T tp 1 28 gate F gate T kv 6 11 19 T tp 3 28 F gate T ng kv 6 11 19 T tq 3 28 gate T fv 3 2 5 T
tp 1 28 gate T ng fv 3 2 5 T tq 1 28 gate F gate T fv 3 2 5 T tp 1 28 F gate T ng fv 3 2 5 T tq 1 28 gate T fv 3 2 3 T
tq 13 28 gate T ng fv 3 2 3 T tp 13 28 gate F gate T fv 3 2 3 T tq 13 28 F gate T ng fv 3 2 3 T tp 13 28 gate T ng fv
3 2 5 T tq 11 28 gate T fv 3 2 5 T tp 11 28 gate F gate T fv 3 2 5 T tp 11 28 F gate T ng fv 3 2 5 T tq 11 28 gate T
fv 7 0 4 T tq 19 28 gate T ng fv 7 0 4 T tp 19 28 gate F gate T fv 7 0 4 T tq 19 28 F gate T ng fv 7 0 4 T tp 19 28
gate T fv 2 3 4 T tp 19 29 gate F gate T fv 2 3 4 T tp 19 29 F gate T ng fv 2 3 4 T tq 19 29 gate T ng fv 5 2 6 T tq
20 30 gate T fv 5 2 6 T tp 20 30 gate F gate T fv 5 2 6 T tp 20 30 F gate T ng fv 5 2 6 T tq 20 30 gate T kv 2 5 13 T
tq 3 31 gate F gate T kv 2 5 13 T tq 3 31 F gate T ng kv 2 5 13 T tp 3 31 gate T ng kv 2 5 13 T tq 3 31 gate F gate T
kv 2 5 13 T tp 3 31 F gate T ng kv 2 5 13 T tq 3 31 gate T kv 2 5 13 T tq 19 31 gate T ng kv 2 5 13 T tp 19 31 gate F
gate T kv 2 5 13 T tq 19 31 F gate T ng kv 2 5 13 T tp 19 31 gate T kv 2 5 13 T tp 19 31 gate T ng kv 2 5 13 T tq 19
31 gate F gate T kv 2 5 13 T tp 19 31 F gate T ng kv 2 5 13 T tq 19 31 gate T ng fv 3 2 3 T tp 1 31 gate T fv 3 2 3 T
tq 1 31 gate F gate T fv 3 2 3 T tq 1 31 F gate T ng fv 3 2 3 T tp 1 31 gate F gate T kv 6 11 19 T tp 3 31 F gate T ng
kv 6 11 19 T tq 3 31 gate T ng fv 2 3 4 T tp 11 31 gate T fv 2 3 4 T tq 11 31 gate F gate T fv 2 3 4 T tq 11 31 F gate
T ng fv 2 3 4 T tp 11 31 gate T kv 6 11 19 T tq 12 31 gate T ng kv 6 11 19 T tp 12 31 gate F gate T kv 6 11 19 T tq 12
31 F gate T ng kv 6 11 19 T tp 12 31 gate T kv 6 11 19 T tp 12 31 gate T ng kv 6 11 19 T tq 12 31 gate F gate T kv 6
11 19 T tp 12 31 F gate T ng kv 6 11 19 T tq 12 31 gate T ng fv 4 0 6 T tq 3 31 gate F gate T fv 4 0 6 T tp 3 31 F
gate T ng fv 4 0 6 T tq 3 31 gate T fv 3 2 3 T tq 13 31 gate T ng fv 3 2 3 T tp 13 31 gate F gate T fv 3 2 3 T tq 13
31 F gate T ng fv 3 2 3 T tp 13 31 gate T ng fv 3 2 5 T tq 5 31 gate T fv 3 2 5 T tp 5 31 gate F gate T fv 3 2 5 T tp
5 31 F gate T ng fv 3 2 5 T tq 5 31 gate T ng fv 3 2 5 T tp 5 31 gate T fv 3 2 5 T tq 5 31 gate F gate T fv 3 2 5 T tq
5 31 F gate T ng fv 3 2 5 T tp 5 31 gate T ng fv 3 3 5 T tq 14 31 gate T fv 3 3 5 T tp 14 31 gate F gate T fv 3 3 5 T
tp 14 31 F gate T ng fv 3 3 5 T tq 14 31 gate T ng fv 3 2 5 T tq 11 31"

/-- Names, chunk 10. -/
def namesB10 : List V := prefix_terms% V V "
gate T fv 3 2 5 T tp 11 31 gate F gate T fv 3 2 5 T tp 11 31 F gate T ng fv 3 2 5 T tq 11 31 gate T fv 7 0 4 T tq 19
31 gate T ng fv 7 0 4 T tp 19 31 gate F gate T fv 7 0 4 T tq 19 31 F gate T ng fv 7 0 4 T tp 19 31 gate T fv 4 0 6 T
tp 19 31 gate T ng fv 4 0 6 T tq 19 31 gate F gate T fv 4 0 6 T tp 19 31 F gate T ng fv 4 0 6 T tq 19 31"

/-- Rows, chunk 0. -/
noncomputable def rowsB0 : List Nat := nats% "
0x7000500000016 0x27002500000016 0x1e000500050000000600020001000000060009 0x1c000700050000000600020001000000060009
0xe002100060000000700030002000000060009 0xc002300060000000700030002000000060009
0x26000b00060002000600040003000200060009 0x24000900060002000600040003000200060009
0x8002500060002000600040003000200060009 0xa002700060002000600040003000200060009
0x16002900060004000700060003000000060009 0x14002b00060004000700060003000000060009 0x37003500000016 0x47004500000016
0x4003600060002000300020001000000060009 0x36000700060002000300020001000000060009 0x4f004d00000016 0x53005100000016
0x2e001400030002000600040003000000060009 0x14002d00030002000600040003000000060009
0xc003100050002000300020001000000060009 0xc003200050002000300020001000000060009
0x16000c006f00040000000700060003000200060009 0x14000e006d00040000000700060003000200060009 0x510003097a00000015
0x100a0d00000015 0x120a0f00000015 0xa0c0a0e0a1000000015 0x140a1300000015 0x160a1500000015 0xa120a140a1600000015
0x140a1900000015 0x160a1b00000015 0xa180a1a0a1c00000015 0x6c0a1f00000015 0x6e0a2100000015 0xa1e0a200a2200000015
0x6c0a2500000015 0x6e0a2700000015 0xa240a260a2800000015 0x140a2b00000015 0x160a2d00000015 0xa2a0a2c0a2e00000015
0x140a3100000015 0x160a3300000015 0xa300a320a3400000015 0x140a3700000015 0x160a3900000015 0xa360a380a3a00000015
0x140a3d00000015 0x132012a0a2300ed000d000b0003000100040005000e 0x130012c0a2900ef000d000b0003000100040005000e
0x1400aad0a1d012b0013000b0003000100040005000e 0x13e0aab0a17012d0013000b0003000100040005000e 0x520b2d00000015
0x1220b2f00000015 0xb2c0b2e0b3000000015 0x4c0b3300000015 0x12c0b3500000015 0xb320b340b3600000015 0xa0b3900000015
0x12c0b3b00000015 0xb380b3a0b3c00000015 0x12e012a0137000e000c000b000100040005000e 0x180b3f00000015 0x1a0b4100000015
0xb3e0b400b4200000015 0x180b4500000015 0x1a0b4700000015 0xb440b460b4800000015
0xb49012a01410013000c000b000100040005000e 0xb43012c013f0013000c000b000100040005000e
0x1360b3d0139000f000e000b000100040005000e 0x12a0b4b00000015 0x620b4d00000015 0xc140c160c1800000015 0x440c1b00000015
0x16c0c1d00000015 0xc1a0c1c0c1e00000015 0x18100050c2000000015 0xc210c2300000015 0x17300470c2400000015
0xc250c2700000015 0x1620c2900000015 0x1600c2b00000015 0xc280c2a0c2c00000015 0x1600c2f00000015 0x1620c3100000015
0xc2e0c300c3200000015 0x17700110c3400000015 0xc350c3700000015 0x17700130c3800000015 0xc390c3b00000015
0x182016e0014000e0005000000050005000e 0x17a015e015b001200090008000000050005000e
0x1800ab10a4701610013000b0003000100050005000e 0x17e0aaf0a4d01630013000b0003000100050005000e 0x15500510c3c00000015
0xc3d0c3f00000015 0x4c0c4100000015 0xd030d0500000015 0x1b001200d04000e000d0004000000070005000e
0x1b8012001af0014000d0004000000070005000e 0x1bb00070d0600000015 0xd070d0900000015
0x1b001200d080014000e0004000000070005000e 0x1b801b201550014000e0005000000070005000e
0x1a401a200a2000900080007000000070005000e 0x1a80d0b00000015 0x4e0d0d00000015 0xd0a0d0c0d0e00000015 0x1b00d1300000015
0x520d1500000015 0xd120d140d1600000015 0x1a80d1900000015 0x80d1b00000015 0xd180d1a0d1c00000015
0x1b20d1d01b5000f000e000b000100070005000e 0xd110b310cb4000e00080005000400070005000e 0x1a500730d1e00000015
0xd1f0d2100000015 0x1ad00850d2200000015 0xd230d2500000015 0x1bb00850d2600000015 0xd270d2900000015 0xdd90ddb00000015
0x1f601f40025000f000e000b0007000b0005000e 0x1f801f20027000f000e000b0007000b0005000e
0x1f8002401f5000f000e000b0007000b0005000e 0xa800f6020900010003000000000015000b0006000f
0xa8020a00f900010003000000000015000b0006000f 0xa97020a01c900010008000300000015000b0006000f
0x12c020a016300010005000400010015000b0006000f 0x9fb00f8020d00010003000000000016000b0006000f
0xa8012a021303e70004000000000019000b0006000f 0xa80210012d03e70004000000000019000b0006000f
0x12a021000a703e70004000000000019000b0006000f 0xa7b0210020303e70013000300010019000b0006000f
0xc0d0210020303e70013000500010019000b0006000f 0xcb102160b9e03e7000500040000001d000b0006000f
0xcdd02180dca03e7000e00050000001e000b0006000f 0x1600dc7021d0001001300050000001f000b0006000f
0xdc7021a01630001001300050000001f000b0006000f 0x1aa0d57021b03e7000800070001001f000b0006000f
0xd57021c01a903e7000800070001001f000b0006000f 0x1c801f6021b03e7000f00080001001f000b0006000f
0x1c8021c01f903e7000f00080001001f000b0006000f 0x180ddd00000015 0x1a0ddf00000015 0xddc0dde0de000000015
0x1f40e8900000015 0x860e8b00000015 0xe880e8a0e8c00000015 0x2420e87000f000e000b0007000e0005000e
0x2460e8d01b20010000e000b0007000e0005000e 0xe8d01b202450010000e000b0007000e0005000e
0x1ca025609e800010008000000000015000e0006000f 0xa9d01ca025500010008000300000015000e0006000f
0x136025600c903e70004000100010015000e0006000f 0xac01ca025b00010008000000000016000e0006000f
0x1ca025800af00010008000000000016000e0006000f 0x1b2025a01dd00010009000700010016000e0006000f
0xae0134025f03e70004000000000019000e0006000f 0x9f5025c01dd03e70009000000000019000e0006000f
0xb5901dc025d03e70009000400000019000e0006000f 0x1dc025e0b5203e70009000400000019000e0006000f
0xc1f025c025103e70013000500010019000e0006000f 0x1da026000af03e7000900000000001a000e0006000f
0xd170d3f026303e7000800070001001d000e0006000f 0xd3f02640d1003e7000800070001001d000e0006000f
0xe810268007d03e7000e00050000001e000e0006000f 0x1b202660d6c0001000900070001001e000e0006000f
0xfe024e026d0001001300030000001f000e0006000f 0x1b00d5d026d03e7000800070001001f000e0006000f
0x1b2026c0d5c03e7000800070001001f000e0006000f 0x2240212025d000e000c000b000100190005000e 0x180f1d00000015
0x1a0f1f00000015 0xf1c0f1e0f2000000015 0xf21021002a30013000c000b000100190005000e
0x294025c02110011000e000b000100190005000e 0x260f2300000015 0x2120f2500000015 0xf220f240f2600000015
0x2760f27025d000f000e000b000700190005000e 0x114018d03e7000500030001001900190006000f 0x23d003d0f2800000015
0xf290f2b00000015 0x160f2d00000015 0x140f2f00000015 0xf2c0f2e0f3000000015
0x2a40f330f3102150013000b00030001001c0005000e 0xc0f3500000015 0xe0f3700000015 0xf340f360f3800000015
0x23e01160f3902a50013000d00030001001c0005000e 0x140f3b00000015 0x160f3d00000015 0xf3a0f3c0f3e00000015 0xe0f4100000015
0x3880386038403820380037e037c037a03780376084d00000011 0x123038b0003000500020001000400050010
0x12d038b0003000500020001000400050010 0x131038d0002000100030005000400050010 0x38c038a084f00000011
0x121038f0002000100030000000400050010 0x12b038f0002000100030000000400050010 0x9f03910003000000020001000400050010
0xb903910003000000020001000400050010 0x13d03930006000100030000000400050010 0x9f03950003000000060001000400050010
0x11d03950003000000060001000400050010 0x13703970006000100020000000400050010 0x9f03990002000000060001000400050010
0x11d03990002000000060001000400050010 0x137039b0006000300020000000400050010 0xd9039d0002000000060003000400050010
0x12b039d0002000000060003000400050010 0x137039f0006000300020001000400050010 0x12103a10002000100060003000400050010
0x12b03a10002000100060003000400050010 0x3a0039e039c039a03980396039403920390038e085100000011
0x84c02c3001d00730006004f000400030012 0x85002c5001d0072007000160059000400030012
0x84c02c5001d007200700016004f000400030012 0x1af048f0005000600020004000700050010 0x1b704910002000400050006000700050010
0x490048e048c048a04880486048404820480047e086100000011 0x85e02d3005d004f0030000b000700030012
0x86002d5005d004e004c0034000f000700030012 0x86002d3005d004d0030000f000700030012 0x1a304930002000100030000000800050010
0x1c904950003000000020001000800050010 0x1a304970006000100030000000800050010 0x15904990003000000060001000800050010
0x19b049b0006000100020000000800050010 0x159049d0002000000060001000800050010 0x1c9049f0006000300020000000800050010
0x15904a10002000000060003000800050010 0x1c904a30006000300020001000800050010 0x1a304a50002000100060003000800050010
0x4a404a204a0049e049c049a0498049604940492086300000011 0x86202d9008900520050001500a6000800030012
0x86202d700890051001100a6000800030012 0x1fb04a70004000500030000000b00050010 0x1f904a70004000500030000000b00050010
0x12b04a90003000000040005000b00050010 0xf704a90003000000040005000b00050010 0x1fb04ab0006000500030000000b00050010
0x1fd04ab0006000500030000000b00050010 0x1f505970003000500020001000e00050010 0x22b05990002000100030005000e00050010
0x1b105990002000100030005000e00050010 0x1f305990002000100030005000e00050010 0x5980596087500000011
0x87402fd00860084002700070037006400a0000e00030012 0xaf059b0004000100030000000e00050010
0x1b1059b0004000100030000000e00050010 0xff059d0003000000040001000e00050010 0xaf059f0006000100030000000e00050010
0x1b1059f0006000100030000000e00050010 0x16d05a10003000000060001000e00050010 0x1cb05a30006000100040000000e00050010
0x25105a30006000100040000000e00050010 0x16d05a50004000000060001000e00050010 0x24305a70006000300040000000e00050010
0x25105a70006000300040000000e00050010 0x16d05a90004000000060003000e00050010 0x24305ab0006000300040001000e00050010
0x25105ab0006000300040001000e00050010 0x1b105ad0004000100060003000e00050010 0x1e905ad0004000100060003000e00050010
0x5ac05aa05a805a605a405a205a0059e059c059a087700000011 0xaf05af0002000100030000000e00050010
0xc905af0002000100030000000e00050010 0x17d064b0006000100030000001200050010 0x28f064d0003000000060001001200050010
0x17d064f0006000100020000001200050010 0x24b06510002000000060001001200050010 0x1ff06530006000300020000001200050010
0x24b06550002000000060003001200050010 0x1ff06570006000300020001001200050010 0x24b06590002000100060003001200050010
0x6580656065406520650064e064c064a06480646088d00000011 0x88c0059001200020012 0xb5065b0002000100030000001500050010
0x1bd065b0002000100030000001500050010 0xcf065d0003000000020001001500050010 0x20b065d0003000000020001001500050010
0xb5065f0006000100030000001500050010 0x1bd065f0006000100030000001500050010 0x18506610003000000060001001500050010
0xb506630006000100020000001500050010 0x1a106630006000100020000001500050010 0x25706630006000100020000001500050010
0x18506650002000000060001001500050010 0x20b06670006000300020000001500050010 0x25706670006000300020000001500050010
0x18506690002000000060003001500050010 0x20b066b0006000300020001001500050010
0x8a20315003d009700940092004b008a003b001c00030012 0x27b074b0002000400030000001d00050010
0x217074d0003000000020004001d00050010 0x27b074f0006000400030000001d00050010 0x19307510003000000060004001d00050010
0x26507530006000400020000001d00050010 0x19307550002000000060004001d00050010 0x21707570006000300020000001d00050010
0x19307590002000000060003001d00050010 0x217075b0006000300020004001d00050010 0x2a7075d0002000400060003001d00050010
0x75c075a07580756075407520750074e074c074a08a700000011 0x8a6031700810009004f007b00730051001400b7001d00030012
0x2a9075f0002000400060001001e00050010 0x1d707610006000100020004001e00050010 0x2a907630005000400060001001e00050010
0x1d707650006000100050004001e00050010 0x24107670005000400020001001e00050010 0x1d707690002000100050004001e00050010
0x241076b0005000600020001001e00050010 0x267076d0002000100050006001e00050010 0x241076f0005000600020004001e00050010
0x2a907710002000400050006001e00050010 0x770076e076c076a07680766076407620760075e08a900000011
0x21907730003000600040002001e00050010 0x7f9090900000019 0x817090900000019 0x811090b00000019
0x90a0908090609040902090008fe08fc08fa08f808f70000001c
0x8f600660064000e000c0016001400160014003f002f00c803e7000100030084000b0006001a 0x81a000200030001000d000b00050018
0x81c00c70002000003e70010000b00050018 0x81e01ef0002000503e70010000b00050018 0x81b090f00000019 0x803091100000019
0x7fd091300000019 0x803091500000019 0x7fb091700000019 0x82001ed000200040001000d000b00050018 0x821091900000019
0x7fb091b00000019 0x81b091d00000019 0x807091f00000019 0x81b092100000019
0x920091e091c091a09180916091409120910090e090d0000001c
0x90c00660064000e000c0016001400160014003f002f00c803e70001000d004c000b0006001a 0x81d092500000019 0x80f092700000019
0x80b092900000019 0x80f092b00000019"

/-- Rows, chunk 1. -/
noncomputable def rowsB1 : List Nat := nats% "
0x97b097d00000015 0x3e097f00000015 0x8098100000015 0x97e0980098200000015 0x3e098500000015 0xa098700000015
0x9840986098800000015 0x12098b00000015 0x10098d00000015 0x98a098c098e00000015 0x12099100000015 0xa099300000015
0x9900992099400000015 0x14099700000015 0x16099900000015 0x9960998099a00000015 0x5d0009099c00000015 0x99d099f00000015
0x78004e099e00040003000500040003000200060009 0x1409a100000015 0x1609a300000015 0x9a009a209a400000015
0x780052000b00040003000400030002000000060009 0x600066007d00050003000500030002000100060009
0x7e0066006300050003000500030002000100060009 0x160a3f00000015 0xa3c0a3e0a4000000015 0x160a4300000015 0x140a4500000015
0xa420a440a4600000015 0x160a4900000015 0x140a4b00000015 0xa480a4a0a4c00000015 0x6c0a4f00000015 0x6e0a5100000015
0xa4e0a500a5200000015 0xc100730a5400000015 0xa550a5700000015 0x220a5900000015 0x200a5b00000015 0xa580a5a0a5c00000015
0xc00a5f00000015 0xc100850a5e00000015 0x860a6100000015 0xa5f0a6300000015 0xa5e0a600a6200000015
0xce00bb03e7000400010001001500010006000f 0xba00d40a5603e7000900040000001a00010006000f 0x120a6500000015
0xe00a6700000015 0xb4a0b4c0b4e00000015 0x13700610b5000000015 0xb510b5300000015 0x1340b5500000015 0x620b5700000015
0xb540b560b5800000015 0x13a0b5b00000015 0x620b5d00000015 0xb5a0b5c0b5e00000015 0x620b6100000015 0x11e0b6300000015
0xb600b620b6400000015 0x140b6700000015 0x160b6900000015 0xb660b680b6a00000015
0xb6b012a00ee011f000c000b0005000300040005000e 0x140b6d00000015 0x160b6f00000015 0xb6c0b6e0b7000000015 0x140b7300000015
0x160b7500000015 0xb720b740b7600000015 0xe0b7900000015 0xc0b7b00000015 0xb780b7a0b7c00000015 0x15a0c4300000015
0xc400c420c4400000015 0x15700090c4600000015 0xc470c4900000015 0x4c0c4b00000015 0x1700c4d00000015 0xc4a0c4c0c4e00000015
0x17f004f0c5000000015 0xc510c5300000015 0x1600c5500000015 0x80c5700000015 0xc540c560c5800000015 0x220c5b00000015
0x200c5d00000015 0xc5a0c5c0c5e00000015 0x17601620c5f0010000b0005000100050005000e
0x16e01620167000e000c000b000100050005000e 0xc63016001810013000c000b000100050005000e
0xc610162017f0013000c000b000100050005000e 0x1700c59016d000f000e000b000100050005000e
0x16e0c590173000f000e000b000100050005000e 0x2011c016f000e00050004000200050005000e
0x1800b7d00f201690013000d0004000300050005000e 0x16a0b7d00f2017f0013000d0004000300050005000e 0x15a0c6500000015
0x1b401a601ab000f000b000a000700070005000e 0x1b201ae0d0f000e000d000b000700070005000e 0x1b20d2b00000015
0x1b300890d2a00000015 0x8a0d2d00000015 0xd2b0d2f00000015 0xd2a0d2c0d2e00000015
0x15601bc01230001000500040001001500070006000f 0xbcd01b001bd0001000e00050001001500070006000f
0x1b201bc0bcc0001000e00050001001500070006000f 0x12201c00d2003e7000900040000001a00070006000f
0xa401c20b2603e7000400000000001c00070006000f 0xb2301c200a303e7000400000000001c00070006000f
0x1a80d0101c303e7000d000b0001001c00070006000f 0x1b201c40d240001000e000d0000001e00070006000f
0x1b201c40d2800010014000e0000001e00070006000f 0x1c6019a01a300030002000100080004000d
0x1d201cc00bf0014000e0001000000080005000e 0x1ca01240bf0000e00050004000000080005000e 0x400d3100000015 0x1ca0d3300000015
0xd300d320d3400000015 0x1d300070d3600000015 0xd370d3900000015 0x1cc01260d380014000e0004000000080005000e
0x180de300000015 0x1a0de500000015 0xde20de40de600000015 0x180de900000015 0x1a0deb00000015 0xde80dea0dec00000015
0x140def00000015 0x160df100000015 0xdee0df00df200000015 0x140df500000015 0x160df700000015 0xdf40df60df800000015
0x140dfb00000015 0x160dfd00000015 0xdfa0dfc0dfe00000015 0x140e0100000015 0x160e0300000015 0xe000e020e0400000015
0x6e0e0700000015 0x6c0e0900000015 0xe060e080e0a00000015 0x6c0e0d00000015 0x6e0e0f00000015 0xe0c0e0e0e1000000015
0xe110df30db50ab20013000d000b0003000c0005000e 0x1ca026a024303e7000f00080001001f000e0006000f
0x17000ca0243000600020000000f0004000d 0x17201020271000600040000000f0004000d 0x1720a11022f000d000500010000000f0005000e
0x22e0b150173000d000500040000000f0005000e 0xc1901380243000e000500040000000f0005000e
0x272017202430014000e00050000000f0005000e 0x1f801720a3b0105000b000500030001000f0005000e 0x2700e8f00000015
0xa0e9100000015 0xe8e0e900e9200000015 0xded01f8026f0013000c000b0001000f0005000e 0xe9302420013000f000e0001000f0005000e
0x26e001401f90013000f000b0003000f0005000e 0x270001601f70013000f000b0003000f0005000e 0x1f80e9500000015
0x9950e9700000015 0xe940e960e9800000015 0x100e9901700231000f000d000b0005000f0005000e
0x1380274017300010005000400010015000f0006000f 0x1700276010303e70005000300010019000f0006000f
0x26e02760c2603e70013000500010019000f0006000f 0xe2b027801f903e7000d000b0001001c000f0006000f
0x1040270027d0001001300030000001f000f0006000f 0x1b4005e027d03e7000f00070001001f000f0006000f 0xc0f4300000015
0xf400f420f4400000015 0x6c0f4700000015 0x6e0f4900000015 0xf460f480f4a00000015
0xf4b0f3f0f450f320013000d000b0003001c0005000e 0x2140f2a03e7000d000b0001001c001c0006000f
0x14c023c02bd0001000d00040000001e001c0006000f 0x2a700090f4c00000015 0xf4d0f4f00000015
0x27a02620f4e0013000f000e0001001d0005000e 0x28a01e401c50010000900070000001e0005000e 0x860f5100000015 0x2b60f5300000015
0xf500f520f5400000015 0x14e02bc01e503e7000900040000001c001e0006000f 0x24002b700010014000d0000001e001e0006000f
0xf55026700010014000e0000001e001e0006000f 0x19400d6026b000600020000001f0004000d 0x11800ea027d000400030000001f0004000d
0x2ac011a0197000600040000001f0004000d 0x296021a026b000600030002001f0004000d 0x11b00110f5600000015 0xf570f5900000015
0x11b00130f5a00000015 0x84e02c3001d00710006005f000400030012 0x85002c3001d007100060059000400030012
0x16d03a30002000400060001000500050010 0x15903a50006000100020004000500050010 0x18303a70005000400060001000500050010
0x15903a90006000100050004000500050010 0x17903ab0003000400060001000500050010 0x15903ad0006000100030004000500050010
0x16b03af0005000400020001000500050010 0x15903b10002000100050004000500050010 0x16303b30003000400020001000500050010
0x15903b50002000100030004000500050010 0x17503b70003000400050001000500050010 0x15903b90005000100030004000500050010
0x16b03bb0005000600020001000500050010 0x16d03bd0002000100050006000500050010 0x16303bf0003000600020001000500050010
0x16d03c10002000100030006000500050010 0x17503c30003000600050001000500050010 0x18303c50005000100030006000500050010
0x17503c70003000200050001000500050010 0x16b03c90005000100030002000500050010 0x16b03cb0005000600020004000500050010
0x16d03cd0002000400050006000500050010 0x17103cf0003000600020004000500050010 0x12b04ad0003000000060005000b00050010
0x16104ad0003000000060005000b00050010 0x20304af0006000500040000000b00050010 0x12b04b10004000000060005000b00050010
0x16104b10004000000060005000b00050010 0x20304b30006000300040000000b00050010 0xdf04b50004000000060003000b00050010
0x1f904b50004000000060003000b00050010 0x16104b50004000000060003000b00050010 0x20304b70006000300040005000b00050010
0x1fb04b90004000500060003000b00050010 0x1f904b90004000500060003000b00050010
0x4b804b604b404b204b004ae04ac04aa04a804a6086500000011 0x4bb0002000500030000000b00050010
0x12b04bd0003000000020005000b00050010 0x16304bf0006000500030000000b00050010 0x12b04c10003000000060005000b00050010
0x16304c30006000500020000000b00050010 0x12b04c50002000000060005000b00050010 0x16304c70006000300020000000b00050010
0x4c90002000000060003000b00050010 0x20704cb0006000300020005000b00050010 0x4cd0002000500060003000b00050010
0x4cc04ca04c804c604c404c204c004be04bc04ba086700000011 0xa904cf0003000100050000000b00050010
0x1b305b10003000000020001000e00050010 0x1f505b10003000000020001000e00050010 0xaf05b30006000100030000000e00050010
0x16f05b30006000100030000000e00050010 0x24905b50003000000060001000e00050010 0xaf05b70006000100020000000e00050010
0x16f05b70006000100020000000e00050010 0x5b90002000000060001000e00050010 0xe705bb0006000300020000000e00050010
0x1f505bb0006000300020000000e00050010 0x5bd0002000000060003000e00050010 0x1b305bf0006000300020001000e00050010
0x1f505bf0006000300020001000e00050010 0x5c10002000100060003000e00050010
0x5c005be05bc05ba05b805b605b405b205b005ae087900000011 0x1f305c30002000100030000000e00050010
0xad05c50003000000020001000e00050010 0x1b305c50003000000020001000e00050010 0x13705c70005000100030000000e00050010
0x24705c70005000100030000000e00050010 0xad05c90003000000050001000e00050010 0x1b305c90003000000050001000e00050010
0x13705cb0005000100020000000e00050010 0x22d05cb0005000100020000000e00050010 0x19f05cd0002000000050001000e00050010
0x257066b0006000300020001001500050010 0x1bd066d0002000100060003001500050010 0x1eb066d0002000100060003001500050010
0x66c066a06680666066406620660065e065c065a088f00000011 0x209066f0002000100030000001500050010
0xb306710003000000020001001500050010 0x28306730005000100030000001500050010 0xb306750003000000050001001500050010
0x23706770005000100020000001500050010 0xb306790002000000050001001500050010 0x237067b0005000300020000001500050010
0x209067d0002000000050003001500050010 0x237067f0005000300020001001500050010 0x20906810002000100050003001500050010
0x680067e067c067a06780676067406720670066e089100000011 0x27506830002000400030000001500050010
0xcf06850003000000020004001500050010 0x27506870006000400030000001500050010 0x18506890003000000060004001500050010
0x257068b0006000400020000001500050010 0x185068d0002000000060004001500050010 0x257068f0006000300020000001500050010
0x18506910002000000060003001500050010 0x25706930006000300020004001500050010 0x27506950002000400060003001500050010
0x2a907750004000200030006001e00050010 0x26907770005000600040002001e00050010 0x2a907790004000200050006001e00050010
0x269077b0005000600030002001e00050010 0x28b077d0003000200050006001e00050010 0x227077f0005000400030002001e00050010
0x28b07810003000200050004001e00050010 0x2a907830005000400030006001e00050010 0x28b07850003000600050004001e00050010
0x78407820780077e077c077a077807760774077208ab00000011 0x8a8031b0085004f007d008d0024000f001e00030012
0x8aa03190085004d007d008d0024003f001e00030012 0x21b07870002000400030000001f00050010
0x27d07890003000000020004001f00050010 0x151078b0005000400030000001f00050010 0x27d078d0003000000050004001f00050010
0x151078f0005000400020000001f00050010 0x22907910002000000050004001f00050010 0x15107930005000300020000001f00050010
0x21b07950002000000050003001f00050010 0x27d07970005000300020004001f00050010 0x21b07990002000400050003001f00050010
0x7980796079407920790078e078c078a0788078608ad00000011 0x11b079b0002000400030000001f00050010
0x21d079d0003000000020004001f00050010 0x80b092d00000019 0x81f092f00000019 0x80d093100000019 0x81f093300000019
0x80f093500000019 0x81f093700000019 0x936093409320930092e092c092a09280926092409230000001c
0x92200660064000e000c0016001400160014003f002f00c803e703e70010000c000b0006001a
0x8e000660064000e000c0016001400160014003e003c002f00ca03e70001000d00c4000b0006001a
0x90c00660064000e000c0016001400160014003e003c002f00ca03e70001000d004c000b0006001a
0x82200fd0004000000010003000d00050018 0x82402330003000500010003000d00050018
0x8260103022e02300003000400010003000d00050018 0x82800e50003000000010003000d00050018 0x82a0002000500010003000d00050018
0x823093b00000019 0x827093d00000019 0x823093f00000019 0x825094100000019 0x823094300000019 0x82b094500000019
0x829094700000019 0x82b094900000019 0x827094b00000019 0x82b094d00000019"

/-- Rows, chunk 2. -/
noncomputable def rowsB2 : List Nat := nats% "
0x87008500000016 0x84002600060002000700060005000400060009 0x36002400060002000600040003000000060009
0x84000600050002000600050002000100060009 0x4a006c003300040000000700020001000000060009
0x30006c004900040000000700020001000000060009 0x8004c008300040003000700050004000200060009
0xa0078005500020000000600040003000200060009 0x6e09a700000015 0x6c09a900000015 0x9a609a809aa00000015 0x6c09ad00000015
0x6e09af00000015 0x9ac09ae09b000000015 0x16000c006500030002000700050003000200060009
0x14000e006700030002000700050003000200060009 0x7809b300000015 0x409b500000015 0x7b000509b400000015 0x9b509b700000015
0x9b209b409b600000015 0xe09b900000015 0xc09bb00000015 0x9b809ba09bc00000015 0xe09bf00000015 0xa640a660a6800000015
0xa6900dc001000e3000d000b0005000200020005000e 0xf200b6010100060002000000030004000d 0xf20a6b00000015 0x340a6d00000015
0xa6a0a6c0a6e00000015 0x460a7100000015 0xee0a7300000015 0xa700a720a7400000015 0xf80a7700000015 0x460a7900000015
0xa760a780a7a00000015 0xfc00ee010f0014000d0004000000030005000e 0x440a7d00000015 0xfe0a7f00000015 0xa7c0a7e0a8000000015
0x440a8300000015 0x1000a8500000015 0xa820a840a8600000015 0x10e00f200ff0014000e0005000000030005000e
0x10c001a0a4100f70013000b0003000100030005000e 0xed00530a8800000015 0xa890a8b00000015 0x520a8d00000015 0xf20a8f00000015
0xe0b7f00000015 0xc0b8100000015 0xb7e0b800b8200000015 0xe0b8500000015 0xc0b8700000015 0xb840b860b8800000015
0x6c0b8b00000015 0x6e0b8d00000015 0xb8a0b8c0b8e00000015 0x6c0b9100000015 0x6e0b9300000015 0xb900b920b9400000015
0xb950b770b890aac0013000d000b000300040005000e 0xb8f0b710b830aaa0013000d000b000300040005000e 0x1360b9700000015
0x760b9900000015 0xb960b980b9a00000015 0x12b007b0b9c00000015 0xb9d0b9f00000015 0x141007b0ba000000015 0xba10ba300000015
0x7e0ba500000015 0x1400ba700000015 0xba40ba60ba800000015 0xb9b0b370122011f000e000b0007000500040005000e
0x5e0c6700000015 0xc640c660c6800000015 0x16c0c6b00000015 0x5e0c6d00000015 0xc6a0c6c0c6e00000015 0x1700c7100000015
0x5e0c7300000015 0xc700c720c7400000015 0x140c7700000015 0x160c7900000015 0xc760c780c7a00000015
0xc7b016200f3000c000b0005000300050005000e 0xc7b016200f0000c000b0005000300050005000e 0x140c7d00000015 0x160c7f00000015
0xc7c0c7e0c8000000015 0x140c8300000015 0x160c8500000015 0xc820c840c8600000015 0x680c8900000015 0x15a0c8b00000015
0xc880c8a0c8c00000015 0xc75015400f2017f0013000f0007000300050005000e 0xbd9015800f20163000f000b0008000300050005000e
0x180017200f2015b0013000f0008000300050005000e 0x4c0d3b00000015 0x1ca0d3d00000015 0xd3a0d3c0d3e00000015
0x4c0d4100000015 0x1ce0d4300000015 0xd400d420d4400000015 0x1d00d4700000015 0x520d4900000015 0xd460d480d4a00000015
0x180d4d00000015 0x1a0d4f00000015 0xd4c0d4e0d5000000015 0xd5101c601d10013000c000b000100080005000e 0x1c80d5300000015
0x5e0d5500000015 0xd520d540d5600000015 0x1ca0d5900000015 0x1cb005d0d5800000015 0x5e0d5b00000015 0xd590d5d00000015
0xd580d5a0d5c00000015 0xd4b01ca01580013000e0008000500080005000e 0x220d5f00000015 0x200d6100000015
0xd5e0d600d6200000015 0x21f007d0e1200000015 0xe130e1500000015 0x200e1700000015 0x220e1900000015 0xe160e180e1a00000015
0x200e1d00000015 0x220e1f00000015 0xe1c0e1e0e2000000015 0xe210e050dad0c6000130010000b0005000c0005000e
0xe1b0dff0da70c6200130010000b0005000c0005000e 0xc130224022103e70013000500010019000c0006000f
0xce302260e1403e7000e00050000001e000c0006000f 0xe201ae00ab000300010000000d0004000d
0x23000e400fd000400030000000d0004000d 0x22d00330e2200000015 0xe230e2500000015 0x3e0e2700000015 0x22e0e2900000015
0xe260e280e2a00000015 0x235003d0e2c00000015 0xe2d0e2f00000015 0x22c00060131000e000d00040000000d0005000e
0x22a01300007000e000d00040000000d0005000e 0x23401310014000d00040000000d0005000e 0x120e3100000015
0x22e027e0dda03e7000d000b00010022000f0006000f 0x140e9b00000015 0x160e9d00000015 0xe9a0e9c0e9e00000015 0x140ea100000015
0x160ea300000015 0xea00ea20ea400000015 0x2320d7f0ce90177000d000a0006000500100005000e 0x860ea700000015
0x2800ea900000015 0xea60ea80eaa00000015 0xb5f01e0028703e7000900040000001900100006000f
0xb5f028801df03e7000900040000001900100006000f 0xe4b028a02470001000e000d0000001e00100006000f
0xeab028a024700010014000e0000001e00100006000f 0x24c00cc017d00060002000000120004000d
0x28e024c01ff0011000e000b000100120005000e 0x1d001b6027100040003000100130004000d 0x24e022000060004000200130004000d
0x25001400c22000e00050004000000130005000e 0x740cef0ead0d940013000b0006000500130005000e
0xd9b0cef0ead00770013000b0006000500130005000e 0x220e9f0daf0eac00130010000b000500130005000e 0x2a0eaf00000015
0x280eb100000015 0xf5b0f5d00000015 0x2ac0f5f00000015 0x2aa0f6100000015 0xf5e0f600f6200000015 0x2aa0f6500000015
0x2ac0f6700000015 0xf640f660f6800000015 0x160f6b00000015 0x140f6d00000015 0xf6a0f6c0f6e00000015
0x2aa0f710f6f021d0013000b00030001001f0005000e 0x2b802ac011a00d70014001300030001001f0005000e 0xa0f7300000015
0x21c0f7500000015 0xf720f740f7600000015 0x26c0228021b000e000c000b0001001f0005000e 0x180f7900000015 0x1a0f7b00000015
0xf780f7a0f7c00000015 0x180f7f00000015 0x1a0f8100000015 0xf7e0f800f8200000015
0xf83021a02ad0013000c000b0001001f0005000e 0xf7d021c02ab0013000c000b0001001f0005000e
0x27c0f77026b000f000e000b0001001f0005000e 0x16d03d10002000400030006000500050010 0x17103d30003000600050004000500050010
0x18303d50005000400030006000500050010 0x17103d70003000200050004000500050010 0x16b03d90005000400030002000500050010
0x16d03db0003000200050006000500050010 0x16b03dd0005000600030002000500050010
0x3dc03da03d803d603d403d203d003ce03cc03ca03c803c603c403c203c003be03bc03ba03b803b603b403b203b003ae03ac03aa03a803a603a403a2085300000011
0x16303df0003000600040002000500050010 0x17f03e10004000200030006000500050010 0x16b03e30005000600040002000500050010
0x17f03e50004000200050006000500050010 0x16b03e70005000600030002000500050010 0x17903e90003000200050006000500050010
0x16b03eb0005000400030002000500050010 0x17103ed0003000200050004000500050010 0x17f03ef0005000400030006000500050010
0x17103f10003000600050004000500050010 0x3f003ee03ec03ea03e803e603e403e203e003de085500000011
0x17703f30004000500030000000500050010 0xf103f50003000000040005000500050010 0x17703f70006000500030000000500050010
0x3f90003000000060005000500050010 0x17d03fb0006000500040000000500050010 0x18103fb0006000500040000000500050010
0x1fb04d10005000000030001000b00050010 0xa904d30004000100050000000b00050010 0xf704d50005000000040001000b00050010
0xa904d70006000100050000000b00050010 0x16104d90005000000060001000b00050010 0xa904db0004000100030000000b00050010
0xf704dd0003000000040001000b00050010 0xa904df0006000100030000000b00050010 0x16104e10003000000060001000b00050010
0x20304e30006000100040000000b00050010 0x16104e50004000000060001000b00050010 0x1fb04e70004000500030000000b00050010
0xf704e90003000000040005000b00050010 0x1fb04eb0006000500030000000b00050010 0x16104ed0003000000060005000b00050010
0x20304ef0006000500040000000b00050010 0x16104f10004000000060005000b00050010 0x20304f30006000300040000000b00050010
0x16104f50004000000060003000b00050010 0x1fb04f70004000500030001000b00050010 0x1c704f90003000100040005000b00050010
0x1fb04fb0006000500030001000b00050010 0x1e704fd0003000100060005000b00050010 0x20304ff0006000500040001000b00050010
0x1e705010004000100060005000b00050010 0x13705cf0005000300020000000e00050010 0x22d05cf0005000300020000000e00050010
0x1f305d10002000000050003000e00050010 0x1dd05d30005000300020001000e00050010 0x1f305d50002000100050003000e00050010
0x5d405d205d005ce05cc05ca05c805c605c405c2087b00000011 0x24f05d7000400060001000e00040010
0x1cb05d90006000100000004000e00050010 0xaf05d90006000100000004000e00050010 0x24f05db0005000400060001000e00050010
0x1cb05dd0006000100050004000e00050010 0x1db05dd0006000100050004000e00050010 0x13705df0005000400000001000e00050010
0x1cb05e1000100050004000e00040010 0x1db05e1000100050004000e00040010 0x13705e30005000600000001000e00050010
0x1e905e5000100050006000e00040010 0x1db05e5000100050006000e00040010 0x13705e70005000600000004000e00050010
0x24f05e9000400050006000e00040010 0x5e805e605e405e205e005de05dc05da05d805d6087d00000011
0x5eb0002000400060001000e00050010 0x1cb05ed0006000100020004000e00050010 0x25105ed0006000100020004000e00050010
0x1dd05ef0005000400060001000e00050010 0x69406920690068e068c068a0688068606840682089300000011
0x88e030500330037008d0053000500a6001500030012 0x890030300330037008d0053000500a2001500030012
0x88e030700330037008d00520050001500a6001500030012 0x892030300330037008d0051000500b7001500030012
0xd106970002000100030000001600050010 0x1bf06990003000000020001001600050010 0x20f06990003000000020001001600050010
0x18b069b0006000100030000001600050010 0x1bf069d0003000000060001001600050010 0x291069d0003000000060001001600050010
0x18b069f0006000100020000001600050010 0x25906a10002000000060001001600050010 0x18b06a30006000300020000001600050010
0x25906a50002000000060003001600050010 0x1bf06a70006000300020001001600050010 0x20f06a70006000300020001001600050010
0x25906a90002000100060003001600050010 0x6a806a606a406a206a0069e069c069a06980696089500000011
0x8940309003b008f006b008d00210059001600030012 0x29f06ab0002000400060001001600050010
0x25b06ad0006000100020004001600050010 0x29f06af0005000400060001001600050010 0x2b106b10006000100050004001600050010
0x22306b30005000400020001001600050010 0x197079f0006000400030000001f00050010 0x29707a10003000000060004001f00050010
0x19707a30006000400020000001f00050010 0x26b07a50002000000060004001f00050010 0x21d07a70006000300020000001f00050010
0x26b07a90002000000060003001f00050010 0x21d07ab0006000300020004001f00050010 0x26b07ad0002000400060003001f00050010
0x7ac07aa07a807a607a407a207a0079e079c079a08af00000011 0x11b07af0004000500030000001f00050010
0x28d07b10003000000040005001f00050010 0x19707b30006000500030000001f00050010 0x29707b50003000000060005001f00050010
0x19707b70006000500040000001f00050010 0x2ab07b90004000000060005001f00050010 0xeb07bb0006000300040000001f00050010
0x2ab07bd0004000000060003001f00050010 0x28d07bf0006000300040005001f00050010 0x2ab07c10004000500060003001f00050010
0x7c007be07bc07ba07b807b607b407b207b007ae08b100000011 0x8b0031f009a0098005d007b0091009800c4001f00030012
0x8ac031d009a0098005d007b00910098004c001f00030012 0x8ae031d009a0098005d0079009100980048001f00030012
0x27f07c30004000500030000002200050010 0x15307c50003000000040005002200050010
0x94c094a09480946094409420940093e093c093a09390000001c
0x93800660064000e000c001600140083000e000c0033008c03e700010003004c000d0006001a 0x82c02770003000403e70003001900050018
0x82e02930003000603e70003001900050018 0x830010d02a002a20004000603e70003001900050018
0x832014b0005000003e70003001900050018 0x833095100000019 0x82d095300000019 0x833095500000019 0x82f095700000019
0x833095900000019 0x831095b00000019 0x82d095d00000019 0x831095f00000019 0x82d096100000019 0x831096300000019
0x9620960095e095c095a09580956095409520950094f0000001c
0x94e00660064000e000c0016001400940092004700610091008a03e703e7000300c400190006001a
0x83400f101940196000600010003001f00040018 0x836010d02ac02aa0006000400010003001f00050018
0x83802b90005000600010003001f00050018 0x83a01510005000000010003001f00050018 0x83c00eb0003000000010003001f00050018
0x83e027d0003000400010003001f00050018 0x84002970003000600010003001f00050018"

/-- Rows, chunk 3. -/
noncomputable def rowsB3 : List Nat := nats% "
0xc09c100000015 0x9be09c009c200000015 0x8209bd007900050002000400030002000100060009
0x8009c3007b00050002000400030002000100060009 0x7c000c00050002000500030002000100060009
0xc007f00050002000500030002000100060009 0x6e000e009500040000000700030002000100060009
0x96008a00030001000700040001000000060009 0x9a09c500000015 0x9809c700000015 0x9c409c609c800000015
0x9c90078008300040003000700040003000200060009 0x8e002f00030002000600050004000000060009 0x1409cb00000015
0x1609cd00000015 0x9ca09cc09ce00000015 0x8c003000050002000500020001000000060009
0x90005a00020001000400030001000000060009 0x22006c009300060000000700030001000000060009
0x9b1006a0066003b00020000000700050003000000060009 0x9b100660038006900020000000700050003000000060009
0x9ab0064003a006b00020000000700050003000000060009 0x26007209b600060002000400030002000100060009
0x2409b7007300060002000400030002000100060009 0x7009b7002700060002000400030002000100060009 0xa8c0a8e0a9000000015
0x500a9300000015 0xf60a9500000015 0xa920a940a9600000015 0x500a9900000015 0xfe0a9b00000015 0xa980a9a0a9c00000015
0x500a9f00000015 0x10a0aa100000015 0xa9e0aa00aa200000015 0xf60aa500000015 0x80aa700000015 0xaa40aa60aa800000015
0xfa00f800ff000e000c000b000100030005000e 0xab300f8010b0013000c000b000100030005000e
0x1020aa900ff000f000e000b000100030005000e 0x10800fe00f70011000e000b000100030005000e 0x140ab900000015 0x160abb00000015
0xab80aba0abc00000015 0x140abf00000015 0x160ac100000015 0xabe0ac00ac200000015 0xe0ac500000015 0xc0ac700000015
0x220bab00000015 0x200bad00000015 0xbaa0bac0bae00000015 0x220bb100000015 0x200bb300000015 0xbb00bb20bb400000015
0xbb50b0f0b1c0010000d000b000500040005000e 0xbaf0b090b180010000d000b000500040005000e 0x220bb700000015 0x200bb900000015
0xbb60bb80bba00000015 0xbbb012c011e013b0010000e000b000500040005000e 0x820bbd00000015 0x12c0bbf00000015
0xbbc0bbe0bc000000015 0x9e00ee01470001000300000000001500040006000f 0x12601440a8a0001000800030000001500040006000f
0x11c01450001000500040001001500040006000f 0x11c01460001000500040001001500040006000f
0x9e014a03e7000400000000001900040006000f 0xec011e014903e7000500030001001900040006000f
0xa75013e014b03e7001300030001001900040006000f 0x140014a0aea03e7001300050001001900040006000f
0x12a0af1014d03e7000d000b0001001c00040006000f 0x12c014c0af003e7000d000b0001001c00040006000f 0xe0c8f00000015
0xc0c9100000015 0xc8e0c900c9200000015 0xe0c9500000015 0xc0c9700000015 0xc940c960c9800000015 0x6c0c9b00000015
0x6e0c9d00000015 0xc9a0c9c0c9e00000015 0xca10c870c990ab00013000d000b000300050005000e
0xc9f0c810c930aae0013000d000b000300050005000e 0x11c0ca300000015 0x780ca500000015 0xca20ca40ca600000015
0xc4f00700ca70c48000f00070005000400050005000e 0x15d00730ca800000015 0xca90cab00000015 0x700cad00000015
0x1600caf00000015 0xcac0cae0cb000000015 0x155097c0cb200000015 0xcb30cb500000015 0x700cb700000015 0x1800cb900000015
0xcb60cb80cba00000015 0xd6301c8015a01cf0010000e000b000500080005000e 0x1d00d6500000015 0x260d6700000015
0xd640d660d6800000015 0xd6901ca01a20013000e0008000700080005000e 0xbe012601d503e7000400010001001500080006000f
0xd4501d601a30001001000070001001e00080006000f 0x15c01dc00c100060002000000090004000d
0x1dc00c2015f00060002000000090004000d 0x1da00c0015d00060002000000090004000d 0x1dd004f0d6a00000015 0xd6b0d6d00000015
0x1dc0d6f00000015 0x1da0d7100000015 0xd6e0d700d7200000015 0x1da0d7500000015 0x1dc0d7700000015 0xd740d760d7800000015
0xd73004c01a40a62000e00090007000100090005000e 0x1de0d790a630010000e0009000100090005000e 0x100d7b00000015
0x120d7d00000015 0xd7a0d7c0d7e00000015 0x19c00a600c5000200010000000b0004000d 0xf801c600a9000400010000000b0004000d
0x1f00e3300000015 0xe300e320e3400000015 0x23300110e3600000015 0xe370e3900000015
0x1ee013000e4000d000b00040002000d0005000e 0x140e3b00000015 0x160e3d00000015 0xe3a0e3c0e3e00000015 0x140e4100000015
0x160e4300000015 0xe400e420e4400000015 0xe0b01ee00fc000d000c000b0003000d0005000e
0x220e350e380010000d000b0005000d0005000e 0x860e4700000015 0x2320e4900000015 0xe460e480e4a00000015
0x3402360e2403e7000e000d00010015000d0006000f 0xcf50238023300010010000700010016000d0006000f
0xaa023c0b2a03e7000400000000001c000d0006000f 0x1f0003e023d03e7000d000b0001001c000d0006000f
0x16e01e800af000600010000000e0004000d 0x16c00c8000600020000000e0004000d 0x1b0019e01f3000300020001000e0004000d
0x1da019e022b000500020001000e0004000d 0x1da01b20245000500030001000e0004000d 0xeae0eb00eb200000015
0xaa3029c01d10001000800030000001500130006000f 0xbdf024e029b0001000e00050001001500130006000f
0x24e029c0be20001000e00050001001500130006000f 0xa01029e010d0001000300000000001600130006000f
0xb0014002a103e7000400000000001900130006000f 0xcbb02a60ba203e7000500040000001d00130006000f
0xba902a8017f03e7000500040000001e00130006000f 0xae702ae0ca00001000500030000002100130006000f
0xeb3002002af0001001300050000002100130006000f 0xea502ae0dae03e70010000b0001002100130006000f
0xcfb02b002810001001000070001001600140006000f 0x20402b40e2e03e7000d000b0001001c00140006000f
0x1ba02ba02730001000f00070000002200140006000f 0x1a000b200cf00020001000000150004000d
0x1d400b2011100040001000000150004000d 0x18601ea00b500060001000000150004000d 0x1860110029d00060004000000150004000d
0x20801a001bd00030002000100150004000d 0x14600ce00b20111000400030001000000150005000e 0x14500330eb400000015
0xeb50eb700000015 0x1120eb900000015 0x440ebb00000015 0xeb80eba0ebc00000015
0x26c019400ea021d000e000b00050002001f0005000e 0x11b007b0f8400000015 0xf850f8700000015 0x140f8900000015
0x160f8b00000015 0xf880f8a0f8c00000015 0xe0f8f00000015 0xc0f9100000015 0xf8e0f900f9200000015 0xe0f9500000015
0xc0f9700000015 0xf940f960f9800000015 0xf690f990f580013000d00050003001f0005000e
0xf630f930f5c0013000d00050003001f0005000e 0x660f9b00000015 0x640f9d00000015 0xf9a0f9c0f9e00000015 0xe0fa100000015
0xc0fa300000015 0xfa00fa20fa400000015 0x6c0fa700000015 0x6e0fa900000015 0xfa60fa80faa00000015
0xfab0f8d0fa50f700013000d000b0003001f0005000e 0x780fad00000015 0x3fd0004000000060005000500050010
0x17103ff0006000300040000000500050010 0x18103ff0006000300040000000500050010 0x4010004000000060003000500050010
0x17104030006000300040005000500050010 0x18104030006000300040005000500050010 0x17704050004000500060003000500050010
0x4040402040003fe03fc03fa03f803f603f403f2085700000011 0xf304070003000400010000000500050010
0x15504090001000000030004000500050010 0xf3040b0002000400010000000500050010 0xbd040d0001000000020004000500050010
0xf3040f0006000400010000000500050010 0x4110001000000060004000500050010 0x17304130002000400030000000500050010
0xbd04150003000000020004000500050010 0x17304170006000400030000000500050010 0x4190003000000060004000500050010
0x16f041b0006000400020000000500050010 0x41d0002000000060004000500050010 0x155041f0002000100030000000500050010
0xbd04210003000000020001000500050010 0x15504230006000100030000000500050010 0x4250003000000060001000500050010
0x16f04270006000100020000000500050010 0x20305030006000300040001000b00050010 0x1e705050004000100060003000b00050010
0x20305070006000300040005000b00050010 0x1fb05090004000500060003000b00050010
0x508050605040502050004fe04fc04fa04f804f604f404f204f004ee04ec04ea04e804e604e404e204e004de04dc04da04d804d604d404d204d004ce086900000011
0x86402db00160014003f002f00c800c4000b00030012 0x86602dd00160014003f002f00c80084000b00030012
0x50b0002000400030000000b00050010 0xf7050d0003000000020004000b00050010 0x1f7050d0003000000020004000b00050010
0x12d050f0005000400030000000b00050010 0xf705110003000000050004000b00050010 0x1f705110003000000050004000b00050010
0x12d05130005000400020000000b00050010 0x1ed05150002000000050004000b00050010 0x12d05170005000300020000000b00050010
0x5190002000000050003000b00050010 0x1f7051b0005000300020004000b00050010 0x1ff051b0005000300020004000b00050010
0x51d0002000400050003000b00050010 0x51c051a05180516051405120510050e050c050a086b00000011
0x86a02dd00160014003f002f00c8004c000b00030012 0xc7051f0002000400060000000b00050010
0x20305210006000000020004000b00050010 0xf905230005000400060000000b00050010 0x25305ef0005000400060001000e00050010
0x1cb05f10006000100050004000e00050010 0x25105f10006000100050004000e00050010 0x1dd05f30005000400020001000e00050010
0x22d05f30005000400020001000e00050010 0x21f05f50002000100050004000e00050010 0x1dd05f70005000600020001000e00050010
0x22d05f70005000600020001000e00050010 0x5f90002000100050006000e00050010 0x25105fb0005000600020004000e00050010
0x24d05fb0005000600020004000e00050010 0x22d05fb0005000600020004000e00050010 0x5fd0002000400050006000e00050010
0x5fc05fa05f805f605f405f205f005ee05ec05ea087f00000011 0x1cd05ff0002000400030001000e00050010
0x19f05ff0002000400030001000e00050010 0x24306010003000100020004000e00050010 0x1f506010003000100020004000e00050010
0x1cd06030005000400030001000e00050010 0x1dd06030005000400030001000e00050010 0x24506050003000100050004000e00050010
0x1cd06070005000400020001000e00050010 0x1dd06070005000400020001000e00050010 0x22b06090002000100050004000e00050010
0x1b3060b0005000300020001000e00050010 0x1e306b50002000100050004001600050010 0x23906b50002000100050004001600050010
0x25b06b70005000600020001001600050010 0x1e306b90002000100050006001600050010 0x23906b90002000100050006001600050010
0x25b06bb0005000600020004001600050010 0x29f06bd0002000400050006001600050010
0x6bc06ba06b806b606b406b206b006ae06ac06aa089700000011 0x89603090039008f0069008d002100f0001600030012
0x21106bf0002000400030000001900050010 0x11506c10003000000020004001900050010 0x27706c10003000000020004001900050010
0x14b06c30005000400030000001900050010 0x11506c50003000000050004001900050010 0x27706c50003000000050004001900050010
0x14b06c70005000400020000001900050010 0x11506c90002000000050004001900050010 0x22506c90002000000050004001900050010
0x14b06cb0005000300020000001900050010 0x21106cd0002000000050003001900050010 0x27706cf0005000300020004001900050010
0x29906cf0005000300020004001900050010 0x21106d10002000400050003001900050010
0x6d006ce06cc06ca06c806c606c406c206c006be089900000011 0x25d06d30002000400060000001900050010
0x19907c70006000500030000002200050010 0x15307c90003000000060005002200050010 0x19907cb0006000500040000002200050010
0x15307cd0004000000060005002200050010 0x19907cf0006000300040000002200050010 0x27f07d10004000000060003002200050010
0x2bb07d30006000300040005002200050010 0x27f07d50004000500060003002200050010
0x7d407d207d007ce07cc07ca07c807c607c407c208b300000011 0x8b20321009a0098008100970089009800c4002200030012
0x7d6016b0005000200010003000500050018 0x7d801830005000600010003000500050018
0x7da00f7016001620002000300010003000500050018 0x7dc0103017001720003000400010003000500050018
0x7de01790003000600010003000500050018 0x7e000fb016401660002000400010003000500050018
0x7e200ff016c016e0002000600010003000500050018 0x7e4010d0180017e0006000400010003000500050018
0x7e6017f0004000600010003000500050018 0x7e8011f0005000003e7000b000500050018 0x7ea000603e7000b000500040018
0x7ec01830005000603e7000b000500050018 0x7ee01f9017001720003000403e7000b000500050018 0x7e508b700000019
0x7dd08b700000019 0x83b096700000019 0x83f096900000019 0x83b096b00000019 0x841096d00000019 0x837096f00000019
0x835097100000019 0x83d097300000019 0x835097500000019 0x83f097700000019 0x839097900000019
0x9780976097409720970096e096c096a0968096609650000001c
0x96400660064000e000c00160014009a0098005d007b0091009803e70001000300c4001f0006001a
0x160014002f02be00880001000b00800089000300060014 0x5d02c0002003e7000700a000a9000300060014
0x2c2000203e7000000000006000400060014 0x2c4000203e7000000100016000400060014 0x2c60004000100010008008c000500060014
0x2c8000403e700010080008c000500060014 0x902ca001003e7000f0008009c000500060014
0x16001402cc008803e7000b0090009c000500060014 0x16001402ce008803e7000b0018009c000500060014
0x2702d000040001000e0080009c000500060014 0x2d2001003e7000800000030000700060014 0x2d400200001000900300034000700060014
0x2d600010001000000000011000800060014"

/-- Rows, chunk 4. -/
noncomputable def rowsB4 : List Nat := nats% "
0x9cf0046003d00030002000600030002000100060009 0x9cf003e004500030002000600030002000100060009
0x420983000700030002000600040002000100060009 0x60989004300030002000600040002000100060009 0x2a09d100000015
0x2809d300000015 0x9d009d209d400000015 0x2809d700000015 0x2a09d900000015 0x9d609d809da00000015
0x9db000e009b00060004000700040003000200060009 0x9d5000c009900060004000700040003000200060009
0x14000c005b00020001000700060003000200060009 0x580014000c00020001000700060003000200060009
0x99b000c005f00030001000700060003000200060009 0x99b005c000c00030001000700060003000200060009
0x9a5000c008b00040001000700060003000200060009 0x9a5000c008800040001000700060003000200060009 0xaf00ad000e00000002000c
0xc300c1000900010002000c 0xf900f7000b00030002000c 0x10100ff000e00030002000c 0x11f011d000500040002000c
0x1230121000700040002000c 0x1270125000800040002000c 0xac40ac60ac800000015 0xe0acb00000015 0xc0acd00000015
0xaca0acc0ace00000015 0x6c0ad100000015 0x6e0ad300000015 0xad00ad20ad400000015 0x6c0ad700000015 0x6e0ad900000015
0xad60ad80ada00000015 0xadb0ac30acf001b0013000d000b000300030005000e 0xad50abd0ac900190013000d000b000300030005000e
0x10600fc00f400ef0010000d0009000400030005000e 0x220add00000015 0x200adf00000015 0xadc0ade0ae000000015
0xae100f800f201070010000e000b000500030005000e 0x200ae300000015 0x220ae500000015 0xae20ae40ae600000015
0xec011000f10001000500040001001500030006000f 0xa6f010001130001000e00050001001500030006000f
0xec0114009d03e7000400000000001900030006000f 0x11400f303e7000500030001001900030006000f
0xd80122009f00030001000000040004000d 0x130014f0001000d00040000001e00040006000f
0x1260150013903e7000f00080001001f00040006000f 0xbc10152013103e7000d000b0001002200040006000f
0xbc016f00060002000000050004000d 0xf2017000dd00040003000000050004000d 0x17000da00f100040003000000050004000d
0x182011f00060005000000050004000d 0x15e0154017700050003000100050004000d 0x1740154015d00050003000100050004000d
0x1660160017300040003000200050004000d 0x1700160016500040003000200050004000d 0x1780172017f00060004000300050004000d
0x17e017c018300060005000400050004000d 0x100bc300000015 0x120bc500000015 0xbc20bc40bc600000015
0x16a0bc7000d00050001000000050005000e 0x1540bc900000015 0x15500370bc800000015 0x340bcb00000015 0xbc90bcd00000015
0xbc80bca0bcc00000015 0x3a0bcf00000015 0x1560bd100000015 0xbce0bd00bd200000015
0xc6f01540c520013000e0007000500050005000e 0x220cbd00000015 0x200cbf00000015 0xcbc0cbe0cc000000015 0x220cc300000015
0x200cc500000015 0xcc20cc40cc600000015 0xcc70c330c3a0010000d000b000500050005000e
0xcc10c2d0c360010000d000b000500050005000e 0x220cc900000015 0x200ccb00000015 0xcc80cca0ccc00000015
0xccd016201750010000e000b000500050005000e 0x260ccf00000015 0x1620ccf00000015 0x16300270cce00000015 0x240cd100000015
0x1600cd100000015 0xccf0cd300000015 0xcce0cd00cd200000015 0x16300250cd400000015 0xcd50cd700000015 0x1600cd900000015
0x860cdb00000015 0xcd80cda0cdc00000015 0x16201e600a9000600010000000b0004000d 0x16000c601f3000600020000000b0004000d
0x1600206012b000600050000000b0004000d 0x160012c0205000600050000000b0004000d 0x1a8019d000300020001000b0004000d
0x1f201fc000600030002000b0004000d 0x1fe01f801fb000500040003000b0004000d 0x12a00c601630005000400010000000b0005000e
0x1f4012c0a0a000e000400010000000b0005000e 0x206012c00c70014000400010000000b0005000e
0x1f200c40161000e000500010000000b0005000e 0x1f201ee00c7000e000d00010000000b0005000e
0x1fe012a00f70012000400030000000b0005000e 0x1f40c07012b000e000500040000000b0005000e
0x1f20c01012d000e000500040000000b0005000e 0x1f4012c0c00000e000500040000000b0005000e
0x1f2012a0c06000e000500040000000b0005000e 0xc07012c01f3000e000500040000000b0005000e
0xc01012a01f5000e000500040000000b0005000e 0x204012a01f10014000d00040000000b0005000e
0x1ee012a02070014000d00040000000b0005000e 0x100d8100000015 0x120d8300000015 0xd800d820d8400000015
0x1ee00f60a53000d000b00030001000b0005000e 0x1dc01b00247000500030001000e0004000d 0x24c01cc01dd000500040001000e0004000d
0x1e8025001cb000600040001000e0004000d 0x24801f2000600030002000e0004000d 0x24a02420245000500040003000e0004000d
0x16e0e4d00000015 0x340e4f00000015 0xe4c0e4e0e5000000015 0xe5100fe00ae000e000500030000000e0005000e
0x2500a8709f501dd0013000900030000000e0005000e 0x1f20e5300000015 0x340e5500000015 0xe520e540e5600000015 0x40e5900000015
0x16c0e5900000015 0x60e5b00000015 0x16e0e5b00000015 0xe580e5a0e5c00000015 0xe5d0136000e000500040000000e0005000e
0x40e5f00000015 0x22a0e6100000015 0xe5e0e600e6200000015 0xe630136000e000d00040000000e0005000e
0x22c013602530014000d00040000000e0005000e 0x10022a016f000e000d00050000000e0005000e
0x1440ebd00b4029b001300040003000000150005000e 0x11300530ebe00000015 0xebf0ec100000015 0x160ec300000015
0x140ec500000015 0xec20ec40ec600000015 0x29a0ec90ec7020b0013000b0003000100150005000e
0x2080ec90ec7029d0013000b0003000100150005000e 0x4c0ecb00000015 0x29c0ecd00000015 0xeca0ecc0ece00000015
0x1d40ed100000015 0x5e0ed300000015 0xed00ed20ed400000015 0x2540ed700000015 0x5e0ed900000015 0xed60ed80eda00000015
0x140edd00000015 0x160edf00000015 0xedc0ede0ee000000015 0x660ee300000015 0x640ee500000015 0xee20ee40ee600000015
0xed501bc0112029b001300080007000300150005000e 0xe0ee900000015 0x2ac0faf00000015 0xfac0fae0fb000000015
0x28c0f9f019402ab00130010000e0005001f0005000e 0x1960f860001000500030000001f001f0006000f
0x11a02ab0001001300030000001f001f0006000f 0x2ac01190001001300030000001f001f0006000f
0xfb101950001001300050000001f001f0006000f 0xff03230002000400060001000300050010 0x10d03250006000100020004000300050010
0x10f03270005000400060001000300050010 0x10d03290006000100050004000300050010 0xf5032b0005000400020001000300050010
0xfd032b0005000400020001000300050010 0xfb032d0002000100050004000300050010 0xf5032f0005000600020001000300050010
0xfd032f0005000600020001000300050010 0xff03310002000100050006000300050010 0x10d03330005000600020004000300050010
0xff03350002000400050006000300050010 0x33403320330032e032c032a0328032603240322084300000011
0x84202bf006e006c006b0089000f000300030012 0xf703370002000100030000000300050010 0xb703390003000000020001000300050010
0x109033b0006000100030000000300050010 0xf1033d0003000000060001000300050010 0x4290002000000060001000500050010
0x16f042b0006000300020000000500050010 0x42d0002000000060003000500050010 0x155042f0002000100030004000500050010
0x16304310003000400020001000500050010 0x15504330006000100030004000500050010 0x17f04350003000400060001000500050010
0x16f04370006000100020004000500050010 0x17f04390002000400060001000500050010 0x16f043b0006000300020004000500050010
0x17f043d0002000400060003000500050010 0x16f043f0006000300020001000500050010 0x15504410002000100060003000500050010
0x440043e043c043a04380436043404320430042e042c042a04280426042404220420041e041c041a04180416041404120410040e040c040a04080406085900000011
0xf304430002000400030000000500050010 0x17304430002000400030000000500050010 0xbd04450003000000020004000500050010
0x16304450003000000020004000500050010 0xf304470006000400030000000500050010 0x17304470006000400030000000500050010
0x4490003000000060004000500050010 0xf3044b0006000400020000000500050010 0x167044b0006000400020000000500050010
0x16f044b0006000400020000000500050010 0x44d0002000000060004000500050010 0x12d05230005000400060000000b00050010
0x20305250006000000050004000b00050010 0xf905270005000400020000000b00050010 0x12d05270005000400020000000b00050010
0x1ef05290002000000050004000b00050010 0x163052b0005000600020000000b00050010 0x1ef052d0002000000050006000b00050010
0x203052f0005000600020004000b00050010 0x1ef05310002000400050006000b00050010
0x530052e052c052a05280526052405220520051e086d00000011 0x86c02db00160014003f002f00c8000c000b00030012
0x86402e100160014003e003c002f00ca00c4000b00030012 0x86a02e300160014003e003c002f00ca004c000b00030012
0xc705330002000100050000000b00050010 0x1d905350005000000020001000b00050010 0xa905370006000100050000000b00050010
0x1d905390005000000060001000b00050010 0xa9053b0004000100050000000b00050010 0x1d9053d0005000000040001000b00050010
0xa9053f0006000100020000000b00050010 0x1f305410002000000060001000b00050010 0xa905430004000100020000000b00050010
0x1ed05450002000000040001000b00050010 0xa905470004000100060000000b00050010 0x20305490006000000040001000b00050010
0x1f5060b0005000300020001000e00050010 0x22b060d0002000100050003000e00050010 0x243060f0005000300020004000e00050010
0x1f5060f0005000300020004000e00050010 0x22b06110002000400050003000e00050010
0x610060e060c060a0608060606040602060005fe088100000011 0xaf06130006000100040000000e00050010
0x16f06130006000100040000000e00050010 0x1cb06130006000100040000000e00050010 0x25106130006000100040000000e00050010
0x16d06150004000000060001000e00050010 0x24f06150004000000060001000e00050010 0x6140612088300000011
0x87402e90085002700070037004400a0000e00030012 0x87602ef00850027000600040037004600e6000e00030012
0x87802f300850027000600040037004600a6000e00030012 0x87a02f100850027000600040037004600a2000e00030012
0x87402ef00850027000600040037004600a0000e00030012 0x87602e90085002700050037004400e6000e00030012
0x87802eb0085002700050037004400a6000e00030012 0x87a02e90085002700050037004400a2000e00030012
0x87c02f500850026002400070037005400f4000e00030012 0x87e02f700850026002400070037005400f0000e00030012
0x87402f500850026002400070037005400a0000e00030012 0x87e02fb008500260024000600040037005600f0000e00030012
0xd306d50006000000020004001900050010 0x2b306d70005000400060000001900050010 0x11506d90006000000050004001900050010
0x23b06db0005000400020000001900050010 0x11506dd0002000000050004001900050010 0x23b06df0005000600020000001900050010
0x25d06e10002000000050006001900050010 0x23b06e30005000600020004001900050010 0x25d06e50002000400050006001900050010
0x6e406e206e006de06dc06da06d806d606d406d2089b00000011 0x28906e70004000500030000001900050010
0x27706e90003000000040005001900050010 0x28906eb0006000500030000001900050010 0x14906ed0003000000060005001900050010
0x18d06ed0003000000060005001900050010 0x29906ef0006000500040000001900050010 0x14906f10004000000060005001900050010
0x18d06f10004000000060005001900050010 0x27706f30006000300040000001900050010 0xe906f50004000000060003001900050010
0x18d06f50004000000060003001900050010 0x27706f70006000300040005001900050010 0x28906f90004000500060003001900050010
0x6f806f606f406f206f006ee06ec06ea06e806e6089d00000011 0x89c030d00940092004700610091008a00c4001900030012
0x7e708b900000019 0x7db08b900000019 0x7d708bb00000019 0x7e308bd00000019 0x7e708bd00000019 0x7d708bf00000019
0x7e308c100000019 0x7df08c100000019 0x7d708c300000019 0x7e108c500000019 0x7dd08c500000019 0x7d908c700000019
0x7e508c900000019 0x7dd08c900000019 0x8c808c608c408c208c008be08bc08ba08b808b608b50000001c 0x7e908cd00000019
0x7ef08cf00000019 0x7e908d100000019 0x7eb08d300000019 0x7e908d500000019 0x7eb08d700000019 0x7ef08d900000019
0x7eb08db00000019 0x7ef08dd00000019 0x7ed08df00000019 0x2d800010001000000040015000800060014
0x2da00400001000c00c000c8000b00060014 0x2dc00400001000c008000c8000b00060014 0x1f02de000200010004000800ca000b00060014
0xe000c02e000880001000d00c000ca000b00060014 0xe000c02e200880001000d004800ca000b00060014
0x2e40004000100010008008c000d00060014 0x2e6000403e700010080008c000d00060014 0x2e800040001000100000044000e00060014
0x2ea000403e7000100400044000e00060014 0x2ec000403e7000100440045000e00060014 0x3d02ee004003e7000b00000046000e00060014
0x9004102ee004003e7000f00000046000e00060014 0x2f0000403e7000100440046000e00060014
0x2f2000403e7000100400046000e00060014 0x7b02f400040001000500000054000e00060014 0x2f6004003e7000b00500054000e00060014
0x2f8004003e7000b00100054000e00060014 0x5702fa000403e7000100500056000e00060014
0x56005402fa001403e7000100500056000e00060014 0x4d02fa001003e7000700500056000e00060014
0x2fc000403e7000d00200064000e00060014 0x2fe00100001000700000050000f00060014 0x300001003e7000700500052000f00060014
0x302000103e7000000000005001500060014"

/-- Rows, chunk 5. -/
noncomputable def rowsB5 : List Nat := nats% "
0x12d012b000b00040002000c 0x1330131000d00040002000c 0x1370135000e00040002000c 0x14b0149001900040002000c
0x1630161000b00050002000c 0x16f016d000e00050002000c 0x1730171000f00050002000c 0x17d017b001200050002000c
0x1af01ad000d00070002000c 0x1b301b1000e00070002000c 0x1c901c7000b00080002000c 0x1cd01cb000e00080002000c
0x1dd01db000e00090002000c 0x1e101df001000090002000c 0x1f101ef000d000b0002000c 0x1f501f3000e000b0002000c
0x21302110019000b0002000c 0x21d021b001f000b0002000c 0x23f023d001c000d0002000c 0x24d024b0012000e0002000c
0x271026f0013000f0002000c 0xa1003709dc00000015 0x9dd09df00000015 0xa009e100000015 0x609e300000015
0xec0126009f00040001000000040004000d 0x128009e00050001000000040004000d 0x11c014300060005000000040004000d
0x13a012a013100050003000200040004000d 0x13c012c013700060003000200040004000d 0x11e00bb000500040001000000040005000e
0x11e00b8000500040001000000040005000e 0x1360a07000e00040001000000040005000e 0x132011e0013000d00050004000000040005000e
0x11d00470ae800000015 0xae90aeb00000015 0x3e0aed00000015 0x1300aef00000015 0x131003d0aee00000015 0xaef0af100000015
0xaec0aee0af000000015 0x3e0af300000015 0x1320af500000015 0xaf20af40af600000015
0xaf7012c009e004b000d000b0004000000040005000e 0x40af900000015 0x1300afb00000015 0xaf80afa0afc00000015
0x1360afd000e000d0004000000040005000e 0x60aff00000015 0x2c0bd500000015 0x1720bd700000015 0xbd40bd60bd800000015
0x340bdb00000015 0x17e0bdd00000015 0xbda0bdc0bde00000015 0x18100370be000000015 0xbe10be300000015
0x16c0006011f000e00050004000000050005000e 0x16e011e0007000e00050004000000050005000e
0x16c011c0005000e00050004000000050005000e 0x4011e016d000e00050004000000050005000e
0x6011c016f000e00050004000000050005000e 0x1800044011c00a1001300050004000000050005000e 0x15700050be400000015
0xbe50be700000015 0x1540be900000015 0x60beb00000015 0x15700070bea00000015 0xbeb0bed00000015 0xbe80bea0bec00000015
0x15b00070bee00000015 0xbef0bf100000015 0x3e0bf300000015 0x1680bf500000015 0x1640cdf00000015 0x860ce100000015
0xcde0ce00ce200000015 0x170016e0cd2000f000e000b000700050005000e 0x172016c0cd6000f000e000b000700050005000e
0x1720cd3016f000f000e000b000700050005000e 0x16c0cd30171000f000e000b000700050005000e
0x17c01720162016b0012000f000d000b00050005000e 0xa910186015b0001000800030000001500050006000f
0x11c01870001000500040001001500050006000f 0x11c01840001000500040001001500050006000f
0x34016e01870001000e00050001001500050006000f 0x16e018400370001000e00050001001500050006000f
0xf20c8d01890001000800030000001600050006000f 0xc8d018a00f10001000800030000001600050006000f
0xbd3017401890001001000070001001600050006000f 0xb65018c015f03e7000900040000001900050006000f
0x440180018d03e7001300050001001900050006000f 0x11e018e0caa03e7000900040000001a00050006000f
0x11e015c019103e7000900040000001c00050006000f 0x16001900bfa03e7000d000b0001001c00050006000f
0xbf70190016303e7000d000b0001001c00050006000f 0xc4501920c3e03e7000800070001001d00050006000f
0x180019600f10001001300030000001f00050006000f 0xc690196015503e7000800070001001f00050006000f 0x1f20d8700000015
0x80d8900000015 0xd860d880d8a00000015 0x220d8d00000015 0x200d8f00000015 0xd8c0d8e0d9000000015
0x1fa01620d910010000b00050001000b0005000e 0x1f401ec000e000c000b0001000b0005000e
0x162012c00de000b000500040002000b0005000e 0x1f2016200e1000e000b00050002000b0005000e 0x20300590d9200000015
0xd930d9500000015 0x2000d9700000015 0x5a0d9900000015 0xd960d980d9a00000015 0x140d9d00000015 0x160d9f00000015
0xd9c0d9e0da000000015 0xda1016200f6000c000b00050003000b0005000e 0x660da300000015 0x640da500000015
0xda20da40da600000015 0x660da900000015 0x640dab00000015 0xda80daa0dac00000015 0x10016c022d000e000d00050000000e0005000e
0x252016e0014000e00050000000e0005000e 0x1da01ca01b200af0009000800070000000e0005000e
0x1dc01b000ae01cb0009000800070000000e0005000e 0x24201cc01b3000f000800070000000e0005000e
0x24201da0d3500af000f000900080000000e0005000e 0x1f400fe0a35016d000b000500030001000e0005000e
0x16e00fe0a3501f3000b000500030001000e0005000e 0x2500ab50a3501f30013000b00030001000e0005000e
0x24e0ab70a2f01f50013000b00030001000e0005000e 0x24401f20a5d016f0010000b00050001000e0005000e
0x21e01f4000e000c000b0001000e0005000e 0xde701f202510013000c000b0001000e0005000e
0xde101f4024f0013000c000b0001000e0005000e 0x2420d8b000f000e000b0001000e0005000e
0x1f2016c00e6000e000b00050002000e0005000e 0x24e01dc0a810b520013000900040003000e0005000e
0xdf901f2016c00ff000c000b00050003000e0005000e 0xdf901f20100016f000c000b00050003000e0005000e
0x2c0e5701ca00ff000e000b00080003000e0005000e 0x6c0e6500000015 0x6e0e6700000015 0xe640e660e6800000015 0x6c0e6b00000015
0x6e0e6d00000015 0xc0eeb00000015 0xee80eea0eec00000015 0x6c0eef00000015 0x6e0ef100000015 0xeee0ef00ef200000015
0xef30ee10eed0ec80013000d000b000300150005000e 0xecf0edb01bc01850013000e0007000500150005000e
0x29a02820ee7018500130010000e000500150005000e 0x20a01bc01a1000b00080007000600150005000e
0x1d40ec00001000800030000001500150006000f 0xce014503e7000400010001001500150006000f
0x18401450001000500040001001500150006000f 0x2360eb603e7000d00040001001500150006000f
0x25a00d0018b00060002000000160004000d 0x2b00188025b0014000e0005000000160005000e 0x4c0ef500000015 0x20e0ef700000015
0xef40ef60ef800000015 0x222020c025b000e000c000b000100160005000e 0x290025a020f0011000e000b000100160005000e
0x25900750efa00000015 0xefb0efd00000015 0xef901be01880efc000e000b0007000500160005000e 0x220eff00000015
0x200f0100000015 0x101033f0006000100020000000300050010 0xf103410002000000060001000300050010
0x10103430006000300020000000300050010 0xf103450002000000060003000300050010 0x10103470006000300020001000300050010
0xf703490002000100060003000300050010 0x3480346034403420340033e033c033a03380336084500000011
0x84402c1006e006c006a006800a900a6000300030012 0x84202c1006e006c006a006800a9000f000300030012
0x84402bf006e006c0069008900a6000300030012 0x13f034b0002000400060001000400050010 0x137034d0006000100020004000400050010
0x13f034f0005000400060001000400050010 0x12903510006000100050004000400050010 0x12f03530005000400020001000400050010
0x12903550002000100050004000400050010 0x13703570005000600020001000400050010 0x12903590002000100050006000400050010
0x137035b0005000600020004000400050010 0x13f035d0002000400050006000400050010
0x35c035a03580356035403520350034e034c034a084700000011 0x11f035f0006000100040000000400050010
0x141035f0006000100040000000400050010 0x11d03610004000000060001000400050010 0x13f03610004000000060001000400050010
0x163044f0006000300020000000500050010 0x16f044f0006000300020000000500050010 0x4510002000000060003000500050010
0x16304530006000300020004000500050010 0x16f04530006000300020004000500050010 0x17304550002000400060003000500050010
0x17f04550002000400060003000500050010 0x45404520450044e044c044a0448044604440442085b00000011
0x17304570002000400030000000500050010 0xbd04590003000000020004000500050010 0x173045b0005000400030000000500050010
0xf1045d0003000000050004000500050010 0x167045f0005000400020000000500050010 0xf104610002000000050004000500050010
0x16b04630005000300020000000500050010 0xdb04650002000000050003000500050010 0x16b04670005000300020004000500050010
0x17304690002000400050003000500050010 0x4680466046404620460045e045c045a04580456085d00000011
0x85802c700220020007d007b008c00a7000500030012 0x85202c900220020007d007b008c002f000500030012
0x85a02cb00220020007d007a0078009c00b7000500030012 0x85c02cd00220020007d007a0078009c00b3000500030012
0x85402d100220020007d007a0078009c003f000500030012 0x85602cf00220020007d007a0078009c003b000500030012
0x12d054b0006000500020000000b00050010 0x1f3054d0002000000060005000b00050010 0x12d054f0004000500020000000b00050010
0x1ed05510002000000040005000b00050010 0x12d05530004000500060000000b00050010 0x20305550006000000040005000b00050010
0x1f305570004000200060000000b00050010 0x20305590006000000040002000b00050010 0x1d9055b0006000500020001000b00050010
0x1f3055d0002000100060005000b00050010 0x1d9055f0004000500020001000b00050010 0x1ed05610002000100040005000b00050010
0x1d905630004000500060001000b00050010 0x20305650006000100040005000b00050010 0x1f305670004000200060001000b00050010
0x20305690006000100040002000b00050010 0x1f3056b0004000200060005000b00050010 0x203056d0006000500040002000b00050010
0x56c056a05680566056405620560055e055c055a05580556055405520550054e054c054a05480546054405420540053e053c053a0538053605340532086f00000011
0x86c02df00160014003e003c002f00ca000c000b00030012 0x86802db00160014003d002f00c800c6000b00030012
0x86e02db00160014003d002f00c8000e000b00030012 0x231056f0004000500030000000d00050010
0x23305710003000000040005000d00050010 0x16b05730006000500030000000d00050010
0x87802fb008500260024000600040037005600a6000e00030012 0x88202f500850026002400050037005400f6000e00030012
0x87602f900850026002400050037005400e6000e00030012 0x87802f700850026002400050037005400a6000e00030012
0x87c02e90085002500070037004400f4000e00030012 0x87e02eb0085002500070037004400f0000e00030012
0x88002e90085002500070037004400b0000e00030012 0x88202ef00850025000600040037004600f6000e00030012
0x87c02f100850025000600040037004600f4000e00030012 0x87e02f300850025000600040037004600f0000e00030012
0x88002ef00850025000600040037004600b0000e00030012 0x88202e90085002500050037004400f6000e00030012
0x88202ed00850025000500360034004500f6000e00030012 0x2e90085002500050035004400f7000e00030012
0x1f906170003000500020001000f00050010 0x22f06190002000100030005000f00050010 0x6180616088500000011
0x88402ff000b0043005000a0000f00030012 0x171061b000400060001000f00040010 0x271061d0006000100000004000f00050010
0x273061f0005000400060001000f00050010 0x27106210006000100050004000f00050010 0x13906230005000400000001000f00050010
0x1030625000100050004000f00040010 0x13906270005000600000001000f00050010
0x898030b00940092004700610091008a004c001900030012 0x21106fb0002000500030000001900050010
0xd306fd0003000000020005001900050010 0x29506ff0006000500030000001900050010 0x18d07010003000000060005001900050010
0x25f07030006000500020000001900050010 0x18d07050002000000060005001900050010 0x25f07070006000300020000001900050010
0x21107090002000000060003001900050010 0x25f070b0006000300020005001900050010 0x211070d0002000500060003001900050010
0x70c070a0708070607040702070006fe06fc06fa089f00000011 0x898030f00940092004600440061009100ca004c001900030012
0x89e030d00940092004500610091008a0084001900030012 0x89a030b00940092004500610091008a000c001900030012
0x1c1070f0002000100030000001a00050010 0xd507110003000000020001001a00050010 0x1c107130006000100030000001a00050010
0x18f07150003000000060001001a00050010 0x26107170006000100020000001a00050010 0x18f07190002000000060001001a00050010
0x261071b0006000300020000001a00050010 0x18f071d0002000000060003001a00050010 0x261071f0006000300020001001a00050010
0x1c107210002000100060003001a00050010 0x8de08dc08da08d808d608d408d208d008ce08cc08cb0000001c
0x8b400660064000e000c0016001400220020007d0079008c03e700010003003f00050006001a
0x8ca00660064000e000c0016001400220020007d0079008c03e703e7000b003b00050006001a 0x7f001fb0005000300010003000b00050018
0x7f200ed012a012c000500010003000b00040018 0x7f401630006000000010003000b00050018
0x7f600f101600162000600010003000b00040018 0x7f802070006000500010003000b00050018
0x7fa0133012c012a000500000001000d000b00050018 0x7fc01fb000500030001000d000b00050018
0x7fe01f9000400030001000d000b00050018 0x7ff08e300000019 0x8000131012a012c00050001000d000b00040018 0x80108e500000019
0x80200f700040001000d000b00040018 0x80401fd000600030001000d000b00050018 0x80508e700000019 0x80108e900000019
0x80601ff000500040001000d000b00050018 0x8080203000600040001000d000b00050018 0x80908eb00000019 0x80108ed00000019
0x80908ef00000019 0x7ff08f100000019 0x80908f300000019 0x30400010001000000040005001500060014
0x30600010001000000040015001500060014 0x308000103e7000000200021001600060014 0x30a0002000100040008008a001900060014
0x30c000203e700040080008a001900060014 0xe000c030e00880001000d004800ca001900060014
0x310000203e7000000100012001a00060014 0x3120002000100040008008a001c00060014 0x314000203e700040080008a001c00060014
0x90316001003e7000f00000014001d00060014 0x31800040001000400000024001e00060014 0x31a000403e7000400200024001e00060014
0x31c00100001000f00900098001f00060014 0x31e00100001000f00800098001f00060014 0x32000100001000f00800098002200060014
0x150000001f 0x170000001f 0xd0000001f 0xf0000001f"

/-- Rows, chunk 6. -/
noncomputable def rowsB6 : List Nat := nats% "
0x9e009e209e400000015 0xae09e5009f000e00050004000000000005000e 0xaf005309e600000015 0x9e709e900000015 0x1809eb00000015
0x1a09ed00000015 0x9ea09ec09ee00000015 0x9ef00a800b10013000c000b000100000005000e 0xae09f100000015 0x6209f300000015
0x9f009f209f400000015 0x6a09f700000015 0xa809f900000015 0x9f609f809fa00000015 0x6a09fd00000015 0xb009ff00000015
0x9fc09fe0a0000000015 0x9c00b30001000300000000001500000006000f 0xa000b4009f0001000500040001001500000006000f
0xae00b209de0001000e00050001001500000006000f 0xba0a0300000015 0x40a0500000015 0xa020a040a0600000015
0xc500070a0800000015 0xa090a0b00000015 0x1420b0100000015 0xafe0b000b0200000015 0xb0301360014000e0004000000040005000e
0x12c0b0500000015 0x12a0b0700000015 0xb040b060b0800000015 0x12a0b0b00000015 0x12c0b0d00000015 0xb0a0b0c0b0e00000015
0x100b1100000015 0x120b1300000015 0xb100b120b1400000015 0x13b00130b1600000015 0xb170b1900000015 0x13b00110b1a00000015
0xb1b0b1d00000015 0x480b1f00000015 0x1200b2100000015 0xb1e0b200b2200000015 0x123004b0b2400000015 0xb250b2700000015
0x131004b0b2800000015 0xb290b2b00000015 0x12a011c0a1700ed000b00050003000100040005000e
0x12c00ec0a1d011d000b00050003000100040005000e 0xbf20bf40bf600000015 0x16b003d0bf800000015 0xbf90bfb00000015
0x40bfd00000015 0x1620bfd00000015 0x16300050bfc00000015 0x60bff00000015 0x1600bff00000015 0xbfd0c0100000015
0xbfc0bfe0c0000000015 0x40c0300000015 0x1600c0300000015 0x60c0500000015 0x1620c0500000015 0x16300070c0400000015
0xc050c0700000015 0xc020c040c0600000015 0x440c0900000015 0x1600c0b00000015 0xc080c0a0c0c00000015 0x440c0f00000015
0x1640c1100000015 0xc0e0c100c1200000015 0x1720c1500000015 0x40c1700000015
0x156019801710001000f00070000002200050006000f 0x172019801550001000f00070000002200050006000f 0x100ce500000015
0x120ce700000015 0xce40ce60ce800000015 0x140ceb00000015 0x160ced00000015 0xcea0cec0cee00000015
0x15601b8012300060005000000070004000d 0x154012201b900060005000000070004000d 0x1a201b400040003000100070004000d
0x1b001ae01b900060005000200070004000d 0x3a0cf100000015 0x1ac0cf300000015 0xcf00cf20cf400000015 0x1ba0cf700000015
0x3a0cf900000015 0xcf60cf80cfa00000015 0x1b20bed0121000e00050004000000070005000e
0x1b201220be6000e00050004000000070005000e 0x1b001200bec000e00050004000000070005000e 0x3e0cfd00000015 0x1ac0cff00000015
0xcfc0cfe0d0000000015 0x1af00050d0200000015 0x2020da10013000c000b0003000b0005000e
0xda102010013000c000b0003000b0005000e 0xe0db100000015 0xc0db300000015 0xdb00db20db400000015 0xc0db700000015
0xe0db900000015 0xdb60db80dba00000015 0xc0dbd00000015 0xe0dbf00000015 0xdbc0dbe0dc000000015
0x1d80c0d0b4f02030013000900050004000b0005000e 0x780dc300000015 0x2000dc500000015 0xdc20dc40dc600000015
0x1f3007d0dc800000015 0xdc90dcb00000015 0xd85098f016201ef000f000d000b0005000b0005000e 0x1f40dcd00000015
0x820dcf00000015 0xdcc0dce0dd000000015 0x1f20dd300000015 0x820dd500000015 0xdd20dd40dd600000015 0x1f900810dd800000015
0xe6a0e6c0e6e00000015 0xe6f0e450dbb0ab40013000d000b0003000e0005000e 0xe690e3f0dc10ab60013000d000b0003000e0005000e
0x244022c01dc01370010000d00090004000e0005000e 0x1f4019e016c0075000e000b00060005000e0005000e 0x780e7100000015
0x24e0e7300000015 0xe700e720e7400000015 0x780e7700000015 0x24e0e7700000015 0x2500e7900000015 0xe760e780e7a00000015
0xe7b0d5d016e01b30013000800070005000e0005000e 0xe7501b2016c0d5c0013000800070005000e0005000e 0x16c0e7d00000015
0x860e7f00000015 0xe7c0e7e0e8000000015 0x24401dc0e81007d0010000e00090005000e0005000e
0x2460020016e01f30010000e000b0005000e0005000e 0x2001f4016e02450010000e000b0005000e0005000e
0x22a0dd701ca0d2e000d000b00080007000e0005000e 0x22c0dd10d2f01cb000d000b00080007000e0005000e 0x260e8300000015
0x1f40e8500000015 0xe820e840e8600000015 0xefe0f000f0200000015 0xf03020c018802850010000e000b000500160005000e
0x284023801e202b100140010000d000900160005000e 0x28600e8014900050003000000190004000d
0x1480298011500050004000000190004000d 0x2920210025d00060003000200190004000d 0x2860298027700050004000300190004000d
0x60f0500000015 0xd20f0700000015 0xf040f060f0800000015 0xd20f0b00000015 0x40f0d00000015 0xf0a0f0c0f0e00000015
0x1480f0f025f000e00040001000000190005000e 0x14a0f09025d000e00040001000000190005000e
0x25e023a00d3000e000d0001000000190005000e 0x2b2025e00d30014000e0001000000190005000e 0x40f1100000015 0x18c0f1300000015
0xf100f120f1400000015 0x18c0f1700000015 0x60f1900000015 0xf160f180f1a00000015
0xf1b014a025d000e00050004000000190005000e 0xf150148025f000e00050004000000190005000e 0x360035e084900000011
0x84802c3001f007300060009000400030012 0xef03630004000100030000000400050010 0x12303650003000000040001000400050010
0x11f03670006000100030000000400050010 0x12303690003000000060001000400050010 0x11f036b0006000100040000000400050010
0x13f036d0004000000060001000400050010 0x11f036f0006000300040000000400050010 0x13f03710004000000060003000400050010
0x12303730006000300040001000400050010 0x13f03750004000100060003000400050010
0x37403720370036e036c036a0368036603640362084b00000011 0x84602c5001f007200700016000f000400030012
0x84a02c3001f007100060019000400030012 0x12703770002000400030001000400050010 0x12d03790003000100020004000400050010
0x127037b0005000400030001000400050010 0x13b037d0003000100050004000400050010 0x127037f0005000400020001000400050010
0x13103810002000100050004000400050010 0x12d03830005000300020001000400050010 0x13103850002000100050003000400050010
0x12d03870005000300020004000400050010 0x13103890002000400050003000400050010
0x85a02c700220020007d0079008c00b7000500030012 0x85402c900220020007d0079008c003f000500030012
0x85602c700220020007d0079008c003b000500030012 0x155046b000400060001000700040010 0x1a3046d0006000100000004000700050010
0xa5046d0006000100000004000700050010 0x1b9046f0005000400060001000700050010 0x1a304710006000100050004000700050010
0x1a504710006000100050004000700050010 0x12304730005000400000001000700050010 0x1a30475000100050004000700040010
0x1a50475000100050004000700040010 0x12304770005000600000001000700050010 0x1550479000100050006000700040010
0x123047b0005000600000004000700050010 0x155047d000400050006000700040010
0x47c047a04780476047404720470046e046c046a085f00000011 0x1b7047f0002000400060001000700050010
0x1a304810006000100020004000700050010 0x1b904830005000400060001000700050010 0x1a304850006000100050004000700050010
0x1af04870005000400020001000700050010 0x1a304890002000100050004000700050010 0x1af048b0005000600020001000700050010
0x1a7048d0002000100050006000700050010 0x23305750003000000060005000d00050010 0x16b05770006000500040000000d00050010
0x13105790004000000060005000d00050010 0x16b057b0006000300040000000d00050010 0x231057d0004000000060003000d00050010
0x235057f0006000300040005000d00050010 0x23105810004000500060003000d00050010
0x580057e057c057a05780576057405720570056e087100000011 0x87002e50083000e000c0033008c00c4000d00030012
0xfd05830002000400030000000d00050010 0x1f105850003000000020004000d00050010 0xfd05870005000400030000000d00050010
0x23305890003000000050004000d00050010 0xfd058b0005000400020000000d00050010 0x58d0002000000050004000d00050010
0xe5058f0005000300020000000d00050010 0x5910002000000050003000d00050010 0x1f105930005000300020004000d00050010
0x5950002000400050003000d00050010 0x59405920590058e058c058a0588058605840582087300000011
0x87202e70083000e000c0033008c004c000d00030012 0x2e9008700270007003700440080000e00030012
0x1dd05970003000500020001000e00050010 0x1b305970003000500020001000e00050010 0x22d05970003000500020001000e00050010
0x1710629000100050006000f00040010 0x271062b0005000600000004000f00050010 0x171062d000400050006000f00040010
0x62c062a06280626062406220620061e061c061a088700000011 0x271062f0006000100040000000f00050010
0x17106310004000000060001000f00050010 0x630062e088900000011 0xcb06330002000100030000000f00050010
0x1b506350003000000020001000f00050010 0x17306370006000100030000000f00050010 0x1b506390003000000060001000f00050010
0x173063b0006000100020000000f00050010 0x243063d0002000000060001000f00050010 0x173063f0006000300020000000f00050010
0x24306410002000000060003000f00050010 0x1b506430006000300020001000f00050010 0x24306450002000100060003000f00050010
0x64406420640063e063c063a0638063606340632088b00000011 0x88602ff00090043005000f4000f00030012
0x8860301000900420040005200f4000f00030012 0x88a0301000900420040005200a6000f00030012
0x88802ff00090041005000f6000f00030012 0x88a02ff00090041005000a6000f00030012 0xcd06470002000100030000001200050010
0x1ff06490003000000020001001200050010 0x720071e071c071a07180716071407120710070e08a100000011
0x8a00311009700430091007300120059001a00030012 0x14d07230004000500030000001c00050010
0x27907250003000000040005001c00050010 0x14d07270006000500030000001c00050010 0x19107290003000000060005001c00050010
0x14d072b0006000500040000001c00050010 0x191072d0004000000060005001c00050010 0x279072f0006000300040000001c00050010
0x19107310004000000060003001c00050010 0x27907330006000300040005001c00050010 0x2b507350004000500060003001c00050010
0x73407320730072e072c072a072807260724072208a300000011 0x11707370002000400030000001c00050010
0x27907390003000000020004001c00050010 0x117073b0005000400030000001c00050010 0x279073d0003000000050004001c00050010
0x14d073f0005000400020000001c00050010 0x23d07410002000000050004001c00050010 0x14d07430005000300020000001c00050010
0x23d07450002000000050003001c00050010 0x27907470005000300020004001c00050010 0x23d07490002000400050003001c00050010
0x7480746074407420740073e073c073a0738073608a500000011 0x8a40313003d009700940092004b008a00b3001c00030012
0x7ff08f500000019 0x8f408f208f008ee08ec08ea08e808e608e408e208e10000001c
0x8e000660064000e000c0016001400160014003f002f00c803e70001000d00c4000b0006001a
0x80a013b012c012a0005000003e70010000b00050018 0x80c01630006000003e70010000b00050018
0x80e02030006000403e70010000b00050018 0x8100002000300010003000b00050018 0x81108f900000019 0x7f308fb00000019
0x81200b700c400c6000200010003000b00040018 0x81308fb00000019 0x7f508fd00000019 0x7f108fd00000019 0x7f308ff00000019
0x7f708ff00000019 0x7f5090100000019 0x81400fd01f001ee0005000200010003000b00050018 0x815090100000019
0x816010101f401f20006000200010003000b00050018 0x81801ef0002000500010003000b00050018 0x819090300000019
0x7f7090300000019 0x7f5090500000019 0x817090500000019 0x811090700000019"

/-- Packed rows of core B, in chunks. -/
noncomputable def rowsB : List (List Nat) := [rowsB0, rowsB1, rowsB2, rowsB3, rowsB4, rowsB5, rowsB6]

end Minimality.H21.SAT
