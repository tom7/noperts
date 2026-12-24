-- Generated; do not edit by hand.
module

public meta import Minimality.SAT.Data
public import Minimality.SignSAT.ClassDec
public import Minimality.Type08SAT.RuleData

@[expose] public section

/-!
Core EIGHT of type 08: untrusted data, every row is checked in Lean.

Names: terms of `W` (TCore) in the prefix notation of `prefix_terms%` (Minimality/SAT/Data.lean); variable `i` of a row is name `i`,
counted from 1.  Rows: one number per clause, as `Minimality.SATRow.decRow` reads it: 16 bit digits, low digit first: family + 1,
the number of parameters, the parameters, and a code for each literal, `2 i + (1 if negated)`.
-/

set_option maxRecDepth 100000
open Minimality.H08.SAT Minimality.H16T.SAT Minimality.H29.SAT

open Minimality.SignSAT
attribute [local instance] Minimality.H08.SAT.shape Minimality.H08.SAT.ruleData Minimality.H08.SAT.tieData
namespace Minimality.H08K.SAT

/-- Names, chunk 0. -/
noncomputable def namesEIGHT0 : List W := prefix_terms% W V "
base kv 2 1 18 base ng kv 2 1 18 base fv 0 4 5 base ng fv 0 4 5 base kv 0 0 11 base ng kv 0 0 11 base fv 1 2 3 base ng
fv 1 2 3 base kv 2 3 13 base ng kv 2 3 13 base fv 1 2 5 base ng fv 1 2 5 base fv 5 0 1 base ng fv 5 0 1 base kv 5 11
20 base ng kv 5 11 20 base fv 0 5 6 base ng fv 0 5 6 base fv 2 1 3 base ng fv 2 1 3 base kv 0 1 7 base ng kv 0 1 7
base fv 3 0 2 base ng fv 3 0 2 base kv 5 13 17 base ng kv 5 13 17 base fv 2 3 6 base ng fv 2 3 6 base fv 6 0 2 base ng
fv 6 0 2 base fv 5 0 4 base ng fv 5 0 4 base gate T fv 2 3 6 T ng kv 2 3 13 base gate F gate T fv 2 3 6 T ng kv 2 3 13
F gate T kv 2 3 13 T ng fv 2 3 6 base fv 3 2 5 base ng fv 3 2 5 base fv 6 2 3 base ng fv 6 2 3 base fv 3 0 4 base ng
fv 3 0 4 base gate T fv 1 2 5 T ng fv 2 1 3 base gate F gate T fv 1 2 5 T ng fv 2 1 3 F gate T fv 2 1 3 T ng fv 1 2 5
base fv 1 2 6 base ng fv 1 3 5 base fv 0 4 6 base ng fv 0 4 6 base fv 1 5 6 base ng fv 1 5 6 base fv 4 0 2 base ng fv
4 0 2 base fv 1 3 6 base ng fv 1 3 6 base fv 2 1 6 base ng fv 2 1 6 base gate T fv 1 2 5 T ng fv 0 5 6 base gate T fv
0 5 6 T ng fv 1 2 5 base gate F gate T fv 0 5 6 T ng fv 1 2 5 F gate T fv 1 2 5 T ng fv 0 5 6 base fv 6 0 1 base ng fv
6 0 1 base gate T ng fv 0 4 5 T ng fv 1 2 3 base gate T fv 0 4 5 T fv 1 2 3 base gate F gate T fv 0 4 5 T fv 1 2 3 F
gate T ng fv 0 4 5 T ng fv 1 2 3 base gate T fv 1 2 3 T ng fv 0 4 5 base gate T fv 0 4 5 T ng fv 1 2 3 base gate F
gate T fv 0 4 5 T ng fv 1 2 3 F gate T fv 1 2 3 T ng fv 0 4 5 base fv 3 2 4 base fv 4 2 5 base ng fv 4 2 5 base fv 3 4
5 base ng fv 3 4 5 base gate T ng fv 1 2 3 T ng fv 3 2 5 base gate T fv 1 2 3 T fv 3 2 5 base gate F gate T fv 1 2 3 T
fv 3 2 5 F gate T ng fv 1 2 3 T ng fv 3 2 5 base gate T fv 3 2 5 T ng fv 1 2 3 base gate T fv 1 2 3 T ng fv 3 2 5 base
gate F gate T fv 1 2 3 T ng fv 3 2 5 F gate T fv 3 2 5 T ng fv 1 2 3 base gate T fv 3 0 2 T ng fv 6 0 1 base gate T fv
6 0 1 T ng fv 3 0 2 base gate F gate T fv 3 0 2 T ng fv 6 0 1 F gate T fv 6 0 1 T ng fv 3 0 2 base fv 6 1 3 base ng fv
6 1 3 base nv 1 3 6 base ng nv 1 3 6 base fv 6 1 2 base ng fv 6 1 2 base fv 4 2 3 base ng fv 4 2 3 base fv 5 1 4 base
ng fv 5 1 4 base gate T fv 1 2 3 T ng fv 6 0 2 base gate F gate T fv 1 2 3 T ng fv 6 0 2 F gate T fv 6 0 2 T ng fv 1 2
3 base gate T ng fv 3 0 4 T ng fv 4 0 2 base gate T fv 3 0 4 T fv 4 0 2 base gate F gate T fv 3 0 4 T fv 4 0 2 F gate
T ng fv 3 0 4 T ng fv 4 0 2 base gate T ng fv 0 5 6 T ng fv 3 0 2 base gate T fv 0 5 6 T fv 3 0 2 base gate F gate T
fv 0 5 6 T fv 3 0 2 F gate T ng fv 0 5 6 T ng fv 3 0 2 base gate T fv 0 5 6 T ng fv 3 0 2 base gate F gate T fv 0 5 6
T ng fv 3 0 2 F gate T fv 3 0 2 T ng fv 0 5 6 base gate T ng fv 1 2 5 T ng fv 3 0 2 base gate T fv 1 2 5 T fv 3 0 2
base gate F gate T fv 1 2 5 T fv 3 0 2 F gate T ng fv 1 2 5 T ng fv 3 0 2 base gate T ng fv 3 0 4 T ng fv 5 1 4 base
gate T fv 3 0 4 T fv 5 1 4 base gate F gate T fv 3 0 4 T fv 5 1 4 F gate T ng fv 3 0 4 T ng fv 5 1 4 base gate T fv 2
3 6 T ng fv 1 2 3 base gate T fv 1 2 3 T ng fv 2 3 6 base gate F gate T fv 1 2 3 T ng fv 2 3 6 F gate T fv 2 3 6 T ng
fv 1 2 3 base gate T fv 1 2 5 T fv 6 2 3 base gate F gate T fv 1 2 5 T fv 6 2 3 F gate T ng fv 1 2 5 T ng fv 6 2 3
base gate T ng fv 2 3 6 T ng fv 6 0 2 base gate T fv 2 3 6 T fv 6 0 2 base gate F gate T fv 2 3 6 T fv 6 0 2 F gate T
ng fv 2 3 6 T ng fv 6 0 2 base gate T fv 6 0 2 T ng fv 2 3 6 base gate T fv 2 3 6 T ng fv 6 0 2 base gate F gate T fv
2 3 6 T ng fv 6 0 2 F gate T fv 6 0 2 T ng fv 2 3 6 base tp 0 1 base tq 0 1 base tp 0 2 base tp 0 3 base tq 0 3 base
tp 0 5 base tp 0 6 base tq 0 6 base tp 0 7 base tq 0 7 base tp 0 8 base tq 0 8 base tp 0 10 base tq 0 10 base tp 0 11
base tq 0 11 base tp 0 12 base tq 0 12 base tp 0 13 base tq 0 13 base tp 0 14 base tq 0 14 base tq 0 15 base tp 0 16
base tq 0 16 base tp 0 17 base tq 0 17 base tp 0 18 base tq 0 18 base tp 0 19 base tq 0 19 base tp 0 20 base tq 0 20
base tq 0 21 base tp 0 23 base tp 0 24 base tq 0 25 base tp 0 26 base tq 0 26 base tp 0 27 base tp 0 28 base tq 0 29
base tp 1 2 base tq 1 2 base tp 1 3 base tq 1 3 base tp 1 4 base tq 1 4 base tp 1 5 base tp 1 6 base tq 1 6 base tp 1
7 base tq 1 7 base tp 1 8 base tq 1 8 base tp 1 9 base tp 1 10 base tq 1 10 base tp 1 11 base tq 1 11 base tp 1 12
base tq 1 12 base tp 1 13 base tq 1 13 base tp 1 14 base tq 1 14 base tp 1 15 base tq 1 15 base tp 1 16 base tq 1 16
base tp 1 17 base tq 1 17 base tp 1 18 base tq 1 18 base tp 1 19 base tq 1 19 base tp 1 20 base tq 1 20 base tp 1 21
base tq 1 21 base tp 1 22 base tq 1 22 base tp 1 23 base tp 1 24"

/-- Names, chunk 1. -/
noncomputable def namesEIGHT1 : List W := prefix_terms% W V "
base tq 1 24 base tp 1 25 base tq 1 25 base tp 1 26 base tq 1 26 base tp 1 27 base tp 1 29 base tq 1 29 base tp 2 3
base tq 2 3 base tp 2 7 base tq 2 8 base tp 2 10 base tp 2 11 base tq 2 11 base tp 2 13 base tq 2 13 base tp 2 14 base
tq 2 16 base tp 2 17 base tq 2 17 base tp 2 20 base tq 2 21 base tq 2 22 base tq 2 24 base tq 2 26 base tp 2 27 base
tq 2 29 base tq 3 4 base tp 3 5 base tq 3 6 base tp 3 7 base tq 3 7 base tp 3 8 base tq 3 8 base tp 3 10 base tq 3 10
base tp 3 11 base tq 3 11 base tp 3 12 base tp 3 13 base tq 3 13 base tp 3 14 base tq 3 14 base tp 3 15 base tp 3 16
base tq 3 16 base tp 3 17 base tp 3 18 base tq 3 18 base tp 3 19 base tq 3 19 base tp 3 20 base tq 3 20 base tq 3 21
base tp 3 22 base tq 3 22 base tp 3 23 base tq 3 24 base tp 3 25 base tq 3 25 base tp 3 26 base tq 3 26 base tq 3 27
base tp 3 28 base tp 3 29 base tq 3 29 base tp 4 7 base tp 4 8 base tp 4 11 base tq 4 11 base tp 4 13 base tq 4 13
base tp 4 16 base tq 4 16 base tp 4 19 base tq 4 21 base tp 4 29 base tq 4 29 base tp 5 8 base tq 5 8 base tp 5 11
base tp 5 13 base tp 5 17 base tp 5 29 base tq 5 29 base tp 6 7 base tp 6 8 base tq 6 8 base tp 6 10 base tp 6 11 base
tq 6 11 base tp 6 13 base tq 6 13 base tp 6 17 base tq 6 17 base tp 6 18 base tq 6 18 base tp 6 19 base tq 6 20 base
tp 6 21 base tq 6 21 base tp 6 22 base tp 6 24 base tp 6 25 base tq 6 26 base tp 6 27 base tq 6 28 base tp 6 29 base
tp 7 8 base tq 7 8 base tp 7 10 base tq 7 10 base tp 7 11 base tq 7 11 base tp 7 12 base tq 7 12 base tp 7 13 base tq
7 13 base tp 7 14 base tq 7 15 base tp 7 16 base tq 7 16 base tp 7 17 base tq 7 17 base tp 7 18 base tp 7 19 base tq 7
19 base tp 7 20 base tq 7 20 base tp 7 21 base tq 7 21 base tp 7 22 base tq 7 23 base tp 7 25 base tq 7 26 base tp 7
27 base tp 7 28 base tp 7 29 base tp 8 10 base tp 8 11 base tq 8 11 base tp 8 12 base tp 8 13 base tq 8 13 base tp 8
14 base tq 8 14 base tp 8 17 base tq 8 17 base tp 8 18 base tq 8 18 base tq 8 19 base tp 8 20 base tq 8 20 base tp 8
21 base tq 8 22 base tp 8 23 base tq 8 23 base tp 8 24 base tq 8 24 base tp 8 25 base tq 8 25 base tp 8 27 base tp 8
29 base tq 9 11 base tp 9 13 base tq 9 20 base tp 9 25 base tp 10 11 base tq 10 11 base tp 10 12 base tq 10 12 base tp
10 13 base tq 10 13 base tp 10 14 base tq 10 14 base tp 10 16 base tp 10 17 base tq 10 17 base tp 10 18 base tq 10 18
base tp 10 19 base tq 10 19 base tp 10 20 base tq 10 20 base tp 10 21 base tp 10 23 base tq 10 23 base tq 10 24 base
tp 10 26 base tq 10 26 base tp 10 27 base tp 10 28 base tq 10 28 base tp 10 29 base tp 11 12 base tq 11 12 base tp 11
13 base tq 11 13 base tp 11 14"

/-- Names, chunk 2. -/
noncomputable def namesEIGHT2 : List W := prefix_terms% W V "
base tq 11 14 base tp 11 15 base tq 11 15 base tp 11 16 base tq 11 16 base tp 11 17 base tq 11 17 base tp 11 18 base
tq 11 18 base tp 11 19 base tq 11 19 base tp 11 20 base tq 11 20 base tp 11 21 base tq 11 21 base tp 11 22 base tq 11
22 base tq 11 23 base tp 11 24 base tq 11 24 base tq 11 25 base tp 11 26 base tq 11 26 base tp 11 27 base tq 11 27
base tp 11 28 base tp 11 29 base tq 11 29 base tp 12 13 base tq 12 13 base tp 12 17 base tq 12 17 base tp 12 18 base
tq 12 18 base tq 12 19 base tp 12 20 base tp 12 21 base tq 12 21 base tp 12 23 base tp 12 26 base tq 12 26 base tp 12
27 base tp 12 28 base tp 12 29 base tq 12 29 base tp 13 14 base tq 13 14 base tp 13 15 base tq 13 15 base tp 13 16
base tq 13 16 base tp 13 17 base tq 13 17 base tp 13 18 base tq 13 18 base tp 13 19 base tq 13 19 base tp 13 20 base
tq 13 20 base tp 13 21 base tq 13 21 base tp 13 23 base tp 13 24 base tq 13 24 base tp 13 25 base tp 13 26 base tq 13
26 base tp 13 27 base tp 13 28 base tq 13 28 base tp 13 29 base tq 13 29 base tp 14 17 base tq 14 17 base tp 14 18
base tq 14 18 base tp 14 19 base tp 14 20 base tq 14 20 base tp 14 21 base tq 14 21 base tp 14 23 base tp 14 24 base
tq 14 24 base tq 14 25 base tq 14 26 base tp 14 27 base tp 14 29 base tq 14 29 base tp 15 17 base tq 15 20 base tp 15
21 base tq 15 22 base tp 15 23 base tp 16 17 base tq 16 18 base tq 16 19 base tq 16 20 base tp 16 21 base tp 16 24
base tq 16 24 base tq 16 26 base tp 16 29 base tp 17 18 base tq 17 18 base tp 17 19 base tp 17 20 base tp 17 21 base
tq 17 21 base tp 17 22 base tq 17 22 base tp 17 23 base tq 17 23 base tq 17 26 base tp 17 27 base tp 17 28 base tp 17
29 base tq 17 29 base tp 18 19 base tq 18 19 base tp 18 20 base tq 18 20 base tq 18 21 base tq 18 23 base tp 18 24
base tq 18 24 base tp 18 25 base tq 18 25 base tp 18 27 base tq 18 27 base tp 18 28 base tq 18 28 base tp 18 29 base
tq 18 29 base tp 19 20 base tq 19 20 base tp 19 21 base tq 19 21 base tp 19 22 base tq 19 22 base tp 19 25 base tq 19
25 base tp 19 27 base tq 19 27 base tp 19 28 base tq 19 28 base tq 19 29 base tp 20 21 base tq 20 21 base tp 20 22
base tp 20 23 base tq 20 23 base tp 20 24 base tq 20 25 base tp 20 28 base tp 20 29 base tq 20 29 base tp 21 21 base
tp 27 27 base tp 29 29 base gate F gate T fv 0 5 6 T tq 0 2 F gate T ng fv 0 5 6 T tp 0 2 base gate T ng fv 1 2 5 T tq
0 1 base gate T fv 1 2 5 T tp 0 1 base gate F gate T fv 1 2 5 T tp 0 1 F gate T ng fv 1 2 5 T tq 0 1 base gate T ng fv
1 2 5 T tp 0 1 base gate T fv 1 2 5 T tq 0 1 base gate F gate T fv 1 2 5 T tq 0 1 F gate T ng fv 1 2 5 T tp 0 1 base
gate T kv 0 1 7 T ng fv 0 4 6 base gate T fv 0 4 6 T ng kv 0 1 7 base gate F gate T fv 0 4 6 T ng kv 0 1 7 F gate T kv
0 1 7 T ng fv 0 4 6 base gate T ng fv 0 5 6 T tq 0 7 base gate T fv 0 5 6 T tp 0 7 base gate F gate T fv 0 5 6 T tp 0
7 F gate T ng fv 0 5 6 T tq 0 7 base gate T ng fv 0 4 5 T tp 0 13 base gate T fv 0 4 5 T tq 0 13 base gate F gate T fv
0 4 5 T tq 0 13 F gate T ng fv 0 4 5 T tp 0 13 base lv 3 4 6 0 2 base ng lv 3 4 6 0 2 base gate T kv 0 0 11 T tq 0 6
base gate T ng kv 0 0 11 T tp 0 6 base gate F gate T kv 0 0 11 T tq 0 6 F gate T ng kv 0 0 11 T tp 0 6 base gate T fv
2 1 3 T ng kv 2 3 13 base gate T kv 2 3 13 T ng fv 2 1 3 base gate F gate T fv 2 1 3 T ng kv 2 3 13 F gate T kv 2 3 13
T ng fv 2 1 3 base gate T fv 1 3 6 T tq 0 7 base gate F gate T fv 1 3 6 T tq 0 7 F gate T ng fv 1 3 6 T tp 0 7 base
gate T fv 1 2 5 T tp 0 14 base gate F gate T fv 1 2 5 T tp 0 14 F gate T ng fv 1 2 5 T tq 0 14 base gate T ng fv 1 2 5
T tq 0 18 base gate T fv 1 2 5 T tp 0 18 base gate F gate T fv 1 2 5 T tp 0 18 F gate T ng fv 1 2 5 T tq 0 18 base
gate T fv 1 5 6 T tp 0 14 base gate F gate T fv 1 5 6 T tp 0 14 F gate T ng fv 1 5 6 T tq 0 14 base gate T fv 1 5 6 T
tp 0 18 base gate T ng fv 1 5 6 T tq 0 18 base gate F gate T fv 1 5 6 T tp 0 18 F gate T ng fv 1 5 6 T tq 0 18 base ng
lv 0 1 6 2 3 base lv 1 2 4 5 6 base lv 1 3 4 5 6 base gate T kv 5 11 20 T ng fv 5 1 4"

/-- Names, chunk 3. -/
noncomputable def namesEIGHT3 : List W := prefix_terms% W V "
base gate F gate T fv 5 1 4 T ng kv 5 11 20 F gate T kv 5 11 20 T ng fv 5 1 4 base gate T fv 5 0 1 T tq 0 8 base gate
F gate T fv 5 0 1 T tq 0 8 F gate T ng fv 5 0 1 T tp 0 8 base gate T kv 0 1 7 T tp 0 3 base gate F gate T kv 0 1 7 T
tp 0 3 F gate T ng kv 0 1 7 T tq 0 3 base gate T fv 2 3 6 T tp 0 1 base gate T ng fv 2 3 6 T tq 0 1 base gate F gate T
fv 2 3 6 T tp 0 1 F gate T ng fv 2 3 6 T tq 0 1 base gate T ng kv 0 1 7 T tq 0 8 base gate T kv 0 1 7 T tp 0 8 base
gate F gate T kv 0 1 7 T tp 0 8 F gate T ng kv 0 1 7 T tq 0 8 base gate T fv 3 0 4 T tp 0 1 base gate T ng fv 3 0 4 T
tq 0 1 base gate F gate T fv 3 0 4 T tp 0 1 F gate T ng fv 3 0 4 T tq 0 1 base gate T ng fv 2 1 6 T tp 0 7 base gate T
fv 2 1 6 T tq 0 7 base gate F gate T fv 2 1 6 T tq 0 7 F gate T ng fv 2 1 6 T tp 0 7 base gate T kv 0 1 7 T tp 0 13
base gate F gate T kv 0 1 7 T tp 0 13 F gate T ng kv 0 1 7 T tq 0 13 base gate T ng kv 0 1 7 T tp 0 13 base gate T kv
0 1 7 T tq 0 13 base gate F gate T kv 0 1 7 T tq 0 13 F gate T ng kv 0 1 7 T tp 0 13 base gate T ng kv 0 1 7 T tp 0 16
base gate T kv 0 1 7 T tq 0 16 base gate F gate T kv 0 1 7 T tq 0 16 F gate T ng kv 0 1 7 T tp 0 16 base gate F gate F
gate T fv 0 4 6 T kv 0 1 7 F gate T ng fv 0 4 6 T ng kv 0 1 7 T tp 0 3 base gate F gate F gate T fv 0 4 6 T ng kv 0 1
7 F gate T kv 0 1 7 T ng fv 0 4 6 T tq 0 3 base gate F gate F gate F gate T fv 0 4 6 T kv 0 1 7 F gate T ng fv 0 4 6 T
ng kv 0 1 7 T tp 0 3 F gate F gate F gate T fv 0 4 6 T ng kv 0 1 7 F gate T kv 0 1 7 T ng fv 0 4 6 T tq 0 3 base gate
T ng kv 0 1 7 T tq 0 20 base gate T kv 0 1 7 T tp 0 20 base gate F gate T kv 0 1 7 T tp 0 20 F gate T ng kv 0 1 7 T tq
0 20 base gate T fv 2 1 6 T tp 0 11 base gate T ng fv 2 1 6 T tq 0 11 base gate F gate T fv 2 1 6 T tp 0 11 F gate T
ng fv 2 1 6 T tq 0 11 base gate T fv 2 1 6 T tp 0 13 base gate T ng fv 2 1 6 T tq 0 13 base gate F gate T fv 2 1 6 T
tp 0 13 F gate T ng fv 2 1 6 T tq 0 13 base gate T ng fv 3 0 2 T tq 0 3 base gate F gate T fv 3 0 2 T tp 0 3 F gate T
ng fv 3 0 2 T tq 0 3 base gate T fv 6 0 2 T tq 0 3 base gate T ng fv 6 0 2 T tp 0 3 base gate F gate T fv 6 0 2 T tq 0
3 F gate T ng fv 6 0 2 T tp 0 3 base gate T ng kv 2 1 18 T tp 0 13 base gate F gate T kv 2 1 18 T tq 0 13 F gate T ng
kv 2 1 18 T tp 0 13 base gate T kv 2 1 18 T tp 0 13 base gate T ng kv 2 1 18 T tq 0 13 base gate F gate T kv 2 1 18 T
tp 0 13 F gate T ng kv 2 1 18 T tq 0 13 base gate T fv 4 0 2 T tp 0 13 base gate T ng fv 4 0 2 T tq 0 13 base gate F
gate T fv 4 0 2 T tp 0 13 F gate T ng fv 4 0 2 T tq 0 13 base gate T fv 4 0 2 T tq 0 14 base gate T ng fv 4 0 2 T tp 0
14 base gate F gate T fv 4 0 2 T tq 0 14 F gate T ng fv 4 0 2 T tp 0 14 base gate T fv 4 0 2 T tq 0 17 base gate T ng
fv 4 0 2 T tp 0 17 base gate F gate T fv 4 0 2 T tq 0 17 F gate T ng fv 4 0 2 T tp 0 17 base gate T fv 4 0 2 T tq 0 19
base gate T ng fv 4 0 2 T tp 0 19 base gate F gate T fv 4 0 2 T tq 0 19 F gate T ng fv 4 0 2 T tp 0 19 base gate T fv
4 0 2 T tq 0 20 base gate T ng fv 4 0 2 T tp 0 20 base gate F gate T fv 4 0 2 T tq 0 20 F gate T ng fv 4 0 2 T tp 0 20
base gate T fv 6 0 2 T tp 0 11 base gate F gate T fv 6 0 2 T tp 0 11 F gate T ng fv 6 0 2 T tq 0 11 base gate T ng fv
6 0 2 T tq 0 13 base gate F gate T fv 6 0 2 T tp 0 13 F gate T ng fv 6 0 2 T tq 0 13 base gate T fv 6 0 3 T tq 0 3
base gate T ng fv 6 0 3 T tp 0 3 base gate F gate T fv 6 0 3 T tq 0 3 F gate T ng fv 6 0 3 T tp 0 3 base gate T fv 3 0
4 T tq 0 7 base gate F gate T fv 3 0 4 T tq 0 7 F gate T ng fv 3 0 4 T tp 0 7 base gate T fv 3 0 4 T tq 0 10 base gate
F gate T fv 3 0 4 T tq 0 10 F gate T ng fv 3 0 4 T tp 0 10 base gate T ng fv 3 0 4 T tp 0 17 base gate T fv 3 0 4 T tq
0 17 base gate F gate T fv 3 0 4 T tq 0 17 F gate T ng fv 3 0 4 T tp 0 17 base gate T ng fv 3 0 4 T tq 0 18 base gate
T fv 3 0 4 T tp 0 18 base gate F gate T fv 3 0 4 T tp 0 18 F gate T ng fv 3 0 4 T tq 0 18 base gate T ng fv 5 1 4 T tq
0 3 base gate T fv 5 1 4 T tp 0 3 base gate F gate T fv 5 1 4 T tp 0 3 F gate T ng fv 5 1 4 T tq 0 3 base gate T ng fv
5 0 4 T tq 0 16 base gate F gate T fv 5 0 4 T tp 0 16 F gate T ng fv 5 0 4 T tq 0 16 base gate T fv 5 0 4 T tp 0 18
base gate T ng fv 5 0 4 T tq 0 18 base gate F gate T fv 5 0 4 T tp 0 18 F gate T ng fv 5 0 4 T tq 0 18 base gate T kv
5 11 20 T tq 0 13 base gate T ng kv 5 11 20 T tp 0 13 base gate F gate T kv 5 11 20 T tq 0 13 F gate T ng kv 5 11 20 T
tp 0 13 base gate T fv 3 2 5 T tq 0 11 base gate T ng fv 3 2 5 T tp 0 11 base gate F gate T fv 3 2 5 T tq 0 11 F gate
T ng fv 3 2 5 T tp 0 11 base gate T fv 3 2 5 T tp 0 11 base gate T ng fv 3 2 5 T tq 0 11 base gate F gate T fv 3 2 5 T
tp 0 11 F gate T ng fv 3 2 5 T tq 0 11 base gate T fv 3 4 5 T tq 0 13 base gate T ng fv 3 4 5 T tp 0 13 base gate F
gate T fv 3 4 5 T tq 0 13 F gate T ng fv 3 4 5 T tp 0 13 base gate T ng fv 3 2 5 T tq 0 18 base gate T fv 3 2 5 T tp 0
18 base gate F gate T fv 3 2 5 T tp 0 18 F gate T ng fv 3 2 5 T tq 0 18 base gate T fv 6 1 3 T tp 0 17 base gate T ng
fv 6 1 3 T tq 0 17 base gate F gate T fv 6 1 3 T tp 0 17 F gate T ng fv 6 1 3 T tq 0 17 base gate T ng fv 4 2 5 T tp 0
11 base gate F gate T fv 4 2 5 T tq 0 11 F gate T ng fv 4 2 5 T tp 0 11 base gate T fv 4 2 3 T tq 0 13 base gate T ng
fv 4 2 3 T tp 0 13 base gate F gate T fv 4 2 3 T tq 0 13 F gate T ng fv 4 2 3 T tp 0 13 base gate T ng fv 5 1 4 T tq 0
11 base gate T fv 5 1 4 T tp 0 11 base gate F gate T fv 5 1 4 T tp 0 11 F gate T ng fv 5 1 4 T tq 0 11 base gate T ng
fv 5 1 4 T tp 0 11 base gate T fv 5 1 4 T tq 0 11 base gate F gate T fv 5 1 4 T tq 0 11 F gate T ng fv 5 1 4 T tp 0 11
base gate T fv 5 1 4 T tq 0 14 base gate T ng fv 5 1 4 T tp 0 14 base gate F gate T fv 5 1 4 T tq 0 14 F gate T ng fv
5 1 4 T tp 0 14 base gate F gate T fv 5 1 4 T tp 0 14 F gate T ng fv 5 1 4 T tq 0 14 base gate T fv 5 1 4 T tp 0 17
base gate T ng fv 5 1 4 T tq 0 17 base gate F gate T fv 5 1 4 T tp 0 17 F gate T ng fv 5 1 4 T tq 0 17 base gate T fv
5 1 4 T tp 0 20 base gate F gate T fv 5 1 4 T tp 0 20 F gate T ng fv 5 1 4 T tq 0 20 base gate F gate T fv 0 4 6 T tp
1 3 F gate T ng fv 0 4 6 T tq 1 3 base gate T ng fv 0 5 6 T tq 1 3 base gate T fv 0 5 6 T tp 1 3 base gate F gate T fv
0 5 6 T tp 1 3 F gate T ng fv 0 5 6 T tq 1 3 base gate T ng fv 4 0 2 T tp 0 1 base gate T fv 4 0 2 T tq 0 1 base gate
F gate T fv 4 0 2 T tq 0 1 F gate T ng fv 4 0 2 T tp 0 1 base gate T fv 0 4 6 T tp 1 11 base gate F gate T fv 0 4 6 T
tp 1 11 F gate T ng fv 0 4 6 T tq 1 11 base gate T ng fv 0 4 5 T tp 1 13 base gate T fv 0 4 5 T tq 1 13 base gate F
gate T fv 0 4 5 T tq 1 13 F gate T ng fv 0 4 5 T tp 1 13 base gate T fv 0 5 6 T tq 1 13 base gate F gate T fv 0 5 6 T
tq 1 13 F gate T ng fv 0 5 6 T tp 1 13 base gate T ng fv 0 4 6 T tp 1 17 base gate T fv 0 4 6 T tq 1 17 base gate F
gate T fv 0 4 6 T tq 1 17 F gate T ng fv 0 4 6 T tp 1 17 base gate T ng fv 6 0 2 T tq 0 1 base gate T fv 6 0 2 T tp 0
1 base gate F gate T fv 6 0 2 T tp 0 1 F gate T ng fv 6 0 2 T tq 0 1 base gate T ng kv 0 0 11 T tq 1 3 base gate T kv
0 0 11 T tp 1 3 base gate F gate T kv 0 0 11 T tp 1 3 F gate T ng kv 0 0 11 T tq 1 3 base gate T ng kv 0 0 11 T tp 1 3
base gate T kv 0 0 11 T tq 1 3 base gate F gate T kv 0 0 11 T tq 1 3 F gate T ng kv 0 0 11 T tp 1 3 base gate T fv 1 2
5 T tq 1 7 base gate T ng fv 1 2 5 T tp 1 7 base gate F gate T fv 1 2 5 T tq 1 7 F gate T ng fv 1 2 5 T tp 1 7 base
gate T ng fv 1 2 5 T tp 1 3 base gate T fv 1 2 5 T tq 1 3 base gate F gate T fv 1 2 5 T tq 1 3 F gate T ng fv 1 2 5 T
tp 1 3 base gate T fv 1 5 6 T tq 1 3 base gate F gate T fv 1 5 6 T tq 1 3 F gate T ng fv 1 5 6 T tp 1 3 base gate F
gate T kv 0 0 11 T tq 1 10 F gate T ng kv 0 0 11 T tp 1 10 base gate T kv 0 0 11 T tp 1 10 base gate F gate T kv 0 0
11 T tp 1 10 F gate T ng kv 0 0 11 T tq 1 10 base gate T fv 1 2 5 T tp 1 10 base gate T ng fv 1 2 5 T tq 1 10 base
gate F gate T fv 1 2 5 T tp 1 10 F gate T ng fv 1 2 5 T tq 1 10 base gate T fv 1 2 5 T tq 1 11 base gate T ng fv 1 2 5
T tp 1 11 base gate F gate T fv 1 2 5 T tq 1 11 F gate T ng fv 1 2 5 T tp 1 11 base gate T fv 1 2 5 T tp 1 11 base
gate T ng fv 1 2 5 T tq 1 11 base gate F gate T fv 1 2 5 T tp 1 11 F gate T ng fv 1 2 5 T tq 1 11 base gate T ng kv 0
0 11 T tq 1 13 base gate T kv 0 0 11 T tp 1 13 base gate F gate T kv 0 0 11 T tp 1 13 F gate T ng kv 0 0 11 T tq 1 13
base gate T ng kv 0 0 11 T tp 1 13 base gate T kv 0 0 11 T tq 1 13 base gate F gate T kv 0 0 11 T tq 1 13 F gate T ng
kv 0 0 11 T tp 1 13 base gate T ng kv 0 0 11 T tp 1 14 base gate T kv 0 0 11 T tq 1 14 base gate F gate T kv 0 0 11 T
tq 1 14 F gate T ng kv 0 0 11 T tp 1 14 base gate T ng kv 0 0 11 T tq 1 17 base gate T kv 0 0 11 T tp 1 17 base gate F
gate T kv 0 0 11 T tp 1 17 F gate T ng kv 0 0 11 T tq 1 17 base gate T ng kv 0 0 11 T tp 1 17 base gate T kv 0 0 11 T
tq 1 17 base gate F gate T kv 0 0 11 T tq 1 17 F gate T ng kv 0 0 11 T tp 1 17 base gate T ng kv 0 0 11 T tq 1 18 base
gate T kv 0 0 11 T tp 1 18 base gate F gate T kv 0 0 11 T tp 1 18 F gate T ng kv 0 0 11 T tq 1 18 base gate T ng kv 0
0 11 T tp 1 18 base gate F gate T kv 0 0 11 T tq 1 18 F gate T ng kv 0 0 11 T tp 1 18 base gate T fv 1 2 5 T tp 1 19
base gate F gate T fv 1 2 5 T tp 1 19 F gate T ng fv 1 2 5 T tq 1 19 base gate T ng fv 1 2 5 T tp 1 19 base gate T fv
1 2 5 T tq 1 19 base gate F gate T fv 1 2 5 T tq 1 19 F gate T ng fv 1 2 5 T tp 1 19 base gate T ng fv 1 2 5 T tq 1 20
base gate T fv 1 2 5 T tp 1 20 base gate F gate T fv 1 2 5 T tp 1 20 F gate T ng fv 1 2 5 T tq 1 20 base gate T ng fv
1 2 5 T tp 1 20"

/-- Names, chunk 4. -/
noncomputable def namesEIGHT4 : List W := prefix_terms% W V "
base gate T fv 1 2 5 T tq 1 20 base gate F gate T fv 1 2 5 T tq 1 20 F gate T ng fv 1 2 5 T tp 1 20 base gate T fv 6 0
1 T tq 1 3 base gate T ng fv 6 0 1 T tp 1 3 base gate F gate T fv 6 0 1 T tq 1 3 F gate T ng fv 6 0 1 T tp 1 3 base
gate T fv 6 0 1 T tp 1 3 base gate T ng fv 6 0 1 T tq 1 3 base gate F gate T fv 6 0 1 T tp 1 3 F gate T ng fv 6 0 1 T
tq 1 3 base gate T fv 1 5 6 T tp 1 18 base gate T ng fv 1 5 6 T tq 1 18 base gate F gate T fv 1 5 6 T tp 1 18 F gate T
ng fv 1 5 6 T tq 1 18 base gate T ng fv 5 0 1 T tq 1 11 base gate T fv 5 0 1 T tp 1 11 base gate F gate T fv 5 0 1 T
tp 1 11 F gate T ng fv 5 0 1 T tq 1 11 base gate T fv 6 0 1 T tp 1 11 base gate T ng fv 6 0 1 T tq 1 11 base gate F
gate T fv 6 0 1 T tp 1 11 F gate T ng fv 6 0 1 T tq 1 11 base gate T fv 6 0 1 T tp 1 20 base gate T ng fv 6 0 1 T tq 1
20 base gate F gate T fv 6 0 1 T tp 1 20 F gate T ng fv 6 0 1 T tq 1 20 base gate T kv 0 1 7 T tp 1 6 base gate F gate
T kv 0 1 7 T tp 1 6 F gate T ng kv 0 1 7 T tq 1 6 base gate T ng kv 0 1 7 T tq 1 11 base gate T kv 0 1 7 T tp 1 11
base gate F gate T kv 0 1 7 T tp 1 11 F gate T ng kv 0 1 7 T tq 1 11 base gate T ng kv 0 1 7 T tq 1 12 base gate T kv
0 1 7 T tp 1 12 base gate F gate T kv 0 1 7 T tp 1 12 F gate T ng kv 0 1 7 T tq 1 12 base gate T fv 2 3 6 T tp 1 7
base gate F gate T fv 2 3 6 T tp 1 7 F gate T ng fv 2 3 6 T tq 1 7 base gate T ng kv 0 1 7 T tp 1 17 base gate T kv 0
1 7 T tq 1 17 base gate F gate T kv 0 1 7 T tq 1 17 F gate T ng kv 0 1 7 T tp 1 17 base gate T fv 2 3 6 T tq 1 12 base
gate F gate T fv 2 3 6 T tq 1 12 F gate T ng fv 2 3 6 T tp 1 12 base gate T ng fv 2 3 6 T tq 1 15 base gate T fv 2 3 6
T tp 1 15 base gate F gate T fv 2 3 6 T tp 1 15 F gate T ng fv 2 3 6 T tq 1 15 base gate T fv 2 3 6 T tp 1 19 base
gate F gate T fv 2 3 6 T tp 1 19 F gate T ng fv 2 3 6 T tq 1 19 base gate T fv 4 0 2 T tq 1 11 base gate T ng fv 4 0 2
T tp 1 11 base gate F gate T fv 4 0 2 T tq 1 11 F gate T ng fv 4 0 2 T tp 1 11 base gate T fv 4 0 2 T tq 1 13 base
gate T ng fv 4 0 2 T tp 1 13 base gate F gate T fv 4 0 2 T tq 1 13 F gate T ng fv 4 0 2 T tp 1 13 base gate T fv 3 0 2
T tq 1 13 base gate T ng fv 3 0 2 T tp 1 13 base gate F gate T fv 3 0 2 T tq 1 13 F gate T ng fv 3 0 2 T tp 1 13 base
gate T fv 3 0 2 T tp 1 13 base gate T ng fv 3 0 2 T tq 1 13 base gate F gate T fv 3 0 2 T tp 1 13 F gate T ng fv 3 0 2
T tq 1 13 base gate T fv 6 0 2 T tq 1 11 base gate T ng fv 6 0 2 T tp 1 11 base gate F gate T fv 6 0 2 T tq 1 11 F
gate T ng fv 6 0 2 T tp 1 11 base gate T fv 6 0 2 T tp 1 11 base gate T ng fv 6 0 2 T tq 1 11 base gate F gate T fv 6
0 2 T tp 1 11 F gate T ng fv 6 0 2 T tq 1 11 base gate T lv 3 4 6 0 2 T tq 1 12 base gate T ng lv 3 4 6 0 2 T tp 1 12
base gate F gate T lv 3 4 6 0 2 T tq 1 12 F gate T ng lv 3 4 6 0 2 T tp 1 12 base gate T kv 2 3 13 T tp 1 14 base gate
T ng kv 2 3 13 T tq 1 14 base gate F gate T kv 2 3 13 T tp 1 14 F gate T ng kv 2 3 13 T tq 1 14 base gate F gate T kv
2 3 13 T tq 1 19 F gate T ng kv 2 3 13 T tp 1 19 base gate T ng kv 5 13 17 T tp 1 7 base gate F gate T kv 5 13 17 T tq
1 7 F gate T ng kv 5 13 17 T tp 1 7 base gate T ng kv 5 13 17 T tq 1 11 base gate T kv 5 13 17 T tp 1 11 base gate F
gate T kv 5 13 17 T tp 1 11 F gate T ng kv 5 13 17 T tq 1 11 base gate T fv 3 0 5 T tq 1 3 base gate T ng fv 3 0 5 T
tp 1 3 base gate F gate T fv 3 0 5 T tq 1 3 F gate T ng fv 3 0 5 T tp 1 3 base gate T ng fv 2 1 3 T tq 1 11 base gate
T fv 2 1 3 T tp 1 11 base gate F gate T fv 2 1 3 T tp 1 11 F gate T ng fv 2 1 3 T tq 1 11 base gate T ng fv 2 1 3 T tq
1 17 base gate T fv 2 1 3 T tp 1 17 base gate F gate T fv 2 1 3 T tp 1 17 F gate T ng fv 2 1 3 T tq 1 17 base gate T
fv 3 2 5 T tq 1 3 base gate T ng fv 3 2 5 T tp 1 3 base gate F gate T fv 3 2 5 T tq 1 3 F gate T ng fv 3 2 5 T tp 1 3
base gate T ng fv 4 2 3 T tp 1 3 base gate T fv 4 2 3 T tq 1 3 base gate F gate T fv 4 2 3 T tq 1 3 F gate T ng fv 4 2
3 T tp 1 3 base gate T ng fv 1 2 3 T tq 1 13 base gate T fv 1 2 3 T tp 1 13 base gate F gate T fv 1 2 3 T tp 1 13 F
gate T ng fv 1 2 3 T tq 1 13 base gate F gate T fv 1 2 3 T tq 1 13 F gate T ng fv 1 2 3 T tp 1 13 base gate T kv 5 11
20 T tp 1 13 base gate T ng kv 5 11 20 T tq 1 13 base gate F gate T kv 5 11 20 T tp 1 13 F gate T ng kv 5 11 20 T tq 1
13 base gate T ng fv 4 2 3 T tq 1 6 base gate T fv 4 2 3 T tp 1 6 base gate F gate T fv 4 2 3 T tp 1 6 F gate T ng fv
4 2 3 T tq 1 6 base gate T ng lv 1 3 4 5 6 T tq 1 10 base gate T lv 1 3 4 5 6 T tp 1 10 base gate F gate T lv 1 3 4 5
6 T tp 1 10 F gate T ng lv 1 3 4 5 6 T tq 1 10 base gate T fv 3 2 5 T tq 1 11 base gate T ng fv 3 2 5 T tp 1 11 base
gate F gate T fv 3 2 5 T tq 1 11 F gate T ng fv 3 2 5 T tp 1 11 base gate T fv 3 2 5 T tp 1 11 base gate T ng fv 3 2 5
T tq 1 11 base gate F gate T fv 3 2 5 T tp 1 11 F gate T ng fv 3 2 5 T tq 1 11 base gate F gate T fv 3 2 5 T tq 1 14 F
gate T ng fv 3 2 5 T tp 1 14 base gate T ng fv 3 2 5 T tp 1 16 base gate T fv 3 2 5 T tq 1 16 base gate F gate T fv 3
2 5 T tq 1 16 F gate T ng fv 3 2 5 T tp 1 16 base gate T fv 3 2 5 T tq 1 10 base gate T ng fv 3 2 5 T tp 1 10 base
gate F gate T fv 3 2 5 T tq 1 10 F gate T ng fv 3 2 5 T tp 1 10 base gate T fv 3 2 5 T tp 1 10 base gate T ng fv 3 2 5
T tq 1 10 base gate F gate T fv 3 2 5 T tp 1 10 F gate T ng fv 3 2 5 T tq 1 10 base gate T ng fv 3 2 5 T tp 1 17 base
gate T fv 3 2 5 T tq 1 17 base gate F gate T fv 3 2 5 T tq 1 17 F gate T ng fv 3 2 5 T tp 1 17 base gate T ng fv 4 2 5
T tq 1 11 base gate T fv 4 2 5 T tp 1 11 base gate F gate T fv 4 2 5 T tp 1 11 F gate T ng fv 4 2 5 T tq 1 11 base
gate T ng fv 4 2 5 T tp 1 11 base gate T fv 4 2 5 T tq 1 11 base gate F gate T fv 4 2 5 T tq 1 11 F gate T ng fv 4 2 5
T tp 1 11 base gate T fv 4 2 3 T tq 1 13 base gate T ng fv 4 2 3 T tp 1 13 base gate F gate T fv 4 2 3 T tq 1 13 F
gate T ng fv 4 2 3 T tp 1 13 base gate T fv 4 2 3 T tp 1 13 base gate T ng fv 4 2 3 T tq 1 13 base gate F gate T fv 4
2 3 T tp 1 13 F gate T ng fv 4 2 3 T tq 1 13 base gate T ng fv 4 2 3 T tp 1 14 base gate F gate T fv 4 2 3 T tq 1 14 F
gate T ng fv 4 2 3 T tp 1 14 base gate T fv 4 2 3 T tq 1 15 base gate T ng fv 4 2 3 T tp 1 15 base gate F gate T fv 4
2 3 T tq 1 15 F gate T ng fv 4 2 3 T tp 1 15 base gate T fv 4 2 3 T tp 1 17 base gate T ng fv 4 2 3 T tq 1 17 base
gate F gate T fv 4 2 3 T tp 1 17 F gate T ng fv 4 2 3 T tq 1 17 base gate T fv 4 2 3 T tp 1 19 base gate T ng fv 4 2 3
T tq 1 19 base gate F gate T fv 4 2 3 T tp 1 19 F gate T ng fv 4 2 3 T tq 1 19 base gate T ng fv 4 2 5 T tp 1 14 base
gate F gate T fv 4 2 5 T tq 1 14 F gate T ng fv 4 2 5 T tp 1 14 base gate T fv 4 2 5 T tp 1 14 base gate T ng fv 4 2 5
T tq 1 14 base gate F gate T fv 4 2 5 T tp 1 14 F gate T ng fv 4 2 5 T tq 1 14 base gate T fv 4 2 5 T tp 1 17 base
gate T ng fv 4 2 5 T tq 1 17 base gate F gate T fv 4 2 5 T tp 1 17 F gate T ng fv 4 2 5 T tq 1 17 base gate T ng fv 4
2 5 T tp 1 10 base gate F gate T fv 4 2 5 T tq 1 10 F gate T ng fv 4 2 5 T tp 1 10 base gate T fv 5 1 4 T tp 1 14 base
gate T ng fv 5 1 4 T tq 1 14 base gate F gate T fv 5 1 4 T tp 1 14 F gate T ng fv 5 1 4 T tq 1 14 base gate F gate T
fv 6 2 3 T tq 1 17 F gate T ng fv 6 2 3 T tp 1 17 base gate F gate T fv 6 2 3 T tp 1 17 F gate T ng fv 6 2 3 T tq 1 17
base gate T ng fv 0 5 6 T tq 2 3 base gate T fv 0 5 6 T tp 2 3 base gate F gate T fv 0 5 6 T tp 2 3 F gate T ng fv 0 5
6 T tq 2 3 base gate F gate T fv 0 5 6 T tq 2 7 F gate T ng fv 0 5 6 T tp 2 7 base gate T ng fv 6 0 1 T tp 2 3 base
gate F gate T fv 6 0 1 T tq 2 3 F gate T ng fv 6 0 1 T tp 2 3 base gate F gate T fv 2 3 6 T tp 2 7 F gate T ng fv 2 3
6 T tq 2 7 base gate T ng fv 2 1 3 T tq 2 17 base gate T fv 2 1 3 T tp 2 17 base gate F gate T fv 2 1 3 T tp 2 17 F
gate T ng fv 2 1 3 T tq 2 17 base gate T fv 3 2 5 T tq 2 3 base gate T ng fv 3 2 5 T tp 2 3 base gate F gate T fv 3 2
5 T tq 2 3 F gate T ng fv 3 2 5 T tp 2 3 base gate T ng fv 0 4 6 T tq 3 7 base gate T fv 0 4 6 T tp 3 7 base gate F
gate T fv 0 4 6 T tp 3 7 F gate T ng fv 0 4 6 T tq 3 7 base gate T ng fv 0 5 6 T tp 3 13 base gate F gate T fv 0 5 6 T
tq 3 13 F gate T ng fv 0 5 6 T tp 3 13 base gate T fv 1 3 6 T tp 3 14 base gate F gate T fv 1 3 6 T tp 3 14 F gate T
ng fv 1 3 6 T tq 3 14 base gate T fv 1 5 6 T tq 3 18 base gate F gate T fv 1 5 6 T tq 3 18 F gate T ng fv 1 5 6 T tp 3
18 base gate T fv 6 0 1 T tp 3 7 base gate T ng fv 6 0 1 T tq 3 7 base gate F gate T fv 6 0 1 T tp 3 7 F gate T ng fv
6 0 1 T tq 3 7 base gate T fv 5 0 1 T tp 3 8 base gate F gate T fv 5 0 1 T tp 3 8 F gate T ng fv 5 0 1 T tq 3 8 base
gate T ng fv 5 0 1 T tq 3 16 base gate T fv 5 0 1 T tp 3 16 base gate F gate T fv 5 0 1 T tp 3 16 F gate T ng fv 5 0 1
T tq 3 16 base gate T ng fv 5 0 1 T tq 3 18 base gate F gate T fv 5 0 1 T tp 3 18 F gate T ng fv 5 0 1 T tq 3 18 base
gate T ng fv 6 0 1 T tp 3 13 base gate F gate T fv 6 0 1 T tq 3 13 F gate T ng fv 6 0 1 T tp 3 13 base gate T fv 6 0 1
T tp 3 13 base gate T ng fv 6 0 1 T tq 3 13 base gate F gate T fv 6 0 1 T tp 3 13 F gate T ng fv 6 0 1 T tq 3 13 base
gate T fv 6 0 1 T tq 3 18 base gate F gate T fv 6 0 1 T tq 3 18 F gate T ng fv 6 0 1 T tp 3 18 base gate T fv 6 0 1 T
tp 3 18 base gate T ng fv 6 0 1 T tq 3 18 base gate F gate T fv 6 0 1 T tp 3 18 F gate T ng fv 6 0 1 T tq 3 18 base
gate T ng fv 6 0 1 T tp 3 19 base gate T fv 6 0 1 T tq 3 19 base gate F gate T fv 6 0 1 T tq 3 19 F gate T ng fv 6 0 1
T tp 3 19"

/-- Names, chunk 5. -/
noncomputable def namesEIGHT5 : List W := prefix_terms% W V "
base gate T fv 6 0 1 T tq 3 20 base gate T ng fv 6 0 1 T tp 3 20 base gate F gate T fv 6 0 1 T tq 3 20 F gate T ng fv
6 0 1 T tp 3 20 base gate T ng kv 0 1 7 T tq 3 11 base gate T kv 0 1 7 T tp 3 11 base gate F gate T kv 0 1 7 T tp 3 11
F gate T ng kv 0 1 7 T tq 3 11 base gate T fv 1 2 3 T tq 1 3 base gate T ng fv 1 2 3 T tp 1 3 base gate F gate T fv 1
2 3 T tq 1 3 F gate T ng fv 1 2 3 T tp 1 3 base gate T ng fv 2 1 6 T tq 3 19 base gate F gate T fv 2 1 6 T tp 3 19 F
gate T ng fv 2 1 6 T tq 3 19 base gate F gate T fv 2 3 6 T tp 3 12 F gate T ng fv 2 3 6 T tq 3 12 base gate T fv 2 3 6
T tq 3 20 base gate T ng fv 2 3 6 T tp 3 20 base gate F gate T fv 2 3 6 T tq 3 20 F gate T ng fv 2 3 6 T tp 3 20 base
gate T ng fv 3 0 2 T tq 3 4 base gate T fv 3 0 2 T tp 3 4 base gate F gate T fv 3 0 2 T tp 3 4 F gate T ng fv 3 0 2 T
tq 3 4 base gate T fv 4 0 2 T tq 3 7 base gate T ng fv 4 0 2 T tp 3 7 base gate F gate T fv 4 0 2 T tq 3 7 F gate T ng
fv 4 0 2 T tp 3 7 base gate T fv 4 0 2 T tp 3 8 base gate F gate T fv 4 0 2 T tp 3 8 F gate T ng fv 4 0 2 T tq 3 8
base gate T ng fv 3 0 2 T tp 3 13 base gate F gate T fv 3 0 2 T tq 3 13 F gate T ng fv 3 0 2 T tp 3 13 base gate T ng
kv 5 13 17 T tp 3 7 base gate T kv 5 13 17 T tq 3 7 base gate F gate T kv 5 13 17 T tq 3 7 F gate T ng kv 5 13 17 T tp
3 7 base gate T fv 1 2 3 T tp 3 14 base gate F gate T fv 1 2 3 T tp 3 14 F gate T ng fv 1 2 3 T tq 3 14 base gate T ng
fv 4 2 3 T tp 3 7 base gate T fv 4 2 3 T tq 3 7 base gate F gate T fv 4 2 3 T tq 3 7 F gate T ng fv 4 2 3 T tp 3 7
base gate T ng fv 3 4 5 T tq 3 20 base gate T fv 3 4 5 T tp 3 20 base gate F gate T fv 3 4 5 T tp 3 20 F gate T ng fv
3 4 5 T tq 3 20 base gate T ng fv 5 1 4 T tp 3 10 base gate F gate T fv 5 1 4 T tq 3 10 F gate T ng fv 5 1 4 T tp 3 10
base gate T ng fv 6 1 3 T tp 6 18 base gate F gate T fv 6 1 3 T tq 6 18 F gate T ng fv 6 1 3 T tp 6 18 base gate T fv
4 2 3 T tp 6 13 base gate T ng fv 4 2 3 T tq 6 13 base gate F gate T fv 4 2 3 T tp 6 13 F gate T ng fv 4 2 3 T tq 6 13
base gate T fv 4 2 3 T tq 6 17 base gate T ng fv 4 2 3 T tp 6 17 base gate F gate T fv 4 2 3 T tq 6 17 F gate T ng fv
4 2 3 T tp 6 17 base gate T fv 4 2 3 T tp 6 17 base gate T ng fv 4 2 3 T tq 6 17 base gate F gate T fv 4 2 3 T tp 6 17
F gate T ng fv 4 2 3 T tq 6 17 base gate T ng fv 4 2 3 T tq 6 10 base gate T fv 4 2 3 T tp 6 10 base gate F gate T fv
4 2 3 T tp 6 10 F gate T ng fv 4 2 3 T tq 6 10 base gate T fv 4 2 5 T tq 6 20 base gate T ng fv 4 2 5 T tp 6 20 base
gate F gate T fv 4 2 5 T tq 6 20 F gate T ng fv 4 2 5 T tp 6 20 base gate T fv 0 5 6 T tq 7 13 base gate F gate T fv 0
5 6 T tq 7 13 F gate T ng fv 0 5 6 T tp 7 13 base gate T fv 0 4 6 T tp 7 18 base gate F gate T fv 0 4 6 T tp 7 18 F
gate T ng fv 0 4 6 T tq 7 18 base gate T fv 0 4 5 T tp 7 19 base gate T ng fv 0 4 5 T tq 7 19 base gate F gate T fv 0
4 5 T tp 7 19 F gate T ng fv 0 4 5 T tq 7 19 base gate F gate F gate T fv 2 1 3 T kv 2 3 13 F gate T ng fv 2 1 3 T ng
kv 2 3 13 T tp 0 7 base gate F gate F gate T fv 2 1 3 T ng kv 2 3 13 F gate T kv 2 3 13 T ng fv 2 1 3 T tq 0 7 base
gate F gate F gate F gate T fv 2 1 3 T kv 2 3 13 F gate T ng fv 2 1 3 T ng kv 2 3 13 T tp 0 7 F gate F gate F gate T
fv 2 1 3 T ng kv 2 3 13 F gate T kv 2 3 13 T ng fv 2 1 3 T tq 0 7 base gate T fv 1 3 6 T tp 7 8 base gate T ng fv 1 3
6 T tq 7 8 base gate F gate T fv 1 3 6 T tp 7 8 F gate T ng fv 1 3 6 T tq 7 8 base gate T ng kv 0 0 11 T tq 7 13 base
gate F gate T kv 0 0 11 T tp 7 13 F gate T ng kv 0 0 11 T tq 7 13 base gate T ng fv 1 3 6 T tq 7 20 base gate T fv 1 3
6 T tp 7 20 base gate F gate T fv 1 3 6 T tp 7 20 F gate T ng fv 1 3 6 T tq 7 20 base gate T fv 2 1 6 T tp 7 20 base
gate T ng fv 2 1 6 T tq 7 20 base gate F gate T fv 2 1 6 T tp 7 20 F gate T ng fv 2 1 6 T tq 7 20 base gate T ng fv 2
3 6 T tq 7 11 base gate T fv 2 3 6 T tp 7 11 base gate F gate T fv 2 3 6 T tp 7 11 F gate T ng fv 2 3 6 T tq 7 11 base
gate F gate T fv 2 3 6 T tq 7 11 F gate T ng fv 2 3 6 T tp 7 11 base gate T kv 2 1 18 T tq 7 13 base gate T ng kv 2 1
18 T tp 7 13 base gate F gate T kv 2 1 18 T tq 7 13 F gate T ng kv 2 1 18 T tp 7 13 base gate T fv 3 0 2 T tp 7 11
base gate T ng fv 3 0 2 T tq 7 11 base gate F gate T fv 3 0 2 T tp 7 11 F gate T ng fv 3 0 2 T tq 7 11 base gate T fv
5 0 4 T tq 7 16 base gate T ng fv 5 0 4 T tp 7 16 base gate F gate T fv 5 0 4 T tq 7 16 F gate T ng fv 5 0 4 T tp 7 16
base gate T ng kv 5 11 20 T tq 7 13 base gate F gate T kv 5 11 20 T tp 7 13 F gate T ng kv 5 11 20 T tq 7 13 base gate
T fv 3 2 5 T tq 7 11 base gate T ng fv 3 2 5 T tp 7 11 base gate F gate T fv 3 2 5 T tq 7 11 F gate T ng fv 3 2 5 T tp
7 11 base gate T fv 3 2 5 T tq 7 12 base gate F gate T fv 3 2 5 T tq 7 12 F gate T ng fv 3 2 5 T tp 7 12 base gate T
ng fv 3 4 5 T tq 7 12 base gate F gate T fv 3 4 5 T tp 7 12 F gate T ng fv 3 4 5 T tq 7 12 base gate T fv 4 2 3 T tq 7
13 base gate T ng fv 4 2 3 T tp 7 13 base gate F gate T fv 4 2 3 T tq 7 13 F gate T ng fv 4 2 3 T tp 7 13 base gate T
fv 4 2 3 T tp 7 13 base gate T ng fv 4 2 3 T tq 7 13 base gate F gate T fv 4 2 3 T tp 7 13 F gate T ng fv 4 2 3 T tq 7
13 base gate T fv 4 2 3 T tq 7 17 base gate T ng fv 4 2 3 T tp 7 17 base gate F gate T fv 4 2 3 T tq 7 17 F gate T ng
fv 4 2 3 T tp 7 17 base gate T ng fv 4 2 3 T tp 7 10 base gate T fv 4 2 3 T tq 7 10 base gate F gate T fv 4 2 3 T tq 7
10 F gate T ng fv 4 2 3 T tp 7 10 base gate T fv 4 2 5 T tq 7 20 base gate T ng fv 4 2 5 T tp 7 20 base gate F gate T
fv 4 2 5 T tq 7 20 F gate T ng fv 4 2 5 T tp 7 20 base gate T ng fv 0 4 6 T tq 8 11 base gate T fv 0 4 6 T tp 8 11
base gate F gate T fv 0 4 6 T tp 8 11 F gate T ng fv 0 4 6 T tq 8 11 base gate T ng fv 0 4 6 T tp 8 11 base gate T fv
0 4 6 T tq 8 11 base gate F gate T fv 0 4 6 T tq 8 11 F gate T ng fv 0 4 6 T tp 8 11 base gate T ng fv 0 4 5 T tq 8 13
base gate T fv 0 4 5 T tp 8 13 base gate F gate T fv 0 4 5 T tp 8 13 F gate T ng fv 0 4 5 T tq 8 13 base gate T ng fv
0 5 6 T tq 8 13 base gate T fv 0 5 6 T tp 8 13 base gate F gate T fv 0 5 6 T tp 8 13 F gate T ng fv 0 5 6 T tq 8 13
base gate T ng fv 0 5 6 T tp 8 19 base gate T fv 0 5 6 T tq 8 19 base gate F gate T fv 0 5 6 T tq 8 19 F gate T ng fv
0 5 6 T tp 8 19 base gate T fv 0 4 6 T tp 8 20 base gate T ng fv 0 4 6 T tq 8 20 base gate F gate T fv 0 4 6 T tp 8 20
F gate T ng fv 0 4 6 T tq 8 20 base gate T fv 1 3 6 T tp 8 10 base gate F gate T fv 1 3 6 T tp 8 10 F gate T ng fv 1 3
6 T tq 8 10 base gate T fv 1 2 5 T tq 8 11 base gate T ng fv 1 2 5 T tp 8 11 base gate F gate T fv 1 2 5 T tq 8 11 F
gate T ng fv 1 2 5 T tp 8 11 base gate T fv 1 2 5 T tq 8 14 base gate F gate T fv 1 2 5 T tq 8 14 F gate T ng fv 1 2 5
T tp 8 14 base gate T fv 1 5 6 T tp 8 13 base gate F gate T fv 1 5 6 T tp 8 13 F gate T ng fv 1 5 6 T tq 8 13 base
gate T ng fv 1 2 5 T tq 8 20 base gate T fv 1 2 5 T tp 8 20 base gate F gate T fv 1 2 5 T tp 8 20 F gate T ng fv 1 2 5
T tq 8 20 base gate T fv 1 2 5 T tq 8 20 base gate F gate T fv 1 2 5 T tq 8 20 F gate T ng fv 1 2 5 T tp 8 20 base
gate T fv 1 5 6 T tq 8 18 base gate F gate T fv 1 5 6 T tq 8 18 F gate T ng fv 1 5 6 T tp 8 18 base gate T fv 1 5 6 T
tq 8 19 base gate F gate T fv 1 5 6 T tq 8 19 F gate T ng fv 1 5 6 T tp 8 19 base gate T ng fv 1 5 6 T tq 8 19 base
gate F gate T fv 1 5 6 T tp 8 19 F gate T ng fv 1 5 6 T tq 8 19 base gate T fv 5 0 1 T tp 8 14 base gate F gate T fv 5
0 1 T tp 8 14 F gate T ng fv 5 0 1 T tq 8 14 base gate T ng fv 5 0 1 T tp 8 14 base gate T fv 5 0 1 T tq 8 14 base
gate F gate T fv 5 0 1 T tq 8 14 F gate T ng fv 5 0 1 T tp 8 14 base gate T ng fv 5 0 1 T tq 8 20 base gate T fv 5 0 1
T tp 8 20 base gate F gate T fv 5 0 1 T tp 8 20 F gate T ng fv 5 0 1 T tq 8 20 base gate T fv 6 0 1 T tq 8 19 base
gate F gate T fv 6 0 1 T tq 8 19 F gate T ng fv 6 0 1 T tp 8 19 base gate F gate T kv 0 1 7 T tq 8 11 F gate T ng kv 0
1 7 T tp 8 11 base gate T fv 2 1 6 T tp 8 13 base gate T ng fv 2 1 6 T tq 8 13 base gate F gate T fv 2 1 6 T tp 8 13 F
gate T ng fv 2 1 6 T tq 8 13 base gate T ng fv 3 0 2 T tq 8 11 base gate F gate T fv 3 0 2 T tp 8 11 F gate T ng fv 3
0 2 T tq 8 11 base gate T ng fv 6 0 2 T tp 8 13 base gate F gate T fv 6 0 2 T tq 8 13 F gate T ng fv 6 0 2 T tp 8 13
base gate T ng fv 1 2 3 T tq 8 13 base gate T fv 1 2 3 T tp 8 13 base gate F gate T fv 1 2 3 T tp 8 13 F gate T ng fv
1 2 3 T tq 8 13 base gate T fv 1 2 3 T tp 8 14 base gate F gate T fv 1 2 3 T tp 8 14 F gate T ng fv 1 2 3 T tq 8 14
base gate T fv 1 2 3 T tp 8 17 base gate F gate T fv 1 2 3 T tp 8 17 F gate T ng fv 1 2 3 T tq 8 17 base gate T fv 3 2
5 T tq 8 11 base gate T ng fv 3 2 5 T tp 8 11 base gate F gate T fv 3 2 5 T tq 8 11 F gate T ng fv 3 2 5 T tp 8 11
base gate T fv 4 2 5 T tq 8 20 base gate T ng fv 4 2 5 T tp 8 20 base gate F gate T fv 4 2 5 T tq 8 20 F gate T ng fv
4 2 5 T tp 8 20 base gate T ng fv 0 5 6 T tp 10 13 base gate T fv 0 5 6 T tq 10 13 base gate F gate T fv 0 5 6 T tq 10
13 F gate T ng fv 0 5 6 T tp 10 13 base gate F gate T fv 1 3 6 T tp 10 11 F gate T ng fv 1 3 6 T tq 10 11 base gate T
fv 1 3 6 T tp 10 13 base gate T ng fv 1 3 6 T tq 10 13 base gate F gate T fv 1 3 6 T tp 10 13 F gate T ng fv 1 3 6 T
tq 10 13 base gate T ng fv 5 0 1 T tp 10 14 base gate T fv 5 0 1 T tq 10 14 base gate F gate T fv 5 0 1 T tq 10 14 F
gate T ng fv 5 0 1 T tp 10 14 base gate T ng fv 2 1 6 T tq 5 10 base gate T fv 2 1 6 T tp 5 10 base gate F gate T fv 2
1 6 T tp 5 10 F gate T ng fv 2 1 6 T tq 5 10 base gate T ng fv 2 1 6 T tp 7 10 base gate T fv 2 1 6 T tq 7 10 base
gate F gate T fv 2 1 6 T tq 7 10 F gate T ng fv 2 1 6 T tp 7 10 base gate T ng kv 0 1 7 T tp 10 11 base gate T kv 0 1
7 T tq 10 11"

/-- Names, chunk 6. -/
noncomputable def namesEIGHT6 : List W := prefix_terms% W V "
base gate F gate T kv 0 1 7 T tq 10 11 F gate T ng kv 0 1 7 T tp 10 11 base gate T fv 2 1 6 T tp 10 11 base gate T ng
fv 2 1 6 T tq 10 11 base gate F gate T fv 2 1 6 T tp 10 11 F gate T ng fv 2 1 6 T tq 10 11 base gate T ng fv 2 3 6 T
tp 10 11 base gate T fv 2 3 6 T tq 10 11 base gate F gate T fv 2 3 6 T tq 10 11 F gate T ng fv 2 3 6 T tp 10 11 base
gate T ng fv 2 3 6 T tq 10 12 base gate T fv 2 3 6 T tp 10 12 base gate F gate T fv 2 3 6 T tp 10 12 F gate T ng fv 2
3 6 T tq 10 12 base gate T fv 2 3 6 T tq 10 12 base gate F gate T fv 2 3 6 T tq 10 12 F gate T ng fv 2 3 6 T tp 10 12
base gate T kv 2 1 18 T tq 10 13 base gate T ng kv 2 1 18 T tp 10 13 base gate F gate T kv 2 1 18 T tq 10 13 F gate T
ng kv 2 1 18 T tp 10 13 base gate T fv 4 0 2 T tq 10 13 base gate T ng fv 4 0 2 T tp 10 13 base gate F gate T fv 4 0 2
T tq 10 13 F gate T ng fv 4 0 2 T tp 10 13 base gate T fv 3 0 2 T tq 10 13 base gate T ng fv 3 0 2 T tp 10 13 base
gate F gate T fv 3 0 2 T tq 10 13 F gate T ng fv 3 0 2 T tp 10 13 base gate T fv 3 0 2 T tp 10 13 base gate T ng fv 3
0 2 T tq 10 13 base gate F gate T fv 3 0 2 T tp 10 13 F gate T ng fv 3 0 2 T tq 10 13 base gate T fv 1 2 3 T tp 10 17
base gate F gate T fv 1 2 3 T tp 10 17 F gate T ng fv 1 2 3 T tq 10 17 base gate T kv 5 11 20 T tp 10 13 base gate F
gate T kv 5 11 20 T tp 10 13 F gate T ng kv 5 11 20 T tq 10 13 base gate T ng fv 3 2 5 T tp 10 16 base gate T fv 3 2 5
T tq 10 16 base gate F gate T fv 3 2 5 T tq 10 16 F gate T ng fv 3 2 5 T tp 10 16 base gate T ng fv 3 4 5 T tp 10 19
base gate F gate T fv 3 4 5 T tq 10 19 F gate T ng fv 3 4 5 T tp 10 19 base gate T fv 4 2 3 T tq 10 17 base gate T ng
fv 4 2 3 T tp 10 17 base gate F gate T fv 4 2 3 T tq 10 17 F gate T ng fv 4 2 3 T tp 10 17 base gate T fv 5 1 4 T tp
10 14 base gate F gate T fv 5 1 4 T tp 10 14 F gate T ng fv 5 1 4 T tq 10 14 base gate T fv 5 1 4 T tp 10 17 base gate
F gate T fv 5 1 4 T tp 10 17 F gate T ng fv 5 1 4 T tq 10 17 base gate T fv 5 1 4 T tq 10 20 base gate T ng fv 5 1 4 T
tp 10 20 base gate F gate T fv 5 1 4 T tq 10 20 F gate T ng fv 5 1 4 T tp 10 20 base gate T fv 5 1 4 T tp 10 20 base
gate F gate T fv 5 1 4 T tp 10 20 F gate T ng fv 5 1 4 T tq 10 20 base gate T fv 6 2 3 T tp 10 13 base gate F gate T
fv 6 2 3 T tp 10 13 F gate T ng fv 6 2 3 T tq 10 13 base gate T ng fv 0 4 5 T tq 11 13 base gate T fv 0 4 5 T tp 11 13
base gate F gate T fv 0 4 5 T tp 11 13 F gate T ng fv 0 4 5 T tq 11 13 base gate T ng fv 0 4 5 T tp 11 13 base gate T
fv 0 4 5 T tq 11 13 base gate F gate T fv 0 4 5 T tq 11 13 F gate T ng fv 0 4 5 T tp 11 13 base gate T ng fv 0 5 6 T
tp 11 14 base gate T fv 0 5 6 T tq 11 14 base gate F gate T fv 0 5 6 T tq 11 14 F gate T ng fv 0 5 6 T tp 11 14 base
gate T ng fv 0 4 5 T tq 11 17 base gate T fv 0 4 5 T tp 11 17 base gate F gate T fv 0 4 5 T tp 11 17 F gate T ng fv 0
4 5 T tq 11 17 base gate T kv 0 0 11 T tp 5 11 base gate F gate T kv 0 0 11 T tp 5 11 F gate T ng kv 0 0 11 T tq 5 11
base gate T kv 0 0 11 T tp 8 11 base gate T ng kv 0 0 11 T tq 8 11 base gate F gate T kv 0 0 11 T tp 8 11 F gate T ng
kv 0 0 11 T tq 8 11 base gate T kv 0 0 11 T tp 10 11 base gate T ng kv 0 0 11 T tq 10 11 base gate F gate T kv 0 0 11
T tp 10 11 F gate T ng kv 0 0 11 T tq 10 11 base gate T ng kv 0 0 11 T tp 11 16 base gate T kv 0 0 11 T tq 11 16 base
gate F gate T kv 0 0 11 T tq 11 16 F gate T ng kv 0 0 11 T tp 11 16 base gate T fv 1 3 5 T tp 11 13 base gate T ng fv
1 3 5 T tq 11 13 base gate F gate T fv 1 3 5 T tp 11 13 F gate T ng fv 1 3 5 T tq 11 13 base gate T ng fv 1 2 5 T tq
11 16 base gate F gate T fv 1 2 5 T tp 11 16 F gate T ng fv 1 2 5 T tq 11 16 base gate F gate T fv 1 2 5 T tp 11 18 F
gate T ng fv 1 2 5 T tq 11 18 base gate T ng fv 1 2 5 T tp 11 18 base gate T fv 1 2 5 T tq 11 18 base gate F gate T fv
1 2 5 T tq 11 18 F gate T ng fv 1 2 5 T tp 11 18 base gate T ng lv 0 1 6 2 3 T tp 0 11 base gate T lv 0 1 6 2 3 T tq 0
11 base gate F gate T lv 0 1 6 2 3 T tq 0 11 F gate T ng lv 0 1 6 2 3 T tp 0 11 base gate F gate T kv 0 1 7 T tp 11 12
F gate T ng kv 0 1 7 T tq 11 12 base gate T ng kv 0 1 7 T tq 11 13 base gate T kv 0 1 7 T tp 11 13 base gate F gate T
kv 0 1 7 T tp 11 13 F gate T ng kv 0 1 7 T tq 11 13 base gate T ng kv 0 1 7 T tp 11 13 base gate T kv 0 1 7 T tq 11 13
base gate F gate T kv 0 1 7 T tq 11 13 F gate T ng kv 0 1 7 T tp 11 13 base gate T kv 0 1 7 T tp 11 17 base gate F
gate T kv 0 1 7 T tp 11 17 F gate T ng kv 0 1 7 T tq 11 17 base gate T ng kv 0 1 7 T tp 11 17 base gate T kv 0 1 7 T
tq 11 17 base gate F gate T kv 0 1 7 T tq 11 17 F gate T ng kv 0 1 7 T tp 11 17 base gate T ng kv 0 1 7 T tp 11 20
base gate F gate T kv 0 1 7 T tq 11 20 F gate T ng kv 0 1 7 T tp 11 20 base gate T fv 2 1 6 T tq 11 20 base gate T ng
fv 2 1 6 T tp 11 20 base gate F gate T fv 2 1 6 T tq 11 20 F gate T ng fv 2 1 6 T tp 11 20 base gate T fv 2 3 6 T tq
11 18 base gate F gate T fv 2 3 6 T tq 11 18 F gate T ng fv 2 3 6 T tp 11 18 base gate F gate T fv 2 3 6 T tp 11 19 F
gate T ng fv 2 3 6 T tq 11 19 base gate T ng kv 2 1 18 T tp 11 13 base gate F gate T kv 2 1 18 T tq 11 13 F gate T ng
kv 2 1 18 T tp 11 13 base gate T ng fv 4 2 3 T tq 1 11 base gate T fv 4 2 3 T tp 1 11 base gate F gate T fv 4 2 3 T tp
1 11 F gate T ng fv 4 2 3 T tq 1 11 base gate T fv 4 0 2 T tq 11 13 base gate T ng fv 4 0 2 T tp 11 13 base gate F
gate T fv 4 0 2 T tq 11 13 F gate T ng fv 4 0 2 T tp 11 13 base gate T fv 4 0 2 T tp 11 13 base gate T ng fv 4 0 2 T
tq 11 13 base gate F gate T fv 4 0 2 T tp 11 13 F gate T ng fv 4 0 2 T tq 11 13 base gate T fv 4 0 2 T tq 11 14 base
gate T ng fv 4 0 2 T tp 11 14 base gate F gate T fv 4 0 2 T tq 11 14 F gate T ng fv 4 0 2 T tp 11 14 base gate T fv 4
0 2 T tq 11 15 base gate F gate T fv 4 0 2 T tq 11 15 F gate T ng fv 4 0 2 T tp 11 15 base gate T fv 4 0 2 T tq 11 19
base gate T ng fv 4 0 2 T tp 11 19 base gate F gate T fv 4 0 2 T tq 11 19 F gate T ng fv 4 0 2 T tp 11 19 base gate T
fv 3 0 2 T tp 11 13 base gate T ng fv 3 0 2 T tq 11 13 base gate F gate T fv 3 0 2 T tp 11 13 F gate T ng fv 3 0 2 T
tq 11 13 base gate T ng fv 6 2 3 T tq 1 11 base gate T fv 6 2 3 T tp 1 11 base gate F gate T fv 6 2 3 T tp 1 11 F gate
T ng fv 6 2 3 T tq 1 11 base gate T lv 3 4 6 0 2 T tq 11 13 base gate F gate T lv 3 4 6 0 2 T tq 11 13 F gate T ng lv
3 4 6 0 2 T tp 11 13 base gate T fv 6 0 2 T tq 11 17 base gate T ng fv 6 0 2 T tp 11 17 base gate F gate T fv 6 0 2 T
tq 11 17 F gate T ng fv 6 0 2 T tp 11 17 base gate T fv 6 0 2 T tp 11 17 base gate T ng fv 6 0 2 T tq 11 17 base gate
F gate T fv 6 0 2 T tp 11 17 F gate T ng fv 6 0 2 T tq 11 17 base gate T ng fv 2 1 3 T tp 11 17 base gate F gate T fv
2 1 3 T tq 11 17 F gate T ng fv 2 1 3 T tp 11 17 base gate T ng fv 1 2 3 T tp 11 13 base gate T fv 1 2 3 T tq 11 13
base gate F gate T fv 1 2 3 T tq 11 13 F gate T ng fv 1 2 3 T tp 11 13 base gate T ng fv 4 2 3 T tq 7 11 base gate T
fv 4 2 3 T tp 7 11 base gate F gate T fv 4 2 3 T tp 7 11 F gate T ng fv 4 2 3 T tq 7 11 base gate T fv 3 2 5 T tp 11
18 base gate F gate T fv 3 2 5 T tp 11 18 F gate T ng fv 3 2 5 T tq 11 18 base gate T ng fv 3 4 5 T tp 11 20 base gate
T fv 3 4 5 T tq 11 20 base gate F gate T fv 3 4 5 T tq 11 20 F gate T ng fv 3 4 5 T tp 11 20 base gate T fv 4 2 3 T tq
11 13 base gate T ng fv 4 2 3 T tp 11 13 base gate F gate T fv 4 2 3 T tq 11 13 F gate T ng fv 4 2 3 T tp 11 13 base
gate T ng fv 4 2 5 T tq 11 16 base gate F gate T fv 4 2 5 T tp 11 16 F gate T ng fv 4 2 5 T tq 11 16 base gate T fv 4
2 5 T tp 11 18 base gate T ng fv 4 2 5 T tq 11 18 base gate F gate T fv 4 2 5 T tp 11 18 F gate T ng fv 4 2 5 T tq 11
18 base gate T ng fv 5 1 4 T tq 11 16 base gate F gate T fv 5 1 4 T tp 11 16 F gate T ng fv 5 1 4 T tq 11 16 base gate
T fv 5 1 4 T tp 11 17 base gate T ng fv 5 1 4 T tq 11 17 base gate F gate T fv 5 1 4 T tp 11 17 F gate T ng fv 5 1 4 T
tq 11 17 base gate F gate T fv 5 1 4 T tq 11 20 F gate T ng fv 5 1 4 T tp 11 20 base gate T fv 2 1 6 T tq 12 17 base
gate T ng fv 2 1 6 T tp 12 17 base gate F gate T fv 2 1 6 T tq 12 17 F gate T ng fv 2 1 6 T tp 12 17 base gate T fv 2
1 6 T tp 12 17 base gate F gate T fv 2 1 6 T tp 12 17 F gate T ng fv 2 1 6 T tq 12 17 base gate T ng fv 2 3 6 T tp 12
13 base gate T fv 2 3 6 T tq 12 13 base gate F gate T fv 2 3 6 T tq 12 13 F gate T ng fv 2 3 6 T tp 12 13 base gate F
gate T fv 2 3 6 T tq 12 19 F gate T ng fv 2 3 6 T tp 12 19 base gate T fv 3 0 4 T tp 12 17 base gate F gate T fv 3 0 4
T tp 12 17 F gate T ng fv 3 0 4 T tq 12 17 base gate T fv 4 2 5 T tq 12 19 base gate T ng fv 4 2 5 T tp 12 19 base
gate F gate T fv 4 2 5 T tq 12 19 F gate T ng fv 4 2 5 T tp 12 19 base gate T fv 4 2 5 T tp 12 19 base gate T ng fv 4
2 5 T tq 12 19 base gate F gate T fv 4 2 5 T tp 12 19 F gate T ng fv 4 2 5 T tq 12 19 base gate T ng fv 1 2 5 T tq 1
13 base gate T fv 1 2 5 T tp 1 13 base gate F gate T fv 1 2 5 T tp 1 13 F gate T ng fv 1 2 5 T tq 1 13 base gate T fv
0 4 5 T tp 13 17 base gate F gate T fv 0 4 5 T tp 13 17 F gate T ng fv 0 4 5 T tq 13 17 base gate T fv 0 4 5 T tq 13
19 base gate T ng fv 0 4 5 T tp 13 19 base gate F gate T fv 0 4 5 T tq 13 19 F gate T ng fv 0 4 5 T tp 13 19 base gate
T ng fv 0 5 6 T tq 13 18 base gate T fv 0 5 6 T tp 13 18 base gate F gate T fv 0 5 6 T tp 13 18 F gate T ng fv 0 5 6 T
tq 13 18 base gate T ng fv 0 5 6 T tp 13 18 base gate T fv 0 5 6 T tq 13 18 base gate F gate T fv 0 5 6 T tq 13 18 F
gate T ng fv 0 5 6 T tp 13 18 base gate T fv 0 4 5 T tp 13 20 base gate T ng fv 0 4 5 T tq 13 20 base gate F gate T fv
0 4 5 T tp 13 20 F gate T ng fv 0 4 5 T tq 13 20 base gate T fv 1 2 5 T tq 11 13 base gate T ng fv 1 2 5 T tp 11 13
base gate F gate T fv 1 2 5 T tq 11 13 F gate T ng fv 1 2 5 T tp 11 13 base gate T fv 1 5 6 T tp 13 18"

/-- Names, chunk 7. -/
noncomputable def namesEIGHT7 : List W := prefix_terms% W V "
base gate T ng fv 1 5 6 T tq 13 18 base gate F gate T fv 1 5 6 T tp 13 18 F gate T ng fv 1 5 6 T tq 13 18 base gate T
fv 5 0 1 T tp 13 14 base gate F gate T fv 5 0 1 T tp 13 14 F gate T ng fv 5 0 1 T tq 13 14 base gate T ng fv 5 0 1 T
tq 13 18 base gate T fv 5 0 1 T tp 13 18 base gate F gate T fv 5 0 1 T tp 13 18 F gate T ng fv 5 0 1 T tq 13 18 base
gate T ng fv 5 0 1 T tp 13 18 base gate T fv 5 0 1 T tq 13 18 base gate F gate T fv 5 0 1 T tq 13 18 F gate T ng fv 5
0 1 T tp 13 18 base gate T ng fv 5 0 1 T tp 13 20 base gate T fv 5 0 1 T tq 13 20 base gate F gate T fv 5 0 1 T tq 13
20 F gate T ng fv 5 0 1 T tp 13 20 base gate T fv 2 3 6 T tp 13 19 base gate T ng fv 2 3 6 T tq 13 19 base gate F gate
T fv 2 3 6 T tp 13 19 F gate T ng fv 2 3 6 T tq 13 19 base gate T ng kv 2 1 18 T tp 13 17 base gate F gate T kv 2 1 18
T tq 13 17 F gate T ng kv 2 1 18 T tp 13 17 base gate T ng kv 2 1 18 T tp 13 20 base gate F gate T kv 2 1 18 T tq 13
20 F gate T ng kv 2 1 18 T tp 13 20 base gate T fv 3 2 5 T tq 1 13 base gate T ng fv 3 2 5 T tp 1 13 base gate F gate
T fv 3 2 5 T tq 1 13 F gate T ng fv 3 2 5 T tp 1 13 base gate T fv 3 2 5 T tp 1 13 base gate T ng fv 3 2 5 T tq 1 13
base gate F gate T fv 3 2 5 T tp 1 13 F gate T ng fv 3 2 5 T tq 1 13 base gate T fv 4 0 2 T tq 13 14 base gate T ng fv
4 0 2 T tp 13 14 base gate F gate T fv 4 0 2 T tq 13 14 F gate T ng fv 4 0 2 T tp 13 14 base gate T fv 4 0 2 T tp 13
14 base gate F gate T fv 4 0 2 T tp 13 14 F gate T ng fv 4 0 2 T tq 13 14 base gate T fv 4 0 2 T tp 13 17 base gate F
gate T fv 4 0 2 T tp 13 17 F gate T ng fv 4 0 2 T tq 13 17 base gate T ng fv 3 0 2 T tp 13 14 base gate F gate T fv 3
0 2 T tq 13 14 F gate T ng fv 3 0 2 T tp 13 14 base gate T ng fv 3 0 2 T tp 13 16 base gate F gate T fv 3 0 2 T tq 13
16 F gate T ng fv 3 0 2 T tp 13 16 base gate T ng fv 1 2 3 T tp 13 16 base gate T fv 1 2 3 T tq 13 16 base gate F gate
T fv 1 2 3 T tq 13 16 F gate T ng fv 1 2 3 T tp 13 16 base gate T ng fv 1 2 3 T tq 13 18 base gate T fv 1 2 3 T tp 13
18 base gate F gate T fv 1 2 3 T tp 13 18 F gate T ng fv 1 2 3 T tq 13 18 base gate T ng fv 1 2 3 T tp 13 18 base gate
T fv 1 2 3 T tq 13 18 base gate F gate T fv 1 2 3 T tq 13 18 F gate T ng fv 1 2 3 T tp 13 18 base gate T ng fv 4 2 5 T
tq 6 13 base gate T fv 4 2 5 T tp 6 13 base gate F gate T fv 4 2 5 T tp 6 13 F gate T ng fv 4 2 5 T tq 6 13 base gate
T fv 3 2 5 T tq 11 13 base gate T ng fv 3 2 5 T tp 11 13 base gate F gate T fv 3 2 5 T tq 11 13 F gate T ng fv 3 2 5 T
tp 11 13 base gate T ng fv 3 2 5 T tq 13 16 base gate T fv 3 2 5 T tp 13 16 base gate F gate T fv 3 2 5 T tp 13 16 F
gate T ng fv 3 2 5 T tq 13 16 base gate T ng fv 4 2 5 T tp 11 13 base gate T fv 4 2 5 T tq 11 13 base gate F gate T fv
4 2 5 T tq 11 13 F gate T ng fv 4 2 5 T tp 11 13 base gate T fv 4 2 3 T tp 13 16 base gate T ng fv 4 2 3 T tq 13 16
base gate F gate T fv 4 2 3 T tp 13 16 F gate T ng fv 4 2 3 T tq 13 16 base gate T fv 4 2 3 T tq 13 18 base gate T ng
fv 4 2 3 T tp 13 18 base gate F gate T fv 4 2 3 T tq 13 18 F gate T ng fv 4 2 3 T tp 13 18 base gate T ng fv 5 1 4 T
tp 13 14 base gate F gate T fv 5 1 4 T tq 13 14 F gate T ng fv 5 1 4 T tp 13 14 base gate T fv 5 1 4 T tq 13 20 base
gate T ng fv 5 1 4 T tp 13 20 base gate F gate T fv 5 1 4 T tq 13 20 F gate T ng fv 5 1 4 T tp 13 20 base gate T fv 1
2 6 T tp 11 14 base gate F gate T fv 1 2 6 T tp 11 14 F gate T ng fv 1 2 6 T tq 11 14 base gate T fv 5 0 1 T tp 14 20
base gate F gate T fv 5 0 1 T tp 14 20 F gate T ng fv 5 0 1 T tq 14 20 base gate T ng kv 2 1 18 T tq 14 20 base gate T
kv 2 1 18 T tp 14 20 base gate F gate T kv 2 1 18 T tp 14 20 F gate T ng kv 2 1 18 T tq 14 20 base gate T ng fv 3 2 5
T tp 14 17 base gate F gate T fv 3 2 5 T tq 14 17 F gate T ng fv 3 2 5 T tp 14 17 base gate T fv 4 2 5 T tq 14 20 base
gate T ng fv 4 2 5 T tp 14 20 base gate F gate T fv 4 2 5 T tq 14 20 F gate T ng fv 4 2 5 T tp 14 20 base gate T ng fv
5 1 4 T tp 14 19 base gate F gate T fv 5 1 4 T tq 14 19 F gate T ng fv 5 1 4 T tp 14 19 base gate T ng fv 5 1 4 T tp
14 20 base gate F gate T fv 5 1 4 T tq 14 20 F gate T ng fv 5 1 4 T tp 14 20 base gate T fv 1 3 5 T tq 13 16 base gate
T ng fv 1 3 5 T tp 13 16 base gate F gate T fv 1 3 5 T tq 13 16 F gate T ng fv 1 3 5 T tp 13 16 base gate F gate T fv
5 0 1 T tq 16 17 F gate T ng fv 5 0 1 T tp 16 17 base gate T ng fv 5 0 1 T tq 16 18 base gate T fv 5 0 1 T tp 16 18
base gate F gate T fv 5 0 1 T tp 16 18 F gate T ng fv 5 0 1 T tq 16 18 base gate F gate T fv 5 0 1 T tp 16 20 F gate T
ng fv 5 0 1 T tq 16 20 base gate T ng fv 5 0 4 T tp 16 17 base gate F gate T fv 5 0 4 T tq 16 17 F gate T ng fv 5 0 4
T tp 16 17 base gate T ng fv 5 0 4 T tq 16 20 base gate F gate T fv 5 0 4 T tp 16 20 F gate T ng fv 5 0 4 T tq 16 20
base gate F gate T fv 5 1 4 T tp 16 20 F gate T ng fv 5 1 4 T tq 16 20 base gate T ng fv 0 4 5 T tp 17 20 base gate F
gate T fv 0 4 5 T tq 17 20 F gate T ng fv 0 4 5 T tp 17 20 base gate T fv 1 3 6 T tp 8 17 base gate F gate T fv 1 3 6
T tp 8 17 F gate T ng fv 1 3 6 T tq 8 17 base gate T ng fv 5 0 1 T tp 17 20 base gate T fv 5 0 1 T tq 17 20 base gate
F gate T fv 5 0 1 T tq 17 20 F gate T ng fv 5 0 1 T tp 17 20 base gate T ng fv 3 0 2 T tp 12 17 base gate F gate T fv
3 0 2 T tq 12 17 F gate T ng fv 3 0 2 T tp 12 17 base gate T ng fv 3 0 2 T tp 13 17 base gate F gate T fv 3 0 2 T tq
13 17 F gate T ng fv 3 0 2 T tp 13 17 base gate T ng fv 3 4 5 T tp 17 20 base gate F gate T fv 3 4 5 T tq 17 20 F gate
T ng fv 3 4 5 T tp 17 20 base gate T ng fv 6 1 3 T tp 17 20 base gate F gate T fv 6 1 3 T tq 17 20 F gate T ng fv 6 1
3 T tp 17 20 base gate T fv 4 2 3 T tq 17 18 base gate T ng fv 4 2 3 T tp 17 18 base gate F gate T fv 4 2 3 T tq 17 18
F gate T ng fv 4 2 3 T tp 17 18 base gate T ng fv 5 1 4 T tp 17 19 base gate F gate T fv 5 1 4 T tq 17 19 F gate T ng
fv 5 1 4 T tp 17 19 base gate T ng fv 2 1 6 T tp 18 19 base gate F gate T fv 2 1 6 T tq 18 19 F gate T ng fv 2 1 6 T
tp 18 19 base gate T fv 6 2 3 T tp 6 18 base gate F gate T fv 6 2 3 T tp 6 18 F gate T ng fv 6 2 3 T tq 6 18 base gate
T fv 4 2 5 T tq 18 19 base gate T ng fv 4 2 5 T tp 18 19 base gate F gate T fv 4 2 5 T tq 18 19 F gate T ng fv 4 2 5 T
tp 18 19 base gate T fv 6 2 3 T tq 12 18 base gate T ng fv 6 2 3 T tp 12 18 base gate F gate T fv 6 2 3 T tq 12 18 F
gate T ng fv 6 2 3 T tp 12 18 base gate T ng fv 0 4 6 T tq 12 19 base gate T fv 0 4 6 T tp 12 19 base gate F gate T fv
0 4 6 T tp 12 19 F gate T ng fv 0 4 6 T tq 12 19 base gate T fv 0 4 6 T tp 19 20 base gate T ng fv 0 4 6 T tq 19 20
base gate F gate T fv 0 4 6 T tp 19 20 F gate T ng fv 0 4 6 T tq 19 20 base gate T ng fv 4 2 5 T tp 19 20 base gate F
gate T fv 4 2 5 T tq 19 20 F gate T ng fv 4 2 5 T tp 19 20 base gate T fv 4 2 5 T tp 19 20 base gate T ng fv 4 2 5 T
tq 19 20 base gate F gate T fv 4 2 5 T tp 19 20 F gate T ng fv 4 2 5 T tq 19 20 base gate T fv 5 1 4 T tq 19 20 base
gate T ng fv 5 1 4 T tp 19 20 base gate F gate T fv 5 1 4 T tq 19 20 F gate T ng fv 5 1 4 T tp 19 20 base gate T ng fv
6 0 2 T tp 0 20 base gate T fv 6 0 2 T tq 0 20 base gate F gate T fv 6 0 2 T tq 0 20 F gate T ng fv 6 0 2 T tp 0 20
base gate T fv 1 5 6 T tq 8 20 base gate F gate T fv 1 5 6 T tq 8 20 F gate T ng fv 1 5 6 T tp 8 20 base gate T lv 1 3
4 5 6 T tq 7 20 base gate F gate T lv 1 3 4 5 6 T tq 7 20 F gate T ng lv 1 3 4 5 6 T tp 7 20 base gate T ng fv 0 4 5 T
tq 3 21 base gate T fv 0 4 5 T tp 3 21 base gate F gate T fv 0 4 5 T tp 3 21 F gate T ng fv 0 4 5 T tq 3 21 base gate
T fv 4 0 2 T tq 6 21 base gate F gate T fv 4 0 2 T tq 6 21 F gate T ng fv 4 0 2 T tp 6 21 base gate T kv 5 11 20 T tp
13 21 base gate T ng kv 5 11 20 T tq 13 21 base gate F gate T kv 5 11 20 T tp 13 21 F gate T ng kv 5 11 20 T tq 13 21
base gate T lv 3 4 6 0 2 T tp 20 22 base gate T ng lv 3 4 6 0 2 T tq 20 22 base gate F gate T lv 3 4 6 0 2 T tp 20 22
F gate T ng lv 3 4 6 0 2 T tq 20 22 base gate T fv 6 0 2 T tp 17 22 base gate T ng fv 6 0 2 T tq 17 22 base gate F
gate T fv 6 0 2 T tp 17 22 F gate T ng fv 6 0 2 T tq 17 22 base gate T lv 1 2 4 5 6 T tq 18 23 base gate F gate T lv 1
2 4 5 6 T tq 18 23 F gate T ng lv 1 2 4 5 6 T tp 18 23 base gate T ng kv 2 3 13 T tp 1 26 base gate T kv 2 3 13 T tq 1
26 base gate F gate T kv 2 3 13 T tq 1 26 F gate T ng kv 2 3 13 T tp 1 26 base gate T kv 0 1 7 T tq 6 26 base gate F
gate T kv 0 1 7 T tq 6 26 F gate T ng kv 0 1 7 T tp 6 26 base gate T ng kv 0 0 11 T tp 7 27 base gate F gate T kv 0 0
11 T tq 7 27 F gate T ng kv 0 0 11 T tp 7 27 base gate T ng kv 0 1 7 T tq 11 27 base gate T kv 0 1 7 T tp 11 27 base
gate F gate T kv 0 1 7 T tp 11 27 F gate T ng kv 0 1 7 T tq 11 27 base gate T fv 4 2 5 T tq 18 27 base gate T ng fv 4
2 5 T tp 18 27 base gate F gate T fv 4 2 5 T tq 18 27 F gate T ng fv 4 2 5 T tp 18 27 base gate T kv 5 11 20 T tp 13
28 base gate T ng kv 5 11 20 T tq 13 28 base gate F gate T kv 5 11 20 T tp 13 28 F gate T ng kv 5 11 20 T tq 13 28
base gate T ng fv 1 2 5 T tq 1 29 base gate T fv 1 2 5 T tp 1 29 base gate F gate T fv 1 2 5 T tp 1 29 F gate T ng fv
1 2 5 T tq 1 29 base gate T ng fv 5 1 4 T tq 1 29 base gate T fv 5 1 4 T tp 1 29 base gate F gate T fv 5 1 4 T tp 1 29
F gate T ng fv 5 1 4 T tq 1 29 base gate T fv 4 2 5 T tp 14 29 base gate T ng fv 4 2 5 T tq 14 29 base gate F gate T
fv 4 2 5 T tp 14 29 F gate T ng fv 4 2 5 T tq 14 29 base tpv 0 3 0 base fail 0 [ 0 2 5 4 ] base yv 0 0 5 2 4 base yv 0
2 4 0 5 base fail 0 [ 1 3 6 5 4 ] base yv 0 1 6 3 5 base yv 0 3 5 1 6 base yv 0 1 6 3 4 base yv 0 3 4 1 6 base yv 0 1
5 3 4"

/-- Names, chunk 8. -/
noncomputable def namesEIGHT8 : List W := prefix_terms% W V "
base yv 0 3 4 1 5 base yv 0 1 5 6 4 base yv 0 6 4 1 5 base yv 0 3 5 6 4 base yv 0 6 4 3 5 base tpv 0 67 64 base fail 0
[ 0 2 5 6 4 ] base yv 0 0 5 2 6 base yv 0 2 6 0 5 base yv 0 0 5 2 4 base yv 0 2 4 0 5 base yv 0 0 6 2 4 base yv 0 2 4
0 6 base yv 0 0 6 5 4 base yv 0 5 4 0 6 base yv 0 2 6 5 4 base yv 0 5 4 2 6 base fail 0 [ 1 3 6 4 ] base yv 0 1 6 3 4
base yv 0 3 4 1 6 base fail 0 [ 0 2 3 6 4 ] base yv 0 0 3 2 6 base yv 0 2 6 0 3 base yv 0 0 3 2 4 base yv 0 2 4 0 3
base yv 0 0 6 2 4 base yv 0 2 4 0 6 base yv 0 0 6 3 4 base yv 0 3 4 0 6 base yv 0 2 6 3 4 base yv 0 3 4 2 6 base tpv 1
5 0 base fail 1 [ 1 3 2 5 4 ] base yv 1 1 2 3 5 base yv 1 3 5 1 2 base yv 1 1 2 3 4 base yv 1 3 4 1 2 base yv 1 1 5 3
4 base yv 1 3 4 1 5 base yv 1 1 5 2 4 base yv 1 2 4 1 5 base yv 1 3 5 2 4 base yv 1 2 4 3 5 base tpv 1 5 4 base tpv 1
13 0 base tpv 1 13 4 base tpv 1 13 8 base tpv 1 21 16 base fail 1 [ 0 1 6 4 ] base yv 1 0 6 1 4 base yv 1 1 4 0 6 base
fail 1 [ 2 3 6 4 5 ] base yv 1 2 6 3 4 base yv 1 3 4 2 6 base yv 1 2 6 3 5 base yv 1 3 5 2 6 base yv 1 2 4 3 5 base yv
1 3 5 2 4 base yv 1 2 4 6 5 base yv 1 6 5 2 4 base yv 1 3 4 6 5 base yv 1 6 5 3 4 base fail 1 [ 0 2 3 6 4 ] base yv 1
0 3 2 6 base yv 1 2 6 0 3 base yv 1 0 3 2 4 base yv 1 2 4 0 3 base yv 1 0 6 2 4 base yv 1 2 4 0 6 base yv 1 0 6 3 4
base yv 1 3 4 0 6 base yv 1 2 6 3 4 base yv 1 3 4 2 6 base fail 1 [ 0 1 3 6 4 ] base yv 1 0 3 1 6 base yv 1 1 6 0 3
base yv 1 0 3 1 4 base yv 1 1 4 0 3 base yv 1 0 6 1 4 base yv 1 1 4 0 6 base yv 1 0 6 3 4 base yv 1 3 4 0 6 base yv 1
1 6 3 4 base yv 1 3 4 1 6 base tpv 1 69 0 base tpv 1 69 68 base tpv 1 69 64 base tpv 1 77 68 base tpv 1 77 64 base
fail 1 [ 1 3 2 5 6 ] base yv 1 1 2 3 5 base yv 1 3 5 1 2 base yv 1 1 2 3 6 base yv 1 3 6 1 2 base yv 1 1 5 3 6 base yv
1 3 6 1 5 base yv 1 1 5 2 6 base yv 1 2 6 1 5 base yv 1 3 5 2 6 base yv 1 2 6 3 5 base fail 1 [ 0 1 6 5 2 ] base yv 1
0 6 1 5 base yv 1 1 5 0 6 base yv 1 0 6 1 2 base yv 1 1 2 0 6 base yv 1 0 5 1 2 base yv 1 1 2 0 5 base yv 1 0 5 6 2
base yv 1 6 2 0 5 base yv 1 1 5 6 2 base yv 1 6 2 1 5 base fail 1 [ 0 1 6 5 4 ] base yv 1 0 6 1 5 base yv 1 1 5 0 6
base yv 1 0 6 1 4 base yv 1 1 4 0 6 base yv 1 0 5 1 4 base yv 1 1 4 0 5 base yv 1 0 5 6 4 base yv 1 6 4 0 5 base yv 1
1 5 6 4 base yv 1 6 4 1 5 base fail 1 [ 2 3 6 5 ] base yv 1 2 6 3 5 base yv 1 3 5 2 6 base fail 1 [ 0 1 3 6 5 2 ] base
yv 1 0 3 1 6 base yv 1 1 6 0 3 base yv 1 0 3 1 5 base yv 1 1 5 0 3 base yv 1 0 3 1 2 base yv 1 1 2 0 3 base yv 1 0 6 1
5 base yv 1 1 5 0 6 base yv 1 0 6 1 2 base yv 1 1 2 0 6 base yv 1 0 5 1 2 base yv 1 1 2 0 5 base yv 1 0 6 3 5 base yv
1 3 5 0 6 base yv 1 0 6 3 2 base yv 1 3 2 0 6 base yv 1 0 5 3 2 base yv 1 3 2 0 5 base yv 1 0 5 6 2 base yv 1 6 2 0 5
base yv 1 1 6 3 5 base yv 1 3 5 1 6 base yv 1 1 6 3 2 base yv 1 3 2 1 6 base yv 1 1 5 3 2 base yv 1 3 2 1 5 base yv 1
1 5 6 2 base yv 1 6 2 1 5 base yv 1 3 5 6 2 base yv 1 6 2 3 5 base fail 1 [ 0 2 3 6 5 4 ] base yv 1 0 3 2 6 base yv 1
2 6 0 3 base yv 1 0 3 2 5 base yv 1 2 5 0 3 base yv 1 0 3 2 4 base yv 1 2 4 0 3 base yv 1 0 6 2 5 base yv 1 2 5 0 6
base yv 1 0 6 2 4 base yv 1 2 4 0 6 base yv 1 0 5 2 4 base yv 1 2 4 0 5 base yv 1 0 6 3 5 base yv 1 3 5 0 6 base yv 1
0 6 3 4 base yv 1 3 4 0 6 base yv 1 0 5 3 4 base yv 1 3 4 0 5 base yv 1 0 5 6 4 base yv 1 6 4 0 5 base yv 1 2 6 3 5
base yv 1 3 5 2 6 base yv 1 2 6 3 4 base yv 1 3 4 2 6 base yv 1 2 5 3 4 base yv 1 3 4 2 5 base yv 1 2 5 6 4 base yv 1
6 4 2 5 base yv 1 3 5 6 4 base yv 1 6 4 3 5 base tpv 3 6 0 base fail 3 [ 1 3 2 5 4 ] base yv 3 1 2 3 5 base yv 3 3 5 1
2 base yv 3 1 2 3 4 base yv 3 3 4 1 2 base yv 3 1 5 3 4 base yv 3 3 4 1 5 base yv 3 1 5 2 4 base yv 3 2 4 1 5 base yv
3 3 5 2 4 base yv 3 2 4 3 5 base tpv 3 14 8"

/-- Names, chunk 9. -/
noncomputable def namesEIGHT9 : List W := prefix_terms% W V "
base fail 3 [ 1 3 6 5 4 ] base yv 3 1 6 3 5 base yv 3 3 5 1 6 base yv 3 1 6 3 4 base yv 3 3 4 1 6 base yv 3 1 5 3 4
base yv 3 3 4 1 5 base yv 3 1 5 6 4 base yv 3 6 4 1 5 base yv 3 3 5 6 4 base yv 3 6 4 3 5 base fail 3 [ 1 4 5 6 ] base
yv 3 1 5 4 6 base yv 3 4 6 1 5 base fail 3 [ 0 1 6 5 2 ] base yv 3 0 6 1 5 base yv 3 1 5 0 6 base yv 3 0 6 1 2 base yv
3 1 2 0 6 base yv 3 0 5 1 2 base yv 3 1 2 0 5 base yv 3 0 5 6 2 base yv 3 6 2 0 5 base yv 3 1 5 6 2 base yv 3 6 2 1 5
base fail 6 [ 0 2 3 6 4 ] base yv 6 0 3 2 6 base yv 6 2 6 0 3 base yv 6 0 3 2 4 base yv 6 2 4 0 3 base yv 6 0 6 2 4
base yv 6 2 4 0 6 base yv 6 0 6 3 4 base yv 6 3 4 0 6 base yv 6 2 6 3 4 base yv 6 3 4 2 6 base tpv 6 65 64 base tpv 7
9 0 base fail 7 [ 0 2 3 6 4 ] base yv 7 0 3 2 6 base yv 7 2 6 0 3 base yv 7 0 3 2 4 base yv 7 2 4 0 3 base yv 7 0 6 2
4 base yv 7 2 4 0 6 base yv 7 0 6 3 4 base yv 7 3 4 0 6 base yv 7 2 6 3 4 base yv 7 3 4 2 6 base fail 7 [ 0 1 6 4 ]
base yv 7 0 6 1 4 base yv 7 1 4 0 6 base tpv 7 13 4 base fail 7 [ 0 2 3 6 5 4 ] base yv 7 0 3 2 6 base yv 7 2 6 0 3
base yv 7 0 3 2 5 base yv 7 2 5 0 3 base yv 7 0 3 2 4 base yv 7 2 4 0 3 base yv 7 0 6 2 5 base yv 7 2 5 0 6 base yv 7
0 6 2 4 base yv 7 2 4 0 6 base yv 7 0 5 2 4 base yv 7 2 4 0 5 base yv 7 0 6 3 5 base yv 7 3 5 0 6 base yv 7 0 6 3 4
base yv 7 3 4 0 6 base yv 7 0 5 3 4 base yv 7 3 4 0 5 base yv 7 0 5 6 4 base yv 7 6 4 0 5 base yv 7 2 6 3 5 base yv 7
3 5 2 6 base yv 7 2 6 3 4 base yv 7 3 4 2 6 base yv 7 2 5 3 4 base yv 7 3 4 2 5 base yv 7 2 5 6 4 base yv 7 6 4 2 5
base yv 7 3 5 6 4 base yv 7 6 4 3 5 base tpv 7 73 64 base fail 7 [ 0 1 6 5 4 ] base yv 7 0 6 1 5 base yv 7 1 5 0 6
base yv 7 0 6 1 4 base yv 7 1 4 0 6 base yv 7 0 5 1 4 base yv 7 1 4 0 5 base yv 7 0 5 6 4 base yv 7 6 4 0 5 base yv 7
1 5 6 4 base yv 7 6 4 1 5 base tpv 8 18 0 base fail 8 [ 0 2 3 6 4 ] base yv 8 0 3 2 6 base yv 8 2 6 0 3 base yv 8 0 3
2 4 base yv 8 2 4 0 3 base yv 8 0 6 2 4 base yv 8 2 4 0 6 base yv 8 0 6 3 4 base yv 8 3 4 0 6 base yv 8 2 6 3 4 base
yv 8 3 4 2 6 sf 0 8 0 0 [ 0 2 3 6 4 ] base tpv 8 50 32 base fail 8 [ 0 1 6 5 2 ] base yv 8 0 6 1 5 base yv 8 1 5 0 6
base yv 8 0 6 1 2 base yv 8 1 2 0 6 base yv 8 0 5 1 2 base yv 8 1 2 0 5 base yv 8 0 5 6 2 base yv 8 6 2 0 5 base yv 8
1 5 6 2 base yv 8 6 2 1 5 sf 0 8 0 0 [ 0 1 6 5 2 ] base tpv 10 24 0 base fail 10 [ 0 2 3 6 4 ] base yv 10 0 3 2 6 base
yv 10 2 6 0 3 base yv 10 0 3 2 4 base yv 10 2 4 0 3 base yv 10 0 6 2 4 base yv 10 2 4 0 6 base yv 10 0 6 3 4 base yv
10 3 4 0 6 base yv 10 2 6 3 4 base yv 10 3 4 2 6 base tpv 10 28 24 base fail 10 [ 1 3 2 5 4 ] base yv 10 1 2 3 5 base
yv 10 3 5 1 2 base yv 10 1 2 3 4 base yv 10 3 4 1 2 base yv 10 1 5 3 4 base yv 10 3 4 1 5 base yv 10 1 5 2 4 base yv
10 2 4 1 5 base yv 10 3 5 2 4 base yv 10 2 4 3 5 base tpv 11 33 0 base tpv 11 33 32 base fail 11 [ 0 1 3 2 5 4 ] base
yv 11 0 3 1 2 base yv 11 1 2 0 3 base yv 11 0 3 1 5 base yv 11 1 5 0 3 base yv 11 0 3 1 4 base yv 11 1 4 0 3 base yv
11 0 2 1 5 base yv 11 1 5 0 2 base yv 11 0 2 1 4 base yv 11 1 4 0 2 base yv 11 0 5 1 4 base yv 11 1 4 0 5 base yv 11 0
2 3 5 base yv 11 3 5 0 2 base yv 11 0 2 3 4 base yv 11 3 4 0 2 base yv 11 0 5 3 4 base yv 11 3 4 0 5 base yv 11 0 5 2
4 base yv 11 2 4 0 5 base yv 11 1 2 3 5 base yv 11 3 5 1 2 base yv 11 1 2 3 4 base yv 11 3 4 1 2 base yv 11 1 5 3 4
base yv 11 3 4 1 5 base yv 11 1 5 2 4 base yv 11 2 4 1 5 base yv 11 3 5 2 4 base yv 11 2 4 3 5 base fail 11 [ 0 2 5 4
] base yv 11 0 5 2 4 base yv 11 2 4 0 5 base tpv 11 35 0 base fail 11 [ 1 3 6 5 4 ] base yv 11 1 6 3 5 base yv 11 3 5
1 6 base yv 11 1 6 3 4 base yv 11 3 4 1 6 base yv 11 1 5 3 4 base yv 11 3 4 1 5 base yv 11 1 5 6 4 base yv 11 6 4 1 5
base yv 11 3 5 6 4 base yv 11 6 4 3 5 base gate F gate F gate T fv 5 1 4 T ng kv 5 11 20 F gate T kv 5 11 20 T ng fv 5
1 4 T tp 11 20 base gate F gate F gate F gate T fv 5 1 4 T kv 5 11 20 F gate T ng fv 5 1 4 T ng kv 5 11 20 T tq 11 20
F gate F gate F gate T fv 5 1 4 T ng kv 5 11 20 F gate T kv 5 11 20 T ng fv 5 1 4 T tp 11 20 base tpv 11 35 2 base tpv
11 35 32 base fail 11 [ 1 3 2 5 4 ] base yv 11 1 2 3 5"

/-- Names, chunk 10. -/
noncomputable def namesEIGHT10 : List W := prefix_terms% W V "
base yv 11 3 5 1 2 base yv 11 1 2 3 4 base yv 11 3 4 1 2 base yv 11 1 5 3 4 base yv 11 3 4 1 5 base yv 11 1 5 2 4 base
yv 11 2 4 1 5 base yv 11 3 5 2 4 base yv 11 2 4 3 5 base fail 11 [ 0 1 4 5 2 ] base yv 11 0 4 1 5 base yv 11 1 5 0 4
base yv 11 0 4 1 2 base yv 11 1 2 0 4 base yv 11 0 5 1 2 base yv 11 1 2 0 5 base yv 11 0 5 4 2 base yv 11 4 2 0 5 base
yv 11 1 5 4 2 base yv 11 4 2 1 5 base tpv 11 49 48 base tpv 11 49 16 base tpv 11 49 32 base tpv 11 97 0 base fail 11 [
0 1 3 6 4 ] base yv 11 0 3 1 6 base yv 11 1 6 0 3 base yv 11 0 3 1 4 base yv 11 1 4 0 3 base yv 11 0 6 1 4 base yv 11
1 4 0 6 base yv 11 0 6 3 4 base yv 11 3 4 0 6 base yv 11 1 6 3 4 base yv 11 3 4 1 6 base tpv 11 97 96 base fail 11 [ 0
2 3 6 4 ] base yv 11 0 3 2 6 base yv 11 2 6 0 3 base yv 11 0 3 2 4 base yv 11 2 4 0 3 base yv 11 0 6 2 4 base yv 11 2
4 0 6 base yv 11 0 6 3 4 base yv 11 3 4 0 6 base yv 11 2 6 3 4 base yv 11 3 4 2 6 base tpv 11 97 64 base fail 11 [ 0 2
5 6 4 ] base yv 11 0 5 2 6 base yv 11 2 6 0 5 base yv 11 0 5 2 4 base yv 11 2 4 0 5 base yv 11 0 6 2 4 base yv 11 2 4
0 6 base yv 11 0 6 5 4 base yv 11 5 4 0 6 base yv 11 2 6 5 4 base yv 11 5 4 2 6 base fail 11 [ 1 3 6 4 ] base yv 11 1
6 3 4 base yv 11 3 4 1 6 base tpv 11 99 2 base tpv 11 99 96 base tpv 11 99 64 base fail 11 [ 0 1 6 3 2 ] base yv 11 0
6 1 3 base yv 11 1 3 0 6 base yv 11 0 6 1 2 base yv 11 1 2 0 6 base yv 11 0 3 1 2 base yv 11 1 2 0 3 base yv 11 0 3 6
2 base yv 11 6 2 0 3 base yv 11 1 3 6 2 base yv 11 6 2 1 3 base fail 11 [ 1 3 2 5 6 ] base yv 11 1 2 3 5 base yv 11 3
5 1 2 base yv 11 1 2 3 6 base yv 11 3 6 1 2 base yv 11 1 5 3 6 base yv 11 3 6 1 5 base yv 11 1 5 2 6 base yv 11 2 6 1
5 base yv 11 3 5 2 6 base yv 11 2 6 3 5 base fail 11 [ 0 1 6 5 2 ] base yv 11 0 6 1 5 base yv 11 1 5 0 6 base yv 11 0
6 1 2 base yv 11 1 2 0 6 base yv 11 0 5 1 2 base yv 11 1 2 0 5 base yv 11 0 5 6 2 base yv 11 6 2 0 5 base yv 11 1 5 6
2 base yv 11 6 2 1 5 base fail 12 [ 0 1 6 5 2 ] base yv 12 0 6 1 5 base yv 12 1 5 0 6 base yv 12 0 6 1 2 base yv 12 1
2 0 6 base yv 12 0 5 1 2 base yv 12 1 2 0 5 base yv 12 0 5 6 2 base yv 12 6 2 0 5 base yv 12 1 5 6 2 base yv 12 6 2 1
5 base tpv 13 36 0 base tpv 13 36 32 base fail 13 [ 0 1 3 2 5 4 ] base yv 13 0 3 1 2 base yv 13 1 2 0 3 base yv 13 0 3
1 5 base yv 13 1 5 0 3 base yv 13 0 3 1 4 base yv 13 1 4 0 3 base yv 13 0 2 1 5 base yv 13 1 5 0 2 base yv 13 0 2 1 4
base yv 13 1 4 0 2 base yv 13 0 5 1 4 base yv 13 1 4 0 5 base yv 13 0 2 3 5 base yv 13 3 5 0 2 base yv 13 0 2 3 4 base
yv 13 3 4 0 2 base yv 13 0 5 3 4 base yv 13 3 4 0 5 base yv 13 0 5 2 4 base yv 13 2 4 0 5 base yv 13 1 2 3 5 base yv
13 3 5 1 2 base yv 13 1 2 3 4 base yv 13 3 4 1 2 base yv 13 1 5 3 4 base yv 13 3 4 1 5 base yv 13 1 5 2 4 base yv 13 2
4 1 5 base yv 13 3 5 2 4 base yv 13 2 4 3 5 base fail 13 [ 0 1 3 2 ] base yv 13 0 3 1 2 base yv 13 1 2 0 3 base tpv 13
38 0 base fail 13 [ 1 3 6 5 4 ] base yv 13 1 6 3 5 base yv 13 3 5 1 6 base yv 13 1 6 3 4 base yv 13 3 4 1 6 base yv 13
1 5 3 4 base yv 13 3 4 1 5 base yv 13 1 5 6 4 base yv 13 6 4 1 5 base yv 13 3 5 6 4 base yv 13 6 4 3 5 base tpv 13 38
36 base tpv 13 38 32 base fail 13 [ 1 3 2 5 4 ] base yv 13 1 2 3 5 base yv 13 3 5 1 2 base yv 13 1 2 3 4 base yv 13 3
4 1 2 base yv 13 1 5 3 4 base yv 13 3 4 1 5 base yv 13 1 5 2 4 base yv 13 2 4 1 5 base yv 13 3 5 2 4 base yv 13 2 4 3
5 base fail 13 [ 0 2 3 1 4 ] base yv 13 0 3 2 1 base yv 13 2 1 0 3 base yv 13 0 3 2 4 base yv 13 2 4 0 3 base yv 13 0
1 2 4 base yv 13 2 4 0 1 base yv 13 0 1 3 4 base yv 13 3 4 0 1 base yv 13 2 1 3 4 base yv 13 3 4 2 1 base tpv 13 44 0
base fail 13 [ 0 1 6 5 4 ] base yv 13 0 6 1 5 base yv 13 1 5 0 6 base yv 13 0 6 1 4 base yv 13 1 4 0 6 base yv 13 0 5
1 4 base yv 13 1 4 0 5 base yv 13 0 5 6 4 base yv 13 6 4 0 5 base yv 13 1 5 6 4 base yv 13 6 4 1 5 base tpv 13 44 40
base fail 13 [ 0 1 6 5 2 ] base yv 13 0 6 1 5 base yv 13 1 5 0 6 base yv 13 0 6 1 2 base yv 13 1 2 0 6 base yv 13 0 5
1 2"

/-- Names, chunk 11. -/
noncomputable def namesEIGHT11 : List W := prefix_terms% W V "
base yv 13 1 2 0 5 base yv 13 0 5 6 2 base yv 13 6 2 0 5 base yv 13 1 5 6 2 base yv 13 6 2 1 5 base tpv 13 44 8 base
fail 13 [ 0 1 6 3 2 ] base yv 13 0 6 1 3 base yv 13 1 3 0 6 base yv 13 0 6 1 2 base yv 13 1 2 0 6 base yv 13 0 3 1 2
base yv 13 1 2 0 3 base yv 13 0 3 6 2 base yv 13 6 2 0 3 base yv 13 1 3 6 2 base yv 13 6 2 1 3 base fail 13 [ 1 4 5 6
] base yv 13 1 5 4 6 base yv 13 4 6 1 5 base tpv 13 46 44 base tpv 13 46 40 base tpv 13 52 48 base tpv 13 52 16 base
fail 13 [ 0 2 5 6 4 ] base yv 13 0 5 2 6 base yv 13 2 6 0 5 base yv 13 0 5 2 4 base yv 13 2 4 0 5 base yv 13 0 6 2 4
base yv 13 2 4 0 6 base yv 13 0 6 5 4 base yv 13 5 4 0 6 base yv 13 2 6 5 4 base yv 13 5 4 2 6 base fail 13 [ 0 2 3 6
4 ] base yv 13 0 3 2 6 base yv 13 2 6 0 3 base yv 13 0 3 2 4 base yv 13 2 4 0 3 base yv 13 0 6 2 4 base yv 13 2 4 0 6
base yv 13 0 6 3 4 base yv 13 3 4 0 6 base yv 13 2 6 3 4 base yv 13 3 4 2 6 base tpv 17 40 0 base tpv 17 42 40 base
tpv 17 44 40 base fail 17 [ 0 1 3 2 5 4 ] base yv 17 0 3 1 2 base yv 17 1 2 0 3 base yv 17 0 3 1 5 base yv 17 1 5 0 3
base yv 17 0 3 1 4 base yv 17 1 4 0 3 base yv 17 0 2 1 5 base yv 17 1 5 0 2 base yv 17 0 2 1 4 base yv 17 1 4 0 2 base
yv 17 0 5 1 4 base yv 17 1 4 0 5 base yv 17 0 2 3 5 base yv 17 3 5 0 2 base yv 17 0 2 3 4 base yv 17 3 4 0 2 base yv
17 0 5 3 4 base yv 17 3 4 0 5 base yv 17 0 5 2 4 base yv 17 2 4 0 5 base yv 17 1 2 3 5 base yv 17 3 5 1 2 base yv 17 1
2 3 4 base yv 17 3 4 1 2 base yv 17 1 5 3 4 base yv 17 3 4 1 5 base yv 17 1 5 2 4 base yv 17 2 4 1 5 base yv 17 3 5 2
4 base yv 17 2 4 3 5 base fail 17 [ 1 4 5 6 ] base yv 17 1 5 4 6 base yv 17 4 6 1 5 base fail 17 [ 1 3 2 5 4 ] base yv
17 1 2 3 5 base yv 17 3 5 1 2 base yv 17 1 2 3 4 base yv 17 3 4 1 2 base yv 17 1 5 3 4 base yv 17 3 4 1 5 base yv 17 1
5 2 4 base yv 17 2 4 1 5 base yv 17 3 5 2 4 base yv 17 2 4 3 5 base tpv 18 68 0 base fail 18 [ 0 1 6 5 2 ] base yv 18
0 6 1 5 base yv 18 1 5 0 6 base yv 18 0 6 1 2 base yv 18 1 2 0 6 base yv 18 0 5 1 2 base yv 18 1 2 0 5 base yv 18 0 5
6 2 base yv 18 6 2 0 5 base yv 18 1 5 6 2 base yv 18 6 2 1 5 base fail 18 [ 0 1 6 4 ] base yv 18 0 6 1 4 base yv 18 1
4 0 6 base tpv 18 76 8 base fail 18 [ 0 1 3 6 4 ] base yv 18 0 3 1 6 base yv 18 1 6 0 3 base yv 18 0 3 1 4 base yv 18
1 4 0 3 base yv 18 0 6 1 4 base yv 18 1 4 0 6 base yv 18 0 6 3 4 base yv 18 3 4 0 6 base yv 18 1 6 3 4 base yv 18 3 4
1 6 base tpv 19 80 0 base fail 19 [ 0 1 6 5 2 ] base yv 19 0 6 1 5 base yv 19 1 5 0 6 base yv 19 0 6 1 2 base yv 19 1
2 0 6 base yv 19 0 5 1 2 base yv 19 1 2 0 5 base yv 19 0 5 6 2 base yv 19 6 2 0 5 base yv 19 1 5 6 2 base yv 19 6 2 1
5 base fail 19 [ 0 1 4 5 2 ] base yv 19 0 4 1 5 base yv 19 1 5 0 4 base yv 19 0 4 1 2 base yv 19 1 2 0 4 base yv 19 0
5 1 2 base yv 19 1 2 0 5 base yv 19 0 5 4 2 base yv 19 4 2 0 5 base yv 19 1 5 4 2 base yv 19 4 2 1 5 base tpv 19 81 80
base fail 19 [ 1 3 2 5 4 ] base yv 19 1 2 3 5 base yv 19 3 5 1 2 base yv 19 1 2 3 4 base yv 19 3 4 1 2 base yv 19 1 5
3 4 base yv 19 3 4 1 5 base yv 19 1 5 2 4 base yv 19 2 4 1 5 base yv 19 3 5 2 4 base yv 19 2 4 3 5 base tpv 20 96 0
base fail 20 [ 0 1 3 6 4 ] base yv 20 0 3 1 6 base yv 20 1 6 0 3 base yv 20 0 3 1 4 base yv 20 1 4 0 3 base yv 20 0 6
1 4 base yv 20 1 4 0 6 base yv 20 0 6 3 4 base yv 20 3 4 0 6 base yv 20 1 6 3 4 base yv 20 3 4 1 6 base tpv 20 98 96
base fail 20 [ 1 3 6 4 ] base yv 20 1 6 3 4 base yv 20 3 4 1 6 base fail 20 [ 1 3 2 5 4 ] base yv 20 1 2 3 5 base yv
20 3 5 1 2 base yv 20 1 2 3 4 base yv 20 3 4 1 2 base yv 20 1 5 3 4 base yv 20 3 4 1 5 base yv 20 1 5 2 4 base yv 20 2
4 1 5 base yv 20 3 5 2 4 base yv 20 2 4 3 5 sf 0 20 0 0 [ 1 3 2 5 4 ] base tpv 21 17 16 base fail 21 [ 1 3 2 5 4 ]
base yv 21 1 2 3 5 base yv 21 3 5 1 2 base yv 21 1 2 3 4 base yv 21 3 4 1 2 base yv 21 1 5 3 4 base yv 21 3 4 1 5 base
yv 21 1 5 2 4 base yv 21 2 4 1 5 base yv 21 3 5 2 4 base yv 21 2 4 3 5 base tpv 21 49 16 qv 0 21 18 20 T qv 0 21 18 20
F base tpv 21 81 80"

/-- Names, chunk 12. -/
noncomputable def namesEIGHT12 : List W := prefix_terms% W V "
base fail 21 [ 0 1 6 5 2 ] base yv 21 0 6 1 5 base yv 21 1 5 0 6 base yv 21 0 6 1 2 base yv 21 1 2 0 6 base yv 21 0 5
1 2 base yv 21 1 2 0 5 base yv 21 0 5 6 2 base yv 21 6 2 0 5 base yv 21 1 5 6 2 base yv 21 6 2 1 5 base fail 21 [ 1 3
6 4 ] base yv 21 1 6 3 4 base yv 21 3 4 1 6 base tpv 23 10 0 base tpv 23 10 8 base fail 23 [ 1 3 2 5 4 ] base yv 23 1
2 3 5 base yv 23 3 5 1 2 base yv 23 1 2 3 4 base yv 23 3 4 1 2 base yv 23 1 5 3 4 base yv 23 3 4 1 5 base yv 23 1 5 2
4 base yv 23 2 4 1 5 base yv 23 3 5 2 4 base yv 23 2 4 3 5 base fail 23 [ 1 4 5 6 ] base yv 23 1 5 4 6 base yv 23 4 6
1 5 base tpv 23 74 64 qv 0 23 19 20 F base tpv 25 66 0 base fail 25 [ 0 2 5 4 ] base yv 25 0 5 2 4 base yv 25 2 4 0 5
base tpv 25 66 64 base tpv 25 67 64 base fail 25 [ 1 3 2 5 4 ] base yv 25 1 2 3 5 base yv 25 3 5 1 2 base yv 25 1 2 3
4 base yv 25 3 4 1 2 base yv 25 1 5 3 4 base yv 25 3 4 1 5 base yv 25 1 5 2 4 base yv 25 2 4 1 5 base yv 25 3 5 2 4
base yv 25 2 4 3 5 base tpv 25 74 8 qv 0 25 10 17 F base fail 25 [ 1 3 6 4 ] base yv 25 1 6 3 4 base yv 25 3 4 1 6
base tpv 26 12 8 base fail 26 [ 1 3 2 5 4 ] base yv 26 1 2 3 5 base yv 26 3 5 1 2 base yv 26 1 2 3 4 base yv 26 3 4 1
2 base yv 26 1 5 3 4 base yv 26 3 4 1 5 base yv 26 1 5 2 4 base yv 26 2 4 1 5 base yv 26 3 5 2 4 base yv 26 2 4 3 5
base fail 26 [ 0 2 3 6 4 ] base yv 26 0 3 2 6 base yv 26 2 6 0 3 base yv 26 0 3 2 4 base yv 26 2 4 0 3 base yv 26 0 6
2 4 base yv 26 2 4 0 6 base yv 26 0 6 3 4 base yv 26 3 4 0 6 base yv 26 2 6 3 4 base yv 26 3 4 2 6 base tpv 27 20 16
base fail 27 [ 1 3 2 5 4 ] base yv 27 1 2 3 5 base yv 27 3 5 1 2 base yv 27 1 2 3 4 base yv 27 3 4 1 2 base yv 27 1 5
3 4 base yv 27 3 4 1 5 base yv 27 1 5 2 4 base yv 27 2 4 1 5 base yv 27 3 5 2 4 base yv 27 2 4 3 5 qv 0 27 7 17 T qv 0
27 7 17 F base tpv 27 28 24 base fail 27 [ 0 2 3 6 4 ] base yv 27 0 3 2 6 base yv 27 2 6 0 3 base yv 27 0 3 2 4 base
yv 27 2 4 0 3 base yv 27 0 6 2 4 base yv 27 2 4 0 6 base yv 27 0 6 3 4 base yv 27 3 4 0 6 base yv 27 2 6 3 4 base yv
27 3 4 2 6 base tpv 28 72 0 base fail 28 [ 0 1 6 4 ] base yv 28 0 6 1 4 base yv 28 1 4 0 6 base tpv 29 48 0 qv 0 29 0
20 T qv 0 29 0 13 T base gate T fv 5 0 1 T ng fv 4 2 5 base gate F gate T fv 4 2 5 T ng fv 5 0 1 F gate T fv 5 0 1 T
ng fv 4 2 5 qv 0 29 0 1 T wgate T base tq 20 29 T qv 0 29 0 20 T wgate F wgate T base tp 20 29 T qv 0 29 0 20 F F
wgate T base tq 20 29 T qv 0 29 0 20 T wgate T base tq 20 29 T qv 0 29 0 13 T wgate F wgate T base tp 20 29 T qv 0 29
0 13 F F wgate T base tq 20 29 T qv 0 29 0 13 T wgate T base tq 14 29 T qv 0 29 0 13 T wgate F wgate T base tp 14 29 T
qv 0 29 0 13 F F wgate T base tq 14 29 T qv 0 29 0 13 T wgate T base tq 14 29 T qv 0 29 0 1 T wgate F wgate T base tp
14 29 T qv 0 29 0 1 F F wgate T base tq 14 29 T qv 0 29 0 1 T wgate T base tq 5 29 T qv 0 29 0 1 T wgate F wgate T
base tp 5 29 T qv 0 29 0 1 F F wgate T base tq 5 29 T qv 0 29 0 1 T base tpv 29 48 32 base fail 29 [ 0 1 6 5 2 ] base
yv 29 0 6 1 5 base yv 29 1 5 0 6 base yv 29 0 6 1 2 base yv 29 1 2 0 6 base yv 29 0 5 1 2 base yv 29 1 2 0 5 base yv
29 0 5 6 2 base yv 29 6 2 0 5 base yv 29 1 5 6 2 base yv 29 6 2 1 5 sf 0 29 0 0 [ 0 1 6 5 2 ] qv 0 29 0 10 T wgate T
base tp 10 29 T qv 0 29 0 10 T wgate F wgate T base tp 10 29 T qv 0 29 0 10 T F wgate T base tq 10 29 T qv 0 29 0 10 F
base fail 29 [ 0 1 6 3 2 ] base yv 29 0 6 1 3 base yv 29 1 3 0 6 base yv 29 0 6 1 2 base yv 29 1 2 0 6 base yv 29 0 3
1 2 base yv 29 1 2 0 3 base yv 29 0 3 6 2 base yv 29 6 2 0 3 base yv 29 1 3 6 2 base yv 29 6 2 1 3 base fail 29 [ 0 2
5 6 4 ] base yv 29 0 5 2 6 base yv 29 2 6 0 5 base yv 29 0 5 2 4 base yv 29 2 4 0 5 base yv 29 0 6 2 4 base yv 29 2 4
0 6 base yv 29 0 6 5 4 base yv 29 5 4 0 6 base yv 29 2 6 5 4 base yv 29 5 4 2 6 qv 0 29 1 3 F wgate T base tp 5 29 T
qv 0 29 1 3 F wgate F wgate T base tp 5 29 T qv 0 29 1 3 F F wgate T base tq 5 29 T qv 0 29 1 3 T qv 0 29 3 19 T wgate
T base tp 14 29 T qv 0 29 1 3 F wgate F wgate T base tp 14 29 T qv 0 29 1 3 F F wgate T base tq 14 29 T qv 0 29 1 3 T
wgate T base tq 19 29 T qv 0 29 3 19 T wgate F wgate T base tp 19 29 T qv 0 29 3 19 F F wgate T base tq 19 29 T qv 0
29 3 19 T base tpv 29 50 32 base fail 29 [ 0 2 3 6 4 ] base yv 29 0 3 2 6 base yv 29 2 6 0 3 base yv 29 0 3 2 4 base
yv 29 2 4 0 3 base yv 29 0 6 2 4 base yv 29 2 4 0 6 base yv 29 0 6 3 4 base yv 29 3 4 0 6 base yv 29 2 6 3 4 base yv
29 3 4 2 6 sf 0 29 0 0 [ 0 2 3 6 4 ] qv 0 29 3 11 T base gate T fv 5 0 4 T ng fv 4 2 3 base gate F gate T fv 4 2 3 T
ng fv 5 0 4 F gate T fv 5 0 4 T ng fv 4 2 3 qv 0 29 3 17 T wgate T base tp 17 29 T qv 0 29 3 17 T wgate F wgate T base
tp 17 29 T qv 0 29 3 17 T F wgate T base tq 17 29 T qv 0 29 3 17 F wgate T base tp 14 29 T qv 0 29 3 11 T wgate F
wgate T base tp 14 29 T qv 0 29 3 11 T F wgate T base tq 14 29 T qv 0 29 3 11 F wgate T base tp 17 29 T qv 0 29 3 11 T
wgate F wgate T base tp 17 29 T qv 0 29 3 11 T F wgate T base tq 17 29 T qv 0 29 3 11 F qv 0 29 0 3 T qv 0 29 0 3 F
base tpv 29 52 16 base tpv 29 52 32 base fail 29 [ 2 3 6 4 5 ] base yv 29 2 6 3 4 base yv 29 3 4 2 6 base yv 29 2 6 3
5"

/-- Names, chunk 13. -/
noncomputable def namesEIGHT13 : List W := prefix_terms% W V "
base yv 29 3 5 2 6 base yv 29 2 4 3 5 base yv 29 3 5 2 4 base yv 29 2 4 6 5 base yv 29 6 5 2 4 base yv 29 3 4 6 5 base
yv 29 6 5 3 4 base kv 0 0 1 base kv 0 0 2 base ng kv 0 0 11 base ng kv 0 0 12 base ng kv 0 0 15 base ng kv 0 1 2 base
ng kv 0 1 3 base ng kv 0 1 4 base ng kv 0 1 5 base kv 0 1 7 base ng kv 0 1 11 base kv 0 1 12 base ng kv 0 1 12 base ng
kv 0 1 13 base ng kv 0 1 14 base kv 0 1 15 base kv 0 1 17 base ng kv 0 1 17 base ng kv 0 1 19 base ng kv 0 1 20 base
kv 0 2 3 base kv 0 2 4 base kv 0 2 5 base ng kv 0 2 5 base ng kv 0 2 11 base ng kv 0 2 13 base ng kv 0 2 14 base kv 0
2 15 base kv 0 2 17 base ng kv 0 2 17 base ng kv 0 3 11 base ng kv 0 3 12 base kv 0 3 15 base ng kv 0 4 11 base kv 0 4
15 base ng kv 0 4 19 base kv 0 5 7 base ng kv 0 5 11 base ng kv 0 5 14 base kv 0 5 15 base kv 0 5 17 base ng kv 0 6 7
base ng kv 0 6 11 base kv 0 6 12 base ng kv 0 6 12 base ng kv 0 6 13 base kv 0 6 17 base ng kv 0 6 17 base ng kv 0 7
11 base kv 0 7 17 base ng kv 0 7 17 base ng kv 0 8 11 base ng kv 0 8 12 base kv 0 8 15 base ng kv 0 9 11 base ng kv 0
10 11 base ng kv 0 11 12 base kv 0 11 13 base ng kv 0 11 13 base kv 0 11 14 base ng kv 0 11 15 base kv 0 11 17 base ng
kv 0 11 17 base kv 0 11 18 base kv 0 11 19 base kv 0 11 20 base ng kv 0 11 20 base ng kv 0 13 15 base kv 0 13 19 base
kv 0 15 17 base ng kv 0 15 17 base kv 0 15 19 base ng kv 0 15 19 base kv 0 17 19 base ng kv 1 0 5 base ng kv 1 0 10
base kv 1 0 11 base ng kv 1 0 13 base kv 1 0 18 base kv 1 1 14 base ng kv 1 1 14 base kv 1 3 5 base kv 1 3 11 base kv
1 3 19 base kv 1 5 14 base ng kv 1 5 14 base kv 1 6 10 base ng kv 1 8 9 base kv 1 8 11 base ng kv 1 8 18 base ng kv 1
9 18 base kv 1 10 14 base ng kv 1 11 13 base ng kv 1 11 14 base kv 1 11 18 base kv 1 12 14 base kv 1 13 14 base kv 1
13 20 base ng kv 1 14 17 base kv 1 14 19 base kv 1 14 20 base ng kv 2 0 1 base kv 2 0 2 base kv 2 0 3 base kv 2 0 4
base ng kv 2 0 6 base kv 2 0 8 base kv 2 0 9 base ng kv 2 0 10 base kv 2 0 11 base kv 2 0 13 base kv 2 0 15 base kv 2
0 16 base kv 2 0 17 base kv 2 0 18 base kv 2 1 2 base kv 2 1 3 base kv 2 1 10 base kv 2 1 11 base kv 2 1 13 base kv 2
2 11 base ng kv 2 3 7 base ng kv 2 3 10 base kv 2 3 11 base kv 2 3 12 base kv 2 4 13 base ng kv 2 5 10 base kv 2 6 11
base kv 2 8 11 base kv 2 9 10 base kv 2 9 13 base kv 2 10 13 base kv 2 10 14 base ng kv 2 10 18 base kv 2 10 20 base
kv 2 11 12 base ng kv 2 11 12 base ng kv 2 11 13 base ng kv 2 11 16 base ng kv 2 11 18 base ng kv 2 11 19 base ng kv 2
12 13 base ng kv 2 12 15 base ng kv 2 12 18 base ng kv 2 12 19 base ng kv 2 13 19 base kv 2 13 20 base ng kv 2 18 19
base ng kv 3 1 3 base kv 3 1 6 base ng kv 3 1 10 base ng kv 3 1 12 base ng kv 3 1 13 base ng kv 3 1 14 base ng kv 3 1
17 base ng kv 3 3 12 base kv 3 3 13 base ng kv 3 6 12 base ng kv 3 8 12 base ng kv 3 9 10 base ng kv 3 10 12 base ng
kv 3 10 20 base kv 3 11 12 base ng kv 3 11 12 base ng kv 3 11 13 base kv 3 12 13 base kv 3 12 15 base ng kv 3 12 15
base kv 3 12 18 base kv 3 12 19 base kv 3 13 18 base ng kv 3 13 19 base kv 3 15 17 base kv 3 17 19 base ng kv 3 18 19
base ng kv 4 1 3 base kv 4 1 5 base ng kv 4 1 5 base ng kv 4 1 12 base kv 4 1 14 base ng kv 4 1 14 base ng kv 4 1 17
base kv 4 1 19 base ng kv 4 5 12 base kv 4 12 14 base ng kv 4 12 14 base ng kv 4 12 18 base ng kv 4 13 18 base ng kv 4
14 18 base kv 5 0 11 base ng kv 5 0 11 base kv 5 0 14 base kv 5 0 18"

/-- Names, chunk 14. -/
noncomputable def namesEIGHT14 : List W := prefix_terms% W V "
base ng kv 5 0 18 base kv 5 1 5 base kv 5 1 11 base ng kv 5 1 11 base kv 5 1 15 base ng kv 5 1 18 base kv 5 2 16 base
kv 5 2 18 base ng kv 5 3 11 base kv 5 3 13 base ng kv 5 3 13 base ng kv 5 3 20 base ng kv 5 4 11 base kv 5 4 16 base
ng kv 5 5 11 base kv 5 5 14 base kv 5 7 8 base kv 5 7 11 base ng kv 5 7 11 base kv 5 7 13 base ng kv 5 7 13 base kv 5
7 16 base ng kv 5 7 16 base kv 5 8 9 base ng kv 5 8 11 base kv 5 8 15 base ng kv 5 8 17 base kv 5 8 18 base ng kv 5 8
20 base ng kv 5 9 11 base kv 5 9 16 base ng kv 5 9 16 base ng kv 5 10 11 base ng kv 5 10 14 base kv 5 10 16 base kv 5
11 13 base kv 5 11 14 base kv 5 11 15 base kv 5 11 16 base kv 5 11 17 base kv 5 11 18 base ng kv 5 11 20 base ng kv 5
12 14 base kv 5 12 18 base ng kv 5 13 14 base kv 5 13 15 base kv 5 13 16 base kv 5 13 17 base kv 5 13 18 base ng kv 5
13 18 base ng kv 5 13 20 base ng kv 5 14 19 base ng kv 5 14 20 base kv 5 15 16 base ng kv 5 15 16 base ng kv 5 15 18
base ng kv 5 16 17 base kv 5 16 18 base ng kv 5 16 18 base ng kv 5 16 20 base kv 5 17 18 base ng kv 5 17 18 base ng kv
5 18 19 base ng kv 5 18 20 base ng kv 6 0 1 base ng kv 6 0 6 base kv 6 1 19 base kv 6 3 18 base ng kv 6 3 19 base ng
kv 6 3 20 base ng kv 6 5 19 base kv 6 6 7 base ng kv 6 6 8 base kv 6 6 9 base ng kv 6 6 12 base kv 6 7 11 base ng kv 6
8 13 base kv 6 9 13 base ng kv 6 11 19 base ng kv 6 13 18 base kv 6 18 19 base gate T tq 0 1 T tq 1 11 base gate T tp
0 1 T tp 1 11 base gate F gate T tp 0 1 T tp 1 11 F gate T tq 0 1 T tq 1 11 base gate T tq 0 1 T tq 1 13 base gate T
tp 0 1 T tp 1 13 base gate F gate T tp 0 1 T tp 1 13 F gate T tq 0 1 T tq 1 13 base gate T tp 1 13 T tq 0 1 base gate
T tp 0 1 T tq 1 13 base gate F gate T tp 0 1 T tq 1 13 F gate T tp 1 13 T tq 0 1 base gate T tp 1 2 T tq 0 13 base
gate T tp 0 13 T tq 1 2 base gate F gate T tp 0 13 T tq 1 2 F gate T tp 1 2 T tq 0 13 base gate T tq 0 5 T tq 1 11
base gate T tp 0 5 T tp 1 11 base gate F gate T tp 0 5 T tp 1 11 F gate T tq 0 5 T tq 1 11 base gate T tp 0 11 T tp 1
5 base gate F gate T tp 0 11 T tp 1 5 F gate T tq 0 11 T tq 1 5 base gate T tq 0 13 T tq 1 6 base gate T tp 0 13 T tp
1 6 base gate F gate T tp 0 13 T tp 1 6 F gate T tq 0 13 T tq 1 6 base gate T tp 1 17 T tq 0 7 base gate T tp 0 7 T tq
1 17 base gate F gate T tp 0 7 T tq 1 17 F gate T tp 1 17 T tq 0 7 base gate T tq 0 17 T tq 1 7 base gate T tp 0 17 T
tp 1 7 base gate F gate T tp 0 17 T tp 1 7 F gate T tq 0 17 T tq 1 7 base gate T tp 1 8 T tq 0 14 base gate T tp 0 14
T tq 1 8 base gate F gate T tp 0 14 T tq 1 8 F gate T tp 1 8 T tq 0 14 base gate T tp 1 10 T tq 0 13 base gate T tp 0
13 T tq 1 10 base gate F gate T tp 0 13 T tq 1 10 F gate T tp 1 10 T tq 0 13 base gate T tq 0 11 T tq 1 13 base gate T
tp 0 11 T tp 1 13 base gate F gate T tp 0 11 T tp 1 13 F gate T tq 0 11 T tq 1 13 base gate T tp 1 11 T tq 0 13 base
gate T tp 0 13 T tq 1 11 base gate F gate T tp 0 13 T tq 1 11 F gate T tp 1 11 T tq 0 13 base gate T tp 0 11 T tq 1 15
base gate F gate T tp 0 11 T tq 1 15 F gate T tp 1 15 T tq 0 11 base gate T tp 1 11 T tq 0 15 base gate T tp 0 15 T tq
1 11 base gate F gate T tp 0 15 T tq 1 11 F gate T tp 1 11 T tq 0 15 base gate T tp 0 11 T tp 1 19 base gate F gate T
tp 0 11 T tp 1 19 F gate T tq 0 11 T tq 1 19 base gate T tq 0 19 T tq 1 11 base gate T tp 0 19 T tp 1 11 base gate F
gate T tp 0 19 T tp 1 11 F gate T tq 0 19 T tq 1 11 base gate T tq 0 13 T tq 1 17 base gate T tp 0 13 T tp 1 17 base
gate F gate T tp 0 13 T tp 1 17 F gate T tq 0 13 T tq 1 17 base gate T tq 0 13 T tq 1 18 base gate T tp 0 13 T tp 1 18
base gate F gate T tp 0 13 T tp 1 18 F gate T tq 0 13 T tq 1 18 base gate T tq 0 18 T tq 1 20 base gate T tp 0 18 T tp
1 20 base gate F gate T tp 0 18 T tp 1 20 F gate T tq 0 18 T tq 1 20 base gate T tp 0 20 T tp 1 18 base gate F gate T
tp 0 20 T tp 1 18 F gate T tq 0 20 T tq 1 18 base gate T tq 0 1 T tq 2 13 base gate T tp 0 1 T tp 2 13 base gate F
gate T tp 0 1 T tp 2 13 F gate T tq 0 1 T tq 2 13 base gate T tp 6 13 T tq 0 1 base gate T tp 0 1 T tq 6 13 base gate
F gate T tp 0 1 T tq 6 13 F gate T tp 6 13 T tq 0 1 base gate T tp 3 6 T tq 0 10 base gate T tp 0 10 T tq 3 6 base
gate F gate T tp 0 10 T tq 3 6 F gate T tp 3 6 T tq 0 10 base gate T tq 1 2 T tq 1 13 base gate T tp 1 2 T tp 1 13
base gate F gate T tp 1 2 T tp 1 13 F gate T tq 1 2 T tq 1 13 base gate T tp 1 2 T tp 2 11 base gate F gate T tp 1 2 T
tp 2 11 F gate T tq 1 2 T tq 2 11 base gate T tp 1 2 T tp 2 13 base gate F gate T tp 1 2 T tp 2 13 F gate T tq 1 2 T
tq 2 13 base gate T tp 1 2 T tp 2 14 base gate F gate T tp 1 2 T tp 2 14 F gate T tq 1 2 T tq 2 14 base gate T tq 1 11
T tq 2 5 base gate T tp 1 11 T tp 2 5 base gate F gate T tp 1 11 T tp 2 5 F gate T tq 1 11 T tq 2 5 base gate T tp 2
12 T tq 1 11 base gate T tp 1 11 T tq 2 12 base gate F gate T tp 1 11 T tq 2 12 F gate T tp 2 12 T tq 1 11 base gate T
tp 1 6 T tp 1 11 base gate F gate T tp 1 6 T tp 1 11 F gate T tq 1 6 T tq 1 11 base gate T tp 1 6 T tq 6 11 base gate
F gate T tp 1 6 T tq 6 11 F gate T tp 6 11 T tq 1 6 base gate T tp 6 13 T tq 1 6 base gate T tp 1 6 T tq 6 13 base
gate F gate T tp 1 6 T tq 6 13 F gate T tp 6 13 T tq 1 6 base gate T tp 1 6 T tq 6 17 base gate F gate T tp 1 6 T tq 6
17 F gate T tp 6 17 T tq 1 6 base gate T tp 1 9 T tq 6 11 base gate F gate T tp 1 9 T tq 6 11 F gate T tp 6 11 T tq 1
9 base gate T tp 6 9 T tq 1 11 base gate T tp 1 11 T tq 6 9 base gate F gate T tp 1 11 T tq 6 9 F gate T tp 6 9 T tq 1
11 base gate T tp 1 10 T tq 6 11 base gate F gate T tp 1 10 T tq 6 11 F gate T tp 6 11 T tq 1 10 base gate T tp 6 10 T
tq 1 11 base gate T tp 1 11 T tq 6 10 base gate F gate T tp 1 11 T tq 6 10 F gate T tp 6 10 T tq 1 11 base gate T tq 1
11 T tq 6 12 base gate T tp 1 11 T tp 6 12 base gate F gate T tp 1 11 T tp 6 12 F gate T tq 1 11 T tq 6 12 base gate T
tq 1 12 T tq 6 11 base gate F gate T tp 1 12 T tp 6 11 F gate T tq 1 12 T tq 6 11 base gate T tp 6 11 T tq 1 12 base
gate T tp 1 12 T tq 6 11 base gate F gate T tp 1 12 T tq 6 11 F gate T tp 6 11 T tq 1 12 base gate T tp 6 13 T tq 1 11
base gate T tp 1 11 T tq 6 13 base gate F gate T tp 1 11 T tq 6 13 F gate T tp 6 13 T tq 1 11 base gate T tq 1 13 T tq
6 11 base gate T tp 1 13 T tp 6 11 base gate F gate T tp 1 13 T tp 6 11 F gate T tq 1 13 T tq 6 11 base gate T tq 1 17
T tq 6 11 base gate T tp 1 17 T tp 6 11 base gate F gate T tp 1 17 T tp 6 11 F gate T tq 1 17 T tq 6 11"

/-- Names, chunk 15. -/
noncomputable def namesEIGHT15 : List W := prefix_terms% W V "
base gate T tq 0 11 T tq 1 11 base gate T tp 0 11 T tp 1 11 base gate F gate T tp 0 11 T tp 1 11 F gate T tq 0 11 T tq
1 11 base gate T tp 0 11 T tq 1 11 base gate T tp 1 11 T tq 0 11 base gate F gate T tp 0 11 T tq 1 11 F gate T tp 1 11
T tq 0 11 base gate T tq 0 1 T tq 11 13 base gate T tp 0 1 T tp 11 13 base gate F gate T tp 0 1 T tp 11 13 F gate T tq
0 1 T tq 11 13 base gate T tp 1 11 T tq 1 3 base gate T tp 1 3 T tq 1 11 base gate F gate T tp 1 3 T tq 1 11 F gate T
tp 1 11 T tq 1 3 base gate T tp 1 11 T tq 1 4 base gate T tp 1 4 T tq 1 11 base gate F gate T tp 1 4 T tq 1 11 F gate
T tp 1 11 T tq 1 4 base gate T tp 1 7 T tp 1 11 base gate F gate T tp 1 7 T tp 1 11 F gate T tq 1 7 T tq 1 11 base
gate F tp 1 11 F tq 1 11 base gate T tq 1 11 T tq 1 12 base gate T tp 1 11 T tp 1 12 base gate F gate T tp 1 11 T tp 1
12 F gate T tq 1 11 T tq 1 12 base gate T tq 1 11 T tq 1 13 base gate T tp 1 11 T tp 1 13 base gate F gate T tp 1 11 T
tp 1 13 F gate T tq 1 11 T tq 1 13 base gate T tq 1 11 T tq 1 17 base gate T tp 1 11 T tp 1 17 base gate F gate T tp 1
11 T tp 1 17 F gate T tq 1 11 T tq 1 17 base gate T tp 1 11 T tq 1 17 base gate T tp 1 17 T tq 1 11 base gate F gate T
tp 1 11 T tq 1 17 F gate T tp 1 17 T tq 1 11 base gate T tq 1 11 T tq 1 19 base gate T tp 1 11 T tp 1 19 base gate F
gate T tp 1 11 T tp 1 19 F gate T tq 1 11 T tq 1 19 base gate T tq 1 11 T tq 1 20 base gate T tp 1 11 T tp 1 20 base
gate F gate T tp 1 11 T tp 1 20 F gate T tq 1 11 T tq 1 20 base gate T tp 1 2 T tp 5 11 base gate F gate T tp 1 2 T tp
5 11 F gate T tq 1 2 T tq 5 11 base gate T tq 1 2 T tq 11 12 base gate T tp 1 2 T tp 11 12 base gate F gate T tp 1 2 T
tp 11 12 F gate T tq 1 2 T tq 11 12 base gate T tq 1 11 T tq 3 11 base gate T tp 1 11 T tp 3 11 base gate F gate T tp
1 11 T tp 3 11 F gate T tq 1 11 T tq 3 11 base gate T tq 1 5 T tq 11 17 base gate T tp 1 5 T tp 11 17 base gate F gate
T tp 1 5 T tp 11 17 F gate T tq 1 5 T tq 11 17 base gate F gate T tp 1 17 T tp 5 11 F gate T tq 1 17 T tq 5 11 base
gate F gate T tp 1 6 T tp 11 12 F gate T tq 1 6 T tq 11 12 base gate F gate T tp 1 6 T tp 11 13 F gate T tq 1 6 T tq
11 13 base gate T tp 11 17 T tq 1 6 base gate T tp 1 6 T tq 11 17 base gate F gate T tp 1 6 T tq 11 17 F gate T tp 11
17 T tq 1 6 base gate T tq 1 11 T tq 8 11 base gate T tp 1 11 T tp 8 11 base gate F gate T tp 1 11 T tp 8 11 F gate T
tq 1 11 T tq 8 11 base gate T tq 1 11 T tq 11 13 base gate T tp 1 11 T tp 11 13 base gate F gate T tp 1 11 T tp 11 13
F gate T tq 1 11 T tq 11 13 base gate T tp 11 13 T tq 1 11 base gate T tp 1 11 T tq 11 13 base gate F gate T tp 1 11 T
tq 11 13 F gate T tp 11 13 T tq 1 11 base gate T tp 11 14 T tq 1 11 base gate T tp 1 11 T tq 11 14 base gate F gate T
tp 1 11 T tq 11 14 F gate T tp 11 14 T tq 1 11 base gate F gate T tp 1 11 T tp 11 17 F gate T tq 1 11 T tq 11 17 base
gate T tp 11 17 T tq 1 11 base gate T tp 1 11 T tq 11 17 base gate F gate T tp 1 11 T tq 11 17 F gate T tp 11 17 T tq
1 11 base gate T tq 1 11 T tq 11 20 base gate T tp 1 11 T tp 11 20 base gate F gate T tp 1 11 T tp 11 20 F gate T tq 1
11 T tq 11 20 base gate T tq 1 12 T tq 11 13 base gate F gate T tp 1 12 T tp 11 13 F gate T tq 1 12 T tq 11 13 base
gate T tp 11 13 T tq 1 12 base gate F gate T tp 1 12 T tq 11 13 F gate T tp 11 13 T tq 1 12 base gate T tq 1 13 T tq
11 15 base gate T tp 1 13 T tp 11 15 base gate F gate T tp 1 13 T tp 11 15 F gate T tq 1 13 T tq 11 15 base gate T tp
11 15 T tq 1 13 base gate T tp 1 13 T tq 11 15 base gate F gate T tp 1 13 T tq 11 15 F gate T tp 11 15 T tq 1 13 base
gate T tp 11 13 T tq 1 15 base gate T tp 1 15 T tq 11 13 base gate F gate T tp 1 15 T tq 11 13 F gate T tp 11 13 T tq
1 15 base gate T tq 1 13 T tq 11 18 base gate T tp 1 13 T tp 11 18 base gate F gate T tp 1 13 T tp 11 18 F gate T tq 1
13 T tq 11 18 base gate T tq 1 18 T tq 11 13 base gate T tp 1 18 T tp 11 13 base gate F gate T tp 1 18 T tp 11 13 F
gate T tq 1 18 T tq 11 13 base gate T tp 11 19 T tq 1 13 base gate T tp 1 13 T tq 11 19 base gate F gate T tp 1 13 T
tq 11 19 F gate T tp 11 19 T tq 1 13 base gate T tq 1 19 T tq 11 13 base gate T tp 1 19 T tp 11 13 base gate F gate T
tp 1 19 T tp 11 13 F gate T tq 1 19 T tq 11 13 base gate T tp 11 17 T tq 1 15 base gate T tp 1 15 T tq 11 17 base gate
F gate T tp 1 15 T tq 11 17 F gate T tp 11 17 T tq 1 15 base gate T tq 1 17 T tq 11 15 base gate T tp 1 17 T tp 11 15
base gate F gate T tp 1 17 T tp 11 15 F gate T tq 1 17 T tq 11 15 base gate F gate T tp 1 17 T tq 11 15 F gate T tp 11
15 T tq 1 17 base gate T tq 1 17 T tq 11 19 base gate T tp 1 17 T tp 11 19 base gate F gate T tp 1 17 T tp 11 19 F
gate T tq 1 17 T tq 11 19 base gate T tp 1 19 T tp 11 17 base gate F gate T tp 1 19 T tp 11 17 F gate T tq 1 19 T tq
11 17 base gate T tq 2 11 T tq 2 17 base gate T tp 2 11 T tp 2 17 base gate F gate T tp 2 11 T tp 2 17 F gate T tq 2
11 T tq 2 17 base gate T tq 5 6 T tq 7 11 base gate T tp 5 6 T tp 7 11 base gate F gate T tp 5 6 T tp 7 11 F gate T tq
5 6 T tq 7 11 base gate T tq 6 17 T tq 7 12 base gate T tp 6 17 T tp 7 12 base gate F gate T tp 6 17 T tp 7 12 F gate
T tq 6 17 T tq 7 12 base gate T tp 5 11 T tp 6 7 base gate F gate T tp 5 11 T tp 6 7 F gate T tq 5 11 T tq 6 7 base
gate F tp 7 11 F tq 7 11 base gate T tq 7 11 T tq 11 13 base gate T tp 7 11 T tp 11 13 base gate F gate T tp 7 11 T tp
11 13 F gate T tq 7 11 T tq 11 13 base gate T tp 11 13 T tq 7 11 base gate T tp 7 11 T tq 11 13 base gate F gate T tp
7 11 T tq 11 13 F gate T tp 11 13 T tq 7 11 base gate T tp 7 18 T tp 11 20 base gate F gate T tp 7 18 T tp 11 20 F
gate T tq 7 18 T tq 11 20 base gate T tq 7 20 T tq 11 18 base gate T tp 7 20 T tp 11 18 base gate F gate T tp 7 20 T
tp 11 18 F gate T tq 7 20 T tq 11 18 z0 0 1 z0 0 2 rh 0 2 5 T rh 0 2 17 T z0 0 7 rh 0 7 17 T ka 0 7 4 T ka 0 7 5 F z0
0 11 rh 0 11 13 T rh 0 11 17 F rh 0 11 20 T ka 0 11 2 T ka 0 11 3 F ka 0 11 6 F ka 0 13 2 T z0 0 15 rh 0 15 19 F z0 0
17 ka 0 17 2 T ka 0 17 6 F base gate F tp 0 3 F tq 0 3 base gate T tq 0 3 T tq 0 10 base gate T tp 0 3 T tp 0 10 base
gate F gate T tp 0 3 T tp 0 10 F gate T tq 0 3 T tq 0 10 base gate T tp 0 3 T tq 0 18 base gate T tp 0 18 T tq 0 3
base gate F gate T tp 0 3 T tq 0 18 F gate T tp 0 18 T tq 0 3 base gate T tq 0 3 T tq 1 3 base gate T tp 0 3 T tp 1 3
base gate F gate T tp 0 3 T tp 1 3 F gate T tq 0 3 T tq 1 3 base gate T tq 0 3 T tq 3 11 base gate T tp 0 3 T tp 3 11
base gate F gate T tp 0 3 T tp 3 11 F gate T tq 0 3 T tq 3 11 base gate T tp 0 3 T tq 3 19 base gate F gate T tp 0 3 T
tq 3 19 F gate T tp 3 19 T tq 0 3 base gate T tp 3 10 T tq 0 6 base gate F gate T tp 0 6 T tq 3 10 F gate T tp 3 10 T
tq 0 6 base gate T tq 0 8 T tq 3 18 base gate F gate T tp 0 8 T tp 3 18 F gate T tq 0 8 T tq 3 18 base gate T tq 0 18
T tq 3 8 base gate T tp 0 18 T tp 3 8 base gate F gate T tp 0 18 T tp 3 8 F gate T tq 0 18 T tq 3 8 base gate T tp 0
11 T tp 3 13 base gate F gate T tp 0 11 T tp 3 13 F gate T tq 0 11 T tq 3 13 base gate T tq 0 13 T tq 3 11 base gate T
tp 0 13 T tp 3 11 base gate F gate T tp 0 13 T tp 3 11 F gate T tq 0 13 T tq 3 11 base gate T tp 0 11 T tp 3 14 base
gate F gate T tp 0 11 T tp 3 14 F gate T tq 0 11 T tq 3 14 base gate T tq 0 14 T tq 3 11 base gate T tp 0 14 T tp 3 11
base gate F gate T tp 0 14 T tp 3 11 F gate T tq 0 14 T tq 3 11 base gate T tp 0 11 T tq 3 18 base gate F gate T tp 0
11 T tq 3 18 F gate T tp 3 18 T tq 0 11 base gate T tp 3 11 T tq 0 18 base gate T tp 0 18 T tq 3 11 base gate F gate T
tp 0 18 T tq 3 11 F gate T tp 3 11 T tq 0 18 base gate T tq 0 12 T tq 3 14 base gate T tp 0 12 T tp 3 14 base gate F
gate T tp 0 12 T tp 3 14 F gate T tq 0 12 T tq 3 14 base gate T tp 0 14 T tp 3 12 base gate F gate T tp 0 14 T tp 3 12
F gate T tq 0 14 T tq 3 12 base gate T tq 0 13 T tq 3 20 base gate T tp 0 13 T tp 3 20 base gate F gate T tp 0 13 T tp
3 20 F gate T tq 0 13 T tq 3 20 base gate T tp 0 20 T tp 3 13 base gate F gate T tp 0 20 T tp 3 13 F gate T tq 0 20 T
tq 3 13"

/-- Names, chunk 16. -/
noncomputable def namesEIGHT16 : List W := prefix_terms% W V "
base gate T tp 0 13 T tq 0 8 base gate F gate T tp 0 8 T tq 0 13 F gate T tp 0 13 T tq 0 8 base gate T tp 8 14 T tq 0
1 base gate F gate T tp 0 1 T tq 8 14 F gate T tp 8 14 T tq 0 1 base gate T tq 1 8 T tq 3 10 base gate T tp 1 8 T tp 3
10 base gate F gate T tp 1 8 T tp 3 10 F gate T tq 1 8 T tq 3 10 base gate T tq 1 3 T tq 8 14 base gate F gate T tp 1
3 T tp 8 14 F gate T tq 1 3 T tq 8 14 base gate T tq 1 8 T tq 3 14 base gate T tp 1 8 T tp 3 14 base gate F gate T tp
1 8 T tp 3 14 F gate T tq 1 8 T tq 3 14 base gate T tp 3 8 T tp 3 11 base gate F gate T tp 3 8 T tp 3 11 F gate T tq 3
8 T tq 3 11 z0 1 0 z0 1 3 z0 1 8 ka 1 8 5 T ka 1 8 5 F ka 1 11 2 T z0 1 14 z0 1 18 ka 1 18 0 F ka 1 18 6 T base gate T
tq 1 3 T tq 1 13 base gate T tp 1 3 T tp 1 13 base gate F gate T tp 1 3 T tp 1 13 F gate T tq 1 3 T tq 1 13 base gate
T tp 3 11 T tq 1 3 base gate T tp 1 3 T tq 3 11 base gate F gate T tp 1 3 T tq 3 11 F gate T tp 3 11 T tq 1 3 base
gate T tp 1 7 T tp 3 13 base gate F gate T tp 1 7 T tp 3 13 F gate T tq 1 7 T tq 3 13 base gate T tp 1 7 T tp 3 17
base gate F gate T tp 1 7 T tp 3 17 F gate T tq 1 7 T tq 3 17 base gate T tq 1 17 T tq 3 7 base gate T tp 1 17 T tp 3
7 base gate F gate T tp 1 17 T tp 3 7 F gate T tq 1 17 T tq 3 7 base gate T tp 1 10 T tp 3 8 base gate F gate T tp 1
10 T tp 3 8 F gate T tq 1 10 T tq 3 8 base gate T tp 1 10 T tp 3 13 base gate F gate T tp 1 10 T tp 3 13 F gate T tq 1
10 T tq 3 13 base gate T tq 1 13 T tq 4 10 base gate T tp 1 13 T tp 4 10 base gate F gate T tp 1 13 T tp 4 10 F gate T
tq 1 13 T tq 4 10 base gate T tq 1 11 T tq 12 13 base gate T tp 1 11 T tp 12 13 base gate F gate T tp 1 11 T tp 12 13
F gate T tq 1 11 T tq 12 13 base gate T tp 12 13 T tq 1 11 base gate T tp 1 11 T tq 12 13 base gate F gate T tp 1 11 T
tq 12 13 F gate T tp 12 13 T tq 1 11 base gate T tp 10 13 T tq 0 1 base gate F gate T tp 0 1 T tq 10 13 F gate T tp 10
13 T tq 0 1 base gate T tq 0 13 T tq 1 13 base gate T tp 0 13 T tp 1 13 base gate F gate T tp 0 13 T tp 1 13 F gate T
tq 0 13 T tq 1 13 base gate T tp 0 1 T tp 13 17 base gate F gate T tp 0 1 T tp 13 17 F gate T tq 0 1 T tq 13 17 base
gate T tp 0 1 T tp 13 18 base gate F gate T tp 0 1 T tp 13 18 F gate T tq 0 1 T tq 13 18 base gate T tq 1 3 T tq 7 13
base gate T tp 1 3 T tp 7 13 base gate F gate T tp 1 3 T tp 7 13 F gate T tq 1 3 T tq 7 13 base gate T tq 1 3 T tq 10
13 base gate T tp 1 3 T tp 10 13 base gate F gate T tp 1 3 T tp 10 13 F gate T tq 1 3 T tq 10 13 base gate T tp 1 4 T
tp 10 13 base gate F gate T tp 1 4 T tp 10 13 F gate T tq 1 4 T tq 10 13 base gate T tq 1 13 T tq 10 13 base gate T tp
1 13 T tp 10 13 base gate F gate T tp 1 13 T tp 10 13 F gate T tq 1 13 T tq 10 13 base gate T tp 1 10 T tp 13 17 base
gate F gate T tp 1 10 T tp 13 17 F gate T tq 1 10 T tq 13 17 base gate T tq 1 17 T tq 10 13 base gate T tp 1 17 T tp
10 13 base gate F gate T tp 1 17 T tp 10 13 F gate T tq 1 17 T tq 10 13 base gate T tq 1 10 T tq 13 18 base gate T tp
1 10 T tp 13 18 base gate F gate T tp 1 10 T tp 13 18 F gate T tq 1 10 T tq 13 18 base gate T tp 1 18 T tp 10 13 base
gate F gate T tp 1 18 T tp 10 13 F gate T tq 1 18 T tq 10 13 base gate T tq 1 11 T tq 13 15 base gate T tp 1 11 T tp
13 15 base gate F gate T tp 1 11 T tp 13 15 F gate T tq 1 11 T tq 13 15 base gate T tp 13 18 T tq 1 11 base gate T tp
1 11 T tq 13 18 base gate F gate T tp 1 11 T tq 13 18 F gate T tp 13 18 T tq 1 11 base gate T tq 1 11 T tq 13 19 base
gate T tp 1 11 T tp 13 19 base gate F gate T tp 1 11 T tp 13 19 F gate T tq 1 11 T tq 13 19 base gate T tq 1 13 T tq
13 19 base gate T tp 1 13 T tp 13 19 base gate F gate T tp 1 13 T tp 13 19 F gate T tq 1 13 T tq 13 19 base gate T tp
11 13 T tq 4 16 base gate T tp 4 16 T tq 11 13 base gate F gate T tp 4 16 T tq 11 13 F gate T tp 11 13 T tq 4 16 base
gate T tq 11 12 T tq 13 14 base gate T tp 11 12 T tp 13 14 base gate F gate T tp 11 12 T tp 13 14 F gate T tq 11 12 T
tq 13 14 base gate T tp 12 13 T tq 12 18 base gate F gate T tp 12 13 T tq 12 18 F gate T tp 12 18 T tq 12 13 base gate
T tq 6 18 T tq 12 20 base gate T tp 6 18 T tp 12 20 base gate F gate T tp 6 18 T tp 12 20 F gate T tq 6 18 T tq 12 20
base gate T tq 11 12 T tq 14 18 base gate T tp 11 12 T tp 14 18 base gate F gate T tp 11 12 T tp 14 18 F gate T tq 11
12 T tq 14 18 base gate T tp 11 18 T tq 12 14 base gate T tp 12 14 T tq 11 18 base gate F gate T tp 11 18 T tq 12 14 F
gate T tp 12 14 T tq 11 18 base gate T tq 0 13 T tq 11 18 base gate T tp 0 13 T tp 11 18 base gate F gate T tp 0 13 T
tp 11 18 F gate T tq 0 13 T tq 11 18 base gate T tp 13 18 T tq 0 13 base gate T tp 0 13 T tq 13 18 base gate F gate T
tp 0 13 T tq 13 18 F gate T tp 13 18 T tq 0 13 base gate T tq 7 13 T tq 17 18 base gate T tp 7 13 T tp 17 18 base gate
F gate T tp 7 13 T tp 17 18 F gate T tq 7 13 T tq 17 18 base gate T tp 7 18 T tp 13 17 base gate F gate T tp 7 18 T tp
13 17 F gate T tq 7 18 T tq 13 17 base gate T tp 10 18 T tq 8 13 base gate T tp 8 13 T tq 10 18 base gate F gate T tp
8 13 T tq 10 18 F gate T tp 10 18 T tq 8 13 base gate T tq 8 18 T tq 10 13 base gate T tp 8 18 T tp 10 13 base gate F
gate T tp 8 18 T tp 10 13 F gate T tq 8 18 T tq 10 13 base gate T tq 8 13 T tq 11 18 base gate T tp 8 13 T tp 11 18
base gate F gate T tp 8 13 T tp 11 18 F gate T tq 8 13 T tq 11 18 base gate T tq 10 13 T tq 14 18 base gate T tp 10 13
T tp 14 18 base gate F gate T tp 10 13 T tp 14 18 F gate T tq 10 13 T tq 14 18 base gate T tp 10 18 T tp 13 14 base
gate F gate T tp 10 18 T tp 13 14 F gate T tq 10 18 T tq 13 14 base gate T tq 10 13 T tq 18 20 base gate T tp 10 13 T
tp 18 20 base gate F gate T tp 10 13 T tp 18 20 F gate T tq 10 13 T tq 18 20 base gate T tp 10 18 T tp 13 20 base gate
F gate T tp 10 18 T tp 13 20 F gate T tq 10 18 T tq 13 20 base gate T tq 11 13 T tq 13 18 base gate T tp 11 13 T tp 13
18 base gate F gate T tp 11 13 T tp 13 18 F gate T tq 11 13 T tq 13 18 base gate T tp 13 18 T tq 11 13 base gate T tp
11 13 T tq 13 18 base gate F gate T tp 11 13 T tq 13 18 F gate T tp 13 18 T tq 11 13 base gate T tp 11 18 T tq 13 17
base gate T tp 13 17 T tq 11 18 base gate F gate T tp 11 18 T tq 13 17 F gate T tp 13 17 T tq 11 18 base gate T tq 11
18 T tq 13 19 base gate T tp 11 18 T tp 13 19 base gate F gate T tp 11 18 T tp 13 19 F gate T tq 11 18 T tq 13 19 base
gate T tq 11 18 T tq 13 20 base gate T tp 11 18 T tp 13 20 base gate F gate T tp 11 18 T tp 13 20 F gate T tq 11 18 T
tq 13 20 base gate T tq 13 18 T tq 13 20 base gate T tp 13 18 T tp 13 20 base gate F gate T tp 13 18 T tp 13 20 F gate
T tq 13 18 T tq 13 20 base gate T tp 18 19 T tq 13 18 base gate F gate T tp 13 18 T tq 18 19 F gate T tp 18 19 T tq 13
18 base gate T ng kv 2 11 13 T tp 8 13 base gate F gate T kv 2 11 13 T tq 8 13 F gate T ng kv 2 11 13 T tp 8 13 base
gate T kv 2 8 13 T tq 11 13 base gate T ng kv 2 8 13 T tp 11 13 base gate F gate T kv 2 8 13 T tq 11 13 F gate T ng kv
2 8 13 T tp 11 13 z0 2 0 ka 2 0 1 T ka 2 0 5 F z0 2 3 ka 2 3 3 F z0 2 10 ka 2 10 3 F z0 2 11 ka 2 11 0 T ka 2 11 1 F
ka 2 11 5 T ka 2 11 6 F z0 2 12 ka 2 12 3 T ka 2 13 3 T ka 2 13 3 F ka 2 18 4 T base gate T tp 7 10 T tp 10 20 base
gate F gate T tp 7 10 T tp 10 20 F gate T tq 7 10 T tq 10 20 base gate T tp 10 17 T tq 7 12 base gate F gate T tp 7 12
T tq 10 17 F gate T tp 10 17 T tq 7 12 base gate T tp 1 7 T tp 14 17 base gate F gate T tp 1 7 T tp 14 17 F gate T tq
1 7 T tq 14 17 base gate T tq 1 17 T tq 7 14 base gate T tp 1 17 T tp 7 14 base gate F gate T tp 1 17 T tp 7 14 F gate
T tq 1 17 T tq 7 14 base gate T tq 1 17 T tq 7 17 base gate T tp 1 17 T tp 7 17 base gate F gate T tp 1 17 T tp 7 17 F
gate T tq 1 17 T tq 7 17 base gate T tp 6 7 T tp 12 17 base gate F gate T tp 6 7 T tp 12 17 F gate T tq 6 7 T tq 12 17
base gate T tp 12 17 T tq 7 10 base gate T tp 7 10 T tq 12 17 base gate F gate T tp 7 10 T tq 12 17 F gate T tp 12 17
T tq 7 10 base gate T tp 17 19 T tq 7 17 base gate F gate T tp 7 17 T tq 17 19 F gate T tp 17 19 T tq 7 17"

/-- Names, chunk 17. -/
noncomputable def namesEIGHT17 : List W := prefix_terms% W V "
base gate T tp 1 10 T tp 8 17 base gate F gate T tp 1 10 T tp 8 17 F gate T tq 1 10 T tq 8 17 base gate T tp 12 17 T
tq 10 11 base gate T tp 10 11 T tq 12 17 base gate F gate T tp 10 11 T tq 12 17 F gate T tp 12 17 T tq 10 11 base gate
T tp 11 17 T tq 10 12 base gate F gate T tp 10 12 T tq 11 17 F gate T tp 11 17 T tq 10 12 base gate T tq 10 11 T tq 14
17 base gate T tp 10 11 T tp 14 17 base gate F gate T tp 10 11 T tp 14 17 F gate T tq 10 11 T tq 14 17 base gate T tp
10 18 T tp 17 19 base gate F gate T tp 10 18 T tp 17 19 F gate T tq 10 18 T tq 17 19 base gate T tq 10 19 T tq 17 18
base gate T tp 10 19 T tp 17 18 base gate F gate T tp 10 19 T tp 17 18 F gate T tq 10 19 T tq 17 18 base gate T kv 3
12 13 T tp 11 26 base gate F gate T kv 3 12 13 T tp 11 26 F gate T ng kv 3 12 13 T tq 11 26 base gate T kv 3 11 13 T
tp 12 26 base gate T ng kv 3 11 13 T tq 12 26 base gate F gate T kv 3 11 13 T tp 12 26 F gate T ng kv 3 11 13 T tq 12
26 base gate T ng kv 3 11 12 T tp 13 26 base gate T kv 3 11 12 T tq 13 26 base gate F gate T kv 3 11 12 T tq 13 26 F
gate T ng kv 3 11 12 T tp 13 26 base gate T kv 3 13 18 T tp 3 28 base gate F gate T kv 3 13 18 T tp 3 28 F gate T ng
kv 3 13 18 T tq 3 28 base gate T ng kv 3 3 18 T tq 13 28 base gate T kv 3 3 18 T tp 13 28 base gate F gate T kv 3 3 18
T tp 13 28 F gate T ng kv 3 3 18 T tq 13 28 base gate T kv 3 3 13 T tq 18 28 base gate T ng kv 3 3 13 T tp 18 28 base
gate F gate T kv 3 3 13 T tq 18 28 F gate T ng kv 3 3 13 T tp 18 28 ka 3 1 5 F z0 3 10 ka 3 10 2 T ka 3 10 2 F z0 3 12
z0 3 13 ka 3 13 6 T ka 3 13 6 F z0 3 17 base gate T tq 1 8 T tq 10 14 base gate T tp 1 8 T tp 10 14 base gate F gate T
tp 1 8 T tp 10 14 F gate T tq 1 8 T tq 10 14 base gate T tp 1 10 T tq 8 14 base gate T tp 8 14 T tq 1 10 base gate F
gate T tp 1 10 T tq 8 14 F gate T tp 8 14 T tq 1 10 base gate T tq 1 8 T tq 10 17 base gate T tp 1 8 T tp 10 17 base
gate F gate T tp 1 8 T tp 10 17 F gate T tq 1 8 T tq 10 17 base gate T tp 10 18 T tq 8 14 base gate T tp 8 14 T tq 10
18 base gate F gate T tp 8 14 T tq 10 18 F gate T tp 10 18 T tq 8 14 base gate T tq 8 18 T tq 10 14 base gate T tp 8
18 T tp 10 14 base gate F gate T tp 8 18 T tp 10 14 F gate T tq 8 18 T tq 10 14 base gate T tp 1 19 T tq 8 19 base
gate F gate T tp 1 19 T tq 8 19 F gate T tp 8 19 T tq 1 19 base gate T tq 8 20 T tq 13 19 base gate T tp 8 20 T tp 13
19 base gate F gate T tp 8 20 T tp 13 19 F gate T tq 8 20 T tq 13 19 base gate T ng kv 4 12 14 T tp 1 21 base gate T
kv 4 12 14 T tq 1 21 base gate F gate T kv 4 12 14 T tq 1 21 F gate T ng kv 4 12 14 T tp 1 21 base gate T kv 4 1 14 T
tp 12 21 base gate T ng kv 4 1 14 T tq 12 21 base gate F gate T kv 4 1 14 T tp 12 21 F gate T ng kv 4 1 14 T tq 12 21
base gate T ng kv 4 1 12 T tq 14 21 base gate F gate T kv 4 1 12 T tp 14 21 F gate T ng kv 4 1 12 T tq 14 21 base gate
T ng kv 4 14 18 T tp 12 21 base gate T kv 4 14 18 T tq 12 21 base gate F gate T kv 4 14 18 T tq 12 21 F gate T ng kv 4
14 18 T tp 12 21 base gate T kv 4 12 18 T tp 14 21 base gate T ng kv 4 12 18 T tq 14 21 base gate F gate T kv 4 12 18
T tp 14 21 F gate T ng kv 4 12 18 T tq 14 21 base gate T ng kv 4 12 14 T tq 18 21 base gate F gate T kv 4 12 14 T tp
18 21 F gate T ng kv 4 12 14 T tq 18 21 z0 4 1 rh 4 1 5 T rh 4 1 14 T ka 4 1 1 T ka 4 1 5 F base gate T tq 0 11 T tq
11 13 base gate T tp 0 11 T tp 11 13 base gate F gate T tp 0 11 T tp 11 13 F gate T tq 0 11 T tq 11 13 base gate T tp
11 13 T tq 0 11 base gate T tp 0 11 T tq 11 13 base gate F gate T tp 0 11 T tq 11 13 F gate T tp 11 13 T tq 0 11 base
gate T tp 0 11 T tp 13 14 base gate F gate T tp 0 11 T tp 13 14 F gate T tq 0 11 T tq 13 14 base gate T tq 0 13 T tq
11 14 base gate T tp 0 13 T tp 11 14 base gate F gate T tp 0 13 T tp 11 14 F gate T tq 0 13 T tq 11 14 base gate T tp
13 18 T tq 0 11 base gate T tp 0 11 T tq 13 18 base gate F gate T tp 0 11 T tq 13 18 F gate T tp 13 18 T tq 0 11 base
gate T tq 3 11 T tq 11 13 base gate T tp 3 11 T tp 11 13 base gate F gate T tp 3 11 T tp 11 13 F gate T tq 3 11 T tq
11 13 base gate T tp 3 13 T tq 11 13 base gate T tp 11 13 T tq 3 13 base gate F gate T tp 3 13 T tq 11 13 F gate T tp
11 13 T tq 3 13 base gate T tq 3 11 T tq 13 20 base gate T tp 3 11 T tp 13 20 base gate F gate T tp 3 11 T tp 13 20 F
gate T tq 3 11 T tq 13 20 base gate T tp 3 13 T tp 11 20 base gate F gate T tp 3 13 T tp 11 20 F gate T tq 3 13 T tq
11 20 base gate T tp 4 13 T tq 11 16 base gate F gate T tp 4 13 T tq 11 16 F gate T tp 11 16 T tq 4 13 base gate T tq
5 11 T tq 11 13 base gate T tp 5 11 T tp 11 13 base gate F gate T tp 5 11 T tp 11 13 F gate T tq 5 11 T tq 11 13 base
gate T tq 7 13 T tq 11 13 base gate T tp 7 13 T tp 11 13 base gate F gate T tp 7 13 T tp 11 13 F gate T tq 7 13 T tq
11 13 base gate T tp 7 13 T tq 11 13 base gate T tp 11 13 T tq 7 13 base gate F gate T tp 7 13 T tq 11 13 F gate T tp
11 13 T tq 7 13 base gate T tq 8 11 T tq 11 13 base gate T tp 8 11 T tp 11 13 base gate F gate T tp 8 11 T tp 11 13 F
gate T tq 8 11 T tq 11 13 base gate T tq 8 11 T tq 13 18 base gate F gate T tp 8 11 T tp 13 18 F gate T tq 8 11 T tq
13 18 base gate T tq 8 11 T tq 13 20 base gate T tp 8 11 T tp 13 20 base gate F gate T tp 8 11 T tp 13 20 F gate T tq
8 11 T tq 13 20 base gate T tp 8 13 T tp 11 20 base gate F gate T tp 8 13 T tp 11 20 F gate T tq 8 13 T tq 11 20 base
gate T tq 9 11 T tq 11 13 base gate T tp 9 11 T tp 11 13 base gate F gate T tp 9 11 T tp 11 13 F gate T tq 9 11 T tq
11 13 base gate T tq 10 11 T tq 11 13 base gate T tp 10 11 T tp 11 13 base gate F gate T tp 10 11 T tp 11 13 F gate T
tq 10 11 T tq 11 13 base gate F tp 11 13 F tq 11 13 base gate T tq 11 13 T tq 11 15 base gate T tp 11 13 T tp 11 15
base gate F gate T tp 11 13 T tp 11 15 F gate T tq 11 13 T tq 11 15 base gate T tq 11 13 T tq 11 17 base gate T tp 11
13 T tp 11 17 base gate F gate T tp 11 13 T tp 11 17 F gate T tq 11 13 T tq 11 17 base gate T tq 11 13 T tq 11 18 base
gate T tp 11 13 T tp 11 18 base gate F gate T tp 11 13 T tp 11 18 F gate T tq 11 13 T tq 11 18 base gate T tp 11 13 T
tq 11 20 base gate T tp 11 20 T tq 11 13 base gate F gate T tp 11 13 T tq 11 20 F gate T tp 11 20 T tq 11 13 base gate
T tp 11 14 T tp 12 13 base gate F gate T tp 11 14 T tp 12 13 F gate T tq 11 14 T tq 12 13 base gate T tq 11 13 T tq 13
14 base gate T tp 11 13 T tp 13 14 base gate F gate T tp 11 13 T tp 13 14 F gate T tq 11 13 T tq 13 14 base gate T tp
13 15 T tq 11 13 base gate T tp 11 13 T tq 13 15 base gate F gate T tp 11 13 T tq 13 15 F gate T tp 13 15 T tq 11 13
base gate T tp 13 17 T tq 11 13 base gate T tp 11 13 T tq 13 17 base gate F gate T tp 11 13 T tq 13 17 F gate T tp 13
17 T tq 11 13 base gate T tq 11 17 T tq 13 18 base gate T tp 11 17 T tp 13 18 base gate F gate T tp 11 17 T tp 13 18 F
gate T tq 11 17 T tq 13 18 base gate T tp 11 19 T tp 13 18 base gate F gate T tp 11 19 T tp 13 18 F gate T tq 11 19 T
tq 13 18 base gate T tp 11 20 T tp 13 18 base gate F gate T tp 11 20 T tp 13 18 F gate T tq 11 20 T tq 13 18 base gate
T tp 11 14 T tp 13 14 base gate F gate T tp 11 14 T tp 13 14 F gate T tq 11 14 T tq 13 14 base gate T tp 4 16 T tq 11
16 base gate F gate T tp 4 16 T tq 11 16 F gate T tp 11 16 T tq 4 16 base gate T tp 7 16 T tq 11 16 base gate T tp 11
16 T tq 7 16 base gate F gate T tp 7 16 T tq 11 16 F gate T tp 11 16 T tq 7 16 base gate T tp 10 16 T tq 11 16 base
gate F gate T tp 10 16 T tq 11 16 F gate T tp 11 16 T tq 10 16 base gate T tp 13 16 T tq 11 16 base gate F gate T tp
11 16 T tq 13 16 F gate T tp 13 16 T tq 11 16 base gate T tp 16 17 T tq 11 16 base gate F gate T tp 11 16 T tq 16 17 F
gate T tp 16 17 T tq 11 16 base gate T tq 11 16 T tq 16 18 base gate T tp 11 16 T tp 16 18 base gate F gate T tp 11 16
T tp 16 18 F gate T tq 11 16 T tq 16 18 base gate T tp 1 11 T tp 5 17 base gate F gate T tp 1 11 T tp 5 17 F gate T tq
1 11 T tq 5 17 base gate T tp 15 17 T tq 1 11 base gate T tp 1 11 T tq 15 17 base gate F gate T tp 1 11 T tq 15 17 F
gate T tp 15 17 T tq 1 11 base gate T tp 8 17 T tq 11 17 base gate T tp 11 17 T tq 8 17 base gate F gate T tp 8 17 T
tq 11 17 F gate T tp 11 17 T tq 8 17 base gate T tp 10 17 T tp 11 14 base gate F gate T tp 10 17 T tp 11 14 F gate T
tq 10 17 T tq 11 14 base gate T tp 13 16 T tq 2 16 base gate F gate T tp 2 16 T tq 13 16 F gate T tp 13 16 T tq 2 16
base gate T tq 7 16 T tq 13 16 base gate T tp 7 16 T tp 13 16 base gate F gate T tp 7 16 T tp 13 16 F gate T tq 7 16 T
tq 13 16 base gate T tp 16 18 T tq 13 16 base gate T tp 13 16 T tq 16 18 base gate F gate T tp 13 16 T tq 16 18 F gate
T tp 16 18 T tq 13 16 base gate T tp 7 13 T tq 8 20 base gate F gate T tp 7 13 T tq 8 20 F gate T tp 8 20 T tq 7 13"

/-- Names, chunk 18. -/
noncomputable def namesEIGHT18 : List W := prefix_terms% W V "
base gate T tp 7 20 T tq 8 13 base gate T tp 8 13 T tq 7 20 base gate F gate T tp 7 20 T tq 8 13 F gate T tp 8 13 T tq
7 20 z0 5 8 z0 5 11 rh 5 11 0 T rh 5 11 7 T rh 5 11 7 F ka 5 11 1 F ka 5 11 2 T z0 5 13 rh 5 13 3 T rh 5 13 18 T ka 5
13 0 T z0 5 14 ka 5 14 1 T z0 5 16 rh 5 16 9 T rh 5 16 15 T z0 5 18 ka 5 18 0 T ka 5 18 1 T ka 5 18 1 F z0 5 20 base
gate T tq 11 18 T tq 19 20 base gate T tp 11 18 T tp 19 20 base gate F gate T tp 11 18 T tp 19 20 F gate T tq 11 18 T
tq 19 20 base gate T tq 18 19 T tq 18 20 base gate T tp 18 19 T tp 18 20 base gate F gate T tp 18 19 T tp 18 20 F gate
T tq 18 19 T tq 18 20 base gate T tp 3 20 T tq 18 20 base gate T tp 18 20 T tq 3 20 base gate F gate T tp 3 20 T tq 18
20 F gate T tp 18 20 T tq 3 20 base gate T tq 6 20 T tq 12 18 base gate F gate T tp 6 20 T tp 12 18 F gate T tq 6 20 T
tq 12 18 base gate T tp 11 20 T tp 18 19 base gate F gate T tp 11 20 T tp 18 19 F gate T tq 11 20 T tq 18 19 base gate
T tp 1 19 T tp 19 20 base gate F gate T tp 1 19 T tp 19 20 F gate T tq 1 19 T tq 19 20 base gate T tp 13 20 T tq 8 19
base gate T tp 8 19 T tq 13 20 base gate F gate T tp 8 19 T tq 13 20 F gate T tp 13 20 T tq 8 19 z0 6 6 ka 6 18 5 F z0
6 19 ka 6 19 0 T ka 6 19 0 F wgate F base ng kv 0 1 2 F wgate T base gate F kv 0 1 2 F ng kv 0 1 2 T rh 0 1 2 T wgate
F base ng kv 0 1 11 F wgate T base gate F kv 0 1 11 F ng kv 0 1 11 T rh 0 1 11 T wgate F base ng kv 0 1 14 F wgate T
base gate F kv 0 1 14 F ng kv 0 1 14 T rh 0 1 14 T wgate F base ng kv 0 1 17 F wgate T base gate F kv 0 1 17 F ng kv 0
1 17 T rh 0 1 17 T wgate F base tp 0 1 F wgate T base gate F tp 0 1 F tq 0 1 T ka 0 1 1 F wgate T base gate F tp 0 1 F
tq 0 1 T ka 0 1 1 T wgate F base tq 0 1 F wgate T base gate F tp 0 1 F tq 0 1 T ka 0 1 1 T wgate F base tp 1 7 F wgate
T base gate F tp 1 7 F tq 1 7 T ka 0 1 3 F wgate F base tq 1 21 F wgate T base gate F tp 1 21 F tq 1 21 T ka 0 1 4 F
wgate F base tp 1 11 F wgate T base gate F tp 1 11 F tq 1 11 T ka 0 1 5 T wgate F base tp 1 22 F wgate T base gate F
tp 1 22 F tq 1 22 T ka 0 1 6 T qv 1 1 3 19 T qv 1 1 1 19 F qv 1 1 11 19 F qv 1 1 17 19 T tfail 0 1 0 [ 0 2 3 6 4 ] ty
0 1 0 2 6 0 3 ty 0 1 0 2 4 0 3 ty 0 1 0 2 4 0 6 ty 0 1 0 0 6 3 4 ty 0 1 0 3 4 0 6 ty 0 1 0 2 6 3 4 ty 0 1 0 3 4 2 6
wgate F base ng kv 0 1 2 F wgate T base gate F kv 0 1 2 F ng kv 0 1 2 T rh 0 1 2 F wgate F base ng kv 0 1 11 F wgate T
base gate F kv 0 1 11 F ng kv 0 1 11 T rh 0 1 11 F wgate F base kv 0 1 15 F wgate T base gate F kv 0 1 15 F ng kv 0 1
15 T rh 0 1 15 T wgate F base ng kv 0 1 17 F wgate T base gate F kv 0 1 17 F ng kv 0 1 17 T rh 0 1 17 F wgate F base
tp 0 1 F wgate T base gate F tp 0 1 F tq 0 1 T ka 0 1 1 T wgate F base tp 1 7 F wgate T base gate F tp 1 7 F tq 1 7 T
ka 0 1 3 T wgate F base tq 1 21 F wgate T base gate F tp 1 21 F tq 1 21 T ka 0 1 4 T wgate F base tp 1 11 F wgate T
base gate F tp 1 11 F tq 1 11 T ka 0 1 5 F wgate F base tp 1 22 F wgate T base gate F tp 1 22 F tq 1 22 T ka 0 1 6 F
wgate F wgate F base ng kv 0 1 11 F wgate T base gate F kv 0 1 11 F ng kv 0 1 11 T rh 0 1 11 F T qv 1 1 11 19 F wgate
F wgate F wgate F base kv 0 1 11 F wgate T base gate F kv 0 1 11 F ng kv 0 1 11 T rh 0 1 11 T T qv 1 1 11 19 T F wgate
F wgate F base ng kv 0 1 11 F wgate T base gate F kv 0 1 11 F ng kv 0 1 11 T rh 0 1 11 F T qv 1 1 11 19 F wgate F
wgate F base ng kv 0 1 2 F wgate T base gate F kv 0 1 2 F ng kv 0 1 2 T rh 0 1 2 F T qv 1 1 1 19 F wgate F wgate F
wgate F base kv 0 1 2 F wgate T base gate F kv 0 1 2 F ng kv 0 1 2 T rh 0 1 2 T T qv 1 1 1 19 T F wgate F wgate F base
ng kv 0 1 2 F wgate T base gate F kv 0 1 2 F ng kv 0 1 2 T rh 0 1 2 F T qv 1 1 1 19 F wgate F wgate F base ng kv 0 1
11 F wgate T base gate F kv 0 1 11 F ng kv 0 1 11 T rh 0 1 11 F T qv 1 1 1 19 F wgate F wgate F wgate F base kv 0 1 11
F wgate T base gate F kv 0 1 11 F ng kv 0 1 11 T rh 0 1 11 T T qv 1 1 1 19 T F wgate F wgate F base ng kv 0 1 11 F
wgate T base gate F kv 0 1 11 F ng kv 0 1 11 T rh 0 1 11 F T qv 1 1 1 19 F wgate F wgate F base kv 0 1 15 F wgate T
base gate F kv 0 1 15 F ng kv 0 1 15 T rh 0 1 15 T T qv 1 1 3 19 T wgate F wgate F wgate F base kv 0 1 15 F wgate T
base gate F kv 0 1 15 F ng kv 0 1 15 T rh 0 1 15 T T qv 1 1 3 19 T F wgate F wgate F base ng kv 0 1 15 F wgate T base
gate F kv 0 1 15 F ng kv 0 1 15 T rh 0 1 15 F T qv 1 1 3 19 F wgate F wgate F base ng kv 0 1 2 F wgate T base gate F
kv 0 1 2 F ng kv 0 1 2 T rh 0 1 2 F T qv 1 1 3 19 T wgate F wgate F wgate F base kv 0 1 2 F wgate T base gate F kv 0 1
2 F ng kv 0 1 2 T rh 0 1 2 T T qv 1 1 3 19 F F wgate F wgate F base ng kv 0 1 2 F wgate T base gate F kv 0 1 2 F ng kv
0 1 2 T rh 0 1 2 F T qv 1 1 3 19 T wgate F wgate F base ng kv 0 1 17 F wgate T base gate F kv 0 1 17 F ng kv 0 1 17 T
rh 0 1 17 F T qv 1 1 17 19 T wgate F wgate F wgate F base kv 0 1 17 F wgate T base gate F kv 0 1 17 F ng kv 0 1 17 T
rh 0 1 17 T T qv 1 1 17 19 F F wgate F wgate F base ng kv 0 1 17 F wgate T base gate F kv 0 1 17 F ng kv 0 1 17 T rh 0
1 17 F T qv 1 1 17 19 T sf 1 0 1 1 [ 0 2 3 6 4 ] wgate F base kv 0 0 2 F wgate T base gate F kv 0 0 2 F ng kv 0 0 2 T
rh 0 2 0 T wgate F base kv 0 2 3 F wgate T base gate F kv 0 2 3 F ng kv 0 2 3 T rh 0 2 3 F wgate F base kv 0 2 4 F
wgate T base gate F kv 0 2 4 F ng kv 0 2 4 T rh 0 2 4 F base gate F kv 0 2 5 F ng kv 0 2 5 wgate T base gate F kv 0 2
5 F ng kv 0 2 5 T rh 0 2 5 T wgate F base ng kv 0 2 5 F wgate T base gate F kv 0 2 5 F ng kv 0 2 5 T rh 0 2 5 T wgate
F base tp 0 2 F wgate T base gate F tp 0 2 F tq 0 2 T ka 0 2 1 F wgate F base tp 1 2 F wgate T base gate F tp 1 2 F tq
1 2 T ka 0 2 2 T wgate F base tp 2 7 F wgate T base gate F tp 2 7 F tq 2 7 T ka 0 2 3 F wgate F base tq 2 21 F wgate T
base gate F tp 2 21 F tq 2 21 T ka 0 2 4 F wgate F base tp 2 11 F wgate T base gate F tp 2 11 F tq 2 11 T ka 0 2 5 T
wgate F base tq 2 22 F wgate T base gate F tp 2 22 F tq 2 22 T ka 0 2 6 F qv 1 2 17 20 T qv 1 2 0 20 T qv 1 2 7 20 T
wgate F wgate F base ng kv 0 2 5 F wgate T base gate F kv 0 2 5 F ng kv 0 2 5 T rh 0 2 5 T T qv 1 2 17 20 T wgate F
wgate F wgate F base kv 0 2 5 F wgate T base gate F kv 0 2 5 F ng kv 0 2 5 T rh 0 2 5 F T qv 1 2 17 20 F F wgate F
wgate F base ng kv 0 2 5 F wgate T base gate F kv 0 2 5 F ng kv 0 2 5 T rh 0 2 5 T T qv 1 2 17 20 T wgate F wgate F
base kv 0 0 2 F wgate T base gate F kv 0 0 2 F ng kv 0 0 2 T rh 0 2 0 T T qv 1 2 0 20 T wgate F wgate F wgate F base
kv 0 0 2 F wgate T base gate F kv 0 0 2 F ng kv 0 0 2 T rh 0 2 0 T T qv 1 2 0 20 T F wgate F wgate F base ng kv 0 0 2
F wgate T base gate F kv 0 0 2 F ng kv 0 0 2 T rh 0 2 0 F T qv 1 2 0 20 F wgate F wgate F base kv 0 0 2 F wgate T base
gate F kv 0 0 2 F ng kv 0 0 2 T rh 0 2 0 T T qv 1 2 7 20 T wgate F wgate F wgate F base kv 0 0 2 F wgate T base gate F
kv 0 0 2 F ng kv 0 0 2 T rh 0 2 0 T T qv 1 2 7 20 T F wgate F wgate F base ng kv 0 0 2 F wgate T base gate F kv 0 0 2
F ng kv 0 0 2 T rh 0 2 0 F T qv 1 2 7 20 F qv 1 2 3 20 T wgate F wgate F base kv 0 2 3 F wgate T base gate F kv 0 2 3
F ng kv 0 2 3 T rh 0 2 3 F T qv 1 2 3 20 T wgate F wgate F wgate F base kv 0 2 3 F wgate T base gate F kv 0 2 3 F ng
kv 0 2 3 T rh 0 2 3 F T qv 1 2 3 20 T F wgate F wgate F base ng kv 0 2 3 F wgate T base gate F kv 0 2 3 F ng kv 0 2 3
T rh 0 2 3 T T qv 1 2 3 20 F qv 1 2 18 20 T wgate F wgate F base kv 0 2 4 F wgate T base gate F kv 0 2 4 F ng kv 0 2 4
T rh 0 2 4 F T qv 1 2 18 20 T wgate F wgate F wgate F base kv 0 2 4 F wgate T base gate F kv 0 2 4 F ng kv 0 2 4 T rh
0 2 4 F T qv 1 2 18 20 T F wgate F wgate F base ng kv 0 2 4 F wgate T base gate F kv 0 2 4 F ng kv 0 2 4 T rh 0 2 4 T
T qv 1 2 18 20 F wgate F wgate F base kv 0 2 3 F wgate T base gate F kv 0 2 3 F ng kv 0 2 3 T rh 0 2 3 F T qv 1 2 18
20 T wgate F wgate F wgate F base kv 0 2 3 F wgate T base gate F kv 0 2 3 F ng kv 0 2 3 T rh 0 2 3 F T qv 1 2 18 20 T
F wgate F wgate F base ng kv 0 2 3 F wgate T base gate F kv 0 2 3 F ng kv 0 2 3 T rh 0 2 3 T T qv 1 2 18 20 F sf 1 0 2
0 [ 0 1 3 6 5 4 ] base gate F tp 3 11 F tq 3 11 base gate F kv 0 7 17 F ng kv 0 7 17 wgate T base gate F kv 0 7 17 F
ng kv 0 7 17 T rh 0 7 17 T base gate F tp 7 21 F tq 7 21 wgate T base gate F tp 7 21 F tq 7 21 T ka 0 7 4 T wgate T
base gate F tp 7 11 F tq 7 11 T ka 0 7 5 F wgate F base kv 0 7 17 F wgate T base gate F kv 0 7 17 F ng kv 0 7 17 T rh
0 7 17 T wgate F base tq 0 7 F wgate T base gate F tp 0 7 F tq 0 7 T ka 0 7 1 F wgate F base tp 1 7 F wgate T base
gate F tp 1 7 F tq 1 7 T ka 0 7 2 F wgate F base tq 7 21 F wgate T base gate F tp 7 21 F tq 7 21 T ka 0 7 4 T wgate F
base tp 7 11 F wgate T base gate F tp 7 11 F tq 7 11 T ka 0 7 5 F wgate F base tp 7 22 F wgate T base gate F tp 7 22 F
tq 7 22 T ka 0 7 6 F tfail 0 7 1 [ 1 3 6 4 ] ty 0 7 1 1 6 3 4 base gate F tp 1 8 F tq 1 8 wgate F base ng kv 0 0 11 F
wgate T base gate F kv 0 0 11 F ng kv 0 0 11 T rh 0 11 0 F wgate F base ng kv 0 2 11 F wgate T base gate F kv 0 2 11 F
ng kv 0 2 11 T rh 0 11 2 F wgate F base ng kv 0 4 11 F wgate T base gate F kv 0 4 11 F ng kv 0 4 11 T rh 0 11 4 F
wgate F base ng kv 0 5 11 F wgate T base gate F kv 0 5 11 F ng kv 0 5 11 T rh 0 11 5 F wgate F base ng kv 0 7 11 F
wgate T base gate F kv 0 7 11 F ng kv 0 7 11 T rh 0 11 7 F wgate F base ng kv 0 9 11 F wgate T base gate F kv 0 9 11 F
ng kv 0 9 11 T rh 0 11 9 F wgate F base ng kv 0 10 11 F wgate T base gate F kv 0 10 11 F ng kv 0 10 11 T rh 0 11 10 F
base gate F kv 0 11 13 F ng kv 0 11 13 wgate T base gate F kv 0 11 13 F ng kv 0 11 13 T rh 0 11 13 T wgate F base ng
kv 0 11 15 F wgate T base gate F kv 0 11 15 F ng kv 0 11 15 T rh 0 11 15 T base gate F kv 0 11 17 F ng kv 0 11 17
wgate T base gate F kv 0 11 17 F ng kv 0 11 17 T rh 0 11 17 F wgate F base kv 0 11 17 F wgate T base gate F kv 0 11 17
F ng kv 0 11 17 T rh 0 11 17 F wgate F base kv 0 11 18 F wgate T base gate F kv 0 11 18 F ng kv 0 11 18 T rh 0 11 18 F
wgate F base kv 0 11 19 F wgate T base gate F kv 0 11 19 F ng kv 0 11 19 T rh 0 11 19 F base gate F kv 0 11 20 F ng kv
0 11 20 wgate T base gate F kv 0 11 20 F ng kv 0 11 20 T rh 0 11 20 T wgate F base tp 0 11 F wgate T base gate F tp 0
11 F tq 0 11 T ka 0 11 1 F wgate T base gate F tp 1 11 F tq 1 11 T ka 0 11 2 T wgate F base tp 1 11 F wgate T base
gate F tp 1 11 F tq 1 11 T ka 0 11 2 T wgate T base gate F tp 7 11 F tq 7 11 T ka 0 11 3 F wgate F base tp 7 11 F
wgate T base gate F tp 7 11 F tq 7 11 T ka 0 11 3 F wgate F base tq 11 21 F wgate T base gate F tp 11 21 F tq 11 21 T
ka 0 11 4 F wgate T base gate F tp 11 22 F tq 11 22 T ka 0 11 6 F wgate F base tq 11 22 F wgate T base gate F tp 11 22
F tq 11 22 T ka 0 11 6 F wgate T base gate F tp 11 22 F tq 11 22 T ka 0 11 6 T wgate F base tp 11 22 F wgate T base
gate F tp 11 22 F tq 11 22 T ka 0 11 6 T tfail 0 11 0 [ 0 1 3 6 5 4 ] ty 0 11 0 0 3 1 6 ty 0 11 0 1 6 0 3 ty 0 11 0 0
3 1 5 ty 0 11 0 1 5 0 3 ty 0 11 0 0 3 1 4 ty 0 11 0 1 4 0 3 ty 0 11 0 0 6 1 5 ty 0 11 0 1 5 0 6 ty 0 11 0 0 6 1 4 ty 0
11 0 1 4 0 6 ty 0 11 0 0 5 1 4 ty 0 11 0 1 4 0 5 ty 0 11 0 0 6 3 5 ty 0 11 0 3 5 0 6 ty 0 11 0 0 6 3 4 ty 0 11 0 3 4 0
6 ty 0 11 0 0 5 3 4 ty 0 11 0 3 4 0 5 ty 0 11 0 0 5 6 4 ty 0 11 0 6 4 0 5 ty 0 11 0 1 6 3 5 ty 0 11 0 3 5 1 6 ty 0 11
0 1 6 3 4 ty 0 11 0 3 4 1 6 ty 0 11 0 1 5 3 4 ty 0 11 0 3 4 1 5 ty 0 11 0 1 5 6 4 ty 0 11 0 6 4 1 5 ty 0 11 0 3 5 6 4
ty 0 11 0 6 4 3 5 wgate F base ng kv 0 1 11 F wgate T base gate F kv 0 1 11 F ng kv 0 1 11 T rh 0 11 1 T wgate F base
ng kv 0 4 11 F wgate T base gate F kv 0 4 11 F ng kv 0 4 11 T rh 0 11 4 T wgate F base ng kv 0 6 11 F wgate T base
gate F kv 0 6 11 F ng kv 0 6 11 T rh 0 11 6 T wgate F base ng kv 0 9 11 F wgate T base gate F kv 0 9 11 F ng kv 0 9 11
T rh 0 11 9 T wgate F base ng kv 0 10 11 F wgate T base gate F kv 0 10 11 F ng kv 0 10 11 T rh 0 11 10 T"

/-- Names, chunk 19. -/
noncomputable def namesEIGHT19 : List W := prefix_terms% W V "
wgate F base kv 0 11 13 F wgate T base gate F kv 0 11 13 F ng kv 0 11 13 T rh 0 11 13 T wgate F base kv 0 11 20 F
wgate T base gate F kv 0 11 20 F ng kv 0 11 20 T rh 0 11 20 T wgate F base tp 0 11 F wgate T base gate F tp 0 11 F tq
0 11 T ka 0 11 1 T wgate F base tq 1 11 F wgate T base gate F tp 1 11 F tq 1 11 T ka 0 11 2 T wgate F base tp 7 11 F
wgate T base gate F tp 7 11 F tq 7 11 T ka 0 11 3 T wgate F base tq 7 11 F wgate T base gate F tp 7 11 F tq 7 11 T ka
0 11 3 F wgate F base tq 11 21 F wgate T base gate F tp 11 21 F tq 11 21 T ka 0 11 4 T wgate F base tq 11 22 F wgate T
base gate F tp 11 22 F tq 11 22 T ka 0 11 6 T tfail 0 11 1 [ 2 3 6 5 ] ty 0 11 1 2 6 3 5 tfail 0 11 1 [ 0 1 6 5 2 ] ty
0 11 1 0 6 1 5 ty 0 11 1 1 5 0 6 ty 0 11 1 0 6 1 2 ty 0 11 1 1 2 0 6 ty 0 11 1 0 5 1 2 ty 0 11 1 1 2 0 5 ty 0 11 1 0 5
6 2 ty 0 11 1 6 2 0 5 ty 0 11 1 1 5 6 2 ty 0 11 1 6 2 1 5 base gate F tp 0 13 F tq 0 13 base gate F kv 0 15 19 F ng kv
0 15 19 wgate T base gate F kv 0 15 19 F ng kv 0 15 19 T rh 0 15 19 F wgate F base ng kv 0 0 15 F wgate T base gate F
kv 0 0 15 F ng kv 0 0 15 T rh 0 15 0 T wgate F base kv 0 3 15 F wgate T base gate F kv 0 3 15 F ng kv 0 3 15 T rh 0 15
3 F wgate F base kv 0 5 15 F wgate T base gate F kv 0 5 15 F ng kv 0 5 15 T rh 0 15 5 F wgate F base kv 0 8 15 F wgate
T base gate F kv 0 8 15 F ng kv 0 8 15 T rh 0 15 8 F wgate F base ng kv 0 15 19 F wgate T base gate F kv 0 15 19 F ng
kv 0 15 19 T rh 0 15 19 F wgate F base tq 0 15 F wgate T base gate F tp 0 15 F tq 0 15 T ka 0 15 1 F wgate F base tq 1
15 F wgate T base gate F tp 1 15 F tq 1 15 T ka 0 15 2 T wgate F base tq 7 15 F wgate T base gate F tp 7 15 F tq 7 15
T ka 0 15 3 F wgate F base tp 15 21 F wgate T base gate F tp 15 21 F tq 15 21 T ka 0 15 4 F wgate F base tq 11 15 F
wgate T base gate F tp 11 15 F tq 11 15 T ka 0 15 5 T wgate F base tq 15 22 F wgate T base gate F tp 15 22 F tq 15 22
T ka 0 15 6 T tfail 0 15 1 [ 0 1 3 6 4 ] ty 0 15 1 0 3 1 6 ty 0 15 1 1 6 0 3 ty 0 15 1 0 3 1 4 ty 0 15 1 0 6 1 4 ty 0
15 1 1 4 0 6 ty 0 15 1 0 6 3 4 ty 0 15 1 3 4 0 6 ty 0 15 1 1 6 3 4 ty 0 15 1 3 4 1 6 wgate F base ng kv 0 1 17 F wgate
T base gate F kv 0 1 17 F ng kv 0 1 17 T rh 0 17 1 F wgate F base kv 0 15 17 F wgate T base gate F kv 0 15 17 F ng kv
0 15 17 T rh 0 17 15 T wgate F base kv 0 17 19 F wgate T base gate F kv 0 17 19 F ng kv 0 17 19 T rh 0 17 19 F wgate F
base tp 0 17 F wgate T base gate F tp 0 17 F tq 0 17 T ka 0 17 1 F base gate F tp 1 17 F tq 1 17 wgate T base gate F
tp 1 17 F tq 1 17 T ka 0 17 2 T wgate F base tp 1 17 F wgate T base gate F tp 1 17 F tq 1 17 T ka 0 17 2 T wgate F
base tp 7 17 F wgate T base gate F tp 7 17 F tq 7 17 T ka 0 17 3 F wgate F base tq 17 21 F wgate T base gate F tp 17
21 F tq 17 21 T ka 0 17 4 F wgate F base tp 11 17 F wgate T base gate F tp 11 17 F tq 11 17 T ka 0 17 5 T wgate T base
gate F tp 17 22 F tq 17 22 T ka 0 17 6 F wgate F base tq 17 22 F wgate T base gate F tp 17 22 F tq 17 22 T ka 0 17 6 F
wgate F base tp 17 22 F wgate T base gate F tp 17 22 F tq 17 22 T ka 0 17 6 T tfail 0 17 0 [ 0 2 3 6 4 ] ty 0 17 0 2 6
0 3 ty 0 17 0 0 3 2 4 ty 0 17 0 2 4 0 3 ty 0 17 0 0 6 2 4 ty 0 17 0 2 4 0 6 ty 0 17 0 0 6 3 4 ty 0 17 0 2 6 3 4 base
gate F tp 0 18 F tq 0 18 base gate F tp 11 18 F tq 11 18 wgate F base ng kv 1 0 5 F wgate T base gate F kv 1 0 5 F ng
kv 1 0 5 T rh 1 0 5 T wgate F base ng kv 1 0 10 F wgate T base gate F kv 1 0 10 F ng kv 1 0 10 T rh 1 0 10 T wgate F
base ng kv 1 0 13 F wgate T base gate F kv 1 0 13 F ng kv 1 0 13 T rh 1 0 13 T wgate F base tp 0 3 F wgate T base gate
F tp 0 3 F tq 0 3 T ka 1 0 2 F wgate F base tp 0 23 F wgate T base gate F tp 0 23 F tq 0 23 T ka 1 0 3 T wgate F base
tq 0 8 F wgate T base gate F tp 0 8 F tq 0 8 T ka 1 0 4 F wgate F base tp 0 24 F wgate T base gate F tp 0 24 F tq 0 24
T ka 1 0 5 T wgate F base tq 0 25 F wgate T base gate F tp 0 25 F tq 0 25 T ka 1 0 6 F tfail 1 0 0 [ 0 1 6 5 2 ] ty 1
0 0 1 5 0 6 ty 1 0 0 1 2 0 6 ty 1 0 0 1 2 0 5 ty 1 0 0 0 5 6 2 ty 1 0 0 6 2 0 5 ty 1 0 0 1 5 6 2 ty 1 0 0 6 2 1 5
wgate F base kv 1 3 5 F wgate T base gate F kv 1 3 5 F ng kv 1 3 5 T rh 1 3 5 T wgate F base kv 1 3 11 F wgate T base
gate F kv 1 3 11 F ng kv 1 3 11 T rh 1 3 11 T wgate F base kv 1 3 19 F wgate T base gate F kv 1 3 19 F ng kv 1 3 19 T
rh 1 3 19 T wgate F base tp 0 3 F wgate T base gate F tp 0 3 F tq 0 3 T ka 1 3 0 F wgate F base tp 3 23 F wgate T base
gate F tp 3 23 F tq 3 23 T ka 1 3 3 F wgate F base tp 3 8 F wgate T base gate F tp 3 8 F tq 3 8 T ka 1 3 4 F wgate F
base tq 3 24 F wgate T base gate F tp 3 24 F tq 3 24 T ka 1 3 5 T wgate F base tq 3 25 F wgate T base gate F tp 3 25 F
tq 3 25 T ka 1 3 6 T tfail 1 3 1 [ 0 2 3 6 4 ] ty 1 3 1 0 3 2 6 ty 1 3 1 2 6 0 3 ty 1 3 1 0 3 2 4 ty 1 3 1 0 6 2 4 ty
1 3 1 0 6 3 4 ty 1 3 1 2 6 3 4 ty 1 3 1 3 4 2 6 wgate F base ng kv 1 8 9 F wgate T base gate F kv 1 8 9 F ng kv 1 8 9
T rh 1 8 9 T wgate F base kv 1 8 11 F wgate T base gate F kv 1 8 11 F ng kv 1 8 11 T rh 1 8 11 F wgate F base ng kv 1
8 18 F wgate T base gate F kv 1 8 18 F ng kv 1 8 18 T rh 1 8 18 T wgate F base tq 0 8 F wgate T base gate F tp 0 8 F
tq 0 8 T ka 1 8 0 F wgate F base tp 3 8 F wgate T base gate F tp 3 8 F tq 3 8 T ka 1 8 2 F wgate F base tp 8 23 F
wgate T base gate F tp 8 23 F tq 8 23 T ka 1 8 3 T wgate T base gate F tp 8 24 F tq 8 24 T ka 1 8 5 F wgate F base tq
8 24 F wgate T base gate F tp 8 24 F tq 8 24 T ka 1 8 5 F wgate T base gate F tp 8 24 F tq 8 24 T ka 1 8 5 T wgate F
base tp 8 24 F wgate T base gate F tp 8 24 F tq 8 24 T ka 1 8 5 T wgate F base tp 8 25 F wgate T base gate F tp 8 25 F
tq 8 25 T ka 1 8 6 T tfail 1 8 0 [ 1 3 2 5 4 ] ty 1 8 0 1 2 3 5 ty 1 8 0 3 5 1 2 ty 1 8 0 3 4 1 2 ty 1 8 0 3 4 1 5 ty
1 8 0 2 4 1 5 ty 1 8 0 3 5 2 4 ty 1 8 0 2 4 3 5 qv 1 43 10 17 F qv 1 45 1 11 T wgate F base kv 1 5 14 F wgate T base
gate F kv 1 5 14 F ng kv 1 5 14 T rh 1 14 5 T wgate F base ng kv 1 14 17 F wgate T base gate F kv 1 14 17 F ng kv 1 14
17 T rh 1 14 17 T wgate F base kv 1 14 19 F wgate T base gate F kv 1 14 19 F ng kv 1 14 19 T rh 1 14 19 F wgate F base
tp 0 14 F wgate T base gate F tp 0 14 F tq 0 14 T ka 1 14 0 T wgate F base tp 3 14 F wgate T base gate F tp 3 14 F tq
3 14 T ka 1 14 2 F wgate F base tp 14 23 F wgate T base gate F tp 14 23 F tq 14 23 T ka 1 14 3 T wgate F base tp 8 14
F wgate T base gate F tp 8 14 F tq 8 14 T ka 1 14 4 T base gate F tp 14 24 F tq 14 24 wgate F base tq 14 24 F wgate T
base gate F tp 14 24 F tq 14 24 T ka 1 14 5 F wgate F base tq 14 25 F wgate T base gate F tp 14 25 F tq 14 25 T ka 1
14 6 F qv 1 46 0 1 F qv 1 46 1 3 T qv 1 46 3 11 F qv 1 46 0 13 F qv 1 46 0 10 F wgate F wgate F base kv 1 5 14 F wgate
T base gate F kv 1 5 14 F ng kv 1 5 14 T rh 1 14 5 T T qv 1 46 1 3 T wgate F wgate F wgate F base kv 1 5 14 F wgate T
base gate F kv 1 5 14 F ng kv 1 5 14 T rh 1 14 5 T T qv 1 46 1 3 T F wgate F wgate F base ng kv 1 5 14 F wgate T base
gate F kv 1 5 14 F ng kv 1 5 14 T rh 1 14 5 F T qv 1 46 1 3 F qv 1 46 3 17 F wgate F wgate F base ng kv 1 14 17 F
wgate T base gate F kv 1 14 17 F ng kv 1 14 17 T rh 1 14 17 T T qv 1 46 3 17 F wgate F wgate F wgate F base kv 1 14 17
F wgate T base gate F kv 1 14 17 F ng kv 1 14 17 T rh 1 14 17 F T qv 1 46 3 17 T F wgate F wgate F base ng kv 1 14 17
F wgate T base gate F kv 1 14 17 F ng kv 1 14 17 T rh 1 14 17 T T qv 1 46 3 17 F wgate F wgate F base ng kv 1 14 17 F
wgate T base gate F kv 1 14 17 F ng kv 1 14 17 T rh 1 14 17 T T qv 1 46 3 11 F wgate F wgate F wgate F base kv 1 14 17
F wgate T base gate F kv 1 14 17 F ng kv 1 14 17 T rh 1 14 17 F T qv 1 46 3 11 T F wgate F wgate F base ng kv 1 14 17
F wgate T base gate F kv 1 14 17 F ng kv 1 14 17 T rh 1 14 17 T T qv 1 46 3 11 F qv 1 46 3 19 F wgate F wgate F base
kv 1 14 19 F wgate T base gate F kv 1 14 19 F ng kv 1 14 19 T rh 1 14 19 F T qv 1 46 3 19 F wgate F wgate F wgate F
base kv 1 14 19 F wgate T base gate F kv 1 14 19 F ng kv 1 14 19 T rh 1 14 19 F T qv 1 46 3 19 F F wgate F wgate F
base ng kv 1 14 19 F wgate T base gate F kv 1 14 19 F ng kv 1 14 19 T rh 1 14 19 T T qv 1 46 3 19 T sf 1 1 14 0 [ 0 2
3 6 4 ] qv 1 46 0 20 F wgate F base ng kv 1 5 14 F wgate T base gate F kv 1 5 14 F ng kv 1 5 14 T rh 1 14 5 T wgate F
base kv 1 10 14 F wgate T base gate F kv 1 10 14 F ng kv 1 10 14 T rh 1 14 10 F wgate F base kv 1 14 20 F wgate T base
gate F kv 1 14 20 F ng kv 1 14 20 T rh 1 14 20 T wgate F base tp 0 14 F wgate T base gate F tp 0 14 F tq 0 14 T ka 1
14 0 F wgate F base tp 3 14 F wgate T base gate F tp 3 14 F tq 3 14 T ka 1 14 2 T wgate F base tp 14 23 F wgate T base
gate F tp 14 23 F tq 14 23 T ka 1 14 3 F wgate F base tq 8 14 F wgate T base gate F tp 8 14 F tq 8 14 T ka 1 14 4 T
wgate F base tp 14 24 F wgate T base gate F tp 14 24 F tq 14 24 T ka 1 14 5 F wgate F base tq 14 25 F wgate T base
gate F tp 14 25 F tq 14 25 T ka 1 14 6 T wgate F wgate F base kv 1 10 14 F wgate T base gate F kv 1 10 14 F ng kv 1 10
14 T rh 1 14 10 F T qv 1 46 0 10 F wgate F wgate F wgate F base kv 1 10 14 F wgate T base gate F kv 1 10 14 F ng kv 1
10 14 T rh 1 14 10 F T qv 1 46 0 10 F F wgate F wgate F base ng kv 1 10 14 F wgate T base gate F kv 1 10 14 F ng kv 1
10 14 T rh 1 14 10 T T qv 1 46 0 10 T wgate F wgate F base ng kv 1 5 14 F wgate T base gate F kv 1 5 14 F ng kv 1 5 14
T rh 1 14 5 T T qv 1 46 0 1 F wgate F wgate F wgate F base kv 1 5 14 F wgate T base gate F kv 1 5 14 F ng kv 1 5 14 T
rh 1 14 5 F T qv 1 46 0 1 T F wgate F wgate F base ng kv 1 5 14 F wgate T base gate F kv 1 5 14 F ng kv 1 5 14 T rh 1
14 5 T T qv 1 46 0 1 F wgate F wgate F base kv 1 14 20 F wgate T base gate F kv 1 14 20 F ng kv 1 14 20 T rh 1 14 20 T
T qv 1 46 0 13 F wgate F wgate F wgate F base kv 1 14 20 F wgate T base gate F kv 1 14 20 F ng kv 1 14 20 T rh 1 14 20
T T qv 1 46 0 13 F F wgate F wgate F base ng kv 1 14 20 F wgate T base gate F kv 1 14 20 F ng kv 1 14 20 T rh 1 14 20
F T qv 1 46 0 13 T wgate F wgate F base kv 1 14 20 F wgate T base gate F kv 1 14 20 F ng kv 1 14 20 T rh 1 14 20 T T
qv 1 46 0 20 F wgate F wgate F wgate F base kv 1 14 20 F wgate T base gate F kv 1 14 20 F ng kv 1 14 20 T rh 1 14 20 T
T qv 1 46 0 20 F F wgate F wgate F base ng kv 1 14 20 F wgate T base gate F kv 1 14 20 F ng kv 1 14 20 T rh 1 14 20 F
T qv 1 46 0 20 T sf 1 1 14 1 [ 0 1 6 5 2 ] wgate T base gate F tp 0 18 F tq 0 18 T ka 1 18 0 F base gate F tp 18 25 F
tq 18 25 wgate T base gate F tp 18 25 F tq 18 25 T ka 1 18 6 T wgate F base ng kv 1 8 18 F wgate T base gate F kv 1 8
18 F ng kv 1 8 18 T rh 1 18 8 T wgate F base ng kv 1 9 18 F wgate T base gate F kv 1 9 18 F ng kv 1 9 18 T rh 1 18 9 T
wgate F base kv 1 11 18 F wgate T base gate F kv 1 11 18 F ng kv 1 11 18 T rh 1 18 11 F wgate F base tp 0 18 F wgate T
base gate F tp 0 18 F tq 0 18 T ka 1 18 0 F wgate F base tq 3 18 F wgate T base gate F tp 3 18 F tq 3 18 T ka 1 18 2 F
wgate F base tq 18 23 F wgate T base gate F tp 18 23 F tq 18 23 T ka 1 18 3 T wgate F base tq 8 18 F wgate T base gate
F tp 8 18 F tq 8 18 T ka 1 18 4 T wgate F base tq 18 24 F wgate T base gate F tp 18 24 F tq 18 24 T ka 1 18 5 T wgate
F base tq 18 25 F wgate T base gate F tp 18 25 F tq 18 25 T ka 1 18 6 T tfail 1 18 1 [ 1 3 2 5 4 ] ty 1 18 1 1 2 3 5
ty 1 18 1 3 5 1 2 ty 1 18 1 1 2 3 4 ty 1 18 1 3 4 1 2 ty 1 18 1 3 4 1 5 ty 1 18 1 2 4 1 5 ty 1 18 1 2 4 3 5 wgate F
base kv 2 0 3 F wgate T base gate F kv 2 0 3 F ng kv 2 0 3 T rh 2 0 3 F wgate F base kv 2 0 4 F wgate T base gate F kv
2 0 4 F ng kv 2 0 4 T rh 2 0 4 F wgate F base kv 2 0 8 F wgate T base gate F kv 2 0 8 F ng kv 2 0 8 T rh 2 0 8 F wgate
F base kv 2 0 9 F wgate T base gate F kv 2 0 9 F ng kv 2 0 9 T rh 2 0 9 F wgate F base kv 2 0 15 F wgate T base gate F
kv 2 0 15 F ng kv 2 0 15 T rh 2 0 15 F wgate F base kv 2 0 16 F wgate T base gate F kv 2 0 16 F ng kv 2 0 16 T rh 2 0
16 F wgate F base kv 2 0 17 F wgate T base gate F kv 2 0 17 F ng kv 2 0 17 T rh 2 0 17 F wgate F base kv 2 0 18 F
wgate T base gate F kv 2 0 18 F ng kv 2 0 18 T rh 2 0 18 F wgate F base tp 0 1 F wgate T base gate F tp 0 1 F tq 0 1 T
ka 2 0 0 F wgate T base gate F tp 0 3 F tq 0 3 T ka 2 0 1 T wgate F base tp 0 3 F wgate T base gate F tp 0 3 F tq 0 3
T ka 2 0 1 T wgate F base tp 0 26 F wgate T base gate F tp 0 26 F tq 0 26 T ka 2 0 3 T wgate F base tp 0 27 F wgate T
base gate F tp 0 27 F tq 0 27 T ka 2 0 4 T wgate T base gate F tp 0 13 F tq 0 13 T ka 2 0 5 F"

/-- Names, chunk 20. -/
noncomputable def namesEIGHT20 : List W := prefix_terms% W V "
wgate F base tp 0 13 F wgate T base gate F tp 0 13 F tq 0 13 T ka 2 0 5 F wgate F base tp 0 18 F wgate T base gate F
tp 0 18 F tq 0 18 T ka 2 0 6 T tfail 2 0 0 [ 0 1 3 6 5 4 ] ty 2 0 0 1 6 0 3 ty 2 0 0 1 5 0 3 ty 2 0 0 1 4 0 3 ty 2 0 0
1 5 0 6 ty 2 0 0 1 4 0 6 ty 2 0 0 1 4 0 5 ty 2 0 0 0 6 3 5 ty 2 0 0 3 5 0 6 ty 2 0 0 0 6 3 4 ty 2 0 0 3 4 0 6 ty 2 0 0
0 5 3 4 ty 2 0 0 3 4 0 5 ty 2 0 0 0 5 6 4 ty 2 0 0 6 4 0 5 ty 2 0 0 1 6 3 5 ty 2 0 0 3 5 1 6 ty 2 0 0 1 6 3 4 ty 2 0 0
3 4 1 6 ty 2 0 0 1 5 3 4 ty 2 0 0 3 4 1 5 ty 2 0 0 1 5 6 4 ty 2 0 0 6 4 1 5 ty 2 0 0 3 5 6 4 ty 2 0 0 6 4 3 5 wgate F
base kv 2 1 3 F wgate T base gate F kv 2 1 3 F ng kv 2 1 3 T rh 2 3 1 F wgate F base ng kv 2 3 7 F wgate T base gate F
kv 2 3 7 F ng kv 2 3 7 T rh 2 3 7 F wgate F base kv 2 3 12 F wgate T base gate F kv 2 3 12 F ng kv 2 3 12 T rh 2 3 12
T wgate F base tq 1 3 F wgate T base gate F tp 1 3 F tq 1 3 T ka 2 3 0 F wgate F base tq 3 26 F wgate T base gate F tp
3 26 F tq 3 26 T ka 2 3 3 T wgate F base tq 3 27 F wgate T base gate F tp 3 27 F tq 3 27 T ka 2 3 4 T wgate F base tp
3 13 F wgate T base gate F tp 3 13 F tq 3 13 T ka 2 3 5 T wgate F base tq 3 18 F wgate T base gate F tp 3 18 F tq 3 18
T ka 2 3 6 T tfail 2 3 1 [ 0 2 3 1 4 ] ty 2 3 1 0 3 2 1 ty 2 3 1 2 1 0 3 ty 2 3 1 0 3 2 4 ty 2 3 1 0 1 2 4 ty 2 3 1 0
1 3 4 ty 2 3 1 2 1 3 4 ty 2 3 1 3 4 2 1 wgate F base kv 2 9 10 F wgate T base gate F kv 2 9 10 F ng kv 2 9 10 T rh 2
10 9 T wgate F base kv 2 10 13 F wgate T base gate F kv 2 10 13 F ng kv 2 10 13 T rh 2 10 13 F wgate F base kv 2 10 14
F wgate T base gate F kv 2 10 14 F ng kv 2 10 14 T rh 2 10 14 F wgate F base ng kv 2 10 18 F wgate T base gate F kv 2
10 18 F ng kv 2 10 18 T rh 2 10 18 T wgate F base kv 2 10 20 F wgate T base gate F kv 2 10 20 F ng kv 2 10 20 T rh 2
10 20 F wgate F base tp 1 10 F wgate T base gate F tp 1 10 F tq 1 10 T ka 2 10 0 F wgate F base tq 3 10 F wgate T base
gate F tp 3 10 F tq 3 10 T ka 2 10 1 F wgate F base tp 3 10 F wgate T base gate F tp 3 10 F tq 3 10 T ka 2 10 1 T
wgate T base gate F tp 10 26 F tq 10 26 T ka 2 10 3 F wgate F base tq 10 26 F wgate T base gate F tp 10 26 F tq 10 26
T ka 2 10 3 F wgate F base tp 10 27 F wgate T base gate F tp 10 27 F tq 10 27 T ka 2 10 4 T wgate F base tp 10 13 F
wgate T base gate F tp 10 13 F tq 10 13 T ka 2 10 5 F wgate F base tp 10 18 F wgate T base gate F tp 10 18 F tq 10 18
T ka 2 10 6 T tfail 2 10 0 [ 0 1 6 5 2 ] ty 2 10 0 0 6 1 5 ty 2 10 0 0 6 1 2 ty 2 10 0 0 5 1 2 ty 2 10 0 1 2 0 5 ty 2
10 0 0 5 6 2 ty 2 10 0 6 2 0 5 ty 2 10 0 6 2 1 5 tfail 2 10 0 [ 1 4 5 6 ] ty 2 10 0 4 6 1 5 wgate F base ng kv 2 0 10
F wgate T base gate F kv 2 0 10 F ng kv 2 0 10 T rh 2 10 0 T wgate F base kv 2 1 10 F wgate T base gate F kv 2 1 10 F
ng kv 2 1 10 T rh 2 10 1 F wgate F base ng kv 2 5 10 F wgate T base gate F kv 2 5 10 F ng kv 2 5 10 T rh 2 10 5 T
wgate F base kv 2 10 13 F wgate T base gate F kv 2 10 13 F ng kv 2 10 13 T rh 2 10 13 T wgate F base tp 1 10 F wgate T
base gate F tp 1 10 F tq 1 10 T ka 2 10 0 T wgate F base tp 3 10 F wgate T base gate F tp 3 10 F tq 3 10 T ka 2 10 1 F
wgate F base tq 10 26 F wgate T base gate F tp 10 26 F tq 10 26 T ka 2 10 3 T wgate F base tp 10 26 F wgate T base
gate F tp 10 26 F tq 10 26 T ka 2 10 3 F wgate F base tp 10 27 F wgate T base gate F tp 10 27 F tq 10 27 T ka 2 10 4 F
wgate F base tp 10 13 F wgate T base gate F tp 10 13 F tq 10 13 T ka 2 10 5 T wgate F base tp 10 18 F wgate T base
gate F tp 10 18 F tq 10 18 T ka 2 10 6 F tfail 2 10 1 [ 0 1 6 5 2 ] ty 2 10 1 1 5 0 6 ty 2 10 1 1 2 0 6 ty 2 10 1 0 5
1 2 ty 2 10 1 1 2 0 5 ty 2 10 1 0 5 6 2 ty 2 10 1 6 2 0 5 ty 2 10 1 1 5 6 2 wgate F base kv 2 1 11 F wgate T base gate
F kv 2 1 11 F ng kv 2 1 11 T rh 2 11 1 T wgate F base kv 2 2 11 F wgate T base gate F kv 2 2 11 F ng kv 2 2 11 T rh 2
11 2 T wgate F base kv 2 11 12 F wgate T base gate F kv 2 11 12 F ng kv 2 11 12 T rh 2 11 12 F wgate F base ng kv 2 11
19 F wgate T base gate F kv 2 11 19 F ng kv 2 11 19 T rh 2 11 19 T wgate T base gate F tp 1 11 F tq 1 11 T ka 2 11 0 T
wgate F base tq 1 11 F wgate T base gate F tp 1 11 F tq 1 11 T ka 2 11 0 T wgate T base gate F tp 3 11 F tq 3 11 T ka
2 11 1 F wgate F base tp 3 11 F wgate T base gate F tp 3 11 F tq 3 11 T ka 2 11 1 T wgate F base tp 11 26 F wgate T
base gate F tp 11 26 F tq 11 26 T ka 2 11 3 T wgate F base tp 11 27 F wgate T base gate F tp 11 27 F tq 11 27 T ka 2
11 4 T wgate F base tp 11 13 F wgate T base gate F tp 11 13 F tq 11 13 T ka 2 11 5 F wgate T base gate F tp 11 13 F tq
11 13 T ka 2 11 5 T wgate T base gate F tp 11 18 F tq 11 18 T ka 2 11 6 F wgate F base tq 11 18 F wgate T base gate F
tp 11 18 F tq 11 18 T ka 2 11 6 F tfail 2 11 0 [ 0 2 3 6 4 ] ty 2 11 0 0 3 2 6 ty 2 11 0 0 3 2 4 ty 2 11 0 0 6 2 4 ty
2 11 0 2 4 0 6 ty 2 11 0 0 6 3 4 ty 2 11 0 3 4 0 6 ty 2 11 0 3 4 2 6 wgate F base kv 2 8 11 F wgate T base gate F kv 2
8 11 F ng kv 2 8 11 T rh 2 11 8 F wgate F base ng kv 2 11 12 F wgate T base gate F kv 2 11 12 F ng kv 2 11 12 T rh 2
11 12 F wgate F base ng kv 2 11 13 F wgate T base gate F kv 2 11 13 F ng kv 2 11 13 T rh 2 11 13 F wgate F base ng kv
2 11 16 F wgate T base gate F kv 2 11 16 F ng kv 2 11 16 T rh 2 11 16 F wgate F base tq 1 11 F wgate T base gate F tp
1 11 F tq 1 11 T ka 2 11 0 F wgate F base tp 3 11 F wgate T base gate F tp 3 11 F tq 3 11 T ka 2 11 1 F wgate F base
tq 11 26 F wgate T base gate F tp 11 26 F tq 11 26 T ka 2 11 3 T wgate F base tq 11 27 F wgate T base gate F tp 11 27
F tq 11 27 T ka 2 11 4 T wgate F base tp 11 13 F wgate T base gate F tp 11 13 F tq 11 13 T ka 2 11 5 T wgate F base tq
11 18 F wgate T base gate F tp 11 18 F tq 11 18 T ka 2 11 6 T tfail 2 11 1 [ 1 3 2 5 4 ] ty 2 11 1 1 2 3 5 ty 2 11 1 1
2 3 4 ty 2 11 1 1 5 3 4 ty 2 11 1 3 4 1 5 ty 2 11 1 1 5 2 4 ty 2 11 1 2 4 1 5 ty 2 11 1 2 4 3 5 wgate F base kv 2 3 12
F wgate T base gate F kv 2 3 12 F ng kv 2 3 12 T rh 2 12 3 T wgate F base ng kv 2 12 15 F wgate T base gate F kv 2 12
15 F ng kv 2 12 15 T rh 2 12 15 T wgate F base ng kv 2 12 19 F wgate T base gate F kv 2 12 19 F ng kv 2 12 19 T rh 2
12 19 T wgate F base tq 1 12 F wgate T base gate F tp 1 12 F tq 1 12 T ka 2 12 0 T wgate F base tp 3 12 F wgate T base
gate F tp 3 12 F tq 3 12 T ka 2 12 1 T base gate F tp 12 26 F tq 12 26 wgate T base gate F tp 12 26 F tq 12 26 T ka 2
12 3 T wgate F base tp 12 26 F wgate T base gate F tp 12 26 F tq 12 26 T ka 2 12 3 T wgate F base tp 12 27 F wgate T
base gate F tp 12 27 F tq 12 27 T ka 2 12 4 T wgate F base tp 12 13 F wgate T base gate F tp 12 13 F tq 12 13 T ka 2
12 5 F wgate F base tq 12 18 F wgate T base gate F tp 12 18 F tq 12 18 T ka 2 12 6 F qv 1 76 11 17 T qv 1 76 1 17 T qv
1 76 3 17 F wgate F wgate F base kv 2 3 12 F wgate T base gate F kv 2 3 12 F ng kv 2 3 12 T rh 2 12 3 T T qv 1 76 3 17
F wgate F wgate F wgate F base kv 2 3 12 F wgate T base gate F kv 2 3 12 F ng kv 2 3 12 T rh 2 12 3 T T qv 1 76 3 17 F
F wgate F wgate F base ng kv 2 3 12 F wgate T base gate F kv 2 3 12 F ng kv 2 3 12 T rh 2 12 3 F T qv 1 76 3 17 T
wgate F wgate F base ng kv 2 12 15 F wgate T base gate F kv 2 12 15 F ng kv 2 12 15 T rh 2 12 15 T T qv 1 76 11 17 T
wgate F wgate F wgate F base kv 2 12 15 F wgate T base gate F kv 2 12 15 F ng kv 2 12 15 T rh 2 12 15 F T qv 1 76 11
17 F F wgate F wgate F base ng kv 2 12 15 F wgate T base gate F kv 2 12 15 F ng kv 2 12 15 T rh 2 12 15 T T qv 1 76 11
17 T wgate F wgate F base kv 2 3 12 F wgate T base gate F kv 2 3 12 F ng kv 2 3 12 T rh 2 12 3 T T qv 1 76 1 17 T
wgate F wgate F wgate F base kv 2 3 12 F wgate T base gate F kv 2 3 12 F ng kv 2 3 12 T rh 2 12 3 T T qv 1 76 1 17 T F
wgate F wgate F base ng kv 2 3 12 F wgate T base gate F kv 2 3 12 F ng kv 2 3 12 T rh 2 12 3 F T qv 1 76 1 17 F qv 1
76 17 19 F wgate F wgate F base ng kv 2 12 19 F wgate T base gate F kv 2 12 19 F ng kv 2 12 19 T rh 2 12 19 T T qv 1
76 17 19 F wgate F wgate F wgate F base kv 2 12 19 F wgate T base gate F kv 2 12 19 F ng kv 2 12 19 T rh 2 12 19 F T
qv 1 76 17 19 T F wgate F wgate F base ng kv 2 12 19 F wgate T base gate F kv 2 12 19 F ng kv 2 12 19 T rh 2 12 19 T T
qv 1 76 17 19 F sf 1 2 12 0 [ 0 2 3 6 4 ] qv 1 99 0 1 F qv 1 103 1 11 T wgate T base gate F tp 10 26 F tq 10 26 T ka 3
10 2 F wgate T base gate F tp 10 26 F tq 10 26 T ka 3 10 2 T wgate F base ng kv 3 1 10 F wgate T base gate F kv 3 1 10
F ng kv 3 1 10 T rh 3 10 1 T wgate F base ng kv 3 9 10 F wgate T base gate F kv 3 9 10 F ng kv 3 9 10 T rh 3 10 9 T
wgate F base ng kv 3 10 20 F wgate T base gate F kv 3 10 20 F ng kv 3 10 20 T rh 3 10 20 F wgate F base tp 7 10 F
wgate T base gate F tp 7 10 F tq 7 10 T ka 3 10 0 F wgate F base tp 10 23 F wgate T base gate F tp 10 23 F tq 10 23 T
ka 3 10 1 T wgate F base tp 10 26 F wgate T base gate F tp 10 26 F tq 10 26 T ka 3 10 2 T wgate F base tq 10 26 F
wgate T base gate F tp 10 26 F tq 10 26 T ka 3 10 2 F wgate F base tp 10 17 F wgate T base gate F tp 10 17 F tq 10 17
T ka 3 10 5 F wgate F base tq 10 28 F wgate T base gate F tp 10 28 F tq 10 28 T ka 3 10 6 T tfail 3 10 1 [ 0 1 6 5 2 ]
ty 3 10 1 1 5 0 6 ty 3 10 1 1 2 0 6 ty 3 10 1 0 5 1 2 ty 3 10 1 1 2 0 5 ty 3 10 1 0 5 6 2 ty 3 10 1 6 2 0 5 ty 3 10 1
1 5 6 2 wgate F base ng kv 3 8 12 F wgate T base gate F kv 3 8 12 F ng kv 3 8 12 T rh 3 12 8 F wgate F base ng kv 3 10
12 F wgate T base gate F kv 3 10 12 F ng kv 3 10 12 T rh 3 12 10 F wgate F base ng kv 3 12 15 F wgate T base gate F kv
3 12 15 F ng kv 3 12 15 T rh 3 12 15 T wgate F base kv 3 12 18 F wgate T base gate F kv 3 12 18 F ng kv 3 12 18 T rh 3
12 18 F wgate F base tq 7 12 F wgate T base gate F tp 7 12 F tq 7 12 T ka 3 12 0 F wgate F base tp 12 23 F wgate T
base gate F tp 12 23 F tq 12 23 T ka 3 12 1 F wgate F base tp 12 26 F wgate T base gate F tp 12 26 F tq 12 26 T ka 3
12 2 F wgate F base tq 10 12 F wgate T base gate F tp 10 12 F tq 10 12 T ka 3 12 4 T wgate F base tq 12 17 F wgate T
base gate F tp 12 17 F tq 12 17 T ka 3 12 5 F wgate F base tp 12 17 F wgate T base gate F tp 12 17 F tq 12 17 T ka 3
12 5 T wgate F base tp 12 28 F wgate T base gate F tp 12 28 F tq 12 28 T ka 3 12 6 T qv 1 108 7 11 F qv 1 108 11 17 F
qv 1 108 1 17 F wgate F wgate F base ng kv 3 12 15 F wgate T base gate F kv 3 12 15 F ng kv 3 12 15 T rh 3 12 15 T T
qv 1 108 7 11 F wgate F wgate F wgate F base kv 3 12 15 F wgate T base gate F kv 3 12 15 F ng kv 3 12 15 T rh 3 12 15
F T qv 1 108 7 11 T F wgate F wgate F base ng kv 3 12 15 F wgate T base gate F kv 3 12 15 F ng kv 3 12 15 T rh 3 12 15
T T qv 1 108 7 11 F qv 1 108 7 8 T wgate F wgate F base ng kv 3 8 12 F wgate T base gate F kv 3 8 12 F ng kv 3 8 12 T
rh 3 12 8 F T qv 1 108 7 8 T wgate F wgate F wgate F base kv 3 8 12 F wgate T base gate F kv 3 8 12 F ng kv 3 8 12 T
rh 3 12 8 T T qv 1 108 7 8 F F wgate F wgate F base ng kv 3 8 12 F wgate T base gate F kv 3 8 12 F ng kv 3 8 12 T rh 3
12 8 F T qv 1 108 7 8 T qv 1 108 3 17 T qv 1 108 7 13 T qv 1 108 7 18 F wgate F wgate F base kv 3 12 18 F wgate T base
gate F kv 3 12 18 F ng kv 3 12 18 T rh 3 12 18 F T qv 1 108 7 18 F wgate F wgate F wgate F base kv 3 12 18 F wgate T
base gate F kv 3 12 18 F ng kv 3 12 18 T rh 3 12 18 F T qv 1 108 7 18 F F wgate F wgate F base ng kv 3 12 18 F wgate T
base gate F kv 3 12 18 F ng kv 3 12 18 T rh 3 12 18 T T qv 1 108 7 18 T wgate F wgate F base kv 3 12 18 F wgate T base
gate F kv 3 12 18 F ng kv 3 12 18 T rh 3 12 18 F T qv 1 108 7 13 T wgate F wgate F wgate F base kv 3 12 18 F wgate T
base gate F kv 3 12 18 F ng kv 3 12 18 T rh 3 12 18 F T qv 1 108 7 13 T F wgate F wgate F base ng kv 3 12 18 F wgate T
base gate F kv 3 12 18 F ng kv 3 12 18 T rh 3 12 18 T T qv 1 108 7 13 F sf 1 3 12 0 [ 1 3 2 5 4 ] qv 1 108 17 19 T
tfail 3 12 0 [ 1 4 5 6 ] ty 3 12 0 1 5 4 6"

/-- Names, chunk 21. -/
noncomputable def namesEIGHT21 : List W := prefix_terms% W V "
ty 3 12 0 4 6 1 5 wgate F base ng kv 3 3 12 F wgate T base gate F kv 3 3 12 F ng kv 3 3 12 T rh 3 12 3 T wgate F base
kv 3 12 15 F wgate T base gate F kv 3 12 15 F ng kv 3 12 15 T rh 3 12 15 T wgate F base kv 3 12 19 F wgate T base gate
F kv 3 12 19 F ng kv 3 12 19 T rh 3 12 19 T wgate F base tq 7 12 F wgate T base gate F tp 7 12 F tq 7 12 T ka 3 12 0 T
wgate F base tp 12 23 F wgate T base gate F tp 12 23 F tq 12 23 T ka 3 12 1 T wgate F base tq 12 26 F wgate T base
gate F tp 12 26 F tq 12 26 T ka 3 12 2 F wgate F base tp 10 12 F wgate T base gate F tp 10 12 F tq 10 12 T ka 3 12 4 T
wgate F base tp 12 17 F wgate T base gate F tp 12 17 F tq 12 17 T ka 3 12 5 F wgate F base tp 12 28 F wgate T base
gate F tp 12 28 F tq 12 28 T ka 3 12 6 F wgate F wgate F base kv 3 12 15 F wgate T base gate F kv 3 12 15 F ng kv 3 12
15 T rh 3 12 15 T T qv 1 108 11 17 F wgate F wgate F wgate F base kv 3 12 15 F wgate T base gate F kv 3 12 15 F ng kv
3 12 15 T rh 3 12 15 T T qv 1 108 11 17 F F wgate F wgate F base ng kv 3 12 15 F wgate T base gate F kv 3 12 15 F ng
kv 3 12 15 T rh 3 12 15 F T qv 1 108 11 17 T wgate F wgate F base ng kv 3 3 12 F wgate T base gate F kv 3 3 12 F ng kv
3 3 12 T rh 3 12 3 T T qv 1 108 3 17 T wgate F wgate F wgate F base kv 3 3 12 F wgate T base gate F kv 3 3 12 F ng kv
3 3 12 T rh 3 12 3 F T qv 1 108 3 17 F F wgate F wgate F base ng kv 3 3 12 F wgate T base gate F kv 3 3 12 F ng kv 3 3
12 T rh 3 12 3 T T qv 1 108 3 17 T wgate F wgate F base ng kv 3 3 12 F wgate T base gate F kv 3 3 12 F ng kv 3 3 12 T
rh 3 12 3 T T qv 1 108 1 17 F wgate F wgate F wgate F base kv 3 3 12 F wgate T base gate F kv 3 3 12 F ng kv 3 3 12 T
rh 3 12 3 F T qv 1 108 1 17 T F wgate F wgate F base ng kv 3 3 12 F wgate T base gate F kv 3 3 12 F ng kv 3 3 12 T rh
3 12 3 T T qv 1 108 1 17 F wgate F wgate F base kv 3 12 19 F wgate T base gate F kv 3 12 19 F ng kv 3 12 19 T rh 3 12
19 T T qv 1 108 17 19 T wgate F wgate F wgate F base kv 3 12 19 F wgate T base gate F kv 3 12 19 F ng kv 3 12 19 T rh
3 12 19 T T qv 1 108 17 19 T F wgate F wgate F base ng kv 3 12 19 F wgate T base gate F kv 3 12 19 F ng kv 3 12 19 T
rh 3 12 19 F T qv 1 108 17 19 F sf 1 3 12 1 [ 0 2 3 6 4 ] base gate F tp 13 28 F tq 13 28 wgate T base gate F tp 13 28
F tq 13 28 T ka 3 13 6 F qv 1 109 8 19 T wgate F base kv 3 3 13 F wgate T base gate F kv 3 3 13 F ng kv 3 3 13 T rh 3
13 3 F wgate F base ng kv 3 13 19 F wgate T base gate F kv 3 13 19 F ng kv 3 13 19 T rh 3 13 19 F wgate F base tp 7 13
F wgate T base gate F tp 7 13 F tq 7 13 T ka 3 13 0 F wgate F base tp 13 23 F wgate T base gate F tp 13 23 F tq 13 23
T ka 3 13 1 T wgate F base tq 13 23 F wgate T base gate F tp 13 23 F tq 13 23 T ka 3 13 1 F wgate F base tq 13 26 F
wgate T base gate F tp 13 26 F tq 13 26 T ka 3 13 2 F wgate F base tp 10 13 F wgate T base gate F tp 10 13 F tq 10 13
T ka 3 13 4 T wgate F base tp 13 17 F wgate T base gate F tp 13 17 F tq 13 17 T ka 3 13 5 F wgate F base tp 13 28 F
wgate T base gate F tp 13 28 F tq 13 28 T ka 3 13 6 F tfail 3 13 1 [ 0 1 6 4 ] ty 3 13 1 0 6 1 4 ty 3 13 1 1 4 0 6
wgate F base ng kv 3 1 17 F wgate T base gate F kv 3 1 17 F ng kv 3 1 17 T rh 3 17 1 F wgate F base kv 3 15 17 F wgate
T base gate F kv 3 15 17 F ng kv 3 15 17 T rh 3 17 15 T wgate F base kv 3 17 19 F wgate T base gate F kv 3 17 19 F ng
kv 3 17 19 T rh 3 17 19 F wgate F base tq 7 17 F wgate T base gate F tp 7 17 F tq 7 17 T ka 3 17 0 F wgate F base tp
17 23 F wgate T base gate F tp 17 23 F tq 17 23 T ka 3 17 1 F wgate F base tq 17 26 F wgate T base gate F tp 17 26 F
tq 17 26 T ka 3 17 2 T wgate F base tp 10 17 F wgate T base gate F tp 10 17 F tq 10 17 T ka 3 17 4 F wgate F base tp
17 28 F wgate T base gate F tp 17 28 F tq 17 28 T ka 3 17 6 T tfail 3 17 0 [ 0 2 3 6 4 ] ty 3 17 0 2 6 0 3 ty 3 17 0 0
3 2 4 ty 3 17 0 2 4 0 3 ty 3 17 0 0 6 2 4 ty 3 17 0 2 4 0 6 ty 3 17 0 0 6 3 4 ty 3 17 0 2 6 3 4 base gate F kv 4 1 5 F
ng kv 4 1 5 wgate T base gate F kv 4 1 5 F ng kv 4 1 5 T rh 4 1 5 T wgate F base ng kv 4 1 5 F wgate T base gate F kv
4 1 5 F ng kv 4 1 5 T rh 4 1 5 T base gate F kv 4 1 14 F ng kv 4 1 14 wgate T base gate F kv 4 1 14 F ng kv 4 1 14 T
rh 4 1 14 T wgate F base ng kv 4 1 14 F wgate T base gate F kv 4 1 14 F ng kv 4 1 14 T rh 4 1 14 T wgate F base ng kv
4 1 17 F wgate T base gate F kv 4 1 17 F ng kv 4 1 17 T rh 4 1 17 T wgate F base kv 4 1 19 F wgate T base gate F kv 4
1 19 F ng kv 4 1 19 T rh 4 1 19 F wgate F base tq 1 21 F wgate T base gate F tp 1 21 F tq 1 21 T ka 4 1 0 T wgate T
base gate F tp 1 8 F tq 1 8 T ka 4 1 1 T wgate F base tq 1 8 F wgate T base gate F tp 1 8 F tq 1 8 T ka 4 1 1 T wgate
F base tp 1 27 F wgate T base gate F tp 1 27 F tq 1 27 T ka 4 1 2 F wgate F base tp 1 10 F wgate T base gate F tp 1 10
F tq 1 10 T ka 4 1 3 T base gate F tp 1 29 F tq 1 29 wgate T base gate F tp 1 29 F tq 1 29 T ka 4 1 5 F wgate F base
tq 1 29 F wgate T base gate F tp 1 29 F tq 1 29 T ka 4 1 5 F wgate F base tp 1 19 F wgate T base gate F tp 1 19 F tq 1
19 T ka 4 1 6 F qv 1 129 3 19 F wgate F wgate F base kv 4 1 19 F wgate T base gate F kv 4 1 19 F ng kv 4 1 19 T rh 4 1
19 F T qv 1 129 3 19 F wgate F wgate F wgate F base kv 4 1 19 F wgate T base gate F kv 4 1 19 F ng kv 4 1 19 T rh 4 1
19 F T qv 1 129 3 19 F F wgate F wgate F base ng kv 4 1 19 F wgate T base gate F kv 4 1 19 F ng kv 4 1 19 T rh 4 1 19
T T qv 1 129 3 19 T qv 1 129 1 3 T qv 1 129 3 11 F wgate F wgate F base ng kv 4 1 5 F wgate T base gate F kv 4 1 5 F
ng kv 4 1 5 T rh 4 1 5 T T qv 1 129 1 3 T wgate F wgate F wgate F base kv 4 1 5 F wgate T base gate F kv 4 1 5 F ng kv
4 1 5 T rh 4 1 5 F T qv 1 129 1 3 F F wgate F wgate F base ng kv 4 1 5 F wgate T base gate F kv 4 1 5 F ng kv 4 1 5 T
rh 4 1 5 T T qv 1 129 1 3 T wgate F wgate F base ng kv 4 1 14 F wgate T base gate F kv 4 1 14 F ng kv 4 1 14 T rh 4 1
14 T T qv 1 129 1 3 T wgate F wgate F wgate F base kv 4 1 14 F wgate T base gate F kv 4 1 14 F ng kv 4 1 14 T rh 4 1
14 F T qv 1 129 1 3 F F wgate F wgate F base ng kv 4 1 14 F wgate T base gate F kv 4 1 14 F ng kv 4 1 14 T rh 4 1 14 T
T qv 1 129 1 3 T wgate F wgate F base ng kv 4 1 14 F wgate T base gate F kv 4 1 14 F ng kv 4 1 14 T rh 4 1 14 T T qv 1
129 3 11 F wgate F wgate F wgate F base kv 4 1 14 F wgate T base gate F kv 4 1 14 F ng kv 4 1 14 T rh 4 1 14 F T qv 1
129 3 11 T F wgate F wgate F base ng kv 4 1 14 F wgate T base gate F kv 4 1 14 F ng kv 4 1 14 T rh 4 1 14 T T qv 1 129
3 11 F wgate F wgate F base ng kv 4 1 17 F wgate T base gate F kv 4 1 17 F ng kv 4 1 17 T rh 4 1 17 T T qv 1 129 3 11
F wgate F wgate F wgate F base kv 4 1 17 F wgate T base gate F kv 4 1 17 F ng kv 4 1 17 T rh 4 1 17 F T qv 1 129 3 11
T F wgate F wgate F base ng kv 4 1 17 F wgate T base gate F kv 4 1 17 F ng kv 4 1 17 T rh 4 1 17 T T qv 1 129 3 11 F
qv 1 129 3 17 F wgate F wgate F base ng kv 4 1 17 F wgate T base gate F kv 4 1 17 F ng kv 4 1 17 T rh 4 1 17 T T qv 1
129 3 17 F wgate F wgate F wgate F base kv 4 1 17 F wgate T base gate F kv 4 1 17 F ng kv 4 1 17 T rh 4 1 17 F T qv 1
129 3 17 T F wgate F wgate F base ng kv 4 1 17 F wgate T base gate F kv 4 1 17 F ng kv 4 1 17 T rh 4 1 17 T T qv 1 129
3 17 F sf 1 4 1 0 [ 0 2 3 6 4 ] base gate F kv 5 0 11 F ng kv 5 0 11 base gate F kv 5 3 13 F ng kv 5 3 13 base gate F
kv 5 7 11 F ng kv 5 7 11 wgate F base kv 5 7 8 F wgate T base gate F kv 5 7 8 F ng kv 5 7 8 T rh 5 8 7 F wgate F base
kv 5 8 9 F wgate T base gate F kv 5 8 9 F ng kv 5 8 9 T rh 5 8 9 T wgate F base ng kv 5 8 11 F wgate T base gate F kv
5 8 11 F ng kv 5 8 11 T rh 5 8 11 F wgate F base kv 5 8 15 F wgate T base gate F kv 5 8 15 F ng kv 5 8 15 T rh 5 8 15
T wgate F base ng kv 5 8 17 F wgate T base gate F kv 5 8 17 F ng kv 5 8 17 T rh 5 8 17 F wgate F base kv 5 8 18 F
wgate T base gate F kv 5 8 18 F ng kv 5 8 18 T rh 5 8 18 T wgate F base ng kv 5 8 20 F wgate T base gate F kv 5 8 20 F
ng kv 5 8 20 T rh 5 8 20 F wgate F base tq 8 11 F wgate T base gate F tp 8 11 F tq 8 11 T ka 5 8 0 F wgate F base tq 8
24 F wgate T base gate F tp 8 24 F tq 8 24 T ka 5 8 1 F wgate F base tp 8 13 F wgate T base gate F tp 8 13 F tq 8 13 T
ka 5 8 2 F wgate F base tp 8 17 F wgate T base gate F tp 8 17 F tq 8 17 T ka 5 8 3 T wgate F base tq 8 17 F wgate T
base gate F tp 8 17 F tq 8 17 T ka 5 8 3 F wgate F base tp 8 29 F wgate T base gate F tp 8 29 F tq 8 29 T ka 5 8 4 T
wgate F base tq 8 20 F wgate T base gate F tp 8 20 F tq 8 20 T ka 5 8 6 T tfail 5 8 1 [ 1 3 2 5 4 ] ty 5 8 1 1 2 3 5
ty 5 8 1 3 5 1 2 ty 5 8 1 1 2 3 4 ty 5 8 1 1 5 3 4 ty 5 8 1 1 5 2 4 ty 5 8 1 3 5 2 4 ty 5 8 1 2 4 3 5 tfail 5 8 1 [ 1
3 6 5 4 ] ty 5 8 1 1 6 3 5 ty 5 8 1 3 5 1 6 ty 5 8 1 1 6 3 4 ty 5 8 1 1 5 3 4 ty 5 8 1 1 5 6 4 ty 5 8 1 3 5 6 4 ty 5 8
1 6 4 3 5 tfail 5 8 1 [ 1 4 5 6 ] ty 5 8 1 1 5 4 6 base gate F kv 5 9 16 F ng kv 5 9 16 wgate T base gate F kv 5 0 11
F ng kv 5 0 11 T rh 5 11 0 T wgate F base kv 5 0 11 F wgate T base gate F kv 5 0 11 F ng kv 5 0 11 T rh 5 11 0 T wgate
T base gate F kv 5 7 11 F ng kv 5 7 11 T rh 5 11 7 F wgate T base gate F kv 5 7 11 F ng kv 5 7 11 T rh 5 11 7 T wgate
T base gate F tp 11 24 F tq 11 24 T ka 5 11 1 F wgate T base gate F tp 11 24 F tq 11 24 T ka 5 11 1 T wgate F base tq
11 24 F wgate T base gate F tp 11 24 F tq 11 24 T ka 5 11 1 T wgate T base gate F tp 11 13 F tq 11 13 T ka 5 11 2 T
wgate F base tp 11 13 F wgate T base gate F tp 11 13 F tq 11 13 T ka 5 11 2 T wgate F base tq 11 17 F wgate T base
gate F tp 11 17 F tq 11 17 T ka 5 11 3 T wgate F base tq 11 29 F wgate T base gate F tp 11 29 F tq 11 29 T ka 5 11 4 T
wgate F base tp 11 20 F wgate T base gate F tp 11 20 F tq 11 20 T ka 5 11 6 T tfail 5 11 0 [ 0 1 3 2 ] ty 5 11 0 0 3 1
2 qv 1 171 0 1 T wgate F base ng kv 5 3 11 F wgate T base gate F kv 5 3 11 F ng kv 5 3 11 T rh 5 11 3 T wgate F base
ng kv 5 4 11 F wgate T base gate F kv 5 4 11 F ng kv 5 4 11 T rh 5 11 4 T wgate F base ng kv 5 5 11 F wgate T base
gate F kv 5 5 11 F ng kv 5 5 11 T rh 5 11 5 T wgate F base ng kv 5 7 11 F wgate T base gate F kv 5 7 11 F ng kv 5 7 11
T rh 5 11 7 T wgate F base kv 5 7 11 F wgate T base gate F kv 5 7 11 F ng kv 5 7 11 T rh 5 11 7 F wgate F base ng kv 5
8 11 F wgate T base gate F kv 5 8 11 F ng kv 5 8 11 T rh 5 11 8 T wgate F base ng kv 5 9 11 F wgate T base gate F kv 5
9 11 F ng kv 5 9 11 T rh 5 11 9 T wgate F base ng kv 5 10 11 F wgate T base gate F kv 5 10 11 F ng kv 5 10 11 T rh 5
11 10 T wgate F base kv 5 11 13 F wgate T base gate F kv 5 11 13 F ng kv 5 11 13 T rh 5 11 13 T wgate F base kv 5 11
15 F wgate T base gate F kv 5 11 15 F ng kv 5 11 15 T rh 5 11 15 T wgate F base kv 5 11 16 F wgate T base gate F kv 5
11 16 F ng kv 5 11 16 T rh 5 11 16 T wgate F base kv 5 11 17 F wgate T base gate F kv 5 11 17 F ng kv 5 11 17 T rh 5
11 17 T wgate F base ng kv 5 11 20 F wgate T base gate F kv 5 11 20 F ng kv 5 11 20 T rh 5 11 20 F wgate F base tp 11
24 F wgate T base gate F tp 11 24 F tq 11 24 T ka 5 11 1 T wgate F base tq 11 24 F wgate T base gate F tp 11 24 F tq
11 24 T ka 5 11 1 F wgate F base tq 11 13 F wgate T base gate F tp 11 13 F tq 11 13 T ka 5 11 2 T wgate F base tq 11
17 F wgate T base gate F tp 11 17 F tq 11 17 T ka 5 11 3 F wgate F base tq 11 29 F wgate T base gate F tp 11 29 F tq
11 29 T ka 5 11 4 F wgate F base tp 11 20 F wgate T base gate F tp 11 20 F tq 11 20 T ka 5 11 6 F tfail 5 11 1 [ 0 1 3
6 5 4 ] ty 5 11 1 0 3 1 6 ty 5 11 1 1 6 0 3 ty 5 11 1 0 3 1 5 ty 5 11 1 1 5 0 3 ty 5 11 1 0 3 1 4 ty 5 11 1 1 4 0 3 ty
5 11 1 0 6 1 5 ty 5 11 1 1 5 0 6 ty 5 11 1 0 6 1 4 ty 5 11 1 1 4 0 6 ty 5 11 1 0 5 1 4 ty 5 11 1 1 4 0 5 ty 5 11 1 0 6
3 5 ty 5 11 1 3 5 0 6 ty 5 11 1 0 6 3 4 ty 5 11 1 3 4 0 6 ty 5 11 1 0 5 3 4 ty 5 11 1 3 4 0 5 ty 5 11 1 0 5 6 4 ty 5
11 1 6 4 0 5 ty 5 11 1 1 6 3 5 ty 5 11 1 3 5 1 6 ty 5 11 1 1 6 3 4 ty 5 11 1 3 4 1 6 ty 5 11 1 1 5 3 4 ty 5 11 1 3 4 1
5 ty 5 11 1 1 5 6 4 ty 5 11 1 6 4 1 5 ty 5 11 1 3 5 6 4 ty 5 11 1 6 4 3 5 tfail 5 11 1 [ 1 3 2 5 4 ] ty 5 11 1 1 2 3 5
ty 5 11 1 1 2 3 4 ty 5 11 1 1 5 3 4 ty 5 11 1 3 4 1 5 ty 5 11 1 1 5 2 4 ty 5 11 1 2 4 1 5 ty 5 11 1 2 4 3 5 wgate T
base gate F kv 5 3 13 F ng kv 5 3 13 T rh 5 13 3 T wgate T base gate F tp 11 13 F tq 11 13 T ka 5 13 0 T wgate F base
ng kv 5 3 13 F wgate T base gate F kv 5 3 13 F ng kv 5 3 13 T rh 5 13 3 T wgate F base tp 11 13 F wgate T base gate F
tp 11 13 F tq 11 13 T ka 5 13 0 T wgate F base tp 13 24 F wgate T base gate F tp 13 24 F tq 13 24 T ka 5 13 1 T wgate
F base tp 13 17 F wgate T base gate F tp 13 17 F tq 13 17 T ka 5 13 3 T wgate F base tp 13 29 F wgate T base gate F tp
13 29 F tq 13 29 T ka 5 13 4 T"

/-- Names, chunk 22. -/
noncomputable def namesEIGHT22 : List W := prefix_terms% W V "
wgate F base tq 13 20 F wgate T base gate F tp 13 20 F tq 13 20 T ka 5 13 6 T tfail 5 13 1 [ 0 2 5 4 ] ty 5 13 1 2 4 0
5 wgate F base kv 5 5 14 F wgate T base gate F kv 5 5 14 F ng kv 5 5 14 T rh 5 14 5 T wgate F base ng kv 5 10 14 F
wgate T base gate F kv 5 10 14 F ng kv 5 10 14 T rh 5 14 10 F wgate F base ng kv 5 14 19 F wgate T base gate F kv 5 14
19 F ng kv 5 14 19 T rh 5 14 19 T wgate F base ng kv 5 14 20 F wgate T base gate F kv 5 14 20 F ng kv 5 14 20 T rh 5
14 20 T wgate F base tp 11 14 F wgate T base gate F tp 11 14 F tq 11 14 T ka 5 14 0 F wgate F base tp 14 24 F wgate T
base gate F tp 14 24 F tq 14 24 T ka 5 14 1 F wgate T base gate F tp 14 24 F tq 14 24 T ka 5 14 1 T wgate F base tq 14
24 F wgate T base gate F tp 14 24 F tq 14 24 T ka 5 14 1 T wgate F base tp 13 14 F wgate T base gate F tp 13 14 F tq
13 14 T ka 5 14 2 T wgate F base tp 14 17 F wgate T base gate F tp 14 17 F tq 14 17 T ka 5 14 3 F wgate F base tq 14
29 F wgate T base gate F tp 14 29 F tq 14 29 T ka 5 14 4 T wgate F base tp 14 20 F wgate T base gate F tp 14 20 F tq
14 20 T ka 5 14 6 T qv 1 174 0 1 T qv 1 174 0 20 T qv 1 174 0 13 T wgate F wgate F base ng kv 5 14 20 F wgate T base
gate F kv 5 14 20 F ng kv 5 14 20 T rh 5 14 20 T T qv 1 174 0 20 T wgate F wgate F wgate F base kv 5 14 20 F wgate T
base gate F kv 5 14 20 F ng kv 5 14 20 T rh 5 14 20 F T qv 1 174 0 20 F F wgate F wgate F base ng kv 5 14 20 F wgate T
base gate F kv 5 14 20 F ng kv 5 14 20 T rh 5 14 20 T T qv 1 174 0 20 T wgate F wgate F base ng kv 5 14 20 F wgate T
base gate F kv 5 14 20 F ng kv 5 14 20 T rh 5 14 20 T T qv 1 174 0 13 T wgate F wgate F wgate F base kv 5 14 20 F
wgate T base gate F kv 5 14 20 F ng kv 5 14 20 T rh 5 14 20 F T qv 1 174 0 13 F F wgate F wgate F base ng kv 5 14 20 F
wgate T base gate F kv 5 14 20 F ng kv 5 14 20 T rh 5 14 20 T T qv 1 174 0 13 T wgate F wgate F base kv 5 5 14 F wgate
T base gate F kv 5 5 14 F ng kv 5 5 14 T rh 5 14 5 T T qv 1 174 0 1 T wgate F wgate F wgate F base kv 5 5 14 F wgate T
base gate F kv 5 5 14 F ng kv 5 5 14 T rh 5 14 5 T T qv 1 174 0 1 T F wgate F wgate F base ng kv 5 5 14 F wgate T base
gate F kv 5 5 14 F ng kv 5 5 14 T rh 5 14 5 F T qv 1 174 0 1 F qv 1 174 1 8 T qv 1 174 3 8 F qv 1 174 8 13 F qv 1 174
8 20 F wgate F wgate F base ng kv 5 14 20 F wgate T base gate F kv 5 14 20 F ng kv 5 14 20 T rh 5 14 20 T T qv 1 174 8
20 F wgate F wgate F wgate F base kv 5 14 20 F wgate T base gate F kv 5 14 20 F ng kv 5 14 20 T rh 5 14 20 F T qv 1
174 8 20 T F wgate F wgate F base ng kv 5 14 20 F wgate T base gate F kv 5 14 20 F ng kv 5 14 20 T rh 5 14 20 T T qv 1
174 8 20 F wgate F wgate F base kv 5 5 14 F wgate T base gate F kv 5 5 14 F ng kv 5 5 14 T rh 5 14 5 T T qv 1 174 1 8
T wgate F wgate F wgate F base kv 5 5 14 F wgate T base gate F kv 5 5 14 F ng kv 5 5 14 T rh 5 14 5 T T qv 1 174 1 8 T
F wgate F wgate F base ng kv 5 5 14 F wgate T base gate F kv 5 5 14 F ng kv 5 5 14 T rh 5 14 5 F T qv 1 174 1 8 F
wgate F wgate F base ng kv 5 14 20 F wgate T base gate F kv 5 14 20 F ng kv 5 14 20 T rh 5 14 20 T T qv 1 174 8 13 F
wgate F wgate F wgate F base kv 5 14 20 F wgate T base gate F kv 5 14 20 F ng kv 5 14 20 T rh 5 14 20 F T qv 1 174 8
13 T F wgate F wgate F base ng kv 5 14 20 F wgate T base gate F kv 5 14 20 F ng kv 5 14 20 T rh 5 14 20 T T qv 1 174 8
13 F wgate F wgate F base ng kv 5 14 19 F wgate T base gate F kv 5 14 19 F ng kv 5 14 19 T rh 5 14 19 T T qv 1 174 3 8
F wgate F wgate F wgate F base kv 5 14 19 F wgate T base gate F kv 5 14 19 F ng kv 5 14 19 T rh 5 14 19 F T qv 1 174 3
8 T F wgate F wgate F base ng kv 5 14 19 F wgate T base gate F kv 5 14 19 F ng kv 5 14 19 T rh 5 14 19 T T qv 1 174 3
8 F wgate F wgate F base kv 5 5 14 F wgate T base gate F kv 5 5 14 F ng kv 5 5 14 T rh 5 14 5 T T qv 1 174 3 8 F wgate
F wgate F wgate F base kv 5 5 14 F wgate T base gate F kv 5 5 14 F ng kv 5 5 14 T rh 5 14 5 T T qv 1 174 3 8 F F wgate
F wgate F base ng kv 5 5 14 F wgate T base gate F kv 5 5 14 F ng kv 5 5 14 T rh 5 14 5 F T qv 1 174 3 8 T qv 1 174 0
10 T wgate F wgate F base ng kv 5 10 14 F wgate T base gate F kv 5 10 14 F ng kv 5 10 14 T rh 5 14 10 F T qv 1 174 0
10 T wgate F wgate F wgate F base kv 5 10 14 F wgate T base gate F kv 5 10 14 F ng kv 5 10 14 T rh 5 14 10 T T qv 1
174 0 10 F F wgate F wgate F base ng kv 5 10 14 F wgate T base gate F kv 5 10 14 F ng kv 5 10 14 T rh 5 14 10 F T qv 1
174 0 10 T sf 1 5 14 0 [ 0 1 6 5 2 ] qv 1 174 8 10 F wgate F wgate F base ng kv 5 10 14 F wgate T base gate F kv 5 10
14 F ng kv 5 10 14 T rh 5 14 10 F T qv 1 174 8 10 F wgate F wgate F wgate F base kv 5 10 14 F wgate T base gate F kv 5
10 14 F ng kv 5 10 14 T rh 5 14 10 T T qv 1 174 8 10 T F wgate F wgate F base ng kv 5 10 14 F wgate T base gate F kv 5
10 14 F ng kv 5 10 14 T rh 5 14 10 F T qv 1 174 8 10 F sf 1 5 14 0 [ 0 2 5 6 1 4 ] base gate F kv 5 15 16 F ng kv 5 15
16 wgate F base kv 5 2 16 F wgate T base gate F kv 5 2 16 F ng kv 5 2 16 T rh 5 16 2 T wgate F base kv 5 7 16 F wgate
T base gate F kv 5 7 16 F ng kv 5 7 16 T rh 5 16 7 T wgate T base gate F kv 5 9 16 F ng kv 5 9 16 T rh 5 16 9 T wgate
T base gate F kv 5 15 16 F ng kv 5 15 16 T rh 5 16 15 T wgate F base kv 5 15 16 F wgate T base gate F kv 5 15 16 F ng
kv 5 15 16 T rh 5 16 15 T wgate F base ng kv 5 16 17 F wgate T base gate F kv 5 16 17 F ng kv 5 16 17 T rh 5 16 17 T
wgate F base tq 11 16 F wgate T base gate F tp 11 16 F tq 11 16 T ka 5 16 0 T wgate F base tp 16 24 F wgate T base
gate F tp 16 24 F tq 16 24 T ka 5 16 1 F wgate F base tp 13 16 F wgate T base gate F tp 13 16 F tq 13 16 T ka 5 16 2 T
wgate F base tp 16 17 F wgate T base gate F tp 16 17 F tq 16 17 T ka 5 16 3 F wgate F base tp 16 29 F wgate T base
gate F tp 16 29 F tq 16 29 T ka 5 16 4 F wgate F base tq 16 20 F wgate T base gate F tp 16 20 F tq 16 20 T ka 5 16 6 F
qv 1 176 0 7 F qv 1 176 0 17 F qv 1 176 0 20 T qv 1 176 3 7 T wgate F wgate F base kv 5 7 16 F wgate T base gate F kv
5 7 16 F ng kv 5 7 16 T rh 5 16 7 T T qv 1 176 3 7 T wgate F wgate F wgate F base kv 5 7 16 F wgate T base gate F kv 5
7 16 F ng kv 5 7 16 T rh 5 16 7 T T qv 1 176 3 7 T F wgate F wgate F base ng kv 5 7 16 F wgate T base gate F kv 5 7 16
F ng kv 5 7 16 T rh 5 16 7 F T qv 1 176 3 7 F qv 1 176 3 20 T qv 1 176 3 17 F wgate F wgate F base ng kv 5 16 17 F
wgate T base gate F kv 5 16 17 F ng kv 5 16 17 T rh 5 16 17 T T qv 1 176 3 17 F wgate F wgate F wgate F base kv 5 16
17 F wgate T base gate F kv 5 16 17 F ng kv 5 16 17 T rh 5 16 17 F T qv 1 176 3 17 T F wgate F wgate F base ng kv 5 16
17 F wgate T base gate F kv 5 16 17 F ng kv 5 16 17 T rh 5 16 17 T T qv 1 176 3 17 F wgate F wgate F base ng kv 5 16
17 F wgate T base gate F kv 5 16 17 F ng kv 5 16 17 T rh 5 16 17 T T qv 1 176 3 20 T wgate F wgate F wgate F base kv 5
16 17 F wgate T base gate F kv 5 16 17 F ng kv 5 16 17 T rh 5 16 17 F T qv 1 176 3 20 F F wgate F wgate F base ng kv 5
16 17 F wgate T base gate F kv 5 16 17 F ng kv 5 16 17 T rh 5 16 17 T T qv 1 176 3 20 T qv 1 176 3 18 T wgate F wgate
F base kv 5 15 16 F wgate T base gate F kv 5 15 16 F ng kv 5 15 16 T rh 5 16 15 T T qv 1 176 3 18 T wgate F wgate F
wgate F base kv 5 15 16 F wgate T base gate F kv 5 15 16 F ng kv 5 15 16 T rh 5 16 15 T T qv 1 176 3 18 T F wgate F
wgate F base ng kv 5 15 16 F wgate T base gate F kv 5 15 16 F ng kv 5 15 16 T rh 5 16 15 F T qv 1 176 3 18 F qv 1 176
0 18 F qv 1 176 0 3 F wgate F wgate F base kv 5 2 16 F wgate T base gate F kv 5 2 16 F ng kv 5 2 16 T rh 5 16 2 T T qv
1 176 0 3 F wgate F wgate F wgate F base kv 5 2 16 F wgate T base gate F kv 5 2 16 F ng kv 5 2 16 T rh 5 16 2 T T qv 1
176 0 3 F F wgate F wgate F base ng kv 5 2 16 F wgate T base gate F kv 5 2 16 F ng kv 5 2 16 T rh 5 16 2 F T qv 1 176
0 3 T wgate F wgate F base kv 5 7 16 F wgate T base gate F kv 5 7 16 F ng kv 5 7 16 T rh 5 16 7 T T qv 1 176 0 3 F
wgate F wgate F wgate F base kv 5 7 16 F wgate T base gate F kv 5 7 16 F ng kv 5 7 16 T rh 5 16 7 T T qv 1 176 0 3 F F
wgate F wgate F base ng kv 5 7 16 F wgate T base gate F kv 5 7 16 F ng kv 5 7 16 T rh 5 16 7 F T qv 1 176 0 3 T sf 1 5
16 0 [ 0 1 3 6 5 4 ] wgate F base kv 5 4 16 F wgate T base gate F kv 5 4 16 F ng kv 5 4 16 T rh 5 16 4 F wgate F base
ng kv 5 9 16 F wgate T base gate F kv 5 9 16 F ng kv 5 9 16 T rh 5 16 9 T wgate F base ng kv 5 16 18 F wgate T base
gate F kv 5 16 18 F ng kv 5 16 18 T rh 5 16 18 F wgate F base ng kv 5 16 20 F wgate T base gate F kv 5 16 20 F ng kv 5
16 20 T rh 5 16 20 F wgate F base tq 11 16 F wgate T base gate F tp 11 16 F tq 11 16 T ka 5 16 0 F wgate F base tp 16
24 F wgate T base gate F tp 16 24 F tq 16 24 T ka 5 16 1 T wgate F base tp 13 16 F wgate T base gate F tp 13 16 F tq
13 16 T ka 5 16 2 F wgate F base tp 16 17 F wgate T base gate F tp 16 17 F tq 16 17 T ka 5 16 3 T wgate F base tp 16
29 F wgate T base gate F tp 16 29 F tq 16 29 T ka 5 16 4 T wgate F base tq 16 20 F wgate T base gate F tp 16 20 F tq
16 20 T ka 5 16 6 T wgate F wgate F base ng kv 5 16 20 F wgate T base gate F kv 5 16 20 F ng kv 5 16 20 T rh 5 16 20 F
T qv 1 176 0 20 T wgate F wgate F wgate F base kv 5 16 20 F wgate T base gate F kv 5 16 20 F ng kv 5 16 20 T rh 5 16
20 T T qv 1 176 0 20 F F wgate F wgate F base ng kv 5 16 20 F wgate T base gate F kv 5 16 20 F ng kv 5 16 20 T rh 5 16
20 F T qv 1 176 0 20 T wgate F wgate F base ng kv 5 9 16 F wgate T base gate F kv 5 9 16 F ng kv 5 9 16 T rh 5 16 9 T
T qv 1 176 0 7 F wgate F wgate F wgate F base kv 5 9 16 F wgate T base gate F kv 5 9 16 F ng kv 5 9 16 T rh 5 16 9 F T
qv 1 176 0 7 T F wgate F wgate F base ng kv 5 9 16 F wgate T base gate F kv 5 9 16 F ng kv 5 9 16 T rh 5 16 9 T T qv 1
176 0 7 F wgate F wgate F base ng kv 5 16 20 F wgate T base gate F kv 5 16 20 F ng kv 5 16 20 T rh 5 16 20 F T qv 1
176 0 17 F wgate F wgate F wgate F base kv 5 16 20 F wgate T base gate F kv 5 16 20 F ng kv 5 16 20 T rh 5 16 20 T T
qv 1 176 0 17 T F wgate F wgate F base ng kv 5 16 20 F wgate T base gate F kv 5 16 20 F ng kv 5 16 20 T rh 5 16 20 F T
qv 1 176 0 17 F wgate F wgate F base ng kv 5 16 18 F wgate T base gate F kv 5 16 18 F ng kv 5 16 18 T rh 5 16 18 F T
qv 1 176 0 18 F wgate F wgate F wgate F base kv 5 16 18 F wgate T base gate F kv 5 16 18 F ng kv 5 16 18 T rh 5 16 18
T T qv 1 176 0 18 T F wgate F wgate F base ng kv 5 16 18 F wgate T base gate F kv 5 16 18 F ng kv 5 16 18 T rh 5 16 18
F T qv 1 176 0 18 F wgate F wgate F base ng kv 5 16 18 F wgate T base gate F kv 5 16 18 F ng kv 5 16 18 T rh 5 16 18 F
T qv 1 176 0 3 F wgate F wgate F wgate F base kv 5 16 18 F wgate T base gate F kv 5 16 18 F ng kv 5 16 18 T rh 5 16 18
T T qv 1 176 0 3 T F wgate F wgate F base ng kv 5 16 18 F wgate T base gate F kv 5 16 18 F ng kv 5 16 18 T rh 5 16 18
F T qv 1 176 0 3 F wgate F wgate F base kv 5 4 16 F wgate T base gate F kv 5 4 16 F ng kv 5 4 16 T rh 5 16 4 F T qv 1
176 0 3 F wgate F wgate F wgate F base kv 5 4 16 F wgate T base gate F kv 5 4 16 F ng kv 5 4 16 T rh 5 16 4 F T qv 1
176 0 3 F F wgate F wgate F base ng kv 5 4 16 F wgate T base gate F kv 5 4 16 F ng kv 5 4 16 T rh 5 16 4 T T qv 1 176
0 3 T sf 1 5 16 1 [ 0 1 3 6 5 4 ] wgate F base kv 5 0 18 F wgate T base gate F kv 5 0 18 F ng kv 5 0 18 T rh 5 18 0 T
wgate F base kv 5 2 18 F wgate T base gate F kv 5 2 18 F ng kv 5 2 18 T rh 5 18 2 T wgate F base ng kv 5 15 18 F wgate
T base gate F kv 5 15 18 F ng kv 5 15 18 T rh 5 18 15 F wgate F base ng kv 5 16 18 F wgate T base gate F kv 5 16 18 F
ng kv 5 16 18 T rh 5 18 16 F wgate F base ng kv 5 17 18 F wgate T base gate F kv 5 17 18 F ng kv 5 17 18 T rh 5 18 17
F wgate F base ng kv 5 18 19 F wgate T base gate F kv 5 18 19 F ng kv 5 18 19 T rh 5 18 19 T wgate F base ng kv 5 18
20 F wgate T base gate F kv 5 18 20 F ng kv 5 18 20 T rh 5 18 20 T wgate T base gate F tp 11 18 F tq 11 18 T ka 5 18 0
T wgate F base tq 11 18 F wgate T base gate F tp 11 18 F tq 11 18 T ka 5 18 0 T wgate T base gate F tp 18 24 F tq 18
24 T ka 5 18 1 F wgate F base tp 18 24 F wgate T base gate F tp 18 24 F tq 18 24 T ka 5 18 1 F wgate T base gate F tp
18 24 F tq 18 24 T ka 5 18 1 T wgate F base tq 18 24 F wgate T base gate F tp 18 24 F tq 18 24 T ka 5 18 1 T wgate F
base tp 13 18 F wgate T base gate F tp 13 18 F tq 13 18 T ka 5 18 2 T wgate F base tp 17 18 F wgate T base gate F tp
17 18 F tq 17 18 T ka 5 18 3 F wgate F base tp 18 29 F wgate T base gate F tp 18 29 F tq 18 29 T ka 5 18 4 F wgate F
base tq 18 20 F wgate T base gate F tp 18 20 F tq 18 20 T ka 5 18 6 F tfail 5 18 0 [ 0 1 3 6 5 4 ] ty 5 18 0 0 3 1 6
ty 5 18 0 1 6 0 3 ty 5 18 0 0 3 1 5 ty 5 18 0 1 5 0 3 ty 5 18 0 0 3 1 4 ty 5 18 0 1 4 0 3 ty 5 18 0 0 6 1 5 ty 5 18 0
1 5 0 6 ty 5 18 0 0 6 1 4 ty 5 18 0 1 4 0 6 ty 5 18 0 0 5 1 4 ty 5 18 0 0 6 3 5 ty 5 18 0 3 5 0 6 ty 5 18 0 0 6 3 4 ty
5 18 0 3 4 0 6 ty 5 18 0 0 5 3 4 ty 5 18 0 0 5 6 4 ty 5 18 0 1 6 3 5 ty 5 18 0 3 5 1 6 ty 5 18 0 1 6 3 4 ty 5 18 0 3 4
1 6 ty 5 18 0 1 5 3 4 ty 5 18 0 1 5 6 4 ty 5 18 0 3 5 6 4 wgate F base ng kv 5 3 20 F wgate T base gate F kv 5 3 20 F
ng kv 5 3 20 T rh 5 20 3 T wgate F base ng kv 5 13 20 F wgate T base gate F kv 5 13 20 F ng kv 5 13 20 T rh 5 20 13 T
wgate F base ng kv 5 14 20 F wgate T base gate F kv 5 14 20 F ng kv 5 14 20 T rh 5 20 14 T wgate F base tp 11 20 F
wgate T base gate F tp 11 20 F tq 11 20 T ka 5 20 0 T wgate F base tp 20 24 F wgate T base gate F tp 20 24 F tq 20 24
T ka 5 20 1 T wgate F base tp 13 20 F wgate T base gate F tp 13 20 F tq 13 20 T ka 5 20 2 F wgate F base tp 17 20 F
wgate T base gate F tp 17 20 F tq 17 20 T ka 5 20 3 T wgate F base tp 20 29 F wgate T base gate F tp 20 29 F tq 20 29
T ka 5 20 4 T tfail 5 20 1 [ 0 2 5 6 4 ] ty 5 20 1 0 5 2 6 ty 5 20 1 0 5 2 4 ty 5 20 1 2 4 0 5 ty 5 20 1 0 6 2 4 ty 5
20 1 2 4 0 6 ty 5 20 1 5 4 0 6 ty 5 20 1 5 4 2 6 qv 1 192 1 13 T qv 1 193 3 8 F qv 1 193 11 17 T qv 1 193 11 17 F qv 1
198 13 18 F qv 1 198 7 18 F qv 1 198 11 18 T qv 1 198 8 18 F wgate F base kv 6 6 7 F wgate T base gate F kv 6 6 7 F ng
kv 6 6 7 T rh 6 6 7 T wgate F base ng kv 6 6 8 F wgate T base gate F kv 6 6 8 F ng kv 6 6 8 T rh 6 6 8 F wgate F base
kv 6 6 9 F wgate T base gate F kv 6 6 9 F ng kv 6 6 9 T rh 6 6 9 T wgate F base tp 6 22 F wgate T base gate F tp 6 22
F tq 6 22 T ka 6 6 0 T wgate F base tp 6 25 F wgate T base gate F tp 6 25 F tq 6 25 T ka 6 6 1 T wgate F base tp 6 18
F wgate T base gate F tp 6 18 F tq 6 18 T ka 6 6 2 T wgate F base tq 6 28 F wgate T base gate F tp 6 28 F tq 6 28 T ka
6 6 3 F wgate F base tp 6 19 F wgate T base gate F tp 6 19 F tq 6 19 T ka 6 6 4 F wgate F base tq 6 20 F wgate T base
gate F tp 6 20 F tq 6 20 T ka 6 6 5 F wgate F wgate F base kv 6 6 9 F wgate T base gate F kv 6 6 9 F ng kv 6 6 9 T rh
6 6 9 T T qv 1 198 13 18 F wgate F wgate F wgate F base kv 6 6 9 F wgate T base gate F kv 6 6 9 F ng kv 6 6 9 T rh 6 6
9 T T qv 1 198 13 18 F F wgate F wgate F base ng kv 6 6 9 F wgate T base gate F kv 6 6 9 F ng kv 6 6 9 T rh 6 6 9 F T
qv 1 198 13 18 T wgate F wgate F base kv 6 6 7 F wgate T base gate F kv 6 6 7 F ng kv 6 6 7 T rh 6 6 7 T T qv 1 198 7
18 F wgate F wgate F wgate F base kv 6 6 7 F wgate T base gate F kv 6 6 7 F ng kv 6 6 7 T rh 6 6 7 T T qv 1 198 7 18 F
F wgate F wgate F base ng kv 6 6 7 F wgate T base gate F kv 6 6 7 F ng kv 6 6 7 T rh 6 6 7 F T qv 1 198 7 18 T wgate F
wgate F base kv 6 6 7 F wgate T base gate F kv 6 6 7 F ng kv 6 6 7 T rh 6 6 7 T T qv 1 198 11 18 T wgate F wgate F
wgate F base kv 6 6 7 F wgate T base gate F kv 6 6 7 F ng kv 6 6 7 T rh 6 6 7 T T qv 1 198 11 18 T F wgate F wgate F
base ng kv 6 6 7 F wgate T base gate F kv 6 6 7 F ng kv 6 6 7 T rh 6 6 7 F T qv 1 198 11 18 F wgate F wgate F base ng
kv 6 6 8 F wgate T base gate F kv 6 6 8 F ng kv 6 6 8 T rh 6 6 8 F T qv 1 198 8 18 F wgate F wgate F wgate F base kv 6
6 8 F wgate T base gate F kv 6 6 8 F ng kv 6 6 8 T rh 6 6 8 T T qv 1 198 8 18 T F wgate F wgate F base ng kv 6 6 8 F
wgate T base gate F kv 6 6 8 F ng kv 6 6 8 T rh 6 6 8 F T qv 1 198 8 18 F sf 1 6 6 1 [ 1 3 2 5 4 ] wgate T base gate F
tp 19 22 F tq 19 22 T ka 6 19 0 F wgate T base gate F tp 19 22 F tq 19 22 T ka 6 19 0 T wgate F base kv 6 1 19 F wgate
T base gate F kv 6 1 19 F ng kv 6 1 19 T rh 6 19 1 F wgate F base ng kv 6 3 19 F wgate T base gate F kv 6 3 19 F ng kv
6 3 19 T rh 6 19 3 T wgate F base ng kv 6 5 19 F wgate T base gate F kv 6 5 19 F ng kv 6 5 19 T rh 6 19 5 T wgate F
base ng kv 6 11 19 F wgate T base gate F kv 6 11 19 F ng kv 6 11 19 T rh 6 19 11 T wgate F base tp 19 22 F wgate T
base gate F tp 19 22 F tq 19 22 T ka 6 19 0 T wgate F base tq 19 22 F wgate T base gate F tp 19 22 F tq 19 22 T ka 6
19 0 F wgate F base tq 19 25 F wgate T base gate F tp 19 25 F tq 19 25 T ka 6 19 1 F wgate F base tp 18 19 F wgate T
base gate F tp 18 19 F tq 18 19 T ka 6 19 2 T wgate F base tq 19 28 F wgate T base gate F tp 19 28 F tq 19 28 T ka 6
19 3 F wgate F base tp 19 20 F wgate T base gate F tp 19 20 F tq 19 20 T ka 6 19 5 T"

/-- Names, chunk 23. -/
noncomputable def namesEIGHT23 : List W := prefix_terms% W V "
tfail 6 19 1 [ 0 2 3 6 4 ] ty 6 19 1 0 3 2 6 ty 6 19 1 2 6 0 3 ty 6 19 1 0 3 2 4 ty 6 19 1 2 4 0 3 ty 6 19 1 2 4 0 6
ty 6 19 1 3 4 0 6 ty 6 19 1 3 4 2 6"

/-- The name chunks of core EIGHT. -/
noncomputable def chunksEIGHT : List (List W) := [namesEIGHT0, namesEIGHT1, namesEIGHT2, namesEIGHT3, namesEIGHT4, namesEIGHT5, namesEIGHT6,
  namesEIGHT7, namesEIGHT8, namesEIGHT9, namesEIGHT10, namesEIGHT11, namesEIGHT12, namesEIGHT13,
  namesEIGHT14, namesEIGHT15, namesEIGHT16, namesEIGHT17, namesEIGHT18, namesEIGHT19, namesEIGHT20,
  namesEIGHT21, namesEIGHT22, namesEIGHT23]

/-- Rows, chunk 0. -/
noncomputable def rowsEIGHT0 : List Nat := nats% "
0x6000300010004001200010000000200060019 0x11000f00000016 0xa000f00040002000b00000001000000060019
0xc001100040002000b00000001000000060019 0x19001700000016 0x16001500010002000d00030001000200060019
0x18001300010002000d00030001000200060019 0x1a000b00050000000b00000005000000060019
0x1c000d00050000000b00000005000000060019 0x25002300000016 0x31002f00000016 0x30002b00060000000700010003000000060019
0x2e002d00060000000700010003000000060019 0x2c002f00060000000700010003000000060019
0x2a003100060000000700010003000000060019 0x22001f00050014000b0000000500050019 0x24002100050014000b0000000500050019
0x3d003b00000016 0x4003d00060000001200010006000200060019 0x3c000500060000001200010006000200060019
0x14003f00030000000d00030005000200060019 0x370015004200000015 0x43004500000015 0x49004700000016
0x480033000100020011000d0003000500060019 0xa061d00000015 0x177000b061c00000015 0x61d061f00000015 0x61a061c061e00000015
0xc062100000015 0x178062300000015 0x6200622062400000015 0x17c062700000015 0xa062900000015 0x6260628062a00000015
0x17b000d062c00000015 0x62d062f00000015 0x17f0017063000000015 0x631063300000015 0x18063500000015 0x180063700000015
0x6340636063800000015 0x18063b00000015 0x16063d00000015 0x182063d00000015 0x1830017063c00000015 0x63d063f00000015
0x63a063c063e00000015 0x18064100000015 0x184064300000015 0x2b202ae0157000d000c0001000000080005000e 0x2b208c100000015
0x608c300000015 0x8c008c208c400000015 0x8c5015402bd0012000d0001000000080005000e 0x2b208c700000015 0x2208c900000015
0x8c608c808ca00000015 0x2408cd00000015 0x2c008cf00000015 0x8cc08ce08d000000015 0x2c208d300000015 0x5c08d500000015
0x8d208d408d600000015 0x2a9006708d800000015 0x8d908db00000015 0x1608dd00000015 0x2aa08df00000015 0x8dc08de08e000000015
0x2b7001708e200000015 0x8e308e500000015 0x2b1005f08e600000015 0x8e708e900000015 0x1808eb00000015 0x2c208ed00000015
0x38e02200012000d00040000000d0005000e 0x2ea024c011002b1000a000800060000000d0005000e 0x37d001b0af600000015
0xaf70af900000015 0x1c0afb00000015 0x38c0afd00000015 0xafa0afc0afe00000015 0x1c0b0100000015 0x1a0b0300000015
0xb000b020b0400000015 0x3940b0700000015 0x1a0b0900000015 0xb060b080b0a00000015
0x3960aff0074011100140012000d0000000d0005000e 0xaff0074010e039500140012000d0000000d0005000e
0xb0500760110039700140012000d0000000d0005000e 0x31e0166024b000b000600030001000d0005000e
0x31c0168024d000b000600030001000d0005000e 0xa13027e0169000b000700030001000d0005000e
0xa0d027c0167000b000700030001000d0005000e 0xa130166027d000b000700030001000d0005000e
0xa0d0168027f000b000700030001000d0005000e 0x27c01680a12000b000700030001000d0005000e 0x3900b0d00000015 0x380b0f00000015
0x13b513b700000015 0x13d2000a0000001d0003002b 0x13d3031713d400000015 0x13d513d700000015 0x1405023b140600000015
0x1407140900000015 0x140a00130003001d0003002b 0x140503d1140c00000015 0x140d140f00000015 0x140b0447141000000015
0x1411141300000015 0xaf003f143000000015 0x1431143300000015 0x142e1432000b0003001d0003002b
0x1434003f00110003001d0003002b 0x1435040b143600000015 0x1437143900000015 0x142f03d1143a00000015 0x143b143d00000015
0x142f040b143e00000015 0x143f144100000015 0x1c003e144500030000001d0003002b 0x1a0040144300030000001d0003002b
0x160168500000015 0xea168700000015 0x1755155e17d20001000b0006000c000100020006001f 0x35c195b00000015 0x15e195d00000015
0x195a195c195e00000015 0x160196100000015 0x35c196300000015 0x19601962196400000015
0x10e1695152b000100010000000d000100020006001f 0x169b16ff152d000100020000000d000100020006001f
0x16ab17051533000100060000000d000100020006001f 0x2eb00ed196600000015 0x1967196900000015
0x16c3153819680001000a0000000d000100020006001f 0x16cf1783153b0001000b0000000d000100020006001f 0x168196b00000015
0x10e196d00000015 0x196a196c196e00000015 0x196f153c00eb0001000d0000000d000100020006001f 0x38900eb197000000015
0x1971197300000015 0x16e915421972000100110000000d000100020006001f 0x38d00eb197400000015 0x1975197700000015
0x16ef15441976000100120000000d000100020006001f 0x1711154601b1000100020001000d000100020006001f
0x38c1c1d16570001001200100010000d00050006001f 0x2c5027d1c1e00000015 0x1c1f1c2100000015 0x2b21c2300000015
0x2941c2500000015 0x1c221c241c2600000015 0x1c2716021c2003e7000800070014000d00050006001f
0x160015e50006000200000005000500050022 0x160c160416090005000300020007000500050022
0x161416030004000300010008000500050022 0x161016190005000400010008000500050022 0x1646163b000600050002000d000500050022
0x16481637000600040002000e000500050022 0x164a163b000600050002000e000500050022 0x160c161f0005000300010010000500050022
0x160e16210005000300010010000500050022 0x1658161e16270006000500010010000500050022
0x1656164f0005000400030010000500050022 0x1654164d0005000400030010000500050022
0x15f015ec16330003000200000012000500050022 0x1638165016330004000300020012000500050022
0x1642165616330005000300020012000500050022 0x161b1c290014000000080005000000050024
0x162f1c2b00100000000b0005000000050024 0x1c2c15df162b15da15dc03e703e7000e0000000b0005000100070024 0x215b215d00000015
0x6eb2160015f000b000300810003002c 0x215f213a216200000015 0x2163216500000015 0x215f2140216600000015 0x2167216900000015
0x21612140216a00000015 0x216b216d00000015 0x21612142216e00000015 0x216f217100000015 0x142217201770011000300810003002c
0x21732142217400000015 0x2175217700000015 0x15da15dc217a00000015 0x15f415f6217c00000015 0x16041606217e00000015
0x1603218100000015 0x1611218300000015 0x1613218500000015 0x1615218700000015 0x1617218900000015 0x1619218b00000015
0x161b218d00000015 0x2ad218f00000015 0x2d1219100000015 0x1830df30005000200040006000100050010
0x17b0df50004000600050003000100050010 0x1830df70005000300040006000100050010
0xdf60df40df20df00dee0dec0dea0de80de60de40de20de00dde0ddc0dda0dd80dd60dd40dd20dd00dce0dcc0dca0dc80dc60dc40dc20dc00dbe0dbc0dbb00000011
0xd340d2b003c003a0063003100450057000100030012 0xd4a0d2d003c003a0063003100450056000100030012
0xd600d2f003c003a0063003100450052000100030012 0xd4a0d31003c003a00630030002e004d0056000100030012
0xce80d33003c003a00630030002e004d001f000100030012 0xcfe0d31003c003a00630030002e004d001b000100030012
0xd7c0d2d003c003a0063002f0045005e000100030012 0xce80d2f003c003a0063002f0045001f000100030012
0xcfe0d2d003c003a0063002f0045001b000100030012 0xd140d2b003c003a0063002f0045001a000100030012
0xd340cc1003b0063003100050057000100030012 0xd4a0cd9003b0063003100050056000100030012
0xd600cc1003b0063003100050052000100030012 0xd760cdb003b00630030002e000d005f000100030012
0xdba0cdd003b00630030002e000d005b000100030012 0xd340cdf003b00630030002e000d0057000100030012
0xd4a0cdd003b00630030002e000d0056000100030012 0xd760cc1003b0063002f0005005f000100030012
0x1df0dfd0005000300020001000300050010 0x1e30dff0002000100050003000300050010 0x1df0e010004000300020001000300050010
0x31f10f50005000300040002000d00050010 0x38110f50005000300040002000d00050010
0x10f410f210f010ee10ec10ea10e810e610e410e210e100000011 0x10e010df008900490018001600260007000d00030012
0x16910f90001000200030000000d00050010 0x31d10f90001000200030000000d00050010 0x27f10fb0003000000010002000d00050010
0x16910fd0004000200030000000d00050010 0x31d10fd0004000200030000000d00050010 0x16710ff0003000000040002000d00050010
0x1e310ff0003000000040002000d00050010 0x24d11010004000200010000000d00050010 0x16711030001000000040002000d00050010
0x1e311030001000000040002000d00050010 0x27f11050004000300010000000d00050010 0x1b111070001000000040003000d00050010
0x1e311070001000000040003000d00050010 0x27f11090004000300010002000d00050010 0x31d110b0001000200040003000d00050010
0x35b110b0001000200040003000d00050010 0x110a1108110611041102110010fe10fc10fa10f810f700000011
0x10f610dd008900490018001600260003000d00030012 0x10be10c5008900490018001600260001000d00030012
0x10c6107d00890049001700240027000d00030012 0x10e0107f00890049001700240007000d00030012
0x45914010004000500060002001d00050010 0x3af14030006000200040005001d00050010 0x45b14030006000200040005001d00050010
0x1402140013fe13fc13fa13f813f613f413f213f013ef00000011 0x13ba1415008900b200b000af00320029001d00030012
0x1a114190006000200030000001d00050010 0x359141b0003000000060002001d00050010 0x40b141b0003000000060002001d00050010
0x1a1141d0004000200030000001d00050010 0x359141f0003000000040002001d00050010 0x215141f0003000000040002001d00050010
0x1a114210004000200060000001d00050010 0x21514230006000000040002001d00050010 0x44714230006000000040002001d00050010
0x1c914250004000300060000001d00050010 0x40b14250004000300060000001d00050010 0x21514270006000000040003001d00050010
0x44714270006000000040003001d00050010 0x35914290004000300060002001d00050010 0x40b14290004000300060002001d00050010
0x379142b0006000200040003001d00050010 0x142a14281426142414221420141e141c141a1418141700000011
0x14161415008900b200b000af0032001b001d00030012 0x141214381440143c140e1408142d0001000300040000001d000000000007002a
0x13ee1399008900b100af0030003b001d00030012"

/-- Rows, chunk 1. -/
noncomputable def rowsEIGHT1 : List Nat := nats% "
0x460035000100020011000d0003000500060019 0x340047000100020011000d0003000500060019
0x1e004b000400020014000b0006000500060019 0xe001b00010000000500020001000000060009
0x10001d00010000000500020001000000060009 0x28003100020000000300020001000000060009
0x26002f00020000000300020001000000060009 0x2e002700020000000300020001000000060009
0x30002900020000000300020001000000060009 0x8003d00020000000600020001000000060009
0x6003b00020000000600020001000000060009 0x3a000700020000000600020001000000060009
0x3c000900020000000600020001000000060009 0x24004d00030002000600050002000000060009
0x4a002300030002000600050002000000060009 0x4c002500030002000600050002000000060009
0x40001900040000000500020001000000060009 0x3e001700040000000500020001000000060009
0x18004100040000000500020001000000060009 0x36004700050002000500030002000000060009
0x46003700050002000500030002000000060009 0x48003900050002000500030002000000060009 0x51004f00000016
0x290017005200000015 0x53005500000015 0x6400642064400000015 0x144064700000015 0x76064900000015 0x6460648064a00000015
0x142064d00000015 0x76064f00000015 0x64c064e065000000015 0x17e064b00ec017b001300120003000000010005000e
0x5e065300000015 0x17c065500000015 0x6520654065600000015 0x17a016601470012000d0004000000010005000e
0x178015a01510011000a0007000000010005000e 0x619016000ea05f0000e000b000a000000010005000e 0x1c065900000015
0x15e065b00000015 0x658065a065c00000015 0x15e065f00000015 0x160066100000015 0x65e0660066200000015 0x182066500000015
0x184066700000015 0x6640666066800000015 0x14d002b066a00000015 0x66b066d00000015 0x8ea08ec08ee00000015
0x2c5001708f000000015 0x8f108f300000015 0x2bf005f08f400000015 0x8f508f700000015 0x2c1005f08f800000015
0x8f908fb00000015 0x2c1006108fc00000015 0x8fd08ff00000015 0x2a802420100000a00080006000000080005000e
0x2b5001b090000000015 0x901090300000015 0x1c090500000015 0x2b6090700000015 0x2b7001b090600000015 0x907090900000015
0x9040906090800000015 0x1c090b00000015 0x2c2090d00000015 0x90a090c090e00000015 0x2c10075091000000015 0x911091300000015
0x2aa01560243000b00060003000100080005000e 0x26c01560914000b00070003000100080005000e 0x6a091700000015
0xb0c0b0e0b1000000015 0x31e02360168000d000b00050001000d0005000e 0x38900050b1200000015 0xb130b1500000015
0x39500050b1600000015 0xb170b1900000015 0x380024c0166035b000f000c00060001000d0005000e
0x35c024c01660383000f000c00060001000d0005000e 0x1680b1b00000015 0x480b1d00000015 0x1660b1d00000015
0xb1a0b1c0b1e00000015 0x1660b2100000015 0x1680b2300000015 0xb200b220b2400000015 0x37e0b2700000015 0x640b2900000015
0xb260b280b2a00000015 0x37d00630b2c00000015 0xb2d0b2f00000015 0x38900630b3000000015 0xb310b3300000015
0x37d00310b3400000015 0xb350b3700000015 0xb2b02ea016803930013000e000a0001000d0005000e 0x16841686168800000015
0x168168b00000015 0xea168d00000015 0x168a168c168e00000015 0xec169100000015 0x168169300000015 0x16901692169400000015
0x168f147a010f0001000d00010001000000000006001f 0x110169700000015 0x10e169900000015 0x16961698169a00000015
0x160169d00000015 0x15e169f00000015 0x169c169e16a000000015 0x14b010716a200000015 0x16a316a500000015
0x16a114aa16a40001000b00050001000000000006001f 0x11016a700000015 0x10e16a900000015 0x16a616a816aa00000015
0x17616ad00000015 0xfa16af00000015 0x16ac16ae16b000000015 0x15216b300000015 0x11c16b500000015
0x1937154801e3000100030001000d000100020006001f 0x17a1154c031d0001000b0001000d000100020006001f 0x27e197900000015
0x142197b00000015 0x1978197a197c00000015 0x197d15521940000100070003000d000100020006001f 0x2ec197f00000015
0x142198100000015 0x197e1980198200000015 0x1983155419520001000a0003000d000100020006001f 0x2eb0147198400000015
0x1985198700000015 0x176517d5155f0001000b0006000d000100020006001f 0x2ec198900000015 0x166198b00000015
0x1988198a198c00000015 0x198d1566015b0001000d000a000d000100020006001f 0x389015b198e00000015 0x198f199100000015
0x2ec199300000015 0x176199500000015 0x19921994199600000015 0x15c199900000015 0x38c199b00000015 0x1998199a199c00000015
0x1c2d15e015e2163315da15dc03e700120000000b0005000100060024 0x1c2e160916291604160603e703e7000d0007000b0005000100070024
0x1c30160b162916041606000103e7000d0007000b0005000100070024
0x1c3303e803ea162f0346034800310000000100100001000b0005000200080024
0x1c340385162f031e031c001a0001000100100002000b0005000200080024 0x163f1c3700100000000d0005000000050024
0x1c3815f3162915f415f600010001000b0003000d0005000100070024 0x1c3a163316291644164200010001000b0012000d0005000100070024
0x1c3b165c165a16411644164203e700110012000d0005000100060024
0x1c3d01dc01de15f7031c031e00170000000100030000000d0005000200080024
0x1c3c0321163b031c031e001703e703e7000e0000000d0005000200080024 0x163b1c3f000d0000000e0005000000050024
0x1c40030b162503c603c8003100010001000a0001000e0005000200080024 0x163f1c43000d000000100005000000050024
0x1c44161d162f161e162000010001000b000900100005000100070024 0x1c46163d163f164c164e00010001000d000f00100005000100070024
0x16331c49000b000000120005000000050024 0x1c4a163303300332001703e703e7000b000000120005000200080024
0x1c4d034603481633041a041c0031000003e7000b000100120005000200080024
0x1c4f034603481633041a041c0031000003e7000b000100120005000200080024 0x164b1c51000e000000140005000000050024
0x4301c5300000015 0x3301c5500000015 0x1c521c541c5600000015 0x39216801a3e00010012000d0013001200060006001f
0x2b1219300000015 0x2d9219900000015 0x2c5219b00000015 0x219721950003000000010008000500050025 0x161e162021c000000015
0x217b1c2d21c200000015 0x21c321c500000015 0x217f1c3121c600000015 0x217f1c2f21c800000015 0x1c3221cb00000015
0x21cd21cf00000015 0x34921cf00000015 0x1c351b9d21d000000015 0x21d121d300000015 0x32f21d500000015 0x35921d700000015
0x33921d900000015 0x106065d21df0001000000ab0003002c 0x15f321e100000015 0x15fb21e300000015 0x15ff21e500000015
0x21c921e700000015 0x21c721e900000015 0x161321eb00000015 0x161d21ed00000015 0x1e10e030002000100040003000300050010
0x1ed0e050004000300050001000300050010 0x1d50e070005000100040003000300050010 0x1e30e090004000200050001000300050010
0x1d50e0b0005000100040002000300050010 0x1e30e0d0004000200050003000300050010 0x1eb0e0f0005000300040002000300050010
0xe0e0e0c0e0a0e080e060e040e020e000dfe0dfc0dfb00000011 0xdfa0df90041005100060007000300030012
0xdfa0e1100410050004e000e0007000300030012 0x1d30e150005000300060001000300050010 0x1fd0e170006000100050003000300050010
0x1d30e190004000300060001000300050010 0x1f90e1b0006000100040003000300050010 0x1d30e1d0004000300050001000300050010
0x1f50e1f0005000100040003000300050010 0x1fd0e210004000600050001000300050010 0x1f50e230005000100040006000300050010
0x1fd0e250004000600050003000300050010 0x1f50e270005000300040006000300050010
0xe260e240e220e200e1e0e1c0e1a0e180e160e140e1300000011 0x1db0e2b0006000400050001000300050010
0x1fd0e2b0006000400050001000300050010 0x1f50e2d0005000100060004000300050010 0xe2c0e2a0e2900000011
0x10f6107d00890049001700240003000d00030012 0x11111110005000100060000000d00050010 0x2eb11110005000100060000000d00050010
0x22111130006000000050001000d00050010 0x39711130006000000050001000d00050010 0x11111150004000100060000000d00050010
0x2eb11150004000100060000000d00050010 0x1e311170006000000040001000d00050010 0x39311170006000000040001000d00050010
0x11111190004000100050000000d00050010 0x2dd11190004000100050000000d00050010 0x38d11190004000100050000000d00050010
0x1e3111b0005000000040001000d00050010 0x38f111b0005000000040001000d00050010 0x397111d0004000600050000000d00050010
0x38d111d0004000600050000000d00050010 0x1e3111f0005000000040006000d00050010 0x38f111f0005000000040006000d00050010
0x39711210004000600050001000d00050010 0x38d11210004000600050001000d00050010 0x2b111230005000100040006000d00050010
0x11221120111e111c111a11181116111411121110110f00000011 0x2eb11290005000100060000000d00050010
0x39511290005000100060000000d00050010 0x221112b0006000000050001000d00050010 0x141613b9008900b100af0030001b001d00030012
0x142c13b9008900b100af00300000001b0000001d000000060029 0x40b144d0004000300060002001d00050010
0x447144f0006000200040003001d00050010 0x40b14510005000300060002001d00050010 0x3af14530006000200050003001d00050010
0x42d14550005000300040002001d00050010 0x3af14570004000200050003001d00050010 0x44714590005000600040002001d00050010
0x3af145b0004000200050006001d00050010 0x447145d0005000600040003001d00050010 0x40b145f0004000300050006001d00050010
0x145e145c145a14581456145414521450144e144c144b00000011 0x144a14490088008600b100af0034001f001d00030012
0x141614470088008600b100af0034001b001d00030012 0x1c821ca10003000000060002000000010000000000080027
0x1c821ca30003000000040002000000010000000000080027 0x1c841ca50006000000040002000000010000000000080027
0x1c801ca70004000300060000000000010000000000080027 0x1c861ca90006000000040003000000010000000000080027
0x1c821cab0004000300060002000000010000000000080027 0x1c861cad0006000200040003000000010000000000080027
0x1cac1caa1ca81ca61ca41ca21ca01c9f0005000000010000000000050028
0x1c9e187a1c941c921c901c8e1c8803e70001001b00000001000000060018
0x1cd21cce1cd61cc21cca1cc61cd903e70002000300010001000100000007002a"

/-- Rows, chunk 2. -/
noncomputable def rowsEIGHT2 : List Nat := nats% "
0x48004e005400050002000300020001000000060009 0x5d005b00000016 0x560010001700060002000500020001000000060009
0xe0016005700060002000500020001000000060009 0x24006f00000015 0x18007100000015 0x6e0070007200000015
0x5e0073000f00060005000500020001000000060009 0x10007900000015 0x6007b00000015 0x78007a007c00000015 0xe007f00000015
0x6008100000015 0x7e0080008200000015 0x4c007d007700030002000600020001000000060009
0x4a0083007500030002000600020001000000060009 0x74007d004b00030002000600020001000000060009 0x89008700000016
0x48008f00000015 0xe009100000015 0x47000f009000000015 0x91009300000015 0x8e0090009200000015 0x10009500000015
0x48009700000015 0x150066c000700060003000100010005000e 0x15e014c000b00060003000100010005000e 0x2c066f00000015
0x15e067100000015 0x66e0670067200000015 0x6730150000b00070003000100010005000e 0x2c067500000015 0x162067700000015
0x6740676067800000015 0x1510037067a00000015 0x67b067d00000015 0x2c067f00000015 0x178068100000015 0x67e0680068200000015
0x1650037068400000015 0x685068700000015 0x38068900000015 0x16e068b00000015 0x688068a068c00000015 0x17f0037068e00000015
0x68f069100000015 0x1680160014a000d000b0005000100010005000e 0x68306790084067c0011000c0007000100010005000e
0x160069300000015 0x64069500000015 0x2b2091900000015 0x9160918091a00000015 0x2ad0031091c00000015 0x91d091f00000015
0x2ba02a80156091e0011000b000a000100080005000e 0x2c408cb02ad0014000d000b000100080005000e 0x2b1003d092000000015
0x921092300000015 0x2c202c00154092200140013000d000100080005000e 0x2b2092500000015 0xe092700000015
0x9240926092800000015 0x2b5000f092a00000015 0x92b092d00000015 0x2b9000f092e00000015 0x92f093100000015
0x2c001d402af0013000c0008000300080005000e 0x46093300000015 0x2aa093500000015 0x9320934093600000015
0x2b8093702b10011000d000b000700080005000e 0x86093900000015 0x2c2093b00000015 0x938093a093c00000015
0x8d108d702c903e7001400130001001600080006000f 0x38500310b3800000015 0xb390b3b00000015
0x37c031e000e000d000b0001000d0005000e 0x31e037f000e000d000b0001000d0005000e 0x380031c0169000f000d000b0001000d0005000e
0x3960022031f0014000d000b0001000d0005000e 0x396031c00250014000d000b0001000d0005000e
0x394031e00230014000d000b0001000d0005000e 0x22031c03950014000d000b0001000d0005000e
0x384039700140010000d0001000d0005000e 0x100b3d00000015 0x3860b3f00000015 0xb3c0b3e0b4000000015 0x38e0b4300000015
0xe0b4500000015 0xb420b440b4600000015 0x100b4900000015 0xe0b4b00000015 0xb480b4a0b4c00000015
0x392035c01e202b10013000c00080003000d0005000e 0x3940392038f0014001300120003000d0005000e
0x20031e03970014000d000b0004000d0005000e 0x2b0027c024c02eb000a000800070006000d0005000e
0x2ea02b0024a02dd000a000900080006000d0005000e 0x24c0b4f00000015 0x16b216b416b600000015
0x16b716b114c50001001100070001000000000006001f 0x11416b900000015 0x15616bb00000015 0x16b816ba16bc00000015
0x11016bf00000015 0x10e16c100000015 0x16be16c016c200000015 0x10816c500000015 0x16616c700000015 0x16c416c616c800000015
0x11016cb00000015 0x16016cd00000015 0x16ca16cc16ce00000015 0x16cf16c914d30001000d000b0001000000000006001f
0x171010716d000000015 0x16d116d300000015 0x15e16d500000015 0x16016d700000015 0x16d416d616d800000015
0x16d914d816d20001000f000b0001000000000006001f 0x17f010716da00000015 0x16db16dd00000015 0x16016df00000015
0x15e16e100000015 0x2eb017b199e00000015 0x199f19a100000015 0x199d156a19a000010012000a000d000100020006001f
0x195f157018040001000c000b000d000100020006001f 0x1965156e18080001000c000b000d000100020006001f 0x16019a300000015
0x15e19a500000015 0x19a219a419a600000015 0x16019a900000015 0x38c19a900000015 0x15e19ab00000015 0x19a819aa19ac00000015
0x182719ad157700010012000b000d000100020006001f 0x16019af00000015 0x15e19b100000015 0x19ae19b019b200000015
0x19b31578183200010013000b000d000100020006001f 0x39219b500000015 0x39019b700000015 0x19b419b619b800000015
0x19b91582017f00010013000d000d000100020006001f 0x1959154a19860001000a0001000d000400020006001f 0x31c19bb00000015
0x31e19bd00000015 0x19ba19bc19be00000015 0x4101c5900000015 0x4121c5b00000015 0x1c581c5a1c5c00000015
0x16f5166216f80001000100000014001200060006001f 0x4141c5f00000015 0x4121c6100000015 0x1c5e1c601c6200000015
0x1c63166c01f50001001400030014001200060006001f 0x36502591c6400000015 0x1c651c6700000015
0x19cf16761c660001000c00060014001200060006001f 0x1879167818720001000b00070014001200060006001f 0x40f03391c6800000015
0x1c691c6b00000015 0x1c57167e1c6a00010013000b0014001200060006001f 0x1c5d1682042f0001001300120014001200060006001f
0x42f017f1c6c00000015 0x1c6d1c6f00000015 0x18216661c6e0001001300010014001300060006001f 0x2c01c7100000015
0x3961c7300000015 0x1c701c721c7400000015 0x1b091c75167b0001000d00080014001300060006001f
0x166416630002000100000000000600050022 0x166a1668166d0006000500040003000600050022 0x162321ef00000015
0x162921f100000015 0x162d21f300000015 0x162f21f500000015 0x163121f700000015 0x163521f900000015 0x34621cc21fa00000015
0x34821ca21fc00000015 0x21d121ff00000015 0x32f220100000015 0x359220300000015 0x339220500000015 0x217d1c39225400000015
0x1c3d1b9d225600000015 0x2255225900000015 0x2257225b00000015 0x39f225d00000015 0x389225f00000015 0x3af226100000015
0x397226300000015 0x1601226900000015 0x1625226b00000015 0x1649226d00000015 0x164b226f00000015 0x321227100000015
0x1d90e310005000100060000000300050010 0xf10e330006000000050001000300050010 0x1d90e350002000100060000000300050010
0xf10e370006000000020001000300050010 0x1e30e390002000100050000000300050010 0xf10e3b0005000000020001000300050010
0x1e30e3d0002000600050000000300050010 0x1cd0e3f0005000000020006000300050010 0x1e30e410002000600050001000300050010
0x1d90e430005000100020006000300050010 0xe420e400e3e0e3c0e3a0e380e360e340e320e300e2f00000011
0xe120df9003f005100060027000300030012 0xe2e0e11003f0050004e000e0029000300030012 0xe280df9003f004f0006002f000300030012
0xe2e0df9003f004f00060029000300030012 0x2510e470006000200030000000600050010 0x2490e490003000000060002000600050010
0x1cf0e4b0004000200030000000600050010 0x2490e4d0003000000040002000600050010 0x1cf0e4f0004000200060000000600050010
0x14d0e510006000000040002000600050010 0x1cf0e530004000300060000000600050010 0x2510e550006000000040003000600050010
0x2490e570004000300060002000600050010 0x2510e590006000200040003000600050010 0x2eb112d0002000100060000000d00050010
0x37d112d0002000100060000000d00050010 0x10f112f0006000000020001000d00050010 0x167112f0006000000020001000d00050010
0x11310002000100050000000d00050010 0x10f11330005000000020001000d00050010 0x16711330005000000020001000d00050010
0x11350002000600050000000d00050010 0x23711370005000000020006000d00050010 0x16711370005000000020006000d00050010
0x11390002000600050001000d00050010 0x2eb113b0005000100020006000d00050010 0x395113b0005000100020006000d00050010
0x113a11381136113411321130112e112c112a1128112700000011 0x112611250089004800460019002c0029000d00030012
0x1b311410003000100060000000d00050010 0x38911410003000100060000000d00050010 0x10f11430006000000030001000d00050010
0x2ed11430006000000030001000d00050010 0x16911450002000100060000000d00050010 0x10f11470006000000020001000d00050010
0x2ed11470006000000020001000d00050010 0x16911490002000100030000000d00050010 0x27f114b0003000000020001000d00050010
0x169114d0002000600030000000d00050010 0x1cd8187a1cbe1cbc1cba1cb81cb603e70000001b00010001000100060029
0x1d081d121d0e1cfa1cf31cf71d021cfe1d1503e70000000300000002000100000007002a
0x1d14187c1cf01cee1cec1cea1ce81ce603e70000005a00000002000100060029 0x1d221d310004000300060001000100070000000000080027
0x1d301d2f0004000100070000000000050028 0x1d2e18821d2c1d2a1d281d261d2403e70001001800010007000000060018
0x1d3c1d6d00060001000300000000000b0000000000080027 0x1d3a1d6f00030000000600010000000b0000000000080027
0x1d3c1d7100050001000300000000000b0000000000080027 0x1d381d7300030000000500010000000b0000000000080027
0x1d3c1d7500040001000300000000000b0000000000080027 0x1d341d7700030000000400010000000b0000000000080027
0x1d401d7900050001000600000000000b0000000000080027 0x1d381d7b00060000000500010000000b0000000000080027
0x1d401d7d00040001000600000000000b0000000000080027 0x1d341d7f00060000000400010000000b0000000000080027
0x1d3e1d8100040001000500000000000b0000000000080027 0x1d341d8300050000000400010000000b0000000000080027
0x1d4c1d8500050003000600000000000b0000000000080027 0x1d361d8700060000000500030000000b0000000000080027
0x1d501d8900040003000600000000000b0000000000080027 0x1d361d8b00060000000400030000000b0000000000080027
0x1d4e1d8d00040003000500000000000b0000000000080027 0x1d361d8f00050000000400030000000b0000000000080027
0x1d4e1d9100040006000500000000000b0000000000080027"

/-- Rows, chunk 3. -/
noncomputable def rowsEIGHT3 : List Nat := nats% "
0x940096009800000015 0x660018009200050002000500030001000000060009 0x680093001900050002000500030001000000060009
0x660099001700050002000500030001000000060009 0x2e009b00000015 0x30009d00000015 0x9a009c009e00000015
0xa0009f003b00020000000600030001000000060009 0x7600aa00a300020001000600030001000000060009 0xb300b100000016
0xb200ae000f00060000000500040001000000060009 0x3d000f00b400000015 0xb500b700000015
0x74002400b600020000000600050001000000060009 0x74005e0024000f00050000000600050001000000060009 0x6400b900000015
0x4e00bb00000015 0xb800ba00bc00000015 0xbd0026006b00040000000400030002000000060009
0x62002800030001000400020001000000060009 0x28006500030001000400020001000000060009
0x620026006c00060001000400020001000000060009 0x62000800050004000400020001000000060009
0x8006500050004000400020001000000060009 0x620006005c00060004000400020001000000060009 0x6920694069600000015
0x168069900000015 0x64069b00000015 0x698069a069c00000015 0x17e069d008601570013000d0008000100010005000e
0x168015e0158000d000b0009000100010005000e 0x168069f00000015 0x16606a100000015 0x69e06a006a200000015 0x16606a500000015
0x16806a700000015 0x6a406a606a800000015 0x16a0168015f000e000d000b000100010005000e
0x16a01600167000e000d000b000100010005000e 0x166015e016b000e000d000b000100010005000e
0x17001660160000f000d000b000100010005000e 0x1660160016f000f000d000b000100010005000e
0x184015e05c60014000d000b000100010005000e 0x178015e017500110010000b000100010005000e 0x16006ab00000015
0x15e06ad00000015 0x6aa06ac06ae00000015 0x3a06b100000015 0x16006b300000015 0x6b006b206b400000015
0x4e02ca01d503e7000800030000001700080006000f 0x85902ba02cd0001001100070001001700080006000f
0x85902ca02b90001001100070001001700080006000f 0x2b802cc08da00010011000a0001001700080006000f
0x8e1092902d103e7000d000b0001001800080006000f 0x8ef02d008e800010014000d0001001800080006000f
0x7402d2010103e7000800000000001900080006000f 0x2c402d408f603e7001400120001001900080006000f
0x2c402d408fa03e7001400130001001900080006000f 0x2c202d208fe03e7001400130001001900080006000f
0x15602d607fe0001000300010000001b00080006000f 0x93d02d802b100010014000d0001001d00080006000f
0x1da02a80105000400010000000a0004000d 0x1aa015c02e3000300020000000a0004000d 0x2e202440271000300020001000a0004000d
0x2f202e202eb000500030002000a0004000d 0x2e205f10103000b000300010000000a0005000e
0x2e2010405f4000b000300010000000a0005000e 0x1d805fb02eb000d000300010000000a0005000e 0x24093f00000015 0x2ec094100000015
0x93e0940094200000015 0x66094700000015 0x2ec094900000015 0x9460948094a00000015 0x860b5100000015 0xb4e0b500b5200000015
0x2ea02b00b53000d000a00080006000d0005000e 0x39604ac024c035b0014000d000c0006000d0005000e
0x396038c024c00a900140012000d0006000d0005000e 0x31e0b5500000015 0x480b5700000015 0xb540b560b5800000015
0x3860b5b00000015 0x460b5d00000015 0xb5a0b5c0b5e00000015 0x3880b590011000d000b0007000d0005000e
0x3880b5f00110010000d0007000d0005000e 0x31c0b6100000015 0x860b6300000015 0xb600b620b6400000015 0xac0b6700000015
0x3860b6900000015 0xb660b680b6a00000015 0xac0b6d00000015 0x38c0b6f00000015 0xb6c0b6e0b7000000015 0x37d00b30b7200000015
0xb730b7500000015 0xb00b7700000015 0x16de16e016e200000015 0x16e314e016dc00010013000b0001000000000006001f
0x11016e500000015 0x10e16e700000015 0x16e416e616e800000015 0x17c16eb00000015 0x10e16ed00000015 0x16ea16ec16ee00000015
0x18416f100000015 0x12016f300000015 0x16f016f216f400000015 0x17b012916f600000015 0x16f716f900000015 0x1b216fb00000015
0x1b016fd00000015 0x16fa16fc16fe00000015 0x24a170100000015 0x24c170300000015 0x17001702170400000015 0x104170700000015
0x1ce170900000015 0x17061708170a00000015 0x168170d00000015 0x166170f00000015 0x170c170e171000000015 0x37e19c100000015
0x31819c300000015 0x19c019c219c400000015 0x365035b19c600000015 0x19c719c900000015
0x38e157e19c803e70012000c000d000c00020006001f 0x25419cb00000015 0x36819cd00000015 0x19ca19cc19ce00000015
0x3b819d100000015 0x31819d300000015 0x19d019d219d400000015 0x33019d700000015 0x33219d900000015 0x19d619d819da00000015
0x38e157a19c803e7000d000c0012000c00020006001f 0x33219dd00000015 0x10e19df00000015 0x19dc19de19e000000015
0x38c19e300000015 0x10e19e500000015 0x19e219e419e600000015 0x12019e7153d03e7000d00000012000d00020006001f
0x27e19e900000015 0x3f019eb00000015 0x167216770004000200010006000600050022 0x167016790003000200010007000600050022
0x1674167d0005000200010009000600050022 0x167c167a1681000500040001000d000600050022
0x166e166b0006000400000013000600050022 0x16651c7700060006000000030024
0x1c7901fa01fc1669041204140029000003e70003000500120006000200080024
0x1c78042f168304120414002903e700010013000500120006000200080024 0x16831c7b0012000000130006000000050024
0x1c7d018a018c166704360438002d000003e70001000000130006000200080024
0x1c7f018a018c166704360438002d000003e70001000000130006000200080024 0x146b1c8100000015 0x14751c8300000015
0x147d1c8500000015 0x14831c8700000015 0xec1c8a1c8c00000015 0x1511c8f00000015 0x1891c9100000015 0x15f1c9300000015
0x18b1c9500000015 0x1c8d1c890001000000000001000000050025 0x5ad1c96017f0013000300010003002c
0x1c98005b0013000100010003002c 0x1c9a05bc0013000b00010003002c 0x1801c9c05cc0013001100010003002c 0x1eb31c41227400000015
0x2275227700000015 0x3c9227700000015 0x37d227900000015 0x3b3227b00000015 0x3d3227d00000015 0x3bd227f00000015
0x22820b820014000000ae0003002c 0x22840af8000d000000ae0003002c 0x2283226e228600000015 0x2287228900000015
0x2285226e228a00000015 0x228b228d00000015 0x22812268228e00000015 0x228f229100000015 0x773229202b70008000100ae0003002c
0x22960b74000d000800ae0003002c 0x22980b9a0014000800ae0003002c 0x2299226e229a00000015 0x229b229d00000015
0x22932268229e00000015 0x229f22a100000015 0x2297226e22a200000015 0x22a322a500000015 0x2295226c22a600000015
0xe580e560e540e520e500e4e0e4c0e4a0e480e460e4500000011 0xe4400ab0001001b000600030012
0xe440e5b00aa00a80041001b000600030012 0x28b0e610006000200030000000700050010 0x1510e630003000000060002000700050010
0x1d30e650004000200030000000700050010 0x1510e670003000000040002000700050010 0x1d30e690004000200060000000700050010
0x1510e6b0006000000040002000700050010 0x1d30e6d0004000300060000000700050010 0x28b0e6f0006000000040003000700050010
0x2770e710004000300060002000700050010 0x28b0e730006000200040003000700050010
0xe720e700e6e0e6c0e6a0e680e660e640e620e600e5f00000011 0xe5e0e5d00a300290009001b000700030012
0xfd0e770004000100060000000700050010 0x1d10e790006000000040001000700050010 0x2910e790006000000040001000700050010
0xe780e760e7500000011 0xe740e5d00a3002900090012000700030012 0x28b0e7f0006000200030000000700050010
0x1510e810003000000060002000700050010 0x2870e830005000200030000000700050010 0x1510e850003000000050002000700050010
0x2830e870004000200030000000700050010 0x389114f0003000000020006000d00050010 0x31f114f0003000000020006000d00050010
0x2ed11510002000600030001000d00050010 0x24d11510002000600030001000d00050010 0x38911530003000100020006000d00050010
0x31f11530003000100020006000d00050010 0x11521150114e114c114a11481146114411421140113f00000011
0x113e113d0089004800460019002c0009000d00030012 0x108011250089004800460019002c0005000d00030012
0x10be110d0089004800460019002c0001000d00030012 0x2ed11570006000400050001000d00050010
0x38d11570006000400050001000d00050010 0x39711570006000400050001000d00050010 0x2b111590005000100060004000d00050010
0x38f11590005000100060004000d00050010 0x2eb11590005000100060004000d00050010 0x39511590005000100060004000d00050010
0x11581156115500000011 0x10e0115d00890048004600180016002e0007000d00030012
0x10f6115b00890048004600180016002e0003000d00030012 0x10c6113d0089004800460017002c0027000d00030012
0x10e011250089004800460017002c0007000d00030012 0x10f6110d0089004800460017002c0003000d00030012
0x110e107d0089004700190024002d000d00030012 0x1126107f00890047001900240029000d00030012
0x1d3a1d9300050000000400060000000b0000000000080027 0x1d4c1d9500050003000600010000000b0000000000080027
0x1d3c1d9700060001000500030000000b0000000000080027 0x1d501d9900040003000600010000000b0000000000080027
0x1d3c1d9b00060001000400030000000b0000000000080027 0x1d4e1d9d00040003000500010000000b0000000000080027
0x1d3c1d9f00050001000400030000000b0000000000080027 0x1d4e1da100040006000500010000000b0000000000080027
0x1d401da300050001000400060000000b0000000000080027 0x1d461da500040006000500030000000b0000000000080027
0x1d4c1da700050003000400060000000b0000000000080027
0x1da61da41da21da01d9e1d9c1d9a1d981d961d941d921d901d8e1d8c1d8a1d881d861d841d821d801d7e1d7c1d7a1d781d761d741d721d701d6e1d6c1d6b00060000000b0000000000050028
0x1d6a188a1d691d651d601d5e1d5a1d5600060041005a0000000b000000060018 0x1db41dc500050003000600020001000b0000000000080027
0x1dc41dc300040001000b0000000000050028 0x1db01dc900050001000600000001000b0000000000080027
0x1daa1dcb00060000000500010001000b0000000000080027 0x1db01dcd00020001000600000001000b0000000000080027
0x1da81dcf00060000000200010001000b0000000000080027 0x1dae1dd100020001000500000001000b0000000000080027
0x1da81dd300050000000200010001000b0000000000080027 0x1db21dd500020006000500000001000b0000000000080027
0x1da81dd700050000000200060001000b0000000000080027 0x1db21dd900020006000500010001000b0000000000080027
0x1dac1ddb00050001000200060001000b0000000000080027"

/-- Rows, chunk 4. -/
noncomputable def rowsEIGHT4 : List Nat := nats% "
0x1a00ad00010000000500040003000000060009 0x1a00ae00010000000500040003000000060009
0x2200ad00060005000500040003000000060009 0x2200ae00060005000500040003000000060009 0x2400bf00000015 0x2e00c100000015
0xbe00c000c200000015 0x31002300c400000015 0xc500c700000015 0xa2003a00c600020000000600050003000000060009
0xa200c3003d00020000000600050003000000060009 0x3a00c300a100020000000600050003000000060009
0x5a002400ae00060004000500040003000000060009 0x1800c900000015 0x2e00cb00000015 0xc800ca00cc00000015
0x4e00cd003700020000000500030002000100060009 0xb200cf00000015 0x4e00d100000015 0xce00d000d200000015
0xd30066001700040001000500030002000100060009 0x1000d500000015 0xe00d700000015 0xd400d600d800000015
0xd90018006900060003000500020001000000060009 0x48206b700000015 0x16206b900000015 0x6b606b806ba00000015
0x68d06bb01790011000f000c000100010005000e 0x15e0150013f000b00070003000200010005000e 0x1206bd00000015 0x16c06bf00000015
0x6bc06be06c000000015 0x151003506c400000015 0x6c506c700000015 0x16006c900000015 0x3206cb00000015 0x6c806ca06cc00000015
0x14406cf00000015 0x14206d100000015 0x6ce06d006d200000015 0x16006d500000015 0x2606d700000015 0x6d406d606d800000015
0x17806db00000015 0x2606dd00000015 0x6da06dc06de00000015 0x4606e100000015 0x14206e300000015 0x6e006e206e400000015
0x2e802a80245000c000800060000000a0005000e 0x1c094d00000015 0x2f0094f00000015 0x94c094e095000000015 0x6c095300000015
0x6a095500000015 0x9520954095600000015 0x95701d8015a000a000500030001000a0005000e 0x6c095900000015 0x272095b00000015
0x958095a095c00000015 0x2c095f00000015 0x2a096100000015 0x95e0960096200000015
0x963015a0271000b000700030001000a0005000e 0x6a096500000015 0x2e4096700000015 0x9640966096800000015 0x38096b00000015
0x36096d00000015 0x96a096c096e00000015 0x38097100000015 0x2e6097300000015 0x9700972097400000015 0x2e90037097600000015
0x3940b7900000015 0xb760b780b7a00000015 0x394038e02dc00140012000d0009000d0005000e
0x5150398016900010001000000000015000d0006000f 0x110027e039900010007000000000015000d0006000f
0x73d0a43039b03e7000b000100000015000d0006000f 0x827031e039903e7000b000600000015000d0006000f
0x8a1039a031d03e7000b000700000015000d0006000f 0x89b0398031f03e7000b000700000015000d0006000f
0x2b002ec039903e7000a000800010015000d0006000f 0x2b0039a02eb03e7000a000800010015000d0006000f
0x94b039c038900010011000a00010017000d0006000f 0xaef000e03a103e7000d000b00010018000d0006000f
0xaef039e001103e7000d000b00010018000d0006000f 0x10e03a207ba03e70003000000000019000d0006000f
0xaf5039603a303e70014001200010019000d0006000f 0xb25003003a70001000d00010000001a000d0006000f
0xb1f002e03a50001000d00010000001a000d0006000f 0xb1f03a600310001000d00010000001a000d0006000f
0x91b02ea03a903e7000a00080001001b000d0006000f 0x392039403ab03e7001400130001001c000d0006000f
0x390039603ad03e7001400130001001c000d0006000f 0x39003ae02eb00010013000a0000001d000d0006000f
0xb6500ac03b103e7000d000b0001001d000d0006000f 0xb6503ae00af03e7000d000b0001001d000d0006000f 0x1ad013f171200000015
0x1713171500000015 0x15e1490171403e7000b00020002000100000006001f 0x1b1013f171600000015 0x1717171900000015
0x1661492171803e7000d00020002000100000006001f 0x1b5013f171a00000015 0x171b171d00000015
0x16a1494171c03e7000e00020002000100000006001f 0x160171f00000015 0x15e172100000015 0x171e1720172200000015
0x160172500000015 0x15e172700000015 0x17241726172800000015 0x15f014d172a00000015 0x172b172d00000015
0x2461474172c0001000b00010006000100000006001f 0x249014d172e00000015 0x172f173100000015
0x16014b417300001000b00060006000100000006001f 0x14e173300000015 0x24c173500000015 0x17321734173600000015
0x166173714bb0001000d00060006000100000006001f 0x19e819ea19ec00000015 0x389028d19ee00000015 0x19ef19f100000015
0x2b219f300000015 0x2fa19f500000015 0x19f219f419f600000015 0x2ec19f900000015 0x2bc19fb00000015 0x19f819fa19fc00000015
0x2b219ff00000015 0x3301a0100000015 0x19fe1a001a0200000015 0x2ec1a0500000015 0x3b61a0700000015 0x1a041a061a0800000015
0x37d02f91a0a00000015 0x1a0b1a0d00000015 0x1a0915681a0c03e7000e000a0012000d00020006001f 0x2ec1a0f00000015
0x4121a1100000015 0x1a0e1a101a1200000015 0x39502f91a1400000015 0x1a151a1700000015
0x1a13156c1a1603e70014000a0012000d00020006001f 0x31e1a1900000015 0x146b1caf00000015 0x14751cb100000015
0x147f1cb300000015 0x14831cb500000015 0x1c8b1cb700000015 0x1511cb900000015 0x1891cbb00000015 0x15f1cbd00000015
0x18b1cbf00000015 0x1c9b1cb01cc000000015 0x1cc11cc300000015 0x1c991cae1cc400000015 0x1cc51cc700000015
0x1c991cb01cc800000015 0x1cc91ccb00000015 0x1c971cb21ccc00000015 0x1ccd1ccf00000015 0x1c971cae1cd000000015
0x1cd11cd300000015 0x1c9d1cb41cd400000015 0x1cd51cd700000015 0x14631cdb00000015 0x14891cdd00000015 0x148b1cdf00000015
0x148c148e1ce000000015 0x22a722a900000015 0x2295226822aa00000015 0x22ab22ad00000015 0x95122ae0113000a000000ae0003002c
0x22af226a22b000000015 0x22b122b300000015 0x22b7226a22b800000015 0x22b922bb00000015 0x164c164e22be00000015
0x15ef22c100000015 0x160d22c300000015 0x21c11c4522c400000015 0x22bf1c4722c600000015 0x22c722c900000015
0x165322cb00000015 0x32b22cd00000015 0x3e922cf00000015 0x38522d100000015 0x3df22d300000015 0x3ef22d500000015
0x3e522d700000015 0x22da0ba20011000000b00003002c 0x22dc0baa0014000000b00003002c 0x88322de01ed0007000300b00003002c
0x22df22c222e000000015 0x1510e890003000000040002000700050010 0x2930e8b0005000200060000000700050010
0x1510e8d0006000000050002000700050010 0x28f0e8f0004000200060000000700050010 0x1510e910006000000040002000700050010
0x28d0e930004000200050000000700050010 0x1510e950005000000040002000700050010 0x2930e970005000300060000000700050010
0x1a70e990006000000050003000700050010 0x28f0e9b0004000300060000000700050010 0x1a70e9d0006000000040003000700050010
0x28d0e9f0004000300050000000700050010 0x1a70ea10005000000040003000700050010 0x28d0ea30004000600050000000700050010
0x2930ea50005000000040006000700050010 0x27f0ea70005000300060002000700050010 0x28b0ea90006000200050003000700050010
0x27b0eab0004000300060002000700050010 0x28b0ead0006000200040003000700050010 0x27b0eaf0004000300050002000700050010
0x2870eb10005000200040003000700050010 0x27b0eb30004000600050002000700050010 0x2930eb50005000200040006000700050010
0x28b0eb70004000600050003000700050010 0x2930eb90005000300040006000700050010 0x113e107d00890047001900240009000d00030012
0x115410c500890047001800160026002f000d00030012 0x110e10dd00890047001800160026002d000d00030012
0x112610df008900470018001600260029000d00030012 0x1154107d0089004700170024002f000d00030012
0x11650006000200050000000d00050010 0x23711670005000000060002000d00050010 0x11690004000200050000000d00050010
0x1e3116b0005000000040002000d00050010 0x37d116d0004000200060000000d00050010 0x1e3116f0006000000040002000d00050010
0x39511710004000500060000000d00050010 0x1e311730006000000040005000d00050010 0x39511750004000500060002000d00050010
0x11770006000200040005000d00050010 0x1176117411721170116e116c116a116811661164116300000011
0x31d117b0006000200030000000d00050010 0x389117d0003000000060002000d00050010 0x31d117f0004000200030000000d00050010
0x1e311810003000000040002000d00050010 0x37d11830004000200060000000d00050010 0x1e311850006000000040002000d00050010
0x38911870004000300060000000d00050010 0x1e311890006000000040003000d00050010 0x389118b0004000300060002000d00050010
0x1dda1dd81dd61dd41dd21dd01dce1dcc1dca1dc81dc700050001000b0000000000050028
0x1dc6188a1dc01dbe1dbc1db81db603e7000100560001000b000000060018
0x1dc2188a1dc01dbe1dba1db81db603e70001005f0001000b000000060018 0x1de61dfb00060001000300000001000f0000000000080027
0x1de21dfd00030000000600010001000f0000000000080027 0x1de41dff00040001000300000001000f0000000000080027
0x1de41e0100040001000600000001000f0000000000080027 0x1dea1e0300060000000400010001000f0000000000080027
0x1de41e0500040003000600000001000f0000000000080027 0x1dea1e0700060000000400030001000f0000000000080027
0x1de81e0900040003000600010001000f0000000000080027 0x1dea1e0b00060001000400030001000f0000000000080027
0x1e0a1e081e061e041e021e001dfe1dfc1dfa1df900050001000f0000000000050028
0x1df8189a1df61df41df21df01dee1dec03e7000100650001000f000000060018 0x1e0c1e290003000000060002000000110000000000080027
0x1e0e1e2b0004000200030000000000110000000000080027 0x1e0c1e2d0003000000040002000000110000000000080027
0x1e101e2f0004000200060000000000110000000000080027 0x1e0c1e310006000000040002000000110000000000080027
0x1e101e330004000300060000000000110000000000080027 0x1e101e350004000300060002000000110000000000080027
0x1e341e321e301e2e1e2c1e2a1e281e270005000000110000000000050028
0x1e26189e1e241e1e1e1c1e1a1e181e1203e70001001b00000011000000060018
0x1e26189e1e251e231e1e1e1c1e1a1e181e1200060041001b00000011000000060018
0x1e3c1e4d0006000000050001000000000001000000080027"

/-- Rows, chunk 5. -/
noncomputable def rowsEIGHT5 : List Nat := nats% "
0x6800160036004f00030000000500030002000100060009 0x88001800b000060000000500040002000100060009 0x4b001700da00000015
0xdb00dd00000015 0x10005e00dc00030002000600050002000100060009 0x5600a600060002000600040003000100060009
0x88003600060002000500040003000200060009 0x6a0088003700040003000500040003000200060009 0x3800df00000015
0x3a00e100000015 0xde00e000e200000015 0x3a00e500000015 0x3600e700000015 0x3d003700e600000015 0xe700e900000015
0xe400e600e800000015 0x8c002e00e800020000000600050003000200060009 0x8c00e3003100020000000600050003000200060009
0x3000e9008d00020000000600050003000200060009 0x88003e00040000000600050004000200060009 0xed00eb000100000002000c
0xf300f1000300000002000c 0x1090107000b00000002000c 0x111010f000d00000002000c 0x1230121001200000002000c
0x14206e700000015 0xac06e900000015 0x6e606e806ea00000015 0x16806ed00000015 0x16606ef00000015 0x6ec06ee06f000000015
0x17e017c01440157001300120008000300010005000e 0x657015601420183001400120008000300010005000e
0x6c306c1014201670013000e000d000300010005000e 0x1e06f500000015 0x16606f500000015 0x2006f700000015 0x16806f700000015
0x6f406f606f800000015 0x18406f901610014000d000b000400010005000e 0x6f9015e01830014000d000b000400010005000e
0x14e06fb00000015 0xac06fd00000015 0x6fa06fc06fe00000015 0x1680160015a014d000d000b000a000600010005000e
0x15c070100000015 0x4ae070300000015 0x7000702070400000015 0x1840705015601510014000a0008000700010005000e
0x46070700000015 0x977097900000015 0x2ec097b00000015 0x4097d00000015 0x97a097c097e00000015
0x2f8097f015b0012000d00050001000a0005000e 0x2ec098100000015 0x64098300000015 0x9800982098400000015
0x2ea0969015a000d000b000a0001000a0005000e 0x2ec098700000015 0x30098900000015 0x2eb0031098800000015 0x989098b00000015
0x9860988098a00000015 0x2e098d00000015 0x2ec098f00000015 0x98c098e099000000015
0x2ee02ec02e3000e000d000b0001000a0005000e 0x2ec02e402f1000e000d000b0001000a0005000e
0x2f4096f02eb0011000d000b0001000a0005000e 0x94302e403030014000d000b0001000a0005000e 0x2f5000f099200000015
0x993099500000015 0x2eb001f099600000015 0x997099900000015 0x38803b0037d03e70011000e0001001d000d0006000f
0x1b4016c0321000300020000000e0004000d 0x2b6016c051b02f1000a000800010000000e0005000e 0x32100570b7c00000015
0xb7d0b7f00000015 0x3bd001b0b8000000015 0xb810b8300000015 0x3be0b8500000015 0x20b8700000015 0xb840b860b8800000015
0x3ba0b2b02b4075c0013000d00080001000e0005000e 0x38037e03b50011000e000d0001000e0005000e
0xb890004016c03b900140012000e0001000e0005000e 0x3b300490b8a00000015 0xb8b0b8d00000015 0x860b8f00000015
0x880b9100000015 0xb8e0b900b9200000015 0x3bb00b30b9400000015 0xb950b9700000015 0x3bd00b30b9800000015 0xb990b9b00000015
0xa4903c2074603e7000b000100000015000e0006000f 0x2b602ee03c303e7000a000800010015000e0006000f
0x5a103c8090203e70008000000000018000e0006000f 0x251014d173800000015 0x1739173b00000015
0x17814be173a0001001100060006000100000006001f 0x2490159173c00000015 0x173d173f00000015 0x160174100000015
0x15e174300000015 0x17401742174400000015 0x174514cc173e0001000b00090006000100000006001f 0x249015b174600000015
0x1747174900000015 0x160174b00000015 0x15e174d00000015 0x174a174c174e00000015
0x174f14ce17480001000b000a0006000100000006001f 0x160175100000015 0x15e175300000015 0x17501752175400000015
0x2490165175600000015 0x1757175900000015 0x246175b00000015 0x162175d00000015 0x175a175c175e00000015 0x160176100000015
0x24c176300000015 0x31c1a1b00000015 0x1a181a1a1a1c00000015 0x31e1a1f00000015 0x31c1a2100000015 0x1a1e1a201a2200000015
0x1a231572033303e7000d000b0012000d00020006001f 0x38a1a2500000015 0x3321a2700000015 0x1a241a261a2800000015
0x3321a2b00000015 0x3301a2d00000015 0x1a2a1a2c1a2e00000015 0x3321a3100000015 0x3301a3300000015 0x1a301a321a3400000015
0x3961a3700000015 0x38c1a3900000015 0x1a361a381a3a00000015 0x1a3b0414158503e70014000d0012000d00020006001f
0x40f038f1a3c00000015 0x1a3d1a3f00000015 0x157302b11a4000000015 0x1a411a4300000015 0x31e1a4500000015 0x31c1a4700000015
0x1ce1187f1ce200000015 0x1ce31ce500000015 0xef1ce700000015 0x13f1ce900000015 0x1a71ceb00000015 0x1bf1ced00000015
0x1ad1cef00000015 0x1c11cf100000015 0x1cf404620014000000020003002c 0x1cf6077e0014000700020003002c
0x1cf31ce41cf800000015 0x1cf91cfb00000015 0x1cf51cda1cfc00000015 0x1cfd1cff00000015 0x1cf71cda1d0000000015
0x1d011d0300000015 0x77d1d0401bd0014000300020003002c 0x1d051cdc1d0600000015 0x1d071d0900000015 0x1d0b1cde1d0c00000015
0x1d0d1d0f00000015 0x1d0b1cdc1d1000000015 0x1d111d1300000015 0x1dc01de1d1600000015 0x14c214c41d1800000015
0x22e122e300000015 0x22e40bb20014000300b00003002c 0x22e60bae0011000300b00003002c 0x22e722ca22e800000015
0x22e922eb00000015 0x22e522ca22ec00000015 0x22ed22ef00000015 0x22f122c822f200000015 0x22f322f500000015
0xba922f6011b0012000000b00003002c 0x7b322f805580003000000b00003002c 0x22f922c022fa00000015 0x22fb22fd00000015
0x22f922c222fe00000015 0x22ff230100000015 0x15fd230500000015 0x22c5230700000015 0x1657230900000015 0x1659230b00000015
0x32b230d00000015 0x3e9230f00000015 0x385231100000015 0x3df231300000015 0x3ef231500000015 0x3e5231700000015
0xeb80eb60eb40eb20eb00eae0eac0eaa0ea80ea60ea40ea20ea00e9e0e9c0e9a0e980e960e940e920e900e8e0e8c0e8a0e880e860e840e820e800e7e0e7d00000011
0xfd0ebf0005000100060000000700050010 0x2190ec10006000000050001000700050010 0x2950ec10006000000050001000700050010
0xfd0ec30004000100060000000700050010 0x1d10ec50006000000040001000700050010 0xfd0ec70004000100050000000700050010
0x1d10ec90005000000040001000700050010 0x2950ecb0004000600050000000700050010 0x28d0ecb0004000600050000000700050010
0x1d10ecd0005000000040006000700050010 0x2950ecf0004000600050001000700050010 0x28d0ecf0004000600050001000700050010
0x26d0ed10005000100040006000700050010 0xed00ece0ecc0eca0ec80ec60ec40ec20ec00ebe0ebd00000011
0xebc0ebb00a200a0002900490052000700030012 0xebc0e5d00a1002900090052000700030012
0xe7c0e7b00a100280026000d005b000700030012 0x1570ed70006000200030000000800050010 0x2ad0ed90003000000060002000800050010
0x1570edb0004000200030000000800050010 0x2ad0edd0003000000040002000800050010 0x1570edf0004000200060000000800050010
0x1d50ee10006000000040002000800050010 0x2c10ee10006000000040002000800050010 0x35b118d0006000200040003000d00050010
0x118c118a11881186118411821180117e117c117a117900000011 0x1162115f00880086004700170034003b000d00030012
0x1154116100880086004700170034002f000d00030012 0x1178116100880086004700170034001b000d00030012
0x107d0087004700170024003f000d00030012 0x17911970002000100030000001100050010 0x28b11990003000000020001001100050010
0x11f119b0005000100030000001100050010 0x3df119d0003000000050001001100050010 0x11f119f0004000100030000001100050010
0x3d511a10003000000040001001100050010 0x11f11a30005000100020000001100050010 0x38911a50002000000050001001100050010
0x11f11a70004000100020000001100050010 0x35f11a90002000000040001001100050010 0x11f11ab0004000100050000001100050010
0x1f111ad0005000000040001001100050010 0x1bb11af0005000300020000001100050010 0x38911b10002000000050003001100050010
0x1bb11b30004000300020000001100050010 0x35f11b50002000000040003001100050010 0x3df11b70004000300050000001100050010
0x1f111b90005000000040003001100050010 0x38911bb0004000200050000001100050010
0x1e3c1e4f0006000000020001000000000001000000080027 0x1e3e1e510005000000020001000000000001000000080027
0x1e3a1e530002000600050000000000000001000000080027 0x1e3e1e550005000000020006000000000001000000080027
0x1e3c1e570002000600050001000000000001000000080027 0x1e3e1e590005000100020006000000000001000000080027
0x1e581e561e541e521e501e4e1e4c1e4b0005000000000001000000050028
0x1e4a191e1e481e461e441e421e4003e70002005600000000000100060018 0x1e5c1e6d0006000200030000000100030001000000080027
0x1e5a1e6f0003000000060002000100030001000000080027 0x1e5c1e710004000200030000000100030001000000080027
0x1e5e1e730004000200060000000100030001000000080027 0x1e5e1e750004000300060000000100030001000000080027
0x1e5e1e770004000300060002000100030001000000080027 0x1e5c1e790006000200040003000100030001000000080027
0x1e781e761e741e721e701e6e1e6c1e6b0005000100030001000000050028
0x1e6a19201e681e661e641e621e6003e70002006400010003000100060018 0x1e7a1e930005000300020001000000080001000000080027
0x1e7c1e950002000100050003000000080001000000080027 0x1e7c1e970002000100040003000000080001000000080027
0x1e7e1e990005000100040003000000080001000000080027 0x1e7e1e9b0005000100040002000000080001000000080027
0x1e7c1e9d0004000200050003000000080001000000080027 0x1e7e1e9f0005000300040002000000080001000000080027
0x1e9e1e9c1e9a1e981e961e941e921e910005000000080001000000050028"

/-- Rows, chunk 6. -/
noncomputable def rowsEIGHT6 : List Nat := nats% "
0x12b0129001400000002000c 0x1450143000300010002000c 0x1530151000700010002000c 0x1570155000800010002000c
0x15d015b000a00010002000c 0x161015f000b00010002000c 0x1690167000d00010002000c 0x1790177001100010002000c
0x181017f001300010002000c 0x1a1019f001d00010002000c 0x1e501e3000d00030002000c 0x24d024b000d00060002000c
0x2770275000b00070002000c 0x2ad02ab000b00080002000c 0x2b302b1000d00080002000c 0x2bb02b9001100080002000c
0x2c502c3001400080002000c 0x2e502e3000b000a0002000c 0x2ed02eb000d000a0002000c 0x31f031d000d000b0002000c
0x32f032d0011000b0002000c 0x33703350013000b0002000c 0x33b03390014000b0002000c 0x3590357001d000b0002000c
0x38b03890011000d0002000c 0x1610047070600000015 0x15e070900000015 0x707070b00000015 0x7060708070a00000015
0x46070d00000015 0x15e070d00000015 0x48070f00000015 0x160070f00000015 0x1610049070e00000015 0x70f071100000015
0x70c070e071000000015 0x48071500000015 0x174071700000015 0x7140716071800000015 0x15c071b00000015 0x48071d00000015
0x71a071c071e00000015 0x46072100000015 0x15b0047072000000015 0x15c072300000015 0x721072500000015 0x7200722072400000015
0x48072700000015 0x178072900000015 0x7260728072a00000015 0x30002e409980014000d000b0004000a0005000e
0x2e202a808ad000b000a00080007000a0005000e 0x48099b00000015 0x46099d00000015 0x99a099c099e00000015
0x2fd008d09a000000015 0x9a109a300000015 0x99f02ea02f500110010000d0007000a0005000e 0xac09a500000015 0x2f409a700000015
0x2f500af09a600000015 0x9a709a900000015 0x9a409a609a800000015 0x2ef00b109aa00000015 0x9ab09ad00000015
0x2f500b109ae00000015 0x9af09b100000015 0x30209b300000015 0xb209b500000015 0x9b209b409b600000015 0x30100b109b800000015
0x9b909bb00000015 0x2fc09a902e300130011000b000a000a0005000e 0x2eb004b09bc00000015 0x9bd09bf00000015
0x59f03c6090803e70008000000000018000e0006000f 0x90903c8059e03e70008000000000018000e0006000f
0xe03c60b7e03e7000e000b00010018000e0006000f 0x71303cc0b360001000d00010000001a000e0006000f
0x76303ce0b2e0001000d00010000001b000e0006000f 0x2b603d009ac0001000a00080000001d000e0006000f
0x2b403d20b960001001300080000001d000e0006000f 0x74d03d80a4c03e7000b000100000015000f0006000f
0x3860174022700050002000000100004000d 0x226017201ef000400030001000000100005000e
0x17204e30285000700030001000000100005000e 0x3860b9d00000015 0x580b9f00000015 0xb9c0b9e0ba000000015 0x3e00ba500000015
0x1a0ba700000015 0xba40ba60ba800000015 0x3df00410bac00000015 0xbad0baf00000015 0x3e500410bb000000015 0xbb10bb300000015
0x3de0046038500110010000d000700100005000e 0x9f70b4103e903e7000d000b0001001800100006000f
0xba1001603eb03e70010000d0001001800100006000f 0x71903ec0b3a0001000d00010000001a00100006000f 0x17601762176400000015
0x168176700000015 0x246176900000015 0x17661768176a00000015 0x178176d00000015 0x246176f00000015 0x176c176e177000000015
0x16891460010703e700010000000b000100000006001f 0x108177300000015 0x15e177500000015 0x17721774177600000015
0x160177900000015 0x108177b00000015 0x1778177a177c00000015 0x177d00ea146503e7000b0000000b000100000006001f
0x1777146400eb03e7000b0000000b000100000006001f 0x31e177f00000015 0x31c178100000015 0x177e1780178200000015
0x144178500000015 0x160178700000015 0x17841786178800000015 0x178901dc146d03e700030001000b000100000006001f
0x148178b00000015 0x160178d00000015 0x1a441a461a4800000015 0x15601a491a42000d000b0008000d0000000200060021
0x1534152f0004000100000000000200050022 0x1530152a153d0005000200000000000200050022
0x153e152c152f0004000300000000000200050022 0x15361532153d0005000200010000000200050022
0x1540153a153d0005000300020000000200050022 0x155015470003000200000002000200050022
0x155815490004000200000003000200050022 0x155c1539000600010000000a000200050022 0x1562156d000600050001000a000200050022
0x15741573000500030002000b000200050022 0x157615701573000500040002000b000200050022
0x157c1571000400030002000c000200050022 0x1564153c155b000500010000000d000200050022
0x155a154f000500020000000d000200050022 0x156615841565000600050001000d000200050022
0x1586158015830005000400020013000200050022 0x153d1a4b000d000000000002000000050024
0x1a4c01e3153d00f200f0000600010001000d000100000002000200080024
0x1a4e153d010e0110001b03e70001000d000500000002000200080024 0x15491a510001000000030002000000050024
0x1a5301360134152f020e020c0034000003e70000000300030002000200080024
0x1a5201991549020e020c0034000103e70001000300030002000200080024 0x154b1a5500010000000a0002000000050024
0x1d1918851d1a00000015 0x29602981d1c00000015 0x1d1d18871d1e00000015 0x188918631d2000000015 0x1d1b1d2300000015
0xfd1d2500000015 0x1511d2700000015 0x1d1f1d2900000015 0x1d211d2b00000015 0x29b1d2d00000015 0x15401561d3200000015
0x14651d3500000015 0x14911d3700000015 0x14a31d3900000015 0x14ab1d3b00000015 0x14c11d3d00000015 0x14cd1d3f00000015
0x14cf1d4100000015 0x14d214d41d4200000015 0x1d43188d1d4400000015 0x14d91d4700000015 0x14da14dc1d4800000015
0x1d49188f1d4a00000015 0x1d4b1d4d00000015 0x14df1d4f00000015 0x22dd230a231800000015 0x2319231b00000015
0x22d92306231c00000015 0x231d231f00000015 0x22db230a232000000015 0x2321232300000015 0x22f72308232400000015
0x2325232700000015 0x22f92308232800000015 0x2329232b00000015 0x22f92304232c00000015 0x232d232f00000015
0x15e1233300000015 0x15f1233500000015 0x1651233700000015 0x1657233900000015 0x165d233b00000015 0x165f233d00000015
0x1661233f00000015 0x1e391c4b234000000015 0x2341234300000015 0x1c4e234500000015 0x41a2344234600000015
0x1c4c234900000015 0x41c2348234a00000015 0x1a90ee30004000300060000000800050010 0x1d50ee50006000000040003000800050010
0x2c10ee50006000000040003000800050010 0x2ad0ee70004000300060002000800050010 0x2af0ee90006000200040003000800050010
0xee80ee60ee40ee20ee00ede0edc0eda0ed80ed60ed500000011 0xed40ed300b30012001b000800030012
0x2c10bbc0930092c02b502310eeb00010003000400000008000000000007002a 0xeea0ed300b300120000001b00000008000000060029
0x1010ef10005000100060000000800050010 0x2a90ef10005000100060000000800050010 0x21b0ef30006000000050001000800050010
0x1010ef50002000100060000000800050010 0x2a90ef50002000100060000000800050010 0x1550ef70006000000020001000800050010
0x2b10ef90002000100050000000800050010 0x1550efb0005000000020001000800050010 0x2b10efd0002000600050000000800050010
0x1550eff0005000000020006000800050010 0x2b10f010002000600050001000800050010 0x2a90f030005000100020006000800050010
0x2410f030005000100020006000800050010 0xf020f000efe0efc0efa0ef80ef60ef40ef20ef00eef00000011
0xeee0eed00b200b000320029000800030012 0x23302b708e408f20c1602a90f0503e70002000000000008000000000007002a
0x1f111bd0005000000040002001100050010 0x28b11bf0005000300020001001100050010 0x38911c10002000100050003001100050010
0x28b11c30004000300020001001100050010 0x35f11c50002000100040003001100050010 0x3df11c70004000300050001001100050010
0x2b911c90005000100040003001100050010 0x38911cb0004000200050001001100050010 0x2b911cd0005000100040002001100050010
0x38911cf0004000200050003001100050010 0x3d511d10005000300040002001100050010
0x11d011ce11cc11ca11c811c611c411c211c011be11bc11ba11b811b611b411b211b011ae11ac11aa11a811a611a411a211a0119e119c119a11981196119500000011
0x11941193003800360069002c0005001100030012 0x2bb11d50006000400050001001100050010 0x3f111d50006000400050001001100050010
0x3f711d70005000100060004001100050010 0x11d611d411d300000011 0x28b11db0005000300020001001100050010
0x32f11db0005000300020001001100050010 0x38911dd0002000100050003001100050010 0x28b11df0004000300020001001100050010
0x32f11df0004000300020001001100050010 0x32d11e10002000100040003001100050010 0x35f11e10002000100040003001100050010
0x28b11e30004000300050001001100050010 0x1e9019221e8e1e8d1e891e841e821e8000050022000700000008000100060018
0x1ed41eca1ece1ebd1ebb1ec41ed70001000300040000002e000100000007002a
0x1ed6192a1eb61eb41eb01eae1eac1eaa03e7000000640000002e000100060029
0x1ef21eb91ebf1ef61efa1eee1efd03e7000200000001002e000100000007002a
0x1efc192a1eea1ee81ee61ee41ee21ee003e7000000560001002e000100060029 0x1f081f190005000300020001000100120001000000080027
0x1f061f1b0002000100050003000100120001000000080027 0x1f081f1d0004000300020001000100120001000000080027
0x1f041f1f0002000100040003000100120001000000080027 0x1f041f210005000100040003000100120001000000080027
0x1f041f230005000100040002000100120001000000080027 0x1f081f250005000300040002000100120001000000080027
0x1f241f221f201f1e1f1c1f1a1f181f170005000100120001000000050028
0x1f16192c1f141f121f101f0e1f0c1f0a03e70002007800010012000100060018 0x1f321f490003000000060001000000000002000000080027
0x1f281f4b0003000000050001000000000002000000080027 0x1f261f4d0003000000040001000000000002000000080027
0x1f281f4f0006000000050001000000000002000000080027 0x1f261f510006000000040001000000000002000000080027
0x1f261f530005000000040001000000000002000000080027 0x1f321f550005000300060000000000000002000000080027
0x1f281f570006000000050003000000000002000000080027 0x1f321f590004000300060000000000000002000000080027
0x1f261f5b0006000000040003000000000002000000080027 0x1f301f5d0004000300050000000000000002000000080027"

/-- Rows, chunk 7. -/
noncomputable def rowsEIGHT7 : List Nat := nats% "
0x38f038d0012000d0002000c 0x39303910013000d0002000c 0x3f303f1001200110002000c 0x45c0001001500020017
0x45e0001001b00020017 0x4600003001d00020017 0xea00f800020001000000000004000d 0xea00f700020001000000000004000d
0xf0010000040001000000000004000d 0xf000ff00040001000000000004000d 0x10c00ec00f300040002000000000004000d
0xf4012600f100060004000000000004000d 0x1260100010500060004000100000004000d 0x10e0108011900050003000200000004000d
0x112011e010700060003000200000004000d 0x11e0108011500060003000200000004000d 0x1260128012300060005000400000004000d
0x1240122012900060005000400000004000d 0xfc00ea002b000700030001000000000005000e
0xec002a00fd000700030001000000000005000e 0xea002c00fb000700030001000000000005000e 0x18046500000015
0xed0019046400000015 0x16046700000015 0x465046900000015 0x1780166070a0011000d000b000700010005000e
0x178071101690011000d000b000700010005000e 0x176070b01670011000d000b000700010005000e
0x166071101770011000d000b000700010005000e 0x168070b01790011000d000b000700010005000e
0x17e05cd0160015100130011000b000700010005000e 0x178016607120011000e000d000700010005000e 0x160072d00000015
0x1610089072c00000015 0x86072f00000015 0x72d073100000015 0x72c072e073000000015 0x15e073300000015 0x86073500000015
0x7320734073600000015 0xac073900000015 0x166073b00000015 0x16700af073a00000015 0x73b073d00000015 0x738073a073c00000015
0xac073f00000015 0x168074100000015 0x16900af074000000015 0x741074300000015 0x73e0740074200000015
0x2fc02fa02e409be00130012000d000b000a0005000e 0x83902e4030503e7000b000600000015000a0006000f
0x1d80308054203e70003000000000017000a0006000f 0x2f60306006900010011000a00010017000a0006000f
0x2f40308006700010011000a00010017000a0006000f 0x945030a099403e70011000b00010018000a0006000f
0x725098b030f0001000d00010000001a000a0006000f 0x71f030e098a0001000d00010000001a000a0006000f
0x991030e07240001000d00010000001a000a0006000f 0x95d0026030d0001000a00070001001a000a0006000f
0x9850310076c0001000d00010000001b000a0006000f 0x272031400a103e7000a00070000001c000a0006000f
0x2f8031209a203e7001300120001001c000a0006000f 0x2e2031609a803e70011000b0001001d000a0006000f
0x1ac0160000300020000000b0004000d 0x16001af000300020000000b0004000d 0x318015e01dd000400020000000b0004000d
0x21c0160031d000500020000000b0004000d 0x31e0160021f000500020000000b0004000d 0x31c015e021d000500020000000b0004000d
0x2740247000300020001000b0004000d 0x2740248000300020001000b0004000d 0x2da031c0249000500020001000b0004000d
0x2ac02740327000400030001000b0004000d 0x2e20276032d000600030001000b0004000d
0xb6b03ee0a9203e7000d000b0001001d00100006000f 0x178011c025100020001000000110004000d
0x1ba032c017900030002000000110004000d 0x32e017801bb00030002000000110004000d 0x32c017601b900030002000000110004000d
0x32e0250028b00030002000100110004000d 0x2ba03d4028b00040003000100110004000d 0x2f4028a00060003000100110004000d
0x28a02f700060003000100110004000d 0x3b2032e00060003000200110004000d 0x38a03f0036100050004000200110004000d
0x3f0035e038900050004000200110004000d 0x3f403f203f700060005000400110004000d 0x32c0625011d000b00030001000000110005000e
0x32e061f011f000b00030001000000110005000e 0x32c011e061e000b00030001000000110005000e
0x35e01760389000d000c0001000000110005000e 0x3f001780ad00012000d0001000000110005000e 0x3f700090bb600000015
0xbb70bb900000015 0x2b900670bba00000015 0xbbb0bbd00000015 0x3f60bbf00000015 0x1a0bc100000015 0xbbe0bc00bc200000015
0x178a178c178e00000015 0x178f021c146f03e700040001000b000100000006001f 0x15f0151179000000015 0x1791179300000015
0x2741472179203e700070001000b000100000006001f 0x15e0160179400000015 0x1795147403e7000b0001000b000100000006001f
0x160179700000015 0x15e179900000015 0x17961798179a00000015 0x179b031a147703e7000c0001000b000100000006001f
0x168179d00000015 0x166179f00000015 0x179c179e17a000000015 0x16017a300000015 0x17617a500000015 0x17a217a417a600000015
0x15e17a900000015 0x179015f17a800000015 0x16017ab00000015 0x17a917ad00000015 0x17a817aa17ac00000015
0x17ad032c148303e700110001000b000100000006001f 0x17a7032e148103e700110001000b000100000006001f
0x17ad1480032f03e700110001000b000100000006001f 0x15551a5500030000000a0002000000050024
0x1a5703a603a41567030e030c003400000001000d0003000a0002000200080024 0x154d1a5900010000000b0002000000050024
0x15731a59000d0000000b0002000000050024 0x1a5a154d015e0160000303e703e700010000000b0002000200080024
0x1a5c155701de01dc0006000103e700030001000b0002000200080024
0x1a5e035b1571031c031e001b03e703e7000c0005000b0002000200080024
0x1a60017b154d033203300024000103e700010006000b0002000200080024 0x157f1a6300120000000c0002000000050024
0x1a6403a7157b03720370003403e703e7000d0003000c0002000200080024 0x1a691a670003000d0002000400040024
0x1a660137153d03a603a4003403e703e700000003000d0002000200080024
0x1a680199154f03a603a40034000103e700010003000d0002000200080024
0x1a6a0375157f04240422003600010001000c000400120002000200080024
0x1a6b0440043e1587042404220036000003e70013000400120002000200080024 0x30102711a6c00000015 0x1a6d1a6f00000015
0x29215a21a6e03e70014000a000a000700030006001f 0x2f5027b1a7000000015 0x1a711a7300000015
0x194b1588194403e7000300010011000700030006001f 0x3b301511a7400000015 0x1a751a7700000015 0x1781a7900000015
0x1761a7b00000015 0x14e11d5100000015 0x14e214e41d5200000015 0x1d5318911d5400000015 0x1071d5700000015
0x189317951d5800000015 0x1d591d5b00000015 0x189518631d5c00000015 0x2751d5f00000015 0x33f1d6100000015
0x18961d6300000015 0x3421d621d6400000015 0x3401d661d6800000015 0x14751da900000015 0x14a31dab00000015
0x14b51dad00000015 0x14cd1daf00000015 0x14cf1db100000015 0x1d451db300000015 0x1d551db500000015 0x1071db700000015
0x1d591db900000015 0x2751dbb00000015 0x1d5d1dbd00000015 0x33f1dbf00000015 0x1d671dc100000015 0x38d234d00000015
0x3f1234f00000015 0x42b235100000015 0x415235300000015 0x15f9238700000015 0x1647238900000015 0x164b238b00000015
0x339238d00000015 0x453238f00000015 0x395239100000015 0x3f7239300000015 0x459239500000015
0xec23a60534000d000100c00003002c 0x144015423a90008000300c10003002c 0x16023aa07760011000b00c10003002c
0x15e23ac07740011000b00c10003002c 0x23ae02530012000d00c60003002c 0x23b008200012000700c60003002c
0x23b20be40012000b00c60003002c 0x23b402530012000800c60003002c 0x167123b700000015 0x167323b900000015 0x167523bb00000015
0x25f23bd00000015 0x26323bf00000015 0xf040eed00b200b000320000002900000008000000060029
0xed40eed00b200b00032001b000800030012 0xeea0eed00b200b000320000001b00000008000000060029
0xeee0ed300b100120029000800030012 0xf040ed300b100120000002900000008000000060029 0x2e30f0b0006000200030000000a00050010
0x15b0f0d0003000000060002000a00050010 0x2f50f0d0003000000060002000a00050010 0x2e30f0f0004000200030000000a00050010
0x15b0f110003000000040002000a00050010 0x1d90f110003000000040002000a00050010 0x2ef0f130004000200060000000a00050010
0x2fd0f130004000200060000000a00050010 0x15b0f150006000000040002000a00050010 0x1d90f150006000000040002000a00050010
0x2f50f170004000300060000000a00050010 0x2fd0f170004000300060000000a00050010 0x1ab0f190006000000040003000a00050010
0x1d90f190006000000040003000a00050010 0x2f50f1b0004000300060002000a00050010 0x2fd0f1b0004000300060002000a00050010
0x2e30f1d0006000200040003000a00050010 0xf1c0f1a0f180f160f140f120f100f0e0f0c0f0a0f0900000011
0xf080f07006d0018001b000a00030012 0xf080f1f006c006a001c001b000a00030012 0x3df11e30004000300050001001100050010
0x2b911e50005000100040003001100050010 0x3f311e50005000100040003001100050010 0x38911e70004000200050001001100050010
0x2b911e90005000100040002001100050010 0x3f311e90005000100040002001100050010 0x38911eb0004000200050003001100050010
0x3d511ed0005000300040002001100050010 0x3f311ed0005000300040002001100050010
0x11ec11ea11e811e611e411e211e011de11dc11da11d900000011 0x11d81191003700680066002a0007001100030012
0x11d2118f003700670028002f001100030012 0x11d8118f0037006700280007001100030012 0x12311f30005000100060000001200050010
0x41511f50006000000050001001200050010 0x12311f70002000100060000001200050010 0x17b11f90006000000020001001200050010
0x12311fb0002000100050000001200050010 0x17b11fd0005000000020001001200050010 0x41511ff0002000600050000001200050010
0x17b12010005000000020006001200050010 0x41512030002000600050001001200050010 0x25312050005000100020006001200050010
0x12041202120011fe11fc11fa11f811f611f411f211f100000011 0x11f011ef008d000900440056001200030012
0x1f261f5f0005000000040003000000000002000000080027 0x1f341f610004000600050000000000000002000000080027
0x1f261f630005000000040006000000000002000000080027 0x1f321f650005000300060001000000000002000000080027
0x1f2c1f670006000100050003000000000002000000080027 0x1f321f690004000300060001000000000002000000080027
0x1f2a1f6b0006000100040003000000000002000000080027 0x1f301f6d0004000300050001000000000002000000080027
0x1f2a1f6f0005000100040003000000000002000000080027 0x1f341f710004000600050001000000000002000000080027
0x1f2a1f730005000100040006000000000002000000080027 0x1f341f750004000600050003000000000002000000080027
0x1f2e1f770005000300040006000000000002000000080027
0x1f761f741f721f701f6e1f6c1f6a1f681f661f641f621f601f5e1f5c1f5a1f581f561f541f521f501f4e1f4c1f4a1f481f470006000000000002000000050028
0x1f461a4a1f441f421f3e1f3c1f3a1f3603e70004002500000000000200060018 0x1f781f8b0001000200030000000100030002000000080027
0x1f7a1f8d0003000000010002000100030002000000080027 0x1f781f8f0004000200030000000100030002000000080027
0x1f781f910004000200010000000100030002000000080027 0x1f7a1f930004000300010000000100030002000000080027
0x1f7a1f950004000300010002000100030002000000080027 0x1f7c1f970001000200040003000100030002000000080027
0x1f961f941f921f901f8e1f8c1f8a1f890005000100030002000000050028
0x1f881a501f861f841f821f801f7e03e70004007c00010003000200060018 0x1fa01fb500050001000600000000000a0002000000080027"

/-- Rows, chunk 8. -/
noncomputable def rowsEIGHT8 : List Nat := nats% "
0x4640466046800000015 0xea046b00000015 0x16046d00000015 0xed0017046c00000015 0x46d046f00000015 0x46a046c046e00000015
0x10e00f20468000d00030001000000000005000e 0x11000f0046e000d00030001000000000005000e
0x10e046f00f1000d00030001000000000005000e 0x110046900f3000d00030001000000000005000e 0x5c047100000015 0x2c047300000015
0x4700472047400000015 0xfc047700000015 0x22047900000015 0x4760478047a00000015
0x11c010400ea00310011000a0001000000000005000e 0x11000ea010d000d000c0001000000000005000e 0x10e047d00000015
0x6047f00000015 0x47c047e048000000015 0x120048100eb0012000d0001000000000005000e
0x47b04630025001400070002000000000005000e 0xa048700000015 0xf6048900000015 0x16b00af074400000015 0x745074700000015
0xac074900000015 0x16e074b00000015 0x748074a074c00000015 0xac074f00000015 0x178075100000015 0x74e0750075200000015
0xac075500000015 0x180075700000015 0x7540756075800000015 0x16b0089075a00000015 0x75b075d00000015 0x86075f00000015
0x16c076100000015 0x75e0760076200000015 0x86076500000015 0x178076700000015 0x7640766076800000015 0x15b0089076a00000015
0x76b076d00000015 0xb0076f00000015 0x16c077100000015 0x76e0770077200000015 0x1780160016d0011000e000b000900010005000e
0x32c027402e3000600030001000b0004000d 0x2e202ac0335000600040001000b0004000d 0x31c032a000500030002000b0004000d
0x31c0329000500030002000b0004000d 0x320032e000600030002000b0004000d 0x32e0323000600030002000b0004000d
0x31e03180333000500040002000b0004000d 0x21e015e01df0004000300010000000b0005000e
0x2e401dc04f50161000a000300010000000b0005000e 0x31c01de0606000d000300010000000b0005000e
0x31e01dc0600000d000300010000000b0005000e 0x31c060101dd000d000300010000000b0005000e
0x31e060701df000d000300010000000b0005000e 0x1dc0607031d000d000300010000000b0005000e
0x31e015e031b000d000c00010000000b0005000e 0x318015e031d000d000c00010000000b0005000e 0x809c100000015 0x31e09c100000015
0x609c300000015 0x31c09c300000015 0x9c009c209c400000015 0x31c09c700000015 0x609c900000015 0x9c609c809ca00000015
0x33009cb015f0012000d00010000000b0005000e 0xbc30ba3001d001400110010000000110005000e
0x32e0176024f000b00060003000100110005000e 0x32c01780251000b00060003000100110005000e
0x2500176032d000b00060003000100110005000e 0xa1d028a0179000b00070003000100110005000e
0x28a01760a16000b00070003000100110005000e 0x28801780a1c000b00070003000100110005000e
0x3f201760b140012000d0005000100110005000e 0x35f00310bc400000015 0xbc50bc700000015 0x38900310bc800000015
0xbc90bcb00000015 0x3de032f00110010000b000100110005000e 0x3f6032e002300140011000b000100110005000e
0x32e02f6023804ab0011000b000a000500110005000e 0x3f7008d0bcc00000015 0xbcd0bcf00000015
0x3880b8c0011000e000d000700110005000e 0x3f700a30bd000000015 0xbd10bd300000015 0xac0bd500000015 0x3f00bd700000015
0xbd40bd60bd800000015 0x3f500b30bda00000015 0xbdb0bdd00000015 0x17a71482032d03e700110001000b000100000006001f
0x32e148217ac03e700110001000b000100000006001f 0x18017af00000015 0x15e17b100000015 0x17ae17b017b200000015
0x17b31484033503e700130001000b000100000006001f 0x18417b500000015 0x15e17b700000015 0x17b417b617b800000015
0x17b91486033903e700140001000b000100000006001f 0x235013f17ba00000015 0x17bb17bd00000015 0x14017bf00000015
0x31817c100000015 0x17be17c017c200000015 0x16017c500000015 0x15e17c700000015 0x17c417c617c800000015
0x17c9149c014303e7000b0003000b000100000006001f 0x32e17cb00000015 0x32c17cd00000015 0x17ca17cc17ce00000015
0x17cf14b017d003e700110005000b000100000006001f 0x175f17d314b903e7000c0006000b000100000006001f
0x17d314b6175803e7000c0006000b000100000006001f 0x1a781a7a1a7c00000015 0x1a7d15921a7603e7000e00010011000700030006001f
0x1781a7f00000015 0x1761a8100000015 0x1a7e1a801a8200000015 0x1a831594015103e7001100010011000700030006001f
0x35f023f1a8400000015 0x1a851a8700000015 0x185d159a1a8603e7000c00060011000700030006001f 0x2721a8900000015
0x3601a8b00000015 0x1a881a8a1a8c00000015 0x1a8d15a01a7203e7000c000a0011000700030006001f
0x19ed15b419f003e70012000d0011000700030006001f 0x3f5028b1a8e00000015 0x1a8f1a9100000015
0x29015ba1a9003e7001300110011000700030006001f 0x2b9015b1a9200000015 0x1a931a9500000015
0x19971590199003e7000d00010011000a00030006001f 0x2e41a9700000015 0x3601a9900000015 0x1a961a981a9a00000015
0x32d02e91a9c00000015 0x1a9d1a9f00000015 0x3431dc100000015 0x10e01101ddc00000015 0x14ee14f01dde00000015
0x1ddf189d1de000000015 0x14691de300000015 0x14a11de500000015 0x14af1de700000015 0x14cb1de900000015 0x1de11deb00000015
0x1171ded00000015 0x1711def00000015 0x2831df100000015 0x3d91df300000015 0x3271df500000015 0x3db1df700000015
0x14831e0d00000015 0x14eb1e0f00000015 0x14f31e1100000015 0x11d1e1300000015 0x17601781e1400000015
0x1e1518a11e1600000015 0x1e171e1900000015 0x2891e1b00000015 0x3fb1e1d00000015 0x32d1e1f00000015 0x25323c100000015
0x26923c300000015 0x25723c500000015 0x25923c700000015 0x23af23ba23c800000015 0x23c923cb00000015 0x23b123b623cc00000015
0x23cd23cf00000015 0x23b323b623d000000015 0x23d123d300000015 0x23b523b823d400000015 0x23d523d700000015
0x1c7e23db00000015 0x1c7c23dd00000015 0x166723df00000015 0x166b23e100000015 0x166f23e300000015 0x167f23e500000015
0x43623dc23e600000015 0x43823da23e800000015 0x43d23eb00000015 0x40f23ed00000015 0x44523ef00000015 0x42f23f100000015
0x5c12bd000600140012001500000005002e 0x2e50f230005000300020001000a00050010 0x2eb0f250002000100050003000a00050010
0x2e50f270004000300020001000a00050010 0x2710f290002000100040003000a00050010 0x2a90f290002000100040003000a00050010
0x2f30f2b0004000300050001000a00050010 0x2710f2d0005000100040003000a00050010 0x2a90f2d0005000100040003000a00050010
0x2eb0f2f0004000200050001000a00050010 0x2450f310005000100040002000a00050010 0x2a90f310005000100040002000a00050010
0x2eb0f330004000200050003000a00050010 0x2e50f350005000300040002000a00050010
0xf340f320f300f2e0f2c0f2a0f280f260f240f220f2100000011 0xf200f1f006c006a001c0007000a00030012
0xf200f07006b00180007000a00030012 0xf3d0002000100030000000b00050010 0x1070f3f0003000000020001000b00050010
0x32b0f410005000100030000000b00050010 0x1070f430003000000050001000b00050010 0x1df0f450004000100030000000b00050010
0x1070f470003000000040001000b00050010 0x21f0f490005000100020000000b00050010 0x2490f4b0002000000050001000b00050010
0x1df0f4d0004000100020000000b00050010 0x1f512090004000100060000001200050010 0x121120b0006000000040001001200050010
0x2fb120b0006000000040001001200050010 0x120a1208120700000011 0x120611ef008d000900440012001200030012
0x11f0120d008c008a0009004c0056001200030012 0x3f312110006000100030000001200050010 0x12112130003000000060001001200050010
0x1f512150004000100030000001200050010 0x12112170003000000040001001200050010 0x1f512190004000100060000001200050010
0x121121b0006000000040001001200050010 0x1f5121d0004000300060000001200050010 0x3f3121f0006000000040003001200050010
0x2bf12210004000300060001001200050010 0x3f312230006000100040003001200050010
0x12221220121e121c121a12181216121412121210120f00000011 0x120e120d008c008a0009004c001a001200030012
0x120e11ef008b00090044001a001200030012 0x42f12290005000100060000001300050010 0x229122b0006000000050001001300050010
0x3bb122d0002000100060000001300050010 0x17f122f0006000000020001001300050010 0x39112310002000100050000001300050010
0x17f12330005000000020001001300050010 0x1f9c1fb700020001000600000000000a0002000000080027
0x1f9a1fb900020001000500000000000a0002000000080027 0x1f981fbb00050000000200010000000a0002000000080027
0x1f9a1fbd00020006000500000000000a0002000000080027 0x1fa01fbf00050000000200060000000a0002000000080027
0x1fa01fc100050001000200060000000a0002000000080027 0x1fc01fbe1fbc1fba1fb81fb61fb41fb300050000000a0002000000050028
0x1fb21a541fb01fae1fac1faa1fa61fa203e7000400290000000a000200060018 0x1f9e1fc500050001000600040000000a0002000000080027
0x1fc41fc300040000000a0002000000050028 0x1fc21a541fb01fae1fac1faa1fa41fa203e70004002f0000000a000200060018
0x1fc61fdf00060000000500010001000a0002000000080027 0x1fc61fe100060000000200010001000a0002000000080027
0x1fc81fe300020001000500000001000a0002000000080027 0x1fc61fe500050000000200010001000a0002000000080027
0x1fc81fe700020006000500000001000a0002000000080027 0x1fca1fe900050000000200060001000a0002000000080027
0x1fcc1feb00020006000500010001000a0002000000080027 0x1fea1fe81fe61fe41fe21fe01fde1fdd00050001000a0002000000050028
0x1fdc1a541fda1fd81fd61fd21fd01fce03e7000400290001000a000200060018
0x1fdc1a541fda1fd81fd61fd51fd31fd01fce0003000c00290001000a000200060018
0x1fec200b00060002000300000000000b0002000000080027 0x1fec200d00040002000300000000000b0002000000080027
0x1fec200f00040002000600000000000b0002000000080027 0x1ff2201100060000000400020000000b0002000000080027"

/-- Rows, chunk 9. -/
noncomputable def rowsEIGHT9 : List Nat := nats% "
0x4860488048a00000015 0x106048b000b00060003000000000005000e 0x26048d00000015 0x12048f00000015 0x48c048e049000000015
0xfd0067049200000015 0x493049500000015 0x1130017049600000015 0x497049900000015 0x18049b00000015 0x120049d00000015
0x49a049c049e00000015 0x49f00f0010f0012000d0003000000000005000e 0x113005f04a000000015 0x4a104a300000015
0x12004a500000015 0x6004a700000015 0x4a404a604a800000015 0xb3001f04b000000015 0x4b104b300000015 0x101001b04b400000015
0x4b504b700000015 0xf1002b04b800000015 0x4b904bb00000015 0xea04bd00000015
0x17e0168016001650013000d000c000b00010005000e 0xac0697018703e7000b00010000001500010006000f
0x697018800af03e7000b00010000001500010006000f 0x6ff0188015f03e7000b00060000001500010006000f
0x5d3018a00750001000100000000001600010006000f 0x4a06af018b03e7000b00010000001600010006000f
0x4c06b5018d03e7000b00010000001600010006000f 0x6b5018a004b03e7000b00010000001600010006000f
0x4cd0142018f03e7000300000000001700010006000f 0x60706f3019103e7000d000b0001001800010006000f
0x60106f1019303e7000d000b0001001800010006000f 0xea0651019703e7000300000000001900010006000f
0x651019400ed03e7000300000000001900010006000f 0x4606a3019b0001000d00010000001a00010006000f
0x4806a901990001000d00010000001a00010006000f 0x6a3019800490001000d00010000001a00010006000f
0x6df019a067c0001001100070001001a00010006000f 0x69d019c00890001000d00010000001b00010006000f
0x15c017e01a100010013000a0000001d00010006000f 0x15a01a0017f00010013000a0000001d00010006000f
0x737074301a103e7000d000b0001001d00010006000f 0x73101a0074203e7000d000b0001001d00010006000f
0x737019e073c03e7000d000b0001001d00010006000f 0x753019e016103e70011000b0001001d00010006000f
0x17601a0016b03e70011000e0001001d00010006000f 0x33209c501610012000d00010000000b0005000e
0x9c5015e03310012000d00010000000b0005000e 0x2409cd00000015 0x32209cf00000015 0x9cc09ce09d000000015 0x32e09d300000015
0x609d500000015 0x9d209d409d600000015 0x235000b09d800000015 0x9d909db00000015 0xa09dd00000015 0xc09df00000015
0x9dc09de09e000000015 0x2e209e300000015 0xc09e500000015 0x9e209e409e600000015 0x32809e900000015 0xa09eb00000015
0x9e809ea09ec00000015 0x33201dc03190012000c00030000000b0005000e 0x31c09ef00000015 0x31e09f100000015
0x9ee09f009f200000015 0x32b001909f400000015 0x9f509f700000015 0x521017803f90001000100000000001500110006000f
0x11e03fa02890001000700000000001500110006000f 0x82d032c03fb03e7000b00060000001500110006000f
0x7770a6903fd03e7000b00010000001600110006000f 0x7750a6f03ff03e7000b00010000001600110006000f
0x549040001f103e7000300000000001700110006000f 0x11e02ba040303e7000800000000001700110006000f
0x72b04040bca0001000d00010000001a00110006000f 0x76904060b320001000d00010000001b00110006000f
0x3f004080bce03e7001400120001001c00110006000f 0x2ba040a09b00001000a00080000001d00110006000f
0x2b8040c0bdc0001001300080000001d00110006000f 0x32c00ac040d03e70011000b0001001d00110006000f
0x17c0120025500020001000000120004000d 0x2520120017b00020001000000120004000d 0x2be012201f500040001000000120004000d
0x38e033003e100050003000200120004000d 0x38c036400050004000200120004000d 0x3b8038c041500060005000200120004000d
0x40e041400060005000400120004000d 0x414041100060005000400120004000d 0x3320120062e000b00030001000000120005000e
0x62b01200331000b00030001000000120005000e 0x2fa028c054f01f5000a00070003000000120005000e
0x18038c01f30012000d0003000000120005000e 0x176b14ba17d403e7000d0006000b000100000006001f 0x14e17d700000015
0x32e17d900000015 0x17d617d817da00000015 0x177117db14bd03e700110006000b000100000006001f 0x16017dd00000015
0x15e17df00000015 0x17dc17de17e000000015 0x17e114c6015503e7000b0008000b000100000006001f 0x16017e300000015
0x31c17e500000015 0x17e217e417e600000015 0x31c17e900000015 0x15e17eb00000015 0x17e817ea17ec00000015
0x16817e714d503e7000d000b000b000100000006001f 0x16017ef00000015 0x32217f100000015 0x17ee17f017f200000015
0x16a17f314d703e7000e000b000b000100000006001f 0x16017f700000015 0x32e17f900000015 0x17f617f817fa00000015
0x17817f514dd03e70011000b000b000100000006001f 0x17617fb14db03e70011000b000b000100000006001f
0x1a9b15a61a9e03e7000c000b0011000a00030006001f 0x3b41aa100000015 0x2e21aa300000015 0x1aa01aa21aa400000015
0x3f502f91aa600000015 0x1aa71aa900000015 0x2fe1aab00000015 0x3f01aad00000015 0x1aaa1aac1aae00000015
0x1aaf15bc1aa803e7001300120011000a00030006001f 0x15ab034d1ab000000015 0x1ab11ab300000015 0x3701ab500000015
0x15a81ab700000015 0x1ab41ab61ab800000015 0x3a41abb00000015 0x15a41abd00000015 0x1aba1abc1abe00000015
0x1abf1ab91ab200350000000d000c000b00020001000300080021 0x15b502131ac000000015 0x1ac11ac300000015 0x3ac1ac500000015
0x3aa1ac700000015 0x1ac41ac61ac800000015 0x15981acb00000015 0x18a21e2100000015 0x3fe1e201e2200000015
0x12001221e3600000015 0x33003321e3800000015 0x14f51e3b00000015 0x14f71e3d00000015 0x14fb1e3f00000015 0xf11e4100000015
0x12f1e4300000015 0x1011e4500000015 0x1311e4700000015 0x1331e4900000015 0x15031e5b00000015 0x15051e5d00000015
0x15071e5f00000015 0xf11e6100000015 0x2051e6300000015 0x1d51e6500000015 0x2071e6700000015 0x20b1e6900000015
0x150f1e7b00000015 0x15111e7d00000015 0x15131e7f00000015 0x1011e8100000015 0x1d51e8300000015
0x12bc005d000600140012001500000005002e 0x12be005b000600140012001500000005002e 0xa61301000600140013001700000005002e
0xa6132700030011000a001900000005002e 0x1374006d000300110007001b00000005002e 0x1376006b000300110007001b00000005002e
0x13a200af00010000001d00000004002e 0x14040089000200030001001d00000005002e 0x144200b3000100030000001d00000005002e
0x144400b1000100030000001d00000005002e 0x1cf201ad000500140011000200010005002e 0x1d0a01c1000600140012000200010005002e
0x3441ea100030011000a002b00010005002e 0x10e1ea3000b0001002d00010004002e 0x2052035b00050011000b004c00010005002e
0x1d0206d00010000006300010004002e 0x206e000b0001006700010004002e 0x2ea20fd000400130008006d00010005002e
0x215e019d000200030001008100010005002e 0x21de0001000000ab00010004002e 0x228003210001000000ae00010004002e
0x229403c700010008000300ae00010005002e 0x22b603d30004000a000800ae00010005002e 0x22d8032b0007000000b000010004002e
0x22f0038500020012000300b000010005002e 0x2490f4f0002000000040001000b00050010 0x1df0f510004000100050000000b00050010
0x2db0f530005000000040001000b00050010 0x21f0f550005000300020000000b00050010 0xf570002000000050003000b00050010
0x1df0f590004000300020000000b00050010 0xf5b0002000000040003000b00050010 0x1df0f5d0004000300050000000b00050010
0x32b0f5f0005000000040003000b00050010 0x1610f610004000200050000000b00050010 0x3330f630005000000040002000b00050010
0x2db0f650005000300020001000b00050010 0xf670002000100050003000b00050010 0x2ad0f690004000300020001000b00050010
0xf6b0002000100040003000b00050010 0x2ad0f6d0004000300050001000b00050010 0x32b0f6f0005000100040003000b00050010
0x2490f710004000200050001000b00050010 0x3330f730005000100040002000b00050010 0xf750004000200050003000b00050010
0x3330f770005000300040002000b00050010
0xf760f740f720f700f6e0f6c0f6a0f680f660f640f620f600f5e0f5c0f5a0f580f560f540f520f500f4e0f4c0f4a0f480f460f440f420f400f3e0f3c0f3b00000011
0x1610f7b0004000200050000000b00050010 0x31d0f7b0004000200050000000b00050010 0x15f0f7d0005000000040002000b00050010
0x39112350002000600050000001300050010 0x17f12370005000000020006001300050010 0x39112390002000600050001001300050010
0x42f123b0005000100020006001300050010 0x123a12381236123412321230122e122c122a1228122700000011
0x12261225005d00500056001300030012 0x127123f0005000100040000001300050010 0x40f12410004000000050001001300050010
0x12712430002000100040000001300050010 0x17f12450004000000020001001300050010 0x12712470002000100050000001300050010
0x17f12490005000000020001001300050010 0x40f124b0002000400050000001300050010 0x17f124d0005000000020004001300050010
0x40f124f0002000400050001001300050010 0x25712510005000100020004001300050010
0x1250124e124c124a12481246124412421240123e123d00000011 0x123c1225005d00500006001300030012
0x39312570005000300020001001300050010 0x28f12590002000100050003001300050010 0x33512590002000100050003001300050010
0x2c1125b0004000300020001001300050010 0x367125b0004000300020001001300050010 0x28f125d0002000100040003001300050010
0x335125d0002000100040003001300050010 0x1fee201300040003000600000000000b0002000000080027
0x1ff2201500060000000400030000000b0002000000080027 0x1ff0201700060002000400030000000b0002000000080027
0x2016201420122010200e200c200a200900050000000b0002000000050028
0x20081a58200620001ffe1ffc1ffa1ff603e7000400640000000b000200060018 0x201c202f00050003000200010001000b0002000000080027
0x201a203100040003000200010001000b0002000000080027 0x2018203300040003000500010001000b0002000000080027
0x201e203500050001000400030001000b0002000000080027 0x2018203700040002000500010001000b0002000000080027
0x201c203900050001000400020001000b0002000000080027 0x201c203b00050003000400020001000b0002000000080027
0x203a20382036203420322030202e202d00050001000b0002000000050028
0x202c1a58202a2028202620242022202003e7000400780001000b000200060018
0x205a2068205e205320552062206b03e7000400020000004c000100000007002a
0x206a1a622050204e204c204a2044204203e7000000640000004c000100060029 0x2078208900060000000500010001000a0003000000080027
0x2074208b00060000000200010001000a0003000000080027 0x2076208d00020001000500000001000a0003000000080027
0x2074208f00050000000200010001000a0003000000080027 0x2078209100020006000500000001000a0003000000080027
0x2074209300050000000200060001000a0003000000080027 0x2078209500020006000500010001000a0003000000080027
0x209420922090208e208c208a2088208700050001000a0003000000050028
0x20861ad2208420822081207f207c207a0002000c00560001000a000300060018"

/-- Rows, chunk 10. -/
noncomputable def rowsEIGHT10 : List Nat := nats% "
0x3804bf00000015 0x4bc04be04c000000015 0x2c04c300000015 0xfe04c500000015 0x4c204c404c600000015 0xea04c900000015
0x5004cb00000015 0x4c804ca04cc00000015 0x6c04cf00000015 0x6a04d100000015 0x4ce04d004d200000015 0x10f002b04d400000015
0x4d504d700000015 0x10e04d900000015 0x2a04db00000015 0x4d804da04dc00000015 0x11804df00000015 0x2a04e100000015
0x4de04e004e200000015 0xf004e500000015 0x47504e700000015 0x4e404e604e800000015 0x12a04eb00000015 0x2a04ed00000015
0x4ea04ec04ee00000015 0x16a0184019f00010014000e0001001d00010006000f 0x182019e016b00010014000e0001001d00010006000f
0x18401a001790001001400110001001d00010006000f 0x1a4077900000015 0x22077b00000015 0x778077a077c00000015
0xa00ee01ad000b00030002000000020005000e 0x1a30077078000000015 0x781078300000015
0x1a6002a013f000700030002000100020005000e 0x1b601b001ad0010000d000b000100020005000e 0x1ba078700000015 0x26078900000015
0x7860788078a00000015 0x46078d00000015 0x48078f00000015 0x78c078e079000000015
0x78b01c407840001001100070001001a00020006000f 0x1d400f000040001000000030004000d 0x1cc00f201d900060001000000030004000d
0x1a201de014300030002000000030004000d 0x1de014401a500030002000000030004000d 0x1e0014200040002000000030004000d
0x1d801ce01e700060002000100030004000d 0x1ec01dc01e300050003000200030004000d 0x33009fb00000015 0x33209fd00000015
0x9fa09fc09fe00000015 0x31c01de09f80012000d00030000000b0005000e 0x4aa0a0100000015 0x1080a0300000015
0xa000a020a0400000015 0x9e70a0509da000b000a00050000000b0005000e 0x2e40246010602ad000a000800060000000b0005000e
0x32002e40249000e000a00060000000b0005000e 0x32c02e402770011000a00070000000b0005000e
0x32e02e202750011000a00070000000b0005000e 0x9ed09e1059900590010000b00080000000b0005000e
0x15e0247000b000600030001000b0005000e 0x248015e000b000600030001000b0005000e 0x2a0274015f000b000700030001000b0005000e
0x2c015e0275000b000700030001000b0005000e 0x2a01600277000b000700030001000b0005000e
0x276015e002b000b000700030001000b0005000e 0x2c0a0900000015 0x31e0a0900000015 0x2a0a0b00000015 0x31c0a0b00000015
0xa080a0a0a0c00000015 0x2c0a0f00000015 0x38c01f400170012000d0003000000120005000e 0x40f006d0bde00000015
0xbdf0be100000015 0x38c033003b7000e000d000b000100120005000e 0x38e033203b9000e000d000b000100120005000e
0x3f2038c0a2a0011000d000b000100120005000e 0x4140add03330014000d000b000100120005000e
0x41403300ae20014000d000b000100120005000e 0xadd033004130014000d000b000100120005000e
0xae3033204150014000d000b000100120005000e 0x414038e02f802530014000d000a000600120005000e 0x253004b0be200000015
0xbe30be500000015 0x3f0038e0a820011000d000b000700120005000e 0x860be700000015 0x880be900000015 0x40e0be900000015
0xbe60be80bea00000015 0x4a0bed00000015 0x3620bef00000015 0xbec0bee0bf000000015
0x40e0bf1033200130012000c000b00120005000e 0x54f041801f503e7000300000000001700120006000f
0x120041802bf03e7000800000000001700120006000f 0x55f041c07b603e7000300000000001800120006000f 0x16017fd00000015
0x15e17ff00000015 0x17fc17fe180000000015 0x184180114e503e70014000b000b000100000006001f 0x31f0165180200000015
0x1803180500000015 0x31d0165180600000015 0x1807180900000015 0x168180b00000015 0x324180d00000015 0x180a180c180e00000015
0x168181100000015 0x166181300000015 0x18101812181400000015 0x31c181700000015 0x16e181900000015 0x18161818181a00000015
0x181b180f14e703e7000f000d000b000100000006001f 0x168181d00000015 0x166181f00000015 0x181c181e182000000015
0x17c182300000015 0x31c182500000015 0x18221824182600000015 0x168182900000015 0x4261acd00000015 0x1aca1acc1ace00000015
0x1acf1ac91ac2003800000012000d000300060001000300080021 0x158e15890004000200000001000300050022
0x158c158a15930006000200010001000300050022 0x159e15a3000600050001000a000300050022
0x1596158f000400020000000c000300050022 0x159c159b000400020001000c000300050022 0x15ae15a7000400030002000c000300050022
0x15ac15a5000400030002000c000300050022 0x15aa15b5000500040002000d000300050022 0x15b815bb0006000400030011000300050022
0x15b015b50005000400020012000300050022 0x15b615b215bd0005000400020013000300050022
0x1ad10250024e158b017801760022000000010006000500010003000200080024
0x1ad003891591017801760022000103e7000d000500010003000200080024 0x158d1ad300010000000a0003000000050024
0x1ad50198019a158d030c030e00350000000100010002000a0003000200080024
0x1ad70198019a158d030c030e00350000000100010002000a0003000200080024 0x15b11ad900120000000c0003000000050024
0x15b51adb00120000000d0003000000050024 0x1adf1add0006000d0003000400040024
0x1adc035515a903ac03aa003800010001000b0006000d0003000200080024
0x1ade042915b503ac03aa003803e7000100120006000d0003000200080024 0x15951ae10001000000110003000000050024
0x2cb1e8500000015 0x19261e8700000015 0x2d01e861e8800000015 0x19241e8b00000015 0x2ce1e8a1e8c00000015 0x2d31e8f00000015
0x32c1ea009440011000a002b0003002c 0x31e1ea206f2000b0001002d0003002c 0x15091ea500000015 0x15251ea700000015
0x15271ea900000015 0x1131eab00000015 0x1e71ead00000015 0x3c51eaf00000015 0x2b51eb100000015 0x3c603c81eb200000015
0x3c91eb500000015 0x3cb1eb700000015 0x1eb8011300010000002e0003002c 0x1eba01e700030001002e0003002c
0x1ebc080c000b0003002e0003002c 0x1ebe0498000d0000002e0003002c 0x1ec00113000a0000002e0003002c 0x1ebb1ea41ec200000015
0x1ec31ec500000015 0x12023a70002000d000100c000010005002e 0x23a8019500010008000300c100010005002e
0x18423ad00050011000b00c100010005002e 0x18223ab00050011000b00c100010005002e 0x10f0c730004000200050000000000050010
0x1210c730004000200050000000000050010 0xf10c750005000000040002000000050010 0xc740c720c7100000011
0xc700c6f0077001d00030004000000030012 0xfd0c790005000300060001000000050010 0x11f0c7b0006000100050003000000050010
0xfd0c7d0004000300060001000000050010 0x11f0c7f0006000100040003000000050010 0xfd0c810004000300050001000000050010
0x11b0c830005000100040003000000050010 0x1230c830005000100040003000000050010 0x1050c850004000600050001000000050010
0x1290c870005000100040006000000050010 0x11f0c890004000600050003000000050010 0x1290c8b0005000300040006000000050010
0xc8a0c880c860c840c820c800c7e0c7c0c7a0c780c7700000011 0xc760c6f0077001b00030027000000030012
0x10f0c910006000200050000000000050010 0x1290c930005000000060002000000050010 0x10f0c950004000200050000000000050010
0x31f0f7d0005000000040002000b00050010 0x1dd0f7d0005000000040002000b00050010 0x3330f7d0005000000040002000b00050010
0xf7c0f7a0f7900000011 0xf780f37004d00af001100210004000b00030012 0x3390f830005000300060001000b00050010
0x2750f850006000100050003000b00050010 0x32f0f850006000100050003000b00050010 0x3350f870004000300060001000b00050010
0x2750f890006000100040003000b00050010 0x32f0f890006000100040003000b00050010 0x2ad0f8b0004000300050001000b00050010
0x32b0f8d0005000100040003000b00050010 0x2ad0f8f0004000600050001000b00050010 0x3390f910005000100040006000b00050010
0x32f0f930004000600050003000b00050010 0x3270f930004000600050003000b00050010 0x3390f950005000300040006000b00050010
0xf940f920f900f8e0f8c0f8a0f880f860f840f820f8100000011 0x2770fa10005000300020001000b00050010
0x2db0fa10005000300020001000b00050010 0x31f0fa10005000300020001000b00050010 0xfa30002000100050003000b00050010
0x2770fa50004000300020001000b00050010 0x2ad0fa50004000300020001000b00050010 0x2c1125f0004000300050001001300050010
0x40f125f0004000300050001001300050010 0x3e312610005000100040003001300050010 0x2c112630004000200050001001300050010
0x40f12630004000200050001001300050010 0x39312650005000100040002001300050010 0x33512670004000200050003001300050010
0x40f12670004000200050003001300050010 0x39312690005000300040002001300050010
0x12681266126412621260125e125c125a12581256125500000011 0x12541253005c005a00510007001300030012
0x12541225005b00500007001300030012 0x293126f0006000100030000001400050010 0x3f712710003000000060001001400050010
0x3d712730004000100030000001400050010 0x12912750003000000040001001400050010 0x30112770004000100060000001400050010
0x12912790006000000040001001400050010 0x3f7127b0004000300060000001400050010 0x1bd127d0006000000040003001400050010
0x3f7127f0004000300060001001400050010 0x29312810006000100040003001400050010
0x1280127e127c127a12781276127412721270126e126d00000011 0x3f712870004000300060001001400050010
0x29312890006000100040003001400050010 0x20ba20c420c820bf20ad20b420cb0001000400000000006c000100000007002a
0x20ca1ad820aa20a820a420a220a0209e03e7000000070000006c000100060029 0x209c20d100060004000500010000000c0003000000080027
0x209820d300050001000600040000000c0003000000080027 0x20d220d020cf00040000000c0003000000050028
0x20ce1ad820aa20a620a420a220a0209e03e70008002f0000000c000300060018
0x20ec20f420e820af20b120f020f703e7000400020001006c000100000007002a
0x20f61ad820e420e220e020de20dc20da03e70000001b0001006c000100060029
0x1ada210e210c210a21082106210203e7000800100001000d000300060018 0x20fe211300040001000600000001000d0003000000080027
0x2100211500060000000400010001000d0003000000080027 0x21142112211100040001000d0003000000050028
0x21101ada210e210c210a21082104210203e7000800120001000d000300060018 0x211621290003000000060002000000110003000000080027
0x2118212b0004000200030000000000110003000000080027 0x2116212d0003000000040002000000110003000000080027
0x211a212f0004000200060000000000110003000000080027 0x211621310006000000040002000000110003000000080027
0x211a21330004000300060000000000110003000000080027 0x211a21350004000300060002000000110003000000080027
0x213421322130212e212c212a212821270005000000110003000000050028
0x21261ae0212421222120211e211c03e70008001b00000011000300060018
0x215c21762170216c21682164217900010003000400000081000100000007002a
0x21781b2a21562154214e214c214a214603e70000006400000081000100060029 0x2184219f0005000300020001000100080005000000080027"

/-- Rows, chunk 11. -/
noncomputable def rowsEIGHT11 : List Nat := nats% "
0x6a04f100000015 0x6c04f300000015 0x4f004f204f400000015 0x10e04f700000015 0x6c04f900000015 0x4f604f804fa00000015
0xf3003104fc00000015 0x4fd04ff00000015 0x3a050100000015 0xf0050300000015 0x5000502050400000015 0x10f0005050600000015
0x507050900000015 0x2050b00000015 0x4050d00000015 0x50a050c050e00000015 0x12200ea05080012000d0005000100000005000e
0x50f00ea01210012000d0005000100000005000e 0x10e051100000015 0x64051300000015 0x5100512051400000015 0x114051700000015
0x64051900000015 0x5160518051a00000015 0x11e051d00000015 0x1e601fc01e300060005000200030004000d
0x1fc01e401e900060005000200030004000d 0x1d2014204ba000700030001000000030005000e
0x1dc05df00f1000b00030001000000030005000e 0x1de05d900f3000b00030001000000030005000e
0x5d900f001dd000b00030001000000030005000e 0x1e205eb000d00030001000000030005000e
0x1f401420009001200030001000000030005000e 0x1fc002200f005ee001400030001000000030005000e 0x5c079300000015
0x1d0079500000015 0x7920794079600000015 0x79704e905ac001300070001000000030005000e 0x1e30025079800000015
0x799079b00000015 0x1ea01d000f0000f00070003000000030005000e 0x1e70067079c00000015 0x79d079f00000015
0x1f5005f07a000000015 0x7a107a300000015 0x1d007a500000015 0x7607a700000015 0x7a407a607a800000015 0x1d5001b07aa00000015
0x7ab07ad00000015 0x31e0a1100000015 0x31f002b0a1000000015 0xa110a1300000015 0xa0e0a100a1200000015
0x32d002b0a1400000015 0xa150a1700000015 0x2c0a1900000015 0x32d002d0a1800000015 0x32e0a1b00000015 0xa190a1d00000015
0xa180a1a0a1c00000015 0x339002d0a1e00000015 0xa1f0a2100000015 0x6a0a2300000015 0x6c0a2500000015 0xa220a240a2600000015
0x33300370a2800000015 0xa290a2b00000015 0x31e02340160000d000b00050001000b0005000e
0x32e023401600011000b00050001000b0005000e 0x31d00050a2e00000015 0xa2f0a3100000015
0x332015e0a300012000d00050001000b0005000e 0xa0709150274015f000c000800070001000b0005000e
0xa0d06d90a06000d000c00070001000b0005000e 0x9f90b4d041b03e7000d000b0001001800120006000f
0x9ff0b47041d03e7000d000b0001001800120006000f 0x12007cb042103e7000300000000001900120006000f
0x120041e07c403e7000300000000001900120006000f 0x7cb041e012303e7000300000000001900120006000f
0x38c0088042303e70012000d0000001b00120006000f 0x38e0086042503e70012000d0000001b00120006000f
0x2fa04220be003e70013000a0001001b00120006000f 0x2fa03f0042703e70011000a0000001c00120006000f
0x4120428040f03e7001400130001001c00120006000f 0xa990b71042b03e7000d000b0001001d00120006000f
0xbd9042c033103e70011000b0001001d00120006000f 0x3f2042a04150001001400110001001d00120006000f
0x2280180039100050002000000130004000d 0x2c00256036700040002000100130004000d 0x3e20336039300050003000200130004000d
0x3ba0392042f00060005000200130004000d 0x25601800127000600030001000000130005000e
0x390063901f7000d00030001000000130005000e 0x39002c001260632000d00080001000000130005000e 0x5c0bf300000015
0x5a0bf500000015 0xbf20bf40bf600000015 0x40e0ad7017f0012000d0001000000130005000e 0x5a0bf900000015 0x166182b00000015
0x1828182a182c00000015 0x31e182f00000015 0x31c183100000015 0x31d017f183000000015 0x1831183300000015
0x182e1830183200000015 0x1833182d14e903e70013000d000b000100000006001f 0x32c183500000015 0x32d0171183400000015
0x16e183700000015 0x1835183900000015 0x18341836183800000015 0x178183b00000015 0x176183d00000015 0x183a183c183e00000015
0x183f183914eb03e70011000f000b000100000006001f 0x184114ea183803e70011000f000b000100000006001f 0x336184300000015
0x176184500000015 0x18421844184600000015 0x32d017f184800000015 0x1849184b00000015
0x184714f2184a03e700130011000b000100000006001f 0x1723147017bc03e700050001000b000200000006001f
0x190f15be194e000100030001000a000800040006001f 0x2f01ae300000015 0x1541ae500000015 0x1ae21ae41ae600000015
0x2b61ae900000015 0x15c1aeb00000015 0x1ae81aea1aec00000015 0x1aed1ae715c70001000e0001000a000800040006001f
0x2f61aef00000015 0x1541af100000015 0x1aee1af01af200000015 0x1af315ca1a94000100110001000a000800040006001f
0x19fd19f715d700010012000d000a000800040006001f 0x2b61af500000015 0x2fa1af700000015 0x1af41af61af800000015
0x2f01afb00000015 0x2bc1afd00000015 0x1afa1afc1afe00000015 0x1aff1af915d900010012000e000a000800040006001f
0x2c1017f1b0000000015 0x1b011b0300000015 0x15615cc1b020001001300010013000800040006001f 0x3921b0500000015
0x2c21b0700000015 0x1ec6079e00110003002e0003002c 0x1ec71ea61ec800000015 0x1ec91ecb00000015 0x1ebd1ea61ecc00000015
0x1ecd1ecf00000015 0x1ed001e700130003002e0003002c 0x1ed11ea81ed200000015 0x1ed31ed500000015
0x1ed804a200140000002e0003002c 0x150b1edb00000015 0x15171edd00000015 0x15291edf00000015 0x1131ee100000015
0x1e71ee300000015 0x3c51ee500000015 0x2b71ee700000015 0x3c71ee900000015 0x3cb1eeb00000015 0x1ec11edc1eec00000015
0x1eed1eef00000015 0x1eb91eda1ef000000015 0x1ef11ef300000015 0x1ebf1ede1ef400000015 0x1ef51ef700000015
0x1ed91ede1ef800000015 0xf10c970005000000040002000000050010 0x1130c990004000200060000000000050010
0xf10c9b0006000000040002000000050010 0x1290c9d0004000500060000000000050010 0xf10c9f0006000000040005000000050010
0x1290ca10004000500060002000000050010 0x10f0ca30006000200040005000000050010
0xca20ca00c9e0c9c0c9a0c980c960c940c920c900c8f00000011 0xc8e0c8d00760074001d00430044000000030012
0xfd0ca70004000300060001000000050010 0x11f0ca90006000100040003000000050010 0x1270ca90006000100040003000000050010
0xca80ca60ca500000011 0x1070cad0006000200030000000000050010 0xf50caf0003000000060002000000050010
0x1070cb10004000200030000000000050010 0xf10cb30003000000040002000000050010 0x1130cb50004000200060000000000050010
0xf10cb70006000000040002000000050010 0x11d0cb90004000300060000000000050010 0x1250cb90004000300060000000000050010
0xf10cbb0006000000040003000000050010 0x11d0cbd0004000300060002000000050010 0x1250cbd0004000300060002000000050010
0x1070cbf0006000200040003000000050010 0xfa70002000100040003000b00050010 0x2770fa90004000300050001000b00050010
0x2ad0fa90004000300050001000b00050010 0x32b0fab0005000100040003000b00050010 0x3330fab0005000100040003000b00050010
0x2490fad0004000200050001000b00050010 0x2ad0fad0004000200050001000b00050010 0x31f0faf0005000100040002000b00050010
0x3330faf0005000100040002000b00050010 0xfb10004000200050003000b00050010 0x31f0fb30005000300040002000b00050010
0x3330fb30005000300040002000b00050010 0xfb20fb00fae0fac0faa0fa80fa60fa40fa20fa00f9f00000011
0x3330fb70005000100040000000b00050010 0x1070fb90004000000050001000b00050010 0x21d0fb90004000000050001000b00050010
0x3190fbb0002000100040000000b00050010 0x1070fbd0004000000020001000b00050010 0x15f0fbd0004000000020001000b00050010
0x1610fbf0002000100050000000b00050010 0x31d0fbf0002000100050000000b00050010 0x1070fc10005000000020001000b00050010
0x15f0fc10005000000020001000b00050010 0x1610fc30002000400050000000b00050010 0x31d0fc30002000400050000000b00050010
0x2c312890006000100040003001400050010 0x43112890006000100040003001400050010 0x12881286128500000011
0x295128d0005000300020001001400050010 0x2df128d0005000300020001001400050010 0x339128f0002000100050003001400050010
0x29512910004000300020001001400050010 0x2c512910004000300020001001400050010 0x33912930002000100040003001400050010
0x29512950004000300050001001400050010 0x2c512950004000300050001001400050010 0x41512970005000100040003001400050010
0x25912990004000200050001001400050010 0x415129b0005000100040002001400050010 0x339129d0004000200050003001400050010
0x415129f0005000300040002001400050010 0x129e129c129a12981296129412921290128e128c128b00000011
0x3d703e50bb40aa40f980c1a12a100010001000400000014000000000007002a 0x126c12830060005e002300620065001400030012
0x128a12830060005e002300620007001400030012 0x1284126b005f002300600067001400030012
0x128a126b005f002300600007001400030012 0x12a0126b005f002300600000000700000014000000060029
0x33f12a70005000300020001001500050010 0x39912a90002000100050003001500050010
0x218221a10002000100050003000100080005000000080027 0x218421a30004000300020001000100080005000000080027
0x218a21a50004000300050001000100080005000000080027 0x218a21a70004000200050001000100080005000000080027
0x218a21a90004000200050003000100080005000000080027 0x218421ab0005000300040002000100080005000000080027
0x21aa21a821a621a421a221a0219e219d0005000100080005000000050028 0x218021af0005000300060001000100080005000000080027
0x218821b10006000100050003000100080005000000080027 0x218021b30004000300060001000100080005000000080027
0x218021b50004000300050001000100080005000000080027 0x218c21b70004000600050001000100080005000000080027
0x218821b90004000600050003000100080005000000080027 0x218621bb0005000300040006000100080005000000080027
0x21ba21b821b621b421b221b021ae21ad0005000100080005000000050028 0x218c21bf0006000400050001000100080005000000080027
0x21be21bd0004000100080005000000050028 0x21bc1c28219a2198219621922190218e03e70020005000010008000500060018
0x21ac1c28219a2198219421922190218e03e70020005800010008000500060018
0x219c1c28219a2198219421922190218e03e70020007800010008000500060018 0x21c421dd00020001000300000000000b0005000000080027
0x21dc21db00040000000b0005000000050028 0x21da1c2a21d821d621d421d221ce03e7002000010000000b000500060018
0x21e6220900060001000300000001000b0005000000080027 0x21e4220b00030000000600010001000b0005000000080027"

/-- Rows, chunk 12. -/
noncomputable def rowsEIGHT12 : List Nat := nats% "
0x64051f00000015 0x51c051e052000000015 0x126052300000015 0x64052500000015 0x5220524052600000015 0x12a052900000015
0x64052b00000015 0x528052a052c00000015 0x11201100107000e000d000b000100000005000e
0x116010e00ec0107000f000d000b000100000005000e 0x11a010e01070010000d000b000100000005000e 0x107003b052e00000015
0x52f053100000015 0x128010e01130014000e000d000100000005000e 0x111003d053200000015 0x533053500000015 0xf2053700000015
0xf0053900000015 0x5360538053a00000015 0xfd004f053c00000015 0x53d053f00000015 0x105004f054000000015 0x541054300000015
0x50054500000015 0x11e054700000015 0x1ee07af00000015 0x1a07b100000015 0x7ae07b007b200000015 0x1f5001d07b400000015
0x7b507b700000015 0x1e3007707b800000015 0x7b907bb00000015 0x7407bd00000015 0x7607bf00000015 0x7bc07be07c000000015
0x1f5007507c200000015 0x7c307c500000015 0x1f207c700000015 0x7607c900000015 0x7c607c807ca00000015 0x1f607cd00000015
0x7407cf00000015 0x7cc07ce07d000000015 0x1fc07d300000015 0x7607d500000015 0x7d207d407d600000015
0x1de01ce0145000b00060003000100030005000e 0x2c07d900000015 0x1dc07db00000015 0x7d807da07dc00000015 0x1600a3300000015
0xac0a3500000015 0xa320a340a3600000015 0x31e0a3900000015 0x640a3b00000015 0xa380a3a0a3c00000015 0x31c0a3f00000015
0x31d00630a3e00000015 0x640a4100000015 0xa3f0a4300000015 0xa3e0a400a4200000015 0x3220a4500000015 0x640a4700000015
0xa440a460a4800000015 0x32700630a4a00000015 0xa4b0a4d00000015 0x3360a4f00000015 0x640a5100000015 0xa4e0a500a5200000015
0x31c0a5500000015 0x31d002f0a5400000015 0x31e0a5700000015 0x31f00310a5600000015 0xa570a5900000015 0xa550a5900000015
0x4300bfb00000015 0xbf80bfa0bfc00000015 0x39001f806c2000d00030002000100130005000e
0x336017e0257000b00060003000100130005000e 0x390033403bb000e000d000b000100130005000e
0x3f403920a2c0011000d000b000100130005000e 0xb110ab706900011000d000c000100130005000e
0x336028e0257000b00070006000300130005000e 0xbf7033402560013000c000b000600130005000e 0x42f00890bfe00000015
0xbff0c0100000015 0x860c0300000015 0x880c0500000015 0xc020c040c0600000015 0x4300c0900000015 0xb20c0b00000015
0xc080c0a0c0c00000015 0xac702c003930013000d000c000800130005000e 0xbeb02c0039300130012000d000800130005000e
0x5270434017f0001000100000000001500130006000f 0x7590a53043303e7000b00010000001500130006000f
0x240bfd043903e7001400130001001600130006000f 0x7d1043c012503e7000300000000001900130006000f
0x124043a091203e7000800000000001900130006000f 0xac10392044103e7000d000c0000001b00130006000f
0x172917c3147903e7000c0001000b000200000006001f 0x1ae184d00000015 0x1b8184f00000015 0x184c184e185000000015
0x1851032e149903e700110002000b000200000006001f 0x276185300000015 0x274185500000015 0x18521854185600000015
0x250185900000015 0x278185b00000015 0x1858185a185c00000015 0x23f0235185e00000015 0x185f186100000015
0x185714a8186003e700070005000b000600000006001f 0x2740276186200000015 0x31e186500000015 0x31c186700000015
0x18641866186800000015 0x31c186b00000015 0x31e186d00000015 0x186a186c186e00000015 0x339028d187000000015
0x1871187300000015 0x332187500000015 0x292187700000015 0x1b041b061b0800000015 0x1861b0b00000015 0x15d01b0d00000015
0x1b0a1b0c1b0e00000015 0x15c61b1100000015 0x36c1b1300000015 0x1b101b121b1400000015 0x15c503c31b1600000015
0x1b171b1900000015 0x1b151b0f1b18002b0000000e000c000100000001000400080021 0x15d81b1b00000015 0x36c1b1d00000015
0x1b1a1b1c1b1e00000015 0x3c01b2100000015 0x15d41b2300000015 0x1b201b221b2400000015 0x15d304171b2600000015
0x1b271b2900000015 0x1b251b1f1b28002b00000012000e000c00000001000400080021 0x15c415bf0004000200000001000400050022
0x15c815c30006000200000001000400050022 0x15c615c10006000200000001000400050022
0x15ce15d215c5000600020000000c000400050022 0x15d615d50005000400020012000400050022
0x15cd1b2b0013000000010004000000050024 0x1ef91efb00000015 0x1e37192f1efe00000015 0x41e04201f0000000015
0x1f0119311f0200000015 0x15131f0500000015 0x15151f0700000015 0x151d1f0900000015 0x1eff1f0b00000015 0x1f51f0d00000015
0x4191f0f00000015 0x2bf1f1100000015 0x41d1f1300000015 0x1f031f1500000015 0x152f1f2700000015 0x15311f2900000015
0x15351f2b00000015 0x15371f2d00000015 0x153f1f2f00000015 0x15411f3100000015 0x15431f3300000015 0x15451f3500000015
0xeb1f3700000015 0x1a4d18a51f3800000015 0x1f391f3b00000015 0x1351f3d00000015
0xcbe0cbc0cba0cb80cb60cb40cb20cb00cae0cac0cab00000011 0xc760c8d00760074001b00430027000000030012
0xc8e0c6f0075001d00030044000000030012 0xca40c6f0075001b00030067000000030012 0xcaa0c6f0075001b00030064000000030012
0x1610cc50005000300020001000100050010 0x1690cc50005000300020001000100050010 0x1510cc70002000100050003000100050010
0x1650cc90004000300020001000100050010 0x1510ccb0002000100040003000100050010 0x17b0ccd0004000300050001000100050010
0x1510ccf0005000100040003000100050010 0x17b0cd10004000200050001000100050010 0x14d0cd30005000100040002000100050010
0x17b0cd50004000200050003000100050010 0x1610cd70005000300040002000100050010 0x1690cd70005000300040002000100050010
0xcd60cd40cd20cd00cce0ccc0cca0cc80cc60cc40cc300000011 0xcc1003d0065003100050002000100030012
0xed0ce50004000100060000000100050010 0x15b0ce50004000100060000000100050010 0x17f0ce50004000100060000000100050010
0xeb0ce70006000000040001000100050010 0x1430ce70006000000040001000100050010 0xce60ce40ce300000011
0x3330fc50005000000020004000b00050010 0x2490fc70002000400050001000b00050010 0x31d0fc70002000400050001000b00050010
0x3330fc90005000100020004000b00050010 0xfc80fc60fc40fc20fc00fbe0fbc0fba0fb80fb60fb500000011
0xfb40f9b004d00af0010000e00230006000b00030012 0xf780f7f004d00af0010000e00230004000b00030012
0xf800f37004d00af000f00210027000b00030012 0xf9e0f39004d00af000f00210007000b00030012
0xfb40f37004d00af000f00210006000b00030012 0x2750fd50006000100030000000b00050010 0x32f0fd50006000100030000000b00050010
0x1070fd70003000000060001000b00050010 0x3270fd90004000100030000000b00050010 0x1070fdb0003000000040001000b00050010
0x3350fdd0004000100060000000b00050010 0x1070fdf0006000000040001000b00050010 0x3350fe10004000300060000000b00050010
0x1ad0fe30006000000040003000b00050010 0x2ad0fe50004000300060001000b00050010 0x2750fe70006000100040003000b00050010
0x32f0fe70006000100040003000b00050010 0xfe60fe40fe20fe00fde0fdc0fda0fd80fd60fd40fd300000011
0xfed0006000200030000000b00050010 0x15f0fef0003000000060002000b00050010 0x33f12ab0004000300020001001500050010
0x36b12ad0002000100040003001500050010 0x3e712af0004000300050001001500050010 0x2c712b10005000100040003001500050010
0x41712b10005000100040003001500050010 0x39912b30004000200050001001500050010 0x2c712b50005000100040002001500050010
0x41712b50005000100040002001500050010 0x39912b70004000200050003001500050010 0x33f12b90005000300040002001500050010
0x12b812b612b412b212b012ae12ac12aa12a812a612a500000011 0x12a412a3005d00af006300110078001500030012
0x12d12c50005000100060000001500050010 0x22b12c50005000100060000001500050010 0x44b12c70006000000050001001500050010
0x12d12c90002000100060000001500050010 0x18912c90002000100060000001500050010 0x3c312cb0006000000020001001500050010
0x12d12cd0002000100050000001500050010 0x18912cd0002000100050000001500050010 0x39b12cf0005000000020001001500050010
0x44b12d10002000600050000001500050010 0x39b12d30005000000020006001500050010 0x44b12d50002000600050001001500050010
0x39b12d70005000100020006001500050010 0x21e6220d00050001000300000001000b0005000000080027
0x21f4220f00030000000500010001000b0005000000080027 0x21e6221100040001000300000001000b0005000000080027
0x21e0221300030000000400010001000b0005000000080027 0x21ee221500050001000600000001000b0005000000080027
0x21e2221700060000000500010001000b0005000000080027 0x21ee221900040001000600000001000b0005000000080027
0x21e0221b00060000000400010001000b0005000000080027 0x21ec221d00040001000500000001000b0005000000080027
0x21e0221f00050000000400010001000b0005000000080027 0x21f6222100050003000600000001000b0005000000080027
0x21e2222300060000000500030001000b0005000000080027 0x21f6222500040003000600000001000b0005000000080027
0x21e0222700060000000400030001000b0005000000080027 0x21f4222900040003000500000001000b0005000000080027
0x21e0222b00050000000400030001000b0005000000080027 0x21f8222d00040006000500000001000b0005000000080027
0x21e0222f00050000000400060001000b0005000000080027 0x21f6223100050003000600010001000b0005000000080027
0x21ec223300060001000500030001000b0005000000080027 0x21f6223500040003000600010001000b0005000000080027
0x21ea223700060001000400030001000b0005000000080027 0x21f4223900040003000500010001000b0005000000080027
0x21ea223b00050001000400030001000b0005000000080027 0x21f8223d00040006000500010001000b0005000000080027"

/-- Rows, chunk 13. -/
noncomputable def rowsEIGHT13 : List Nat := nats% "
0x5440546054800000015 0x50054b00000015 0x120054d00000015 0x54a054c054e00000015 0xf2055100000015 0xb0055300000015
0x5500552055400000015 0x11b0041055600000015 0x557055900000015 0x120055b00000015 0x40055d00000015 0x55a055c055e00000015
0x110056100000015 0x20056300000015 0x5600562056400000015 0x128056501070014000d000b000400000005000e 0x108056700000015
0x48056900000015 0x1070049056800000015 0x569056b00000015 0x5660568056a00000015 0x46056d00000015 0x108056f00000015
0x56c056e057000000015 0x8a057300000015 0x7dd014401d3000b00070003000100030005000e 0xe07df00000015 0x14207e100000015
0x7de07e007e200000015 0x1dc07e301d7000b00080003000100030005000e 0x1f9006d07e400000015 0x7e507e700000015
0x1d80064014407e60013000a0003000100030005000e 0x1fc07eb00000015 0x3807ed00000015 0x7ea07ec07ee00000015
0x1ca07f100000015 0x2e07f300000015 0x7f007f207f400000015 0x1d207f700000015 0x6407f900000015 0x7f607f807fa00000015
0x1d5006307fc00000015 0x7fd07ff00000015 0x1e30031080000000015 0x801080300000015
0x1fc01dc079a0014000d000b000100030005000e 0x7ef01f001e300140011000d000100030005000e 0x34080500000015 0x32080700000015
0xa540a560a5800000015 0x3340a4902e2015f0013000e000a0001000b0005000e 0x320031e000e000d000b0001000b0005000e
0x31e0323000e000d000b0001000b0005000e 0x326031c0160000f000d000b0001000b0005000e
0x31c01600325000f000d000b0001000b0005000e 0x33809d10014000e000b0001000b0005000e
0x32e0324015e04850011000f000b0001000b0005000e 0x32a032f00110010000b0001000b0005000e 0x4c0a5b00000015 0x15e0a5d00000015
0xa5a0a5c0a5e00000015 0x483031f0a6000000015 0xa610a6300000015 0xa2d032e06cd0a6200130011000d0001000b0005000e
0x338032c032100140011000e0001000b0005000e 0x3a0a6500000015 0x3c0a6700000015 0xa640a660a6800000015 0x3a0a6b00000015
0x32e0a6d00000015 0xa6a0a6c0a6e00000015 0x32d00290a7000000015 0xa710a7300000015 0x31c0a7500000015
0x3900beb043f03e70012000d0000001b00130006000f 0x40e0442008d03e7001300120001001c00130006000f
0x8c0444040f03e7001300120001001c00130006000f 0x44602ff00010013000a0000001d00130006000f
0x39004460c0000010014000d0001001d00130006000f 0xc070446039300010014000d0001001d00130006000f
0x3f40446042f0001001400110001001d00130006000f 0x1bc0184033900030002000000140004000d
0x2920258033900030002000100140004000d 0x300029403f700060003000100140004000d 0x2de02c2041500050004000100140004000d
0x42e02c2030100060004000100140004000d 0x3bc039600060005000200140004000d 0x39603bf00060005000200140004000d
0x42e041400060005000400140004000d 0x414043100060005000400140004000d 0x18404ef0295000700030001000000140005000e
0x39401fc063e000d00030001000000140005000e 0x394064501fb000d00030001000000140005000e
0x396063f01fd000d00030001000000140005000e 0x4140ae901850012000d0001000000140005000e 0x3c0c0f00000015 0x12a0c1100000015
0xc0e0c100c1200000015 0x2c5005f0c1400000015 0x18741876187800000015 0x1462146414610003000200000000000000050022
0x1468146414670004000300020000000000050022 0x146a14750003000200000001000000050022
0x146c147e146b0004000300000001000000050022 0x147c148014750006000300020001000000050022
0x149614890004000300000002000000050022 0x149a148f0006000300000002000000050022 0x1498148d0006000300000002000000050022
0x1488146c149d0003000200000003000000050022 0x149e14a0149d0004000300020003000000050022
0x148a146e14a30003000200000004000000050022 0x14ac14710006000200000005000000050022
0x14b214b50003000200010006000000050022 0x14c814ca14c70004000300020008000000050022
0x14a214d41475000500020000000b000000050022 0x14c014b5000300020001000b000000050022
0x14d414de14d1000500040002000b000000050022 0x14d614d014e1000600040002000b000000050022
0x1476146614b7000200010000000c000000050022 0x1478149f000400020000000c000000050022
0x14b814c9000400020001000c000000050022 0x14a414e6147f000500020000000f000000050022
0x14ae14ea1497000600030000000f000000050022 0x14ea14ef000600040003000f000000050022
0x1b2c15cf15c515c215c000010001000c000500010004000100070024 0x1b2e15d115c515c815c600010001000c000e00010004000100070024
0x1b3001d515bf01540156001103e703e70003000100010004000200080024
0x1b3102b402b615c9015401560011000003e7000e000100010004000200080024
0x1b32021515bf01a0019e003a000103e70003000500010004000200080024 0x1081b3500000015 0x31c1b3700000015
0x1b341b361b3800000015 0x1081b3b00000015 0x31e1b3d00000015 0x1b3a1b3c1b3e00000015
0x1101b3915db0001000b0000000d000b00050006001f 0x10e1b3f15dd0001000b0000000d000b00050006001f 0x37d01071b4000000015
0x1b411b4300000015 0x3221b4500000015 0x10e1b4700000015 0x1b441b461b4800000015
0x1b4915de1b420001000e0000000d000b00050006001f 0x1081b4b00000015 0x38e1b4d00000015 0x1b4a1b4c1b4e00000015
0x19e11b4f15e3000100120000000d000b00050006001f 0x16817e715e70001000b0001000d000b00050006001f
0x16617ed15e90001000b0001000d000b00050006001f 0x1391f3f00000015 0x1ddd1a4f1f4000000015 0x1f411f4300000015
0x1211f4500000015 0x15491f7900000015 0x15531f7b00000015 0x15591f7d00000015 0x1451f7f00000015 0x20f1f8100000015
0x2111f8300000015 0x1e31f8500000015 0x1f51f8700000015 0x15631f9900000015 0x15671f9b00000015 0x15691f9d00000015
0x156b1f9f00000015 0x156d1fa100000015 0x15b1fa300000015 0x1a561fa900000015 0x30f1fab00000015 0x3111fad00000015
0x2eb1faf00000015 0x2f91fb100000015 0x1fa71fa5000100000000000a000200050025 0x15391fc700000015
0xce20ce1003d00640062003100150012000100030012 0xcc20ce1003d00640062003100150007000100030012
0x1650ceb0004000300060002000100050010 0x1790ced0006000200040003000100050010 0x1610cef0005000300060002000100050010
0x1690cef0005000300060002000100050010 0x1790cf10006000200050003000100050010 0x1610cf30005000300040002000100050010
0x1690cf30005000300040002000100050010 0x17b0cf50004000200050003000100050010 0x16d0cf70005000600040002000100050010
0x17b0cf90004000200050006000100050010 0x1790cfb0005000600040003000100050010 0x17b0cfd0004000300050006000100050010
0xcfc0cfa0cf80cf60cf40cf20cf00cee0cec0cea0ce900000011 0x15f0d010006000200030000000100050010
0x1790d010006000200030000000100050010 0xd030003000000060002000100050010 0x1450d050004000200030000000100050010
0x15f0d050004000200030000000100050010 0x1710d050004000200030000000100050010 0xd070003000000040002000100050010
0x1450d090004000200060000000100050010 0x16b0d090004000200060000000100050010 0x17f0d090004000200060000000100050010
0x2350fef0003000000060002000b00050010 0x32d0fef0003000000060002000b00050010 0xff10004000200030000000b00050010
0x15f0ff30003000000040002000b00050010 0x1dd0ff30003000000040002000b00050010 0x3210ff50004000200060000000b00050010
0x3350ff50004000200060000000b00050010 0x15f0ff70006000000040002000b00050010 0x1dd0ff70006000000040002000b00050010
0x32d0ff90004000300060000000b00050010 0x3350ff90004000300060000000b00050010 0x1ad0ffb0006000000040003000b00050010
0x1dd0ffb0006000000040003000b00050010 0x32d0ffd0004000300060002000b00050010 0x3350ffd0004000300060002000b00050010
0xfff0006000200040003000b00050010 0xffe0ffc0ffa0ff80ff60ff40ff20ff00fee0fec0feb00000011
0xfea0fe9004c004a00af001100610064000b00030012 0x16110050006000200050000000b00050010
0x33910070005000000060002000b00050010 0x16110090004000200050000000b00050010 0x333100b0005000000040002000b00050010
0x321100d0004000200060000000b00050010 0x1dd100f0006000000040002000b00050010 0x337100f0006000000040002000b00050010
0x12d612d412d212d012ce12cc12ca12c812c612c412c300000011 0x12a412c1005c005a00af006300510078001500030012
0x12c212c1005c005a00af006300510029001500030012 0x29912db0004000300060001001500050010
0x43512dd0006000100040003001500050010 0x12dc12da12d900000011 0x12c212a3005b00af006300110029001500030012
0x12d812bb005b00ae00ac006300310018001500030012 0x29d12e50005000300020001001700050010
0x39d12e70002000100050003001700050010 0x29d12e90004000300020001001700050010 0x36f12eb0002000100040003001700050010
0x29d12ed0004000300050001001700050010 0x2cb12ef0005000100040003001700050010 0x41912ef0005000100040003001700050010
0x39d12f10004000200050001001700050010 0x2cb12f30005000100040002001700050010 0x41912f30005000100040002001700050010
0x39d12f50004000200050003001700050010 0x3dd12f70005000300040002001700050010 0x41912f70005000300040002001700050010
0x12f612f412f212f012ee12ec12ea12e812e612e412e300000011 0x12e212e100a70069004f000a0007001700030012
0x2cd12fb0006000400050001001700050010 0x30912fb0006000400050001001700050010
0x21ea223f00050001000400060001000b0005000000080027 0x21f8224100040006000500030001000b0005000000080027
0x21f2224300050003000400060001000b0005000000080027
0x22422240223e223c223a22382236223422322230222e222c222a22282226222422222220221e221c221a22182216221422122210220e220c220a2208220700060001000b0005000000050028
0x21e8224700050003000200010001000b0005000000080027 0x21e8224900040003000200010001000b0005000000080027
0x21f4224b00040003000500010001000b0005000000080027 0x21ea224d00050001000400030001000b0005000000080027
0x21f0224f00040002000500010001000b0005000000080027 0x21ea225100050001000400020001000b0005000000080027
0x21f2225300050003000400020001000b0005000000080027 0x22522250224e224c224a22482246224500050001000b0005000000050028
0x22061c2a22042202220021fe21fd21fb0001002200250001000b000500060018
0x22441c2a22042202220021fe21fd21fb0001002200070001000b000500060018 0x2258226700050000000400020001000d0005000000080027
0x2266226500040001000d0005000000050028 0x22641c3622622260225e225c225a03e70020007b0001000d000500060018
0x229022812285228c228822b222b503e700020000000000ae000100000007002a
0x22b41c3e227e227c227a22782276227003e700000029000000ae000100060029
0x22ac22a822ba229c22a42297229322a022bd03e700030004000000ae000100000007002a
0x22bc1c3e227e227c227a22782272227003e70000002b000000ae000100060029
0x22b41c3e227e227c227a2278227722732270000100000029000000ae000100060029
0x22f422f122e522ee22ea22e2230022fc230303e700020005000000b0000100000007002a
0x23021c4222d622d422d222d022ce22cc03e70000005a000000b0000100060029
0x232e232a2326231a232222db22d9231e2331000100040000000100b0000100000007002a"

/-- Rows, chunk 14. -/
noncomputable def rowsEIGHT14 : List Nat := nats% "
0x10e057500000015 0x5720574057600000015 0x48057900000015 0x120057b00000015 0x578057a057c00000015
0x11e010e056a0011000d000b000700000005000e 0x11e057101110011000d000b000700000005000e
0x110056b011f0011000d000b000700000005000e 0xa0057f00000015 0x11e058100000015 0x57e0580058200000015
0x1070089058400000015 0x585058700000015 0xac058900000015 0x10e058b00000015 0x588058a058c00000015 0x108058f00000015
0xb0059100000015 0x58e0590059200000015 0xb2059500000015 0x108059700000015 0x5940596059800000015 0x114059b00000015
0xb2059d00000015 0x11300b3059c00000015 0x8040806080800000015 0x1f00809079101e30011000d0007000200030005000e
0x1e7000f080a00000015 0x80b080d00000015 0x1d0080f00000015 0xac081100000015 0x80e0810081200000015 0x1fc081500000015
0x8a081700000015 0x8140816081800000015 0x1d900b3081a00000015 0x81b081d00000015
0x81301dc01ff03e7000b00070000001500030006000f 0x505065102010001000100000000001600030006000f
0x53b020207820001000200000000001600030006000f 0xf2020401d503e7000800000000001700030006000f
0x555020607ac03e7000800000000001800030006000f 0xf00208007703e7000300000000001900030006000f
0x1fc020a07a203e7001400120001001900030006000f 0x6d307f5020d0001000400010000001a00030006000f
0x6e5020e08020001000d00010000001a00030006000f 0x1d8021007e603e70013000a0001001b00030006000f
0x819021201f503e7001400120001001c00030006000f 0x1d40216081c0001000a00080000001d00030006000f
0x224021c022100050003000200040004000d 0x31e0a7700000015 0xa740a760a7800000015
0x33408bf027602490013000800070006000b0005000e 0x2760a7b00000015 0xac0a7d00000015 0xa7a0a7c0a7e00000015
0x33100470a8000000015 0xa810a8300000015 0x8c0a8500000015 0x33a0a8700000015 0xa840a860a8800000015
0x32c031e00470011000d000b0007000b0005000e 0x32e0046031f0011000d000b0007000b0005000e
0x32c0048031d0011000d000b0007000b0005000e 0x31c0046032d0011000d000b0007000b0005000e
0x31e0048032f0011000d000b0007000b0005000e 0x33209d70274008b00120011000b0007000b0005000e 0xac0a8b00000015
0x31c0a8d00000015 0xa8a0a8c0a8e00000015 0x32b00890a9000000015 0xa910a9300000015 0x860a9500000015 0x3320a9700000015
0xa940a960a9800000015 0xc150c1700000015 0xbab0b0b001d00140010000d000000140005000e
0x25801820339000b00060003000100140005000e 0x29201840a20000b00070003000100140005000e
0x41401820b180012000d0005000100140005000e 0x3d6039401840339000f000d000b000100140005000e
0x3e4039400140010000d000100140005000e 0x39402c4083f0301000d000a0008000600140005000e 0x4af02950c1800000015
0xc190c1b00000015 0x4140a8902920bb800120011000b000700140005000e 0x3f60396004700140011000d000700140005000e
0xbb50b7b00b300140010000d000800140005000e 0x52d044a01830001000100000000001500140006000f
0x128044802590001000600000000001500140006000f 0x2c20302044903e7000a00080001001500140006000f
0xc130669044d0001000100000000001600140006000f 0x863044e03f70001001100070001001700140006000f
0x90f045205aa03e7000800000000001800140006000f 0x7d70454012903e7000300000000001900140006000f
0x29204560bd203e7001100070000001c00140006000f 0x2c409b7045b0001000a00080000001d00140006000f
0x2c4045809ba0001000a00080000001d00140006000f 0x2c40c0d045b0001001300080000001d00140006000f
0x3960b93045b0001000e000d0001001d00140006000f 0x14ec14f1000600040003000f000000050022
0x14dc1482149b0003000200000011000000050022 0x14da14bc14c30003000200010011000000050022
0x14a614e814850005000200000013000000050022 0x1473187b0007000000010000000000050024
0x1491187d000b000000020000000000050024 0x187e14ad1495148e148c00010001000e000500020000000100070024
0x188114dc14da1491149a14980001000b001100020000000100060024 0x188014ed1497149a149803e703e7000f001100020000000100070024
0x14b318830006000000070000000000050024 0x188414b114a914c414c2000100010005001100070000000100070024
0x1886025b14b302980296002a000100010006000400070000000200080024
0x1888024914b302760274001603e700010006000500070000000200080024 0x1491188b00020000000b0000000000050024
0x188c147b147514d414d203e703e70001000d000b0000000100070024 0x188e1481147514dc14da000103e700010011000b0000000100070024
0x18901487147514e414e203e703e700010014000b0000000100070024
0x1892013f14910160015e00020001000100020002000b0000000200080024
0x18930184018214e30160015e00020000000100140002000b0000000200080024
0x18940151147502740276000f03e7000100010003000b0000000200080024
0x1897018c018a147503420340002c0000000100010006000b0000000200080024
0x1898013f14930168016600020001000100020002000d0000000200080024
0x18990160015e14d501680166000200000001000b0002000d0000000200080024 0x14d9189b000b0000000f0000000000050024
0x189c14a714a514f014ee03e7000100040013000f0000000100070024 0x181519a715eb0001000f0001000d000b00050006001f
0x182119ad15ed000100120001000d000b00050006001f 0x31e1b5100000015 0x31c1b5300000015 0x1b501b521b5400000015
0x1b5515f201e30001000b0003000d000b00050006001f 0x31e1b5700000015 0x1e41b5900000015 0x1b561b581b5a00000015
0x1b5b01dc15f50001000d0003000d000b00050006001f 0x3961b5d00000015 0x1dc1b5f00000015 0x1b5c1b5e1b6000000015
0x33901e31b6200000015 0x1b631b6500000015 0x1b6115f81b64000100140003000d000b00050006001f 0x32b02211b6600000015
0x1b671b6900000015 0x31e1b6b00000015 0x31c1b6d00000015 0x1b6a1b6c1b6e00000015
0x1b6f15fe02370001000b0005000d000b00050006001f 0x27e186916050001000b0007000d000b00050006001f
0x27c186f16070001000b0007000d000b00050006001f 0x31e1b7100000015 0x154b1fc900000015 0x155d1fcb00000015
0x15671fcd00000015 0x15b1fcf00000015 0x1d91fd100000015 0x30c1fa81fd400000015 0x3111fd700000015 0x2eb1fd900000015
0x2f91fdb00000015 0x154d1fed00000015 0x15511fef00000015 0x156f1ff100000015 0x15791ff300000015 0x1a5b17951ff400000015
0x1ff51ff700000015 0x1d171a5d1ff800000015 0x1dd1ffb00000015 0x34d1ffd00000015 0x3511fff00000015 0x31d200100000015
0x1b9d1a5f200200000015 0x1e391a61200400000015 0x2005200700000015 0x1561201900000015 0x1571201b00000015
0xd0b0006000000040002000100050010 0x1450d0d0004000300060000000100050010 0x1770d0d0004000300060000000100050010
0x17f0d0d0004000300060000000100050010 0x13f0d0f0006000000040003000100050010 0x1790d0f0006000000040003000100050010
0x1650d110004000300060002000100050010 0x1770d110004000300060002000100050010 0x17f0d110004000300060002000100050010
0x15f0d130006000200040003000100050010 0x1790d130006000200040003000100050010
0xd120d100d0e0d0c0d0a0d080d060d040d020d000cff00000011 0x1510d170006000100030000000100050010
0x14b0d190003000000060001000100050010 0x1770d190003000000060001000100050010 0x1510d1b0004000100030000000100050010
0xeb0d1d0003000000040001000100050010 0x1430d1d0003000000040001000100050010 0x15b0d1f0004000100060000000100050010
0xeb0d210006000000040001000100050010 0x1430d210006000000040001000100050010 0x1770d230004000300060000000100050010
0x17f0d230004000300060000000100050010 0x13f0d250006000000040003000100050010 0x1770d270004000300060001000100050010
0x33910110004000500060000000b00050010 0x1dd10130006000000040005000b00050010 0x33710130006000000040005000b00050010
0x33910150004000500060002000b00050010 0x31910170006000200040005000b00050010
0x1016101410121010100e100c100a100810061004100300000011 0x10021001004c004a00af001100610044000b00030012
0xf3a0fe9004c004a00af001100610005000b00030012 0x277101b0004000300060001000b00050010
0x2ad101b0004000300060001000b00050010 0x32d101b0004000300060001000b00050010 0x335101b0004000300060001000b00050010
0x275101d0006000100040003000b00050010 0x32f101d0006000100040003000b00050010 0x101c101a101900000011
0xfea1021004c004a00af0010000e00630064000b00030012 0x10021023004c004a00af0010000e00630044000b00030012
0xfb4101f004c004a00af0010000e00630006000b00030012 0xf801001004c004a00af000f00610027000b00030012
0xf9e0fe9004c004a00af000f00610007000b00030012 0xfb40fd1004c004a00af000f00610006000b00030012
0x32d10270003000100060000000b00050010 0x10710290006000000030001000b00050010 0x321102b0002000100060000000b00050010
0x107102d0006000000020001000b00050010 0x45112fb0006000400050001001700050010 0x41912fd0005000100060004001700050010
0x44f12fd0005000100060004001700050010 0x12fc12fa12f900000011 0x12f812df00a70067004f000a002f001700030012
0x12f812ff00a600a40067004f004a002f001700030012 0x12df00a50067004f000a006f001700030012
0x3a313070004000200050000001900050010 0x20913090005000000040002001900050010 0x13081306130500000011
0x13041303006100a700770042007b001900030012 0x34b13110005000300020001001900050010 0x29f13130002000100050003001900050010
0x2e113130002000100050003001900050010 0x34b13150004000300020001001900050010 0x29f13170002000100040003001900050010
0x2d313170002000100040003001900050010 0x41f13190004000300050001001900050010 0x29f131b0005000100040003001900050010
0x2d3131b0005000100040003001900050010 0x41f131d0004000200050001001900050010 0x263131f0005000100040002001900050010
0x41f13210004000200050003001900050010 0x34b13230005000300040002001900050010
0x13221320131e131c131a13181316131413121310130f00000011
0x23301c422316231423122310230e230c03e70000005a000100b0000100060029 0x233223570006000100030000000000120005000000080027
0x233a23590003000000060001000000120005000000080027 0x2332235b0005000100030000000000120005000000080027
0x2338235d0003000000050001000000120005000000080027 0x2332235f0004000100030000000000120005000000080027
0x233623610003000000040001000000120005000000080027 0x233223630005000100060000000000120005000000080027
0x233e23650006000000050001000000120005000000080027 0x233223670004000100060000000000120005000000080027
0x233c23690006000000040001000000120005000000080027 0x2332236b0004000100050000000000120005000000080027
0x2334236d0005000300060000000000120005000000080027 0x233e236f0006000000050003000000120005000000080027
0x233423710004000300060000000000120005000000080027 0x233c23730006000000040003000000120005000000080027
0x233823750004000300050000000000120005000000080027 0x233e23770004000600050000000000120005000000080027
0x233a23790005000300060001000000120005000000080027 0x233e237b0006000100050003000000120005000000080027
0x233a237d0004000300060001000000120005000000080027 0x233c237f0006000100040003000000120005000000080027
0x233823810004000300050001000000120005000000080027 0x233e23830004000600050001000000120005000000080027
0x233e23850004000600050003000000120005000000080027"

/-- Rows, chunk 15. -/
noncomputable def rowsEIGHT15 : List Nat := nats% "
0x59d059f00000015 0x59a059c059e00000015 0xb005a300000015 0x11e05a500000015 0x5a205a405a600000015 0x12900b105a800000015
0x5a905ab00000015 0x5a7059305a00011000e000b000800000005000e 0x11e012e04940001001100070001001700000006000f
0xb2013004b603e7000800000000001800000006000f 0x1260132012303e7001300120001001900000006000f
0x4a90132012903e7001400120001001900000006000f 0x577057d013703e70012000d0000001a00000006000f
0x583013a00fd03e7001100070000001c00000006000f 0x58d013c058603e7000d000b0001001d00000006000f
0x11c013c011303e70011000e0001001d00000006000f 0xea014f00020001000000010004000d 0x14c00ea00020001000000010004000d
0x14400ea015700040001000000010004000d 0x15600ec014500040001000000010004000d 0x15400ea014300040001000000010004000d
0x13e016000030002000000010004000d 0x160014100030002000000010004000d 0x142016400040002000000010004000d
0x142016300040002000000010004000d 0x222001601cb000d00040003000000040005000e 0x23e002c014d000700060003000100060005000e
0x2500244002e014d0011000a0006000100060005000e 0x25300a3081e00000015 0x81f082100000015 0xac082300000015
0x24c082500000015 0x8220824082600000015 0xac082900000015 0xae082b00000015 0x828082a082c00000015 0xac082f00000015
0x250083100000015 0x82e0830083200000015 0xae083500000015 0xac083700000015 0x8340836083800000015 0x86083b00000015
0x88083d00000015 0x83a083c083e00000015 0x833026a024903e70011000b0001001d00060006000f
0x1d0027a015100040002000000070004000d 0x1d00152027900040002000000070004000d 0x218027e015100050002000000070004000d
0x28a027300060003000100070004000d 0x32b00b30a9a00000015 0xa9b0a9d00000015 0xb00a9f00000015 0x32e0aa100000015
0xa9e0aa00aa200000015 0xaa50aa30a9c0014001100100008000b0005000e 0xa27033202e2031d00140012000d000a000b0005000e
0x106033c024900010006000000000015000b0006000f 0xa370064033d03e7000b000100000015000b0006000f
0xa37033e006303e7000b000100000015000b0006000f 0xa7f033e03e7000b000700000015000b0006000f
0x2ac02e2033f03e7000a000800010015000b0006000f 0x8b90336033d03e70013000800010015000b0006000f
0x6630342053000010001000000000016000b0006000f 0xa5f003c034103e7000b000100000016000b0006000f
0x27402e403450001000a000700010017000b0006000f 0x160a79034703e7000d000b00010018000b0006000f
0x9f3034809f603e70010000d00010018000b0006000f 0x330034a033503e70013001200010019000b0006000f
0x711034c0a580001000d00010000001a000b0006000f 0xa59034e07100001000d00010000001a000b0006000f
0x871034e0a720001001100070001001a000b0006000f 0x7310a3d03530001000d00010000001b000b0006000f
0x7370a4303510001000d00010000001b000b0006000f 0x73103500a420001000d00010000001b000b0006000f
0x1be0186033f00030002000000150004000d 0x1fe0186036d00040002000000150004000d 0x22a0398018900050002000000150004000d
0x30403fa029700060003000100150004000d 0x3f8033c03c100060003000200150004000d 0x1fe0c1d00000015 0x60c1f00000015
0xc1c0c1e0c2000000015 0x4160c210189001200030001000000150005000e 0x39a036a0189000d000c0001000000150005000e
0x25d00630c2200000015 0xc230c2500000015 0x3c2033c039b000e000d000b000100150005000e
0x3e6039a033f0010000d000b000100150005000e 0x3980c2700000015 0x200c2900000015 0xc260c280c2a00000015
0x44a0c2b033f0014000d000b000400150005000e 0x432041602c6036b00130012000c000800150005000e
0x12c025c045d0001000600000000001500150006000f 0x1880c240001000600010000001500150006000f
0x25a0298045d03e7000700060000001500150006000f 0x3da01c0020300040003000000160004000d
0x2c8025e0200018b000800060003000100160005000e 0x44c0c2d00000015 0x1483189f0001000000110000000000050024
0x18a0014d14bf017801760002000100010006000200110000000200080024
0x18a3018c018a148303fe03fc002c000000010001000600110000000200080024 0xf000f218a400000015 0xf218a700000015
0x10218a900000015 0x18a618a818aa00000015 0x18ab14f601d903e7000a00000003000000010006001f 0xf018ad00000015
0x12018af00000015 0x18ac18ae18b000000015 0x18b114fc01f503e7001200000003000000010006001f 0x14418b300000015
0x14218b500000015 0x18b218b418b600000015 0x1de18b900000015 0x1dc18bb00000015 0x18b818ba18bc00000015
0x18bd1504010703e7000b00030003000000010006001f 0x1f900f118be00000015 0x18bf18c100000015
0x126150618c003e7001300030003000000010006001f 0x1d900f918c200000015 0x18c318c500000015
0x170b150c18c403e7000a00060003000000010006001f 0x31c1b7300000015 0x1b701b721b7400000015 0x31e1b7700000015
0x31c1b7900000015 0x1b761b781b7a00000015 0x1b7b160a02770001000d0007000d000b00050006001f
0x1b75160802750001000d0007000d000b00050006001f 0x31e1b7d00000015 0x31c1b7f00000015 0x1b7c1b7e1b8000000015
0x1b81161202b10001000b0008000d000b00050006001f 0x38f02ad1b8200000015 0x1b831b8500000015
0x1a0316181b84000100120008000d000b00050006001f 0x3961b8700000015 0x2aa1b8900000015 0x1b861b881b8a00000015
0x33902b11b8c00000015 0x1b8d1b8f00000015 0x1b8b161a1b8e000100140008000d000b00050006001f 0x31e1b9100000015
0x31c1b9300000015 0x1b901b921b9400000015 0x1b95161c02dd0001000b0009000d000b00050006001f 0x31e1b9700000015
0x1573201d00000015 0x1575201f00000015 0x161202100000015 0x1ff9202300000015 0x34f202500000015 0x353202700000015
0x2003202900000015 0x333202b00000015 0x1559203d00000015 0x157d203f00000015 0x1581204100000015 0x165204300000015
0x1e1204500000015 0x3700372204600000015 0x20471a65204800000015 0x2049204b00000015 0x371204b00000015 0x375204d00000015
0x35b204f00000015 0x365205100000015 0x2054068600110001004c0003002c 0x205607e800110003004c0003002c
0x2057203c205800000015 0x2059205b00000015 0x2053203e205c00000015 0x17f0d270004000300060001000100050010
0x1510d290006000100040003000100050010 0xd280d260d240d220d200d1e0d1c0d1a0d180d160d1500000011
0xce20cc1003d0063003100050012000100030012 0xce80cdb003d00630030002e000d001f000100030012
0xcfe0cdd003d00630030002e000d001b000100030012 0xd140cdf003d00630030002e000d001a000100030012
0xce80cc1003d0063002f0005001f000100030012 0xcfe0cd9003d0063002f0005001b000100030012
0xd140cc1003d0063002f0005001a000100030012 0x1690d370005000300020001000100050010 0x1510d390002000100050003000100050010
0x16d0d3b0006000300020001000100050010 0x1510d3d0002000100060003000100050010 0x1850d3f0006000300050001000100050010
0x1510d410005000100060003000100050010 0x1850d430006000200050001000100050010 0x1690d450005000100060002000100050010
0x1850d470006000200050003000100050010 0x1690d490005000300060002000100050010
0xd480d460d440d420d400d3e0d3c0d3a0d380d360d3500000011 0xed0d4d0005000100060000000100050010
0x15b0d4d0005000100060000000100050010 0x1830d4d0005000100060000000100050010 0x1470d4f0006000000050001000100050010
0x102f0002000100030000000b00050010 0x10710310003000000020001000b00050010 0x10330002000600030000000b00050010
0x23510350003000000020006000b00050010 0x10370002000600030001000b00050010 0x32d10390003000100020006000b00050010
0x10381036103410321030102e102c102a10281026102500000011 0x2db103d0005000300020001000b00050010
0x103f0002000100050003000b00050010 0x2e510410006000300020001000b00050010 0x10430002000100060003000b00050010
0x2e510450006000300050001000b00050010 0x33910470005000100060003000b00050010 0x24910490006000200050001000b00050010
0x339104b0005000100060002000b00050010 0x104d0006000200050003000b00050010 0x339104f0005000300060002000b00050010
0x104e104c104a10481046104410421040103e103c103b00000011 0x33910530005000100060000000b00050010
0x10710550006000000050001000b00050010 0x32110570002000100060000000b00050010 0x10710590006000000020001000b00050010
0x161105b0002000100050000000b00050010 0x31d105b0002000100050000000b00050010 0x107105d0005000000020001000b00050010
0x130e130d006100a70076007400430078001900030012 0x130e130b006100a7007500420078001900030012
0x2d5132b0004000300060001001900050010 0x43b132b0004000300060001001900050010 0x29f132d0006000100040003001900050010
0x132c132a132900000011 0x13281303005f00a7007500420018001900030012 0x13281325005f00a600a40075004a0018001900030012
0x1303005f00a5007500420010001900030012 0x3a713330005000300020001001a00050010 0x34d13350002000100050003001a00050010
0x2a113370004000300020001001a00050010 0x34d13390002000100040003001a00050010 0x2a1133b0004000300050001001a00050010
0x3ed133d0005000100040003001a00050010 0x265133f0004000200050001001a00050010 0x3a713410005000100040002001a00050010
0x34d13430004000200050003001a00050010 0x3a713450005000300040002001a00050010
0x134413421340133e133c133a1338133613341332133100000011 0x19b13490006000200030000001a00050010
0x34f134b0003000000060002001a00050010 0x19b134d0004000200030000001a00050010 0x34f134f0003000000040002001a00050010
0x19b13510004000200060000001a00050010
0x238423822380237e237c237a23782376237423722370236e236c236a23682366236423622360235e235c235a2358235623550006000000120005000000050028
0x23541c4823522350234e234c234b2347234200010022005a00000012000500060018
0x238823990006000200050000000100140005000000080027 0x2388239b0004000200050000000100140005000000080027
0x2386239d0005000000040002000100140005000000080027 0x238a239f0004000200060000000100140005000000080027
0x238623a10006000000040002000100140005000000080027 0x238623a30006000000040005000100140005000000080027
0x238823a50006000200040005000100140005000000080027 0x23a423a223a0239e239c239a239823970005000100140005000000050028
0x23961c50239423922390238e238c03e70020003b00010014000500060018
0x23d623ca23af23b323d223ce23d903e700000003000100c6000100000007002a
0x23d81c7623c623c423c223c023be23bc03e700000007000100c6000100060029 0x23de23f50006000200030000000100130006000000080027
0x23e223f70003000000060002000100130006000000080027 0x23de23f90004000200030000000100130006000000080027
0x23e023fb0003000000040002000100130006000000080027 0x23e023fd0006000000040002000100130006000000080027
0x23e023ff0006000000040003000100130006000000080027 0x23e424010006000200040003000100130006000000080027
0x240023fe23fc23fa23f823f623f423f30005000100130006000000050028
0x23f21c7a23f023ee23ec23ea23e923e70041006400010013000600050018 0xc6e000103e7000100000003000000060014
0xc8c000203e7000300400043000000060014 0xcc0000103e7000000000005000100060014"

/-- Rows, chunk 16. -/
noncomputable def rowsEIGHT16 : List Nat := nats% "
0x146016800050002000000010004000d 0x168014900050002000000010004000d 0x1480142017d00050004000000010004000d
0x17a0142014700050004000000010004000d 0x15c0158018500060005000100010004000d 0x1660160017300050003000200010004000d
0x16c0166018500060005000200010004000d 0x17e0184017b00060005000400010004000d 0x13e00eb000300020001000000010005000e
0x1460144000400030001000000010005000e 0x14a014400ec000500030001000000010005000e
0x15e000c00eb000b00030001000000010005000e 0x160000a00ed000b00030001000000010005000e
0x15e00ec000b000b00030001000000010005000e 0x16000ea000d000b00030001000000010005000e
0xc00ec0161000b00030001000000010005000e 0xa00ea015f000b00030001000000010005000e
0x16601440017000d00030001000000010005000e 0x16801420019000d00030001000000010005000e
0x16600180143000d00030001000000010005000e 0x16800160145000d00030001000000010005000e
0x14400180169000d00030001000000010005000e 0x14200160167000d00030001000000010005000e
0x178014204c10069001100030001000000010005000e 0x2405af00000015 0x2860276027f00050003000200070004000d
0x280027e029300060005000200070004000d 0x27001d204d30151000a00030001000000070005000e
0x27e01d005e4000d00030001000000070005000e 0x27c05e501d1000d00030001000000070005000e
0x1d205e5027f000d00030001000000070005000e 0x27c027a0151000d000c0001000000070005000e 0x27f0023084000000015
0x841084300000015 0x28d005b084400000015 0x845084700000015 0x6084900000015 0x290084b00000015 0x848084a084c00000015
0x77f047b0025001400070002000000070005000e 0x27400fc000b000b00070003000000070005000e 0xfa084f00000015 0x491085100000015
0x84e0850085200000015 0x1601d00853027d000d00070003000000070005000e 0x66085500000015 0x26e085700000015
0x8540856085800000015 0x27f000d085a00000015 0x85b085d00000015 0xa43035207300001000d00010000001b000b0006000f
0x1dc035203190001000c00030000001b000b0006000f 0x2ac0350033503e7001300080001001b000b0006000f
0x334035202ad03e7001300080001001b000b0006000f 0x2e40334035900010013000a0000001d000b0006000f
0xa8f0358008903e7000d000b0001001d000b0006000f 0x32c0358032103e70011000e0001001d000b0006000f
0x36603680365000600050004000c0004000d 0x3600aa700000015 0x6c0aa900000015 0xaa60aa80aaa00000015 0x35f006b0aac00000015
0xaad0aaf00000015 0x380ab100000015 0x35c0ab300000015 0xab00ab20ab400000015 0x2016203630012000c00050001000c0005000e
0x35f004f0ab800000015 0xab90abb00000015 0xab507e900440011000d000c0003000c0005000e 0x860abd00000015 0x880abf00000015
0xabc0abe0ac000000015 0x860ac300000015 0x3660ac500000015 0x4840c2f00000015 0xc2c0c2e0c3000000015 0x3a0c3300000015
0x3c0c3500000015 0xc320c340c3600000015 0xc310c37018a0437001400130011000100160005000e
0x2cc03dc029d00040003000100170004000d 0x36e018e039d000d000c0001000000170005000e
0x40203c4044f00140011000e000100170005000e 0x4ad04190c3800000015 0xc390c3b00000015
0x450036e02cc0c3a00140012000c000800170005000e 0x1c20190034900030002000000180004000d
0x34801900261000b00060003000100180005000e 0x39e0260019202cf000d00080006000100180005000e
0x41c03e803a001c300120010000d000200180005000e 0x1960262013300020001000000190004000d
0x2e0042002d300050004000100190004000d 0x3ca03a2045500060005000200190004000d 0x2620196034b000b00060003000100190005000e
0x2640136019b000200010000001a0004000d 0x140c3d00000015 0x120c3f00000015 0xc3c0c3e0c4000000015
0x3a60c41020f000d000300020001001a0005000e 0x1f5010118c600000015 0x18c718c900000015 0x1d618cb00000015 0x12018cd00000015
0x18ca18cc18ce00000015 0x18cf151218c803e7001200080003000000010006001f 0x1e3010718d000000015 0x18d118d300000015
0x11018d500000015 0x10e18d700000015 0x18d418d618d800000015 0x18d9151818d203e7000d000b0003000000010006001f
0x1e7010718da00000015 0x18db18dd00000015 0x11418df00000015 0x1dc18e100000015 0x18de18e018e200000015
0x18e3151a18dc03e7000e000b0003000000010006001f 0x1f5010718e400000015 0x18e518e700000015 0x1dc18e900000015
0x12018eb00000015 0x18e818ea18ec00000015 0x18ed151c18e603e70012000b0003000000010006001f 0x1e818ef00000015
0x31c1b9900000015 0x1b961b981b9a00000015 0x1b9b162202eb0001000b000a000d000b00050006001f 0x31c031e1b9c00000015
0x1b9d16280001000d000b000d000b00050006001f 0x31e1b9f00000015 0x31c1ba100000015 0x1b9e1ba01ba200000015
0x1ba3162c03810001000f000b000d000b00050006001f 0x31e1ba500000015 0x31c1ba700000015 0x1ba41ba61ba800000015
0x1ba91630038900010011000b000d000b00050006001f 0x3321bab00000015 0x3301bad00000015 0x1baa1bac1bae00000015
0x1baf1632038d00010012000b000d000b00050006001f 0x31c1bb100000015 0x31e1bb300000015 0x1bb01bb21bb400000015
0x1bb51634039700010014000b000d000b00050006001f 0x35b03211bb600000015 0x1bb71bb900000015
0x19c516361bb80001000e000c000d000b00050006001f 0x37e1bbb00000015 0x205d205f00000015 0x2055203c206000000015
0x2061206300000015 0x36020640ab600130011004c0003002c 0x20652040206600000015 0x2067206900000015
0x144206c04fe0001000000630003002c 0x150087d206f000b000100670003002c 0x1ad6207100000015 0x1ad4207300000015
0x158d207500000015 0x159f207700000015 0x15a3207900000015 0x271207b00000015 0x307207d00000015 0x30c2072207e00000015
0x30e2070208000000015 0x2f5208300000015 0x315208500000015 0x159d209700000015 0x15a1209900000015 0x15af209b00000015
0x15b1209d00000015 0x27b209f00000015 0x36f20a100000015 0x1850d4f0006000000050001000100050010
0xed0d510002000100060000000100050010 0x15b0d510002000100060000000100050010 0x16b0d510002000100060000000100050010
0xd530006000000020001000100050010 0xed0d550002000100050000000100050010 0x1590d550002000100050000000100050010
0x1670d550002000100050000000100050010 0xd570005000000020001000100050010 0x1850d590002000600050000000100050010
0x1670d590002000600050000000100050010 0xd5b0005000000020006000100050010 0x1850d5d0002000600050001000100050010
0x1670d5d0002000600050001000100050010 0x15b0d5f0005000100020006000100050010 0x1830d5f0005000100020006000100050010
0x14d0d5f0005000100020006000100050010 0xd5e0d5c0d5a0d580d560d540d520d500d4e0d4c0d4b00000011
0x15b0d630005000100060000000100050010 0x1830d630005000100060000000100050010 0x1470d650006000000050001000100050010
0x17f0d670004000100060000000100050010 0xeb0d690006000000040001000100050010 0x1430d690006000000040001000100050010
0x17b0d6b0004000100050000000100050010 0x161105f0002000600050000000b00050010 0x31d105f0002000600050000000b00050010
0x33910610005000000020006000b00050010 0x24910630002000600050001000b00050010 0x33910650005000100020006000b00050010
0x106410621060105e105c105a1058105610541052105100000011 0xfea0f39004b00af001100210064000b00030012
0x10020f37004b00af001100210044000b00030012 0x10180f7f004b00af0010000e00230067000b00030012
0xfd20f9b004b00af0010000e00230065000b00030012 0xfea0f9d004b00af0010000e00230064000b00030012
0x10180f37004b00af000f00210067000b00030012 0x10240fcb004b00ae00ac000f00310076000b00030012
0x10180fcd004b00ae00ac000f00310067000b00030012 0x103a0fcf004b00ae00ac000f00310057000b00030012
0x10500fcd004b00ae00ac000f00310056000b00030012 0xf37004b00ad000f00210077000b00030012
0x36910690005000100060000000c00050010 0x10b106b0006000000050001000c00050010 0x165106d0002000100060000000c00050010
0x10b106f0006000000020001000c00050010 0x16510710002000100050000000c00050010 0x10b10730005000000020001000c00050010
0x16510750002000600050000000c00050010 0x36910770005000000020006000c00050010 0x3cd13530006000000040002001a00050010
0x1c513550004000300060000001a00050010 0x40513570006000000040003001a00050010 0x34f13590004000300060002001a00050010
0x405135b0006000200040003001a00050010 0x135a13581356135413521350134e134c134a1348134700000011
0x1330132f008d0037006d004f0029000c0078001a00030012 0x1346132f008d0037006b004f0029000c0064001a00030012
0x35313610005000300020001001b00050010 0x2a313630002000100050003001b00050010 0x35313650004000300020001001b00050010
0x2a313670002000100040003001b00050010 0x42313690004000300050001001b00050010 0x2a3136b0005000100040003001b00050010
0x423136d0004000200050001001b00050010 0x267136f0005000100040002001b00050010 0x2d7136f0005000100040002001b00050010
0x42313710004000200050003001b00050010 0x35313730005000300040002001b00050010
0x13721370136e136c136a13681366136413621360135f00000011 0x135e135d0089006d006300140007001b00030012
0x351137d0006000200030000001b00050010 0x19d137f0003000000060002001b00050010 0x35113810004000200030000001b00050010
0x19d13830003000000040002001b00050010 0xcd800010001000000040005000100060014 0x470cda000403e7000d0000000d000100060014
0xcdc0001000100000004000d000100060014 0xcde000103e700000008000d000100060014 0xce0000103e7000000100015000100060014
0x230d2a004003e7001400000045000100060014 0xd2c000403e7000300440045000100060014 0xd2e000403e7000300400045000100060014
0x470d30000403e7000d0044004d000100060014 0x390d30000803e700110044004d000100060014
0x3800360d30000c03e700110044004d000100060014 0x470d32000403e7000d0040004d000100060014
0xdf8000203e7000000000006000300060014 0xe10000203e700000008000e000300060014 0xe5a03e7000300400041000600050014
0xe5c00010001000000000009000700060014 0xe7a0001000100000004000d000700060014 0xeba000803e7000a00400049000700060014
0xed200020001000000000012000800060014 0xeec001003e7000a00200032000800060014 0xf06000803e7000700000018000a00060014
0xf1e0010000100080018001c000a00060014 0xf3600010001000100000021000b00060014 0xf38000103e7000100200021000b00060014
0x170f7e002003e7000d00000023000b00060014"

/-- Rows, chunk 17. -/
noncomputable def rowsEIGHT17 : List Nat := nats% "
0x14205b100000015 0x5ae05b005b200000015 0x18405b300ea0061001400030001000000010005000e
0x5b3005e00ea0183001400030001000000010005000e 0x6405b500000015 0xec05b700000015 0x5b405b605b800000015
0x15a015605b9000a00080001000000010005000e 0x15f005b05ba00000015 0x5bb05bd00000015
0x1660164000d000c0001000000010005000e 0x1660163000d000c0001000000010005000e 0x16605bf00000015 0x605c100000015
0x5be05c005c200000015 0x17a05c30012000d0001000000010005000e 0x5c3017d0012000d0001000000010005000e
0x169002305c400000015 0x5c505c700000015 0x17605c900000015 0x5a05cb00000015 0x179005b05ca00000015 0x5cb05cd00000015
0x5c805ca05cc00000015 0x3c05cf00000015 0x68085f00000015 0x292086100000015 0x85e0860086200000015
0x28a027c078506c60011000d0002000100070005000e 0x6a086500000015 0x6c086700000015 0x8640866086800000015 0x38086b00000015
0x274086d00000015 0x86a086c086e00000015 0x27e087300000015 0x4087500000015 0x8720874087600000015
0x28c087701510012000d0005000100070005000e 0x2e087900000015 0x276087b00000015 0x878087a087c00000015
0x27c02740281000e000d000b000100070005000e 0x282027c02760151000f000d000b000100070005000e
0x28a027c08700011000d000b000100070005000e 0x28a086f027f0011000d000b000100070005000e
0x27c086f02890011000d000b000100070005000e 0x294027408420014000d000b000100070005000e 0x3e087f00000015 0x284088100000015
0xac20ac40ac600000015 0x97503700aae00010011000a0001001a000c0006000f 0xaab0370097800010011000a0001001a000c0006000f
0x880374035b03e7000d000c0000001b000c0006000f 0x166024c010f000200010000000d0004000d
0x2b0010e01e3000400010000000d0004000d 0x1b00168031d000300020000000d0004000d 0x1b20166031f000300020000000d0004000d
0x31e016801b3000300020000000d0004000d 0x2200168000500020000000d0004000d 0x1680223000500020000000d0004000d
0x38c01e20221000500040000000d0004000d 0x23603960221000600050000000d0004000d 0x31e024c027f000300020001000d0004000d
0x2ec0388027f000600030001000d0004000d 0x2ea027e0389000600030001000d0004000d 0x39002b002eb000600040001000d0004000d
0x31c0387000500030002000d0004000d 0x384031c000500030002000d0004000d 0x38c035d000500040002000d0004000d
0x38c035a000500040002000d0004000d 0x37c0396000600050002000d0004000d 0x396037f000600050002000d0004000d
0x3900396038d000600050004000d0004000d 0x394038c0391000600050004000d0004000d 0x265002b0c4200000015 0xc430c4500000015
0x2a001980c440007000600030001001a0005000e 0x1c60352019d000300020000001b0004000d 0x2a3000d0c4600000015
0xc470c4900000015 0x35201380c48000b000700030000001b0005000e 0x3500266019d000b000600030001001b0005000e 0x2c0c4b00000015
0x3500c4d00000015 0xc4a0c4c0c4e00000015 0xc4f02a2019d000b000700030001001b0005000e 0x860c5100000015 0x4220c5300000015
0xc500c520c5400000015 0x3a80c55045f03e70012000d0000001b001b0006000f 0x2a40268013b0007000600030000001c0005000e
0x426037602130012000c00030000001c0005000e 0x3aa0c5700000015 0x200c5900000015 0xc560c580c5a00000015
0xc5b035404570014000d000b0004001c0005000e 0x1c8035601a1000300020000001d0004000d 0x22c03b0019f000500020000001d0004000d
0x22e019e03b1000500020000001d0004000d 0x10a18f100000015 0x18ee18f018f200000015 0x1e1011318f400000015
0x18f518f700000015 0x18f3151e18f603e7000e000c0003000000010006001f 0x1fc18f900000015 0x10e18fb00000015
0x18f818fa18fc00000015 0x1e3012918fe00000015 0x18ff190100000015 0x18fd1522190003e70014000d0003000000010006001f
0x10f0101190200000015 0x1903190500000015 0x2b214fa190403e7000d00000008000000010006001f 0x2b500ed190600000015
0x1907190900000015 0x16bd14fe190803e7000e00010008000000010006001f 0x1da190b00000015 0x154190d00000015
0x190a190c190e00000015 0x2b70145191000000015 0x1911191300000015 0x1e8191500000015 0x154191700000015
0x19141916191800000015 0x31c1bbd00000015 0x1bba1bbc1bbe00000015 0x1bbf163a03210001000e000d000d000b00050006001f
0x31e1bc100000015 0x3821bc300000015 0x1bc01bc21bc400000015 0x1bc5163c03270001000f000d000d000b00050006001f
0x31e1bc700000015 0x31c1bc900000015 0x1bc61bc81bca00000015 0x1bcb1640032f00010011000d000d000b00050006001f
0x3321a1d164300010012000d000d000b00050006001f 0x3301a23164500010012000d000d000b00050006001f 0x38e1bcd00000015
0x32c1bcf00000015 0x1bcc1bce1bd000000015 0x1a291bd1165b000100120011000d000b00050006001f 0x38d03351bd200000015
0x1bd31bd500000015 0x1a2f165e1bd4000100130012000d000b00050006001f 0x38d03391bd600000015 0x1bd71bd900000015
0x1a3516601bd8000100140012000d000b00050006001f 0x19db19d5163900010012000c000e000b00050006001f 0x37d03211bda00000015
0x37120a300000015 0x2e920a500000015 0x37720ab00000015 0x20a920a7000500000000000c000300050025
0x20ac027b000b0007006c0003002c 0x20ae035f0011000b006c0003002c 0x20b00bc600110001006c0003002c 0x20ad209a20b200000015
0x20b320b500000015 0x20b6027b00080007006c0003002c 0x20b7209620b800000015 0x20b920bb00000015
0x20bc0aba00110003006c0003002c 0x20be0890000d0007006c0003002c 0x20c0089400120007006c0003002c 0x20c1209c20c200000015
0x20c320c500000015 0x20bf209c20c600000015 0x20c720c900000015 0x20cc035f00130011006c0003002c 0x159720d500000015
0x15ad20d700000015 0x15b320d900000015 0x27b20db00000015 0x36f20dd00000015 0xeb0d6d0005000000040001000100050010
0x1430d6d0005000000040001000100050010 0x17b0d6f0004000600050000000100050010 0x14b0d710005000000040006000100050010
0x17b0d730004000600050001000100050010 0x15b0d750005000100040006000100050010 0x1830d750005000100040006000100050010
0xd740d720d700d6e0d6c0d6a0d680d660d640d620d6100000011 0x1610d790005000300060002000100050010
0x1690d790005000300060002000100050010 0x1770d790005000300060002000100050010 0x1830d790005000300060002000100050010
0x15f0d7b0006000200050003000100050010 0x1790d7b0006000200050003000100050010 0x1670d7b0006000200050003000100050010
0x1850d7b0006000200050003000100050010 0xd7a0d780d7700000011 0x1510d7f0006000100030000000100050010
0x1770d810003000000060001000100050010 0x1510d830005000100030000000100050010 0x1470d850003000000050001000100050010
0x1510d870002000100030000000100050010 0xd890003000000020001000100050010 0x15b0d8b0005000100060000000100050010
0x1470d8d0006000000050001000100050010 0x35b10790002000600050001000c00050010 0x369107b0005000100020006000c00050010
0x107a10781076107410721070106e106c106a1068106700000011 0x1066008500040029000c00030012
0x11110830002000100030000000d00050010 0x31f10850003000000020001000d00050010 0x11110870005000100030000000d00050010
0x38510890003000000050001000d00050010 0x111108b0004000100030000000d00050010 0x1e3108d0003000000040001000d00050010
0x111108f0005000100020000000d00050010 0x10910002000000050001000d00050010 0x11110930004000100020000000d00050010
0x35b10950002000000040001000d00050010 0x11110970004000100050000000d00050010 0x1e310990005000000040001000d00050010
0x31f109b0005000300020000000d00050010 0x109d0002000000050003000d00050010 0x31f109f0004000300020000000d00050010
0x35b10a10002000000040003000d00050010 0x38510a30004000300050000000d00050010 0x1e310a50005000000040003000d00050010
0x10a70004000200050000000d00050010 0x1e310a90005000000040002000d00050010 0x31f10ab0005000300020001000d00050010
0x3cf13850004000200060000001b00050010 0x19d13870006000000040002001b00050010 0x40713890004000300060000001b00050010
0x1c7138b0006000000040003001b00050010 0x407138d0004000300060002001b00050010 0x351138f0006000200040003001b00050010
0x138e138c138a13881386138413821380137e137c137b00000011 0x135e13790089006c006a0063001c0007001b00030012
0x137a135d0089006b00630014001b001b00030012 0x31313950004000100060000001c00050010 0x44313950004000100060000001c00050010
0x13b13970006000000040001001c00050010 0x21313970006000000040001001c00050010 0x13961394139300000011
0x13921391008d00a700a30048006d001c00030012 0x13d13bd0005000100060000001d00050010 0x22f13bd0005000100060000001d00050010
0x31713bd0005000100060000001d00050010 0x22d13bf0006000000050001001d00050010 0x45b13bf0006000000050001001d00050010
0x13d13c10002000100060000001d00050010 0x1a113c10002000100060000001d00050010 0x31713c10002000100060000001d00050010
0x19f13c30006000000020001001d00050010 0x3d313c30006000000020001001d00050010 0xf9a00010001000100020023000b00060014
0xf9c000103e7000100200023000b00060014 0xfca001003e7000a00300031000b00060014 0xfcc00010001000600100031000b00060014
0xfce000103e7000600200031000b00060014 0x3d0fd000010001000100000061000b00060014 0xfe8002003e7000d00600061000b00060014
0x1000002003e7000d00400061000b00060014 0x3d101e00010001000100020063000b00060014
0x71020004003e7001200600063000b00060014 0x800061020004103e7001200600063000b00060014
0x171022002003e7000d00400063000b00060014 0x107c00040001000100000024000d00060014 0x107e000403e7000100200024000d00060014
0x1b10c4000203e7000000000026000d00060014 0x10dc000403e7000100240026000d00060014 0x10de000403e7000100200026000d00060014
0x31110c0004000100010000002c000d00060014 0x1124002003e7000b0028002c000d00060014 0x113c002003e7000b0008002c000d00060014
0x31115a000403e70001002c002e000d00060014 0x31115c000403e700010028002e000d00060014
0x30002e115c000c03e700010028002e000d00060014 0x27115c000803e700070028002e000d00060014
0x115e001003e7001300300034000d00060014"

/-- Rows, chunk 18. -/
noncomputable def rowsEIGHT18 : List Nat := nats% "
0xea05d100000015 0x5ce05d005d200000015 0xc05d500000015 0x14205d700000015 0x5d405d605d800000015 0x14205db00000015
0xa05dd00000015 0x5da05dc05de00000015 0x15205e100000015 0x1805e300000015 0x151001905e200000015 0x5e305e500000015
0x5e005e205e400000015 0x14205e700000015 0x1605e900000015 0x5e605e805ea00000015 0x145005f05ec00000015 0x5ed05ef00000015
0x15b000b05f200000015 0x5f305f500000015 0x1605f700000015 0x15c05f900000015 0x5f605f805fa00000015 0x1605fd00000015
0x16005fd00000015 0x87e0880088200000015 0x27f0021088400000015 0x885088700000015
0x292027608860014000d000b000400070005000e 0x46088900000015 0x2770047088800000015 0x274088b00000015 0x889088d00000015
0x888088a088c00000015 0x27b0047088e00000015 0x88f089100000015 0x27b008d089200000015 0x893089500000015
0x28a027c088c0011000d000b000700070005000e 0x27e088d028b0011000d000b000700070005000e 0xac089700000015 0x27c089900000015
0x8960898089a00000015 0xac089d00000015 0x27e089f00000015 0x89c089e08a000000015 0xac08a300000015 0x28808a500000015
0x8a208a408a600000015 0x27008a900000015 0x166010e01b10003000200010000000d0005000e
0x1e2016602210004000300010000000d0005000e 0x27e016604d60007000300010000000d0005000e
0x16604dd027d0007000300010000000d0005000e 0x2ec01e204fb0169000a000300010000000d0005000e
0x31e060d0111000b000300010000000d0005000e 0x31c0110060c000b000300010000000d0005000e
0x31e010e0612000b000300010000000d0005000e 0x6130110031f000b000300010000000d0005000e
0x60d010e031d000b000300010000000d0005000e 0x180ac900000015 0x1680ac900000015 0x160acb00000015 0x1660acb00000015
0xac80aca0acc00000015 0x1e20acd000d000300010000000d0005000e 0x2dc0168010e000d000900010000000d0005000e
0x35a0166000d000c00010000000d0005000e 0x38c000801670012000d00010000000d0005000e
0x38e000601690012000d00010000000d0005000e 0x38c016800070012000d00010000000d0005000e
0x80168038f0012000d00010000000d0005000e 0x60166038d0012000d00010000000d0005000e 0x38900070ace00000015
0xacf0ad100000015 0x23a01a003d1000600020000001d0004000d 0x23c019e03d3000600020000001d0004000d
0x4460458042d000600050004001d0004000d 0x45a042c0447000600050004001d0004000d 0x180c5d00000015 0x19e0c5f00000015
0xc5c0c5e0c6000000015 0x3b00c610217000d000300010000001d0005000e 0x2140c6103af000d000300010000001d0005000e
0x3b0037801a1000d000c00010000001d0005000e 0x3b0019e037b000d000c00010000001d0005000e
0x40c031602a70011000a00070000001d0005000e 0x26a01a00359000b000600030001001d0005000e 0xb20c6300000015 0x19e0c6500000015
0xc620c640c6600000015 0x3b002d80c670359000d000b00080001001d0005000e 0x3b0035803d3000e000d000b0001001d0005000e
0x446037a021402d90013000c00080003001d0005000e 0x860c6900000015 0x3d20c6b00000015 0xc680c6a0c6c00000015
0x3ae0c6d04610001000e000d0001001d001d0006000f 0xc6d03b10001000e000d0001001d001d0006000f
0x3d2040a046103e70011000e0001001d001d0006000f 0x19191500191203e7000e00010008000300010006001f 0x1dd01d5191a00000015
0x191b191d00000015 0x2aa1504191c03e7000b00030008000300010006001f 0x14f414f70006000100000000000100050022
0x150215070006000400000003000100050022 0x150e15130005000400010008000100050022 0x1516150d000600020001000a000100050022
0x151014f81505000400010000000b000100050022 0x15201523000600050002000d000100050022
0x150a1501000600020000000e000100050022 0x150814ff000600020000000e000100050022 0x1524151b000600030002000e000100050022
0x1526151f000600040002000e000100050022 0x151415130005000400010012000100050022 0x152815230006000500020014000100050022
0x14fb191f000d000000000001000000050024 0x150719210013000000030001000000050024 0x15111923000b000000080001000000050024
0x192503480346151102d002ce003000000001000b000500080001000200080024
0x192703480346151102d002ce003000000001000b000500080001000200080024
0x192900f000f214f901dc01de0007000003e700000002000b0001000200080024
0x192801e3151901dc01de000703e703e7000d0002000b0001000200080024 0x1521192b000d0000000e0001000000050024
0x14fd192d00120001000000030024 0x1bdb1bdd00000015 0x32b02251bde00000015 0x1bdf1be100000015
0x21e15fc1be00001001000040010000b00050006001f 0x2841be300000015 0x3281be500000015 0x1be21be41be600000015
0x1be70274160d0001001000070010000b00050006001f 0x32b02f31be800000015 0x1be91beb00000015
0x2e416261bea00010010000a0010000b00050006001f 0x385032b1bec00000015 0x1bed1bef00000015
0x31e163e1bee00010010000d0010000b00050006001f 0x3df032b1bf000000015 0x1bf11bf300000015
0x32e16521bf20001001100100010000b00050006001f 0x3e01bf500000015 0x3281bf700000015 0x1bf41bf61bf800000015
0x3321bf916550001001200100010000b00050006001f 0x239015f1bfa00000015 0x1bfb1bfd00000015
0x17d115e41bfc0001000500010011000b00050006001f 0x17815e817fa0001000b00010011000b00050006001f 0x37320df00000015
0x2e720e100000015 0x35f20e300000015 0x37720e500000015 0x20af20d620e600000015 0x20e720e900000015 0x20bd20d420ea00000015
0x20eb20ed00000015 0x20b120d420ee00000015 0x20ef20f100000015 0x20cd20d820f200000015 0x20f320f500000015
0x3aa03ac20f800000015 0x20f91adf20fa00000015 0x39220fc02b100130008006d0003002c 0x159920ff00000015 0x15b7210100000015
0x27d210300000015 0x3a7210900000015 0x2eb210b00000015 0x389210d00000015 0x20fb210f00000015
0x21072105000100000001000d000300050025 0x1595211700000015 0x15b9211900000015 0x15b0d8f0002000100060000000100050010
0xd910006000000020001000100050010 0x1590d930002000100050000000100050010 0xd950005000000020001000100050010
0x1770d970005000300060000000100050010 0x1470d990006000000050003000100050010 0x1770d9b0002000300060000000100050010
0xd9d0006000000020003000100050010 0x1670d9f0002000300050000000100050010 0xda10005000000020003000100050010
0x1670da30002000600050000000100050010 0xda50005000000020006000100050010 0x1770da70005000300060001000100050010
0x1590da90006000100050003000100050010 0x1770dab0002000300060001000100050010 0x14d0dad0006000100020003000100050010
0x1670daf0002000300050001000100050010 0x14d0db10005000100020003000100050010 0x1670db30002000600050001000100050010
0x14d0db50005000100020006000100050010 0x1670db70002000600050003000100050010 0x1770db90005000300020006000100050010
0xdb80db60db40db20db00dae0dac0daa0da80da60da40da20da00d9e0d9c0d9a0d980d960d940d920d900d8e0d8c0d8a0d880d860d840d820d800d7e0d7d00000011
0x15f0dbd0006000200030000000100050010 0xdbf0003000000060002000100050010 0x10ad0002000100050003000d00050010
0x31f10af0004000300020001000d00050010 0x35b10b10002000100040003000d00050010 0x38510b30004000300050001000d00050010
0x2b110b50005000100040003000d00050010 0x10b70004000200050001000d00050010 0x2b110b90005000100040002000d00050010
0x10bb0004000200050003000d00050010 0x38110bd0005000300040002000d00050010
0x10bc10ba10b810b610b410b210b010ae10ac10aa10a810a610a410a210a0109e109c109a10981096109410921090108e108c108a1088108610841082108100000011
0x11110c10002000100030000000d00050010 0x16910c10002000100030000000d00050010 0x27d10c10002000100030000000d00050010
0x31d10c10002000100030000000d00050010 0x10f10c30003000000020001000d00050010 0x27f10c30003000000020001000d00050010
0x31f10c30003000000020001000d00050010 0x10c210c010bf00000011 0x10be107d00890049001900240001000d00030012
0x38910c90005000300060001000d00050010 0x2dd10cb0006000100050003000d00050010 0x39710cb0006000100050003000d00050010
0x38910cd0004000300060001000d00050010 0x27d10cf0006000100040003000d00050010 0x2b110cf0006000100040003000d00050010
0x13d13c50002000100050000001d00050010 0x1a113c50002000100050000001d00050010 0x3af13c50002000100050000001d00050010
0x19f13c70005000000020001001d00050010 0x3b113c70005000000020001001d00050010 0x45b13c90002000600050000001d00050010
0x3af13c90002000600050000001d00050010 0x19f13cb0005000000020006001d00050010 0x3b113cb0005000000020006001d00050010
0x45b13cd0002000600050001001d00050010 0x3af13cd0002000600050001001d00050010 0x31713cf0005000100020006001d00050010
0x26b13cf0005000100020006001d00050010 0x3b113cf0005000100020006001d00050010
0x13ce13cc13ca13c813c613c413c213c013be13bc13bb00000011 0x13ba13b9008900b300af00300029001d00030012
0x13b613b213ae13aa13a613d613d103e7000200000000001d000000000007002a
0x13d013b9008900b300af0030000000290000001d000000060029 0x13d13db0003000100060000001d00050010
0x1c913db0003000100060000001d00050010 0x40d13dd0006000000030001001d00050010 0x13d13df0002000100060000001d00050010
0x1a113df0002000100060000001d00050010 0x3d313e10006000000020001001d00050010 0x13d13e30002000100030000001d00050010
0x1160000403e7000c00100034000d00060014 0x118e00080001000700000028001100060014 0x1190000803e700070028002a001100060014
0x1192002003e7000b0028002c001100060014 0x11ee00040001000300000044001200060014 0x120c004003e700130008004c001200060014
0x122400100001000800000050001300060014 0x1252001003e7000800500051001300060014 0x126a00200001000d00000060001400060014
0x1282004003e7001200600062001400060014 0x12a2000103e7000000100011001500060014 0x12ba00010001000600100031001500060014
0x12c0001003e7000800500051001500060014 0x12de0002000100000000000a001700060014 0x12e0000203e700000008000a001700060014
0x12fe000203e700080040004a001700060014 0x130200020001000300000042001900060014 0x130a000203e7000300400042001900060014
0x130c000203e7000300400043001900060014 0x13240002000100080008004a001900060014 0x132e03e700000008000c001a00050014
0x135c000403e7000300100014001b00060014 0x13780010000100080018001c001b00060014 0x139000080001000a00000048001c00060014
0x139800100001000a00000030001d00060014"

/-- Rows, chunk 19. -/
noncomputable def rowsEIGHT19 : List Nat := nats% "
0x161001705fc00000015 0x15e05ff00000015 0x5fd060100000015 0x5fc05fe060000000015 0x16060300000015 0x18060500000015
0x1610019060400000015 0x605060700000015 0x6020604060600000015 0xc060900000015 0x168060900000015 0x166060b00000015
0x167000b060a00000015 0x60b060d00000015 0x608060a060c00000015 0xc060f00000015 0x166060f00000015 0xa061100000015
0x169000b061000000015 0x611061300000015 0x60e0610061200000015 0xc061500000015 0x16c061700000015 0x6140616061800000015
0x178061b00000015 0xac08ab00000015 0x8a808aa08ac00000015 0x8608af00000015 0x29208b100000015 0x8ae08b008b200000015
0x28e08a70276027100130011000b000a00070005000e 0x869028c027c027100140012000d000a00070005000e
0x84d029a084603e7001300120001001600070006000f 0x1d0029c053e03e7000300000000001700070006000f
0x7a9029e00fd03e7000300000000001900070006000f 0x7fb02a201510001000300010000001b00070006000f
0x290029202a503e7001400130001001c00070006000f 0x8b302a6027d00010014000d0001001d00070006000f
0x1560240010100020001000000080004000d 0x1a802aa015700030002000000080004000d 0x230015602b500060002000000080004000d
0x232015402b700060002000000080004000d 0x15604c7026f000700030001000000080005000e
0x2b2021a0155000d00040001000000080005000e 0x5c08b500000015 0x5a08b700000015 0x8b408b608b800000015 0x5c08bb00000015
0x5a08bd00000015 0x8ba08bc08be00000015 0x60ad300000015 0x3900ad500000015 0xad20ad40ad600000015 0x240ad900000015
0x38c0adb00000015 0xad80ada0adc00000015 0x38c0adf00000015 0x38d00250ade00000015 0x220ae100000015 0x38f00230ae000000015
0xae10ae300000015 0xadf0ae300000015 0xade0ae00ae200000015 0x60ae500000015 0x3960ae700000015 0xae40ae60ae800000015
0x27e010e024d0007000600030000000d0005000e 0x31c0110085c000b000700030000000d0005000e 0x31e0aeb00000015
0x31c0aed00000015 0xaea0aec0aee00000015 0x39207c1010e038f0013001200030000000d0005000e 0x38c0af100000015
0x600af300000015 0xaf00af20af400000015 0x3d2040d03e70011000e0001001d001d0006000f
0x3d0045a046100010014000e0001001d001d0006000f 0x45a03d300010014000e0001001d001d0006000f 0x33904b20f9600000015
0xf970f9900000015 0x22000612bf0014001200150003002b 0x24000812bd0014001200150003002b 0x2212bc00090014001200150003002b
0x5e13000014001300170003002b 0x6613260011000a00190003002b 0x360026137700110007001b0003002b
0x380028137500110007001b0003002b 0x139a001b00140000001d0003002b 0x89001b139e00000015 0x139f13a100000015
0x139c13a0000d0000001d0003002b 0x139b045b13a400000015 0x13a513a700000015 0x139d045b13a800000015 0x13a913ab00000015
0x139d03d313ac00000015 0x13ad13af00000015 0x13a303d313b000000015 0x13b113b300000015 0x13a3023d13b400000015
0x192e0107151d01220120000103e7000b000000120001000200070024
0x193002d315130420041e0032000100010008000600120001000200080024 0x18b7152e00eb0001000300000003000100020006001f
0x168193300000015 0x142193500000015 0x19321934193600000015 0x1937154e01e30001000d00010003000100020006001f
0x1dc193900000015 0x1de193b00000015 0x1938193a193c00000015 0x193d155601610001000b00030003000100020006001f
0x1e30151193e00000015 0x193f194100000015 0x1f10151194200000015 0x1943194500000015 0x178194700000015 0x1d0194900000015
0x19461948194a00000015 0x1d5015b194c00000015 0x194d194f00000015 0x1e3015b195000000015 0x1951195300000015
0x168195500000015 0x166195700000015 0x19541956195800000015 0x17615e617f40001000b00010011000b00050006001f
0x1601bff00000015 0x15e1c0100000015 0x1bfe1c001c0200000015 0x1c0315ea18400001000f00010011000b00050006001f
0x32e1c0500000015 0x2ba1c0700000015 0x1c041c061c0800000015 0x1c09161602ad0001001100080011000b00050006001f
0x32102f51c0a00000015 0x1c0b1c0d00000015 0x1aa516241c0c0001000e000a0011000b00050006001f
0x31c162a1bdc03e7000e000b000e000d00050006001f 0x38501b71c0e00000015 0x1c0f1c1100000015
0x1b215ee1c100001001000020010000d00050006001f 0x19bf15fa1b680001000b00040010000d00050006001f 0x3861c1300000015
0x2841c1500000015 0x1c121c141c1600000015 0x1c17027e160f0001001000070010000d00050006001f
0x31e162e1bee00010010000b0010000d00050006001f 0x3861c1900000015 0x3e01c1b00000015 0x1c181c1a1c1c00000015
0x15bb211b00000015 0x28b211d00000015 0x401211f00000015 0x405212100000015 0x2f5212300000015 0x409212500000015
0x15c015c2213600000015 0x21371b2d213800000015 0x2139213b00000015 0x15c615c8213c00000015 0x213d1b2f213e00000015
0x213f214100000015 0x15cb214300000015 0x15cd214500000015 0x189214700000015 0x1d331b31214800000015 0x2149214b00000015
0x19d214d00000015 0x15b214f00000015 0x19e01a0215000000015 0x21511b33215200000015 0x2153215500000015 0x17f215700000015
0x2158017f0013000300810003002c 0x21592144215a00000015 0x15f0dc10005000200030000000100050010
0xdc30003000000050002000100050010 0x1710dc50004000200030000000100050010 0xdc70003000000040002000100050010
0x1830dc90005000200060000000100050010 0xdcb0006000000050002000100050010 0x17f0dcd0004000200060000000100050010
0xdcf0006000000040002000100050010 0x17b0dd10004000200050000000100050010 0xdd30005000000040002000100050010
0x1830dd50005000300060000000100050010 0x13f0dd70006000000050003000100050010 0x17f0dd90004000300060000000100050010
0x13f0ddb0006000000040003000100050010 0x17b0ddd0004000300050000000100050010 0x13f0ddf0005000000040003000100050010
0x17b0de10004000600050000000100050010 0x1830de30005000000040006000100050010 0x1830de50005000300060002000100050010
0x15f0de70006000200050003000100050010 0x1650de90004000300060002000100050010 0x15f0deb0006000200040003000100050010
0x1650ded0004000300050002000100050010 0x15f0def0005000200040003000100050010 0x1650df10004000600050002000100050010
0x38510d10004000300050001000d00050010 0x38d10d10004000300050001000d00050010 0x27d10d30005000100040003000d00050010
0x2b110d30005000100040003000d00050010 0x39710d50004000600050001000d00050010 0x38d10d50004000600050001000d00050010
0x2eb10d70005000100040006000d00050010 0x2b110d70005000100040006000d00050010 0x39710d90004000600050003000d00050010
0x38d10d90004000600050003000d00050010 0x38910db0005000300040006000d00050010
0x10da10d810d610d410d210d010ce10cc10ca10c810c700000011 0x27f10e30005000300020001000d00050010
0x31f10e30005000300020001000d00050010 0x10e50002000100050003000d00050010 0x27f10e70004000300020001000d00050010
0x31f10e70004000300020001000d00050010 0x35b10e90002000100040003000d00050010 0x38510eb0004000300050001000d00050010
0x2b110ed0005000100040003000d00050010 0x38f10ed0005000100040003000d00050010 0x10ef0004000200050001000d00050010
0x2b110f10005000100040002000d00050010 0x38f10f10005000100040002000d00050010 0x10f30004000200050003000d00050010
0x1a113e30002000100030000001d00050010 0x35913e50003000000020001001d00050010 0x23d13e70002000600030000001d00050010
0x35913e90003000000020006001d00050010 0x40d13eb0002000600030001001d00050010 0x35913ed0003000100020006001d00050010
0x13ec13ea13e813e613e413e213e013de13dc13da13d900000011 0x13d81399008900b300af00300009001d00030012
0x3af13f10006000200050000001d00050010 0x45b13f10006000200050000001d00050010 0x19f13f30005000000060002001d00050010
0x3b113f30005000000060002001d00050010 0x1a113f50004000200050000001d00050010 0x3af13f50004000200050000001d00050010
0x19f13f70005000000040002001d00050010 0x3b113f70005000000040002001d00050010 0x1a113f90004000200060000001d00050010
0x3d113f90004000200060000001d00050010 0x19f13fb0006000000040002001d00050010 0x3d313fb0006000000040002001d00050010
0x22f13fd0004000500060000001d00050010 0x45913fd0004000500060000001d00050010 0x22d13ff0006000000040005001d00050010
0x45b13ff0006000000040005001d00050010 0x3b114010004000500060002001d00050010 0x13b8001003e7000a00200030001d00060014
0x1414001003e7000a00200032001d00060014 0x1446000403e7000c00100034001d00060014 0x144800040001000c00200034001d00060014
0x32e032c0178017601de01dc01440142031e031c016801660000001b 0x3960394018401820110010e00ec00ea031e031c0160015e0000001b
0x2760274027e027c03320330038e038c0160015e016801660000001b"

/-- Packed rows of core EIGHT, in chunks. -/
noncomputable def rowsEIGHT : List (List Nat) := [rowsEIGHT0, rowsEIGHT1, rowsEIGHT2, rowsEIGHT3, rowsEIGHT4, rowsEIGHT5, rowsEIGHT6, rowsEIGHT7, rowsEIGHT8,
  rowsEIGHT9, rowsEIGHT10, rowsEIGHT11, rowsEIGHT12, rowsEIGHT13, rowsEIGHT14, rowsEIGHT15, rowsEIGHT16,
  rowsEIGHT17, rowsEIGHT18, rowsEIGHT19]

/-- The three class clauses of core EIGHT: the solid is not a right prism over 0123, 0245, 2356. -/
def clausesEIGHT : List (List LitW) := [
  [((true, W.base (V.tp 1 13)) : LitW), ((true, W.base (V.tq 1 13)) : LitW), ((true, W.base (V.tp 11 13)) : LitW), ((true, W.base (V.tq 11 13)) : LitW), ((true, W.base (V.tp 1 3)) : LitW), ((true, W.base (V.tq 1 3)) : LitW), ((true, W.base (V.tp 3 11)) : LitW), ((true, W.base (V.tq 3 11)) : LitW), ((true, W.base (V.tp 1 17)) : LitW), ((true, W.base (V.tq 1 17)) : LitW), ((true, W.base (V.tp 11 17)) : LitW), ((true, W.base (V.tq 11 17)) : LitW)],
  [((true, W.base (V.tp 1 11)) : LitW), ((true, W.base (V.tq 1 11)) : LitW), ((true, W.base (V.tp 11 13)) : LitW), ((true, W.base (V.tq 11 13)) : LitW), ((true, W.base (V.tp 0 1)) : LitW), ((true, W.base (V.tq 0 1)) : LitW), ((true, W.base (V.tp 0 13)) : LitW), ((true, W.base (V.tq 0 13)) : LitW), ((true, W.base (V.tp 1 20)) : LitW), ((true, W.base (V.tq 1 20)) : LitW), ((true, W.base (V.tp 13 20)) : LitW), ((true, W.base (V.tq 13 20)) : LitW)],
  [((true, W.base (V.tp 1 13)) : LitW), ((true, W.base (V.tq 1 13)) : LitW), ((true, W.base (V.tp 1 11)) : LitW), ((true, W.base (V.tq 1 11)) : LitW), ((true, W.base (V.tp 13 18)) : LitW), ((true, W.base (V.tq 13 18)) : LitW), ((true, W.base (V.tp 11 18)) : LitW), ((true, W.base (V.tq 11 18)) : LitW), ((true, W.base (V.tp 7 13)) : LitW), ((true, W.base (V.tq 7 13)) : LitW), ((true, W.base (V.tp 7 11)) : LitW), ((true, W.base (V.tq 7 11)) : LitW)]]

end Minimality.H08K.SAT
