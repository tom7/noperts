-- Generated; do not edit by hand.
module

public meta import Minimality.SAT.Data
public import Minimality.Type16SAT.TCore

@[expose] public section

/-!
Core ALL of type 24: untrusted data, every row is checked in Lean.

Names: terms of `W` (TCore) in the prefix notation of `prefix_terms%` (Minimality/SAT/Data.lean); variable `i` of a row is name `i`,
counted from 1.  Rows: one number per clause, as `Minimality.SATRow.decRow` reads it: 16 bit digits, low digit first: family + 1,
the number of parameters, the parameters, and a code for each literal, `2 i + (1 if negated)`.
-/

set_option maxRecDepth 100000
open Minimality.H29.SAT

namespace Minimality.H24T.SAT
open Minimality.H16T.SAT

/-- Names, chunk 0. -/
noncomputable def namesALL0 : List W := prefix_terms% W V "
base kv 3 4 15 base ng kv 3 4 15 base ng fv 2 3 4 base fv 2 3 4 base fv 4 3 5 base ng fv 4 3 5 base ng kv 3 3 16 base
kv 3 3 16 base fv 6 0 4 base ng fv 6 0 4 base fv 8 0 5 base ng fv 8 0 5 base fv 1 2 3 base ng fv 1 2 3 base fv 3 2 6
base ng fv 3 2 6 base fv 2 3 6 base ng fv 2 3 6 base fv 0 3 6 base ng fv 0 3 6 base fv 2 4 6 base ng fv 2 4 6 base ng
fv 0 4 6 base fv 4 2 3 base ng fv 4 2 3 base fv 0 3 4 base ng fv 0 3 4 base fv 1 3 5 base ng fv 1 3 5 base fv 0 3 5
base ng fv 0 3 5 base fv 5 0 4 base ng fv 5 0 4 base fv 5 3 4 base ng fv 5 3 4 base fv 5 3 5 base ng fv 5 3 5 base fv
1 2 5 base ng fv 1 2 5 base fv 6 0 1 base fv 6 4 6 base ng fv 6 4 6 base fv 7 0 1 base ng fv 7 0 1 base nv 1 2 7 base
ng nv 1 2 7 base fv 7 0 4 base ng fv 7 0 4 base fv 7 0 5 base ng fv 7 0 5 base fv 8 0 2 base ng fv 8 0 2 base fv 8 0 1
base ng fv 8 0 1 base ng nv 1 2 8 base nv 1 2 8 base fv 4 2 5 base ng fv 4 2 5 base fv 3 1 6 base ng fv 3 1 6 base fv
3 1 2 base ng fv 3 1 2 base nv 0 3 7 base ng nv 0 3 7 base nv 1 3 7 base ng nv 1 3 7 base fv 8 2 5 base ng fv 8 2 5
base fv 4 1 2 base ng fv 4 1 2 base fv 5 0 5 base ng fv 5 0 5 base nv 0 4 6 base ng nv 0 4 6 base fv 6 0 6 base ng fv
6 0 6 base ng fv 6 0 1 base fv 6 1 6 base ng fv 6 1 6 base fv 8 1 2 base ng fv 8 1 2 base gate T fv 8 1 2 T ng fv 1 2
5 base gate T fv 1 2 5 T ng fv 8 1 2 base gate F gate T fv 1 2 5 T ng fv 8 1 2 F gate T fv 8 1 2 T ng fv 1 2 5 base nv
0 6 8 base ng nv 0 6 8 base gate T ng fv 6 1 6 T ng fv 8 0 1 base gate T fv 6 1 6 T fv 8 0 1 base gate F gate T fv 6 1
6 T fv 8 0 1 F gate T ng fv 6 1 6 T ng fv 8 0 1 base ng nv 1 6 8 base nv 1 6 8 base gate T fv 3 1 2 T ng fv 2 3 4 base
gate T fv 2 3 4 T ng fv 3 1 2 base gate F gate T fv 2 3 4 T ng fv 3 1 2 F gate T fv 3 1 2 T ng fv 2 3 4 base gate T ng
fv 0 3 4 T ng fv 5 0 5 base gate T fv 0 3 4 T fv 5 0 5 base gate F gate T fv 0 3 4 T fv 5 0 5 F gate T ng fv 0 3 4 T
ng fv 5 0 5 base gate T fv 0 3 4 T ng fv 5 0 5 base gate F gate T fv 0 3 4 T ng fv 5 0 5 F gate T fv 5 0 5 T ng fv 0 3
4 base nv 2 4 5 base ng fv 2 1 6 base nv 0 4 7 base fv 2 1 6 base ng nv 0 4 7 base ng nv 2 4 7 base nv 2 5 8 base gate
T nv 0 3 7 T ng fv 5 0 3 base gate T fv 5 0 3 T ng nv 0 3 7 base fv 5 0 3 base gate F gate T fv 5 0 3 T ng nv 0 3 7 F
gate T nv 0 3 7 T ng fv 5 0 3 base gate T fv 3 1 2 T ng fv 7 0 4 base gate F gate T fv 3 1 2 T ng fv 7 0 4 F gate T fv
7 0 4 T ng fv 3 1 2 base gate T ng fv 8 0 2 T ng nv 0 3 7 base gate F gate T fv 8 0 2 T nv 0 3 7 F gate T ng fv 8 0 2
T ng nv 0 3 7 base gate T nv 0 3 7 T ng fv 8 0 2 base gate T fv 8 0 2 T ng nv 0 3 7 base gate F gate T fv 8 0 2 T ng
nv 0 3 7 F gate T nv 0 3 7 T ng fv 8 0 2 base gate T ng fv 8 1 2 T ng nv 0 3 7 base gate T fv 8 1 2 T nv 0 3 7 base
gate F gate T fv 8 1 2 T nv 0 3 7 F gate T ng fv 8 1 2 T ng nv 0 3 7 base gate T ng fv 0 3 6 T ng fv 3 1 2 base gate T
fv 0 3 6 T fv 3 1 2 base gate F gate T fv 0 3 6 T fv 3 1 2 F gate T ng fv 0 3 6 T ng fv 3 1 2 base nv 4 5 6 base gate
T ng fv 0 3 5 T ng fv 4 2 3 base gate T fv 0 3 5 T fv 4 2 3 base gate F gate T fv 0 3 5 T fv 4 2 3 F gate T ng fv 0 3
5 T ng fv 4 2 3 base ng fv 1 3 4 base fv 1 3 4 base gate T ng fv 3 1 6 T ng fv 7 0 4 base gate T fv 3 1 6 T fv 7 0 4
base gate F gate T fv 3 1 6 T fv 7 0 4 F gate T ng fv 3 1 6 T ng fv 7 0 4 base gate T fv 3 1 6 T ng fv 7 0 4 base gate
F gate T fv 3 1 6 T ng fv 7 0 4 F gate T fv 7 0 4 T ng fv 3 1 6 base gate T ng fv 5 0 4 T ng nv 1 3 7 base gate T fv 5
0 4 T nv 1 3 7 base gate F gate T fv 5 0 4 T nv 1 3 7 F gate T ng fv 5 0 4 T ng nv 1 3 7 base gate T nv 1 3 7 T ng fv
5 0 4 base gate F gate T fv 5 0 4 T ng nv 1 3 7 F gate T nv 1 3 7 T ng fv 5 0 4 base gate T ng fv 6 0 6 T ng nv 1 3 7
base gate T fv 6 0 6 T nv 1 3 7 base gate F gate T fv 6 0 6 T nv 1 3 7 F gate T ng fv 6 0 6 T ng nv 1 3 7 base gate T
ng fv 6 0 6 T ng fv 8 0 1 base gate T fv 6 0 6 T fv 8 0 1 base gate F gate T fv 6 0 6 T fv 8 0 1 F gate T ng fv 6 0 6
T ng fv 8 0 1 base gate T ng fv 1 2 3 T ng fv 8 0 1 base gate T fv 1 2 3 T fv 8 0 1 base gate F gate T fv 1 2 3 T fv 8
0 1 F gate T ng fv 1 2 3 T ng fv 8 0 1 base gate T nv 1 6 8 T ng fv 7 0 1 base gate F gate T fv 7 0 1 T ng nv 1 6 8 F
gate T nv 1 6 8 T ng fv 7 0 1 base ng nv 2 4 5 base gate T ng fv 3 2 6 T ng nv 2 4 5 base gate T fv 3 2 6 T nv 2 4 5
base gate F gate T fv 3 2 6 T nv 2 4 5 F gate T ng fv 3 2 6 T ng nv 2 4 5 base gate T nv 2 4 5 T ng fv 3 2 6 base gate
T fv 3 2 6 T ng nv 2 4 5 base gate F gate T fv 3 2 6 T ng nv 2 4 5 F gate T nv 2 4 5 T ng fv 3 2 6 base gate T ng fv 4
3 5 T ng fv 5 0 5 base gate T fv 4 3 5 T fv 5 0 5 base gate F gate T fv 4 3 5 T fv 5 0 5 F gate T ng fv 4 3 5 T ng fv
5 0 5 base nv 2 4 7 base gate T fv 3 2 6 T nv 2 5 8 base gate F gate T fv 3 2 6 T nv 2 5 8 F gate T ng fv 3 2 6 T ng
nv 2 5 8 base gate T ng fv 7 0 5 T ng fv 8 2 5 base gate F gate T fv 7 0 5 T fv 8 2 5 F gate T ng fv 7 0 5 T ng fv 8 2
5 base gate T ng fv 7 0 1 T ng nv 2 4 5 base gate F gate T fv 7 0 1 T nv 2 4 5 F gate T ng fv 7 0 1 T ng nv 2 4 5 base
gate T nv 2 4 5 T ng fv 7 0 1 base gate T fv 7 0 1 T ng nv 2 4 5 base gate F gate T fv 7 0 1 T ng nv 2 4 5 F gate T nv
2 4 5 T ng fv 7 0 1 base gate T ng fv 8 2 5 T ng nv 2 4 7 base gate T fv 8 2 5 T nv 2 4 7 base gate F gate T fv 8 2 5
T nv 2 4 7 F gate T ng fv 8 2 5 T ng nv 2 4 7 base gate T ng fv 2 3 6 T ng fv 4 2 5 base gate T fv 2 3 6 T fv 4 2 5
base gate F gate T fv 2 3 6 T fv 4 2 5 F gate T ng fv 2 3 6 T ng fv 4 2 5 base ng nv 4 5 6 base gate T ng fv 3 2 6 T
ng fv 4 3 5 base gate T fv 3 2 6 T fv 4 3 5 base gate F gate T fv 3 2 6 T fv 4 3 5 F gate T ng fv 3 2 6 T ng fv 4 3 5
base gate T fv 4 3 5 T ng fv 3 2 6 base gate T fv 3 2 6 T ng fv 4 3 5 base gate F gate T fv 3 2 6 T ng fv 4 3 5 F gate
T fv 4 3 5 T ng fv 3 2 6 base gate T ng fv 5 3 5 T ng fv 7 0 4 base gate T fv 5 3 5 T fv 7 0 4 base gate F gate T fv 5
3 5 T fv 7 0 4 F gate T ng fv 5 3 5 T ng fv 7 0 4 base gate T fv 8 0 5 T ng fv 5 0 4 base gate T fv 5 0 4 T ng fv 8 0
5 base gate F gate T fv 5 0 4 T ng fv 8 0 5 F gate T fv 8 0 5 T ng fv 5 0 4 base gate T ng fv 3 2 6 T ng fv 8 0 5 base
gate T fv 3 2 6 T fv 8 0 5 base gate F gate T fv 3 2 6 T fv 8 0 5 F gate T ng fv 3 2 6 T ng fv 8 0 5 base gate T ng fv
5 3 4 T ng fv 7 0 5 base gate F gate T fv 5 3 4 T fv 7 0 5 F gate T ng fv 5 3 4 T ng fv 7 0 5 base ng nv 5 6 8 base tp
0 1 base tq 0 1 base tp 0 3 base tp 0 4 base tq 0 4"

/-- Names, chunk 1. -/
noncomputable def namesALL1 : List W := prefix_terms% W V "
base tp 0 5 base tq 0 5 base tp 0 6 base tq 0 6 base tp 0 10 base tq 0 10 base tp 0 11 base tq 0 11 base tp 0 14 base
tq 0 14 base tp 0 17 base tq 0 17 base tp 0 19 base tq 0 19 base tq 0 29 base tp 0 36 base tq 0 36 base tp 1 3 base tq
1 3 base tp 1 4 base tq 1 4 base tp 1 10 base tq 1 10 base tp 1 11 base tq 1 11 base tp 1 14 base tq 1 14 base tp 1 15
base tq 1 15 base tp 1 16 base tq 1 16 base tp 1 17 base tq 1 17 base tp 1 33 base tq 1 33 base tp 1 39 base tq 1 39
base tp 2 11 base tp 2 14 base tq 2 14 base tq 2 17 base tp 2 36 base tq 2 36 base tp 3 4 base tq 3 4 base tp 3 5 base
tq 3 5 base tp 3 6 base tq 3 6 base tp 3 10 base tq 3 10 base tp 3 11 base tq 3 11 base tp 3 13 base tq 3 13 base tp 3
14 base tq 3 14 base tp 3 16 base tq 3 16 base tp 3 17 base tq 3 17 base tp 3 19 base tq 3 19 base tp 3 24 base tq 3
24 base tp 3 39 base tq 3 39 base tp 4 5 base tq 4 5 base tp 4 6 base tq 4 6 base tp 4 10 base tq 4 10 base tp 4 11
base tq 4 11 base tp 4 13 base tq 4 13 base tp 4 14 base tq 4 14 base tq 4 15 base tp 4 16 base tq 4 16 base tp 4 17
base tq 4 17 base tp 4 19 base tq 4 19 base tp 4 24 base tp 4 36 base tq 4 36 base tp 4 39 base tq 4 39 base tp 5 6
base tq 5 6 base tp 5 11 base tq 5 11 base tp 5 14 base tq 5 14 base tp 5 15 base tq 5 15 base tp 5 16 base tq 5 16
base tp 5 17 base tq 5 17 base tp 5 29 base tq 5 29 base tp 5 33 base tq 5 33 base tp 5 39 base tq 5 39 base tp 6 10
base tq 6 10 base tq 6 15 base tp 6 16 base tq 6 16 base tp 6 17 base tq 6 17 base tp 10 11 base tq 10 11 base tp 10
14 base tq 10 14 base tp 11 14 base tq 11 14 base tp 11 15 base tq 11 15 base tp 11 16 base tq 11 16 base tp 11 17
base tq 11 17 base tp 11 19 base tq 11 19 base tp 11 29 base tq 11 29 base tp 11 33 base tq 11 33 base tp 11 36 base
tq 11 36 base tp 11 39 base tq 11 39 base tp 13 16 base tq 13 16 base tp 13 17 base tq 13 17 base tp 14 15 base tp 14
16 base tq 14 16 base tp 14 17 base tq 14 17 base tp 14 29 base tq 14 29 base tp 14 36 base tq 14 36 base tp 14 39
base tq 14 39 base tq 15 24 base tq 15 36 base tp 17 33 base tq 17 33 base tp 17 36 base tq 17 36 base tp 17 39 base
tq 17 39 base tp 21 21 base tp 24 24 base tp 29 29 base tp 30 30 base tp 33 33 base tp 36 36 base tp 39 39 base tq 0 8
base tq 0 15 base tq 0 2 base tq 0 7 base tp 0 7 base tq 0 13 base tq 0 9 base tp 0 16 base tp 0 20 base gate T ng fv
0 3 6 T tq 0 11 base gate T fv 0 3 6 T tp 0 11 base gate F gate T fv 0 3 6 T tp 0 11 F gate T ng fv 0 3 6 T tq 0 11
base gate T ng fv 0 3 6 T tq 0 14 base gate T fv 0 3 6 T tp 0 14 base gate F gate T fv 0 3 6 T tp 0 14 F gate T ng fv
0 3 6 T tq 0 14 base gate T ng fv 1 3 5 T tp 0 2 base gate T fv 1 3 5 T tq 0 2 base gate F gate T fv 1 3 5 T tq 0 2 F
gate T ng fv 1 3 5 T tp 0 2 base gate T kv 3 4 15 T tp 0 3 base gate T ng kv 3 4 15 T tq 0 3 base gate F gate T kv 3 4
15 T tp 0 3 F gate T ng kv 3 4 15 T tq 0 3 base gate T ng fv 3 1 6 T ng kv 3 3 16 base gate T fv 3 1 6 T kv 3 3 16
base gate F gate T fv 3 1 6 T kv 3 3 16 F gate T ng fv 3 1 6 T ng kv 3 3 16 base gate T fv 3 1 6 T ng kv 3 3 16 base
gate T kv 3 3 16 T ng fv 3 1 6 base gate F gate T fv 3 1 6 T ng kv 3 3 16 F gate T kv 3 3 16 T ng fv 3 1 6 base gate T
ng fv 3 2 6 T ng kv 3 3 16 base gate F gate T fv 3 2 6 T kv 3 3 16 F gate T ng fv 3 2 6 T ng kv 3 3 16 base gate T fv
3 2 6 T ng kv 3 3 16 base gate T kv 3 3 16 T ng fv 3 2 6 base gate F gate T fv 3 2 6 T ng kv 3 3 16 F gate T kv 3 3 16
T ng fv 3 2 6"

/-- Names, chunk 2. -/
noncomputable def namesALL2 : List W := prefix_terms% W V "
base gate T ng fv 1 3 5 T tq 0 4 base gate T fv 1 3 5 T tp 0 4 base gate F gate T fv 1 3 5 T tp 0 4 F gate T ng fv 1 3
5 T tq 0 4 base ng lv 1 2 3 0 5 base tq 0 16 base gate T fv 3 2 6 T kv 3 4 15 base gate F gate T fv 3 2 6 T kv 3 4 15
F gate T ng fv 3 2 6 T ng kv 3 4 15 base gate T ng fv 1 2 3 T tq 0 14 base gate T fv 1 2 3 T tp 0 14 base gate F gate
T fv 1 2 3 T tp 0 14 F gate T ng fv 1 2 3 T tq 0 14 base gate T fv 6 0 1 T tq 0 6 base gate T ng fv 6 0 1 T tp 0 6
base gate F gate T fv 6 0 1 T tq 0 6 F gate T ng fv 6 0 1 T tp 0 6 base gate T ng fv 7 0 1 T tp 0 6 base gate T fv 7 0
1 T tq 0 6 base gate F gate T fv 7 0 1 T tq 0 6 F gate T ng fv 7 0 1 T tp 0 6 base gate T ng fv 8 0 1 T tp 0 10 base
gate T fv 8 0 1 T tq 0 10 base gate F gate T fv 8 0 1 T tq 0 10 F gate T ng fv 8 0 1 T tp 0 10 base gate T ng fv 2 3 6
T tp 0 11 base gate T fv 2 3 6 T tq 0 11 base gate F gate T fv 2 3 6 T tq 0 11 F gate T ng fv 2 3 6 T tp 0 11 base
gate T lv 0 2 6 1 5 T tq 0 11 base lv 0 2 6 1 5 base gate F gate T lv 0 2 6 1 5 T tq 0 11 F gate T ng lv 0 2 6 1 5 T
tp 0 11 base gate T ng fv 3 1 6 T tq 0 4 base gate T fv 3 1 6 T tp 0 4 base gate F gate T fv 3 1 6 T tp 0 4 F gate T
ng fv 3 1 6 T tq 0 4 base gate T fv 3 1 2 T tp 0 11 base gate T ng fv 3 1 2 T tq 0 11 base gate F gate T fv 3 1 2 T tp
0 11 F gate T ng fv 3 1 2 T tq 0 11 base gate T fv 3 1 2 T tq 0 13 base gate T ng fv 3 1 2 T tp 0 13 base gate F gate
T fv 3 1 2 T tq 0 13 F gate T ng fv 3 1 2 T tp 0 13 base gate T fv 3 1 2 T tp 0 19 base gate T ng fv 3 1 2 T tq 0 19
base gate F gate T fv 3 1 2 T tp 0 19 F gate T ng fv 3 1 2 T tq 0 19 base gate T fv 3 1 6 T tq 0 13 base gate T ng fv
3 1 6 T tp 0 13 base gate F gate T fv 3 1 6 T tq 0 13 F gate T ng fv 3 1 6 T tp 0 13 base gate T fv 3 1 6 T tq 0 17
base gate T ng fv 3 1 6 T tp 0 17 base gate F gate T fv 3 1 6 T tq 0 17 F gate T ng fv 3 1 6 T tp 0 17 base gate T fv
3 1 6 T tq 0 19 base gate T ng fv 3 1 6 T tp 0 19 base gate F gate T fv 3 1 6 T tq 0 19 F gate T ng fv 3 1 6 T tp 0 19
base gate T ng fv 3 2 6 T tp 0 11 base gate T fv 3 2 6 T tq 0 11 base gate F gate T fv 3 2 6 T tq 0 11 F gate T ng fv
3 2 6 T tp 0 11 base gate T fv 4 2 3 T tq 0 17 base gate T ng fv 4 2 3 T tp 0 17 base gate F gate T fv 4 2 3 T tq 0 17
F gate T ng fv 4 2 3 T tp 0 17 base gate T fv 4 2 3 T tp 0 17 base gate T ng fv 4 2 3 T tq 0 17 base gate F gate T fv
4 2 3 T tp 0 17 F gate T ng fv 4 2 3 T tq 0 17 base gate T ng fv 5 0 4 T tp 0 12 base gate T fv 5 0 4 T tq 0 12 base
gate F gate T fv 5 0 4 T tq 0 12 F gate T ng fv 5 0 4 T tp 0 12 base gate F gate F gate T fv 3 1 6 T kv 3 3 16 F gate
T ng fv 3 1 6 T ng kv 3 3 16 T tp 0 13 base gate F gate F gate T fv 3 1 6 T ng kv 3 3 16 F gate T kv 3 3 16 T ng fv 3
1 6 T tq 0 13 base gate F gate F gate F gate T fv 3 1 6 T kv 3 3 16 F gate T ng fv 3 1 6 T ng kv 3 3 16 T tp 0 13 F
gate F gate F gate T fv 3 1 6 T ng kv 3 3 16 F gate T kv 3 3 16 T ng fv 3 1 6 T tq 0 13 base gate T ng fv 6 0 4 T tq 0
15 base gate F gate T fv 6 0 4 T tp 0 15 F gate T ng fv 6 0 4 T tq 0 15 base gate T ng fv 7 0 4 T tq 0 15 base gate F
gate T fv 7 0 4 T tp 0 15 F gate T ng fv 7 0 4 T tq 0 15 base gate T ng fv 5 0 5 T tq 0 5 base gate T fv 5 0 5 T tp 0
5 base gate F gate T fv 5 0 5 T tp 0 5 F gate T ng fv 5 0 5 T tq 0 5 base gate T ng fv 5 0 5 T tq 0 19 base gate T fv
5 0 5 T tp 0 19 base gate F gate T fv 5 0 5 T tp 0 19 F gate T ng fv 5 0 5 T tq 0 19 base gate T ng fv 7 0 5 T tq 0 10
base gate T fv 7 0 5 T tp 0 10 base gate F gate T fv 7 0 5 T tp 0 10 F gate T ng fv 7 0 5 T tq 0 10 base gate T ng fv
7 0 5 T tq 0 16 base gate F gate T fv 7 0 5 T tp 0 16 F gate T ng fv 7 0 5 T tq 0 16 base gate T ng fv 7 0 5 T tp 0 16
base gate T fv 7 0 5 T tq 0 16 base gate F gate T fv 7 0 5 T tq 0 16 F gate T ng fv 7 0 5 T tp 0 16 base gate T fv 8 2
5 T tp 0 11 base gate T ng fv 8 2 5 T tq 0 11 base gate F gate T fv 8 2 5 T tp 0 11 F gate T ng fv 8 2 5 T tq 0 11
base gate T ng fv 6 4 6 T tq 0 17 base gate T fv 6 4 6 T tp 0 17 base gate F gate T fv 6 4 6 T tp 0 17 F gate T ng fv
6 4 6 T tq 0 17 base tp 0 21 base tp 0 24 base tq 0 24 base tp 0 27 base tq 0 27 base tp 0 33 base tq 0 39 base tq 0
40 base tp 0 42 base tp 1 5 base tq 1 5 base tq 1 12 base tp 1 18 base tp 1 6 base tp 1 7 base tq 1 7 base tp 1 20
base gate T ng fv 0 3 6 T tq 1 11 base gate F gate T fv 0 3 6 T tp 1 11 F gate T ng fv 0 3 6 T tq 1 11 base gate T kv
3 4 15 T tp 1 3 base gate T ng kv 3 4 15 T tq 1 3 base gate F gate T kv 3 4 15 T tp 1 3 F gate T ng kv 3 4 15 T tq 1 3
base gate T kv 3 3 16 T tp 1 4 base gate F gate T kv 3 3 16 T tp 1 4 F gate T ng kv 3 3 16 T tq 1 4 base gate T ng kv
3 3 16 T tp 1 4 base gate F gate T kv 3 3 16 T tq 1 4 F gate T ng kv 3 3 16 T tp 1 4 base tq 1 6 base gate T ng fv 7 0
1 T tp 1 3 base gate T fv 7 0 1 T tq 1 3 base gate F gate T fv 7 0 1 T tq 1 3 F gate T ng fv 7 0 1 T tp 1 3 base gate
T ng lv 0 1 4 3 6 T tq 1 15 base ng lv 0 1 4 3 6 base gate T lv 0 1 4 3 6 T tp 1 15 base gate F gate T lv 0 1 4 3 6 T
tp 1 15 F gate T ng lv 0 1 4 3 6 T tq 1 15 base gate T fv 6 0 1 T tp 1 4 base gate T ng fv 6 0 1 T tq 1 4 base gate F
gate T fv 6 0 1 T tp 1 4 F gate T ng fv 6 0 1 T tq 1 4 base tq 1 8 base gate T fv 6 0 1 T tp 1 10 base gate T ng fv 6
0 1 T tq 1 10 base gate F gate T fv 6 0 1 T tp 1 10 F gate T ng fv 6 0 1 T tq 1 10 base gate T ng fv 7 0 1 T tq 1 17
base gate F gate T fv 7 0 1 T tp 1 17 F gate T ng fv 7 0 1 T tq 1 17 base gate T ng fv 8 0 2 T tp 1 2 base gate T fv 8
0 2 T tq 1 2 base gate F gate T fv 8 0 2 T tq 1 2 F gate T ng fv 8 0 2 T tp 1 2 base gate T ng fv 2 3 6 T tp 1 11 base
gate T fv 2 3 6 T tq 1 11 base gate F gate T fv 2 3 6 T tq 1 11 F gate T ng fv 2 3 6 T tp 1 11 base gate T ng fv 2 3 6
T tq 1 14 base gate F gate T fv 2 3 6 T tp 1 14 F gate T ng fv 2 3 6 T tq 1 14 base tp 1 19 base gate T ng fv 3 1 2 T
tq 1 5 base gate T fv 3 1 2 T tp 1 5 base gate F gate T fv 3 1 2 T tp 1 5 F gate T ng fv 3 1 2 T tq 1 5 base gate T ng
fv 3 1 6 T tq 1 5 base gate T fv 3 1 6 T tp 1 5 base gate F gate T fv 3 1 6 T tp 1 5 F gate T ng fv 3 1 6 T tq 1 5
base gate T fv 3 1 2 T tp 1 11 base gate T ng fv 3 1 2 T tq 1 11 base gate F gate T fv 3 1 2 T tp 1 11 F gate T ng fv
3 1 2 T tq 1 11 base gate T ng fv 7 0 5 T tq 1 3 base gate F gate T fv 7 0 5 T tp 1 3 F gate T ng fv 7 0 5 T tq 1 3
base ng lv 3 5 6 0 4 base gate T fv 4 2 3 T tq 1 17 base gate T ng fv 4 2 3 T tp 1 17 base gate F gate T fv 4 2 3 T tq
1 17 F gate T ng fv 4 2 3 T tp 1 17 base gate T fv 4 2 5 T tq 1 3 base gate T ng fv 4 2 5 T tp 1 3 base gate F gate T
fv 4 2 5 T tq 1 3 F gate T ng fv 4 2 5 T tp 1 3 base gate T fv 5 0 4 T tq 1 9 base gate T ng fv 5 0 4 T tp 1 9 base
gate F gate T fv 5 0 4 T tq 1 9 F gate T ng fv 5 0 4 T tp 1 9 base gate T ng fv 7 0 4 T tq 1 17 base gate T fv 7 0 4 T
tp 1 17 base gate F gate T fv 7 0 4 T tp 1 17 F gate T ng fv 7 0 4 T tq 1 17 base gate T ng fv 5 0 5 T tq 1 17 base
gate T fv 5 0 5 T tp 1 17 base gate F gate T fv 5 0 5 T tp 1 17 F gate T ng fv 5 0 5 T tq 1 17 base gate T ng fv 7 0 5
T tq 1 15 base gate T fv 7 0 5 T tp 1 15 base gate F gate T fv 7 0 5 T tp 1 15 F gate T ng fv 7 0 5 T tq 1 15 base
gate T ng fv 7 0 5 T tq 1 16 base gate T fv 7 0 5 T tp 1 16 base gate F gate T fv 7 0 5 T tp 1 16 F gate T ng fv 7 0 5
T tq 1 16 base gate T ng fv 7 0 5 T tq 1 11 base gate T fv 7 0 5 T tp 1 11 base gate F gate T fv 7 0 5 T tp 1 11 F
gate T ng fv 7 0 5 T tq 1 11 base gate T ng fv 7 0 5 T tq 1 17 base gate T fv 7 0 5 T tp 1 17 base gate F gate T fv 7
0 5 T tp 1 17 F gate T ng fv 7 0 5 T tq 1 17 base tq 1 24 base tp 1 24 base tp 1 27 base tq 1 29 base tq 1 13 base tp
1 36 base tq 1 36 base tq 1 42 base tp 1 42 base tq 2 3 base tq 2 19 base tp 2 19 base tp 2 12 base tp 2 13 base tq 2
13 base tp 2 20 base tq 2 4 base tq 2 6 base tp 2 18 base gate T fv 1 3 5 T tq 2 6 base gate T ng fv 1 3 5 T tp 2 6
base gate F gate T fv 1 3 5 T tq 2 6 F gate T ng fv 1 3 5 T tp 2 6 base tq 2 18 base tp 2 6"

/-- Names, chunk 3. -/
noncomputable def namesALL3 : List W := prefix_terms% W V "
base gate T ng fv 8 0 2 T tq 2 10 base gate T fv 8 0 2 T tp 2 10 base gate F gate T fv 8 0 2 T tp 2 10 F gate T ng fv
8 0 2 T tq 2 10 base gate T ng fv 3 2 6 T tq 2 11 base gate T fv 3 2 6 T tp 2 11 base gate F gate T fv 3 2 6 T tp 2 11
F gate T ng fv 3 2 6 T tq 2 11 base gate T ng fv 3 2 6 T tq 2 13 base gate T fv 3 2 6 T tp 2 13 base gate F gate T fv
3 2 6 T tp 2 13 F gate T ng fv 3 2 6 T tq 2 13 base gate T fv 7 0 4 T tp 2 14 base gate T ng fv 7 0 4 T tq 2 14 base
gate F gate T fv 7 0 4 T tp 2 14 F gate T ng fv 7 0 4 T tq 2 14 base gate T ng fv 7 0 4 T tq 2 17 base gate F gate T
fv 7 0 4 T tp 2 17 F gate T ng fv 7 0 4 T tq 2 17 base gate T fv 5 0 5 T tp 2 14 base gate F gate T fv 5 0 5 T tp 2 14
F gate T ng fv 5 0 5 T tq 2 14 base gate T ng fv 7 0 5 T tp 2 11 base gate F gate T fv 7 0 5 T tq 2 11 F gate T ng fv
7 0 5 T tp 2 11 base gate T ng fv 6 4 6 T tp 2 18 base gate T fv 6 4 6 T tq 2 18 base gate F gate T fv 6 4 6 T tq 2 18
F gate T ng fv 6 4 6 T tp 2 18 base gate F gate T br 2 4 5 6 T tq 2 16 F gate T ng br 2 4 5 6 T tp 2 16 base tp 2 3
base tp 2 39 base tq 3 12 base tp 3 12 base tp 3 9 base tp 3 8 base tq 3 20 base tp 3 20 base tp 3 15 base tq 3 15
base gate T ng fv 0 3 4 T tp 3 5 base gate F gate T fv 0 3 4 T tq 3 5 F gate T ng fv 0 3 4 T tp 3 5 base gate T ng fv
0 3 6 T tq 3 11 base gate T fv 0 3 6 T tp 3 11 base gate F gate T fv 0 3 6 T tp 3 11 F gate T ng fv 0 3 6 T tq 3 11
base gate T ng fv 0 3 4 T tp 3 13 base gate T fv 0 3 4 T tq 3 13 base gate F gate T fv 0 3 4 T tq 3 13 F gate T ng fv
0 3 4 T tp 3 13 base gate T kv 3 3 16 T tp 3 13 base gate F gate T kv 3 3 16 T tp 3 13 F gate T ng kv 3 3 16 T tq 3 13
base tq 3 18 base gate T kv 3 3 16 T tp 3 17 base gate T ng kv 3 3 16 T tq 3 17 base gate F gate T kv 3 3 16 T tp 3 17
F gate T ng kv 3 3 16 T tq 3 17 base gate T kv 3 3 16 T tq 3 19 base gate T ng kv 3 3 16 T tp 3 19 base gate F gate T
kv 3 3 16 T tq 3 19 F gate T ng kv 3 3 16 T tp 3 19 base gate T kv 3 3 16 T tq 3 20 base gate T ng kv 3 3 16 T tp 3 20
base gate F gate T kv 3 3 16 T tq 3 20 F gate T ng kv 3 3 16 T tp 3 20 base gate T kv 3 4 15 T tp 3 5 base gate F gate
T kv 3 4 15 T tp 3 5 F gate T ng kv 3 4 15 T tq 3 5 base gate T ng kv 3 4 15 T tp 3 5 base gate F gate T kv 3 4 15 T
tq 3 5 F gate T ng kv 3 4 15 T tp 3 5 base gate T kv 3 4 15 T tp 3 11 base gate F gate T kv 3 4 15 T tp 3 11 F gate T
ng kv 3 4 15 T tq 3 11 base gate T ng kv 3 4 15 T tp 3 11 base gate F gate T kv 3 4 15 T tq 3 11 F gate T ng kv 3 4 15
T tp 3 11 base gate T ng kv 3 4 15 T tq 3 13 base gate T kv 3 4 15 T tp 3 13 base gate F gate T kv 3 4 15 T tp 3 13 F
gate T ng kv 3 4 15 T tq 3 13 base gate T ng kv 3 4 15 T tp 3 13 base gate T kv 3 4 15 T tq 3 13 base gate F gate T kv
3 4 15 T tq 3 13 F gate T ng kv 3 4 15 T tp 3 13 base gate T kv 3 4 15 T tp 3 14 base gate F gate T kv 3 4 15 T tp 3
14 F gate T ng kv 3 4 15 T tq 3 14 base gate T kv 3 4 15 T tq 3 19 base gate T ng kv 3 4 15 T tp 3 19 base gate F gate
T kv 3 4 15 T tq 3 19 F gate T ng kv 3 4 15 T tp 3 19 base gate T fv 1 3 4 T tp 3 13 base gate T ng fv 1 3 4 T tq 3 13
base gate F gate T fv 1 3 4 T tp 3 13 F gate T ng fv 1 3 4 T tq 3 13 base gate T fv 1 3 5 T tq 3 13 base gate T ng fv
1 3 5 T tp 3 13 base gate F gate T fv 1 3 5 T tq 3 13 F gate T ng fv 1 3 5 T tp 3 13 base gate T ng fv 2 3 6 T tp 3 11
base gate T fv 2 3 6 T tq 3 11 base gate F gate T fv 2 3 6 T tq 3 11 F gate T ng fv 2 3 6 T tp 3 11 base gate T fv 2 3
4 T tp 3 19 base gate T ng fv 2 3 4 T tq 3 19 base gate F gate T fv 2 3 4 T tp 3 19 F gate T ng fv 2 3 4 T tq 3 19
base gate T ng fv 2 3 6 T tq 3 16 base gate T fv 2 3 6 T tp 3 16 base gate F gate T fv 2 3 6 T tp 3 16 F gate T ng fv
2 3 6 T tq 3 16 base gate T lv 0 2 6 1 3 T tq 3 17 base lv 0 2 6 1 3 base gate T ng lv 0 2 6 1 3 T tp 3 17 base gate F
gate T lv 0 2 6 1 3 T tq 3 17 F gate T ng lv 0 2 6 1 3 T tp 3 17 base gate T ng fv 8 0 2 T tq 3 11 base gate T fv 8 0
2 T tp 3 11 base gate F gate T fv 8 0 2 T tp 3 11 F gate T ng fv 8 0 2 T tq 3 11 base gate T ng fv 3 2 6 T tq 3 10
base gate T fv 3 2 6 T tp 3 10 base gate F gate T fv 3 2 6 T tp 3 10 F gate T ng fv 3 2 6 T tq 3 10 base gate T ng fv
3 2 6 T tp 3 10 base gate T fv 3 2 6 T tq 3 10 base gate F gate T fv 3 2 6 T tq 3 10 F gate T ng fv 3 2 6 T tp 3 10
base gate T fv 3 1 6 T tq 3 14 base gate T ng fv 3 1 6 T tp 3 14 base gate F gate T fv 3 1 6 T tq 3 14 F gate T ng fv
3 1 6 T tp 3 14 base gate T fv 3 1 6 T tp 3 14 base gate T ng fv 3 1 6 T tq 3 14 base gate F gate T fv 3 1 6 T tp 3 14
F gate T ng fv 3 1 6 T tq 3 14 base gate T ng fv 3 2 6 T tq 3 16 base gate F gate T fv 3 2 6 T tp 3 16 F gate T ng fv
3 2 6 T tq 3 16 base gate T ng fv 3 2 6 T tq 3 18 base gate F gate T fv 3 2 6 T tp 3 18 F gate T ng fv 3 2 6 T tq 3 18
base gate T ng fv 7 0 4 T tq 3 4 base gate F gate T fv 7 0 4 T tp 3 4 F gate T ng fv 7 0 4 T tq 3 4 base lv 2 4 6 0 5
base gate T ng fv 5 0 4 T tp 3 5 base gate T fv 5 0 4 T tq 3 5 base gate F gate T fv 5 0 4 T tq 3 5 F gate T ng fv 5 0
4 T tp 3 5 base gate T ng fv 7 0 4 T tp 3 5 base gate T fv 7 0 4 T tq 3 5 base gate F gate T fv 7 0 4 T tq 3 5 F gate
T ng fv 7 0 4 T tp 3 5 base gate T fv 4 2 3 T tq 3 17 base gate T ng fv 4 2 3 T tp 3 17 base gate F gate T fv 4 2 3 T
tq 3 17 F gate T ng fv 4 2 3 T tp 3 17 base gate T fv 4 2 5 T tq 3 15 base gate T ng fv 4 2 5 T tp 3 15 base gate F
gate T fv 4 2 5 T tq 3 15 F gate T ng fv 4 2 5 T tp 3 15 base gate T fv 4 2 5 T tq 3 16 base gate T ng fv 4 2 5 T tp 3
16 base gate F gate T fv 4 2 5 T tq 3 16 F gate T ng fv 4 2 5 T tp 3 16 base gate T ng fv 5 0 4 T tp 3 19 base gate T
fv 5 0 4 T tq 3 19 base gate F gate T fv 5 0 4 T tq 3 19 F gate T ng fv 5 0 4 T tp 3 19 base lv 2 5 6 0 4 base gate T
lv 2 5 6 0 4 T tp 3 13 base gate F gate T lv 2 5 6 0 4 T tp 3 13 F gate T ng lv 2 5 6 0 4 T tq 3 13 base gate T ng lv
3 5 6 0 4 T tq 3 16 base gate F gate T lv 3 5 6 0 4 T tp 3 16 F gate T ng lv 3 5 6 0 4 T tq 3 16 base ng lv 0 5 6 2 3
base gate T ng fv 5 0 5 T tp 3 14 base gate T fv 5 0 5 T tq 3 14 base gate F gate T fv 5 0 5 T tq 3 14 F gate T ng fv
5 0 5 T tp 3 14 base gate T fv 5 4 5 T tp 3 4 base gate T ng fv 5 4 5 T tq 3 4 base gate F gate T fv 5 4 5 T tp 3 4 F
gate T ng fv 5 4 5 T tq 3 4 base gate T ng fv 7 0 5 T tp 3 13 base gate F gate T fv 7 0 5 T tq 3 13 F gate T ng fv 7 0
5 T tp 3 13 base gate T fv 7 0 5 T tp 3 13 base gate T ng fv 7 0 5 T tq 3 13 base gate F gate T fv 7 0 5 T tp 3 13 F
gate T ng fv 7 0 5 T tq 3 13 base gate T ng fv 7 0 5 T tp 3 11 base gate T fv 7 0 5 T tq 3 11 base gate F gate T fv 7
0 5 T tq 3 11 F gate T ng fv 7 0 5 T tp 3 11 base gate T ng fv 7 0 5 T tp 3 17 base gate T fv 7 0 5 T tq 3 17 base
gate F gate T fv 7 0 5 T tq 3 17 F gate T ng fv 7 0 5 T tp 3 17 base gate T ng fv 7 0 5 T tq 3 19 base gate T fv 7 0 5
T tp 3 19 base gate F gate T fv 7 0 5 T tp 3 19 F gate T ng fv 7 0 5 T tq 3 19 base tp 3 7 base gate T fv 6 0 6 T tp 3
17 base gate T ng fv 6 0 6 T tq 3 17 base gate F gate T fv 6 0 6 T tp 3 17 F gate T ng fv 6 0 6 T tq 3 17 base gate T
ng fv 8 1 2 T tp 3 14 base gate T fv 8 1 2 T tq 3 14 base gate F gate T fv 8 1 2 T tq 3 14 F gate T ng fv 8 1 2 T tp 3
14 base gate T fv 6 1 6 T tp 3 14 base gate T ng fv 6 1 6 T tq 3 14 base gate F gate T fv 6 1 6 T tp 3 14 F gate T ng
fv 6 1 6 T tq 3 14 base gate T ng fv 6 4 6 T tq 3 17 base gate T fv 6 4 6 T tp 3 17 base gate F gate T fv 6 4 6 T tp 3
17 F gate T ng fv 6 4 6 T tq 3 17 base tq 3 21 base tp 3 21 base tp 3 23 base tp 3 27 base tq 3 27 base tq 3 29 base
tp 3 30 base tq 3 31 base tq 3 32 base tp 3 33 base tq 3 33 base tq 3 35 base tp 3 35 base tp 3 36 base tq 3 36 base
tp 3 37 base tp 3 40 base tq 3 40 base tp 3 41 base tq 3 42 base tp 3 42 base tp 4 9 base tp 4 18 base tq 4 20 base tq
4 7 base tq 4 12 base gate T ng fv 0 3 5 T tp 4 11 base gate T fv 0 3 5 T tq 4 11 base gate F gate T fv 0 3 5 T tq 4
11 F gate T ng fv 0 3 5 T tp 4 11 base gate T ng fv 0 3 6 T tq 4 11 base gate T fv 0 3 6 T tp 4 11"

/-- Names, chunk 4. -/
noncomputable def namesALL4 : List W := prefix_terms% W V "
base gate F gate T fv 0 3 6 T tp 4 11 F gate T ng fv 0 3 6 T tq 4 11 base gate T ng kv 3 3 16 T tp 4 6 base gate F
gate T kv 3 3 16 T tq 4 6 F gate T ng kv 3 3 16 T tp 4 6 base gate T ng kv 3 3 16 T tp 4 11 base gate T kv 3 3 16 T tq
4 11 base gate F gate T kv 3 3 16 T tq 4 11 F gate T ng kv 3 3 16 T tp 4 11 base gate T ng kv 3 3 16 T tq 4 13 base
gate T kv 3 3 16 T tp 4 13 base gate F gate T kv 3 3 16 T tp 4 13 F gate T ng kv 3 3 16 T tq 4 13 base gate F gate T
kv 3 3 16 T tq 4 13 F gate T ng kv 3 3 16 T tp 4 13 base gate T ng kv 3 3 16 T tp 4 14 base gate T kv 3 3 16 T tq 4 14
base gate F gate T kv 3 3 16 T tq 4 14 F gate T ng kv 3 3 16 T tp 4 14 base gate T kv 3 3 16 T tq 4 17 base gate T ng
kv 3 3 16 T tp 4 17 base gate F gate T kv 3 3 16 T tq 4 17 F gate T ng kv 3 3 16 T tp 4 17 base gate T ng kv 3 3 16 T
tq 4 17 base gate F gate T kv 3 3 16 T tp 4 17 F gate T ng kv 3 3 16 T tq 4 17 base gate T fv 1 3 5 T tq 4 6 base gate
T ng fv 1 3 5 T tp 4 6 base gate F gate T fv 1 3 5 T tq 4 6 F gate T ng fv 1 3 5 T tp 4 6 base gate T ng fv 8 0 1 T tq
4 5 base gate T fv 8 0 1 T tp 4 5 base gate F gate T fv 8 0 1 T tp 4 5 F gate T ng fv 8 0 1 T tq 4 5 base gate T fv 6
0 1 T tq 4 14 base gate F gate T fv 6 0 1 T tq 4 14 F gate T ng fv 6 0 1 T tp 4 14 base gate T fv 2 1 6 T tp 4 14 base
gate T ng fv 2 1 6 T tq 4 14 base gate F gate T fv 2 1 6 T tp 4 14 F gate T ng fv 2 1 6 T tq 4 14 base gate T ng fv 2
3 6 T tq 4 11 base gate T fv 2 3 6 T tp 4 11 base gate F gate T fv 2 3 6 T tp 4 11 F gate T ng fv 2 3 6 T tq 4 11 base
gate T ng fv 2 3 6 T tp 4 11 base gate T fv 2 3 6 T tq 4 11 base gate F gate T fv 2 3 6 T tq 4 11 F gate T ng fv 2 3 6
T tp 4 11 base gate T ng fv 2 4 6 T tp 4 11 base gate T fv 2 4 6 T tq 4 11 base gate F gate T fv 2 4 6 T tq 4 11 F
gate T ng fv 2 4 6 T tp 4 11 base gate T fv 8 0 2 T tq 4 17 base gate F gate T fv 8 0 2 T tq 4 17 F gate T ng fv 8 0 2
T tp 4 17 base gate T ng fv 3 2 6 T tp 4 10 base gate T fv 3 2 6 T tq 4 10 base gate F gate T fv 3 2 6 T tq 4 10 F
gate T ng fv 3 2 6 T tp 4 10 base gate T fv 3 1 6 T tp 4 14 base gate T ng fv 3 1 6 T tq 4 14 base gate F gate T fv 3
1 6 T tp 4 14 F gate T ng fv 3 1 6 T tq 4 14 base gate T ng fv 3 2 6 T tp 4 11 base gate T fv 3 2 6 T tq 4 11 base
gate F gate T fv 3 2 6 T tq 4 11 F gate T ng fv 3 2 6 T tp 4 11 base gate T fv 3 2 6 T tq 4 15 base gate F gate T fv 3
2 6 T tq 4 15 F gate T ng fv 3 2 6 T tp 4 15 base gate T fv 3 2 6 T tp 4 18 base gate F gate T fv 3 2 6 T tp 4 18 F
gate T ng fv 3 2 6 T tq 4 18 base gate T fv 7 0 5 T tq 2 4 base gate T ng fv 7 0 5 T tp 2 4 base gate F gate T fv 7 0
5 T tq 2 4 F gate T ng fv 7 0 5 T tp 2 4 base gate T fv 7 0 5 T tq 3 4 base gate T ng fv 7 0 5 T tp 3 4 base gate F
gate T fv 7 0 5 T tq 3 4 F gate T ng fv 7 0 5 T tp 3 4 base gate T ng fv 7 0 4 T tq 4 5 base gate F gate T fv 7 0 4 T
tp 4 5 F gate T ng fv 7 0 4 T tq 4 5 base gate T fv 4 2 3 T tq 4 14 base gate T ng fv 4 2 3 T tp 4 14 base gate F gate
T fv 4 2 3 T tq 4 14 F gate T ng fv 4 2 3 T tp 4 14 base gate T ng fv 4 2 3 T tp 4 17 base gate F gate T fv 4 2 3 T tq
4 17 F gate T ng fv 4 2 3 T tp 4 17 base gate T fv 4 2 3 T tp 4 17 base gate T ng fv 4 2 3 T tq 4 17 base gate F gate
T fv 4 2 3 T tp 4 17 F gate T ng fv 4 2 3 T tq 4 17 base gate T fv 4 2 5 T tq 4 15 base gate F gate T fv 4 2 5 T tq 4
15 F gate T ng fv 4 2 5 T tp 4 15 base gate T fv 5 0 4 T tq 4 14 base gate F gate T fv 5 0 4 T tq 4 14 F gate T ng fv
5 0 4 T tp 4 14 base gate T fv 5 0 4 T tp 4 18 base gate F gate T fv 5 0 4 T tp 4 18 F gate T ng fv 5 0 4 T tq 4 18
base gate T fv 6 0 4 T tq 4 16 base gate T ng fv 6 0 4 T tp 4 16 base gate F gate T fv 6 0 4 T tq 4 16 F gate T ng fv
6 0 4 T tp 4 16 base gate T ng fv 7 0 4 T tq 4 11 base gate T fv 7 0 4 T tp 4 11 base gate F gate T fv 7 0 4 T tp 4 11
F gate T ng fv 7 0 4 T tq 4 11 base gate T ng fv 7 0 4 T tq 4 17 base gate T fv 7 0 4 T tp 4 17 base gate F gate T fv
7 0 4 T tp 4 17 F gate T ng fv 7 0 4 T tq 4 17 base gate T ng fv 7 0 4 T tq 4 19 base gate F gate T fv 7 0 4 T tp 4 19
F gate T ng fv 7 0 4 T tq 4 19 base gate T ng fv 7 0 4 T tp 4 19 base gate T fv 7 0 4 T tq 4 19 base gate F gate T fv
7 0 4 T tq 4 19 F gate T ng fv 7 0 4 T tp 4 19 base gate T lv 2 5 6 0 4 T tp 4 13 base gate T ng lv 2 5 6 0 4 T tq 4
13 base ng lv 2 5 6 0 4 base gate F gate T lv 2 5 6 0 4 T tp 4 13 F gate T ng lv 2 5 6 0 4 T tq 4 13 base gate T ng fv
5 0 5 T tq 4 13 base gate T fv 5 0 5 T tp 4 13 base gate F gate T fv 5 0 5 T tp 4 13 F gate T ng fv 5 0 5 T tq 4 13
base gate T ng fv 7 0 5 T tp 4 13 base gate F gate T fv 7 0 5 T tq 4 13 F gate T ng fv 7 0 5 T tp 4 13 base gate T ng
mv 4 11 19 T tq 4 13 base ng mv 4 11 19 base gate T mv 4 11 19 T tp 4 13 base gate F gate T mv 4 11 19 T tp 4 13 F
gate T ng mv 4 11 19 T tq 4 13 base gate T lv 2 4 6 0 5 T tq 4 19 base gate F gate T lv 2 4 6 0 5 T tq 4 19 F gate T
ng lv 2 4 6 0 5 T tp 4 19 base gate T ng fv 6 1 6 T tq 4 6 base gate T fv 6 1 6 T tp 4 6 base gate F gate T fv 6 1 6 T
tp 4 6 F gate T ng fv 6 1 6 T tq 4 6 base gate F gate T fv 5 3 5 T tp 4 11 F gate T ng fv 5 3 5 T tq 4 11 base gate T
ng fv 5 3 4 T tq 4 17 base gate T fv 5 3 4 T tp 4 17 base gate F gate T fv 5 3 4 T tp 4 17 F gate T ng fv 5 3 4 T tq 4
17 base gate T fv 6 1 6 T tp 4 14 base gate T ng fv 6 1 6 T tq 4 14 base gate F gate T fv 6 1 6 T tp 4 14 F gate T ng
fv 6 1 6 T tq 4 14 base gate T fv 8 2 5 T tq 4 11 base gate T ng fv 8 2 5 T tp 4 11 base gate F gate T fv 8 2 5 T tq 4
11 F gate T ng fv 8 2 5 T tp 4 11 base gate T ng fv 6 4 6 T tq 4 16 base gate T fv 6 4 6 T tp 4 16 base gate F gate T
fv 6 4 6 T tp 4 16 F gate T ng fv 6 4 6 T tq 4 16 base gate T ng fv 6 4 6 T tq 4 17 base gate F gate T fv 6 4 6 T tp 4
17 F gate T ng fv 6 4 6 T tq 4 17 base tp 4 21 base tp 4 27 base tq 4 27 base tp 4 29 base tq 4 29 base tq 4 30 base
tq 4 31 base tp 4 31 base tq 4 32 base tq 4 33 base tp 4 33 base tq 4 35 base tp 4 35 base tp 4 37 base tq 4 40 base
tq 4 41 base tq 4 42 base tp 4 42 base tp 5 8 base tp 2 5 base tq 5 18 base tp 5 20 base tp 5 7 base tq 5 7 base tq 5
12 base gate T ng kv 3 3 16 T tp 5 11 base gate F gate T kv 3 3 16 T tq 5 11 F gate T ng kv 3 3 16 T tp 5 11 base tp 5
10 base tq 5 13 base gate T fv 1 2 3 T tp 5 17 base gate F gate T fv 1 2 3 T tp 5 17 F gate T ng fv 1 2 3 T tq 5 17
base gate T ng fv 7 0 1 T tp 5 11 base gate F gate T fv 7 0 1 T tq 5 11 F gate T ng fv 7 0 1 T tp 5 11 base gate T ng
fv 7 0 1 T tp 5 17 base gate F gate T fv 7 0 1 T tq 5 17 F gate T ng fv 7 0 1 T tp 5 17 base gate T ng fv 8 0 1 T tq 5
14 base gate T fv 8 0 1 T tp 5 14 base gate F gate T fv 8 0 1 T tp 5 14 F gate T ng fv 8 0 1 T tq 5 14 base gate T fv
8 0 1 T tq 5 17 base gate T ng fv 8 0 1 T tp 5 17 base gate F gate T fv 8 0 1 T tq 5 17 F gate T ng fv 8 0 1 T tp 5 17
base gate T ng fv 8 0 1 T tp 5 20 base gate T fv 8 0 1 T tq 5 20 base gate F gate T fv 8 0 1 T tq 5 20 F gate T ng fv
8 0 1 T tp 5 20 base gate T ng fv 2 3 6 T tp 5 11 base gate T fv 2 3 6 T tq 5 11 base gate F gate T fv 2 3 6 T tq 5 11
F gate T ng fv 2 3 6 T tp 5 11 base tp 5 19 base gate T fv 3 2 6 T tp 5 19 base gate F gate T fv 3 2 6 T tp 5 19 F
gate T ng fv 3 2 6 T tq 5 19 base gate T ng fv 6 0 6 T tp 3 5 base gate T fv 6 0 6 T tq 3 5 base gate F gate T fv 6 0
6 T tq 3 5 F gate T ng fv 6 0 6 T tp 3 5 base gate T fv 4 2 3 T tq 5 14 base gate T ng fv 4 2 3 T tp 5 14 base gate F
gate T fv 4 2 3 T tq 5 14 F gate T ng fv 4 2 3 T tp 5 14 base gate T fv 4 2 3 T tp 5 16 base gate T ng fv 4 2 3 T tq 5
16 base gate F gate T fv 4 2 3 T tp 5 16 F gate T ng fv 4 2 3 T tq 5 16 base gate T ng fv 4 2 3 T tp 5 17 base gate F
gate T fv 4 2 3 T tq 5 17 F gate T ng fv 4 2 3 T tp 5 17 base gate T ng fv 5 0 4 T tp 5 13 base gate T fv 5 0 4 T tq 5
13 base gate F gate T fv 5 0 4 T tq 5 13 F gate T ng fv 5 0 4 T tp 5 13 base gate T ng fv 5 0 4 T tp 5 6 base gate T
fv 5 0 4 T tq 5 6 base gate F gate T fv 5 0 4 T tq 5 6 F gate T ng fv 5 0 4 T tp 5 6 base gate T ng fv 7 0 4 T tq 5 15
base gate T fv 7 0 4 T tp 5 15 base gate F gate T fv 7 0 4 T tp 5 15 F gate T ng fv 7 0 4 T tq 5 15 base gate T ng fv
7 0 4 T tq 5 16 base gate T fv 7 0 4 T tp 5 16 base gate F gate T fv 7 0 4 T tp 5 16 F gate T ng fv 7 0 4 T tq 5 16
base gate T ng fv 7 0 4 T tp 5 11 base gate T fv 7 0 4 T tq 5 11 base gate F gate T fv 7 0 4 T tq 5 11 F gate T ng fv
7 0 4 T tp 5 11 base gate T ng fv 7 0 4 T tp 5 17 base gate T fv 7 0 4 T tq 5 17"

/-- Names, chunk 5. -/
noncomputable def namesALL5 : List W := prefix_terms% W V "
base gate F gate T fv 7 0 4 T tq 5 17 F gate T ng fv 7 0 4 T tp 5 17 base gate T ng fv 7 0 5 T tq 5 11 base gate T fv
7 0 5 T tp 5 11 base gate F gate T fv 7 0 5 T tp 5 11 F gate T ng fv 7 0 5 T tq 5 11 base gate T fv 6 0 6 T tp 5 17
base gate T ng fv 6 0 6 T tq 5 17 base gate F gate T fv 6 0 6 T tp 5 17 F gate T ng fv 6 0 6 T tq 5 17 base gate T fv
8 2 5 T tp 5 11 base gate T ng fv 8 2 5 T tq 5 11 base gate F gate T fv 8 2 5 T tp 5 11 F gate T ng fv 8 2 5 T tq 5 11
base tp 5 21 base tq 5 36 base tp 5 36 base tp 5 42 base tq 5 42 base tp 6 8 base tp 6 12 base tq 6 11 base tp 6 7
base tq 6 19 base tp 6 19 base tq 6 13 base tp 6 14 base tp 6 11 base tq 6 20 base tp 6 9 base tq 6 14 base gate T fv
3 1 2 T tp 6 14 base gate T ng fv 3 1 2 T tq 6 14 base gate F gate T fv 3 1 2 T tp 6 14 F gate T ng fv 3 1 2 T tq 6 14
base gate T ng fv 3 2 6 T tq 6 10 base gate T fv 3 2 6 T tp 6 10 base gate F gate T fv 3 2 6 T tp 6 10 F gate T ng fv
3 2 6 T tq 6 10 base gate T fv 3 1 6 T tq 6 14 base gate T ng fv 3 1 6 T tp 6 14 base gate F gate T fv 3 1 6 T tq 6 14
F gate T ng fv 3 1 6 T tp 6 14 base gate T fv 4 1 2 T tp 6 8 base gate F gate T fv 4 1 2 T tp 6 8 F gate T ng fv 4 1 2
T tq 6 8 base gate T ng fv 5 0 5 T tq 6 13 base gate T fv 5 0 5 T tp 6 13 base gate F gate T fv 5 0 5 T tp 6 13 F gate
T ng fv 5 0 5 T tq 6 13 base gate T fv 5 3 5 T tq 6 11 base gate T ng fv 5 3 5 T tp 6 11 base gate F gate T fv 5 3 5 T
tq 6 11 F gate T ng fv 5 3 5 T tp 6 11 base gate T ng fv 5 3 4 T tq 6 17 base gate T fv 5 3 4 T tp 6 17 base gate F
gate T fv 5 3 4 T tp 6 17 F gate T ng fv 5 3 4 T tq 6 17 base tp 6 21 base tp 6 27 base tq 6 27 base tq 6 32 base tq 6
35 base tp 6 35 base tp 6 36 base tp 6 37 base tp 6 40 base tq 6 41 base tp 7 11 base tq 7 14 base tp 7 14 base tp 8
14 base tp 8 17 base gate T ng fv 5 0 4 T tp 8 16 base tp 8 16 base gate T fv 5 0 4 T tq 8 16 base gate F gate T fv 5
0 4 T tq 8 16 F gate T ng fv 5 0 4 T tp 8 16 base tp 8 15 base tq 8 27 base tp 8 40 base tp 9 14 base tq 9 14 base tq
9 11 base tp 9 36 base tp 9 10 base tq 9 10 base tp 10 13 base tp 7 10 base tq 10 13 base tp 10 12 base tp 10 17 base
tp 10 15 base tp 10 19 base tq 10 16 base gate T ng kv 3 3 16 T tp 10 13 base gate T kv 3 3 16 T tq 10 13 base gate F
gate T kv 3 3 16 T tq 10 13 F gate T ng kv 3 3 16 T tp 10 13 base gate T ng fv 2 1 6 T tp 9 10 base gate T fv 2 1 6 T
tq 9 10 base gate F gate T fv 2 1 6 T tq 9 10 F gate T ng fv 2 1 6 T tp 9 10 base gate T ng fv 3 2 6 T tp 10 11 base
gate T fv 3 2 6 T tq 10 11 base gate F gate T fv 3 2 6 T tq 10 11 F gate T ng fv 3 2 6 T tp 10 11 base tq 10 21 base
tp 10 30 base tq 10 36 base tp 11 12 base tq 11 12 base tp 11 13 base tq 11 13 base tq 11 18 base tp 11 20 base tq 11
20 base gate T ng fv 0 3 6 T tq 11 15 base gate T fv 0 3 6 T tp 11 15 base gate F gate T fv 0 3 6 T tp 11 15 F gate T
ng fv 0 3 6 T tq 11 15 base gate T ng kv 3 4 15 T tp 11 14 base gate T kv 3 4 15 T tq 11 14 base gate F gate T kv 3 4
15 T tq 11 14 F gate T ng kv 3 4 15 T tp 11 14 base gate T ng fv 1 2 3 T tp 11 17 base gate T fv 1 2 3 T tq 11 17 base
gate F gate T fv 1 2 3 T tq 11 17 F gate T ng fv 1 2 3 T tp 11 17 base gate T fv 3 1 6 T tp 11 14 base gate T ng fv 3
1 6 T tq 11 14 base gate F gate T fv 3 1 6 T tp 11 14 F gate T ng fv 3 1 6 T tq 11 14 base gate T fv 4 1 2 T tp 11 14
base gate T ng fv 4 1 2 T tq 11 14 base gate F gate T fv 4 1 2 T tp 11 14 F gate T ng fv 4 1 2 T tq 11 14 base gate T
fv 6 0 4 T tq 5 11 base gate F gate T fv 6 0 4 T tq 5 11 F gate T ng fv 6 0 4 T tp 5 11 base gate T fv 4 2 3 T tq 11
13 base gate T ng fv 4 2 3 T tp 11 13 base gate F gate T fv 4 2 3 T tq 11 13 F gate T ng fv 4 2 3 T tp 11 13 base gate
T fv 4 2 3 T tp 11 13 base gate F gate T fv 4 2 3 T tp 11 13 F gate T ng fv 4 2 3 T tq 11 13 base gate T fv 4 2 3 T tq
11 17 base gate T ng fv 4 2 3 T tp 11 17 base gate F gate T fv 4 2 3 T tq 11 17 F gate T ng fv 4 2 3 T tp 11 17 base
gate T fv 6 0 4 T tq 11 19 base gate F gate T fv 6 0 4 T tq 11 19 F gate T ng fv 6 0 4 T tp 11 19 base gate T lv 0 5 6
2 3 T tq 11 14 base gate T ng lv 0 5 6 2 3 T tp 11 14 base gate F gate T lv 0 5 6 2 3 T tq 11 14 F gate T ng lv 0 5 6
2 3 T tp 11 14 base gate T lv 0 5 6 2 3 T tp 11 14 base lv 0 5 6 2 3 base gate F gate T lv 0 5 6 2 3 T tp 11 14 F gate
T ng lv 0 5 6 2 3 T tq 11 14 base gate T ng fv 5 0 5 T tq 11 16 base gate T fv 5 0 5 T tp 11 16 base gate F gate T fv
5 0 5 T tp 11 16 F gate T ng fv 5 0 5 T tq 11 16 base gate T ng fv 7 0 5 T tp 11 19 base gate T fv 7 0 5 T tq 11 19
base gate F gate T fv 7 0 5 T tq 11 19 F gate T ng fv 7 0 5 T tp 11 19 base gate T ng mv 4 11 19 T tq 11 17 base gate
F gate T mv 4 11 19 T tp 11 17 F gate T ng mv 4 11 19 T tq 11 17 base gate F gate F gate T fv 3 2 6 T kv 3 4 15 F gate
T ng fv 3 2 6 T ng kv 3 4 15 T tp 11 12 base gate F gate F gate F gate T fv 3 2 6 T kv 3 4 15 F gate T ng fv 3 2 6 T
ng kv 3 4 15 T tp 11 12 F gate F gate F gate T fv 3 2 6 T ng kv 3 4 15 F gate T kv 3 4 15 T ng fv 3 2 6 T tq 11 12
base gate T lv 2 4 6 0 5 T tp 11 15 base gate T ng lv 2 4 6 0 5 T tq 11 15 base gate F gate T lv 2 4 6 0 5 T tp 11 15
F gate T ng lv 2 4 6 0 5 T tq 11 15 base gate T ng fv 6 1 6 T tp 11 14 base gate F gate T fv 6 1 6 T tq 11 14 F gate T
ng fv 6 1 6 T tp 11 14 base gate T ng fv 6 4 6 T tp 11 15 base gate T fv 6 4 6 T tq 11 15 base gate F gate T fv 6 4 6
T tq 11 15 F gate T ng fv 6 4 6 T tp 11 15 base gate T ng fv 8 2 5 T tq 11 15 base gate F gate T fv 8 2 5 T tp 11 15 F
gate T ng fv 8 2 5 T tq 11 15 base gate T fv 8 2 5 T tp 11 17 base gate T ng fv 8 2 5 T tq 11 17 base gate F gate T fv
8 2 5 T tp 11 17 F gate T ng fv 8 2 5 T tq 11 17 base tq 11 21 base tp 11 22 base tq 11 24 base tq 11 27 base tp 11 31
base tq 11 37 base tq 11 38 base tp 11 40 base tp 11 42 base tq 11 42 base tq 12 17 base tp 12 14 base tp 12 17 base
tq 12 33 base tq 12 36 base tp 13 18 base tp 6 13 base tq 13 14 base tq 13 15 base tp 13 15 base tp 13 14 base gate T
ng kv 3 3 16 T tq 13 15 base gate F gate T kv 3 3 16 T tp 13 15 F gate T ng kv 3 3 16 T tq 13 15 base tq 13 19 base
gate T ng fv 7 0 5 T tp 13 16 base gate T fv 7 0 5 T tq 13 16 base gate F gate T fv 7 0 5 T tq 13 16 F gate T ng fv 7
0 5 T tp 13 16 base gate T ng fv 8 2 5 T tq 13 17 base gate F gate T fv 8 2 5 T tp 13 17 F gate T ng fv 8 2 5 T tq 13
17 base tq 13 27 base tp 13 27 base tp 13 29 base tq 14 18 base tp 14 18 base tq 14 19 base gate T kv 3 3 16 T tp 14
17 base gate T ng kv 3 3 16 T tq 14 17 base gate F gate T kv 3 3 16 T tp 14 17 F gate T ng kv 3 3 16 T tq 14 17 base
gate T ng fv 1 2 3 T tq 14 16 base gate T fv 1 2 3 T tp 14 16 base gate F gate T fv 1 2 3 T tp 14 16 F gate T ng fv 1
2 3 T tq 14 16 base tp 14 19"

/-- Names, chunk 6. -/
noncomputable def namesALL6 : List W := prefix_terms% W V "
base gate T fv 2 1 6 T tp 14 17 base gate T ng fv 2 1 6 T tq 14 17 base gate F gate T fv 2 1 6 T tp 14 17 F gate T ng
fv 2 1 6 T tq 14 17 base gate T ng fv 3 2 6 T tp 6 14 base gate T fv 3 2 6 T tq 6 14 base gate F gate T fv 3 2 6 T tq
6 14 F gate T ng fv 3 2 6 T tp 6 14 base gate T ng fv 3 2 6 T tq 10 14 base gate T fv 3 2 6 T tp 10 14 base gate F
gate T fv 3 2 6 T tp 10 14 F gate T ng fv 3 2 6 T tq 10 14 base gate T ng fv 3 2 6 T tp 10 14 base gate T fv 3 2 6 T
tq 10 14 base gate F gate T fv 3 2 6 T tq 10 14 F gate T ng fv 3 2 6 T tp 10 14 base gate T lv 2 5 6 0 4 T tq 14 16
base gate T ng lv 2 5 6 0 4 T tp 14 16 base gate F gate T lv 2 5 6 0 4 T tq 14 16 F gate T ng lv 2 5 6 0 4 T tp 14 16
base gate F gate F gate T fv 3 2 6 T ng kv 3 3 16 F gate T kv 3 3 16 T ng fv 3 2 6 T tp 14 20 base gate F gate F gate
T fv 3 2 6 T kv 3 3 16 F gate T ng fv 3 2 6 T ng kv 3 3 16 T tq 14 20 base tq 14 20 base gate F gate F gate F gate T
fv 3 2 6 T kv 3 3 16 F gate T ng fv 3 2 6 T ng kv 3 3 16 T tq 14 20 F gate F gate F gate T fv 3 2 6 T ng kv 3 3 16 F
gate T kv 3 3 16 T ng fv 3 2 6 T tp 14 20 base gate T fv 5 0 5 T tq 14 16 base gate F gate T fv 5 0 5 T tq 14 16 F
gate T ng fv 5 0 5 T tp 14 16 base gate T fv 8 1 2 T tp 14 16 base gate T ng fv 8 1 2 T tq 14 16 base gate F gate T fv
8 1 2 T tp 14 16 F gate T ng fv 8 1 2 T tq 14 16 base tq 14 21 base tq 14 24 base tp 14 24 base tq 14 27 base tp 14 30
base tq 14 33 base tp 14 33 base tp 14 35 base tq 14 35 base tp 15 19 base tq 15 19 base tq 15 16 base tp 15 17 base
tp 15 16 base gate T fv 6 4 6 T tp 15 16 base gate F gate T fv 6 4 6 T tp 15 16 F gate T ng fv 6 4 6 T tq 15 16 base
tq 15 23 base tp 15 39 base tq 15 42 base tp 9 16 base tq 16 19 base tp 16 17 base tq 16 17 base tp 16 19 base gate T
ng lv 2 5 6 0 4 T tq 16 17 base gate F gate T lv 2 5 6 0 4 T tp 16 17 F gate T ng lv 2 5 6 0 4 T tq 16 17 base gate T
ng fv 5 3 5 T tq 14 16 base gate F gate T fv 5 3 5 T tp 14 16 F gate T ng fv 5 3 5 T tq 14 16 base tq 16 29 base tp 16
29 base tp 16 30 base tq 16 33 base tp 16 36 base tp 16 39 base tq 16 42 base tq 7 17 base tq 17 18 base tp 17 19 base
tp 17 20 base tq 17 20 base gate T ng lv 0 1 4 3 6 T tp 5 17 base gate F gate T lv 0 1 4 3 6 T tq 5 17 F gate T ng lv
0 1 4 3 6 T tp 5 17 base gate T ng fv 2 3 6 T tq 11 17 base gate T fv 2 3 6 T tp 11 17 base gate F gate T fv 2 3 6 T
tp 11 17 F gate T ng fv 2 3 6 T tq 11 17 base gate T fv 8 0 5 T tq 1 17 base gate T ng fv 8 0 5 T tp 1 17 base gate F
gate T fv 8 0 5 T tq 1 17 F gate T ng fv 8 0 5 T tp 1 17 base gate T fv 8 0 5 T tp 1 17 base gate F gate T fv 8 0 5 T
tp 1 17 F gate T ng fv 8 0 5 T tq 1 17 base gate F gate F gate T fv 3 2 6 T ng kv 3 3 16 F gate T kv 3 3 16 T ng fv 3
2 6 T tp 17 20 base gate F gate F gate T fv 3 2 6 T kv 3 3 16 F gate T ng fv 3 2 6 T ng kv 3 3 16 T tq 17 20 base gate
F gate F gate F gate T fv 3 2 6 T kv 3 3 16 F gate T ng fv 3 2 6 T ng kv 3 3 16 T tq 17 20 F gate F gate F gate T fv 3
2 6 T ng kv 3 3 16 F gate T kv 3 3 16 T ng fv 3 2 6 T tp 17 20 base gate T fv 8 0 5 T tq 13 17 base gate F gate T fv 8
0 5 T tq 13 17 F gate T ng fv 8 0 5 T tp 13 17 base tq 17 24 base tp 17 24 base tp 17 26 base tq 17 29 base tp 17 29
base tp 17 30 base tq 17 30 base tq 17 31 base tq 17 32 base tq 17 34 base tp 17 42 base tq 17 42 base tp 18 19 base
gate T fv 6 4 6 T tq 11 19 base gate F gate T fv 6 4 6 T tq 11 19 F gate T ng fv 6 4 6 T tp 11 19 base tp 19 21 base
tq 19 21 base tp 19 24 base tq 19 27 base tq 19 30 base tp 19 33 base tq 19 33 base tq 19 36 base tq 20 30 base tq 20
36 base tp 20 42 base gate T ng fv 3 1 2 T tp 0 21 base gate T fv 3 1 2 T tq 0 21 base gate F gate T fv 3 1 2 T tq 0
21 F gate T ng fv 3 1 2 T tp 0 21 base gate T ng fv 4 1 2 T tq 0 21 base gate T fv 4 1 2 T tp 0 21 base gate F gate T
fv 4 1 2 T tp 0 21 F gate T ng fv 4 1 2 T tq 0 21 base tq 6 21 base gate T fv 4 1 2 T tq 10 21 base gate T ng fv 4 1 2
T tp 10 21 base gate F gate T fv 4 1 2 T tq 10 21 F gate T ng fv 4 1 2 T tp 10 21 base gate T ng fv 7 0 4 T tp 19 21
base gate T fv 7 0 4 T tq 19 21 base gate F gate T fv 7 0 4 T tq 19 21 F gate T ng fv 7 0 4 T tp 19 21 base tq 21 39
base tq 12 24 base gate T ng fv 7 0 4 T tp 19 24 base gate T fv 7 0 4 T tq 19 24 base gate F gate T fv 7 0 4 T tq 19
24 F gate T ng fv 7 0 4 T tp 19 24 base gate T lv 1 2 3 0 5 T tq 13 27 base gate T ng lv 1 2 3 0 5 T tp 13 27 base
gate F gate T lv 1 2 3 0 5 T tq 13 27 F gate T ng lv 1 2 3 0 5 T tp 13 27 base gate T fv 7 0 5 T tq 13 27 base gate T
ng fv 7 0 5 T tp 13 27 base gate F gate T fv 7 0 5 T tq 13 27 F gate T ng fv 7 0 5 T tp 13 27 base gate T ng fv 7 0 5
T tq 13 27 base gate F gate T fv 7 0 5 T tp 13 27 F gate T ng fv 7 0 5 T tq 13 27 base tq 27 33 base tp 27 33 base tp
2 29 base tq 13 29 base gate T ng lv 0 5 6 2 3 T tp 2 29 base gate T lv 0 5 6 2 3 T tq 2 29 base gate F gate T lv 0 5
6 2 3 T tq 2 29 F gate T ng lv 0 5 6 2 3 T tp 2 29 base gate T ng lv 0 5 6 2 3 T tq 3 29 base gate F gate T lv 0 5 6 2
3 T tp 3 29 F gate T ng lv 0 5 6 2 3 T tq 3 29 base gate T fv 4 2 3 T tp 4 29 base gate T ng fv 4 2 3 T tq 4 29 base
gate F gate T fv 4 2 3 T tp 4 29 F gate T ng fv 4 2 3 T tq 4 29 base tq 20 29 base tp 20 29 base tp 29 36 base gate T
kv 3 3 16 T tq 4 30 base gate F gate T kv 3 3 16 T tq 4 30 F gate T ng kv 3 3 16 T tp 4 30 base tq 2 31 base tp 15 31
base tp 16 31 base gate T kv 3 4 15 T tq 3 31 base gate T ng kv 3 4 15 T tp 3 31 base gate F gate T kv 3 4 15 T tq 3
31 F gate T ng kv 3 4 15 T tp 3 31 base tq 15 33 base tp 15 33 base gate T ng fv 0 3 6 T tq 5 33 base gate T fv 0 3 6
T tp 5 33 base gate F gate T fv 0 3 6 T tp 5 33 F gate T ng fv 0 3 6 T tq 5 33 base gate T ng kv 3 3 16 T tq 4 33 base
gate F gate T kv 3 3 16 T tp 4 33 F gate T ng kv 3 3 16 T tq 4 33 base gate T ng fv 4 2 3 T tp 1 33 base gate T fv 4 2
3 T tq 1 33 base gate F gate T fv 4 2 3 T tq 1 33 F gate T ng fv 4 2 3 T tp 1 33 base gate T fv 7 0 5 T tq 1 33 base
gate T ng fv 7 0 5 T tp 1 33 base gate F gate T fv 7 0 5 T tq 1 33 F gate T ng fv 7 0 5 T tp 1 33 base gate T ng fv 2
3 6 T tp 11 33 base gate T fv 2 3 6 T tq 11 33 base gate F gate T fv 2 3 6 T tq 11 33 F gate T ng fv 2 3 6 T tp 11 33
base tp 12 33 base gate T fv 4 2 3 T tp 12 33 base gate T ng fv 4 2 3 T tq 12 33 base gate F gate T fv 4 2 3 T tp 12
33 F gate T ng fv 4 2 3 T tq 12 33 base gate T ng fv 7 0 4 T tp 5 33 base gate T fv 7 0 4 T tq 5 33 base gate F gate T
fv 7 0 4 T tq 5 33 F gate T ng fv 7 0 4 T tp 5 33 base gate T ng fv 4 2 3 T tp 17 33 base gate F gate T fv 4 2 3 T tq
17 33 F gate T ng fv 4 2 3 T tp 17 33 base gate T ng fv 7 0 4 T tq 15 33 base gate T fv 7 0 4 T tp 15 33 base gate F
gate T fv 7 0 4 T tp 15 33 F gate T ng fv 7 0 4 T tq 15 33 base gate T fv 8 2 5 T tp 11 33 base gate T ng fv 8 2 5 T
tq 11 33 base gate F gate T fv 8 2 5 T tp 11 33 F gate T ng fv 8 2 5 T tq 11 33 base tp 13 33 base tp 33 36 base tq 33
42 base gate T ng fv 3 2 6 T tp 1 35 base gate T fv 3 2 6 T tq 1 35 base gate F gate T fv 3 2 6 T tq 1 35 F gate T ng
fv 3 2 6 T tp 1 35 base tp 7 36 base tq 8 36 base tp 12 36 base gate T kv 3 4 15 T tp 1 36 base gate F gate T kv 3 4
15 T tp 1 36 F gate T ng kv 3 4 15 T tq 1 36 base gate T ng kv 3 3 16 T tq 5 36 base gate F gate T kv 3 3 16 T tp 5 36
F gate T ng kv 3 3 16 T tq 5 36 base gate T ng fv 7 0 1 T tp 5 36 base gate T fv 7 0 1 T tq 5 36"

/-- Names, chunk 7. -/
noncomputable def namesALL7 : List W := prefix_terms% W V "
base gate F gate T fv 7 0 1 T tq 5 36 F gate T ng fv 7 0 1 T tp 5 36 base gate T ng fv 7 0 5 T tp 1 36 base gate F
gate T fv 7 0 5 T tq 1 36 F gate T ng fv 7 0 5 T tp 1 36 base gate T ng fv 8 0 2 T tp 11 36 base gate T fv 8 0 2 T tq
11 36 base gate F gate T fv 8 0 2 T tq 11 36 F gate T ng fv 8 0 2 T tp 11 36 base gate T fv 7 0 4 T tq 2 36 base gate
T ng fv 7 0 4 T tp 2 36 base gate F gate T fv 7 0 4 T tq 2 36 F gate T ng fv 7 0 4 T tp 2 36 base gate T fv 7 0 5 T tp
2 36 base gate T ng fv 7 0 5 T tq 2 36 base gate F gate T fv 7 0 5 T tp 2 36 F gate T ng fv 7 0 5 T tq 2 36 base gate
T ng fv 7 0 4 T tq 5 36 base gate F gate T fv 7 0 4 T tp 5 36 F gate T ng fv 7 0 4 T tq 5 36 base gate T ng fv 7 0 4 T
tq 15 36 base gate T fv 7 0 4 T tp 15 36 base gate F gate T fv 7 0 4 T tp 15 36 F gate T ng fv 7 0 4 T tq 15 36 base
gate T ng fv 7 0 5 T tp 16 36 base gate T fv 7 0 5 T tq 16 36 base gate F gate T fv 7 0 5 T tq 16 36 F gate T ng fv 7
0 5 T tp 16 36 base tp 36 39 base tp 36 42 base tq 2 39 base tp 13 39 base tq 16 39 base tq 20 39 base gate T lv 0 2 6
1 3 T tq 0 39 base gate F gate T lv 0 2 6 1 3 T tq 0 39 F gate T ng lv 0 2 6 1 3 T tp 0 39 base tq 7 39 base gate T fv
1 2 3 T tq 1 39 base gate F gate T fv 1 2 3 T tq 1 39 F gate T ng fv 1 2 3 T tp 1 39 base gate T kv 3 4 15 T tp 3 39
base gate F gate T kv 3 4 15 T tp 3 39 F gate T ng kv 3 4 15 T tq 3 39 base gate T ng kv 3 3 16 T tp 4 39 base gate T
kv 3 3 16 T tq 4 39 base gate F gate T kv 3 3 16 T tq 4 39 F gate T ng kv 3 3 16 T tp 4 39 base gate T fv 7 0 5 T tp 3
39 base gate T ng fv 7 0 5 T tq 3 39 base gate F gate T fv 7 0 5 T tp 3 39 F gate T ng fv 7 0 5 T tq 3 39 base gate T
ng fv 7 0 4 T tp 4 39 base gate T fv 7 0 4 T tq 4 39 base gate F gate T fv 7 0 4 T tq 4 39 F gate T ng fv 7 0 4 T tp 4
39 base gate T ng fv 7 0 4 T tq 5 39 base gate T fv 7 0 4 T tp 5 39 base gate F gate T fv 7 0 4 T tp 5 39 F gate T ng
fv 7 0 4 T tq 5 39 base gate T fv 4 2 3 T tp 17 39 base gate T ng fv 4 2 3 T tq 17 39 base gate F gate T fv 4 2 3 T tp
17 39 F gate T ng fv 4 2 3 T tq 17 39 base gate T ng fv 7 0 5 T tp 16 39 base gate T fv 7 0 5 T tq 16 39 base gate F
gate T fv 7 0 5 T tq 16 39 F gate T ng fv 7 0 5 T tp 16 39 base tq 19 42 base tq 12 42 base tp 2 42 base gate T kv 3 3
16 T tp 2 42 base gate F gate T kv 3 3 16 T tp 2 42 F gate T ng kv 3 3 16 T tq 2 42 base gate T ng kv 3 3 16 T tp 4 42
base gate T kv 3 3 16 T tq 4 42 base gate F gate T kv 3 3 16 T tq 4 42 F gate T ng kv 3 3 16 T tp 4 42 base gate T lv
0 2 6 1 5 T tq 4 42 base gate T ng lv 0 2 6 1 5 T tp 4 42 base gate F gate T lv 0 2 6 1 5 T tq 4 42 F gate T ng lv 0 2
6 1 5 T tp 4 42 base tq 9 42 base gate T ng fv 2 3 6 T tp 11 42 base gate T fv 2 3 6 T tq 11 42 base gate F gate T fv
2 3 6 T tq 11 42 F gate T ng fv 2 3 6 T tp 11 42 base gate T fv 7 0 4 T tq 2 42 base gate T ng fv 7 0 4 T tp 2 42 base
gate F gate T fv 7 0 4 T tq 2 42 F gate T ng fv 7 0 4 T tp 2 42 base gate T lv 3 5 6 0 4 T tq 5 42 base gate T ng lv 3
5 6 0 4 T tp 5 42 base gate F gate T lv 3 5 6 0 4 T tq 5 42 F gate T ng lv 3 5 6 0 4 T tp 5 42 base gate T ng fv 7 0 5
T tq 16 42 base gate T fv 7 0 5 T tp 16 42 base gate F gate T fv 7 0 5 T tp 16 42 F gate T ng fv 7 0 5 T tq 16 42 base
gate T ng fv 6 4 6 T tp 17 42 base gate T fv 6 4 6 T tq 17 42 base gate F gate T fv 6 4 6 T tq 17 42 F gate T ng fv 6
4 6 T tp 17 42 base gate F gate F gate T fv 3 2 6 T kv 3 3 16 F gate T ng fv 3 2 6 T ng kv 3 3 16 T tq 3 16 base gate
F gate F gate F gate T fv 3 2 6 T kv 3 3 16 F gate T ng fv 3 2 6 T ng kv 3 3 16 T tq 3 16 F gate F gate F gate T fv 3
2 6 T ng kv 3 3 16 F gate T kv 3 3 16 T ng fv 3 2 6 T tp 3 16 base gate F gate F gate T fv 3 2 6 T kv 3 4 15 F gate T
ng fv 3 2 6 T ng kv 3 4 15 T tq 4 15 base gate F gate F gate F gate T fv 3 2 6 T kv 3 4 15 F gate T ng fv 3 2 6 T ng
kv 3 4 15 T tq 4 15 F gate F gate F gate T fv 3 2 6 T ng kv 3 4 15 F gate T kv 3 4 15 T ng fv 3 2 6 T tp 4 15 qv 0 23
5 10 F base gate T ng fv 1 3 4 T ng fv 8 2 5 base gate F gate T fv 1 3 4 T fv 8 2 5 F gate T ng fv 1 3 4 T ng fv 8 2 5
qv 0 30 13 15 F qv 0 30 13 19 F wgate T base tq 19 30 T qv 0 30 13 19 F wgate F wgate T base tp 19 30 T qv 0 30 13 19
T F wgate T base tq 19 30 T qv 0 30 13 19 F wgate T base tq 20 30 T qv 0 30 13 16 T qv 0 30 13 16 T wgate F wgate T
base tp 20 30 T qv 0 30 13 16 F F wgate T base tq 20 30 T qv 0 30 13 16 T wgate T base tq 17 30 T qv 0 30 13 16 T
wgate F wgate T base tp 17 30 T qv 0 30 13 16 F F wgate T base tq 17 30 T qv 0 30 13 16 T wgate T base tq 17 30 T qv 0
30 13 15 F wgate F wgate T base tp 17 30 T qv 0 30 13 15 T F wgate T base tq 17 30 T qv 0 30 13 15 F wgate T base tq
19 30 T qv 0 30 13 15 F wgate F wgate T base tp 19 30 T qv 0 30 13 15 T F wgate T base tq 19 30 T qv 0 30 13 15 F qv 0
30 10 13 T wgate T base tp 10 30 T qv 0 30 10 13 T wgate F wgate T base tp 10 30 T qv 0 30 10 13 T F wgate T base tq
10 30 T qv 0 30 10 13 F qv 0 30 6 13 F wgate T base tp 14 30 T qv 0 30 6 13 F wgate F wgate T base tp 14 30 T qv 0 30
6 13 F F wgate T base tq 14 30 T qv 0 30 6 13 T wgate T base tp 10 30 T qv 0 30 6 13 F wgate F wgate T base tp 10 30 T
qv 0 30 6 13 F F wgate T base tq 10 30 T qv 0 30 6 13 T qv 0 33 15 19 T qv 0 33 15 19 F qv 0 36 6 11 F qv 0 36 6 10 T
wgate T base tq 11 36 T qv 0 36 6 11 F wgate F wgate T base tp 11 36 T qv 0 36 6 11 T F wgate T base tq 11 36 T qv 0
36 6 11 F qv 0 36 3 6 T qv 0 36 6 15 T wgate T base tq 15 36 T qv 0 36 6 15 T wgate F wgate T base tp 15 36 T qv 0 36
6 15 F F wgate T base tq 15 36 T qv 0 36 6 15 T wgate T base tp 2 36 T qv 0 36 3 6 T wgate F wgate T base tp 2 36 T qv
0 36 3 6 T F wgate T base tq 2 36 T qv 0 36 3 6 F wgate T base tq 15 36 T qv 0 36 3 6 T wgate F wgate T base tp 15 36
T qv 0 36 3 6 F F wgate T base tq 15 36 T qv 0 36 3 6 T wgate T base tp 7 36 T qv 0 36 0 6 F qv 0 36 0 6 F wgate F
wgate T base tp 7 36 T qv 0 36 0 6 F F wgate T base tq 7 36 T qv 0 36 0 6 T wgate T base tp 2 36 T qv 0 36 0 6 F wgate
F wgate T base tp 2 36 T qv 0 36 0 6 F F wgate T base tq 2 36 T qv 0 36 0 6 T qv 0 39 13 16 T qv 0 39 13 16 F qv 0 40
17 19 T qv 0 42 5 10 F base gate T ng fv 6 0 1 T ng fv 8 0 2 base gate T fv 6 0 1 T fv 8 0 2 base gate F gate T fv 6 0
1 T fv 8 0 2 F gate T ng fv 6 0 1 T ng fv 8 0 2 qv 0 42 0 1 T base gate T tq 0 14 T tq 3 10 base gate T tp 0 14 T tp 3
10 base gate F gate T tp 0 14 T tp 3 10 F gate T tq 0 14 T tq 3 10 base gate T tp 4 10 T tq 0 14 base gate T tp 0 14 T
tq 4 10 base gate F gate T tp 0 14 T tq 4 10 F gate T tp 4 10 T tq 0 14 base gate T tp 3 13 T tq 4 14 base gate T tp 4
14 T tq 3 13 base gate F gate T tp 3 13 T tq 4 14 F gate T tp 4 14 T tq 3 13 base gate T tp 4 13 T tq 4 17 base gate T
tp 4 17 T tq 4 13 base gate F gate T tp 4 13 T tq 4 17 F gate T tp 4 17 T tq 4 13 base ng kv 2 4 17 base gate T tp 13
17 T tq 4 13 base gate T tp 4 13 T tq 13 17 base gate F gate T tp 4 13 T tq 13 17 F gate T tp 13 17 T tq 4 13 base kv
2 13 17 z0 2 17 base gate T tp 3 19 T tq 2 3 base gate T tp 2 3 T tq 3 19 base gate F gate T tp 2 3 T tq 3 19 F gate T
tp 3 19 T tq 2 3 base kv 3 3 19 base gate T tp 3 14 T tq 2 4 base gate T tp 2 4 T tq 3 14 base gate F gate T tp 2 4 T
tq 3 14 F gate T tp 3 14 T tq 2 4 base gate T tp 3 19 T tq 2 10 base gate T tp 2 10 T tq 3 19 base gate F gate T tp 2
10 T tq 3 19 F gate T tp 3 19 T tq 2 10 base gate T tp 3 10 T tq 2 19 base gate F gate T tp 2 19 T tq 3 10 F gate T tp
3 10 T tq 2 19 base kv 3 10 19 base gate T tq 2 12 T tq 3 20 base gate T tp 2 12 T tp 3 20 base gate F gate T tp 2 12
T tp 3 20 F gate T tq 2 12 T tq 3 20 base gate T tp 2 20 T tp 3 12 base gate F gate T tp 2 20 T tp 3 12 F gate T tq 2
20 T tq 3 12 base ng kv 3 12 20 base ng kv 3 13 14 base ng kv 3 14 19 base kv 3 14 19 base gate T tq 2 3 T tq 4 14
base gate T tp 2 3 T tp 4 14 base gate F gate T tp 2 3 T tp 4 14 F gate T tq 2 3 T tq 4 14 base gate T tp 2 3 T tq 4
14 base gate F gate T tp 2 3 T tq 4 14 F gate T tp 4 14 T tq 2 3 base kv 3 11 19 base gate T tq 2 14 T tq 4 18 base
gate T tp 2 14 T tp 4 18 base gate F gate T tp 2 14 T tp 4 18 F gate T tq 2 14 T tq 4 18 base gate T tq 2 18 T tq 4 14
base gate F gate T tp 2 18 T tp 4 14 F gate T tq 2 18 T tq 4 14 base kv 3 14 18 base gate T tp 4 19 T tq 2 14 base
gate T tp 2 14 T tq 4 19 base gate F gate T tp 2 14 T tq 4 19 F gate T tp 4 19 T tq 2 14 base gate T tp 2 19 T tq 4 14
base gate F gate T tp 2 19 T tq 4 14 F gate T tp 4 14 T tq 2 19 base gate T tp 2 18 T tq 14 18 base gate F gate T tp 2
18 T tq 14 18 F gate T tp 14 18 T tq 2 18 base ng kv 3 14 18 base ng kv 3 2 14 base kv 3 2 14 base gate F tp 3 4 F tq
3 4 base gate T tp 3 4 T tq 3 14 base gate T tp 3 14 T tq 3 4 base gate F gate T tp 3 4 T tq 3 14 F gate T tp 3 14 T
tq 3 4 base kv 3 3 14"

/-- Names, chunk 8. -/
noncomputable def namesALL8 : List W := prefix_terms% W V "
base gate T tq 3 4 T tq 4 14 base gate T tp 3 4 T tp 4 14 base gate F gate T tp 3 4 T tp 4 14 F gate T tq 3 4 T tq 4
14 base kv 3 4 14 base gate T tp 3 7 T tq 4 19 base gate F gate T tp 3 7 T tq 4 19 F gate T tp 4 19 T tq 3 7 base gate
T tp 4 7 T tq 3 19 base gate T tp 3 19 T tq 4 7 base gate F gate T tp 3 19 T tq 4 7 F gate T tp 4 7 T tq 3 19 base kv
3 7 19 base kv 3 11 14 base gate T tp 3 11 T tq 4 19 base gate F gate T tp 3 11 T tq 4 19 F gate T tp 4 19 T tq 3 11
base gate T tp 4 11 T tq 3 19 base gate T tp 3 19 T tq 4 11 base gate F gate T tp 3 19 T tq 4 11 F gate T tp 4 11 T tq
3 19 base gate T tp 4 14 T tq 3 12 base gate T tp 3 12 T tq 4 14 base gate F gate T tp 3 12 T tq 4 14 F gate T tp 4 14
T tq 3 12 base gate T tp 3 14 T tq 4 12 base gate F gate T tp 3 14 T tq 4 12 F gate T tp 4 12 T tq 3 14 base ng kv 3
12 14 base gate T tp 3 14 T tq 4 13 base gate F gate T tp 3 14 T tq 4 13 F gate T tp 4 13 T tq 3 14 base gate T tq 3
14 T tq 4 16 base gate T tp 3 14 T tp 4 16 base gate F gate T tp 3 14 T tp 4 16 F gate T tq 3 14 T tq 4 16 base gate T
tq 3 16 T tq 4 14 base gate F gate T tp 3 16 T tp 4 14 F gate T tq 3 16 T tq 4 14 base kv 3 14 16 base gate T tp 4 19
T tq 3 14 base gate T tp 3 14 T tq 4 19 base gate F gate T tp 3 14 T tq 4 19 F gate T tp 4 19 T tq 3 14 base gate T tp
3 19 T tq 4 14 base gate F gate T tp 3 19 T tq 4 14 F gate T tp 4 14 T tq 3 19 base gate T tp 4 18 T tq 3 18 base gate
F gate T tp 3 18 T tq 4 18 F gate T tp 4 18 T tq 3 18 base ng kv 3 4 18 base gate T tq 3 18 T tq 14 18 base gate T tp
3 18 T tp 14 18 base gate F gate T tp 3 18 T tp 14 18 F gate T tq 3 18 T tq 14 18 base gate T tp 14 18 T tq 4 18 base
gate T tp 4 18 T tq 14 18 base gate F gate T tp 4 18 T tq 14 18 F gate T tp 14 18 T tq 4 18 base gate T kv 3 2 14 T tp
2 12 base gate F gate T kv 3 2 14 T tp 2 12 F gate T ng kv 3 2 14 T tq 2 12 base gate T ng kv 3 2 12 T tq 2 14 base ng
kv 3 2 12 base gate T kv 3 2 12 T tp 2 14 base gate F gate T kv 3 2 12 T tp 2 14 F gate T ng kv 3 2 12 T tq 2 14 base
kv 3 12 14 base gate T kv 3 12 14 T tq 2 36 base gate T ng kv 3 12 14 T tp 2 36 base gate F gate T kv 3 12 14 T tq 2
36 F gate T ng kv 3 12 14 T tp 2 36 base gate T ng kv 3 2 14 T tq 12 36 base gate T kv 3 2 14 T tp 12 36 base gate F
gate T kv 3 2 14 T tp 12 36 F gate T ng kv 3 2 14 T tq 12 36 base gate T ng kv 3 2 12 T tq 14 36 base gate F gate T kv
3 2 12 T tp 14 36 F gate T ng kv 3 2 12 T tq 14 36 base gate T ng kv 3 14 20 T tq 12 36 base ng kv 3 14 20 base gate T
kv 3 14 20 T tp 12 36 base gate F gate T kv 3 14 20 T tp 12 36 F gate T ng kv 3 14 20 T tq 12 36 base gate T ng kv 3
12 20 T tq 14 36 base gate F gate T kv 3 12 20 T tp 14 36 F gate T ng kv 3 12 20 T tq 14 36 base gate T ng kv 3 12 14
T tq 20 36 base gate T kv 3 12 14 T tp 20 36 base gate F gate T kv 3 12 14 T tp 20 36 F gate T ng kv 3 12 14 T tq 20
36 base kv 3 13 14 base kv 3 14 20 base kv 3 8 19 z0 3 4 ka 3 4 4 T z0 3 14 z0 3 19 ka 3 19 4 F base gate T tp 3 5 T
tq 5 11 base gate F gate T tp 3 5 T tq 5 11 F gate T tp 5 11 T tq 3 5 base ng kv 4 5 11 base gate T tp 5 14 T tq 3 11
base gate T tp 3 11 T tq 5 14 base gate F gate T tp 3 11 T tq 5 14 F gate T tp 5 14 T tq 3 11 base gate T tp 3 14 T tq
5 11 base gate F gate T tp 3 14 T tq 5 11 F gate T tp 5 11 T tq 3 14 base kv 4 11 14 base gate F tp 3 19 F tq 3 19 z0
4 11 base gate T tp 3 10 T tq 6 14 base gate F gate T tp 3 10 T tq 6 14 F gate T tp 6 14 T tq 3 10 base gate T tp 10
14 T tq 4 6 base gate T tp 4 6 T tq 10 14 base gate F gate T tp 4 6 T tq 10 14 F gate T tp 10 14 T tq 4 6 base gate T
tq 6 14 T tq 10 11 base gate T tp 6 14 T tp 10 11 base gate F gate T tp 6 14 T tp 10 11 F gate T tq 6 14 T tq 10 11
base ng kv 5 0 3 base kv 5 0 4 base kv 5 3 6 base gate T tp 3 14 T tq 6 10 base gate T tp 6 10 T tq 3 14 base gate F
gate T tp 3 14 T tq 6 10 F gate T tp 6 10 T tq 3 14 base gate T tp 6 10 T tq 4 14 base gate F gate T tp 4 14 T tq 6 10
F gate T tp 6 10 T tq 4 14 base ng kv 5 4 10 base gate T tp 6 10 T tp 11 14 base gate F gate T tp 6 10 T tp 11 14 F
gate T tq 6 10 T tq 11 14 base gate T tp 0 10 T tp 3 14 base gate F gate T tp 0 10 T tp 3 14 F gate T tq 0 10 T tq 3
14 base gate T tp 0 10 T tq 4 14 base gate F gate T tp 0 10 T tq 4 14 F gate T tp 4 14 T tq 0 10 base gate T tp 3 14 T
tq 1 10 base gate T tp 1 10 T tq 3 14 base gate F gate T tp 1 10 T tq 3 14 F gate T tp 3 14 T tq 1 10 base gate T tp 3
10 T tq 1 14 base gate F gate T tp 1 14 T tq 3 10 F gate T tp 3 10 T tq 1 14 base ng kv 5 1 3 base gate T tq 4 14 T tq
10 14 base gate T tp 4 14 T tp 10 14 base gate F gate T tp 4 14 T tp 10 14 F gate T tq 4 14 T tq 10 14 base ng kv 5 4
14 base ng kv 5 6 11 base ng kv 5 3 8 base kv 5 4 9 base ng kv 5 6 7 z0 5 3 ka 5 3 3 T ka 5 3 3 F z0 5 4 ka 5 4 3 T ka
5 4 3 F z0 5 6 ka 5 6 3 F ka 5 6 3 T base gate T tq 0 11 T tq 16 17 base gate F gate T tp 0 11 T tp 16 17 F gate T tq
0 11 T tq 16 17 base ng kv 7 0 2 base ng kv 7 0 14 base kv 7 0 14 base ng kv 7 0 16 base gate T tp 14 17 T tq 3 11
base gate T tp 3 11 T tq 14 17 base gate F gate T tp 3 11 T tq 14 17 F gate T tp 14 17 T tq 3 11 base gate T tp 3 14 T
tq 11 17 base gate F gate T tp 3 14 T tq 11 17 F gate T tp 11 17 T tq 3 14 base ng kv 7 3 17 base ng kv 7 7 17 base ng
kv 7 10 17 base gate T tq 0 11 T tq 3 17 base gate T tp 0 11 T tp 3 17 base gate F gate T tp 0 11 T tp 3 17 F gate T
tq 0 11 T tq 3 17 base gate T tp 0 17 T tp 3 11 base gate F gate T tp 0 17 T tp 3 11 F gate T tq 0 17 T tq 3 11 base
kv 7 0 3 base gate T tp 12 17 T tq 0 11 base gate F gate T tp 0 11 T tq 12 17 F gate T tp 12 17 T tq 0 11 base gate T
tp 0 17 T tq 11 12 base gate T tp 11 12 T tq 0 17 base gate F gate T tp 0 17 T tq 11 12 F gate T tp 11 12 T tq 0 17
base kv 7 0 12 base gate T tq 0 17 T tq 11 16 base gate T tp 0 17 T tp 11 16 base gate F gate T tp 0 17 T tp 11 16 F
gate T tq 0 17 T tq 11 16 base kv 7 0 17 base gate T tq 1 11 T tq 11 17 base gate F gate T tp 1 11 T tp 11 17 F gate T
tq 1 11 T tq 11 17 base ng kv 7 1 11 base gate T tq 0 14 T tq 14 17 base gate T tp 0 14 T tp 14 17 base gate F gate T
tp 0 14 T tp 14 17 F gate T tq 0 14 T tq 14 17 base gate T tp 0 17 T tp 14 17 base gate F gate T tp 0 17 T tp 14 17 F
gate T tq 0 17 T tq 14 17 base gate T tp 14 17 T tq 2 14 base gate T tp 2 14 T tq 14 17 base gate F gate T tp 2 14 T
tq 14 17 F gate T tp 14 17 T tq 2 14 base ng kv 7 2 14 base gate T tq 10 17 T tq 14 17 base gate T tp 10 17 T tp 14 17
base gate F gate T tp 10 17 T tp 14 17 F gate T tq 10 17 T tq 14 17 base gate F tp 14 17 F tq 14 17 base kv 7 0 7 base
kv 7 0 2 base ng kv 7 0 7 base ng kv 7 7 14 z0 7 0 rh 7 0 2 F rh 7 0 7 F ka 7 0 3 T ka 7 0 5 F z0 7 1 ka 7 1 2 F ka 7
1 8 T z0 7 17 ka 7 17 5 F base gate F tp 0 14 F tq 0 14 base gate F tp 1 17 F tq 1 17 base gate F tp 1 33 F tq 1 33
wgate F base kv 2 13 17 F wgate T base gate F kv 2 13 17 F ng kv 2 13 17 T rh 2 17 13 F wgate F base tp 1 17 F wgate T
base gate F tp 1 17 F tq 1 17 T ka 2 17 0 T wgate F base tp 17 26 F wgate T base gate F tp 17 26 F tq 17 26 T ka 2 17
1 T wgate F base tq 4 17 F wgate T base gate F tp 4 17 F tq 4 17 T ka 2 17 3 T"

/-- Names, chunk 9. -/
noncomputable def namesALL9 : List W := prefix_terms% W V "
wgate F base tq 17 31 F wgate T base gate F tp 17 31 F tq 17 31 T ka 2 17 4 T wgate F base tq 17 32 F wgate T base
gate F tp 17 32 F tq 17 32 T ka 2 17 5 T wgate F base tq 13 17 F wgate T base gate F tp 13 17 F tq 13 17 T ka 2 17 6 F
wgate F base tp 17 33 F wgate T base gate F tp 17 33 F tq 17 33 T ka 2 17 7 F wgate F base tq 17 34 F wgate T base
gate F tp 17 34 F tq 17 34 T ka 2 17 8 T base gate F tp 0 36 F tq 0 36 wgate F base kv 3 4 14 F wgate T base gate F kv
3 4 14 F ng kv 3 4 14 T rh 3 4 14 F wgate F base tp 4 21 F wgate T base gate F tp 4 21 F tq 4 21 T ka 3 4 0 F wgate F
base tp 4 27 F wgate T base gate F tp 4 27 F tq 4 27 T ka 3 4 1 F wgate T base gate F tp 3 4 F tq 3 4 T ka 3 4 4 T
wgate F base tp 3 4 F wgate T base gate F tp 3 4 F tq 3 4 T ka 3 4 4 T wgate F base tq 4 35 F wgate T base gate F tp 4
35 F tq 4 35 T ka 3 4 5 F wgate F base tp 4 16 F wgate T base gate F tp 4 16 F tq 4 16 T ka 3 4 6 T wgate F base tp 4
36 F wgate T base gate F tp 4 36 F tq 4 36 T ka 3 4 7 T wgate F base tq 4 15 F wgate T base gate F tp 4 15 F tq 4 15 T
ka 3 4 8 T qv 1 107 1 6 F wgate F base kv 3 3 14 F wgate T base gate F kv 3 3 14 F ng kv 3 3 14 T rh 3 14 3 T wgate F
base kv 3 12 14 F wgate T base gate F kv 3 12 14 F ng kv 3 12 14 T rh 3 14 12 T wgate F base ng kv 3 13 14 F wgate T
base gate F kv 3 13 14 F ng kv 3 13 14 T rh 3 14 13 F wgate F base kv 3 14 16 F wgate T base gate F kv 3 14 16 F ng kv
3 14 16 T rh 3 14 16 F wgate F base kv 3 14 19 F wgate T base gate F kv 3 14 19 F ng kv 3 14 19 T rh 3 14 19 F wgate F
base ng kv 3 14 20 F wgate T base gate F kv 3 14 20 F ng kv 3 14 20 T rh 3 14 20 T wgate F base tq 14 21 F wgate T
base gate F tp 14 21 F tq 14 21 T ka 3 14 0 T wgate F base tq 14 27 F wgate T base gate F tp 14 27 F tq 14 27 T ka 3
14 1 T wgate F base tq 4 14 F wgate T base gate F tp 4 14 F tq 4 14 T ka 3 14 2 T wgate F base tp 3 14 F wgate T base
gate F tp 3 14 F tq 3 14 T ka 3 14 4 T wgate F base tp 14 35 F wgate T base gate F tp 14 35 F tq 14 35 T ka 3 14 5 T
wgate F base tq 14 16 F wgate T base gate F tp 14 16 F tq 14 16 T ka 3 14 6 F wgate F base tq 14 36 F wgate T base
gate F tp 14 36 F tq 14 36 T ka 3 14 7 F wgate F base tp 14 15 F wgate T base gate F tp 14 15 F tq 14 15 T ka 3 14 8 F
wgate F base kv 3 4 14 F wgate T base gate F kv 3 4 14 F ng kv 3 4 14 T rh 3 14 4 F wgate F base kv 3 11 14 F wgate T
base gate F kv 3 11 14 F ng kv 3 11 14 T rh 3 14 11 F wgate F base ng kv 3 12 14 F wgate T base gate F kv 3 12 14 F ng
kv 3 12 14 T rh 3 14 12 T wgate F base kv 3 13 14 F wgate T base gate F kv 3 13 14 F ng kv 3 13 14 T rh 3 14 13 F
wgate F base kv 3 14 16 F wgate T base gate F kv 3 14 16 F ng kv 3 14 16 T rh 3 14 16 T wgate F base ng kv 3 14 18 F
wgate T base gate F kv 3 14 18 F ng kv 3 14 18 T rh 3 14 18 F wgate F base ng kv 3 14 19 F wgate T base gate F kv 3 14
19 F ng kv 3 14 19 T rh 3 14 19 F wgate F base kv 3 14 20 F wgate T base gate F kv 3 14 20 F ng kv 3 14 20 T rh 3 14
20 T wgate F base tq 14 21 F wgate T base gate F tp 14 21 F tq 14 21 T ka 3 14 0 F wgate F base tq 14 27 F wgate T
base gate F tp 14 27 F tq 14 27 T ka 3 14 1 F wgate F base tq 4 14 F wgate T base gate F tp 4 14 F tq 4 14 T ka 3 14 2
F wgate F base tp 3 14 F wgate T base gate F tp 3 14 F tq 3 14 T ka 3 14 4 F wgate F base tp 14 35 F wgate T base gate
F tp 14 35 F tq 14 35 T ka 3 14 5 F wgate F base tq 14 16 F wgate T base gate F tp 14 16 F tq 14 16 T ka 3 14 6 T
wgate F base tq 14 36 F wgate T base gate F tp 14 36 F tq 14 36 T ka 3 14 7 T wgate F base tp 14 15 F wgate T base
gate F tp 14 15 F tq 14 15 T ka 3 14 8 T wgate T base gate F tp 3 19 F tq 3 19 T ka 3 19 4 F wgate F base kv 3 7 19 F
wgate T base gate F kv 3 7 19 F ng kv 3 7 19 T rh 3 19 7 F wgate F base kv 3 8 19 F wgate T base gate F kv 3 8 19 F ng
kv 3 8 19 T rh 3 19 8 F wgate F base kv 3 10 19 F wgate T base gate F kv 3 10 19 F ng kv 3 10 19 T rh 3 19 10 F wgate
F base kv 3 11 19 F wgate T base gate F kv 3 11 19 F ng kv 3 11 19 T rh 3 19 11 F wgate F base tq 19 21 F wgate T base
gate F tp 19 21 F tq 19 21 T ka 3 19 0 F wgate F base tq 19 27 F wgate T base gate F tp 19 27 F tq 19 27 T ka 3 19 1 F
wgate F base tq 4 19 F wgate T base gate F tp 4 19 F tq 4 19 T ka 3 19 2 F wgate F base tp 3 19 F wgate T base gate F
tp 3 19 F tq 3 19 T ka 3 19 4 F wgate F base tp 19 35 F wgate T base gate F tp 19 35 F tq 19 35 T ka 3 19 5 F wgate F
base tp 16 19 F wgate T base gate F tp 16 19 F tq 16 19 T ka 3 19 6 F wgate F base tq 19 36 F wgate T base gate F tp
19 36 F tq 19 36 T ka 3 19 7 T wgate F base tp 15 19 F wgate T base gate F tp 15 19 F tq 15 19 T ka 3 19 8 T wgate F
base kv 4 11 14 F wgate T base gate F kv 4 11 14 F ng kv 4 11 14 T rh 4 11 14 F wgate F base tp 11 22 F wgate T base
gate F tp 11 22 F tq 11 22 T ka 4 11 0 F wgate F base tq 5 11 F wgate T base gate F tp 5 11 F tq 5 11 T ka 4 11 1 F
wgate F base tp 11 31 F wgate T base gate F tp 11 31 F tq 11 31 T ka 4 11 2 F wgate F base tp 3 11 F wgate T base gate
F tp 3 11 F tq 3 11 T ka 4 11 3 F wgate F base tq 11 37 F wgate T base gate F tp 11 37 F tq 11 37 T ka 4 11 5 F wgate
F base tq 11 38 F wgate T base gate F tp 11 38 F tq 11 38 T ka 4 11 6 F wgate F base tp 11 39 F wgate T base gate F tp
11 39 F tq 11 39 T ka 4 11 7 T wgate F base tq 11 19 F wgate T base gate F tp 11 19 F tq 11 19 T ka 4 11 8 T qv 1 141
4 15 F wgate F base ng kv 5 0 3 F wgate T base gate F kv 5 0 3 F ng kv 5 0 3 T rh 5 3 0 F wgate F base ng kv 5 1 3 F
wgate T base gate F kv 5 1 3 F ng kv 5 1 3 T rh 5 3 1 F wgate F base kv 5 3 6 F wgate T base gate F kv 5 3 6 F ng kv 5
3 6 T rh 5 3 6 F wgate F base ng kv 5 3 8 F wgate T base gate F kv 5 3 8 F ng kv 5 3 8 T rh 5 3 8 T wgate F base tp 3
6 F wgate T base gate F tp 3 6 F tq 3 6 T ka 5 3 0 T wgate F base tp 3 10 F wgate T base gate F tp 3 10 F tq 3 10 T ka
5 3 1 F wgate F base tq 3 32 F wgate T base gate F tp 3 32 F tq 3 32 T ka 5 3 2 T wgate T base gate F tp 3 35 F tq 3
35 T ka 5 3 3 F wgate F base tp 3 35 F wgate T base gate F tp 3 35 F tq 3 35 T ka 5 3 3 F wgate T base gate F tp 3 35
F tq 3 35 T ka 5 3 3 T wgate F base tq 3 35 F wgate T base gate F tp 3 35 F tq 3 35 T ka 5 3 3 T wgate F base tp 3 37
F wgate T base gate F tp 3 37 F tq 3 37 T ka 5 3 4 F wgate F base tp 3 40 F wgate T base gate F tp 3 40 F tq 3 40 T ka
5 3 6 T wgate F base tp 3 14 F wgate T base gate F tp 3 14 F tq 3 14 T ka 5 3 7 T wgate F base tp 3 41 F wgate T base
gate F tp 3 41 F tq 3 41 T ka 5 3 8 T wgate T base gate F tp 4 35 F tq 4 35 T ka 5 4 3 F wgate T base gate F tp 4 35 F
tq 4 35 T ka 5 4 3 T wgate F base kv 5 0 4 F wgate T base gate F kv 5 0 4 F ng kv 5 0 4 T rh 5 4 0 F wgate F base kv 5
4 9 F wgate T base gate F kv 5 4 9 F ng kv 5 4 9 T rh 5 4 9 T wgate F base ng kv 5 4 10 F wgate T base gate F kv 5 4
10 F ng kv 5 4 10 T rh 5 4 10 F wgate F base ng kv 5 4 14 F wgate T base gate F kv 5 4 14 F ng kv 5 4 14 T rh 5 4 14 F
wgate F base tp 4 6 F wgate T base gate F tp 4 6 F tq 4 6 T ka 5 4 0 F wgate F base tp 4 10 F wgate T base gate F tp 4
10 F tq 4 10 T ka 5 4 1 T wgate F base tq 4 32 F wgate T base gate F tp 4 32 F tq 4 32 T ka 5 4 2 F wgate F base tp 4
35 F wgate T base gate F tp 4 35 F tq 4 35 T ka 5 4 3 T wgate F base tq 4 35 F wgate T base gate F tp 4 35 F tq 4 35 T
ka 5 4 3 F wgate F base tp 4 37 F wgate T base gate F tp 4 37 F tq 4 37 T ka 5 4 4 T wgate F base tq 4 40 F wgate T
base gate F tp 4 40 F tq 4 40 T ka 5 4 6 T wgate F base tq 4 14 F wgate T base gate F tp 4 14 F tq 4 14 T ka 5 4 7 T
wgate F base tq 4 41 F wgate T base gate F tp 4 41 F tq 4 41 T ka 5 4 8 T wgate F base kv 5 3 6 F wgate T base gate F
kv 5 3 6 F ng kv 5 3 6 T rh 5 6 3 T wgate F base ng kv 5 6 7 F wgate T base gate F kv 5 6 7 F ng kv 5 6 7 T rh 5 6 7 T
wgate F base ng kv 5 6 11 F wgate T base gate F kv 5 6 11 F ng kv 5 6 11 T rh 5 6 11 T wgate F base tp 6 10 F wgate T
base gate F tp 6 10 F tq 6 10 T ka 5 6 1 F wgate F base tq 6 32 F wgate T base gate F tp 6 32 F tq 6 32 T ka 5 6 2 T
wgate T base gate F tp 6 35 F tq 6 35 T ka 5 6 3 F wgate F base tp 6 35 F wgate T base gate F tp 6 35 F tq 6 35 T ka 5
6 3 F wgate T base gate F tp 6 35 F tq 6 35 T ka 5 6 3 T wgate F base tq 6 35 F wgate T base gate F tp 6 35 F tq 6 35
T ka 5 6 3 T wgate F base tp 6 37 F wgate T base gate F tp 6 37 F tq 6 37 T ka 5 6 4 F wgate F base tp 6 40 F wgate T
base gate F tp 6 40 F tq 6 40 T ka 5 6 6 T wgate F base tq 6 14 F wgate T base gate F tp 6 14 F tq 6 14 T ka 5 6 7 F
wgate F base tq 6 41 F wgate T base gate F tp 6 41 F tq 6 41 T ka 5 6 8 F qv 1 192 3 15 T base gate F kv 7 0 2 F ng kv
7 0 2 wgate T base gate F kv 7 0 2 F ng kv 7 0 2 T rh 7 0 2 F wgate F base kv 7 0 2 F wgate T base gate F kv 7 0 2 F
ng kv 7 0 2 T rh 7 0 2 F base gate F kv 7 0 7 F ng kv 7 0 7 wgate T base gate F kv 7 0 7 F ng kv 7 0 7 T rh 7 0 7 F
wgate F base kv 7 0 7 F wgate T base gate F kv 7 0 7 F ng kv 7 0 7 T rh 7 0 7 F wgate F base ng kv 7 0 16 F wgate T
base gate F kv 7 0 16 F ng kv 7 0 16 T rh 7 0 16 T wgate F base kv 7 0 17 F wgate T base gate F kv 7 0 17 F ng kv 7 0
17 T rh 7 0 17 F wgate F base tp 0 24 F wgate T base gate F tp 0 24 F tq 0 24 T ka 7 0 0 F wgate F base tq 0 29 F
wgate T base gate F tp 0 29 F tq 0 29 T ka 7 0 1 T wgate F base tp 0 33 F wgate T base gate F tp 0 33 F tq 0 33 T ka 7
0 2 F wgate T base gate F tp 0 36 F tq 0 36 T ka 7 0 3 T wgate F base tq 0 36 F wgate T base gate F tp 0 36 F tq 0 36
T ka 7 0 3 T wgate F base tq 0 39 F wgate T base gate F tp 0 39 F tq 0 39 T ka 7 0 4 T wgate T base gate F tp 0 14 F
tq 0 14 T ka 7 0 5 F wgate F base tp 0 14 F wgate T base gate F tp 0 14 F tq 0 14 T ka 7 0 5 F wgate F base tq 0 11 F
wgate T base gate F tp 0 11 F tq 0 11 T ka 7 0 6 F wgate F base tp 0 17 F wgate T base gate F tp 0 17 F tq 0 17 T ka 7
0 8 T qv 1 224 4 10 F qv 1 224 10 16 F wgate F wgate F base ng kv 7 0 16 F wgate T base gate F kv 7 0 16 F ng kv 7 0
16 T rh 7 0 16 T T qv 1 224 10 16 F wgate F wgate F wgate F base kv 7 0 16 F wgate T base gate F kv 7 0 16 F ng kv 7 0
16 T rh 7 0 16 F T qv 1 224 10 16 T F wgate F wgate F base ng kv 7 0 16 F wgate T base gate F kv 7 0 16 F ng kv 7 0 16
T rh 7 0 16 T T qv 1 224 10 16 F wgate F wgate F base kv 7 0 7 F wgate T base gate F kv 7 0 7 F ng kv 7 0 7 T rh 7 0 7
F T qv 1 224 0 10 T qv 1 224 0 10 T wgate F wgate F wgate F base kv 7 0 7 F wgate T base gate F kv 7 0 7 F ng kv 7 0 7
T rh 7 0 7 F T qv 1 224 0 10 T F wgate F wgate F base ng kv 7 0 7 F wgate T base gate F kv 7 0 7 F ng kv 7 0 7 T rh 7
0 7 T T qv 1 224 0 10 F wgate F wgate F base kv 7 0 2 F wgate T base gate F kv 7 0 2 F ng kv 7 0 2 T rh 7 0 2 F T qv 1
224 0 10 T wgate F wgate F wgate F base kv 7 0 2 F wgate T base gate F kv 7 0 2 F ng kv 7 0 2 T rh 7 0 2 F T qv 1 224
0 10 T F wgate F wgate F base ng kv 7 0 2 F wgate T base gate F kv 7 0 2 F ng kv 7 0 2 T rh 7 0 2 T T qv 1 224 0 10 F
wgate F wgate F base ng kv 7 0 16 F wgate T base gate F kv 7 0 16 F ng kv 7 0 16 T rh 7 0 16 T T qv 1 224 4 10 F wgate
F wgate F wgate F base kv 7 0 16 F wgate T base gate F kv 7 0 16 F ng kv 7 0 16 T rh 7 0 16 F T qv 1 224 4 10 T F
wgate F wgate F base ng kv 7 0 16 F wgate T base gate F kv 7 0 16 F ng kv 7 0 16 T rh 7 0 16 T T qv 1 224 4 10 F wgate
F wgate F base kv 7 0 2 F wgate T base gate F kv 7 0 2 F ng kv 7 0 2 T rh 7 0 2 F T qv 1 224 4 10 F wgate F wgate F
wgate F base kv 7 0 2 F wgate T base gate F kv 7 0 2 F ng kv 7 0 2 T rh 7 0 2 F T qv 1 224 4 10 F F wgate F wgate F
base ng kv 7 0 2 F wgate T base gate F kv 7 0 2 F ng kv 7 0 2 T rh 7 0 2 T T qv 1 224 4 10 T qv 1 224 10 17 F wgate F
wgate F base kv 7 0 17 F wgate T base gate F kv 7 0 17 F ng kv 7 0 17 T rh 7 0 17 F T qv 1 224 10 17 F wgate F wgate F
wgate F base kv 7 0 17 F wgate T base gate F kv 7 0 17 F ng kv 7 0 17 T rh 7 0 17 F T qv 1 224 10 17 F F wgate F wgate
F base ng kv 7 0 17 F wgate T base gate F kv 7 0 17 F ng kv 7 0 17 T rh 7 0 17 T T qv 1 224 10 17 T wgate F base ng kv
7 1 11 F wgate T base gate F kv 7 1 11 F ng kv 7 1 11 T rh 7 1 11 T wgate F base tq 1 24 F wgate T base gate F tp 1 24
F tq 1 24 T ka 7 1 0 T wgate F base tq 1 29 F wgate T base gate F tp 1 29 F tq 1 29 T ka 7 1 1 T wgate T base gate F
tp 1 33 F tq 1 33 T ka 7 1 2 F wgate F base tp 1 33 F wgate T base gate F tp 1 33 F tq 1 33 T ka 7 1 2 F wgate F base
tp 1 36 F wgate T base gate F tp 1 36 F tq 1 36 T ka 7 1 3 F wgate F base tq 1 39 F wgate T base gate F tp 1 39 F tq 1
39 T ka 7 1 4 T wgate F base tq 1 14 F wgate T base gate F tp 1 14 F tq 1 14 T ka 7 1 5 T wgate F base tq 1 11 F wgate
T base gate F tp 1 11 F tq 1 11 T ka 7 1 6 F wgate T base gate F tp 1 17 F tq 1 17 T ka 7 1 8 T wgate F base tp 1 17 F
wgate T base gate F tp 1 17 F tq 1 17 T ka 7 1 8 T qv 1 225 4 15 T qv 1 229 3 16 T wgate F base ng kv 7 3 17 F wgate T
base gate F kv 7 3 17 F ng kv 7 3 17 T rh 7 17 3 F wgate F base ng kv 7 7 17 F wgate T base gate F kv 7 7 17 F ng kv 7
7 17 T rh 7 17 7 F wgate F base ng kv 7 10 17 F wgate T base gate F kv 7 10 17 F ng kv 7 10 17 T rh 7 17 10 F wgate F
base tp 17 24 F wgate T base gate F tp 17 24 F tq 17 24 T ka 7 17 0 F wgate F base tq 17 29 F wgate T base gate F tp
17 29 F tq 17 29 T ka 7 17 1 T wgate F base tp 17 33 F wgate T base gate F tp 17 33 F tq 17 33 T ka 7 17 2 F wgate F
base tp 17 36 F wgate T base gate F tp 17 36 F tq 17 36 T ka 7 17 3 F wgate F base tq 17 39 F wgate T base gate F tp
17 39 F tq 17 39 T ka 7 17 4 T wgate T base gate F tp 14 17 F tq 14 17 T ka 7 17 5 F wgate F base tp 14 17 F wgate T
base gate F tp 14 17 F tq 14 17 T ka 7 17 5 F wgate F base tq 11 17 F wgate T base gate F tp 11 17 F tq 11 17 T ka 7
17 6 F qv 1 243 1 13 F base yv 0 1 5 2 3 base yv 0 2 3 1 5 base yv 0 1 5 2 4 base yv 0 2 4 1 5 base yv 0 1 5 2 6 base
yv 0 2 6 1 5 base yv 0 1 3 2 4 base yv 0 2 4 1 3 base yv 0 1 3 2 6 base yv 0 2 6 1 3 base yv 0 1 4 2 6 base yv 0 2 6 1
4 base yv 0 1 3 5 4 base yv 0 5 4 1 3 base yv 0 1 3 5 6 base yv 0 5 6 1 3 base yv 0 1 4 5 6 base yv 0 5 6 1 4 base yv
0 1 4 3 6 base yv 0 3 6 1 4 base yv 0 2 3 5 4 base yv 0 5 4 2 3 base yv 0 2 3 5 6 base yv 0 5 6 2 3 base yv 0 2 4 5 6
base yv 0 5 6 2 4 base yv 0 2 4 3 6 base yv 0 3 6 2 4"

/-- Names, chunk 10. -/
noncomputable def namesALL10 : List W := prefix_terms% W V "
base yv 0 5 4 3 6 base yv 0 3 6 5 4 base fail 0 [ 1 2 5 3 4 6 ] base tpv 0 3 0 base yv 0 1 3 2 4 base yv 0 2 4 1 3
base yv 0 1 3 2 6 base yv 0 2 6 1 3 base yv 0 1 4 2 6 base yv 0 2 6 1 4 base yv 0 1 4 3 6 base yv 0 3 6 1 4 base yv 0
2 4 3 6 base yv 0 3 6 2 4 base fail 0 [ 1 2 3 4 6 ] base tpv 0 67 64 base yv 0 1 5 2 3 base yv 0 2 3 1 5 base yv 0 1 5
2 6 base yv 0 2 6 1 5 base yv 0 1 3 2 6 base yv 0 2 6 1 3 base yv 0 1 3 5 6 base yv 0 5 6 1 3 base yv 0 2 3 5 6 base
yv 0 5 6 2 3 base fail 0 [ 1 2 5 3 6 ] base tpv 0 259 256 base yv 0 1 3 2 6 base yv 0 2 6 1 3 base fail 0 [ 1 2 3 6 ]
base tpv 0 323 320 base yv 1 1 5 2 3 base yv 1 2 3 1 5 base yv 1 1 5 2 4 base yv 1 2 4 1 5 base yv 1 1 5 2 6 base yv 1
2 6 1 5 base yv 1 1 3 2 4 base yv 1 2 4 1 3 base yv 1 1 3 2 6 base yv 1 2 6 1 3 base yv 1 1 4 2 6 base yv 1 2 6 1 4
base yv 1 1 3 5 4 base yv 1 5 4 1 3 base yv 1 1 3 5 6 base yv 1 5 6 1 3 base yv 1 1 4 5 6 base yv 1 5 6 1 4 base yv 1
1 4 3 6 base yv 1 3 6 1 4 base yv 1 2 3 5 4 base yv 1 5 4 2 3 base yv 1 2 3 5 6 base yv 1 5 6 2 3 base yv 1 2 4 5 6
base yv 1 5 6 2 4 base yv 1 2 4 3 6 base yv 1 3 6 2 4 base yv 1 5 4 3 6 base yv 1 3 6 5 4 base fail 1 [ 1 2 5 3 4 6 ]
base tpv 1 5 0 base yv 1 1 5 2 3 base yv 1 2 3 1 5 base yv 1 1 5 2 6 base yv 1 2 6 1 5 base yv 1 1 3 2 6 base yv 1 2 6
1 3 base yv 1 1 3 5 6 base yv 1 5 6 1 3 base yv 1 2 3 5 6 base yv 1 5 6 2 3 base fail 1 [ 1 2 5 3 6 ] base yv 1 0 6 1
3 base yv 1 1 3 0 6 base yv 1 0 6 1 5 base yv 1 1 5 0 6 base yv 1 0 3 1 5 base yv 1 1 5 0 3 base yv 1 0 3 6 5 base yv
1 6 5 0 3 base yv 1 1 3 6 5 base yv 1 6 5 1 3 base fail 1 [ 0 1 6 3 5 ] base tpv 1 261 256 base yv 3 1 5 2 3 base yv 3
2 3 1 5 base yv 3 1 5 2 4 base yv 3 2 4 1 5 base yv 3 1 5 2 6 base yv 3 2 6 1 5 base yv 3 1 3 2 4 base yv 3 2 4 1 3
base yv 3 1 3 2 6 base yv 3 2 6 1 3 base yv 3 1 4 2 6 base yv 3 2 6 1 4 base yv 3 1 3 5 4 base yv 3 5 4 1 3 base yv 3
1 3 5 6 base yv 3 5 6 1 3 base yv 3 1 4 5 6 base yv 3 5 6 1 4 base yv 3 1 4 3 6 base yv 3 3 6 1 4 base yv 3 2 3 5 4
base yv 3 5 4 2 3 base yv 3 2 3 5 6 base yv 3 5 6 2 3 base yv 3 2 4 5 6 base yv 3 5 6 2 4 base yv 3 2 4 3 6 base yv 3
3 6 2 4 base yv 3 5 4 3 6 base yv 3 3 6 5 4 base fail 3 [ 1 2 5 3 4 6 ] base yv 3 2 3 5 4 base yv 3 5 4 2 3 base yv 3
2 3 5 6 base yv 3 5 6 2 3 base yv 3 2 4 5 6 base yv 3 5 6 2 4 base yv 3 2 4 3 6 base yv 3 3 6 2 4 base yv 3 5 4 3 6
base yv 3 3 6 5 4 base fail 3 [ 2 5 3 4 6 ] sf 0 3 0 0 [ 2 5 3 4 6 ] base yv 3 0 2 5 6 base yv 3 5 6 0 2 base fail 3 [
0 5 2 6 ] base tpv 3 56 32 base tpv 3 24 0 base yv 3 1 3 2 4 base yv 3 2 4 1 3 base yv 3 1 3 2 6 base yv 3 2 6 1 3
base yv 3 1 4 2 6 base yv 3 2 6 1 4 base yv 3 1 4 3 6 base yv 3 3 6 1 4 base yv 3 2 4 3 6 base yv 3 3 6 2 4 base fail
3 [ 1 2 3 4 6 ] base tpv 3 88 64 base yv 3 2 4 3 6 base yv 3 3 6 2 4 base fail 3 [ 2 3 4 6 ] base tpv 3 120 96 base yv
3 0 3 4 6 base yv 3 4 6 0 3 base fail 3 [ 0 4 3 6 ] base tpv 3 152 16 base tpv 3 152 128 base tpv 4 12 0 base yv 4 2 3
5 4 base yv 4 5 4 2 3 base yv 4 2 3 5 6 base yv 4 5 6 2 3 base yv 4 2 4 5 6 base yv 4 5 6 2 4 base yv 4 2 4 3 6 base
yv 4 3 6 2 4 base yv 4 5 4 3 6 base yv 4 3 6 5 4 base fail 4 [ 2 5 3 4 6 ] sf 0 4 0 0 [ 2 5 3 4 6 ] base yv 4 0 6 2 4
base yv 4 2 4 0 6 base fail 4 [ 0 2 6 4 ] base tpv 4 44 32 base yv 4 1 5 2 3 base yv 4 2 3 1 5 base yv 4 1 5 2 6 base
yv 4 2 6 1 5 base yv 4 1 3 2 6 base yv 4 2 6 1 3 base yv 4 1 3 5 6 base yv 4 5 6 1 3 base yv 4 2 3 5 6 base yv 4 5 6 2
3 base fail 4 [ 1 2 5 3 6 ] base yv 4 2 3 5 6 base yv 4 5 6 2 3 base fail 4 [ 2 5 3 6 ] base yv 4 0 3 2 4 base yv 4 2
4 0 3 base fail 4 [ 0 2 3 4 ] base tpv 4 140 128 base yv 5 1 5 2 3 base yv 5 2 3 1 5 base yv 5 1 5 2 4 base yv 5 2 4 1
5 base yv 5 1 5 2 6 base yv 5 2 6 1 5 base yv 5 1 3 2 4 base yv 5 2 4 1 3 base yv 5 1 3 2 6"

/-- Names, chunk 11. -/
noncomputable def namesALL11 : List W := prefix_terms% W V "
base yv 5 2 6 1 3 base yv 5 1 4 2 6 base yv 5 2 6 1 4 base yv 5 1 3 5 4 base yv 5 5 4 1 3 base yv 5 1 3 5 6 base yv 5
5 6 1 3 base yv 5 1 4 5 6 base yv 5 5 6 1 4 base yv 5 1 4 3 6 base yv 5 3 6 1 4 base yv 5 2 3 5 4 base yv 5 5 4 2 3
base yv 5 2 3 5 6 base yv 5 5 6 2 3 base yv 5 2 4 5 6 base yv 5 5 6 2 4 base yv 5 2 4 3 6 base yv 5 3 6 2 4 base yv 5
5 4 3 6 base yv 5 3 6 5 4 base fail 5 [ 1 2 5 3 4 6 ] base tpv 5 18 0 base yv 5 1 3 2 4 base yv 5 2 4 1 3 base yv 5 1
3 2 6 base yv 5 2 6 1 3 base yv 5 1 4 2 6 base yv 5 2 6 1 4 base yv 5 1 4 3 6 base yv 5 3 6 1 4 base yv 5 2 4 3 6 base
yv 5 3 6 2 4 base fail 5 [ 1 2 3 4 6 ] base yv 5 0 2 1 3 base yv 5 1 3 0 2 base yv 5 0 2 1 4 base yv 5 1 4 0 2 base yv
5 0 3 1 4 base yv 5 1 4 0 3 base yv 5 0 3 2 4 base yv 5 2 4 0 3 base yv 5 1 3 2 4 base yv 5 2 4 1 3 base fail 5 [ 0 1
2 3 4 ] base tpv 5 82 64 base yv 6 0 6 2 4 base yv 6 2 4 0 6 base fail 6 [ 0 2 6 4 ] base yv 6 0 6 1 4 base yv 6 1 4 0
6 base fail 6 [ 0 1 6 4 ] base yv 6 0 6 1 4 base yv 6 1 4 0 6 base yv 6 0 6 1 3 base yv 6 1 3 0 6 base yv 6 0 6 1 5
base yv 6 1 5 0 6 base yv 6 0 4 1 3 base yv 6 1 3 0 4 base yv 6 0 4 1 5 base yv 6 1 5 0 4 base yv 6 0 3 1 5 base yv 6
1 5 0 3 base yv 6 0 4 6 3 base yv 6 6 3 0 4 base yv 6 0 4 6 5 base yv 6 6 5 0 4 base yv 6 0 3 6 5 base yv 6 6 5 0 3
base yv 6 0 3 4 5 base yv 6 4 5 0 3 base yv 6 1 4 6 3 base yv 6 6 3 1 4 base yv 6 1 4 6 5 base yv 6 6 5 1 4 base yv 6
1 3 6 5 base yv 6 6 5 1 3 base yv 6 1 3 4 5 base yv 6 4 5 1 3 base yv 6 6 3 4 5 base yv 6 4 5 6 3 base fail 6 [ 0 1 6
4 3 5 ] base tpv 6 33 0 base tpv 6 41 8 base yv 6 0 6 1 3 base yv 6 1 3 0 6 base yv 6 0 6 1 4 base yv 6 1 4 0 6 base
yv 6 0 3 1 4 base yv 6 1 4 0 3 base yv 6 0 3 6 4 base yv 6 6 4 0 3 base yv 6 1 3 6 4 base yv 6 6 4 1 3 base fail 6 [ 0
1 6 3 4 ] base yv 6 0 6 1 3 base yv 6 1 3 0 6 base yv 6 0 6 1 5 base yv 6 1 5 0 6 base yv 6 0 3 1 5 base yv 6 1 5 0 3
base yv 6 0 3 6 5 base yv 6 6 5 0 3 base yv 6 1 3 6 5 base yv 6 6 5 1 3 base fail 6 [ 0 1 6 3 5 ] base tpv 6 289 256
base tpv 6 297 264 base yv 10 0 2 5 6 base yv 10 5 6 0 2 base fail 10 [ 0 5 2 6 ] base yv 10 0 2 1 5 base yv 10 1 5 0
2 base fail 10 [ 0 1 2 5 ] base tpv 10 34 0 base yv 10 0 2 1 5 base yv 10 1 5 0 2 base yv 10 0 2 1 3 base yv 10 1 3 0
2 base yv 10 0 2 1 4 base yv 10 1 4 0 2 base yv 10 0 5 1 3 base yv 10 1 3 0 5 base yv 10 0 5 1 4 base yv 10 1 4 0 5
base yv 10 0 3 1 4 base yv 10 1 4 0 3 base yv 10 0 5 2 3 base yv 10 2 3 0 5 base yv 10 0 5 2 4 base yv 10 2 4 0 5 base
yv 10 0 3 2 4 base yv 10 2 4 0 3 base yv 10 0 3 5 4 base yv 10 5 4 0 3 base yv 10 1 5 2 3 base yv 10 2 3 1 5 base yv
10 1 5 2 4 base yv 10 2 4 1 5 base yv 10 1 3 2 4 base yv 10 2 4 1 3 base yv 10 1 3 5 4 base yv 10 5 4 1 3 base yv 10 2
3 5 4 base yv 10 5 4 2 3 base fail 10 [ 0 1 2 5 3 4 ] base tpv 10 42 8 base yv 10 0 2 1 3 base yv 10 1 3 0 2 base yv
10 0 2 1 5 base yv 10 1 5 0 2 base yv 10 0 3 1 5 base yv 10 1 5 0 3 base yv 10 0 3 2 5 base yv 10 2 5 0 3 base yv 10 1
3 2 5 base yv 10 2 5 1 3 base fail 10 [ 0 1 2 3 5 ] base tpv 10 98 64 base yv 11 0 6 1 3 base yv 11 1 3 0 6 base yv 11
0 6 1 5 base yv 11 1 5 0 6 base yv 11 0 3 1 5 base yv 11 1 5 0 3 base yv 11 0 3 6 5 base yv 11 6 5 0 3 base yv 11 1 3
6 5 base yv 11 6 5 1 3 base fail 11 [ 0 1 6 3 5 ] base tpv 11 192 0 base yv 11 0 3 5 6 base yv 11 5 6 0 3 base fail 11
[ 0 5 3 6 ] base tpv 11 194 0 base tpv 11 194 192 base yv 11 0 2 5 6 base yv 11 5 6 0 2 base fail 11 [ 0 5 2 6 ] base
yv 11 0 6 4 2 base yv 11 4 2 0 6 base yv 11 0 6 4 5 base yv 11 4 5 0 6 base yv 11 0 2 4 5 base yv 11 4 5 0 2 base yv
11 0 2 6 5 base yv 11 6 5 0 2 base yv 11 4 2 6 5 base yv 11 6 5 4 2 base fail 11 [ 0 4 6 2 5 ] sf 0 11 0 0 [ 0 4 6 2 5
] base tpv 11 208 192 base tpv 11 208 0 base yv 13 0 6 4 3 base yv 13 4 3 0 6 base yv 13 0 6 4 5 base yv 13 4 5 0 6
base yv 13 0 3 4 5 base yv 13 4 5 0 3"

/-- Names, chunk 12. -/
noncomputable def namesALL12 : List W := prefix_terms% W V "
base yv 13 0 3 6 5 base yv 13 6 5 0 3 base yv 13 4 3 6 5 base yv 13 6 5 4 3 base fail 13 [ 0 4 6 3 5 ] base yv 13 0 3
5 4 base yv 13 5 4 0 3 base yv 13 0 3 5 6 base yv 13 5 6 0 3 base yv 13 0 4 5 6 base yv 13 5 6 0 4 base yv 13 0 4 3 6
base yv 13 3 6 0 4 base yv 13 5 4 3 6 base yv 13 3 6 5 4 base fail 13 [ 0 5 3 4 6 ] base yv 13 0 3 4 5 base yv 13 4 5
0 3 base fail 13 [ 0 4 3 5 ] base yv 13 0 3 2 4 base yv 13 2 4 0 3 base fail 13 [ 0 2 3 4 ] base tpv 13 324 256 base
tpv 13 84 16 base tpv 13 68 0 base yv 14 0 6 1 3 base yv 14 1 3 0 6 base yv 14 0 6 1 5 base yv 14 1 5 0 6 base yv 14 0
3 1 5 base yv 14 1 5 0 3 base yv 14 0 3 6 5 base yv 14 6 5 0 3 base yv 14 1 3 6 5 base yv 14 6 5 1 3 base fail 14 [ 0
1 6 3 5 ] base tpv 14 160 0 sf 0 14 0 0 [ 0 1 6 3 5 ] base yv 14 0 2 1 3 base yv 14 1 3 0 2 base yv 14 0 2 1 5 base yv
14 1 5 0 2 base yv 14 0 3 1 5 base yv 14 1 5 0 3 base yv 14 0 3 2 5 base yv 14 2 5 0 3 base yv 14 1 3 2 5 base yv 14 2
5 1 3 base fail 14 [ 0 1 2 3 5 ] base yv 14 0 6 1 3 base yv 14 1 3 0 6 base yv 14 0 6 1 4 base yv 14 1 4 0 6 base yv
14 0 3 1 4 base yv 14 1 4 0 3 base yv 14 0 3 6 4 base yv 14 6 4 0 3 base yv 14 1 3 6 4 base yv 14 6 4 1 3 base fail 14
[ 0 1 6 3 4 ] base tpv 14 168 160 base yv 14 0 2 1 3 base yv 14 1 3 0 2 base yv 14 0 2 1 4 base yv 14 1 4 0 2 base yv
14 0 3 1 4 base yv 14 1 4 0 3 base yv 14 0 3 2 4 base yv 14 2 4 0 3 base yv 14 1 3 2 4 base yv 14 2 4 1 3 base fail 14
[ 0 1 2 3 4 ] base yv 15 2 3 5 6 base yv 15 5 6 2 3 base fail 15 [ 2 5 3 6 ] base tpv 15 264 0 base tpv 15 265 264
base yv 15 0 1 2 6 base yv 15 2 6 0 1 base yv 15 0 1 2 4 base yv 15 2 4 0 1 base yv 15 0 6 2 4 base yv 15 2 4 0 6 base
yv 15 0 6 1 4 base yv 15 1 4 0 6 base yv 15 2 6 1 4 base yv 15 1 4 2 6 base fail 15 [ 0 2 1 6 4 ] base tpv 16 72 0
base yv 16 0 2 5 6 base yv 16 5 6 0 2 base fail 16 [ 0 5 2 6 ] base yv 16 0 2 5 1 base yv 16 5 1 0 2 base yv 16 0 2 5
6 base yv 16 5 6 0 2 base yv 16 0 1 5 6 base yv 16 5 6 0 1 base yv 16 0 1 2 6 base yv 16 2 6 0 1 base yv 16 5 1 2 6
base yv 16 2 6 5 1 base fail 16 [ 0 5 2 1 6 ] base tpv 16 104 32 base tpv 16 74 72 base yv 17 0 6 4 2 base yv 17 4 2 0
6 base yv 17 0 6 4 5 base yv 17 4 5 0 6 base yv 17 0 2 4 5 base yv 17 4 5 0 2 base yv 17 0 2 6 5 base yv 17 6 5 0 2
base yv 17 4 2 6 5 base yv 17 6 5 4 2 base fail 17 [ 0 4 6 2 5 ] base tpv 17 384 0 sf 0 17 0 0 [ 0 4 6 2 5 ] base yv
17 0 6 2 4 base yv 17 2 4 0 6 base fail 17 [ 0 2 6 4 ] base tpv 17 388 384 base yv 17 0 3 2 4 base yv 17 2 4 0 3 base
fail 17 [ 0 2 3 4 ] base yv 17 0 2 1 6 base yv 17 1 6 0 2 base yv 17 0 2 1 4 base yv 17 1 4 0 2 base yv 17 0 6 1 4
base yv 17 1 4 0 6 base yv 17 0 6 2 4 base yv 17 2 4 0 6 base yv 17 1 6 2 4 base yv 17 2 4 1 6 base fail 17 [ 0 1 2 6
4 ] base yv 17 0 2 1 3 base yv 17 1 3 0 2 base yv 17 0 2 1 4 base yv 17 1 4 0 2 base yv 17 0 3 1 4 base yv 17 1 4 0 3
base yv 17 0 3 2 4 base yv 17 2 4 0 3 base yv 17 1 3 2 4 base yv 17 2 4 1 3 base fail 17 [ 0 1 2 3 4 ] base tpv 17 385
384 base tpv 17 385 0 base yv 19 0 3 5 6 base yv 19 5 6 0 3 base fail 19 [ 0 5 3 6 ] base tpv 19 272 0 base tpv 19 276
272 base tpv 19 336 64 base yv 19 0 3 4 2 base yv 19 4 2 0 3 base yv 19 0 3 4 5 base yv 19 4 5 0 3 base yv 19 0 2 4 5
base yv 19 4 5 0 2 base yv 19 0 2 3 5 base yv 19 3 5 0 2 base yv 19 4 2 3 5 base yv 19 3 5 4 2 base fail 19 [ 0 4 3 2
5 ] base yv 21 0 6 1 4 base yv 21 1 4 0 6 base fail 21 [ 0 1 6 4 ] base yv 21 0 6 2 4 base yv 21 2 4 0 6 base fail 21
[ 0 2 6 4 ] base tpv 21 9 0 base tpv 21 41 8 base tpv 21 9 8 base yv 23 0 3 2 4 base yv 23 2 4 0 3 base fail 23 [ 0 2
3 4 ] base tpv 23 65 64 base yv 24 0 6 2 4 base yv 24 2 4 0 6 base fail 24 [ 0 2 6 4 ] base tpv 24 385 384 base tpv 24
129 128 base tpv 24 131 128 base yv 27 0 2 1 3 base yv 27 1 3 0 2 base yv 27 0 2 1 4 base yv 27 1 4 0 2 base yv 27 0 3
1 4 base yv 27 1 4 0 3 base yv 27 0 3 2 4 base yv 27 2 4 0 3 base yv 27 1 3 2 4 base yv 27 2 4 1 3 base fail 27 [ 0 1
2 3 4 ] base yv 27 0 2 1 5 base yv 27 1 5 0 2 base fail 27 [ 0 1 2 5 ] base yv 27 0 2 5 6"

/-- Names, chunk 13. -/
noncomputable def namesALL13 : List W := prefix_terms% W V "
base yv 27 5 6 0 2 base fail 27 [ 0 5 2 6 ] base tpv 27 10 8 base tpv 27 74 72 base tpv 27 106 72 base tpv 27 10 0
base tpv 27 42 8 base yv 29 0 2 5 6 base yv 29 5 6 0 2 base fail 29 [ 0 5 2 6 ] base tpv 29 130 128 base tpv 29 130 0
base yv 29 0 3 5 6 base yv 29 5 6 0 3 base fail 29 [ 0 5 3 6 ] base tpv 29 194 192 base yv 30 0 3 5 6 base yv 30 5 6 0
3 base fail 30 [ 0 5 3 6 ] base tpv 30 258 256 sf 0 30 0 0 [ 1 2 5 3 4 6 ] base tpv 30 259 256 base yv 31 0 3 4 5 base
yv 31 4 5 0 3 base fail 31 [ 0 4 3 5 ] base tpv 31 20 0 base yv 33 0 3 2 4 base yv 33 2 4 0 3 base fail 33 [ 0 2 3 4 ]
base tpv 33 132 128 base tpv 33 132 0 base yv 33 0 6 2 4 base yv 33 2 4 0 6 base fail 33 [ 0 2 6 4 ] base tpv 33 388
384 base tpv 33 148 16 base yv 36 0 2 1 3 base yv 36 1 3 0 2 base yv 36 0 2 1 4 base yv 36 1 4 0 2 base yv 36 0 3 1 4
base yv 36 1 4 0 3 base yv 36 0 3 2 4 base yv 36 2 4 0 3 base yv 36 1 3 2 4 base yv 36 2 4 1 3 base fail 36 [ 0 1 2 3
4 ] sf 0 36 0 0 [ 0 1 2 3 4 ] base tpv 36 136 128 base yv 36 0 3 5 6 base yv 36 5 6 0 3 base fail 36 [ 0 5 3 6 ] base
yv 36 0 6 1 3 base yv 36 1 3 0 6 base yv 36 0 6 1 5 base yv 36 1 5 0 6 base yv 36 0 3 1 5 base yv 36 1 5 0 3 base yv
36 0 3 6 5 base yv 36 6 5 0 3 base yv 36 1 3 6 5 base yv 36 6 5 1 3 base fail 36 [ 0 1 6 3 5 ] base tpv 36 168 160
base tpv 36 138 8 base tpv 39 145 144 base tpv 39 144 0 base yv 39 0 2 5 6 base yv 39 5 6 0 2 base fail 39 [ 0 5 2 6 ]
base tpv 39 148 144 base yv 39 0 3 5 6 base yv 39 5 6 0 3 base fail 39 [ 0 5 3 6 ] base tpv 39 208 192 base tpv 39 144
128 base tpv 39 152 128 base yv 40 0 2 1 3 base yv 40 1 3 0 2 base yv 40 0 2 1 4 base yv 40 1 4 0 2 base yv 40 0 3 1 4
base yv 40 1 4 0 3 base yv 40 0 3 2 4 base yv 40 2 4 0 3 base yv 40 1 3 2 4 base yv 40 2 4 1 3 base fail 40 [ 0 1 2 3
4 ] base tpv 40 104 32 base yv 42 0 3 2 4 base yv 42 2 4 0 3 base fail 42 [ 0 2 3 4 ] base tpv 42 320 256 base yv 42 0
2 1 3 base yv 42 1 3 0 2 base yv 42 0 2 1 4 base yv 42 1 4 0 2 base yv 42 0 3 1 4 base yv 42 1 4 0 3 base yv 42 0 3 2
4 base yv 42 2 4 0 3 base yv 42 1 3 2 4 base yv 42 2 4 1 3 base fail 42 [ 0 1 2 3 4 ] base tpv 42 321 64 base yv 42 0
3 5 6 base yv 42 5 6 0 3 base fail 42 [ 0 5 3 6 ] base yv 42 0 6 1 3 base yv 42 1 3 0 6 base yv 42 0 6 1 5 base yv 42
1 5 0 6 base yv 42 0 3 1 5 base yv 42 1 5 0 3 base yv 42 0 3 6 5 base yv 42 6 5 0 3 base yv 42 1 3 6 5 base yv 42 6 5
1 3 base fail 42 [ 0 1 6 3 5 ] base tpv 42 336 64 base tpv 42 322 64 ty 2 17 1 2 3 5 6 tfail 2 17 1 [ 2 5 3 6 ] ty 3 4
0 5 6 0 2 tfail 3 4 0 [ 0 5 2 6 ] ty 3 14 0 0 6 4 2 ty 3 14 0 0 6 4 5 ty 3 14 0 4 5 0 6 ty 3 14 0 0 2 4 5 ty 3 14 0 4
5 0 2 ty 3 14 0 6 5 0 2 ty 3 14 0 6 5 4 2 tfail 3 14 0 [ 0 4 6 2 5 ] ty 3 14 0 2 3 5 4 ty 3 14 0 5 4 2 3 ty 3 14 0 5 6
2 3 ty 3 14 0 5 6 2 4 ty 3 14 0 3 6 2 4 ty 3 14 0 5 4 3 6 ty 3 14 0 3 6 5 4 tfail 3 14 0 [ 2 5 3 4 6 ] ty 3 14 1 4 2 0
6 ty 3 14 1 0 6 4 5 ty 3 14 1 4 5 0 6 ty 3 14 1 0 2 4 5 ty 3 14 1 4 5 0 2 ty 3 14 1 0 2 6 5 ty 3 14 1 4 2 6 5 tfail 3
14 1 [ 0 4 6 2 5 ] ty 3 14 1 2 3 5 4 ty 3 14 1 5 4 2 3 ty 3 14 1 2 3 5 6 ty 3 14 1 2 4 5 6 ty 3 14 1 2 4 3 6 ty 3 14 1
5 4 3 6 ty 3 14 1 3 6 5 4 tfail 3 14 1 [ 2 5 3 4 6 ] wgate F base tq 19 35 F wgate T base gate F tp 19 35 F tq 19 35 T
ka 3 19 5 T ty 3 19 1 1 3 2 4 ty 3 19 1 2 4 1 3 ty 3 19 1 1 3 2 6 ty 3 19 1 2 6 1 3 ty 3 19 1 1 4 2 6 ty 3 19 1 1 4 3
6 ty 3 19 1 2 4 3 6 tfail 3 19 1 [ 1 2 3 4 6 ] ty 3 19 1 2 4 3 6 tfail 3 19 1 [ 2 3 4 6 ] ty 4 11 0 3 6 2 4 tfail 4 11
0 [ 2 3 4 6 ] ty 5 3 0 0 2 1 6 ty 5 3 0 1 6 0 2 ty 5 3 0 1 4 0 2 ty 5 3 0 1 4 0 6 ty 5 3 0 2 4 0 6 ty 5 3 0 1 6 2 4 ty
5 3 0 2 4 1 6 tfail 5 3 0 [ 0 1 2 6 4 ] ty 5 4 1 0 6 1 2 ty 5 4 1 1 2 0 6 ty 5 4 1 0 6 1 5 ty 5 4 1 0 2 1 5 ty 5 4 1 0
2 6 5 ty 5 4 1 1 2 6 5 ty 5 4 1 6 5 1 2 tfail 5 4 1 [ 0 1 6 2 5 ] ty 5 6 0 0 2 1 3 ty 5 6 0 0 2 1 4 ty 5 6 0 0 3 1 4
ty 5 6 0 1 4 0 3 ty 5 6 0 0 3 2 4 ty 5 6 0 2 4 0 3 ty 5 6 0 2 4 1 3 tfail 5 6 0 [ 0 1 2 3 4 ] sf 1 7 0 0 [ 0 1 6 3 5 ]
ty 7 1 0 2 4 0 3 tfail 7 1 0 [ 0 2 3 4 ] ty 7 17 0 0 6 1 3 ty 7 17 0 0 6 1 4 ty 7 17 0 1 4 0 6"

/-- Names, chunk 14. -/
noncomputable def namesALL14 : List W := prefix_terms% W V "
ty 7 17 0 0 3 1 4 ty 7 17 0 1 4 0 3 ty 7 17 0 6 4 0 3 ty 7 17 0 6 4 1 3 tfail 7 17 0 [ 0 1 6 3 4 ]"

/-- The name chunks of core ALL. -/
noncomputable def chunksALL : List (List W) := [namesALL0, namesALL1, namesALL2, namesALL3, namesALL4, namesALL5, namesALL6, namesALL7, namesALL8,
  namesALL9, namesALL10, namesALL11, namesALL12, namesALL13, namesALL14]

/-- Rows, chunk 0. -/
noncomputable def rowsALL0 : List Nat := nats% "
0x5000300000016 0x6000500020003000f00040002000300060019 0x8000300020003000f00040002000300060019
0x2000900020003000f00040002000300060019 0xd000b00000016 0xa000f00060003001000030004000300060019 0x15001300000016
0xe001500020000001000030006000300060019 0x10001300020000001000030006000300060019
0x12001100020000001000030006000300060019 0x14000f00020000001000030006000300060019
0x18000300060000000f00040008000300060019 0x4001700060000000f00040008000300060019
0x2001900060000000f00040008000300060019 0x16000700050000000800030002000000060009
0x12000d00040000000600040003000000060009 0x1d001b00000016 0x21001f00000016 0x25002300000016 0x29002700000016
0x28002200060003000300020001000000060009 0x2e002a00060004000300020001000000060009 0x33003100000016 0x3f003d00000016
0x4f004d00000016 0x2804f700000015 0x1f804f900000015 0x4f604f804fa00000015 0x3604fd00000015 0x1fe04ff00000015
0x4fc04fe050000000015 0x1ea0495000400030002000000030005000e 0x1ea04de000400030002000000030005000e
0x4ee01e80003000f00040003000000030005000e 0x1ea000204ef000f00040003000000030005000e 0x1fd0011050200000015
0x503050500000015 0x50604f00012000f0003000000030005000e 0x208050900000015 0xe050b00000015 0x508050a050c00000015
0x20e050f00000015 0xe051100000015 0x50e0510051200000015 0x4ea051500000015 0xe051700000015 0x5140516051800000015
0x1ed0003051a00000015 0x51b051d00000015 0x1ed0005051e00000015 0x8ca08cc08ce00000015 0x295001308d000000015
0x8d108d300000015 0x28408d500000015 0x5c008d700000015 0x8d408d608d800000015 0x8dd028308da00000015 0x8db08df00000015
0x8d907d90224000e000b00050004000b0005000e 0x7d9022408de000e000b00050004000b0005000e 0x9008e100000015 0x28a08e300000015
0x8e008e208e400000015 0x8e508b5088907180010000e000a0004000b0005000e 0x29208e700000015 0x6208e900000015
0x8e608e808ea00000015 0x709029108ec00000015 0x8ed08ef00000015 0x8eb0018022608ee00130011000b0004000b0005000e
0x891032e08f000000015 0x8f108f300000015 0x59008f500000015 0x28808f700000015 0x8f408f608f800000015 0x4a20c2900000015
0x2020c2b00000015 0xc280c2a0c2c00000015 0x20c0c2f00000015 0x20e0c3100000015 0xc2e0c300c3200000015
0x1f504970c3400000015 0xc350c3700000015 0xc330c380c3600010013000a0003000200030006001f 0x4ea0c3b00000015
0x49a0c3d00000015 0xc3a0c3c0c3e00000015 0x4e504a10c4000000015 0xc410c4300000015
0xc3f0c440c4200010014000c0003000200030006001f 0x4940c4d00000015 0x22c0c4f00000015 0xc4c0c4e0c5000000015
0x22f04df0c5200000015 0xc530c5500000015 0x1e00c5900000015 0x1de0c5b00000015 0xc580c5a0c5c00000015
0x22f04af0c5e00000015 0xc5f0c6100000015 0x50710570005000100040002000300050010 0x1f310590006000200050001000300050010
0x4ed105b0005000100060002000300050010 0x1f9105d0004000200030001000300050010 0x4e9105f0003000100040002000300050010
0x1f910610006000200030001000300050010 0x1f510630003000100060002000300050010 0x20f10650006000200040001000300050010
0x1f510670004000100060002000300050010 0x20710690004000500030001000300050010 0x4e9106b0003000100040005000300050010
0x207106d0006000500030001000300050010 0x1f5106f0003000100060005000300050010 0x20f10710006000500040001000300050010
0x1f510730004000100060005000300050010 0x20f10750006000300040001000300050010 0x1f510770004000100060003000300050010
0x20710790004000500030002000300050010 0x4e5107b0003000200040005000300050010 0x207107d0006000500030002000300050010
0x201107f0003000200060005000300050010 0x20f10810006000500040002000300050010 0x20110830004000200060005000300050010
0x20f10850006000300040002000300050010 0x1f910870004000200060003000300050010 0x28f13e30004000200030001001100050010
0x29113e50003000100040002001100050010 0x9ab13e50003000100040002001100050010
0x13e413e213e013de13dc13da13d813d613d413d213e700000011 0x13ba13ab002300290180004c001100030012
0x13b213e9002300280026018101cc001100030012 0x13e613e90023002800260181004d001100030012
0x13ba13eb0023002800260181004c001100030012 0x13d013ab00230027018001cd001100030012
0x13e613ab002300270180004d001100030012 0x23d13ed0006000500030000001300050010 0x9bb13ed0006000500030000001300050010
0x79513ef0003000000060005001300050010 0x13ee13ec13f100000011 0x13f013f30055002d002f01100118001300030012
0x13f013f50055002c002a002f01140118001300030012 0x13f013f700540052002d002f01500118001300030012
0x9a713f90002000400030000001300050010 0x29513fb0003000000020004001300050010 0x9a713fd0005000400030000001300050010
0x23b13ff0003000000050004001300050010 0x93d14010005000400020000001300050010 0x23b14030002000000050004001300050010
0x29514050005000300020000001300050010 0x23b14070002000000050003001300050010"

/-- Rows, chunk 1. -/
noncomputable def rowsALL1 : List Nat := nats% "
0x55005300000016 0x59005700000016 0x61005f00000016 0x65006300000016 0x69006700000016 0x6d006b00000016
0x6e0018006900050000000800020001000000060009 0x700016006700050000000800020001000000060009
0x180066007100050000000800020001000000060009 0x70006c00060000000800020001000000060009
0x32001a00030002000400030001000000060009 0x75007300000016 0x74004c00050002000400020001000000060009 0x79007700000016
0x7d007b00000016 0x85008300000016 0x89008700000016 0x91008f00000016 0x99009700000016
0x140096009500040000000600040001000000060009 0x140092009900040000000600040001000000060009
0x120094009700040000000600040001000000060009 0x94009a009600020000000600040001000000060009
0x18002e006a00050000000800040001000000060009 0x9f009d00000016 0x51f052100000015 0x1f90003052200000015
0x523052500000015 0x1f90005052600000015 0x527052900000015 0x4052b00000015 0x1fc052d00000015 0x52a052c052e00000015
0x1fc053100000015 0x2053300000015 0x1ff0003053200000015 0x533053500000015 0x5300532053400000015 0x2010003053600000015
0x537053900000015 0x20e053b00000015 0x4053d00000015 0x53a053c053e00000015 0x102054100000015 0x1fe054300000015
0x5400542054400000015 0x1fe054700000015 0x3a054900000015 0x5460548054a00000015
0x1f801ea01b4000b00040003000100030005000e 0x8f908a9022408f2000f000e000c0004000b0005000e
0x28e0284027a024d0011000e000a0005000b0005000e 0x89a02900284024d00140011000e0005000b0005000e 0x283009f08fa00000015
0x8fb08fd00000015 0x28608ff00000015 0x52090100000015 0x8fe0900090200000015 0x2890089090400000015 0x905090700000015
0x28e090900000015 0x88090b00000015 0x908090a090c00000015 0x63d090e028d00010010000400010015000b0006000f
0x24c091001f903e70005000300010016000b0006000f 0x19e0914024d03e7000500000000001b000b0006000f
0x19e0296077603e7000500000000001d000b0006000f 0x8af029600010011000b0001001d000b0006000f
0x284028e029900010011000e0001001d000b0006000f 0x24c091601f903e7000500030001001f000b0006000f
0x226029c047a00010004000100000021000b0006000f 0x1c0029a08970001000d000100000021000b0006000f
0x894029a01c30001000d000100000021000b0006000f 0x24028e029b00010011000b00010021000b0006000f
0x22402a004d403e70004000200000024000b0006000f 0xc5d0c620c6003e70012000e0004000200030006001f 0x23a0c6500000015
0x1de0c6700000015 0xc640c660c6800000015 0x22f04990c6a00000015 0xc6b0c6d00000015
0xc690c480c6c03e70013000e0004000200030006001f 0x94f04a70c6e00000015 0xc6f0c7100000015
0x1e00c720c7003e70012000e0012000200030006001f 0xc2d0c510c7503e7000e00020004000300030006001f
0xc2d0c760c5403e7000e00020004000300030006001f 0x1e801ea0c7800000015 0x2020c7b00000015 0x1ea0c7d00000015
0xc7a0c7c0c7e00000015 0xc7f0c80022f03e7000e00030004000300030006001f 0x1ea0c8300000015 0x22c0c8500000015
0xc820c840c8600000015 0xc870c88020103e7000e00040004000300030006001f 0x23d05eb0c8a00000015 0xc8b0c8d00000015
0x20e0c8f00000015 0x6340c9100000015 0x20f10890006000300040005000300050010 0x207108b0004000500060003000300050010
0x108a10881086108410821080107e107c107a10781076107410721070106e106c106a10681066106410621060105e105c105a10581056105410521050108d00000011
0x207108f0004000500030002000300050010 0x4ef10910003000200040005000300050010 0x20710930006000500030002000300050010
0x20110950003000200060005000300050010 0x50710970006000500040002000300050010 0x20110990004000200060005000300050010
0x4ef109b0006000300040002000300050010 0x1f9109d0004000200060003000300050010 0x4ef109f0006000300040005000300050010
0x20710a10004000500060003000300050010 0x10a0109e109c109a10981096109410921090108e10a300000011
0x4ed0507058a05860b9005ba10a503e70001000400000003000000000007002a 0x1ff10a70006000500020000000300050010
0x1ed10a90002000000060005000300050010 0x10a810a610ab00000011 0x10aa10ad006100150042004000380027000300030012
0x10a210af0061001500410018003f000300030012 0x10a410af00610015004100180000003f00000003000000060029
0x10aa10af00610015004100180027000300030012 0x1f910b10004000200030001000300050010 0x4e910b30003000100040002000300050010
0x1f910b50006000200030001000300050010 0x29514090005000300020004001300050010 0x9a7140b0002000400050003001300050010
0x140a1408140614041402140013fe13fc13fa13f8140d00000011 0x140c13f700540052002d002f01500048001300030012
0x605140f0004000100060000001500050010 0xa1f140f0004000100060000001500050010 0x3cd14110006000000040001001500050010
0x88b14110006000000040001001500050010 0x60714110006000000040001001500050010 0xa2114110006000000040001001500050010
0x1410140e141300000011 0x60514150004000200060000001500050010 0xa1f14150004000200060000001500050010
0x99314170006000000040002001500050010 0x14161414141900000011 0x1412141b00350081003f007d00090012001500030012
0x1418141d00350081003f007c007a00290033001500030012 0x1418141f00350081003f007b00090033001500030012
0x9b314210004000200030000001700050010 0x60914230003000000040002001700050010 0x14221420142500000011
0x1424142700ad0093003f009b0041004c001700030012 0x48314290004000200060000001800050010
0x21314290004000200060000001800050010 0x99714290004000200060000001800050010"

/-- Rows, chunk 2. -/
noncomputable def rowsALL2 : List Nat := nats% "
0xa300a100000016 0x4e00a500000015 0xa200a700000015 0xa400a600a800000015 0x9e00af00000015 0x6a00b100000015
0xae00b000b200000015 0x5000b300b700060001000800060001000000060009 0x600b900000015 0x7c00bb00000015
0xb800ba00bc00000015 0x3600bf00000015 0x8e00c100000015 0xbe00c000c200000015 0x91003500c400000015 0xc500c700000015
0xc300bd004500040003000500030002000000060009 0x4600bd00c600040003000500030002000000060009
0x3e001400040000000600030002000000060009 0x3e009800060000000600030002000000060009
0x64007e00030000000700030002000000060009 0x680036000800040003000400030002000000060009
0x360008006900040003000400030002000000060009 0x720094001300040000000600040002000000060009
0xd200cc003300060000000700040002000000060009 0x20e04ee006601b70013000f0003000100030005000e 0x1f8054d00000015
0x22054f00000015 0x1fb0023054e00000015 0x54f055100000015 0x54c054e055000000015 0x8055300000015 0x20c055300000015
0x6055500000015 0x20e055500000015 0x5520554055600000015 0x24055900000015 0x22055b00000015 0x558055a055c00000015
0x560055f00000015 0x208056300000015 0x55e0562056400000015 0x1fc01fa01b401f1000d000b0006000100030005000e
0x1fc01f201b401f9000d000b0006000100030005000e 0x1fa056700000015 0x66056900000015 0x5660568056a00000015
0x20a056b01b404f10011000f000b000100030005000e 0x1f6056d00000015 0x1e056f00000015
0x5dd06e302a103e70004000300000024000b0006000f 0x282029e00210001000e000b00010024000b0006000f
0x29002a000010011000b00010024000b0006000f 0x8bb091807f50001000e000600010025000b0006000f
0x72091a08c803e7000d000b00010026000b0006000f 0x8c5091a007503e7000d000b00010026000b0006000f
0x1fa07cd02a500010005000300000027000b0006000f 0x1f802a407cc00010005000300000027000b0006000f
0x24c029402a300010013000500000027000b0006000f 0x29202a2024d00010013000500000027000b0006000f
0x8cf02a500010011000b00010027000b0006000f 0x28402a2029100010011000e00010027000b0006000f
0x27c091c08fc03e7000e000a00000028000b0006000f 0x880896091f0001000d000b0000002a000b0006000f
0x9030292091f00010013000f0001002a000b0006000f 0x9030920029500010013000f0001002a000b0006000f
0x92409220891000600030002000c0004000d 0x86e07f2039504e5000a000600030000000c0005000e
0x22801fe092d000500040000000d0004000d 0x8680930092f000600020001000d0004000d
0x86801fe0371022b000a000400030000000d0005000e 0x932052f0229000f000400030000000d0005000e
0x22805350933000f000400030000000d0005000e 0x2a6065301ff0010000400030000000d0005000e
0x65501fe02a70010000400030000000d0005000e 0xc8e0c900c9200000015 0xc930c940c8c03e7001300070004000300030006001f
0x23d01f90c9800000015 0xc990c9b00000015 0x20e0c9d00000015 0x2260c9f00000015 0xc9c0c9e0ca000000015
0xca10c560c9a03e70013000b0004000300030006001f 0x22c0ca300000015 0x4e40ca500000015 0xca20ca40ca600000015
0x63702010ca800000015 0xca90cab00000015 0xca70cac0caa03e7000e000c0004000300030006001f 0x22b02010cae00000015
0xcaf0cb100000015 0xc0d0c460cb003e7000e000d0004000300030006001f 0x2020cb300000015 0x2320cb500000015
0xcb20cb40cb600000015 0x22f02070cb800000015 0xcb90cbb00000015 0xcb70cbc0cba03e70010000e0004000300030006001f
0x2020cbf00000015 0x23c0cc100000015 0x1f510b70003000100060002000300050010 0x20f10b90006000200040001000300050010
0x1f510bb0004000100060002000300050010 0x20f10bd0006000300040001000300050010 0x1f510bf0004000100060003000300050010
0x20f10c10006000300040002000300050010 0x1f910c30004000200060003000300050010
0x10c210c010be10bc10ba10b810b610b410b210b010c500000011 0x108c10c700610014001200430058001f000300030012
0x20f10c90006000300040002000300050010 0x20110cb0004000200060003000300050010 0x10ca10c810cd00000011
0x108c10cf006100140012004200400078001f000300030012 0x10a210c700610014001200410058003f000300030012
0x10c410af0061001300430018005f000300030012 0x10c410ad00610013004200400038005f000300030012
0x10cc10af0061001300410018007f000300030012 0x20b10d10006000400030000000300050010 0x10d30003000000060004000300050010
0x10d210d010d500000011 0x10d410d70060005e00130041009800ef000300030012 0x10cc10d90060005e001300410098007f000300030012
0x23110dd0004000500030002000400050010 0x23310df0003000200040005000400050010 0x23910e10006000500030002000400050010
0xa2314290004000200060000001800050010 0x485142b0006000000040002001800050010 0x995142b0006000000040002001800050010
0x211142b0006000000040002001800050010 0x142a1428142d00000011 0x142c142f0028002600cd00810059018101cc001800030012
0x1431002700d100810059008101dc001800030012 0x1433002700d1008100580056008301dc001800030012
0x142c1431002700cd00810059008101cc001800030012 0x83314350003000100020000001b00050010
0x3d314370002000000030001001b00050010 0x60d14390004000100020000001b00050010 0x3d3143b0002000000040001001b00050010
0x60d143d0004000100030000001b00050010 0x3d3143f0003000000040001001b00050010 0x60d14410004000200030000001b00050010
0x48714430003000000040002001b00050010 0x85914450004000200030001001b00050010 0x83314470003000100040002001b00050010
0x1446144414421440143e143c143a143814361434144900000011 0x3d5144b0005000100020000001b00050010
0x94b144d0002000000050001001b00050010 0x144c144a144f00000011 0x99914510006000500020000001b00050010
0x73914530002000000060005001b00050010"

/-- Rows, chunk 3. -/
noncomputable def rowsALL3 : List Nat := nats% "
0xd40086006900050002000800050002000000060009 0xd400a000060002000800050002000000060009
0xac006600a100020001000800060002000000060009 0x7e00d700000015 0xda00d900000015 0xd600d800dc00000015
0xdd0020007b00030000000700050003000000060009 0x7b006100de00000015 0xdf00e100000015
0x80002000030002000700050003000000060009 0x20007f00030002000700050003000000060009
0x3e008100020000000700060003000000060009 0x80002800060003000700060003000000060009
0x28007f00060003000700060003000000060009 0x81006900e200000015 0xe300e500000015 0x7e00e700000015 0x6600e900000015
0xe600e800ea00000015 0x34002800e400020000000800070003000000060009 0x3400eb002700020000000800070003000000060009
0x2800eb003700020000000800070003000000060009 0xa200ed00000015 0x7e00ef00000015 0xec00ee00f000000015
0x56c056e057000000015 0x20057300000015 0x1e057500000015 0x5720574057600000015 0x202057900000015 0x78057b00000015
0x578057a057c00000015 0x76057f00000015 0x202058100000015 0x57e0580058200000015 0x2070021058400000015 0x585058700000015
0x5070021058800000015 0x589058b00000015 0x1eb0061058c00000015 0x58d058f00000015
0x20801f80062058e0011000b0004000300030005000e 0x20e0208001601eb001300110004000300030005000e 0x42059300000015
0x1ee059500000015 0x5920594059600000015 0x1ec059900000015 0x5e059b00000015 0x598059a059c00000015 0x20a059f00000015
0x65301fc02a90010000400030000000d0005000e 0x9340501036507fd000f000600030000000d0005000e
0x868054503710935000f000a00030000000d0005000e 0x87d054b039b02a90010000a00030000000d0005000e 0x933000f093800000015
0x939093b00000015 0x2a601fc093a0010000f00030000000d0005000e 0x92c093401ff0012000f00030000000d0005000e
0x93606fb01fe0021000e000d00040003000d0005000e 0x86807b501fe0937000e000a00050003000d0005000e
0x93007fc0228008f000e000d00060004000d0005000e 0x2a6093f00000015 0x62094100000015 0x93e0940094200000015
0x2a6001e022809310010000e000d0004000d0005000e 0x2ad0089094400000015 0x945094700000015
0x84801a201df000300010000000e0004000d 0x84a01a20201000400010000000e0004000d 0x22c01a4085d000500010000000e0004000d
0x85e01a4022f000500010000000e0004000d 0x22c094e0201000500040000000e0004000d 0x22c02020951000500040000000e0004000d
0x95202020253000600040000000e0004000d 0x2b40848027f000600030001000e0004000d 0xcbe0cc00cc200000015
0x22f020d0cc400000015 0xcc50cc700000015 0xcc30c480cc603e70013000e0004000300030006001f 0x63105070cc800000015
0xcc90ccb00000015 0x1ea0ccc0cca03e7001200040012000300030006001f 0x5060ccf00000015 0x9500cd100000015
0xcce0cd00cd200000015 0xcd30c72020103e70012000e0012000300030006001f 0x9500cd500000015 0x6300cd700000015
0xcd40cd60cd800000015 0xcd90c62022f03e70012000e0012000400030006001f 0xc77049b0cda00000015 0xcdb0cdd00000015
0xce00cdf00000015 0x1de0ce300000015 0xcde0ce20ce400000015 0xce50ce60cdc000e000c000200020000000300060021
0xce60ce900000015 0xcac0ceb00000015 0xce80cea0cec00000015 0xc740cef00000015 0x23310e30003000200060005000400050010
0x22f10e50006000500040002000400050010 0x63110e70004000200060005000400050010 0x22f10e90006000300040002000400050010
0x23110eb0004000200060003000400050010 0x23310ed0006000300040005000400050010 0x23110ef0004000500060003000400050010
0x10ee10ec10ea10e810e610e410e210e010de10dc10f100000011
0x7100b9406a606aa0631063710f300010003000400000004000000000007002a 0x23b10f50004000200060000000400050010
0x1b910f70006000000040002000400050010 0x10f610f410f900000011 0x10f810fb001900650090008e002c0033000400030012
0x10f010db00190065008f000c003f000400030012 0x10f210db00190065008f000c0000003f00000004000000060029
0x10f810db00190065008f000c0033000400030012 0x22910fd0003000200050001000400050010 0x21d10ff0005000100030002000400050010
0x22911010006000200050001000400050010 0x21d11030005000100060002000400050010 0x23911050006000200030001000400050010
0x21d11070003000100060002000400050010 0x23911090006000500030001000400050010 0x62f110b0003000100060005000400050010
0x239110d0006000500030002000400050010 0x94b14530002000000060005001b00050010 0x14521450145500000011
0x1448145701010083003b0079000a01b2001b00030012 0x1454145b01010083003a003800780076006a01d8001b00030012
0x1454145901010083003a00380077004a01d8001b00030012 0x144e145d0101008300390079000a01fa001b00030012
0x1454145f01010083003900780076002a01d8001b00030012 0x145414570101008300390077000a01d8001b00030012
0x73f14610006000500020000001d00050010 0x26314610006000500020000001d00050010 0x2bb14610006000500020000001d00050010
0x73d14630002000000060005001d00050010 0x94d14630002000000060005001d00050010 0x26114630002000000060005001d00050010
0x2b914630002000000060005001d00050010 0x14621460146500000011 0x14641467001d0083005d005900820027001d00030012
0x73f146b0006000500030000001d00050010 0x263146b0006000500030000001d00050010 0x9cb146b0006000500030000001d00050010
0xa07146b0006000500030000001d00050010 0x261146d0003000000060005001d00050010 0xa09146d0003000000060005001d00050010
0x146c146a146f00000011 0x14641471001c001a0083005d005900c20027001d00030012"

/-- Rows, chunk 4. -/
noncomputable def rowsALL4 : List Nat := nats% "
0x2800f300000015 0x7a00f500000015 0xf200f400f600000015 0xf700f1003500020001000800070003000000060009
0x8a00d000020001000700040002000000060009 0xd0008d00020001000700040002000000060009
0xcc003200030002000700050004000000060009 0x2600d100060003000700050004000000060009 0x3200fb00000015 0x3c00fd00000015
0xfa00fc00fe00000015 0xc00ff009500030002000600040003000000060009 0x8e006400050000000700050002000000060009
0x2800aa006700020000000800070006000000060009 0xac008800030002000800060002000000060009
0x34002800ad00060003000800060003000000060009 0x3a001400040000000600030002000100060009
0xd2005c00020000000700040002000100060009 0xd2005b00020000000700040002000100060009
0xce005d00060001000700040002000100060009 0x5a00cb00060001000700040002000100060009
0x2a0016007100050000000800040002000100060009 0x2c0018006f00050000000800040002000100060009
0x9e003a0048007900030001000600050003000100060009 0x78010500000015 0x3205a100000015 0x59e05a005a200000015
0x7205a500000015 0x4ee05a700000015 0x5a405a605a800000015 0x7205ab00000015 0x20405ad00000015 0x5aa05ac05ae00000015
0x20c05b100000015 0x4005b300000015 0x5b005b205b400000015 0x20c04e204e80013000c0008000300030005000e
0x5b5020201f40013000e000a000300030005000e 0x5b701fd05b800000015 0x5b905bb00000015
0x20e05a9008801fd0013000f000d000300030005000e 0x51305af0052050400130010000d000300030005000e 0x44b020705bc00000015
0x5bd05bf00000015 0x519050d05be001400110010000300030005000e 0x9005c300000015 0x20205c500000015 0x5c205c405c600000015
0x1e805c900000015 0x1ea05cb00000015 0x2b40282000600030002000e0004000d 0x22c020001df0004000300020000000e0005000e
0x22e020201e10004000300020000000e0005000e 0x250022c01a402010005000400030000000e0005000e
0x2ae022c0538000f000400030000000e0005000e 0x2b2065b02010010000400030000000e0005000e
0x65b020202b10010000400030000000e0005000e 0x10095500000015 0x2b6095700000015 0x9540956095800000015
0x2b0093601a206740010000d00040000000e0005000e 0x1c095b00000015 0x2b0095d00000015 0x95a095c095e00000015
0x28208460807000b000700060000000e0005000e 0x2b4096300000015 0xca096500000015 0x9620964096600000015 0x7fe096900000015
0x1e096b00000015 0x968096a096c00000015 0x280096f00000015 0x1e097100000015 0x96e0970097200000015 0x20097500000015
0xae40cf100000015 0xcee0cf00cf200000015 0xce102bf0cf400000015 0xcf50cf700000015
0xcf30ced0cf600480000000e000c000200070001000300080021 0xcfa0cf900000015 0xae40cfd00000015 0xcf80cfc0cfe00000015
0xc4502bf0d0000000015 0xd010d0300000015 0xcac0d0500000015 0xce60d0700000015 0xd040d060d0800000015
0xd090cff0d02004800000014000e000c00070001000300080021 0xc460c960cbd000500030002000e000300050022
0xc460ce60c63000500040002000e000300050022 0xd0a0cac0c73000500040002000e000300050022
0xc480cad000600040002000e000300050022 0xc4a0ce7000600040002000e000300050022 0xcac0c49000600040002000e000300050022
0xcfa0c47000600050002000e000300050022 0xc460cfb000600050002000e000300050022 0xc480d0c0c73000600050004000e000300050022
0xd0e0c390006000400010013000300050022 0xccd0d110012000000040003000000050024 0x229110f0003000200060005000400050010
0x110e110c110a1108110611041102110010fe10fc111100000011 0x22f11130006000500030002000400050010
0x23911130006000500030002000400050010 0x22911150003000200060005000400050010 0x23311150003000200060005000400050010
0x11141112111700000011 0x23111190004000200030000000400050010 0x1b9111b0003000000040002000400050010
0x111a1118111d00000011 0x111010db001700650091000c011f000400030012 0x111010fb001700650090008e002c011f000400030012
0x111610db00170065008f000c013f000400030012 0x111c111f001700640062008f008c01b3000400030012
0x1116111f001700640062008f008c013f000400030012 0x24b11210003000200050001000500050010
0x25b11230005000100030002000500050010 0x24b11250004000200050001000500050010 0x75f11270005000100040002000500050010
0x24b11290006000200050001000500050010 0x761112b0005000100060002000500050010 0x24d112d0004000200030001000500050010
0x255112f0003000100040002000500050010 0x24d11310006000200030001000500050010 0x25d11330003000100060002000500050010
0x146e1469001b0083005d0059008200e7001d00030012 0x74114730006000500030000001e00050010
0x9cf14750003000000060005001e00050010 0x14741472147700000011 0x1476147900b50101006f006d010200e7001e00030012
0xbba0ba20bb40bb00bac0ba80bc00bc4147b03e7000500010000001e000000000007002a
0x147a147d00b501010071006c006a0103000001e00000001e000000060029 0x743147f0005000400030000001f00050010
0xa8d14810003000000050004001f00050010 0x74514810003000000050004001f00050010 0xa8f14810003000000050004001f00050010
0x1480147e148300000011 0x14821485002d0143007300c9001401f7001f00030012 0x1d714870004000200030000002100050010
0x61914870004000200030000002100050010 0x29b14870004000200030000002100050010 0xa9714870004000200030000002100050010
0x1d514890003000000040002002100050010 0x29d14890003000000040002002100050010 0x61714890003000000040002002100050010
0xa9914890003000000040002002100050010 0x14881486148b00000011 0x148a148d002501430065005d0084004c002100030012
0x148f002501430063005d00840040002100030012 0x1d714910004000200060000002100050010"

/-- Rows, chunk 5. -/
noncomputable def rowsALL5 : List Nat := nats% "
0x5e010700000015 0x1040106010800000015 0x770061010a00000015 0x10b010d00000015 0x84010f00000015 0x40011100000015
0x10e0110011200000015 0x830043011400000015 0x115011700000015 0x1130109002100040000000700050003000100060009
0x113001e010c00040000000700050003000100060009 0x109001e011600040000000700050003000100060009
0x1e008200060003000700050003000100060009 0x84011900000015 0x96011b00000015 0x118011a011c00000015
0x11d0038001d00060000000700060003000100060009 0x11d001a003b00060000000700060003000100060009
0x82001a00060003000700060003000100060009 0x84010300030000000800070003000100060009
0x100008300030000000800070003000100060009 0x98011f00000015 0x6a012100000015 0x11e0120012200000015
0x12300b4009b00060000000800060001000000060009 0x5c805ca05cc00000015 0x1fd006505ce00000015 0x5cf05d100000015
0x6205d300000015 0x1fe05d500000015 0x5d205d405d600000015 0x1f805d900000015 0x6205db00000015 0x5d805da05dc00000015
0x20805df00000015 0x6205e100000015 0x5de05e005e200000015 0x20e05e500000015 0x6205e700000015 0x5e405e605e800000015
0x208055d01fc01eb00110010000d000400030005000e 0x56505ea01ee02010011000e0007000500030005000e 0x20805ed00000015
0x9805ef00000015 0x5ec05ee05f000000015 0x5f1020601fa01ed00110010000b000500030005000e
0x4ec020a020201ed00140011000e000500030005000e 0xa205f300000015 0x20205f500000015 0x5f205f405f600000015
0x280097700000015 0x9740976097800000015 0x284020004c902b50011000b00030002000e0005000e
0x7a096d05c706d2000e000600040003000e0005000e 0x5b6097b00000015 0x2b0097d00000015 0x97a097c097e00000015
0x321098100000015 0x984098300000015 0x9800982098600000015 0x987097f0010020100140010000e0003000e0005000e
0x2b3008f098800000015 0x989098b00000015 0x2b0098d00000015 0xa2098f00000015 0x98c098e099000000015
0x2020992022f00010004000300010015000e0006000f 0x1c4099407ff00010006000100000018000e0006000f
0x806099401c700010006000100000018000e0006000f 0x22c099802010001000400030001001b000e0006000f
0x25202ba028103e7000a00050000001d000e0006000f 0x27e02ba025103e7000a00050000001d000e0006000f
0x284001c02bb0001000e000b0001001d000e0006000f 0x781099a01a503e7000500000000001e000e0006000f
0x2b4099c002300010011000e00010021000e0006000f 0xd1205070ccd01ea01e8000603e703e70012000400040003000200080024
0xc810d1500030000000e0003000000050024 0xc270d170003000000130003000000050024
0xd180c27020e020c0006000103e70003000400130003000200080024 0x24f01ed0d1a00000015 0xd1b0d1d00000015
0x1fa0d1e0d1c0001000b00050005000300040006001f 0x1fa0d2100000015 0x2520d2300000015 0xd200d220d2400000015
0x24f02010d2600000015 0xd270d2900000015 0xd250d2a0d280001000e000b0005000300040006001f 0x20c020e0d2c00000015
0xd1f0d2f00050000000b0004000000050024 0x80701f50d3000000015 0xd310d3300000015 0x21e0d3500000015 0x2800d3700000015
0xd340d360d3800000015 0x27c0d3b00000015 0x7fe0d3d00000015 0xd3a0d3c0d3e00000015 0x26e0d4700000015 0x2020d4900000015
0x24b11350006000200040001000500050010 0x76d11370004000100060002000500050010 0x25b11390004000500030001000500050010
0x255113b0003000100040005000500050010 0x25b113d0006000500030001000500050010 0x25d113f0003000100060005000500050010
0x75f11410006000500040001000500050010 0x76d11430004000100060005000500050010 0x25511450006000300040001000500050010
0x76d11470004000100060003000500050010 0x25b11490004000500030002000500050010 0x255114b0003000200040005000500050010
0x25b114d0006000500030002000500050010 0x251114f0003000200060005000500050010 0x75f11510006000500040002000500050010
0x25111530004000200060005000500050010 0x25511550006000300040002000500050010 0x24d11570004000200060003000500050010
0x25511590006000300040005000500050010 0x761115b0004000500060003000500050010
0x115a11581156115411521150114e114c114a11481146114411421140113e113c113a11381136113411321130112e112c112a11281126112411221120115d00000011
0x115c115f00990012001f000500030012 0x24b11610004000200030001000500050010 0x24f11630003000100040002000500050010
0x24b11650006000200030001000500050010 0x61914910004000200060000002100050010 0x99f14910004000200060000002100050010
0xa2914910004000200060000002100050010 0x1d514930006000000040002002100050010 0x99d14930006000000040002002100050010
0x61714930006000000040002002100050010 0x14921490149500000011 0x148a14970024002201430065005d0184004c002100030012
0x14941499002300d201420065005d009401cc002100030012 0x1494148f002301430065005d008401cc002100030012
0x83d149b0003000100020000002400050010 0x2a1149b0003000100020000002400050010 0x1b1149d0002000000030001002400050010
0x1e5149d0002000000030001002400050010 0x83d149f0004000100020000002400050010 0x92b149f0004000100020000002400050010
0x1b114a10002000000040001002400050010 0x61f14a10002000000040001002400050010 0x62114a30004000100030000002400050010
0x2c714a30004000100030000002400050010 0x1b114a50003000000040001002400050010 0x61f14a50003000000040001002400050010
0x62114a70004000200030000002400050010 0x2c714a70004000200030000002400050010 0x48d14a90003000000040002002400050010"

/-- Rows, chunk 6. -/
noncomputable def rowsALL6 : List Nat := nats% "
0x40006000040000000700050004000100060009 0x6c012500000015 0x1a012700000015 0x1240126012800000015 0xb70059012a00000015
0x12b012d00000015 0x1290050012c00010000000800070006000100060009 0x9e001a00b500060001000800070006000100060009
0x9e00b6001d00060001000800070006000100060009 0x1a00b6009d00060001000800070006000100060009
0x5200b400060003000800060004000100060009 0x8e004000db00030000000500040003000200060009 0x12e013100000015
0x1e013300000015 0x1300132013400000015 0x20013700000015 0x12e013900000015 0x1360138013a00000015
0x40013b008f00060002000500040003000200060009 0x8e0135004100060002000500040003000200060009 0xc013d00000015
0x8e013f00000015 0x13c013e014000000015 0x1410042004900050003000500040003000200060009
0x62005800d2006100010000000700040003000200060009 0x20a05f701f2020f00130011000e000600030005000e 0x9c05f900000015
0x20205fb00000015 0x5f805fa05fc00000015 0x20e020801f4020100130011000e000a00030005000e 0x5405ff00000015
0x208060100000015 0x5fe0600060200000015 0x1e806040001000400030001001500030006000f
0x1fc060801f903e7000d000b0001001700030006000f 0x4070210018d0001000100000000001800030006000f
0x1f0021001b50001000600010000001800030006000f 0x4fb0210020900010011000b0001001800030006000f
0x18c01ee060b03e7000500000000001b00030006000f 0x4f0060c010103e7000f00030001001b00030006000f
0x1f4060e01ed03e7000a00050000001d00030006000f 0x208020e06110001001300110001001e00030006000f
0x457061201ff0001000d00010000001f00030006000f 0x202061401f10001000e00060001002000030006000f
0x1ea061804480001000400010000002100030006000f 0x1fe061801b50001000d00010000002100030006000f
0x1ea061805d00001000d00040000002100030006000f 0x5d7061801e90001000d00040000002100030006000f
0x200061801f90001000e000b0001002100030006000f 0x5510618020b00010011000b0001002100030006000f
0x5c709a006d203e70004000300000023000e0006000f 0x973007809a30001000e000a00010023000e0006000f
0x979007609a10001000e000a00010023000e0006000f 0x1de02ae02bf0001000f000200000024000e0006000f
0x1e002b202bf03e70010000200000024000e0006000f 0x28402b602bd00010011000b00010024000e0006000f
0x28402be02b500010011000b00010024000e0006000f 0x28202c200330001000e000b00010027000e0006000f
0x4f0085602e5000400010000000f0004000d 0x93201ca0231000500020000000f0004000d 0x25609a404f1000600040000000f0004000d
0x25604ee09a7000600040000000f0004000d 0x25404f002e402310005000400030000000f0005000e
0x9ac04ee00110010000f00030000000f0005000e 0x9a804f0000f0010000f00030000000f0005000e
0x8a3027001c809ab0011000b00060001000f0005000e 0x932025604ee06ce000d000500040003000f0005000e 0x9ad005309ae00000015
0x9af09b100000015 0x93209b2028903e7000d000b00010017000f0006000f 0x4ee07c109b500010005000300000027000f0006000f
0x93209b609060001000d000b0000002a000f0006000f 0x23201ce02a700050002000000100004000d
0x23401cc02a900050002000000100004000d 0x2a801ce023500050002000000100004000d 0xd460d480d4a00000015
0x26d022f0d4c00000015 0xd4d0d4f00000015 0xd390d500d4e03e7000a0004000e000600050006001f 0x283026d0d5200000015
0xd530d5500000015 0x201019b0d5600000015 0xd570d5900000015 0xc010d400d5803e700030000000e000a00050006001f
0x22f019b0d5a00000015 0xd5b0d5d00000015 0xc070d420d5c03e700040000000e000a00050006001f 0x1be0d5f00000015
0x2020d6100000015 0xd5e0d600d6200000015 0x1f501c70d6400000015 0xd650d6700000015
0xd630d680d6603e700030001000e000a00050006001f 0xd4b0d440d3203e700060003000e000a00050006001f 0x2800d6b00000015
0x22c0d6d00000015 0xd6a0d6c0d6e00000015 0xd6f0d70022103e7000e0004000e000a00050006001f
0xd3f0d720d5403e7000b0006000e000a00050006001f 0xd740d410004000100000003000500050022
0x25d11670003000100060002000500050010 0x24b11690006000200040001000500050010 0x795116b0004000100060002000500050010
0x765116d0006000300040001000500050010 0x795116f0004000100060003000500050010 0x24f11710006000300040002000500050010
0x79511730004000200060003000500050010 0x11721170116e116c116a11681166116411621160117500000011
0x19511770003000100020000000500050010 0x24911770003000100020000000500050010 0x24f11770003000100020000000500050010
0x75d11790002000000030001000500050010 0x24d11790002000000030001000500050010 0x195117b0004000100020000000500050010
0x249117b0004000100020000000500050010 0x767117b0004000100020000000500050010 0x1ed117d0002000000040001000500050010
0x195117f0004000100030000000500050010 0x763117f0004000100030000000500050010 0x257117f0004000100030000000500050010
0x1ed11810003000000040001000500050010 0x24d11830004000200030000000500050010 0x25711830004000200030000000500050010
0x1ed11850003000000040002000500050010 0x24d11870004000200030001000500050010 0xae314ab0004000200030001002400050010
0x2c714ab0004000200030001002400050010 0x83d14ad0003000100040002002400050010 0x2a114ad0003000100040002002400050010
0x14ac14aa14a814a614a414a214a0149e149c149a14af00000011
0xbdc0be00bd80bd00be60bea14b103e70003000100000024000000000007002a 0x14ae14b300210061006500830081008801b2002400030012
0x7e914b50006000500030000002400050010 0x2cf14b50006000500030000002400050010 0x24114b70003000000060005002400050010
0x9d314b70003000000060005002400050010 0x14b614b414b900000011 0x1b314bb0003000100060000002400050010
0x88f14bd0006000000030001002400050010 0x2cf14bd0006000000030001002400050010 0x1b314bf0005000100060000002400050010
0xa3114c10006000000050001002400050010 0x1b314c30005000100030000002400050010 0x24114c50003000000050001002400050010
0x9d314c50003000000050001002400050010 0x7e914c70005000600030000002400050010 0x24114c90003000000050006002400050010
0x9d314c90003000000050006002400050010 0x88f14cb0005000600030001002400050010 0x2cf14cb0005000600030001002400050010"

/-- Rows, chunk 7. -/
noncomputable def rowsALL7 : List Nat := nats% "
0xd5001f014400000015 0x145014700000015 0x44008e014600060002000800050003000200060009
0x640024000800060003000700060003000200060009 0x890065014800000015 0x149014b00000015
0x220006014a00050002000800070003000200060009 0x6006400040003000700060003000200060009 0x12f0059014c00000015
0x14d014f00000015 0xc8015100000015 0x56015300000015 0x1500152015400000015 0xd2014e00010000000700050004000200060009
0xd2015500010000000700050004000200060009 0x142003200030002000700050004000200060009
0x3200d300030002000700050004000200060009 0x22014200060003000700050004000200060009 0xd2015700000015 0x86015900000015
0x1560158015a00000015 0x74015d00000015 0x22015f00000015 0x15c015e016000000015
0x161015b002d00050002000800070004000200060009 0x20a0616055000010011000b0001002100030006000f
0x571057d061b0001000e000a0001002300030006000f 0x5770583061d0001000e000a0001002300030006000f
0x206061e04df03e7001000020000002400030006000f 0x1f80208062100010011000b0001002400030006000f
0x1fa020a061f00010011000b0001002400030006000f 0x208061e01fb00010011000b0001002400030006000f
0x59706220001000500030000002500030006000f 0x59d02170001000500030000002700030006000f
0x59d02140001000500030000002700030006000f 0x5a3021401f900010011000b0001002700030006000f
0x2020208021700010011000e0001002700030006000f 0x200020a021500010011000e0001002700030006000f
0x2080214020100010011000e0001002700030006000f 0x1f605fd062703e7000e000a0000002800030006000f
0x5fd062401f503e7000e000a0000002800030006000f 0x20a0628020f0001001300110001002900030006000f
0x603020e062b0001001300110001002a00030006000f 0x603062c020d0001001300110001002a00030006000f
0x22801b800050002000000040004000d 0x21a01b8022f00060002000000040004000d 0x226021e063500030002000100040004000d
0x2280234022500050003000200040004000d 0x2280226023300050003000200040004000d 0x22a0224023500050003000200040004000d
0x9b8027402a700050002000100100004000d 0x9bc09ba09ad00060004000300100004000d 0x9a8023400090010000f0004000100100005000e
0x876085502740207000a00080006000300100005000e 0x9ba09ac020408510013000f0008000300100005000e 0x6f909bf09c200000015
0x9c309c500000015 0x9b8023402a70010000d0009000400100005000e 0x9c002a60731002d00130010000d000400100005000e
0x95f028a0876025b000e000b000a000500100005000e 0x2b3004b09c600000015 0x9c709c900000015
0x9ba09bc0991027500130011000e000600100005000e 0x258087609cb03e7000a00050000001d00100006000f
0x232094309d10001000d00040000002100100006000f 0x9c009d609b000010013000f0001002a00100006000f
0x27801a801d300020001000000110004000d 0x84c01a6020900040001000000110004000d 0x1e2028e01d300030002000000110004000d
0x208092201d100040002000000110004000d 0x20a092601d300040002000000110004000d 0x20a01d0092300040002000000110004000d
0x25c01d202b500060002000000110004000d 0x25c01e200060003000000110004000d 0x9da020a023900050004000000110004000d
0xd760d430005000100000004000500050022 0xd780d730003000200010006000500050022 0xd450d7b0006000000030005000000050024
0xd7d083a08380d45061c061a0047000000010006000300030005000200080024
0xd7f083a08380d45061c061a0047000000010006000300030005000200080024 0xd710d81000e000000040005000000050024
0xd8309a009a20d71074e074c0047000003e7000e000300040005000200080024
0xd8509a009a20d71074e074c0047000003e7000e000300040005000200080024 0xd450d870003000000060005000000050024
0xd8b061c061a0d45083a08380047000003e70003000300060005000200080024
0xd89061c061a0d45083a08380047000003e70003000300060005000200080024 0x9bf01a10d8c00000015 0xd8d0d8f00000015
0x1fa0d9900000015 0x2b60d9b00000015 0xd980d9a0d9c00000015 0x29102010d9e00000015 0xd9f0da100000015
0xd9d0da20da003e700110003000e000b00070006001f 0x20a0da900000015 0x19e0dab00000015 0xda80daa0dac00000015
0x1f901a70dae00000015 0xdaf0db100000015 0xdad0db20db003e7000300000011000b00070006001f
0x25711870004000200030001000500050010 0x24911890003000100040002000500050010 0x24f11890003000100040002000500050010
0x75b11890003000100040002000500050010 0x11881186118411821180117e117c117a11781176118b00000011
0x118a118d009800960052004d000500030012 0x115c118d009800960052001f000500030012 0x1174115f00970012005f000500030012
0x118a115f00970012004d000500030012 0x1f3118f0004000200060000000600050010 0x7fb118f0004000200060000000600050010
0x3e711910006000000040002000600050010 0x1190118e119300000011 0x19911950004000100060000000600050010
0x26d11950004000100060000000600050010 0x19711970006000000040001000600050010 0x26f11970006000000040001000600050010
0x1f111970006000000040001000600050010 0x7f911970006000000040001000600050010 0x11961194119900000011
0x26d119b0004000100060000000600050010 0x1f1119d0006000000040001000600050010 0x26d119f0003000100060000000600050010
0x27911a10006000000030001000600050010 0x26d11a30005000100060000000600050010 0x86314cd0003000100050006002400050010
0x14cc14ca14c814c614c414c214c014be14bc14ba14cf00000011
0x14b014d10020001e006100650083008100a8000001b200000024000000060029
0x14ce14d10020001e006100650083008100a8011a002400030012 0x14b814b3001f006100650085008100880118002400030012
0x14b814d3001f00610065008400820081008a0118002400030012 0x14ce14b3001f00610065008300810088011a002400030012
0x14d50033006100d300d000cc00910023002700030012 0x14d70033006100d300cd00900023002700030012
0x24714d90006000500020000002700050010 0x26b14d90006000500020000002700050010 0x2c314d90006000500020000002700050010
0x24514db0002000000060005002700050010 0xb2114db0002000000060005002700050010 0x26914db0002000000060005002700050010
0x2c114db0002000000060005002700050010 0x14da14d814dd00000011 0x14dc14df0033006100d2014200cd00940027002700030012
0x14dc14d700330061014300cd00900027002700030012 0x24714e10006000500030000002700050010
0x26b14e10006000500030000002700050010 0xb2314e10006000500030000002700050010 0x2d314e10006000500030000002700050010
0x24514e30003000000060005002700050010 0x9d514e30003000000060005002700050010"

/-- Rows, chunk 8. -/
noncomputable def rowsALL8 : List Nat := nats% "
0x50005800020000000700060001000000060009 0x22008600d500050002000800070005000200060009
0x22002c00d500060003000800050004000200060009 0xc016500000015 0x1e016700000015 0x1640166016800000015 0x20016b00000015
0x1e016d00000015 0x16a016c016e00000015 0x4a017100000015 0x61004b017000000015 0x5e017300000015 0x171017500000015
0x1700172017400000015 0x175016f004100050003000700050004000300060009 0x400169017400050003000700050004000300060009
0x42017700000015 0x18017900000015 0x1760178017a00000015 0x46017b008f00050000000800050004000300060009
0x60000c00030000000700060004000300060009 0x600030000a00060003000700060004000300060009 0x20017d00000015
0x16017f00000015 0x17c017e018000000015 0x2340226022b00050003000200040004000d 0x2320224022900050003000200040004000d
0x2360224022d00060003000200040004000d 0x22c0632022900060005000200040004000d 0x224063900000015 0x3c063b00000015
0x638063a063c00000015 0x232063d041501910010000b0001000000040005000e 0x28063f00000015 0x224064100000015
0x63e0640064200000015 0x1ea04a3000400030002000000040005000e 0x1001e80235001000040003000000040005000e
0x21d000f064400000015 0x645064700000015 0x224064900000015 0x10064b00000015 0x226064b00000015 0x648064a064c00000015
0xe064f00000015 0x22a064f00000015 0x228065100000015 0x64e0650065200000015 0x22c065700000015 0x10065900000015
0x2b4029000060003000200110004000d 0x2b409e002ab00060005000200110004000d 0x20801e20239000400030002000000110005000e
0x25c020a01a801e3000500030002000000110005000e 0x870020a03770239000a00040003000000110005000e
0x9be020a0664001000040003000000110005000e 0x661020a09bd001000040003000000110005000e 0x40b025d09e200000015
0x9e309e500000015 0x20a01a809e4001100050003000000110005000e 0x238020a01d00291000b00040003000100110005000e
0x2900208046302b5000e000b0003000100110005000e 0x9aa028e020a01d3000f000b0003000100110005000e
0x2b6027804690239000e00060004000100110005000e 0x2409e700000015 0x29009e700000015 0x2209e900000015 0x28e09e900000015
0x9e609e809ea00000015 0x1d209ed00000015 0x1809ef00000015 0x9ec09ee09f000000015 0x1d1001709f200000015 0x9f309f500000015
0x2b6028e027801d3000e000b0006000100110005000e 0x92701a10db400000015 0xdb50db700000015 0x8920db900000015
0x1a80dbb00000015 0xdb80dba0dbc00000015 0xdbd0dbe0db603e7000c00000011000b00070006001f 0x1a80dc100000015
0x28a0dc300000015 0xdc00dc20dc400000015 0xdc50d960d8e03e7001000000011000b00070006001f 0x29101c30dc800000015
0xdc90dcb00000015 0x1d00dcc0dca03e7000b00010011000b00070006001f 0x2b60dcf00000015 0x1a20dd100000015
0xdce0dd00dd200000015 0x1a80dd30d9303e7000e00000011000e00070006001f 0xdd30d9401a703e7000e00000011000e00070006001f
0x2b501a70dd400000015 0xdd50dd700000015 0x1a20dc60dd603e7001100000011000e00070006001f 0x1e00dd900000015
0x2b60ddb00000015 0xdd80dda0ddc00000015 0xddd0dde01e303e7000e00020011000e00070006001f
0x21d11a50006000000050001000600050010 0x7f111a70003000100040000000600050010 0x4b111a90004000000030001000600050010
0x7f111ab0005000100040000000600050010 0x21d11ad0004000000050001000600050010 0x7f711af0005000100030000000600050010
0x21d11b10003000000050001000600050010 0x7f911b30003000600040000000600050010 0x24911b50004000000030006000600050010
0x7f911b70005000600040000000600050010 0x21d11b90004000000050006000600050010 0x27911bb0005000600030000000600050010
0x21d11bd0003000000050006000600050010 0x27111bf0005000400030000000600050010 0x21d11c10003000000050004000600050010
0x7f911c30003000600040001000600050010 0x26d11c50004000100030006000600050010 0x7f911c70005000600040001000600050010
0x26d11c90004000100050006000600050010 0x27911cb0005000600030001000600050010 0x26d11cd0003000100050006000600050010
0x27111cf0005000400030001000600050010 0x80511d10003000100050004000600050010 0x27111d30005000400030006000600050010
0x80311d50003000600050004000600050010 0x26914e30003000000060005002700050010 0x14e214e014e500000011
0x14e414e7003200300061014300cd00d000e7002700030012 0x14e414e900310061014300cd009000e7002700030012
0x14e414eb00310060005e014300cd009800e7002700030012 0x14d70031005f014300cd009000ff002700030012
0x3db14ed0003000100020000002800050010 0x91d14ef0002000000030001002800050010 0x3db14f10004000100020000002800050010
0x62514f30002000000040001002800050010 0x3db14f50004000100030000002800050010 0x62514f70003000000040001002800050010
0x91d14f90004000200030000002800050010 0x62514fb0003000000040002002800050010 0x91d14fd0004000200030001002800050010
0x85b14ff0003000100040002002800050010 0x14fe14fc14fa14f814f614f414f214f014ee14ec150100000011
0x1500150301870163004a0048009f0068004d002800030012 0x9b715050004000200030000002a00050010
0x92115070003000000040002002a00050010 0x15061504150900000011 0x1508150b01870055008900b500ad0140004c002a00030012
0x921150d0003000100020000002a00050010 0x3dd150f0002000000030001002a00050010 0xb5b15110004000100020000002a00050010"

/-- Rows, chunk 9. -/
noncomputable def rowsALL9 : List Nat := nats% "
0x650047018200000015 0x183018500000015 0x8e0181018400050000000800070005000300060009
0x162009f00060002000600050004000100060009 0x30007400f900030002000600050004000200060009
0xf80032005300060004000700060005000400060009 0xf80054003100060004000700060005000400060009
0x54009600f900060004000600050004000100060009 0x6a005800060000000800070001000000060009
0x66018600020000000800070006000500060009 0x191018f000400000002000c 0x1950193000500000002000c 0x1990197000600000002000c
0x19d019b000a00000002000c 0x1a1019f000b00000002000c 0x1a501a3000e00000002000c 0x1a901a7001100000002000c
0x1b701b5000300010002000c 0x1bb01b9000400010002000c 0x1bf01bd000a00010002000c 0x1c301c1000b00010002000c
0x1cb01c9000f00010002000c 0x1cf01cd001000010002000c 0x1d301d1001100010002000c 0x1db01d9002700010002000c
0x6560658065a00000015 0x10065d00000015 0x236065f00000015 0x65c065e066000000015 0x239000f066200000015 0x663066500000015
0x6300234001200100004000000040005000e 0x6300233001200100004000000040005000e 0x21e066700000015 0x3a066900000015
0x6660668066a00000015 0x21a066d00000015 0x6a066f00000015 0x66c066e067000000015
0x23c0671018e0239001300110005000000040005000e 0x22f0051067200000015 0x673067500000015 0x22c067700000015
0xca067900000015 0x6760678067a00000015 0x226067d00000015 0x22067f00000015 0x67c067e068000000015 0x224068300000015
0x22068500000015 0x2b60926029001d3000e000c000b000100110005000e 0x28e09d801e30011000b0007000200110005000e
0x9aa029001e30011000f000b000200110005000e 0x32109f700000015 0x9e009f900000015 0x9f609f809fa00000015
0x9fb0959020a09c400140010000e000300110005000e 0x2ad001709fc00000015 0x9fd09ff00000015
0x9de02b6025d00140011000e000500110005000e 0x2b6025e09e100140011000e000500110005000e
0x1a80a0204200001000100000000001800110006000f 0x1d202760a010001000600010000001800110006000f
0x2b60a0202910001000e000b0001001800110006000f 0x2360a0401d103e7000400010001001a00110006000f
0x1a60a08077a03e7000500000000001d00110006000f 0x2900a08001b00010011000b0001001d00110006000f
0x2b40a0600010011000e0001001d00110006000f 0x1a807870a0b03e7000500000000001e00110006000f
0x7870a0c01a703e7000500000000001e00110006000f 0x2360a0e01d10001000400010000001f00110006000f
0x2780a1002b50001000e00060001002000110006000f 0x9670a1008710001000e000a0001002000110006000f
0x481023602cb0001000400010000002100110006000f 0x1d002aa02cb0001000d00010000002100110006000f 0x2b60de100000015
0x2b40de300000015 0xde00de20de400000015 0xde50da6027f03e70011000a0011000e00070006001f 0x2b402b60de600000015
0xdea0de90003000100000000000700050022 0xd900ded0003000100000000000700050022 0xdee0d920ddf000300010000000e000700050022
0xda40da70006000300010011000700050022 0xdb30df10003000000000007000000050024
0xdf20ddf0d950d900dea000103e7000e000200000007000100070024 0xdf40def0d950dec0de8000103e7000e000700000007000100070024
0xdf602cf0dc701b001b20049000100010011000300000007000200080024
0xdf901de01e00d9101a201a4001d000003e70002000500000007000200080024
0xdf901de01e00deb01a201a4001d000000010002000500000007000200080024
0xdf809250dbf01a201a4001d03e70001000c000500000007000200080024 0xdcd0dfb000b000000010007000000050024
0xdfc029d0dcd01d401d60043000103e7000b000200010007000200080024
0xdfe02910dcd01d201d0002203e703e7000b000800010007000200080024 0xda30e010003000000110007000000050024
0xe0202010da302b402b6001d03e700010003000500110007000200080024 0x1a201a40e0400000015 0x1d001d20e0600000015
0x1d401d60e0800000015 0xc1d0e0b00000015
0x11d411d211d011ce11cc11ca11c811c611c411c211c011be11bc11ba11b811b611b411b211b011ae11ac11aa11a811a611a411a211a0119e119c119a11d700000011
0x119811d900a3008b007d00210012000600030012 0x119211db00a3008b007c007a00290033000600030012
0x11d611db00a3008b007c007a0029001a000600030012 0x19911dd0003000100060000000600050010
0x27911df0006000000030001000600050010 0x19911e10004000100060000000600050010 0x1f111e30006000000040001000600050010
0x19911e50004000100030000000600050010 0x1f111e70003000000040001000600050010 0x27911e90004000600030000000600050010
0x1f111eb0003000000040006000600050010 0x27911ed0004000600030001000600050010 0x7f111ef0003000100040006000600050010
0x11ee11ec11ea11e811e611e411e211e011de11dc11f100000011 0x19911f30003000100060000000600050010
0x26d11f30003000100060000000600050010 0x27911f50006000000030001000600050010 0x19911f70005000100060000000600050010
0x26d11f70005000100060000000600050010 0x21d11f90006000000050001000600050010 0x19911fb0005000100030000000600050010
0x7f711fb0005000100030000000600050010 0x21d11fd0003000000050001000600050010 0x27911ff0005000600030000000600050010
0x3dd15130002000000040001002a00050010 0x9b715150004000100030000002a00050010 0x3dd15170003000000040001002a00050010
0x9b715190004000200030000002a00050010 0x493151b0003000000040002002a00050010 0x9b7151d0004000200030001002a00050010
0x921151f0003000100040002002a00050010 0x151e151c151a15181516151415121510150e150c152100000011
0x1508152301870055008900b500ac00aa0141004c002a00030012 0x1520150b01870055008900b500ab0140004d002a00030012
0x75715250006000500030000002a00050010 0x9d715250006000500030000002a00050010 0xa1515270003000000060005002a00050010
0x15261524152900000011 0xa15152b0003000100060000002a00050010 0x3dd152d0006000000030001002a00050010
0xa33152f0005000100060000002a00050010 0x3dd15310006000000050001002a00050010 0x75715330005000100030000002a00050010
0x9d715330005000100030000002a00050010 0x3dd15350003000000050001002a00050010 0x75715370005000600030000002a00050010
0x9d715370005000600030000002a00050010 0xa1515390003000000050006002a00050010 0xb6f153b0005000600030001002a00050010"

/-- Rows, chunk 10. -/
noncomputable def rowsALL10 : List Nat := nats% "
0x1e701e5002400020002000c 0x1eb01e9000400030002000c 0x1ef01ed000500030002000c 0x1f701f5000a00030002000c
0x1fb01f9000b00030002000c 0x2030201000e00030002000c 0x2070205001000030002000c 0x20b0209001100030002000c
0x20f020d001300030002000c 0x2270225000b00040002000c 0x22b0229000d00040002000c 0x22f022d000e00040002000c
0x2390237001100040002000c 0x24b0249000600050002000c 0x24f024d000b00050002000c 0x2570255000f00050002000c
0x25f025d001100050002000c 0x2670265002100050002000c 0x26f026d000a00060002000c 0x2790277001100060002000c
0x2850283000e000b0002000c 0x2890287000f000b0002000c 0x28d028b0010000b0002000c 0x291028f0011000b0002000c
0x29502930013000b0002000c 0x6820684068600000015 0x224068900000015 0x226068b00000015 0x688068a068c00000015
0x22c0636022401b9000e000c000b000100040005000e 0x2390067068e00000015 0x68f069100000015 0x20069300000015
0x1e069500000015 0x6920694069600000015 0x22c069900000015 0x78069b00000015 0x698069a069c00000015 0x224069f00000015
0x1e06a100000015 0x69e06a006a200000015 0x231001f06a400000015 0x6a506a700000015 0x631001f06a800000015 0x6a906ab00000015
0x6206ad00000015 0x6406af00000015 0x6ac06ae06b000000015 0x22e06a306b1000e000b0004000200040005000e
0x2280226001201eb000d000b0004000300040005000e 0x1d202ac02c90001000d00010000002100110006000f
0x28e02b602cb0001000e000b0001002100110006000f 0x9eb02cb00010011000b0001002100110006000f
0x9f10a1206900001000400010000002200110006000f 0x20a02ce04cc0001000300020000002400110006000f
0x5e306e902cf03e7000400030000002400110006000f 0x29002ce00010011000b0001002400110006000f
0x2b402cc001f00010011000e0001002400110006000f 0x20a07d302d30001000500030000002700110006000f
0x20802d207d20001000500030000002700110006000f 0x9dc02d0025d0001001300050000002700110006000f
0x2b402d200010011000e0001002700110006000f 0x90d0a1402ad0001000d000b0000002a00110006000f
0x92c03e4063100050002000000120004000d 0x794020e00060004000000130004000d 0xa1809a409c100050004000300130004000d
0x9a6049609c10010000f0002000000130005000e 0x7f8023a036b020d000600040003000000130005000e
0x874020e037d023d000a00040003000000130005000e 0x23a053f09a7000f00040003000000130005000e
0x9a6020e0a190012000f0003000000130005000e 0x7f8023a03af0875000a00060004000000130005000e
0x9a60557023b000f00040003000100130005000e 0x23c055709a5000f00040003000100130005000e
0x960023a020e0798000e00050004000300130005000e 0x1d10e0d00000015 0xa050e0f00000015 0x2390e1100000015 0xa0f0e1300000015
0xa110e1500000015 0x2ad0e1700000015 0x2c90e1900000015 0xa130e1b00000015 0x1b001b20e1c00000015 0xc890e1f00000015
0x7370e2100000015 0x7390e2300000015 0xd130c790e2400000015 0xe250e2700000015 0x74d0e2900000015 0x2330e2b00000015
0x2410e2d00000015 0x2310e2f00000015 0x44507f40e3100060001006b0003002c 0xc810e3300000015 0xce70e3500000015
0xc470e3700000015 0xcbd0e3900000015 0xc4b0e3b00000015 0xcfb0e3d00000015 0x21d12010003000000050006000600050010
0x27912030005000600030001000600050010 0x26d12050003000100050006000600050010 0x80512050003000100050006000600050010
0x12041202120011fe11fc11fa11f811f611f411f2120700000011 0x11f0120900a200a0008b007d01210112000600030012
0x1192120900a200a0008b007d01210033000600030012 0x1206120b00a200a0008b007c007a0129011a000600030012
0x1206120900a200a0008b007b0121011a000600030012 0x11f011d900a1008b007d00210112000600030012
0x120611d900a1008b007b0021011a000600030012 0x223120d0006000500020000000a00050010 0x86d120d0006000500020000000a00050010
0x76d120f0002000000060005000a00050010 0x120e120c121100000011 0x19d12130005000100020000000a00050010
0x22312130005000100020000000a00050010 0x26d12130005000100020000000a00050010 0x19b12150002000000050001000a00050010
0x26f12150002000000050001000a00050010 0x22112150002000000050001000a00050010 0x86912150002000000050001000a00050010
0x12141212121700000011 0x12161219009f007900cf00220005000a00030012 0x26d121b0005000100020000000a00050010
0x9d7153b0005000600030001002a00050010 0xa15153d0003000100050006002a00050010
0x153c153a15381536153415321530152e152c152a153f00000011 0x15281541018700540052008700b500ad01500118002a00030012
0x1528150b01870053008700b500ad01400118002a00030012 0x153e154301870053008700b400b600ad0142011a002a00030012
0x153e150b01870053008700b700ad0140011a002a00030012 0xe0a15450006000500030002000100110002000000080027
0x154415470004000100110002000000050028 0x15460c1e0e1a0e180e160e140e120e100e0e0e0c03e70004013f00010011000200060018
0xe1e15490002000000060005000000040003000000080027 0x1548154b0004000000040003000000050028
0x154a0d100e2e0e2c0e2a0e280e260e220e2003e70008002700000004000300060018
0xe32154d00020004000600000000000e0003000000080027 0xe32154f00050004000600000000000e0003000000080027
0xe3c155100060000000500040000000e0003000000080027 0xe32155300050004000200000000000e0003000000080027
0xe36155500020000000500040000000e0003000000080027 0xe36155700020000000500060000000e0003000000080027
0xe36155900020004000500060000000e0003000000080027 0x15581556155415521550154e154c155b00050000000e0003000000050028
0xe34155d00040005000300020000000e0003000000080027 0xe38155f00030002000400050000000e0003000000080027
0xe38156100030002000600050000000e0003000000080027 0xe3a156300040002000600050000000e0003000000080027"

/-- Rows, chunk 11. -/
noncomputable def rowsALL11 : List Nat := nats% "
0x2990297001d000b0002000c 0x2a1029f0024000b0002000c 0x2a502a30027000b0002000c 0x2ad02ab0011000d0002000c
0x2b702b50011000e0002000c 0x2cf02cd002400110002000c 0x2d302d1002700110002000c 0x2d40001001500020017
0x2d60002001800020017 0x2d80004001d00020017 0x2da0004001e00020017 0x2dc002100010017 0x2de0006002400020017
0x2e00001002700020017 0x198018b00020001000000000004000d 0x19c019500060001000000000004000d
0x2e8019e019900030002000100000004000d 0x19c01a2019900060002000100000004000d 0x1a40198019d00060002000100000004000d
0x19a01a802eb00060003000100000004000d 0x1a802e8019d00060003000100000004000d 0x1a401a601a100060003000200000004000d
0x1a801a001a500060003000200000004000d 0x1a6019e01a300060003000200000004000d 0x2f202f001a700060005000300000004000d
0x6206b300000015 0x1e806b500000015 0x6b206b406b600000015 0x21b006106b800000015 0x6b906bb00000015 0x22e06bd00000015
0x3206bf00000015 0x6bc06be06c000000015 0x237003306c200000015 0x6c306c500000015 0x3006c700000015 0x23806c900000015
0x6c606c806ca00000015 0x231007306cc00000015 0x6cd06cf00000015 0x22f004106d000000015 0x6d106d300000015
0x631004106d400000015 0x6d506d700000015 0x1206d900000015 0x23206db00000015 0x6d806da06dc00000015
0x6dd064d06540010000d000b000300040005000e 0x22606df00000015 0x5e06e100000015
0x9a60874020e00770013000f000a000300130005000e 0x2009a6020e09530013000f000e000300130005000e 0x29500530a1a00000015
0xa1b0a1d00000015 0x20e0a20023d0001000400030001001500130006000f 0x20e0a24023d0001000400030001001b00130006000f
0x5e90a2c06ec03e7000400030000002400130006000f 0x9e0089c098500060003000200140004000d
0x78d0a2e02f303e7000500000000001e00140006000f 0x89c0a3009df00010011000b0001002400140006000f 0x3cc0a3500000015
0x7a0a3700000015 0xa340a360a3800000015 0x8c0a3b00000015 0x3cc0a3d00000015 0xa3a0a3c0a3e00000015
0xa4006060a3f07e7000600050003000000150005000e 0x88a0a4300000015 0x8c0a4500000015 0xa420a440a4600000015
0xa1e0a4900000015 0x5e0a4b00000015 0xa480a4a0a4c00000015 0xa200a4707e608310013000a0006000500150005000e
0xa39083002d50001000600000000001500150006000f 0x9930e3f00000015 0x9990e4100000015 0x22f0e4300000015 0x2010e4500000015
0x9a10e4700000015 0x2b30e4900000015 0x2bf0e4b00000015 0x2af0e4d00000015 0xc890e4f00000015 0xc970e5100000015
0xcad0e5300000015 0xd0b0e5500000015 0xcbd0e5700000015 0xc730e5900000015 0xc490e5b00000015 0xd0d0e5d00000015
0x9930e5f00000015 0x9990e6100000015 0x22f0e6300000015 0x2010e6500000015 0x9a10e6700000015 0x2b30e6900000015
0x2bf0e6b00000015 0x2af0e6d00000015 0xd2d0d190e6e00000015 0x221121d0002000000050001000a00050010
0x26d121f0003000100020000000a00050010 0x27b12210002000000030001000a00050010 0x26d12230004000100020000000a00050010
0x1f512250002000000040001000a00050010 0x86512270003000100050000000a00050010 0x87712290005000000030001000a00050010
0x865122b0004000100050000000a00050010 0x1f5122d0005000000040001000a00050010 0x86b122f0004000100030000000a00050010
0x1f512310003000000040001000a00050010 0x86912330003000200050000000a00050010 0x87712350005000000030002000a00050010
0x86912370004000200050000000a00050010 0x1f512390005000000040002000a00050010 0x27b123b0004000200030000000a00050010
0x1f5123d0003000000040002000a00050010 0x877123f0004000500030000000a00050010 0x1f512410003000000040005000a00050010
0x86912430003000200050001000a00050010 0x87712450005000100030002000a00050010 0x86912470004000200050001000a00050010
0x26d12490005000100040002000a00050010 0x27b124b0004000200030001000a00050010 0x26d124d0003000100040002000a00050010
0xe3a156500040002000600030000000e0003000000080027 0xe38156700060003000400050000000e0003000000080027
0xe3a156900040005000600030000000e0003000000080027 0x15681566156415621560155e155c156b00050000000e0003000000050028
0x156a0d140e4c0e4a0e480e460e440e420e400e3e03e7000801c00000000e000300060018
0x155a0d140e4c0e4a0e480e460e440e420e400e3e03e7000801c80000000e000300060018
0xe5a156d00060000000200040001000e0003000000080027 0xe4e156f00050004000600000001000e0003000000080027
0xe5a157100060000000500040001000e0003000000080027 0xe4e157300050004000200000001000e0003000000080027
0xe52157500020000000500040001000e0003000000080027 0xe4e157700050006000200000001000e0003000000080027
0xe5a157900050006000200040001000e0003000000080027 0x15781576157415721570156e156c157b00050001000e0003000000050028
0xe54157d00040005000300020001000e0003000000080027 0xe56157f00030002000400050001000e0003000000080027
0xe54158100060005000300020001000e0003000000080027 0xe58158300060005000400020001000e0003000000080027
0xe50158500060003000400020001000e0003000000080027 0xe56158700060003000400050001000e0003000000080027
0xe5c158900040005000600030001000e0003000000080027 0x15881586158415821580157e157c158b00050001000e0003000000050028
0x158a0d140e6c0e6a0e680e660e640e620e600e5e03e7000801c00001000e000300060018
0x157a0d140e6c0e6a0e680e660e640e620e600e5e03e7000801c80001000e000300060018
0xe72158f0004000200030001000100130003000000080027"

/-- Rows, chunk 12. -/
noncomputable def rowsALL12 : List Nat := nats% "
0x2802f500000015 0x19e02f700000015 0x2f402f602f800000015 0x2802fb00000015 0x1a202fd00000015 0x2fa02fc02fe00000015
0x3a030100000015 0x2e6030300000015 0x3000302030400000015 0x18c030700000015 0x4030900000015 0x3060308030a00000015
0x2e4030b018f000f00040003000000000005000e 0x78030d00000015 0x10030f00000015 0x30c030e031000000015 0x76031300000015
0x10031500000015 0x3120314031600000015 0x21000f031800000015 0x319031b00000015 0x1e031d00000015 0x10031f00000015
0x31c031e032000000015 0x3a032300000015 0x6de06e006e200000015 0x23806e500000015 0x5e06e700000015 0x6e406e606e800000015
0x23d006106ea00000015 0x6eb06ed00000015 0x23a06ef00000015 0x5e06f100000015 0x6ee06f006f200000015 0x22806f500000015
0x6f806f700000015 0x6f406f606fa00000015 0x23202280096021b0010000d0005000400040005000e 0x22a06fd00000015
0x8e06ff00000015 0x6fc06fe070000000015 0x22c0701021c000e000d0006000400040005000e
0x22a062e06330014000d0009000400040005000e 0x2290065070200000015 0x703070500000015 0x708070700000015 0x228070b00000015
0x706070a070c00000015 0x70d068d0052023d0013000d000b000400040005000e 0x591023d070e00000015
0xa390a410001000600000000001500150006000f 0x6040a4d0a4f0001001300030000002700150006000f
0xa000a2202c500060004000300180004000d 0x210048403d0023f000400030001000000180005000e
0x9960a5004820913000e000c000b000100180005000e 0xa220a5300000015 0x5e0a5500000015 0xa520a540a5600000015
0xa2202c402120a510013000f000c000300180005000e 0xa57099602120a0300130011000e000300180005000e
0x912099602d70001000e000b0001001800180006000f 0x60a085803d3000400010000001b0004000d 0x9480a5900000015
0x3280a5b00000015 0xa580a5a0a5c00000015 0xa5d0832073a0915000d000b00060004001b0005000e 0x620a5f00000015
0x94a0a6100000015 0xa5e0a600a6200000015 0x94900650a6400000015 0xa650a6700000015
0x7380a630a690001000d000400000021001b0006000f 0x7380a6a0a660001000d000400000021001b0006000f
0x94c029809cd000500030002001d0004000d 0x9ca02980a6f000500030002001d0004000d 0xc950e7100000015 0xd0f0e7300000015
0xc390e7500000015 0xc570e7700000015 0xa210e7900000015 0xa250e7b00000015 0x23d0e7d00000015 0xe6f0e7f00000015
0x9c10e8300000015 0xa2d0e8500000015 0x9a50e8700000015 0xd2b0e8900000015 0x9110e8b00000015 0x24f0e8d00000015
0x9170e8f00000015 0x1f90e9100000015 0x9190e9300000015 0x91b0e9500000015 0x2a30e9700000015 0x2950e9900000015
0x22a09320e9b000f0004008d0003002c 0xd410e9d00000015 0xd690e9f00000015 0xd450ea100000015 0xd750ea300000015
0x877124f0004000500030001000a00050010 0x86512510003000100040005000a00050010 0x87712530004000500030002000a00050010
0x86f12550003000200040005000a00050010
0x125412521250124e124c124a12481246124412421240123e123c123a12381236123412321230122e122c122a12281226122412221220121e121c121a125700000011
0x12101259009f0078007600cf002a0027000a00030012 0x12561259009f0078007600cf002a000d000a00030012
0x19d125b0003000100020000000a00050010 0x27b125d0002000000030001000a00050010 0x19d125f0005000100020000000a00050010
0x22112610002000000050001000a00050010 0x19d12630005000100030000000a00050010 0x22112650003000000050001000a00050010
0x27b12670005000200030000000a00050010 0x22112690003000000050002000a00050010 0x27b126b0005000200030001000a00050010
0x865126d0003000100050002000a00050010 0x126c126a12681266126412621260125e125c125a126f00000011
0x126e1271009e009c007900cf00620045000a00030012 0x12101271009e009c007900cf00620027000a00030012
0x27b12730003000100060000000b00050010 0x28f12730003000100060000000b00050010 0x19f12750006000000030001000b00050010
0x1dd12750006000000030001000b00050010 0x27b12770005000100060000000b00050010
0xe7615910003000100040002000100130003000000080027 0xe7415930006000200030001000100130003000000080027
0xe7615950003000100060002000100130003000000080027 0xe7415970006000200040001000100130003000000080027
0xe7015990006000300040001000100130003000000080027 0xe76159b0006000300040002000100130003000000080027
0x159a15981596159415921590158e159d0005000100130003000000050028 0xe76159f0006000300040002000100130003000000080027
0x159e15a10004000100130003000000050028 0x15a00d160e860e840e820e800e7e0e7c0e7a0e7803e70008018000010013000300060018
0x159c0d160e860e840e82158c0e7e0e7c0e7a0e7803e7000801a000010013000300060018
0x159c0d160e860e840e820e81158d0e7e0e7c0e7a0e780005002801a000010013000300060018
0xe8815a300040002000600030000000b0004000000080027 0x15a215a500040000000b0004000000050028
0x15a40d2e0e980e960e940e920e900e8e0e8c0e8a03e70010007f0000000b000400060018
0xea015a70006000100020000000000030005000000080027 0xe9c15a90002000000060001000000030005000000080027
0xe9c15ab0002000000040001000000030005000000080027 0xe9c15ad0006000000040001000000030005000000080027
0xe9e15af0006000000040002000000030005000000080027 0xea215b10004000200060001000000030005000000080027
0xea015b30006000100040002000000030005000000080027 0x15b215b015ae15ac15aa15a815a615b50005000000030005000000050028
0x15b40d7a0eb80eb60eb40eb20eb10ead0ea80ea60ea400030028003200000003000500060018
0xebe15b70002000100060000000100040005000000080027"

/-- Rows, chunk 13. -/
noncomputable def rowsALL13 : List Nat := nats% "
0x18e032500000015 0x3220324032600000015 0x2ea019601900329000700060004000000000005000e
0x19a01960190008f000a00060004000000000005000e 0x32a019c032700790010000a0004000000000005000e 0x1f0003032c00000015
0x32d032f00000015 0x1a4033100000015 0x1a033300000015 0x3300332033400000015 0x2ee019602e9000900070006000000000005000e
0x1a4019a0197000e000a0006000000000005000e 0x50033700000015 0x196033900000015 0x3360338033a00000015
0x2ec033b01a1000d000b0006000000000005000e 0x196033d00000015 0x56033f00000015 0x33c033e034000000015
0x1a201a00341000e000b0006000000000005000e 0x19a02e202e9000a00080007000000000005000e 0x19a034300000015 0x6a034500000015
0x3420344034600000015 0x1aa01a8034700130011000a000000000005000e 0x70f071100000015 0x9e071300000015 0x9c071500000015
0x7120714071600000015 0x22602200717022b000d000b000a000600040005000e 0x46071b00000015 0x236071d00000015
0x71a071c071e00000015 0x22c072100000015 0x9e072300000015 0x7200722072400000015
0x725022402220229000e000d000b000a00040005000e 0x226072700000015 0x88072900000015 0x7260728072a00000015
0x54072d00000015 0x232072f00000015 0x72c072e073000000015 0x2390055073200000015 0x733073500000015
0x23a023202240734001300110010000b00040005000e 0x1e807360001000400030001001500040006000f
0x1ba023e021f0001000600010000001800040006000f 0x21c023e01b90001000600010000001800040006000f
0x226022c023f0001000e000b0001001800040006000f 0xa6c0a7100000015 0x8dc0a7300000015 0xa700a720a7400000015
0x262073e0a750297000b000500040002001d0005000e 0x5c1060f0a7600000015 0xa770a7900000015 0x300a7b00000015
0x73e0a7d00000015 0xa7a0a7c0a7e00000015 0x29802620a7f0a78000b000500040003001d0005000e
0x9ca0a6e073e0a8300140010000d0004001d0005000e 0x9cc094c073c0a8100140010000d0004001d0005000e
0xa820a06026202b900140011000e0005001d0005000e 0xa8002b802600a0700140011000e0005001d0005000e
0x2b80a0602d900010011000e0001001d001d0006000f 0x9ca0a840a6d03e70010000200000024001d0006000f 0x74100110a8600000015
0xa870a8900000015 0x9ce06100a880010000400030000001e0005000e 0xa0a0a2602db0001001300110001001e001e0006000f
0x7440a8a06130004000300020000001f0005000e 0xa8e0a8c0a8b0010000f00020000001f0005000e 0x6120a9100000015 0x40a9300000015
0xa900a920a9400000015 0x1f10ea500000015 0x1f50ea700000015 0x6150ea900000015 0xd7e0eab00000015 0x61c0eaa0eac00000015
0xd7c0eaf00000015 0x61a0eae0eb000000015 0x6230eb300000015 0x6250eb500000015 0x2010eb700000015 0x6290eb900000015
0xd840ebb00000015 0xd820ebd00000015 0xd430ebf00000015 0xd770ec100000015 0xd510ec300000015 0xd710ec500000015
0x21d0ec700000015 0x2210ec900000015 0x7470ecb00000015 0x74e0ebc0ecc00000015 0x74c0eba0ece00000015 0x7510ed100000015
0x7530ed300000015 0x22f0ed500000015 0x89b12770005000100060000000b00050010 0x19f12790006000000050001000b00050010
0x22512790006000000050001000b00050010 0x227127b0005000100030000000b00050010 0x845127b0005000100030000000b00050010
0x28d127b0005000100030000000b00050010 0x19f127d0003000000050001000b00050010 0x225127d0003000000050001000b00050010
0x227127f0005000600030000000b00050010 0x291127f0005000600030000000b00050010 0x28d127f0005000600030000000b00050010
0x24d12810003000000050006000b00050010 0x86112830005000600030001000b00050010 0x29112830005000600030001000b00050010
0x28d12830005000600030001000b00050010 0x27b12850003000100050006000b00050010 0x28f12850003000100050006000b00050010
0x128412821280127e127c127a1278127612741272128700000011 0x128612890033001d00c000e5000b00030012
0x28d128b0006000500030000000b00050010 0x291128b0006000500030000000b00050010 0x24d128d0003000000060005000b00050010
0x128c128a128f00000011 0x128e12910033001c001a00c200e7000b00030012 0x128612930033001c001a00c200e5000b00030012
0xec215b90006000000020001000100040005000000080027 0xebe15bb0005000100060000000100040005000000080027
0xebe15bd0005000100020000000100040005000000080027 0xec415bf0005000600020000000100040005000000080027
0xec215c10005000600020001000100040005000000080027 0xec015c30002000100050006000100040005000000080027
0x15c215c015be15bc15ba15b815b615c50005000100040005000000050028
0x15c40d800ed60ed40ed20ed00ecf0ecd0eca0ec80ec60003002801da00010004000500060018
0xedc15c70003000100020000000000060005000000080027 0xed815c90004000100020000000000060005000000080027
0xed815cb0004000100030000000000060005000000080027 0xeda15cd0003000000040001000000060005000000080027
0xed815cf0004000200030000000000060005000000080027 0xedc15d10003000000040002000000060005000000080027
0xedc15d30003000100040002000000060005000000080027 0x15d215d015ce15cc15ca15c815c615d50005000000060005000000050028
0x15d40d860ef00eee0eec0eea0ee90ee50ee00ede0003002801b200000006000500060018
0xf300f2c0f1e0f360f240f2815d7000100030001000000e0000100000007002a
0x15d60df00f160f140f120f0e0f0c0f080f060f0403e7000000e5000000e0000100060029
0xf3815d90003000000040002000000010007000000080027 0x15d815db0004000000010007000000050028
0x15da0dfa0f4c0f480f460f440f420f400f3c0f3a03e70080004c00000001000700060018
0xf5615dd0003000100060000000000110007000000080027 0xf5615df0004000100060000000000110007000000080027
0xf5215e10006000000040001000000110007000000080027"

/-- Rows, chunk 14. -/
noncomputable def rowsALL14 : List Nat := nats% "
0x19e034900000015 0x22034b00000015 0x1a10023034a00000015 0x34b034d00000015 0x348034a034c00000015 0x35101a1034e00000015
0x34f035300000015 0x190035500000015 0x76035700000015 0x3540356035800000015 0x19e035b00000015 0x7c035d00000015
0x35a035c035e00000015 0x7a036100000015 0x7c036300000015 0x3600362036400000015 0x7a036700000015 0x7c036900000015
0x3660368036a00000015 0x76036d00000015 0x78036f00000015 0x36c036e037000000015 0x1a8037300000015 0x78037500000015
0x3720374037600000015 0x643023e023700010011000b0001001800040006000f 0x3590222073903e7000a00000000001b00040006000f
0x1e807380001000400030001001b00040006000f 0x380234073b0001001000040001001b00040006000f
0x220073e021903e7000a00050000001d00040006000f 0x238073e022f00010011000e0001001d00040006000f
0x23c074002390001001300110001001e00040006000f 0x228074200730001000d00040000001f00040006000f
0x67b074602210001000e000a0001002000040006000f 0x74807040001000d00040000002100040006000f
0x224022e07490001000e000b0001002100040006000f 0x226022c074b0001000e000b0001002100040006000f
0x2260748022f0001000e000b0001002100040006000f 0x6810238074900010011000b0001002100040006000f
0x6870748023900010011000b0001002100040006000f 0x5cd074c06d603e7001200030000002300040006000f
0x697069d074f0001000e000a0001002300040006000f 0x6b1024003e7000400020000002400040006000f
0x4a2023002410001000f00020000002400040006000f 0x6b70240006103e7000400030000002400040006000f
0x2300232024100010010000f0000002400040006000f 0x2240236024300010011000b0001002400040006000f
0x2260238024100010011000b0001002400040006000f 0x2240240023900010011000b0001002400040006000f
0x22c075002210001000e000a0001002500040006000f 0xa8c0a950743000f000400030000001f0005000e
0x2ca0a280a9700060004000300210004000d 0x2ca0a980a2b00060004000300210004000d 0x2660a9b00000015 0x260a9d00000015
0xa9a0a9c0a9e00000015 0xa9f01d603d602c9001100050001000000210005000e 0x749000f0aa000000015 0xaa10aa300000015
0x9d006180aa2001000040003000000210005000e 0x320aa500000015 0x1d60aa700000015 0xaa40aa60aa800000015
0x26406180aa9029d000b00050003000100210005000e 0x620aab00000015 0x1d40aad00000015 0xaaa0aac0aae00000015
0x29a0ab100000015 0x220ab300000015 0xab00ab20ab400000015 0x99e092801d6029d000e000c000b000100210005000e
0xab6029c01d4099f000e000c000b000100210005000e 0x300ab900000015 0x320abb00000015 0xab80aba0abc00000015
0x7550ed700000015 0xd450ed900000015 0xd790edb00000015 0xd730edd00000015 0x26d0edf00000015 0x8370ee100000015
0xd880ee300000015 0x83a0ee20ee400000015 0xd8a0ee700000015 0x8380ee60ee800000015 0x83f0eeb00000015 0x8410eed00000015
0x8070eef00000015 0x8430ef100000015 0x18c0ef2039e000f000300c00003002c 0xdea0d900ef400000015 0xef50df30ef600000015
0xef70ef900000015 0xde80dec0efa00000015 0xefb0df50efc00000015 0xefd0eff00000015 0xd970f0100000015 0xdc70f0300000015
0x3cf0f0500000015 0x1af0f0700000015 0x22712950006000500020000000b00050010 0x24f12950006000500020000000b00050010
0x89512970002000000060005000b00050010 0x28312970002000000060005000b00050010 0x12961294129900000011
0x129812930033001c001a00c20027000b00030012 0x128e12890033001b00c000e7000b00030012
0x1c3129b0002000400060000000b00050010 0x293129b0002000400060000000b00050010 0x283129b0002000400060000000b00050010
0x1f9129d0006000000020004000b00050010 0x295129d0006000000020004000b00050010 0x285129d0006000000020004000b00050010
0x227129f0005000400060000000b00050010 0x293129f0005000400060000000b00050010 0x1f912a10006000000050004000b00050010
0x29512a10006000000050004000b00050010 0x22512a10006000000050004000b00050010 0x22712a30005000400020000000b00050010
0x89312a30005000400020000000b00050010 0x1f912a50002000000050004000b00050010 0x89112a50002000000050004000b00050010
0x22512a50002000000050004000b00050010 0x89512a50002000000050004000b00050010 0x22712a70005000600020000000b00050010
0xf5415e30004000100030000000000110007000000080027 0xf5215e50003000000040001000000110007000000080027
0xf5215e70003000000040006000000110007000000080027 0xf5615e90003000100040006000000110007000000080027
0x15e815e615e415e215e015de15dc15eb0005000000110007000000050028
0x15ea0e000f660f640f600f5e0f5c0f5a0f5803e7008000ed00000011000700060018 0xfa8000103e7000100000003000000060014
0xfc0000103e7000100400043000000060014 0xfd8000203e7000501000103000000060014 0x9f0fe0000203e7000a01400143000000060014
0x9e009c0fe0004203e7000a01400143000000060014 0x1020000103e7000000000005000100060014
0x6d104e000103e7000001000105000100060014 0x19104e000403e7000401000105000100060014
0x10ae000803e7000200000018000300060014 0x10ac001003e7000500200038000300060014 0x10c6000803e7000200400058000300060014
0x98009610ce005003e7000500600078000300060014 0x10d600080001000200100098000300060014
0x10d8000803e7000200800098000300060014 0x10da000403e700010000000c000400060014 0x10fa000403e700010020002c000400060014
0x111e000403e700010080008c000400060014 0x115e000203e7000000000012000500060014 0x9b118c000203e7000000400052000500060014"

/-- Rows, chunk 15. -/
noncomputable def rowsALL15 : List Nat := nats% "
0x1ac037900000015 0x78037b00000015 0x378037a037c00000015 0x19e037f00000015 0x1e038100000015 0x37e0380038200000015
0x1a8038500000015 0x32038700000015 0x3840386038800000015 0x30038b00000015 0x1a8038d00000015 0x38a038c038e00000015
0x42039100000015 0x40039300000015 0x3900392039400000015 0x311039700000015 0x317039900000015 0x3960398039a00000015
0x2e50015039c00000015 0x39d039f00000015 0x2e5006103a000000015 0x3a103a300000015 0x19403a500000015 0x8e03a700000015
0x3a403a603a800000015 0x1ea024406ba0001000500030000002700040006000f 0x1ea024406ec0001001300030000002700040006000f
0x6f3024401e90001001300030000002700040006000f 0x6c1024402250001000e000b0001002700040006000f
0x224024606c400010011000b0001002700040006000f 0x6cb0246022700010011000b0001002700040006000f
0x7190752023303e70010000b0001002800040006000f 0x71f0754023100010011000f0001002900040006000f
0x72b075602290001000d000b0000002a00040006000f 0x24a019403e100020001000000050004000d
0x1ee075a019500040001000000050004000d 0x254075c01ed00040003000000050004000d 0x762024e024900030002000100050004000d
0x764024c024b00030002000100050004000d 0x766024c025700040003000200050004000d 0x250024e025d00060003000200050004000d
0x25e024e025300060003000200050004000d 0x25e0026019203df001100050001000000050005000e
0x256021a0520000f00040003000000050005000e 0x2540218051c000f00040003000000050005000e 0x24d000f076800000015
0x769076b00000015 0x75e01ee02550012000f0003000000050005000e 0x24a021803a9076d000a00060004000000050005000e
0x25d001b077000000015 0x2640abf00000015 0x5e0ac100000015 0xabe0ac00ac200000015 0x2c900330ac400000015 0xac50ac700000015
0x29a0ac306180ac60011000b0005000300210005000e 0xabd029a06180a2b0013000c000b000300210005000e 0xa960ac900000015
0x5e0acb00000015 0xac80aca0acc00000015 0xa280a96061809290013000f000c000300210005000e
0xa2a0a9806160ab70013000f000c000300210005000e 0x29a0acf00000015 0x880ad100000015 0xace0ad00ad200000015
0x618074a0a6b0001000400030001001b00210006000f 0x6180a6807490001000400030001001b00210006000f
0xaaf074802dd0001000400010000002100210006000f 0x1d60ad50001000d00010000002100210006000f
0x29c099e02dd0001000e000b0001002100210006000f 0xab502c802dd00010011000b0001002100210006000f
0x6180acd0ad70001000f00030000002400210006000f 0xad30ad40ad90001000d000b0000002a00210006000f 0x200adb00000015
0x1e0add00000015 0x3d70f0900000015 0xe1d0df70f0a00000015 0xf0b0f0d00000015 0x3d90f0f00000015 0xe050df90f1000000015
0xf110f1300000015 0x1a10f1500000015 0x1a70f1700000015 0x3b50f180191000a000400e00003002c
0x19c0f1a02f10010000a00e00003002c 0xf1b0f000f1c00000015 0xf1d0f1f00000015 0xf230efe0f2000000015 0xf210f2500000015
0xf230ef80f2600000015 0xf270f2900000015 0xf190f000f2a00000015 0xf2b0f2d00000015 0xf190ef80f2e00000015
0xf2f0f3100000015 0xf3201a70011000a00e00003002c 0xf330f020f3400000015 0xf350f3700000015 0xdcd0f3900000015
0x4830f3b00000015 0x28512a70005000600020000000b00050010 0x28312a90002000000050006000b00050010
0x22512a90002000000050006000b00050010 0x89512a90002000000050006000b00050010 0x29512ab0005000600020004000b00050010
0x89912ab0005000600020004000b00050010 0x28512ab0005000600020004000b00050010 0x29312ad0002000400050006000b00050010
0x28312ad0002000400050006000b00050010 0x89512ad0002000400050006000b00050010
0x12ac12aa12a812a612a412a212a0129e129c129a12af00000011
0x24f089d02830a1c08d208be12b10001000200030000000b000000000007002a 0x12ae12b300320030001b00d00037000b00030012
0x12b012b300320030001b00d0000000370000000b000000060029 0x129812b500320030001b00d00027000b00030012
0x12ae12890031001b00c00037000b00030012 0x12b012890031001b00c0000000370000000b000000060029
0x1ff12b70003000400060000000d00050010 0x2ad12b90006000000030004000d00050010 0x1ff12bb0005000400060000000d00050010
0x22912bd0006000000050004000d00050010 0x1ff12bf0005000400030000000d00050010 0x22912c10003000000050004000d00050010
0x2ad12c30005000600030000000d00050010 0x22912c50003000000050006000d00050010 0x15118c001003e7000300400052000500060014
0x11d800010001000000000021000600060014 0x11da00010001000000080029000600060014 0x1208002003e7000a01000121000600060014
0x280026120a01010001001101080129000600060014 0x121800020001000000000022000a00060014
0x12580002000100000008002a000a00060014 0x1270002003e7000600400062000a00060014 0x1288004003e7000d000000c0000b00060014
0x991290000200010005000000c2000b00060014 0x9f129000020001000a000000c2000b00060014
0x391290004003e70010000000c2000b00060014 0x129200800001000e00c000c2000b00060014
0x61001512b4001000010003000000d0000b00060014 0x9912b4001000010005000000d0000b00060014
0x5512b4001000010013000000d0000b00060014 0x12b200800001000e00c000d0000b00060014 0x12f200040001000100000044000d00060014
0x12f000040001000100100054000d00060014 0x12ee004003e7000b01000144000d00060014 0x130a002000010006000000a0000e00060014
0x133a00800001000b00a000a8000e00060014 0x135800080001000200000108000f00060014 0x135a000803e7000201080109000f00060014
0x137200080001000200000048001000060014"

/-- Rows, chunk 16. -/
noncomputable def rowsALL16 : List Nat := nats% "
0x9003ab00000015 0x8e03ad00000015 0x3aa03ac03ae00000015 0x19c03b100000015 0x6203b300000015 0x3b003b203b400000015
0x32b006503b600000015 0x3b703b900000015 0x2f003bb00000015 0x6203bd00000015 0x3ba03bc03be00000015
0x1a801a2019c01ad00130011000e000a00000005000e 0x19e03c100000015 0x8803c300000015 0x3c003c203c400000015
0x1a803c700000015 0x5203c900000015 0x3c603c803ca00000015 0x19e01a403d10001000e000b0001001800000006000f
0x2f903ce01a700010011000b0001001800000006000f 0x2ff01a803d100010011000e0001001800000006000f
0x7803d2019d03e7000a00000000001b00000006000f 0x19c03d4007903e7000a00000000001b00000006000f
0x30502f003d30001001000020001001b00000006000f 0x18c03d2018f0001000400030001001b00000006000f 0x771077300000015
0x24d0059077400000015 0x775077700000015 0x25d0059077800000015 0x779077b00000015 0x6c077d00000015 0x6a077f00000015
0x77c077e078000000015 0x25e078300000015 0x6c078500000015 0x7820784078600000015 0x6c078900000015 0x6a078b00000015
0x788078a078c00000015 0x256024a043904f4000f00060003000100050005000e 0x25e0022021a03e1001100050004000100050005000e
0x24c078f00000015 0x22079100000015 0x78e0790079200000015 0x795001f079600000015 0x797079900000015 0x98079b00000015
0x1ee079d00000015 0x79a079c079e00000015 0x25207a100000015 0xada0adc0ade00000015
0x9a0061a0adf074d000e00040003000100230005000e 0xae001b001e500030001000000240004000d
0x61e0ae201b100040001000000240004000d 0x242086201b300050001000000240004000d 0x7e8048c02bf00060002000000240004000d
0x7e8061e01b0048d000500030001000000240005000e 0x242048c01b207e9000500040001000000240005000e 0x48d00030ae600000015
0xae70ae900000015 0x7e9000f0aea00000015 0xaeb0aed00000015 0x7ea0aef00000015 0x560af100000015 0xaee0af00af200000015
0x48d00650af400000015 0xaf50af700000015 0x2bc02a0083c048d000e000b0006000100240005000e
0x2bc092a029e048d000e000c000b000100240005000e 0x2bc029e048e0ae5000e000c000b000100240005000e 0x29e0af900000015
0x660afb00000015 0xaf80afa0afc00000015 0x2cc02c60afd048d0011000f000b000100240005000e 0x5e0aff00000015
0x4890f3d00000015 0xe090dfd0f3e00000015 0xf3f0f4100000015 0x48d0f4300000015 0x1db0f4500000015 0x1c70f4700000015
0x1c30f4900000015 0xe070dff0f4a00000015 0xf4b0f4d00000015 0x1ba046f0f4f000f000400e10003002c
0x1ee07c70f510010000300e50003002c 0xda30f5300000015 0xda50f5500000015 0xda70f5700000015 0xa030f5900000015
0xa070f5b00000015 0x2c90f5d00000015 0x2cd0f5f00000015 0x2d30f6100000015 0xe030de70f6200000015 0xf630f6500000015
0x2910f6700000015 0x93c0f680433000d000100f30003002c 0x500b970001000a0005001700000005002e
0xba600b500060010000d001e00000005002e 0x2ad12c70005000600030004000d00050010 0x2a712c90003000400050006000d00050010
0x12c812c612c412c212c012be12bc12ba12b812b612cb00000011 0x1ff12cd0004000500030000000d00050010
0x2a712cf0003000000040005000d00050010 0x76f12d10006000500030000000d00050010 0x2a712d30003000000060005000d00050010
0x76f12d50006000500040000000d00050010 0x92d12d70004000000060005000d00050010 0x76f12d90006000300040000000d00050010
0x93312db0004000000060003000d00050010 0x2a712dd0006000300040005000d00050010 0x93312df0004000500060003000d00050010
0x12de12dc12da12d812d612d412d212d012ce12cc12e100000011 0x1ff12e30005000400030000000d00050010
0x93312e30005000400030000000d00050010 0x22912e50003000000050004000d00050010 0x2a712e50003000000050004000d00050010
0x12e412e212e700000011 0x48b12e90004000200030000000d00050010 0x1fd12eb0003000000040002000d00050010
0x93512eb0003000000040002000d00050010 0x12ea12e812ed00000011 0x12ec12ef008800860073004d014401b3000d00030012
0x12ca12ef008800860073004d014400f7000d00030012 0x1392000803e700020048004a001000060014
0x139000400001000b00200068001000060014 0x13aa00800001000b00000180001100060014
0x6d005913ea00010001000000000181001100060014 0xa313ea00010001000600000181001100060014
0x13e8008003e7000b01800181001100060014 0x13b4008003e7000b01800184001100060014 0x13f200100001000300000110001300060014
0x13f4001003e7000301100114001300060014 0x13f601000001000f00400150001300060014 0x141a000103e7000000000009001500060014
0x141e00010001000000080009001500060014 0x141c00010001000000080029001500060014 0x1426000103e7000100400041001700060014
0x1430000103e7000100800081001800060014 0x1432000103e7000100800083001800060014 0x142e008003e7000b01800181001800060014
0x145c000203e700000000000a001b00060014 0x14560002000100000008000a001b00060014 0x145e0002000100000008002a001b00060014
0x1458000803e700020048004a001b00060014 0x1c001a145a004203e7000b0048006a001b00060014
0x146800020001000500000082001d00060014 0x1466000203e7000500800082001d00060014 0x147000800001000e00c000c2001d00060014"

/-- Rows, chunk 17. -/
noncomputable def rowsALL17 : List Nat := nats% "
0x33501ae01a10001000e000b0001001d00000006000f 0x18a02ec03d70001000d00010000002100000006000f
0x34d01a603d700010011000b0001002100000006000f 0x1a803d6034c00010011000b0001002100000006000f
0x2f001b202e703e7001000020000002400000006000f 0x18c01b003a20001000f00030000002400000006000f
0x18e01b203b803e7001000040000002400000006000f 0x3bf01b2019103e7001000040000002400000006000f
0x38301a401b10001000e000b0001002400000006000f 0x1a001b201a700010011000b0001002400000006000f
0x1a601b001a100010011000b0001002400000006000f 0x19401aa03d90001001300050000002700000006000f
0x1a0038903d900010011000b0001002700000006000f 0x38f03d801a100010011000b0001002700000006000f
0x1a203da019903e7000e00060000002800000006000f 0x3c503dc02ed0001000d000b0000002a00000006000f
0x3cb03dc01ab0001001300110001002a00000006000f 0x1be018a03e100060001000000010004000d 0x1b403e200040002000000010004000d
0x3e401b401b900050004000000010004000d 0x1d203ea01bf00060003000100010004000d 0x1d003e801bd00060003000100010004000d
0x1c601d001c300060003000200010004000d 0x1d001c001c500060003000200010004000d 0x1d203ec01cf00060005000300010004000d
0x3207a300000015 0x7a007a207a400000015 0x3007a700000015 0x25a07a900000015 0x7a607a807aa00000015
0x7ab0010079f076a0010000b0005000300050005000e 0x25d003307ac00000015 0x7ad07af00000015 0x4207b100000015
0x4007b300000015 0x7b007b207b400000015 0x4207b700000015 0x4007b900000015 0x7b607b807ba00000015 0x25607bd00000015
0x5e07bf00000015 0x7bc07be07c000000015 0x25a07c300000015 0x5e07c500000015 0x7c207c407c600000015 0x24c07c900000015
0x24d006107c800000015 0x5e07cb00000015 0x7c907cd00000015 0x7c807ca07cc00000015 0x1e40b0100000015 0xafe0b000b0200000015
0x620b0500000015 0x1e60b0700000015 0xb040b060b0800000015 0x7e900610b0a00000015 0xb0b0b0d00000015 0x2c60b0f00000015
0x5e0b1100000015 0xb0e0b100b1200000015 0x9d20b1500000015 0x620b1700000015 0xb140b160b1800000015
0x1b20af30a8503e7000500000000001d00240006000f 0x2400ad60af60001000400010000002100240006000f
0x2be0ad602a10001000e000b0001002100240006000f 0xb03062002df0001000300020000002400240006000f
0xb09024002df03e7000400020000002400240006000f 0x6200b1302df0001000f00030000002400240006000f
0x2400b1902df03e7001000040000002400240006000f 0x6200b1a0b0c0001000500030000002700240006000f
0x2be0b1a02cf00010011000e0001002700240006000f 0x24401da0b2100050002000000270004000d
0x26801da02c100060002000000270004000d 0xb2002a409d500050003000200270004000d 0x220bc900080013000f002100000005002e
0xbc6002500080013000f002100000005002e 0xbcc001f0005000a0006002400000005002e 0xbe4008100060000002400000004002e
0x320bef00060010000d002700000005002e 0xbec003100060010000d002700000005002e 0x1860bf1000800130011002800000005002e
0xbf200b70001000a0005002a00000005002e 0xbfa00ab00010000002a00000004002e 0xe30090f00060001006b00010004002e
0xe9a05340003000f0004008d00010005002e 0x2f00ef30003000f000300c000010005002e 0xf2201af0001000a000000e000010005002e
0xf4e0ae80003000f000400e100010005002e 0xf500aec00030010000300e500010005002e 0xa2a0f690002000d000100f300010005002e
0x2e90f6b0003000200050001000000050010 0x2ed0f6d0005000100030002000000050010 0x1990f6f0004000200050001000000050010
0x2e30f6f0004000200050001000000050010 0x2ed0f710005000100040002000000050010 0x1990f730006000200050001000000050010
0x19d0f730006000200050001000000050010 0x2ed0f750005000100060002000000050010 0x1990f770004000200030001000000050010
0x12e012f1008700740072004d005401e7000d00030012 0x12ec12f1008700740072004d005401b3000d00030012
0x12e612f300870073004d004401f7000d00030012 0x12ec12f300870073004d004401b3000d00030012
0x27f12f50003000100060000000e00050010 0x1a312f70006000000030001000e00050010 0x27f12f90005000100060000000e00050010
0x1a312fb0006000000050001000e00050010 0x22f12fd0005000100030000000e00050010 0x2b312fd0005000100030000000e00050010
0x1a312ff0003000000050001000e00050010 0x22f13010005000600030000000e00050010 0x2b313010005000600030000000e00050010
0x25113030003000000050006000e00050010 0x85f13050005000600030001000e00050010 0x2b313050005000600030001000e00050010
0x27f13070003000100050006000e00050010 0x130613041302130012fe12fc12fa12f812f612f4130900000011
0x1308130b002100a000e5000e00030012 0x4d0098a09c802b5084901df130d0001000300010000000e000000000007002a
0x285130f0003000100020000000e00050010 0x80713110002000000030001000e00050010 0x22f13130005000100020000000e00050010
0x80713150002000000050001000e00050010 0x22f13170005000100030000000e00050010 0x1478000203e7000501000102001e00060014
0x147c000203e7000501000103001e00060014 0x1484000403e7000100000014001f00060014 0x148e00040001000100000084002100060014
0x148c000403e7000100800084002100060014 0x149800040001000100100094002100060014 0x1496008003e7000b01800184002100060014
0x14b2000803e7000200800088002400060014 0x14d20002000100050008008a002400060014 0x14d000800001000b00a000a8002400060014
0x14d600100001000500000090002700060014 0x14e8001003e7000500800090002700060014 0x14d4001003e7000500900091002700060014
0x14de001003e7000500900094002700060014 0x14ea000803e7000200800098002700060014 0x14e600800001000e00c000d0002700060014
0x150200400001000b00200068002800060014 0x150a004003e7000b01000140002a00060014 0x37152201000001000f00400141002a00060014
0x154201000001001100400142002a00060014 0x154001000001000f00400150002a00060014 0x26c019c01980000001b
0x320030000e0010000400020000001b 0x240022000e0010000400020000001b 0x2a802a602340232022a022807fd093709a90000001b"

/-- Rows, chunk 18. -/
noncomputable def rowsALL18 : List Nat := nats% "
0x1c003e0001c018b000b00050001000000010005000e 0x3e0001c018801c3000b00050001000000010005000e 0x1c3002903ee00000015
0x3ef03f100000015 0x203f300000015 0x1b603f500000015 0x3f203f403f600000015 0x1ba03f701c9000f00040003000000010005000e
0x1b9001103f800000015 0x3f903fb00000015 0x1b9000f03fc00000015 0x3fd03ff00000015
0x1ce01b603fa001000040003000000010005000e 0x1cc01b403fe001000040003000000010005000e 0x1b4040300000015 0x56040500000015
0x4020404040600000015 0x40a040900000015 0x1c8040d00000015 0x408040c040e00000015 0x50041100000015 0x1ba041300000015
0x4100412041400000015 0x50041900000015 0x1be041b00000015 0x25c07cf00000015 0x25d006107ce00000015 0x5e07d100000015
0x7cf07d300000015 0x7ce07d007d200000015 0x24e07d500000015 0x6207d700000015 0x7d407d607d800000015 0x9607db00000015
0x25e07dd00000015 0x7da07dc07de00000015 0x7df024e025900110010000b000500050005000e
0x760025e025100140011000e000500050005000e 0x24c07e100000015 0x8807e300000015 0x7e007e207e400000015
0x560260019503e7000500000000001d00050006000f 0x76c026203e7000a00050000001d00050006000f
0x24e0260077200010011000b0001001d00050006000f 0x76e026603df0001000d00010000002100050006000f
0x24e025002650001000e000b0001002100050006000f 0x24e026602530001000e000b0001002100050006000f
0x793025c026500010011000b0001002100050006000f 0x7c107e801ed0001000f00030000002400050006000f
0x24e025e07eb00010011000b0001002400050006000f 0x56103d90b2600000015 0xb270b2900000015
0xb2a026801d80b28000700050001000000270005000e 0x1db001b0b2c00000015 0xb2d0b2f00000015
0x2a4026803d80b2e000b00050001000000270005000e 0x24604e00215000400030002000000270005000e
0x9d409b40b1f0010000f0002000000270005000e 0x21500030b3000000015 0xb310b3300000015
0x9b402440b32000f00040003000000270005000e 0xe0b3500000015 0x2460b3700000015 0xb340b360b3800000015
0xb220b390215001000040003000000270005000e 0x2d002a40b1e0b2b0011000b0007000200270005000e
0x2d20b2202a404e100110010000b000200270005000e 0x620b3b00000015 0x2160b3d00000015 0xb3a0b3c0b3e00000015
0x2440b4100000015 0x5e0b4300000015 0xb400b420b4400000015 0x2a20b450b3f02d30011000b0004000300270005000e
0x26a0b4700000015 0x2e30f770004000200030001000000050010 0x1a10f790003000100040002000000050010
0x1990f7b0006000200030001000000050010 0x19d0f7b0006000200030001000000050010 0x1a10f7d0003000100060002000000050010
0x1990f7f0006000200040001000000050010 0x19d0f7f0006000200040001000000050010 0x1ab0f810004000100060002000000050010
0x2ef0f830004000500030001000000050010 0x2e30f830004000500030001000000050010 0x2f10f850003000100040005000000050010
0x2ef0f870006000500030001000000050010 0x19d0f870006000500030001000000050010 0x1a70f890003000100060005000000050010
0x2ef0f8b0006000500040001000000050010 0x19d0f8b0006000500040001000000050010 0x1ab0f8d0004000100060005000000050010
0x2e90f8f0006000300040001000000050010 0x1ab0f910004000100060003000000050010 0x2ed0f930004000500030002000000050010
0x2f10f950003000200040005000000050010 0x2ed0f970006000500030002000000050010 0x1a70f990003000200060005000000050010
0x2ed0f9b0006000500040002000000050010 0x1ab0f9d0004000200060005000000050010 0x84713190003000000050001000e00050010
0x1c7131b0005000200030000000e00050010 0x285131d0003000000050002000e00050010 0x807131f0005000200030001000e00050010
0x28513210003000100050002000e00050010 0x1320131e131c131a13181316131413121310130e132300000011
0x1322130b002100a00045000e00030012 0x27f13250003000100060000000e00050010 0x2b713270006000000030001000e00050010
0x27f13290004000100060000000e00050010 0x201132b0006000000040001000e00050010 0x849132d0004000100030000000e00050010
0x201132f0003000000040001000e00050010 0x2b713310004000600030000000e00050010 0x20113330003000000040006000e00050010
0x2b713350004000600030001000e00050010 0x27f13370003000100040006000e00050010
0x1336133413321330132e132c132a132813261324133900000011 0x1308133b0020001e00a800e5000e00030012
0x130c133b0020001e00a8000000e50000000e000000060029 0x1a5133d0003000100020000000e00050010
0x1e1133d0003000100020000000e00050010 0x807133f0002000000030001000e00050010 0x283133f0002000000030001000e00050010
0x1a513410004000100020000000e00050010 0x9a609a4020e020c04f004ee0875096109a90000001b
0x2a802a60930093607fc092e023c023a02340232022a0228020e020c09a90000001b
0x496049801e001de049e049c01a401a20020001e019b0000001b"

/-- Rows, chunk 19. -/
noncomputable def rowsALL19 : List Nat := nats% "
0x418041a041c00000015 0x1d30059041e00000015 0x41f042100000015 0x68042300000015 0x66042500000015 0x4220424042600000015
0x1d001ca04270011000f0002000100010005000e 0x3de01b6003201c3000b00050003000100010005000e 0x1c0042900000015
0x22042b00000015 0x1c30023042a00000015 0x42b042d00000015 0x428042a042c00000015 0x1c70025042e00000015 0x42f043100000015
0x3e201c001c7000e000c000b000100010005000e 0x3e0043500000015 0x7a043700000015 0x4340436043800000015 0x3e0043b00000015
0x76043d00000015 0x43a043c043e00000015 0x1c0044100000015 0x7c044300000015 0x4400442044400000015
0x24e07e8025d00010011000b0001002400050006000f 0x1ec026a00610001000500030000002700050006000f
0x60026801ed0001000500030000002700050006000f 0x7a50268024d0001000e000b0001002700050006000f
0x24c026a07ae00010011000b0001002700050006000f 0x7e507ec076f0001000d000b0000002a00050006000f
0x7f0019601f100040001000000060004000d 0x2480198026d00060001000000060004000d 0x24a04b0027900060003000000060004000d
0x27607f6026d00060003000100060004000d 0x7fa07f0026d00060004000100060004000d 0x8020274027900060005000300060004000d
0x804021e0199000900040001000000060005000e 0x272024804ad0197001000050002000000060005000e
0x276024a04a5001100050002000000060005000e 0x24a021e01f00199000500040003000000060005000e
0x27201f00646001000040003000000060005000e 0x26e07f00196000a00080006000000060005000e
0x7fe0800040007f3000e000c000b000100060005000e 0x7fe080900000015 0x7c080b00000015 0x808080a080c00000015
0x20080f00000015 0x1e081100000015 0x80e0810081200000015 0x5e0b4900000015 0xb460b480b4a00000015 0x2d00b4d00000015
0x320b4f00000015 0xb4c0b4e0b5000000015 0x9d40b5300000015 0x620b5500000015 0xb520b540b5600000015
0x9d40b2002440b2500140010000d000400270005000e 0xb2402c0026802d300140011000e000500270005000e
0x2440a4e02150001000400030001001500270006000f 0x2440b570b1b03e7001000040000002400270006000f
0x2140b4b02e10001000500030000002700270006000f 0x2a20b5102e100010011000b0001002700270006000f
0x2c002d202e100010011000e0001002700270006000f 0x626085a03db00040001000000280004000d
0xb58062a07ef000600040000002a0004000d 0xb5a091e09b7000400030002002a0004000d 0xb5d00110b5e00000015 0xb5f0b6100000015
0x9d6062a0b600010000300020000002a0005000e 0xe0b6300000015 0x7560b6500000015 0xb620b640b6600000015
0x9d60b67062d0010000400030000002a0005000e 0x1a10f9f0006000300040002000000050010 0x1ab0fa10004000200060003000000050010
0x2f10fa30006000300040005000000050010 0x1ab0fa50004000500060003000000050010
0xfa40fa20fa00f9e0f9c0f9a0f980f960f940f920f900f8e0f8c0f8a0f880f860f840f820f800f7e0f7c0f7a0f780f760f740f720f700f6e0f6c0f6a0fa700000011
0x1990fab0004000200030001000000050010 0x2e30fab0004000200030001000000050010 0x1a10fad0003000100040002000000050010
0x1990faf0006000200030001000000050010 0x19d0faf0006000200030001000000050010 0x1a10fb10003000100060002000000050010
0x1990fb30006000200040001000000050010 0x19d0fb30006000200040001000000050010 0x1ab0fb50004000100060002000000050010
0x2e90fb70006000300040001000000050010 0x1ab0fb90004000100060003000000050010 0x1a10fbb0006000300040002000000050010
0x1ab0fbd0004000200060003000000050010 0xfbc0fba0fb80fb60fb40fb20fb00fae0fac0faa0fbf00000011
0xfa60fc1006d0059009a00500043001f000000030012 0xfbe0fa9006d005900510003005f000000030012
0x2e90fc30003000200050001000000050010 0x2ed0fc50005000100030002000000050010 0x1990fc70006000200050001000000050010
0x19d0fc70006000200050001000000050010 0x20313410004000100020000000e00050010 0x80713430002000000040001000e00050010
0x20113430002000000040001000e00050010 0x1a513450004000100030000000e00050010 0x20313450004000100030000000e00050010
0x20113470003000000040001000e00050010 0x2af13470003000000040001000e00050010 0x1c713490004000200030000000e00050010
0x28313490004000200030000000e00050010 0x201134b0003000000040002000e00050010 0x2af134b0003000000040002000e00050010
0x807134d0004000200030001000e00050010 0x283134d0004000200030001000e00050010 0x84b134f0003000100040002000e00050010
0x2af134f0003000100040002000e00050010 0x134e134c134a13481346134413421340133e133c135100000011
0x1350133b0020001e00a8004d000e00030012 0x1338130b001f00a000ed000e00030012 0x1350130b001f00a0004d000e00030012
0x93313530006000500030002000f00050010 0x9ad13550003000200060005000f00050010 0x13541352135700000011
0x135613590047000701010037010800c0000f00030012 0x1cb135d0006000200010000000f00050010
0x873135f0001000000060002000f00050010"

/-- Rows, chunk 20. -/
noncomputable def rowsALL20 : List Nat := nats% "
0x1be043f01b401b9000a00050004000300010005000e 0x1b70065044600000015 0x447044900000015 0x1d2044d00000015
0x32044f00000015 0x44c044e045000000015 0x1b6045300000015 0x74045500000015 0x4520454045600000015 0x40045900000015
0x42045b00000015 0x458045a045c00000015 0x40f041601b401d10011000f0008000300010005000e 0x1d2045f00000015
0x5e046100000015 0x45e0460046200000015 0x1d2046500000015 0x8e046700000015 0x4640466046800000015 0x1ca046b00000015
0x62046d00000015 0x46a046c046e00000015 0x1ce047100000015 0x62047300000015 0x4700472047400000015 0x76081500000015
0x7fe081700000015 0x8140816081800000015 0x276027004a407f50011000f000b000200060005000e 0x7f1008b081a00000015
0x81b081d00000015 0x7f801f0081c001300080006000300060005000e 0x90081f00000015 0x8e082100000015 0x81e0820082200000015
0x48082500000015 0x4a082700000015 0x8240826082800000015 0x46082b00000015 0x276082d00000015 0x82a082c082e00000015
0x1f0021e08350001000400030001001b00060006000f 0x1f00832021d0001000400030001001b00060006000f
0x66b027208330001001000040001001b00060006000f 0x66b083402750001001000040001001b00060006000f
0x8230836021d0001000d00040000002000060006000f 0x20080d083b0001000e00060001002300060006000f
0x813081908390001000e000a0001002300060006000f 0x7bb083e01f10001000500030000002500060006000f
0x8290840027503e70010000b0001002800060006000f 0x3500b6900000015 0x7580b6b00000015 0xb680b6a0b6c00000015
0xb6e0b6d049007ed0009000500040001002a0005000e 0x91e0b7100000015 0x220b7300000015 0xb700b720b7400000015
0x5e0b7700000015 0xb5c0b7900000015 0xb760b780b7a00000015 0x7ee0b7d00000015 0x44a0b7f00000015 0xb7c0b7e0b8000000015
0xa320b81062a0a150014001100050003002a0005000e 0x9d60b8300000015 0x620b8500000015 0xb820b840b8600000015
0x540b8900000015 0xa160b8b00000015 0xb880b8a0b8c00000015 0xb750ad80a1700010011000b00010021002a0006000f
0xb7b062a0b1d00010003000200000024002a0006000f 0xb870b1c075903e70010000400000024002a0006000f
0xb8d0b590001001300110001002a002a0006000f 0x207031a0b8e00000015 0x2ed0fc90005000100060002000000050010
0x1990fcb0006000200030001000000050010 0x19d0fcb0006000200030001000000050010 0x1a10fcd0003000100060002000000050010
0x2ef0fcf0006000500030001000000050010 0x19d0fcf0006000500030001000000050010 0x1a70fd10003000100060005000000050010
0x2ed0fd30006000500030002000000050010 0x1a70fd50003000200060005000000050010
0xfd40fd20fd00fce0fcc0fca0fc80fc60fc40fc20fd700000011 0xfa60fd9006c006a0059009b0103001f000000030012
0x1990fdb0006000200030001000000050010 0x19d0fdb0006000200030001000000050010 0x1a10fdd0003000100060002000000050010
0xfdc0fda0fdf00000011 0xfa60fe1006c006a0059009a00500143001f000000030012 0xfbe0fd9006c006a005900510103005f000000030012
0xfd60fa9006b0059009b0003011f000000030012 0xfd60fc1006b0059009a00500043011f000000030012
0xfde0fa9006b005900510003015f000000030012 0xfa9006b00570051000301df000000030012 0x1cd0fe30003000200050001000100050010
0x3e70fe50005000100030002000100050010 0x48b0fe50005000100030002000100050010 0x3e50fe70004000200050001000100050010
0x1cb13610004000200010000000f00050010 0x85713630001000000040002000f00050010 0x2af13650004000200060000000f00050010
0x9a713670006000000040002000f00050010 0x2e513690004000100060000000f00050010 0x9a7136b0006000000040001000f00050010
0x873136d0004000100060002000f00050010 0x271136f0006000200040001000f00050010
0x136e136c136a13681366136413621360135e135c137100000011 0x1370135b00450009010100360034010901ec000f00030012
0x2b313750006000500020000001000050010 0x2a713770002000000060005001000050010 0x13761374137900000011
0x13781373004b000b003b003f004801d8001000030012 0x273137b0001000500020000001000050010
0x2a7137d0002000000010005001000050010 0x2b3137f0006000500020000001000050010 0x2a713810002000000060005001000050010
0x87713830006000500010000001000050010 0x9b913850001000000060005001000050010 0x87713870006000200010000001000050010
0x27313890001000000060002001000050010 0x877138b0006000200010005001000050010 0x273138d0001000500060002001000050010
0x138c138a13881386138413821380137e137c137a138f00000011"

/-- Rows, chunk 21. -/
noncomputable def rowsALL21 : List Nat := nats% "
0x1c2047700000015 0x1c30065047600000015 0x62047900000015 0x477047b00000015 0x4760478047a00000015 0x1d2047d00000015
0x62047f00000015 0x47c047e048000000015 0x48404010001000600010000001800010006000f
0x3e604840001000600010000001800010006000f 0x1d0048203f000010011000b0001001800010006000f
0x1b4048601b90001000400030001001b00010006000f 0x1d2048801c700010011000e0001001d00010006000f
0x1b801d400650001000400010000002100010006000f 0x48a01d60001000d00010000002100010006000f
0x42d01d001d500010011000b0001002100010006000f 0x1d201d4042c00010011000b0001002100010006000f
0x1d001d6043000010011000e0001002100010006000f 0x475048c01b903e7001000040000002400010006000f
0x1c001d0048f00010011000b0001002400010006000f 0x1d0048c01c300010011000b0001002400010006000f
0x3e0043201db0001001300050000002700010006000f 0x1c2045101db00010011000b0001002700010006000f
0x1c601d001db00010011000e0001002700010006000f 0x1c001cc049100010010000b0000002a00010006000f
0x82f0842027100010011000f0001002900060006000f 0x850084f00000015 0x40085300000015 0x84e0852085400000015
0x85c0804045d04e7000e00060003000100090005000e 0x1be026c019d000200010000000a0004000d
0x1bc019c026d000200010000000a0004000d 0x2220864019d000500010000000a0004000d 0x86a027c026d000300020001000a0004000d
0x864086c026d000500020001000a0004000d 0x868041d019a027b000d000b00010000000a0005000e 0x868087900000015 0x10087b00000015
0x878087a087c00000015 0x26e019a0867000a000900060000000a0005000e 0x87204b701bc08710011000f00020001000a0005000e
0xca087f00000015 0x866088100000015 0x87e0880088200000015 0x20088500000015 0x27c088700000015 0x8840886088800000015
0x86808830220000d000a00090004000a0005000e 0x6a088c019d03e7000a00000000001e000a0006000f
0x889088e027f0001000e000b00010024000a0006000f 0xb8f0b9100000015 0x231032e0b9200000015 0xb930b9500000015
0x9c0b960097000a000500170003002b 0x8901010b9800000015 0xb990b9b00000015 0xb9c0b9a000f000d001e0003002b
0xb9e00890013000d001e0003002b 0xb9f0a270ba000000015 0xba10ba300000015 0xba70a2f0ba400000015 0xba50ba900000015
0xba70a0d0baa00000015 0xbab0bad00000015 0xb9d0a0d0bae00000015 0xbaf0bb100000015 0xb9d0a270bb200000015
0xbb30bb500000015 0xbb6004d000d000a001e0003002b 0xbb7088d0bb800000015 0xbb90bbb00000015
0xa90bbc0089000d0006001e0003002b 0xbbd099b0bbe00000015 0xbbf0bc100000015 0xbbd088d0bc200000015
0x3e70fe90005000100040002000100050010 0x48b0fe90005000100040002000100050010 0x1bf0feb0006000200050001000100050010
0x3e70fed0005000100060002000100050010 0x48b0fed0005000100060002000100050010 0x4170fef0004000200030001000100050010
0x1cb0fef0004000200030001000100050010 0x1c30ff10003000100040002000100050010 0x1bf0ff30006000200030001000100050010
0x3e70ff50003000100060002000100050010 0x1d10ff50003000100060002000100050010 0x1bf0ff70006000200040001000100050010
0x3e30ff90004000100060002000100050010 0x4170ffb0004000500030001000100050010 0x1cb0ffb0004000500030001000100050010
0x1cd0ffd0003000100040005000100050010 0x1bf0fff0006000500030001000100050010 0x1cd10010003000100060005000100050010
0x1bf10030006000500040001000100050010 0x3e510050004000100060005000100050010 0x1bf10070006000300040001000100050010
0x1cb10090004000100060003000100050010 0x43310090004000100060003000100050010 0x3e3100b0004000500030002000100050010
0x1cd100d0003000200040005000100050010 0x13781391004a0048000b003b003f006801d8001000030012
0x138e13730049000b003b003f004801f8001000030012 0x138e13930049000b003a0038003f004a01f8001000030012
0x20b13950002000400060000001100050010 0x9dd13950002000400060000001100050010 0x2b513950002000400060000001100050010
0x20913970006000000020004001100050010 0x2b713970006000000020004001100050010 0x23913990005000400060000001100050010
0x9dd13990005000400060000001100050010 0x9df13990005000400060000001100050010 0x209139b0006000000050004001100050010
0x9e1139b0006000000050004001100050010 0x239139d0005000400020000001100050010 0x2ad139d0005000400020000001100050010
0x209139f0002000000050004001100050010 0x2ab139f0002000000050004001100050010 0x23913a10005000600020000001100050010
0x2ad13a10005000600020000001100050010 0x25d13a30002000000050006001100050010 0x2b513a30002000000050006001100050010
0x2ab13a30002000000050006001100050010 0x9db13a50005000600020004001100050010 0x2b713a50005000600020004001100050010
0x2ad13a50005000600020004001100050010"

/-- Rows, chunk 22. -/
noncomputable def rowsALL22 : List Nat := nats% "
0x1d2049201cb00010011000f0001002a00010006000f 0x1e0049a049700060004000200020004000d
0x1e004a0049f00060005000200020004000d 0x3804a900000015 0x3a04ab00000015 0x4a804aa04ac00000015 0x6804b300000015
0x6604b500000015 0x4b204b404b600000015 0x2004b900000015 0x1e04bb00000015 0x4b804ba04bc00000015 0x2004bf00000015
0x1e04c100000015 0x4be04c004c200000015 0x5e04c500000015 0x1e004c700000015 0x4c404c604c800000015 0x1e3006104ca00000015
0x4cb04cd00000015 0x1df008f04ce00000015 0x4cf04d100000015 0x1dd006504d200000015 0x4d304d500000015 0x5404d700000015
0x2240860019f000500010000000b0004000d 0x226019e0861000500010000000b0004000d 0x24e019e027d000600010000000b0004000d
0x27a019e024d000600010000000b0004000d 0x1dc01c2000300020000000b0004000d 0x24e028201c3000600020000000b0004000d
0x24c01c20283000600020000000b0004000d 0x28e01dc024d000600030000000b0004000d 0x224089801f9000500040000000b0004000d
0x24e0224089d000600050000000b0004000d 0x89c0226024f000600050000000b0004000d 0x2880893000400030002000b0004000d
0x2820290000600030002000b0004000d 0x29408920285000600040002000b0004000d 0x22401c2019e01dd0004000200010000000b0005000e
0x24c01fa01a001c30005000300010000000b0005000e 0x860024c01c003520009000500010000000b0005000e 0x28089f00000015
0x2608a100000015 0x89e08a008a200000015 0x22601dc01f90004000300020000000b0005000e
0x22401fa035f08010006000400030000000b0005000e 0x28802260528000f000400030000000b0005000e
0x28602240524000f000400030000000b0005000e 0x28c064d01f90010000400030000000b0005000e 0xbc30bc500000015
0x2c00060bc70013000f00210003002b 0x2c0bc800090013000f00210003002b 0x60bc8002b0013000f00210003002b
0xbca000b000600240003002b 0x76007c0bcd000a000600240003002b 0xbcb02a10bce00000015 0xbcf0bd100000015
0xbd200e00006000300240003002b 0xbd4007b000f000600240003002b 0xbd502c70bd600000015 0xbd70bd900000015
0xbd301e50bda00000015 0xbdb0bdd00000015 0xbd302c70bde00000015 0xbdf0be100000015 0xbe50ae10be200000015
0xbe30be700000015 0xbe501e50be800000015 0xbe90beb00000015 0xc00720bed0010000d00270003002b
0xc0bee00750010000d00270003002b 0x520bf00013001100280003002b 0x9e00960bf3000a0005002a0003002b 0x680bf500000015
0x48b100f0006000500030002000100050010 0x1d3100f0006000500030002000100050010 0x1cd10110003000200060005000100050010
0x48b10130006000500040002000100050010 0x1c710130006000500040002000100050010 0x3e510150004000200060005000100050010
0x1c310170006000300040002000100050010 0x1cb10190004000200060003000100050010 0x43310190004000200060003000100050010
0x1cd101b0006000300040005000100050010 0x1cb101d0004000500060003000100050010 0x433101d0004000500060003000100050010
0x101c101a10181016101410121010100e100c100a100810061004100210000ffe0ffc0ffa0ff80ff60ff40ff20ff00fee0fec0fea0fe80fe60fe40fe2101f00000011
0x101e102100690005001f000100030012 0x3eb10230003000200050001000100050010 0x48b10250005000100030002000100050010
0x1bf10270006000200050001000100050010 0x48b10290005000100060002000100050010 0x1bf102b0006000200030001000100050010
0x1c3102d0003000100060002000100050010 0x1bf102f0006000500030001000100050010 0x1d110310003000100060005000100050010
0x48b10330006000500030002000100050010 0x1d110350003000200060005000100050010
0x103410321030102e102c102a1028102610241022103700000011 0x9dd13a70002000400050006001100050010
0x2b513a70002000400050006001100050010 0x2ab13a70002000400050006001100050010
0x13a613a413a213a0139e139c139a13981396139413a900000011 0x13a813ab00250029018001c8001100030012
0x9f409fe094602b5092301d113ad03e70003000100000011000000000007002a 0x13ac13ab002500290180000001c800000011000000060029
0x2b513af0004000200060000001100050010 0x20913b10006000000040002001100050010 0x13b013ae13b300000011
0x13a813b5002400220029018401c8001100030012 0x13ac13b50024002200290184000001c800000011000000060029
0x1d313b70004000200030000001100050010 0x20b13b70004000200030000001100050010 0x28f13b70004000200030000001100050010
0x29113b90003000000040002001100050010 0x20913b90003000000040002001100050010 0x9ab13b90003000000040002001100050010
0x13b813b613bb00000011 0x13ba13b50024002200290184004c001100030012 0x1a913bd0006000100020000001100050010
0x27713bd0006000100020000001100050010 0x2b513bf0002000000060001001100050010 0x1a913c10004000100020000001100050010
0x27713c10004000100020000001100050010"

/-- Rows, chunk 23. -/
noncomputable def rowsALL23 : List Nat := nats% "
0x4ae04d900000015 0x4d604d804da00000015 0x4a601de04c304dc00120010000e000d00020005000e
0x49604db04dd049d001300120010000d00020005000e 0x4bd01e401e10001000e000b0001002400020006000f
0x1de01e204e100010011000e0001002700020006000f 0x1ec01b6020100060002000000030004000d
0x1ee0208049500060003000000030004000d 0x1ec020e00060004000000030004000d 0x4e601fe01f100050002000100030004000d
0x200020a01f900060003000200030004000d 0x20a01fa020300060003000200030004000d 0x20801f8020100060003000200030004000d
0x202020c04e300060004000200030004000d 0x20c04e4020100060004000200030004000d 0x20201fc04eb00060005000200030004000d
0x4ec01fc020100060005000200030004000d 0x208020e04ef00060004000300030004000d 0x20a020c04f100060004000300030004000d
0x20804f0020d00060004000300030004000d 0x20a04ee020f00060004000300030004000d 0x20e04f0020b00060004000300030004000d
0x20a020404eb00060005000300030004000d 0x1ed003704f200000015 0x4f304f500000015 0x408a500000015 0x28408a700000015
0x8a408a608a800000015 0x1c08ab00000015 0x29008ad00000015 0x8aa08ac08ae00000015
0x2820224047b000e000b00040001000b0005000e 0x89001c00283000e000c000b0001000b0005000e 0x7608b100000015 0x28408b300000015
0x8b008b208b400000015 0x28e084401dd0011000b00070002000b0005000e 0x290028c01dd00110010000b0002000b0005000e
0x28208b700000015 0x8c08b900000015 0x8b608b808ba00000015 0x24f001308bc00000015 0x8bd08bf00000015 0x89608c100000015
0x3208c300000015 0x8c008c208c400000015 0x895003108c600000015 0x8c708c900000015 0x3008cb00000015 0x28e08cd00000015
0x500bf700000015 0xbf40bf60bf800000015 0x6a0bf90bfb00010000002a0003002b 0x1a40bfd00000015 0x1a20bff00000015
0xbfc0bfe0c0000000015 0x1a40c0300000015 0x1a20c0500000015 0xc020c040c0600000015 0x1fc0c0900000015 0x22c0c0b00000015
0xc080c0a0c0c00000015 0x2280c0f00000015 0x2360c1100000015 0xc0e0c100c1200000015
0xc130c1402ad000100110004000d000400020006001f 0x2aa0c1700000015 0x2280c1900000015 0xc160c180c1a00000015
0xc1b0c1c023900010011000d000d000400020006001f 0xc150c1f0004000000110002000000050024 0x4940c2100000015
0x20e0c2300000015 0xc200c220c2400000015 0xc250c2604970001001300030003000200030006001f
0x1bd10390003000100060000000100050010 0x1d110390003000100060000000100050010 0x189103b0006000000030001000100050010
0x1d3103b0006000000030001000100050010 0x1bd103d0005000100060000000100050010 0x3ed103d0005000100060000000100050010
0x1b9103f0006000000050001000100050010 0x3e910410005000100030000000100050010 0x1cf10410005000100030000000100050010
0x1b910430003000000050001000100050010 0x1d310450005000600030000000100050010 0x1cf10450005000600030000000100050010
0x1b910470003000000050006000100050010 0x1d310490005000600030001000100050010 0x1cf10490005000600030001000100050010
0x1bd104b0003000100050006000100050010 0x1d1104b0003000100050006000100050010
0x104a10481046104410421040103e103c103a1038104d00000011 0x104c104f006800660105011a000100030012
0x101e104f006800660105001f000100030012 0x1036102100670005011f000100030012 0x104c102100670005011a000100030012
0x1f310510003000200050001000300050010 0x20710530005000100030002000300050010 0x1f310550004000200050001000300050010
0x20913c30002000000040001001100050010 0x1a913c50004000100060000001100050010 0x9dd13c50004000100060000001100050010
0x20913c70006000000040001001100050010 0x2b513c90004000200060000001100050010 0x20913cb0006000000040002001100050010
0x2b513cd0004000200060001001100050010 0x27713cf0006000100040002001100050010 0x84d13cf0006000100040002001100050010
0x13ce13cc13ca13c813c613c413c213c013be13bc13d100000011 0x1e313d30003000100020000001100050010
0x27913d50002000000030001001100050010 0x28f13d50002000000030001001100050010 0x1a913d70004000100020000001100050010
0x20b13d70004000100020000001100050010 0x27913d90002000000040001001100050010 0x92713d90002000000040001001100050010
0x1a913db0004000100030000001100050010 0x20b13db0004000100030000001100050010 0x9d913dd0003000000040001001100050010
0x9ab13dd0003000000040001001100050010 0x1d313df0004000200030000001100050010 0x29113e10003000000040002001100050010
0x9ab13e10003000000040002001100050010 0x27913e30004000200030001001100050010"

/-- Packed rows of core ALL, in chunks. -/
noncomputable def rowsALL : List (List Nat) := [rowsALL0, rowsALL1, rowsALL2, rowsALL3, rowsALL4, rowsALL5, rowsALL6, rowsALL7, rowsALL8, rowsALL9, rowsALL10,
  rowsALL11, rowsALL12, rowsALL13, rowsALL14, rowsALL15, rowsALL16, rowsALL17, rowsALL18, rowsALL19, rowsALL20,
  rowsALL21, rowsALL22, rowsALL23]

end Minimality.H24T.SAT
