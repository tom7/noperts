-- Generated; do not edit by hand.
module

public meta import Minimality.SAT.Data
public import Minimality.Type16SAT.TCore

@[expose] public section

/-!
# Type 18: the core

Untrusted data, every row is checked in Lean.

Names: terms of `W` (TCore) in the prefix notation of `prefix_terms%` (Minimality/SAT/Data.lean); variable `i` of a row is name `i`,
counted from 1.  Rows: one number per clause, as `Minimality.SATRow.decRow` reads it: 16 bit digits, low digit first: family + 1,
the number of parameters, the parameters, and a code for each literal, `2 i + (1 if negated)`.
-/

set_option maxRecDepth 100000
open Minimality.H16T.SAT Minimality.H29.SAT
namespace Minimality.H18.SAT

/-- Names, chunk 0. -/
noncomputable def namesCore0 : List W := prefix_terms% W V "
base kv 3 4 17 base ng kv 3 4 17 base fv 1 3 6 base ng fv 1 3 6 base fv 0 2 5 base ng fv 0 2 5 base ng kv 4 8 13 base
kv 4 8 13 base fv 1 2 4 base ng fv 1 2 4 base kv 4 9 12 base ng kv 4 9 12 base fv 2 5 6 base ng fv 2 5 6 base ng kv 3
2 20 base kv 3 2 20 base fv 7 0 5 base ng fv 7 0 5 base fv 6 1 4 base ng fv 6 1 4 base ng fv 5 1 5 base fv 5 1 5 base
ng fv 6 0 3 base fv 6 0 3 base fv 3 2 4 base ng fv 3 2 4 base fv 2 2 5 base ng fv 2 2 5 base fv 2 2 6 base ng fv 2 2 6
base fv 0 2 6 base ng fv 0 2 6 base fv 1 4 6 base ng fv 1 4 6 base fv 2 1 5 base ng fv 2 1 5 base fv 0 3 6 base ng fv
0 3 6 base fv 4 3 6 base ng fv 4 3 6 base fv 0 5 6 base ng fv 0 5 6 base gate T ng fv 0 5 6 T ng fv 2 1 5 base gate T
fv 0 5 6 T fv 2 1 5 base gate F gate T fv 0 5 6 T fv 2 1 5 F gate T ng fv 0 5 6 T ng fv 2 1 5 base gate T fv 0 5 6 T
ng fv 2 1 5 base gate F gate T fv 0 5 6 T ng fv 2 1 5 F gate T fv 2 1 5 T ng fv 0 5 6 base fv 5 0 5 base ng fv 5 0 5
base nv 1 2 5 base fv 5 0 1 base ng fv 5 0 1 base ng nv 1 2 5 base ng fv 6 0 4 base nv 1 2 6 base fv 6 0 4 base fv 6 0
1 base ng fv 6 0 1 base fv 1 3 4 base ng fv 1 3 4 base fv 7 0 1 base ng fv 7 0 1 base fv 7 2 5 base fv 3 1 4 base ng
fv 3 1 4 base nv 0 3 5 base ng nv 0 3 5 base gate T nv 0 3 5 T ng fv 1 4 6 base gate T fv 1 4 6 T ng nv 0 3 5 base
gate F gate T fv 1 4 6 T ng nv 0 3 5 F gate T nv 0 3 5 T ng fv 1 4 6 base fv 6 3 4 base ng fv 6 3 4 base fv 4 0 3 base
ng fv 4 0 3 base fv 1 2 6 base nv 1 6 7 base ng nv 1 6 7 base ng nv 0 6 7 base nv 0 6 7 base gate T ng fv 2 2 5 T ng
fv 3 1 4 base gate T fv 2 2 5 T fv 3 1 4 base gate F gate T fv 2 2 5 T fv 3 1 4 F gate T ng fv 2 2 5 T ng fv 3 1 4
base gate T fv 4 0 3 T ng fv 0 2 5 base gate T fv 0 2 5 T ng fv 4 0 3 base gate F gate T fv 0 2 5 T ng fv 4 0 3 F gate
T fv 4 0 3 T ng fv 0 2 5 base ng fv 5 0 3 base fv 5 0 3 base ng fv 6 1 3 base gate T ng fv 0 2 3 T ng fv 2 5 6 base ng
fv 0 2 3 base gate T fv 0 2 3 T fv 2 5 6 base gate F gate T fv 0 2 3 T fv 2 5 6 F gate T ng fv 0 2 3 T ng fv 2 5 6
base ng fv 7 1 5 base gate T ng fv 6 0 4 T ng nv 0 3 5 base gate T fv 6 0 4 T nv 0 3 5 base gate F gate T fv 6 0 4 T
nv 0 3 5 F gate T ng fv 6 0 4 T ng nv 0 3 5 base ng fv 0 3 5 base fv 0 3 5 base gate T fv 6 0 4 T ng fv 0 3 6 base
gate T fv 0 3 6 T ng fv 6 0 4 base gate F gate T fv 0 3 6 T ng fv 6 0 4 F gate T fv 6 0 4 T ng fv 0 3 6 base gate T ng
fv 1 4 6 T ng fv 4 0 3 base gate T fv 1 4 6 T fv 4 0 3 base gate F gate T fv 1 4 6 T fv 4 0 3 F gate T ng fv 1 4 6 T
ng fv 4 0 3 base gate T fv 5 0 5 T ng fv 2 1 5 base gate T fv 2 1 5 T ng fv 5 0 5 base gate F gate T fv 2 1 5 T ng fv
5 0 5 F gate T fv 5 0 5 T ng fv 2 1 5 base ng nv 1 2 6 base ng fv 1 2 6 base gate T fv 2 5 6 T ng fv 1 3 4 base gate T
fv 1 3 4 T ng fv 2 5 6 base gate F gate T fv 1 3 4 T ng fv 2 5 6 F gate T fv 2 5 6 T ng fv 1 3 4 base gate T nv 1 2 6
T ng fv 5 0 5 base gate T fv 5 0 5 T ng nv 1 2 6 base gate F gate T fv 5 0 5 T ng nv 1 2 6 F gate T nv 1 2 6 T ng fv 5
0 5 base gate T fv 1 3 4 T ng fv 6 0 3 base gate F gate T fv 1 3 4 T ng fv 6 0 3 F gate T fv 6 0 3 T ng fv 1 3 4 base
fv 7 1 5 base ng fv 1 2 3 base gate T fv 5 1 3 T ng fv 1 3 6 base gate T fv 1 3 6 T ng fv 5 1 3 base ng fv 5 1 3 base
gate F gate T fv 1 3 6 T ng fv 5 1 3 F gate T fv 5 1 3 T ng fv 1 3 6 base fv 1 2 3 base gate T ng fv 1 3 6 T ng fv 5 3
5 base gate T fv 1 3 6 T fv 5 3 5 base fv 5 3 5 base gate F gate T fv 1 3 6 T fv 5 3 5 F gate T ng fv 1 3 6 T ng fv 5
3 5 base gate T ng fv 5 0 5 T ng nv 1 6 7 base gate T fv 5 0 5 T nv 1 6 7 base gate F gate T fv 5 0 5 T nv 1 6 7 F
gate T ng fv 5 0 5 T ng nv 1 6 7 base gate T fv 5 0 5 T ng nv 1 6 7 base gate F gate T fv 5 0 5 T ng nv 1 6 7 F gate T
nv 1 6 7 T ng fv 5 0 5 base gate T fv 1 2 6 T fv 7 0 5 base gate F gate T fv 1 2 6 T fv 7 0 5 F gate T ng fv 1 2 6 T
ng fv 7 0 5 base gate T fv 7 0 5 T ng fv 1 2 6 base gate T fv 1 2 6 T ng fv 7 0 5 base gate F gate T fv 1 2 6 T ng fv
7 0 5 F gate T fv 7 0 5 T ng fv 1 2 6 base gate T ng fv 2 5 6 T ng fv 4 0 6 base ng fv 4 0 6 base gate T fv 2 5 6 T fv
4 0 6 base gate F gate T fv 2 5 6 T fv 4 0 6 F gate T ng fv 2 5 6 T ng fv 4 0 6 base tp 0 3 base tp 0 4 base tq 0 4
base tq 0 32 base tp 2 3 base tq 2 3 base tp 2 4 base tq 2 4 base tp 2 8 base tq 2 8 base tp 2 12 base tq 2 12 base tp
2 15 base tq 2 15 base tp 2 16 base tq 2 16 base tp 2 18 base tq 2 18 base tp 2 19 base tq 2 19 base tp 2 20 base tq 2
20 base tp 2 32 base tq 2 32 base tp 3 4 base tq 3 4 base tp 3 16 base tp 3 17 base tp 3 20 base tq 3 20 base tp 3 33
base tp 4 8 base tq 4 8 base tp 4 9 base tq 4 9 base tp 4 12 base tq 4 12 base tp 4 14 base tq 4 14 base tp 4 15 base
tq 4 15 base tp 4 16 base tq 4 16 base tp 4 17 base tq 4 17 base tp 4 18 base tq 4 18 base tp 4 19 base tq 4 19 base
tp 4 20 base tq 4 20 base tp 4 32 base tq 4 32 base tp 5 12 base tq 5 12 base tp 5 17 base tq 5 17 base tp 5 20"

/-- Names, chunk 1. -/
noncomputable def namesCore1 : List W := prefix_terms% W V "
base tq 5 20 base tp 8 18 base tq 8 18 base tp 8 20 base tq 8 20 base tp 8 32 base tq 8 32 base tp 9 20 base tp 12 14
base tq 12 14 base tp 12 15 base tp 12 16 base tq 12 16 base tp 12 18 base tq 12 18 base tp 12 20 base tq 12 20 base
tp 12 32 base tq 12 32 base tp 13 20 base tq 13 20 base tp 13 32 base tq 13 32 base tp 14 20 base tp 14 32 base tq 14
32 base tp 15 20 base tq 15 20 base tp 15 32 base tq 15 32 base tq 15 33 base tp 16 20 base tq 16 20 base tp 16 32
base tq 16 32 base tp 17 18 base tq 17 18 base tp 17 20 base tq 17 20 base tp 17 32 base tq 17 32 base tp 18 20 base
tq 18 20 base tp 18 32 base tq 18 32 base tp 19 20 base tq 19 20 base tq 20 30 base tp 20 32 base tq 20 32 base tp 30
30 base tp 32 32 base tp 33 33 base tp 0 2 base tq 0 9 base tp 0 16 base tp 0 9 base tq 0 8 base tp 0 15 base tp 0 13
base tq 0 20 base gate T ng fv 3 1 4 T ng kv 3 2 20 base gate T fv 3 1 4 T kv 3 2 20 base gate F gate T fv 3 1 4 T kv
3 2 20 F gate T ng fv 3 1 4 T ng kv 3 2 20 base tp 0 8 base gate T ng fv 3 2 4 T ng kv 3 4 17 base gate T fv 3 2 4 T
kv 3 4 17 base gate F gate T fv 3 2 4 T kv 3 4 17 F gate T ng fv 3 2 4 T ng kv 3 4 17 base gate T fv 3 2 4 T ng kv 3 4
17 base gate T kv 3 4 17 T ng fv 3 2 4 base gate F gate T fv 3 2 4 T ng kv 3 4 17 F gate T kv 3 4 17 T ng fv 3 2 4
base tq 0 12 base gate F gate T fv 1 2 4 T tp 0 8 F gate T ng fv 1 2 4 T tq 0 8 base gate T kv 4 9 12 T ng fv 4 3 6
base gate F gate T fv 4 3 6 T ng kv 4 9 12 F gate T kv 4 9 12 T ng fv 4 3 6 base gate T ng kv 4 8 13 T tq 0 6 base
gate T kv 4 8 13 T tp 0 6 base gate F gate T kv 4 8 13 T tp 0 6 F gate T ng kv 4 8 13 T tq 0 6 base gate T ng lv 0 4 5
1 2 T tq 0 2 base ng lv 0 4 5 1 2 base gate T lv 0 4 5 1 2 T tp 0 2 base gate F gate T lv 0 4 5 1 2 T tp 0 2 F gate T
ng lv 0 4 5 1 2 T tq 0 2 base gate T fv 3 1 4 T tq 0 9 base gate T ng fv 3 1 4 T tp 0 9 base gate F gate T fv 3 1 4 T
tq 0 9 F gate T ng fv 3 1 4 T tp 0 9 base tq 0 17 base lv 1 3 4 5 6 base tq 1 13 base tp 1 8 base gate T ng fv 0 2 5 T
tq 1 5 base gate T fv 0 2 5 T tp 1 5 base gate F gate T fv 0 2 5 T tp 1 5 F gate T ng fv 0 2 5 T tq 1 5 base gate T ng
fv 0 2 5 T tq 1 6 base tq 1 6 base gate T fv 0 2 5 T tp 1 6 base gate F gate T fv 0 2 5 T tp 1 6 F gate T ng fv 0 2 5
T tq 1 6 base gate T ng fv 0 2 5 T tp 1 11 base tp 1 11 base gate T fv 0 2 5 T tq 1 11 base gate F gate T fv 0 2 5 T
tq 1 11 F gate T ng fv 0 2 5 T tp 1 11 base gate T fv 0 2 5 T tp 1 18 base gate T ng fv 0 2 5 T tq 1 18 base gate F
gate T fv 0 2 5 T tp 1 18 F gate T ng fv 0 2 5 T tq 1 18 base gate T fv 1 2 6 T tq 1 8 base gate T ng fv 1 2 6 T tp 1
8 base gate F gate T fv 1 2 6 T tq 1 8 F gate T ng fv 1 2 6 T tp 1 8 base tq 1 4 base tp 1 13 base tp 1 14 base gate T
fv 6 0 1 T tp 1 13 base gate T ng fv 6 0 1 T tq 1 13 base gate F gate T fv 6 0 1 T tp 1 13 F gate T ng fv 6 0 1 T tq 1
13 base tp 1 2 base gate T ng fv 2 2 6 T tp 1 19 base tp 1 19 base gate T fv 2 2 6 T tq 1 19 base gate F gate T fv 2 2
6 T tq 1 19 F gate T ng fv 2 2 6 T tp 1 19 base gate T ng lv 0 4 5 1 2 T tp 1 11 base gate F gate T lv 0 4 5 1 2 T tq
1 11 F gate T ng lv 0 4 5 1 2 T tp 1 11 base gate T ng fv 5 0 5 T tp 1 8 base gate T fv 5 0 5 T tq 1 8 base gate F
gate T fv 5 0 5 T tq 1 8 F gate T ng fv 5 0 5 T tp 1 8 base gate T ng fv 5 0 5 T tp 1 20 base gate T fv 5 0 5 T tq 1
20 base gate F gate T fv 5 0 5 T tq 1 20 F gate T ng fv 5 0 5 T tp 1 20 base tq 1 30 base tp 2 6 base tq 2 13 base
gate T ng kv 3 2 20 T tp 2 16 base gate T kv 3 2 20 T tq 2 16 base gate F gate T kv 3 2 20 T tq 2 16 F gate T ng kv 3
2 20 T tp 2 16 base tq 2 6 base gate T ng fv 0 5 6 T tp 2 13 base tp 2 13 base gate T fv 0 5 6 T tq 2 13 base gate F
gate T fv 0 5 6 T tq 2 13 F gate T ng fv 0 5 6 T tp 2 13 base gate T fv 1 2 4 T tq 2 6 base gate T ng fv 1 2 4 T tp 2
6 base gate F gate T fv 1 2 4 T tq 2 6 F gate T ng fv 1 2 4 T tp 2 6 base tq 2 9 base gate T ng fv 1 3 4 T tq 2 4 base
gate T fv 1 3 4 T tp 2 4 base gate F gate T fv 1 3 4 T tp 2 4 F gate T ng fv 1 3 4 T tq 2 4 base gate T fv 1 3 6 T tq
2 9 base gate T ng fv 1 3 6 T tp 2 9 base gate F gate T fv 1 3 6 T tq 2 9 F gate T ng fv 1 3 6 T tp 2 9 base gate T fv
1 3 4 T tq 2 12 base gate T ng fv 1 3 4 T tp 2 12 base gate F gate T fv 1 3 4 T tq 2 12 F gate T ng fv 1 3 4 T tp 2 12
base gate T fv 1 3 4 T tp 2 19 base gate F gate T fv 1 3 4 T tp 2 19 F gate T ng fv 1 3 4 T tq 2 19 base tp 2 9 base
gate T fv 4 0 3 T tp 1 2 base gate F gate T fv 4 0 3 T tp 1 2 F gate T ng fv 4 0 3 T tq 1 2 base gate T ng fv 5 0 3 T
tp 2 3 base gate T fv 5 0 3 T tq 2 3 base gate F gate T fv 5 0 3 T tq 2 3 F gate T ng fv 5 0 3 T tp 2 3 base gate T fv
4 0 3 T tq 2 4 base gate T ng fv 4 0 3 T tp 2 4 base gate F gate T fv 4 0 3 T tq 2 4 F gate T ng fv 4 0 3 T tp 2 4
base gate T fv 3 1 4 T tp 2 15 base gate T ng fv 3 1 4 T tq 2 15 base gate F gate T fv 3 1 4 T tp 2 15 F gate T ng fv
3 1 4 T tq 2 15 base gate T fv 3 1 4 T tq 2 16 base gate F gate T fv 3 1 4 T tq 2 16 F gate T ng fv 3 1 4 T tp 2 16
base gate T fv 3 2 4 T tp 2 13 base gate T ng fv 3 2 4 T tq 2 13 base gate F gate T fv 3 2 4 T tp 2 13 F gate T ng fv
3 2 4 T tq 2 13 base gate T fv 3 2 4 T tq 2 18 base gate T ng fv 3 2 4 T tp 2 18 base gate F gate T fv 3 2 4 T tq 2 18
F gate T ng fv 3 2 4 T tp 2 18 base gate T fv 4 0 3 T tp 2 20 base gate T ng fv 4 0 3 T tq 2 20 base gate F gate T fv
4 0 3 T tp 2 20 F gate T ng fv 4 0 3 T tq 2 20 base gate T fv 6 0 3 T tp 2 15 base gate T ng fv 6 0 3 T tq 2 15 base
gate F gate T fv 6 0 3 T tp 2 15 F gate T ng fv 6 0 3 T tq 2 15 base gate T ng fv 4 3 6 T tp 2 3 base gate T fv 4 3 6
T tq 2 3 base gate F gate T fv 4 3 6 T tq 2 3 F gate T ng fv 4 3 6 T tp 2 3 base gate T ng lv 2 3 5 4 6 T tp 2 20 base
ng lv 2 3 5 4 6 base gate F gate T lv 2 3 5 4 6 T tq 2 20 F gate T ng lv 2 3 5 4 6 T tp 2 20 base tq 2 25 base tq 2 30
base tq 2 31 base tp 3 5 base gate T fv 1 3 4 T tp 3 4 base gate F gate T fv 1 3 4 T tp 3 4 F gate T ng fv 1 3 4 T tq
3 4 base tq 3 18 base gate T ng kv 4 8 13 T tq 3 4 base gate T kv 4 8 13 T tp 3 4 base gate F gate T kv 4 8 13 T tp 3
4 F gate T ng kv 4 8 13 T tq 3 4 base gate T ng kv 4 8 13 T tq 3 5 base gate T kv 4 8 13 T tp 3 5 base gate F gate T
kv 4 8 13 T tp 3 5 F gate T ng kv 4 8 13 T tq 3 5 base gate T kv 4 8 13 T tq 3 11 base gate T ng kv 4 8 13 T tp 3 11
base tp 3 11 base gate F gate T kv 4 8 13 T tq 3 11 F gate T ng kv 4 8 13 T tp 3 11"

/-- Names, chunk 2. -/
noncomputable def namesCore2 : List W := prefix_terms% W V "
base gate T ng fv 2 5 6 T tp 3 4 base gate F gate T fv 2 5 6 T tq 3 4 F gate T ng fv 2 5 6 T tp 3 4 base gate T fv 3 1
4 T tq 3 4 base gate T ng fv 3 1 4 T tp 3 4 base gate F gate T fv 3 1 4 T tq 3 4 F gate T ng fv 3 1 4 T tp 3 4 base
gate T fv 3 1 4 T tp 3 4 base gate F gate T fv 3 1 4 T tp 3 4 F gate T ng fv 3 1 4 T tq 3 4 base gate T fv 4 0 3 T tq
3 4 base gate F gate T fv 4 0 3 T tq 3 4 F gate T ng fv 4 0 3 T tp 3 4 base gate T fv 4 0 3 T tp 3 4 base gate T ng fv
4 0 3 T tq 3 4 base gate F gate T fv 4 0 3 T tp 3 4 F gate T ng fv 4 0 3 T tq 3 4 base gate T fv 3 2 4 T tq 3 20 base
gate T ng fv 3 2 4 T tp 3 20 base gate F gate T fv 3 2 4 T tq 3 20 F gate T ng fv 3 2 4 T tp 3 20 base gate T ng fv 4
0 3 T tp 3 16 base gate F gate T fv 4 0 3 T tq 3 16 F gate T ng fv 4 0 3 T tp 3 16 base gate T fv 4 0 3 T tp 3 17 base
gate T ng fv 4 0 3 T tq 3 17 base gate F gate T fv 4 0 3 T tp 3 17 F gate T ng fv 4 0 3 T tq 3 17 base gate T ng fv 4
0 3 T tq 3 18 base gate F gate T fv 4 0 3 T tp 3 18 F gate T ng fv 4 0 3 T tq 3 18 base tp 3 25 base tp 3 30 base tp 3
32 base tq 3 32 base tp 4 11 base tp 4 5 base tq 4 6 base tp 4 6 base tq 4 10 base tq 4 11 base tq 4 13 base tq 4 7
base gate T ng fv 0 2 5 T tp 4 6 base gate T fv 0 2 5 T tq 4 6 base gate F gate T fv 0 2 5 T tq 4 6 F gate T ng fv 0 2
5 T tp 4 6 base gate T ng fv 0 5 6 T tq 4 15 base gate T fv 0 5 6 T tp 4 15 base gate F gate T fv 0 5 6 T tp 4 15 F
gate T ng fv 0 5 6 T tq 4 15 base gate T fv 1 2 4 T tp 4 8 base gate T ng fv 1 2 4 T tq 4 8 base gate F gate T fv 1 2
4 T tp 4 8 F gate T ng fv 1 2 4 T tq 4 8 base tp 4 13 base gate T ng fv 1 2 4 T tq 4 14 base gate F gate T fv 1 2 4 T
tp 4 14 F gate T ng fv 1 2 4 T tq 4 14 base gate F gate F gate T fv 3 2 4 T kv 3 4 17 F gate T ng fv 3 2 4 T ng kv 3 4
17 T tp 0 4 base gate F gate F gate T fv 3 2 4 T ng kv 3 4 17 F gate T kv 3 4 17 T ng fv 3 2 4 T tq 0 4 base gate F
gate F gate F gate T fv 3 2 4 T kv 3 4 17 F gate T ng fv 3 2 4 T ng kv 3 4 17 T tp 0 4 F gate F gate F gate T fv 3 2 4
T ng kv 3 4 17 F gate T kv 3 4 17 T ng fv 3 2 4 T tq 0 4 base gate T fv 1 3 6 T tp 4 12 base gate T ng fv 1 3 6 T tq 4
12 base gate F gate T fv 1 3 6 T tp 4 12 F gate T ng fv 1 3 6 T tq 4 12 base gate T fv 1 2 4 T tp 4 17 base gate F
gate T fv 1 2 4 T tp 4 17 F gate T ng fv 1 2 4 T tq 4 17 base mv 0 12 17 base gate T ng fv 1 2 4 T tq 4 19 base gate F
gate T fv 1 2 4 T tp 4 19 F gate T ng fv 1 2 4 T tq 4 19 base gate T ng fv 1 2 6 T tq 4 20 base gate F gate T fv 1 2 6
T tp 4 20 F gate T ng fv 1 2 6 T tq 4 20 base gate T ng fv 1 3 6 T tp 4 20 base gate T fv 1 3 6 T tq 4 20 base gate F
gate T fv 1 3 6 T tq 4 20 F gate T ng fv 1 3 6 T tp 4 20 base gate T fv 6 0 1 T tq 4 8 base gate T ng fv 6 0 1 T tp 4
8 base gate F gate T fv 6 0 1 T tq 4 8 F gate T ng fv 6 0 1 T tp 4 8 base gate T ng lv 0 2 6 1 5 T tq 4 8 base gate T
lv 0 2 6 1 5 T tp 4 8 base gate F gate T lv 0 2 6 1 5 T tp 4 8 F gate T ng lv 0 2 6 1 5 T tq 4 8 base gate F gate T kv
4 8 13 T tq 4 9 F gate T ng kv 4 8 13 T tp 4 9 base gate T kv 4 8 13 T tq 4 12 base gate F gate T kv 4 8 13 T tq 4 12
F gate T ng kv 4 8 13 T tp 4 12 base gate T fv 2 1 5 T tq 4 6 base gate T ng fv 2 1 5 T tp 4 6 base gate F gate T fv 2
1 5 T tq 4 6 F gate T ng fv 2 1 5 T tp 4 6 base gate T fv 2 1 5 T tq 4 8 base gate T ng fv 2 1 5 T tp 4 8 base gate F
gate T fv 2 1 5 T tq 4 8 F gate T ng fv 2 1 5 T tp 4 8 base gate T fv 2 5 6 T tq 4 12 base gate T ng fv 2 5 6 T tp 4
12 base gate F gate T fv 2 5 6 T tq 4 12 F gate T ng fv 2 5 6 T tp 4 12 base gate T fv 2 5 6 T tp 4 12 base gate T ng
fv 2 5 6 T tq 4 12 base gate F gate T fv 2 5 6 T tp 4 12 F gate T ng fv 2 5 6 T tq 4 12 base gate T fv 2 5 6 T tq 4 15
base gate T ng fv 2 5 6 T tp 4 15 base gate F gate T fv 2 5 6 T tq 4 15 F gate T ng fv 2 5 6 T tp 4 15 base gate T fv
2 5 6 T tp 4 19 base gate T ng fv 2 5 6 T tq 4 19 base gate F gate T fv 2 5 6 T tp 4 19 F gate T ng fv 2 5 6 T tq 4 19
base gate T fv 3 1 4 T tq 4 9 base gate T ng fv 3 1 4 T tp 4 9 base gate F gate T fv 3 1 4 T tq 4 9 F gate T ng fv 3 1
4 T tp 4 9 base gate T fv 3 1 4 T tp 4 9 base gate F gate T fv 3 1 4 T tp 4 9 F gate T ng fv 3 1 4 T tq 4 9 base gate
T ng fv 3 2 4 T tq 4 8 base gate T fv 3 2 4 T tp 4 8 base gate F gate T fv 3 2 4 T tp 4 8 F gate T ng fv 3 2 4 T tq 4
8 base gate T ng fv 3 2 4 T tp 4 8 base gate T fv 3 2 4 T tq 4 8 base gate F gate T fv 3 2 4 T tq 4 8 F gate T ng fv 3
2 4 T tp 4 8 base gate T fv 3 1 4 T tq 4 12 base gate T ng fv 3 1 4 T tp 4 12 base gate F gate T fv 3 1 4 T tq 4 12 F
gate T ng fv 3 1 4 T tp 4 12 base gate F gate T fv 3 1 4 T tq 4 15 F gate T ng fv 3 1 4 T tp 4 15 base gate T fv 3 1 4
T tp 4 16 base gate F gate T fv 3 1 4 T tp 4 16 F gate T ng fv 3 1 4 T tq 4 16 base gate T fv 3 1 4 T tp 4 18 base
gate T ng fv 3 1 4 T tq 4 18 base gate F gate T fv 3 1 4 T tp 4 18 F gate T ng fv 3 1 4 T tq 4 18 base gate T fv 3 2 4
T tq 4 18 base gate T ng fv 3 2 4 T tp 4 18 base gate F gate T fv 3 2 4 T tq 4 18 F gate T ng fv 3 2 4 T tp 4 18 base
gate T fv 3 2 4 T tp 4 20 base gate T ng fv 3 2 4 T tq 4 20 base gate F gate T fv 3 2 4 T tp 4 20 F gate T ng fv 3 2 4
T tq 4 20 base gate F gate T fv 4 0 3 T tq 4 6 F gate T ng fv 4 0 3 T tp 4 6 base gate T fv 4 0 3 T tq 4 8 base gate T
ng fv 4 0 3 T tp 4 8 base gate F gate T fv 4 0 3 T tq 4 8 F gate T ng fv 4 0 3 T tp 4 8 base gate T fv 4 0 3 T tq 4 9
base gate T ng fv 4 0 3 T tp 4 9 base gate F gate T fv 4 0 3 T tq 4 9 F gate T ng fv 4 0 3 T tp 4 9 base gate T fv 4 0
3 T tq 4 12 base gate F gate T fv 4 0 3 T tq 4 12 F gate T ng fv 4 0 3 T tp 4 12 base gate T ng fv 5 0 3 T tp 4 15
base gate T fv 5 0 3 T tq 4 15 base gate F gate T fv 5 0 3 T tq 4 15 F gate T ng fv 5 0 3 T tp 4 15 base ng lv 0 2 4 5
6 base fv 4 0 6 base gate T ng fv 4 3 6 T tp 4 18 base gate F gate T fv 4 3 6 T tq 4 18 F gate T ng fv 4 3 6 T tp 4 18
base gate T fv 6 1 4 T tp 4 9 base gate F gate T fv 6 1 4 T tp 4 9 F gate T ng fv 6 1 4 T tq 4 9 base gate T ng lv 2 3
5 4 6 T tp 4 17 base gate T lv 2 3 5 4 6 T tq 4 17 base gate F gate T lv 2 3 5 4 6 T tq 4 17 F gate T ng lv 2 3 5 4 6
T tp 4 17 base gate T ng lv 4 5 6 2 3 T tq 4 14 base ng lv 4 5 6 2 3 base gate F gate T lv 4 5 6 2 3 T tp 4 14 F gate
T ng lv 4 5 6 2 3 T tq 4 14 base tq 4 21 base tp 4 21 base tp 4 22 base tq 4 24 base tp 4 25 base tq 4 25 base tq 4 27
base tq 4 30 base tp 4 30 base tq 4 33 base tp 5 9 base tp 5 8 base gate T ng kv 3 2 20 T tp 5 12 base gate F gate T
kv 3 2 20 T tq 5 12 F gate T ng kv 3 2 20 T tp 5 12 base gate T ng fv 0 5 6 T tp 5 12 base gate T fv 0 5 6 T tq 5 12
base gate F gate T fv 0 5 6 T tq 5 12 F gate T ng fv 0 5 6 T tp 5 12 base tq 5 13 base tq 5 18 base tq 5 32 base tp 5
32 base tp 6 11 base tq 6 10 base tq 6 7 base tq 6 17 base tp 6 8 base tq 6 13 base tp 6 12 base tq 6 9 base gate T ng
fv 0 2 5 T tq 6 10 base gate T fv 0 2 5 T tp 6 10 base gate F gate T fv 0 2 5 T tp 6 10 F gate T ng fv 0 2 5 T tq 6 10
base tp 6 20 base gate T ng fv 1 4 6 T tq 6 20 base gate T fv 1 4 6 T tp 6 20 base gate F gate T fv 1 4 6 T tp 6 20 F
gate T ng fv 1 4 6 T tq 6 20 base tp 6 9 base tq 6 12 base gate T ng fv 5 0 3 T tq 6 17 base gate F gate T fv 5 0 3 T
tp 6 17 F gate T ng fv 5 0 3 T tq 6 17 base tq 6 19 base gate T ng fv 4 3 6 T tq 6 12 base gate F gate T fv 4 3 6 T tp
6 12 F gate T ng fv 4 3 6 T tq 6 12 base tp 6 25 base tp 6 30 base tq 6 32 base tp 6 33 base tp 7 8 base tq 7 15 base
tp 7 12 base tq 7 8 base tp 7 13 base tq 7 13 base gate T fv 6 1 4 T tq 7 12 base gate T ng fv 6 1 4 T tp 7 12 base
gate F gate T fv 6 1 4 T tq 7 12 F gate T ng fv 6 1 4 T tp 7 12 base tq 8 9 base tp 8 9 base tp 8 13 base tp 8 16 base
tq 8 16"

/-- Names, chunk 3. -/
noncomputable def namesCore3 : List W := prefix_terms% W V "
base tq 8 17 base tp 8 17 base tp 8 12 base tp 8 10 base tp 8 14 base tq 8 19 base tq 8 15 base tp 8 11 base tq 8 12
base tq 8 13 base tq 8 11 base tq 8 14 base tp 8 19 base gate T ng kv 3 2 20 T tq 8 17 base gate T kv 3 2 20 T tp 8 17
base gate F gate T kv 3 2 20 T tp 8 17 F gate T ng kv 3 2 20 T tq 8 17 base gate T fv 1 2 4 T tq 8 9 base gate T ng fv
1 2 4 T tp 8 9 base gate F gate T fv 1 2 4 T tq 8 9 F gate T ng fv 1 2 4 T tp 8 9 base gate T ng fv 1 2 4 T tq 8 20
base gate T fv 1 2 4 T tp 8 20 base gate F gate T fv 1 2 4 T tp 8 20 F gate T ng fv 1 2 4 T tq 8 20 base gate T fv 1 2
6 T tq 8 13 base gate T ng fv 1 2 6 T tp 8 13 base gate F gate T fv 1 2 6 T tq 8 13 F gate T ng fv 1 2 6 T tp 8 13
base gate T fv 5 0 1 T tq 8 13 base gate T ng fv 5 0 1 T tp 8 13 base gate F gate T fv 5 0 1 T tq 8 13 F gate T ng fv
5 0 1 T tp 8 13 base gate T ng fv 5 0 1 T tq 8 17 base gate F gate T fv 5 0 1 T tp 8 17 F gate T ng fv 5 0 1 T tq 8 17
base gate T ng fv 5 0 1 T tq 8 19 base gate F gate T fv 5 0 1 T tp 8 19 F gate T ng fv 5 0 1 T tq 8 19 base gate T kv
3 4 17 T tp 8 20 base gate F gate T kv 3 4 17 T tp 8 20 F gate T ng kv 3 4 17 T tq 8 20 base gate T fv 3 2 4 T tq 8 14
base gate T ng fv 3 2 4 T tp 8 14 base gate F gate T fv 3 2 4 T tq 8 14 F gate T ng fv 3 2 4 T tp 8 14 base gate T fv
3 2 4 T tp 8 14 base gate F gate T fv 3 2 4 T tp 8 14 F gate T ng fv 3 2 4 T tq 8 14 base gate T fv 3 2 4 T tp 8 16
base gate F gate T fv 3 2 4 T tp 8 16 F gate T ng fv 3 2 4 T tq 8 16 base gate T fv 3 2 4 T tp 8 20 base gate T ng fv
3 2 4 T tq 8 20 base gate F gate T fv 3 2 4 T tp 8 20 F gate T ng fv 3 2 4 T tq 8 20 base gate T ng fv 7 0 5 T tp 8 20
base gate F gate T fv 7 0 5 T tq 8 20 F gate T ng fv 7 0 5 T tp 8 20 base gate T fv 7 0 5 T tp 8 20 base gate T ng fv
7 0 5 T tq 8 20 base gate F gate T fv 7 0 5 T tp 8 20 F gate T ng fv 7 0 5 T tq 8 20 base gate T ng fv 5 1 5 T tp 8 12
base gate T fv 5 1 5 T tq 8 12 base gate F gate T fv 5 1 5 T tq 8 12 F gate T ng fv 5 1 5 T tp 8 12 base tp 8 25 base
tq 8 25 base tp 8 27 base tp 8 33 base tp 7 9 base tp 9 13 base tq 9 13 base tp 1 9 base tp 9 11 base tp 9 19 base tp
9 10 base tq 9 16 base tp 9 17 base tp 9 14 base gate T ng fv 1 2 3 T tq 9 13 base gate T fv 1 2 3 T tp 9 13 base gate
F gate T fv 1 2 3 T tp 9 13 F gate T ng fv 1 2 3 T tq 9 13 base gate T ng fv 7 1 5 T tq 0 9 base gate T fv 7 1 5 T tp
0 9 base gate F gate T fv 7 1 5 T tp 0 9 F gate T ng fv 7 1 5 T tq 0 9 base tq 9 12 base gate T ng kv 4 8 13 T tq 9 16
base gate T kv 4 8 13 T tp 9 16 base gate F gate T kv 4 8 13 T tp 9 16 F gate T ng kv 4 8 13 T tq 9 16 base gate T ng
lv 0 2 5 3 6 T tq 9 16 base gate T lv 0 2 5 3 6 T tp 9 16 base lv 0 2 5 3 6 base gate F gate T lv 0 2 5 3 6 T tp 9 16
F gate T ng lv 0 2 5 3 6 T tq 9 16 base tp 9 18 base gate T fv 3 1 4 T tq 9 13 base gate T ng fv 3 1 4 T tp 9 13 base
gate F gate T fv 3 1 4 T tq 9 13 F gate T ng fv 3 1 4 T tp 9 13 base gate T fv 3 1 4 T tp 9 14 base gate T ng fv 3 1 4
T tq 9 14 base gate F gate T fv 3 1 4 T tp 9 14 F gate T ng fv 3 1 4 T tq 9 14 base gate T fv 3 2 4 T tp 9 19 base
gate T ng fv 3 2 4 T tq 9 19 base gate F gate T fv 3 2 4 T tp 9 19 F gate T ng fv 3 2 4 T tq 9 19 base tq 9 15 base tp
9 21 base tq 9 28 base tq 9 32 base tp 9 32 base tp 9 33 base tq 10 13 base gate T ng fv 5 0 1 T tq 10 12 base gate T
fv 5 0 1 T tp 10 12 base gate F gate T fv 5 0 1 T tp 10 12 F gate T ng fv 5 0 1 T tq 10 12 base tp 11 20 base tq 11 19
base gate T fv 0 2 6 T tp 11 19 base gate T ng fv 0 2 6 T tq 11 19 base gate F gate T fv 0 2 6 T tp 11 19 F gate T ng
fv 0 2 6 T tq 11 19 base tp 11 12 base tp 11 13 base tq 11 14 base tq 11 32 base tq 11 33 base tq 1 12 base tp 12 17
base tq 10 12 base tp 12 13 base tq 12 19 base tq 12 13 base tp 12 19 base tq 12 17 base gate T ng br 0 1 2 6 T tq 12
19 base ng br 0 1 2 6 base gate T br 0 1 2 6 T tp 12 19 base gate F gate T br 0 1 2 6 T tp 12 19 F gate T ng br 0 1 2
6 T tq 12 19 base gate T fv 3 2 4 T tq 0 12 base gate F gate T fv 3 2 4 T tq 0 12 F gate T ng fv 3 2 4 T tp 0 12 base
gate T ng kv 3 2 20 T tp 12 16 base gate F gate T kv 3 2 20 T tq 12 16 F gate T ng kv 3 2 20 T tp 12 16 base gate T ng
fv 0 2 6 T tp 12 13 base gate T fv 0 2 6 T tq 12 13 base gate F gate T fv 0 2 6 T tq 12 13 F gate T ng fv 0 2 6 T tp
12 13 base gate T fv 0 5 6 T tp 12 14 base gate F gate T fv 0 5 6 T tp 12 14 F gate T ng fv 0 5 6 T tq 12 14 base gate
T fv 0 5 6 T tq 12 14 base gate F gate T fv 0 5 6 T tq 12 14 F gate T ng fv 0 5 6 T tp 12 14 base gate T fv 0 2 6 T tq
12 20 base gate T ng fv 0 2 6 T tp 12 20 base gate F gate T fv 0 2 6 T tq 12 20 F gate T ng fv 0 2 6 T tp 12 20 base
gate T fv 0 2 6 T tp 12 20 base gate T ng fv 0 2 6 T tq 12 20 base gate F gate T fv 0 2 6 T tp 12 20 F gate T ng fv 0
2 6 T tq 12 20 base gate T ng fv 1 2 6 T tq 12 20 base gate T fv 1 2 6 T tp 12 20 base gate F gate T fv 1 2 6 T tp 12
20 F gate T ng fv 1 2 6 T tq 12 20 base gate T ng fv 1 2 6 T tp 12 20 base gate T fv 1 2 6 T tq 12 20 base gate F gate
T fv 1 2 6 T tq 12 20 F gate T ng fv 1 2 6 T tp 12 20 base gate T fv 2 2 6 T tq 12 13 base gate T ng fv 2 2 6 T tp 12
13 base gate F gate T fv 2 2 6 T tq 12 13 F gate T ng fv 2 2 6 T tp 12 13 base gate T fv 2 5 6 T tq 12 13 base gate T
ng fv 2 5 6 T tp 12 13 base gate F gate T fv 2 5 6 T tq 12 13 F gate T ng fv 2 5 6 T tp 12 13 base gate T ng fv 2 2 5
T tq 12 20 base gate T fv 2 2 5 T tp 12 20 base gate F gate T fv 2 2 5 T tp 12 20 F gate T ng fv 2 2 5 T tq 12 20 base
gate T fv 2 5 6 T tp 12 14 base gate T ng fv 2 5 6 T tq 12 14 base gate F gate T fv 2 5 6 T tp 12 14 F gate T ng fv 2
5 6 T tq 12 14 base gate T ng fv 2 2 6 T tp 12 20 base gate T fv 2 2 6 T tq 12 20 base gate F gate T fv 2 2 6 T tq 12
20 F gate T ng fv 2 2 6 T tp 12 20 base gate T fv 3 2 4 T tp 7 12 base gate F gate T fv 3 2 4 T tp 7 12 F gate T ng fv
3 2 4 T tq 7 12 base gate T ng fv 3 2 4 T tq 8 12 base gate T fv 3 2 4 T tp 8 12 base gate F gate T fv 3 2 4 T tp 8 12
F gate T ng fv 3 2 4 T tq 8 12 base gate T fv 3 1 4 T tp 12 16 base gate T ng fv 3 1 4 T tq 12 16 base gate F gate T
fv 3 1 4 T tp 12 16 F gate T ng fv 3 1 4 T tq 12 16 base gate T fv 3 1 4 T tq 12 20 base gate T ng fv 3 1 4 T tp 12 20
base gate F gate T fv 3 1 4 T tq 12 20 F gate T ng fv 3 1 4 T tp 12 20 base gate T fv 3 2 4 T tq 12 14 base gate T ng
fv 3 2 4 T tp 12 14 base gate F gate T fv 3 2 4 T tq 12 14 F gate T ng fv 3 2 4 T tp 12 14 base gate T fv 4 0 3 T tq
12 20 base gate T ng fv 4 0 3 T tp 12 20 base gate F gate T fv 4 0 3 T tq 12 20 F gate T ng fv 4 0 3 T tp 12 20 base
gate T ng fv 5 0 5 T tq 12 20 base gate T fv 5 0 5 T tp 12 20 base gate F gate T fv 5 0 5 T tp 12 20 F gate T ng fv 5
0 5 T tq 12 20 base gate T ng fv 5 0 5 T tp 12 20 base gate T fv 5 0 5 T tq 12 20 base gate F gate T fv 5 0 5 T tq 12
20 F gate T ng fv 5 0 5 T tp 12 20 base gate T fv 4 3 6 T tq 12 20 base gate T ng fv 4 3 6 T tp 12 20 base gate F gate
T fv 4 3 6 T tq 12 20 F gate T ng fv 4 3 6 T tp 12 20 base gate F gate F gate T fv 4 3 6 T ng kv 4 9 12 F gate T kv 4
9 12 T ng fv 4 3 6 T tq 6 12 base gate F gate F gate F gate T fv 4 3 6 T kv 4 9 12 F gate T ng fv 4 3 6 T ng kv 4 9 12
T tp 6 12 F gate F gate F gate T fv 4 3 6 T ng kv 4 9 12 F gate T kv 4 9 12 T ng fv 4 3 6 T tq 6 12 base gate F gate T
fv 4 3 6 T tp 9 12 F gate T ng fv 4 3 6 T tq 9 12 base gate T fv 7 1 5 T tq 12 20 base gate T ng fv 7 1 5 T tp 12 20
base gate F gate T fv 7 1 5 T tq 12 20 F gate T ng fv 7 1 5 T tp 12 20 base gate T fv 6 3 4 T tq 12 19 base gate T ng
fv 6 3 4 T tp 12 19 base gate F gate T fv 6 3 4 T tq 12 19 F gate T ng fv 6 3 4 T tp 12 19 base tp 12 21 base tp 12 22
base tq 12 23 base tp 12 23 base tp 12 25"

/-- Names, chunk 4. -/
noncomputable def namesCore4 : List W := prefix_terms% W V "
base tq 12 25 base tp 12 27 base tq 12 27 base tp 12 30 base tq 12 30 base tp 12 31 base tq 12 31 base tq 12 33 base
tp 12 35 base tq 12 35 base tq 13 17 base tq 13 15 base tq 13 14 base tp 13 14 base tq 13 18 base tp 13 18 base gate T
ng fv 1 2 6 T tp 13 20 base gate T fv 1 2 6 T tq 13 20 base gate F gate T fv 1 2 6 T tq 13 20 F gate T ng fv 1 2 6 T
tp 13 20 base tq 13 19 base gate T fv 3 1 4 T tq 13 18 base gate T ng fv 3 1 4 T tp 13 18 base gate F gate T fv 3 1 4
T tq 13 18 F gate T ng fv 3 1 4 T tp 13 18 base gate T fv 3 2 4 T tq 13 15 base gate F gate T fv 3 2 4 T tq 13 15 F
gate T ng fv 3 2 4 T tp 13 15 base gate T fv 3 2 4 T tq 13 20 base gate F gate T fv 3 2 4 T tq 13 20 F gate T ng fv 3
2 4 T tp 13 20 base gate T fv 3 2 4 T tp 13 20 base gate F gate T fv 3 2 4 T tp 13 20 F gate T ng fv 3 2 4 T tq 13 20
base tq 13 21 base tq 13 25 base tq 13 27 base tq 13 30 base tq 14 15 base tq 14 19 base tp 14 19 base tq 14 16 base
gate T fv 1 2 6 T tq 4 14 base gate F gate T fv 1 2 6 T tq 4 14 F gate T ng fv 1 2 6 T tp 4 14 base tp 14 18 base gate
T fv 3 1 4 T tp 14 18 base gate T ng fv 3 1 4 T tq 14 18 base gate F gate T fv 3 1 4 T tp 14 18 F gate T ng fv 3 1 4 T
tq 14 18 base gate T fv 3 2 4 T tp 14 18 base gate T ng fv 3 2 4 T tq 14 18 base gate F gate T fv 3 2 4 T tp 14 18 F
gate T ng fv 3 2 4 T tq 14 18 base gate T fv 3 2 4 T tp 14 20 base gate T ng fv 3 2 4 T tq 14 20 base gate F gate T fv
3 2 4 T tp 14 20 F gate T ng fv 3 2 4 T tq 14 20 base tp 15 16 base tp 15 17 base tq 15 19 base tp 15 19 base tq 15 17
base gate T fv 1 3 4 T tq 2 15 base gate F gate T fv 1 3 4 T tq 2 15 F gate T ng fv 1 3 4 T tp 2 15 base gate T fv 0 3
6 T tq 15 20 base gate T ng fv 0 3 6 T tp 15 20 base gate F gate T fv 0 3 6 T tq 15 20 F gate T ng fv 0 3 6 T tp 15 20
base gate T ng fv 1 3 6 T tq 15 20 base gate T fv 1 3 6 T tp 15 20 base gate F gate T fv 1 3 6 T tp 15 20 F gate T ng
fv 1 3 6 T tq 15 20 base gate F gate T fv 3 1 4 T tq 15 16 F gate T ng fv 3 1 4 T tp 15 16 base gate T fv 3 2 4 T tp
15 16 base gate F gate T fv 3 2 4 T tp 15 16 F gate T ng fv 3 2 4 T tq 15 16 base tq 15 18 base gate T ng fv 5 0 5 T
tq 15 20 base gate T fv 5 0 5 T tp 15 20 base gate F gate T fv 5 0 5 T tp 15 20 F gate T ng fv 5 0 5 T tq 15 20 base
gate T fv 4 3 6 T tq 15 20 base gate T ng fv 4 3 6 T tp 15 20 base gate F gate T fv 4 3 6 T tq 15 20 F gate T ng fv 4
3 6 T tp 15 20 base gate T fv 4 3 6 T tp 15 20 base gate T ng fv 4 3 6 T tq 15 20 base gate F gate T fv 4 3 6 T tp 15
20 F gate T ng fv 4 3 6 T tq 15 20 base gate T ng lv 1 3 4 5 6 T tp 15 17 base gate T lv 1 3 4 5 6 T tq 15 17 base
gate F gate T lv 1 3 4 5 6 T tq 15 17 F gate T ng lv 1 3 4 5 6 T tp 15 17 base gate T fv 6 3 4 T tq 15 17 base gate T
ng fv 6 3 4 T tp 15 17 base gate F gate T fv 6 3 4 T tq 15 17 F gate T ng fv 6 3 4 T tp 15 17 base tq 15 21 base tq 16
19 base tq 16 17 base tp 16 17 base tp 16 18 base gate T fv 3 1 4 T tp 16 18 base gate F gate T fv 3 1 4 T tp 16 18 F
gate T ng fv 3 1 4 T tq 16 18 base gate T fv 3 2 4 T tp 16 17 base gate F gate T fv 3 2 4 T tp 16 17 F gate T ng fv 3
2 4 T tq 16 17 base gate F gate T fv 3 2 4 T tq 16 20 F gate T ng fv 3 2 4 T tp 16 20 base gate T fv 4 0 3 T tp 16 20
base gate T ng fv 4 0 3 T tq 16 20 base gate F gate T fv 4 0 3 T tp 16 20 F gate T ng fv 4 0 3 T tq 16 20 base tq 11
16 base tq 16 21 base tq 16 33 base tp 6 17 base tp 17 19 base tq 17 19 base gate T fv 0 2 5 T tp 17 18 base gate T ng
fv 0 2 5 T tq 17 18 base gate F gate T fv 0 2 5 T tp 17 18 F gate T ng fv 0 2 5 T tq 17 18 base gate T fv 1 3 6 T tp 5
17 base gate T ng fv 1 3 6 T tq 5 17 base gate F gate T fv 1 3 6 T tp 5 17 F gate T ng fv 1 3 6 T tq 5 17 base gate T
fv 1 3 6 T tp 4 17 base gate F gate T fv 1 3 6 T tp 4 17 F gate T ng fv 1 3 6 T tq 4 17 base gate T fv 1 3 4 T tp 17
20 base gate F gate T fv 1 3 4 T tp 17 20 F gate T ng fv 1 3 4 T tq 17 20 base gate T ng fv 1 3 6 T tq 17 20 base gate
T fv 1 3 6 T tp 17 20 base gate F gate T fv 1 3 6 T tp 17 20 F gate T ng fv 1 3 6 T tq 17 20 base gate T fv 2 5 6 T tq
17 19 base gate T ng fv 2 5 6 T tp 17 19 base gate F gate T fv 2 5 6 T tq 17 19 F gate T ng fv 2 5 6 T tp 17 19 base
gate T fv 3 1 4 T tp 17 18 base gate T ng fv 3 1 4 T tq 17 18 base gate F gate T fv 3 1 4 T tp 17 18 F gate T ng fv 3
1 4 T tq 17 18 base gate T ng fv 4 3 6 T tp 17 20 base gate F gate T fv 4 3 6 T tq 17 20 F gate T ng fv 4 3 6 T tp 17
20 base tp 17 22 base tp 17 25 base tp 17 33 base tp 11 18 base tp 18 19 base gate T ng fv 1 2 6 T tq 18 20 base gate
F gate T fv 1 2 6 T tp 18 20 F gate T ng fv 1 2 6 T tq 18 20 base tq 1 18 base gate T fv 3 2 4 T tq 18 20 base gate T
ng fv 3 2 4 T tp 18 20 base gate F gate T fv 3 2 4 T tq 18 20 F gate T ng fv 3 2 4 T tp 18 20 base gate T fv 4 0 3 T
tq 18 20 base gate T ng fv 4 0 3 T tp 18 20 base gate F gate T fv 4 0 3 T tq 18 20 F gate T ng fv 4 0 3 T tp 18 20
base gate T lv 0 4 5 2 6 T tq 18 20 base lv 0 4 5 2 6 base gate T ng lv 0 4 5 2 6 T tp 18 20 base gate F gate T lv 0 4
5 2 6 T tq 18 20 F gate T ng lv 0 4 5 2 6 T tp 18 20 base gate T fv 4 0 6 T tq 18 20 base gate F gate T fv 4 0 6 T tq
18 20 F gate T ng fv 4 0 6 T tp 18 20 base gate T ng fv 4 3 6 T tp 18 19 base gate F gate T fv 4 3 6 T tq 18 19 F gate
T ng fv 4 3 6 T tp 18 19 base gate T fv 4 3 6 T tq 18 20 base gate F gate T fv 4 3 6 T tq 18 20 F gate T ng fv 4 3 6 T
tp 18 20 base tq 18 21 base tq 18 27 base tq 18 29 base tp 18 34 base tq 0 19 base tp 7 19 base gate T fv 1 3 6 T tp
19 20 base gate F gate T fv 1 3 6 T tp 19 20 F gate T ng fv 1 3 6 T tq 19 20 base gate T fv 3 2 4 T tq 19 20 base gate
T ng fv 3 2 4 T tp 19 20 base gate F gate T fv 3 2 4 T tq 19 20 F gate T ng fv 3 2 4 T tp 19 20 base gate T fv 3 2 4 T
tp 19 20 base gate T ng fv 3 2 4 T tq 19 20 base gate F gate T fv 3 2 4 T tp 19 20 F gate T ng fv 3 2 4 T tq 19 20
base gate T ng fv 5 0 5 T tq 19 20 base gate T fv 5 0 5 T tp 19 20 base gate F gate T fv 5 0 5 T tp 19 20 F gate T ng
fv 5 0 5 T tq 19 20 base gate T fv 4 3 6 T tq 19 20 base gate T ng fv 4 3 6 T tp 19 20 base gate F gate T fv 4 3 6 T
tq 19 20 F gate T ng fv 4 3 6 T tp 19 20 base tq 19 21 base tp 19 22 base tq 19 24 base tp 19 32 base tq 19 32 base tq
19 33 base tp 19 34 base tp 19 35 base gate T ng kv 3 2 20 T tq 4 20 base gate T kv 3 2 20 T tp 4 20 base gate F gate
T kv 3 2 20 T tp 4 20 F gate T ng kv 3 2 20 T tq 4 20 base gate T ng kv 3 2 20 T tp 8 20 base gate T kv 3 2 20 T tq 8
20 base gate F gate T kv 3 2 20 T tq 8 20 F gate T ng kv 3 2 20 T tp 8 20 base gate T ng fv 0 5 6 T tp 15 20 base gate
T fv 0 5 6 T tq 15 20 base gate F gate T fv 0 5 6 T tq 15 20 F gate T ng fv 0 5 6 T tp 15 20 base gate T ng lv 0 2 4 5
6 T tp 5 20 base gate F gate T lv 0 2 4 5 6 T tq 5 20 F gate T ng lv 0 2 4 5 6 T tp 5 20 base tp 7 20 base gate T fv 2
5 6 T tq 8 20 base gate T ng fv 2 5 6 T tp 8 20 base gate F gate T fv 2 5 6 T tq 8 20 F gate T ng fv 2 5 6 T tp 8 20
base gate T fv 2 5 6 T tp 14 20 base gate T ng fv 2 5 6 T tq 14 20 base gate F gate T fv 2 5 6 T tp 14 20 F gate T ng
fv 2 5 6 T tq 14 20 base gate T lv 1 3 4 5 6 T tp 2 20 base gate F gate T lv 1 3 4 5 6 T tp 2 20 F gate T ng lv 1 3 4
5 6 T tq 2 20 base gate F gate F gate T fv 3 1 4 T ng kv 3 2 20 F gate T kv 3 2 20 T ng fv 3 1 4 T tp 7 20 base gate F
gate F gate T fv 3 1 4 T kv 3 2 20 F gate T ng fv 3 1 4 T ng kv 3 2 20 T tq 7 20 base gate F gate F gate F gate T fv 3
1 4 T kv 3 2 20 F gate T ng fv 3 1 4 T ng kv 3 2 20 T tq 7 20 F gate F gate F gate T fv 3 1 4 T ng kv 3 2 20 F gate T
kv 3 2 20 T ng fv 3 1 4 T tp 7 20 base gate T lv 1 3 4 5 6 T tp 3 20 base gate F gate T lv 1 3 4 5 6 T tp 3 20 F gate
T ng lv 1 3 4 5 6 T tq 3 20 base gate T ng lv 1 3 4 5 6 T tp 3 20 base gate T lv 1 3 4 5 6 T tq 3 20"

/-- Names, chunk 5. -/
noncomputable def namesCore5 : List W := prefix_terms% W V "
base gate F gate T lv 1 3 4 5 6 T tq 3 20 F gate T ng lv 1 3 4 5 6 T tp 3 20 base tp 20 22 base tp 20 24 base tq 20 25
base tp 20 27 base tq 20 28 base tq 20 31 base tp 20 31 base tq 20 33 base tp 20 33 base gate T ng kv 3 2 20 T tq 13
21 base gate T kv 3 2 20 T tp 13 21 base gate F gate T kv 3 2 20 T tp 13 21 F gate T ng kv 3 2 20 T tq 13 21 base gate
T fv 1 2 4 T tq 13 21 base gate F gate T fv 1 2 4 T tq 13 21 F gate T ng fv 1 2 4 T tp 13 21 base gate T ng fv 7 0 5 T
tq 18 21 base gate F gate T fv 7 0 5 T tp 18 21 F gate T ng fv 7 0 5 T tq 18 21 base tq 6 22 base tq 8 22 base tq 9 22
base tq 13 22 base tq 22 35 base gate T ng kv 3 2 20 T tq 0 25 base gate T kv 3 2 20 T tp 0 25 base gate F gate T kv 3
2 20 T tp 0 25 F gate T ng kv 3 2 20 T tq 0 25 base gate T ng kv 3 2 20 T tq 9 25 base gate T kv 3 2 20 T tp 9 25 base
gate F gate T kv 3 2 20 T tp 9 25 F gate T ng kv 3 2 20 T tq 9 25 base gate T kv 3 4 17 T tp 2 25 base gate T ng kv 3
4 17 T tq 2 25 base gate F gate T kv 3 4 17 T tp 2 25 F gate T ng kv 3 4 17 T tq 2 25 base gate T ng kv 4 8 13 T tp 6
25 base gate T kv 4 8 13 T tq 6 25 base gate F gate T kv 4 8 13 T tq 6 25 F gate T ng kv 4 8 13 T tp 6 25 base gate T
ng fv 3 2 4 T tp 8 25 base gate T fv 3 2 4 T tq 8 25 base gate F gate T fv 3 2 4 T tq 8 25 F gate T ng fv 3 2 4 T tp 8
25 base gate T fv 3 1 4 T tp 12 25 base gate T ng fv 3 1 4 T tq 12 25 base gate F gate T fv 3 1 4 T tp 12 25 F gate T
ng fv 3 1 4 T tq 12 25 base tp 0 25 base tq 25 32 base tq 9 27 base tp 9 30 base gate T ng fv 1 2 4 T tq 1 30 base
gate T fv 1 2 4 T tp 1 30 base gate F gate T fv 1 2 4 T tp 1 30 F gate T ng fv 1 2 4 T tq 1 30 base gate F gate T kv 4
9 12 T tq 0 30 F gate T ng kv 4 9 12 T tp 0 30 base gate T ng kv 3 2 20 T tq 4 30 base gate T kv 3 2 20 T tp 4 30 base
gate F gate T kv 3 2 20 T tp 4 30 F gate T ng kv 3 2 20 T tq 4 30 base gate T fv 5 0 5 T tp 0 30 base gate T ng fv 5 0
5 T tq 0 30 base gate F gate T fv 5 0 5 T tp 0 30 F gate T ng fv 5 0 5 T tq 0 30 base gate T ng fv 5 0 1 T tp 4 30
base gate T fv 5 0 1 T tq 4 30 base gate F gate T fv 5 0 1 T tq 4 30 F gate T ng fv 5 0 1 T tp 4 30 base gate T fv 1 4
6 T tq 12 30 base gate T ng fv 1 4 6 T tp 12 30 base gate F gate T fv 1 4 6 T tq 12 30 F gate T ng fv 1 4 6 T tp 12 30
base gate T fv 1 4 6 T tp 12 30 base gate T ng fv 1 4 6 T tq 12 30 base gate F gate T fv 1 4 6 T tp 12 30 F gate T ng
fv 1 4 6 T tq 12 30 base gate F gate T fv 1 2 4 T tp 19 30 F gate T ng fv 1 2 4 T tq 19 30 base gate T ng fv 5 0 1 T
tq 9 30 base gate T fv 5 0 1 T tp 9 30 base gate F gate T fv 5 0 1 T tp 9 30 F gate T ng fv 5 0 1 T tq 9 30 base gate
T ng kv 3 4 17 T tq 1 30 base gate T kv 3 4 17 T tp 1 30 base gate F gate T kv 3 4 17 T tp 1 30 F gate T ng kv 3 4 17
T tq 1 30 base gate T lv 0 2 5 3 6 T tp 4 30 base gate F gate T lv 0 2 5 3 6 T tp 4 30 F gate T ng lv 0 2 5 3 6 T tq 4
30 base gate T ng kv 3 4 17 T tq 13 30 base gate T kv 3 4 17 T tp 13 30 base gate F gate T kv 3 4 17 T tp 13 30 F gate
T ng kv 3 4 17 T tq 13 30 base gate T ng fv 5 0 3 T tp 3 30 base gate T fv 5 0 3 T tq 3 30 base gate F gate T fv 5 0 3
T tq 3 30 F gate T ng fv 5 0 3 T tp 3 30 base tp 30 32 base gate T fv 2 5 6 T tq 4 31 base gate T ng fv 2 5 6 T tp 4
31 base gate F gate T fv 2 5 6 T tq 4 31 F gate T ng fv 2 5 6 T tp 4 31 base tp 1 32 base tp 7 32 base tp 10 32 base
gate T ng kv 3 2 20 T tp 12 32 base gate F gate T kv 3 2 20 T tq 12 32 F gate T ng kv 3 2 20 T tp 12 32 base gate T ng
kv 3 2 20 T tq 18 32 base gate T kv 3 2 20 T tp 18 32 base gate F gate T kv 3 2 20 T tp 18 32 F gate T ng kv 3 2 20 T
tq 18 32 base gate T ng kv 3 2 20 T tp 18 32 base gate T kv 3 2 20 T tq 18 32 base gate F gate T kv 3 2 20 T tq 18 32
F gate T ng kv 3 2 20 T tp 18 32 base gate T fv 1 3 4 T tp 3 32 base gate F gate T fv 1 3 4 T tp 3 32 F gate T ng fv 1
3 4 T tq 3 32 base gate T fv 0 2 6 T tq 19 32 base gate T ng fv 0 2 6 T tp 19 32 base gate F gate T fv 0 2 6 T tq 19
32 F gate T ng fv 0 2 6 T tp 19 32 base gate T fv 1 2 6 T tp 13 32 base gate T ng fv 1 2 6 T tq 13 32 base gate F gate
T fv 1 2 6 T tp 13 32 F gate T ng fv 1 2 6 T tq 13 32 base gate T ng fv 1 3 6 T tp 20 32 base gate T fv 1 3 6 T tq 20
32 base gate F gate T fv 1 3 6 T tq 20 32 F gate T ng fv 1 3 6 T tp 20 32 base gate T kv 3 4 17 T tp 2 32 base gate T
ng kv 3 4 17 T tq 2 32 base gate F gate T kv 3 4 17 T tp 2 32 F gate T ng kv 3 4 17 T tq 2 32 base gate T kv 3 4 17 T
tq 3 32 base gate T ng kv 3 4 17 T tp 3 32 base gate F gate T kv 3 4 17 T tq 3 32 F gate T ng kv 3 4 17 T tp 3 32 base
gate T ng kv 4 9 12 T tp 19 32 base gate T kv 4 9 12 T tq 19 32 base gate F gate T kv 4 9 12 T tq 19 32 F gate T ng kv
4 9 12 T tp 19 32 base gate T ng fv 2 5 6 T tp 5 32 base gate F gate T fv 2 5 6 T tq 5 32 F gate T ng fv 2 5 6 T tp 5
32 base gate T fv 3 1 4 T tp 18 32 base gate T ng fv 3 1 4 T tq 18 32 base gate F gate T fv 3 1 4 T tp 18 32 F gate T
ng fv 3 1 4 T tq 18 32 base gate T fv 3 2 4 T tq 13 32 base gate T ng fv 3 2 4 T tp 13 32 base gate F gate T fv 3 2 4
T tq 13 32 F gate T ng fv 3 2 4 T tp 13 32 base gate T fv 3 2 4 T tq 15 32 base gate T ng fv 3 2 4 T tp 15 32 base
gate F gate T fv 3 2 4 T tq 15 32 F gate T ng fv 3 2 4 T tp 15 32 base gate T lv 0 4 5 2 6 T tq 16 32 base gate F gate
T lv 0 4 5 2 6 T tq 16 32 F gate T ng lv 0 4 5 2 6 T tp 16 32 base gate T ng lv 0 4 5 3 6 T tq 4 32 base gate T lv 0 4
5 3 6 T tp 4 32 base gate F gate T lv 0 4 5 3 6 T tp 4 32 F gate T ng lv 0 4 5 3 6 T tq 4 32 base gate F gate T kv 3 4
17 T tp 18 32 F gate T ng kv 3 4 17 T tq 18 32 base gate T ng lv 3 4 5 2 6 T tp 4 32 base gate T lv 3 4 5 2 6 T tq 4
32 base gate F gate T lv 3 4 5 2 6 T tq 4 32 F gate T ng lv 3 4 5 2 6 T tp 4 32 base gate T ng fv 4 3 6 T tp 5 32 base
gate T fv 4 3 6 T tq 5 32 base gate F gate T fv 4 3 6 T tq 5 32 F gate T ng fv 4 3 6 T tp 5 32 base gate T fv 4 0 6 T
tp 17 32 base gate T ng fv 4 0 6 T tq 17 32 base gate F gate T fv 4 0 6 T tp 17 32 F gate T ng fv 4 0 6 T tq 17 32
base gate T lv 2 3 4 5 6 T tp 17 32 base lv 2 3 4 5 6 base gate F gate T lv 2 3 4 5 6 T tp 17 32 F gate T ng lv 2 3 4
5 6 T tq 17 32 base gate T ng lv 0 2 4 5 6 T tp 15 33 base gate T lv 0 2 4 5 6 T tq 15 33 base gate F gate T lv 0 2 4
5 6 T tq 15 33 F gate T ng lv 0 2 4 5 6 T tp 15 33 base gate T fv 2 5 6 T tq 12 33 base gate T ng fv 2 5 6 T tp 12 33
base gate F gate T fv 2 5 6 T tq 12 33 F gate T ng fv 2 5 6 T tp 12 33 base gate T ng lv 2 3 4 5 6 T tp 3 33 base gate
T lv 2 3 4 5 6 T tq 3 33 base gate F gate T lv 2 3 4 5 6 T tq 3 33 F gate T ng lv 2 3 4 5 6 T tp 3 33 base gate T ng
fv 5 0 5 T tp 20 33 base gate T fv 5 0 5 T tq 20 33 base gate F gate T fv 5 0 5 T tq 20 33 F gate T ng fv 5 0 5 T tp
20 33 base gate T lv 4 5 6 2 3 T tp 17 33 base gate T ng lv 4 5 6 2 3 T tq 17 33 base gate F gate T lv 4 5 6 2 3 T tp
17 33 F gate T ng lv 4 5 6 2 3 T tq 17 33 base gate F gate F gate T fv 4 3 6 T ng kv 4 9 12 F gate T kv 4 9 12 T ng fv
4 3 6 T tq 9 12 base gate F gate F gate F gate T fv 4 3 6 T kv 4 9 12 F gate T ng fv 4 3 6 T ng kv 4 9 12 T tp 9 12 F
gate F gate F gate T fv 4 3 6 T ng kv 4 9 12 F gate T kv 4 9 12 T ng fv 4 3 6 T tq 9 12 base gate T mv 0 12 17 T tq 0
12 base gate F gate T mv 0 12 17 T tq 0 12 F gate T ng mv 0 12 17 T tp 0 12 qv 0 21 13 14 T qv 0 24 4 9 T qv 0 26 15
17 T qv 0 29 4 20 T base gate T ng fv 2 5 6 T ng fv 4 3 6 base gate T fv 2 5 6 T fv 4 3 6 base gate F gate T fv 2 5 6
T fv 4 3 6 F gate T ng fv 2 5 6 T ng fv 4 3 6 qv 0 29 17 20 T qv 0 30 17 20 T qv 0 30 17 20 F qv 0 31 0 8 T qv 0 31 0
8 F base gate T tq 0 4 T tq 8 19 base gate T tp 0 4 T tp 8 19 base gate F gate T tp 0 4 T tp 8 19 F gate T tq 0 4 T tq
8 19 base gate T tp 4 8 T tq 0 19 base gate T tp 0 19 T tq 4 8 base gate F gate T tp 0 19 T tq 4 8 F gate T tp 4 8 T
tq 0 19 base kv 0 4 19 base gate T tp 3 4 T tq 8 19 base gate F gate T tp 3 4 T tq 8 19 F gate T tp 8 19 T tq 3 4 base
gate T tp 4 8 T tq 3 19 base gate T tp 3 19 T tq 4 8 base gate F gate T tp 3 19 T tq 4 8 F gate T tp 4 8 T tq 3 19
base ng kv 0 4 19 base gate T tp 8 20 T tq 3 4 base gate T tp 3 4 T tq 8 20 base gate F gate T tp 3 4 T tq 8 20 F gate
T tp 8 20 T tq 3 4 base gate T tq 3 20 T tq 4 8 base gate T tp 3 20 T tp 4 8 base gate F gate T tp 3 20 T tp 4 8 F
gate T tq 3 20 T tq 4 8 base ng kv 0 4 20 base gate T kv 0 19 20 T tp 4 22 base kv 0 19 20 base gate F gate T kv 0 19
20 T tp 4 22 F gate T ng kv 0 19 20 T tq 4 22 base gate T ng kv 0 4 20 T tq 19 22 base gate T kv 0 4 20 T tp 19 22
base gate F gate T kv 0 4 20 T tp 19 22 F gate T ng kv 0 4 20 T tq 19 22 base gate T kv 0 4 19 T tq 20 22"

/-- Names, chunk 6. -/
noncomputable def namesCore6 : List W := prefix_terms% W V "
base gate T ng kv 0 4 19 T tp 20 22 base gate F gate T kv 0 4 19 T tq 20 22 F gate T ng kv 0 4 19 T tp 20 22 base gate
T ng kv 0 19 20 T tq 4 24 base gate T kv 0 19 20 T tp 4 24 base gate F gate T kv 0 19 20 T tp 4 24 F gate T ng kv 0 19
20 T tq 4 24 base gate T kv 0 4 20 T tq 19 24 base gate T ng kv 0 4 20 T tp 19 24 base gate F gate T kv 0 4 20 T tq 19
24 F gate T ng kv 0 4 20 T tp 19 24 base gate T ng kv 0 4 19 T tp 20 24 base gate F gate T kv 0 4 19 T tq 20 24 F gate
T ng kv 0 4 19 T tp 20 24 base gate T tp 2 9 T tq 4 16 base gate T tp 4 16 T tq 2 9 base gate F gate T tp 2 9 T tq 4
16 F gate T tp 4 16 T tq 2 9 base gate T tq 2 12 T tq 4 15 base gate T tp 2 12 T tp 4 15 base gate F gate T tp 2 12 T
tp 4 15 F gate T tq 2 12 T tq 4 15 base gate T tp 15 17 T tq 2 6 base gate T tp 2 6 T tq 15 17 base gate F gate T tp 2
6 T tq 15 17 F gate T tp 15 17 T tq 2 6 base gate T tq 2 4 T tq 2 6 base gate T tp 2 4 T tp 2 6 base gate F gate T tp
2 4 T tp 2 6 F gate T tq 2 4 T tq 2 6 base ng kv 3 2 6 base kv 3 2 12 base kv 3 2 15 base gate T tp 4 12 T tq 2 4 base
gate T tp 2 4 T tq 4 12 base gate F gate T tp 2 4 T tq 4 12 F gate T tp 4 12 T tq 2 4 base ng kv 3 4 12 base kv 3 6 15
base gate T tp 4 16 T tq 2 6 base gate T tp 2 6 T tq 4 16 base gate F gate T tp 2 6 T tq 4 16 F gate T tp 4 16 T tq 2
6 base gate T tq 2 16 T tq 4 6 base gate T tp 2 16 T tp 4 6 base gate F gate T tp 2 16 T tp 4 6 F gate T tq 2 16 T tq
4 6 base ng kv 3 6 16 base gate T tp 4 9 T tq 2 16 base gate F gate T tp 2 16 T tq 4 9 F gate T tp 4 9 T tq 2 16 base
kv 3 9 16 base gate T tq 2 15 T tq 4 12 base gate F gate T tp 2 15 T tp 4 12 F gate T tq 2 15 T tq 4 12 base ng kv 3
12 15 base gate T tq 2 12 T tq 4 16 base gate T tp 2 12 T tp 4 16 base gate F gate T tp 2 12 T tp 4 16 F gate T tq 2
12 T tq 4 16 base gate T tq 2 16 T tq 4 12 base gate F gate T tp 2 16 T tp 4 12 F gate T tq 2 16 T tq 4 12 base ng kv
3 12 16 base gate T tp 4 20 T tq 2 12 base gate T tp 2 12 T tq 4 20 base gate F gate T tp 2 12 T tq 4 20 F gate T tp 4
20 T tq 2 12 base gate T tp 2 20 T tq 4 12 base gate F gate T tp 2 20 T tq 4 12 F gate T tp 4 12 T tq 2 20 base ng kv
3 12 20 base kv 3 12 20 base gate T tp 2 16 T tq 2 12 base gate T tp 2 12 T tq 2 16 base gate F gate T tp 2 12 T tq 2
16 F gate T tp 2 16 T tq 2 12 base gate T tp 16 20 T tq 2 12 base gate T tp 2 12 T tq 16 20 base gate F gate T tp 2 12
T tq 16 20 F gate T tp 16 20 T tq 2 12 base gate T tq 2 20 T tq 12 16 base gate T tp 2 20 T tp 12 16 base gate F gate
T tp 2 20 T tp 12 16 F gate T tq 2 20 T tq 12 16 base ng kv 3 16 17 base ng kv 3 4 8 base gate T tp 6 17 T tq 2 15
base gate F gate T tp 2 15 T tq 6 17 F gate T tp 6 17 T tq 2 15 base gate T tp 4 16 T tq 4 8 base gate T tp 4 8 T tq 4
16 base gate F gate T tp 4 8 T tq 4 16 F gate T tp 4 16 T tq 4 8 base kv 3 3 15 base kv 3 15 16 base kv 3 2 16 base
gate T tq 12 20 T tq 14 16 base gate T tp 12 20 T tp 14 16 base gate F gate T tp 12 20 T tp 14 16 F gate T tq 12 20 T
tq 14 16 base gate T tp 15 20 T tq 17 19 base gate T tp 17 19 T tq 15 20 base gate F gate T tp 15 20 T tq 17 19 F gate
T tp 17 19 T tq 15 20 base ng kv 3 16 20 base gate T ng kv 3 4 6 T tp 2 32 base ng kv 3 4 6 base gate F gate T kv 3 4
6 T tq 2 32 F gate T ng kv 3 4 6 T tp 2 32 base gate T kv 3 2 6 T tq 4 32 base gate T ng kv 3 2 6 T tp 4 32 base gate
F gate T kv 3 2 6 T tq 4 32 F gate T ng kv 3 2 6 T tp 4 32 base gate T ng kv 3 2 4 T tq 6 32 base gate T kv 3 2 4 T tp
6 32 base kv 3 2 4 base gate F gate T kv 3 2 4 T tp 6 32 F gate T ng kv 3 2 4 T tq 6 32 base gate T ng kv 3 12 15 T tp
2 32 base gate F gate T kv 3 12 15 T tq 2 32 F gate T ng kv 3 12 15 T tp 2 32 base gate T kv 3 2 15 T tq 12 32 base
gate T ng kv 3 2 15 T tp 12 32 base gate F gate T kv 3 2 15 T tq 12 32 F gate T ng kv 3 2 15 T tp 12 32 base gate T ng
kv 3 2 12 T tq 15 32 base gate T kv 3 2 12 T tp 15 32 base gate F gate T kv 3 2 12 T tp 15 32 F gate T ng kv 3 2 12 T
tq 15 32 base ng kv 3 15 16 base gate T ng kv 3 15 16 T tq 6 32 base gate T kv 3 15 16 T tp 6 32 base gate F gate T kv
3 15 16 T tp 6 32 F gate T ng kv 3 15 16 T tq 6 32 base gate T kv 3 6 16 T tq 15 32 base gate T ng kv 3 6 16 T tp 15
32 base gate F gate T kv 3 6 16 T tq 15 32 F gate T ng kv 3 6 16 T tp 15 32 base gate T kv 3 6 15 T tq 16 32 base gate
F gate T kv 3 6 15 T tq 16 32 F gate T ng kv 3 6 15 T tp 16 32 base gate T ng kv 3 15 16 T tq 12 32 base gate T kv 3
15 16 T tp 12 32 base gate F gate T kv 3 15 16 T tp 12 32 F gate T ng kv 3 15 16 T tq 12 32 base gate T kv 3 12 16 T
tq 15 32 base gate T ng kv 3 12 16 T tp 15 32 base gate F gate T kv 3 12 16 T tq 15 32 F gate T ng kv 3 12 16 T tp 15
32 base gate T ng kv 3 12 15 T tp 16 32 base gate F gate T kv 3 12 15 T tq 16 32 F gate T ng kv 3 12 15 T tp 16 32
base gate T ng kv 3 16 20 T tq 12 32 base gate T kv 3 16 20 T tp 12 32 base gate F gate T kv 3 16 20 T tp 12 32 F gate
T ng kv 3 16 20 T tq 12 32 base gate T kv 3 12 20 T tp 16 32 base gate F gate T kv 3 12 20 T tp 16 32 F gate T ng kv 3
12 20 T tq 16 32 base gate T kv 3 12 20 T tq 16 32 base gate T ng kv 3 12 20 T tp 16 32 base gate F gate T kv 3 12 20
T tq 16 32 F gate T ng kv 3 12 20 T tp 16 32 base gate T ng kv 3 12 16 T tq 20 32 base gate T kv 3 12 16 T tp 20 32
base gate F gate T kv 3 12 16 T tp 20 32 F gate T ng kv 3 12 16 T tq 20 32 base gate T ng kv 3 12 16 T tp 20 32 base
gate F gate T kv 3 12 16 T tq 20 32 F gate T ng kv 3 12 16 T tp 20 32 base kv 3 7 16 base ng kv 3 11 15 z0 3 15 z0 3
16 base ng kv 4 2 4 base ng kv 4 2 18 base gate T tq 2 8 T tq 12 18 base gate T tp 2 8 T tp 12 18 base gate F gate T
tp 2 8 T tp 12 18 F gate T tq 2 8 T tq 12 18 base gate T tq 2 12 T tq 8 18 base gate F gate T tp 2 12 T tp 8 18 F gate
T tq 2 12 T tq 8 18 base gate T tp 12 14 T tq 13 20 base gate F gate T tp 12 14 T tq 13 20 F gate T tp 13 20 T tq 12
14 base gate T tp 13 14 T tq 12 20 base gate T tp 12 20 T tq 13 14 base gate F gate T tp 12 20 T tq 13 14 F gate T tp
13 14 T tq 12 20 base gate T tp 12 14 T tq 18 20 base gate F gate T tp 12 14 T tq 18 20 F gate T tp 18 20 T tq 12 14
base gate T tp 14 18 T tq 12 20 base gate T tp 12 20 T tq 14 18 base gate F gate T tp 12 20 T tq 14 18 F gate T tp 14
18 T tq 12 20 base ng kv 4 4 18 base gate T kv 4 4 18 T tq 2 18 base kv 4 4 18 base gate T ng kv 4 4 18 T tp 2 18 base
gate F gate T kv 4 4 18 T tq 2 18 F gate T ng kv 4 4 18 T tp 2 18 base gate T ng kv 4 2 18 T tp 4 18 base gate F gate
T kv 4 2 18 T tq 4 18 F gate T ng kv 4 2 18 T tp 4 18 base kv 4 13 18 base gate T kv 4 3 4 T tq 0 32 base kv 4 3 4
base gate F gate T kv 4 3 4 T tq 0 32 F gate T ng kv 4 3 4 T tp 0 32 base gate T ng kv 4 3 4 T tq 0 32 base ng kv 4 3
4 base gate F gate T kv 4 3 4 T tp 0 32 F gate T ng kv 4 3 4 T tq 0 32 base gate T ng kv 4 0 4 T tp 3 32 base gate T
kv 4 0 4 T tq 3 32 base gate F gate T kv 4 0 4 T tq 3 32 F gate T ng kv 4 0 4 T tp 3 32 base gate T kv 4 0 4 T tp 3 32
base gate T ng kv 4 0 4 T tq 3 32 base gate F gate T kv 4 0 4 T tp 3 32 F gate T ng kv 4 0 4 T tq 3 32 base gate T ng
kv 4 0 3 T tp 4 32 base gate T kv 4 0 3 T tq 4 32 base gate F gate T kv 4 0 3 T tq 4 32 F gate T ng kv 4 0 3 T tp 4 32
base gate T kv 4 0 3 T tp 4 32 base gate T ng kv 4 0 3 T tq 4 32 base gate F gate T kv 4 0 3 T tp 4 32 F gate T ng kv
4 0 3 T tq 4 32 base gate T kv 4 13 18 T tp 2 32 base gate T ng kv 4 13 18 T tq 2 32 base gate F gate T kv 4 13 18 T
tp 2 32 F gate T ng kv 4 13 18 T tq 2 32 base gate T ng kv 4 2 18 T tq 13 32 base gate F gate T kv 4 2 18 T tp 13 32 F
gate T ng kv 4 2 18 T tq 13 32 base gate T kv 4 2 13 T tp 18 32 base gate T ng kv 4 2 13 T tq 18 32 base gate F gate T
kv 4 2 13 T tp 18 32 F gate T ng kv 4 2 13 T tq 18 32 z0 4 18 rh 4 18 4 T ka 4 18 3 F base gate T tq 2 14 T tq 12 20
base gate T tp 2 14 T tp 12 20 base gate F gate T tp 2 14 T tp 12 20 F gate T tq 2 14 T tq 12 20 base gate T tp 11 14
T tq 12 20 base gate T tp 12 20 T tq 11 14 base gate F gate T tp 11 14 T tq 12 20 F gate T tp 12 20 T tq 11 14 base
gate T tq 12 20 T tq 14 15 base gate T tp 12 20 T tp 14 15 base gate F gate T tp 12 20 T tp 14 15 F gate T tq 12 20 T
tq 14 15 base kv 6 11 12 base kv 6 12 15 base kv 6 12 16"

/-- Names, chunk 7. -/
noncomputable def namesCore7 : List W := prefix_terms% W V "
base ng kv 6 12 20 base kv 6 12 20 base gate T tp 2 20 T tp 12 14 base gate F gate T tp 2 20 T tp 12 14 F gate T tq 2
20 T tq 12 14 base ng kv 6 2 12 base gate T tp 11 20 T tq 12 14 base gate F gate T tp 11 20 T tq 12 14 F gate T tp 12
14 T tq 11 20 base ng kv 6 12 13 base gate T tq 12 14 T tq 15 20 base gate F gate T tp 12 14 T tp 15 20 F gate T tq 12
14 T tq 15 20 base gate T tq 12 14 T tq 16 20 base gate F gate T tp 12 14 T tp 16 20 F gate T tq 12 14 T tq 16 20 base
ng kv 6 12 18 base gate T tq 12 20 T tq 14 20 base gate T tp 12 20 T tp 14 20 base gate F gate T tp 12 20 T tp 14 20 F
gate T tq 12 20 T tq 14 20 base gate T tp 12 20 T tq 14 20 base gate T tp 14 20 T tq 12 20 base gate F gate T tp 12 20
T tq 14 20 F gate T tp 14 20 T tq 12 20 z0 6 12 ka 6 12 2 T ka 6 12 2 F ka 6 12 3 T ka 6 12 3 F base gate T tp 17 20 T
tq 15 19 base gate F gate T tp 15 19 T tq 17 20 F gate T tp 17 20 T tq 15 19 base ng kv 7 19 20 base gate T tp 17 19 T
tq 0 19 base gate F gate T tp 0 19 T tq 17 19 F gate T tp 17 19 T tq 0 19 base kv 7 0 19 base ng kv 7 18 19 z0 7 19 qv
1 13 2 20 F base gate F tp 12 20 F tq 12 20 wgate F base kv 3 2 15 F wgate T base gate F kv 3 2 15 F ng kv 3 2 15 T rh
3 15 2 T wgate F base kv 3 3 15 F wgate T base gate F kv 3 3 15 F ng kv 3 3 15 T rh 3 15 3 T wgate F base ng kv 3 11
15 F wgate T base gate F kv 3 11 15 F ng kv 3 11 15 T rh 3 15 11 F wgate F base ng kv 3 12 15 F wgate T base gate F kv
3 12 15 F ng kv 3 12 15 T rh 3 15 12 F wgate F base tq 15 21 F wgate T base gate F tp 15 21 F tq 15 21 T ka 3 15 0 T
wgate F base tp 4 15 F wgate T base gate F tp 4 15 F tq 4 15 T ka 3 15 1 T wgate F base tq 2 15 F wgate T base gate F
tp 2 15 F tq 2 15 T ka 3 15 2 T wgate F base tp 15 32 F wgate T base gate F tp 15 32 F tq 15 32 T ka 3 15 4 T wgate F
base tq 15 33 F wgate T base gate F tp 15 33 F tq 15 33 T ka 3 15 5 F wgate F base tq 15 20 F wgate T base gate F tp
15 20 F tq 15 20 T ka 3 15 6 F wgate F base tp 15 17 F wgate T base gate F tp 15 17 F tq 15 17 T ka 3 15 7 F wgate F
base ng kv 3 11 16 F wgate T base gate F kv 3 11 16 F ng kv 3 11 16 T rh 3 16 11 F wgate F base ng kv 3 12 16 F wgate
T base gate F kv 3 12 16 F ng kv 3 12 16 T rh 3 16 12 F wgate F base ng kv 3 15 16 F wgate T base gate F kv 3 15 16 F
ng kv 3 15 16 T rh 3 16 15 F wgate F base ng kv 3 16 17 F wgate T base gate F kv 3 16 17 F ng kv 3 16 17 T rh 3 16 17
T wgate F base ng kv 3 16 20 F wgate T base gate F kv 3 16 20 F ng kv 3 16 20 T rh 3 16 20 T wgate F base kv 3 13 16 F
wgate T base gate F kv 3 13 16 F ng kv 3 13 16 T rh 3 16 13 T wgate F base tq 16 21 F wgate T base gate F tp 16 21 F
tq 16 21 T ka 3 16 0 T wgate F base tp 4 16 F wgate T base gate F tp 4 16 F tq 4 16 T ka 3 16 1 T wgate F base tq 2 16
F wgate T base gate F tp 2 16 F tq 2 16 T ka 3 16 2 T wgate F base tp 16 32 F wgate T base gate F tp 16 32 F tq 16 32
T ka 3 16 4 T wgate F base tq 16 33 F wgate T base gate F tp 16 33 F tq 16 33 T ka 3 16 5 F wgate F base tq 16 20 F
wgate T base gate F tp 16 20 F tq 16 20 T ka 3 16 6 F wgate F base tp 16 17 F wgate T base gate F tp 16 17 F tq 16 17
T ka 3 16 7 F qv 1 112 4 8 F qv 1 112 2 8 T qv 1 112 8 15 T qv 1 112 12 20 F qv 1 112 12 17 T wgate F wgate F base ng
kv 3 16 17 F wgate T base gate F kv 3 16 17 F ng kv 3 16 17 T rh 3 16 17 T T qv 1 112 12 17 T wgate F wgate F wgate F
base kv 3 16 17 F wgate T base gate F kv 3 16 17 F ng kv 3 16 17 T rh 3 16 17 F T qv 1 112 12 17 F F wgate F wgate F
base ng kv 3 16 17 F wgate T base gate F kv 3 16 17 F ng kv 3 16 17 T rh 3 16 17 T T qv 1 112 12 17 T wgate F wgate F
base ng kv 3 11 16 F wgate T base gate F kv 3 11 16 F ng kv 3 11 16 T rh 3 16 11 F T qv 1 112 12 13 F qv 1 112 12 13 F
wgate F wgate F wgate F base kv 3 11 16 F wgate T base gate F kv 3 11 16 F ng kv 3 11 16 T rh 3 16 11 T T qv 1 112 12
13 T F wgate F wgate F base ng kv 3 11 16 F wgate T base gate F kv 3 11 16 F ng kv 3 11 16 T rh 3 16 11 F T qv 1 112
12 13 F wgate F wgate F base ng kv 3 16 17 F wgate T base gate F kv 3 16 17 F ng kv 3 16 17 T rh 3 16 17 T T qv 1 112
12 20 F wgate F wgate F wgate F base kv 3 16 17 F wgate T base gate F kv 3 16 17 F ng kv 3 16 17 T rh 3 16 17 F T qv 1
112 12 20 T F wgate F wgate F base ng kv 3 16 17 F wgate T base gate F kv 3 16 17 F ng kv 3 16 17 T rh 3 16 17 T T qv
1 112 12 20 F qv 1 112 12 15 T wgate F wgate F base ng kv 3 15 16 F wgate T base gate F kv 3 15 16 F ng kv 3 15 16 T
rh 3 16 15 F T qv 1 112 12 15 T wgate F wgate F wgate F base kv 3 15 16 F wgate T base gate F kv 3 15 16 F ng kv 3 15
16 T rh 3 16 15 T T qv 1 112 12 15 F F wgate F wgate F base ng kv 3 15 16 F wgate T base gate F kv 3 15 16 F ng kv 3
15 16 T rh 3 16 15 F T qv 1 112 12 15 T wgate F base kv 3 2 16 F wgate T base gate F kv 3 2 16 F ng kv 3 2 16 T rh 3
16 2 F wgate F base kv 3 7 16 F wgate T base gate F kv 3 7 16 F ng kv 3 7 16 T rh 3 16 7 F wgate F base kv 3 15 16 F
wgate T base gate F kv 3 15 16 F ng kv 3 15 16 T rh 3 16 15 F wgate F base tq 16 21 F wgate T base gate F tp 16 21 F
tq 16 21 T ka 3 16 0 F wgate F base tp 4 16 F wgate T base gate F tp 4 16 F tq 4 16 T ka 3 16 1 F wgate F base tq 2 16
F wgate T base gate F tp 2 16 F tq 2 16 T ka 3 16 2 F wgate F base tq 16 32 F wgate T base gate F tp 16 32 F tq 16 32
T ka 3 16 4 T wgate F base tq 16 33 F wgate T base gate F tp 16 33 F tq 16 33 T ka 3 16 5 T wgate F base tq 16 20 F
wgate T base gate F tp 16 20 F tq 16 20 T ka 3 16 6 T wgate F base tp 16 17 F wgate T base gate F tp 16 17 F tq 16 17
T ka 3 16 7 T wgate F wgate F base kv 3 7 16 F wgate T base gate F kv 3 7 16 F ng kv 3 7 16 T rh 3 16 7 F T qv 1 112 8
9 F qv 1 112 8 9 F wgate F wgate F wgate F base kv 3 7 16 F wgate T base gate F kv 3 7 16 F ng kv 3 7 16 T rh 3 16 7 F
T qv 1 112 8 9 F F wgate F wgate F base ng kv 3 7 16 F wgate T base gate F kv 3 7 16 F ng kv 3 7 16 T rh 3 16 7 T T qv
1 112 8 9 T wgate F wgate F base kv 3 2 16 F wgate T base gate F kv 3 2 16 F ng kv 3 2 16 T rh 3 16 2 F T qv 1 112 2 8
T wgate F wgate F wgate F base kv 3 2 16 F wgate T base gate F kv 3 2 16 F ng kv 3 2 16 T rh 3 16 2 F T qv 1 112 2 8 T
F wgate F wgate F base ng kv 3 2 16 F wgate T base gate F kv 3 2 16 F ng kv 3 2 16 T rh 3 16 2 T T qv 1 112 2 8 F
wgate F wgate F base kv 3 15 16 F wgate T base gate F kv 3 15 16 F ng kv 3 15 16 T rh 3 16 15 F T qv 1 112 8 15 T
wgate F wgate F wgate F base kv 3 15 16 F wgate T base gate F kv 3 15 16 F ng kv 3 15 16 T rh 3 16 15 F T qv 1 112 8
15 T F wgate F wgate F base ng kv 3 15 16 F wgate T base gate F kv 3 15 16 F ng kv 3 15 16 T rh 3 16 15 T T qv 1 112 8
15 F wgate F wgate F base kv 3 2 16 F wgate T base gate F kv 3 2 16 F ng kv 3 2 16 T rh 3 16 2 F T qv 1 112 4 8 F
wgate F wgate F wgate F base kv 3 2 16 F wgate T base gate F kv 3 2 16 F ng kv 3 2 16 T rh 3 16 2 F T qv 1 112 4 8 F F
wgate F wgate F base ng kv 3 2 16 F wgate T base gate F kv 3 2 16 F ng kv 3 2 16 T rh 3 16 2 T T qv 1 112 4 8 T base
gate F tp 18 32 F tq 18 32 qv 1 115 9 12 T qv 1 130 2 20 F base gate F kv 4 4 18 F ng kv 4 4 18 qv 1 140 2 20 F wgate
T base gate F kv 4 4 18 F ng kv 4 4 18 T rh 4 18 4 T wgate T base gate F tp 18 32 F tq 18 32 T ka 4 18 3 F qv 1 146 2
20 F qv 1 146 2 20 T qv 1 146 4 17 T wgate F base ng kv 4 4 18 F wgate T base gate F kv 4 4 18 F ng kv 4 4 18 T rh 4
18 4 T wgate F base kv 4 13 18 F wgate T base gate F kv 4 13 18 F ng kv 4 13 18 T rh 4 18 13 F wgate F base tq 8 18 F
wgate T base gate F tp 8 18 F tq 8 18 T ka 4 18 0 T wgate F base tp 9 18 F wgate T base gate F tp 9 18 F tq 9 18 T ka
4 18 1 T wgate F base tq 18 29 F wgate T base gate F tp 18 29 F tq 18 29 T ka 4 18 2 F wgate F base tq 18 32 F wgate T
base gate F tp 18 32 F tq 18 32 T ka 4 18 3 F wgate F base tq 12 18 F wgate T base gate F tp 12 18 F tq 12 18 T ka 4
18 5 F wgate F base tp 13 18 F wgate T base gate F tp 13 18 F tq 13 18 T ka 4 18 6 F wgate F base tp 18 34 F wgate T
base gate F tp 18 34 F tq 18 34 T ka 4 18 7 F qv 1 172 8 9 T qv 1 196 8 9 T qv 1 199 8 12 T wgate F base kv 6 11 12 F
wgate T base gate F kv 6 11 12 F ng kv 6 11 12 T rh 6 12 11 T wgate F base kv 6 12 15 F wgate T base gate F kv 6 12 15
F ng kv 6 12 15 T rh 6 12 15 F wgate F base kv 6 12 16 F wgate T base gate F kv 6 12 16 F ng kv 6 12 16 T rh 6 12 16 F
wgate F base ng kv 6 12 20 F wgate T base gate F kv 6 12 20 F ng kv 6 12 20 T rh 6 12 20 T wgate F base tq 12 23 F
wgate T base gate F tp 12 23 F tq 12 23 T ka 6 12 0 T wgate F base tq 12 27 F wgate T base gate F tp 12 27 F tq 12 27
T ka 6 12 1 T wgate T base gate F tp 12 31 F tq 12 31 T ka 6 12 2 F wgate F base tp 12 31 F wgate T base gate F tp 12
31 F tq 12 31 T ka 6 12 2 F wgate T base gate F tp 12 31 F tq 12 31 T ka 6 12 2 T wgate F base tq 12 31 F wgate T base
gate F tp 12 31 F tq 12 31 T ka 6 12 2 T wgate T base gate F tp 12 20 F tq 12 20 T ka 6 12 3 F wgate T base gate F tp
12 20 F tq 12 20 T ka 6 12 3 T wgate F base tq 12 20 F wgate T base gate F tp 12 20 F tq 12 20 T ka 6 12 3 T wgate F
base tq 12 13 F wgate T base gate F tp 12 13 F tq 12 13 T ka 6 12 4 T wgate F base tq 12 14 F wgate T base gate F tp
12 14 F tq 12 14 T ka 6 12 5 F wgate F base tq 12 35 F wgate T base gate F tp 12 35 F tq 12 35 T ka 6 12 7 F wgate F
base ng kv 6 2 12 F wgate T base gate F kv 6 2 12 F ng kv 6 2 12 T rh 6 12 2 T wgate F base ng kv 6 12 13 F wgate T
base gate F kv 6 12 13 F ng kv 6 12 13 T rh 6 12 13 F wgate F base ng kv 6 12 18 F wgate T base gate F kv 6 12 18 F ng
kv 6 12 18 T rh 6 12 18 F wgate F base tp 12 23 F wgate T base gate F tp 12 23 F tq 12 23 T ka 6 12 0 T wgate F base
tp 12 27 F wgate T base gate F tp 12 27 F tq 12 27 T ka 6 12 1 T wgate F base tq 12 20 F wgate T base gate F tp 12 20
F tq 12 20 T ka 6 12 3 F wgate F base tp 12 13 F wgate T base gate F tp 12 13 F tq 12 13 T ka 6 12 4 T wgate F base tp
12 14 F wgate T base gate F tp 12 14 F tq 12 14 T ka 6 12 5 F wgate F base tp 12 35 F wgate T base gate F tp 12 35 F
tq 12 35 T ka 6 12 7 F wgate F base kv 7 0 19 F wgate T base gate F kv 7 0 19 F ng kv 7 0 19 T rh 7 19 0 F wgate F
base ng kv 7 18 19 F wgate T base gate F kv 7 18 19 F ng kv 7 18 19 T rh 7 19 18 T wgate F base ng kv 7 19 20 F wgate
T base gate F kv 7 19 20 F ng kv 7 19 20 T rh 7 19 20 F wgate F base tq 19 24 F wgate T base gate F tp 19 24 F tq 19
24 T ka 7 19 0 F wgate F base tp 19 28 F wgate T base gate F tp 19 28 F tq 19 28 T ka 7 19 1 T wgate F base tq 15 19 F
wgate T base gate F tp 15 19 F tq 15 19 T ka 7 19 2 F wgate F base tp 17 19 F wgate T base gate F tp 17 19 F tq 17 19
T ka 7 19 3 F wgate F base tp 19 34 F wgate T base gate F tp 19 34 F tq 19 34 T ka 7 19 4 T wgate F base tp 19 35 F
wgate T base gate F tp 19 35 F tq 19 35 T ka 7 19 6 T qv 1 244 4 20 T base gate T ng kv 3 2 20 T tp 2 32 base gate T
kv 3 2 20 T tq 2 32 base gate F gate T kv 3 2 20 T tq 2 32 F gate T ng kv 3 2 20 T tp 2 32 base yv 2 0 1 4 5 base yv 2
4 5 0 1 base fail 2 [ 0 4 1 5 ] base tpv 2 12 0 base yv 2 0 2 4 5 base yv 2 4 5 0 2 base fail 2 [ 0 4 2 5 ] base yv 2
0 6 4 5 base yv 2 4 5 0 6 base fail 2 [ 0 4 6 5 ] base tpv 2 44 32 base yv 3 0 5 1 6 base yv 3 1 6 0 5 base yv 3 0 5 1
3 base yv 3 1 3 0 5 base yv 3 0 6 1 3 base yv 3 1 3 0 6 base yv 3 0 6 5 3 base yv 3 5 3 0 6 base yv 3 1 6 5 3 base yv
3 5 3 1 6 base fail 3 [ 0 1 5 6 3 ] base tpv 3 5 0 base tpv 3 69 0 base yv 4 1 3 4 6 base yv 4 4 6 1 3 base yv 4 1 3 4
5 base yv 4 4 5 1 3 base yv 4 1 6 4 5 base yv 4 4 5 1 6 base yv 4 1 6 3 5 base yv 4 3 5 1 6 base yv 4 4 6 3 5 base yv
4 3 5 4 6 base fail 4 [ 1 4 3 6 5 ] base tpv 4 10 0 base yv 4 0 4 1 3 base yv 4 1 3 0 4 base fail 4 [ 0 1 4 3 ] base
fail 4 [ 1 4 6 5 ] base tpv 4 138 0 base yv 4 0 4 1 6 base yv 4 1 6 0 4 base yv 4 0 6 1 3 base yv 4 1 3 0 6 base yv 4
0 6 4 3 base yv 4 4 3 0 6 base yv 4 1 6 4 3"

/-- Names, chunk 8. -/
noncomputable def namesCore8 : List W := prefix_terms% W V "
base yv 4 4 3 1 6 base fail 4 [ 0 1 4 6 3 ] base tpv 4 138 128 base yv 4 1 2 4 6 base yv 4 4 6 1 2 base yv 4 0 4 1 2
base yv 4 1 2 0 4 base yv 4 0 2 1 6 base yv 4 1 6 0 2 base yv 4 0 2 1 3 base yv 4 1 3 0 2 base yv 4 0 2 4 6 base yv 4
4 6 0 2 base yv 4 0 2 4 3 base yv 4 4 3 0 2 base yv 4 0 6 2 3 base yv 4 2 3 0 6 base yv 4 1 2 4 3 base yv 4 4 3 1 2
base yv 4 1 6 2 3 base yv 4 2 3 1 6 base yv 4 4 6 2 3 base yv 4 2 3 4 6 base fail 4 [ 0 1 4 2 6 3 ] sf 0 4 0 0 [ 0 1 4
2 6 3 ] base tpv 4 42 32 base tpv 4 42 0 base yv 7 0 2 4 5 base yv 7 4 5 0 2 base fail 7 [ 0 4 2 5 ] base yv 8 0 1 4 5
base yv 8 4 5 0 1 base fail 8 [ 0 4 1 5 ] base tpv 8 17 0 base yv 8 0 5 1 6 base yv 8 1 6 0 5 base yv 8 0 5 1 3 base
yv 8 1 3 0 5 base yv 8 0 6 1 3 base yv 8 1 3 0 6 base yv 8 0 6 5 3 base yv 8 5 3 0 6 base yv 8 1 6 5 3 base yv 8 5 3 1
6 base tpv 8 25 24 base yv 8 0 4 1 2 base yv 8 1 2 0 4 base yv 8 0 4 1 6 base yv 8 1 6 0 4 base yv 8 0 4 1 3 base yv 8
1 3 0 4 base yv 8 0 2 1 6 base yv 8 1 6 0 2 base yv 8 0 2 1 3 base yv 8 1 3 0 2 base yv 8 0 2 4 6 base yv 8 4 6 0 2
base yv 8 0 2 4 3 base yv 8 4 3 0 2 base yv 8 0 6 4 3 base yv 8 4 3 0 6 base yv 8 0 6 2 3 base yv 8 2 3 0 6 base yv 8
1 2 4 6 base yv 8 4 6 1 2 base yv 8 1 2 4 3 base yv 8 4 3 1 2 base yv 8 1 6 4 3 base yv 8 4 3 1 6 base yv 8 1 6 2 3
base yv 8 2 3 1 6 base yv 8 4 6 2 3 base yv 8 2 3 4 6 base fail 8 [ 0 1 4 2 6 3 ] base yv 8 0 5 1 2 base yv 8 1 2 0 5
base yv 8 0 2 5 6 base yv 8 5 6 0 2 base yv 8 0 2 5 3 base yv 8 5 3 0 2 base yv 8 1 2 5 6 base yv 8 5 6 1 2 base yv 8
1 2 5 3 base yv 8 5 3 1 2 base yv 8 5 6 2 3 base yv 8 2 3 5 6 base fail 8 [ 0 1 5 2 6 3 ] base tpv 8 81 80 base tpv 9
18 0 base yv 9 0 4 1 3 base yv 9 1 3 0 4 base fail 9 [ 0 1 4 3 ] base yv 9 0 4 1 6 base yv 9 1 6 0 4 base yv 9 0 6 1 3
base yv 9 1 3 0 6 base yv 9 0 6 4 3 base yv 9 4 3 0 6 base yv 9 1 6 4 3 base yv 9 4 3 1 6 base fail 9 [ 0 1 4 6 3 ]
base tpv 9 146 128 base yv 9 0 2 1 6 base yv 9 1 6 0 2 base yv 9 0 2 1 3 base yv 9 1 3 0 2 base yv 9 0 6 2 3 base yv 9
2 3 0 6 base yv 9 1 6 2 3 base yv 9 2 3 1 6 base yv 9 0 4 1 2 base yv 9 1 2 0 4 base yv 9 0 2 4 6 base yv 9 4 6 0 2
base yv 9 0 2 4 3 base yv 9 4 3 0 2 base yv 9 1 2 4 6 base yv 9 4 6 1 2 base yv 9 1 2 4 3 base yv 9 4 3 1 2 base yv 9
4 6 2 3 base yv 9 2 3 4 6 base fail 9 [ 0 1 4 2 6 3 ] base tpv 9 50 32 base yv 11 1 6 4 5 base yv 11 4 5 1 6 base fail
11 [ 1 4 6 5 ] base yv 12 2 6 4 5 base yv 12 4 5 2 6 base fail 12 [ 2 4 6 5 ] base tpv 12 48 0 base tpv 12 56 32 base
tpv 12 56 0 base yv 12 0 6 1 3 base yv 12 1 3 0 6 base yv 12 0 2 1 6 base yv 12 1 6 0 2 base yv 12 0 2 1 3 base yv 12
1 3 0 2 base yv 12 0 6 2 3 base yv 12 2 3 0 6 base yv 12 1 6 2 3 base yv 12 2 3 1 6 base yv 12 0 5 1 2 base yv 12 1 2
0 5 base yv 12 0 5 1 6 base yv 12 1 6 0 5 base yv 12 0 5 1 3 base yv 12 1 3 0 5 base yv 12 0 2 5 6 base yv 12 5 6 0 2
base yv 12 0 2 5 3 base yv 12 5 3 0 2 base yv 12 0 6 5 3 base yv 12 5 3 0 6 base yv 12 1 2 5 6 base yv 12 5 6 1 2 base
yv 12 1 2 5 3 base yv 12 5 3 1 2 base yv 12 1 6 5 3 base yv 12 5 3 1 6 base yv 12 5 6 2 3 base yv 12 2 3 5 6 base fail
12 [ 0 1 5 2 6 3 ] sf 0 12 0 0 [ 0 1 5 2 6 3 ] base tpv 12 50 48 base yv 13 2 3 4 6 base yv 13 4 6 2 3 base yv 13 0 5
1 6 base yv 13 1 6 0 5 base yv 13 0 5 1 3 base yv 13 1 3 0 5 base yv 13 0 6 1 3 base yv 13 1 3 0 6 base yv 13 0 6 5 3
base yv 13 5 3 0 6 base yv 13 1 6 5 3 base yv 13 5 3 1 6 base fail 13 [ 0 1 5 6 3 ] base yv 13 0 5 1 2 base yv 13 1 2
0 5 base yv 13 0 2 1 6 base yv 13 1 6 0 2 base yv 13 0 2 1 3 base yv 13 1 3 0 2 base yv 13 0 2 5 6 base yv 13 5 6 0 2
base yv 13 0 2 5 3 base yv 13 5 3 0 2 base yv 13 0 6 2 3 base yv 13 2 3 0 6 base yv 13 1 2 5 6 base yv 13 5 6 1 2 base
yv 13 1 2 5 3 base yv 13 5 3 1 2 base yv 13 1 6 2 3 base yv 13 2 3 1 6 base yv 13 5 6 2 3 base yv 13 2 3 5 6 base fail
13 [ 0 1 5 2 6 3 ]"

/-- Names, chunk 9. -/
noncomputable def namesCore9 : List W := prefix_terms% W V "
base yv 13 0 4 1 2 base yv 13 1 2 0 4 base yv 13 0 4 1 6 base yv 13 1 6 0 4 base yv 13 0 4 1 3 base yv 13 1 3 0 4 base
yv 13 0 2 4 6 base yv 13 4 6 0 2 base yv 13 0 2 4 3 base yv 13 4 3 0 2 base yv 13 0 6 4 3 base yv 13 4 3 0 6 base yv
13 1 2 4 6 base yv 13 4 6 1 2 base yv 13 1 2 4 3 base yv 13 4 3 1 2 base yv 13 1 6 4 3 base yv 13 4 3 1 6 base fail 13
[ 0 1 4 2 6 3 ] base tpv 13 80 0 base tpv 13 81 64 base tpv 13 81 80 base yv 14 1 6 4 5 base yv 14 4 5 1 6 base fail
14 [ 1 4 6 5 ] base tpv 14 96 0 base yv 14 1 2 4 5 base yv 14 4 5 1 2 base fail 14 [ 1 4 2 5 ] base tpv 14 97 96 base
yv 15 0 6 3 5 base yv 15 3 5 0 6 base fail 15 [ 0 3 6 5 ] base tpv 15 132 0 base yv 15 0 5 1 6 base yv 15 1 6 0 5 base
yv 15 0 5 1 3 base yv 15 1 3 0 5 base yv 15 0 6 1 3 base yv 15 1 3 0 6 base yv 15 0 6 5 3 base yv 15 5 3 0 6 base yv
15 1 6 5 3 base yv 15 5 3 1 6 base fail 15 [ 0 1 5 6 3 ] base yv 15 0 6 3 2 base yv 15 3 2 0 6 base yv 15 0 2 3 5 base
yv 15 3 5 0 2 base yv 15 0 2 6 5 base yv 15 6 5 0 2 base yv 15 3 2 6 5 base yv 15 6 5 3 2 base fail 15 [ 0 3 6 2 5 ]
base tpv 15 196 64 base yv 16 0 4 1 6 base yv 16 1 6 0 4 base yv 16 0 4 1 3 base yv 16 1 3 0 4 base yv 16 0 6 1 3 base
yv 16 1 3 0 6 base yv 16 0 6 4 3 base yv 16 4 3 0 6 base yv 16 1 6 4 3 base yv 16 4 3 1 6 base yv 16 0 6 3 2 base yv
16 3 2 0 6 base yv 16 0 6 3 4 base yv 16 3 4 0 6 base yv 16 0 2 3 4 base yv 16 3 4 0 2 base yv 16 0 2 6 4 base yv 16 6
4 0 2 base yv 16 3 2 6 4 base yv 16 6 4 3 2 base fail 16 [ 0 3 6 2 4 ] base yv 16 0 4 1 2 base yv 16 1 2 0 4 base yv
16 0 2 1 6 base yv 16 1 6 0 2 base yv 16 0 2 1 3 base yv 16 1 3 0 2 base yv 16 0 2 4 6 base yv 16 4 6 0 2 base yv 16 0
2 4 3 base yv 16 4 3 0 2 base yv 16 0 6 2 3 base yv 16 2 3 0 6 base yv 16 1 2 4 6 base yv 16 4 6 1 2 base yv 16 1 2 4
3 base yv 16 4 3 1 2 base yv 16 1 6 2 3 base yv 16 2 3 1 6 base yv 16 4 6 2 3 base yv 16 2 3 4 6 base fail 16 [ 0 1 4
2 6 3 ] base tpv 16 9 8 base tpv 17 136 0 base yv 17 0 4 1 3 base yv 17 1 3 0 4 base fail 17 [ 0 1 4 3 ] base yv 17 1
6 4 5 base yv 17 4 5 1 6 base fail 17 [ 1 4 6 5 ] base yv 18 0 2 1 6 base yv 18 1 6 0 2 base yv 18 0 2 1 3 base yv 18
1 3 0 2 base yv 18 0 6 1 3 base yv 18 1 3 0 6 base yv 18 0 6 2 3 base yv 18 2 3 0 6 base yv 18 1 6 2 3 base yv 18 2 3
1 6 base yv 18 0 4 1 2 base yv 18 1 2 0 4 base yv 18 0 4 1 6 base yv 18 1 6 0 4 base yv 18 0 4 1 3 base yv 18 1 3 0 4
base yv 18 0 2 4 6 base yv 18 4 6 0 2 base yv 18 0 2 4 3 base yv 18 4 3 0 2 base yv 18 0 6 4 3 base yv 18 4 3 0 6 base
yv 18 1 2 4 6 base yv 18 4 6 1 2 base yv 18 1 2 4 3 base yv 18 4 3 1 2 base yv 18 1 6 4 3 base yv 18 4 3 1 6 base yv
18 4 6 2 3 base yv 18 2 3 4 6 base fail 18 [ 0 1 4 2 6 3 ] base yv 19 0 5 1 2 base yv 19 1 2 0 5 base yv 19 0 5 1 6
base yv 19 1 6 0 5 base yv 19 0 5 1 3 base yv 19 1 3 0 5 base yv 19 0 2 1 6 base yv 19 1 6 0 2 base yv 19 0 2 1 3 base
yv 19 1 3 0 2 base yv 19 0 6 1 3 base yv 19 1 3 0 6 base yv 19 0 2 5 6 base yv 19 5 6 0 2 base yv 19 0 2 5 3 base yv
19 5 3 0 2 base yv 19 0 6 5 3 base yv 19 5 3 0 6 base yv 19 0 6 2 3 base yv 19 2 3 0 6 base yv 19 1 2 5 6 base yv 19 5
6 1 2 base yv 19 1 2 5 3 base yv 19 5 3 1 2 base yv 19 1 6 5 3 base yv 19 5 3 1 6 base yv 19 1 6 2 3 base yv 19 2 3 1
6 base yv 19 5 6 2 3 base yv 19 2 3 5 6 base fail 19 [ 0 1 5 2 6 3 ] base tpv 19 160 0 base yv 19 0 6 3 2 base yv 19 3
2 0 6 base yv 19 0 6 3 5 base yv 19 3 5 0 6 base yv 19 0 2 3 5 base yv 19 3 5 0 2 base yv 19 0 2 6 5 base yv 19 6 5 0
2 base yv 19 3 2 6 5 base yv 19 6 5 3 2 base fail 19 [ 0 3 6 2 5 ] base tpv 19 162 160 base yv 20 0 4 1 2 base yv 20 1
2 0 4 base yv 20 0 4 1 6 base yv 20 1 6 0 4 base yv 20 0 4 1 3 base yv 20 1 3 0 4 base yv 20 0 2 1 6 base yv 20 1 6 0
2 base yv 20 0 2 1 3 base yv 20 1 3 0 2 base yv 20 0 6 1 3 base yv 20 1 3 0 6 base yv 20 0 2 4 6 base yv 20 4 6 0 2
base yv 20 0 2 4 3 base yv 20 4 3 0 2 base yv 20 0 6 4 3 base yv 20 4 3 0 6 base yv 20 0 6 2 3 base yv 20 2 3 0 6"

/-- Names, chunk 10. -/
noncomputable def namesCore10 : List W := prefix_terms% W V "
base yv 20 1 2 4 6 base yv 20 4 6 1 2 base yv 20 1 2 4 3 base yv 20 4 3 1 2 base yv 20 1 6 4 3 base yv 20 4 3 1 6 base
yv 20 1 6 2 3 base yv 20 2 3 1 6 base yv 20 4 6 2 3 base yv 20 2 3 4 6 base fail 20 [ 0 1 4 2 6 3 ] base tpv 20 72 0
base yv 20 0 6 3 2 base yv 20 3 2 0 6 base yv 20 0 6 3 4 base yv 20 3 4 0 6 base yv 20 0 2 3 4 base yv 20 3 4 0 2 base
yv 20 0 2 6 4 base yv 20 6 4 0 2 base yv 20 3 2 6 4 base yv 20 6 4 3 2 base fail 20 [ 0 3 6 2 4 ] base tpv 20 73 72
base yv 20 0 2 4 5 base yv 20 4 5 0 2 base fail 20 [ 0 4 2 5 ] base fail 20 [ 2 4 3 6 ] base yv 20 0 4 3 2 base yv 20
3 2 0 4 base yv 20 0 4 3 5 base yv 20 3 5 0 4 base yv 20 0 2 3 5 base yv 20 3 5 0 2 base yv 20 3 2 4 5 base yv 20 4 5
3 2 base fail 20 [ 0 3 4 2 5 ] base tpv 20 76 0 base tpv 20 76 72 base tpv 21 9 0 base yv 21 0 2 4 5 base yv 21 4 5 0
2 base fail 21 [ 0 4 2 5 ] base yv 21 0 6 4 5 base yv 21 4 5 0 6 base fail 21 [ 0 4 6 5 ] base tpv 21 25 0 base tpv 21
9 8 base tpv 21 41 8 base yv 22 1 2 4 5 base yv 22 4 5 1 2 base fail 22 [ 1 4 2 5 ] base tpv 22 33 0 base yv 22 0 6 4
5 base yv 22 4 5 0 6 base fail 22 [ 0 4 6 5 ] base yv 25 0 5 1 6 base yv 25 1 6 0 5 base yv 25 0 5 1 3 base yv 25 1 3
0 5 base yv 25 0 6 1 3 base yv 25 1 3 0 6 base yv 25 0 6 5 3 base yv 25 5 3 0 6 base yv 25 1 6 5 3 base yv 25 5 3 1 6
base fail 25 [ 0 1 5 6 3 ] base tpv 25 134 132 base yv 25 0 2 4 5 base yv 25 4 5 0 2 base fail 25 [ 0 4 2 5 ] base tpv
25 38 36 base tpv 25 6 4 base yv 27 0 2 4 5 base yv 27 4 5 0 2 base fail 27 [ 0 4 2 5 ] base yv 27 1 2 4 5 base yv 27
4 5 1 2 base fail 27 [ 1 4 2 5 ] base tpv 27 66 64 base tpv 27 67 64 base tpv 27 66 0 base yv 27 1 6 4 5 base yv 27 4
5 1 6 base fail 27 [ 1 4 6 5 ] base tpv 27 98 96 base yv 28 1 6 4 5 base yv 28 4 5 1 6 base fail 28 [ 1 4 6 5 ] base
tpv 28 130 0 base tpv 29 20 0 base yv 30 0 2 4 5 base yv 30 4 5 0 2 base fail 30 [ 0 4 2 5 ] base tpv 30 36 0 base tpv
30 38 36 base yv 30 0 6 4 5 base yv 30 4 5 0 6 base fail 30 [ 0 4 6 5 ] base tpv 30 100 96 base tpv 30 36 32 base yv
32 0 5 1 6 base yv 32 1 6 0 5 base yv 32 0 5 1 3 base yv 32 1 3 0 5 base yv 32 0 6 1 3 base yv 32 1 3 0 6 base yv 32 0
6 5 3 base yv 32 5 3 0 6 base yv 32 1 6 5 3 base yv 32 5 3 1 6 base fail 32 [ 0 1 5 6 3 ] base yv 32 0 2 4 5 base yv
32 4 5 0 2 base fail 32 [ 0 4 2 5 ] base yv 32 0 1 4 5 base yv 32 4 5 0 1 base fail 32 [ 0 4 1 5 ] base yv 32 2 3 4 6
base yv 32 4 6 2 3 base yv 32 2 3 4 5 base yv 32 4 5 2 3 base yv 32 2 6 4 5 base yv 32 4 5 2 6 base yv 32 2 6 3 5 base
yv 32 3 5 2 6 base yv 32 4 6 3 5 base yv 32 3 5 4 6 base fail 32 [ 2 4 3 6 5 ] base yv 32 0 4 3 2 base yv 32 3 2 0 4
base yv 32 0 4 3 5 base yv 32 3 5 0 4 base yv 32 0 2 3 5 base yv 32 3 5 0 2 base yv 32 3 2 4 5 base yv 32 4 5 3 2 base
fail 32 [ 0 3 4 2 5 ] base yv 32 1 3 4 6 base yv 32 4 6 1 3 base yv 32 1 3 4 5 base yv 32 4 5 1 3 base yv 32 1 6 4 5
base yv 32 4 5 1 6 base yv 32 1 6 3 5 base yv 32 3 5 1 6 base fail 32 [ 1 4 3 6 5 ] base tpv 32 25 8 base tpv 32 24 16
base tpv 32 24 0 base tpv 32 28 16 base yv 32 0 6 3 2 base yv 32 3 2 0 6 base yv 32 0 6 3 5 base yv 32 3 5 0 6 base yv
32 0 2 6 5 base yv 32 6 5 0 2 base yv 32 3 2 6 5 base yv 32 6 5 3 2 base fail 32 [ 0 3 6 2 5 ] base fail 32 [ 2 4 6 5
] base fail 32 [ 1 4 6 5 ] base tpv 32 184 48 base tpv 32 152 16 base tpv 32 56 48 base tpv 33 40 0 base yv 33 0 6 4 5
base yv 33 4 5 0 6 base fail 33 [ 0 4 6 5 ] base yv 33 1 6 4 5 base yv 33 4 5 1 6 base fail 33 [ 1 4 6 5 ] base tpv 33
40 32 ty 3 15 0 0 4 3 2 ty 3 15 0 0 4 3 5 ty 3 15 0 0 2 3 5 ty 3 15 0 3 5 0 2 ty 3 15 0 0 2 4 5 ty 3 15 0 4 5 0 2 ty 3
15 0 4 5 3 2 tfail 3 15 0 [ 0 3 4 2 5 ] ty 3 16 0 2 3 4 6 ty 3 16 0 4 6 2 3 ty 3 16 0 4 5 2 3 ty 3 16 0 2 6 4 5 ty 3
16 0 4 5 2 6 ty 3 16 0 2 6 3 5 ty 3 16 0 3 5 2 6 ty 3 16 0 4 6 3 5 ty 3 16 0 3 5 4 6 tfail 3 16 0 [ 2 4 3 6 5 ] sf 1 3
16 0 [ 2 4 3 6 5 ] sf 1 3 16 1 [ 0 3 4 1 5 ] ty 4 18 1 0 2 4 5 ty 4 18 1 4 5 0 2 tfail 4 18 1 [ 0 4 2 5 ] ty 6 12 0 4
6 2 3 ty 6 12 0 4 5 2 3 ty 6 12 0 4 5 2 6 ty 6 12 0 2 6 3 5"

/-- Names, chunk 11. -/
noncomputable def namesCore11 : List W := prefix_terms% W V "
ty 6 12 0 3 5 2 6 ty 6 12 0 4 6 3 5 ty 6 12 0 3 5 4 6 tfail 6 12 0 [ 2 4 3 6 5 ] ty 6 12 1 0 2 4 5 tfail 6 12 1 [ 0 4
2 5 ] wgate F base tq 12 31 F wgate T base gate F tp 12 31 F tq 12 31 T ka 6 12 2 F ty 6 12 1 3 2 0 4 ty 6 12 1 0 4 3
5 ty 6 12 1 3 5 0 4 ty 6 12 1 0 2 3 5 ty 6 12 1 3 5 0 2 ty 6 12 1 3 2 4 5 tfail 6 12 1 [ 0 3 4 2 5 ] wgate F base tp
12 31 F wgate T base gate F tp 12 31 F tq 12 31 T ka 6 12 2 T ty 7 19 1 4 5 0 6 ty 7 19 1 0 4 1 6 ty 7 19 1 0 4 1 5 ty
7 19 1 1 5 0 4 ty 7 19 1 0 6 1 5 ty 7 19 1 1 5 0 6 ty 7 19 1 4 5 1 6 tfail 7 19 1 [ 0 1 4 6 5 ] tfail 7 19 1 [ 1 4 6 5
] wgate F base tq 19 28 F wgate T base gate F tp 19 28 F tq 19 28 T ka 7 19 1 F"

/-- The name chunks of the core. -/
noncomputable def chunksCore : List (List W) := [namesCore0, namesCore1, namesCore2, namesCore3, namesCore4, namesCore5, namesCore6, namesCore7,
  namesCore8, namesCore9, namesCore10, namesCore11]

/-- Rows, chunk 0. -/
noncomputable def rowsCore0 : List Nat := nats% "
0x9000700000016 0xc00110002000d00080000000400050019 0x1600130002000c00090001000400050019
0x1400190002000c00090001000400050019 0x1d001b00000016 0x1e001d00040005001400020002000300060019
0x1a002100040005001400020002000300060019 0x1c001f00040005001400020002000300060019
0x2002500040000001100040007000300060019 0x22000500040000001100040007000300060019
0x24000300040000001100040007000300060019 0x28000f00060001000d00080006000400060019
0x28000b00040001000600040001000000060009 0x24000900050000000700030001000000060009
0x22000700050000000700030001000000060009 0x6002300050000000700030001000000060009
0x8002500050000000700030001000000060009 0x12002b00050001000500040001000000060009
0x14002d00050001000500040001000000060009 0x2a001300050001000500040001000000060009
0x1c002f00030000000600030002000000060009 0x1a003100030000000600030002000000060009
0x30001b00030000000600030002000000060009 0x2e001d00030000000600030002000000060009 0x4d004b00000016 0x16603eb00000015
0x167008103ea00000015 0x8203ed00000015 0x3eb03ef00000015 0x3ea03ec03ee00000015 0x171008103f200000015 0x3f303f500000015
0x17803f700000015 0x179008103f600000015 0x8203f900000015 0x3f703fb00000015 0x3f603f803fa00000015 0x17a03fd00000015
0x3403ff00000015 0x3fc03fe040000000015 0x180040300000015 0x34040500000015 0x4020404040600000015 0x15e040b00000015
0x94040d00000015 0x40a040c040e00000015 0x162041100000015 0x94041300000015 0x4100412041400000015
0x415040f0408000900080006000200040005000e 0xa070b00000015 0xc070d00000015 0x70a070c070e00000015 0x6071100000015
0x18e071300000015 0x7100712071400000015 0x7150174001100050004000000110005000e 0x1750007071600000015 0x717071900000015
0x1dd0077071a00000015 0x71b071d00000015 0x8071f00000015 0x1dc072100000015 0x71e0720072200000015
0x7230174001400110004000000110005000e 0x18c01dd001400110005000000110005000e 0x70f065604b50012000d0008000000110005000e
0x1a072500000015 0x706072700000015 0x7240726072800000015 0x1d8072b00000015 0x82072d00000015 0x72a072c072e00000015
0x70604b2015401d9001300120008000300110005000e 0x1dd0051073000000015 0x17209a100000015 0x99e09a009a200000015
0x35a09a500000015 0x13a09a700000015 0x9a409a609a800000015 0x9a909a309ab0001001000060004000200030006001f
0x161013d09ac00000015 0x9ad09af00000015 0x97b09b009ae0001001000090004000200030006001f 0x167013909b200000015
0x9b309b500000015 0x98109b609b40001000f000c0004000200030006001f 0x17209b900000015 0x13209bb00000015
0x9b809ba09bc00000015 0x167013d09be00000015 0x9bf09c100000015 0x9bd09c209c000010010000c0004000200030006001f
0x18009c500000015 0x13209c700000015 0x9c409c609c800000015 0x167014709ca00000015 0x9cb09cd00000015
0x9c909d009cc00010014000c0004000200030006001f 0x13a09d300000015 0xcb00c6900230061000a00a5000400030012
0xcb20c6900230061000a000000a500000004000000060029 0x3650cb90005000400020000000700050010
0x49b0cbb0002000000050004000700050010 0x49f0cbb0002000000050004000700050010 0xcba0cb80cbd00000011
0xcbc00b100f50013000700020012 0x15f0cbf0005000400010000000800050010 0xcc10001000000050004000800050010
0xcc00cbe0cc300000011 0xcc20cdb00290082008000190003000800030012 0xcdd0002000100040000000800050010
0x2430cdf0004000000020001000800050010 0xce10006000100040000000800050010 0x44f0ce30004000000060001000800050010
0xce50003000100040000000800050010 0x12f0ce70004000000030001000800050010 0x44f0ceb0002000000060001000800050010
0x46b0ced0003000100020000000800050010 0x12f0cef0002000000030001000800050010 0x4c30cf10006000400020000000800050010
0x44f0cf30002000000060004000800050010 0x4c30cf50003000400020000000800050010 0x12f0cf70002000000030004000800050010
0x4b50cf90003000400060000000800050010 0x1470fe10004000000050003001400050010 0x1830fe30005000300020000001400050010
0x1bb0fe30005000300020000001400050010 0x1470fe50002000000050003001400050010 0x1830fd30005000400020000001400050010
0x1bb0fd30005000400020000001400050010 0x1570fd50002000000050004001400050010 0x1d30fe70005000400020003001400050010
0x1bb0fe70005000400020003001400050010 0x1c70fe90002000300050004001400050010 0x1b10fe90002000300050004001400050010
0xfe80fe60fd40fd20fe40fe20fe00fde0fdc0fda0feb00000011 0xfd80fed001c001a0053004c005f001400030012
0xfce0fef001c001a0053004c005b001400030012 0xfea0fef001c001a0053004c0017001400030012
0xfd80fb9001b00530048005f001400030012 0xfea0fb9001b005300480017001400030012 0x4390ff30005000400020000001500050010
0x6390ff50002000000050004001500050010 0xff40ff20ff700000011 0x4390ff90005000400060000001500050010
0x78d0ffb0006000000050004001500050010 0xffa0ff80ffd00000011 0xff1004b00550087008300090002001500030012
0xfff004b005500870082008000190002001500030012"

/-- Rows, chunk 1. -/
noncomputable def rowsCore1 : List Nat := nats% "
0x51004f00000016 0x54005700000015 0x46005900000015 0x560058005a00000015 0x530049005c00000015 0x5d005f00000015
0x1c005e00060005000400020001000000060009 0x1c005b00060005000400020001000000060009 0x63006100000016
0x680064001300040002000500020001000000060009 0x640042006700060004000500020001000000060009 0x83008100000016
0x80000a00050002000400030001000000060009 0x62008500060000000500030001000000060009
0x62008600060000000500030001000000060009 0x84008900000015 0x42008b00000015 0x88008a008c00000015
0x66008d006100060004000500030001000000060009 0x62008d006900060004000500030001000000060009 0x95009300000016
0x3800a100000015 0x8000a300000015 0xa000a200a400000015 0x9200a700000015 0x1670093041600000015 0x417041900000015
0x172015e012a03f00010000f0008000200040005000e 0x16c041b00000015 0xae041d00000015 0x41a041c041e00000015
0x15e000a03130379000d00080004000300040005000e 0x1800178016c00140012000f000400040005000e 0x1790051042400000015
0x425042700000015 0x1610027042800000015 0x429042b00000015 0x2fc042d00000015 0x176042f00000015 0x42c042e043000000015
0x435016b043200000015 0x433043700000015 0x180017c0356043600140013000e000b00040005000e
0x17c043101720357001300110010000b00040005000e 0x180017c01760169001400130011000e00040005000e
0x1800176016a017f001400130011000e00040005000e 0x32b015c043b0001000800030000001500040006000f
0x15c0438032e0001000800030000001500040006000f 0x12a043803e7000400020001001500040006000f
0x15c043c014f0001000800030000001600040006000f 0x731073300000015 0x23c073404ec0001000800000000001600110006000f
0x1e0073203e7001400110000002000110006000f 0x4b4072f01e10001001200080001002000110006000f
0x53201da01e10001001200090001002000110006000f 0x53201e201d90001001200090001002000110006000f
0x1dc073903e7001400110000002100110006000f 0x1d8073a069100060003000200120004000d 0x73c01ac069100060004000200120004000d
0x1e700db073e00000015 0x73f074100000015 0x1d8013e074206910011000e0002000100120005000e 0x1e6074500000015
0x34074700000015 0x7440746074800000015 0x92074b00000015 0x1e70093074a00000015 0x1e4074d00000015 0x74b074f00000015
0x74a074c074e00000015 0x752075100000015 0x1e4075500000015 0x7500754075600000015
0x757006c030c069100140012000e000300120005000e 0x1e70423075800000015 0x13209d500000015 0x9d209d409d600000015
0x9d701a809910001000c00020010000200030006001f 0x1d009d900000015 0x13209db00000015 0x9d809da09dc00000015
0x14809df00000015 0x1a809e100000015 0x9de09e009e200000015 0x9e309dd09cf00010014000c0010000200030006001f
0x705013909e800000015 0x9e909eb00000015 0x987099c09ea0001000f00060011000200030006001f 0x15e09ed00000015
0x17209ef00000015 0x9ec09ee09f000000015 0x9f109e604b10001000800040010000400030006001f 0x1b209f900000015
0x1b009fb00000015 0x9f809fa09fc00000015 0x70809ff00000015 0x1c80a0100000015 0x9fe0a000a0200000015
0xa09014b0a0600000015 0xa070a0b00000015 0x12f0cfb0006000000030004000800050010 0x12f0cff0006000000030002000800050010
0x4c30d010006000400020001000800050010 0xd030002000100060004000800050010 0x4c30d050003000400020001000800050010
0xd070002000100030004000800050010 0x4b50d090003000400060001000800050010 0xd0b0006000100030004000800050010
0x4b50d0d0003000200060001000800050010 0x4b50d110003000200060004000800050010 0x4c30d130006000400030002000800050010
0xd120d100d0e0d0c0d0a0d080d060d040d020d000cfe0cfc0cfa0cf80cf60cf40cf20cf00cd00cce0cee0cec0cea0ce80ce60ce40ce20ce00cde0cdc0d1500000011
0x2050d170002000100050000000800050010 0x4c50d190005000000020001000800050010 0x2050cc70006000100050000000800050010
0x1990cc90005000000060001000800050010 0x2050ccb0003000100050000000800050010 0x4b10ccd0005000000030001000800050010
0x2050ce90006000100020000000800050010 0x4b50ccf0003000100060000000800050010 0x12f0cd10006000000030001000800050010
0x4c50d1b0006000500020000000800050010 0x44f0d1d0002000000060005000800050010 0x4c50d1f0003000500020000000800050010
0x12f0d210002000000030005000800050010 0xff61001004b00550087008100090013001500030012
0xffc1003004b005300860084008100290073001500030012 0x7f710050005000400020001001600050010
0x7f910050005000400020001001600050010 0x7fb10050005000400020001001600050010 0x63b10070002000100050004001600050010
0x10061004100900000011 0x1008100b004100870067002100ef001600030012 0x78f100d0005000400060000001600050010
0x43d100f0006000000050004001600050010 0x100e100c101100000011 0x1010100b003f008700690021008c001600030012
0x7d910130006000100050000001900050010 0x82310150005000000060001001900050010 0x30110170003000100050000001900050010
0x82310190005000000030001001900050010 0x737101b0003000100060000001900050010 0x823101d0006000000030001001900050010
0x737101f0003000500060000001900050010 0x44110210006000000030005001900050010 0x73710230003000500060001001900050010
0x7d910250006000100030005001900050010 0x102410221020101e101c101a1018101610141012102700000011
0x102610290078007600d9006b00470086000a001900030012 0x443102b0005000400020000001900050010"

/-- Rows, chunk 2. -/
noncomputable def rowsCore2 : List Nat := nats% "
0x9400a900000015 0xa600a800aa00000015 0xab00a500050002000400030002000000060009
0x8400af00060000000500030002000000060009 0x52006c00b0001d00030001000600030002000000060009 0xb400b300000015
0x1a00b700000015 0xb200b600b800000015 0xb90052006c00030002000600030002000000060009
0x4a002300050000000700030002000000060009 0x52001c00060005000300020001000000060009
0x1c005500060005000300020001000000060009 0x3e003b00060002000500040002000000060009
0x3e003c00060002000500040002000000060009 0x80008600040001000500030002000000060009
0x800054000b00060005000400030001000000060009 0x6c00bd00000015 0x8400bf00000015 0xbc00be00c000000015
0x5200c1003f00040000000600050003000000060009 0x86005200060000000600050003000000060009
0x84004a00040000000700050003000000060009 0x4a008700040000000700050003000000060009 0x4c00c700000015 0x6c00c900000015
0x150015c043f0001000800030000001800040006000f 0x12a0440014f0001000300020001001900040006000f
0x2af0440016d0001000f00020001001900040006000f 0x16c0442030a0001000f00030001001900040006000f
0x1680444039603e70014000e0001001b00040006000f 0x41f0446012b03e7000f00020000001e00040006000f
0x1640448017f00010013000c0001001e00040006000f 0x12a018600950001000400020000002000040006000f
0x3580186011903e7000500040000002000040006000f 0x182018403e7001400040000002000040006000f
0x15e03d901870001000900080001002000040006000f 0x15e018403dc0001000900080001002000040006000f
0x3e303ef018503e7000c00080001002000040006000f 0x3e9018403ee03e7000c00080001002000040006000f
0x15e018403fa0001001200080001002000040006000f 0x3fb0186015f0001001200080001002000040006000f
0x160018601790001001200090001002000040006000f 0x17a018601630001001200090001002000040006000f
0x1660401018503e70012000c0001002000040006000f 0x16a017c044b00010013000e0001002100040006000f 0x189001f045000000015
0x451045300000015 0x188045500000015 0x52045700000015 0x4540456045800000015 0x759075b00000015 0x73d0051075c00000015
0x75d075f00000015 0x1e7004f076000000015 0x761076300000015 0x13e0764017903e7000400020001001500120006000f
0x6900766074003e70014000e0001001b00120006000f 0x1400768034c03e7000300020000001d00120006000f
0x6ec01e801790001001000040000002000120006000f 0x1e601e8017903e7001400040000002000120006000f
0x45c01e8075a03e7001400050000002000120006000f 0x1da01e8076203e7001400110000002000120006000f
0x19601e800810001001200080001002000120006000f 0x8201e801950001001200080001002000120006000f
0x55201ea0001001200090001002000120006000f 0x1ae01ea003303e70012000c0001002000120006000f
0x3401ea01ad03e70012000c0001002000120006000f 0x66001e803e70012000d0001002000120006000f
0x1e8065f03e70012000d0001002000120006000f 0x1da076a075e03e7001300110001002200120006000f
0x6e60144017f00050003000000130004000d 0x70606ab00060004000300130004000d 0x668017c0277000d00040001000000130005000e
0x6aa017c076c02be000f00040002000000130005000e 0x1ed0007077000000015 0x1860a0d00000015 0x98e0a0f00000015
0xa0c0a0e0a1000000015 0x4920a1300000015 0xa160a1500000015 0xa120a140a1800000015
0xa190a110a0a0040000000060004000200040001000300080021 0x9b7014b0a1a00000015 0xa1b0a1d00000015 0x9920a1f00000015
0x1b40a2100000015 0xa1e0a200a2200000015 0x1cc0a2500000015 0x9900a2700000015 0xa240a260a2800000015
0xa290a230a1c00400000000f000c000200040001000300080021 0x4920a2d00000015 0x9f40a2f00000015 0xa2c0a2e0a3000000015
0x1cc0a3300000015 0x9aa0a3500000015 0xa320a340a3600000015 0x99d01d70a3800000015 0xa390a3b00000015
0xa370a310a3a004000000010000f000600040001000300080021 0x1990cd30003000500060000000800050010
0x12f0cd50006000000030005000800050010 0x4b50cfd0003000200060000000800050010 0x4c50d230006000500020001000800050010
0x4b90d250002000100060005000800050010 0x4c50d270003000500020001000800050010 0x4970d290002000100030005000800050010
0x1990cd70003000500060001000800050010 0x4970cd90006000100030005000800050010 0x4970d0f0006000100030002000800050010
0x4b50d2b0003000200060005000800050010 0x4c50d2d0006000500030002000800050010
0xd2c0d2a0d0e0d0c0cd80cd60d280d260d240d220cfe0cfc0cd40cd20d200d1e0d1c0d1a0cd00cce0cee0cec0cea0ce80ccc0cca0cc80cc60d180d160d2f00000011
0xd140d310028002600810051005a000800030012 0xd2e0cc5002700810011004a000800030012 0x4ab0d350003000100040000000900050010
0x5670d370004000000030001000900050010 0xd360d340d3900000011 0xd380d3300bb002b004700120005000900030012
0x4ab0d3b0006000100040000000900050010 0x44d0d3d0004000000060001000900050010 0x2c10d370004000000030001000900050010
0x5330d3f0003000100060000000900050010 0x5330d430003000400060000000900050010 0x5330d470003000400060001000900050010
0x643102b0005000400020000001900050010 0x67f102b0005000400020000001900050010 0x34f102d0002000000050004001900050010
0x641102d0002000000050004001900050010 0x102c102a102f00000011 0x102e10310077006f006a00640047002600ec001900030012
0x102e10330077006f00650047000600ec001900030012 0x44510350005000400020000001b00050010
0x64510370002000000050004001b00050010 0x10361034103900000011 0x827103b0005000400020001001b00050010
0x681103b0005000400020001001b00050010 0x51f103d0002000100050004001b00050010 0x645103d0002000100050004001b00050010
0x103c103a103f00000011 0x10381041009b00db006f007500420013001b00030012
0x10381043009b00db006f0074007200430013001b00030012 0x103e1045009b00db006f007300420010001b00030012
0x7db10470005000400060001001b00050010 0x51f10490006000100050004001b00050010 0x10481046104b00000011
0x104a104d009b00da0096006f007300620070001b00030012 0x56b104f0005000400060001001c00050010
0x7dd10510006000100050004001c00050010 0x1050104e105300000011"

/-- Rows, chunk 3. -/
noncomputable def rowsCore3 : List Nat := nats% "
0xc600c800ca00000015 0x5200cb009f00040000000700060003000000060009 0x520040009d00060002000700060003000000060009
0x62002200050000000700050004000000060009 0x9c003e002700040001000700060005000000060009
0x9e0040002900040001000700060005000000060009 0x9400cd00000015 0x4200cf00000015 0xcc00ce00d000000015
0xd1004600060004000400030002000100060009 0x4800d300000015 0x6200d500000015 0xd200d400d600000015
0x6e006c001d00040000000600030002000100060009 0x1a006c00d900040000000600030002000100060009 0x1a00dd00000015
0x1c00df00000015 0xdc00de00e000000015 0xe100d8009100040003000600030002000100060009
0xd70014006b00050000000500040002000100060009 0x6a0044001300060004000500040002000100060009
0x640042001500060004000500040002000100060009 0x640012004500060004000500040002000100060009 0x6200e300000015
0x6e00e300000015 0x45a03190249044f000d00080003000100050005000e 0x2980462024d00030002000000060004000d
0x4680466046500060003000100060004000d 0x46c0251022d046b000d00080001000000060005000e 0x464047300000015 0xa047500000015
0x4720474047600000015 0x44047b00000015 0x42047d00000015 0x47a047c047e00000015
0x4700012046f000c00090006000000060005000e 0x46900ad048400000015 0x485048700000015
0x47f04880480035d001400130009000400060005000e 0x4830051048a00000015 0x48b048d00000015
0x3b5048e047103e7000900040000001900060006000f 0x46e0490048900010013000c0001001e00060006000f
0x298040904930001000400020000002000060006000f 0x298049404860001001100020000002100060006000f
0x49e049a0467000d000c0006000000070005000e 0x2604a300000015 0x49a04a500000015 0x4a204a404a600000015
0x15c04a8021300050001000000080004000d 0x771077300000015 0x706017e0772001400110004000000130005000e
0x1ee03d30145001400040003000200130005000e 0x3d3014201ed001400040003000200130005000e
0x1ec07290143001400110003000200130005000e 0x1ee077500000015 0x34077700000015 0x7740776077800000015 0x1ec077b00000015
0x1ed0033077a00000015 0x34077d00000015 0x77b077f00000015 0x77a077c077e00000015
0x70606aa076e01430011000f0007000200130005000e 0x1ee078100000015 0x60078300000015 0x7800782078400000015
0x7850688017c00140013000e000400130005000e 0x4e078700000015 0x1ec078900000015 0x7860788078a00000015
0x1ee07060688001400130011000e00130005000e 0x76c078e04f00001000800000000001600130006000f
0x686003e078f00010013000e0001001600130006000f 0x6e60794017f0001001000040000002000130006000f 0xa2a0a3d00000015
0x1b40a3f00000015 0xa3c0a3e0a4000000015 0x1cc0a4300000015 0x1ca0a4500000015 0xa420a440a4600000015
0x9b701d50a4800000015 0xa490a4b00000015 0xa470a410a4a004000000010000f000c00040001000300080021 0xa040a4d00000015
0x1b40a4f00000015 0xa4c0a4e0a5000000015 0x9d101d50a5200000015 0xa530a5500000015 0x1d60a5700000015 0x9ce0a5900000015
0xa560a580a5a00000015 0x1f40a5d00000015 0x1f20a5f00000015 0xa5c0a5e0a6000000015 0x9c301f30a6200000015
0xa630a6500000015 0xa610a510a540040000000140010000c00040001000300080021
0xa5b0a510a640040000000140010000c00040001000300080021 0x9f60a170005000300000002000300050022
0x4ab0d490006000100030004000900050010 0x5230d490006000100030004000900050010
0xd480d460d440d420d400d3e0d360d340d3c0d3a0d4b00000011 0xd4a0d4d00ba00ec002b004700920085000900030012
0x1ff0d5f0002000100040000000900050010 0x5430d610004000000020001000900050010 0x1ff0d3b0006000100040000000900050010
0x1ff0d350003000100040000000900050010 0x4810d4f0006000100020000000900050010 0x44d0d510002000000060001000900050010
0x4810d530003000100020000000900050010 0x2c10d550002000000030001000900050010 0x2c10d410006000000030001000900050010
0x5430d630006000400020000000900050010 0x44d0d650002000000060004000900050010 0x5430d670003000400020000000900050010
0x2c10d690002000000030004000900050010 0x2c10d450006000000030004000900050010 0x5330d570003000200060000000900050010
0x5290d590006000000030002000900050010 0x5430d6b0006000400020001000900050010 0x52f0d6d0002000100060004000900050010
0x5430d6f0003000400020001000900050010 0x5230d710002000100030004000900050010 0x5330d5b0003000200060001000900050010
0x10521055009b004500bb00090077007b00820070001c00030012 0x1057003700950049001400fe001d00030012
0x44710590005000400020000001e00050010 0x64b10590005000400020000001e00050010 0x68310590005000400020000001e00050010
0x351105b0002000000050004001e00050010 0x649105b0002000000050004001e00050010 0x105a1058105d00000011
0x105c105f003d00ad006b002400ec001e00030012 0x105c1061003d00ad006a0064002600ec001e00030012
0x44710630005000400060000001e00050010 0x35110650006000000050004001e00050010 0x44910650006000000050004001e00050010
0x1f110650006000000050004001e00050010 0x10641062106700000011 0x10661069003c003a00ad006b0064008c001e00030012
0x1066106b003b00ad006b0024008c001e00030012 0x56f106d0006000100050000002000050010 0x461106f0005000000060001002000050010
0x56f10710003000100050000002000050010 0x14b10730005000000030001002000050010 0x12510750003000100060000002000050010
0x14b10770006000000030001002000050010 0x1f310790003000500060000002000050010 0x14b107b0006000000030005002000050010"

/-- Rows, chunk 4. -/
noncomputable def rowsCore4 : List Nat := nats% "
0x6000e500000015 0xd800e500000015 0xe200e400e600000015 0xe7006a009700050000000600050002000100060009
0xe700da006500050000000600050002000100060009 0x6a003c00da006f00050004000600050002000100060009
0x6a007600040003000500020001000000060009 0x76006500040003000500020001000000060009 0x77002f00e800000015
0xe900eb00000015 0x6e009000ea00030000000700060002000100060009 0x6200ee009600030002000600050003000100060009
0x800f100000015 0xf400f300000015 0xf000f200f600000015 0x42006200f700030001000700050003000100060009
0x420008006200f900030002000700050003000100060009 0x800fb00000015 0xfe00fd00000015 0xfa00fc010000000015
0x62010100050003000700050003000100060009 0x9a009600060002000700060003000100060009
0x80042009900060004000700060003000100060009 0xec001200040002000700040001000000060009
0x98002200ed00050000000700060004000100060009 0x15e04aa020500050001000000080004000d 0x4b6046a00040002000100080004000d
0x4ba046a04b900060002000100080004000d 0x4b8049c04b500060003000100080004000d 0x4ba04c604b500060003000200080004000d
0x49601300205000700030002000000080005000e 0x15c012e044f000500040002000000080005000e
0x4b204b8013002050011000a0002000000080005000e 0x4b204cd00000015 0x2004cf00000015 0x4cc04ce04d000000015
0x19a04d10131001400110002000000080005000e 0x4a804d300000015 0x1404d500000015 0x4d204d404d600000015
0x4d703770222000c00090004000000080005000e 0x19a04d900000015 0x1204db00000015 0x4d804da04dc00000015 0x9604df00000015
0x4ac04e100000015 0x4de04e004e200000015 0x4b2044e04b1001100100005000000080005000e
0x4ae044e04b5001100100005000000080005000e 0x4aa001404c3000c00090008000000080005000e
0x17e079201ed03e7001400040000002000130006000f 0x706078b079303e7001400110000002000130006000f
0x688079600010013000e0001002100130006000f 0x7080798005103e7001300110001002200130006000f
0x15601c8014700040003000000140004000d 0x1b00478019900040002000100140004000d 0x1b2057a01c900040003000200140004000d
0x1c001ba00060005000200140004000d 0x1dc01c801ed00060004000300140004000d 0x1ec01c601dd00060004000300140004000d
0x1dc01d200060005000300140004000d 0x1800148020a0159000400030002000000140005000e
0x19201460183000500040002000000140005000e 0x1e079d00000015 0x180079f00000015 0x79c079e07a000000015
0x7a10146001400040002000000140005000e 0x19807a300000015 0x2007a500000015 0x7a207a407a600000015 0x1c607a900000015
0x5207ab00000015 0x1c807ab00000015 0x7a807aa07ac00000015 0x6018001dd001400110004000000140005000e
0x99a0a0809e70004000200010004000300050022 0x9f20993000400030000000f000300050022 0xa6809b7000400030002000f000300050022
0xa6609b10005000300010010000300050022 0x9e40a050006000500030010000300050022 0x9b70a6b000c0000000f0003000000050024
0x9c30a6d000c000000100003000000050024 0x1300a7300000015 0x1ac0a7500000015 0xa720a740a7600000015 0x19701350a7800000015
0xa790a7b00000015 0xa770a700a7a000100120002000c000800040006001f 0x1bb01a30a7c00000015 0xa7d0a7f00000015
0x1b20a8100000015 0x1b00a8300000015 0xa800a820a8400000015 0x1e701a30a8600000015 0xa870a8900000015 0x1b20a8b00000015
0x1b00a8d00000015 0xa8a0a8c0a8e00000015 0xa940a9300000015 0xa900a9700000015 0x4810d5d0006000100030002000900050010
0x5330d730003000200060004000900050010 0x5430d750006000400030002000900050010
0xd740d720d5c0d5a0d480d460d700d6e0d6c0d6a0d580d560d440d420d680d660d640d620d400d3e0d540d520d500d4e0d360d340d3c0d3a0d600d5e0d7700000011
0xd4a0d3300ed002b004700120085000900030012 0xd760d7900ed002a002c0047003200a5000900030012
0x57b0d7b0005000400060001000b00050010 0x4c10d7d0006000100050004000b00050010 0x57d0d7d0006000100050004000b00050010
0x52b0d7d0006000100050004000b00050010 0xd7c0d7a0d7f00000011 0xd7e00ef00b50070000b00020012
0x1b10d810005000400060002000c00050010 0xd830006000200050004000c00050010 0xd820d800d8500000011
0xd870035001500300040000c00030012 0xd840d8900340032001500380060000c00030012 0xd8b00340032001500380040000c00030012
0x58f0da10002000100050000000c00050010 0x5430da30005000000020001000c00050010 0x18b0da50006000100050000000c00050010
0x5430da70005000000060001000c00050010 0x1350da90003000100050000000c00050010 0x1ab0dab0005000000030001000c00050010
0x18b0d910006000100020000000c00050010 0x1f3107d0003000500060001002000050010 0x56f107f0006000100030005002000050010
0x107e107c107a10781076107410721070106e106c108100000011 0x35310850002000000050004002000050010
0x1bd10850002000000050004002000050010 0x10841082108700000011 0x35510890005000400010000002000050010
0x18710890005000400010000002000050010 0x19f10890005000400010000002000050010 0x19d108b0001000000050004002000050010
0x56f108b0001000000050004002000050010 0x108a1088108d00000011 0x1b7108f0006000400030002002000050010
0x1e110910003000200060004002000050010 0x1b710930005000400030002002000050010 0x1d510950003000200050004002000050010
0x1b710970005000400060002002000050010 0x1f510990006000200050004002000050010 0x1e1109b0005000300060002002000050010
0x1f5109d0006000200050003002000050010 0x1e1109f0005000300060004002000050010 0x1e910a10006000400050003002000050010
0x10a0109e109c109a10981096109410921090108e10a300000011 0x1cb10a50002000300040000002000050010
0x87710a70004000000020003002000050010"

/-- Rows, chunk 5. -/
noncomputable def rowsCore5 : List Nat := nats% "
0x62010300000015 0x98010500000015 0x1020104010600000015 0x9b0061010800000015 0x109010b00000015 0x970023010c00000015
0x10d010f00000015 0xda011100000015 0x24011300000015 0x1100112011400000015
0x1150042010a00050000000700060005000100060009 0x420107010e00050000000700060005000100060009 0x118011700000015
0x1a011b00000015 0x116011a011c00000015 0x11d009200060000000600040003000200060009
0x92001a003900050004000600040003000200060009 0x920036001d00050004000600040003000200060009
0x36002600040001000600050004000200060009 0x68007d00040000000700050001000000060009
0x68007a00040000000700050001000000060009 0x2c003500050001000600050004000300060009
0x32002c00050001000600050004000300060009 0x1230121000400000002000c 0x12d012b000400020002000c 0x6604e500000015
0x6804e700000015 0x4e404e604e800000015 0x4b3006904ea00000015 0x4eb04ed00000015 0x4bd006904ee00000015 0x4ef04f100000015
0x4a803a9026504c9000e00090004000100080005000e 0x4c8015e028504b7000e000c0004000100080005000e 0x199000304f200000015
0x4f304f500000015 0x4b2015c04f4001400110004000100080005000e 0x4b204c0024204b100110010000b000100080005000e
0x4ae04c0024204b500110010000b000100080005000e 0x4c804f700000015 0x3404f900000015 0x4f604f804fa00000015
0x4bb003304fc00000015 0x4fd04ff00000015 0x4af0033050000000015 0x501050300000015 0x198050500000015 0x34050700000015
0x5040506050800000015 0x1990025050a00000015 0x1de0193001400110005000000140005000e
0x19001dd001400110005000000140005000e 0x1b204dd01a1000c00090008000000140005000e
0x1b0019801e70012000c0008000000140005000e 0x421019107ae00000015 0x7af07b100000015 0x1a07b500000015 0x19a07b500000015
0x1c07b700000015 0x19807b700000015 0x7b407b607b800000015 0x1a07bb00000015 0x1c07bd00000015 0x7ba07bc07be00000015
0x23f014707c000000015 0x7c107c300000015 0x7b207c500000015 0x21107c700000015 0x7c407c607c800000015
0x7a707c907c2001400080007000200140005000e 0x1ba01b001580183000d000c0004000300140005000e
0x1b0033f07b00014000c0005000300140005000e 0x23f015707ca00000015 0x7cb07cd00000015 0x15607cf00000015
0xa920a960a9800000015 0xa7101790a9a00000015 0xa9b0a9d00000015 0xa6e0a990a9c00120004000200120000000400060021
0xaa301250aa000000015 0xaa10aa500000015 0xaa901250aa600000015 0xaa70aab00000015 0x3520aad00000015 0x3540aaf00000015
0xaac0aae0ab000000015 0x3520ab300000015 0x3540ab500000015 0xab20ab40ab600000015 0x1840ab900000015 0x1860abb00000015
0xab80aba0abc00000015 0x1840abf00000015 0x1860ac100000015 0xabe0ac00ac200000015
0xac30ab10aa40041000000040003000000030001000400080021 0xabd0ab70aaa0041000000040003000000030001000400080021
0xa9e0ac500000015 0x14c0ac700000015 0xac40ac60ac800000015 0x1a30d930002000000060001000c00050010
0x1350d950003000100020000000c00050010 0x4830d970002000000030001000c00050010 0x1350d8d0003000100060000000c00050010
0x59d0d8f0006000000030001000c00050010 0x1670dad0006000500020000000c00050010 0x1a30daf0002000000060005000c00050010
0x1670db10003000500020000000c00050010 0x5850db30002000000030005000c00050010 0x1670db50003000500060000000c00050010
0x59d0db70006000000030005000c00050010 0x1350d990003000200060000000c00050010 0x59d0d9b0006000000030002000c00050010
0x5430db90006000500020001000c00050010 0x1a30dbb0002000100060005000c00050010 0x5430dbd0003000500020001000c00050010
0x5850dbf0002000100030005000c00050010 0x5430dc10003000500060001000c00050010 0x59d0dc30006000100030005000c00050010
0x1a30d9d0003000200060001000c00050010 0x59d0d9f0006000100030002000c00050010 0x1a30dc50003000200060005000c00050010
0x59d0dc70006000500030002000c00050010
0xdc60dc40d9e0d9c0dc20dc00dbe0dbc0dba0db80d9a0d980db60db40db20db00dae0dac0d8e0d8c0d960d940d920d900daa0da80da60da40da20da00dc900000011
0x5a805f405930483048c062a090e09120dcb03e7000100040000000c000000000007002a 0x1b710a70004000000020003002000050010
0x1cb10a90005000300040000002000050010 0x18510ab0004000000050003002000050010 0x1bf10ad0005000300020000002000050010
0x1b710830005000400020000002000050010 0x1bf10830005000400020000002000050010 0x18510850002000000050004002000050010
0x1b710b10005000400020003002000050010 0x1bf10b10005000400020003002000050010 0x1cb10b30002000300050004002000050010
0x10b210b01084108210ae10ac10aa10a810a610a410b500000011 0x1cd10b70006000400030001002000050010
0x19d10b90003000100060004002000050010 0x87b10b90003000100060004002000050010 0x1e110b90003000100060004002000050010
0x1cd10bb0005000400030001002000050010 0x19d10bd0003000100050004002000050010 0x56f10bd0003000100050004002000050010
0x1f310bf0005000400060001002000050010 0x1e110c30005000300060001002000050010 0x1f310c30005000300060001002000050010
0x87910c50006000100050003002000050010 0x56f10c50006000100050003002000050010 0x1f3109f0005000300060004002000050010
0x1cd10a10006000400050003002000050010"

/-- Rows, chunk 6. -/
noncomputable def rowsCore6 : List Nat := nats% "
0x141013f001200020002000c 0x1490147001400020002000c 0x14d014b002000020002000c 0x1590157001400030002000c
0x15f015d000800040002000c 0x1770175001100040002000c 0x17b0179001200040002000c 0x17f017d001300040002000c
0x1830181001400040002000c 0x1870185002000040002000c 0x18f018d001100050002000c 0x19b0199001400080002000c
0x1a501a3000e000c0002000c 0x1ab01a90010000c0002000c 0x1b301b10014000c0002000c 0x1b701b50020000c0002000c
0x1c501c30020000e0002000c 0x1c901c70014000f0002000c 0x1cd01cb0020000f0002000c 0x1d301d1001400100002000c
0x1db01d9001200110002000c 0x1e701e5001400120002000c 0x1eb01e9002000120002000c 0x1ef01ed001400130002000c
0x1f501f3002000140002000c 0x50b050d00000015 0x22050f00000015 0x19a051100000015 0x50e0510051200000015
0x51304be015c04cb00140013000f000400080005000e 0x4bc04be015c050c00140013000f000400080005000e 0x2a051500000015
0x2c051700000015 0x5140516051800000015 0x3bb04aa051d03e7000900040000001900080006000f
0x3bb051a04a903e7000900040000001900080006000f 0x20403a3051f03e7000400000000001b00080006000f
0x4e3051e04bb03e7000e000d0001001b00080006000f 0x194019e04ad03e70012000d0001002000080006000f
0x4b40520019903e7001400110000002100080006000f 0x4c2052004fe0001000e000c0001002100080006000f
0x4fb052004b70001000e000c0001002100080006000f 0x2a8052201ff00030001000000090004000d
0x52e04a8052d00060004000100090004000d 0x44c02a80161000500040002000000090005000e
0x53202b50161001100040002000000090005000e 0x526053700000015 0xf8053900000015 0x5360538053a00000015
0x1a001620531001400100004000000090005000e 0x23e07d100000015 0x7ce07d007d200000015
0x7ad07b907cc0014000f0008000300140005000e 0x7ad07b907d30014000f0008000300140005000e
0x6f70407003300140010000c000400140005000e 0x1d201c601b201990010000f000c000800140005000e
0x1dc01d0057a01c900110010000f000b00140005000e 0x1dc06a301b000140011000e000c00140005000e
0x77f01dc01b0001400130011000c00140005000e 0x7e01dc01b801ed001400130011000d00140005000e
0x1dc01c001ed001400130011000e00140005000e 0x1b201ee07d500010013000c0001001600140006000f
0x6b707d601dd03e70011000f0001001800140006000f 0x9607da01c103e70014000e0001001b00140006000f
0x6bd07dc071c03e70011000f0001001c00140006000f 0x7bf003c07e103e70014000e0001001f00140006000f
0x14606fd01f30001001000020000002000140006000f 0x18201f203e7001400040000002000140006000f
0x1d201f203e7001400100000002000140006000f 0x4e01f201dd03e7001400110000002000140006000f
0x509060701f303e7000c00080001002000140006000f 0x1b201f4067a03e7000d000c0001002000140006000f
0x1b001f2067603e7000d000c0001002000140006000f 0x1b2074901f303e70012000c0001002000140006000f
0x1ba01f401e703e70012000d0001002000140006000f 0xa7101bf0aca00000015 0xacb0acd00000015 0x1e80acf00000015
0x1ea0ad100000015 0xace0ad00ad200000015 0xad30ac90acc004100000012000d000200030001000400080021
0xaa20a950005000400000004000400050022 0xaa80a910005000400000004000400050022 0xa710ad50002000000120004000000050024
0xad60a6f0a710a940a9003e703e70002000400120004000100070024
0xad8014b0a7101e801ea004103e700010002000300120004000200080024 0x1b20adb00000015 0x1b00add00000015
0xada0adc0ade00000015 0x1b20ae100000015 0x1b00ae300000015 0xae00ae20ae400000015 0x1b20ae700000015 0x1b00ae900000015
0xae60ae80aea00000015 0x1a301470af600000015 0xaf70af900000015 0xadf0afa0af80001000c00020014000e00060006001f
0x1a5057b0afc00000015 0xafd0aff00000015 0xdc80dcd0033001400120032004a000c00030012
0xdca0d870033001300300000004a0000000c000000060029 0x2090dd90005000000030001000d00050010
0x2090ddd0006000000030001000d00050010 0x2910ddf0003000500060000000d00050010 0x1bb0de10006000000030005000d00050010
0x4a10de30003000500060001000d00050010 0x1bb0de50006000100030005000d00050010
0xde40de20de00dde0ddc0dda0dd80dd60dd40dd20de700000011 0xde90002000100050000000d00050010
0x2090deb0005000000020001000d00050010 0x1bb0dd30006000100050000000d00050010 0x2090dd50005000000060001000d00050010
0x2910dd70003000100050000000d00050010 0x45b0ded0006000100020000000d00050010 0x2910df10003000100020000000d00050010
0x2910ddb0003000100060000000d00050010 0x45b0df50006000500020000000d00050010 0xdf70002000000060005000d00050010
0x2910df90003000500020000000d00050010 0xdfb0002000000030005000d00050010 0x2910dfd0003000200060000000d00050010
0x5730e010006000500020001000d00050010 0xe030002000100060005000d00050010 0x4a10e050003000500020001000d00050010
0x10a0109e10c410c210c010be10bc10ba10b810b610c700000011 0x108610c90051003300950082008000190013002000030012
0x108010c9005100330095008200800019000a002000030012 0x108610cb005100330095008100180013002000030012
0x108c10cd005100330095008100180003002000030012 0x108610cf00510033009400920081001c0013002000030012
0x10c610cf00510033009400920081001c000f002000030012 0x10a210cd00510033009300810018001f002000030012
0x10b410cb005100330093008100180017002000030012 0x10c610cb00510033009300810018000f002000030012
0x14d10d10002000300060000002000050010 0x1e110d10002000300060000002000050010 0x1c510d30006000000020003002000050010
0x14d10d50005000300060000002000050010 0x1e110d50005000300060000002000050010 0x18510d70006000000050003002000050010
0x58b10ad0005000300020000002000050010 0x18510af0002000000050003002000050010 0x1c510d90005000600020000002000050010
0x18510db0002000000050006002000050010 0x1c510dd0005000600020003002000050010 0x1d510df0002000300050006002000050010
0x10de10dc10da10d810ae10ac10d610d410d210d010e100000011 0x79510990006000200050004002000050010 0x1098109610e300000011"

/-- Rows, chunk 7. -/
noncomputable def rowsCore7 : List Nat := nats% "
0x1f6001e00010017 0x1f80001002000020017 0x1fa0006002100020017 0x82020d00000015 0x20020f00000015 0x20c020e021000000015
0x34021500000015 0x2021700000015 0x2140216021800000015 0x4021b00000015 0x34021d00000015 0x21a021c021e00000015
0x22002230203000c00090008000000000005000e 0x510017022400000015 0x225022700000015 0xe022900000015 0x10022b00000015
0x228022a022c00000015 0x230022f00000015 0x1fc023300000015 0x22e0232023400000015 0x1fe023700000015 0x82023900000015
0x2360238023a00000015 0x122020001250001001000040000002000000006000f 0x1fe053d00000015 0xec053f00000015
0x53c053e054000000015 0x530054500000015 0x10054700000015 0x5440546054800000015 0x530054b00000015 0x54e054d00000015
0x54a054c055000000015 0x55105240528053300110010000d000100090005000e 0x526055500000015 0x82055700000015
0x5540556055800000015 0x534055b00000015 0x82055d00000015 0x55a055c055e00000015 0x52c056100000015 0x34056300000015
0x5600562056400000015 0x549055903ab04ab0010000d0008000400090005000e 0x53b052a0160000d000b0009000400090005000e
0x23b04aa05690001000800000000001500090006000f 0x541056a007b03e7000900000000001c00090006000f
0x572047704b9000d000800060000000a0005000e 0x68057500000015 0x1dc07e403e7001400110000002100140006000f
0x1b2077907e300010013000c0001002100140006000f 0x1b207e4077e00010013000c0001002100140006000f 0x67c07e700000015
0x2007e900000015 0x7e607e807ea00000015 0x67d001307ec00000015 0x7ed07ef00000015
0x638056807ee000d000c0009000000150005000e 0x765002507f000000015 0x7f107f300000015
0x78c06e4043a07f200130012000f000400150005000e 0x7f807f607f5000900080006000000160005000e
0x7fa07f4063b000d000c0006000000160005000e 0x78e07fc073503e7001300110001002300160006000f 0x1e07ff00000015
0x20080100000015 0x7fe0800080200000015 0x1e080500000015 0x20080700000015 0x8040806080800000015
0x7d8080908030301001400090002000000190005000e 0x67e0642048f000d000c0006000000190005000e 0x2080b00000015
0x4080d00000015 0xae50aec0afe0001000c000b0014000e00060006001f 0xa850b000a7e0001000d000c0014000e00060006001f
0x1c901a50b0200000015 0xb030b0500000015 0xaeb0aee0b040001000f000c0014000e00060006001f 0x1d301a50b0600000015
0xb070b0900000015 0x9fd0af00b0800010010000c0014000e00060006001f 0xa8f0b0a0a8800010012000c0014000e00060006001f
0x1b20b0d00000015 0x1b00b0f00000015 0xb0c0b0e0b1000000015 0x1b00b1300000015 0x1b20b1500000015 0xb120b140b1600000015
0xb170af201a500010014000c0014000e00060006001f 0xb110af401a300010014000c0014000e00060006001f
0xaf50b1900140000000c0006000000050024 0xaf30b1900140000000c0006000000050024
0xb1b07e007de0af3064c064e003f000003e700140002000c0006000200080024
0xb1d07e007de0af3064c064e003f000003e700140002000c0006000200080024
0xb1e0af301b001b2002903e703e700140003000c0006000200080024 0xb200af501b001b2002903e7000100140003000c0006000200080024
0x1dd06a90b2200000015 0xb230b2500000015 0xe070002000100030005000d00050010 0x6570e0b0006000100030002000d00050010
0xe0d0003000200060005000d00050010 0x6570e0f0006000500030002000d00050010
0xe0e0e0c0e0a0e080de40de20e060e040e020e000dfe0dfc0de00dde0dfa0df80df60df40ddc0dda0df20df00dee0dec0dd80dd60dd40dd20dea0de80e1100000011
0x2410e130002000100040000000d00050010 0x4c50e150004000000020001000d00050010 0x45b0e170006000100040000000d00050010
0x4c50e190004000000060001000d00050010 0x2910e1b0003000100040000000d00050010 0x4c50e1d0004000000030001000d00050010
0x46d0def0002000000060001000d00050010 0x5870df30002000000030001000d00050010 0x6570ddd0006000000030001000d00050010
0x45b0e1f0006000400020000000d00050010 0x65d0e210002000000060004000d00050010 0x2910e230003000400020000000d00050010
0x5870e250002000000030004000d00050010 0x2910e270003000400060000000d00050010 0x6570e290006000000030004000d00050010
0x6570dff0006000000030002000d00050010 0x4c50e2b0006000400020001000d00050010 0x65d0e2d0002000100060004000d00050010
0x4c50e2f0003000400020001000d00050010 0x5870e310002000100030004000d00050010 0x19f10bf0005000400060001002000050010
0x79310bf0005000400060001002000050010 0x19d10c10006000100050004002000050010 0x56f10c10006000100050004002000050010
0x10c010be10e500000011 0x10e410e70050004e003400320093008100b8008f002000030012
0x10e410e90050004e0033009300810098008f002000030012 0x10b410e90050004e00330093008100980017002000030012
0x10e010eb004f0034003200930081003800b7002000030012 0x10e410eb004f00340032009300810038008f002000030012
0x10e210cd004f0033009300810018009f002000030012 0x10e410cb004f0033009300810018008f002000030012
0x7e510ef0005000400060000002100050010 0x15b10f10006000000050004002100050010 0x10f010ee10f300000011
0x7e510f50005000400060001002100050010 0x52110f70006000100050004002100050010 0x79710f70006000100050004002100050010
0x57110f70006000100050004002100050010 0x10f610f410f900000011 0x10f210fb003300ad0063008500280073002100030012
0x10f810fb003300ad0061008700280070002100030012 0x10ed003300af006300850028007f002100030012
0xb3c10fd00020003000400000000000f0003000000080027 0xb3610ff00050003000400000000000f0003000000080027"

/-- Rows, chunk 8. -/
noncomputable def rowsCore8 : List Nat := nats% "
0xc024500000015 0xa024700000015 0x2440246024800000015 0x24c024b00000015 0xa024f00000015 0x24a024e025000000015
0x254025300000015 0xa025700000015 0x2520256025800000015 0xa025b00000015 0xc025d00000015 0x25a025c025e00000015
0x96026100000015 0xda026300000015 0x2600262026400000015 0x25f024002430012000d0008000000010005000e 0x268026d00000015
0x74026f00000015 0x26c026e027000000015 0x276027500000015 0x3a027900000015 0x2740278027a00000015 0x2310255027c00000015
0x27d027f00000015 0x62028100000015 0x66057700000015 0x5740576057800000015 0x3e057f00000015 0x57c058100000015
0x57e0580058200000015 0x52a04c004630009000800060000000b0005000e 0x4620356031e027e0006000400030001000b0005000e
0x5860321025904c7000d000800030001000b0005000e 0x583058804c0031f0013000e00080003000b0005000e
0x57c058c058900010013000e00010021000b0006000f 0x59201b00543000600050001000c0004000d 0x1a20596000600040002000c0004000d
0x1a201b20595000600050002000c0004000d 0x1a401b00599000600050002000c0004000d 0x1b2059801a5000600050002000c0004000d
0x1b0059401a3000600050002000c0004000d 0x1b001a80591000600050003000c0004000d 0x5a0059f00000015 0x59a05a300000015
0x59e05a205a400000015 0x18a013201670005000400020000000c0005000e 0x221003305a600000015 0x5a705a900000015
0x1b2013204520014000500020000000c0005000e 0x59c013201ab0011001000020000000c0005000e 0x80a080c080e00000015
0x736080f0441001100040002000100190005000e 0x48e081100000015 0x10081300000015 0x8100812081400000015
0x67e0815051b000d00080006000100190005000e 0x34081700000015 0x51c081900000015 0x8160818081a00000015 0x640081d00000015
0x82081f00000015 0x81c081e082000000015 0x822044103e7000400000000001900190006000f
0x81b0821082503e7000c00080001002000190006000f 0x644051e07670012000c00080000001b0005000e
0x680082607670012000d00090000001b0005000e 0x82806820491000500020001001e0004000d 0x14082b00000015 0x12082d00000015
0x82a082c082e00000015 0x64a082f08310829000c000900010000001e0005000e 0x1e083300000015 0x448083500000015
0x8320834083600000015 0x1f0083703030014000400020000001e0005000e 0xa030b260b240001001400130011000f00070006001f
0x707076d0b2800000015 0xb290b2b00000015 0x23c0b2c0b2a0001001300000013001100070006001f
0xb2e0b270006000500040013000700050022 0xb270b310014000000130007000000050024 0x2a10b3201bb00140002000d0003002c
0x1b001b20b3400000015 0x9930b3700000015 0x9f30b3900000015 0xa690b3b00000015 0x9b70b3d00000015 0x6e50b3f00000015
0x16d0b4100000015 0x1390b4300000015 0x1cb0b4500000015 0x1cf0b4700000015 0x1c90b4900000015 0x6a70b4b00000015
0x9c30b4f00000015 0xa2b0b5100000015 0x9e50b5300000015 0xa050b5500000015 0xb570b4d00050003000200000010000300060023
0x7010b5900000015 0x4c50e330003000400060001000d00050010 0x6570e350006000100030004000d00050010
0x46d0e090003000200060001000d00050010 0x65d0dd10003000200060004000d00050010 0x6570dcf0006000400030002000d00050010
0xdce0dd00e0a0e080e340e320e300e2e0e2c0e2a0dfe0dfc0e280e260e240e220e200e1e0ddc0dda0df20df00dee0dec0e1c0e1a0e180e160e140e120e3700000011
0xe100e3b007f0037000c000a005100b5000d00030012 0xe360e3d007f0037000c000a005100a5000d00030012
0xde60e39007f0037000b005000f5000d00030012 0x1c10e3f0005000400060001000e00050010 0x4bb0e410006000100050004000e00050010
0x5350e410006000100050004000e00050010 0xe400e3e0e4300000011 0xe420e45003d00db004100600070000e00030012
0x4c90e470005000400020001000e00050010 0x65d0e490002000100050004000e00050010 0xe480e460e4b00000011
0xe4a0e45003d00db004100600010000e00030012 0xe420e4d003d00db0040003e00610070000e00030012
0x16d0e510006000000050003000f00050010 0xe500e4e0e5300000011 0xe520e550091007900840008000f00030012
0x1c90e570006000100050000000f00050010 0x2070e590005000000060001000f00050010 0x1390e5b0003000100050000000f00050010
0xb36110100050003000200000000000f0003000000080027 0xb3a110300020000000500030000000f0003000000080027
0xb38110500050004000200000000000f0003000000080027 0xb3c110700020000000500040000000f0003000000080027
0xb3c110900020003000500040000000f0003000000080027 0x1108110611041102110010fe10fc110b00050000000f0003000000050028
0x110a0a6a0b4a0b480b460b440b420b400b3e03e7000800e80000000f000300060018
0xb52110d0006000400030002000000100003000000080027 0xb50110f0003000200060004000000100003000000080027
0xb5011110003000200050004000000100003000000080027 0xb5611130005000400060002000000100003000000080027
0xb4e11150006000200050004000000100003000000080027 0xb5611170005000300060002000000100003000000080027
0xb5411190006000200050003000000100003000000080027 0xb50111b0005000300060004000000100003000000080027
0xb54111d0006000400050003000000100003000000080027
0x111c111a11181116111411121110110e110c111f0005000000100003000000050028
0xb780b770b6d0b7c0b720b82112103e70002000000000070000100000007002a
0x111e0a6c0b640b620b600b5e0b5c0b5a0b5803e7000800e000000010000300060018
0x11200a6c0b640b620b600b5e0b5c0b5a0b5803e7000000e000000070000100060029
0xba80b670b9b0b9c0ba40ba0112300010001000200010070000100000007002a
0x11220a6c0b960b940b920b900b8e0b8c0b8a03e7000000f800010070000100060029
0xbc011250005000400020000000100120004000000080027 0xbbe11270002000000050004000100120004000000080027
0x1126112411290004000100120004000000050028"

/-- Rows, chunk 9. -/
noncomputable def rowsCore9 : List Nat := nats% "
0x60028300000015 0x2800282028400000015 0x62028700000015 0x60028900000015 0x2860288028a00000015
0x28b02760266026b00140013000e000400010005000e 0x26a027b028d00010013000e0001001e00010006000f
0x126013800040003000000020004000d 0x126013700040003000000020004000d 0x12a013c00050003000000020004000d
0x12a013b00050003000000020004000d 0x12c0126014100050004000000020004000d 0x132028e012f00040002000100020004000d
0x13a0138013f00050004000300020004000d 0x12a012601fd000400030002000000020005000e 0x13a029300000015 0x20029500000015
0x2920294029600000015 0x1460297001400100002000000020005000e 0x29801260235012d000600040003000000020005000e
0x29c029b00000015 0x52029f00000015 0x29a029e02a000000015 0x29802a300000015 0x1402a500000015 0x1a9001f05aa00000015
0x5ab05ad00000015 0x1b2013205ac0014001000020000000c0005000e 0x59405af00000015 0x3e05b100000015 0x5ae05b005b200000015
0x1a3005305b400000015 0x5b505b700000015 0x1a5005305b800000015 0x5b905bb00000015 0x1b205bd00000015 0x1b005bf00000015
0x5bc05be05c000000015 0x1b005c300000015 0x1b205c500000015 0x5c205c405c600000015 0x1b205c900000015 0x9605cb00000015
0x1b005cb00000015 0x5c805ca05cc00000015 0x1b005cf00000015 0x1b205d100000015 0x5ce05d005d200000015
0x1b201aa01670014001000040000000c0005000e 0x5980482000d000c00060000000c0005000e 0x60083900000015 0x62083b00000015
0x838083a083c00000015 0x68083f00000015 0x66084100000015 0x83e0840084200000015 0x42084500000015 0x44084700000015
0x8440846084800000015 0x42084b00000015 0x44084d00000015 0x84a084c084e00000015
0x84f0843083d08500013000c00040000001e0005000e 0x68085300000015 0x66085500000015 0x8520854085600000015
0x8510849085708300013000c00090000001e0005000e 0x28c085900000015 0x2085b00000015 0x858085a085c00000015
0x54f0449085e00000015 0x85f086100000015 0x682086300000015 0x2086500000015 0x8620864086600000015 0x1710b5b00000015
0x13d0b5d00000015 0x1d50b5f00000015 0x7030b6100000015 0x1d30b6300000015 0x6eb0b6500000015
0xb6603f40008000400700003002c 0xb6802da0008000200700003002c 0x6bf0b6a04b1000f000800700003002c
0xb6c06f60014000c00700003002c 0xb6e06f40011000c00700003002c 0xb6f0b520b7000000015 0xb710b7300000015
0xb770b4c0b7400000015 0xb750b7900000015 0xb6d0b520b7a00000015 0xb7b0b7d00000015 0x1a80b7e06c2000f000c00700003002c
0xb7f0b500b8000000015 0xb810b8300000015 0x9f70b8500000015 0xa670b8700000015 0x9f50b8900000015 0x7010b8b00000015
0x1710b8d00000015 0x2070e5d0005000000030001000f00050010 0x1390e5f0003000100060000000f00050010
0x2070e610006000000030001000f00050010 0x1390e630003000500060000000f00050010 0x1c90e650006000000030005000f00050010
0x4990e670003000500060001000f00050010 0x6a70e670003000500060001000f00050010 0x1c90e690006000100030005000f00050010
0xe680e660e640e620e600e5e0e5c0e5a0e580e560e6b00000011 0xe6a0e55009100770084000a000f00030012
0x1390e6d0002000300060000000f00050010 0x6850e6f0006000000020003000f00050010 0x1390e4f0005000300060000000f00050010
0x1390e710005000300020000000f00050010 0x16d0e730002000000050003000f00050010 0x6850e750005000600020000000f00050010
0x16d0e770002000000050006000f00050010 0x6850e790005000600020003000f00050010 0x6a50e7b0002000300050006000f00050010
0xe7a0e780e760e740e720e700e500e4e0e6e0e6c0e7d00000011 0xe7c0e7f0090008e007900c40048000f00030012
0xe7c0e55008f007900840048000f00030012 0x6eb0e950002000300060000001000050010 0x68b0e970006000000020003001000050010
0x6eb0e990004000300060000001000050010 0x11280ad40bce0bcc0bca0bc80bc60bc40bc203e70010001300010012000400060018
0xbd8112b00030002000600040000000c0006000000080027 0xbda112d00030002000500040000000c0006000000080027
0xbdc112f00060002000500040000000c0006000000080027 0xbd6113100050003000600020000000c0006000000080027
0xbdc113300060002000500030000000c0006000000080027 0xbd8113500050003000600040000000c0006000000080027
0xbdc113700060004000500030000000c0006000000080027 0x1136113411321130112e112c112a113900050000000c0006000000050028
0x11380b180bf40bf20bf00bee0be90be50be00bde0002004400e00000000c000600060018
0xbf8113b00050004000200000001000c0006000000080027 0x113a113d00040001000c0006000000050028
0x113c0b180c060c040c020c00113e0bfe0bfc03e7004000130001000c000600060018
0xbf6114100040000000200030001000c0006000000080027 0xbfa114300050003000400000001000c0006000000080027
0xbf6114500040000000500030001000c0006000000080027 0xbf8114700050003000200000001000c0006000000080027
0xbf6114900020000000500030001000c0006000000080027 0xbf8114b00050004000200030001000c0006000000080027
0x114a113a11481146114411421140114d00050001000c0006000000050028
0x114c0b180c060c040c020c00114e0bfe0bfc03e7004000170001000c000600060018
0x114c0b180c060c040c020c00113f114f0bfe0bfc0002004400170001000c000600060018
0xc0811530006000100040000000100130007000000080027 0xc0811550005000100040000000100130007000000080027
0xc0a11570004000000050001000100130007000000080027"

/-- Rows, chunk 10. -/
noncomputable def rowsCore10 : List Nat := nats% "
0x2a202a402a600000015 0x12c02ab00000015 0x7602ad00000015 0x2aa02ac02ae00000015 0x2a802b100000015 0x802b300000015
0x2b002b202b400000015 0x13402b700000015 0x13202b900000015 0x2b602b802ba00000015 0x143007702bc00000015
0x2bd02bf00000015 0x13202a702a9000c00090006000000020005000e 0x2c002a70135000c00090006000000020005000e
0x29c01320299000d000c0006000000020005000e 0x1400134028f0012000c0006000000020005000e
0x12c01280272000400030002000100020005000e 0x273009302c200000015 0x2c302c500000015
0x290013402c4000d000c0002000100020005000e 0x12602c700000015 0xae02c900000015 0x2c602c802ca00000015
0x142013202cb0013000c0003000200020005000e 0x13202cb01450013000c0003000200020005000e
0x5a501a2057902210013000e000a0000000c0005000e 0x1a80598058e01350010000d00020001000c0005000e
0x1b203c701350014000400030002000c0005000e 0x1b003c101330014000400030002000c0005000e 0x3a05d500000015 0x59405d700000015
0x5d405d605d800000015 0x1a05db00000015 0x1c05dd00000015 0x5da05dc05de00000015 0x1b205e100000015 0x1b005e300000015
0x5e005e205e400000015 0x1a05e700000015 0x1c05e900000015 0x5e605e805ea00000015 0x1b005ed00000015 0x1b205ef00000015
0x5ec05ee05f000000015 0x49b003305f200000015 0x5f305f500000015 0x3405f700000015 0x3205f900000015 0x5f605f805fa00000015
0x1a805fd00000015 0x867085d08600011000d00040001001e0005000e 0x350086900000015 0xae086b00000015 0x868086a086c00000015
0x302086d01f703e7000300020000001e001e0006000f 0x8280682086f0001000d000900010020001e0006000f 0x1a087100000015
0x1c087300000015 0x8700872087400000015 0x875030407df0014000400030002001f0005000e 0x1840124056f00050001000000200004000d
0x186087601bf00050002000000200004000d 0x1cc014c035500040003000000200004000d 0x186014a01d700050003000000200004000d
0x184035401e900050004000000200004000d 0x186035201eb00050004000000200004000d 0x460018601f300060005000000200004000d
0x1ca0878019d00040003000100200004000d 0x87a056c01f300060005000100200004000d 0x1cc058a01b700040003000200200004000d
0x1ea01b601bf00050004000200200004000d 0x1c4079201b700060004000200200004000d 0x1d401cc01e900050004000300200004000d
0x1d601ca01eb00050004000300200004000d 0x1ea01cc01d700050004000300200004000d 0x13d0b8f00000015 0x1d70b9100000015
0x7030b9300000015 0x1d30b9500000015 0x6eb0b9700000015 0xb9b0b860b9800000015 0xb990b9d00000015 0xb690b840b9e00000015
0xb9f0ba100000015 0xb6b0b880ba200000015 0xba30ba500000015 0xb670b840ba600000015 0xba70ba900000015
0x1e801ea0baa00000015 0x5650bac0597000c000900730003002c 0x2ed0bae0014000200820003002c 0xa940a900bb000000015
0x13206130bb300140002008c0003002c 0xbb10ad70bb400000015 0xbab0ad90bb600000015 0x1400bb8074e0014000200920003002c
0x74f0bba01410014000200920003002c 0x1d80bbc04260011000400920003002c 0xbb50bbf00000015 0xa9f0bc100000015
0x6e70e9b0006000000040003001000050010 0x6ff0e9d0004000300020000001000050010 0x1530e9f0002000000040003001000050010
0x68b0ea10004000600020000001000050010 0x1530ea30002000000040006001000050010 0x68b0ea50004000600020003001000050010
0x6eb0ea70002000300040006001000050010 0xea60ea40ea20ea00e9e0e9c0e9a0e980e960e940ea900000011
0x1a90eab0002000100040000001000050010 0x2010ead0004000000020001001000050010 0x6e70e810006000100040000001000050010
0x2010e830004000000060001001000050010 0x6a50e850003000100040000001000050010 0x2010e870004000000030001001000050010
0x68b0eaf0006000100020000001000050010 0x2010eb10002000000060001001000050010 0x6ff0eb30003000100020000001000050010
0x2010eb50002000000030001001000050010 0x6eb0e890003000100060000001000050010 0x2010e8b0006000000030001001000050010
0x68b0eb70006000400020000001000050010 0x1530eb90002000000060004001000050010 0x6ff0ebb0003000400020000001000050010
0x1530ebd0002000000030004001000050010 0x6eb0e8d0003000400060000001000050010
0xc0811590005000100060000000100130007000000080027 0xc0c115b0006000000050001000100130007000000080027
0xc0c11510006000000050004000100130007000000080027 0x115c1150115a1158115611541152115f0005000100130007000000050028
0xc0c115d0006000100050004000100130007000000080027 0x115c11610004000100130007000000050028
0x11600b300c180c160c140c1211620c0e03e70080007000010013000700060018
0x115e0b300c180c160c140c120c100c0e03e70080007200010013000700060018
0x115e0b300c180c160c140c1211630c110c0e00010082007200010013000700060018 0xc28000403e700030000000c000200060014
0xc36000403e700030020002c000200060014 0xc4e000103e7000000000005000300060014
0x3d00410c5000400001000e00000045000300060014 0xc68000203e700000000000a000400060014
0xdb0cb600200001000e0000002a000400060014 0xcb4000803e700050020002a000400060014
0x770c72008003e7000f0000008a000400060014 0xc86000803e700020080008a000400060014 0xcc400010001000000000011000800060014
0xcda000803e7000400180019000800060014 0xd30001003e7000600500051000800060014 0xd3200020001000000000012000900060014
0xd78001003e7000600200032000900060014 0xd4c001003e7000800800092000900060014 0xd8600100001000600000030000c00060014"

/-- Rows, chunk 11. -/
noncomputable def rowsCore11 : List Nat := nats% "
0x9202cd00000015 0x12c02cd00000015 0x9402cf00000015 0x2cc02ce02d000000015 0x13602d300000015 0x8202d500000015
0x2d202d402d600000015 0x13d008102d800000015 0x2d902db00000015 0x29c02dd00000015 0x3402df00000015 0x2dc02de02e000000015
0x14002e300000015 0x141003302e200000015 0x3402e500000015 0x2e302e700000015 0x2e202e402e600000015 0x14602e900000015
0x9402eb00000015 0x2e802ea02ec00000015 0x3002ef00000015 0x2e02f100000015 0x2ee02f002f200000015 0x12602f500000015
0x4e02f700000015 0x8205ff00000015 0x5fc05fe060000000015 0x1b2060300000015 0x82060500000015 0x6020604060600000015
0x1a4060900000015 0x34060b00000015 0x608060a060c00000015 0x1b2060f00000015 0x94061100000015 0x60e0610061200000015
0x1a6049a0134059d0011000f00070002000c0005000e 0x1a80584013201a30010000e000b0002000c0005000e 0x1b2061500000015
0x1b0061700000015 0x6140616061800000015 0x62061b00000015 0x1b2061d00000015 0x61a061c061e00000015
0x61f060d01660014000e000c0004000c0005000e 0x4e062100000015 0x1b0062300000015 0x6200622062400000015
0x4830226062600000015 0x627062900000015 0x1e801ca01d500050004000300200004000d
0x1cc0352014b000f00030002000000200005000e 0x186014c045f000500040002000000200005000e 0x1b5001f087c00000015
0x87d087f00000015 0x1ea088100000015 0x20088300000015 0x8800882088400000015 0x1e8088700000015 0x20088900000015
0x8860888088a00000015 0x3530077088c00000015 0x88d088f00000015 0x794089100000015 0x40089300000015 0x8900892089400000015
0x1bc089700000015 0xda089900000015 0x8960898089a00000015 0x8089d00000015 0x1f4089f00000015 0x89c089e08a000000015
0x8a1018601e3001400110004000000200005000e 0x208a300000015 0x14c08a500000015 0x1970bc300000015 0x5530bc500000015
0x7690bc700000015 0xbb70bc900000015 0x1af0bcb00000015 0x6610bcd00000015 0x76b0bcf00000015
0x51905420bd10009000800ac0003002c 0x15e0bd2042a0009000800c40003002c 0x4a70bd4049d000c000800c70003002c
0xaed0bd700000015 0xaef0bd900000015 0xaf10bdb00000015 0xaf30bdd00000015 0x63d0bdf00000015 0x6470be100000015
0xb1c0be300000015 0x64c0be20be400000015 0xb1a0be700000015 0x64e0be60be800000015 0xb350b210bea00000015
0xb350b1f0bec00000015 0xbed0bef00000015 0x5990bf100000015 0x1a50bf300000015 0x6e70e8f0006000000030004001000050010
0x6eb0ebf0003000200060000001000050010 0x68b0ec10006000000030002001000050010 0x68b0ec30006000400020001001000050010
0x1a90ec50002000100060004001000050010 0x6ff0ec70003000400020001001000050010 0x1a90ec90002000100030004001000050010
0x6eb0e910003000400060001001000050010 0x6e70e930006000100030004001000050010 0x6eb0ecb0003000200060001001000050010
0x68b0ecd0006000100030002001000050010 0x6eb0ecf0003000200060004001000050010 0x68b0ed10006000400030002001000050010
0xed00ece0ecc0eca0e920e900ec80ec60ec40ec20ec00ebe0e8e0e8c0ebc0eba0eb80eb60e8a0e880eb40eb20eb00eae0e860e840e820e800eac0eaa0ed300000011
0xea800ff00c3000800a4001000030012 0xed20ed500ff00c200c4000900a5001000030012 0xed200ff00c5000800a5001000030012
0x23d0ed90003000100040000001100050010 0x4b30edb0004000000030001001100050010 0xeda0ed80edd00000011
0xedc0ed700510009004b00880005001100030012 0x4b30edf0005000400060001001100050010 0x7070edf0005000400060001001100050010
0x1dd0edf0005000400060001001100050010 0x4b50ee10006000100050004001100050010 0xdcc001003e7000600300032000c00060014
0x510d8a00080001001100000038000c00060014 0xd88000803e7001400200038000c00060014 0xe3800100001000600000050000d00060014
0xe3c001003e7000600500051000d00060014 0xe3a001003e7000600400051000d00060014 0xe44002003e7000c00000060000e00060014
0xe4c00200001000c00600061000e00060014 0xe5400040001000200000084000f00060014 0xe7e008003e70011004000c4000f00060014
0xed400010001000000080009001000060014 0xed600080001000200000088001100060014 0xf6000200001000c000000a0001300060014
0x70f78008003e7001100a000a2001300060014 0xfb800080001000400000048001400060014 0xfd0000803e7000400480049001400060014
0x8f0fec000403e7000f0000004c001400060014 0x3d0fec00400001000e0000004c001400060014
0xfee000803e700040048004c001400060014 0xff0000103e7000000000009001500060014 0x100000010001000000080009001500060014
0x930ffe000803e7000200000019001500060014 0x100200010001000300080029001500060014 0x100a00010001000300000021001600060014
0x103200020001000000040006001900060014"

/-- Rows, chunk 12. -/
noncomputable def rowsCore12 : List Nat := nats% "
0x2f402f602f800000015 0x2fd014702fa00000015 0x2fb02ff00000015 0x144013a029c02fe001400130010000d00020005000e
0x78030001390001000f00020001001900020006000f 0x9002f3030503e7000f00020000001f00020006000f
0x2d1014a0001000400020000002000020006000f 0x13202e1014d03e7000d000c0001002000020006000f
0x132014a02e603e70012000c0001002000020006000f 0x2e7014c013303e70012000c0001002000020006000f
0x290013e014b03e70012000d0001002000020006000f 0x3060128015500060003000000030004000d
0x1500126011e000400030002000000030005000e 0x14f0077030800000015 0x309030b00000015
0x1560152014f001400100004000000030005000e 0x150030f00000015 0x10031100000015 0x30e0310031200000015 0xe031500000015
0x10031700000015 0x3140316031800000015 0x10031b00000015 0x31e031d00000015 0x31a031c032000000015
0x4e062b06280011000c00090006000c0005000e 0x1b2062d00000015 0x1b0062f00000015 0x62c062e063000000015
0x6310590054205970014001300110009000c0005000e 0x1aa01a605940010000f000d000c000c0005000e 0x8e063300000015
0x90063500000015 0x6320634063600000015 0x1b0063701a401a700140013000f000e000c0005000e
0x1340638016703e70004000200010015000c0006000f 0x45901b0063900010014000500010015000c0006000f
0x1a2063a00410001000e000c00010016000c0006000f 0x5c1063c05ba03e70014000e00010017000c0006000f
0x5c7063e05b603e70014000e00010017000c0006000f 0x2200640016703e70004000000000019000c0006000f
0x2bb01a606410001000f000200010019000c0006000f 0x5d3064601a503e70014000e0001001b000c0006000f
0x5cd064401a303e70014000e0001001b000c0006000f 0x1a20648003d0001000e000c0001001e000c0006000f
0x64a059b00010013000c0001001e000c0006000f 0x5df05e5064f03e70014000d0001001f000c0006000f
0x5eb05f1064d03e70014000e0001001f000c0006000f 0x13201b6041800010004000200000020000c0006000f
0x16601a801b700010010000400000020000c0006000f 0x8a208a408a600000015 0x1e008a70185001100040002000100200005000e
0x35408a900000015 0x35208ab00000015 0x8a808aa08ac00000015 0x1808af00000015 0x79408b100000015 0x8ae08b008b200000015
0x461001d08b400000015 0x8b508b700000015 0x1e808b900000015 0x8208bb00000015 0x8b808ba08bc00000015 0x1be08bf00000015
0x3408c100000015 0x8be08c008c200000015 0x1cc08c500000015 0x3408c700000015 0x8c408c608c800000015 0x75301d708ca00000015
0x8cb08cd00000015 0x18608cf00000015 0x18408d100000015 0x8ce08d008d200000015 0x8d308ad08d4001200110004000300200005000e
0x6550bf500000015 0xafb0bf700000015 0xb010bf900000015 0xb0b0bfb00000015 0x63f0bfd00000015 0x6450bff00000015
0xbeb0c0100000015 0x5950c0300000015 0x1a30c0500000015 0x6530c0700000015 0xb2d0c0900000015 0xb2f0c0b00000015
0xb270c0d00000015 0x7910c0f00000015 0x6a90c1300000015 0x7070c1500000015 0x7990c1700000015 0x79b0c1900000015
0x240c1a01810014000400f40003002c 0x5209150006000e000d001500000005002e 0x7c0917000100090004001800000005002e
0x42091900070011000f001a00000005002e 0x918004300070011000f001a00000005002e 0x92091b000300140004001d00000005002e
0x920923000300140011001d00000005002e 0x5330ee10006000100050004001100050010 0xee00ede0ee300000011
0xee20ed700510007004b0088008f001100030012 0x7430ef90002000100040000001200050010 0x1af0efb0004000000020001001200050010
0x45d0efd0006000100040000001200050010 0x1970eff0004000000060001001200050010 0x1410f010003000100040000001200050010
0x1970f030004000000030001001200050010 0x45d0ee50006000100020000001200050010 0x6910ee70002000000060001001200050010
0x1410ee90003000100020000001200050010 0x73b0eeb0002000000030001001200050010 0x1410eed0003000100060000001200050010
0x1db0eef0006000000030001001200050010 0x1af0f050006000400020000001200050010 0x6910f070002000000060004001200050010
0x1af0f090003000400020000001200050010 0x73b0f0b0002000000030004001200050010 0x1410f0d0003000400060000001200050010
0x1db0f0f0006000000030004001200050010 0x1410ef10003000200060000001200050010 0x1db0ef30006000000030002001200050010
0x1af0f110006000400020001001200050010 0x6910f130002000100060004001200050010 0x1030000403e7000300240026001900060014
0x1028000403e7000200840086001900060014 0x104400020001000400000042001b00060014 0x1040000203e7000400400042001b00060014
0x1042000203e7000400400043001b00060014 0x104c00400001000d00600062001b00060014 0x25105400020001000400000082001c00060014
0x105600040001000300000014001d00060014 0x105e00040001000300000024001e00060014 0x106a000403e7000300200024001e00060014
0x1060000403e7000300240026001e00060014 0x106800200001000c00600064001e00060014 0x10cc00080001000400000018002000060014
0x10ca000803e7000400100018002000060014 0x10c800010001000000080019002000060014 0x10ce000403e700030010001c002000060014
0x10ea00100001000d00300038002000060014 0x10e8000803e7001000100098002000060014 0x10e600200001000e003000b8002000060014
0x10ec00080001000500000028002100060014 0x10fa000803e7000500200028002100060014
0x6eb013d01ea01e801d601d4065a065c01a401a201fe02020204021204c204b60598059404a804aa0000001b"

/-- Rows, chunk 13. -/
noncomputable def rowsCore13 : List Nat := nats% "
0x14f001d032200000015 0x323032500000015 0x15801260324001400040003000200030005000e 0x150032700000015
0x1510081032600000015 0x82032900000015 0x327032b00000015 0x3260328032a00000015 0x14f0081032c00000015 0x32d032f00000015
0x1510093033000000015 0x331033300000015 0x14e033500000015 0x94033700000015 0x3340336033800000015 0x158033b00000015
0x34033d00000015 0x33a033c033e00000015 0x1530095034000000015 0x341034300000015 0x154034500000015 0x94034700000015
0x3440346034800000015 0x30d0095034a00000015 0x34b034d00000015 0x16601b401b103e70014000400000020000c0006000f
0x1b001b6016703e70014000400000020000c0006000f 0x1b201b4016503e70014000400000020000c0006000f
0x62501b6059d03e70014001100000020000c0006000f 0x5fb01b6008103e7000c000800010020000c0006000f
0x1640619065103e70014000400000021000c0006000f 0x1a201b2065300010014000e00000023000c0006000f
0x1b0065201a300010014000e00000023000c0006000f 0x1b2065401a500010014000e00000023000c0006000f
0x3780269000500020000000d0004000d 0x65c0271020805a1000e000d00010000000d0005000e
0x4a0029c02090007000300020000000d0005000e 0x1b8066300000015 0x96066500000015 0x6620664066600000015
0x65a05b304e90209000e000c00080000000d0005000e 0x1205940527000d000c00090000000d0005000e
0x59405240015000d000c00090000000d0005000e 0x65e066b00000015 0x82066d00000015 0x66a066c066e00000015
0x6590033067000000015 0x671067300000015 0x1bb0033067400000015 0x675067700000015
0x1f401cc035208b60014000f0005000300200005000e 0x89501c20352019d0013000e0008000300200005000e
0x1ca01b4035407950013000f000c000300200005000e 0x1f4079201e9001400130012000300200005000e
0x1f2079401eb001400130012000300200005000e 0x1c2089b0184056f000e000d0009000400200005000e 0x18408d700000015
0x18608d900000015 0x8d608d808da00000015 0x1e801c408db08cc00120010000e000400200005000e 0x5008dd00000015
0x45e08df00000015 0x8dc08de08e000000015 0x42208e300000015 0x1e208e500000015 0x8e208e408e600000015
0x79201ca019e01b70013000f000c000800200005000e 0x8eb01e108e800000015 0x8e908ed00000015
0x1f408c901b408ec00140011000f000c00200005000e 0x1ca0824088e0001000f00030001001900200006000f
0x792086e01b700010013000c0001001e00200006000f 0x18401d601f90001001000040000002000200006000f
0x18401d50001001000040000002000200006000f 0x8e108e701f90001001100050000002000200006000f
0xac0927000300140011001e00000005002e 0x92400af000300140011001e00000005002e 0x6c092b00080000001f00000004002e
0x928007100080000001f00000004002e 0x7eb0b33000300140002000d00010005002e 0xb9a01d7000400090008007000010005002e
0xb7601d50004000d000c007000010005002e 0x8b30bad0004000c0009007300010005002e 0x1e0c1d00000015 0x14c0c1f00000015
0xc1c0c1e0c2000000015 0xc210baf000300140002008200010005002e 0xbb2087e000300140002008c00010005002e
0x88b0bb9000300140002009200010005002e 0x8850bbb000300140002009200010005002e 0x8d50bbd000300110004009200010005002e
0xbd000040009000800ac00010005002e 0x3620bd300040009000800c400010005002e 0x49e0bd50004000c000800c700010005002e
0x1dc0c1b00030014000400f400010005002e 0x1290c230005000400010000000200050010 0x12b0c250001000000050004000200050010
0xc240c220c2700000011 0xc260c29002f00ad0095000c0003000200030012 0x1290c2b0005000400020000000200050010
0x1af0f150003000400020001001200050010 0x73b0f170002000100030004001200050010 0x1970f190003000400060001001200050010
0x1db0f1b0006000100030004001200050010 0x6910ef50003000200060001001200050010 0x1db0ef70006000100030002001200050010
0x6910f1d0003000200060004001200050010 0x1af0f1f0006000400030002001200050010
0xf1e0f1c0ef60ef40f1a0f180f160f140f120f100ef20ef00f0e0f0c0f0a0f080f060f040eee0eec0eea0ee80ee60ee40f020f000efe0efc0efa0ef80f2100000011
0xf20001000a5001200030012 0x76d0f230002000100050000001300050010 0x6690f250005000000020001001300050010
0x76d0f270006000100050000001300050010 0x1ed0f290005000000060001001300050010 0x76d0f2b0003000100050000001300050010
0x1430f2d0005000000030001001300050010 0x76d0f2f0006000100020000001300050010 0x6890f310002000000060001001300050010
0x76d0f330003000100020000001300050010 0x1430f350002000000030001001300050010 0x76d0f370003000100060000001300050010
0x1430f390006000000030001001300050010 0x17f0f3b0006000500020000001300050010 0x6890f3d0002000000060005001300050010
0x17f0f3f0003000500020000001300050010"

/-- Rows, chunk 14. -/
noncomputable def rowsCore14 : List Nat := nats% "
0x126034e0001000300020001001900030006000f 0x126035000ad03e7000300020000001e00030006000f
0x126033903530001000400020000002000030006000f 0x126035403320001000400020000002000030006000f
0x126035403420001001000020000002000030006000f 0x2f9034903530001001100020000002000030006000f
0x1580352014f03e7001400040000002000030006000f 0x14e015e012100040001000000040004000d
0x15e0122015100040001000000040004000d 0x160012000050001000000040004000d 0x14e016e012b00040003000000040004000d
0x170012a00050003000000040004000d 0x178014e00050004000000040004000d 0x35e015c017f00060004000100040004000d
0x1760360016b00060003000200040004000d 0x17c0164016900060004000200040004000d 0x176017c016f00060004000300040004000d
0x17e0178018300060005000400040004000d 0x162015e01220267000900080001000000040005000e
0x150012a0120000400030002000000040005000e 0x364012a0121000700030002000000040005000e
0x16c015e012a0121000f00080002000000040005000e 0x174012c0171001100100002000000040005000e 0xc036700000015
0xa036900000015 0x1b90033067800000015 0x679067b00000015 0x667065c037805250014000e00090004000d0005000e
0x65c006205940363000e000d000c0004000d0005000e 0x65c006203780599000e000d000c0004000d0005000e
0x6205940378065b000e000d000c0004000d0005000e 0x66806580598066100130012000f000c000d0005000e
0x208067e037903e70004000000000019000d0006000f 0x5d90682065d0001000e000c0001001e000d0006000f
0x6680682059500010013000c0001001e000d0006000f 0x4c4066f01bf00010012000800010020000d0006000f
0x1a20687000600040002000e0004000d 0x16b0097068c00000015 0x68d068f00000015 0x690069300000015 0x6910081069200000015
0x82069500000015 0x693069700000015 0x6920694069600000015 0x690069900000015 0x34069b00000015 0x698069a069c00000015
0x32069f00000015 0x3406a100000015 0x69e06a006a200000015 0x1d401f201f903e7001400100000002000200006000f
0x19c08bd01f90001001200080001002000200006000f 0x56e01ea01f90001001200090001002000200006000f
0x1ea056d0001001200090001002000200006000f 0x1b608c301f903e7000d000c0001002000200006000f
0x1be01e801f903e70012000d0001002000200006000f 0x57005200495000900080006000000210005000e 0x42008ef00000015
0x1ce08f100000015 0x8ee08f008f200000015 0x65008f500000015 0x1c08f700000015 0x8f408f608f800000015 0x15a08fb00000015
0x8ea08fd00000015 0x8fa08fc08fe00000015 0x8f308f908ff07e50014000f000c000300210005000e 0x62090100000015
0x7e2090300000015 0x9000902090400000015 0x738090700000015 0x434090900000015 0x9060908090a00000015
0x7e20796090b058d001400130011000b00210005000e 0x44a090501fb03e7001400040000002100210006000f
0x12d0c2b0005000400020000000200050010 0x1350c2b0005000400020000000200050010 0x2910c2b0005000400020000000200050010
0x1270c2d0002000000050004000200050010 0x1330c2d0002000000050004000200050010 0x12b0c2d0002000000050004000200050010
0x29d0c2d0002000000050004000200050010 0xc2c0c2a0c2f00000011 0xc2e0c29002f00ad0093000c0013000200030012
0x1470c310005000400060000000200050010 0x1270c330006000000050004000200050010 0xc320c300c3500000011
0xc340c37003100ac00ae0093002c0073000200030012 0x1590c390006000100050000000300050010
0x11f0c3b0005000000060001000300050010 0x3070c3b0005000000060001000300050010 0x1530c3d0003000100050000000300050010
0x11f0c3f0005000000030001000300050010 0x1270c3f0005000000030001000300050010 0x1550c410003000100060000000300050010
0x11f0c430006000000030001000300050010 0x1270c430006000000030001000300050010 0x1550c450003000500060000000300050010
0x14f0c470006000000030005000300050010 0x1550c490003000500060001000300050010 0x1430f410002000000030005001300050010
0x1ed0f430003000500060000001300050010 0x1430f450006000000030005001300050010 0x6890f470003000200060000001300050010
0x1430f490006000000030002001300050010 0x6690f4b0006000500020001001300050010 0x6890f4d0002000100060005001300050010
0x6690f4f0003000500020001001300050010 0x76f0f510002000100030005001300050010 0x1ed0f530003000500060001001300050010
0x76f0f550006000100030005001300050010 0x6890f570003000200060001001300050010 0x76f0f590006000100030002001300050010
0x6890f5b0003000200060005001300050010 0x6e70f5d0006000500030002001300050010
0xf5c0f5a0f580f560f540f520f500f4e0f4c0f4a0f480f460f440f420f400f3e0f3c0f3a0f380f360f340f320f300f2e0f2c0f2a0f280f260f240f220f5f00000011
0xf5e0f61004500a000b5001300030012 0x6890f630002000300060000001300050010 0x1430f650006000000020003001300050010
0x1ed0f670005000300060000001300050010 0x1430f690006000000050003001300050010 0x17f0f6b0005000300020000001300050010
0x1430f6d0002000000050003001300050010 0x17f0f6f0005000600020000001300050010 0x6890f710002000000050006001300050010"

/-- Rows, chunk 15. -/
noncomputable def rowsCore15 : List Nat := nats% "
0x3660368036a00000015 0x54036d00000015 0x16c036f00000015 0x36c036e037000000015 0x15c037300000015 0x14037500000015
0x3720374037600000015 0x16b0015037a00000015 0x37b037d00000015 0x219037f00000015 0x21f038100000015
0x37e0380038200000015 0x6038500000015 0x8038700000015 0x3840386038800000015 0x1750013038a00000015 0x38b038d00000015
0x389038e0383038c0011000c0004000000040005000e 0x17f0015039000000015 0x391039300000015 0x18300db039400000015
0x395039700000015 0x1800173001400100004000000040005000e 0x180039900000015 0x6039b00000015
0x4ba055f01c300010009000800010020000e0006000f 0x4ba069701c300010012000800010020000e0006000f
0x4c801c2069600010012000800010020000e0006000f 0x69701c404c900010012000800010020000e0006000f
0x1a2069d01c503e70012000c00010020000e0006000f 0x65c01c2069103e70012000d00010020000e0006000f
0x6a606a8000600040003000f0004000d 0x139007706ae00000015 0x6af06b100000015 0x16e020606b0000f000400020000000f0005000e
0x1c806b300000015 0x4c06b500000015 0x6b206b406b600000015 0x1c806b900000015 0x606bb00000015 0x6b806ba06bc00000015
0x3cd013801c90014000400030002000f0005000e 0x3f102d706be0010000800040002000f0005000e 0x6a5003306c000000015
0x6c106c300000015 0x498013606a50010000f00070002000f0005000e 0x1c806c700000015 0x6006c900000015 0x6c606c806ca00000015
0x4e06cd00000015 0x652079a07fd00010013000c0001001600230006000f 0x5430226090c00000015 0x90d090f00000015
0x38f0221091000000015 0x911091300000015 0x400914000d000e000d00150003002b 0x22091600ed0009000400180003002b
0xba091600250009000400180003002b 0x6007809190011000f001a0003002b 0x76091800070011000f001a0003002b
0x1c091a00140004001d0003002b 0x50091d00000015 0x1a091f00000015 0x91c091e092000000015 0x921092200140011001d0003002b
0x1a092500140011001e0003002b 0x1a092600140011001e0003002b 0x720026092900080000001f0003002b
0x26092a007500080000001f0003002b 0x122092d00000015 0x4ca092f00000015 0x92c092e093000000015 0x15c093300000015
0x15e093500000015 0x9320934093600000015 0x1590c4b0006000100030005000300050010
0xc4a0c480c460c440c420c400c3e0c3c0c3a0c380c4d00000011 0xc4c0c4f006d0005000a000300030012
0xc4c0c51006c00700045000a000300030012 0x15f0c530006000400030001000400050010 0x1750c550003000100060004000400050010
0x15f0c570005000400030001000400050010 0x1610c590003000100050004000400050010 0x1710c590003000100050004000400050010
0x1610c5d0006000100050004000400050010 0x1830c5d0006000100050004000400050010 0x1750c5f0005000300060001000400050010
0x1610c610006000100050003000400050010 0x1830c610006000100050003000400050010 0x1750c630005000300060004000400050010
0x1790c650006000400050003000400050010 0x1830c650006000400050003000400050010
0xc640c620c600c5e0c5c0c5a0c580c560c540c520c6700000011 0xc660c6900250063000a000f000400030012
0x1230c6b0003000100040000000400050010 0x15d0c6b0003000100040000000400050010 0x16d0c6b0003000100040000000400050010
0x12b0c6d0004000000030001000400050010 0xc6c0c6a0c6f00000011 0xc6e0c6900250063000a0005000400030012
0x6e70f730005000600020003001300050010 0x6890f750002000300050006001300050010
0xf740f720f700f6e0f6c0f6a0f680f660f640f620f7700000011 0xf5e0f790044004200a200b5001300030012
0xf760f61004300a000b7001300030012 0x20b0f7b0002000100040000001400050010 0x1b30f7d0004000000020001001400050010
0x20b0f7f0006000100040000001400050010 0x1ed0f810004000000060001001400050010 0x20b0f830003000100040000001400050010
0x1470f850004000000030001001400050010 0x20b0f870006000100020000001400050010 0x1c10f890002000000060001001400050010
0x20b0f8b0003000100020000001400050010 0x1470f8d0002000000030001001400050010 0x20b0f8f0003000100060000001400050010
0x1470f910006000000030001001400050010 0x1590f930006000400020000001400050010 0x1c10f950002000000060004001400050010
0x1590f970003000400020000001400050010 0x1470f990002000000030004001400050010 0x1ed0f9b0003000400060000001400050010
0x1470f9d0006000000030004001400050010 0x1c10f9f0003000200060000001400050010 0x1470fa10006000000030002001400050010"

/-- Rows, chunk 16. -/
noncomputable def rowsCore16 : List Nat := nats% "
0x398039a039c00000015 0x39d0174001400110004000000040005000e 0x15e035c0161000900080006000000040005000e
0x378036b015f000d00080006000000040005000e 0x17a015e035b001200080006000000040005000e
0x178015c01670012000c0008000000040005000e 0x72039f00000015 0x15c03a100000015 0x39e03a003a200000015 0x15e03a500000015
0x15c03a700000015 0x3a403a603a800000015 0x378015c03aa000d00090008000100040005000e 0x167001103ac00000015
0x3ad03af00000015 0x362015e03ae000d000c0008000100040005000e 0x15e012a032a000800040003000200040005000e
0x1620150012a0049000900040003000200040005000e 0x180001c012b001400040003000200040005000e
0x182012a001d001400040003000200040005000e 0x1a012a0181001400040003000200040005000e 0x35a03b100000015 0x4803b300000015
0x3b003b203b400000015 0x15e03b700000015 0x1c606cf00000015 0x6cc06ce06d000000015 0x4e06d300000015 0x1c806d500000015
0x1c9005106d400000015 0x6d506d700000015 0x6d206d406d600000015 0x6a606d900000015 0x23e06db00000015
0x6d806da06dc00000015 0x1c806dd008204bf00140011000f0008000f0005000e 0x6ac06df00000015 0x9006e100000015
0x6de06e006e200000015 0x6e3068401c900140011000f000e000f0005000e 0x1c806c406a6001400120011000f000f0005000e
0x16e06e4013903e70004000200010015000f0006000f 0x37101c806e500010014000400010015000f0006000f
0x16c01cc01c903e70014000400000020000f0006000f 0x1c601cc016f03e70014000400000020000f0006000f
0x1c801ca016d03e70014000400000020000f0006000f 0x6a401cc01c903e70014001000000020000f0006000f
0x6a601cc06d603e70014001100000020000f0006000f 0x6d101cc06ad03e70014001100000020000f0006000f
0x6d701ca06a703e70014001100000020000f0006000f 0x937093109390001001300040008000000000006001f 0x4bd014f093a00000015
0x93b093d00000015 0x15c093f00000015 0x15e094100000015 0x93e0940094200000015
0x9430944093c0001001300040008000300000006001f 0x150094700000015 0x19a094900000015 0x9460948094a00000015
0x158094d00000015 0x15c094f00000015 0x94c094e095000000015 0x951094b09530001001400040008000300000006001f
0x957043d095400000015 0x955095900000015 0x952095b00000015 0x78e095d00000015 0x95a095c095e00000015 0x938096100000015
0x7d4096300000015 0x9600962096400000015 0x965095f0958002c000000140013000400050001000000080021 0x43e096700000015
0x956096900000015 0x15f0c5b0005000400060001000400050010 0x1810c5b0005000400060001000400050010 0xc5c0c5a0c7100000011
0xc700c73002400220063008a008f000400030012 0x17f0c750006000100040000000400050010 0x1210c770004000000060001000400050010
0x1210c6d0004000000030001000400050010 0x12d0c790003000100060000000400050010 0x1750c790003000100060000000400050010
0x1750c7d0003000400060000000400050010 0x14f0c7f0006000000030004000400050010 0x1750c810003000400060001000400050010
0x17f0c830006000100030004000400050010 0xc820c800c7e0c7c0c7a0c780c6c0c6a0c760c740c8500000011
0xc840c87002400220063008a0085000400030012 0xc660c87002400220063008a000f000400030012
0xc6e0c73002400220063008a0005000400030012 0x15d0c8d0002000100040000000400050010 0x1210c8f0004000000020001000400050010
0x16b0c910006000100020000000400050010 0x1210c930002000000060001000400050010 0x12d0c950003000100020000000400050010
0x3610c950003000100020000000400050010 0x1210c970002000000030001000400050010 0x1210c7b0006000000030001000400050010
0x1b30fa30006000400020001001400050010 0x1c10fa50002000100060004001400050010 0x1b30fa70003000400020001001400050010
0x1990fa90002000100030004001400050010 0x7b30fa90002000100030004001400050010 0x1ed0fab0003000400060001001400050010
0x1990fad0006000100030004001400050010 0x7b30fad0006000100030004001400050010 0x1c10faf0003000200060001001400050010
0x4790fb10006000100030002001400050010 0x7b30fb10006000100030002001400050010 0x1c10fb30003000200060004001400050010
0x1b30fb50006000400030002001400050010
0xfb40fb20fb00fae0fac0faa0fa80fa60fa40fa20fa00f9e0f9c0f9a0f980f960f940f920f900f8e0f8c0f8a0f880f860f840f820f800f7e0f7c0f7a0fb700000011
0xfb60fb9001d00550048005a001400030012 0x1dd0fbb0002000300060000001400050010 0x1c10fbb0002000300060000001400050010
0x1470fbd0006000000020003001400050010 0x1df0fbd0006000000020003001400050010 0x1dd0fbf0004000300060000001400050010
0x1ed0fbf0004000300060000001400050010 0x1470fc10006000000040003001400050010 0x1df0fc10006000000040003001400050010
0x1590fc30004000300020000001400050010 0x1b30fc30004000300020000001400050010"

/-- Rows, chunk 17. -/
noncomputable def rowsCore17 : List Nat := nats% "
0x4803b900000015 0x3b603b803ba00000015 0x1a03bd00000015 0x1c03bf00000015 0x3bc03be03c000000015 0x1a03c300000015
0x1c03c500000015 0x3c203c403c600000015 0x1a03c900000015 0x1c03cb00000015 0x3c803ca03cc00000015 0x1a03cf00000015
0x1c03d100000015 0x3ce03d003d200000015 0x8003d500000015 0x8203d700000015 0x3d403d603d800000015 0x161008103da00000015
0x3db03dd00000015 0x3403df00000015 0x15c03e100000015 0x3de03e003e200000015 0x3403e500000015 0x15e03e700000015
0x3e403e603e800000015 0x56601ca06c500010012000900010020000f0006000f 0x1a601ca067203e7000d000c00010020000f0006000f
0x16c06cb01cf03e70014000400000021000f0006000f 0x6ac01ce01c903e70014001100000021000f0006000f
0x6e806a406e700060004000300100004000d 0x1d0001c013b001400100003000200100005000e 0x6ed008106ee00000015
0x6ef06f100000015 0x6eb003306f200000015 0x6f306f500000015 0x1d006f900000015 0x9406fb00000015 0x6f806fa06fc00000015
0x6e806fe06a500110010000f000b00100005000e 0x1d006e8068a06e7001400130011000e00100005000e
0x13a0700017103e7000400020001001500100006000f 0x60101d4050203e7000c00080001002000100006000f
0x4b001d406f00001001200080001002000100006000f 0x1d0070206eb03e7001400110000002100100006000f
0x4b20704059d00040002000100110004000d 0x6a6070900060004000300110004000d 0x70606a600060004000300110004000d
0x1dc06e900060005000300110004000d 0x1dc06ea00060005000300110004000d 0x1dc01d8070700060005000400110004000d
0x9660968096a00000015 0x790096d00000015 0x952096f00000015 0x96c096e097000000015 0x94507d7097200000015
0x973097500000015 0x971096b09740030000000140013000400070001000000080021 0x172097700000015 0x2a8097900000015
0x9760978097a00000015 0x16e097d00000015 0x132097f00000015 0x97c097e098000000015 0x298098300000015 0x6ac098500000015
0x9820984098600000015 0x298098900000015 0x12a098b00000015 0x988098a098c00000015
0x98d035a098f0001000600020004000200030006001f 0x164099500000015 0x12a099700000015 0x9940996099800000015
0x1320999099b0001000c00040004000200030006001f 0x298099f00000015 0x16b0c990006000400020000000400050010
0x14f0c9b0002000000060004000400050010 0x12d0c9d0003000400020000000400050010 0x3610c9d0003000400020000000400050010
0x14f0c9f0002000000030004000400050010 0x12d0c7d0003000400060000000400050010 0x12d0ca10003000200060000000400050010
0x1750ca10003000200060000000400050010 0x16b0ca30006000000030002000400050010 0x16b0c890006000400020001000400050010
0x15d0c8b0002000100060004000400050010 0x3650ca50003000400020001000400050010 0x15d0ca70002000100030004000400050010
0x3650c810003000400060001000400050010 0x3650ca90003000200060001000400050010 0x16b0cab0006000100030002000400050010
0x16d0cad0003000200060004000400050010 0x16b0caf0006000400030002000400050010
0xcae0cac0caa0ca80c820c800ca60ca40c8a0c880ca20ca00c7e0c7c0c9e0c9c0c9a0c980c7a0c780c960c940c920c900c6c0c6a0c760c740c8e0c8c0cb100000011
0x35901750718068e037c0392017f035f0cb300010004000000000004000000000007002a 0xc700c6900230063000a008f000400030012
0xc840c6900230063000a0085000400030012 0xcb00cb5002300620060002a00a5000400030012
0xc700cb5002300620060002a008f000400030012 0xc840cb7002300620060002a0085000400030012
0x1470fc50002000000040003001400050010 0x57b0fc50002000000040003001400050010 0x1590fc70004000600020000001400050010
0x1b30fc70004000600020000001400050010 0x1910fc90002000000040006001400050010 0x1c10fc90002000000040006001400050010
0x1c90fcb0004000600020003001400050010 0x1b30fcb0004000600020003001400050010 0x1dd0fcd0002000300040006001400050010
0x1c10fcd0002000300040006001400050010 0xfcc0fca0fc80fc60fc40fc20fc00fbe0fbc0fba0fcf00000011
0xfb60fd1001d005400520049005a001400030012 0x1b10fd50002000000050004001400050010 0xfd40fd20fd700000011
0xfd60fd1001d0054005200490013001400030012 0xfce0fb9001d00530048005b001400030012 0xfd60fb9001d005300480013001400030012
0x1c90fb50006000400030002001400050010 0x1dd0fb30003000200060004001400050010 0xfb20fb40fd900000011
0x1c70fdb0002000300040000001400050010 0x1b10fdb0002000300040000001400050010 0x1470fdd0004000000020003001400050010
0x1830fdf0005000300040000001400050010 0x1e70fdf0005000300040000001400050010"

/-- Packed rows of core Core, in chunks. -/
noncomputable def rowsCore : List (List Nat) := [rowsCore0, rowsCore1, rowsCore2, rowsCore3, rowsCore4, rowsCore5, rowsCore6, rowsCore7, rowsCore8, rowsCore9,
  rowsCore10, rowsCore11, rowsCore12, rowsCore13, rowsCore14, rowsCore15, rowsCore16, rowsCore17]

end Minimality.H18.SAT
