-- Generated; do not edit by hand.
module

public meta import Minimality.SAT.Data
public import Minimality.Type16SAT.TCore

@[expose] public section

/-!
# Type 02: the core

Untrusted data, every row is checked in Lean.

Names: terms of `W` (TCore) in the prefix notation of `prefix_terms%` (Minimality/SAT/Data.lean); variable `i` of a row is name `i`,
counted from 1.  Rows: one number per clause, as `Minimality.SATRow.decRow` reads it: 16 bit digits, low digit first: family + 1,
the number of parameters, the parameters, and a code for each literal, `2 i + (1 if negated)`.
-/

set_option maxRecDepth 100000
open Minimality.H16T.SAT Minimality.H29.SAT
namespace Minimality.H02.SAT

/-- Names, chunk 0. -/
noncomputable def namesCore0 : List W := prefix_terms% W V "
base fv 0 3 4 base ng fv 0 3 4 base ng kv 1 0 15 base kv 1 0 15 base ng kv 2 1 16 base fv 0 3 5 base ng fv 0 3 5 base
ng kv 2 2 13 base fv 1 2 5 base kv 2 2 13 base ng fv 1 2 5 base fv 0 4 6 base ng fv 0 4 6 base kv 3 6 19 base fv 1 2 6
base ng fv 1 2 6 base ng kv 3 8 14 base kv 3 8 14 base ng fv 5 0 1 base fv 5 0 1 base fv 2 1 4 base kv 1 2 8 base ng
kv 1 2 8 base ng fv 2 1 4 base fv 5 0 2 base ng fv 5 0 2 base fv 2 4 6 base ng fv 2 4 6 base fv 3 0 3 base ng fv 3 0 3
base gate T ng fv 1 2 5 T ng kv 1 2 8 base gate T fv 1 2 5 T kv 1 2 8 base gate F gate T fv 1 2 5 T kv 1 2 8 F gate T
ng fv 1 2 5 T ng kv 1 2 8 base gate T kv 1 2 8 T ng fv 1 2 5 base gate T fv 1 2 5 T ng kv 1 2 8 base gate F gate T fv
1 2 5 T ng kv 1 2 8 F gate T kv 1 2 8 T ng fv 1 2 5 base fv 4 0 3 base ng fv 4 0 3 base fv 1 5 6 base ng kv 5 15 20
base ng kv 5 16 19 base kv 5 16 19 base ng fv 5 1 2 base fv 5 1 2 base ng fv 4 1 4 base fv 4 1 4 base fv 3 3 5 base fv
4 3 4 base ng fv 4 3 4 base kv 5 15 20 base ng fv 1 5 6 base ng fv 3 3 5 base fv 4 0 1 base ng fv 4 0 1 base gate T ng
fv 0 3 4 T ng fv 1 2 5 base gate T fv 0 3 4 T fv 1 2 5 base gate F gate T fv 0 3 4 T fv 1 2 5 F gate T ng fv 0 3 4 T
ng fv 1 2 5 base fv 0 3 6 base ng fv 0 3 6 base gate T fv 1 2 6 T ng fv 0 3 4 base gate T fv 0 3 4 T ng fv 1 2 6 base
gate F gate T fv 0 3 4 T ng fv 1 2 6 F gate T fv 1 2 6 T ng fv 0 3 4 base ng fv 0 4 5 base fv 4 1 3 base gate T ng fv
2 1 4 T ng fv 4 3 4 base gate T fv 2 1 4 T fv 4 3 4 base gate F gate T fv 2 1 4 T fv 4 3 4 F gate T ng fv 2 1 4 T ng
fv 4 3 4 base tp 0 1 base tq 0 1 base tp 0 2 base tq 0 2 base tp 0 6 base tq 0 6 base tp 0 8 base tq 0 8 base tq 0 10
base tp 0 13 base tq 0 13 base tp 0 14 base tq 0 14 base tp 0 15 base tq 0 15 base tp 0 16 base tq 0 16 base tp 0 19
base tq 0 19 base tp 1 2 base tq 1 2 base tq 1 6 base tp 1 8 base tq 1 8 base tp 1 15 base tq 1 15 base tp 1 16 base
tp 1 19 base tp 2 3 base tp 2 8 base tq 2 8 base tp 2 10 base tp 2 14 base tp 2 15 base tq 2 15 base tp 2 16 base tq 2
16 base tp 2 19 base tq 2 19 base tp 6 15 base tq 6 15 base tp 6 16 base tp 7 8 base tp 8 15 base tq 8 15 base tp 8 16
base tq 8 16 base tp 9 15 base tq 9 15 base tp 9 19 base tq 9 19 base tq 11 19 base tp 12 15 base tq 12 15 base tp 12
19 base tq 12 19 base tp 14 15 base tq 14 15 base tp 14 19 base tq 14 19 base tp 15 16 base tq 15 16 base tp 15 18
base tq 15 18 base tp 15 19 base tq 15 19 base tp 15 20 base tq 15 20 base tp 15 24 base tq 15 24 base tp 16 18 base
tq 16 18 base tp 17 19 base tq 17 19 base tp 19 20 base tq 19 20 base tq 0 7 base tp 0 7 base tp 0 5 base tp 0 4 base
gate T ng kv 1 0 15 T tq 0 1 base gate T kv 1 0 15 T tp 0 1 base gate F gate T kv 1 0 15 T tp 0 1 F gate T ng kv 1 0
15 T tq 0 1 base lv 0 2 6 1 4 base gate T ng fv 0 3 4 T tq 0 7 base gate F gate T fv 0 3 4 T tp 0 7 F gate T ng fv 0 3
4 T tq 0 7 base gate T fv 2 1 4 T ng kv 2 1 16 base gate T kv 2 1 16 T ng fv 2 1 4 base gate F gate T fv 2 1 4 T ng kv
2 1 16 F gate T kv 2 1 16 T ng fv 2 1 4 base gate T ng fv 0 4 6 T tp 0 8 base gate T fv 0 4 6 T tq 0 8 base gate F
gate T fv 0 4 6 T tq 0 8 F gate T ng fv 0 4 6 T tp 0 8 base gate T fv 0 3 4 T tp 0 17 base gate T ng fv 0 3 4 T tq 0
17 base gate F gate T fv 0 3 4 T tp 0 17 F gate T ng fv 0 3 4 T tq 0 17 base gate F gate T fv 0 3 6 T tp 0 15 F gate T
ng fv 0 3 6 T tq 0 15 base gate T ng fv 5 0 1 T ng kv 5 16 19 base gate T fv 5 0 1 T kv 5 16 19 base gate F gate T fv
5 0 1 T kv 5 16 19 F gate T ng fv 5 0 1 T ng kv 5 16 19 base gate T ng fv 1 2 5 T tp 0 2 base gate T fv 1 2 5 T tq 0 2
base gate F gate T fv 1 2 5 T tq 0 2 F gate T ng fv 1 2 5 T tp 0 2 base gate T ng fv 1 2 5 T tq 0 16 base gate T fv 1
2 5 T tp 0 16 base gate F gate T fv 1 2 5 T tp 0 16 F gate T ng fv 1 2 5 T tq 0 16 base gate T ng fv 1 2 6 T tp 0 19
base gate T fv 1 2 6 T tq 0 19 base gate F gate T fv 1 2 6 T tq 0 19 F gate T ng fv 1 2 6 T tp 0 19 base gate F gate F
gate T fv 5 0 1 T kv 5 16 19 F gate T ng fv 5 0 1 T ng kv 5 16 19 T tq 0 2 base gate F gate F gate T fv 5 0 1 T ng kv
5 16 19 F gate T kv 5 16 19 T ng fv 5 0 1 T tp 0 2 base gate F gate F gate F gate T fv 5 0 1 T kv 5 16 19 F gate T ng
fv 5 0 1 T ng kv 5 16 19 T tq 0 2 F gate F gate F gate T fv 5 0 1 T ng kv 5 16 19 F gate T kv 5 16 19 T ng fv 5 0 1 T
tp 0 2 base tq 0 18 base gate T fv 5 1 2 T tq 0 1 base gate T ng fv 5 1 2 T tp 0 1 base gate F gate T fv 5 1 2 T tq 0
1 F gate T ng fv 5 1 2 T tp 0 1 base gate F gate F gate T fv 1 2 5 T kv 1 2 8 F gate T ng fv 1 2 5 T ng kv 1 2 8 T tp
0 7 base gate F gate F gate T fv 1 2 5 T ng kv 1 2 8 F gate T kv 1 2 8 T ng fv 1 2 5 T tq 0 7 base gate F gate F gate
F gate T fv 1 2 5 T kv 1 2 8 F gate T ng fv 1 2 5 T ng kv 1 2 8 T tp 0 7 F gate F gate F gate T fv 1 2 5 T ng kv 1 2 8
F gate T kv 1 2 8 T ng fv 1 2 5 T tq 0 7 base gate F gate T kv 2 2 13 T tp 0 18 F gate T ng kv 2 2 13 T tq 0 18 base
gate F gate T kv 2 2 13 T tp 0 20 F gate T ng kv 2 2 13 T tq 0 20 base gate T ng fv 4 0 3 T tp 0 15 base gate F gate T
fv 4 0 3 T tq 0 15 F gate T ng fv 4 0 3 T tp 0 15 base gate T fv 4 0 3 T tp 0 16 base gate T ng fv 4 0 3 T tq 0 16
base gate F gate T fv 4 0 3 T tp 0 16 F gate T ng fv 4 0 3 T tq 0 16 base gate T kv 3 6 19 T tq 0 7 base gate T ng kv
3 6 19 T tp 0 7 base gate F gate T kv 3 6 19 T tq 0 7 F gate T ng kv 3 6 19 T tp 0 7 base tp 1 3 base tq 1 13 base tq
1 20 base tp 1 17 base tp 1 13"

/-- Names, chunk 1. -/
noncomputable def namesCore1 : List W := prefix_terms% W V "
base gate T ng fv 0 3 4 T tq 1 2 base gate T fv 0 3 4 T tp 1 2 base gate F gate T fv 0 3 4 T tp 1 2 F gate T ng fv 0 3
4 T tq 1 2 base gate T ng fv 0 3 5 T tp 1 2 base gate T fv 0 3 5 T tq 1 2 base gate F gate T fv 0 3 5 T tq 1 2 F gate
T ng fv 0 3 5 T tp 1 2 base gate T fv 0 3 4 T tq 1 17 base gate T ng fv 0 3 4 T tp 1 17 base gate F gate T fv 0 3 4 T
tq 1 17 F gate T ng fv 0 3 4 T tp 1 17 base gate T ng fv 1 2 6 T tp 1 2 base gate T fv 1 2 6 T tq 1 2 base gate F gate
T fv 1 2 6 T tq 1 2 F gate T ng fv 1 2 6 T tp 1 2 base gate T ng fv 1 2 5 T tq 1 15 base gate T fv 1 2 5 T tp 1 15
base gate F gate T fv 1 2 5 T tp 1 15 F gate T ng fv 1 2 5 T tq 1 15 base gate T ng fv 1 2 5 T tp 1 17 base gate T fv
1 2 5 T tq 1 17 base gate F gate T fv 1 2 5 T tq 1 17 F gate T ng fv 1 2 5 T tp 1 17 base gate T ng fv 1 2 5 T tp 1 19
base gate T fv 1 2 5 T tq 1 19 base gate F gate T fv 1 2 5 T tq 1 19 F gate T ng fv 1 2 5 T tp 1 19 base gate T kv 1 0
15 T tq 1 6 base gate T ng kv 1 0 15 T tp 1 6 base gate F gate T kv 1 0 15 T tq 1 6 F gate T ng kv 1 0 15 T tp 1 6
base gate F gate T fv 0 3 6 T tq 1 15 F gate T ng fv 0 3 6 T tp 1 15 base gate T ng fv 2 4 6 T tp 1 15 base gate T fv
2 4 6 T tq 1 15 base gate F gate T fv 2 4 6 T tq 1 15 F gate T ng fv 2 4 6 T tp 1 15 base gate T ng kv 2 2 13 T tq 1
15 base gate T kv 2 2 13 T tp 1 15 base gate F gate T kv 2 2 13 T tp 1 15 F gate T ng kv 2 2 13 T tq 1 15 base gate T
ng fv 3 0 3 T tq 1 15 base gate T fv 3 0 3 T tp 1 15 base gate F gate T fv 3 0 3 T tp 1 15 F gate T ng fv 3 0 3 T tq 1
15 base gate T ng fv 3 0 3 T tp 1 15 base gate T fv 3 0 3 T tq 1 15 base gate F gate T fv 3 0 3 T tq 1 15 F gate T ng
fv 3 0 3 T tp 1 15 base tp 2 7 base tq 2 7 base tp 2 4 base tp 2 9 base tp 2 12 base tp 2 18 base tq 2 18 base tp 2 17
base tq 2 17 base tq 2 20 base tp 2 20 base tp 2 13 base gate T ng fv 0 3 4 T tq 2 6 base gate T fv 0 3 4 T tp 2 6
base gate F gate T fv 0 3 4 T tp 2 6 F gate T ng fv 0 3 4 T tq 2 6 base gate T ng fv 0 3 5 T tq 2 15 base gate T fv 0
3 5 T tp 2 15 base gate F gate T fv 0 3 5 T tp 2 15 F gate T ng fv 0 3 5 T tq 2 15 base gate T fv 0 3 5 T tq 2 15 base
gate F gate T fv 0 3 5 T tq 2 15 F gate T ng fv 0 3 5 T tp 2 15 base gate T fv 0 3 4 T tp 2 16 base gate T ng fv 0 3 4
T tq 2 16 base gate F gate T fv 0 3 4 T tp 2 16 F gate T ng fv 0 3 4 T tq 2 16 base gate T fv 0 3 4 T tq 2 18 base
gate T ng fv 0 3 4 T tp 2 18 base gate F gate T fv 0 3 4 T tq 2 18 F gate T ng fv 0 3 4 T tp 2 18 base gate T fv 0 3 4
T tq 2 19 base gate T ng fv 0 3 4 T tp 2 19 base gate F gate T fv 0 3 4 T tq 2 19 F gate T ng fv 0 3 4 T tp 2 19 base
gate T fv 0 3 5 T tp 2 19 base gate T ng fv 0 3 5 T tq 2 19 base gate F gate T fv 0 3 5 T tp 2 19 F gate T ng fv 0 3 5
T tq 2 19 base gate T fv 0 3 5 T tp 2 20 base gate T ng fv 0 3 5 T tq 2 20 base gate F gate T fv 0 3 5 T tp 2 20 F
gate T ng fv 0 3 5 T tq 2 20 base gate T kv 2 2 13 T tq 0 2 base gate T ng kv 2 2 13 T tp 0 2 base gate F gate T kv 2
2 13 T tq 0 2 F gate T ng kv 2 2 13 T tp 0 2 base gate F gate T fv 1 2 5 T tq 2 7 F gate T ng fv 1 2 5 T tp 2 7 base
gate T ng fv 1 2 5 T tp 2 15 base gate T fv 1 2 5 T tq 2 15 base gate F gate T fv 1 2 5 T tq 2 15 F gate T ng fv 1 2 5
T tp 2 15 base gate T ng fv 1 2 5 T tp 2 16 base gate T fv 1 2 5 T tq 2 16 base gate F gate T fv 1 2 5 T tq 2 16 F
gate T ng fv 1 2 5 T tp 2 16 base gate T ng fv 1 2 5 T tq 2 18 base gate T fv 1 2 5 T tp 2 18 base gate F gate T fv 1
2 5 T tp 2 18 F gate T ng fv 1 2 5 T tq 2 18 base ng lv 2 4 5 0 1 base lv 0 1 5 4 6 base gate T lv 0 1 5 2 3 T tp 2 15
base gate T ng lv 0 1 5 2 3 T tq 2 15 base gate F gate T lv 0 1 5 2 3 T tp 2 15 F gate T ng lv 0 1 5 2 3 T tq 2 15
base gate T ng fv 4 0 1 T tp 2 15 base gate T fv 4 0 1 T tq 2 15 base gate F gate T fv 4 0 1 T tq 2 15 F gate T ng fv
4 0 1 T tp 2 15 base gate T ng fv 4 0 1 T tp 2 16 base gate T fv 4 0 1 T tq 2 16 base gate F gate T fv 4 0 1 T tq 2 16
F gate T ng fv 4 0 1 T tp 2 16 base gate T ng fv 4 0 1 T tp 2 18 base gate T fv 4 0 1 T tq 2 18 base gate F gate T fv
4 0 1 T tq 2 18 F gate T ng fv 4 0 1 T tp 2 18 base gate T ng fv 4 0 1 T tp 2 20 base gate T fv 4 0 1 T tq 2 20 base
gate F gate T fv 4 0 1 T tq 2 20 F gate T ng fv 4 0 1 T tp 2 20 base gate T kv 1 2 8 T tq 2 15 base gate T ng kv 1 2 8
T tp 2 15 base gate F gate T kv 1 2 8 T tq 2 15 F gate T ng kv 1 2 8 T tp 2 15 base gate T ng fv 2 4 6 T tq 2 15 base
gate F gate T fv 2 4 6 T tp 2 15 F gate T ng fv 2 4 6 T tq 2 15 base gate T ng fv 2 4 6 T tp 2 15 base gate T fv 2 4 6
T tq 2 15 base gate F gate T fv 2 4 6 T tq 2 15 F gate T ng fv 2 4 6 T tp 2 15 base gate T ng fv 3 0 3 T tp 2 15 base
gate T fv 3 0 3 T tq 2 15 base gate F gate T fv 3 0 3 T tq 2 15 F gate T ng fv 3 0 3 T tp 2 15 base gate T ng fv 3 0 3
T tp 2 16 base gate T fv 3 0 3 T tq 2 16 base gate F gate T fv 3 0 3 T tq 2 16 F gate T ng fv 3 0 3 T tp 2 16 base
gate T ng kv 5 16 19 T tq 2 8 base gate T kv 5 16 19 T tp 2 8 base gate F gate T kv 5 16 19 T tp 2 8 F gate T ng kv 5
16 19 T tq 2 8 base gate T fv 4 3 4 T tq 2 4 base gate T ng fv 4 3 4 T tp 2 4 base gate F gate T fv 4 3 4 T tq 2 4 F
gate T ng fv 4 3 4 T tp 2 4 base gate T ng kv 5 15 20 T tp 2 13 base gate T kv 5 15 20 T tq 2 13 base gate F gate T kv
5 15 20 T tq 2 13 F gate T ng kv 5 15 20 T tp 2 13 base gate T ng fv 3 3 5 T tp 2 8 base gate F gate T fv 3 3 5 T tq 2
8 F gate T ng fv 3 3 5 T tp 2 8 base gate T fv 3 3 5 T tq 2 15 base gate T ng fv 3 3 5 T tp 2 15 base gate F gate T fv
3 3 5 T tq 2 15 F gate T ng fv 3 3 5 T tp 2 15 base gate T fv 3 3 5 T tp 2 15 base gate T ng fv 3 3 5 T tq 2 15 base
gate F gate T fv 3 3 5 T tp 2 15 F gate T ng fv 3 3 5 T tq 2 15 base gate T fv 4 3 4 T tp 2 7 base gate T ng fv 4 3 4
T tq 2 7 base gate F gate T fv 4 3 4 T tp 2 7 F gate T ng fv 4 3 4 T tq 2 7 base gate T fv 4 3 4 T tq 2 11 base gate T
ng fv 4 3 4 T tp 2 11 base gate F gate T fv 4 3 4 T tq 2 11 F gate T ng fv 4 3 4 T tp 2 11 base gate T ng fv 4 3 4 T
tq 2 16 base gate T fv 4 3 4 T tp 2 16 base gate F gate T fv 4 3 4 T tp 2 16 F gate T ng fv 4 3 4 T tq 2 16 base gate
T ng fv 4 3 4 T tq 2 18 base gate T fv 4 3 4 T tp 2 18 base gate F gate T fv 4 3 4 T tp 2 18 F gate T ng fv 4 3 4 T tq
2 18 base gate T ng fv 4 3 4 T tq 2 13 base gate T fv 4 3 4 T tp 2 13 base gate F gate T fv 4 3 4 T tp 2 13 F gate T
ng fv 4 3 4 T tq 2 13 base gate T ng fv 4 3 4 T tp 2 20 base gate T fv 4 3 4 T tq 2 20 base gate F gate T fv 4 3 4 T
tq 2 20 F gate T ng fv 4 3 4 T tp 2 20 base tp 2 24 base tp 3 13 base tq 3 15 base tp 3 15 base gate T ng fv 0 4 6 T
tp 3 8 base gate T fv 0 4 6 T tq 3 8 base gate F gate T fv 0 4 6 T tq 3 8 F gate T ng fv 0 4 6 T tp 3 8 base gate T ng
fv 0 4 6 T tp 3 14 base gate T fv 0 4 6 T tq 3 14 base gate F gate T fv 0 4 6 T tq 3 14 F gate T ng fv 0 4 6 T tp 3 14
base tp 3 16 base gate T ng fv 1 2 5 T tp 3 18 base gate T fv 1 2 5 T tq 3 18 base gate F gate T fv 1 2 5 T tq 3 18 F
gate T ng fv 1 2 5 T tp 3 18 base gate T lv 0 1 5 4 6 T tp 3 15 base gate F gate T lv 0 1 5 4 6 T tp 3 15 F gate T ng
lv 0 1 5 4 6 T tq 3 15 base tp 4 16 base tp 4 15 base gate T fv 0 3 5 T tp 4 15 base gate F gate T fv 0 3 5 T tp 4 15
F gate T ng fv 0 3 5 T tq 4 15 base tp 4 13 base gate T fv 1 2 5 T tp 4 8 base gate T ng fv 1 2 5 T tq 4 8 base gate F
gate T fv 1 2 5 T tp 4 8 F gate T ng fv 1 2 5 T tq 4 8 base tq 4 15 base gate F gate T fv 2 4 6 T tq 4 15 F gate T ng
fv 2 4 6 T tp 4 15 base tp 4 19 base gate T ng kv 5 16 19 T tq 4 15 base gate T kv 5 16 19 T tp 4 15 base gate F gate
T kv 5 16 19 T tp 4 15 F gate T ng kv 5 16 19 T tq 4 15 base gate T ng fv 2 4 6 T tp 5 8 base tp 5 8 base gate T fv 2
4 6 T tq 5 8 base gate F gate T fv 2 4 6 T tq 5 8 F gate T ng fv 2 4 6 T tp 5 8 base tp 5 15 base tq 6 14 base tp 6 8
base tq 6 7 base tq 6 8 base tp 6 20 base gate T ng fv 0 4 6 T tp 6 8 base gate T fv 0 4 6 T tq 6 8 base gate F gate T
fv 0 4 6 T tq 6 8 F gate T ng fv 0 4 6 T tp 6 8 base gate T fv 0 3 4 T tp 6 17 base gate T ng fv 0 3 4 T tq 6 17 base
gate F gate T fv 0 3 4 T tp 6 17 F gate T ng fv 0 3 4 T tq 6 17 base tp 6 19 base gate T fv 1 2 5 T tp 6 7 base gate T
ng fv 1 2 5 T tq 6 7"

/-- Names, chunk 2. -/
noncomputable def namesCore2 : List W := prefix_terms% W V "
base gate F gate T fv 1 2 5 T tp 6 7 F gate T ng fv 1 2 5 T tq 6 7 base tp 6 14 base gate T ng fv 1 2 6 T tp 6 19 base
gate T fv 1 2 6 T tq 6 19 base gate F gate T fv 1 2 6 T tq 6 19 F gate T ng fv 1 2 6 T tp 6 19 base gate F gate T fv 5
1 2 T tq 0 6 F gate T ng fv 5 1 2 T tp 0 6 base gate F gate T fv 0 3 6 T tq 6 15 F gate T ng fv 0 3 6 T tp 6 15 base
gate T fv 5 0 1 T tp 6 14 base gate T ng fv 5 0 1 T tq 6 14 base gate F gate T fv 5 0 1 T tp 6 14 F gate T ng fv 5 0 1
T tq 6 14 base gate T fv 5 1 2 T tp 1 6 base gate T ng fv 5 1 2 T tq 1 6 base gate F gate T fv 5 1 2 T tp 1 6 F gate T
ng fv 5 1 2 T tq 1 6 base gate T fv 4 1 4 T tp 6 14 base gate T ng fv 4 1 4 T tq 6 14 base gate F gate T fv 4 1 4 T tp
6 14 F gate T ng fv 4 1 4 T tq 6 14 base tq 6 22 base tp 6 22 base tq 7 16 base tq 7 19 base tp 7 13 base tq 7 13 base
tq 7 15 base tp 7 15 base gate F gate T fv 1 2 5 T tq 7 8 F gate T ng fv 1 2 5 T tp 7 8 base gate F gate T fv 1 2 5 T
tq 7 16 F gate T ng fv 1 2 5 T tp 7 16 base tp 7 19 base gate T fv 4 1 3 T tp 0 7 base gate T ng fv 4 1 3 T tq 0 7
base ng fv 4 1 3 base gate F gate T fv 4 1 3 T tp 0 7 F gate T ng fv 4 1 3 T tq 0 7 base gate T ng fv 3 0 3 T tp 7 19
base gate T fv 3 0 3 T tq 7 19 base gate F gate T fv 3 0 3 T tq 7 19 F gate T ng fv 3 0 3 T tp 7 19 base gate T fv 4 0
3 T tq 7 15 base gate T ng fv 4 0 3 T tp 7 15 base gate F gate T fv 4 0 3 T tq 7 15 F gate T ng fv 4 0 3 T tp 7 15
base tp 7 23 base tq 7 23 base tq 7 24 base tp 8 14 base tp 4 8 base tq 8 19 base tp 8 20 base tp 8 11 base tp 8 13
base tq 8 18 base tp 8 17 base tq 8 13 base gate F gate F gate T fv 2 1 4 T kv 2 1 16 F gate T ng fv 2 1 4 T ng kv 2 1
16 T tp 0 8 base gate F gate F gate T fv 2 1 4 T ng kv 2 1 16 F gate T kv 2 1 16 T ng fv 2 1 4 T tq 0 8 base gate F
gate F gate F gate T fv 2 1 4 T kv 2 1 16 F gate T ng fv 2 1 4 T ng kv 2 1 16 T tp 0 8 F gate F gate F gate T fv 2 1 4
T ng kv 2 1 16 F gate T kv 2 1 16 T ng fv 2 1 4 T tq 0 8 base gate T ng fv 0 4 6 T tq 8 15 base gate T fv 0 4 6 T tp 8
15 base gate F gate T fv 0 4 6 T tp 8 15 F gate T ng fv 0 4 6 T tq 8 15 base gate T fv 1 2 5 T tp 8 12 base gate T ng
fv 1 2 5 T tq 8 12 base gate F gate T fv 1 2 5 T tp 8 12 F gate T ng fv 1 2 5 T tq 8 12 base gate T ng fv 1 2 5 T tp 8
16 base gate T fv 1 2 5 T tq 8 16 base gate F gate T fv 1 2 5 T tq 8 16 F gate T ng fv 1 2 5 T tp 8 16 base tp 8 19
base tq 8 20 base gate T kv 1 2 8 T tp 8 15 base gate T ng kv 1 2 8 T tq 8 15 base gate F gate T kv 1 2 8 T tp 8 15 F
gate T ng kv 1 2 8 T tq 8 15 base gate T ng fv 2 4 6 T tp 8 15 base gate T fv 2 4 6 T tq 8 15 base gate F gate T fv 2
4 6 T tq 8 15 F gate T ng fv 2 4 6 T tp 8 15 base gate T ng fv 2 4 6 T tq 8 17 base gate T fv 2 4 6 T tp 8 17 base
gate F gate T fv 2 4 6 T tp 8 17 F gate T ng fv 2 4 6 T tq 8 17 base gate T ng fv 2 4 6 T tp 8 17 base gate T fv 2 4 6
T tq 8 17 base gate F gate T fv 2 4 6 T tq 8 17 F gate T ng fv 2 4 6 T tp 8 17 base gate T ng fv 3 0 3 T tp 8 16 base
gate T fv 3 0 3 T tq 8 16 base gate F gate T fv 3 0 3 T tq 8 16 F gate T ng fv 3 0 3 T tp 8 16 base gate T fv 4 1 4 T
tq 8 15 base gate T ng fv 4 1 4 T tp 8 15 base gate F gate T fv 4 1 4 T tq 8 15 F gate T ng fv 4 1 4 T tp 8 15 base
gate T ng fv 4 3 4 T tq 8 16 base gate T fv 4 3 4 T tp 8 16 base gate F gate T fv 4 3 4 T tp 8 16 F gate T ng fv 4 3 4
T tq 8 16 base gate T ng fv 4 3 4 T tq 8 19 base gate T fv 4 3 4 T tp 8 19 base gate F gate T fv 4 3 4 T tp 8 19 F
gate T ng fv 4 3 4 T tq 8 19 base tq 8 23 base tp 8 23 base tq 8 24 base gate T ng fv 1 2 5 T tp 9 19 base gate T fv 1
2 5 T tq 9 19 base gate F gate T fv 1 2 5 T tq 9 19 F gate T ng fv 1 2 5 T tp 9 19 base tp 9 16 base tq 9 16 base gate
F gate T fv 2 4 6 T tp 9 15 F gate T ng fv 2 4 6 T tq 9 15 base gate T fv 3 3 5 T tq 9 15 base gate T ng fv 3 3 5 T tp
9 15 base gate F gate T fv 3 3 5 T tq 9 15 F gate T ng fv 3 3 5 T tp 9 15 base tp 10 15 base tp 10 16 base tp 10 19
base tp 10 20 base tq 10 16 base tp 11 15 base tq 11 17 base tq 11 20 base gate T ng fv 1 2 6 T tp 11 19 base gate T
fv 1 2 6 T tq 11 19 base gate F gate T fv 1 2 6 T tq 11 19 F gate T ng fv 1 2 6 T tp 11 19 base tq 11 16 base tq 11 15
base gate F gate T kv 5 15 20 T tp 11 19 F gate T ng kv 5 15 20 T tq 11 19 base tq 12 16 base gate T fv 1 5 6 T tq 12
19 base gate T ng fv 1 5 6 T tp 12 19 base gate F gate T fv 1 5 6 T tq 12 19 F gate T ng fv 1 5 6 T tp 12 19 base gate
T fv 2 1 6 T tp 12 20 base fv 2 1 6 base tp 12 20 base gate F gate T fv 2 1 6 T tp 12 20 F gate T ng fv 2 1 6 T tq 12
20 base gate T ng fv 2 4 6 T tp 12 15 base gate T fv 2 4 6 T tq 12 15 base gate F gate T fv 2 4 6 T tq 12 15 F gate T
ng fv 2 4 6 T tp 12 15 base tq 12 20 base gate T kv 5 15 20 T tp 12 19 base gate T ng kv 5 15 20 T tq 12 19 base gate
F gate T kv 5 15 20 T tp 12 19 F gate T ng kv 5 15 20 T tq 12 19 base tq 13 15 base tp 13 16 base tq 13 20 base tp 13
14 base tp 13 15 base tq 13 17 base tq 13 16 base tp 13 19 base tp 13 20 base gate T ng fv 1 2 6 T tp 13 19 base gate
T fv 1 2 6 T tq 13 19 base gate F gate T fv 1 2 6 T tq 13 19 F gate T ng fv 1 2 6 T tp 13 19 base gate T fv 1 5 6 T tq
13 18 base gate T ng fv 1 5 6 T tp 13 18 base gate F gate T fv 1 5 6 T tq 13 18 F gate T ng fv 1 5 6 T tp 13 18 base
gate T fv 1 5 6 T tp 13 18 base gate T ng fv 1 5 6 T tq 13 18 base gate F gate T fv 1 5 6 T tp 13 18 F gate T ng fv 1
5 6 T tq 13 18 base tp 13 17 base gate T ng fv 2 4 6 T tp 13 15 base gate T fv 2 4 6 T tq 13 15 base gate F gate T fv
2 4 6 T tq 13 15 F gate T ng fv 2 4 6 T tp 13 15 base tp 5 13 base tq 13 19 base gate T fv 4 0 3 T tq 13 15 base gate
T ng fv 4 0 3 T tp 13 15 base gate F gate T fv 4 0 3 T tq 13 15 F gate T ng fv 4 0 3 T tp 13 15 base gate T ng fv 3 3
5 T tq 13 17 base gate T fv 3 3 5 T tp 13 17 base gate F gate T fv 3 3 5 T tp 13 17 F gate T ng fv 3 3 5 T tq 13 17
base gate T ng fv 3 3 5 T tp 13 20 base gate T fv 3 3 5 T tq 13 20 base gate F gate T fv 3 3 5 T tq 13 20 F gate T ng
fv 3 3 5 T tp 13 20 base tq 13 23 base tp 13 23 base tq 14 16 base tq 14 17 base gate T ng fv 0 4 6 T tq 14 17 base
gate T fv 0 4 6 T tp 14 17 base gate F gate T fv 0 4 6 T tp 14 17 F gate T ng fv 0 4 6 T tq 14 17 base gate T fv 0 3 6
T tq 14 19 base gate T ng fv 0 3 6 T tp 14 19 base gate F gate T fv 0 3 6 T tq 14 19 F gate T ng fv 0 3 6 T tp 14 19
base gate T fv 1 2 6 T tp 13 14 base gate T ng fv 1 2 6 T tq 13 14 base gate F gate T fv 1 2 6 T tp 13 14 F gate T ng
fv 1 2 6 T tq 13 14 base gate T ng fv 1 2 5 T tq 14 19 base gate T fv 1 2 5 T tp 14 19 base gate F gate T fv 1 2 5 T
tp 14 19 F gate T ng fv 1 2 5 T tq 14 19 base gate T ng fv 1 2 6 T tq 14 20 base gate T fv 1 2 6 T tp 14 20 base gate
F gate T fv 1 2 6 T tp 14 20 F gate T ng fv 1 2 6 T tq 14 20 base gate F gate T kv 3 6 19 T tq 0 14 F gate T ng kv 3 6
19 T tp 0 14 base tp 14 16 base gate T ng fv 2 4 6 T tp 14 15 base gate T fv 2 4 6 T tq 14 15 base gate F gate T fv 2
4 6 T tq 14 15 F gate T ng fv 2 4 6 T tp 14 15 base gate T kv 3 8 14 T tq 1 14 base gate T ng kv 3 8 14 T tp 1 14 base
gate F gate T kv 3 8 14 T tq 1 14 F gate T ng kv 3 8 14 T tp 1 14 base gate T ng kv 3 8 14 T tq 5 14 base gate T kv 3
8 14 T tp 5 14 base gate F gate T kv 3 8 14 T tp 5 14 F gate T ng kv 3 8 14 T tq 5 14 base gate T fv 5 0 2 T tq 14 17
base gate T ng fv 5 0 2 T tp 14 17 base gate F gate T fv 5 0 2 T tq 14 17 F gate T ng fv 5 0 2 T tp 14 17 base tq 14
23 base tp 14 23 base tq 15 17 base tp 15 17 base gate T ng fv 0 3 4 T tq 2 15 base gate T fv 0 3 4 T tp 2 15"

/-- Names, chunk 3. -/
noncomputable def namesCore3 : List W := prefix_terms% W V "
base gate F gate T fv 0 3 4 T tp 2 15 F gate T ng fv 0 3 4 T tq 2 15 base gate T ng fv 0 3 4 T tp 8 15 base gate F
gate T fv 0 3 4 T tq 8 15 F gate T ng fv 0 3 4 T tp 8 15 base gate T fv 0 3 4 T tq 15 16 base gate T ng fv 0 3 4 T tp
15 16 base gate F gate T fv 0 3 4 T tq 15 16 F gate T ng fv 0 3 4 T tp 15 16 base gate T fv 0 3 4 T tp 15 16 base gate
T ng fv 0 3 4 T tq 15 16 base gate F gate T fv 0 3 4 T tp 15 16 F gate T ng fv 0 3 4 T tq 15 16 base gate T fv 0 3 5 T
tq 15 19 base gate T ng fv 0 3 5 T tp 15 19 base gate F gate T fv 0 3 5 T tq 15 19 F gate T ng fv 0 3 5 T tp 15 19
base gate T ng fv 1 2 6 T tq 15 19 base gate F gate T fv 1 2 6 T tp 15 19 F gate T ng fv 1 2 6 T tq 15 19 base gate T
ng fv 1 2 6 T tp 15 19 base gate T fv 1 2 6 T tq 15 19 base gate F gate T fv 1 2 6 T tq 15 19 F gate T ng fv 1 2 6 T
tp 15 19 base gate T ng lv 0 1 5 4 6 T tp 15 16 base gate T lv 0 1 5 4 6 T tq 15 16 base gate F gate T lv 0 1 5 4 6 T
tq 15 16 F gate T ng lv 0 1 5 4 6 T tp 15 16 base gate T kv 1 2 8 T tp 15 16 base gate T ng kv 1 2 8 T tq 15 16 base
gate F gate T kv 1 2 8 T tp 15 16 F gate T ng kv 1 2 8 T tq 15 16 base gate T kv 1 2 8 T tq 15 19 base gate F gate T
kv 1 2 8 T tq 15 19 F gate T ng kv 1 2 8 T tp 15 19 base gate T kv 1 2 8 T tp 15 19 base gate T ng kv 1 2 8 T tq 15 19
base gate F gate T kv 1 2 8 T tp 15 19 F gate T ng kv 1 2 8 T tq 15 19 base gate T ng fv 2 4 6 T tp 15 16 base gate T
fv 2 4 6 T tq 15 16 base gate F gate T fv 2 4 6 T tq 15 16 F gate T ng fv 2 4 6 T tp 15 16 base gate T ng fv 2 4 6 T
tp 15 18 base gate T fv 2 4 6 T tq 15 18 base gate F gate T fv 2 4 6 T tq 15 18 F gate T ng fv 2 4 6 T tp 15 18 base
gate T ng fv 5 0 2 T tp 15 19 base gate T fv 5 0 2 T tq 15 19 base gate F gate T fv 5 0 2 T tq 15 19 F gate T ng fv 5
0 2 T tp 15 19 base gate F gate T fv 5 0 2 T tp 15 17 F gate T ng fv 5 0 2 T tq 15 17 base gate T kv 2 2 13 T tp 15 16
base gate F gate T kv 2 2 13 T tp 15 16 F gate T ng kv 2 2 13 T tq 15 16 base gate T ng kv 2 2 13 T tp 15 16 base gate
T kv 2 2 13 T tq 15 16 base gate F gate T kv 2 2 13 T tq 15 16 F gate T ng kv 2 2 13 T tp 15 16 base gate T ng fv 3 0
3 T tq 15 16 base gate T fv 3 0 3 T tp 15 16 base gate F gate T fv 3 0 3 T tp 15 16 F gate T ng fv 3 0 3 T tq 15 16
base gate F gate T fv 1 2 5 T tp 7 15 F gate T ng fv 1 2 5 T tq 7 15 base gate T fv 4 3 4 T tq 2 15 base gate T ng fv
4 3 4 T tp 2 15 base gate F gate T fv 4 3 4 T tq 2 15 F gate T ng fv 4 3 4 T tp 2 15 base gate T fv 4 0 3 T tq 15 16
base gate T ng fv 4 0 3 T tp 15 16 base gate F gate T fv 4 0 3 T tq 15 16 F gate T ng fv 4 0 3 T tp 15 16 base gate T
fv 4 0 3 T tq 15 18 base gate T ng fv 4 0 3 T tp 15 18 base gate F gate T fv 4 0 3 T tq 15 18 F gate T ng fv 4 0 3 T
tp 15 18 base gate T mv 4 10 15 T tq 15 16 base gate T ng mv 4 10 15 T tp 15 16 base gate F gate T mv 4 10 15 T tq 15
16 F gate T ng mv 4 10 15 T tp 15 16 base gate T fv 4 3 4 T tp 7 15 base gate T ng fv 4 3 4 T tq 7 15 base gate F gate
T fv 4 3 4 T tp 7 15 F gate T ng fv 4 3 4 T tq 7 15 base gate T fv 4 1 4 T tq 15 19 base gate T ng fv 4 1 4 T tp 15 19
base gate F gate T fv 4 1 4 T tq 15 19 F gate T ng fv 4 1 4 T tp 15 19 base gate T ng lv 2 3 4 5 6 T tq 15 19 base
gate T lv 2 3 4 5 6 T tp 15 19 base gate F gate T lv 2 3 4 5 6 T tp 15 19 F gate T ng lv 2 3 4 5 6 T tq 15 19 base
gate T ng fv 4 3 4 T tp 15 18 base gate T fv 4 3 4 T tq 15 18 base gate F gate T fv 4 3 4 T tq 15 18 F gate T ng fv 4
3 4 T tp 15 18 base tq 15 22 base tp 15 22 base tq 15 23 base tp 15 23 base tp 7 16 base tp 16 19 base tq 16 20 base
tp 16 20 base tq 16 17 base gate T ng fv 0 3 4 T tp 16 19 base gate F gate T fv 0 3 4 T tq 16 19 F gate T ng fv 0 3 4
T tp 16 19 base gate T fv 0 3 4 T tp 16 19 base gate T ng fv 0 3 4 T tq 16 19 base tq 16 19 base gate F gate T fv 0 3
4 T tp 16 19 F gate T ng fv 0 3 4 T tq 16 19 base gate T fv 0 3 5 T tq 16 17 base gate T ng fv 0 3 5 T tp 16 17 base
gate F gate T fv 0 3 5 T tq 16 17 F gate T ng fv 0 3 5 T tp 16 17 base tp 16 17 base gate T ng fv 1 2 5 T tq 16 19
base gate T fv 1 2 5 T tp 16 19 base gate F gate T fv 1 2 5 T tp 16 19 F gate T ng fv 1 2 5 T tq 16 19 base gate T fv
3 3 5 T tp 2 16 base gate T ng fv 3 3 5 T tq 2 16 base gate F gate T fv 3 3 5 T tp 2 16 F gate T ng fv 3 3 5 T tq 2 16
base tp 16 22 base tq 16 22 base tp 16 23 base tq 16 23 base tq 16 24 base gate F gate T fv 2 1 4 T tq 17 19 F gate T
ng fv 2 1 4 T tp 17 19 base tq 17 22 base gate T ng fv 0 4 5 T tq 15 18 base gate T fv 0 4 5 T tp 15 18 base gate F
gate T fv 0 4 5 T tp 15 18 F gate T ng fv 0 4 5 T tq 15 18 base tq 18 19 base gate T ng fv 0 4 5 T tp 16 18 base gate
T fv 0 4 5 T tq 16 18 base gate F gate T fv 0 4 5 T tq 16 18 F gate T ng fv 0 4 5 T tp 16 18 base gate F gate T fv 1 2
5 T tq 18 20 F gate T ng fv 1 2 5 T tp 18 20 base tp 18 19 base tq 18 22 base tp 18 22 base tq 18 23 base tq 18 24
base tp 5 19 base gate F gate T fv 5 0 2 T tp 17 19 F gate T ng fv 5 0 2 T tq 17 19 base tq 19 21 base tp 19 22 base
tq 19 22 base tq 19 23 base tp 19 23 base tq 19 24 base gate T fv 1 5 6 T tp 13 20 base gate T ng fv 1 5 6 T tq 13 20
base gate F gate T fv 1 5 6 T tp 13 20 F gate T ng fv 1 5 6 T tq 13 20 base gate F gate T kv 2 2 13 T tp 15 20 F gate
T ng kv 2 2 13 T tq 15 20 base tp 20 23 base gate T fv 3 3 5 T tq 15 22 base gate T ng fv 3 3 5 T tp 15 22 base gate F
gate T fv 3 3 5 T tq 15 22 F gate T ng fv 3 3 5 T tp 15 22 base gate T fv 1 5 6 T tp 18 23 base gate T ng fv 1 5 6 T
tq 18 23 base gate F gate T fv 1 5 6 T tp 18 23 F gate T ng fv 1 5 6 T tq 18 23 base gate T ng fv 4 1 3 T tq 16 23
base gate T fv 4 1 3 T tp 16 23 base gate F gate T fv 4 1 3 T tp 16 23 F gate T ng fv 4 1 3 T tq 16 23 base gate T ng
fv 2 4 6 T tq 15 24 base gate T fv 2 4 6 T tp 15 24 base gate F gate T fv 2 4 6 T tp 15 24 F gate T ng fv 2 4 6 T tq
15 24 base gate T tq 0 1 T tq 1 15 base gate T tp 0 1 T tp 1 15 base gate F gate T tp 0 1 T tp 1 15 F gate T tq 0 1 T
tq 1 15 base ng kv 0 1 15 base gate T tp 0 16 T tq 1 8 base gate F gate T tp 0 16 T tq 1 8 F gate T tp 1 8 T tq 0 16
base gate T tq 0 19 T tq 1 15 base gate T tp 0 19 T tp 1 15 base gate F gate T tp 0 19 T tp 1 15 F gate T tq 0 19 T tq
1 15 base gate T tp 1 15 T tq 0 19 base gate T tp 0 19 T tq 1 15 base gate F gate T tp 0 19 T tq 1 15 F gate T tp 1 15
T tq 0 19 base gate F gate T tp 0 15 T tq 1 19 F gate T tp 1 19 T tq 0 15 base ng kv 0 15 19 ka 0 15 2 T ka 0 15 2 F
base ng kv 1 0 2 base ng kv 1 0 8 base kv 1 0 16 base ng kv 1 0 16 base gate T tq 0 2 T tq 2 16 base gate T tp 0 2 T
tp 2 16 base gate F gate T tp 0 2 T tp 2 16 F gate T tq 0 2 T tq 2 16 base ng kv 1 2 16 base kv 1 2 16 base ng kv 1 2
18 base kv 1 6 13 base kv 1 7 16 base gate T tp 0 16 T tp 2 8 base gate F gate T tp 0 16 T tp 2 8 F gate T tq 0 16 T
tq 2 8 base kv 1 11 16 base gate T tp 0 16 T tq 0 8 base gate F gate T tp 0 8 T tq 0 16 F gate T tp 0 16 T tq 0 8 base
gate T tp 8 16 T tq 0 1 base gate T tp 0 1 T tq 8 16 base gate F gate T tp 0 1 T tq 8 16 F gate T tp 8 16 T tq 0 1
base ng kv 1 1 16 base gate T tq 0 2 T tq 8 16 base gate T tp 0 2 T tp 8 16 base gate F gate T tp 0 2 T tp 8 16 F gate
T tq 0 2 T tq 8 16 base kv 1 7 15 base gate T tq 0 8 T tq 8 16 base gate T tp 0 8 T tp 8 16 base gate F gate T tp 0 8
T tp 8 16 F gate T tq 0 8 T tq 8 16 base kv 1 8 16 base gate T tq 0 11 T tq 8 16 base gate T tp 0 11 T tp 8 16 base
gate F gate T tp 0 11 T tp 8 16 F gate T tq 0 11 T tq 8 16 base gate T tp 0 16 T tp 8 11 base gate F gate T tp 0 16 T
tp 8 11 F gate T tq 0 16 T tq 8 11 base gate T tq 0 13 T tq 8 16 base gate T tp 0 13 T tp 8 16 base gate F gate T tp 0
13 T tp 8 16 F gate T tq 0 13 T tq 8 16 base gate T tp 0 16 T tp 8 13 base gate F gate T tp 0 16 T tp 8 13 F gate T tq
0 16 T tq 8 13 base kv 1 13 16 base kv 1 14 16 base gate T tq 1 3 T tq 2 15 base gate T tp 1 3 T tp 2 15"

/-- Names, chunk 4. -/
noncomputable def namesCore4 : List W := prefix_terms% W V "
base gate F gate T tp 1 3 T tp 2 15 F gate T tq 1 3 T tq 2 15 base gate T tp 3 18 T tq 2 15 base gate T tp 2 15 T tq 3
18 base gate F gate T tp 2 15 T tq 3 18 F gate T tp 3 18 T tq 2 15 base gate T tp 2 7 T tq 7 15 base gate F gate T tp
2 7 T tq 7 15 F gate T tp 7 15 T tq 2 7 base gate T tp 1 15 T tp 2 3 base gate F gate T tp 1 15 T tp 2 3 F gate T tq 1
15 T tq 2 3 base gate T tp 1 15 T tp 2 14 base gate F gate T tp 1 15 T tp 2 14 F gate T tq 1 15 T tq 2 14 base gate T
tp 2 15 T tq 2 11 base gate T tp 2 11 T tq 2 15 base gate F gate T tp 2 11 T tq 2 15 F gate T tp 2 15 T tq 2 11 base
gate F tp 2 15 F tq 2 15 base gate T tp 2 3 T tq 15 18 base gate F gate T tp 2 3 T tq 15 18 F gate T tp 15 18 T tq 2 3
base kv 1 15 16 base gate T tq 2 15 T tq 15 19 base gate T tp 2 15 T tp 15 19 base gate F gate T tp 2 15 T tp 15 19 F
gate T tq 2 15 T tq 15 19 base gate T tp 15 19 T tq 2 15 base gate T tp 2 15 T tq 15 19 base gate F gate T tp 2 15 T
tq 15 19 F gate T tp 15 19 T tq 2 15 base kv 1 0 18 base kv 1 7 8 base gate T tp 7 8 T tq 7 15 base gate F gate T tp 7
8 T tq 7 15 F gate T tp 7 15 T tq 7 8 base gate T tp 7 8 T tq 7 16 base gate F gate T tp 7 8 T tq 7 16 F gate T tp 7
16 T tq 7 8 base gate T tp 8 15 T tq 7 13 base gate T tp 7 13 T tq 8 15 base gate F gate T tp 7 13 T tq 8 15 F gate T
tp 8 15 T tq 7 13 base gate T tp 8 13 T tq 7 15 base gate F gate T tp 7 15 T tq 8 13 F gate T tp 8 13 T tq 7 15 base
kv 1 13 15 base ng kv 1 2 7 base gate T tp 8 15 T tq 6 8 base gate T tp 6 8 T tq 8 15 base gate F gate T tp 6 8 T tq 8
15 F gate T tp 8 15 T tq 6 8 base kv 1 6 8 base gate T tq 6 8 T tq 13 15 base gate F gate T tp 6 8 T tp 13 15 F gate T
tq 6 8 T tq 13 15 base gate T tq 6 15 T tq 8 13 base gate T tp 6 15 T tp 8 13 base gate F gate T tp 6 15 T tp 8 13 F
gate T tq 6 15 T tq 8 13 base gate T tp 6 15 T tq 8 15 base gate T tp 8 15 T tq 6 15 base gate F gate T tp 6 15 T tq 8
15 F gate T tp 8 15 T tq 6 15 base kv 1 6 15 base gate T tq 6 15 T tq 8 19 base gate T tp 6 15 T tp 8 19 base gate F
gate T tp 6 15 T tp 8 19 F gate T tq 6 15 T tq 8 19 base gate T tp 6 15 T tq 8 19 base gate T tp 8 19 T tq 6 15 base
gate F gate T tp 6 15 T tq 8 19 F gate T tp 8 19 T tq 6 15 base gate T tp 8 15 T tq 8 13 base gate T tp 8 13 T tq 8 15
base gate F gate T tp 8 13 T tq 8 15 F gate T tp 8 15 T tq 8 13 base ng kv 1 8 13 base gate T tp 8 14 T tp 15 16 base
gate F gate T tp 8 14 T tp 15 16 F gate T tq 8 14 T tq 15 16 base gate T tq 8 16 T tq 14 15 base gate T tp 8 16 T tp
14 15 base gate F gate T tp 8 16 T tp 14 15 F gate T tq 8 16 T tq 14 15 base gate T tq 8 15 T tq 15 16 base gate T tp
8 15 T tp 15 16 base gate F gate T tp 8 15 T tp 15 16 F gate T tq 8 15 T tq 15 16 base gate T tp 15 16 T tq 8 15 base
gate T tp 8 15 T tq 15 16 base gate F gate T tp 8 15 T tq 15 16 F gate T tp 15 16 T tq 8 15 base ng kv 1 0 9 base kv 1
6 7 base ng kv 1 0 7 base ng kv 1 7 9 base ng kv 1 7 16 base kv 1 7 9 base kv 1 9 13 base kv 1 4 16 base kv 1 16 18
base kv 1 9 16 ka 1 0 3 F z0 1 7 rh 1 7 9 T z0 1 13 ka 1 13 4 T ka 1 13 4 F z0 1 16 ka 1 16 3 F ka 1 16 4 T ka 1 16 4
F ka 1 18 2 F base ng kv 2 2 15 base ng kv 2 3 15 base gate T tq 1 14 T tq 2 15 base gate T tp 1 14 T tp 2 15 base
gate F gate T tp 1 14 T tp 2 15 F gate T tq 1 14 T tq 2 15 base ng kv 2 14 15 base gate T tp 2 4 T tp 4 15 base gate F
gate T tp 2 4 T tp 4 15 F gate T tq 2 4 T tq 4 15 base ng kv 2 4 15 base gate T tp 13 16 T tq 4 15 base gate T tp 4 15
T tq 13 16 base gate F gate T tp 4 15 T tq 13 16 F gate T tp 13 16 T tq 4 15 base gate T tq 4 16 T tq 13 15 base gate
T tp 4 16 T tp 13 15 base gate F gate T tp 4 16 T tp 13 15 F gate T tq 4 16 T tq 13 15 base gate T tp 13 19 T tq 4 20
base gate T tp 4 20 T tq 13 19 base gate F gate T tp 4 20 T tq 13 19 F gate T tp 13 19 T tq 4 20 base gate T tp 16 19
T tq 11 15 base gate T tp 11 15 T tq 16 19 base gate F gate T tp 11 15 T tq 16 19 F gate T tp 16 19 T tq 11 15 z0 2 15
ka 2 15 1 T ka 2 15 4 F base gate T tq 6 19 T tq 8 15 base gate T tp 6 19 T tp 8 15 base gate F gate T tp 6 19 T tp 8
15 F gate T tq 6 19 T tq 8 15 base gate T tp 8 15 T tq 6 19 base gate T tp 6 19 T tq 8 15 base gate F gate T tp 6 19 T
tq 8 15 F gate T tp 8 15 T tq 6 19 base ng kv 3 15 19 base kv 3 15 19 base gate T tp 6 16 T tp 10 20 base gate F gate
T tp 6 16 T tp 10 20 F gate T tq 6 16 T tq 10 20 base gate T tq 6 20 T tq 10 16 base gate T tp 6 20 T tp 10 16 base
gate F gate T tp 6 20 T tp 10 16 F gate T tq 6 20 T tq 10 16 base gate T tq 8 14 T tq 13 19 base gate T tp 8 14 T tp
13 19 base gate F gate T tp 8 14 T tp 13 19 F gate T tq 8 14 T tq 13 19 base gate T tp 13 19 T tq 8 14 base gate T tp
8 14 T tq 13 19 base gate F gate T tp 8 14 T tq 13 19 F gate T tp 13 19 T tq 8 14 base ng kv 3 13 14 base gate F gate
T tp 8 13 T tq 14 19 F gate T tp 14 19 T tq 8 13 base gate T tq 10 14 T tq 13 19 base gate T tp 10 14 T tp 13 19 base
gate F gate T tp 10 14 T tp 13 19 F gate T tq 10 14 T tq 13 19 base gate T tp 13 19 T tq 10 14 base gate T tp 10 14 T
tq 13 19 base gate F gate T tp 10 14 T tq 13 19 F gate T tp 13 19 T tq 10 14 base gate F gate T tp 10 13 T tq 14 19 F
gate T tp 14 19 T tq 10 13 base gate T tp 13 14 T tq 14 19 base gate F gate T tp 13 14 T tq 14 19 F gate T tp 14 19 T
tq 13 14 base gate F gate T tp 14 19 T tp 15 19 F gate T tq 14 19 T tq 15 19 base gate F gate T tp 14 19 T tq 15 19 F
gate T tp 15 19 T tq 14 19 base kv 4 8 19 base kv 4 10 19 base gate T tp 13 14 T tq 13 19 base gate T tp 13 19 T tq 13
14 base gate F gate T tp 13 14 T tq 13 19 F gate T tp 13 19 T tq 13 14 base kv 4 13 19 base kv 4 14 19 base gate T tp
0 13 T tq 19 20 base gate F gate T tp 0 13 T tq 19 20 F gate T tp 19 20 T tq 0 13 base gate T tp 0 20 T tq 13 19 base
gate T tp 13 19 T tq 0 20 base gate F gate T tp 0 20 T tq 13 19 F gate T tp 13 19 T tq 0 20 base kv 4 0 19 base gate T
tp 3 13 T tq 19 20 base gate F gate T tp 3 13 T tq 19 20 F gate T tp 19 20 T tq 3 13 base gate T tp 3 20 T tq 13 19
base gate T tp 13 19 T tq 3 20 base gate F gate T tp 3 20 T tq 13 19 F gate T tp 13 19 T tq 3 20 base kv 4 3 19 base
gate T tp 4 13 T tq 19 20 base gate F gate T tp 4 13 T tq 19 20 F gate T tp 19 20 T tq 4 13 base kv 4 4 19 base gate T
tp 5 13 T tq 19 20 base gate F gate T tp 5 13 T tq 19 20 F gate T tp 19 20 T tq 5 13 base gate T tp 5 20 T tq 13 19
base gate T tp 13 19 T tq 5 20 base gate F gate T tp 5 20 T tq 13 19 F gate T tp 13 19 T tq 5 20 base kv 4 5 19 base
gate T tq 13 20 T tq 19 20 base gate T tp 13 20 T tp 19 20 base gate F gate T tp 13 20 T tp 19 20 F gate T tq 13 20 T
tq 19 20 base kv 4 12 19 z0 4 19 ka 4 19 1 T ka 4 19 2 F base ng kv 5 0 15 base kv 5 0 15 base kv 5 1 15 base gate T
tp 1 15 T tp 16 19 base gate F gate T tp 1 15 T tp 16 19 F gate T tq 1 15 T tq 16 19 base gate T tq 1 16 T tq 15 19
base gate T tp 1 16 T tp 15 19 base gate F gate T tp 1 16 T tp 15 19 F gate T tq 1 16 T tq 15 19 base ng kv 5 1 19
base ng kv 5 2 15 base kv 5 4 13 base kv 5 4 15 base gate T tq 6 15 T tq 15 16 base gate T tp 6 15 T tp 15 16 base
gate F gate T tp 6 15 T tp 15 16 F gate T tq 6 15 T tq 15 16 base kv 5 6 15 base ng kv 5 8 15 base kv 5 8 15"

/-- Names, chunk 5. -/
noncomputable def namesCore5 : List W := prefix_terms% W V "
base ng kv 5 8 16 base gate T tq 9 15 T tq 15 16 base gate T tp 9 15 T tp 15 16 base gate F gate T tp 9 15 T tp 15 16
F gate T tq 9 15 T tq 15 16 base kv 5 9 15 base gate T tq 10 15 T tq 15 16 base gate T tp 10 15 T tp 15 16 base gate F
gate T tp 10 15 T tp 15 16 F gate T tq 10 15 T tq 15 16 base kv 5 10 15 base gate T tq 11 16 T tq 15 19 base gate T tp
11 16 T tp 15 19 base gate F gate T tp 11 16 T tp 15 19 F gate T tq 11 16 T tq 15 19 base kv 5 11 19 base gate T tp 15
16 T tq 14 16 base gate F gate T tp 14 16 T tq 15 16 F gate T tp 15 16 T tq 14 16 base ng kv 5 14 16 base gate F tp 15
16 F tq 15 16 base ng kv 5 15 16 base ng kv 5 15 18 base ng kv 5 15 19 base gate T tp 15 16 T tq 15 20 base gate T tp
15 20 T tq 15 16 base gate F gate T tp 15 16 T tq 15 20 F gate T tp 15 20 T tq 15 16 base gate T tq 15 16 T tq 16 19
base gate T tp 15 16 T tp 16 19 base gate F gate T tp 15 16 T tp 16 19 F gate T tq 15 16 T tq 16 19 base gate T tq 15
17 T tq 15 19 base gate T tp 15 17 T tp 15 19 base gate F gate T tp 15 17 T tp 15 19 F gate T tq 15 17 T tq 15 19 base
gate T tp 15 17 T tp 16 17 base gate F gate T tp 15 17 T tp 16 17 F gate T tq 15 17 T tq 16 17 base gate T tp 15 17 T
tp 17 19 base gate F gate T tp 15 17 T tp 17 19 F gate T tq 15 17 T tq 17 19 base ng kv 5 17 19 base gate T tp 16 18 T
tq 15 18 base gate F gate T tp 15 18 T tq 16 18 F gate T tp 16 18 T tq 15 18 base gate T tq 15 18 T tq 18 19 base gate
T tp 15 18 T tp 18 19 base gate F gate T tp 15 18 T tp 18 19 F gate T tq 15 18 T tq 18 19 base gate T tp 18 19 T tq 15
18 base gate F gate T tp 15 18 T tq 18 19 F gate T tp 18 19 T tq 15 18 base ng kv 5 18 19 base kv 5 18 19 base kv 5 0
1 base gate T tq 0 15 T tq 15 19 base gate T tp 0 15 T tp 15 19 base gate F gate T tp 0 15 T tp 15 19 F gate T tq 0 15
T tq 15 19 base gate T tq 1 15 T tq 15 19 base gate T tp 1 15 T tp 15 19 base gate F gate T tp 1 15 T tp 15 19 F gate
T tq 1 15 T tq 15 19 base kv 5 2 15 base kv 5 2 19 base gate T tq 4 15 T tq 15 19 base gate T tp 4 15 T tp 15 19 base
gate F gate T tp 4 15 T tp 15 19 F gate T tq 4 15 T tq 15 19 base gate T tq 5 15 T tq 15 19 base gate T tp 5 15 T tp
15 19 base gate F gate T tp 5 15 T tp 15 19 F gate T tq 5 15 T tq 15 19 base kv 5 5 15 base kv 5 6 10 base gate T tq 6
15 T tq 15 19 base gate T tp 6 15 T tp 15 19 base gate F gate T tp 6 15 T tp 15 19 F gate T tq 6 15 T tq 15 19 base
gate T tq 10 15 T tq 15 19 base gate T tp 10 15 T tp 15 19 base gate F gate T tp 10 15 T tp 15 19 F gate T tq 10 15 T
tq 15 19 base gate T tp 15 19 T tq 11 15 base gate T tp 11 15 T tq 15 19 base gate F gate T tp 11 15 T tq 15 19 F gate
T tp 15 19 T tq 11 15 base ng kv 5 11 15 base ng kv 5 14 19 base kv 5 14 19 base ng kv 5 15 17 base gate F tp 15 19 F
tq 15 19 base gate T tq 15 19 T tq 15 20 base gate T tp 15 19 T tp 15 20 base gate F gate T tp 15 19 T tp 15 20 F gate
T tq 15 19 T tq 15 20 base gate T tq 8 16 T tq 16 17 base gate T tp 8 16 T tp 16 17 base gate F gate T tp 8 16 T tp 16
17 F gate T tq 8 16 T tq 16 17 base kv 5 1 17 base gate T tp 2 19 T tq 17 19 base gate T tp 17 19 T tq 2 19 base gate
F gate T tp 2 19 T tq 17 19 F gate T tp 17 19 T tq 2 19 base gate T tp 18 19 T tq 0 18 base gate F gate T tp 0 18 T tq
18 19 F gate T tp 18 19 T tq 0 18 base ng kv 5 0 18 base ng kv 5 2 19 base ng kv 5 13 20 base kv 5 0 6 base ng kv 5 2
17 base ng kv 5 5 6 base kv 5 5 13 base ng kv 5 5 9 base ng kv 5 9 19 base kv 5 9 17 base ng kv 5 11 17 base ng kv 5
14 17 base kv 5 16 17 base ng kv 5 5 17 base ng kv 5 17 18 base ng kv 5 5 19 ka 5 0 3 F z0 5 15 rh 5 15 0 T rh 5 15 2
F rh 5 15 8 T ka 5 15 0 T ka 5 15 0 F ka 5 15 2 T ka 5 15 3 F z0 5 17 base kv 5 5 17 rh 5 17 5 T z0 5 19 rh 5 19 14 F
ka 5 19 0 T ka 5 19 0 F ka 5 19 1 T ka 5 19 1 F base gate F kv 1 7 9 F ng kv 1 7 9 wgate T base gate F kv 1 7 9 F ng
kv 1 7 9 T rh 1 7 9 T qv 1 39 8 13 T qv 1 39 13 15 T qv 1 39 6 13 T wgate F base kv 1 6 7 F wgate T base gate F kv 1 6
7 F ng kv 1 6 7 T rh 1 7 6 F wgate F base kv 1 7 8 F wgate T base gate F kv 1 7 8 F ng kv 1 7 8 T rh 1 7 8 T wgate F
base kv 1 7 9 F wgate T base gate F kv 1 7 9 F ng kv 1 7 9 T rh 1 7 9 T wgate F base tq 0 7 F wgate T base gate F tp 0
7 F tq 0 7 T ka 1 7 0 T wgate F base tp 2 7 F wgate T base gate F tp 2 7 F tq 2 7 T ka 1 7 2 T wgate F base tp 7 8 F
wgate T base gate F tp 7 8 F tq 7 8 T ka 1 7 3 F wgate F base tp 7 23 F wgate T base gate F tp 7 23 F tq 7 23 T ka 1 7
4 F wgate F base tq 7 15 F wgate T base gate F tp 7 15 F tq 7 15 T ka 1 7 5 F wgate F wgate F base kv 1 7 9 F wgate T
base gate F kv 1 7 9 F ng kv 1 7 9 T rh 1 7 9 T T qv 1 39 13 16 F qv 1 39 13 16 F wgate F wgate F wgate F base kv 1 7
9 F wgate T base gate F kv 1 7 9 F ng kv 1 7 9 T rh 1 7 9 T T qv 1 39 13 16 F F wgate F wgate F base ng kv 1 7 9 F
wgate T base gate F kv 1 7 9 F ng kv 1 7 9 T rh 1 7 9 F T qv 1 39 13 16 T wgate F wgate F base kv 1 7 8 F wgate T base
gate F kv 1 7 8 F ng kv 1 7 8 T rh 1 7 8 T T qv 1 39 8 13 T wgate F wgate F wgate F base kv 1 7 8 F wgate T base gate
F kv 1 7 8 F ng kv 1 7 8 T rh 1 7 8 T T qv 1 39 8 13 T F wgate F wgate F base ng kv 1 7 8 F wgate T base gate F kv 1 7
8 F ng kv 1 7 8 T rh 1 7 8 F T qv 1 39 8 13 F wgate F wgate F base kv 1 7 8 F wgate T base gate F kv 1 7 8 F ng kv 1 7
8 T rh 1 7 8 T T qv 1 39 13 15 T wgate F wgate F wgate F base kv 1 7 8 F wgate T base gate F kv 1 7 8 F ng kv 1 7 8 T
rh 1 7 8 T T qv 1 39 13 15 T F wgate F wgate F base ng kv 1 7 8 F wgate T base gate F kv 1 7 8 F ng kv 1 7 8 T rh 1 7
8 F T qv 1 39 13 15 F wgate F wgate F base kv 1 6 7 F wgate T base gate F kv 1 6 7 F ng kv 1 6 7 T rh 1 7 6 F T qv 1
39 6 13 T wgate F wgate F wgate F base kv 1 6 7 F wgate T base gate F kv 1 6 7 F ng kv 1 6 7 T rh 1 7 6 F T qv 1 39 6
13 T F wgate F wgate F base ng kv 1 6 7 F wgate T base gate F kv 1 6 7 F ng kv 1 6 7 T rh 1 7 6 T T qv 1 39 6 13 F
wgate F base kv 1 6 13 F wgate T base gate F kv 1 6 13 F ng kv 1 6 13 T rh 1 13 6 T wgate F base ng kv 1 8 13 F wgate
T base gate F kv 1 8 13 F ng kv 1 8 13 T rh 1 13 8 F wgate F base kv 1 9 13 F wgate T base gate F kv 1 9 13 F ng kv 1
9 13 T rh 1 13 9 T wgate F base kv 1 13 15 F wgate T base gate F kv 1 13 15 F ng kv 1 13 15 T rh 1 13 15 F wgate F
base tq 0 13 F wgate T base gate F tp 0 13 F tq 0 13 T ka 1 13 0 F wgate F base tp 2 13 F wgate T base gate F tp 2 13
F tq 2 13 T ka 1 13 2 F wgate F base tp 8 13 F wgate T base gate F tp 8 13 F tq 8 13 T ka 1 13 3 T wgate T base gate F
tp 13 23 F tq 13 23 T ka 1 13 4 F wgate F base tq 13 23 F wgate T base gate F tp 13 23 F tq 13 23 T ka 1 13 4 F wgate
T base gate F tp 13 23 F tq 13 23 T ka 1 13 4 T wgate F base tp 13 23 F wgate T base gate F tp 13 23 F tq 13 23 T ka 1
13 4 T base gate F tp 13 15 F tq 13 15 wgate F base tq 13 15 F wgate T base gate F tp 13 15 F tq 13 15 T ka 1 13 5 T
wgate F base ng kv 1 0 16 F wgate T base gate F kv 1 0 16 F ng kv 1 0 16 T rh 1 16 0 F wgate F base ng kv 1 1 16 F
wgate T base gate F kv 1 1 16 F ng kv 1 1 16 T rh 1 16 1 F wgate F base kv 1 2 16 F wgate T base gate F kv 1 2 16 F ng
kv 1 2 16 T rh 1 16 2 T wgate F base kv 1 4 16 F wgate T base gate F kv 1 4 16 F ng kv 1 4 16 T rh 1 16 4 T wgate F
base kv 1 7 16 F wgate T base gate F kv 1 7 16 F ng kv 1 7 16 T rh 1 16 7 T wgate F base kv 1 9 16 F wgate T base gate
F kv 1 9 16 F ng kv 1 9 16 T rh 1 16 9 T wgate F base kv 1 11 16 F wgate T base gate F kv 1 11 16 F ng kv 1 11 16 T rh
1 16 11 T wgate F base kv 1 13 16 F wgate T base gate F kv 1 13 16 F ng kv 1 13 16 T rh 1 16 13 T wgate F base kv 1 14
16 F wgate T base gate F kv 1 14 16 F ng kv 1 14 16 T rh 1 16 14 T wgate F base tp 0 16 F wgate T base gate F tp 0 16
F tq 0 16 T ka 1 16 0 T wgate F base tq 2 16 F wgate T base gate F tp 2 16 F tq 2 16 T ka 1 16 2 T base gate F tp 8 16
F tq 8 16 wgate T base gate F tp 8 16 F tq 8 16 T ka 1 16 3 F wgate F base tq 8 16 F wgate T base gate F tp 8 16 F tq
8 16 T ka 1 16 3 F wgate T base gate F tp 16 23 F tq 16 23 T ka 1 16 4 F wgate F base tq 16 23 F wgate T base gate F
tp 16 23 F tq 16 23 T ka 1 16 4 F wgate T base gate F tp 16 23 F tq 16 23 T ka 1 16 4 T wgate F base tp 16 23 F wgate
T base gate F tp 16 23 F tq 16 23 T ka 1 16 4 T wgate F base tp 15 16 F wgate T base gate F tp 15 16 F tq 15 16 T ka 1
16 5 F wgate F base kv 1 14 16 F wgate T base gate F kv 1 14 16 F ng kv 1 14 16 T rh 1 16 14 F wgate F base kv 1 15 16
F wgate T base gate F kv 1 15 16 F ng kv 1 15 16 T rh 1 16 15 F wgate F base kv 1 16 18 F wgate T base gate F kv 1 16
18 F ng kv 1 16 18 T rh 1 16 18 T wgate F base tp 0 16 F wgate T base gate F tp 0 16 F tq 0 16 T ka 1 16 0 F wgate F
base tq 2 16 F wgate T base gate F tp 2 16 F tq 2 16 T ka 1 16 2 F wgate F base tp 8 16 F wgate T base gate F tp 8 16
F tq 8 16 T ka 1 16 3 F wgate F base tq 16 23 F wgate T base gate F tp 16 23 F tq 16 23 T ka 1 16 4 T wgate F base tp
15 16 F wgate T base gate F tp 15 16 F tq 15 16 T ka 1 16 5 T wgate T base gate F tp 2 15 F tq 2 15 T ka 2 15 1 T
wgate T base gate F tp 13 15 F tq 13 15 T ka 2 15 4 F qv 1 79 8 15 T wgate F base ng kv 2 2 15 F wgate T base gate F
kv 2 2 15 F ng kv 2 2 15 T rh 2 15 2 T wgate F base ng kv 2 3 15 F wgate T base gate F kv 2 3 15 F ng kv 2 3 15 T rh 2
15 3 T wgate F base ng kv 2 14 15 F wgate T base gate F kv 2 14 15 F ng kv 2 14 15 T rh 2 15 14 T wgate F base tp 1 15
F wgate T base gate F tp 1 15 F tq 1 15 T ka 2 15 0 T wgate F base tq 2 15 F wgate T base gate F tp 2 15 F tq 2 15 T
ka 2 15 1 T wgate F base tq 15 24 F wgate T base gate F tp 15 24 F tq 15 24 T ka 2 15 3 T wgate F base tq 13 15 F
wgate T base gate F tp 13 15 F tq 13 15 T ka 2 15 4 F wgate F base tp 15 16 F wgate T base gate F tp 15 16 F tq 15 16
T ka 2 15 5 F base gate F tp 13 19 F tq 13 19 qv 1 142 6 8 F wgate F base kv 4 0 19 F wgate T base gate F kv 4 0 19 F
ng kv 4 0 19 T rh 4 19 0 T wgate F base kv 4 3 19 F wgate T base gate F kv 4 3 19 F ng kv 4 3 19 T rh 4 19 3 T wgate F
base kv 4 4 19 F wgate T base gate F kv 4 4 19 F ng kv 4 4 19 T rh 4 19 4 T wgate F base kv 4 5 19 F wgate T base gate
F kv 4 5 19 F ng kv 4 5 19 T rh 4 19 5 T wgate F base kv 4 8 19 F wgate T base gate F kv 4 8 19 F ng kv 4 8 19 T rh 4
19 8 T"

/-- Names, chunk 6. -/
noncomputable def namesCore6 : List W := prefix_terms% W V "
wgate F base kv 4 10 19 F wgate T base gate F kv 4 10 19 F ng kv 4 10 19 T rh 4 19 10 T wgate F base kv 4 12 19 F
wgate T base gate F kv 4 12 19 F ng kv 4 12 19 T rh 4 19 12 T wgate F base kv 4 13 19 F wgate T base gate F kv 4 13 19
F ng kv 4 13 19 T rh 4 19 13 T wgate F base kv 4 14 19 F wgate T base gate F kv 4 14 19 F ng kv 4 14 19 T rh 4 19 14 T
wgate F base tq 19 21 F wgate T base gate F tp 19 21 F tq 19 21 T ka 4 19 0 T wgate T base gate F tp 19 23 F tq 19 23
T ka 4 19 1 T wgate F base tq 19 23 F wgate T base gate F tp 19 23 F tq 19 23 T ka 4 19 1 T wgate T base gate F tp 13
19 F tq 13 19 T ka 4 19 2 F wgate F base tq 13 19 F wgate T base gate F tp 13 19 F tq 13 19 T ka 4 19 2 F wgate F base
tq 14 19 F wgate T base gate F tp 14 19 F tq 14 19 T ka 4 19 3 T wgate F base tq 19 20 F wgate T base gate F tp 19 20
F tq 19 20 T ka 4 19 5 F base gate F kv 5 0 15 F ng kv 5 0 15 base gate F kv 5 2 15 F ng kv 5 2 15 base gate F kv 5 5
17 F ng kv 5 5 17 base gate F kv 5 8 15 F ng kv 5 8 15 base gate F kv 5 14 19 F ng kv 5 14 19 wgate T base gate F kv 5
0 15 F ng kv 5 0 15 T rh 5 15 0 T wgate F base kv 5 1 15 F wgate T base gate F kv 5 1 15 F ng kv 5 1 15 T rh 5 15 1 T
wgate T base gate F kv 5 2 15 F ng kv 5 2 15 T rh 5 15 2 F wgate F base kv 5 6 15 F wgate T base gate F kv 5 6 15 F ng
kv 5 6 15 T rh 5 15 6 T wgate T base gate F kv 5 8 15 F ng kv 5 8 15 T rh 5 15 8 T wgate F base kv 5 8 15 F wgate T
base gate F kv 5 8 15 F ng kv 5 8 15 T rh 5 15 8 T wgate F base kv 5 9 15 F wgate T base gate F kv 5 9 15 F ng kv 5 9
15 T rh 5 15 9 T wgate F base kv 5 10 15 F wgate T base gate F kv 5 10 15 F ng kv 5 10 15 T rh 5 15 10 T wgate F base
ng kv 5 15 18 F wgate T base gate F kv 5 15 18 F ng kv 5 15 18 T rh 5 15 18 T wgate F base ng kv 5 15 19 F wgate T
base gate F kv 5 15 19 F ng kv 5 15 19 T rh 5 15 19 T wgate F base kv 5 15 20 F wgate T base gate F kv 5 15 20 F ng kv
5 15 20 T rh 5 15 20 F wgate T base gate F tp 15 22 F tq 15 22 T ka 5 15 0 F wgate F base tp 15 22 F wgate T base gate
F tp 15 22 F tq 15 22 T ka 5 15 0 F wgate T base gate F tp 15 22 F tq 15 22 T ka 5 15 0 T wgate F base tq 15 22 F
wgate T base gate F tp 15 22 F tq 15 22 T ka 5 15 0 T wgate T base gate F tp 15 16 F tq 15 16 T ka 5 15 2 T wgate F
base tq 15 16 F wgate T base gate F tp 15 16 F tq 15 16 T ka 5 15 2 T wgate T base gate F tp 15 19 F tq 15 19 T ka 5
15 3 F wgate F base tq 15 19 F wgate T base gate F tp 15 19 F tq 15 19 T ka 5 15 3 F wgate F base tp 15 20 F wgate T
base gate F tp 15 20 F tq 15 20 T ka 5 15 4 F wgate F base ng kv 5 0 15 F wgate T base gate F kv 5 0 15 F ng kv 5 0 15
T rh 5 15 0 T wgate F base kv 5 1 15 F wgate T base gate F kv 5 1 15 F ng kv 5 1 15 T rh 5 15 1 F wgate F base kv 5 2
15 F wgate T base gate F kv 5 2 15 F ng kv 5 2 15 T rh 5 15 2 F wgate F base kv 5 4 15 F wgate T base gate F kv 5 4 15
F ng kv 5 4 15 T rh 5 15 4 F wgate F base kv 5 5 15 F wgate T base gate F kv 5 5 15 F ng kv 5 5 15 T rh 5 15 5 F wgate
F base kv 5 6 15 F wgate T base gate F kv 5 6 15 F ng kv 5 6 15 T rh 5 15 6 F wgate F base kv 5 10 15 F wgate T base
gate F kv 5 10 15 F ng kv 5 10 15 T rh 5 15 10 F wgate F base ng kv 5 15 16 F wgate T base gate F kv 5 15 16 F ng kv 5
15 16 T rh 5 15 16 F wgate F base ng kv 5 15 17 F wgate T base gate F kv 5 15 17 F ng kv 5 15 17 T rh 5 15 17 F wgate
F base ng kv 5 15 20 F wgate T base gate F kv 5 15 20 F ng kv 5 15 20 T rh 5 15 20 F wgate F base tp 15 22 F wgate T
base gate F tp 15 22 F tq 15 22 T ka 5 15 0 T wgate F base tq 15 22 F wgate T base gate F tp 15 22 F tq 15 22 T ka 5
15 0 F wgate F base tp 15 16 F wgate T base gate F tp 15 16 F tq 15 16 T ka 5 15 2 T wgate F base tp 15 19 F wgate T
base gate F tp 15 19 F tq 15 19 T ka 5 15 3 F wgate F base tp 15 20 F wgate T base gate F tp 15 20 F tq 15 20 T ka 5
15 4 T wgate F base kv 5 1 17 F wgate T base gate F kv 5 1 17 F ng kv 5 1 17 T rh 5 17 1 T wgate T base gate F kv 5 5
17 F ng kv 5 5 17 T rh 5 17 5 T wgate F base kv 5 5 17 F wgate T base gate F kv 5 5 17 F ng kv 5 5 17 T rh 5 17 5 T
wgate F base ng kv 5 14 17 F wgate T base gate F kv 5 14 17 F ng kv 5 14 17 T rh 5 17 14 F wgate F base kv 5 16 17 F
wgate T base gate F kv 5 16 17 F ng kv 5 16 17 T rh 5 17 16 T wgate F base ng kv 5 17 19 F wgate T base gate F kv 5 17
19 F ng kv 5 17 19 T rh 5 17 19 T wgate F base tq 17 22 F wgate T base gate F tp 17 22 F tq 17 22 T ka 5 17 0 T wgate
F base tp 15 17 F wgate T base gate F tp 15 17 F tq 15 17 T ka 5 17 1 T wgate F base tp 16 17 F wgate T base gate F tp
16 17 F tq 16 17 T ka 5 17 2 F wgate F base tp 17 19 F wgate T base gate F tp 17 19 F tq 17 19 T ka 5 17 3 T wgate F
base tp 17 20 F wgate T base gate F tp 17 20 F tq 17 20 T ka 5 17 4 F wgate F base tq 17 20 F wgate T base gate F tp
17 20 F tq 17 20 T ka 5 17 4 T qv 1 177 1 15 T qv 1 177 1 19 T wgate F wgate F base ng kv 5 17 19 F wgate T base gate
F kv 5 17 19 F ng kv 5 17 19 T rh 5 17 19 T T qv 1 177 1 19 T wgate F wgate F wgate F base kv 5 17 19 F wgate T base
gate F kv 5 17 19 F ng kv 5 17 19 T rh 5 17 19 F T qv 1 177 1 19 F F wgate F wgate F base ng kv 5 17 19 F wgate T base
gate F kv 5 17 19 F ng kv 5 17 19 T rh 5 17 19 T T qv 1 177 1 19 T wgate F wgate F base kv 5 5 17 F wgate T base gate
F kv 5 5 17 F ng kv 5 5 17 T rh 5 17 5 T T qv 1 177 1 2 T qv 1 177 1 2 T wgate F wgate F wgate F base kv 5 5 17 F
wgate T base gate F kv 5 5 17 F ng kv 5 5 17 T rh 5 17 5 T T qv 1 177 1 2 T F wgate F wgate F base ng kv 5 5 17 F
wgate T base gate F kv 5 5 17 F ng kv 5 5 17 T rh 5 17 5 F T qv 1 177 1 2 F wgate F wgate F base ng kv 5 17 19 F wgate
T base gate F kv 5 17 19 F ng kv 5 17 19 T rh 5 17 19 T T qv 1 177 1 15 T wgate F wgate F wgate F base kv 5 17 19 F
wgate T base gate F kv 5 17 19 F ng kv 5 17 19 T rh 5 17 19 F T qv 1 177 1 15 F F wgate F wgate F base ng kv 5 17 19 F
wgate T base gate F kv 5 17 19 F ng kv 5 17 19 T rh 5 17 19 T T qv 1 177 1 15 T qv 1 177 1 14 T wgate F wgate F base
ng kv 5 14 17 F wgate T base gate F kv 5 14 17 F ng kv 5 14 17 T rh 5 17 14 F T qv 1 177 1 14 T wgate F wgate F wgate
F base kv 5 14 17 F wgate T base gate F kv 5 14 17 F ng kv 5 14 17 T rh 5 17 14 T T qv 1 177 1 14 F F wgate F wgate F
base ng kv 5 14 17 F wgate T base gate F kv 5 14 17 F ng kv 5 14 17 T rh 5 17 14 F T qv 1 177 1 14 T wgate F base ng
kv 5 1 19 F wgate T base gate F kv 5 1 19 F ng kv 5 1 19 T rh 5 19 1 F wgate F base ng kv 5 5 19 F wgate T base gate F
kv 5 5 19 F ng kv 5 5 19 T rh 5 19 5 F wgate T base gate F kv 5 14 19 F ng kv 5 14 19 T rh 5 19 14 F wgate F base ng
kv 5 14 19 F wgate T base gate F kv 5 14 19 F ng kv 5 14 19 T rh 5 19 14 F wgate F base ng kv 5 15 19 F wgate T base
gate F kv 5 15 19 F ng kv 5 15 19 T rh 5 19 15 F wgate F base ng kv 5 17 19 F wgate T base gate F kv 5 17 19 F ng kv 5
17 19 T rh 5 19 17 F wgate T base gate F tp 19 22 F tq 19 22 T ka 5 19 0 F wgate F base tp 19 22 F wgate T base gate F
tp 19 22 F tq 19 22 T ka 5 19 0 F wgate T base gate F tp 19 22 F tq 19 22 T ka 5 19 0 T wgate F base tq 19 22 F wgate
T base gate F tp 19 22 F tq 19 22 T ka 5 19 0 T wgate T base gate F tp 15 19 F tq 15 19 T ka 5 19 1 T wgate F base tp
15 19 F wgate T base gate F tp 15 19 F tq 15 19 T ka 5 19 1 T wgate F base tp 16 19 F wgate T base gate F tp 16 19 F
tq 16 19 T ka 5 19 2 F wgate F base tp 19 20 F wgate T base gate F tp 19 20 F tq 19 20 T ka 5 19 4 F base yv 0 0 5 2 3
base yv 0 2 3 0 5 base fail 0 [ 0 2 5 3 ] base tpv 0 3 0 base yv 0 0 6 2 3 base yv 0 2 3 0 6 base tpv 0 19 16 base yv
0 1 6 2 4 base yv 0 2 4 1 6 base fail 0 [ 1 2 6 4 ] base yv 0 0 6 2 4 base yv 0 2 4 0 6 base yv 0 0 4 2 3 base yv 0 2
3 0 4 base yv 0 0 4 6 3 base yv 0 6 3 0 4 base yv 0 2 4 6 3 base yv 0 6 3 2 4 base fail 0 [ 0 2 6 4 3 ] base yv 1 1 5
2 3 base yv 1 2 3 1 5 base yv 1 1 5 2 4 base yv 1 2 4 1 5 base yv 1 1 3 2 4 base yv 1 2 4 1 3 base yv 1 1 3 5 4 base
yv 1 5 4 1 3 base yv 1 2 3 5 4 base yv 1 5 4 2 3 base fail 1 [ 1 2 5 3 4 ] base yv 1 0 4 1 3 base yv 1 1 3 0 4 base
fail 1 [ 0 1 4 3 ] base tpv 1 5 0 base tpv 1 37 32 base yv 2 1 5 2 3 base yv 2 2 3 1 5 base yv 2 1 5 2 4 base yv 2 2 4
1 5 base yv 2 1 3 2 4 base yv 2 2 4 1 3 base yv 2 1 3 5 4 base yv 2 5 4 1 3 base yv 2 2 3 5 4 base yv 2 5 4 2 3 base
fail 2 [ 1 2 5 3 4 ] base yv 2 0 5 1 3 base yv 2 1 3 0 5 base yv 2 0 4 2 3 base yv 2 2 3 0 4 base yv 2 0 4 1 3 base yv
2 1 3 0 4 base tpv 2 6 0 base yv 2 0 6 2 4 base yv 2 2 4 0 6 base yv 2 0 6 2 3 base yv 2 2 3 0 6 base yv 2 0 4 6 3
base yv 2 6 3 0 4 base yv 2 2 4 6 3 base yv 2 6 3 2 4 base fail 2 [ 0 2 6 4 3 ] base tpv 2 14 4 base yv 2 0 4 1 6 base
yv 2 1 6 0 4 base yv 2 0 4 1 2 base yv 2 1 2 0 4 base yv 2 0 6 1 2 base yv 2 1 2 0 6 base yv 2 0 6 4 2 base yv 2 4 2 0
6 base yv 2 1 6 4 2 base yv 2 4 2 1 6 base fail 2 [ 0 1 4 6 2 ] base tpv 2 14 8 base tpv 2 6 4 base yv 2 3 6 4 5 base
yv 2 4 5 3 6 base fail 2 [ 3 4 6 5 ] base yv 2 0 4 1 5 base yv 2 1 5 0 4 base yv 2 0 6 1 5 base yv 2 1 5 0 6 base yv 2
0 6 1 3 base yv 2 1 3 0 6 base yv 2 0 6 4 5 base yv 2 4 5 0 6 base yv 2 0 6 4 3 base yv 2 4 3 0 6 base yv 2 0 5 4 3
base yv 2 4 3 0 5 base yv 2 0 5 6 3 base yv 2 6 3 0 5 base yv 2 1 6 4 5 base yv 2 4 5 1 6 base yv 2 1 6 4 3 base yv 2
4 3 1 6 base yv 2 1 5 4 3 base yv 2 4 3 1 5 base yv 2 1 5 6 3 base yv 2 6 3 1 5 base yv 2 4 5 6 3 base yv 2 6 3 4 5
base fail 2 [ 0 1 4 6 5 3 ] base tpv 2 22 0 base tpv 2 22 20 base yv 8 0 4 1 6 base yv 8 1 6 0 4 base tpv 8 10 0 base
yv 8 1 5 2 3 base yv 8 2 3 1 5"

/-- Names, chunk 7. -/
noncomputable def namesCore7 : List W := prefix_terms% W V "
base yv 8 1 5 2 4 base yv 8 2 4 1 5 base yv 8 1 3 2 4 base yv 8 2 4 1 3 base yv 8 1 3 5 4 base yv 8 5 4 1 3 base yv 8
2 3 5 4 base yv 8 5 4 2 3 base fail 8 [ 1 2 5 3 4 ] base yv 8 0 5 1 3 base yv 8 1 3 0 5 base tpv 8 10 8 base yv 8 3 6
4 5 base yv 8 4 5 3 6 base fail 8 [ 3 4 6 5 ] base yv 8 0 4 1 5 base yv 8 1 5 0 4 base yv 8 0 4 1 3 base yv 8 1 3 0 4
base yv 8 0 6 1 5 base yv 8 1 5 0 6 base yv 8 0 6 1 3 base yv 8 1 3 0 6 base yv 8 0 6 4 5 base yv 8 4 5 0 6 base yv 8
0 6 4 3 base yv 8 4 3 0 6 base yv 8 0 5 4 3 base yv 8 4 3 0 5 base yv 8 0 5 6 3 base yv 8 6 3 0 5 base yv 8 1 6 4 5
base yv 8 4 5 1 6 base yv 8 1 6 4 3 base yv 8 4 3 1 6 base yv 8 1 5 4 3 base yv 8 4 3 1 5 base yv 8 1 5 6 3 base yv 8
6 3 1 5 base yv 8 4 5 6 3 base yv 8 6 3 4 5 base fail 8 [ 0 1 4 6 5 3 ] base tpv 8 26 24 base yv 13 3 6 4 5 base yv 13
4 5 3 6 base fail 13 [ 3 4 6 5 ] base tpv 13 20 0 base yv 15 0 4 1 6 base yv 15 1 6 0 4 base yv 15 0 4 1 2 base yv 15
1 2 0 4 base yv 15 0 6 1 2 base yv 15 1 2 0 6 base yv 15 0 6 4 2 base yv 15 4 2 0 6 base yv 15 1 6 4 2 base yv 15 4 2
1 6 base tpv 15 34 0 base yv 15 0 5 2 3 base yv 15 2 3 0 5 base fail 15 [ 0 2 5 3 ] base yv 15 1 5 2 6 base yv 15 2 6
1 5 base yv 15 1 5 2 4 base yv 15 2 4 1 5 base yv 15 1 6 2 4 base yv 15 2 4 1 6 base yv 15 1 6 5 4 base yv 15 5 4 1 6
base yv 15 2 6 5 4 base yv 15 5 4 2 6 base fail 15 [ 1 2 5 6 4 ] base tpv 15 35 0 base tpv 15 35 34 base yv 15 1 5 2 3
base yv 15 2 3 1 5 base tpv 15 35 32 base yv 15 0 2 1 5 base yv 15 1 5 0 2 base yv 15 0 2 1 3 base yv 15 1 3 0 2 base
yv 15 0 5 1 3 base yv 15 1 3 0 5 base fail 15 [ 0 1 2 5 3 ] base tpv 15 34 32 base fail 15 [ 0 1 4 6 2 ] base tpv 15
50 0 base yv 15 0 6 2 4 base yv 15 2 4 0 6 base yv 15 0 6 2 3 base yv 15 2 3 0 6 base yv 15 0 4 2 3 base yv 15 2 3 0 4
base yv 15 0 4 6 3 base yv 15 6 3 0 4 base yv 15 2 4 6 3 base yv 15 6 3 2 4 base fail 15 [ 0 2 6 4 3 ] base tpv 15 50
48 base tpv 15 50 16 base yv 15 0 6 2 5 base yv 15 2 5 0 6 base yv 15 0 5 6 3 base yv 15 6 3 0 5 base yv 15 2 5 6 3
base yv 15 6 3 2 5 base fail 15 [ 0 2 6 5 3 ] base fail 15 [ 1 2 6 4 ] base tpv 15 51 50 base tpv 15 51 48 base tpv 15
51 16 base yv 16 0 4 1 3 base yv 16 1 3 0 4 base fail 16 [ 0 1 4 3 ] base tpv 16 36 0 base yv 16 1 5 2 4 base yv 16 2
4 1 5 base tpv 16 37 32 base yv 16 1 5 2 3 base yv 16 2 3 1 5 base yv 16 1 3 2 4 base yv 16 2 4 1 3 base yv 16 1 3 5 4
base yv 16 5 4 1 3 base yv 16 2 3 5 4 base yv 16 5 4 2 3 base fail 16 [ 1 2 5 3 4 ] base tpv 16 37 0 base tpv 16 36 32
base tpv 16 44 40 base yv 19 0 6 1 5 base yv 19 1 5 0 6 base yv 19 0 6 1 3 base yv 19 1 3 0 6 base yv 19 0 5 1 3 base
yv 19 1 3 0 5 base yv 19 0 6 2 5 base yv 19 2 5 0 6 base yv 19 0 6 2 3 base yv 19 2 3 0 6 base yv 19 0 5 2 3 base yv
19 2 3 0 5 base yv 19 0 5 6 3 base yv 19 6 3 0 5 base yv 19 1 5 6 3 base yv 19 6 3 1 5 base yv 19 2 5 6 3 base yv 19 6
3 2 5 base yv 19 0 4 1 6 base yv 19 1 6 0 4 base yv 19 0 4 1 5 base yv 19 1 5 0 4 base yv 19 0 4 1 3 base yv 19 1 3 0
4 base yv 19 0 6 4 5 base yv 19 4 5 0 6 base yv 19 0 6 4 3 base yv 19 4 3 0 6 base yv 19 0 5 4 3 base yv 19 4 3 0 5
base yv 19 1 6 4 5 base yv 19 4 5 1 6 base yv 19 1 6 4 3 base yv 19 4 3 1 6 base yv 19 1 5 4 3 base yv 19 4 3 1 5 base
yv 19 4 5 6 3 base yv 19 6 3 4 5 base fail 19 [ 0 1 4 6 5 3 ] base fail 19 [ 0 1 4 3 ] base tpv 19 40 0 base fail 19 [
0 2 6 5 3 ] base tpv 19 41 32 base yv 19 0 6 2 4 base yv 19 2 4 0 6 base yv 19 0 4 2 3 base yv 19 2 3 0 4 base yv 19 0
4 6 3 base yv 19 6 3 0 4 base yv 19 2 4 6 3 base yv 19 6 3 2 4 base fail 19 [ 0 2 6 4 3 ] base yv 19 1 5 2 6 base yv
19 2 6 1 5 base yv 19 1 5 2 4 base yv 19 2 4 1 5 base yv 19 1 6 2 4 base yv 19 2 4 1 6 base yv 19 1 6 5 4 base yv 19 5
4 1 6 base yv 19 2 6 5 4 base yv 19 5 4 2 6 base fail 19 [ 1 2 5 6 4 ] base tpv 19 44 8 base yv 24 1 5 2 3 base yv 24
2 3 1 5 base yv 24 1 5 2 4 base yv 24 2 4 1 5 base yv 24 1 3 2 4 base yv 24 2 4 1 3"

/-- Names, chunk 8. -/
noncomputable def namesCore8 : List W := prefix_terms% W V "
base yv 24 1 3 5 4 base yv 24 5 4 1 3 base yv 24 2 3 5 4 base yv 24 5 4 2 3 base fail 24 [ 1 2 5 3 4 ] base tpv 24 12
8 sf 1 1 7 1 [ 1 2 5 3 4 ] ty 1 13 0 1 5 2 3 ty 1 13 0 1 5 2 4 ty 1 13 0 1 3 2 4 ty 1 13 0 2 4 1 3 ty 1 13 0 1 3 5 4
ty 1 13 0 5 4 1 3 ty 1 13 0 5 4 2 3 tfail 1 13 0 [ 1 2 5 3 4 ] ty 1 16 0 0 2 1 5 ty 1 16 0 1 5 0 2 ty 1 16 0 0 2 1 3
ty 1 16 0 1 3 0 2 ty 1 16 0 0 5 1 3 ty 1 16 0 0 5 2 3 ty 1 16 0 1 5 2 3 ty 1 16 0 0 2 1 6 ty 1 16 0 1 6 0 2 ty 1 16 0
0 6 1 5 ty 1 16 0 1 5 0 6 ty 1 16 0 0 6 1 3 ty 1 16 0 1 3 0 6 ty 1 16 0 0 6 2 5 ty 1 16 0 2 5 0 6 ty 1 16 0 0 6 2 3 ty
1 16 0 2 3 0 6 ty 1 16 0 0 5 6 3 ty 1 16 0 1 6 2 5 ty 1 16 0 2 5 1 6 ty 1 16 0 1 6 2 3 ty 1 16 0 2 3 1 6 ty 1 16 0 1 5
6 3 ty 1 16 0 2 5 6 3 tfail 1 16 0 [ 0 1 2 6 5 3 ] ty 1 16 1 2 3 5 4 ty 1 16 1 2 3 5 6 ty 1 16 1 2 4 5 6 ty 1 16 1 5 6
2 4 ty 1 16 1 2 4 3 6 ty 1 16 1 3 6 2 4 ty 1 16 1 3 6 5 4 tfail 1 16 1 [ 2 5 3 4 6 ] ty 1 16 1 3 6 4 5 tfail 1 16 1 [
3 4 6 5 ] wgate F base tp 16 23 F wgate T base gate F tp 16 23 F tq 16 23 T ka 1 16 4 F ty 2 15 1 0 6 2 4 ty 2 15 1 2
4 0 6 ty 2 15 1 0 6 2 3 ty 2 15 1 2 3 0 6 ty 2 15 1 2 3 0 4 ty 2 15 1 6 3 0 4 ty 2 15 1 6 3 2 4 tfail 2 15 1 [ 0 2 6 4
3 ] ty 4 19 0 1 6 0 4 ty 4 19 0 0 4 1 2 ty 4 19 0 1 2 0 4 ty 4 19 0 0 6 1 2 ty 4 19 0 1 2 0 6 ty 4 19 0 0 6 4 2 ty 4
19 0 1 6 4 2 tfail 4 19 0 [ 0 1 4 6 2 ] ty 4 19 0 0 4 1 5 ty 4 19 0 1 5 0 4 ty 4 19 0 0 6 1 5 ty 4 19 0 1 5 0 6 ty 4
19 0 0 5 1 2 ty 4 19 0 1 2 0 5 ty 4 19 0 0 6 4 5 ty 4 19 0 0 5 4 2 ty 4 19 0 4 2 0 5 ty 4 19 0 0 5 6 2 ty 4 19 0 6 2 0
5 ty 4 19 0 1 6 4 5 ty 4 19 0 1 5 4 2 ty 4 19 0 4 2 1 5 ty 4 19 0 1 5 6 2 ty 4 19 0 6 2 1 5 ty 4 19 0 6 2 4 5 tfail 4
19 0 [ 0 1 4 6 5 2 ] wgate F base tp 19 23 F wgate T base gate F tp 19 23 F tq 19 23 T ka 4 19 1 F ty 5 15 0 0 4 1 6
ty 5 15 0 1 6 0 4 ty 5 15 0 0 4 1 5 ty 5 15 0 1 5 0 4 ty 5 15 0 0 4 1 2 ty 5 15 0 1 2 0 4 ty 5 15 0 0 6 1 5 ty 5 15 0
1 5 0 6 ty 5 15 0 0 6 1 2 ty 5 15 0 1 2 0 6 ty 5 15 0 0 5 1 2 ty 5 15 0 1 2 0 5 ty 5 15 0 0 6 4 5 ty 5 15 0 4 5 0 6 ty
5 15 0 0 6 4 2 ty 5 15 0 4 2 0 6 ty 5 15 0 0 5 4 2 ty 5 15 0 4 2 0 5 ty 5 15 0 0 5 6 2 ty 5 15 0 6 2 0 5 ty 5 15 0 1 6
4 5 ty 5 15 0 4 5 1 6 ty 5 15 0 1 6 4 2 ty 5 15 0 4 2 1 6 ty 5 15 0 1 5 4 2 ty 5 15 0 4 2 1 5 ty 5 15 0 1 5 6 2 ty 5
15 0 6 2 1 5 ty 5 15 0 4 5 6 2 ty 5 15 0 6 2 4 5 tfail 5 15 0 [ 0 1 4 6 5 2 ] ty 5 15 1 0 2 1 6 ty 5 15 1 1 6 0 2 ty 5
15 1 0 2 1 5 ty 5 15 1 1 5 0 2 ty 5 15 1 0 2 1 3 ty 5 15 1 1 3 0 2 ty 5 15 1 0 6 1 5 ty 5 15 1 1 5 0 6 ty 5 15 1 0 6 1
3 ty 5 15 1 1 3 0 6 ty 5 15 1 0 5 1 3 ty 5 15 1 1 3 0 5 ty 5 15 1 0 6 2 5 ty 5 15 1 2 5 0 6 ty 5 15 1 0 6 2 3 ty 5 15
1 2 3 0 6 ty 5 15 1 0 5 2 3 ty 5 15 1 2 3 0 5 ty 5 15 1 0 5 6 3 ty 5 15 1 6 3 0 5 ty 5 15 1 1 6 2 5 ty 5 15 1 2 5 1 6
ty 5 15 1 1 6 2 3 ty 5 15 1 2 3 1 6 ty 5 15 1 1 5 2 3 ty 5 15 1 2 3 1 5 ty 5 15 1 1 5 6 3 ty 5 15 1 6 3 1 5 ty 5 15 1
2 5 6 3 ty 5 15 1 6 3 2 5 tfail 5 15 1 [ 0 1 2 6 5 3 ] ty 5 17 0 0 5 2 3 ty 5 17 0 2 3 0 5 tfail 5 17 0 [ 0 2 5 3 ] sf
1 5 17 0 [ 0 2 6 4 3 ] ty 5 19 0 0 6 2 4 ty 5 19 0 0 6 2 3 ty 5 19 0 2 3 0 6 ty 5 19 0 0 4 2 3 ty 5 19 0 2 3 0 4 ty 5
19 0 6 3 0 4 ty 5 19 0 6 3 2 4 tfail 5 19 0 [ 0 2 6 4 3 ]"

/-- The name chunks of the core. -/
noncomputable def chunksCore : List (List W) := [namesCore0, namesCore1, namesCore2, namesCore3, namesCore4, namesCore5, namesCore6, namesCore7,
  namesCore8]

/-- Rows, chunk 0. -/
noncomputable def rowsCore0 : List Nat := nats% "
0x8000500020003000f00000000000100060019 0x4000900020003000f00000000000100060019
0x2000700020003000f00000000000100060019 0xe000b00010003001000010000000200060019 0x1a001d0004001300060000000300050019
0x1e00250002000e00080001000300050019 0x2000230002000e00080001000300050019 0x39003700000016 0x3d003b00000016
0x3c002f00020000000800020003000100060019 0x3a002d00020000000800020003000100060019
0x2c003b00020000000800020003000100060019 0x2e003f00000015 0x2c004100000015 0x3e0040004200000015 0x2c004500000015
0x12004700000015 0x440046004800000015 0x4c001500060000000d00020004000200060019
0x4a001100060000000d00020004000200060019 0x14004d00060000000d00020004000200060019 0x3600550004001300100002000500050019
0x620065000200030014000f0004000500060019 0x600051000200030014000f0004000500060019
0x26000500010000000500020001000000060009 0x4031900000015 0x3160318031a00000015 0x12031f00000015 0x30a032100000015
0x31e0320032200000015 0x20032700000015 0x1e032900000015 0x3260328032a00000015
0x30c00200307000e00080006000000060005000e 0x31c0315001300080006000000060005000e
0x31b032f0008032c0011000f0006000000060005000e 0x28033100000015 0x26033300000015 0x3300332033400000015 0x58033700000015
0xb2033900000015 0x3360338033a00000015 0x5c033d00000015 0x5a033f00000015 0x33c033e034000000015
0x32d002803450001000600000000001600060006000f 0x33b003403430001000600010000001600060006000f
0x35000040123000f00070001000000070005000e 0x35301730228000d00080002000000070005000e
0x35501de034d0010000d0002000000070005000e 0xe402d40101000f00080003000100100005000e 0x5e056d00000015 0xd0056f00000015
0x56c056e057000000015 0x3c00da057104050010000c0006000200100005000e 0x10003dc00d00010000f0009000200100005000e
0x100040400ce0010000f000c000200100005000e 0x564010200110010000f000200100005000e 0x102055100110010000f000200100005000e
0x54a04ef00130010000f000200100005000e 0x4ef055b00130010000f000200100005000e 0x54c0100006300140010000f000d00100005000e
0x600100054f00140010000f000d00100005000e 0x740563057303e7001100100001001600100006000f
0x1810251057703e7000200000000001700100006000f 0x2ad051b05790001000f00020000001700100006000f
0x571057a003b03e7001000020000001800100006000f 0xda048c057b0001000e00060001001800100006000f
0x1ec01b5042d000d00020001000000110005000e 0x57d03b1018e03f50013000b0008000100110005000e
0x550045d03b7057c00130010000d000800110005000e 0x6204aa042c046b0011000f000e000d00110005000e
0x20f01660107000f00020001000000120005000e 0x7e058100000015 0x104058300000015
0x7bd07be07b603e7001300010010000f00050006001f 0x715070f07c303e7000d00040010000f00050006001f 0x10207c700000015
0x10007c900000015 0x7c607c807ca00000015 0x7cb07cc00db03e7000f00060010000f00050006001f
0xe406c707cf03e7000f00080010000f00050006001f 0xe206cd07d103e7000f00080010000f00050006001f 0x10207d500000015
0xe607d700000015 0x7d407d607d800000015 0x7d907da03dd03e7000f00090010000f00050006001f 0x10207dd00000015
0x10007df00000015 0x7dc07de07e000000015 0x7e107e203eb03e7000f000a0010000f00050006001f 0x10a07e500000015
0x10807e700000015 0x7e407e607e800000015 0x7e9072107eb03e70013000b0010000f00050006001f 0x101046907ec00000015
0x7ed07ef00000015 0xfa07f007ee03e70010000e0010000f00050006001f 0x100010207f200000015 0x10e07fb00000015
0xbd0a4d0003000200040005000100050010 0xa4c0a4a0a480a460a440a420a400a3e0a3c0a3a0a4f00000011
0x8b0a510003000100040000000100050010 0xb50a510003000100040000000100050010 0xaf0a530004000000030001000100050010
0xa520a500a5500000011 0xa540a57003500050002000100030012 0xa4e0a590034003200250007000100030012
0x1f30a5b0003000200050001000200050010 0xcf0a5b0003000200050001000200050010 0x1dd0a5d0005000100030002000200050010
0x1f30a5f0004000200050001000200050010 0x1e70a5f0004000200050001000200050010 0xc30a610005000100040002000200050010
0xcd0a630004000200030001000200050010 0xc30a650003000100040002000200050010 0xcd0a670004000500030001000200050010
0xc30a690003000100040005000200050010 0xcd0a6b0004000500030002000200050010 0x1f30a6d0003000200040005000200050010
0xcf0a6d0003000200040005000200050010 0xa6c0a6a0a680a660a640a620a600a5e0a5c0a5a0a6f00000011
0xa7d004d003d00060001000200030012 0xc90a7f0004000200060000000200050010 0xd30a7f0004000200060000000200050010
0xbf0c090006000000030002001300050010 0xd50c510003000200040000001300050010 0xf70c530004000000030002001300050010
0xd50c550003000600040000001300050010 0xc570004000000030006001300050010 0xef0c590003000600040002001300050010
0xc5b0004000200030006001300050010 0xc5a0c580c560c540c520c500c080c060c4e0c4c0c5d00000011
0xc5c0c4b0039001a00180029000b001300030012 0xc480c47003900190028002b001300030012 0x4310c5f0006000200050001001300050010
0x3ed0c610005000100060002001300050010 0x5910c630004000200050001001300050010 0x39d0c650005000100040002001300050010
0xc670004000200060001001300050010 0x39d0c690006000100040002001300050010 0xc6b0004000500060001001300050010
0xeb0c6d0006000100040005001300050010 0xc6f0004000500060002001300050010 0x4310c710006000200040005001300050010
0xc700c6e0c6c0c6a0c680c660c640c620c600c5e0c7300000011 0xc720c75003800360019002c0027001300030012
0xc47003700190028002f001300030012 0x3710c770003000200050001001800050010 0x57b0c790005000100030002001800050010"

/-- Rows, chunk 1. -/
noncomputable def rowsCore1 : List Nat := nats% "
0x28000300010000000500020001000000060009 0x2002900010000000500020001000000060009
0xe003500020000000500020001000000060009 0x32000d00020000000500020001000000060009
0x34000f00020000000500020001000000060009 0x1a005700020001000500030001000000060009
0x3c003100030000000300020001000000060009 0x3a002b00030000000300020001000000060009
0x2a003b00030000000300020001000000060009 0x4c001700030000000400020001000000060009
0x4a001300030000000400020001000000060009 0x12004b00030000000400020001000000060009
0x1e005d00040001000400030001000000060009 0x5c001f00040001000400030001000000060009
0x60004f00040003000500040002000100060009 0x62006700040003000500040002000100060009
0x68003900050003000500030002000100060009 0x36005f00050003000500030002000100060009
0x20002a00060002000300020001000000060009 0x2a001f00060002000300020001000000060009 0x4006f00000015 0x12007100000015
0x6e0070007200000015 0x620073006d00040003000400020001000000060009 0x6a0073006100040003000400020001000000060009
0x34800180187030b001300070006000000070005000e 0x122035900000015 0x35c035b00000015 0x358035a035e00000015
0x3c036100000015 0x3a036300000015 0x3600362036400000015 0x4a036700000015 0x350036900000015 0x3660368036a00000015
0x35f006c036d03e7000700000000001700070006000f 0x2a1036b036f0001000f00020000001700070006000f
0x37400c400e300050003000000080004000d 0xde00dc00040003000100080004000d 0x2cd00b600940377001300030001000000080005000e
0xde00040095000f00080001000000080005000e 0xe000020097000f00080001000000080005000e
0xde00960003000f00080001000000080005000e 0x94038500000015 0x139038700000015 0x3840386038800000015
0xe200b60389000d001000080001000000080005000e 0x1a038b00000015 0xde038d00000015 0x38a038c038e00000015
0x5800582058400000015 0x7e058900000015 0x116058b00000015 0x588058a058c00000015
0x58f0445025701740014000d0002000000120005000e 0x5850004059300010012000f0001001600120006000f
0x58d000c05950001001200100001001600120006000f 0x2b3052105970001000f00020000001700120006000f
0x43f0596058e00010014000d0001001700120006000f 0x43000f6059100050004000200130004000d 0x10a011b00060004000300130004000d
0xd401bb0451000d00020001000000130005000e 0x108021500ab000f00020001000000130005000e
0x21500ac010b000f00020001000000130005000e 0x21b00be054b001000020001000000130005000e
0x39c00ac0357000800070001000000130005000e 0x37600aa0349000800070001000000130005000e
0xee00d2054b0010000b0002000000130005000e 0x56b00d204310010000d0002000000130005000e
0x3ec034800ac031d000a00070006000000130005000e 0x376032b00ff000e00080006000000130005000e
0x43003db00aa039d000d00090008000000130005000e 0xf6039c0013000c0008000000130005000e
0xf603ec0013000c000a000000130005000e 0x108035600d3000f00070002000100130005000e 0x10207fd00000015 0x7fa07fc07fe00000015
0x7ff0064054d03e70014000f0010000f00050006001f 0x55a080100000015 0x100080300000015 0x54b0101080200000015
0x803080500000015 0x8000802080400000015 0x10a0805005303e7001300100010000f00050006001f
0x1080052080403e7001300100010000f00050006001f 0x10a080700000015 0x108080900000015 0x8060808080a00000015
0x56504ad080c00000015 0x80d080f00000015 0x11904ad081000000015 0x811081300000015
0x1080814081203e7001300110011000f00050006001f 0x1150107081600000015 0x817081900000015 0x586081b00000015
0x104081d00000015 0x81a081c081e00000015 0x5910107082000000015 0x821082300000015 0xc10a810006000000040002000200050010
0xc90a830003000200060000000200050010 0x1eb0a830003000200060000000200050010 0xa850006000000030002000200050010
0xb10a750003000200040000000200050010 0xcb0a750003000200040000000200050010 0xa770004000000030002000200050010
0xd50a870003000600040000000200050010 0xcb0a870003000600040000000200050010 0xa890004000000030006000200050010
0xd50a8b0003000600040002000200050010 0xcb0a8b0003000600040002000200050010 0xc90a8d0004000200030006000200050010
0xd30a8d0004000200030006000200050010 0xa8c0a8a0a880a860a760a740a840a820a800a7e0a8f00000011
0xa8e0a91004d003c003a000e000b000200030012 0xc30a930006000100040000000200050010 0xd30a950004000000060001000200050010
0xc30a970002000100040000000200050010 0x8d0a990004000000020001000200050010 0xc70a9b0002000100060000000200050010
0x8d0a9d0006000000020001000200050010 0xd30a9f0002000400060000000200050010 0xc10aa10006000000020004000200050010
0xd30aa30002000400060001000200050010 0x3d50c7b0004000200050001001800050010 0x5990c7d0005000100040002001800050010
0x3d50c7f0004000200030001001800050010 0x1110c810003000100040002001800050010 0x57b0c830004000500030001001800050010
0x1110c850003000100040005001800050010 0x57b0c870004000500030002001800050010 0x1110c890003000200040005001800050010
0xc880c860c840c820c800c7e0c7c0c7a0c780c760c8b00000011 0xc8a0c8d0039002b000c0038001800030012
0x8e408e808c908df08e008ec0c8f00010000000100010027000100000007002a
0xc8e06e408da08d808d608d408d203e70000000700010027000100060029 0x8ee0c9100030002000500010000000d0001000000080027
0x8ee0c9300040002000500010000000d0001000000080027 0x8ee0c9500040002000300010000000d0001000000080027
0x8f00c9700030001000400020000000d0001000000080027 0x8f20c9900040005000300010000000d0001000000080027
0x8f00c9b00030001000400050000000d0001000000080027 0x8f40c9d00030002000400050000000d0001000000080027
0xc9c0c9a0c980c960c940c920c900c9f00050000000d0001000000050028
0xc9e06e80906090308ff08fa08f808f60004001200070000000d000100060018 0x9180caf0006000100020000000000100001000000080027
0x9080cb10002000000060001000000100001000000080027 0x9160ca10005000100020000000000100001000000080027
0x9080ca30002000000050001000000100001000000080027"

/-- Rows, chunk 2. -/
noncomputable def rowsCore2 : List Nat := nats% "
0x2000c007500060003000500020001000000060009 0x4000e007700060003000500020001000000060009 0x1e007900000015
0x2007b00000015 0x78007a007c00000015 0x7d006c006300040003000400030001000000060009
0x7d0060006b00040003000400030001000000060009 0x4002700010000000500020001000000060009
0x1a0002007f00050004000500030001000000060009 0x28000e001b00010000000500030002000000060009
0x18000e002700010000000500030002000000060009 0x18000e003800060004000400030002000000060009
0xc003800030002000500030002000000060009 0x38000f00030002000500030002000000060009
0x16002a002100050002000300020001000000060009 0x1e002a001300050002000300020001000000060009 0x30008300000015
0x60008500000015 0x820084008600000015 0x870012001f00040003000400030002000100060009 0x8b0089000100000002000c
0xa500a3000f00000002000c 0xc500c3000800020002000c 0xcd00cb000f00020002000c 0xd100cf001000020002000c
0x2ef00c2037d000d00040002000000080005000e 0xe2037a00c30010000b0002000000080005000e 0x12039100000015 0x16039300000015
0x3900392039400000015 0xe2039700000015 0x12039900000015 0x3960398039a00000015
0x39b037c00c30010000d0002000000080005000e 0x39b00c403830010000d0002000000080005000e
0x39c001a0309001300080006000000080005000e 0x3760018030d001300080006000000080005000e
0x39c030c0019001300080006000000080005000e 0x37c03950094023d000d000c0008000000080005000e 0xde03a100000015
0x2e03a300000015 0x3a003a203a400000015 0x3a500c2000f00080002000100080005000e 0xde03a700000015 0x3603a900000015
0x3a603a803aa00000015 0x3803ad00000015 0x3603af00000015 0x3ac03ae03b000000015 0x3803b300000015
0x4e900d2039d000f00080002000100130005000e 0x37600d204e2000f00080002000100130005000e
0x59d04fb003300130011000f000100130005000e 0x10802f400d401190011000f0004000200130005000e
0x10a059a00d40013000f0005000200130005000e 0xfe036500d200210013000e0007000200130005000e
0x10800ea00d4054b0010000f0009000200130005000e 0xfe03fd00d2010b000f000e000b000200130005000e
0x54a0108011900110010000f000200130005000e 0x108058700130012000f000200130005000e 0x590010800130012000f000200130005000e
0x11e01180591001400120011000200130005000e 0x539042104020014000f000c000b00130005000e
0x600108043000fd0013000f000e000d00130005000e 0x11e0060010b00140013000f000d00130005000e
0x11c010a006100140013000f000d00130005000e 0x62010a011f00140013000f000d00130005000e
0x450059e00ff0001000e000d0001001500130006000f 0x4c9055d05a100010010000f0001001600130006000f
0x4c905a2055400010010000f0001001600130006000f 0x3cf053305a50001000f00080000001700130006000f
0x439048305a70001000e000d0001001700130006000f 0x54c0221018d001000020001000000140005000e 0x4e05ab00000015
0x6605ad00000015 0x10a081f082503e7001300120012000f00050006001f 0x10a0826082203e7001300120012000f00050006001f
0x5dd05e5082903e7000100000013000f00050006001f 0xa4082b00000015 0x108082d00000015 0x82a082c082e00000015
0xac082f07af03e7000f00000013000f00050006001f 0xba083100000015 0x108083300000015 0x8300832083400000015
0x83507b200bf03e7000f00010013000f00050006001f 0xd4066907c103e7000f00020013000f00050006001f
0xd2066f083703e7000f00020013000f00050006001f 0x10a083b00000015 0x108083d00000015 0x83a083c083e00000015
0x83f07c402f503e7000f00040013000f00050006001f 0x10a084100000015 0x108084300000015 0x8400842084400000015
0x8450846059b03e7000f00050013000f00050006001f 0x10a084b00000015 0x108084d00000015 0x84a084c084e00000015
0x84f07cc031d03e7000f00060013000f00050006001f 0xc30aa50006000100020004000200050010
0xaa40aa20aa00a9e0a9c0a9a0a980a960a940a920aa700000011 0xaa60aa9004d003c003a000e0009000200030012
0xa6e0aa9004d003c003a000e0007000200030012 0xa8e0aab004d003b0006000b000200030012 0xaa60a7d004d003b00060009000200030012
0xcd0aad0005000400060003000200050010 0xd10aad0005000400060003000200050010 0xd50aaf0006000300050004000200050010
0x1ef0aaf0006000300050004000200050010 0xaae0aac0ab100000011 0x8f0a930006000100040000000200050010
0x8f0ab30005000100040000000200050010 0xc30ab30005000100040000000200050010 0x1e70ab50004000000050001000200050010
0x8f0a790003000100040000000200050010 0xc30a790003000100040000000200050010 0xa7b0004000000030001000200050010
0x8f0ab70005000100060000000200050010 0xc70ab70005000100060000000200050010 0x1e10ab90006000000050001000200050010
0x1ef0ab90006000000050001000200050010 0x8f0abb0003000100060000000200050010 0xc70abb0003000100060000000200050010
0xabd0006000000030001000200050010 0x90c0ca50003000100020000000000100001000000080027
0x9080ca70002000000030001000000100001000000080027 0x90e0cb30005000100060000000000100001000000080027
0x9080cb50006000000050001000000100001000000080027 0x90c0cb70003000100060000000000100001000000080027
0x9080cb90006000000030001000000100001000000080027 0x90c0ca90003000100050000000000100001000000080027
0x90e0cbb0005000200060000000000100001000000080027 0x90a0cbd0006000000050002000000100001000000080027
0x90c0cbf0003000200060000000000100001000000080027 0x90a0cc10006000000030002000000100001000000080027
0x90c0cab0003000200050000000000100001000000080027 0x90c0cc30003000600050000000000100001000000080027
0x9120cc50005000200060001000000100001000000080027 0x9180cc70006000100050002000000100001000000080027
0x9100cc90003000200060001000000100001000000080027 0x9180ccb0006000100030002000000100001000000080027
0x9100cad0003000200050001000000100001000000080027 0x9100ccd0003000600050001000000100001000000080027
0x9140ccf0003000600050002000000100001000000080027
0xcce0ccc0cac0cca0cc80cc60cc40cc20caa0cc00cbe0cbc0cba0ca80cb80cb60cb40cb20ca60ca40ca20ca00cb00cae0cd10006000000100001000000050028
0xcd006ee092c092b09270922091c091a00040012002a00000010000100060018 0x9300cd30004000500030002000100100001000000080027
0x92e0cd50006000500030002000100100001000000080027 0x92e0cd70006000500040002000100100001000000080027"

/-- Rows, chunk 3. -/
noncomputable def rowsCore3 : List Nat := nats% "
0xd500d3001300020002000c 0xe500e3001000080002000c 0xe900e7000f00090002000c 0xed00eb001300090002000c
0xf700f50013000c0002000c 0xfb00f9000f000e0002000c 0x10301010010000f0002000c 0x10701050012000f0002000c
0x10f010d0014000f0002000c 0x8c012000030001000000000004000d 0x6012900000015 0x8012b00000015 0x128012a012c00000015
0x124008a012e0095000800050001000000000005000e 0x1210005013000000015 0x131013300000015
0xa20132000f00070001000000000005000e 0xa013500000015 0x30013700000015 0x1340136013800000015 0x1a013b00000015
0x18013d00000015 0x13a013c013e00000015 0x2014100000015 0x4014300000015 0x3603b500000015 0x3b203b403b600000015
0x39c0303027f00e3001300100005000200080005000e 0x3c03b900000015 0xe403bb00000015 0x3b803ba03bc00000015
0x38000e400df00110010000f000200080005000e 0x39c03ab00e300130010000f000200080005000e
0xe403ab037700130010000f000200080005000e 0x37800e4037f001400120010000200080005000e
0x39c037e0381001300120011000200080005000e 0x5c03bf00000015 0xde03c100000015 0x3be03c003c200000015 0x6203c500000015
0xe203c700000015 0x3c403c603c800000015 0x6203cb00000015 0x6003cd00000015 0x3ca03cc03ce00000015
0x39e03c900e100140010000f000d00080005000e 0x6003c303d10001000f00080000001700080006000f
0x3bd03d4028e03e7001000020000001800080006000f 0x1603d700000015 0x1203d900000015 0x5aa05ac05ae00000015
0x1605af025d01760014000d0002000000140005000e 0x3f603ee018c0412000c000b000a000100140005000e
0x58f05b101ee04270012000f000d000200140005000e 0x1605af02bf05b00014000f000d000200140005000e
0x54e0463041a030f0010000d000c000600140005000e 0x5920540057500050004000300160004000d
0x57e054205a300060004000300160004000d 0x5e05b500000015 0x54205b700000015 0x5b405b605b800000015
0x57405b905a300130010000f000800160005000e 0x3d0036c054500040003000100170004000d 0x546036c03d300040003000100170004000d
0x4e05bb00000015 0x59605bd00000015 0x5ba05bc05be00000015 0x5bf054605b300140012000f000200170005000e 0x57805c100000015
0x8005c300000015 0x5c005c205c400000015 0x5b205c5036c046700140010000d000700170005000e
0x37002c00111000f00070002000100180005000e 0x11205c700000015 0x3605c900000015 0x10a085100000015 0x108085300000015
0x8500852085400000015 0x85507e203ed03e7000f000a0013000f00050006001f 0x108085700000015 0x10a085900000015
0x8560858085a00000015 0x85b085c00ef03e7000f000b0013000f00050006001f 0x76700f8085f03e70013000e0013000f00050006001f
0x76500fa086103e70013000e0013000f00050006001f 0x80b0862011903e70011000f0013000f00050006001f 0x108010a086400000015
0x10a086700000015 0x108086900000015 0x8660868086a00000015 0x86b0050011d03e70014000f0013000f00050006001f
0x550086d00000015 0xe2086f00000015 0x86c086e087000000015 0x87107d203810001001000080011001000050006001f
0x1000862080e00010011000f0011001000050006001f 0x10207f6081803e70012000f0012001000050006001f
0x7410848073a0001000a00060014001000050006001f 0x11a087500000015 0xd4087700000015 0x8f0a710003000100050000000200050010
0x1e30a710003000100050000000200050010 0xa730005000000030001000200050010 0xd30abf0005000400060000000200050010
0xc10ac10006000000050004000200050010 0x1ef0ac10006000000050004000200050010 0xd30ac30003000400060000000200050010
0xac50006000000030004000200050010 0x1e70ac70003000400050000000200050010 0xac90005000000030004000200050010
0x1ef0acb0003000600050000000200050010 0xcf0acb0003000600050000000200050010 0xacd0005000000030006000200050010
0xd30acf0005000400060001000200050010 0xc30ad10006000100050004000200050010 0x1ef0ad10006000100050004000200050010
0xd30ad30003000400060001000200050010 0x1dd0ad50006000100030004000200050010 0x1e70ad70003000400050001000200050010
0x1dd0ad90005000100030004000200050010 0x1ef0adb0003000600050001000200050010 0xcf0adb0003000600050001000200050010
0x1dd0add0005000100030006000200050010 0x1ef0adf0003000600050004000200050010 0xcf0adf0003000600050004000200050010
0x9320cd90004000200060005000100100001000000080027 0x92e0cdb0006000300040002000100100001000000080027
0x9300cdd0004000200060003000100100001000000080027 0x9300cdf0004000500060003000100100001000000080027
0xcde0cdc0cda0cd80cd60cd40cd20ce10005000100100001000000050028 0x9300ce30005000400060003000100100001000000080027
0xce20ce50004000100100001000000050028 0xce406ee093c0ce609380936093403e70002002000010010000100060018
0xce006ee093c093a09380936093403e70002003000010010000100060018
0xce006ee093c0ce7093b09380936093400040012003000010010000100060018 0x9480ce900040002000600000001000f0002000000080027
0x9460ceb00060000000400020001000f0002000000080027 0x9480ced00030002000600000001000f0002000000080027
0x9440cef00060000000300020001000f0002000000080027 0x9440cf100040000000300020001000f0002000000080027
0x9440cf300040000000300060001000f0002000000080027 0x9480cf500040002000300060001000f0002000000080027
0xcf40cf20cf00cee0cec0cea0ce80cf700050001000f0002000000050028
0xcf6072209520950094e094c094a03e70004000b0001000f000200060018 0x95a0d030002000400060000000000130004000000080027
0x9600d050002000400060001000000130004000000080027 0xd040d020d000cfe0cfc0cfa0cf80d070005000000130004000000050028
0x9600cf90004000000060001000000130004000000080027 0x95c0d090005000100040000000000130004000000080027
0x9600d0b0004000000050001000000130004000000080027"

/-- Rows, chunk 4. -/
noncomputable def rowsCore4 : List Nat := nats% "
0x1400142014400000015 0x145012d003201460011000f0001000000000005000e 0x26014900000015 0x54014b00000015
0x148014a014c00000015 0x8c014f00000015 0x12015100000015 0x14e0150015200000015 0xa8015500000015 0x12015700000015
0x1540156015800000015 0x159009c008f0010000d0002000000000005000e 0x20015b00000015 0x1e015d00000015
0x15a015c015e00000015 0x14d016100000015 0x8c016300000015 0x1600162016400000015
0xaa0165003800a7001300100002000000000005000e 0xa6009a01270010000d0004000000000005000e
0x9800900097000a00080006000000000005000e 0x13f009200ad001300080006000000000005000e
0x15f009e00950013000e0008000000000005000e 0xac00a000990013000e000a000000000005000e
0x126008a008d000400030002000100000005000e 0x3d603d803da00000015 0xec03e103df00130010000f000200090005000e
0x5e03e300000015 0xe603e500000015 0x3e203e403e600000015 0x3f403f200ef000600040003000b0004000d 0x2003f900000015
0x1e03fb00000015 0x3f803fa03fc00000015 0x403040003f700140013000f0004000b0005000e 0x4e040700000015 0xf4040900000015
0x4060408040a00000015 0x411040f040c00000015 0x40d041300000015 0x38041500000015 0x36041700000015 0x4140416041800000015
0x404041900f700130010000f0002000c0005000e 0x410040b00f100140013000f0002000c0005000e
0x40b00f2041b00140013000f0002000c0005000e 0xf4041d00000015 0x50041f00000015 0x41c041e042000000015
0x4280426000600050002000d0004000d 0x5c605c805ca00000015 0x5a805cb057b00130010000f000200180005000e
0x598011205a900130012000f000200180005000e 0xba05cd00000015 0xb805cf00000015 0x5cc05ce05d000000015
0x5d105d200a30001000f00010001000000000006001f 0xb700a705d400000015 0x5d505d700000015 0xba05d900000015 0xb805db00000015
0x5d805da05dc00000015 0xb805df00000015 0xba05e100000015 0x5de05e005e200000015
0x5e305e605e400010013000f0001000000000006001f 0x5eb05e90002000f0000000400040024
0x5e805d300ba00b800020001000100010002000f0000000200080024
0x5ea00bf05e700ba00b80002000103e700130002000f0000000200080024 0xd005f500000015 0x8c05f700000015 0x5f405f605f800000015
0xa805f905fb03e7001000020002000000010006001f 0xc300a7060400000015 0x605060700000015 0x8740876087800000015
0x879083801ed03e7001300020013001100050006001f 0x5910167087a00000015 0x87b087d00000015
0xac087e087c0001001200000013001200050006001f 0x10a07f6082200010012000f0013001200050006001f
0x7a50450088300010014000d0014001300050006001f 0x82808850002000100000000000500050022
0x87207be07b30006000400030001000500050022 0x88007c008870006000400030002000500050022
0x88c088a08890005000200010005000500050022 0x888088408490006000100000006000500050022
0x890088e07db0006000400030009000500050022 0x89207ea085d000600040003000b000500050022
0x88207c2088b000600050000000d000500050022 0x7f407f7000500040003000f000500050022 0x7f80863000600040003000f000500050022
0x896005207f50006000400030010000500050022 0x88608990006000300000011000500050022 0x89408930006000300020011000500050022
0x89a082407f70006000400030012000500050022 0x88007ea07bf0003000200000013000500050022
0x89c083808150006000300000013000500050022 0x89f010a010807b100ac00aa002600000001000f000300000005000200080024
0x89e0591087f00ac00aa0026000103e70012000300000005000200080024 0xd30ae10005000400030006000200050010
0xae00ade0adc0ada0ad80ad60ad40ad20ad00ace0acc0aca0ac80ac60ac40ac20ac00abe0a720a700abc0aba0ab80ab60a7a0a780ab40ab20a940a920ae300000011
0xab00ae5004c004a003b0016001f000200030012 0xae20ae7004c004a003b0016001d000200030012
0xa8e0ae7004c004a003b0016000b000200030012 0xab00a7d004b003b0006001f000200030012 0x37d0aef0003000200050001000800050010
0xdd0af10005000100030002000800050010 0xe50af10005000100030002000800050010 0x37d0af30004000200050001000800050010
0xaf50005000100040002000800050010 0x37b0af70004000200030001000800050010 0xaf90003000100040002000800050010
0xe50afb0004000500030001000800050010 0xe10afb0004000500030001000800050010 0xafd0003000100040005000800050010
0xe50aff0004000500030002000800050010 0xe10aff0004000500030002000800050010 0x37d0b010003000200040005000800050010
0xb000afe0afc0afa0af80af60af40af20af00aee0b0300000011 0xb020b09005b002b000a0007000800030012
0xe50b0b0005000400060003000800050010 0x39d0b0b0005000400060003000800050010 0x3790b0b0005000400060003000800050010
0xdf0b0d0006000300050004000800050010 0x9580cfb0002000100040000000000130004000000080027
0x9640cfd0004000000020001000000130004000000080027 0x95c0d0d0005000100060000000000130004000000080027
0x9620d0f0006000000050001000000130004000000080027 0x9580cff0002000100060000000000130004000000080027
0x9680d010006000000020001000000130004000000080027 0x9580d110002000100050000000000130004000000080027
0x9660d130005000000020001000000130004000000080027 0x95c0d150005000400060000000000130004000000080027
0x95a0d170002000400050000000000130004000000080027 0x9660d190005000000020004000000130004000000080027
0x95e0d1b0002000600050000000000130004000000080027 0x9660d1d0005000000020006000000130004000000080027
0x9600d1f0005000400060001000000130004000000080027 0x9600d210002000400050001000000130004000000080027
0x9660d230005000100020004000000130004000000080027 0x9620d250002000600050001000000130004000000080027
0x9660d270005000100020006000000130004000000080027 0x9640d290005000400020006000000130004000000080027
0xd280d260d240d220d200d040d1e0d1c0d1a0d180d160d020d140d120d100d000cfe0d0e0d0c0cfc0cfa0d0a0d080cf80d2b0006000000130004000000050028
0xd0607a80976097409720d2c096a03e70010003600000013000400060018
0xd2a07a8097609740972096f0d2d096a00010012002600000013000400060018 0x9940d2f00060001000400000000000f0005000000080027
0x98c0d3100040000000600010000000f0005000000080027 0x9920d3300050001000400000000000f0005000000080027"

/-- Rows, chunk 5. -/
noncomputable def rowsCore5 : List Nat := nats% "
0x8a016900000015 0x56016b00000015 0x168016a016c00000015 0x43016f00000015 0x49017100000015 0x16e0170017200000015
0x1770175009a008d00140012000d000200000005000e 0xa3004d017800000015 0x179017b00000015 0x4a017d00000015 0x4c017f00000015
0x17c017e018000000015 0x1c018300000015 0x122018500000015 0x1820184018600000015
0x188008a00af000300020001000000010005000e 0xb00016018b000d00020001000000010005000e
0xae00120191000d00020001000000010005000e 0x4019300000015 0xae019500000015 0x1920194019600000015
0x197008800b9000f00020001000000010005000e 0xe019900000015 0xc019b00000015 0x198019a019c00000015
0xe018a042f0010000d00010000000d0005000e 0x20043500000015 0x1e043700000015 0x4340436043800000015 0x4e043b00000015
0x66043d00000015 0x43a043c043e00000015 0x4e044100000015 0x66044300000015 0x4400442044400000015
0x42a034a01f3000f000700020001000d0005000e 0x42a044900000015 0x36044b00000015 0x448044a044c00000015 0x4a045300000015
0x42a045500000015 0x4520454045600000015 0x4460422042500110010000f0002000d0005000e
0x432043004470014001300110002000d0005000e 0x4260450044e042900140013000e0005000d0005000e 0x68045900000015
0x5e045b00000015 0x458045a045c00000015 0x68045f00000015 0x5e046100000015 0xa70097060a00000015 0x60b060d00000015
0xe405f2060c03e7001000000008000000010006001f 0xe2060f00000015 0xe4061100000015 0x60e0610061200000015
0x613061405d603e7001000010008000000010006001f 0xe4061700000015 0xe2061900000015 0x6160618061a00000015
0x61b05fc060603e7001000020008000000010006001f 0xe4061f00000015 0xe2062100000015 0x61e0620062200000015
0x623062400a703e7001000080008000000010006001f 0xe4062700000015 0xe2062900000015 0x6260628062a00000015
0x37b00a7062c00000015 0x62d062f00000015 0x62b0608062e03e70010000b0008000000010006001f 0xe4063100000015
0xe2063300000015 0x6300632063400000015 0x37d00a7063600000015 0x7f708a100120000000f0005000000050024
0x8a2087f07f707b007ae0001000100120000000f0005000100070024 0x8a4083907f9083607c003e7000100130002000f0005000100070024
0x8a607d307f507d007ce0001000100100008000f0005000100070024
0x8a90344034207cd05420540002d000003e700060000000f0005000200080024
0x8ab0572057407f505420540002d000003e700100000000f0005000200080024
0x8a90594059207f705420540002d000003e700120000000f0005000200080024
0x8ac011507f701000102002103e703e700120002000f0005000200080024
0x8ae059107f7010a01080026000103e700120003000f0005000200080024 0x89b08b10012000000110005000000050024
0x8b4088d089108b20898000100010009000500110005000100070024 0x82708b70012000000130005000000050024
0x8b807f100530860085e000103e70010000e00130005000100070024
0x8bb05720574005305a005a2002d000000010010000000130005000200080024
0x8bd05720574005305a005a2002d000000010010000000130005000200080024 0x8c108bf000100130005000400040024
0x8bf00cc00ca0881010a0108001e000000010002000100130005000200080024
0x8c000e9088f010a0108001e03e700010009000100130005000200080024
0x8be01070827010a0108001e03e703e70012000100130005000200080024 0x6d806d408c200000015 0x8c306e708c400000015
0x8c60352000d000800270003002c 0x8c8050e000f000d00270003002c 0x32308ca034b000d000600270003002c 0x6d108cd00000015
0x39f0b0d0006000300050004000800050010 0xb0c0b0a0b0f00000011 0xae90006000100040000000800050010
0x2ff0aeb0004000000060001000800050010 0xb110005000100040000000800050010 0x3750b130004000000050001000800050010
0xb150003000100040000000800050010 0xc30b170004000000030001000800050010 0x3790b190005000100060000000800050010
0x3750b1b0006000000050001000800050010 0x3810b1d0003000100060000000800050010 0xc30b1f0006000000030001000800050010
0xe30b050003000100050000000800050010 0xc30b070005000000030001000800050010 0x3790b210005000400060000000800050010
0x3750b230006000000050004000800050010 0x3810b250003000400060000000800050010 0xc30b270006000000030004000800050010
0xe30b290003000400050000000800050010 0xc30b2b0005000000030004000800050010 0xe30b2d0003000600050000000800050010
0xc30b2f0005000000030006000800050010 0x3790b310005000400060001000800050010 0xb330006000100050004000800050010
0x3810b350003000400060001000800050010 0x98c0d3500040000000500010000000f0005000000080027
0x9840d3700020001000400000000000f0005000000080027 0x98c0d3900040000000200010000000f0005000000080027
0x9960d3b00050001000600000000000f0005000000080027 0x9900d3d00060000000500010000000f0005000000080027
0x9840d3f00020001000600000000000f0005000000080027 0x9900d4100060000000200010000000f0005000000080027
0x9840d4300020001000500000000000f0005000000080027 0x98e0d4500050000000200010000000f0005000000080027
0x9960d4700050004000600000000000f0005000000080027 0x9940d4900060000000500040000000f0005000000080027
0x9840d4b00020004000600000000000f0005000000080027 0x9940d4d00060000000200040000000f0005000000080027
0x9840d4f00020004000500000000000f0005000000080027 0x9920d5100050000000200040000000f0005000000080027
0x9840d5300020006000500000000000f0005000000080027 0x9960d5500050000000200060000000f0005000000080027
0x9960d5700050004000600010000000f0005000000080027 0x9940d5900060001000500040000000f0005000000080027
0x9880d5b00020004000600010000000f0005000000080027 0x9940d5d00060001000200040000000f0005000000080027
0x9880d5f00020004000500010000000f0005000000080027 0x9920d6100050001000200040000000f0005000000080027
0x9880d6300020006000500010000000f0005000000080027 0x9960d6500050001000200060000000f0005000000080027"

/-- Rows, chunk 6. -/
noncomputable def rowsCore6 : List Nat := nats% "
0xbc019d001000020001000000010005000e 0x2019f00000015 0x401a100000015 0x19e01a001a200000015 0xae01a500000015
0x1e01a700000015 0x1a401a601a800000015 0xba01ab00000015 0x1201ad00000015 0x1aa01ac01ae00000015 0x1601b100000015
0x1201b300000015 0x1b001b201b400000015 0x1601b700000015 0x1201b900000015 0x1b601b801ba00000015 0x801bd00000015
0x601bf00000015 0x1bc01be01c000000015 0x1a301c1016d01c20011000f0006000000010005000e 0xb801c500000015 0x3601c700000015
0x1c401c601c800000015 0xb800b40189000f00080003000100010005000e 0x1001cb00000015 0x45e0460046200000015
0x2b9045704650001000f000200000017000d0006000f 0x1a046d00000015 0x18046f00000015 0x46c046e047000000015 0x74047300000015
0x76047500000015 0x4720474047600000015 0x1e047900000015 0x20047b00000015 0x478047a047c00000015 0x16047f00000015
0x12048100000015 0x47e0480048200000015 0x20048500000015 0x1e048700000015 0x4840486048800000015
0xfc02d3048b03250013000600030000000e0005000e 0x47704710335048a0013001100060000000e0005000e 0xf8048f00000015
0x36049100000015 0x48e0490049200000015 0x24049500000015 0x22049700000015 0x4940496049800000015 0x637063900000015
0x635063a063803e70010000d0008000000010006001f 0xcc063f00000015 0xca064100000015 0x63e0640064200000015 0xcc064500000015
0xca064700000015 0x6440646064800000015 0x34f01dd064a00000015 0x64b064d00000015
0xcc061c064c03e7000f00070007000200010006001f 0xc100b9064e00000015 0x64f065100000015 0xc900b9065200000015
0x653065500000015 0xca065700000015 0xcc065900000015 0x6560658065a00000015 0xca00cc065c00000015 0x10700c1065e00000015
0x65f066100000015 0x10a066500000015 0x108066700000015 0x6640666066800000015 0x108066b00000015 0x67308cf00000015
0x8c508d100000015 0x6d908d100000015 0x12108d300000015 0x1dd08d500000015 0xdd08d700000015 0x36d08d900000015
0x34f08db00000015 0x8df08d008dc00000015 0x8dd08e100000015 0x8c708ce08e200000015 0x8e308e500000015
0x8c908ce08e600000015 0x8e708e900000015 0x8cb08cc08ea00000015 0x8eb08ed00000015 0x60108ef00000015 0x6b708f100000015
0x6db08f300000015 0x68708f500000015 0x9d08f700000015 0x1f308f900000015 0x37d08fb00000015 0x6ec08fd00000015
0x46408fc08fe00000015 0xb370006000100030004000800050010 0xe30b390003000400050001000800050010
0xb3b0005000100030004000800050010 0xe30b3d0003000600050001000800050010 0x3790b3f0005000100030006000800050010
0xe30b410003000600050004000800050010 0x3790b430005000400030006000800050010
0xb420b400b3e0b3c0b3a0b380b360b340b320b300b2e0b2c0b2a0b280b260b240b220b200b060b040b1e0b1c0b1a0b180b160b140b120b100aea0ae80b4500000011
0xb440b47005a005c002b001a001d000800030012 0xb020b47005a005c002b001a0007000800030012
0xb0e0aed005d002b000a001f000800030012 0x4230b490005000400060003000d00050010 0x4310b490005000400060003000d00050010
0x4330b490005000400060003000d00050010 0x4250b4b0006000300050004000d00050010 0xb4a0b480b4d00000011
0xb4c0b4f00130014001f000d00030012 0x4230b690005000000030002000f00050010 0x1030b690005000000030002000f00050010
0xb680b660b6b00000011 0xb6a0b650063000500220004000f00030012 0xd90b6d0006000200050001000f00050010
0x10d0b6f0005000100060002000f00050010 0xd90b710004000200050001000f00050010 0x1070b730005000100040002000f00050010
0x9940d6700020006000500040000000f0005000000080027 0x9960d6900050004000200060000000f0005000000080027
0xd680d660d640d620d600d5e0d5c0d5a0d580d560d540d520d500d4e0d4c0d4a0d480d460d440d420d400d3e0d3c0d3a0d380d360d340d320d300d2e0d6b00060000000f0005000000050028
0xd6a08a009a809a609a2099f099b002100190000000f000500050018 0x9b20d6d00060001000200000001000f0005000000080027
0x9aa0d6f00020000000600010001000f0005000000080027 0x9b00d7100050001000200000001000f0005000000080027
0x9aa0d7300020000000500010001000f0005000000080027 0x9ae0d7500030001000200000001000f0005000000080027
0x9aa0d7700020000000300010001000f0005000000080027 0x9b00d7900050001000600000001000f0005000000080027
0x9aa0d7b00060000000500010001000f0005000000080027 0x9ae0d7d00030001000600000001000f0005000000080027
0x9ba0d7f00060000000300010001000f0005000000080027 0x9ae0d8100030001000500000001000f0005000000080027
0x9b80d8300050000000300010001000f0005000000080027 0x9ac0d8500050002000600000001000f0005000000080027
0x9bc0d8700060000000500020001000f0005000000080027 0x9ac0d8900030002000600000001000f0005000000080027
0x9ba0d8b00060000000300020001000f0005000000080027 0x9ac0d8d00030002000500000001000f0005000000080027
0x9b80d8f00050000000300020001000f0005000000080027 0x9b20d9100030006000500000001000f0005000000080027
0x9b80d9300050000000300060001000f0005000000080027 0x9b40d9500050002000600010001000f0005000000080027"

/-- Rows, chunk 7. -/
noncomputable def rowsCore7 : List Nat := nats% "
0x1401cd00000015 0x1ca01cc01ce00000015 0x3c01d100000015 0xb801d300000015 0x1d001d201d400000015 0x3c01d700000015
0x3a01d900000015 0x1d601d801da00000015 0xc000cc00040003000000020004000d 0x1e000d000050003000000020004000d
0xd000ca01e900050004000300020004000d 0x1ea00d400cb00060004000300020004000d 0xc0008d000300020001000000020005000e
0xca0004008d000f00020001000000020005000e 0xcc0002008f000f00020001000000020005000e
0x4008e00cd000f00020001000000020005000e 0xce000e00af001000020001000000020005000e
0xd0000c00b1001000020001000000020005000e 0xd000ae000f001000020001000000020005000e 0x401f500000015 0x201f700000015
0x1f401f601f800000015 0xc2008e01dd000800070001000000020005000e 0xe01fb00000015 0xca01fd00000015 0x22049b00000015
0x24049d00000015 0x49a049c049e00000015 0x49f0499012f000e000800050001000e0005000e 0x46a04a100000015 0x3404a300000015
0x4a004a204a400000015 0xfc0493048d00130010000f0002000e0005000e 0x468049300ff00130010000f0002000e0005000e
0x47d001604a70001000e000d00010017000e0006000f 0x66048904a900010014000e00010017000e0006000f
0xb800d800a3000200010000000f0004000d 0xca040000b9000300020000000f0004000d 0xca00ba03f3000300020000000f0004000d
0x30400fa00b9000600020000000f0004000d 0x2c600cc000400030000000f0004000d 0xcc02c5000400030000000f0004000d
0x2f0010000cd000500030000000f0004000d 0x10800f000f9000600040002000f0004000d 0x1000106000500040003000f0004000d
0x2e200cc00b90004000200010000000f0005000e 0xca01af042b000d000200010000000f0005000e 0x404af00000015 0xca04b100000015
0x4ae04b004b200000015 0x10a066d00000015 0x66a066c066e00000015 0x64905fe0660000100120002000f000300010006001f
0x34f00dd067400000015 0x675067700000015 0x34700dd067800000015 0x679067b00000015
0xe40602067a0001001000070008000700010006001f 0x34c067d00000015 0xe0067f00000015 0x67c067e068000000015
0x37d034f068200000015 0x683068500000015 0x681068606840001000f000d0008000700010006001f
0xcc0688064c000100070002000f000700010006001f 0xe006720676000100080007000f000700010006001f 0xde068b00000015
0xe0068d00000015 0x68a068c068e00000015 0x68f069000d9000100080006000f000800010006001f 0x423030d069200000015
0x693069500000015 0x382069700000015 0xd6069900000015 0x6960698069a00000015 0x6ea090100000015 0x4660900090200000015
0x42a0422090400000015 0x423090700000015 0x5f3090900000015 0x615090b00000015 0x5fd090d00000015 0x6dd090f00000015
0x603091100000015 0x6e1091300000015 0x609091500000015 0x63b091700000015 0x63d091900000015 0xa7091b00000015
0xd1091d00000015 0xe200e4091e00000015 0x91f06f1092000000015 0x921092300000015 0x6f4092500000015 0x5780924092600000015
0x6f2092900000015 0x5760928092a00000015 0x101092d00000015 0x63d092f00000015 0x663093100000015
0xd90b750004000200060001000f00050010 0x10b0b770006000100040002000f00050010 0x10d0b790004000500060001000f00050010
0xdf0b7b0006000100040005000f00050010 0x10b0b7b0006000100040005000f00050010 0x10d0b7d0004000500060002000f00050010
0xf10b7f0006000200040005000f00050010 0xb7e0b7c0b7a0b780b760b740b720b700b6e0b6c0b8100000011
0xb800b8300630004000200230027000f00030012 0x4230b8d0005000100020000000f00050010 0xa30b8f0002000000050001000f00050010
0x4010b910003000100020000000f00050010 0xa30b930002000000030001000f00050010 0xcd0b950003000100050000000f00050010
0x1010b950003000100050000000f00050010 0xa30b970005000000030001000f00050010 0xcd0b670003000200050000000f00050010
0x1010b670003000200050000000f00050010 0x34f0b870003000200050001000f00050010 0x4230b890005000100030002000f00050010
0xb880b860b680b660b960b940b920b900b8e0b8c0b9900000011 0xb980b8500630004000200230005000f00030012
0xb800b650063000300220027000f00030012 0xb980b650063000300220005000f00030012 0xdf0b510006000100040000000f00050010
0x9bc0d9700060001000500020001000f0005000000080027 0x9b40d9900030002000600010001000f0005000000080027
0x9ba0d9b00060001000300020001000f0005000000080027 0x9b40d9d00030002000500010001000f0005000000080027
0x9b80d9f00050001000300020001000f0005000000080027 0x9b60da100030006000500010001000f0005000000080027
0x9b80da300050001000300060001000f0005000000080027 0x9bc0da500030006000500020001000f0005000000080027
0x9b80da700050002000300060001000f0005000000080027
0xda60da40da20da00d9e0d9c0d9a0d980d960d940d920d900d8e0d8c0d8a0d880d860d840d820d800d7e0d7c0d7a0d780d760d740d720d700d6e0d6c0da900060001000f0005000000050028
0xda808a009c609c409c209c109bf002100150001000f000500050018 0x9c80dab0003000200050000000000110005000000080027
0x9d00dad0005000000030002000000110005000000080027 0xdac0daa0daf0004000000110005000000050028
0xdae08b009de09da09d809d609d403e70020000400000011000500060018
0x9ec09eb09e109f009e609f60db103e700020000000000b1000100000007002a
0xdb008b009dc09da09d809d609d403e700000034000000b1000100060029 0x9fe0db30004000200060000000000130005000000080027
0xa020db50003000200060000000000130005000000080027 0x9f80db70006000000030002000000130005000000080027
0xa000db90003000200040000000000130005000000080027 0x9f80dbb0004000000030002000000130005000000080027
0x9fa0dbd0004000000030006000000130005000000080027 0x9fe0dbf0004000200030006000000130005000000080027
0xdbe0dbc0dba0db80db60db40db20dc10005000000130005000000050028"

/-- Rows, chunk 8. -/
noncomputable def rowsCore8 : List Nat := nats% "
0x1fa01fc01fe00000015 0xcd000d020000000015 0x201020300000015 0xce020500000015 0x4020700000015 0x2040206020800000015
0x2020b00000015 0x4020d00000015 0x20a020c020e00000015 0x2021100000015 0x4021300000015 0x2100212021400000015
0xd2021700000015 0xe021900000015 0x2160218021a00000015 0x1f0021d00000015 0xe021f00000015 0x21c021e022000000015
0xcc008c0009000f00040002000000020005000e 0x14022300000015 0x10022500000015 0x2220224022600000015
0x22901530017000d00070002000000020005000e 0xca022b00000015 0x12022d00000015 0x4b300a2000f000200010000000f0005000e
0x10201ff00bb0010000200010000000f0005000e 0x10200b802020010000200010000000f0005000e
0x1ff00b801010010000200010000000f0005000e 0x2c400a2034f0007000300010000000f0005000e
0x10000ba02e60010000400010000000f0005000e 0x1c30147032e0011000600010000000f0005000e 0xdf000504b400000015
0x4b504b700000015 0xa204b6000f000800010000000f0005000e 0x10204b900000015 0x404bb00000015 0x4b804ba04bc00000015
0x204bf00000015 0x10204c100000015 0x4be04c004c200000015 0x10a04c500000015 0xe04c700000015 0x4c404c604c800000015
0x40000e8024500a3000b000900020000000f0005000e 0x10000cc04010010000b00020000000f0005000e 0x10b002104ca00000015
0x4cb04cd00000015 0x10804cf00000015 0x1e04d100000015 0x69b060006940001000d0006000f000800010006001f 0xe0069d00000015
0xde069f00000015 0x69c069e06a000000015 0x6a1030806a30001000f0006000f000800010006001f 0x37606a500000015
0x39c06a700000015 0x6a406a606a800000015 0x37606ab00000015 0x39c06ad00000015 0x6aa06ac06ae00000015 0x38206b100000015
0xe006b300000015 0x6b006b206b400000015 0x6b506b604230001000d0008000f000800010006001f 0x101037306b800000015
0x6b906bb00000015 0xe406bd00000015 0xe206bf00000015 0x6bc06be06c000000015
0x6c1063c06ba00010010000e000f000800010006001f 0xe006c300000015 0x10006c500000015 0x10100df06c400000015
0x6c506c700000015 0x6df093300000015 0xa7093500000015 0xd1093700000015 0x921093900000015 0x101093d00000015
0x725065d093e00000015 0x9050727094000000015 0xde0942002b000f0008004f0003002c 0x6f9094500000015 0x6fb094700000015
0x703094900000015 0xb9094b00000015 0x93f094d00000015 0x113094f00000015 0x941095100000015 0x101095300000015
0x4300450095400000015 0x3410372095700080006008e0003002c 0x781095900000015 0x78d095b00000015 0x793095d00000015
0x79f095f00000015 0x769096100000015 0x76b096300000015 0x7a7096500000015 0x10b0b510006000100040000000f00050010
0xa30b530004000000060001000f00050010 0xf10b550002000100040000000f00050010 0xa30b570004000000020001000f00050010
0xbb0b590002000100060000000f00050010 0xf90b590002000100060000000f00050010 0xa30b5b0006000000020001000f00050010
0xbb0b5d0002000400060000000f00050010 0xf90b5d0002000400060000000f00050010 0x2c70b5f0006000000020004000f00050010
0x10b0b5f0006000000020004000f00050010 0xd90b610002000400060001000f00050010 0xdf0b630006000100020004000f00050010
0x10b0b630006000100020004000f00050010 0xb620b600b5e0b5c0b5a0b580b560b540b520b500b9d00000011
0xb9c0b9f00620060000500320036000f00030012 0xf90ba10004000200060000000f00050010 0x1090ba10004000200060000000f00050010
0xb90ba30006000000040002000f00050010 0x4ad0ba50003000200060000000f00050010 0xb90ba70006000000030002000f00050010
0xba90003000200040000000f00050010 0xb90bab0004000000030002000f00050010 0xbad0003000600040000000f00050010
0x3050baf0004000000030006000f00050010 0xdc008b60a120a100a0e0a0b0a070021003400000013000500050018
0xa1a000103e7000100000003000000060014 0xa20000103e7000100100013000000060014 0xa56000103e7000000000005000100060014
0xa58000403e7000200200025000100060014 0xa7c000203e7000000000006000200060014 0xaaa00020001000000040006000200060014
0xa900002000100000004000e000200060014 0xaa8000203e700000008000e000200060014 0x6b0ae4000203e7000000000016000200060014
0x35d0ae400020001000700000016000200060014 0xae6000403e7000100140016000200060014 0xaec0002000100000000000a000800060014
0xb08000203e700000008000a000800060014 0xb46000803e700060018001a000800060014 0xb4e00040001000100000014000d00060014
0xb6400020001000200000022000f00060014 0xb9a000203e7000200200022000f00060014 0x330b82000103e7000100000023000f00060014
0x590b82000103e7000600000023000f00060014 0x190b82002003e7001300000023000f00060014
0xb84000203e7000200220023000f00060014 0xb8a000203e7000200200023000f00060014 0x4d0b9e00020001000200000032000f00060014
0x5b0b9e00020001000800000032000f00060014"

/-- Rows, chunk 9. -/
noncomputable def rowsCore9 : List Nat := nats% "
0x22a022c022e00000015 0xce023100000015 0x12023300000015 0x2300232023400000015 0x23501f20010000d0002000000020005000e
0x16023700000015 0x12023900000015 0x2360238023a00000015 0x23b023c022701f30012000d0002000000020005000e 0xca024100000015
0xcc024300000015 0x2400242024400000015 0xca024700000015 0xcc024900000015 0x2460248024a00000015 0xce024d00000015
0x6a024f00000015 0x24c024e025000000015 0x6c025300000015 0x6a025500000015 0x2520254025600000015 0x6c025900000015
0x6a025b00000015 0x258025a025c00000015 0xc801a900c1000e00030002000100020005000e 0x4ce04d004d200000015
0x10802f000a402de0013000400030000000f0005000e 0x102042202f10010000d00040000000f0005000e 0x10004d500000015
0x23e04d700000015 0x4d404d604d800000015 0xf000e000d9000c000800060000000f0005000e
0x10a038f00d90013000800060000000f0005000e 0xf800f200d7000e000c00060000000f0005000e
0x10800e000f30013000c00080000000f0005000e 0x10a00de00f10013000c00080000000f0005000e
0x4d300f800df0013000e00080000000f0005000e 0xf800e004cc0013000e00080000000f0005000e
0xcc01cf0423000d000500020001000f0005000e 0xca0351000f000700020001000f0005000e 0x34e00ca000f000700020001000f0005000e
0x2c00ca00df000f000800020001000f0005000e 0x2e00cc00e1000f000800020001000f0005000e 0x10004db00000015 0x2e04dd00000015
0x4da04dc04de00000015 0x10b002d04e000000015 0x4e104e300000015 0x10804e500000015 0x2e04e700000015 0x6c206c406c600000015
0xe006c900000015 0x10206cb00000015 0x6c806ca06cc00000015 0xe2066206c600010010000f000f000800010006001f
0x6ce067005ef0005000400010000000100050022 0x5ec06890003000100000002000100050022
0x6a206d006910004000300010006000100050022 0x6d206890003000100000007000100050022 0x6d606d50005000300010007000100050022
0x2c05ee06730003000100000008000100050022 0x6da0601000500020001000d000100050022
0x5fa05f006d70003000100000010000100050022 0x6dc05fd0005000300000010000100050022 0x6e006030005000300010010000100050022
0x6de06630005000400030010000100050022 0x6e200c305ed009600940010000103e70002000300000001000200080024
0x6e300e400e205f1009600940010000000010010000300000001000200080024 0x61d06e5000f000000070001000000050024
0x6e606cf06d306d406d803e703e70000000900070001000100070024 0x6b706e900080000000d0001000000050024
0x6eb03d003d206b704640466002e0000000100080004000d0001000200080024
0x6ed03d003d206b704640466002e0000000100080004000d0001000200080024 0x62506ef0008000000100001000000050024
0x6f0062500e400e20010000103e70008000300100001000200080024 0x773096700000015 0x775096900000015 0x59f096b00000015
0x7aa096d00000015 0x5a4096c096e00000015 0x95507ad097000000015 0x971097300000015 0xff097500000015 0x11f097700000015
0x7b007ae097800000015 0x83607c0097a00000015 0x8b20898097c00000015 0x7d007ce097e00000015 0x860085e098000000015
0x97908a3098200000015 0x7b3098500000015 0x97b08a5098600000015 0x7cd098900000015 0x97f08a7098a00000015
0x98b098d00000015 0x7db098f00000015 0x7e3099100000015 0x7f7099300000015 0x7f9099500000015 0x65099700000015
0x1090baf0004000000030006000f00050010 0xbb10003000600040002000f00050010 0xf90bb30004000200030006000f00050010
0x1090bb30004000200030006000f00050010 0xbb20bb00bae0bac0baa0ba80ba60ba40ba20ba00bb500000011
0xbb40bb700620060000500320034000f00030012 0x2f10bbb0005000200060000000f00050010 0x10d0bbb0005000200060000000f00050010
0xb90bbd0006000000050002000f00050010 0xcd0ba50003000200060000000f00050010 0xb90b690005000000030002000f00050010
0xcd0bbf0003000600050000000f00050010 0x1010bbf0003000600050000000f00050010 0x10d0bc10005000000030006000f00050010
0x1030bc10005000000030006000f00050010 0x4010bc30003000600050002000f00050010 0x10d0bc50005000200030006000f00050010
0x1030bc50005000200030006000f00050010 0xbc40bc20bc00bbe0b680b660ba60ba40bbc0bba0bc700000011
0xbc60bb900620060000500320014000f00030012 0xf90b750004000200060001000f00050010 0x1090b750004000200060001000f00050010
0xdf0b770006000100040002000f00050010 0xb760b740bc900000011 0xb9c0bcb006200600004000200330036000f00030012
0x210b9e00100001000e00000032000f00060014 0xbb6002003e7001000300032000f00060014 0xbb8002003e7001000100032000f00060014
0x4d0bca000203e7000200320033000f00060014 0x210bca001003e7000e00320033000f00060014
0x4c004a0bcc001203e7000200300033000f00060014 0xd0bce002003e7001000100033000f00060014
0x190bce002003e7001300100033000f00060014 0xbd600040001000200000024001000060014 0xbf2000403e7000200200024001000060014
0x30bf0002003e7000f00000025001000060014 0xbdc000403e7000200200025001000060014 0xbf4000803e7000c0028002c001000060014
0xc4600080001000800000028001300060014 0xc4a000803e7000800200029001300060014 0xc7400040001000b0008002c001300060014
0xc8c000403e700010008000c001800060014 0x54c054e008e008c0102010000cc00ca042e042400b000ae018a01900000001b
0x11e011c00960094010a010800e000de00fe00fc030c0308030603240000001b"

/-- Rows, chunk 10. -/
noncomputable def rowsCore10 : List Nat := nats% "
0xca01dc000f00070002000100020005000e 0xca01df000f00070002000100020005000e 0xcc025f00000015 0x2e026100000015
0x25e0260026200000015 0x26300c2000f00080002000100020005000e 0xcd0039026400000015 0x265026700000015 0xca026900000015
0x36026b00000015 0x268026a026c00000015 0x3c026f00000015 0xcc027100000015 0x26e0270027200000015 0x3c027500000015
0xd0027700000015 0x2740276027800000015 0xd2027301e40013000f000c000200020005000e
0x1ec00ce00cd00110010000f000200020005000e 0xd200d0026600130010000f000200020005000e
0xd2026d00cf00130010000f000200020005000e 0xd200cc01e700130012000f000200020005000e
0x1e600ca00d300130012000f000200020005000e 0x1ee00ce01e7001400120010000200020005000e
0x1ee00d401ed001400130011000200020005000e 0x4e404e604e800000015 0x10004eb00000015 0x3604ed00000015
0x4ea04ec04ee00000015 0x10404f100000015 0x3604f300000015 0x4f004f204f400000015
0x44d01c902f20013000d00040001000f0005000e 0x10804f700000015 0x10a04f900000015 0x4f604f804fa00000015
0x4fb04fd003300130011000f0001000f0005000e 0x101001504fe00000015 0x4ff050100000015 0x10050300000015 0x102050500000015
0x5020504050600000015 0x507042200cd0010000d00050002000f0005000e 0x42200ca05000010000d00050002000f0005000e
0x3c050900000015 0x100050b00000015 0x508050a050c00000015 0x50f022f0017000f000d00070002000f0005000e
0x10000e800cd0010000f00090002000f0005000e 0x60051100000015
0x6f3036e036c060305780576002e000003e70007000400100001000200080024
0x6f5036e036c060305780576002e000003e70007000400100001000200080024
0x6f7008c008e067101e601e80005000003e70000000200120001000200080024
0x6f605ff01e601e8000503e700010002000200120001000200080024 0x64306fa06500001000f00030002000100020006001f
0xcc06fd00000015 0xca06ff00000015 0x6fc06fe070000000015 0x701070206540001000f000e0002000100020006001f
0x2e301e1070400000015 0x705070700000015 0xca0708070603e7000f00040004000200020006001f
0x65b06f804010001000f0002000b000200020006001f 0x2f0070b00000015 0x2e2070d00000015 0x70a070c070e00000015
0x422071100000015 0x42a071300000015 0x7100712071400000015 0x430071700000015 0x450071900000015 0x7160718071a00000015
0x400071d00000015 0x55a071f00000015 0x71c071e072000000015 0x8aa099900000015 0x5420998099a00000015 0x8a8099d00000015
0x540099c099e00000015 0x8ad07f309a000000015 0x9a109a300000015 0x8af086509a400000015 0x10b09a700000015
0x10d09a900000015 0x98309ab00000015 0x7b309ad00000015 0x98709af00000015 0x7c509b100000015 0x84709b300000015
0x7cd09b500000015 0x7e309b700000015 0x7f509b900000015 0x86309bb00000015 0x5109bd00000015 0x542099c09be00000015
0x540099809c000000015 0x10109c300000015 0x9a509c500000015 0x10d09c700000015 0x87309c900000015
0xbb40bcd006200600004000200330034000f00030012 0xb800bcf006200600004000200330027000f00030012
0xbc60bcf006200600004000200330014000f00030012 0xb980bcb006200600004000200330005000f00030012
0xb800bb900620060000300320027000f00030012 0xb980b9f00620060000300320005000f00030012
0xb9c0b650061000500220036000f00030012 0xbb40b9b0061000500220034000f00030012 0xbc60b650061000500220014000f00030012
0xbc80b8300610004000200230037000f00030012 0xb9c0b8500610004000200230036000f00030012
0xbb40b8b00610004000200230034000f00030012 0xbc60b8300610004000200230014000f00030012
0xbc80b650061000300220037000f00030012 0xd10bd10003000100040000001000050010 0x1010bd10003000100040000001000050010
0xa70bd30004000000030001001000050010 0xe50bd30004000000030001001000050010 0xcf0bd30004000000030001001000050010
0xbd20bd00bd500000011 0xbd40bd70069000f00240002001000030012 0xbdf0003000200050001001000050010
0x42f0be10005000100030002001000050010 0x5490be10005000100030002001000050010 0x1150bd90004000200050001001000050010"

/-- Rows, chunk 11. -/
noncomputable def rowsCore11 : List Nat := nats% "
0xc4027b00000015 0x54027d00000015 0x27a027c027e00000015 0x60028100000015 0x62028300000015 0x2800282028400000015
0x50028700000015 0x64028900000015 0x2860288028a00000015 0xcc028b028501ef0014000f000d000400020005000e
0xd0026d00d500130010000f000400020005000e 0xc30069028c00000015 0x28d028f00000015 0x5e029100000015 0xca029300000015
0x2900292029400000015 0x5e029700000015 0xcc029900000015 0x2960298029a00000015 0x60029d00000015 0x1de029f00000015
0x29c029e02a000000015 0xd400ca01e200c30013000f0009000800020005000e 0xd0029500c600c30010000f000a000800020005000e
0xd4029b00d100130010000f000800020005000e 0xca051300000015 0x5100512051400000015 0x4a051700000015 0x4c051900000015
0x5160518051a00000015 0x4a051d00000015 0x104051f00000015 0x51c051e052000000015 0x4ac010200110010000f0002000f0005000e
0x10204ab00110010000f0002000f0005000e 0x108010600130012000f0002000f0005000e 0x4f5010001090013001200100002000f0005000e
0x10c010201070014001200100002000f0005000e 0x10a04d902fb03e00013001000090004000f0005000e 0x102052300000015
0x100052500000015 0x5220524052600000015 0x527040e02e203e90010000f000a0004000f0005000e
0x10003e700d800df0010000900080006000f0005000e 0x350052900000015 0x62052b00000015 0x528052a052c00000015
0x5c052f00000015 0x5a053100000015 0x52e0530053200000015 0x6fb072300030000000f0002000000050024
0x72400c106fb00cc00ca00040001000100030001000f0002000200080024
0x72602e90709042a0422001b03e7000100040004000f0002000200080024 0xe0072900000015 0xde072b00000015 0x728072a072c00000015
0xde072f00000015 0xe0073100000015 0x72e0730073200000015 0x73306a9073503e70013000f0008000600030006001f
0x72d06af073703e70013000f0008000600030006001f 0x3ef00db073800000015 0x739073b00000015 0x3f0073d00000015
0x30e073f00000015 0x73c073e074000000015 0x450074300000015 0x430074500000015 0x7420744074600000015 0x430074900000015
0x450074b00000015 0x748074a074c00000015 0x7470751074f0001000e000d0013000800030006001f 0x450075300000015
0x430075500000015 0x97d08b509ca00000015 0x9cb09cd00000015 0x8b309cd00000015 0x89509cf00000015 0x89709d100000015
0x81509d300000015 0x57f09d500000015 0x4ad09d700000015 0x56509d900000015 0x11909db00000015
0x9df09dd0004000000000011000500050025 0x9e004fc000f000100b10003002c 0x9e2059c0013000100b10003002c
0x9e309d209e400000015 0x9e509e700000015 0x9eb09cc09e800000015 0x9e909ed00000015 0x9e109d209ee00000015
0x9ef09f100000015 0x4a509f2018f000e000100b10003002c 0x9f309ce09f400000015 0x9f509f700000015 0x7bf09f900000015
0x89d09fb00000015 0x98108b909fc00000015 0xdb0bdb0005000100040002001000050010 0x42f0bdb0005000100040002001000050010
0xe50be30004000200030001001000050010 0x1030be30004000200030001001000050010 0xdb0be50003000100040002001000050010
0x3ff0be50003000100040002001000050010 0xe50be70004000500030001001000050010 0x1030be70004000500030001001000050010
0xbe90003000100040005001000050010 0x4050beb0004000500030002001000050010 0x1030beb0004000500030002001000050010
0xbed0003000200040005001000050010 0xbec0bea0be80be60be40be20bda0bd80be00bde0bef00000011
0xbee0bdd0069000e000c00250007001000030012 0xbd40bf10069000e000c00250002001000030012
0xbee0bf30069000d00240007001000030012 0xbee0bf50068005e000d002c0007001000030012 0xad0c1b0006000100040000001300050010
0x39d0c1b0006000100040000001300050010 0xc1d0004000000060001001300050010 0xad0c1f0005000100040000001300050010
0x39d0c1f0005000100040000001300050010 0x5910c210004000000050001001300050010 0x39d0c230003000100040000001300050010
0xd30c250004000000030001001300050010"

/-- Rows, chunk 12. -/
noncomputable def rowsCore12 : List Nat := nats% "
0x6002a300000015 0x6202a500000015 0x2a202a402a600000015 0xca028b02a701f10014000f000d000b00020005000e 0x6202a900000015
0x6002ab00000015 0x2a802aa02ac00000015 0x1e802af00000015 0x6002b100000015 0x2ae02b002b200000015 0x6202b500000015
0x6002b700000015 0x2b402b602b800000015 0x6202bb00000015 0x6002bd00000015 0x2ba02bc02be00000015
0x1ee02b300cd00140012000f000d00020005000e 0x5e027902c103e7001000020000001800020006000f
0xc802c001e503e7000e000c0001001800020006000f 0x1a02c900000015 0x1802cb00000015 0x2c802ca02cc00000015 0x1a02cf00000015
0x1802d100000015 0x2ce02d002d200000015 0x10a0100006900130010000f0008000f0005000e
0x10a042203e8010d00140013000d000a000f0005000e 0x10a053500000015 0x108053700000015 0x5340536053800000015
0x104053b00000015 0x60053d00000015 0x53a053c053e00000015 0x10c053f00140012000f000d000f0005000e
0xc04bd054100010010000f00010016000f0006000f 0xe04c3054300010010000f00010016000f0006000f
0x24b0544017a03e70002000000000017000f0006000f 0x515004a05470001000f000200000017000f0006000f
0x52d054600810001000f000700000017000f0006000f 0x1db00cc011100010002000100000018000f0006000f
0x1d5011000cd00010002000100000018000f0006000f 0x422011200b90001000d000100000018000f0006000f
0x295050d011303e70010000200000018000f0006000f 0xd6011000fb0001000e000600010018000f0006000f
0x2e000d000050003000000100004000d 0x102034600e500040003000100100004000d 0x54c03de03f100060005000100100004000d
0x100011700050004000300100004000d 0x114010000050004000300100004000d 0x2d400d000a7000300020001000000100005000e
0x7520754075600000015 0x430075900000015 0x450075b00000015 0x758075a075c00000015
0x757075f074f0001000e000d0013000a00030006001f 0xff0429076000000015 0x761076300000015
0x450074e07620001000e000d0013000e00030006001f 0xf80734076400010013000f0013000e00030006001f
0xfa0736076600010013000f0013000e00030006001f 0x74d0768075003e700130008000e000d00040006001f
0x75d076a075e03e70013000a000e000d00040006001f 0x450076d00000015 0x430076f00000015 0x76c076e077000000015
0x771077200ff03e70013000d000e000d00040006001f 0x4500774076203e70013000e000e000d00040006001f 0x11f009b077600000015
0x777077900000015 0x450077b00000015 0x430077d00000015 0x77a077c077e00000015
0x77f0780077803e7001300000014000d00040006001f 0x11f02c3078200000015 0x783078500000015 0x9fd09ff00000015
0x7f90a0100000015 0x8150a0300000015 0x8bc0a0500000015 0x5a00a040a0600000015 0x8ba0a0900000015 0x5a20a080a0a00000015
0x8bf08650a0c00000015 0xa0d0a0f00000015 0x54b0a1100000015 0x11d0a1300000015 0x8de01dd00020010000d002700010005002e
0xcc09430001000f0008004f00010005002e 0x956000300080006008e00010005002e 0x9ea056500020002000100b100010005002e
0x8b0a150003000200050000000000050010 0x9b0a150003000200050000000000050010 0x8d0a170005000000030002000000050010
0xa160a140a1900000011 0xa180a1b0027006d00030004000000030012 0x970a230004000200060001000000050010
0x910a250006000100040002000000050010 0xa10a250006000100040002000000050010 0xad0a250006000100040002000000050010
0xa240a220a2700000011 0xad0bf70005000100060000001300050010 0x11d0bf70005000100060000001300050010
0x2f50bf90006000000050001001300050010 0x11f0bf90006000000050001001300050010 0xad0bfb0003000100060000001300050010
0x1190bfb0003000100060000001300050010 0xd30bfd0006000000030001001300050010 0xad0bff0003000100050000001300050010
0x54b0bff0003000100050000001300050010 0xd30c010005000000030001001300050010 0xc270005000400060000001300050010
0x2f50c290006000000050004001300050010 0x11f0c290006000000050004001300050010 0xc2b0003000400060000001300050010
0xd30c2d0006000000030004001300050010 0x5910c2f0003000400050000001300050010 0xd30c310005000000030004001300050010
0x11f0c0f0003000600050000001300050010 0xd30c110005000000030006001300050010 0xc330005000400060001001300050010
0xeb0c350006000100050004001300050010 0x11f0c350006000100050004001300050010 0xc370003000400060001001300050010
0x3570c390006000100030004001300050010 0x5910c3b0003000400050001001300050010"

/-- Rows, chunk 13. -/
noncomputable def rowsCore13 : List Nat := nats% "
0x1602d700000015 0x1202d900000015 0x2d602d802da00000015 0x23f02c702dc00000015 0x2dd02df00000015
0x2db02c2001400c10012000d0003000200030005000e 0x2e3000d02e400000015 0x2e502e700000015 0x1202eb00000015
0x1602ed00000015 0x2ea02ec02ee00000015 0x2e8001401e1000d00050004000200040005000e
0x2f402f302e100130010000f000200040005000e 0x2f002f700000015 0x5402f900000015 0x2f602f802fa00000015 0x2fe02fd00000015
0x36030100000015 0x2fc0300030200000015 0x9200b300020001000000060004000d 0xd801f90093000f00020001000000060005000e
0x1a031100000015 0x18031300000015 0x3100312031400000015 0x2031700000015 0x102020900a9000f00020001000000100005000e
0xe400a60347000800070001000000100005000e 0x54b0005055200000015 0x553055500000015 0x2055700000015 0x4055900000015
0x5560558055c00000015 0xc055f00000015 0xe056100000015 0x55e0560056200000015
0x3ea00d000a605650011000a0002000000100005000e 0x3fe00d10010000b0002000000100005000e
0x12042e00d10010000d0002000000100005000e 0x1200ce04250010000d0002000000100005000e
0x42400d000130010000d0002000000100005000e 0x42e00ce00170010000d0002000000100005000e 0x16056700000015 0x12056900000015
0x5660568056a00000015 0x39b01590354000d00080007000000100005000e 0x34600ce02d5000700030002000100100005000e
0x10000d00347000f00070002000100100005000e 0x54800d00103000f00070002000100100005000e
0x4df00e400d1000f00080002000100100005000e 0x4df00ce00e3000f00080002000100100005000e 0x450078700000015
0x430078900000015 0x7860788078a00000015 0x78b078c078403e7001300030014000d00040006001f 0x11f02e9078e00000015
0x78f079100000015 0x71b0792079003e7001300040014000d00040006001f 0x11f044f079400000015 0x795079700000015
0x450079900000015 0x430079b00000015 0x798079a079c00000015 0x79d079e079603e7001300050014000d00040006001f
0x11e07a100000015 0x11c07a300000015 0x7a007a207a400000015 0x7a607750006000400020013000400050022
0x77507a9000e000000130004000000050024 0x7ab04a804a6077505a605a4002f000003e7000e000100130004000200080024
0x7ac0429077504500430001a000103e7000e000200130004000200080024 0x54b00b907b400000015 0x7b507b700000015
0x10a07b900000015 0x10807bb00000015 0x7b807ba07bc00000015 0x9f0a290004000200060000000000050010
0xab0a290004000200060000000000050010 0x890a2b0006000000040002000000050010 0x8f0a1d0003000200060000000000050010
0x890a1f0006000000030002000000050010 0xa30a2d0003000200040000000000050010 0x890a2f0004000000030002000000050010
0xa30a310003000600040000000000050010 0x1250a330004000000030006000000050010 0xab0a330004000000030006000000050010
0xa30a350003000600040002000000050010 0x9f0a370004000200030006000000050010 0xab0a370004000200030006000000050010
0xa360a340a320a300a2e0a2c0a1e0a1c0a2a0a280a3900000011 0xa380a210029006c006a00130034000000030012
0xa260a1b0029006b00030037000000030012 0xbd0a3b0003000200050001000100050010 0x18b0a3d0005000100030002000100050010
0xb70a3f0004000200050001000100050010 0x18b0a410005000100040002000100050010 0xb70a430004000200030001000100050010
0xb90a450003000100040002000100050010 0xb70a470004000500030001000100050010 0xbd0a490003000100040005000100050010
0x18b0a4b0004000500030002000100050010 0x3570c3d0005000100030004001300050010 0x11f0c130003000600050001001300050010
0x54b0c130003000600050001001300050010 0x3570c150005000100030006001300050010 0x11f0c3f0003000600050004001300050010
0x54b0c3f0003000600050004001300050010 0xc410005000400030006001300050010
0xc400c3e0c140c120c3c0c3a0c380c360c340c320c100c0e0c300c2e0c2c0c2a0c280c260c000bfe0bfc0bfa0bf80bf60c240c220c200c1e0c1c0c1a0c4300000011
0xad0c230003000100040000001300050010 0xc240c220c4500000011 0xc440c470039001b00280002001300030012
0xfd0c030005000200060000001300050010 0x2f50c050006000000050002001300050010 0xfd0c070003000200060000001300050010
0xd30c090006000000030002001300050010 0x54b0c0b0003000200050000001300050010 0xd30c0d0005000000030002001300050010
0x54b0c0f0003000600050000001300050010 0x54b0c170003000600050002001300050010 0xfd0c190005000200030006001300050010
0xc180c160c100c0e0c0c0c0a0c080c060c040c020c4900000011 0xc420c4b0039001a001800290022001300030012
0xc4d0004000200060000001300050010 0xbf0c4f0006000000040002001300050010 0x1190c070003000200060000001300050010"

/-- Packed rows of core Core, in chunks. -/
noncomputable def rowsCore : List (List Nat) := [rowsCore0, rowsCore1, rowsCore2, rowsCore3, rowsCore4, rowsCore5, rowsCore6, rowsCore7, rowsCore8, rowsCore9,
  rowsCore10, rowsCore11, rowsCore12, rowsCore13]

end Minimality.H02.SAT
