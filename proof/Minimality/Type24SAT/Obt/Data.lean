-- Generated; do not edit by hand.
module

public meta import Minimality.SAT.Data
public import Minimality.Type16SAT.TCore

@[expose] public section

/-!
# Type 24 on `OB1`: the core

The clauses of `clausesObt` and `clausesRegion` (`K24/CasesObt`).  Untrusted data, every row is checked in Lean.

Names: terms of `W` (TCore) in the prefix notation of `prefix_terms%` (Minimality/SAT/Data.lean); variable `i` of a row is name `i`,
counted from 1.  Rows: one number per clause, as `Minimality.SATRow.decRow` reads it: 16 bit digits, low digit first: family + 1,
the number of parameters, the parameters, and a code for each literal, `2 i + (1 if negated)`.
-/

set_option maxRecDepth 100000
open Minimality.H16T.SAT Minimality.H29.SAT
namespace Minimality.H24.Obt

/-- Names, chunk 0. -/
noncomputable def namesCore0 : List W := prefix_terms% W V "
base kv 3 4 15 base ng kv 3 4 15 base fv 2 3 4 base ng fv 2 3 4 base ng fv 4 3 5 base kv 3 3 16 base fv 4 3 5 base ng
kv 3 3 16 base fv 6 0 4 base ng fv 6 0 4 base ng fv 8 0 5 base fv 8 0 5 base fv 1 2 3 base ng fv 1 2 3 base fv 3 2 6
base ng fv 3 2 6 base fv 2 3 6 base ng fv 2 3 6 base fv 0 3 6 base ng fv 0 3 6 base fv 4 2 3 base ng fv 4 2 3 base fv
1 3 5 base ng fv 1 3 5 base fv 0 3 5 base ng fv 0 3 5 base fv 6 4 6 base ng fv 6 4 6 base fv 7 0 4 base ng fv 7 0 4
base fv 7 0 5 base ng fv 7 0 5 base fv 8 0 2 base ng fv 8 0 2 base ng nv 1 2 8 base nv 1 2 8 base fv 8 0 1 base ng fv
8 0 1 base fv 1 2 5 base ng fv 4 2 5 base ng nv 0 3 7 base nv 1 3 7 base fv 8 2 5 base ng fv 8 2 5 base fv 4 1 2 base
ng fv 4 1 2 base ng nv 0 4 6 base fv 6 0 6 base ng fv 6 0 6 base nv 0 4 6 base ng fv 6 0 1 base gate T fv 6 0 6 T ng
fv 0 4 6 base ng fv 0 4 6 base gate F gate T fv 0 4 6 T ng fv 6 0 6 F gate T fv 6 0 6 T ng fv 0 4 6 base ng fv 2 4 6
base nv 2 4 7 base ng nv 2 4 7 base nv 2 5 8 base ng fv 8 1 2 base ng nv 2 5 8 base fv 8 1 2 base ng nv 0 6 8 base ng
fv 0 3 4 base gate T fv 3 1 2 T ng fv 7 0 4 base fv 3 1 2 base gate F gate T fv 3 1 2 T ng fv 7 0 4 F gate T fv 7 0 4
T ng fv 3 1 2 base nv 0 3 7 base fv 4 2 5 base ng nv 4 5 6 base ng nv 0 4 7 base nv 0 4 7 base gate T ng fv 0 3 5 T ng
fv 4 2 3 base gate T fv 0 3 5 T fv 4 2 3 base gate F gate T fv 0 3 5 T fv 4 2 3 F gate T ng fv 0 3 5 T ng fv 4 2 3
base gate T fv 4 2 3 T ng fv 0 3 5 base gate T fv 0 3 5 T ng fv 4 2 3 base gate F gate T fv 0 3 5 T ng fv 4 2 3 F gate
T fv 4 2 3 T ng fv 0 3 5 base gate T ng fv 8 0 2 T ng nv 0 4 6 base gate T fv 8 0 2 T nv 0 4 6 base gate F gate T fv 8
0 2 T nv 0 4 6 F gate T ng fv 8 0 2 T ng nv 0 4 6 base gate T nv 0 4 7 T ng fv 8 0 2 base gate F gate T fv 8 0 2 T ng
nv 0 4 7 F gate T nv 0 4 7 T ng fv 8 0 2 base gate T ng fv 1 3 5 T ng fv 2 4 6 base gate T fv 1 3 5 T fv 2 4 6 base fv
2 4 6 base gate F gate T fv 1 3 5 T fv 2 4 6 F gate T ng fv 1 3 5 T ng fv 2 4 6 base ng nv 2 4 5 base ng fv 2 1 6 base
ng nv 1 2 7 base nv 1 2 7 base fv 2 1 6 base gate T ng fv 8 0 2 T ng nv 1 2 7 base gate F gate T fv 8 0 2 T nv 1 2 7 F
gate T ng fv 8 0 2 T ng nv 1 2 7 base fv 1 3 4 base ng fv 1 3 4 base ng nv 1 6 8 base gate T ng fv 3 2 6 T ng nv 2 4 5
base gate T fv 3 2 6 T nv 2 4 5 base gate F gate T fv 3 2 6 T nv 2 4 5 F gate T ng fv 3 2 6 T ng nv 2 4 5 base fv 5 0
4 base fv 5 0 5 base gate T fv 8 2 5 T ng fv 7 0 5 base gate T fv 7 0 5 T ng fv 8 2 5 base gate F gate T fv 7 0 5 T ng
fv 8 2 5 F gate T fv 8 2 5 T ng fv 7 0 5 base gate T nv 2 4 5 T ng fv 6 0 4 base gate T fv 6 0 4 T ng nv 2 4 5 base
gate F gate T fv 6 0 4 T ng nv 2 4 5 F gate T nv 2 4 5 T ng fv 6 0 4 base gate T fv 5 0 4 T ng fv 4 2 5 base gate F
gate T fv 4 2 5 T ng fv 5 0 4 F gate T fv 5 0 4 T ng fv 4 2 5 base nv 4 5 6 base gate T ng fv 2 3 6 T ng fv 5 3 4 base
gate T fv 2 3 6 T fv 5 3 4 base gate F gate T fv 2 3 6 T fv 5 3 4 F gate T ng fv 2 3 6 T ng fv 5 3 4 base fv 5 3 5
base ng fv 5 0 4 base fv 6 1 6 base ng fv 6 1 6 base ng nv 5 6 8 base tp 1 4 base tq 1 4 base tp 1 11 base tq 1 11
base tp 1 14 base tq 1 14 base tp 1 15 base tq 1 15 base tp 1 17 base tq 1 17 base tp 1 33 base tq 1 33 base tp 3 11
base tq 3 11 base tp 3 17 base tq 3 17 base tp 4 11 base tq 4 11 base tp 4 17 base tq 4 17 base tp 5 11 base tq 5 11
base tp 5 17 base tq 5 17 base tp 11 16 base tq 11 16 base tp 11 33 base tq 11 33 base tp 13 15 base tq 13 15 base tp
15 17 base tq 15 17 base tp 15 36 base tq 15 36 base tp 16 17 base tq 16 17 base tp 33 42 base tq 33 42 base tp 24 24
base tp 27 27 base tp 29 29 base tp 33 33 base tp 36 36 base tp 39 39 base tq 0 6 base tp 0 1 base tq 0 1 base tq 0 10
base tp 0 5 base tq 0 5 base gate T ng fv 0 3 5 T tq 0 10 base gate T fv 0 3 5 T tp 0 10 base gate F gate T fv 0 3 5 T
tp 0 10 F gate T ng fv 0 3 5 T tq 0 10 base tp 0 17 base gate T fv 3 2 6 T ng kv 3 4 15 base gate F gate T fv 3 2 6 T
ng kv 3 4 15 F gate T kv 3 4 15 T ng fv 3 2 6 base gate T fv 1 2 3 T tq 0 6 base gate T ng fv 1 2 3 T tp 0 6 base gate
F gate T fv 1 2 3 T tq 0 6 F gate T ng fv 1 2 3 T tp 0 6 base ng lv 1 2 3 0 6 base tp 0 11 base gate T fv 1 3 5 T tp 0
6 base gate T ng fv 1 3 5 T tq 0 6 base gate F gate T fv 1 3 5 T tp 0 6 F gate T ng fv 1 3 5 T tq 0 6 base tp 0 16
base ng fv 5 3 5 base gate T ng fv 3 1 6 T tq 0 1 base gate T fv 3 1 6 T tp 0 1 base fv 3 1 6 base gate F gate T fv 3
1 6 T tp 0 1 F gate T ng fv 3 1 6 T tq 0 1 base gate T ng fv 3 1 6 T tp 0 1 base ng fv 3 1 6 base gate F gate T fv 3 1
6 T tq 0 1 F gate T ng fv 3 1 6 T tp 0 1 base gate T fv 5 0 4 T tp 0 1 base gate T ng fv 5 0 4 T tq 0 1 base gate F
gate T fv 5 0 4 T tp 0 1 F gate T ng fv 5 0 4 T tq 0 1 base gate T fv 5 3 5 T tq 0 1 base gate T ng fv 5 3 5 T tp 0 1
base gate F gate T fv 5 3 5 T tq 0 1 F gate T ng fv 5 3 5 T tp 0 1 base gate T fv 8 1 2 T tq 0 1 base gate T ng fv 8 1
2 T tp 0 1 base gate F gate T fv 8 1 2 T tq 0 1 F gate T ng fv 8 1 2 T tp 0 1"

/-- Names, chunk 1. -/
noncomputable def namesCore1 : List W := prefix_terms% W V "
base gate T ng fv 8 0 2 T tq 0 6 base gate T fv 8 0 2 T tp 0 6 base gate F gate T fv 8 0 2 T tp 0 6 F gate T ng fv 8 0
2 T tq 0 6 base gate T ng fv 8 0 2 T tq 0 11 base gate T fv 8 0 2 T tp 0 11 base gate F gate T fv 8 0 2 T tp 0 11 F
gate T ng fv 8 0 2 T tq 0 11 base gate T ng fv 8 0 2 T tq 0 13 base gate T fv 8 0 2 T tp 0 13 base gate F gate T fv 8
0 2 T tp 0 13 F gate T ng fv 8 0 2 T tq 0 13 base gate T fv 8 0 2 T tq 0 16 base gate T ng fv 8 0 2 T tp 0 16 base
gate F gate T fv 8 0 2 T tq 0 16 F gate T ng fv 8 0 2 T tp 0 16 base gate T ng fv 3 1 2 T tp 0 5 base ng fv 3 1 2 base
gate F gate T fv 3 1 2 T tq 0 5 F gate T ng fv 3 1 2 T tp 0 5 base gate T ng fv 3 1 6 T tp 0 6 base gate T fv 3 1 6 T
tq 0 6 base gate F gate T fv 3 1 6 T tq 0 6 F gate T ng fv 3 1 6 T tp 0 6 base gate T fv 3 1 2 T tp 0 11 base gate T
ng fv 3 1 2 T tq 0 11 base gate F gate T fv 3 1 2 T tp 0 11 F gate T ng fv 3 1 2 T tq 0 11 base gate T fv 3 1 6 T tp 0
17 base gate F gate T fv 3 1 6 T tp 0 17 F gate T ng fv 3 1 6 T tq 0 17 base gate T ng fv 6 1 6 T tp 0 6 base gate T
fv 6 1 6 T tq 0 6 base gate F gate T fv 6 1 6 T tq 0 6 F gate T ng fv 6 1 6 T tp 0 6 base gate T fv 8 2 5 T tq 0 11
base tq 0 11 base gate F gate T fv 8 2 5 T tq 0 11 F gate T ng fv 8 2 5 T tp 0 11 base gate T fv 8 2 5 T tp 0 11 base
gate T ng fv 8 2 5 T tq 0 11 base gate F gate T fv 8 2 5 T tp 0 11 F gate T ng fv 8 2 5 T tq 0 11 base tp 0 25 base tq
0 27 base tp 0 13 base tq 0 33 base tq 0 13 base tq 0 40 base tp 0 42 base tq 1 10 base tp 1 5 base tq 1 5 base tp 1 2
base tq 1 7 base tq 1 16 base tp 1 20 base gate T ng fv 0 3 5 T tp 1 4 base gate F gate T fv 0 3 5 T tq 1 4 F gate T
ng fv 0 3 5 T tp 1 4 base gate T ng fv 0 3 5 T tq 1 10 base gate T fv 0 3 5 T tp 1 10 base gate F gate T fv 0 3 5 T tp
1 10 F gate T ng fv 0 3 5 T tq 1 10 base gate T ng fv 0 3 6 T tq 1 11 base gate F gate T fv 0 3 6 T tp 1 11 F gate T
ng fv 0 3 6 T tq 1 11 base gate T ng kv 3 3 16 T tp 1 4 base gate T kv 3 3 16 T tq 1 4 base gate F gate T kv 3 3 16 T
tq 1 4 F gate T ng kv 3 3 16 T tp 1 4 base tp 1 3 base tq 1 3 base tq 1 6 base tp 1 6 base gate T ng kv 3 3 16 T tq 1
13 base gate T kv 3 3 16 T tp 1 13 base tp 1 13 base gate F gate T kv 3 3 16 T tp 1 13 F gate T ng kv 3 3 16 T tq 1 13
base gate T ng fv 1 3 5 T tq 1 4 base gate T fv 1 3 5 T tp 1 4 base gate F gate T fv 1 3 5 T tp 1 4 F gate T ng fv 1 3
5 T tq 1 4 base gate T ng fv 1 3 5 T tp 1 4 base gate F gate T fv 1 3 5 T tq 1 4 F gate T ng fv 1 3 5 T tp 1 4 base
gate T ng fv 1 3 5 T tp 1 6 base gate F gate T fv 1 3 5 T tq 1 6 F gate T ng fv 1 3 5 T tp 1 6 base gate T ng fv 1 2 3
T tp 1 17 base gate T fv 1 2 3 T tq 1 17 base gate F gate T fv 1 2 3 T tq 1 17 F gate T ng fv 1 2 3 T tp 1 17 base
gate T ng fv 8 0 1 T tp 1 11 base gate T fv 8 0 1 T tq 1 11 base gate F gate T fv 8 0 1 T tq 1 11 F gate T ng fv 8 0 1
T tp 1 11 base gate T ng fv 8 0 1 T tq 1 13 base tq 1 13 base gate F gate T fv 8 0 1 T tp 1 13 F gate T ng fv 8 0 1 T
tq 1 13 base gate T ng fv 8 0 1 T tp 1 13 base gate T fv 8 0 1 T tq 1 13 base gate F gate T fv 8 0 1 T tq 1 13 F gate
T ng fv 8 0 1 T tp 1 13 base gate T fv 8 0 1 T tp 1 16 base gate T ng fv 8 0 1 T tq 1 16 base gate F gate T fv 8 0 1 T
tp 1 16 F gate T ng fv 8 0 1 T tq 1 16 base gate T fv 2 1 6 T tp 1 6 base gate F gate T fv 2 1 6 T tp 1 6 F gate T ng
fv 2 1 6 T tq 1 6 base gate T ng fv 2 3 6 T tq 1 11 base gate F gate T fv 2 3 6 T tp 1 11 F gate T ng fv 2 3 6 T tq 1
11 base ng lv 2 4 6 0 5 base tp 1 12 base tq 1 12 base lv 1 2 4 0 6 base gate T ng lv 1 4 6 0 2 T tp 1 5 base ng lv 1
4 6 0 2 base gate F gate T lv 1 4 6 0 2 T tq 1 5 F gate T ng lv 1 4 6 0 2 T tp 1 5 base tq 1 19 base gate T ng fv 8 0
2 T tp 1 5 base gate T fv 8 0 2 T tq 1 5 base gate F gate T fv 8 0 2 T tq 1 5 F gate T ng fv 8 0 2 T tp 1 5 base tp 1
19 base ng fv 5 3 4 base gate T ng fv 8 0 2 T tq 1 6 base gate T fv 8 0 2 T tp 1 6 base gate F gate T fv 8 0 2 T tp 1
6 F gate T ng fv 8 0 2 T tq 1 6 base gate T fv 3 1 2 T tq 1 16 base gate T ng fv 3 1 2 T tp 1 16 base tp 1 16 base
gate F gate T fv 3 1 2 T tq 1 16 F gate T ng fv 3 1 2 T tp 1 16 base gate T fv 3 2 6 T tp 1 17 base gate T ng fv 3 2 6
T tq 1 17 base gate F gate T fv 3 2 6 T tp 1 17 F gate T ng fv 3 2 6 T tq 1 17 base gate T ng lv 2 5 6 0 3 T tq 1 11
base ng lv 2 5 6 0 3 base gate F gate T lv 2 5 6 0 3 T tp 1 11 F gate T ng lv 2 5 6 0 3 T tq 1 11 base gate T lv 2 5 6
0 3 T tq 1 15 base gate T ng lv 2 5 6 0 3 T tp 1 15 base gate F gate T lv 2 5 6 0 3 T tq 1 15 F gate T ng lv 2 5 6 0 3
T tp 1 15 base gate T fv 7 0 5 T tq 1 3 base gate T ng fv 7 0 5 T tp 1 3 base gate F gate T fv 7 0 5 T tq 1 3 F gate T
ng fv 7 0 5 T tp 1 3 base gate T ng fv 7 0 5 T tq 1 3 base gate F gate T fv 7 0 5 T tp 1 3 F gate T ng fv 7 0 5 T tq 1
3 base gate T fv 4 2 3 T tq 1 17 base gate T ng fv 4 2 3 T tp 1 17 base gate F gate T fv 4 2 3 T tq 1 17 F gate T ng
fv 4 2 3 T tp 1 17 base gate T fv 4 2 3 T tp 1 17 base gate T ng fv 4 2 3 T tq 1 17 base gate F gate T fv 4 2 3 T tp 1
17 F gate T ng fv 4 2 3 T tq 1 17 base gate T lv 1 4 6 0 5 T tq 1 16 base gate T ng lv 1 4 6 0 5 T tp 1 16 base gate F
gate T lv 1 4 6 0 5 T tq 1 16 F gate T ng lv 1 4 6 0 5 T tp 1 16 base gate T ng fv 7 0 5 T tq 1 16 base gate T fv 7 0
5 T tp 1 16 base gate F gate T fv 7 0 5 T tp 1 16 F gate T ng fv 7 0 5 T tq 1 16 base gate T ng fv 7 0 5 T tq 1 11
base gate T fv 7 0 5 T tp 1 11 base gate F gate T fv 7 0 5 T tp 1 11 F gate T ng fv 7 0 5 T tq 1 11 base gate T ng fv
7 0 5 T tp 1 11 base gate T fv 7 0 5 T tq 1 11 base gate F gate T fv 7 0 5 T tq 1 11 F gate T ng fv 7 0 5 T tp 1 11
base gate T ng fv 7 0 5 T tp 1 17 base gate T fv 7 0 5 T tq 1 17 base gate F gate T fv 7 0 5 T tq 1 17 F gate T ng fv
7 0 5 T tp 1 17 base gate T ng lv 2 4 6 0 5 T tp 1 14 base gate T lv 2 4 6 0 5 T tq 1 14 base gate F gate T lv 2 4 6 0
5 T tq 1 14 F gate T ng lv 2 4 6 0 5 T tp 1 14 base gate T lv 3 5 6 1 2 T tq 1 11 base lv 3 5 6 1 2 base gate F gate T
lv 3 5 6 1 2 T tq 1 11 F gate T ng lv 3 5 6 1 2 T tp 1 11 base gate T fv 8 1 2 T tp 1 16 base gate F gate T fv 8 1 2 T
tp 1 16 F gate T ng fv 8 1 2 T tq 1 16 base gate T lv 3 5 6 1 2 T tp 1 16 base gate T ng lv 3 5 6 1 2 T tq 1 16 base
gate F gate T lv 3 5 6 1 2 T tp 1 16 F gate T ng lv 3 5 6 1 2 T tq 1 16 base gate T ng fv 6 4 6 T tq 1 10 base gate T
fv 6 4 6 T tp 1 10 base gate F gate T fv 6 4 6 T tp 1 10 F gate T ng fv 6 4 6 T tq 1 10 base gate T fv 8 2 5 T tq 1 11
base gate F gate T fv 8 2 5 T tq 1 11 F gate T ng fv 8 2 5 T tp 1 11 base tp 1 21 base tq 1 24 base tq 1 25 base tq 1
29 base tq 1 36 base tp 1 36 base tp 1 39 base tq 1 39 base tp 1 42 base tq 1 42 base gate T ng kv 3 3 16 T tp 2 7
base gate T kv 3 3 16 T tq 2 7 base tq 2 7 base gate F gate T kv 3 3 16 T tq 2 7 F gate T ng kv 3 3 16 T tp 2 7 base
gate T kv 3 3 16 T tp 2 17 base tp 2 17 base gate T ng kv 3 3 16 T tq 2 17 base gate F gate T kv 3 3 16 T tp 2 17 F
gate T ng kv 3 3 16 T tq 2 17 base gate T kv 3 3 16 T tq 2 19 base gate T ng kv 3 3 16 T tp 2 19 base tp 2 19 base
gate F gate T kv 3 3 16 T tq 2 19 F gate T ng kv 3 3 16 T tp 2 19 base gate T ng kv 3 4 15 T tp 2 19 base gate F gate
T kv 3 4 15 T tq 2 19 F gate T ng kv 3 4 15 T tp 2 19 base gate T ng lv 0 1 3 4 5 T tp 2 14 base tp 2 14 base ng lv 0
1 3 4 5 base gate F gate T lv 0 1 3 4 5 T tq 2 14 F gate T ng lv 0 1 3 4 5 T tp 2 14 base gate T ng fv 2 3 4 T tq 2 11
base tq 2 11 base gate T fv 2 3 4 T tp 2 11 base gate F gate T fv 2 3 4 T tp 2 11 F gate T ng fv 2 3 4 T tq 2 11 base
gate T ng fv 2 3 6 T tp 2 11 base gate T fv 2 3 6 T tq 2 11 base gate F gate T fv 2 3 6 T tq 2 11 F gate T ng fv 2 3 6
T tp 2 11 base gate T fv 3 2 6 T tp 2 11 base tp 2 11 base gate F gate T fv 3 2 6 T tp 2 11 F gate T ng fv 3 2 6 T tq
2 11 base gate T ng fv 3 2 6 T tp 2 11"

/-- Names, chunk 2. -/
noncomputable def namesCore2 : List W := prefix_terms% W V "
base gate T fv 3 2 6 T tq 2 11 base gate F gate T fv 3 2 6 T tq 2 11 F gate T ng fv 3 2 6 T tp 2 11 base tq 2 17 base
gate T ng fv 3 2 6 T tq 2 17 base gate F gate T fv 3 2 6 T tp 2 17 F gate T ng fv 3 2 6 T tq 2 17 base gate T fv 5 0 4
T tq 2 14 base tq 2 14 base gate F gate T fv 5 0 4 T tq 2 14 F gate T ng fv 5 0 4 T tp 2 14 base gate T fv 5 0 5 T tp
2 14 base gate F gate T fv 5 0 5 T tp 2 14 F gate T ng fv 5 0 5 T tq 2 14 base tq 2 36 base tp 2 36 base tq 3 18 base
tp 3 4 base tq 3 5 base tq 3 19 base tp 3 15 base tp 3 19 base tq 3 15 base tp 2 3 base tp 0 3 base gate T ng kv 3 3
16 T tq 0 3 base gate T kv 3 3 16 T tp 0 3 base gate F gate T kv 3 3 16 T tp 0 3 F gate T ng kv 3 3 16 T tq 0 3 base
gate T kv 3 3 16 T tq 1 3 base gate T ng kv 3 3 16 T tp 1 3 base gate F gate T kv 3 3 16 T tq 1 3 F gate T ng kv 3 3
16 T tp 1 3 base tq 3 16 base tp 3 14 base tq 3 4 base tq 3 6 base tq 3 13 base gate T kv 3 4 15 T tq 3 13 base gate F
gate T kv 3 4 15 T tq 3 13 F gate T ng kv 3 4 15 T tp 3 13 base gate T ng fv 1 3 4 T tp 3 19 base gate T fv 1 3 4 T tq
3 19 base gate F gate T fv 1 3 4 T tq 3 19 F gate T ng fv 1 3 4 T tp 3 19 base gate T ng fv 2 3 6 T tq 3 11 base gate
F gate T fv 2 3 6 T tp 3 11 F gate T ng fv 2 3 6 T tq 3 11 base tq 3 14 base gate T ng fv 2 3 6 T tq 3 16 base gate F
gate T fv 2 3 6 T tp 3 16 F gate T ng fv 2 3 6 T tq 3 16 base gate T ng fv 2 4 6 T tq 3 16 base gate F gate T fv 2 4 6
T tp 3 16 F gate T ng fv 2 4 6 T tq 3 16 base gate T fv 8 0 2 T tp 3 16 base gate T ng fv 8 0 2 T tq 3 16 base gate F
gate T fv 8 0 2 T tp 3 16 F gate T ng fv 8 0 2 T tq 3 16 base gate T ng fv 7 0 4 T tq 3 4 base gate F gate T fv 7 0 4
T tp 3 4 F gate T ng fv 7 0 4 T tq 3 4 base gate T ng fv 7 0 4 T tp 3 4 base gate T fv 7 0 4 T tq 3 4 base gate F gate
T fv 7 0 4 T tq 3 4 F gate T ng fv 7 0 4 T tp 3 4 base gate T ng fv 4 2 5 T tq 3 11 base gate T fv 4 2 5 T tp 3 11
base gate F gate T fv 4 2 5 T tp 3 11 F gate T ng fv 4 2 5 T tq 3 11 base gate T fv 4 2 3 T tp 3 13 base tp 3 13 base
gate F gate T fv 4 2 3 T tp 3 13 F gate T ng fv 4 2 3 T tq 3 13 base gate T fv 4 2 3 T tp 3 17 base gate T ng fv 4 2 3
T tq 3 17 base gate F gate T fv 4 2 3 T tp 3 17 F gate T ng fv 4 2 3 T tq 3 17 base gate T fv 6 0 4 T tq 3 19 base
gate T ng fv 6 0 4 T tp 3 19 base gate F gate T fv 6 0 4 T tq 3 19 F gate T ng fv 6 0 4 T tp 3 19 base gate T ng fv 7
0 4 T tq 3 15 base gate T fv 7 0 4 T tp 3 15 base gate F gate T fv 7 0 4 T tp 3 15 F gate T ng fv 7 0 4 T tq 3 15 base
gate T ng fv 7 0 5 T tp 3 13 base gate F gate T fv 7 0 5 T tq 3 13 F gate T ng fv 7 0 5 T tp 3 13 base gate T lv 1 2 3
0 6 T tp 3 17 base gate T ng lv 1 2 3 0 6 T tq 3 17 base gate F gate T lv 1 2 3 0 6 T tp 3 17 F gate T ng lv 1 2 3 0 6
T tq 3 17 base tp 3 7 base tp 3 10 base gate T fv 8 2 5 T tp 3 16 base gate T ng fv 8 2 5 T tq 3 16 base gate F gate T
fv 8 2 5 T tp 3 16 F gate T ng fv 8 2 5 T tq 3 16 base tq 3 21 base tp 3 22 base tp 3 23 base tq 3 33 base tp 3 36
base tq 3 36 base tp 3 39 base tq 3 39 base tp 3 40 base tq 4 12 base tp 4 13 base tq 2 4 base tp 4 16 base tq 4 19
base tp 4 5 base tq 4 6 base tp 4 9 base tq 4 16 base tq 4 13 base tp 4 14 base tq 4 20 base gate T ng fv 0 3 6 T tp 4
11 base gate T fv 0 3 6 T tq 4 11 base gate F gate T fv 0 3 6 T tq 4 11 F gate T ng fv 0 3 6 T tp 4 11 base gate T kv
3 4 15 T tp 2 4 base gate T ng kv 3 4 15 T tq 2 4 base gate F gate T kv 3 4 15 T tp 2 4 F gate T ng kv 3 4 15 T tq 2 4
base tq 4 15 base tp 4 15 base gate T kv 3 3 16 T tp 4 11 base gate F gate T kv 3 3 16 T tp 4 11 F gate T ng kv 3 3 16
T tq 4 11 base gate T ng kv 3 3 16 T tq 4 13 base gate T kv 3 3 16 T tp 4 13 base gate F gate T kv 3 3 16 T tp 4 13 F
gate T ng kv 3 3 16 T tq 4 13 base gate T ng kv 3 3 16 T tp 4 14 base gate T kv 3 3 16 T tq 4 14 base gate F gate T kv
3 3 16 T tq 4 14 F gate T ng kv 3 3 16 T tp 4 14 base gate T kv 3 3 16 T tq 4 17 base gate F gate T kv 3 3 16 T tq 4
17 F gate T ng kv 3 3 16 T tp 4 17 base gate T ng kv 3 3 16 T tq 4 17 base gate F gate T kv 3 3 16 T tp 4 17 F gate T
ng kv 3 3 16 T tq 4 17 base gate T kv 3 3 16 T tp 4 19 base gate T ng kv 3 3 16 T tq 4 19 base gate F gate T kv 3 3 16
T tp 4 19 F gate T ng kv 3 3 16 T tq 4 19 base gate T ng kv 3 4 15 T tq 4 11 base gate T kv 3 4 15 T tp 4 11 base gate
F gate T kv 3 4 15 T tp 4 11 F gate T ng kv 3 4 15 T tq 4 11 base gate T ng kv 3 4 15 T tq 4 12 base gate F gate T kv
3 4 15 T tp 4 12 F gate T ng kv 3 4 15 T tq 4 12 base gate T fv 1 2 3 T tq 4 17 base gate F gate T fv 1 2 3 T tq 4 17
F gate T ng fv 1 2 3 T tp 4 17 base gate T fv 5 0 5 T tq 1 4 base gate T ng fv 5 0 5 T tp 1 4 base gate F gate T fv 5
0 5 T tq 1 4 F gate T ng fv 5 0 5 T tp 1 4 base tp 4 6 base gate T fv 7 0 5 T tq 1 4 base gate T ng fv 7 0 5 T tp 1 4
base gate F gate T fv 7 0 5 T tq 1 4 F gate T ng fv 7 0 5 T tp 1 4 base gate T ng fv 2 3 6 T tq 4 11 base gate T fv 2
3 6 T tp 4 11 base gate F gate T fv 2 3 6 T tp 4 11 F gate T ng fv 2 3 6 T tq 4 11 base gate T ng fv 2 3 6 T tp 4 11
base gate T fv 2 3 6 T tq 4 11 base gate F gate T fv 2 3 6 T tq 4 11 F gate T ng fv 2 3 6 T tp 4 11 base gate T ng fv
2 4 6 T tq 4 16 base gate T fv 2 4 6 T tp 4 16 base gate F gate T fv 2 4 6 T tp 4 16 F gate T ng fv 2 4 6 T tq 4 16
base tq 4 14 base gate T lv 1 4 6 0 2 T tp 4 16 base gate T ng lv 1 4 6 0 2 T tq 4 16 base gate F gate T lv 1 4 6 0 2
T tp 4 16 F gate T ng lv 1 4 6 0 2 T tq 4 16 base tp 4 19 base gate T ng fv 3 2 6 T tp 4 11 base gate T fv 3 2 6 T tq
4 11 base gate F gate T fv 3 2 6 T tq 4 11 F gate T ng fv 3 2 6 T tp 4 11 base gate T fv 4 2 3 T tp 4 14 base gate F
gate T fv 4 2 3 T tp 4 14 F gate T ng fv 4 2 3 T tq 4 14 base gate T fv 4 2 3 T tq 4 15 base gate F gate T fv 4 2 3 T
tq 4 15 F gate T ng fv 4 2 3 T tp 4 15 base gate T fv 4 2 3 T tq 4 17 base gate T ng fv 4 2 3 T tp 4 17 base gate F
gate T fv 4 2 3 T tq 4 17 F gate T ng fv 4 2 3 T tp 4 17 base gate T fv 4 2 5 T tq 4 15 base gate F gate T fv 4 2 5 T
tq 4 15 F gate T ng fv 4 2 5 T tp 4 15 base gate T ng fv 7 0 4 T tq 4 19 base gate F gate T fv 7 0 4 T tp 4 19 F gate
T ng fv 7 0 4 T tq 4 19 base gate T ng fv 7 0 4 T tp 4 19 base gate T fv 7 0 4 T tq 4 19 base gate F gate T fv 7 0 4 T
tq 4 19 F gate T ng fv 7 0 4 T tp 4 19 base gate T lv 2 3 4 0 5 T tp 4 15 base gate T ng lv 2 3 4 0 5 T tq 4 15 base
ng lv 2 3 4 0 5 base gate F gate T lv 2 3 4 0 5 T tp 4 15 F gate T ng lv 2 3 4 0 5 T tq 4 15 base gate T ng fv 7 0 5 T
tp 4 16 base gate F gate T fv 7 0 5 T tq 4 16 F gate T ng fv 7 0 5 T tp 4 16 base gate T ng fv 4 3 5 T tq 4 6 base
gate T fv 4 3 5 T tp 4 6 base gate F gate T fv 4 3 5 T tp 4 6 F gate T ng fv 4 3 5 T tq 4 6 base gate T fv 8 2 5 T tq
4 11 base gate T ng fv 8 2 5 T tp 4 11 base gate F gate T fv 8 2 5 T tq 4 11 F gate T ng fv 8 2 5 T tp 4 11 base tq 4
23 base tp 4 24 base tq 4 26 base tp 4 27 base tq 4 29 base tq 4 30 base tq 4 33 base tp 4 33 base tp 4 36 base tp 4
39 base tp 4 40 base tq 4 40 base tq 4 42 base tq 5 6 base tq 5 7 base tp 5 10 base tp 5 6 base tp 5 14 base tq 5 15
base tq 5 12 base tp 5 19 base gate T ng fv 0 3 5 T tq 5 13"

/-- Names, chunk 3. -/
noncomputable def namesCore3 : List W := prefix_terms% W V "
base tq 5 13 base gate F gate T fv 0 3 5 T tp 5 13 F gate T ng fv 0 3 5 T tq 5 13 base gate T ng fv 0 3 5 T tp 5 13
base tp 5 13 base gate T fv 0 3 5 T tq 5 13 base gate F gate T fv 0 3 5 T tq 5 13 F gate T ng fv 0 3 5 T tp 5 13 base
gate T fv 1 2 3 T tp 5 17 base gate F gate T fv 1 2 3 T tp 5 17 F gate T ng fv 1 2 3 T tq 5 17 base gate T ng fv 2 3 6
T tp 5 11 base gate T fv 2 3 6 T tq 5 11 base gate F gate T fv 2 3 6 T tq 5 11 F gate T ng fv 2 3 6 T tp 5 11 base
gate T ng fv 8 0 2 T tq 5 11 base gate T fv 8 0 2 T tp 5 11 base gate F gate T fv 8 0 2 T tp 5 11 F gate T ng fv 8 0 2
T tq 5 11 base gate T fv 8 0 2 T tq 5 16 base gate T ng fv 8 0 2 T tp 5 16 base gate F gate T fv 8 0 2 T tq 5 16 F
gate T ng fv 8 0 2 T tp 5 16 base gate T ng fv 4 2 3 T tp 5 17 base gate F gate T fv 4 2 3 T tq 5 17 F gate T ng fv 4
2 3 T tp 5 17 base gate T fv 4 2 3 T tp 5 17 base gate F gate T fv 4 2 3 T tp 5 17 F gate T ng fv 4 2 3 T tq 5 17 base
gate T ng fv 7 0 4 T tq 5 15 base gate T fv 7 0 4 T tp 5 15 base gate F gate T fv 7 0 4 T tp 5 15 F gate T ng fv 7 0 4
T tq 5 15 base gate T ng fv 7 0 4 T tq 5 17 base gate T fv 7 0 4 T tp 5 17 base gate F gate T fv 7 0 4 T tp 5 17 F
gate T ng fv 7 0 4 T tq 5 17 base tq 5 23 base tp 5 16 base tp 5 23 base tp 5 29 base tp 5 33 base tq 5 33 base tq 5
36 base tp 5 39 base tq 5 39 base tq 5 42 base tq 6 14 base tp 6 10 base gate T fv 8 1 2 T tq 0 6 base gate T ng fv 8
1 2 T tp 0 6 base gate F gate T fv 8 1 2 T tq 0 6 F gate T ng fv 8 1 2 T tp 0 6 base gate T ng fv 7 0 1 T tp 6 10 base
gate T fv 7 0 1 T tq 6 10 base fv 7 0 1 base gate F gate T fv 7 0 1 T tq 6 10 F gate T ng fv 7 0 1 T tp 6 10 base gate
T fv 8 1 2 T tp 1 6 base gate F gate T fv 8 1 2 T tp 1 6 F gate T ng fv 8 1 2 T tq 1 6 base gate T fv 8 0 2 T tp 6 16
base gate T ng fv 8 0 2 T tq 6 16 base gate F gate T fv 8 0 2 T tp 6 16 F gate T ng fv 8 0 2 T tq 6 16 base gate T lv
3 5 6 0 2 T tq 6 16 base lv 3 5 6 0 2 base gate T ng lv 3 5 6 0 2 T tp 6 16 base tp 6 16 base gate F gate T lv 3 5 6 0
2 T tq 6 16 F gate T ng lv 3 5 6 0 2 T tp 6 16 base gate T ng lv 3 5 6 0 2 T tq 6 16 base tq 6 16 base ng lv 3 5 6 0 2
base gate F gate T lv 3 5 6 0 2 T tp 6 16 F gate T ng lv 3 5 6 0 2 T tq 6 16 base tq 6 19 base tp 6 25 base tq 6 25
base tq 6 27 base tp 6 29 base tq 7 16 base gate T fv 5 3 5 T tq 7 11 base tq 7 11 base gate T ng fv 5 3 5 T tp 7 11
base gate F gate T fv 5 3 5 T tq 7 11 F gate T ng fv 5 3 5 T tp 7 11 base tp 7 40 base tq 10 14 base tp 10 14 base tp
10 19 base tq 10 15 base tp 10 17 base gate T ng fv 1 2 3 T tq 10 14 base gate T fv 1 2 3 T tp 10 14 base gate F gate
T fv 1 2 3 T tp 10 14 F gate T ng fv 1 2 3 T tq 10 14 base gate T ng mv 1 16 19 T tq 10 13 base tq 10 13 base ng mv 1
16 19 base gate F gate T mv 1 16 19 T tp 10 13 F gate T ng mv 1 16 19 T tq 10 13 base gate F gate T fv 2 4 6 T tp 10
16 F gate T ng fv 2 4 6 T tq 10 16 base gate T fv 3 2 6 T tq 10 16 base gate T ng fv 3 2 6 T tp 10 16 base tp 10 16
base gate F gate T fv 3 2 6 T tq 10 16 F gate T ng fv 3 2 6 T tp 10 16 base gate T fv 4 2 3 T tp 10 14 base gate T ng
fv 4 2 3 T tq 10 14 base gate F gate T fv 4 2 3 T tp 10 14 F gate T ng fv 4 2 3 T tq 10 14 base gate T fv 8 1 2 T tp
10 19 base gate F gate T fv 8 1 2 T tp 10 19 F gate T ng fv 8 1 2 T tq 10 19 base tq 10 24 base tp 10 29 base tp 10 11
base tp 10 33 base tp 10 39 base tq 11 14 base tq 11 18 base tp 11 19 base tq 11 20 base tp 7 11 base tp 11 17 base tq
11 13 base tq 11 15 base gate T fv 1 2 3 T tq 1 11 base gate F gate T fv 1 2 3 T tq 1 11 F gate T ng fv 1 2 3 T tp 1
11 base tq 6 11 base gate T kv 3 4 15 T tp 11 16 base gate T ng kv 3 4 15 T tq 11 16 base gate F gate T kv 3 4 15 T tp
11 16 F gate T ng kv 3 4 15 T tq 11 16 base gate T kv 3 4 15 T tq 11 18 base gate F gate T kv 3 4 15 T tq 11 18 F gate
T ng kv 3 4 15 T tp 11 18 base tp 11 15 base tq 11 17 base gate T ng fv 4 2 3 T tq 1 11 base gate T fv 4 2 3 T tp 1 11
base gate F gate T fv 4 2 3 T tp 1 11 F gate T ng fv 4 2 3 T tq 1 11 base gate T ng fv 2 3 4 T tq 11 13 base gate T fv
2 3 4 T tp 11 13 base gate F gate T fv 2 3 4 T tp 11 13 F gate T ng fv 2 3 4 T tq 11 13 base tq 11 19 base tp 11 12
base gate T fv 6 0 4 T tq 5 11 base gate F gate T fv 6 0 4 T tq 5 11 F gate T ng fv 6 0 4 T tp 5 11 base gate T fv 4 2
3 T tq 11 14 base gate T ng fv 4 2 3 T tp 11 14 base gate F gate T fv 4 2 3 T tq 11 14 F gate T ng fv 4 2 3 T tp 11 14
base gate T fv 6 0 4 T tq 11 19 base gate F gate T fv 6 0 4 T tq 11 19 F gate T ng fv 6 0 4 T tp 11 19 base gate T ng
fv 7 0 4 T tp 11 19 base gate T fv 7 0 4 T tq 11 19 base gate F gate T fv 7 0 4 T tq 11 19 F gate T ng fv 7 0 4 T tp
11 19 base gate T fv 7 0 5 T tp 11 13 base gate T ng fv 7 0 5 T tq 11 13 base gate F gate T fv 7 0 5 T tp 11 13 F gate
T ng fv 7 0 5 T tq 11 13 base gate F gate F gate T fv 3 2 6 T ng kv 3 4 15 F gate T kv 3 4 15 T ng fv 3 2 6 T tq 11 16
base gate F gate F gate F gate T fv 3 2 6 T kv 3 4 15 F gate T ng fv 3 2 6 T ng kv 3 4 15 T tp 11 16 F gate F gate F
gate T fv 3 2 6 T ng kv 3 4 15 F gate T kv 3 4 15 T ng fv 3 2 6 T tq 11 16 base gate F gate T fv 3 2 6 T tq 11 15 F
gate T ng fv 3 2 6 T tp 11 15 base gate T ng fv 5 3 5 T tq 11 17 base gate T fv 5 3 5 T tp 11 17 base gate F gate T fv
5 3 5 T tp 11 17 F gate T ng fv 5 3 5 T tq 11 17 base gate T ng fv 6 4 6 T tp 11 15 base gate T fv 6 4 6 T tq 11 15
base gate F gate T fv 6 4 6 T tq 11 15 F gate T ng fv 6 4 6 T tp 11 15 base gate T fv 8 2 5 T tp 11 17 base gate T ng
fv 8 2 5 T tq 11 17 base gate F gate T fv 8 2 5 T tp 11 17 F gate T ng fv 8 2 5 T tq 11 17 base tq 11 22 base tp 11 22
base tq 11 25 base tp 11 13 base tp 11 14 base tq 11 36 base tp 11 39 base tq 11 40 base tp 11 40 base tq 11 42 base
gate T ng fv 6 4 6 T tp 12 17 base tp 12 17 base gate T fv 6 4 6 T tq 12 17 base gate F gate T fv 6 4 6 T tq 12 17 F
gate T ng fv 6 4 6 T tp 12 17 base tq 12 19 base tq 12 42 base tq 2 13 base tp 13 16 base tp 13 18 base tq 13 16 base
gate T ng kv 3 3 16 T tq 13 15 base gate F gate T kv 3 3 16 T tp 13 15 F gate T ng kv 3 3 16 T tq 13 15 base gate T ng
fv 1 2 3 T tp 13 17 base tp 13 17 base gate T fv 1 2 3 T tq 13 17 base gate F gate T fv 1 2 3 T tq 13 17 F gate T ng
fv 1 2 3 T tp 13 17 base gate T ng fv 4 2 3 T tq 13 17 base tq 13 17 base gate F gate T fv 4 2 3 T tp 13 17 F gate T
ng fv 4 2 3 T tq 13 17 base gate T ng lv 2 3 4 0 5 T tq 13 19 base tq 13 19 base gate F gate T lv 2 3 4 0 5 T tp 13 19
F gate T ng lv 2 3 4 0 5 T tq 13 19 base tq 13 14 base gate T ng fv 5 3 5 T tq 13 19 base gate F gate T fv 5 3 5 T tp
13 19 F gate T ng fv 5 3 5 T tq 13 19 base gate T ng fv 6 4 6 T tq 13 17 base gate T fv 6 4 6 T tp 13 17 base gate F
gate T fv 6 4 6 T tp 13 17 F gate T ng fv 6 4 6 T tq 13 17 base gate T ng fv 8 2 5 T tq 13 17 base gate F gate T fv 8
2 5 T tp 13 17 F gate T ng fv 8 2 5 T tq 13 17 base tq 13 25 base tp 13 25 base tp 13 27 base tp 13 29 base tp 2 13
base tp 13 36 base tp 13 39 base tp 13 40 base tp 13 41 base tq 13 42 base tq 0 14"

/-- Names, chunk 4. -/
noncomputable def namesCore4 : List W := prefix_terms% W V "
base tq 7 14 base tp 14 17 base tp 14 15 base tq 14 19 base tq 14 16 base tp 0 14 base tp 7 14 base gate T fv 3 1 6 T
tp 14 16 base tp 14 16 base gate T ng fv 3 1 6 T tq 14 16 base gate F gate T fv 3 1 6 T tp 14 16 F gate T ng fv 3 1 6
T tq 14 16 base gate T fv 5 0 4 T tp 14 15 base gate F gate T fv 5 0 4 T tp 14 15 F gate T ng fv 5 0 4 T tq 14 15 base
gate T fv 5 0 5 T tq 14 16 base gate F gate T fv 5 0 5 T tq 14 16 F gate T ng fv 5 0 5 T tp 14 16 base gate T ng fv 7
0 5 T tp 14 16 base gate T fv 7 0 5 T tq 14 16 base gate F gate T fv 7 0 5 T tq 14 16 F gate T ng fv 7 0 5 T tp 14 16
base gate T ng fv 8 1 2 T tp 14 15 base gate T fv 8 1 2 T tq 14 15 base tq 14 15 base gate F gate T fv 8 1 2 T tq 14
15 F gate T ng fv 8 1 2 T tp 14 15 base gate T lv 3 5 6 1 2 T tp 14 16 base gate T ng lv 3 5 6 1 2 T tq 14 16 base
gate F gate T lv 3 5 6 1 2 T tp 14 16 F gate T ng lv 3 5 6 1 2 T tq 14 16 base tp 14 36 base tp 15 19 base tq 15 19
base tq 9 15 base tq 15 16 base tp 15 16 base tp 15 20 base tq 2 15 base gate T kv 3 3 16 T tp 15 17 base gate F gate
T kv 3 3 16 T tp 15 17 F gate T ng kv 3 3 16 T tq 15 17 base tq 6 15 base gate T fv 3 2 6 T tq 15 17 base gate T ng fv
3 2 6 T tp 15 17 base gate F gate T fv 3 2 6 T tq 15 17 F gate T ng fv 3 2 6 T tp 15 17 base gate T ng fv 7 0 4 T tq
15 17 base gate T fv 7 0 4 T tp 15 17 base gate F gate T fv 7 0 4 T tp 15 17 F gate T ng fv 7 0 4 T tq 15 17 base gate
T ng fv 5 3 4 T tp 14 15 base gate F gate T fv 5 3 4 T tq 14 15 F gate T ng fv 5 3 4 T tp 14 15 base gate T fv 6 4 6 T
tp 15 16 base gate F gate T fv 6 4 6 T tp 15 16 F gate T ng fv 6 4 6 T tq 15 16 base gate T ng fv 8 2 5 T tp 15 16
base gate F gate T fv 8 2 5 T tq 15 16 F gate T ng fv 8 2 5 T tp 15 16 base tq 15 23 base tq 15 24 base tq 15 39 base
tq 15 40 base tp 15 40 base tq 15 42 base tq 12 16 base tp 2 16 base tq 2 16 base tp 16 19 base tq 8 16 base tq 16 19
base tq 16 20 base gate T kv 3 3 16 T tq 1 16 base gate T ng kv 3 3 16 T tp 1 16 base gate F gate T kv 3 3 16 T tq 1
16 F gate T ng kv 3 3 16 T tp 1 16 base gate T fv 0 3 5 T tq 16 17 base gate T ng fv 0 3 5 T tp 16 17 base gate F gate
T fv 0 3 5 T tq 16 17 F gate T ng fv 0 3 5 T tp 16 17 base gate T ng fv 0 3 5 T tq 16 17 base gate F gate T fv 0 3 5 T
tp 16 17 F gate T ng fv 0 3 5 T tq 16 17 base gate T kv 3 3 16 T tp 16 19 base gate T ng kv 3 3 16 T tq 16 19 base
gate F gate T kv 3 3 16 T tp 16 19 F gate T ng kv 3 3 16 T tq 16 19 base gate T kv 3 4 15 T tp 16 17 base gate T ng kv
3 4 15 T tq 16 17 base gate F gate T kv 3 4 15 T tp 16 17 F gate T ng kv 3 4 15 T tq 16 17 base gate T kv 3 4 15 T tq
16 19 base gate T ng kv 3 4 15 T tp 16 19 base gate F gate T kv 3 4 15 T tq 16 19 F gate T ng kv 3 4 15 T tp 16 19
base tq 10 16 base tp 7 16 base tp 3 16 base gate T mv 1 16 19 T tp 3 16 base gate T ng mv 1 16 19 T tq 3 16 base gate
F gate T mv 1 16 19 T tp 3 16 F gate T ng mv 1 16 19 T tq 3 16 base gate T fv 2 1 6 T tp 16 19 base gate T ng fv 2 1 6
T tq 16 19 base gate F gate T fv 2 1 6 T tp 16 19 F gate T ng fv 2 1 6 T tq 16 19 base gate T fv 2 3 4 T tp 16 17 base
gate T ng fv 2 3 4 T tq 16 17 base gate F gate T fv 2 3 4 T tp 16 17 F gate T ng fv 2 3 4 T tq 16 17 base gate T ng fv
7 0 4 T tp 16 19 base gate T fv 7 0 4 T tq 16 19 base gate F gate T fv 7 0 4 T tq 16 19 F gate T ng fv 7 0 4 T tp 16
19 base gate T ng fv 5 3 5 T tq 14 16 base gate F gate T fv 5 3 5 T tp 14 16 F gate T ng fv 5 3 5 T tq 14 16 base gate
T ng fv 5 3 5 T tp 15 16 base gate F gate T fv 5 3 5 T tq 15 16 F gate T ng fv 5 3 5 T tp 15 16 base gate T ng fv 5 3
5 T tq 16 20 base gate F gate T fv 5 3 5 T tp 16 20 F gate T ng fv 5 3 5 T tq 16 20 base gate T fv 6 4 6 T tp 16 17
base gate F gate T fv 6 4 6 T tp 16 17 F gate T ng fv 6 4 6 T tq 16 17 base tp 16 25 base tq 16 25 base tp 16 27 base
tp 16 30 base tq 16 33 base tp 16 36 base tq 16 39 base tp 16 39 base tq 16 40 base tq 16 42 base tq 12 17 base tq 17
18 base tp 17 19 base tq 14 17 base tp 17 20 base gate T fv 8 0 5 T tp 1 17 base gate F gate T fv 8 0 5 T tp 1 17 F
gate T ng fv 8 0 5 T tq 1 17 base gate T fv 8 0 5 T tq 13 17 base gate F gate T fv 8 0 5 T tq 13 17 F gate T ng fv 8 0
5 T tp 13 17 base lv 2 3 4 0 6 base tp 17 24 base tq 17 27 base tp 17 33 base tq 17 33 base tp 17 39 base tq 17 39
base tp 17 40 base tq 17 41 base tq 17 42 base tp 17 42 base tq 18 40 base tq 2 19 base tp 18 19 base gate T fv 6 4 6
T tq 11 19 base gate F gate T fv 6 4 6 T tq 11 19 F gate T ng fv 6 4 6 T tp 11 19 base tq 19 33 base tp 19 36 base tp
19 40 base gate T ng kv 3 4 15 T tp 3 23 base gate F gate T kv 3 4 15 T tq 3 23 F gate T ng kv 3 4 15 T tp 3 23 base
tp 1 23 base tq 2 23 base tp 5 24 base tp 3 24 base tp 19 24 base tq 14 24 base tq 3 24 base gate T fv 2 3 4 T tp 3 24
base gate T ng fv 2 3 4 T tq 3 24 base gate F gate T fv 2 3 4 T tp 3 24 F gate T ng fv 2 3 4 T tq 3 24 base tq 12 24
base tp 1 24 base tq 11 24 base tp 14 24 base tp 12 24 base tq 19 24 base gate T fv 3 1 6 T tq 19 24 base gate F gate
T fv 3 1 6 T tq 19 24 F gate T ng fv 3 1 6 T tp 19 24 base tp 15 24 base gate T lv 2 3 4 0 6 T tp 17 24 base gate F
gate T lv 2 3 4 0 6 T tp 17 24 F gate T ng lv 2 3 4 0 6 T tq 17 24 base tq 19 25 base tp 8 25 base tq 10 25 base tp 11
25 base gate T ng fv 0 3 5 T tq 10 25 base gate F gate T fv 0 3 5 T tp 10 25 F gate T ng fv 0 3 5 T tq 10 25 base gate
T ng fv 0 3 5 T tp 10 25 base tp 10 25 base gate T fv 0 3 5 T tq 10 25 base gate F gate T fv 0 3 5 T tq 10 25 F gate T
ng fv 0 3 5 T tp 10 25 base gate T fv 1 3 5 T tq 6 25 base gate T ng fv 1 3 5 T tp 6 25 base gate F gate T fv 1 3 5 T
tq 6 25 F gate T ng fv 1 3 5 T tp 6 25 base gate T fv 5 3 5 T tp 0 25 base gate T ng fv 5 3 5 T tq 0 25 base gate F
gate T fv 5 3 5 T tp 0 25 F gate T ng fv 5 3 5 T tq 0 25 base gate T ng fv 2 3 6 T tq 11 25 base gate T fv 2 3 6 T tp
11 25 base gate F gate T fv 2 3 6 T tp 11 25 F gate T ng fv 2 3 6 T tq 11 25 base gate T ng fv 8 0 2 T tq 5 25 base
gate T fv 8 0 2 T tp 5 25 base gate F gate T fv 8 0 2 T tp 5 25 F gate T ng fv 8 0 2 T tq 5 25 base tp 17 25 base tp
25 33 base gate T ng fv 2 3 6 T tp 11 26 base gate T fv 2 3 6 T tq 11 26 base gate F gate T fv 2 3 6 T tq 11 26 F gate
T ng fv 2 3 6 T tp 11 26 base tp 26 33 base tp 17 26 base tq 2 27 base tp 17 27 base tq 5 27 base gate T fv 1 3 5 T tp
4 27 base gate F gate T fv 1 3 5 T tp 4 27 F gate T ng fv 1 3 5 T tq 4 27 base gate T ng fv 2 3 6 T tq 11 27 base gate
T fv 2 3 6 T tp 11 27 base gate F gate T fv 2 3 6 T tp 11 27 F gate T ng fv 2 3 6 T tq 11 27 base gate T ng fv 2 3 6 T
tq 16 27"

/-- Names, chunk 5. -/
noncomputable def namesCore5 : List W := prefix_terms% W V "
base gate T fv 2 3 6 T tp 16 27 base gate F gate T fv 2 3 6 T tp 16 27 F gate T ng fv 2 3 6 T tq 16 27 base gate T ng
fv 5 3 5 T tp 17 27 base gate T fv 5 3 5 T tq 17 27 base gate F gate T fv 5 3 5 T tq 17 27 F gate T ng fv 5 3 5 T tp
17 27 base gate T lv 3 5 6 1 2 T tp 14 27 base gate T ng lv 3 5 6 1 2 T tq 14 27 base tq 14 27 base gate F gate T lv 3
5 6 1 2 T tp 14 27 F gate T ng lv 3 5 6 1 2 T tq 14 27 base tp 27 33 base tq 0 29 base gate T ng fv 7 0 1 T tp 10 29
base gate T fv 7 0 1 T tq 10 29 base gate F gate T fv 7 0 1 T tq 10 29 F gate T ng fv 7 0 1 T tp 10 29 base gate T ng
fv 6 0 6 T tq 2 30 base gate T fv 6 0 6 T tp 2 30 base gate F gate T fv 6 0 6 T tp 2 30 F gate T ng fv 6 0 6 T tq 2 30
base tq 11 30 base tp 5 30 base gate T fv 5 3 5 T tq 11 30 base gate T ng fv 5 3 5 T tp 11 30 base gate F gate T fv 5
3 5 T tq 11 30 F gate T ng fv 5 3 5 T tp 11 30 base tq 30 40 base tp 9 33 base tp 19 33 base tp 15 33 base gate T ng
fv 1 2 3 T tp 1 33 base gate T fv 1 2 3 T tq 1 33 base gate F gate T fv 1 2 3 T tq 1 33 F gate T ng fv 1 2 3 T tp 1 33
base tp 0 33 base gate T fv 8 0 2 T tq 0 33 base gate T ng fv 8 0 2 T tp 0 33 base gate F gate T fv 8 0 2 T tq 0 33 F
gate T ng fv 8 0 2 T tp 0 33 base gate T ng fv 8 0 1 T tq 1 33 base gate T fv 8 0 1 T tp 1 33 base gate F gate T fv 8
0 1 T tp 1 33 F gate T ng fv 8 0 1 T tq 1 33 base gate T kv 3 4 15 T tq 3 33 base gate T ng kv 3 4 15 T tp 3 33 base
tp 3 33 base gate F gate T kv 3 4 15 T tq 3 33 F gate T ng kv 3 4 15 T tp 3 33 base tq 15 33 base gate T ng kv 3 3 16
T tq 4 33 base gate F gate T kv 3 3 16 T tp 4 33 F gate T ng kv 3 3 16 T tq 4 33 base gate T ng fv 1 3 4 T tq 3 33
base gate T fv 1 3 4 T tp 3 33 base gate F gate T fv 1 3 4 T tp 3 33 F gate T ng fv 1 3 4 T tq 3 33 base tp 18 33 base
gate T ng lv 0 1 3 4 5 T tq 9 33 base gate T lv 0 1 3 4 5 T tp 9 33 base gate F gate T lv 0 1 3 4 5 T tp 9 33 F gate T
ng lv 0 1 3 4 5 T tq 9 33 base tp 7 33 base gate T fv 2 3 4 T tp 3 33 base gate T ng fv 2 3 4 T tq 3 33 base gate F
gate T fv 2 3 4 T tp 3 33 F gate T ng fv 2 3 4 T tq 3 33 base gate T ng fv 4 2 3 T tp 1 33 base gate T fv 4 2 3 T tq 1
33 base gate F gate T fv 4 2 3 T tq 1 33 F gate T ng fv 4 2 3 T tp 1 33 base gate T ng fv 8 0 2 T tp 3 33 base gate T
fv 8 0 2 T tq 3 33 base gate F gate T fv 8 0 2 T tq 3 33 F gate T ng fv 8 0 2 T tp 3 33 base gate T fv 7 0 5 T tq 1 33
base gate T ng fv 7 0 5 T tp 1 33 base gate F gate T fv 7 0 5 T tq 1 33 F gate T ng fv 7 0 5 T tp 1 33 base gate T ng
fv 2 3 6 T tp 11 33 base gate T fv 2 3 6 T tq 11 33 base gate F gate T fv 2 3 6 T tq 11 33 F gate T ng fv 2 3 6 T tp
11 33 base gate T fv 2 3 6 T tp 20 33 base gate T ng fv 2 3 6 T tq 20 33 base tq 20 33 base gate F gate T fv 2 3 6 T
tp 20 33 F gate T ng fv 2 3 6 T tq 20 33 base gate T lv 3 5 6 0 2 T tq 13 33 base tq 13 33 base gate F gate T lv 3 5 6
0 2 T tq 13 33 F gate T ng lv 3 5 6 0 2 T tp 13 33 base gate T lv 3 5 6 0 2 T tp 13 33 base tp 13 33 base gate T ng lv
3 5 6 0 2 T tq 13 33 base gate F gate T lv 3 5 6 0 2 T tp 13 33 F gate T ng lv 3 5 6 0 2 T tq 13 33 base gate T fv 3 1
6 T tp 5 33 base gate F gate T fv 3 1 6 T tp 5 33 F gate T ng fv 3 1 6 T tq 5 33 base gate T fv 4 2 3 T tp 15 33 base
gate T ng fv 4 2 3 T tq 15 33 base gate F gate T fv 4 2 3 T tp 15 33 F gate T ng fv 4 2 3 T tq 15 33 base gate T ng fv
7 0 4 T tq 15 33 base gate T fv 7 0 4 T tp 15 33 base gate F gate T fv 7 0 4 T tp 15 33 F gate T ng fv 7 0 4 T tq 15
33 base gate T fv 8 2 5 T tp 11 33 base gate T ng fv 8 2 5 T tq 11 33 base gate F gate T fv 8 2 5 T tp 11 33 F gate T
ng fv 8 2 5 T tq 11 33 base tp 33 36 base tq 0 36 base tq 7 36 base tp 0 36 base tp 7 36 base tp 12 36 base tp 17 36
base tq 12 36 base tq 17 36 base tq 4 36 base gate T ng fv 1 2 3 T tq 14 36 base gate T fv 1 2 3 T tp 14 36 base gate
F gate T fv 1 2 3 T tp 14 36 F gate T ng fv 1 2 3 T tq 14 36 base gate T ng fv 7 0 5 T tp 1 36 base gate F gate T fv 7
0 5 T tq 1 36 F gate T ng fv 7 0 5 T tp 1 36 base gate T fv 7 0 5 T tp 1 36 base gate T ng fv 7 0 5 T tq 1 36 base
gate F gate T fv 7 0 5 T tp 1 36 F gate T ng fv 7 0 5 T tq 1 36 base tp 11 36 base tq 16 36 base gate T lv 1 2 4 0 6 T
tq 3 36 base gate F gate T lv 1 2 4 0 6 T tq 3 36 F gate T ng lv 1 2 4 0 6 T tp 3 36 base tq 8 36 base gate T ng fv 7
0 4 T tq 15 36 base gate T fv 7 0 4 T tp 15 36 base gate F gate T fv 7 0 4 T tp 15 36 F gate T ng fv 7 0 4 T tq 15 36
base tq 10 36 base tp 2 39 base tp 18 39 base gate T ng fv 7 0 4 T tq 5 39 base gate T fv 7 0 4 T tp 5 39 base gate F
gate T fv 7 0 4 T tp 5 39 F gate T ng fv 7 0 4 T tq 5 39 base gate T fv 4 2 3 T tp 17 39 base gate T ng fv 4 2 3 T tq
17 39 base gate F gate T fv 4 2 3 T tp 17 39 F gate T ng fv 4 2 3 T tq 17 39 base gate T ng fv 7 0 5 T tq 16 39 base
gate T fv 7 0 5 T tp 16 39 base gate F gate T fv 7 0 5 T tp 16 39 F gate T ng fv 7 0 5 T tq 16 39 base tq 4 39 base tq
14 39 base tq 19 39 base tp 5 40 base tp 20 40 base tp 12 40 base gate T fv 3 1 2 T tq 13 40 base gate T ng fv 3 1 2 T
tp 13 40 base gate F gate T fv 3 1 2 T tq 13 40 F gate T ng fv 3 1 2 T tp 13 40 base gate T lv 1 2 5 0 4 T tp 4 40
base gate T ng lv 1 2 5 0 4 T tq 4 40 base gate F gate T lv 1 2 5 0 4 T tp 4 40 F gate T ng lv 1 2 5 0 4 T tq 4 40
base tq 6 40 base gate T ng fv 7 0 5 T tp 5 40 base gate F gate T fv 7 0 5 T tq 5 40 F gate T ng fv 7 0 5 T tp 5 40
base tp 14 40 base tp 10 40 base tp 20 42 base gate T ng fv 0 3 6 T tq 5 42 base gate T fv 0 3 6 T tp 5 42 base gate F
gate T fv 0 3 6 T tp 5 42 F gate T ng fv 0 3 6 T tq 5 42 qv 0 25 4 13 T qv 0 25 4 13 F qv 0 27 6 14 T qv 0 27 11 13 T
qv 0 31 15 17 F qv 0 33 15 19 F base gate T fv 3 1 6 T ng fv 7 0 5 base gate F gate T fv 3 1 6 T ng fv 7 0 5 F gate T
fv 7 0 5 T ng fv 3 1 6 qv 0 36 4 10 T qv 0 36 10 16 T qv 0 36 6 11 F wgate T base tq 11 36 T qv 0 36 6 11 F wgate F
wgate T base tp 11 36 T qv 0 36 6 11 T F wgate T base tq 11 36 T qv 0 36 6 11 F wgate T base tp 16 36 T qv 0 36 10 16
T wgate F wgate T base tp 16 36 T qv 0 36 10 16 T F wgate T base tq 16 36 T qv 0 36 10 16 F wgate T base tq 2 36 T qv
0 36 4 10 T wgate F wgate T base tp 2 36 T qv 0 36 4 10 F F wgate T base tq 2 36 T qv 0 36 4 10 T wgate T base tp 16
36 T qv 0 36 4 10 T wgate F wgate T base tp 16 36 T qv 0 36 4 10 T F wgate T base tq 16 36 T qv 0 36 4 10 F qv 0 36 3
6 T qv 0 36 6 15 T wgate T base tq 15 36 T qv 0 36 6 15 T wgate F wgate T base tp 15 36 T qv 0 36 6 15 F F wgate T
base tq 15 36 T qv 0 36 6 15 T wgate T base tp 2 36 T qv 0 36 3 6 T wgate F wgate T base tp 2 36 T qv 0 36 3 6 T F
wgate T base tq 2 36 T qv 0 36 3 6 F wgate T base tq 15 36 T qv 0 36 3 6 T wgate F wgate T base tp 15 36 T qv 0 36 3 6
F F wgate T base tq 15 36 T qv 0 36 3 6 T wgate T base tp 7 36 T qv 0 36 0 6 F qv 0 36 0 6 F wgate F wgate T base tp 7
36 T qv 0 36 0 6 F F wgate T base tq 7 36 T qv 0 36 0 6 T wgate T base tp 2 36 T qv 0 36 0 6 F wgate F wgate T base tp
2 36 T qv 0 36 0 6 F F wgate T base tq 2 36 T qv 0 36 0 6 T wgate T base tq 7 36 T qv 0 36 0 10 F qv 0 36 0 10 F wgate
F wgate T base tp 7 36 T qv 0 36 0 10 T F wgate T base tq 7 36 T qv 0 36 0 10 F wgate T base tq 2 36 T qv 0 36 0 10 F
wgate F wgate T base tp 2 36 T qv 0 36 0 10 T F wgate T base tq 2 36 T qv 0 36 0 10 F qv 0 36 10 17 T wgate T base tq
17 36 T qv 0 36 10 17 T wgate F wgate T base tp 17 36 T qv 0 36 10 17 F F wgate T base tq 17 36 T qv 0 36 10 17 T base
gate T fv 4 1 2 T fv 7 0 1 base gate F gate T fv 4 1 2 T fv 7 0 1 F gate T ng fv 4 1 2 T ng fv 7 0 1 base gate T fv 4
1 2 T ng fv 7 0 1 base ng fv 7 0 1 base gate T fv 7 0 1 T ng fv 4 1 2 base gate F gate T fv 4 1 2 T ng fv 7 0 1 F gate
T fv 7 0 1 T ng fv 4 1 2 qv 0 39 0 6 T qv 0 39 0 6 F qv 0 39 13 16 T qv 0 39 13 16 F qv 0 40 17 19 T base gate T fv 8
0 2 T ng fv 6 0 1 base gate T fv 6 0 1 T ng fv 8 0 2"

/-- Names, chunk 6. -/
noncomputable def namesCore6 : List W := prefix_terms% W V "
base gate F gate T fv 6 0 1 T ng fv 8 0 2 F gate T fv 8 0 2 T ng fv 6 0 1 qv 0 42 0 1 F base yv 1 1 5 2 3 base yv 1 2
3 1 5 base yv 1 1 5 2 6 base yv 1 2 6 1 5 base yv 1 1 3 2 6 base yv 1 2 6 1 3 base yv 1 1 3 5 6 base yv 1 5 6 1 3 base
yv 1 2 3 5 6 base yv 1 5 6 2 3 base fail 1 [ 1 2 5 3 6 ] base tpv 1 261 0 base yv 1 0 6 1 3 base yv 1 1 3 0 6 base yv
1 0 6 1 5 base yv 1 1 5 0 6 base yv 1 0 3 1 5 base yv 1 1 5 0 3 base yv 1 0 3 6 5 base yv 1 6 5 0 3 base yv 1 1 3 6 5
base yv 1 6 5 1 3 base fail 1 [ 0 1 6 3 5 ] base tpv 1 261 256 base tpv 1 5 0 base yv 3 1 5 2 3 base yv 3 2 3 1 5 base
yv 3 1 5 2 4 base yv 3 2 4 1 5 base yv 3 1 5 2 6 base yv 3 2 6 1 5 base yv 3 1 3 2 4 base yv 3 2 4 1 3 base yv 3 1 3 2
6 base yv 3 2 6 1 3 base yv 3 1 4 2 6 base yv 3 2 6 1 4 base yv 3 1 3 5 4 base yv 3 5 4 1 3 base yv 3 1 3 5 6 base yv
3 5 6 1 3 base yv 3 1 4 5 6 base yv 3 5 6 1 4 base yv 3 1 4 3 6 base yv 3 3 6 1 4 base yv 3 2 3 5 4 base yv 3 5 4 2 3
base yv 3 2 3 5 6 base yv 3 5 6 2 3 base yv 3 2 4 5 6 base yv 3 5 6 2 4 base yv 3 2 4 3 6 base yv 3 3 6 2 4 base yv 3
5 4 3 6 base yv 3 3 6 5 4 base fail 3 [ 1 2 5 3 4 6 ] base tpv 3 88 64 base yv 3 2 4 3 6 base yv 3 3 6 2 4 base fail 3
[ 2 3 4 6 ] base tpv 3 24 0 base yv 4 1 5 2 3 base yv 4 2 3 1 5 base yv 4 1 5 2 6 base yv 4 2 6 1 5 base yv 4 1 3 2 6
base yv 4 2 6 1 3 base yv 4 1 3 5 6 base yv 4 5 6 1 3 base yv 4 2 3 5 6 base yv 4 5 6 2 3 base fail 4 [ 1 2 5 3 6 ]
base yv 4 2 3 5 6 base yv 4 5 6 2 3 base fail 4 [ 2 5 3 6 ] base ng fv 5 0 5 base tpv 4 12 0 base tpv 4 44 32 base yv
5 1 3 2 4 base yv 5 2 4 1 3 base yv 5 1 3 2 6 base yv 5 2 6 1 3 base yv 5 1 4 2 6 base yv 5 2 6 1 4 base yv 5 1 4 3 6
base yv 5 3 6 1 4 base yv 5 2 4 3 6 base yv 5 3 6 2 4 base fail 5 [ 1 2 3 4 6 ] base yv 5 0 2 1 3 base yv 5 1 3 0 2
base yv 5 0 2 1 4 base yv 5 1 4 0 2 base yv 5 0 3 1 4 base yv 5 1 4 0 3 base yv 5 0 3 2 4 base yv 5 2 4 0 3 base yv 5
1 3 2 4 base yv 5 2 4 1 3 base fail 5 [ 0 1 2 3 4 ] base tpv 5 82 64 base tpv 5 18 0 base yv 11 0 6 1 3 base yv 11 1 3
0 6 base yv 11 0 6 1 5 base yv 11 1 5 0 6 base yv 11 0 3 1 5 base yv 11 1 5 0 3 base yv 11 0 3 6 5 base yv 11 6 5 0 3
base yv 11 1 3 6 5 base yv 11 6 5 1 3 base fail 11 [ 0 1 6 3 5 ] base tpv 11 192 0 base yv 11 0 3 5 6 base yv 11 5 6 0
3 base fail 11 [ 0 5 3 6 ] base tpv 11 194 192 base yv 11 0 2 5 6 base yv 11 5 6 0 2 base fail 11 [ 0 5 2 6 ] base yv
11 0 6 4 3 base yv 11 4 3 0 6 base yv 11 0 6 4 5 base yv 11 4 5 0 6 base yv 11 0 3 4 5 base yv 11 4 5 0 3 base yv 11 0
3 6 5 base yv 11 6 5 0 3 base yv 11 4 3 6 5 base yv 11 6 5 4 3 base fail 11 [ 0 4 6 3 5 ] base yv 11 0 6 4 2 base yv
11 4 2 0 6 base yv 11 0 6 4 5 base yv 11 4 5 0 6 base yv 11 0 2 4 5 base yv 11 4 5 0 2 base yv 11 0 2 6 5 base yv 11 6
5 0 2 base yv 11 4 2 6 5 base yv 11 6 5 4 2 base fail 11 [ 0 4 6 2 5 ] sf 0 11 0 0 [ 0 4 6 2 5 ] base tpv 11 208 192
base tpv 11 208 0 base yv 13 0 3 5 4 base yv 13 5 4 0 3 base yv 13 0 3 5 6 base yv 13 5 6 0 3 base yv 13 0 4 5 6 base
yv 13 5 6 0 4 base yv 13 0 4 3 6 base yv 13 3 6 0 4 base yv 13 5 4 3 6 base yv 13 3 6 5 4 base fail 13 [ 0 5 3 4 6 ]
base yv 13 0 3 4 5 base yv 13 4 5 0 3 base fail 13 [ 0 4 3 5 ] base yv 13 0 3 2 4 base yv 13 2 4 0 3 base fail 13 [ 0
2 3 4 ] base tpv 13 84 16 base tpv 13 68 0 base yv 14 0 6 1 3 base yv 14 1 3 0 6 base yv 14 0 6 1 5 base yv 14 1 5 0 6
base yv 14 0 3 1 5 base yv 14 1 5 0 3 base yv 14 0 3 6 5 base yv 14 6 5 0 3 base yv 14 1 3 6 5 base yv 14 6 5 1 3 base
fail 14 [ 0 1 6 3 5 ] base tpv 14 160 0 sf 0 14 0 0 [ 0 1 6 3 5 ] base tpv 14 168 160 base yv 14 0 2 1 3 base yv 14 1
3 0 2 base yv 14 0 2 1 4 base yv 14 1 4 0 2 base yv 14 0 3 1 4 base yv 14 1 4 0 3 base yv 14 0 3 2 4 base yv 14 2 4 0
3 base yv 14 1 3 2 4 base yv 14 2 4 1 3 base fail 14 [ 0 1 2 3 4 ] sf 0 14 0 0 [ 0 1 2 3 4 ] base yv 15 2 3 5 6 base
yv 15 5 6 2 3 base fail 15 [ 2 5 3 6 ] base tpv 15 264 0 base yv 15 1 5 2 3 base yv 15 2 3 1 5 base yv 15 1 5 2 6"

/-- Names, chunk 7. -/
noncomputable def namesCore7 : List W := prefix_terms% W V "
base yv 15 2 6 1 5 base yv 15 1 3 2 6 base yv 15 2 6 1 3 base yv 15 1 3 5 6 base yv 15 5 6 1 3 base yv 15 2 3 5 6 base
yv 15 5 6 2 3 base fail 15 [ 1 2 5 3 6 ] base fv 5 3 4 base tpv 15 296 32 base yv 16 2 3 5 4 base yv 16 5 4 2 3 base
yv 16 2 3 5 6 base yv 16 5 6 2 3 base yv 16 2 4 5 6 base yv 16 5 6 2 4 base yv 16 2 4 3 6 base yv 16 3 6 2 4 base yv
16 5 4 3 6 base yv 16 3 6 5 4 base fail 16 [ 2 5 3 4 6 ] base yv 16 2 4 3 6 base yv 16 3 6 2 4 base fail 16 [ 2 3 4 6
] base tpv 16 72 0 base yv 16 0 2 5 6 base yv 16 5 6 0 2 base fail 16 [ 0 5 2 6 ] base tpv 16 88 64 base tpv 16 88 0
base tpv 16 74 72 base yv 16 1 3 2 4 base yv 16 2 4 1 3 base yv 16 1 3 2 6 base yv 16 2 6 1 3 base yv 16 1 4 2 6 base
yv 16 2 6 1 4 base yv 16 1 4 3 6 base yv 16 3 6 1 4 base yv 16 2 4 3 6 base yv 16 3 6 2 4 base fail 16 [ 1 2 3 4 6 ]
base tpv 16 104 32 base tpv 16 120 64 base yv 16 0 2 1 5 base yv 16 1 5 0 2 base fail 16 [ 0 1 2 5 ] base yv 17 0 6 4
2 base yv 17 4 2 0 6 base yv 17 0 6 4 5 base yv 17 4 5 0 6 base yv 17 0 2 4 5 base yv 17 4 5 0 2 base yv 17 0 2 6 5
base yv 17 6 5 0 2 base yv 17 4 2 6 5 base yv 17 6 5 4 2 base fail 17 [ 0 4 6 2 5 ] base tpv 17 384 0 sf 0 17 0 0 [ 0
4 6 2 5 ] base yv 17 0 6 2 4 base yv 17 2 4 0 6 base fail 17 [ 0 2 6 4 ] base tpv 17 388 0 base tpv 17 388 384 base yv
17 0 3 2 4 base yv 17 2 4 0 3 base fail 17 [ 0 2 3 4 ] base yv 19 0 3 5 6 base yv 19 5 6 0 3 base fail 19 [ 0 5 3 6 ]
base tpv 19 272 0 base yv 19 0 3 4 5 base yv 19 4 5 0 3 base fail 19 [ 0 4 3 5 ] base tpv 19 276 272 base tpv 19 336
64 base yv 19 0 3 4 2 base yv 19 4 2 0 3 base yv 19 0 3 4 5 base yv 19 4 5 0 3 base yv 19 0 2 4 5 base yv 19 4 5 0 2
base yv 19 0 2 3 5 base yv 19 3 5 0 2 base yv 19 4 2 3 5 base yv 19 3 5 4 2 base fail 19 [ 0 4 3 2 5 ] base yv 19 0 3
2 4 base yv 19 2 4 0 3 base fail 19 [ 0 2 3 4 ] base yv 21 0 3 2 4 base yv 21 2 4 0 3 base fail 21 [ 0 2 3 4 ] base
tpv 21 137 8 base yv 22 0 3 2 4 base yv 22 2 4 0 3 base fail 22 [ 0 2 3 4 ] base tpv 22 17 0 base tpv 22 81 64 base yv
23 0 3 2 4 base yv 23 2 4 0 3 base fail 23 [ 0 2 3 4 ] base tpv 23 81 64 base tpv 23 65 64 base nv 0 6 8 base tpv 23
321 64 base yv 24 0 3 2 4 base yv 24 2 4 0 3 base fail 24 [ 0 2 3 4 ] base tpv 24 129 0 base tpv 24 137 8 base yv 25 1
5 2 3 base yv 25 2 3 1 5 base yv 25 1 5 2 4 base yv 25 2 4 1 5 base yv 25 1 5 2 6 base yv 25 2 6 1 5 base yv 25 1 3 2
4 base yv 25 2 4 1 3 base yv 25 1 3 2 6 base yv 25 2 6 1 3 base yv 25 1 4 2 6 base yv 25 2 6 1 4 base yv 25 1 3 5 4
base yv 25 5 4 1 3 base yv 25 1 3 5 6 base yv 25 5 6 1 3 base yv 25 1 4 5 6 base yv 25 5 6 1 4 base yv 25 1 4 3 6 base
yv 25 3 6 1 4 base yv 25 2 3 5 4 base yv 25 5 4 2 3 base yv 25 2 3 5 6 base yv 25 5 6 2 3 base yv 25 2 4 5 6 base yv
25 5 6 2 4 base yv 25 2 4 3 6 base yv 25 3 6 2 4 base yv 25 5 4 3 6 base yv 25 3 6 5 4 base fail 25 [ 1 2 5 3 4 6 ]
base tpv 25 261 256 base yv 26 0 3 5 6 base yv 26 5 6 0 3 base fail 26 [ 0 5 3 6 ] base tpv 26 262 256 base ng nv 1 3
7 base yv 27 0 2 1 5 base yv 27 1 5 0 2 base fail 27 [ 0 1 2 5 ] base yv 27 0 2 5 6 base yv 27 5 6 0 2 base fail 27 [
0 5 2 6 ] base tpv 27 10 0 base tpv 27 42 8 base tpv 27 10 8 base yv 29 0 2 5 6 base yv 29 5 6 0 2 base fail 29 [ 0 5
2 6 ] base tpv 29 130 128 base yv 29 0 3 5 6 base yv 29 5 6 0 3 base fail 29 [ 0 5 3 6 ] base tpv 29 130 0 base yv 30
0 3 5 6 base yv 30 5 6 0 3 base fail 30 [ 0 5 3 6 ] base tpv 30 258 256 base tpv 30 266 264 base tpv 30 258 0 base yv
33 0 3 2 4 base yv 33 2 4 0 3 base fail 33 [ 0 2 3 4 ] base yv 33 2 3 5 6 base yv 33 5 6 2 3 base fail 33 [ 2 5 3 6 ]
base tpv 33 132 128 base tpv 33 140 128 base tpv 33 132 0 base tpv 33 388 384 base yv 36 0 2 1 3 base yv 36 1 3 0 2
base yv 36 0 2 1 4 base yv 36 1 4 0 2 base yv 36 0 3 1 4 base yv 36 1 4 0 3 base yv 36 0 3 2 4 base yv 36 2 4 0 3 base
yv 36 1 3 2 4 base yv 36 2 4 1 3 base fail 36 [ 0 1 2 3 4 ] sf 0 36 0 0 [ 0 1 2 3 4 ] base yv 36 0 3 2 4 base yv 36 2
4 0 3 base fail 36 [ 0 2 3 4 ] base tpv 36 136 128 base yv 36 0 3 5 6 base yv 36 5 6 0 3"

/-- Names, chunk 8. -/
noncomputable def namesCore8 : List W := prefix_terms% W V "
base fail 36 [ 0 5 3 6 ] base yv 36 0 3 4 6 base yv 36 4 6 0 3 base fail 36 [ 0 4 3 6 ] base yv 36 0 6 1 3 base yv 36
1 3 0 6 base yv 36 0 6 1 5 base yv 36 1 5 0 6 base yv 36 0 3 1 5 base yv 36 1 5 0 3 base yv 36 0 3 6 5 base yv 36 6 5
0 3 base yv 36 1 3 6 5 base yv 36 6 5 1 3 base fail 36 [ 0 1 6 3 5 ] sf 0 36 0 0 [ 0 1 6 3 5 ] base yv 36 0 6 1 3 base
yv 36 1 3 0 6 base yv 36 0 6 1 4 base yv 36 1 4 0 6 base yv 36 0 3 1 4 base yv 36 1 4 0 3 base yv 36 0 3 6 4 base yv
36 6 4 0 3 base yv 36 1 3 6 4 base yv 36 6 4 1 3 base fail 36 [ 0 1 6 3 4 ] base tpv 36 168 160 base tpv 36 136 0 base
tpv 36 138 8 base tpv 36 138 136 base tpv 39 144 0 base yv 39 0 2 5 6 base yv 39 5 6 0 2 base fail 39 [ 0 5 2 6 ] base
yv 39 0 3 5 6 base yv 39 5 6 0 3 base fail 39 [ 0 5 3 6 ] base tpv 39 208 192 base yv 39 2 4 3 6 base yv 39 3 6 2 4
base fail 39 [ 2 3 4 6 ] base tpv 39 144 128 base tpv 39 152 128 base yv 40 2 4 3 6 base yv 40 3 6 2 4 base fail 40 [
2 3 4 6 ] base yv 40 1 5 2 3 base yv 40 2 3 1 5 base yv 40 1 5 2 4 base yv 40 2 4 1 5 base yv 40 1 5 2 6 base yv 40 2
6 1 5 base yv 40 1 3 2 4 base yv 40 2 4 1 3 base yv 40 1 3 2 6 base yv 40 2 6 1 3 base yv 40 1 4 2 6 base yv 40 2 6 1
4 base yv 40 1 3 5 4 base yv 40 5 4 1 3 base yv 40 1 3 5 6 base yv 40 5 6 1 3 base yv 40 1 4 5 6 base yv 40 5 6 1 4
base yv 40 1 4 3 6 base yv 40 3 6 1 4 base yv 40 2 3 5 4 base yv 40 5 4 2 3 base yv 40 2 3 5 6 base yv 40 5 6 2 3 base
yv 40 2 4 5 6 base yv 40 5 6 2 4 base yv 40 2 4 3 6 base yv 40 3 6 2 4 base yv 40 5 4 3 6 base yv 40 3 6 5 4 base fail
40 [ 1 2 5 3 4 6 ] base tpv 40 120 96 base tpv 40 96 0 base yv 41 2 3 5 6 base yv 41 5 6 2 3 base fail 41 [ 2 5 3 6 ]
base tpv 41 288 0 base nv 5 6 8 base tpv 41 352 64 base yv 42 0 2 1 3 base yv 42 1 3 0 2 base yv 42 0 2 1 4 base yv 42
1 4 0 2 base yv 42 0 3 1 4 base yv 42 1 4 0 3 base yv 42 0 3 2 4 base yv 42 2 4 0 3 base yv 42 1 3 2 4 base yv 42 2 4
1 3 base fail 42 [ 0 1 2 3 4 ] base tpv 42 320 256 base yv 42 0 3 5 6 base yv 42 5 6 0 3 base fail 42 [ 0 5 3 6 ] base
yv 42 0 6 1 3 base yv 42 1 3 0 6 base yv 42 0 6 1 5 base yv 42 1 5 0 6 base yv 42 0 3 1 5 base yv 42 1 5 0 3 base yv
42 0 3 6 5 base yv 42 6 5 0 3 base yv 42 1 3 6 5 base yv 42 6 5 1 3 base fail 42 [ 0 1 6 3 5 ] base tpv 42 336 64 base
tpv 42 324 256 base nv 1 6 8 base tpv 42 326 68 base tpv 42 322 256"

/-- The name chunks of the core. -/
noncomputable def chunksCore : List (List W) := [namesCore0, namesCore1, namesCore2, namesCore3, namesCore4, namesCore5, namesCore6, namesCore7,
  namesCore8]

/-- Rows, chunk 0. -/
noncomputable def rowsCore0 : List Nat := nats% "
0x9000700000016 0x2000700020003000f00040002000300060019 0xc000b00060003001000030004000300060019
0x10000f00060003001000030004000300060019 0xe001100060003001000030004000300060019
0xa000d00060003001000030004000300060019 0x15001300000016 0x10001500020000001000030006000300060019
0x12000d00020000001000030006000300060019 0x14001100020000001000030006000300060019
0x16000300060000000f00040008000300060019 0x18000500060000000f00040008000300060019
0x4001900060000000f00040008000300060019 0x6001700050000000800030002000000060009
0x8001900050000000800030002000000060009 0x18000900050000000800030002000000060009 0x1d001b00000016 0x21001f00000016
0x25002300000016 0x29002700000016 0x2d002b00000016 0x31002f00000016 0x35003300000016 0x39003700000016 0x3d003b00000016
0x276027d00000015 0x27a027c027e00000015 0x3e028100000015 0x202028300000015 0x2800282028400000015 0x2050041028600000015
0x287028900000015 0x100028b00000015 0x2c028d00000015 0x28a028c028e00000015 0x2a029100000015 0x100029300000015
0x2900292029400000015 0x1ea029700000015 0x26a029900000015 0x2960298029a00000015 0x1ea029d00000015 0x3e029f00000015
0x29c029e02a000000015 0xf402a300000015 0xf5004102a200000015 0x3e02a500000015 0x2a302a700000015 0x2a202a402a600000015
0xf202a900000015 0x4b804b700000015 0x3204bb00000015 0x4b604ba04bc00000015
0x4a003d8033e01ae000600040003000000050005000e 0x11b001b04be00000015 0x4bf04c100000015 0x11604c300000015
0x2204c500000015 0x4c204c404c600000015 0x11a004201e204af001300110005000100050005000e 0x4404c900000015 0x4204cb00000015
0x4c804ca04cc00000015 0x4204cf00000015 0x4404d100000015 0x4ce04d004d200000015 0x11b002d04d400000015 0x4d504d700000015
0x11b002b04d800000015 0x4d904db00000015 0x4aa04dd00000015 0x3a04df00000015 0x4dc04de04e000000015 0x11c04e300000015
0x3a04e500000015 0x6b406db00000015 0x6d806da06dc00000015 0x6de0524016e0535000a00070006000000100005000e
0x6e00524016e055f000a00070006000000100005000e 0x3de06e2026d0525000600040003000100100005000e
0x6b403d401ea0378001300040003000100100005000e 0x6b406e201ea06530013000e0003000100100005000e
0x6b8037f026a067d0013000f0003000100100005000e 0x6e206e500000015 0x55406e700000015 0x6e406e606e800000015
0x6d106e906c1001300100003000100100005000e 0x6b406eb00000015 0xb006ed00000015 0x6ea06ec06ee00000015
0x6ef0449029b05580013000a0004000100100005000e 0x12003d401ea0010000b0004000100100005000e
0x8067c03d50010000f0004000100100005000e 0x606f100000015 0x13406f300000015 0x6f006f206f400000015
0x6b404d301ea0133001300110005000100100005000e 0x13404d301ea06b9001300110005000100100005000e
0x6c7002602c90528001100100006000100100005000e 0x26052102c906ca001100100006000100100005000e
0x8a8013002dc08a70010000f000b000100240005000e 0x24d03c708aa00000015 0x8ab08ad00000015
0x88c08ae04f408ac000c00080005000300240005000e 0x13008b100000015 0x3a08b300000015 0x8b008b208b400000015
0x89b08a608b604f5000e000b000a000500240005000e 0x8a5088208950001000400010000002100240006000f
0x4960882089e0001000400010000002100240006000f 0x336013001430001000f00020000002400240006000f
0x3c608b501430001000f00030000002400240006000f 0x13008a900010010000f0000002400240006000f
0x8b802e205e900030002000000270004000d 0x8ba03c806a70012000f0003000000270005000e
0x71a049808bb001200100004000000270005000e 0x4f6049802e208b9000500040002000100270005000e
0x4f6049803ca02e1000500040003000100270005000e 0x4f808bd00000015 0x3a08bf00000015 0x8bc08be08c000000015
0x73c08c300000015 0x2c08c500000015 0x8c208c408c600000015 0x71808c900000015 0x6190a930006000500040000000d00050010
0x6010a950004000000060005000d00050010 0x6190a970006000300040000000d00050010 0x1290a990004000000060003000d00050010
0x6190a9b0006000300040005000d00050010 0x1290a9d0004000500060003000d00050010
0xa9c0a9a0a980a960a940a920a900a8e0a8c0a8a0a9f00000011 0x1290aa10005000400030000000d00050010
0x3d10aa30003000000050004000d00050010 0x5ff0aa30003000000050004000d00050010 0xaa20aa00aa500000011
0x5e30aa70004000200030000000d00050010 0x1270aa90003000000040002000d00050010 0xaa80aa60aab00000011
0xa9e0aad005700500088004f005401e7000d00030012 0xaaa0aad005700500088004f005401b3000d00030012
0xaa40aaf00570089004f004401f7000d00030012 0x5430ab10003000100060000000e00050010 0x64d0ab30006000000030001000e00050010
0x5430ab50005000100060000000e00050010 0x64d0ab70006000000050001000e00050010 0x4430ab90005000100030000000e00050010
0x64d0abb0003000000050001000e00050010 0x4430abd0005000600030000000e00050010 0x6450abf0003000000050006000e00050010
0x1310c6f0004000200030001002400050010 0x5e70c710003000100040002002400050010
0xc700c6e0c6c0c6a0c680c660c640c620c600c5e0c7300000011
0x928092c09240910093209360c7503e70003000100000024000000000007002a 0x3c70c770004000200030000002400050010
0x1310c770004000200030000002400050010 0x2df0c790003000000040002002400050010 0xc780c760c7b00000011
0xc720c7d0021003d004100550053008801b2002400030012 0xc740c7d0021003d0041005500530088000001b200000024000000060029
0xc7a0c7d0021003d004100550087008801b3002400030012 0x4f50c7f0006000500030000002400050010
0x4970c810003000000060005002400050010 0xc800c7e0c8300000011 0x3c70c850006000400030000002400050010
0x88f0c870003000000060004002400050010 0xc860c840c8900000011 0x3370c8b0003000100060000002400050010
0x8930c8d0006000000030001002400050010 0x8850c8f0005000100060000002400050010 0x4970c910006000000050001002400050010
0x8850c930005000100030000002400050010 0x4970c950003000000050001002400050010 0x4f50c970005000600030000002400050010
0x4970c990003000000050006002400050010"

/-- Rows, chunk 1. -/
noncomputable def rowsCore1 : List Nat := nats% "
0x41003f00000016 0x45004300000016 0x480044001700050000000800020001000000060009
0x48004b00060000000800020001000000060009 0x4c004700060000000800020001000000060009
0x2c001a00030002000400030001000000060009 0x50004e00050002000400020001000000060009 0x59005700000016
0x5a002900060003000500040001000000060009 0x26005d00060003000500040001000000060009
0x140060005f00040000000600040001000000060009 0x600064001300040000000600040001000000060009
0x5e0066006000020000000600040001000000060009 0x61006b006800000015 0x69006d00000015
0x5e0038006c00060004000600040001000000060009 0x34001400040000000600030002000000060009
0x62003300060000000600030002000000060009 0x73007100000016 0x740056004500050002000800050002000000060009
0x74007700060002000800050002000000060009 0x7a007900060002000800050002000000060009
0x7a0044007d00020001000800060002000000060009 0x7e001600050000000800040003000000060009 0x83003d008000000015
0x3e02ab00000015 0x2a802aa02ac00000015 0xfe02af00000015 0x3e02b100000015 0x2ae02b002b200000015
0x1ea020e024a00ef0010000d000c000400010005000e 0x1ea020e00f002490010000d000c000400010005000e 0x24602b500000015
0xf802b700000015 0x2b402b602b800000015 0x27302a100f800ef00110010000e000400010005000e 0x2bd00f502ba00000015
0x2bb02bf00000015 0x10001ea020602be00110010000b000600010005000e 0x26b007b02c000000015 0x2c102c300000015
0x2bc02c500000015 0x1ea02c700000015 0x2c402c602c800000015 0x1e002cb00000015 0x3602cd00000015 0x2ca02cc02ce00000015
0xf5005702d000000015 0x2d102d300000015 0x1ea02d401f00001001000040001001500010006000f 0x4e204e404e600000015
0x11a04a803d800410011000e0005000400050005000e 0x4bd04ea04e903e70010000d0001001700050006000f
0x4ea04ec04b403e70010000d0001001700050006000f 0x11804ee04c000010011000b0001001d00050006000f
0x1e404b204f10001000d00010000002100050006000f 0x1e404f204b90001000d00010000002100050006000f
0x11804a804f10001000e000b0001002100050006000f 0x4c7011a04f100010011000b0001002100050006000f
0x11804f4011b00010011000b0001002400050006000f 0x4ae04f60001001300050000002700050006000f
0x11804f604da00010011000b0001002700050006000f 0x11604f804d600010011000b0001002700050006000f
0x11a04f604a900010011000e0001002700050006000f 0x11604ea04fb00010010000b0000002a00050006000f
0x208014600020001000000060004000d 0x146020700020001000000060004000d 0x4fe04fc00060002000100060004000d
0x146050100000015 0x76050300000015 0x5000502050400000015 0x4fe050700000015 0x50a050900000015 0x5060508050c00000015
0x209007b050e00000015 0x134011e053406b30011000b0007000200100005000e 0x134011e06b006e10011000b0007000200100005000e
0x6b406f700000015 0x3a06f900000015 0x6f606f806fa00000015 0x13205fe03d4002500110010000d000400100005000e
0x64b017106fc00000015 0x6fd06ff00000015 0x67f0171070000000015 0x701070300000015 0x6bb0171070400000015
0x705070700000015 0x6730524070600140010000e000600100005000e 0x25e0657056107020010000f000e000a00100005000e
0x6b401340652055f00130011000e000a00100005000e 0x1330037070800000015 0x709070b00000015
0x6b4005805fe069c00130010000f000d00100005000e 0x1a9023d070d0001000100000000001900100006000f
0x517070e02c20001000600010000001900100006000f 0x6b4071201330001001300110001001e00100006000f
0x2a103d407150001000400010000002100100006000f 0x3de0716004103e7001000040000002400100006000f
0x3e071603d503e7001000040000002400100006000f 0x1200134071700010011000b0001002400100006000f 0x3e08cb00000015
0x8c808ca08cc00000015 0x73e08cd08ce05e900110010000b000400270005000e 0x8d0057404f8073f0011000e000a000500270005000e
0x3c808c101450001000500030000002700270006000f 0x4f608d201450001001300050000002700270006000f
0x5e808c7014500010011000b0001002700270006000f 0x8d6049a08d500060005000000280004000d
0x8d806a805ed00040003000200280004000d 0x8d4049a01dc03cd000500040003000000280005000e
0x748049a071d001200100004000000280005000e 0x8208db00000015 0x63a08dd00000015 0x8da08dc08de00000015 0x49a08e100000015
0x49c08e300000015 0x8e008e208e400000015 0x8df08e608e503cd000d00060004000300280005000e 0x8d5004108e800000015
0x8e908eb00000015 0x74008ec049a08ea0011000e0005000400280005000e 0x8ee07fe08d503e7000a00050000001e00280006000f
0x74408f0071f000600050003002a0004000d 0x4fa08f300000015 0x2608f500000015 0x64b0ac10005000600030001000e00050010
0x5430ac30003000100050006000e00050010 0xac20ac00abe0abc0aba0ab80ab60ab40ab20ab00ac500000011
0xac40ac7002100a000e5000e00030012 0x334065e06fe0645064f03070ac90001000300010000000e000000000007002a
0xac80ac7002100a0000000e50000000e000000060029 0xac40acb0020001e00a800e5000e00030012
0x6410acd0003000100020000000e00050010 0x4fd0acf0002000000030001000e00050010 0x6410ad10004000100020000000e00050010
0x4fd0ad30002000000040001000e00050010 0x6410ad50004000100030000000e00050010 0x35b0ad70003000000040001000e00050010
0x5e50ad90004000200030000000e00050010 0x35b0adb0003000000040002000e00050010 0x4fd0add0004000200030001000e00050010
0x6470adf0003000100040002000e00050010 0xade0adc0ada0ad80ad60ad40ad20ad00ace0acc0ae100000011
0xae00acb0020001e00a8004d000e00030012 0x330065a069805e50643032f0ae303e7000300010000000e000000000007002a
0xae20acb0020001e00a80000004d0000000e000000060029 0xae00ac7001f00a0004d000e00030012
0xae20ac7001f00a00000004d0000000e000000060029 0x1290ae50006000500030002000f00050010
0x66b0ae50006000500030002000f00050010 0x8930c9b0005000600030001002400050010 0x7170c9d0003000100050006002400050010
0xc9c0c9a0c980c960c940c920c900c8e0c8c0c8a0c9f00000011
0x918091c09140946093c09400ca100010003000100000024000000000007002a 0x3370ca30003000100060000002400050010
0x8890ca50006000000030001002400050010 0x8b70ca50006000000030001002400050010 0x3c70ca70004000100060000002400050010
0x8890ca90006000000040001002400050010 0x8b70ca90006000000040001002400050010 0x3c70cab0004000100030000002400050010
0x12f0cad0003000000040001002400050010 0x3c70caf0004000600030000002400050010 0x12f0cb10003000000040006002400050010
0x8b70cb30004000600030001002400050010 0x8af0cb30004000600030001002400050010 0x12f0cb50003000100040006002400050010
0xcb40cb20cb00cae0cac0caa0ca80ca60ca40ca20cb700000011 0xc9e0cb90020001e003d00410055005300a8011a002400030012
0xca00cb90020001e003d00410055005300a80000011a00000024000000060029 0xc820c7d001f003d00410c1b005300880118002400030012
0xc880cbb001f003d00410c1b005300880110002400030012 0xc820cbd001f003d00410c1a00540053008a0118002400030012
0xcb60cbf001f003d00410c1a00540053008a0112002400030012 0xc9e0c7d001f003d0041005500530088011a002400030012"

/-- Rows, chunk 2. -/
noncomputable def rowsCore2 : List Nat := nats% "
0x81008500000015 0x52002000030002000700050003000000060009 0x34005300020000000700060003000000060009
0x34008600020000000700060003000000060009 0x26008d00060003000700050004000000060009
0x8e002900060003000700050004000000060009 0x2c009100000015 0x32009300000015 0x900092009400000015 0x2a009700000015
0x35002b009600000015 0x2c009900000015 0x97009b00000015 0x960098009a00000015
0xa0064009a00030002000600040003000000060009 0xa0095005f00030002000600040003000000060009
0xe009b006500030002000600040003000000060009 0x44009d00000015 0x42009f00000015 0x9c009e00a000000015
0x6a00a1007d00020000000800060004000000060009 0x8f004500a200000015 0xa300a500000015
0x6a002600a400020000000800070004000000060009 0x42007c002900020000000800070006000000060009
0xfe02d601fa00010011000b0001001800010006000f 0x26502d8007b0001000600010000001900010006000f
0xf4022502db00010011000b0001001d00010006000f 0xee010200410001000400010000002100010006000f
0x104020f0001000d00010000002100010006000f 0x22e01040001000d00010000002100010006000f
0xf4010400f90001000e000b0001002100010006000f 0xfe0104024400010011000b0001002100010006000f
0xf002a102dd03e7001000040000002400010006000f 0x2a102de00ef03e7001000040000002400010006000f
0xfe02de00f500010011000b0001002400010006000f 0x1e402e002550001001300050000002700010006000f
0xf4028f02e300010011000b0001002700010006000f 0xf800fe02e300010011000e0001002700010006000f
0x20e02e402d20001000d000b0000002a00010006000f 0xfa010002e700010011000f0001002a00010006000f
0x10002e400fd00010011000f0001002a00010006000f 0x1002e900000015 0x2ec02eb00000015 0x2e802ea02ee00000015
0x2f202f100000015 0x1002f500000015 0x2f002f402f600000015 0xc02f900000015 0x2fc02fb00000015 0x50f051100000015
0x42051300000015 0x44051500000015 0x5120514051600000015 0x51a051900000015 0x51e051d00000015 0x518051c052000000015
0x5270525052200000015 0x523052900000015 0x52404a0047f052b001300100005000400060005000e
0x505004a052d0001000600000000001900060006000f 0x42052e05100001000600010000001900060006000f
0x1b504fe053103e7000a00000000001b00060006000f 0x146050d053303e7000a00000000001d00060006000f
0x53402ef03b3001000030002000000070005000e 0x538053700000015 0x170053b00000015 0x536053a053c00000015
0x53d053e053503e70010000b0001002800070006000f 0x4a4014c000600010000000a0004000d 0x4fe0541000600020001000a0004000d
0x54204fe000600020001000a0004000d 0x54805460545000600040003000a0004000d 0x540054b00000015 0x1a054d00000015
0x35806fb07190001001300030000002700100006000f 0x6fb071a06e30001001300030000002700100006000f
0x6b4071a04eb0001001300050000002700100006000f 0x6520718013300010011000e0001002700100006000f
0x602071c012103e7000d000b0001002800100006000f 0x56071e05ff00010010000d0000002a00100006000f
0x6b4071e070a0001001300110001002a00100006000f 0x10a072000ff00040002000000110004000d
0x10a010005f300040002000000110004000d 0x11a0100064500060002000000110004000d 0x64400fe011b00060002000000110004000d
0x1340326011500050003000000110004000d 0x11a032600060003000000110004000d 0x722010c011500050004000000110004000d
0x598072700060003000200110004000d 0x728060a064500060005000200110004000d 0x724012a00060004000300110004000d
0x10c010001580115000400030001000000110005000e 0x112010a02f3000400030002000000110005000e
0x10a02f70135001000030002000000110005000e 0x5480112010c01be000a00040003000000110005000e
0x134010c040c001000040003000000110005000e 0x132010a0408001000040003000000110005000e
0x132010a06860010000f0003000000110005000e 0x6d7012a01150010000f0004000000110005000e 0x8f208f408f600000015
0x8f702e601de07470011000500010000002a0005000e 0x63e013802e50001000d000100000021002a0006000f
0x1808f80057000d000400190003002b 0x1608fa0059000d000400190003002b 0x82001e08fd000e0006001b0003002b
0x1a08fe004f000d000b001b0003002b 0x24000609010011000f001f0003002b 0x6e090200070013000f00210003002b
0x8090200ab0013000f00210003002b 0x1770041090400000015 0x905090700000015 0x9080906000a000400240003002b
0x90a01770010000a00240003002b 0x90c000b000600240003002b 0x90d05e7090e00000015 0x90f091100000015 0x90b0717091200000015
0x913091500000015 0x9090337091600000015 0x917091900000015 0x9090717091a00000015 0x91b091d00000015
0x91e00840006000300240003002b 0x9200083000f000600240003002b 0x67f0ae70003000200060005000f00050010
0xae60ae40ae900000011 0xae80aeb025f000900bf007f010800c0000f00030012 0x67f0aed0003000200050001000f00050010
0x1290aef0005000100030002000f00050010 0x6890af10006000200050001000f00050010 0x1290af30005000100060002000f00050010
0x6890af50006000200030001000f00050010 0x5850af70003000100060002000f00050010 0x67b0af90006000500030001000f00050010
0x67f0afb0003000100060005000f00050010 0x1290afd0006000500030002000f00050010 0x67f0aff0003000200060005000f00050010
0xafe0afc0afa0af80af60af40af20af00aee0aec0b0100000011 0xb000b05025e0b02000900bf007f012800e0000f00030012
0xb000aeb0b03000900bf007f010800e0000f00030012 0x6af0b070004000500030002001000050010 0xb090003000200040005001000050010
0x64b0b0b0006000500030002001000050010 0xb0d0003000200060005001000050010 0x64b0b0f0006000500040002001000050010
0x6b50b110004000200060005001000050010 0x1210b130006000300040002001000050010 0x6b50b150004000200060003001000050010
0xb170006000300040005001000050010 0xca00c7d001f003d00410055005300880000011a00000024000000060029
0xcb60cbb001f003d00410055005300880112002400030012 0x4f90cc30006000500020000002700050010
0x8d10cc30006000500020000002700050010 0x6390cc50002000000060005002700050010 0xcc40cc20cc700000011
0xcc60cc1002d003d0071008f00900027002700030012 0x8cf0cc90006000500030000002700050010
0x4f90cc90006000500030000002700050010 0x7190cc90006000500030000002700050010 0x73f0cc90006000500030000002700050010
0x4990ccb0003000000060005002700050010 0x71b0ccb0003000000060005002700050010 0x4f70ccb0003000000060005002700050010
0x73d0ccb0003000000060005002700050010 0xcca0cc80ccd00000011 0xccc0ccf002c002a003d0071008f00d000e7002700030012
0x8d30cd10006000300040002002700050010 0x5e90cd30004000200060003002700050010 0xcd20cd00cd500000011
0xccc0cd7002b003d0071008f009000e7002700030012 0xccc0cd9002b003c003a0071008f009800e7002700030012
0xcd40cd9002b003c003a0071008f0098007f002700030012 0xcc1002b003b0071008f009000ff002700030012
0x5eb0cdb0006000300040002002800050010"

/-- Rows, chunk 3. -/
noncomputable def rowsCore3 : List Nat := nats% "
0x7c005800030002000800060002000000060009 0x30001400040000000600030002000100060009 0x6e00a700000015 0xaa00a900000015
0xa600a800ac00000015 0x4e003600ad00060004000600030002000100060009 0x480008004300020000000800030002000100060009
0xb0002200af00060003000500040002000100060009 0x7200b200020000000700040002000100060009
0xb600b300060001000700040002000100060009 0xb400b100060001000700040002000100060009
0xaa0018004900050000000800040002000100060009 0x6e0016004700050000000800040002000100060009
0x2200b500060003000700050002000100060009 0x4500b300b800000015 0xb900bb00000015
0x22004600ba00020000000800070002000100060009 0x4400bd00020000000800040003000100060009
0xbe004400020000000800040003000100060009 0x1e005400060003000700050003000100060009
0x30005400030000000700060003000100060009 0x3600c000060003000800060004000100060009 0xae00c300000015 0x1e00c500000015
0xc200c400c600000015 0x2f802fa02fe00000015 0x2fd0005030000000015 0x301030300000015 0x3090307030400000015
0x305030b00000015 0x30e030d00000015 0x6031100000015 0x30c0310031200000015 0x24031500000015 0x22031700000015
0x3140316031800000015 0x31d001f031a00000015 0x31b031f00000015 0x20032100000015 0x30e032300000015 0x3200322032400000015
0x3270021032800000015 0x329032b00000015 0x2f2030e02ed0011000b0007000200020005000e 0x32f00c9032c00000015
0x32d033100000015 0x30700cb033200000015 0x333033500000015 0x325033603070001000e000b0001002400020006000f
0x32e0336031e0001000e000b0001002400020006000f 0x54a054c054e00000015 0x5550553055000000015 0x551055700000015
0x544055902cf055600130010000d0001000a0005000e 0x1e055b00000015 0x55e055d00000015 0x55a055c056000000015
0x2a056300000015 0x540056500000015 0x5620564056600000015 0x545007b056800000015 0x569056b00000015
0x14c050d056d00010006000000000018000a0006000f 0x570054f056f0001000e000b0001001d000a0006000f
0x1e0055205730001000d000100000021000a0006000f 0x570056705750001000e000b00010027000a0006000f
0x31c00f4000300020000000b0004000d 0x116057600f3000600020000000b0004000d 0x10e0120031d000500030000000b0004000d
0x10e05780107000500040000000b0004000d 0x1160108057b000600040000000b0004000d 0x57c01100119000600050000000b0004000d
0x580057e0571000600030001000b0004000d 0x5800584057b000600040003000b0004000d 0xf5001b058600000015
0x11a010c01000327000500030002000100110005000e 0x598010a0295011b000b00050003000100110005000e
0x6f50112012d0010000f0004000100110005000e 0xff0019072a00000015 0x72b072d00000015
0x726059800fe0721000e000c000b000100110005000e 0x12a0720010a07250013000f000c000300110005000e
0x6950644010c001f0011000f000e000300110005000e 0x6130019072e00000015 0x72f073100000015
0x732012c0580011b0011000f000b000500110005000e 0x580073406450001000e000b0001001800110006000f
0x10c073601150001000400030001001b00110006000f 0x2b3011407390001000400010000002100110006000f
0x100061207390001000d00010000002100110006000f 0x100073a060b0001000d00010000002100110006000f
0x10a04e7073d0001000500030000002700110006000f 0x724073c011b0001001300050000002700110006000f
0x580002a073d00010011000b0001002700110006000f 0x644073e00010011000e0001002700110006000f
0x5cf0134074103e70010000b0001002800110006000f 0x6440742054903e7000e000a0000002900110006000f
0x5db060a07450001000d000b0000002a00110006000f 0x5db074606130001000d000b0000002a00110006000f
0x36074607250001001300110001002a00110006000f 0x9210131092200000015 0x923092500000015 0x91f0339092600000015
0x927092900000015 0x91f0131092a00000015 0x92b092d00000015 0x931088b092e00000015 0x92f093300000015
0x9310339093400000015 0x935093700000015 0x93b0887093800000015 0x939093d00000015 0x93b0337093e00000015
0x93f094100000015 0x9420011000a00240003002b 0x9430893094400000015 0x945094700000015 0x5b050b094800000015
0x949094b00000015 0x94e094d00000015 0x5c095100000015 0x94c0950095200000015 0x95309550006000000270003002b
0x956094a0006000000270003002b 0xa008809590010000d00270003002b 0x6b50b190004000500060003001000050010
0xb180b160b140b120b100b0e0b0c0b0a0b080b060b1b00000011 0x1210b1d0006000300040002001000050010
0x6530b1f0004000200060003001000050010 0x6b50b1f0004000200060003001000050010 0xb1e0b1c0b2100000011
0xb200b230171000b0031003500480180001000030012 0x64b0b250006000500020000001000050010
0x3d50b270002000000060005001000050010 0xb260b240b2900000011 0xb1a0b2b0171000a000e00310035005801c0001000030012
0xb200b2d0171000a000e0031003500580180001000030012 0xb280b230171000f00310035004801d8001000030012
0xb280b2f0171000f0030002e0035004a01d8001000030012 0x5250b310004000200030001001000050010
0x6b70b310004000200030001001000050010 0x67d0b310004000200030001001000050010 0x1210b330003000100040002001000050010
0x5250b350006000200030001001000050010 0x6df0b350006000200030001001000050010 0x1210b370003000100060002001000050010
0x5250b390006000200040001001000050010 0x6df0b390006000200040001001000050010 0x6b50b3b0004000100060002001000050010
0x5350b3d0006000300040001001000050010 0x7570cdd0004000200060003002800050010 0xcdc0cda0cdf00000011
0x8e70ce10003000200050001002800050010 0x71d0ce30005000100030002002800050010 0x8e70ce50004000200050001002800050010
0x7490ce70005000100040002002800050010 0x8e70ce90006000200050001002800050010 0x8d70ceb0005000100060002002800050010
0x5ed0ced0004000200030001002800050010 0x6ab0cef0003000100040002002800050010 0x5ed0cf10006000200030001002800050010
0x8ef0cf30003000100060002002800050010 0x8d90cf50006000200040001002800050010 0x8ef0cf70004000100060002002800050010
0x71d0cf90004000500030001002800050010 0x6ab0cfb0003000100040005002800050010 0x71d0cfd0006000500030001002800050010
0x8ef0cff0003000100060005002800050010 0x7490d010006000500040001002800050010 0x8ef0d030004000100060005002800050010
0x6ab0d050006000300040001002800050010 0x53f0d070004000100060003002800050010 0x71d0d090004000500030002002800050010
0x6ab0d0b0003000200040005002800050010 0x71d0d0d0006000500030002002800050010"

/-- Rows, chunk 4. -/
noncomputable def rowsCore4 : List Nat := nats% "
0xca00c700c900060002000500040003000200060009 0x400024000600060003000700060003000200060009 0x5600cd00000015
0x3e00cf00000015 0xcc00ce00d000000015 0x800d1002500050002000800070003000200060009
0x40000700040003000700060003000200060009 0x1400d300000015 0xae00d500000015 0xd200d400d600000015 0x5100c900d800000015
0xd900db00000015 0xdc00d700da00040000000600050004000200060009 0x70002c00030002000700050004000200060009
0x22007000060003000700050004000200060009 0x220056007500050002000800070005000200060009
0x240058007900050002000800070005000200060009 0x2400df00000015 0x2200e100000015 0xde00e000e200000015
0x7800e3000900060003000800050003000200060009 0x22006e007500060003000800050004000200060009
0x6e0078002500060003000800050004000200060009 0x8a00e6000a00e500020000000600050004000300060009
0x3c000f00030000000700060004000300060009 0x3060338032a00010011000e0001002400020006000f
0x33c033a00050004000000030004000d 0x340033f00060004000000030004000d 0x10a0340034300060004000300030004000d
0x33c0204034a0349000400020001000000030005000e 0x10034d00000015 0xc034f00000015 0x34c034e035000000015 0xc035300000015
0x10035500000015 0x3520354035600000015 0x358035703510035001000030001000000030005000e
0x35c0348000400030002000000030005000e 0x342033c0003000f00040003000000030005000e
0x360035e033c034b000d00060004000000030005000e 0x3610003036200000015 0x363036500000015 0x344036700000015
0xbc036900000015 0x3660368036a00000015 0x1090025036c00000015 0x36d036f00000015 0x3590025037200000015 0x373037500000015
0x359006f037600000015 0x587058900000015 0x11601c80588000b000500010000000b0005000e
0x1100108030f0004000300020000000b0005000e 0x110031c01070004000300020000000b0005000e
0x58a010e01bb031d0006000400020000000b0005000e 0x120010803f80010000400030000000b0005000e 0x11e058d00000015
0x4058f00000015 0x1210005058e00000015 0x58f059100000015 0x58c058e059000000015
0x591010e05850010000f00040000000b0005000e 0x584011005900010000f00040000000b0005000e 0x5790003059200000015
0x593059500000015 0x596010e05940012000f00040000000b0005000e 0x116010e00f4031d0005000400020001000b0005000e
0x11003130597000f000400020001000b0005000e 0x10e031900f405990011000400020001000b0005000e 0x2c059b00000015
0xf2059d00000015 0x59a059c059e00000015 0x106059f0117000b000500030001000b0005000e
0x10e02a70577000e000b00040001000b0005000e 0x580010e02a700230011000b00040001000b0005000e
0x44a06b802fd00050003000000130004000d 0x3d606b4074b00050003000000130004000d 0x34002fc044b000400030002000000130005000e
0x6b802ff0345001000030002000000130005000e 0x34002ff06b5001000030002000000130005000e
0x67803d60302000f00040002000000130005000e 0x6b404130341001000040003000000130005000e
0x6780340074d0012000f0003000000130005000e 0x6dd03d606770010000f0004000000130005000e
0x74c06b8044b001200100004000000130005000e 0x5f8057a03d6061a000d000c000b000400130005000e
0x25e0678052a056a0013000f000a000600130005000e 0x5a70037074e00000015 0x74f075100000015
0x6180752025d0001000d00010000002100130006000f 0x2fc06b4075503e7001000020000002400130006000f
0x6b40756062003e70010000d0001002800130006000f 0x3c10005075800000015 0x759075b00000015
0x6a20486075a000f00040003000000170005000e 0x3c0075e075c04ed000500030002000100170005000e
0x4e80486075c075f000500040002000100170005000e 0x7640762076100060004000000180004000d 0x6076b00000015 0x768076d00000015
0xa095a00510010000d00270003002b 0x36095c0013001100280003002b 0x42095f00000015 0x44096100000015 0x95e0960096200000015
0x4c0963096500010000002a0003002b 0x4208fb0002000d0004001900000005002e 0x4408f90002000d0004001900000005002e
0x8fc01770005000e0006001b00000005002e 0x2e08ff0006000d000b001b00000005002e 0x900006f00080011000f001f00000005002e
0x22090300080013000f002100000005002e 0x930005300060000002400000004002e 0x93a00550001000a0000002400000005002e
0x8c095700060000002700000004002e 0x954008f00060000002700000004002e 0x2c095b00060010000d002700000005002e
0x958002b00060010000d002700000005002e 0xec095d000800130011002800000005002e 0x964007d00010000002a00000004002e
0x1e909670003000200050001000100050010 0x20909690005000100030002000100050010 0x1e1096b0006000200050001000100050010
0x209096d0005000100060002000100050010 0x1e1096f0006000200030001000100050010 0x6b50b3f0004000100060003001000050010
0x1210b410006000300040002001000050010 0x6b50b430004000200060003001000050010
0xb420b400b3e0b3c0b3a0b380b360b340b320b300b4500000011 0xb440b47017000e4000b00310035006801a0001000030012
0xb1a0b49017000e4000a000e00310035007801c0001000030012 0x51f0b4b0005000100020000001000050010
0x3d50b4d0002000000050001001000050010 0xb4c0b4a0b4f00000011 0xb440b2300e5000b00310035004801a0001000030012
0xb4e0b2300e5000f002f0035004801fa001000030012 0x7250b510002000400060000001100050010
0x6450b510002000400060000001100050010 0x10b0b530006000000020004001100050010 0x1150b550005000400060000001100050010
0x7250b550005000400060000001100050010 0x7290b550005000400060000001100050010 0x10b0b570006000000050004001100050010
0x1150b590005000400020000001100050010 0x6130b590005000400020000001100050010 0x10b0b5b0002000000050004001100050010
0x1150b5d0005000600020000001100050010 0x6130b5d0005000600020000001100050010 0x11b0b5f0002000000050006001100050010
0x6450b5f0002000000050006001100050010 0x8ed0d0f0003000200060005002800050010 0x7490d110006000500040002002800050010
0x8ed0d130004000200060005002800050010 0x6ab0d150006000300040002002800050010 0x5ed0d170004000200060003002800050010
0x6ab0d190006000300040005002800050010 0x71d0d1b0004000500060003002800050010
0xd1a0d180d160d140d120d100d0e0d0c0d0a0d080d060d040d020d000cfe0cfc0cfa0cf80cf60cf40cf20cf00cee0cec0cea0ce80ce60ce40ce20ce00d1d00000011
0xd1c0d1f00ed008a00dc017000e400e90078001f002800030012 0xcde0d2100ed00dd017100e90060007f002800030012
0x7430d230006000500030002002900050010 0x63d0d250003000200060005002900050010 0xd240d220d2700000011
0xd260d2900ed025f0079007b012000c0002900030012 0xd260d2d00ec0d2a025f0079007b016000c0002900030012
0xd290d2b025f0079007b01200080002900030012 0x5ef0d2f0003000100020000002a00050010 0x1df0d310002000000030001002a00050010
0x5fb0d330004000100020000002a00050010 0x1df0d350002000000040001002a00050010 0x6ad0d370004000100030000002a00050010
0x1df0d390003000000040001002a00050010 0x6ad0d3b0004000200030000002a00050010 0x2e50d3d0003000000040002002a00050010
0x6ad0d3f0004000200030001002a00050010"

/-- Rows, chunk 5. -/
noncomputable def rowsCore5 : List Nat := nats% "
0x3c002a000e00060003000700060004000300060009 0xdc002c006100060000000700060005000400060009
0xe800dd00060002000600050004000100060009 0xdc002c003700060004000700060005000400060009
0xdc0038002b00060004000700060005000400060009 0x2a003600dd00060004000700060005000400060009
0x2c0038008b00060004000700060005000400060009 0x8a0038006300060004000600050004000100060009
0x38006000dd00060004000600050004000100060009 0xe8002c003800060001000800070006000400060009
0x2c003800eb00060001000800070006000400060009 0x4200ec00020000000800070006000500060009 0xf100ef000400010002000c
0xf500f3000b00010002000c 0xf900f7000e00010002000c 0xfd00fb000f00010002000c 0x10100ff001100010002000c
0x10d010b001100030002000c 0x111010f000b00040002000c 0x1150113001100040002000c 0x1190117000b00050002000c
0x11d011b001100050002000c 0x121011f0010000b0002000c 0x12501230021000b0002000c 0x1290127000f000d0002000c
0x377037900000015 0x42037b00000015 0x44037d00000015 0x37a037c037e00000015 0x35d003d038000000015 0x381038300000015
0x33c038500000015 0x3a038700000015 0x3840386038800000015 0x10a0106038900410011000b0004000300030005000e
0x108038b00000015 0x88038d00000015 0x38a038c038e00000015 0x393002b039000000015 0x391039500000015 0x10a039700000015
0x2c039900000015 0x3960398039a00000015 0x340039d00000015 0x14039f00000015 0x39c039e03a000000015
0x3a1038f003603940013000d000b000300030005000e 0x34603a300000015 0x3a03a500000015 0x3a203a403a600000015
0x58205a100000015 0x605a300000015 0x5a005a205a400000015 0x5a6058004cd00f50013001100050001000b0005000e
0x57605a800f5000e000c000b0001000b0005000e 0x580030e05390011000b00070002000b0005000e
0x118010e010605990011000500040003000b0005000e 0x119001305aa00000015 0x5ab05ad00000015 0x57605af00000015
0x2c05b100000015 0x5ae05b005b200000015 0x5a7001305b400000015 0x5b505b700000015 0x57a05b900000015 0x3a05bb00000015
0x5b805ba05bc00000015 0x3e05bf00000015 0x58205c100000015 0x5be05c005c200000015 0x121015c05c400000015 0x5c505c700000015
0x5c9045105c60010000f000e0004000b0005000e 0x17005cb00000015 0x58005cd00000015 0x76a076c076e00000015
0x6a4076f0489000f00040003000100180005000e 0x766077407720771000e000c000b000100180005000e
0x778077407720777000e000c000b000100180005000e 0x77b0177077c00000015 0x77d077f00000015
0x780056c0762077e0013000f000a000300180005000e 0x77a0780076207790013000f000c000300180005000e
0x7800770076207650013000f000c000300180005000e 0x7330735078200000015 0x783078500000015
0x7800774076007840011000f000b000500180005000e 0x7740776013b0001000e000b0001001800180006000f
0x77407670001000e000b0001001800180006000f 0x78a0788078700060004000100190004000d 0x62c078c070f00050003000200190004000d
0x78b0035078e00000015 0x78f079100000015 0x794079300000015 0x32079700000015 0x7920796079800000015 0x2e079b00000015
0x52c079d00000015 0x79a079c079e00000015 0x1d207a100000015 0x20909710003000100060002000100050010
0x1e109730006000500030001000100050010 0xff09750003000100060005000100050010 0x22f09770006000500030002000100050010
0xff09790003000200060005000100050010 0x9780976097409720970096e096c096a09680966097b00000011
0x97a097d004400420105011f000100030012 0xff097f0003000100060000000100050010 0x14909810006000000030001000100050010
0x1ed09830005000100060000000100050010 0x14909850006000000050001000100050010 0x1eb09870005000100030000000100050010
0x14909890003000000050001000100050010 0x1eb098b0005000600030000000100050010 0xff098d0003000000050006000100050010
0x1eb098f0005000600030001000100050010 0xff09910003000100050006000100050010
0x990098e098c098a09880986098409820980097e099300000011 0x9920995004400420105011a000100030012
0x97a099700430005011f000100030012 0x992099700430005011a000100030012 0x35f09990003000200050001000300050010
0x359099b0005000100030002000300050010 0x35f099d0004000200050001000300050010 0x33b099f0005000100040002000300050010
0x7230b610005000600020004001100050010 0x6130b610005000600020004001100050010 0x7250b630002000400050006001100050010
0x6450b630002000400050006001100050010 0xb620b600b5e0b5c0b5a0b580b560b540b520b500b6500000011
0xb640b6700250029018001c8001100030012 0x72c0730062a0645072100ff0b6903e70003000100000011000000000007002a
0xb680b67002500290180000001c800000011000000060029 0x6450b6b0004000200060000001100050010
0x7250b6b0004000200060000001100050010 0xff0b6d0006000000040002001100050010 0x10b0b6d0006000000040002001100050010
0xb6c0b6a0b6f00000011 0xb6e0b71002400220029018401cc001100030012 0xb640b73002400220029018401c8001100030012
0xb680b730024002200290184000001c800000011000000060029 0x1010b750004000200030000001100050010
0x10d0b750004000200030000001100050010 0x5810b750004000200030000001100050010 0x12d0b750004000200030000001100050010
0xff0b770003000000040002001100050010 0x5990b770003000000040002001100050010 0x10b0b770003000000040002001100050010
0x12b0b770003000000040002001100050010 0xb760b740b7900000011 0x5ef0d410003000100040002002a00050010
0xd400d3e0d3c0d3a0d380d360d340d320d300d2e0d4300000011 0xd420d4500ed0039005900c10bc50140004d002a00030012
0x49f0d470006000500030000002a00050010 0x71f0d470006000500030000002a00050010 0x7470d490003000000060005002a00050010
0xd480d460d4b00000011 0x7470d4d0003000100060000002a00050010 0x1df0d4f0006000000030001002a00050010
0x8f10d510005000100060000002a00050010 0x1df0d530006000000050001002a00050010 0x71f0d550005000100030000002a00050010
0x1df0d570003000000050001002a00050010 0x71f0d590005000600030000002a00050010 0x7470d5b0003000000050006002a00050010
0x71f0d5d0005000600030001002a00050010 0x7470d5f0003000100050006002a00050010
0xd5e0d5c0d5a0d580d560d540d520d500d4e0d4c0d6100000011 0xd4a0d6300ed00380036005700c1007d01500118002a00030012
0xd4a0d6500ed00370058005600c1007d01440118002a00030012 0xd600d6900ed00370058005600c00d66007d0146011a002a00030012
0xd600d6500ed0037005800560d67007d0144011a002a00030012 0xd4a0d4500ed0037005700c1007d01400118002a00030012
0xd4a0d6b00ed0037005700c00d66007d01420118002a00030012 0xd600d4500ed003700570d67007d0140011a002a00030012"

/-- Rows, chunk 6. -/
noncomputable def rowsCore6 : List Nat := nats% "
0x131012f0024000f0002000c 0x1350133001100100002000c 0x1390137002a00210002000c 0x13a0002001800020017 0x13c001b00010017
0x13e0004001d00020017 0x140002100010017 0x1420006002400020017 0x1440001002700020017 0x148014600020001000000000004000d
0x146014b00020001000000000004000d 0x14e014c00060001000000000004000d 0x14c015100060001000000000004000d
0x14c015300000015 0x32015500000015 0x1520154015600000015 0x1f0005015a00000015 0x15b015d00000015 0x146015f00000015
0x1c016100000015 0x15e0160016200000015 0x166016301500165000b00060005000000000005000e 0x2e016900000015
0x146016b00000015 0x168016a016c00000015 0x10a03a701060011000f000b000300030005000e 0x393004103a800000015
0x3a903ab00000015 0x10c0360035c037400110010000d000400030005000e 0x10a03ad00000015 0x16403af00000015
0x3ac03ae03b000000015 0x3b103b2033e01070011000b0007000500030005000e 0x36b03b4033e03430013000f000a000500030005000e
0x5603b700000015 0x5803b900000015 0x3b603b803ba00000015 0x10c03bb0342039300110010000f000d00030005000e
0x3bc035d0001000400030001001500030006000f 0x3be033f03e7000500030001001600030006000f
0x39203c0010703e7000d000b0001001700030006000f 0x28503c2033d0001000400010000002100030006000f
0x35c03c202880001000400010000002100030006000f 0x35c03c203aa0001000d00040000002100030006000f
0x10803c203710001000e000b0001002100030006000f 0x35a03c201070001000e000b0001002100030006000f
0x10a03c2036e00010011000b0001002100030006000f 0x3e038903c503e7000400030000002400030006000f
0x3e03c6038203e7000400030000002400030006000f 0x106039b03c900010011000b0001002700030006000f 0x5ca05cc05ce00000015
0x59605d100000015 0x3605d300000015 0x5d005d205d400000015 0x58005d700000015 0x5805d900000015 0x5d605d805da00000015
0xf205dc016700010001000000000016000b0006000f 0x108011605dd03e70005000300010016000b0006000f
0x10805de011903e70005000300010016000b0006000f 0x19d022b05e100010001000000000019000b0006000f
0x2ad0124010f00010004000100000021000b0006000f 0x110012402a600010004000100000021000b0006000f
0xf2012205830001000d000100000021000b0006000f 0x5e2012200f50001000d000100000021000b0006000f
0x5c30124010f0001000d000400000021000b0006000f 0x12405770001000e000b00010021000b0006000f
0x5e401240001000e000b00010021000b0006000f 0x220598012500010011000b00010021000b0006000f
0x220122058100010011000b00010021000b0006000f 0x240124059900010011000b00010021000b0006000f
0x5bd05e8010700010013000300000027000b0006000f 0x11605a605e900010013000500000027000b0006000f
0x5b305e80001000e000b00010027000b0006000f 0x5e405ea058b03e7000e000600000028000b0006000f 0x17007a300000015
0x7a007a207a400000015 0x70c079f07a507900010000a0006000000190005000e 0x799079f07a5070f0010000a0006000000190005000e
0x5e007a700000015 0x2207a900000015 0x7a607a807aa00000015 0x4407ad00000015 0x4207af00000015 0x7ac07ae07b000000015
0x78607b207b102d9001300110005000100190005000e 0x7ab07b407b300010011000b0001002100190006000f 0x2407b700000015
0x2207b900000015 0x7b607b807ba00000015 0x7bb07be07bd00010011000b00010021001a0006000f
0x7c407c207c1000600030000001b0004000d 0x48d002f07c600000015 0x7c707c900000015 0x2407cb00000015 0x2207cd00000015
0x7ca07cc07ce00000015 0x2407d100000015 0x2207d300000015 0x7d007d207d400000015 0x35f09a10006000200050001000300050010
0x3b509a30005000100060002000300050010 0x10709a50004000200030001000300050010 0x34309a70003000100040002000300050010
0x10d09a90006000200030001000300050010 0x3b509ab0003000100060002000300050010 0x34109ad0006000200040001000300050010
0x3b509af0004000100060002000300050010 0x35909b10004000500030001000300050010 0x34309b30003000100040005000300050010
0x10d09b50006000500030001000300050010 0x3b509b70003000100060005000300050010 0x33b09b90006000500040001000300050010
0x3b509bb0004000100060005000300050010 0x34309bd0006000300040001000300050010 0x3b309bf0004000100060003000300050010
0x35909c10004000500030002000300050010 0x34309c30003000200040005000300050010 0x10d09c50006000500030002000300050010
0x35b09c70003000200060005000300050010 0x33b09c90006000500040002000300050010 0x35b09cb0004000200060005000300050010
0x34309cd0006000300040002000300050010 0x10709cf0004000200060003000300050010 0x34309d10006000300040005000300050010
0xb780b730024002200290184004c001100030012 0xb6e0b6700230029018001cc001100030012 0xb780b67002300290180004c001100030012
0x3d70b7b0006000500030000001300050010 0x6b90b7b0006000500030000001300050010 0x4af0b7d0003000000060005001300050010
0xb7c0b7a0b7f00000011 0xb7e0b810039006f006b01100118001300030012 0x3410b830005000400030000001300050010
0x6790b830005000400030000001300050010 0x44b0b850003000000050004001300050010 0x6b50b850003000000050004001300050010
0xb840b820b8700000011 0xb860b810039006f006b01100008001300030012 0xb7e0b890039006e00aa006b01140118001300030012
0xb7e0b8b00380036006f006b01500118001300030012 0x3410b8d0002000400030000001300050010
0x6790b8d0002000400030000001300050010 0x5a70b8f0003000000020004001300050010 0x3410b910005000400030000001300050010
0x6790b910005000400030000001300050010 0x44b0b930003000000050004001300050010 0x6190b950005000400020000001300050010
0x44b0b970002000000050004001300050010 0x5a70b990005000300020000001300050010 0x996000103e7000000000005000100060014
0x19097c000403e7000400000105000100060014 0x7b099400010001000601000105000100060014
0x9de000803e7000200000018000300060014 0x9d6000803e7000200400058000300060014 0x9fe000403e700010000000c000400060014
0xa00000403e700010020002c000400060014 0xa30000203e7000000000012000500060014
0x2c002a001b0a2e005003e7000b00400052000500060014 0xa48004003e7000d000000c0000b00060014
0xa5000800001000e00c000c2000b00060014 0x390a88001000010013000000d0000b00060014
0x890a88004003e7000d000000d0000b00060014 0xf0a88004003e70010000000d0000b00060014 0xa8600800001000e00c000d0000b00060014
0xaae00040001000100000044000d00060014 0xaac00040001000100100054000d00060014 0xac6002000010006000000a0000e00060014
0xaca00800001000b00a000a8000e00060014 0xaea00080001000200000108000f00060014 0xb04010003e7001100200128000f00060014
0xb2200080001000200000048001000060014 0xb2e000803e700020048004a001000060014 0x370b2c001003e7001300000058001000060014
0xb2a000803e7000200400058001000060014"

/-- Rows, chunk 7. -/
noncomputable def rowsCore7 : List Nat := nats% "
0x157016d0170016f0010000a0006000000000005000e 0x14a017300000015 0x176017500000015 0x1720174017800000015
0x149017d017a00000015 0x17b017f00000015 0xc8018100000015 0x14a018300000015 0x1800182018400000015 0x14a018700000015
0x170018900000015 0x1860188018a00000015 0x14a018d00000015 0x76018f00000015 0x18c018e019000000015 0x146019300000015
0x42019500000015 0x1920194019600000015 0x44019900000015 0x42019b00000015 0x198019a019c00000015 0x44019f00000015
0x4201a100000015 0x19e01a001a200000015 0x4201a500000015 0x370010a03cb00010011000e0001002700030006000f
0x39203cc010703e7000d000b0001002800030006000f 0x33c03ce00ef00040002000000040004000d 0x3d000ee00050002000000040004000d
0x3d403d300050003000000040004000d 0x3dc03da03d100050002000100040004000d 0x3d003de010f00050003000200040004000d
0x3d0011003d500050003000200040004000d 0x3de011003e100050003000200040004000d 0x112010e03e300060003000200040004000d
0x11203e403d500060005000300040004000d 0x10e03e700000015 0x2603e900000015 0x3e603e803ea00000015 0x203ed00000015
0x3d203ef00000015 0x3ec03ee03f000000015 0x3f203f1000f00040002000000040005000e 0x3f103f5000f00040002000000040005000e
0x3d4000c035d001000040003000000040005000e 0x10f000d03f600000015 0x3f703f900000015 0x1003fb00000015 0x3d003fd00000015
0x3fa03fc03fe00000015 0x17005ec012103e70010000b00010028000b0006000f 0x5d505ee05a700010013000f0001002a000b0006000f
0x5f205f100000015 0x3605f500000015 0x5f005f405f600000015 0x5f705fa05f90001001300110001002a000c0006000f
0x3e005fe05fd000500030000000d0004000d 0x3e006000361000500040000000d0004000d 0x12803e00364000f000400030000000d0005000e
0x3ff039206030010000400030000000d0005000e 0x1290011060400000015 0x605060700000015
0x5fe039206060010000f00030000000d0005000e 0x60a060900000015 0x1a060d00000015 0x608060c060e00000015
0x5fe000c021103610010000d00030001000d0005000e 0x613002d061000000015 0x611061500000015 0x4730619061600000015
0x617061b00000015 0x128000405a503d1000f000d000b0004000d0005000e 0x5fe001e03d0061d0010000e000d0004000d0005000e
0x6190171061e00000015 0x61f062100000015 0x7d50630048c073700110010000d0004001b0005000e 0x7c207d700000015
0xe407d900000015 0x7d607d807da00000015 0x2bc07dd00000015 0x7e007df00000015 0x7dc07de07e200000015
0x7db07e30530071100110010000e0006001b0005000e 0x7c0048c013d0001000400020001001b001b0006000f
0x71007c80001001000040001001b001b0006000f 0x7cf07e407c300010011000b00010021001b0006000f
0x2da053207e7000200010000001d0004000d 0x56e07e900000015 0x50a07eb00000015 0x7e807ea07ec00000015
0x7e607ed013f03e7000a00000000001d001d0006000f 0x6207ef00000015 0x6007f100000015 0x7ee07f007f200000015
0x71207f607f307f50010000b00050002001e0005000e 0x7f407f900000015 0x17007fb00000015 0x7f807fa07fc00000015
0x7fd071207ff03e70010000b00010028001e0006000f 0x49401d8080100050001000000210004000d
0x35909d30004000500060003000300050010
0x9d209d009ce09cc09ca09c809c609c409c209c009be09bc09ba09b809b609b409b209b009ae09ac09aa09a809a609a409a209a0099e099c099a099809d500000011
0x9d409d7003d0014001200e70058001f000300030012 0x34109d90006000300040002000300050010
0x10709db0004000200060003000300050010 0x9da09d809dd00000011 0x9dc09df003d001300c90018007f000300030012
0x3d109e10003000200050001000400050010 0x3d509e10003000200050001000400050010 0x42909e30005000100030002000400050010
0x3d109e50006000200050001000400050010 0x3e509e50006000200050001000400050010 0x42909e70005000100060002000400050010
0x11509e90006000200030001000400050010 0x42909eb0003000100060002000400050010 0x11509ed0006000500030001000400050010
0x3dd09ef0003000100060005000400050010 0x3d509ef0003000100060005000400050010 0x11509f10006000500030002000400050010
0x3d109f30003000200060005000400050010 0x3d509f30003000200060005000400050010
0x9f209f009ee09ec09ea09e809e609e409e209e009f500000011 0x11509f70006000500030002000400050010
0x3d109f90003000200060005000400050010 0x3d509f90003000200060005000400050010 0x44b0b9b0002000000050003001300050010
0x5a70b9d0005000300020004001300050010 0x6790b9f0002000400050003001300050010 0x74d0b9f0002000400050003001300050010
0xb9e0b9c0b9a0b980b960b940b920b900b8e0b8c0ba100000011 0xba00b8b00380036006f006b01500048001300030012
0x3410ba30004000200030000001300050010 0x5a70ba50003000000040002001300050010 0xba40ba20ba700000011
0xba00b810037006f006b01100048001300030012 0xba60b890037006e00aa006b0114004c001300030012
0x3bd0ba90004000200030000001500050010 0x2d50bab0003000000040002001500050010 0xbaa0ba80bad00000011
0xbac0baf007f0052008600350083008901b3001500030012 0x5df0bb10004000200030000001600050010
0x3bf0bb30003000000040002001600050010 0xbb20bb00bb500000011 0xbb40bb7006b008f005f005b001101b3001600030012
0xbb40bb9006b008f005e0064005b005101b3001600030012 0x6a30bbb0004000200030000001700050010
0x75d0bbd0003000000040002001700050010 0x3c10bbd0003000000040002001700050010 0xbbc0bba0bbf00000011
0xbbe0bc1007d005e0064003500670051004c001700030012 0xb4600400001000b00200068001000060014
0x5b00830b48002003e7000600400078001000060014 0xb6600800001000b00000180001100060014
0x450b7000040001000100000184001100060014 0xb72008003e7000b01800184001100060014 0xb8000100001000300000110001300060014
0xb88001003e7000301100114001300060014 0xb8a01000001000f00400150001300060014 0xbae00010001000100080089001500060014
0xbb6000103e7000000000011001600060014 0xbb8000103e7000100400051001600060014 0xbc2000103e7000100400041001700060014
0xbc0000103e7000100400051001700060014 0x290bc601000001001100400141001700060014 0xbce00010001000100000081001800060014
0xbd000010001000100080089001800060014 0x7b0c1000010001000601000105001900060014 0xc18000203e7000501000106001a00060014
0xc28000203e700000000000a001b00060014 0xc2c0002000100000008000a001b00060014 0xc2a0002000100000008002a001b00060014
0xc3c00020001000500000082001d00060014 0xc34000203e7000500800082001d00060014 0xc4800020001000500000102001e00060014
0xc44000203e7000501000102001e00060014"

/-- Rows, chunk 8. -/
noncomputable def rowsCore8 : List Nat := nats% "
0x4401a700000015 0x1a401a601a800000015 0x14f01ad01aa00000015 0x1ab01af00000015 0x17c01b100000015 0x14601b300000015
0x1b001b201b400000015 0x16601b700000015 0x1ac01b900000015 0x1b601b801ba00000015 0x159017701bc00000015
0x1bd01bf00000015 0xea01c100000015 0x14601c300000015 0x1c001c201c400000015 0x1c9005701c600000015 0x1c701cb00000015
0x5601cd00000015 0x5801cf00000015 0x1cc01ce01d000000015 0x191019701d30001000600010000001900000006000f
0x14c01d4017d03e7000a00000000001b00000006000f 0x14a01d801d70001000d00010000002100000006000f
0x1da01d801490001000d00010000002100000006000f 0x1c5014c01dd03e7000a00060000002800000006000f 0x3e2040100000015
0xc040300000015 0x4000402040400000015 0x115000d040600000015 0x407040900000015 0x1150011040a00000015 0x40b040d00000015
0xc040f00000015 0x3d6041100000015 0x40e0410041200000015 0x110041500000015 0x2041700000015 0x4140416041800000015
0x3cf0005041a00000015 0x41b041d00000015 0x115001b041e00000015 0x41f042100000015 0xca042300000015 0xee042500000015
0x4220424042600000015 0x3e204280427000e00060004000100040005000e 0x3e042b00000015 0xee042d00000015
0x42a042c042e00000015 0x24043100000015 0x38062300000015 0x60a062500000015 0x6220624062600000015 0x6130059062800000015
0x629062b00000015 0x1a30237062d00010001000000000019000d0006000f 0x1a3062e023000010001000000000019000d0006000f
0x60f063205e300010011000b0001001d000d0006000f 0x6020636063503e70010000200000024000d0006000f
0x12805fe063700010010000f00000024000d0006000f 0x5820638061400010011000b00010027000d0006000f
0xe40602063b03e70010000d00010028000d0006000f 0x61c063c055303e7000e000a00000029000d0006000f
0x6270618063f0001001300110001002a000d0006000f 0x6420640032f000300010000000e0004000d 0x64405e4000600030002000e0004000d
0x64406480647000600040003000e0004000d 0x64e064c030a0012000700020000000e0005000e
0x64a0405035b0010000400030000000e0005000e 0x6e03e202b906490013000e00040001000e0005000e 0x652065100000015
0x17c065500000015 0x6500654065600000015 0x64700c9065800000015 0x659065b00000015 0x4f003c2080300060004000000210004000d
0x49403c2010401d9000400030001000000210005000e 0x1c080700000015 0x104080900000015 0x8060808080a00000015
0x12204f2080b01d9000b00050001000000210005000e 0x4f2080b080c0125000b00050001000000210005000e 0x42080f00000015
0x44081100000015 0x80e0810081200000015 0x104081500000015 0x4a081700000015 0x8140816081800000015 0x2081b00000015
0x81e081d00000015 0x81a081c082000000015 0x80408210493000f00040003000000210005000e 0x4930011082400000015
0x825082700000015 0x71403c20826001000040003000000210005000e 0x3c2082900000015 0xbc082b00000015 0x828082a082c00000015
0x82203c2082f0012000f0003000000210005000e 0x308083100000015 0x9f809f609fb00000011
0x9f409ff0019004109fd000c011f000400030012 0x9f40a010019004109fc00ca002c011f000400030012
0x9fa09ff0019004100cb000c013f000400030012 0x4a10a030004000200030001000500050010 0x1190a050003000100040002000500050010
0x4a10a070006000200030001000500050010 0x4a50a090003000100060002000500050010 0x4a10a0b0006000200040001000500050010
0x4a50a0d0004000100060002000500050010 0x4a30a0f0006000300040001000500050010 0x4a50a110004000100060003000500050010
0x1190a130006000300040002000500050010 0x4af0a150004000200060003000500050010
0xa140a120a100a0e0a0c0a0a0a080a060a040a020a1700000011 0x4a70a190003000100020000000500050010
0x1190a190003000100020000000500050010 0x14f0a1b0002000000030001000500050010 0x4a70a1d0004000100020000000500050010
0x4ad0a1d0004000100020000000500050010 0x14f0a1f0002000000040001000500050010 0x4ab0a210004000100030000000500050010
0x14f0a230003000000040001000500050010 0x4ab0a250004000200030000000500050010 0x1e30a270003000000040002000500050010
0xbbe0bc3007d0065003500670041004c001700030012 0xbbe0bc7007c0bc40065003500670141004c001700030012
0x2d70bc90004000200030000001800050010 0x7690bc90004000200030000001800050010 0x6a50bc90004000200030000001800050010
0x7730bcb0003000000040002001800050010 0x7750bcb0003000000040002001800050010 0x7630bcb0003000000040002001800050010
0x7810bcb0003000000040002001800050010 0xbca0bc80bcd00000011 0xbcc0bcf0029008f0053094f0081004c001800030012
0xbcc0bd10029008f00520086094f0089004c001800030012 0x52f0bd30003000200050001001900050010
0x70f0bd50005000100030002001900050010 0x52f0bd70004000200050001001900050010 0x7890bd90005000100040002001900050010
0x52f0bdb0006000200050001001900050010 0x7950bdd0005000100060002001900050010 0x52f0bdf0004000200030001001900050010
0x7890be10003000100040002001900050010 0x52f0be30006000200030001001900050010 0x7950be50003000100060002001900050010
0x52f0be70006000200040001001900050010 0x7950be90004000100060002001900050010 0x70f0beb0004000500030001001900050010
0xc46000803e700020108010a001e00060014 0xc5a00040001000100000084002100060014 0xc56000403e7000100800084002100060014
0xc58000403e700010080008c002100060014 0xc5c008003e7000b01800184002100060014 0xcba00080001000200000088002400060014
0xc7c000803e7000200800088002400060014 0xcbe000803e700020088008a002400060014 0xcbc0002000100050008008a002400060014
0xcb800800001000b00a000a8002400060014 0xcc000100001000500000090002700060014 0xcd6001003e7000500800090002700060014
0xcd8000803e7000200800098002700060014 0xcce00800001000e00c000d0002700060014 0xd2000200001000600000060002800060014
0x2c002a0d1e00500001000b00600078002800060014 0xd2800200001000a00000120002900060014
0xd2c00200001000e00400160002900060014 0xd44004003e7000b01000140002a00060014 0x1b0d6a004003e7000b01000142002a00060014
0xd64004003e7000b01000144002a00060014 0x4400420d68010403e7000100440146002a00060014
0xd6201000001000f00400150002a00060014 0x2c002a0010000c000400020000001b 0x2400220010000c000400020000001b"

/-- Rows, chunk 9. -/
noncomputable def rowsCore9 : List Nat := nats% "
0x1d101de01db0001000d000b0000002a00000006000f 0x1d601de01ca0001000d000b0000002a00000006000f
0x1e201e0014900060001000000010004000d 0x1e0014a01e500060001000000010004000d 0x1e600f400030002000000010004000d
0x10001e801e100060003000100010004000d 0x10001ec01eb00060005000300010004000d 0xef003501ee00000015 0x1ef01f100000015
0x1e001f300000015 0x3201f500000015 0x1f201f401f600000015 0xf5002901f800000015 0x1f901fb00000015
0x1ea00fc01e70010000f0002000000010005000e 0x1001fd00000015 0xf001ff00000015 0x1fc01fe020000000015
0x1ea02010203001000040003000000010005000e 0x1e0020201850209000a00060003000000010005000e 0x10020b00000015
0x20e020d00000015 0x20a020c021000000015 0xf0021300000015 0x2e021500000015 0x110043100000015 0x22043300000015
0x4300432043400000015 0x24043700000015 0x22043900000015 0x4360438043a00000015
0x1140435042f0011000b0004000100040005000e 0x6e043d00000015 0x3d4043f00000015 0x43c043e044000000015
0x114011003d800ef0011000b0005000100040005000e 0x110042800f00443000e000b0006000100040005000e
0x11203eb042800ef0011000b0006000100040005000e 0x3d4044500000015 0x250044700000015 0x4440446044800000015
0x20044d00000015 0x110044f00000015 0x44c044e045000000015 0x3e3002b045200000015 0x453045500000015 0x3f3002b045600000015
0x457045900000015 0x2a045b00000015 0x2c045d00000015 0x64b00cb065c00000015 0x65d065f00000015 0x652066100000015
0x3e066300000015 0x6600662066400000015 0x76066700000015 0x66a066900000015 0x6660668066c00000015 0x2bc066f00000015
0x64a067100000015 0x66e0670067200000015 0x3e20665067503e70010000400000024000e0006000f
0x4aa06760347000600040000000f0004000d 0x4aa03420679000600040000000f0004000d 0x66a06800129000600050002000f0004000d
0x12a0678000600040003000f0004000d 0x67c06820010000f00020000000f0005000e 0xc0346067f0010000f00030000000f0005000e
0x12b000d068400000015 0x685068700000015 0x66a0128027f0683000e000d00020001000f0005000e 0x12c068b00000015
0x20068d00000015 0x68a068c068e00000015 0x12804aa03420462000d000500040003000f0005000e 0x800083300000015
0x8300832083400000015 0x82e08350836080d001200090007000000210005000e 0x714082201d808370010000f0007000000210005000e
0x6083900000015 0x3c2083b00000015 0x838083a083c00000015 0x822083d0495000f00040003000100210005000e 0x2c083f00000015
0x104084100000015 0x83e0840084200000015 0x12203c2084304f3000b00050003000100210005000e
0x4f003c208430125000b00050003000100210005000e 0x44084500000015 0x3c2084700000015 0x8440846084800000015
0x8220849010407530013000f0003000100210005000e 0x3e084b00000015 0x102084d00000015 0x84a084c084e00000015
0x24085100000015 0x122085100000015 0x22085300000015 0x8500852085400000015 0x22085700000015
0x1190a270003000000040002000500050010 0x4ab0a290004000200030001000500050010 0x4a70a2b0003000100040002000500050010
0x1190a2b0003000100040002000500050010 0xa2a0a280a260a240a220a200a1e0a1c0a1a0a180a2d00000011
0xa2c0a2f006200600052004d000500030012 0xa160a3100610012005f000500030012 0xa2c0a3100610012004d000500030012
0x5710a330003000100060000000b00050010 0x5990a350006000000030001000b00050010 0x5710a370005000100060000000b00050010
0x10f0a390006000000050001000b00050010 0x57f0a3b0005000100030000000b00050010 0x10f0a3d0003000000050001000b00050010
0x5990a3f0005000600030000000b00050010 0x10f0a410003000000050006000b00050010 0x5990a430005000600030001000b00050010
0x5710a450003000100050006000b00050010 0xa440a420a400a3e0a3c0a3a0a380a360a340a320a4700000011
0xa460a49002d001d00c000e5000b00030012 0x1210a4b0006000500030000000b00050010 0x5990a4b0006000500030000000b00050010
0x10f0a4d0003000000060005000b00050010 0x1170a4d0003000000060005000b00050010 0xa4c0a4a0a4f00000011
0x7890bed0003000100040005001900050010 0x70f0bef0006000500030001001900050010 0x7950bf10003000100060005001900050010
0x7870bf30006000500040001001900050010 0x7950bf50004000100060005001900050010 0x7870bf70006000300040001001900050010
0x7950bf90004000100060003001900050010 0x70f0bfb0004000500030002001900050010 0x62f0bfd0003000200040005001900050010
0x70f0bff0006000500030002001900050010 0x62f0c010003000200060005001900050010 0x7870c030006000500040002001900050010
0x62f0c050004000200060005001900050010 0x7870c070006000300040002001900050010 0x78d0c090004000200060003001900050010
0x7870c0b0006000300040005001900050010 0x70f0c0d0004000500060003001900050010
0xc0c0c0a0c080c060c040c020c000bfe0bfc0bfa0bf80bf60bf40bf20bf00bee0bec0bea0be80be60be40be20be00bde0bdc0bda0bd80bd60bd40bd20c0f00000011
0xc0e0c110029007d007b006b007f00440042004d010501e0001900030012 0x48b0c130006000500030000001a00050010
0x7bf0c150003000000060005001a00050010 0xc140c120c1700000011 0xc160c190046004800b3004f00b701060118001a00030012
0x1d50c1d0005000100020000001b00050010 0x48d0c1f0002000000050001001b00050010 0x1470000001b 0x14d0000001b 0x4ff0000001b
0x1ac074a02fc032e030605fc06340640064c0020001e0000001b 0x280000001b 0x1a0025002d0000001b"

/-- Rows, chunk 10. -/
noncomputable def rowsCore10 : List Nat := nats% "
0x2120214021600000015 0xef0031021800000015 0x219021b00000015 0x1ea01e00217017e0010000a0004000000010005000e
0x1ea01e00179021a0010000a0004000000010005000e 0x2090031021c00000015 0x21d021f00000015 0xfe022100000015
0x100022300000015 0x2200222022400000015 0x1ea01f7018b021e0010000a0006000000010005000e 0xf2022700000015
0x4a022900000015 0x2260228022a00000015 0x22f004d022c00000015 0x22d023100000015 0x20e023300000015 0x4a023500000015
0x2320234023600000015 0x4a023900000015 0x1ea023b00000015 0x238023a023c00000015 0x20900b7023e00000015 0x23f024100000015
0x1e000ee00ca0240000a00060004000100010005000e 0x45a045c045e00000015 0x3f30089046000000015 0x461046300000015
0x3d7003d046400000015 0x465046700000015 0x44a046900000015 0x3a046b00000015 0x468046a046c00000015
0x44a010e035c04580013000f000b000300040005000e 0x3d003d8006003df0010000d0005000400040005000e 0x3f4046f00000015
0x472047100000015 0x46e0470047400000015 0x4750419041c000f000c000b000400040005000e 0x3d50041047600000015
0x477047900000015 0x1140110047800110010000b000400040005000e 0x44103d0003603d700130010000d000400040005000e
0x3da047b00000015 0xe047d00000015 0x47a047c047e00000015 0x110048100000015 0x58048300000015 0x4800482048400000015
0x11003d0048703e7000d000b0001001700040006000f 0x12c069100000015 0x3a069300000015 0x6900692069400000015
0x646012804aa03f3000e000d00050004000f0005000e 0x126067a03f406810014000d00090004000f0005000e
0x676066a04aa05470013000e000a0005000f0005000e 0x647025f069600000015 0x697069900000015
0x676066d0688012b00130011000e0006000f0005000e 0x67f0037069a00000015 0x69b069d00000015 0x67f0059069e00000015
0x69f06a100000015 0x12806a2058503e7000d000b00010017000f0006000f 0x3460130003d0001000f000300000024000f0006000f
0x646012e05c80001000e000b00010024000f0006000f 0x68f012e066b00010011000e00010024000f0006000f
0x4e106a6034700010005000300000027000f0006000f 0x584012606a903e7000d000b00010028000f0006000f
0x12606aa059703e7000d000b00010028000f0006000f 0x12806ac06a000010010000d0000002a000f0006000f
0x6ae01ea035900040002000000100004000d 0x3d40602026b00050002000000100004000d 0x3d401ea05ff00050002000000100004000d
0x60201ea03df00050002000000100004000d 0x85a085900000015 0x8560858085c00000015 0x51b0861085e00000015 0x85f086300000015
0x866086500000015 0x526086900000015 0x8640868086a00000015 0x85d073a0104086200140011000d000100210005000e
0x85d086b0104073900140011000d000100210005000e 0x4f10177086c00000015 0x86d086f00000015
0x572049403c2086e000a00050004000300210005000e 0x2a087100000015 0x822087300000015 0x8700872087400000015
0x822087700000015 0x3a087900000015 0x8760878087a00000015 0x802087503c201250013000f000b000300210005000e
0x752082203c2085b00140013000f000300210005000e 0x122087d00000015 0x58087f00000015 0x87c087e088000000015
0x813081907b50001000100000000001900210006000f 0x49407bc010303e7000400010001001a00210006000f
0xa460a51002d001c001a00c200e5000b00030012 0x1110a530006000500020000000b00050010 0x1190a530006000500020000000b00050010
0x5830a530006000500020000000b00050010 0x5e30a550002000000060005000b00050010 0x5e50a550002000000060005000b00050010
0xa540a520a5700000011 0xa560a51002d001c001a00c20027000b00030012 0xa4e0a49002d001b00c000e7000b00030012
0xa560a49002d001b00c00027000b00030012 0x57b0a590003000400060000000b00050010 0x5990a5b0006000000030004000b00050010
0x57b0a5d0005000400060000000b00050010 0x10f0a5f0006000000050004000b00050010 0x5850a610005000400030000000b00050010
0x10f0a630003000000050004000b00050010 0x5990a650005000600030000000b00050010 0x10f0a670003000000050006000b00050010
0x5990a690005000600030004000b00050010 0x57b0a6b0003000400050006000b00050010
0xa6a0a680a660a640a620a600a5e0a5c0a5a0a580a6d00000011 0xf50a6f0002000400060000000b00050010
0x1070a710006000000020004000b00050010 0x5a70a710006000000020004000b00050010 0x1110a730005000400060000000b00050010
0x6310c1f0002000000050001001b00050010 0xc1e0c1c0c2100000011 0x7c50c230006000500020000001b00050010
0x7e10c230006000500020000001b00050010 0x48d0c250002000000060005001b00050010 0x6310c250002000000060005001b00050010
0xc240c220c2700000011 0xc200c2900bf0055002f017d000a01fa001b00030012 0xc260c2b00bf0055002f017c0176002a01d8001b00030012
0xc260c2d00bf0055002f0177000a01d8001b00030012 0x48f0c2f0006000500020000001d00050010
0x6330c310002000000060005001d00050010 0xc300c2e0c3300000011 0xc320c35001d005500b3094f00820027001d00030012
0x48f0c370006000500030000001d00050010 0x4ef0c390003000000060005001d00050010 0xc380c360c3b00000011
0xc3a0c3d001b005500b3094f008200e7001d00030012 0x4910c3f0006000500030000001e00050010
0x7130c410003000000060005001e00050010 0x7f70c410003000000060005001e00050010 0xc400c3e0c4300000011
0xc420c4500c100bf0047004d010200e7001e00030012 0xc420c4700c100be00bc0047004d010a00e7001e00030012
0xc4900c100bd0047004d010201ef001e00030012"

/-- Rows, chunk 11. -/
noncomputable def rowsCore11 : List Nat := nats% "
0xf50025024200000015 0x243024500000015 0xf8024800f00247000e000c0004000100010005000e
0x20601e4024c024b000c00060005000100010005000e 0x25101e3024e00000015 0x24f025300000015
0x25401e002520013000a0005000100010005000e 0x44025700000015 0x1e4025900000015 0x2560258025a00000015
0x25c0100025b001300110005000100010005000e 0x206026100000015 0x42026300000015 0x2600262026400000015 0x1ea026700000015
0x26a026900000015 0x2660268026c00000015 0x1e026f00000015 0x100027100000015 0x26e0270027200000015 0x27700f5027400000015
0x275027900000015 0xf6020e01e60278000e000d000b000200010005000e 0x10001ea00f401e700110010000b000200010005000e
0xfc027b00000015 0xf0048803db0001000600010000001800040006000f 0xee048a03e7000400010001001a00040006000f
0x10e048e042000010011000b0001001d00040006000f 0x114048e044300010011000e0001001d00040006000f
0x3d6049001150001001300110001001e00040006000f 0x110049204430001000e000b0001002100040006000f
0x442049401110001000e000b0001002100040006000f 0x43b0492011500010011000b0001002100040006000f
0x1100114049700010011000b0001002400040006000f 0x10e0496011500010011000b0001002400040006000f
0x35c049804660001001300030000002700040006000f 0x46d0498033d0001001300030000002700040006000f
0x44a049803d90001001300050000002700040006000f 0x110049804540001000e000b0001002700040006000f
0x45f0498010f00010011000b0001002700040006000f 0x4420498011500010011000e0001002700040006000f
0x10e03e0049b03e7000d000b0001002800040006000f 0x11003d0049d03e7000d000b0001002800040006000f
0x485049e03d10001000d000b0000002a00040006000f 0x4a2011604a100030002000100050004000d
0x4a804a604a500060002000100050004000d 0x4ac011604ab00040003000200050004000d 0x11a04aa04af00060004000300050004000d
0x4b3003504b000000015 0x4b104b500000015 0x5fe026a03d500050002000000100004000d 0x3d406b100050003000000100004000d
0x3d406b200050003000000100004000d 0x55e06b606b500060004000100100004000d 0x64a06b406af00060004000200100004000d
0x6b806ae064b00060004000200100004000d 0x13206b8067f00060004000300100004000d 0x13406b4067d00060004000300100004000d
0x6ba013500060005000300100004000d 0x1ea06bd00000015 0x26a06bf00000015 0x6bc06be06c000000015 0x3206c300000015
0x13206c500000015 0x6c206c406c600000015 0x135003506c800000015 0x6c906cb00000015 0x6b406cd00000015 0x1006cf00000015
0x6cc06ce06d000000015 0x67e03d400050010000f0004000000100005000e 0x206d300000015 0x13406d500000015
0x6d206d406d600000015 0x206d900000015 0x82d082207e503e7000f00030001001b00210006000f
0x84f049201410001000400010000002100210006000f 0x104086001410001000d00010000002100210006000f
0x10408670001000d00010000002100210006000f 0x8550738014100010011000b0001002100210006000f
0x855073b00010011000b0001002100210006000f 0x3c2087b08830001000f00030000002400210006000f
0x881013608610001000d000b0000002a00210006000f 0x8860884033700030001000000240004000d
0x88a0888033900030001000000240004000d 0x3c402dc088d00040002000000240004000d 0x4f4088e033700060003000000240004000d
0x4f4075403c700060004000000240004000d 0x890012e05e700040003000200240004000d 0x63605e6071700050003000200240004000d
0x8920754013100060004000300240004000d 0x4f40894088803c7000500040003000000240005000e 0x1c089700000015 0x674089900000015
0x8960898089a00000015 0x2df0041089c00000015 0x89d089f00000015 0x3e08a100000015 0x2dc08a300000015 0x8a008a208a400000015
0x1070a750006000000050004000b00050010 0x5a70a750006000000050004000b00050010 0x1110a770005000400020000000b00050010
0x5a90a790002000000050004000b00050010 0x5e30a790002000000050004000b00050010 0x1110a7b0005000600020000000b00050010
0x5e50a7d0002000000050006000b00050010 0x5e30a7d0002000000050006000b00050010 0x5a70a7f0005000600020004000b00050010
0x5790a7f0005000600020004000b00050010 0x5e50a810002000400050006000b00050010 0x5e30a810002000400050006000b00050010
0xa800a7e0a7c0a7a0a780a760a740a720a700a6e0a8300000011
0x119057d05e5075005b605ac0a850001000200030000000b000000000007002a 0xa4e0a87002c002a001b00d000e7000b00030012
0xa820a87002c002a001b00d00037000b00030012 0xa840a87002c002a001b00d0000000370000000b000000060029
0xa560a89002c002a001b00d00027000b00030012 0xa6c0a49002b001b00c000f7000b00030012 0xa820a49002b001b00c00037000b00030012
0xa840a49002b001b00c0000000370000000b000000060029 0x3610a8b0004000500030000000d00050010
0x5ff0a8d0003000000040005000d00050010 0x6130a8f0006000500030000000d00050010 0x5ff0a910003000000060005000d00050010
0x1050c4b0004000200030000002100050010 0x3c30c4b0004000200030000002100050010 0x1230c4b0004000200030000002100050010
0x8230c4b0004000200030000002100050010 0x1030c4d0003000000040002002100050010 0x1250c4d0003000000040002002100050010
0x81f0c4d0003000000040002002100050010 0x8050c4d0003000000040002002100050010 0xc4c0c4a0c4f00000011
0x8610c510006000500030002002100050010 0x7390c530003000200060005002100050010 0xc520c500c5500000011
0xc4e0c5700250071004100b30084004c002100030012 0xc540c59002500710040003e00b3008c00c0002100030012
0xc4e0c59002500710040003e00b3008c004c002100030012 0xc5b00250071003f00b300840040002100030012
0xc4e0c5d002400220071004100b30184004c002100030012 0x5e70c5f0003000100020000002400050010
0x3390c610002000000030001002400050010 0x8910c630004000100020000002400050010 0x8890c650002000000040001002400050010
0x3c70c670004000100030000002400050010 0x8890c690003000000040001002400050010 0x3c70c6b0004000200030000002400050010
0x2df0c6d0003000000040002002400050010"

/-- Packed rows of core Core, in chunks. -/
noncomputable def rowsCore : List (List Nat) := [rowsCore0, rowsCore1, rowsCore2, rowsCore3, rowsCore4, rowsCore5, rowsCore6, rowsCore7, rowsCore8, rowsCore9,
  rowsCore10, rowsCore11]

end Minimality.H24.Obt
