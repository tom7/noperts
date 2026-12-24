-- Generated; do not edit by hand.
module

public meta import Minimality.SAT.Data
public import Minimality.Type16SAT.TCore

@[expose] public section

/-!
# Type 20: the core

Untrusted data, every row is checked in Lean.

Names: terms of `W` (TCore) in the prefix notation of `prefix_terms%` (Minimality/SAT/Data.lean); variable `i` of a row is name `i`,
counted from 1.  Rows: one number per clause, as `Minimality.SATRow.decRow` reads it: 16 bit digits, low digit first: family + 1,
the number of parameters, the parameters, and a code for each literal, `2 i + (1 if negated)`.
-/

set_option maxRecDepth 100000
open Minimality.H16T.SAT Minimality.H29.SAT
namespace Minimality.H20.SAT

/-- Names, chunk 0. -/
noncomputable def namesCore0 : List W := prefix_terms% W V "
base fv 7 0 1 base ng fv 7 0 1 base ng kv 0 0 16 base kv 0 0 16 base fv 2 1 3 base ng fv 2 1 3 base ng kv 0 4 7 base
kv 0 4 7 base fv 2 4 6 base ng fv 2 4 6 base kv 6 13 19 base ng fv 4 0 5 base fv 5 2 5 base fv 1 3 5 base ng fv 1 3 5
base ng fv 3 4 5 base fv 3 4 5 base ng fv 7 2 6 base fv 3 1 4 base ng fv 3 1 4 base fv 2 1 4 base ng fv 2 1 4 base fv
1 4 5 base ng fv 1 4 5 base fv 0 4 6 base ng fv 0 4 6 base ng nv 1 2 4 base nv 1 2 4 base fv 4 2 5 base ng fv 4 2 5
base fv 1 2 5 base fv 0 2 6 base ng fv 0 2 6 base fv 2 1 6 base ng fv 2 1 6 base fv 5 0 5 base ng fv 5 0 5 base fv 6 0
1 base ng fv 6 0 1 base fv 4 0 6 base ng fv 4 0 6 base fv 3 1 3 base ng fv 5 0 2 base nv 0 3 5 base ng nv 0 3 5 base
fv 3 3 5 base ng fv 3 3 5 base gate T ng fv 1 3 5 T ng fv 3 1 4 base gate T fv 1 3 5 T fv 3 1 4 base gate F gate T fv
1 3 5 T fv 3 1 4 F gate T ng fv 1 3 5 T ng fv 3 1 4 base ng fv 7 0 6 base fv 6 1 3 base ng fv 6 1 3 base nv 1 4 6 base
ng nv 1 4 6 base gate T ng fv 4 0 5 T ng fv 6 0 1 base gate T fv 4 0 5 T fv 6 0 1 base gate F gate T fv 4 0 5 T fv 6 0
1 F gate T ng fv 4 0 5 T ng fv 6 0 1 base gate T ng fv 0 4 6 T ng nv 1 4 6 base gate T fv 0 4 6 T nv 1 4 6 base gate F
gate T fv 0 4 6 T nv 1 4 6 F gate T ng fv 0 4 6 T ng nv 1 4 6 base gate T nv 1 4 6 T ng fv 0 4 6 base gate T fv 0 4 6
T ng nv 1 4 6 base gate F gate T fv 0 4 6 T ng nv 1 4 6 F gate T nv 1 4 6 T ng fv 0 4 6 base fv 5 3 5 base ng fv 5 3 5
base fv 7 1 6 base gate T fv 4 2 6 T ng fv 5 0 5 base gate T fv 5 0 5 T ng fv 4 2 6 base ng fv 4 2 6 base gate F gate
T fv 4 2 6 T ng fv 5 0 5 F gate T fv 5 0 5 T ng fv 4 2 6 base ng fv 3 1 3 base gate T fv 3 1 3 T ng fv 7 0 1 base gate
T fv 7 0 1 T ng fv 3 1 3 base gate F gate T fv 3 1 3 T ng fv 7 0 1 F gate T fv 7 0 1 T ng fv 3 1 3 base gate T ng fv 6
0 1 T ng nv 0 3 5 base gate T fv 6 0 1 T nv 0 3 5 base gate F gate T fv 6 0 1 T nv 0 3 5 F gate T ng fv 6 0 1 T ng nv
0 3 5 base ng fv 4 0 2 base gate T ng fv 2 4 6 T ng fv 4 0 6 base gate T fv 2 4 6 T fv 4 0 6 base gate F gate T fv 2 4
6 T fv 4 0 6 F gate T ng fv 2 4 6 T ng fv 4 0 6 base nv 1 2 7 base ng nv 1 2 7 base gate T nv 1 2 4 T ng fv 7 0 1 base
gate T fv 7 0 1 T ng nv 1 2 4 base gate F gate T fv 7 0 1 T ng nv 1 2 4 F gate T nv 1 2 4 T ng fv 7 0 1 base ng fv 1 3
4 base gate T fv 2 1 6 T ng fv 7 0 1 base gate T fv 7 0 1 T ng fv 2 1 6 base gate F gate T fv 2 1 6 T ng fv 7 0 1 F
gate T fv 7 0 1 T ng fv 2 1 6 base gate T ng fv 3 1 4 T ng nv 1 4 6 base gate T fv 3 1 4 T nv 1 4 6 base gate F gate T
fv 3 1 4 T nv 1 4 6 F gate T ng fv 3 1 4 T ng nv 1 4 6 base fv 4 2 6 base gate T nv 1 4 6 T ng fv 3 3 4 base ng fv 3 3
4 base gate F gate T fv 3 3 4 T ng nv 1 4 6 F gate T nv 1 4 6 T ng fv 3 3 4 base gate T ng fv 1 3 4 T ng fv 4 2 6 base
gate T fv 1 3 4 T fv 4 2 6 base gate F gate T fv 1 3 4 T fv 4 2 6 F gate T ng fv 1 3 4 T ng fv 4 2 6 base fv 1 3 4
base gate T ng fv 2 4 6 T ng fv 4 2 6 base gate T fv 2 4 6 T fv 4 2 6 base gate F gate T fv 2 4 6 T fv 4 2 6 F gate T
ng fv 2 4 6 T ng fv 4 2 6 base tp 0 4 base tq 0 4 base tp 0 8 base tq 0 8 base tp 0 15 base tq 0 15 base tp 0 19 base
tq 0 19 base tp 0 20 base tq 0 20 base tp 0 23 base tq 0 23 base tp 1 19 base tq 1 19 base tp 4 9 base tq 4 9 base tp
4 10 base tq 4 10 base tp 4 19 base tq 4 19 base tp 5 19 base tq 5 19 base tp 5 23 base tq 5 23 base tp 7 9 base tq 7
9 base tp 7 19 base tq 7 19 base tp 7 23 base tq 7 23 base tp 8 9 base tq 8 9 base tp 8 23 base tq 8 23 base tp 9 23
base tq 9 23 base tp 10 23 base tq 10 23 base tq 13 19 base tq 14 19 base tp 14 26 base tq 16 19 base tq 16 22 base tp
18 19 base tp 19 23 base tq 19 23 base tp 20 26 base tq 20 26 base tq 22 23 base tp 22 22 base tp 23 23 base tp 26 26
base tq 0 9 base tp 0 9 base tq 0 10 base tp 0 5 base tp 0 10 base tp 0 3 base tq 0 7 base tp 0 18 base tp 0 16 base
tq 0 16 base tq 0 18 base tq 0 17 base tq 0 2 base tp 0 2 base gate T kv 0 0 16 T tq 0 2 base gate T ng kv 0 0 16 T tp
0 2 base gate F gate T kv 0 0 16 T tq 0 2 F gate T ng kv 0 0 16 T tp 0 2 base tq 0 1 base tp 0 1 base tp 0 7 base gate
T ng fv 6 0 1 T ng kv 6 13 19 base gate T fv 6 0 1 T kv 6 13 19 base gate F gate T fv 6 0 1 T kv 6 13 19 F gate T ng
fv 6 0 1 T ng kv 6 13 19 base tq 0 5 base gate T fv 0 4 6 T tp 0 5 base gate T ng fv 0 4 6 T tq 0 5 base gate F gate T
fv 0 4 6 T tp 0 5 F gate T ng fv 0 4 6 T tq 0 5 base gate T fv 0 4 6 T tq 0 18 base gate T ng fv 0 4 6 T tp 0 18 base
gate F gate T fv 0 4 6 T tq 0 18 F gate T ng fv 0 4 6 T tp 0 18 base gate T fv 6 0 1 T tp 0 3 base gate F gate T fv 6
0 1 T tp 0 3 F gate T ng fv 6 0 1 T tq 0 3 base tq 0 14 base ng fv 1 2 5 base tp 0 6 base gate T ng fv 4 0 6 T tp 0 1
base gate T fv 4 0 6 T tq 0 1 base gate F gate T fv 4 0 6 T tq 0 1 F gate T ng fv 4 0 6 T tp 0 1 base gate T ng fv 3 1
3 T tq 0 15 base gate T fv 3 1 3 T tp 0 15 base gate F gate T fv 3 1 3 T tp 0 15 F gate T ng fv 3 1 3 T tq 0 15 base
gate T fv 3 1 3 T tq 0 15 base gate F gate T fv 3 1 3 T tq 0 15 F gate T ng fv 3 1 3 T tp 0 15"

/-- Names, chunk 1. -/
noncomputable def namesCore1 : List W := prefix_terms% W V "
base gate T fv 5 0 2 T tp 0 5 base gate T ng fv 5 0 2 T tq 0 5 base gate F gate T fv 5 0 2 T tp 0 5 F gate T ng fv 5 0
2 T tq 0 5 base gate T ng fv 3 1 4 T tp 0 10 base gate T fv 3 1 4 T tq 0 10 base gate F gate T fv 3 1 4 T tq 0 10 F
gate T ng fv 3 1 4 T tp 0 10 base tp 0 13 base tq 0 13 base gate T ng fv 4 0 6 T tp 0 4 base gate T fv 4 0 6 T tq 0 4
base gate F gate T fv 4 0 6 T tq 0 4 F gate T ng fv 4 0 6 T tp 0 4 base gate T fv 4 0 6 T tq 0 6 base gate T ng fv 4 0
6 T tp 0 6 base gate F gate T fv 4 0 6 T tq 0 6 F gate T ng fv 4 0 6 T tp 0 6 base gate T ng fv 6 1 3 T tp 0 5 base
gate T fv 6 1 3 T tq 0 5 base gate F gate T fv 6 1 3 T tq 0 5 F gate T ng fv 6 1 3 T tp 0 5 base gate T fv 6 1 3 T tp
0 8 base gate T ng fv 6 1 3 T tq 0 8 base gate F gate T fv 6 1 3 T tp 0 8 F gate T ng fv 6 1 3 T tq 0 8 base gate T fv
6 1 3 T tq 0 15 base gate T ng fv 6 1 3 T tp 0 15 base gate F gate T fv 6 1 3 T tq 0 15 F gate T ng fv 6 1 3 T tp 0 15
base tp 0 21 base tp 0 25 base tq 0 26 base tq 0 34 base tp 1 5 base tq 1 25 base tq 2 19 base tq 3 19 base tq 4 5
base tp 4 5 base tp 1 4 base tp 4 13 base gate T ng kv 0 0 16 T tp 4 5 base gate F gate T kv 0 0 16 T tq 4 5 F gate T
ng kv 0 0 16 T tp 4 5 base gate T fv 0 4 6 T tq 4 10 base gate T ng fv 0 4 6 T tp 4 10 base gate F gate T fv 0 4 6 T
tq 4 10 F gate T ng fv 0 4 6 T tp 4 10 base gate T fv 6 0 1 T tq 4 5 base gate F gate T fv 6 0 1 T tq 4 5 F gate T ng
fv 6 0 1 T tp 4 5 base gate T fv 6 0 1 T tp 4 5 base gate T ng fv 6 0 1 T tq 4 5 base gate F gate T fv 6 0 1 T tp 4 5
F gate T ng fv 6 0 1 T tq 4 5 base tq 4 6 base tq 4 7 base gate T fv 6 0 1 T tp 4 10 base gate T ng fv 6 0 1 T tq 4 10
base gate F gate T fv 6 0 1 T tp 4 10 F gate T ng fv 6 0 1 T tq 4 10 base gate T fv 6 0 1 T tq 4 19 base gate T ng fv
6 0 1 T tp 4 19 base gate F gate T fv 6 0 1 T tq 4 19 F gate T ng fv 6 0 1 T tp 4 19 base gate T fv 6 0 1 T tq 4 20
base gate T ng fv 6 0 1 T tp 4 20 base tp 4 20 base gate F gate T fv 6 0 1 T tq 4 20 F gate T ng fv 6 0 1 T tp 4 20
base gate T ng fv 6 0 1 T tq 4 20 base tq 4 20 base gate F gate T fv 6 0 1 T tp 4 20 F gate T ng fv 6 0 1 T tq 4 20
base tq 4 14 base gate T ng fv 4 0 6 T tp 4 10 base gate F gate T fv 4 0 6 T tq 4 10 F gate T ng fv 4 0 6 T tp 4 10
base tq 4 21 base tp 4 23 base tq 4 23 base tp 4 25 base tq 4 25 base tp 4 26 base tq 5 10 base tp 5 16 base gate T ng
fv 0 2 6 T tq 5 20 base gate T fv 0 2 6 T tp 5 20 base gate F gate T fv 0 2 6 T tp 5 20 F gate T ng fv 0 2 6 T tq 5 20
base tp 5 18 base tp 5 9 base tp 5 6 base gate T fv 6 0 1 T tq 5 7 base tq 5 7 base gate F gate T fv 6 0 1 T tq 5 7 F
gate T ng fv 6 0 1 T tp 5 7 base gate T fv 6 0 1 T tp 5 7 base tp 5 7 base gate T ng fv 6 0 1 T tq 5 7 base gate F
gate T fv 6 0 1 T tp 5 7 F gate T ng fv 6 0 1 T tq 5 7 base gate T fv 6 0 1 T tq 5 9 base tq 5 9 base gate F gate T fv
6 0 1 T tq 5 9 F gate T ng fv 6 0 1 T tp 5 9 base gate T fv 6 0 1 T tp 5 9 base gate T ng fv 6 0 1 T tq 5 9 base gate
F gate T fv 6 0 1 T tp 5 9 F gate T ng fv 6 0 1 T tq 5 9 base gate T fv 6 0 1 T tp 5 19 base gate F gate T fv 6 0 1 T
tp 5 19 F gate T ng fv 6 0 1 T tq 5 19 base gate T ng fv 6 0 1 T tp 5 20 base tp 5 20 base gate F gate T fv 6 0 1 T tq
5 20 F gate T ng fv 6 0 1 T tp 5 20 base tq 5 14 base tp 5 13 base tp 5 21 base tq 5 21 base tq 5 20 base tq 5 26 base
tp 5 26 base tp 5 34 base tq 6 25 base tp 1 7 base tp 6 7 base tp 3 7 base tq 7 15 base tp 7 8 base tq 7 8 base tp 7
18 base tq 7 10 base tp 7 16 base gate T fv 0 4 6 T tp 7 18 base gate F gate T fv 0 4 6 T tp 7 18 F gate T ng fv 0 4 6
T tq 7 18 base gate T ng fv 3 4 5 T tq 7 19 base gate T fv 3 4 5 T tp 7 19 base gate F gate T fv 3 4 5 T tp 7 19 F
gate T ng fv 3 4 5 T tq 7 19 base tq 7 14 base gate T fv 4 0 6 T tp 7 10 base gate T ng fv 4 0 6 T tq 7 10 base gate F
gate T fv 4 0 6 T tp 7 10 F gate T ng fv 4 0 6 T tq 7 10 base gate T ng fv 4 0 6 T tp 7 16 base gate F gate T fv 4 0 6
T tq 7 16 F gate T ng fv 4 0 6 T tp 7 16 base tp 7 15 base gate T fv 4 2 6 T tp 7 19 base gate T ng fv 4 2 6 T tq 7 19
base gate F gate T fv 4 2 6 T tp 7 19 F gate T ng fv 4 2 6 T tq 7 19 base gate T fv 5 3 5 T tp 7 19 base gate T ng fv
5 3 5 T tq 7 19 base gate F gate T fv 5 3 5 T tp 7 19 F gate T ng fv 5 3 5 T tq 7 19 base tq 8 19 base gate T ng fv 0
4 6 T tp 8 9 base gate F gate T fv 0 4 6 T tq 8 9 F gate T ng fv 0 4 6 T tp 8 9 base gate T fv 0 4 6 T tp 8 9 base
gate T ng fv 0 4 6 T tq 8 9 base gate F gate T fv 0 4 6 T tp 8 9 F gate T ng fv 0 4 6 T tq 8 9 base gate T fv 0 4 6 T
tp 8 14 base tp 8 14 base gate T ng fv 0 4 6 T tq 8 14 base gate F gate T fv 0 4 6 T tp 8 14 F gate T ng fv 0 4 6 T tq
8 14 base gate T ng fv 0 2 6 T tp 8 19 base gate T fv 0 2 6 T tq 8 19 base gate F gate T fv 0 2 6 T tq 8 19 F gate T
ng fv 0 2 6 T tp 8 19 base gate T fv 0 4 6 T tq 8 18 base tq 8 18 base gate T ng fv 0 4 6 T tp 8 18 base gate F gate T
fv 0 4 6 T tq 8 18 F gate T ng fv 0 4 6 T tp 8 18 base gate T fv 0 4 6 T tp 8 18 base tp 8 18 base gate F gate T fv 0
4 6 T tp 8 18 F gate T ng fv 0 4 6 T tq 8 18 base gate T ng fv 0 4 6 T tq 8 20 base gate T fv 0 4 6 T tp 8 20 base tp
8 20 base gate F gate T fv 0 4 6 T tp 8 20 F gate T ng fv 0 4 6 T tq 8 20 base tp 8 15 base gate T ng fv 2 4 6 T tq 8
18 base gate F gate T fv 2 4 6 T tp 8 18 F gate T ng fv 2 4 6 T tq 8 18 base gate T fv 3 1 4 T tp 7 8 base gate T ng
fv 3 1 4 T tq 7 8 base gate F gate T fv 3 1 4 T tp 7 8 F gate T ng fv 3 1 4 T tq 7 8 base gate T ng fv 3 1 4 T tq 8 15
base tq 8 15 base gate T fv 3 1 4 T tp 8 15 base gate F gate T fv 3 1 4 T tp 8 15 F gate T ng fv 3 1 4 T tq 8 15 base
tq 8 13 base gate T fv 6 1 3 T tp 8 9 base gate T ng fv 6 1 3 T tq 8 9 base gate F gate T fv 6 1 3 T tp 8 9 F gate T
ng fv 6 1 3 T tq 8 9 base tp 8 22 base tq 8 22 base tq 8 31 base tp 8 34 base tq 8 34 base tq 9 10 base tp 9 18 base
tq 9 18 base tp 9 19 base tp 9 16 base gate T ng fv 0 4 6 T tp 9 18 base gate F gate T fv 0 4 6 T tq 9 18 F gate T ng
fv 0 4 6 T tp 9 18 base gate T fv 0 4 6 T tp 9 18 base gate T ng fv 0 4 6 T tq 9 18 base gate F gate T fv 0 4 6 T tp 9
18 F gate T ng fv 0 4 6 T tq 9 18 base tq 9 19 base gate T fv 6 0 1 T tq 9 20 base gate T ng fv 6 0 1 T tp 9 20 base
tp 9 20 base gate F gate T fv 6 0 1 T tq 9 20 F gate T ng fv 6 0 1 T tp 9 20 base gate T fv 6 1 3 T tp 9 10 base gate
T ng fv 6 1 3 T tq 9 10 base gate F gate T fv 6 1 3 T tp 9 10 F gate T ng fv 6 1 3 T tq 9 10 base tq 9 21 base tq 9 22
base tp 9 22 base tq 10 19 base gate T fv 0 4 6 T tq 10 18 base tq 10 18 base gate T ng fv 0 4 6 T tp 10 18 base gate
F gate T fv 0 4 6 T tq 10 18 F gate T ng fv 0 4 6 T tp 10 18"

/-- Names, chunk 2. -/
noncomputable def namesCore2 : List W := prefix_terms% W V "
base gate T ng fv 0 4 6 T tq 10 20 base gate T fv 0 4 6 T tp 10 20 base tp 10 20 base gate F gate T fv 0 4 6 T tp 10
20 F gate T ng fv 0 4 6 T tq 10 20 base gate T ng fv 6 0 1 T tp 10 20 base gate F gate T fv 6 0 1 T tq 10 20 F gate T
ng fv 6 0 1 T tp 10 20 base tq 10 13 base tq 10 21 base tp 10 19 base tq 10 22 base tq 10 34 base tp 12 13 base tq 12
19 base gate T fv 2 1 4 T tq 13 14 base gate T ng fv 2 1 4 T tp 13 14 base tp 13 14 base gate F gate T fv 2 1 4 T tq
13 14 F gate T ng fv 2 1 4 T tp 13 14 base tq 1 13 base tq 13 23 base tq 15 18 base tq 15 21 base tq 18 20 base tq 18
22 base tq 18 23 base tq 18 26 base tp 18 34 base tp 6 19 base tp 19 20 base gate T ng fv 2 4 6 T tq 0 19 base gate T
fv 2 4 6 T tp 0 19 base gate F gate T fv 2 4 6 T tp 0 19 F gate T ng fv 2 4 6 T tq 0 19 base gate T fv 0 4 6 T tq 13
19 base gate T ng fv 0 4 6 T tp 13 19 base gate F gate T fv 0 4 6 T tq 13 19 F gate T ng fv 0 4 6 T tp 13 19 base gate
F gate F gate T fv 6 0 1 T kv 6 13 19 F gate T ng fv 6 0 1 T ng kv 6 13 19 T tq 4 19 base gate F gate F gate T fv 6 0
1 T ng kv 6 13 19 F gate T kv 6 13 19 T ng fv 6 0 1 T tp 4 19 base gate F gate F gate F gate T fv 6 0 1 T kv 6 13 19 F
gate T ng fv 6 0 1 T ng kv 6 13 19 T tq 4 19 F gate F gate F gate T fv 6 0 1 T ng kv 6 13 19 F gate T kv 6 13 19 T ng
fv 6 0 1 T tp 4 19 base tp 19 21 base tq 19 22 base tp 19 22 base tp 19 24 base tq 19 25 base tq 19 26 base tp 19 26
base tq 19 34 base tq 13 20 base tp 1 20 base tp 13 20 base tp 6 20 base tp 18 20 base tp 16 20 base tq 11 20 base tp
15 20 base tp 7 20 base tq 20 23 base tp 20 23 base tp 14 20 base tq 14 20 base tq 20 34 base tq 3 21 base tp 18 22
base tp 0 22 base tp 12 22 base tp 18 23 base tq 3 23 base tp 6 23 base tq 11 23 base tq 14 23 base tp 15 23 base tp
17 23 base tq 16 23 base tq 2 23 base tp 1 23 base tq 1 23 base gate T fv 0 2 6 T tq 13 23 base gate T ng fv 0 2 6 T
tp 13 23 base gate F gate T fv 0 2 6 T tq 13 23 F gate T ng fv 0 2 6 T tp 13 23 base gate T ng fv 0 4 6 T tp 20 23
base gate T fv 0 4 6 T tq 20 23 base gate F gate T fv 0 4 6 T tq 20 23 F gate T ng fv 0 4 6 T tp 20 23 base gate T fv
1 4 5 T tq 19 23 base gate T ng fv 1 4 5 T tp 19 23 base gate F gate T fv 1 4 5 T tq 19 23 F gate T ng fv 1 4 5 T tp
19 23 base gate T fv 6 0 1 T tq 9 23 base gate T ng fv 6 0 1 T tp 9 23 base gate F gate T fv 6 0 1 T tq 9 23 F gate T
ng fv 6 0 1 T tp 9 23 base tp 16 23 base gate T ng fv 2 1 6 T tq 8 23 base gate T fv 2 1 6 T tp 8 23 base gate F gate
T fv 2 1 6 T tp 8 23 F gate T ng fv 2 1 6 T tq 8 23 base gate T fv 2 1 4 T tq 10 23 base gate T ng fv 2 1 4 T tp 10 23
base gate F gate T fv 2 1 4 T tq 10 23 F gate T ng fv 2 1 4 T tp 10 23 base gate T ng fv 2 4 6 T tq 8 23 base gate F
gate T fv 2 4 6 T tp 8 23 F gate T ng fv 2 4 6 T tq 8 23 base gate T fv 2 1 4 T tp 19 23 base gate T ng fv 2 1 4 T tq
19 23 base gate F gate T fv 2 1 4 T tp 19 23 F gate T ng fv 2 1 4 T tq 19 23 base tp 14 23 base gate T fv 6 1 3 T tq 9
23 base gate T ng fv 6 1 3 T tp 9 23 base gate F gate T fv 6 1 3 T tq 9 23 F gate T ng fv 6 1 3 T tp 9 23 base tq 23
26 base tp 23 29 base gate T kv 0 0 16 T tq 4 25 base gate T ng kv 0 0 16 T tp 4 25 base gate F gate T kv 0 0 16 T tq
4 25 F gate T ng kv 0 0 16 T tp 4 25 base tq 16 25 base tp 13 26 base tq 3 34 base ng kv 0 18 19 base gate T tp 7 19 T
tq 0 9 base gate T tp 0 9 T tq 7 19 base gate F gate T tp 0 9 T tq 7 19 F gate T tp 7 19 T tq 0 9 base gate T tp 7 9 T
tq 0 19 base gate F gate T tp 0 19 T tq 7 9 F gate T tp 7 9 T tq 0 19 base ng kv 0 9 19 base gate T tp 9 19 T tq 7 8
base gate F gate T tp 7 8 T tq 9 19 F gate T tp 9 19 T tq 7 8 base gate T tp 8 9 T tq 7 19 base gate T tp 7 19 T tq 8
9 base gate F gate T tp 7 19 T tq 8 9 F gate T tp 8 9 T tq 7 19 base kv 0 8 19 base gate T tp 7 18 T tp 9 19 base gate
F gate T tp 7 18 T tp 9 19 F gate T tq 7 18 T tq 9 19 base gate T tq 7 19 T tq 9 18 base gate T tp 7 19 T tp 9 18 base
gate F gate T tp 7 19 T tp 9 18 F gate T tq 7 19 T tq 9 18 base kv 0 8 9 base ng kv 0 8 9 base ng kv 0 7 9 base kv 0 9
13 base ng kv 0 9 16 base ng kv 0 9 10 base kv 0 9 11 base gate T kv 0 12 19 T tq 9 22 base gate T ng kv 0 12 19 T tp
9 22 base gate F gate T kv 0 12 19 T tq 9 22 F gate T ng kv 0 12 19 T tp 9 22 base gate T ng kv 0 9 19 T tp 12 22 base
gate F gate T kv 0 9 19 T tq 12 22 F gate T ng kv 0 9 19 T tp 12 22 base gate T kv 0 9 12 T tq 19 22 base kv 0 9 12
base gate T ng kv 0 9 12 T tp 19 22 base gate F gate T kv 0 9 12 T tq 19 22 F gate T ng kv 0 9 12 T tp 19 22 base ng
kv 0 8 18 base kv 0 8 18 base gate T kv 0 8 18 T tq 2 23 base gate F gate T kv 0 8 18 T tq 2 23 F gate T ng kv 0 8 18
T tp 2 23 base gate T kv 0 2 18 T tq 8 23 base gate T ng kv 0 2 18 T tp 8 23 base gate F gate T kv 0 2 18 T tq 8 23 F
gate T ng kv 0 2 18 T tp 8 23 base gate T ng kv 0 2 8 T tq 18 23 base gate T kv 0 2 8 T tp 18 23 base gate F gate T kv
0 2 8 T tp 18 23 F gate T ng kv 0 2 8 T tq 18 23 base gate T ng kv 0 8 18 T tq 4 23 base gate F gate T kv 0 8 18 T tp
4 23 F gate T ng kv 0 8 18 T tq 4 23 base gate T ng kv 0 4 18 T tq 8 23 base gate T kv 0 4 18 T tp 8 23 base gate F
gate T kv 0 4 18 T tp 8 23 F gate T ng kv 0 4 18 T tq 8 23 base gate T kv 0 4 8 T tq 18 23 base gate T ng kv 0 4 8 T
tp 18 23 base gate F gate T kv 0 4 8 T tq 18 23 F gate T ng kv 0 4 8 T tp 18 23 base gate T ng kv 0 9 19 T tq 7 23
base gate F gate T kv 0 9 19 T tp 7 23 F gate T ng kv 0 9 19 T tq 7 23 base gate T ng kv 0 7 19 T tq 9 23 base gate T
kv 0 7 19 T tp 9 23 base gate F gate T kv 0 7 19 T tp 9 23 F gate T ng kv 0 7 19 T tq 9 23 base gate T kv 0 7 9 T tq
19 23 base gate T ng kv 0 7 9 T tp 19 23 base gate F gate T kv 0 7 9 T tq 19 23 F gate T ng kv 0 7 9 T tp 19 23 base
gate T ng kv 0 11 19 T tq 9 23 base gate T kv 0 11 19 T tp 9 23 base gate F gate T kv 0 11 19 T tp 9 23 F gate T ng kv
0 11 19 T tq 9 23 base gate T ng kv 0 9 19 T tq 11 23 base gate F gate T kv 0 9 19 T tp 11 23 F gate T ng kv 0 9 19 T
tq 11 23 base gate T ng kv 0 9 11 T tq 19 23 base gate T kv 0 9 11 T tp 19 23 base gate F gate T kv 0 9 11 T tp 19 23
F gate T ng kv 0 9 11 T tq 19 23 base gate T ng kv 0 13 19 T tq 9 23 base gate T kv 0 13 19 T tp 9 23 base gate F gate
T kv 0 13 19 T tp 9 23 F gate T ng kv 0 13 19 T tq 9 23 base gate T ng kv 0 9 19 T tq 13 23 base gate F gate T kv 0 9
19 T tp 13 23 F gate T ng kv 0 9 19 T tq 13 23 base gate T ng kv 0 9 13 T tq 19 23 base gate T kv 0 9 13 T tp 19 23
base gate F gate T kv 0 9 13 T tp 19 23 F gate T ng kv 0 9 13 T tq 19 23 base gate T kv 0 16 19 T tq 9 23 base gate T
ng kv 0 16 19 T tp 9 23 base gate F gate T kv 0 16 19 T tq 9 23 F gate T ng kv 0 16 19 T tp 9 23 base gate T ng kv 0 9
19 T tp 16 23 base gate F gate T kv 0 9 19 T tq 16 23 F gate T ng kv 0 9 19 T tp 16 23 base gate T kv 0 9 16 T tq 19
23 base gate T ng kv 0 9 16 T tp 19 23 base gate F gate T kv 0 9 16 T tq 19 23 F gate T ng kv 0 9 16 T tp 19 23 base
kv 0 7 9 base ng kv 0 9 17 base ng kv 0 9 18 base ng kv 0 9 20 base kv 0 9 18 z0 0 9"

/-- Names, chunk 3. -/
noncomputable def namesCore3 : List W := prefix_terms% W V "
rh 0 9 8 F rh 0 9 18 T ka 0 9 5 T ka 0 9 6 T ka 0 9 6 F base gate T tq 0 5 T tq 0 19 base gate T tp 0 5 T tp 0 19 base
gate F gate T tp 0 5 T tp 0 19 F gate T tq 0 5 T tq 0 19 base kv 1 0 19 base gate T tp 0 3 T tp 5 19 base gate F gate
T tp 0 3 T tp 5 19 F gate T tq 0 3 T tq 5 19 base gate T tq 0 19 T tq 3 5 base gate T tp 0 19 T tp 3 5 base gate F
gate T tp 0 19 T tp 3 5 F gate T tq 0 19 T tq 3 5 base kv 1 3 19 base gate T tp 0 5 T tp 5 19 base gate F gate T tp 0
5 T tp 5 19 F gate T tq 0 5 T tq 5 19 base kv 1 5 19 base gate T tp 5 19 T tq 0 16 base gate F gate T tp 0 16 T tq 5
19 F gate T tp 5 19 T tq 0 16 base gate T tp 5 16 T tq 0 19 base gate T tp 0 19 T tq 5 16 base gate F gate T tp 0 19 T
tq 5 16 F gate T tp 5 16 T tq 0 19 base ng kv 1 16 19 z0 1 19 ka 1 19 0 T base gate T tp 0 13 T tp 14 20 base gate F
gate T tp 0 13 T tp 14 20 F gate T tq 0 13 T tq 14 20 base gate T tp 14 20 T tq 0 13 base gate T tp 0 13 T tq 14 20
base gate F gate T tp 0 13 T tq 14 20 F gate T tp 14 20 T tq 0 13 base gate T tq 0 14 T tq 13 20 base gate T tp 0 14 T
tp 13 20 base gate F gate T tp 0 14 T tp 13 20 F gate T tq 0 14 T tq 13 20 base kv 6 0 20 base ng kv 6 0 20 base gate
T ng kv 6 5 20 T tq 0 20 base ng kv 6 5 20 base gate T kv 6 5 20 T tp 0 20 base kv 6 5 20 base gate F gate T kv 6 5 20
T tp 0 20 F gate T ng kv 6 5 20 T tq 0 20 base gate T ng kv 6 0 20 T tq 5 20 base gate F gate T kv 6 0 20 T tp 5 20 F
gate T ng kv 6 0 20 T tq 5 20 base kv 6 0 5 base kv 6 10 20 base gate T kv 6 5 20 T tq 1 20 base gate T ng kv 6 5 20 T
tp 1 20 base gate F gate T kv 6 5 20 T tq 1 20 F gate T ng kv 6 5 20 T tp 1 20 base gate T kv 6 1 20 T tq 5 20 base kv
6 1 20 base gate F gate T kv 6 1 20 T tq 5 20 F gate T ng kv 6 1 20 T tp 5 20 base ng kv 6 1 5 base kv 6 6 20 base
gate T kv 6 10 20 T tq 5 20 base gate F gate T kv 6 10 20 T tq 5 20 F gate T ng kv 6 10 20 T tp 5 20 base gate T kv 6
5 20 T tq 10 20 base gate T ng kv 6 5 20 T tp 10 20 base gate F gate T kv 6 5 20 T tq 10 20 F gate T ng kv 6 5 20 T tp
10 20 base kv 6 5 10 base ng kv 6 11 20 base gate T ng kv 6 13 20 T tq 5 20 base ng kv 6 13 20 base gate F gate T kv 6
13 20 T tp 5 20 F gate T ng kv 6 13 20 T tq 5 20 base gate T ng kv 6 5 20 T tq 13 20 base gate T kv 6 5 20 T tp 13 20
base gate F gate T kv 6 5 20 T tp 13 20 F gate T ng kv 6 5 20 T tq 13 20 base ng kv 6 5 13 base gate T ng kv 6 14 20 T
tq 5 20 base ng kv 6 14 20 base gate F gate T kv 6 14 20 T tp 5 20 F gate T ng kv 6 14 20 T tq 5 20 base gate T ng kv
6 5 20 T tq 14 20 base gate T kv 6 5 20 T tp 14 20 base gate F gate T kv 6 5 20 T tp 14 20 F gate T ng kv 6 5 20 T tq
14 20 base ng kv 6 5 14 base gate T kv 6 16 20 T tq 5 20 base kv 6 16 20 base gate F gate T kv 6 16 20 T tq 5 20 F
gate T ng kv 6 16 20 T tp 5 20 base gate T kv 6 5 20 T tq 16 20 base gate T ng kv 6 5 20 T tp 16 20 base gate F gate T
kv 6 5 20 T tq 16 20 F gate T ng kv 6 5 20 T tp 16 20 base kv 6 5 16 base gate T ng kv 6 1 20 T tp 0 23 base gate T kv
6 1 20 T tq 0 23 base gate F gate T kv 6 1 20 T tq 0 23 F gate T ng kv 6 1 20 T tp 0 23 base gate T ng kv 6 1 20 T tq
0 23 base ng kv 6 1 20 base gate F gate T kv 6 1 20 T tp 0 23 F gate T ng kv 6 1 20 T tq 0 23 base gate T ng kv 6 0 20
T tp 1 23 base gate F gate T kv 6 0 20 T tq 1 23 F gate T ng kv 6 0 20 T tp 1 23 base gate T kv 6 0 20 T tp 1 23 base
gate T ng kv 6 0 20 T tq 1 23 base gate F gate T kv 6 0 20 T tp 1 23 F gate T ng kv 6 0 20 T tq 1 23 base gate T ng kv
6 0 1 T tp 20 23 base gate T kv 6 0 1 T tq 20 23 base gate F gate T kv 6 0 1 T tq 20 23 F gate T ng kv 6 0 1 T tp 20
23 base gate T kv 6 11 20 T tp 0 23 base gate T ng kv 6 11 20 T tq 0 23 base gate F gate T kv 6 11 20 T tp 0 23 F gate
T ng kv 6 11 20 T tq 0 23 base gate T ng kv 6 0 20 T tq 11 23 base gate F gate T kv 6 0 20 T tp 11 23 F gate T ng kv 6
0 20 T tq 11 23 base gate T kv 6 0 11 T tp 20 23 base gate T ng kv 6 0 11 T tq 20 23 base gate F gate T kv 6 0 11 T tp
20 23 F gate T ng kv 6 0 11 T tq 20 23 base gate T kv 6 13 20 T tp 0 23 base gate T ng kv 6 13 20 T tq 0 23 base gate
F gate T kv 6 13 20 T tp 0 23 F gate T ng kv 6 13 20 T tq 0 23 base gate T ng kv 6 0 20 T tq 13 23 base gate F gate T
kv 6 0 20 T tp 13 23 F gate T ng kv 6 0 20 T tq 13 23 base gate T kv 6 0 13 T tp 20 23 base gate T ng kv 6 0 13 T tq
20 23 base gate F gate T kv 6 0 13 T tp 20 23 F gate T ng kv 6 0 13 T tq 20 23 base gate T ng kv 6 16 20 T tp 0 23
base gate T kv 6 16 20 T tq 0 23 base gate F gate T kv 6 16 20 T tq 0 23 F gate T ng kv 6 16 20 T tp 0 23 base gate T
ng kv 6 0 20 T tp 16 23 base gate F gate T kv 6 0 20 T tq 16 23 F gate T ng kv 6 0 20 T tp 16 23 base gate T ng kv 6 0
16 T tp 20 23 base gate T kv 6 0 16 T tq 20 23 base gate F gate T kv 6 0 16 T tq 20 23 F gate T ng kv 6 0 16 T tp 20
23 base gate T kv 6 4 5 T tq 2 23 base kv 6 4 5 base gate F gate T kv 6 4 5 T tq 2 23 F gate T ng kv 6 4 5 T tp 2 23
base gate T ng kv 6 2 5 T tp 4 23 base gate T kv 6 2 5 T tq 4 23 base gate F gate T kv 6 2 5 T tq 4 23 F gate T ng kv
6 2 5 T tp 4 23 base gate T kv 6 2 4 T tp 5 23 base gate T ng kv 6 2 4 T tq 5 23 base gate F gate T kv 6 2 4 T tp 5 23
F gate T ng kv 6 2 4 T tq 5 23 base gate T ng kv 6 10 20 T tp 5 23 base gate T kv 6 10 20 T tq 5 23 base gate F gate T
kv 6 10 20 T tq 5 23 F gate T ng kv 6 10 20 T tp 5 23 base gate T ng kv 6 5 20 T tp 10 23 base gate F gate T kv 6 5 20
T tq 10 23 F gate T ng kv 6 5 20 T tp 10 23 base gate T ng kv 6 5 10 T tp 20 23 base gate T kv 6 5 10 T tq 20 23 base
gate F gate T kv 6 5 10 T tq 20 23 F gate T ng kv 6 5 10 T tp 20 23 base gate T ng kv 6 14 20 T tp 0 26 base gate T kv
6 14 20 T tq 0 26 base gate F gate T kv 6 14 20 T tq 0 26 F gate T ng kv 6 14 20 T tp 0 26 base gate T ng kv 6 0 20 T
tp 14 26 base gate F gate T kv 6 0 20 T tq 14 26 F gate T ng kv 6 0 20 T tp 14 26 base gate T ng kv 6 0 14 T tp 20 26
base gate T kv 6 0 14 T tq 20 26 base gate F gate T kv 6 0 14 T tq 20 26 F gate T ng kv 6 0 14 T tp 20 26 z0 6 5 ka 6
5 0 F ka 6 5 1 T z0 6 20 ka 6 20 0 T base gate F tp 5 23 F tq 5 23 base gate F kv 0 8 9 F ng kv 0 8 9 wgate T base
gate F kv 0 8 9 F ng kv 0 8 9 T rh 0 9 8 F base gate F kv 0 9 18 F ng kv 0 9 18 wgate T base gate F kv 0 9 18 F ng kv
0 9 18 T rh 0 9 18 T base gate F tp 9 22 F tq 9 22 wgate T base gate F tp 9 22 F tq 9 22 T ka 0 9 5 T base gate F tp 9
23 F tq 9 23 wgate T base gate F tp 9 23 F tq 9 23 T ka 0 9 6 F wgate F base ng kv 0 7 9 F wgate T base gate F kv 0 7
9 F ng kv 0 7 9 T rh 0 9 7 T wgate F base kv 0 8 9 F wgate T base gate F kv 0 8 9 F ng kv 0 8 9 T rh 0 9 8 F wgate F
base ng kv 0 9 10 F wgate T base gate F kv 0 9 10 F ng kv 0 9 10 T rh 0 9 10 F wgate F base kv 0 9 11 F wgate T base
gate F kv 0 9 11 F ng kv 0 9 11 T rh 0 9 11 T wgate F base kv 0 9 12 F wgate T base gate F kv 0 9 12 F ng kv 0 9 12 T
rh 0 9 12 T wgate F base kv 0 9 13 F wgate T base gate F kv 0 9 13 F ng kv 0 9 13 T rh 0 9 13 T wgate F base ng kv 0 9
16 F wgate T base gate F kv 0 9 16 F ng kv 0 9 16 T rh 0 9 16 F wgate F base ng kv 0 9 17 F wgate T base gate F kv 0 9
17 F ng kv 0 9 17 T rh 0 9 17 F wgate F base kv 0 9 18 F wgate T base gate F kv 0 9 18 F ng kv 0 9 18 T rh 0 9 18 T
wgate F base ng kv 0 9 19 F wgate T base gate F kv 0 9 19 F ng kv 0 9 19 T rh 0 9 19 F wgate F base ng kv 0 9 20 F
wgate T base gate F kv 0 9 20 F ng kv 0 9 20 T rh 0 9 20 F wgate F base tq 0 9 F wgate T base gate F tp 0 9 F tq 0 9 T
ka 0 9 1 T wgate F base tp 4 9 F wgate T base gate F tp 4 9 F tq 4 9 T ka 0 9 2 T wgate F base tq 9 21 F wgate T base
gate F tp 9 21 F tq 9 21 T ka 0 9 3 T wgate F base tp 7 9 F wgate T base gate F tp 7 9 F tq 7 9 T ka 0 9 4 F wgate F
base tq 9 22 F wgate T base gate F tp 9 22 F tq 9 22 T ka 0 9 5 T wgate F base tp 9 22 F wgate T base gate F tp 9 22 F
tq 9 22 T ka 0 9 5 F wgate F base tp 9 23 F wgate T base gate F tp 9 23 F tq 9 23 T ka 0 9 6 F wgate F base tp 9 16 F
wgate T base gate F tp 9 16 F tq 9 16 T ka 0 9 7 F base gate F tp 0 19 F tq 0 19 base gate F tp 20 23 F tq 20 23 base
gate F tp 5 26 F tq 5 26 wgate T base gate F tp 0 19 F tq 0 19 T ka 1 19 0 T wgate F base kv 1 3 19 F wgate T base
gate F kv 1 3 19 F ng kv 1 3 19 T rh 1 19 3 F wgate F base kv 1 5 19 F wgate T base gate F kv 1 5 19 F ng kv 1 5 19 T
rh 1 19 5 F wgate F base ng kv 1 16 19 F wgate T base gate F kv 1 16 19 F ng kv 1 16 19 T rh 1 19 16 T wgate F base tp
0 19 F wgate T base gate F tp 0 19 F tq 0 19 T ka 1 19 0 T wgate F base tp 19 24 F wgate T base gate F tp 19 24 F tq
19 24 T ka 1 19 2 F wgate F base tp 5 19 F wgate T base gate F tp 5 19 F tq 5 19 T ka 1 19 3 F wgate F base tq 19 25 F
wgate T base gate F tp 19 25 F tq 19 25 T ka 1 19 4 T wgate F base tp 10 19 F wgate T base gate F tp 10 19 F tq 10 19
T ka 1 19 5 T wgate F base tp 19 26 F wgate T base gate F tp 19 26 F tq 19 26 T ka 1 19 6 F wgate T base gate F tp 5
23 F tq 5 23 T ka 6 5 0 F wgate T base gate F tp 5 26 F tq 5 26 T ka 6 5 1 T wgate F base kv 6 0 5 F wgate T base gate
F kv 6 0 5 F ng kv 6 0 5 T rh 6 5 0 F wgate F base ng kv 6 1 5 F wgate T base gate F kv 6 1 5 F ng kv 6 1 5 T rh 6 5 1
T wgate F base kv 6 5 10 F wgate T base gate F kv 6 5 10 F ng kv 6 5 10 T rh 6 5 10 T wgate F base ng kv 6 5 13 F
wgate T base gate F kv 6 5 13 F ng kv 6 5 13 T rh 6 5 13 F wgate F base ng kv 6 5 14 F wgate T base gate F kv 6 5 14 F
ng kv 6 5 14 T rh 6 5 14 F wgate F base kv 6 5 16 F wgate T base gate F kv 6 5 16 F ng kv 6 5 16 T rh 6 5 16 T wgate F
base tq 5 23 F wgate T base gate F tp 5 23 F tq 5 23 T ka 6 5 0 F wgate F base tp 5 26 F wgate T base gate F tp 5 26 F
tq 5 26 T ka 6 5 1 T"

/-- Names, chunk 4. -/
noncomputable def namesCore4 : List W := prefix_terms% W V "
wgate F base tp 5 13 F wgate T base gate F tp 5 13 F tq 5 13 T ka 6 5 2 F wgate F base tq 5 14 F wgate T base gate F
tp 5 14 F tq 5 14 T ka 6 5 3 F wgate F base tp 5 34 F wgate T base gate F tp 5 34 F tq 5 34 T ka 6 5 4 T wgate F base
tq 5 19 F wgate T base gate F tp 5 19 F tq 5 19 T ka 6 5 5 T wgate F base tp 5 18 F wgate T base gate F tp 5 18 F tq 5
18 T ka 6 5 7 T wgate T base gate F tp 20 23 F tq 20 23 T ka 6 20 0 T wgate F base kv 6 6 20 F wgate T base gate F kv
6 6 20 F ng kv 6 6 20 T rh 6 20 6 F wgate F base kv 6 10 20 F wgate T base gate F kv 6 10 20 F ng kv 6 10 20 T rh 6 20
10 F wgate F base ng kv 6 11 20 F wgate T base gate F kv 6 11 20 F ng kv 6 11 20 T rh 6 20 11 T wgate F base ng kv 6
13 20 F wgate T base gate F kv 6 13 20 F ng kv 6 13 20 T rh 6 20 13 T wgate F base kv 6 16 20 F wgate T base gate F kv
6 16 20 F ng kv 6 16 20 T rh 6 20 16 F wgate F base tp 20 23 F wgate T base gate F tp 20 23 F tq 20 23 T ka 6 20 0 T
wgate F base tp 20 26 F wgate T base gate F tp 20 26 F tq 20 26 T ka 6 20 1 T wgate F base tq 13 20 F wgate T base
gate F tp 13 20 F tq 13 20 T ka 6 20 2 T wgate F base tp 14 20 F wgate T base gate F tp 14 20 F tq 14 20 T ka 6 20 3 T
wgate F base tq 20 34 F wgate T base gate F tp 20 34 F tq 20 34 T ka 6 20 4 F wgate F base tp 19 20 F wgate T base
gate F tp 19 20 F tq 19 20 T ka 6 20 5 F wgate F base tq 18 20 F wgate T base gate F tp 18 20 F tq 18 20 T ka 6 20 7 F
base yv 0 0 2 5 6 base yv 0 5 6 0 2 base fail 0 [ 0 5 2 6 ] base tpv 0 3 0 base yv 0 1 5 3 4 base yv 0 3 4 1 5 base yv
0 1 5 3 6 base yv 0 3 6 1 5 base yv 0 1 4 3 6 base yv 0 3 6 1 4 base yv 0 1 4 5 6 base yv 0 5 6 1 4 base yv 0 3 4 5 6
base yv 0 5 6 3 4 base fail 0 [ 1 3 5 4 6 ] base yv 0 0 6 1 4 base yv 0 1 4 0 6 base yv 0 0 6 1 5 base yv 0 1 5 0 6
base yv 0 0 4 1 5 base yv 0 1 5 0 4 base yv 0 0 4 6 5 base yv 0 6 5 0 4 base yv 0 1 4 6 5 base yv 0 6 5 1 4 base fail
0 [ 0 1 6 4 5 ] base yv 0 0 4 5 6 base yv 0 5 6 0 4 base fail 0 [ 0 5 4 6 ] base yv 0 1 4 3 6 base yv 0 3 6 1 4 base
fail 0 [ 1 3 4 6 ] base yv 0 0 3 1 4 base yv 0 1 4 0 3 base yv 0 0 3 1 6 base yv 0 1 6 0 3 base yv 0 0 4 1 6 base yv 0
1 6 0 4 base yv 0 0 4 3 6 base yv 0 3 6 0 4 base yv 0 1 4 3 6 base yv 0 3 6 1 4 base fail 0 [ 0 1 3 4 6 ] base yv 0 0
3 5 4 base yv 0 5 4 0 3 base yv 0 0 3 5 6 base yv 0 5 6 0 3 base yv 0 0 4 5 6 base yv 0 5 6 0 4 base yv 0 0 4 3 6 base
yv 0 3 6 0 4 base yv 0 5 4 3 6 base yv 0 3 6 5 4 base fail 0 [ 0 5 3 4 6 ] base tpv 0 131 2 base tpv 0 131 128 base yv
4 0 6 1 2 base yv 4 1 2 0 6 base fail 4 [ 0 1 6 2 ] base tpv 4 5 0 base yv 5 0 3 1 5 base yv 5 1 5 0 3 base yv 5 0 3 1
2 base yv 5 1 2 0 3 base yv 5 0 5 1 2 base yv 5 1 2 0 5 base yv 5 0 5 3 2 base yv 5 3 2 0 5 base yv 5 1 5 3 2 base yv
5 3 2 1 5 base fail 5 [ 0 1 3 5 2 ] base tpv 5 10 0 base yv 7 0 3 1 4 base yv 7 1 4 0 3 base yv 7 0 3 1 6 base yv 7 1
6 0 3 base yv 7 0 4 1 6 base yv 7 1 6 0 4 base yv 7 0 4 3 6 base yv 7 3 6 0 4 base yv 7 1 4 3 6 base yv 7 3 6 1 4 base
fail 7 [ 0 1 3 4 6 ] base yv 7 0 4 1 6 base yv 7 1 6 0 4 base fail 7 [ 0 1 4 6 ] base tpv 7 17 0 base tpv 7 25 16 base
yv 7 0 4 1 6 base yv 7 1 6 0 4 base yv 7 0 4 1 2 base yv 7 1 2 0 4 base yv 7 0 6 1 2 base yv 7 1 2 0 6 base yv 7 0 6 4
2 base yv 7 4 2 0 6 base yv 7 1 6 4 2 base yv 7 4 2 1 6 base fail 7 [ 0 1 4 6 2 ] base tpv 7 25 8 base yv 8 2 3 5 4
base yv 8 5 4 2 3 base yv 8 2 3 5 6 base yv 8 5 6 2 3 base yv 8 2 4 5 6 base yv 8 5 6 2 4 base yv 8 2 4 3 6 base yv 8
3 6 2 4 base yv 8 5 4 3 6 base yv 8 3 6 5 4 base fail 8 [ 2 5 3 4 6 ] base tpv 8 48 0 base yv 10 0 4 5 6 base yv 10 5
6 0 4 base fail 10 [ 0 5 4 6 ] base tpv 10 34 0 base tpv 13 68 0 base yv 13 0 4 1 6 base yv 13 1 6 0 4 base yv 13 0 4
1 2 base yv 13 1 2 0 4 base yv 13 0 6 1 2 base yv 13 1 2 0 6 base yv 13 0 6 4 2 base yv 13 4 2 0 6 base yv 13 1 6 4 2
base yv 13 4 2 1 6 base fail 13 [ 0 1 4 6 2 ] base yv 14 0 2 5 6 base yv 14 5 6 0 2 base fail 14 [ 0 5 2 6 ] base tpv
14 72 0 base tpv 14 73 8 base tpv 14 73 0 base yv 18 1 4 3 6 base yv 18 3 6 1 4 base fail 18 [ 1 3 4 6 ] base tpv 18
192 0 base yv 19 1 5 3 4 base yv 19 3 4 1 5 base fail 19 [ 1 3 5 4 ] base tpv 19 96 0 base yv 19 0 4 1 5 base yv 19 1
5 0 4 base fail 19 [ 0 1 4 5 ] base yv 19 0 4 1 6 base yv 19 1 6 0 4 base yv 19 0 4 1 2 base yv 19 1 2 0 4 base yv 19
0 6 1 2 base yv 19 1 2 0 6 base yv 19 0 6 4 2 base yv 19 4 2 0 6 base yv 19 1 6 4 2 base yv 19 4 2 1 6 base fail 19 [
0 1 4 6 2 ] base yv 19 0 4 1 5 base yv 19 1 5 0 4 base yv 19 0 4 1 2 base yv 19 1 2 0 4 base yv 19 0 5 1 2 base yv 19
1 2 0 5 base yv 19 0 5 4 2 base yv 19 4 2 0 5 base yv 19 1 5 4 2 base yv 19 4 2 1 5 base fail 19 [ 0 1 4 5 2 ] base
tpv 19 100 32 base tpv 19 100 96 base tpv 19 96 64 base yv 20 0 3 1 4 base yv 20 1 4 0 3 base yv 20 0 3 1 6 base yv 20
1 6 0 3 base yv 20 0 3 1 2 base yv 20 1 2 0 3 base yv 20 0 4 1 6 base yv 20 1 6 0 4 base yv 20 0 4 1 2 base yv 20 1 2
0 4 base yv 20 0 6 1 2 base yv 20 1 2 0 6"

/-- Names, chunk 5. -/
noncomputable def namesCore5 : List W := prefix_terms% W V "
base yv 20 0 4 3 6 base yv 20 3 6 0 4 base yv 20 0 4 3 2 base yv 20 3 2 0 4 base yv 20 0 6 3 2 base yv 20 3 2 0 6 base
yv 20 0 6 4 2 base yv 20 4 2 0 6 base yv 20 1 4 3 6 base yv 20 3 6 1 4 base yv 20 1 4 3 2 base yv 20 3 2 1 4 base yv
20 1 6 3 2 base yv 20 3 2 1 6 base yv 20 1 6 4 2 base yv 20 4 2 1 6 base yv 20 3 6 4 2 base yv 20 4 2 3 6 base fail 20
[ 0 1 3 4 6 2 ] base ng fv 4 5 6 base yv 20 0 4 1 6 base yv 20 1 6 0 4 base yv 20 0 4 1 2 base yv 20 1 2 0 4 base yv
20 0 6 1 2 base yv 20 1 2 0 6 base yv 20 0 6 4 2 base yv 20 4 2 0 6 base yv 20 1 6 4 2 base yv 20 4 2 1 6 base fail 20
[ 0 1 4 6 2 ] base fv 4 5 6 base tpv 20 80 0 base yv 21 0 3 1 4 base yv 21 1 4 0 3 base yv 21 0 3 1 6 base yv 21 1 6 0
3 base yv 21 0 4 1 6 base yv 21 1 6 0 4 base yv 21 0 4 3 6 base yv 21 3 6 0 4 base yv 21 1 4 3 6 base yv 21 3 6 1 4
base fail 21 [ 0 1 3 4 6 ] base tpv 21 9 0 base tpv 21 25 16 base yv 21 0 4 5 6 base yv 21 5 6 0 4 base fail 21 [ 0 5
4 6 ] base tpv 21 137 8 base tpv 21 9 8 base tpv 22 33 0 base yv 22 1 5 3 4 base yv 22 3 4 1 5 base fail 22 [ 1 3 5 4
] base yv 22 0 4 1 5 base yv 22 1 5 0 4 base fail 22 [ 0 1 4 5 ] base tpv 22 161 128 base tpv 22 161 32 base tpv 22 33
32 base yv 23 0 4 1 5 base yv 23 1 5 0 4 base fail 23 [ 0 1 4 5 ] base yv 23 1 5 3 4 base yv 23 3 4 1 5 base fail 23 [
1 3 5 4 ] base tpv 23 65 64 base tpv 23 65 0 base yv 23 2 3 5 4 base yv 23 5 4 2 3 base yv 23 2 3 5 6 base yv 23 5 6 2
3 base yv 23 2 4 5 6 base yv 23 5 6 2 4 base yv 23 2 4 3 6 base yv 23 3 6 2 4 base yv 23 5 4 3 6 base yv 23 3 6 5 4
base fail 23 [ 2 5 3 4 6 ] base tpv 23 81 64 base tpv 23 81 16 base yv 23 0 3 1 5 base yv 23 1 5 0 3 base yv 23 0 3 1
2 base yv 23 1 2 0 3 base yv 23 0 5 1 2 base yv 23 1 2 0 5 base yv 23 0 5 3 2 base yv 23 3 2 0 5 base yv 23 1 5 3 2
base yv 23 3 2 1 5 base fail 23 [ 0 1 3 5 2 ] base yv 23 0 2 5 6 base yv 23 5 6 0 2 base fail 23 [ 0 5 2 6 ] base yv
23 0 4 5 6 base yv 23 5 6 0 4 base fail 23 [ 0 5 4 6 ] base yv 23 1 5 3 2 base yv 23 3 2 1 5 base yv 23 1 5 3 6 base
yv 23 3 6 1 5 base yv 23 1 2 3 6 base yv 23 3 6 1 2 base yv 23 1 2 5 6 base yv 23 5 6 1 2 base yv 23 3 2 5 6 base yv
23 5 6 3 2 base fail 23 [ 1 3 5 2 6 ] base yv 23 0 6 1 4 base yv 23 1 4 0 6 base yv 23 0 6 1 5 base yv 23 1 5 0 6 base
yv 23 0 4 1 5 base yv 23 1 5 0 4 base yv 23 0 4 6 5 base yv 23 6 5 0 4 base yv 23 1 4 6 5 base yv 23 6 5 1 4 base fail
23 [ 0 1 6 4 5 ] base tpv 23 97 96 base tpv 23 73 72 base tpv 23 67 64 base yv 25 0 3 1 5 base yv 25 1 5 0 3 base fail
25 [ 0 1 3 5 ] base yv 25 0 3 1 5 base yv 25 1 5 0 3 base yv 25 0 3 1 2 base yv 25 1 2 0 3 base yv 25 0 5 1 2 base yv
25 1 2 0 5 base yv 25 0 5 3 2 base yv 25 3 2 0 5 base yv 25 1 5 3 2 base yv 25 3 2 1 5 base fail 25 [ 0 1 3 5 2 ] base
tpv 25 18 0 base yv 25 0 4 1 5 base yv 25 1 5 0 4 base fail 25 [ 0 1 4 5 ] base tpv 25 146 144 base tpv 25 18 16 base
yv 26 0 4 5 6 base yv 26 5 6 0 4 base fail 26 [ 0 5 4 6 ] base yv 26 0 2 5 6 base yv 26 5 6 0 2 base fail 26 [ 0 5 2 6
] base tpv 26 66 0 base tpv 26 70 68 base tpv 26 70 4 base tpv 26 66 64 base yv 34 0 4 1 6 base yv 34 1 6 0 4 base yv
34 0 4 1 2 base yv 34 1 2 0 4 base yv 34 0 6 1 2 base yv 34 1 2 0 6 base yv 34 0 6 4 2 base yv 34 4 2 0 6 base yv 34 1
6 4 2 base yv 34 4 2 1 6 base fail 34 [ 0 1 4 6 2 ] base tpv 34 80 0 base yv 34 0 4 1 5 base yv 34 1 5 0 4 base fail
34 [ 0 1 4 5 ] base tpv 34 84 16 base tpv 34 80 64 base yv 34 0 4 1 6 base yv 34 1 6 0 4 base fail 34 [ 0 1 4 6 ] base
tpv 34 88 80 ty 0 9 1 1 5 3 2 ty 0 9 1 3 2 1 5 ty 0 9 1 1 5 3 6 ty 0 9 1 3 6 1 5 ty 0 9 1 1 2 3 6 ty 0 9 1 3 6 1 2 ty
0 9 1 1 2 5 6 ty 0 9 1 3 2 5 6 ty 0 9 1 5 6 3 2 tfail 0 9 1 [ 1 3 5 2 6 ] ty 0 9 1 1 5 3 2 ty 0 9 1 3 2 1 5 ty 0 9 1 1
5 3 6 ty 0 9 1 3 6 1 5 ty 0 9 1 1 5 3 4 ty 0 9 1 3 4 1 5 ty 0 9 1 1 2 3 6 ty 0 9 1 3 6 1 2 ty 0 9 1 1 2 3 4 ty 0 9 1 3
4 1 2 ty 0 9 1 1 6 3 4 ty 0 9 1 3 4 1 6 ty 0 9 1 1 2 5 6 ty 0 9 1 1 2 5 4 ty 0 9 1 1 6 5 4"

/-- Names, chunk 6. -/
noncomputable def namesCore6 : List W := prefix_terms% W V "
ty 0 9 1 1 6 2 4 ty 0 9 1 2 4 1 6 ty 0 9 1 3 2 5 6 ty 0 9 1 5 6 3 2 ty 0 9 1 3 2 5 4 ty 0 9 1 5 4 3 2 ty 0 9 1 3 6 5 4
ty 0 9 1 5 4 3 6 ty 0 9 1 3 6 2 4 ty 0 9 1 2 4 3 6 ty 0 9 1 5 6 2 4 ty 0 9 1 2 4 5 6 tfail 0 9 1 [ 1 3 5 2 6 4 ] ty 1
19 1 0 3 5 4 ty 1 19 1 5 4 0 3 ty 1 19 1 0 3 5 6 ty 1 19 1 5 6 0 3 ty 1 19 1 0 4 5 6 ty 1 19 1 0 4 3 6 ty 1 19 1 5 4 3
6 tfail 1 19 1 [ 0 5 3 4 6 ] wgate F base tp 19 27 F wgate T base gate F tp 19 27 F tq 19 27 T ka 1 19 7 F ty 1 19 1 0
4 5 6 tfail 1 19 1 [ 0 5 4 6 ] wgate F base tq 19 27 F wgate T base gate F tp 19 27 F tq 19 27 T ka 1 19 7 T ty 6 5 1
0 3 1 5 ty 6 5 1 1 5 0 3 ty 6 5 1 0 3 1 2 ty 6 5 1 1 2 0 3 ty 6 5 1 0 3 1 6 ty 6 5 1 0 5 1 2 ty 6 5 1 1 2 0 5 ty 6 5 1
0 5 1 6 ty 6 5 1 0 2 1 6 ty 6 5 1 0 5 3 2 ty 6 5 1 3 2 0 5 ty 6 5 1 0 5 3 6 ty 6 5 1 0 2 3 6 ty 6 5 1 0 2 5 6 ty 6 5 1
1 5 3 2 ty 6 5 1 3 2 1 5 ty 6 5 1 1 5 3 6 ty 6 5 1 3 6 1 5 ty 6 5 1 1 2 3 6 ty 6 5 1 3 6 1 2 ty 6 5 1 1 2 5 6 ty 6 5 1
5 6 1 2 ty 6 5 1 3 2 5 6 ty 6 5 1 5 6 3 2 tfail 6 5 1 [ 0 1 3 5 2 6 ] ty 6 20 1 1 5 3 2 ty 6 20 1 3 2 1 5 ty 6 20 1 1
5 3 6 ty 6 20 1 1 2 3 6 ty 6 20 1 3 6 1 2 ty 6 20 1 1 2 5 6 ty 6 20 1 5 6 1 2 ty 6 20 1 3 2 5 6 ty 6 20 1 5 6 3 2
tfail 6 20 1 [ 1 3 5 2 6 ]"

/-- The name chunks of the core. -/
noncomputable def chunksCore : List (List W) := [namesCore0, namesCore1, namesCore2, namesCore3, namesCore4, namesCore5, namesCore6]

/-- Rows, chunk 0. -/
noncomputable def rowsCore0 : List Nat := nats% "
0x5000300000016 0x4000700040000001000000007000000060019 0x2000900040000001000000007000000060019
0x6000500040000001000000007000000060019 0xd000b00000016 0xa001100020001000700040002000000060019 0x15001300000016
0x14001700040013000d0002000600050019 0xe001900040000000700040004000000060019 0x2001f00010000000700020001000000060009
0x4001d00010000000700020001000000060009 0x18000d00050000000400020001000000060009
0xc001900050000000400020001000000060009 0x14001b00050002000600050002000000060009
0x1a001500050002000600050002000000060009 0x24002300060002000700060003000100060009 0x29002700000016 0x2d002b00000016
0x31002f00000016 0x35003300000016 0x36002a000b00040001000400020001000000060009 0x43004100000016 0x47004500000016
0xc004b00030001000500020001000000060009 0x4f004d00000016 0x1720174017600000015
0x16a00d60146000500040003000000000005000e 0x147004d017800000015 0x179017b00000015
0xe20150017a001300120003000000000005000e 0xe2017100d6001300050004000000000005000e
0xda016201420053000800070005000000000005000e 0x144013e0181000a00090006000000000005000e 0x160018300000015
0x50018500000015 0x1820184018600000015 0x90018900000015 0xdc018b00000015 0x188018a018c00000015 0xdf0055018e00000015
0x18f019100000015 0x142019300000015 0x56019500000015 0x1920194019600000015 0x144019900000015 0x26019b00000015
0x198019a019c00000015 0x19d00da0197015f000a00080005000100000005000e 0xd401a300000015 0x5001a500000015
0x29e02a002a200000015 0x2a602a500000015 0x3402a900000015 0x2a402a802aa00000015 0x4202ad00000015 0x29802af00000015
0x2ac02ae02b000000015 0x2b402b300000015 0x3402b700000015 0x2b202b602b800000015 0x2bd003302ba00000015 0x2bb02bf00000015
0x3402c100000015 0x2c402c300000015 0x2c002c202c600000015 0x2b5001502ca00000015 0x2cb02cd00000015 0x2602cf00000015
0x26c02d100000015 0x2ce02d002d200000015 0x2d602d500000015 0x2602d900000015 0x2d402d802da00000015
0x29802dc02cc00130012000d000100080005000e 0x6802df00000015 0x3160128013503e7001000090000001700160006000f
0x102011c00eb00060001000000170004000d 0x10000ea011d00060001000000170004000d 0x11e00ea010300060001000000170004000d
0x11c00e8010100060001000000170004000d 0x21203a203a100050004000000170004000d 0x1020390021500060005000000170004000d
0x1000214039100060005000000170004000d 0x1020212038f00060005000000170004000d 0x11e03a403a900060002000100170004000d
0x11603aa010f00040003000100170004000d 0x3ac010c011d00060003000100170004000d 0x118011603a100050004000100170004000d
0x3500116011b00050004000100170004000d 0x3a00114011900050004000100170004000d 0x11e012c011700060004000100170004000d
0x11c0116012d00060004000100170004000d 0x12c0114011d00060004000100170004000d 0x3ae03a6034700050003000200170004000d
0x21203b000eb000400020001000000170005000e 0x102021403b200eb000500040001000000170005000e
0x102021400e803b5000500040001000000170005000e 0x34603b700000015 0x4203b900000015 0x3b603b803ba00000015
0x118049900000015 0x4960498049a00000015 0x40b03cf049c00000015 0x49d049f00000015 0x12e04a100000015 0x42a04a300000015
0x4a004a204a400000015 0x4a5049b049e002e000000130010000900060001000000080021 0x44204250005000400010008000000050022
0x44404230005000400010008000000050022 0x4a804a6042d0006000300010009000000050022
0x42c0424040b0006000400010009000000050022 0x4ac04aa040b0006000500040009000000050022
0x44404af0005000400010012000000050022 0x44204ab0005000400010012000000050022 0x40b04b10013000000090000000000050024
0x4b20417040b0422042403e700010013000800090000000100070024 0x4b403ff040b04aa04ae000100010013001200090000000100070024
0x4b6036f040b03140316002c03e703e70013000500090000000200080024 0x4bb04b9000600090000000400040024
0x4b8010f04a7011a0118002e03e703e70007000600090000000200080024
0x4ba012d040b011a0118002e000103e70013000600090000000200080024 0xe204bd00000015 0xe004bf00000015 0x4bc04be04c000000015
0x1c405c500000015 0x5c205c405c600000015 0x4f9012505c800000015 0x5c905cb00000015 0x13005cd00000015 0x13205cf00000015
0x5cc05ce05d000000015 0x5d105c705ca003500000014000e000000010001000600080021 0x5a205010006000500000005000600050022
0x55c051a04f90002000100000014000600050022 0x4fc050a04f90006000100000014000600050022
0x53705d3000d000000050006000000050024 0x5d40347053701000102002f000103e7000d000000050006000200080024
0x5d603fb0537025c025a003503e703e7000d000100050006000200080024 0x4f905d900140006000000030024
0x5da00eb04f90390038e002f000100010000000000140006000200080024 0x100010205dc00000015 0x422042405de00000015
0x5df04b305e000000015 0x4ae04aa05e200000015 0x5e304b505e400000015 0x316031405e600000015 0x5e704b705e800000015
0x118011a05ea00000015 0x5eb04bb05ec00000015 0x14f06cf0004000500060003000000050010
0x6ce06cc06ca06c806c606c406c206c006be06bc06d100000011 0x6ba06d300040002004d008300cd000000030012
0x6d006d500040002004d008300cc000000030012 0x68206d500040002004d0083004f000000030012
0x69806d300040002004d0083004e000000030012 0x6a4066d0003004d000300cf000000030012 0x6d0066d0003004d000300cc000000030012
0xf506d70002000100060000000400050010 0x1d506d90006000000020001000400050010 0x20b06d90006000000020001000400050010
0x6d806d606db00000011 0x6da06dd004b00190005000a000400030012 0x23506df0005000100030000000500050010
0x1d306e10003000000050001000500050010 0x23506e30002000100030000000500050010 0x1c906e50003000000020001000500050010
0x22906e70002000100050000000500050010 0x1c906e90005000000020001000500050010 0x21f06eb0002000300050000000500050010
0x1c906ed0005000000020003000500050010 0x21f06ef0002000300050001000500050010 0x23506f10005000100020003000500050010
0x6f006ee06ec06ea06e806e606e406e206e006de06f300000011 0x6f206f500670053000a0005000500030012
0x2c507c70006000100040000001400050010 0x35907c90004000000060001001400050010 0x2c507cb0002000100040000001400050010
0xe507cd0004000000020001001400050010 0x39307cf0002000100060000001400050010 0xe507d10006000000020001001400050010
0x38b07d30006000300040000001400050010 0x35907d50004000000060003001400050010 0x38b07d70002000300040000001400050010
0x37f07d90004000000020003001400050010 0x39307db0002000300060000001400050010 0x37f07dd0006000000020003001400050010
0x35907df0002000400060000001400050010 0x37f07e10006000000020004001400050010 0x38b07e30006000300040001001400050010
0x35907e50004000100060003001400050010 0x38b07e70002000300040001001400050010 0x38307e90004000100020003001400050010
0x39307eb0002000300060001001400050010 0x38307ed0006000100020003001400050010 0x35907ef0002000400060001001400050010
0x38307f10006000100020004001400050010 0x35907f30002000400060003001400050010 0x38907f50006000300020004001400050010
0x7f407f207f007ee07ec07ea07e807e607e407e207e007de07dc07da07d807d607d407d207d007ce07cc07ca07c807c607c407c207c007be07bc07ba07f700000011
0x3a308af0004000100060000001700050010 0x12d08af0004000100060000001700050010 0x11f08b10006000000040001001700050010
0xeb08b30005000100060000001700050010 0x21508b30005000100060000001700050010 0x11f08b50006000000050001001700050010
0xeb08b70005000100040000001700050010 0x21508b70005000100040000001700050010 0x11708b90004000000050001001700050010
0x10308bb0005000600040000001700050010 0x12d08bd0004000000050006001700050010 0x3a108bd0004000000050006001700050010
0x11f08bf0005000600040001001700050010 0x12d08c10004000100050006001700050010 0x3a108c10004000100050006001700050010
0x8c008be08bc08ba08b808b608b408b208b008ae08c300000011 0x8ac08c500340032006b0041004d006100f0001700030012
0x85008c500340032006b0041004d00610091001700030012 0x88a08c70033006b00420040004f004900fa001700030012
0x89608c70033006b00420040004f004900b3001700030012 0x890085b0033006b0041004f004100f3001700030012
0x89608590033006b0041004f004100b3001700030012 0x8ac08c90033006b0041004e004c004300f0001700030012
0x89608c90033006b0041004e004c004300b3001700030012 0x8ac08590033006b0041004d004100f0001700030012
0x63809b30005000100020003000100050006000000080027 0x63c09b50006000300050001000100050006000000080027
0x63609b70005000100060003000100050006000000080027 0x63a09b90006000300020001000100050006000000080027
0x63609bb0002000100060003000100050006000000080027 0x63809bd0006000500020001000100050006000000080027
0x63609bf0002000100060005000100050006000000080027 0x63809c10006000500020003000100050006000000080027
0x63c09c30002000300060005000100050006000000080027
0x9c209c009be09bc09ba09b809b609b409b209b009ae09ac09aa09a809a609a409a209a0099e099c099a09980996099409c50006000100050006000000050028
0x9c405d2064a06480646064406420640063e03e7004000f200010005000600060018
0x64e09c70002000300050001000100140006000000080027 0x65609c90005000100020003000100140006000000080027
0x65009cb0006000300050001000100140006000000080027 0x65009cd0006000300020001000100140006000000080027
0x65209cf0002000100060003000100140006000000080027 0x65009d10006000500020001000100140006000000080027
0x65409d30002000100060005000100140006000000080027 0x65609d50006000500020003000100140006000000080027
0x65409d70002000300060005000100140006000000080027
0x9d609d409d209d009ce09cc09ca09c809c609d90005000100140006000000050028
0x9d805d8066406620660065e065c065a065803e70040000f00010014000600060018 0x66c000103e7000200000003000000060014
0x6d200010001000200020083000000060014 0x6d4000103e7000200800083000000060014"

/-- Rows, chunk 1. -/
noncomputable def rowsCore1 : List Nat := nats% "
0x53005100000016 0x54001800050000000400030001000000060009 0x5a004900050000000500030001000000060009
0x4a005a00050000000500030001000000060009 0x1e006100000015 0x26006300000015 0x600062006400000015
0x66005e006500040001000700030001000000060009 0x6b006900000016 0x6f006d00000016
0x4e006a006f00040000000600040001000000060009 0x18007100000015 0x4c007300000015 0x700072007400000015
0x75006a00050000000600040001000000060009 0x6e007700000015 0x32007900000015 0x760078007a00000015 0x34007d00000015
0x6e007f00000015 0x7c007e008000000015 0x81006a004d00060004000600040001000000060009
0x7b004c006b00060004000600040001000000060009 0x4c001c00050003000600020001000000060009
0x1e002e004c00060003000700060001000000060009 0x1a201a401a600000015 0x5001a900000015 0x18001ab00000015
0x1a801aa01ac00000015 0x14201af00000015 0x6801b100000015 0x1ae01b001b200000015 0x6801b500000015 0xda01b700000015
0x1b401b601b800000015 0x6801bb00000015 0xdc01bd00000015 0x1ba01bc01be00000015
0xe201bf0148015100130012000f000700000005000e 0x15001a00140013d0012000d000a000900000005000e
0xd401c003e7000400000000001500000006000f 0xd4014e00eb03e7001000040000001700000006000f
0x13e00e8014d03e7001000090000001700000006000f 0x19e00e400eb00010014000d0001001700000006000f
0xe400e801a100010014000d0001001700000006000f 0x17700e200eb03e7001300120001001700000006000f
0xe600e8014b03e7001400120001001700000006000f 0x14201c200530001000500000000001900000006000f
0x17c00e001c500010013000e0001001a00000006000f 0x1b901c601490001000800070000002200000006000f 0x11202e100000015
0x2de02e002e200000015 0x29802bc02d700130012000f000800080005000e 0x29802c802b500130012000f000800080005000e
0xd8026a02e503e7000700000000001600080006000f 0x26c02e4011303e7000900070000001600080006000f
0x26a02e3011703e7000900070000001700080006000f 0x2ab02b1011700010013000e0001001700080006000f
0x2b90298011703e7001300120001001700080006000f 0x298011402be03e7001300120001001700080006000f
0x29802c7011703e7001400130001001700080006000f 0x2d302e8005503e7000800070001001f00080006000f
0xc202db02e903e7000f00080001001f00080006000f 0x2bc029802eb03e7001300120001002200080006000f
0x29802ec02b503e7001300120001002200080006000f 0x23c013e02ef00060001000000090004000d 0x2f0011000050004000100090004000d
0x2f1003502f800000015 0x2f902fb00000015 0x3202fd00000015 0x2f202ff00000015 0x2fc02fe030000000015 0x4c030500000015
0x308030700000015 0x3040306030a00000015 0x3403bd00000015 0x38e03bf00000015 0x3bc03be03c000000015 0x12e03c300000015
0x3003c500000015 0x3c203c403c600000015 0x11c0116010c00eb000a00080007000000170005000e 0x11a03c900000015
0x4e03cb00000015 0x3c803ca03cc00000015 0x4603d100000015 0x11403d300000015 0x3d003d203d400000015 0x11e03d700000015
0x11c03d900000015 0x3d603d803da00000015 0x117001503dc00000015 0x3dd03df00000015 0x2a03e100000015 0x12e03e300000015
0x3e003e203e400000015 0x3e6011c0102012d0013000e000a000500170005000e 0x6803e900000015 0x11803eb00000015
0x3e803ea03ec00000015 0x4c104c200fd0001001300000005000000010006001f 0xfd014704c400000015 0x4c504c700000015
0xe204c900000015 0xe004cb00000015 0x4c804ca04cc00000015 0x4cd04ce04c60001001300030005000000010006001f
0xfd014304d000000015 0x4d104d300000015 0xe004d404d20001001300050005000000010006001f 0xfd014f04d600000015
0x4d704d900000015 0xe204db00000015 0xe004dd00000015 0x4da04dc04de00000015
0x4df04e004d80001001300100005000000010006001f 0x4c304e300130001000000030024
0x4e404c300e000e2000103e703e70000000000130001000200080024 0x393019f04e600000015 0x4e704e900000015 0x1a004eb00000015
0x39404ed00000015 0x4ea04ec04ee00000015 0x17c04f100000015 0x38004f300000015 0x42705ef00000015 0x5e105f100000015
0x42d05f300000015 0x42f05f500000015 0x43d05f700000015 0x42905f900000015 0x42b05fb00000015 0x4a905fd00000015
0x5e505ff00000015 0x40b060100000015 0x4ad060300000015 0x13d060500000015 0xf1060700000015 0x313060900000015
0x105060b00000015 0x5e9060d00000015 0x317060f00000015 0x5ed061100000015 0x2f7061300000015 0xe000e2061400000015
0x390038e061600000015 0x25c025a061800000015 0x61504e5061a00000015 0x4cf061d00000015 0x4d5061f00000015
0x6f70004000100030000000700050010 0x26706f90003000000040001000700050010 0x6fb0006000100030000000700050010
0x23506fd0003000000060001000700050010 0x14906ff0006000100040000000700050010 0x23507010004000000060001000700050010
0x10b07030006000300040000000700050010 0x23507050004000000060003000700050010 0x10b07070006000300040001000700050010
0x7090004000100060003000700050010 0x708070607040702070006fe06fc06fa06f806f6070b00000011
0x149070d0006000100040000000700050010 0x235070f0004000000060001000700050010 0x70e070c071100000011
0x7100713006b0091000d00110022000700030012 0x70a0715006b00900054000d00190032000700030012
0x14907170006000100040000000700050010 0x23507190004000000060001000700050010 0x149071b0002000100040000000700050010
0x263071d0004000000020001000700050010 0x149071f0002000100060000000700050010 0x26307210006000000020001000700050010
0x10907230002000400060000000700050010 0x26307250006000000020004000700050010 0x10907270002000400060001000700050010
0x7f607f9004000c5001400030012 0x2c507fb0006000100040000001400050010 0xe507fd0004000000060001001400050010
0x2c507ff0002000100040000001400050010 0xe508010004000000020001001400050010 0x39308030002000100060000001400050010
0xe508050006000000020001001400050010 0x39308070002000400060000001400050010 0x37f08090006000000020004001400050010
0x393080b0002000400060001001400050010 0x383080d0006000100020004001400050010
0x80c080a0808080608040802080007fe07fc07fa080f00000011 0x80e081307f80810005000d5001400030012
0x80e0811004000d5001400030012 0x39908150004000100030000001500050010 0x34b08150004000100030000001500050010
0x1c108170003000000040001001500050010 0x25708190006000100030000001500050010 0x1c1081b0003000000060001001500050010
0x257081d0006000100040000001500050010 0x1c1081f0004000000060001001500050010 0x25708210006000300040000001500050010
0x34b08230004000000060003001500050010 0x36d08230004000000060003001500050010 0x33108250006000300040001001500050010
0x8c208590033006b0041004d004100b1001700030012 0x21908cb0005000100030000001900050010
0x1c308cd0003000000050001001900050010 0x8cc08ca08cf00000011 0x21908d10005000100030000001900050010
0x1c308d30003000000050001001900050010 0x1cb08d50002000100030000001900050010 0x1c308d70003000000020001001900050010
0x1cb08d90002000100050000001900050010 0x1c308db0005000000020001001900050010 0x1cb08dd0002000300050000001900050010
0x3f908df0005000000020003001900050010 0x26108e10002000300050001001900050010 0x3f908e30005000100020003001900050010
0x8e208e008de08dc08da08d808d608d408d208d008e500000011 0x8ce08e700b1006d00530037001200fe001900030012
0x8e408e700b1006d00530039001200fa001900030012 0x21908e90005000100040000001900050010
0x1c308eb0004000000050001001900050010 0x8ea08e808ed00000011 0x8ec08ef00b000cc006d005300370092006e001900030012
0x8ec08f100cd006d005300370012006e001900030012 0x35308f30006000500040000001a00050010
0x37708f30006000500040000001a00050010 0x21b08f50004000000060005001a00050010 0x6dc000103e7000000000005000400060014
0x6f4000203e700000000000a000500060014 0x71200010001000000000011000700060014 0x72c00010001000000080019000700060014
0x714000103e7000000100019000700060014 0x744001003e7000700000030000800060014 0x74c00020001000000000022000a00060014
0x74e00040001000100000044000d00060014 0x76c00080001000100000048000e00060014 0x4d0770000103e7000000000049000e00060014
0x76e00010001000400080049000e00060014 0x77800400001000c000000c0001200060014 0x78000200001000800000060001300060014
0x7b8002003e7000800400060001300060014 0x7b6004003e7000c00600064001300060014 0x7b4004003e7000c00200064001300060014
0x81200100001000800000050001400060014 0x82a000103e7000000000009001500060014 0x83600010001000000080009001500060014
0x82c000103e7000000100019001500060014 0x83400010001000200080089001500060014 0x83800010001000000000021001600060014
0x84a000103e7000000200021001600060014 0x848000100010007002000a1001600060014 0x846000103e70007008000a1001600060014"

/-- Rows, chunk 2. -/
noncomputable def rowsCore2 : List Nat := nats% "
0x5e000400010000000700030002000000060009 0x4a008900000015 0x8c008b00000015 0x88008a008e00000015
0x320048001500020001000600050002000000060009 0x54009300000015 0x2009500000015 0x920094009600000015
0x97005e00010000000700040003000000060009 0x4e009900000015 0x58009b00000015 0x98009a009c00000015
0x40009d003300010000000600050003000000060009 0x340040005900060002000500030001000000060009
0x40002100050004000600030002000000060009 0x40002200050004000600030002000000060009
0x6a001900050000000700060004000000060009 0x1a003500050002000700060005000000060009
0x360018009f00050000000400030002000100060009 0x5200a100000015 0x1200a300000015 0xa000a200a400000015
0x3e001500060004000600030002000100060009 0xa60066000500010000000700030002000100060009
0x2006600a900010000000700030002000100060009 0xde01c600db0001000f00080000002200000006000f
0x18701ca01c90001000500000000001900010006000f 0xd400f300050001000000040004000d 0x1d601d400050002000000040004000d
0x1d3000701d800000015 0x1d901db00000015 0xf601dd00000015 0x3401df00000015 0x1dc01de01e000000015 0x1d1004d01e200000015
0x1e301e500000015 0x1d201e700000015 0x4e01e900000015 0x1e601e801ea00000015
0xf600f200d401ed000a00090006000000040005000e 0xf801e100d401ef0013000a0007000000040005000e 0xf401f100000015
0x4e01f300000015 0x1f001f201f400000015 0xfa01f700000015 0x4e01f900000015 0x1f601f801fa00000015 0x4c01fd00000015
0x20001ff00000015 0x1fc01fe020200000015 0x68030d00000015 0x2ee030f00000015 0x30c030e031000000015
0xf20312013d03e7000400000000001500090006000f 0x2a3031402f503e7001300080001001600090006000f
0x3020314029c03e7001300080001001600090006000f 0x13c011a004d03e7000900000000001700090006000f
0xf0011803e7000900040000001700090006000f 0x1040118006b03e7000900070000001700090006000f
0x680118010703e7000900070000001700090006000f 0x2f6011a03e7001000090000001700090006000f
0x301011a030303e7001300120001001700090006000f 0x2f4011a02fa03e7001300120001001700090006000f 0x31c031b00000015
0x34031f00000015 0x31a031e032000000015 0x34032300000015 0x326032500000015 0x3220324032800000015 0x327004f032a00000015
0x32b032d00000015 0x144033000f503e70004000000000015000a0006000f 0x1f5011c014103e70004000000000017000a0006000f
0x311011c027103e70009000700000017000a0006000f 0x32e011e032700010014000d00010017000a0006000f
0x118013400eb03e7000900000000001600170006000f 0xea03cd013903e7000900000000001700170006000f
0x2140118013903e7000900040000001700170006000f 0x118021303e7000900040000001700170006000f
0x10e03ed013903e7000900070000001700170006000f 0x11a03ce013903e7001000090000001700170006000f
0x11a03af03e7001000090000001700170006000f 0x3bb03a801390001000e000d0001001700170006000f
0x346038e013900010014000d0001001700170006000f 0x3a00390013903e7001400120001001700170006000f
0x3a0038f03e7001400120001001700170006000f 0x12c03c1013903e7001400130001001700170006000f
0x102011c03ef0001000a00050000001a00170006000f 0x3a8039003ef00010014000e0001001a00170006000f
0x3c703ee03a103e7001300120001001a00170006000f 0x3d503db03f103e7000a00080001001d00170006000f
0x3e503f003de03e7001300080001001d00170006000f 0x803f300000015 0x21603f500000015 0x3f203f403f600000015
0x3f803f701c3001000040001000000190005000e 0x25a021a0133000600050000001a0004000d
0x3fa013003ef00010014000d00010017001a0006000f 0x352013203ef03e70014001200010017001a0006000f
0x1240132013b00010014000e0001001a001a0006000f 0x4f004f204f400000015 0x4f504ef04f703e700140000000e000d00060006001f
0x4f504f804e803e700140000000e000d00060006001f 0x4fc04fb00000015 0x50004ff00000015 0x4fa04fe050200000015
0x4f90259050400000015 0x505050700000015 0x5080503050600140005000000140000000600060021 0x500050d00000015
0x4fc050f00000015 0x50c050e051000000015 0x5150259051200000015 0x513051700000015
0x5180511051600140005000100140000000600060021 0x50b0259051c00000015 0x51d051f00000015 0x500052100000015
0x4fc052300000015 0x5200522052400000015 0x5260525051e0014000a000500140000000600060021 0x52d0259052a00000015
0x52b052f00000015 0x4fc053100000015 0x380053300000015 0x4e1062100000015 0x61b062300000015 0x373062500000015
0xfd062700000015 0x375062900000015 0x333062b00000015 0x379062d00000015 0x5dd05d5062e00000015 0x61905d7063000000015
0x509063300000015 0x519063500000015 0x527063700000015 0x537063900000015 0x545063b00000015 0x553063d00000015
0x62f063f00000015 0x631064100000015 0x253064300000015 0x251064500000015 0x25f064700000015 0xff064900000015
0x227064b00000015 0x61705db064c00000015 0x51b064f00000015 0x50b065100000015 0x26507290006000100020004000700050010
0x7280726072407220720071e071c071a07180716072b00000011 0x72a072d006b00900054000d0019002a000700030012
0x72a0713006b0055000d0011002a000700030012 0x2dd072f0004000500030002000800050010 0x2c907310003000200040005000800050010
0x2dd07330006000500030002000800050010 0x2a707350003000200060005000800050010 0x2b507370006000500040002000800050010
0x2a707390004000200060005000800050010 0x2c9073b0006000300040002000800050010 0x2a7073d0004000200060003000800050010
0x2c9073f0006000300040005000800050010 0x2c507410004000500060003000800050010
0x740073e073c073a07380736073407320730072e074300000011 0x74207450027002b0030003f000800030012
0x31d07470006000500040000000a00050010 0x33307490004000000060005000a00050010 0x7480746074b00000011
0x74a074d00870047002200b3000a00030012 0x12107510006000100040000000d00050010 0x2dd07530004000000060001000d00050010
0x34507550002000100040000000d00050010 0x33907550002000100040000000d00050010 0x2dd07570004000000020001000d00050010
0x34b08270004000100060003001500050010 0x36d08270004000100060003001500050010
0x826082408220820081e081c081a081808160814082900000011 0x828082d005f0041005b00900054001900cd001500030012
0x828082b005f0041005b0055000900cd001500030012 0x211082f0006000500040000001500050010
0x36d08310004000000060005001500050010 0x830082e083300000011 0x8320835005e005c0041005b00550089004c001500030012
0x8320837005d0041005b00550009004c001500030012 0x83900850035005b0049002100ef001600030012
0x2e7083b0004000300050001001600050010 0x39b083b0004000300050001001600050010 0x129083d0005000100040003001600050010
0x83c083a083f00000011 0x2e508410005000100040000001600050010 0x34f08410005000100040000001600050010
0x39d08430004000000050001001600050010 0x8420840084500000011 0x83e0847008400820035005b004900a1006f001600030012
0x8440849008400820035005b004900a1006e001600030012 0x83e083900830035005b00490021006f001600030012
0x844084b00830035005b00490021006e001600030012 0xeb084d0005000100040000001700050010
0x215084d0005000100040000001700050010 0x25d08f50004000000060005001a00050010 0x8f408f208f700000011
0x25b08f90006000500020000001a00050010 0x3fb08fb0002000000060005001a00050010 0x8fa08f808fd00000011
0x8ff002f006d017f004f00420008001a00030012 0x8f60901002f006d017e003e004f0046004c001a00030012
0x8fc0903002f006d017e003e004f0046000c001a00030012 0x8f60905002f006d003f004f0042004c001a00030012
0x8fc08ff002f006d003f004f0042000c001a00030012 0x37b09070006000100040000002200050010
0x2ed09090004000000060001002200050010 0x1c7090b0002000100040000002200050010 0x2ed090d0004000000020001002200050010
0x1c7090f0002000100060000002200050010 0x33709110006000000020001002200050010 0x3fd09130002000400060000002200050010
0x37b09150006000000020004002200050010 0x2ed09170002000400060001002200050010 0x37b09190006000100020004002200050010
0x9180916091409120910090e090c090a09080906091b00000011 0x91a091d008d003d006d006b0050002a002200030012
0x1c7091f0005000100040000002200050010 0x35509210004000000050001002200050010 0x920091e092300000011
0x85a00010001000400000041001700060014 0x858000103e7000400400041001700060014 0x8c8000103e7000400400043001700060014
0x8c6000803e7000100480049001700060014 0x87400010001000900100051001700060014 0x872000103e7000900400051001700060014
0x8c4002003e7000800600061001700060014 0x8e600020001000000000012001900060014 0x8f0000203e7000000100012001900060014
0x8ee001003e7000700900092001900060014 0x8fe00020001000500000042001a00060014 0x904000203e7000500400042001a00060014
0x900000403e7000100440046001a00060014 0x90200020001000500040046001a00060014 0x91c00100001000800000050002200060014
0x926001003e7000800400050002200060014 0x924004003e7000c00100054002200060014 0x92e004003e7000c00500058002200060014"

/-- Rows, chunk 3. -/
noncomputable def rowsCore3 : List Nat := nats% "
0x3800ab00000015 0x200ad00000015 0xaa00ac00ae00000015 0xa800af00b100010000000700040002000100060009 0x4400b300000015
0x200b500000015 0xb200b400b600000015 0x8600b700a700010000000700050002000100060009 0x6e00b900000015 0x2600bb00000015
0xb800ba00bc00000015 0x5200bd008d00040001000600040003000100060009 0x6d00c300c000000015 0xc100c500000015
0x8c00c700000015 0xbe00c900000015 0xc600c800ca00000015 0x5200cb00c400040003000600040003000100060009
0x2e0020006600050004000600050003000100060009 0x20002e006700050004000600050003000100060009
0x30006c00050004000600050004000100060009 0x9e002c0026005700010000000500040003000200060009 0x8c00cf00000015
0x1200d100000015 0xce00d000d200000015 0x207004f020400000015 0x205020900000015
0x20a01ec01d401d7000e000d0006000100040005000e 0xf50053020c00000015 0x20d020f00000015
0xd4021003e7000400000000001500040006000f 0x1a701d002170001000500000000001900040006000f
0x1d00218020e0001000a00050000001900040006000f 0x142021d00060001000000050004000d
0x1c8014201d3000500040001000000050005000e 0x21e014201da001000040001000000050005000e 0x42022100000015 0x40022300000015
0x2200222022400000015 0x21c022a01420229000a00090006000000050005000e 0x22f004d022c00000015 0x22d023100000015
0x234023300000015 0x4e023700000015 0x2320236023800000015 0x23d004d023a00000015 0x23b023f00000015 0x228024100000015
0x4e024300000015 0x2400242024400000015 0x321011c033303e70013001200010017000a0006000f
0x329011c033303e70014001300010017000a0006000f 0x3180336031d03e70013001200010022000a0006000f 0x2a033d00000015
0x340033f00000015 0x33c033e034200000015 0x3430028034402dd000e000d00080001000d0005000e
0x3380341000e000d000c0001000d0005000e 0x18d034a028b03e70007000000000015000f0006000f
0x268034a019003e70007000000000015000f0006000f 0x12a034802b500130012000f000800120005000e
0x14a034e02f303e7000900000000001600120006000f 0x12a0350003503e7001300120001001700120006000f
0x12a035403e7001300120001002200120006000f 0x35600e000ed00020001000000130004000d 0x1ce00e0029900040001000000130004000d
0xfc00e2033300060001000000130004000d 0x33200e000fd00060001000000130004000d 0x332029800060004000100130004000d
0x298031900060004000100130004000d 0x33a012300060004000200130004000d 0x1cc00e000fb000400020001000000130005000e
0xfc00ee00e201cd000500020001000000130005000e 0xe2035b00000015 0xe0035d00000015
0x376013303e7001400130001001a001a0006000f 0x3fc02ea01c700040001000000220004000d 0x108040100000015 0x13e040300000015
0x4000402040400000015 0x10500e3040600000015 0x407040900000015 0x405040a040803e7001300090007000000000006001f
0x2f5026d040c00000015 0x40d040f00000015 0x110041100000015 0x108041300000015 0x4100412041400000015
0x4150416040e03e7001300080009000700000006001f 0x2f5026f041800000015 0x419041b00000015 0x2f2041d00000015
0x108041f00000015 0x41c041e042000000015 0x42103fe041a03e7001300120009000700000006001f 0x314043100000015
0x316043300000015 0x4300432043400000015 0x40b039f043600000015 0x437043900000015 0x5300532053400000015
0x5360535052e0014000d000500140000000600060021 0x53b0259053800000015 0x539053d00000015 0x394053f00000015
0x500054100000015 0x53e0540054200000015 0x5440543053c0014000e000500140000000600060021 0x5490259054600000015
0x547054b00000015 0x500054d00000015 0x4fc054f00000015 0x54c054e055000000015
0x5520551054a00140010000500140000000600060021 0xe8055500000015 0x514055700000015 0x5540556055800000015
0x55d00eb055a00000015 0x55b055f00000015 0x4f903b3056000000015 0x561056300000015 0x4f6056500000015 0x3b4056700000015
0x5640566056800000015 0x390056b00000015 0x529065300000015 0x52d065500000015 0x549065700000015 0x64d065900000015
0x131065b00000015 0x37d065d00000015 0x393065f00000015 0x397066100000015 0x359066300000015 0x34d066500000015
0x17d06670006000500020000000000050010 0x19f06690002000000060005000000050010 0x6680666066b00000011
0x66a066d0005004f0003000c000000030012 0x14b066f0004000300050001000000050010 0x14f06710005000100040003000000050010
0xe706730006000300050001000000050010 0x14f06750005000100060003000000050010 0x14106770006000300040001000000050010
0xdf06790004000100060003000000050010 0x13d067b0006000500040001000000050010 0x14b067d0004000100060005000000050010
0x14f067f0006000500040003000000050010 0x14b06810004000300060005000000050010
0x680067e067c067a06780676067406720670066e068300000011 0x34507590002000100060000000d00050010
0x34107590002000100060000000d00050010 0x32f075b0006000000020001000d00050010 0x345075d0002000400060000000d00050010
0x341075d0002000400060000000d00050010 0x121075f0006000000020004000d00050010 0x2dd07610002000400060001000d00050010
0x12107630006000100020004000d00050010 0x7620760075e075c075a07580756075407520750076500000011
0x764074f001b003d003f0044002a000d00030012 0x25107670006000500020000000e00050010 0x7690002000000060005000e00050010
0x7680766076b00000011 0x76d0025008d004300480004000e00030012 0x76a076f0025008d004200400049000c000e00030012
0x7710025008d0042004000490004000e00030012 0x31d07730006000300040001001200050010 0x34907750004000100060003001200050010
0x7740772077700000011 0x77607790021003100c00030001200030012 0x12b077b0004000300050001001300050010
0x109077d0005000100040003001300050010 0x127077d0005000100040003001300050010 0x77c077a077f00000011
0x77e07810015003500600090001300030012 0x117084f0004000000050001001700050010 0x3a1084f0004000000050001001700050010
0x84e084c085100000011 0x10f08530004000300050001001700050010 0x3cf08530004000300050001001700050010
0x11508550005000100040003001700050010 0x35108550005000100040003001700050010 0x8540852085700000011
0x85008590035006b0041004d00410091001700030012 0x856085b0035006b0041004d00410090001700030012
0x347085d0004000500030002001700050010 0x3ab085f0003000200040005001700050010 0x34708610006000500030002001700050010
0x3ad08630003000200060005001700050010 0x34708650006000500040002001700050010 0x12d08670004000200060005001700050010
0x3ab08690006000300040002001700050010 0x12d086b0004000200060003001700050010 0x3ab086d0006000300040005001700050010
0x12d086f0004000500060003001700050010 0x86e086c086a08680866086408620860085e085c087100000011
0x87008730035006a00680041004d005100c0001700030012 0x85008730035006a00680041004d00510091001700030012
0x85608750035006a00680041004d00510090001700030012 0x85b003500690041004d00410080001700030012
0x9220925008d003c003a006d006b0054006e002200030012 0x9220927008d003b006d006b0050006e002200030012
0x37b09290006000100040000002200050010 0x2ed092b0004000000060001002200050010 0x92a0928092d00000011
0x91a092f008c00be003d006d006b0058002a002200030012 0x92c091d00bf003d006d006b00500022002200030012
0x5f809310002000300050001000100090000000000080027 0x5fa09330005000100020003000100090000000000080027
0x60209350006000300050001000100090000000000080027 0x5fa09370005000100060003000100090000000000080027
0x5f209390006000300020001000100090000000000080027 0x5f4093b0002000100060003000100090000000000080027
0x5f2093d0006000500020001000100090000000000080027 0x5fc093f0006000500020003000100090000000000080027
0x5f809410002000300060005000100090000000000080027
0x940093e093c093a0938093609340932093009430005000100090000000000050028
0x94204b006120610060e060a06080606060403e70001000f00010009000000060018
0x5f809450002000300050001000100090000000000080027 0x5fa09470005000100020003000100090000000000080027
0x5f209490006000300050001000100090000000000080027 0x5fa094b0005000100060003000100090000000000080027
0x5f0094d0004000300050001000100090000000000080027 0x5fa094f0005000100040003000100090000000000080027
0x5f209510006000300020001000100090000000000080027"

/-- Rows, chunk 4. -/
noncomputable def rowsCore4 : List Nat := nats% "
0x3c00d300060004000600040003000200060009 0xa5002a003c00060000000600050004000200060009
0x14003c00040002000600050004000200060009 0x260018008f00050000000600050004000300060009
0x8c002000050004000600050004000300060009 0xd700d5000400000002000c 0xdb00d9000800000002000c 0xdf00dd000f00000002000c
0xe300e1001300000002000c 0xe700e5001400000002000c 0xeb00e9001700000002000c 0xf700f5000a00040002000c
0xfb00f9001300040002000c 0xff00fd001300050002000c 0x10f010d001700070002000c 0x1170115001700080002000c
0x11b0119001700090002000c 0x11f011d0017000a0002000c 0x12f012d001700130002000c 0x1360001001600020017
0x1380002001700020017 0x13a0003001a00020017 0xd4013f00050001000000000004000d 0x142014000060001000000000004000d
0x142014500060001000000000004000d 0xfd004d024600000015 0x247024900000015 0x24d004f024a00000015 0x24b024f00000015
0x14201d0025503e7000400000000001500050006000f 0x142025601d303e7000400000000001500050006000f
0x14201eb010303e7000400000000001700050006000f 0x142010001e403e7000400000000001700050006000f
0x1b30239010303e7000700000000001700050006000f 0x1b30100023003e7000700000000001700050006000f
0x1420245010303e7000900000000001700050006000f 0x1420100023e03e7000900000000001700050006000f
0x2520100025900010014000d0001001700050006000f 0x2500225010100010014000e0001001700050006000f
0x2260102025903e7001400120001001700050006000f 0x250025c025900010014000e0001001a00050006000f
0xfe025a025903e7001400130001001a00050006000f 0xfc025e022703e7001300120001002200050006000f
0x1ad0260022b0001000500000000001900060006000f 0x2640162026300020001000000070004000d
0x1080266023500060004000000070004000d 0x106026e026d00050004000100070004000d 0x2700108026d00060004000100070004000d
0x22e01ee02620149000500040001000000070005000e 0x27200080149001000070001000000070005000e 0x35a035c035e00000015
0x120036100000015 0x34036300000015 0x3600362036400000015 0x169036700000015 0xf8036900000015 0x3660368036a00000015
0x365036b035f0013000d0004000000130005000e 0x33a012b00130012000c000100130005000e 0x358012200140013000e000100130005000e
0x12a00fc00fa001300120005000400130005000e 0x122029800fc00270013000e0008000500130005000e
0xe2036c00fb03e7000400000000001500130006000f 0xec036c00fd0001000500010001001500130006000f
0x2970126037103e7001000070000001600130006000f 0xe201fb012d03e7000400000000001700130006000f
0x120012a012d03e70012000d0001001700130006000f 0x120012e035900010014000d0001001700130006000f
0xe0037200fd0001000500000000001800130006000f 0xe2037403330001000a00000000001900130006000f
0xe2037802480001000500000000001a00130006000f 0x12a037a03e7001300120001002200130006000f
0x380037e020100050002000000140004000d 0x24c020600060005000000140004000d 0x3800382030900050002000100140004000d
0x43c043b00000015 0x370043f00000015 0x43a043e044000000015 0x44104350438002c00000013000c000900050001000000080021
0x44503b1044600000015 0x447044900000015 0x116044b00000015 0x114044d00000015 0x44a044c044e00000015 0x350045100000015
0x3a0045300000015 0x4500452045400000015 0x455044f0448002e000000120008000200060001000000080021 0x4430215045600000015
0x457045900000015 0x116045b00000015 0x114045d00000015 0x45a045c045e00000015 0x350046100000015 0x3a0046300000015
0x4600462046400000015 0x465045f0458002e000000120008000400060001000000080021 0x40b010f046600000015 0x467046900000015
0x11a046b00000015 0x38e056d00000015 0x56a056c056e00000015 0x56f0569055e002f000000140001000000000001000600080021
0x56f05590562002f000000140001000000000001000600080021 0xe8057100000015 0x528057300000015 0x5700572057400000015
0x4f903a7057600000015 0x577057900000015 0x390057b00000015 0x38e057d00000015 0x57a057c057e00000015
0x57f05750578002f00000014000b000000000001000600080021 0xe8058100000015 0x52c058300000015 0x5800582058400000015
0x4f90347058600000015 0x587058900000015 0x390058b00000015 0x38e058d00000015 0x58a058c058e00000015
0x58f05850588002f00000014000d000000000001000600080021 0xe8059100000015 0x548059300000015 0x5900592059400000015
0xe106850004000100060000000000050010 0x6870006000000040001000000050010 0xe506890005000100060000000000050010
0x68b0006000000050001000000050010 0x151068d0005000100040000000000050010 0x68f0004000000050001000000050010
0x15106910005000600040000000000050010 0xe106930004000000050006000000050010 0x15106950005000600040001000000050010
0xe106970004000100050006000000050010 0x696069406920690068e068c068a068806860684069900000011
0xd7069b0006000500040000000000050010 0x16b069b0006000500040000000000050010 0x151069b0006000500040000000000050010
0xe3069b0006000500040000000000050010 0xd5069d0004000000060005000000050010 0x14b069d0004000000060005000000050010
0x143069d0004000000060005000000050010 0x69c069a069f00000011 0x69e066d0005004d0003004c000000030012
0x14906a10006000300040001000000050010 0x14106a10006000300040001000000050010 0xdd06a10006000300040001000000050010
0xdf06a30004000100060003000000050010 0xe106a30004000100060003000000050010 0xe307830005000100040000001300050010
0xfb07830005000100040000001300050010 0x29907850004000000050001001300050010 0xf907850004000000050001001300050010
0x12b07850004000000050001001300050010 0x7840782078700000011 0x78607810015003300600091001300030012
0xe307890006000100040000001300050010 0x78b0004000000060001001300050010 0xe3078d0002000100040000001300050010
0xed078f0004000000020001001300050010 0x33b078f0004000000020001001300050010 0xe307910002000100060000001300050010
0xed07930006000000020001001300050010 0x12307930006000000020001001300050010 0x7950002000400060000001300050010
0xed07970006000000020004001300050010 0x12307970006000000020004001300050010 0x7990002000400060001001300050010
0x357079b0006000100020004001300050010 0x123079b0006000100020004001300050010
0x79a07980796079407920790078e078c078a0788079d00000011 0xe3079f0005000100040000001300050010
0xfb079f0005000100040000001300050010 0x29907a10004000000050001001300050010 0xeb08770005000100030000001700050010
0x3cf08790003000000050001001700050010 0xeb087b0002000100030000001700050010 0x3b3087d0003000000020001001700050010
0x119087f0002000100050000001700050010 0x3b308810005000000020001001700050010 0x3cf08830002000300050000001700050010
0x3b308850005000000020003001700050010 0x3cf08870002000300050001001700050010 0x3a508890005000100020003001700050010
0x8880886088408820880087e087c087a08780876088b00000011 0x347088d0006000500020000001700050010
0x3a9088d0006000500020000001700050010 0x213088f0002000000060005001700050010 0x101088f0002000000060005001700050010
0x88e088c089100000011 0x21508930006000500040000001700050010 0x10308930006000500040000001700050010
0x12f08930006000500040000001700050010 0x3a108950004000000060005001700050010 0x12d08950004000000060005001700050010
0x8940892089700000011 0x10f08990002000300050001001700050010 0x3cf08990002000300050001001700050010
0x10d089b0005000100020003001700050010 0x5ee09530002000100060003000100090000000000080027
0x5f009550004000300020001000100090000000000080027 0x5f609570002000100040003000100090000000000080027
0x5f009590004000300060001000100090000000000080027 0x600095b0006000100040003000100090000000000080027
0x5f2095d0006000500020001000100090000000000080027 0x5f0095f0004000500020001000100090000000000080027
0x5f009610004000500060001000100090000000000080027 0x5f009630004000200060001000100090000000000080027
0x60009650006000100040002000100090000000000080027 0x5fc09670006000500020003000100090000000000080027
0x5f809690002000300060005000100090000000000080027 0x5fa096b0004000500020003000100090000000000080027
0x5f6096d0002000300040005000100090000000000080027 0x5fa096f0004000500060003000100090000000000080027
0x60009710006000300040005000100090000000000080027 0x5f409730004000200060003000100090000000000080027
0x60009750006000300040002000100090000000000080027 0x5fe09770004000200060005000100090000000000080027
0x60009790006000500040002000100090000000000080027
0x9780976097409720970096e096c096a09680966096409620960095e095c095a09580956095409520950094e094c094a094809460944097b0006000100090000000000050028
0x97a04b006120610060c060a06080606060403e70001002f00010009000000060018
0x61c097d0004000500030000000100130001000000080027 0x620097f0003000000040005000100130001000000080027
0x61e09810006000500030000000100130001000000080027"

/-- Rows, chunk 5. -/
noncomputable def rowsCore5 : List Nat := nats% "
0xe00146014300060004000000000004000d 0x14c00de014b00050004000300000004000d 0x15000de014f00050004000300000004000d
0x15200e000df00060004000300000004000d 0xe200e4015100060005000400000004000d 0xd60155000400020001000000000005000e
0x15600d5000400020001000000000005000e 0x154015900000015 0x6015b00000015 0x158015a015c00000015
0x14e015d001000020001000000000005000e 0x14200d4015e000500040001000000000005000e
0x14200d40161000500040001000000000005000e 0x14800d4000f000700040001000000000005000e
0xd400100163000700040001000000000005000e 0x4e016500000015 0x16016700000015 0x1640166016800000015 0x142016d00000015
0x34016f00000015 0x16c016e017000000015 0x32017300000015 0x150017300000015 0x34017500000015 0x14a017500000015
0x26f0033027400000015 0x275027700000015 0x10a027900000015 0x108027b00000015 0x278027a027c00000015
0x27d026e027f00130012000e000100070005000e 0x50028100000015 0x270028300000015 0x2800282028400000015
0x2730053028600000015 0x287028900000015 0x28500b0022e0269000f000a0007000500070005000e
0x28a0066022e02880010000f0007000500070005000e 0xbe028d00000015 0x10a028f00000015 0x28c028e029000000015
0x108029300000015 0x84029500000015 0x2920294029600000015 0x291028a027e026b0013000f000e000800070005000e
0x10a010c027603e7001300120001001700070006000f 0x1110035029a00000015 0x29b029d00000015 0x32029f00000015
0x11202a100000015 0x38402c4030900050004000100140004000d 0x3800388038700050003000200140004000d
0x384038a038700050004000300140004000d 0x326025800e7000a00050001000000140005000e
0x38c00e60309000900070001000000140005000e 0xe6038e020803e7000400000000001700140006000f
0x203038e00e503e7000400000000001700140006000f 0x30b038e00e503e7000900000000001700140006000f
0x386038e020103e7001000040000001700140006000f 0x37c038e00010014000d0001001700140006000f
0x38e038100010014000d0001001700140006000f 0x3920390004100010014000e0001001700140006000f
0x420390039500010014000e0001001700140006000f 0x34c039003e7001400120001001700140006000f
0x390038503e7001400120001001700140006000f 0x358038e003303e7001400130001001700140006000f
0xe40132024e0001000500000000001a00140006000f 0xe40132032c0001000a00000000001a00140006000f
0x3840396035903e7001300120001002200140006000f 0x2540398036d00060004000000150004000d
0x34e02e6031500050004000100160004000d 0x36e02e6033500060004000100160004000d 0x39a039e036f00130012000c000100160005000e
0x39c0316013703e7000900000000001600160006000f 0x2e40334013703e7000a00080001001600160006000f 0x118046d00000015
0x46a046c046e00000015 0x12e047100000015 0x426047300000015 0x4700472047400000015
0x475046f0468002e000000130009000700060001000000080021 0x11a047700000015 0x118047900000015 0x4760478047a00000015
0x40b03a7047c00000015 0x47d047f00000015 0x12e048100000015 0x42e048300000015 0x4800482048400000015
0x485047b047e002e00000013000b000900060001000000080021 0x11a048700000015 0x118048900000015 0x4860488048a00000015
0x40b0347048c00000015 0x48d048f00000015 0x12e049100000015 0x428049300000015 0x4900492049400000015
0x495048b048e002e00000013000d000900060001000000080021 0x11a049700000015 0x4f903cf059600000015 0x597059900000015
0x390059b00000015 0x38e059d00000015 0x59a059c059e00000015 0x59f05950598002f000000140010000000000001000600080021
0x5a303b105a000000015 0x5a105a500000015 0x21205a700000015 0x21405a900000015 0x5a605a805aa00000015 0x10005ad00000015
0x10205af00000015 0x5ac05ae05b000000015 0x5b105ab05a4002f000000050004000200000001000600080021 0x10005b300000015
0x10205b500000015 0x5b205b405b600000015 0x4fd011d05b800000015 0x5b905bb00000015 0x39005bd00000015 0x38e05bf00000015
0x5bc05be05c000000015 0x5c105b705ba002f00000014000a000500000001000600080021 0x53a05c300000015 0x6a206a006a500000011
0xdf06a70004000100030000000000050010 0x6a90003000000040001000000050010 0x15306ab0006000100030000000000050010
0x6ad0003000000060001000000050010 0xe306af0006000100040000000000050010 0x6b10004000000060001000000050010
0xe306b30006000300040000000000050010 0xdf06b50004000000060003000000050010 0xe306b70006000300040001000000050010
0xdf06b90004000100060003000000050010 0x6b806b606b406b206b006ae06ac06aa06a806a606bb00000011
0x14f06bd0004000500030000000000050010 0xd506bf0003000000040005000000050010 0x14706bf0003000000040005000000050010
0x14f06c10006000500030000000000050010 0xd506c30003000000060005000000050010 0x14306c30003000000060005000000050010
0xe306c50006000500040000000000050010 0xd506c70004000000060005000000050010 0x14306c70004000000060005000000050010
0xe306c90006000300040000000000050010 0x15706cb0004000000060003000000050010 0x14306cb0004000000060003000000050010
0xe306cd0006000300040005000000050010 0x12b07a10004000000050001001300050010 0xe307a30002000100040000001300050010
0xef07a30002000100040000001300050010 0x29907a50004000000020001001300050010 0x33b07a50004000000020001001300050010
0xe307a70002000100050000001300050010 0xef07a70002000100050000001300050010 0x12107a90005000000020001001300050010
0x1cf07ab0002000400050000001300050010 0x12b07ab0002000400050000001300050010 0x12107ad0005000000020004001300050010
0x29907af0002000400050001001300050010 0x12b07af0002000400050001001300050010 0x12107b10005000100020004001300050010
0x7b007ae07ac07aa07a807a607a407a207a0079e07b300000011 0x79c07b5001400120033006400d5001300030012
0x7b207b700140012003300640095001300030012 0x79c07b900130033006000d5001300030012 0x7b207810013003300600095001300030012
0x38d07bb0004000100030000001400050010 0xe507bd0003000000040001001400050010 0x38d07bf0006000100030000001400050010
0xe507c10003000000060001001400050010 0x38d07c30002000100030000001400050010 0xe507c50003000000020001001400050010
0x3a5089b0005000100020003001700050010 0x347089b0005000100020003001700050010 0x10f089d0006000300050001001700050010
0x3cf089d0006000300050001001700050010 0x10d089f0005000100060003001700050010 0x11d089f0005000100060003001700050010
0x391089f0005000100060003001700050010 0x10f08a10006000300020001001700050010 0x3a708a10006000300020001001700050010
0x3a908a10006000300020001001700050010 0x10d08a30002000100060003001700050010 0x11d08a30002000100060003001700050010
0x3e708a30002000100060003001700050010 0x34708a50006000500020001001700050010 0x3a908a50006000500020001001700050010
0x11908a70002000100060005001700050010 0x11d08a70002000100060005001700050010 0x3e708a70002000100060005001700050010
0x34708a90006000500020003001700050010 0x3a908a90006000500020003001700050010 0x3cf08ab0002000300060005001700050010
0x3ad08ab0002000300060005001700050010 0x3e708ab0002000300060005001700050010
0x8aa08a808a608a408a208a0089e089c089a089808ad00000011 0xeb08af0004000100060000001700050010
0x62009830003000000060005000100130001000000080027 0x61e09850006000500040000000100130001000000080027
0x61e09870006000300040000000100130001000000080027 0x62009890006000300040005000100130001000000080027
0x9880986098409820980097e097c098b0005000100130001000000050028
0x98a04e2098c062c062a062806260624062203e70002003300010013000100060018
0x61e098f0006000500040000000100130001000000080027 0x98e09910004000100130001000000050028
0x99004e20992062c062a062806260624062203e7000200b300010013000100060018
0x98a04e2098d0993062c062a062806260624062200070082003300010013000100060018
0x63209950005000100030000000100050006000000080027 0x63c09970003000000050001000100050006000000080027
0x63209990002000100030000000100050006000000080027 0x634099b0003000000020001000100050006000000080027
0x632099d0006000100030000000100050006000000080027 0x632099f0002000100050000000100050006000000080027
0x63809a10005000000020001000100050006000000080027 0x63209a30006000100050000000100050006000000080027
0x63a09a50006000100020000000100050006000000080027 0x63c09a70002000300050000000100050006000000080027
0x63809a90005000000020003000100050006000000080027 0x63c09ab0006000300050000000100050006000000080027
0x63a09ad0006000300020000000100050006000000080027 0x63809af0006000500020000000100050006000000080027
0x63c09b10002000300050001000100050006000000080027"

/-- Packed rows of core Core, in chunks. -/
noncomputable def rowsCore : List (List Nat) := [rowsCore0, rowsCore1, rowsCore2, rowsCore3, rowsCore4, rowsCore5]

end Minimality.H20.SAT
