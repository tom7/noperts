-- Generated; do not edit by hand.
module

public meta import Minimality.SAT.Data
public import Minimality.Type16SAT.TCore

@[expose] public section

/-!
# Type 09: the core

Untrusted data, every row is checked in Lean.

Names: terms of `W` (TCore) in the prefix notation of `prefix_terms%` (Minimality/SAT/Data.lean); variable `i` of a row is name `i`,
counted from 1.  Rows: one number per clause, as `Minimality.SATRow.decRow` reads it: 16 bit digits, low digit first: family + 1,
the number of parameters, the parameters, and a code for each literal, `2 i + (1 if negated)`.
-/

set_option maxRecDepth 100000
open Minimality.H16T.SAT Minimality.H29.SAT
namespace Minimality.H09.SAT

/-- Names, chunk 0. -/
noncomputable def namesCore0 : List W := prefix_terms% W V "
base fv 0 3 4 base ng fv 0 3 4 base ng kv 2 1 20 base fv 0 5 6 base ng fv 0 5 6 base ng kv 6 15 20 base fv 1 5 6 base
fv 6 0 2 base ng fv 6 0 2 base fv 2 3 4 base ng fv 1 5 6 base ng kv 1 3 7 base fv 3 1 3 base ng fv 3 1 3 base fv 3 2 5
base ng fv 3 2 5 base kv 2 5 13 base ng kv 2 5 13 base ng fv 4 0 4 base fv 4 0 4 base ng kv 6 16 19 base fv 3 3 5 base
ng fv 3 3 5 base kv 6 16 19 base ng fv 2 3 4 base fv 5 0 6 base ng fv 5 0 6 base ng fv 5 4 6 base fv 5 4 6 base fv 2 1
3 base ng fv 2 1 3 base fv 1 2 5 base ng fv 1 2 5 base fv 5 0 1 base ng fv 5 0 1 base gate T ng fv 0 3 6 T ng fv 1 2 5
base gate T fv 0 3 6 T fv 1 2 5 base fv 0 3 6 base gate F gate T fv 0 3 6 T fv 1 2 5 F gate T ng fv 0 3 6 T ng fv 1 2
5 base fv 4 5 6 base ng fv 4 5 6 base fv 5 0 4 base ng fv 5 0 4 base ng nv 0 3 5 base nv 0 3 5 base fv 0 3 5 base ng
fv 0 4 6 base ng fv 6 1 2 base ng fv 0 3 5 base gate T ng fv 0 4 6 T ng fv 3 2 5 base gate F gate T fv 0 4 6 T fv 3 2
5 F gate T ng fv 0 4 6 T ng fv 3 2 5 base gate T fv 3 2 5 T ng fv 0 4 6 base gate T fv 0 4 6 T ng fv 3 2 5 base gate F
gate T fv 0 4 6 T ng fv 3 2 5 F gate T fv 3 2 5 T ng fv 0 4 6 base gate T ng fv 0 5 6 T ng fv 3 3 5 base gate T fv 0 5
6 T fv 3 3 5 base gate F gate T fv 0 5 6 T fv 3 3 5 F gate T ng fv 0 5 6 T ng fv 3 3 5 base ng fv 3 1 2 base gate T fv
3 1 2 T ng fv 5 0 6 base fv 3 1 2 base gate F gate T fv 3 1 2 T ng fv 5 0 6 F gate T fv 5 0 6 T ng fv 3 1 2 base ng fv
4 0 6 base gate T nv 0 3 5 T ng fv 4 0 6 base gate T fv 4 0 6 T ng nv 0 3 5 base fv 4 0 6 base gate F gate T fv 4 0 6
T ng nv 0 3 5 F gate T nv 0 3 5 T ng fv 4 0 6 base ng fv 3 2 3 base fv 3 2 3 base gate T fv 4 4 6 T ng fv 0 3 5 base
fv 4 4 6 base gate T fv 0 3 5 T ng fv 4 4 6 base gate F gate T fv 0 3 5 T ng fv 4 4 6 F gate T fv 4 4 6 T ng fv 0 3 5
base gate T ng fv 3 3 5 T ng fv 6 1 2 base gate T fv 3 3 5 T fv 6 1 2 base gate F gate T fv 3 3 5 T fv 6 1 2 F gate T
ng fv 3 3 5 T ng fv 6 1 2 base gate T ng fv 1 5 6 T ng fv 5 0 6 base gate T fv 1 5 6 T fv 5 0 6 base gate F gate T fv
1 5 6 T fv 5 0 6 F gate T ng fv 1 5 6 T ng fv 5 0 6 base ng fv 3 1 5 base ng fv 4 4 6 base gate T fv 5 4 6 T ng fv 4 0
6 base gate T fv 4 0 6 T ng fv 5 4 6 base gate F gate T fv 4 0 6 T ng fv 5 4 6 F gate T fv 5 4 6 T ng fv 4 0 6 base
gate T ng fv 3 2 5 T ng fv 4 4 6 base gate T fv 3 2 5 T fv 4 4 6 base gate F gate T fv 3 2 5 T fv 4 4 6 F gate T ng fv
3 2 5 T ng fv 4 4 6 base gate T fv 4 4 6 T ng fv 3 2 5 base gate F gate T fv 3 2 5 T ng fv 4 4 6 F gate T fv 4 4 6 T
ng fv 3 2 5 base tp 1 13 base tq 1 13 base tp 1 15 base tq 1 15 base tp 1 16 base tq 1 16 base tp 1 24 base tp 2 13
base tq 2 13 base tp 2 15 base tq 2 15 base tp 2 20 base tq 2 20 base tp 2 24 base tq 2 24 base tq 3 15 base tp 5 12
base tq 5 12 base tp 5 13 base tq 5 13 base tp 5 15 base tq 5 15 base tp 5 16 base tq 5 16 base tp 5 19 base tq 5 19
base tp 6 15 base tq 6 15 base tp 7 11 base tq 7 11 base tp 11 13 base tq 11 13 base tq 11 24 base tp 13 15 base tq 13
15 base tp 13 16 base tq 13 16 base tp 13 20 base tq 13 20 base tq 13 24 base tp 15 16 base tq 15 16 base tq 15 19
base tq 15 24 base tp 15 25 base tq 15 25 base tp 16 20 base tq 16 20 base tp 16 24 base tq 16 24 base tp 16 25 base
tq 16 25 base tp 20 25 base tq 20 25 base tp 24 24 base tp 25 25 base tq 0 6 base tq 0 11 base tq 0 16 base tq 0 15
base tp 0 13 base tq 0 20 base tp 0 20 base gate T ng fv 2 1 4 T ng kv 2 5 13 base gate T fv 2 1 4 T kv 2 5 13 base
gate F gate T fv 2 1 4 T kv 2 5 13 F gate T ng fv 2 1 4 T ng kv 2 5 13 base gate T fv 2 1 4 T ng kv 2 5 13 base gate T
kv 2 5 13 T ng fv 2 1 4 base gate F gate T fv 2 1 4 T ng kv 2 5 13 F gate T kv 2 5 13 T ng fv 2 1 4 base gate T ng fv
2 3 4 T ng kv 2 5 13 base gate T fv 2 3 4 T kv 2 5 13 base gate F gate T fv 2 3 4 T kv 2 5 13 F gate T ng fv 2 3 4 T
ng kv 2 5 13 base gate T fv 2 3 4 T ng kv 2 5 13 base gate T kv 2 5 13 T ng fv 2 3 4 base gate F gate T fv 2 3 4 T ng
kv 2 5 13 F gate T kv 2 5 13 T ng fv 2 3 4 base gate T kv 2 5 13 T tp 0 16 base gate T ng kv 2 5 13 T tq 0 16 base
gate F gate T kv 2 5 13 T tp 0 16 F gate T ng kv 2 5 13 T tq 0 16 base gate T kv 2 5 13 T tp 0 18 base gate T ng kv 2
5 13 T tq 0 18 base gate F gate T kv 2 5 13 T tp 0 18 F gate T ng kv 2 5 13 T tq 0 18 base tp 0 2 base gate T kv 1 3 7
T tp 0 20 base gate T ng kv 1 3 7 T tq 0 20 base gate F gate T kv 1 3 7 T tp 0 20 F gate T ng kv 1 3 7 T tq 0 20 base
gate T ng fv 4 0 6 T tp 0 19 base gate T fv 4 0 6 T tq 0 19 base gate F gate T fv 4 0 6 T tq 0 19 F gate T ng fv 4 0 6
T tp 0 19 base tq 0 25 base tp 1 5 base tq 1 5 base tq 1 11 base tp 1 11 base fv 1 2 6 base gate T ng fv 1 2 5 T tp 1
11 base gate F gate T fv 1 2 5 T tq 1 11 F gate T ng fv 1 2 5 T tp 1 11 base gate T ng fv 1 2 5 T tp 1 16 base gate T
fv 1 2 5 T tq 1 16 base gate F gate T fv 1 2 5 T tq 1 16 F gate T ng fv 1 2 5 T tp 1 16 base gate T ng kv 2 5 13 T tp
1 11 base gate T kv 2 5 13 T tq 1 11 base gate F gate T kv 2 5 13 T tq 1 11 F gate T ng kv 2 5 13 T tp 1 11 base gate
T kv 2 5 13 T tp 1 15 base gate T ng kv 2 5 13 T tq 1 15 base gate F gate T kv 2 5 13 T tp 1 15 F gate T ng kv 2 5 13
T tq 1 15 base gate T kv 2 5 13 T tq 1 16 base gate T ng kv 2 5 13 T tp 1 16 base gate F gate T kv 2 5 13 T tq 1 16 F
gate T ng kv 2 5 13 T tp 1 16 base gate T kv 2 5 13 T tp 1 16 base gate T ng kv 2 5 13 T tq 1 16 base gate F gate T kv
2 5 13 T tp 1 16 F gate T ng kv 2 5 13 T tq 1 16 base gate F gate F gate T fv 2 1 4 T ng kv 2 5 13 F gate T kv 2 5 13
T ng fv 2 1 4 T tq 1 15"

/-- Names, chunk 1. -/
noncomputable def namesCore1 : List W := prefix_terms% W V "
base gate F gate F gate T fv 2 1 4 T kv 2 5 13 F gate T ng fv 2 1 4 T ng kv 2 5 13 T tp 1 15 base gate F gate F gate F
gate T fv 2 1 4 T kv 2 5 13 F gate T ng fv 2 1 4 T ng kv 2 5 13 T tp 1 15 F gate F gate F gate T fv 2 1 4 T ng kv 2 5
13 F gate T kv 2 5 13 T ng fv 2 1 4 T tq 1 15 base gate T ng fv 5 0 6 T tp 1 15 base gate T fv 5 0 6 T tq 1 15 base
gate F gate T fv 5 0 6 T tq 1 15 F gate T ng fv 5 0 6 T tp 1 15 base tq 1 25 base tp 1 25 base tq 1 26 base tp 2 5
base tp 2 11 base gate T ng fv 1 5 6 T tp 2 5 base gate F gate T fv 1 5 6 T tq 2 5 F gate T ng fv 1 5 6 T tp 2 5 base
gate T ng fv 1 2 5 T tp 2 11 base gate F gate T fv 1 2 5 T tq 2 11 F gate T ng fv 1 2 5 T tp 2 11 base gate T fv 1 2 5
T tp 2 11 base gate T ng fv 1 2 5 T tq 2 11 base tq 2 11 base gate F gate T fv 1 2 5 T tp 2 11 F gate T ng fv 1 2 5 T
tq 2 11 base tq 2 16 base gate T fv 1 5 6 T tp 2 13 base gate T ng fv 1 5 6 T tq 2 13 base gate F gate T fv 1 5 6 T tp
2 13 F gate T ng fv 1 5 6 T tq 2 13 base gate T ng fv 1 2 5 T tq 2 20 base gate F gate T fv 1 2 5 T tp 2 20 F gate T
ng fv 1 2 5 T tq 2 20 base gate T fv 1 5 6 T tp 2 16 base gate T ng fv 1 5 6 T tq 2 16 base gate F gate T fv 1 5 6 T
tp 2 16 F gate T ng fv 1 5 6 T tq 2 16 base gate T fv 5 0 1 T tq 2 20 base gate T ng fv 5 0 1 T tp 2 20 base gate F
gate T fv 5 0 1 T tq 2 20 F gate T ng fv 5 0 1 T tp 2 20 base tp 2 7 base gate T fv 5 0 4 T tp 2 16 base gate T ng fv
5 0 4 T tq 2 16 base gate F gate T fv 5 0 4 T tp 2 16 F gate T ng fv 5 0 4 T tq 2 16 base gate T fv 5 0 4 T tp 2 20
base gate T ng fv 5 0 4 T tq 2 20 base gate F gate T fv 5 0 4 T tp 2 20 F gate T ng fv 5 0 4 T tq 2 20 base gate T ng
fv 5 0 6 T tq 2 15 base gate T fv 5 0 6 T tp 2 15 base gate F gate T fv 5 0 6 T tp 2 15 F gate T ng fv 5 0 6 T tq 2 15
base tp 2 3 base tp 2 25 base tq 2 25 base tp 3 12 base tq 3 13 base tp 3 13 base tq 3 6 base tp 3 7 base tq 3 16 base
tq 3 9 base tp 3 11 base tq 3 20 base tp 3 14 base tq 3 19 base tq 3 18 base tp 3 5 base gate T ng fv 0 3 4 T tq 3 11
base tq 3 11 base gate T fv 0 3 4 T tp 3 11 base gate F gate T fv 0 3 4 T tp 3 11 F gate T ng fv 0 3 4 T tq 3 11 base
tp 3 20 base tp 3 16 base gate T fv 1 5 6 T tp 3 16 base gate T ng fv 1 5 6 T tq 3 16 base gate F gate T fv 1 5 6 T tp
3 16 F gate T ng fv 1 5 6 T tq 3 16 base gate T ng fv 2 3 4 T tq 3 13 base gate T fv 2 3 4 T tp 3 13 base gate F gate
T fv 2 3 4 T tp 3 13 F gate T ng fv 2 3 4 T tq 3 13 base gate T ng fv 3 3 5 T tp 3 20 base gate F gate T fv 3 3 5 T tq
3 20 F gate T ng fv 3 3 5 T tp 3 20 base gate T ng fv 5 0 6 T tq 3 15 base gate T fv 5 0 6 T tp 3 15 base gate F gate
T fv 5 0 6 T tp 3 15 F gate T ng fv 5 0 6 T tq 3 15 base gate T fv 5 4 6 T tq 3 13 base gate T ng fv 5 4 6 T tp 3 13
base gate F gate T fv 5 4 6 T tq 3 13 F gate T ng fv 5 4 6 T tp 3 13 base tp 3 22 base tq 3 24 base tq 3 25 base tq 4
11 base tp 4 16 base gate T ng fv 0 5 6 T tq 4 11 base gate T fv 0 5 6 T tp 4 11 base tp 4 11 base gate F gate T fv 0
5 6 T tp 4 11 F gate T ng fv 0 5 6 T tq 4 11 base tq 4 15 base tq 5 20 base tp 4 5 base tp 5 11 base tp 5 17 base tp 5
6 base tq 4 5 base gate T kv 2 5 13 T tp 1 5 base gate T ng kv 2 5 13 T tq 1 5 base gate F gate T kv 2 5 13 T tp 1 5 F
gate T ng kv 2 5 13 T tq 1 5 base gate T ng fv 0 3 6 T tq 5 15 base gate T fv 0 3 6 T tp 5 15 base gate F gate T fv 0
3 6 T tp 5 15 F gate T ng fv 0 3 6 T tq 5 15 base gate T fv 1 5 6 T tp 5 15 base gate T ng fv 1 5 6 T tq 5 15 base
gate F gate T fv 1 5 6 T tp 5 15 F gate T ng fv 1 5 6 T tq 5 15 base gate T ng fv 1 5 6 T tp 5 16 base gate F gate T
fv 1 5 6 T tq 5 16 F gate T ng fv 1 5 6 T tp 5 16 base gate T fv 1 5 6 T tq 5 18 base gate T ng fv 1 5 6 T tp 5 18
base tp 5 18 base gate F gate T fv 1 5 6 T tq 5 18 F gate T ng fv 1 5 6 T tp 5 18 base gate T fv 1 5 6 T tq 5 19 base
gate T ng fv 1 5 6 T tp 5 19 base gate F gate T fv 1 5 6 T tq 5 19 F gate T ng fv 1 5 6 T tp 5 19 base tp 0 5 base
gate T kv 2 5 13 T tq 5 16 base gate T ng kv 2 5 13 T tp 5 16 base gate F gate T kv 2 5 13 T tq 5 16 F gate T ng kv 2
5 13 T tp 5 16 base gate T kv 2 5 13 T tp 5 18 base gate T ng kv 2 5 13 T tq 5 18 base gate F gate T kv 2 5 13 T tp 5
18 F gate T ng kv 2 5 13 T tq 5 18 base gate T kv 2 5 13 T tq 5 20 base gate T ng kv 2 5 13 T tp 5 20 base gate F gate
T kv 2 5 13 T tq 5 20 F gate T ng kv 2 5 13 T tp 5 20 base gate T kv 2 1 20 T tq 5 16 base gate T ng kv 2 1 20 T tp 5
16 base gate F gate T kv 2 1 20 T tq 5 16 F gate T ng kv 2 1 20 T tp 5 16 base gate T ng fv 2 3 4 T tp 5 8 base gate T
fv 2 3 4 T tq 5 8 base gate F gate T fv 2 3 4 T tq 5 8 F gate T ng fv 2 3 4 T tp 5 8 base gate T fv 2 3 4 T tq 5 19
base gate T ng fv 2 3 4 T tp 5 19 base gate F gate T fv 2 3 4 T tq 5 19 F gate T ng fv 2 3 4 T tp 5 19 base tq 5 11
base tq 5 17 base gate T ng kv 6 16 19 T tp 5 15 base gate T kv 6 16 19 T tq 5 15 base gate F gate T kv 6 16 19 T tq 5
15 F gate T ng kv 6 16 19 T tp 5 15 base gate T ng kv 6 16 19 T tq 5 20 base gate T kv 6 16 19 T tp 5 20 base tp 5 20
base gate F gate T kv 6 16 19 T tp 5 20 F gate T ng kv 6 16 19 T tq 5 20 base gate T fv 5 0 4 T tq 5 15 base gate T ng
fv 5 0 4 T tp 5 15 base gate F gate T fv 5 0 4 T tq 5 15 F gate T ng fv 5 0 4 T tp 5 15 base tp 5 9 base tp 5 14 base
gate F gate T fv 2 1 4 T tp 5 15 F gate T ng fv 2 1 4 T tq 5 15 base tp 5 10 base gate T fv 4 4 6 T tq 5 11 base gate
T ng fv 4 4 6 T tp 5 11 base gate F gate T fv 4 4 6 T tq 5 11 F gate T ng fv 4 4 6 T tp 5 11 base gate T fv 4 5 6 T tp
5 15 base gate T ng fv 4 5 6 T tq 5 15 base gate F gate T fv 4 5 6 T tp 5 15 F gate T ng fv 4 5 6 T tq 5 15 base tp 5
24 base tp 5 25 base tp 5 7 base tq 5 29 base tp 6 8 base tp 6 7 base tp 6 11 base gate T kv 2 5 13 T tp 6 16 base
gate T ng kv 2 5 13 T tq 6 16 base gate F gate T kv 2 5 13 T tp 6 16 F gate T ng kv 2 5 13 T tq 6 16 base gate T kv 2
5 13 T tp 6 18 base gate T ng kv 2 5 13 T tq 6 18 base gate F gate T kv 2 5 13 T tp 6 18 F gate T ng kv 2 5 13 T tq 6
18 base tp 6 19 base tp 6 25 base tp 6 16 base tq 7 13 base tp 7 13 base tq 7 20 base tq 7 15 base gate T ng fv 1 5 6
T tq 7 18 base tq 7 18 base gate F gate T fv 1 5 6 T tp 7 18 F gate T ng fv 1 5 6 T tq 7 18 base gate T kv 2 5 13 T tq
7 20 base gate T ng kv 2 5 13 T tp 7 20 base gate F gate T kv 2 5 13 T tq 7 20 F gate T ng kv 2 5 13 T tp 7 20 base
gate T ng fv 5 0 1 T tp 7 11 base gate F gate T fv 5 0 1 T tq 7 11 F gate T ng fv 5 0 1 T tp 7 11 base gate T ng fv 5
0 1 T tq 7 13 base gate T fv 5 0 1 T tp 7 13 base gate F gate T fv 5 0 1 T tp 7 13 F gate T ng fv 5 0 1 T tq 7 13 base
tp 7 20 base tq 7 16 base tq 7 19 base gate T ng kv 6 16 19 T tp 7 20 base gate T kv 6 16 19 T tq 7 20 base gate F
gate T kv 6 16 19 T tq 7 20 F gate T ng kv 6 16 19 T tp 7 20 base gate T fv 4 5 6 T tq 7 16 base gate F gate T fv 4 5
6 T tq 7 16 F gate T ng fv 4 5 6 T tp 7 16 base tq 7 25 base tp 7 29 base gate T kv 1 3 7 T tq 8 20 base tq 8 20 base
gate T ng kv 1 3 7 T tp 8 20 base gate F gate T kv 1 3 7 T tq 8 20 F gate T ng kv 1 3 7 T tp 8 20 base tq 9 16 base
gate T fv 5 0 4 T tp 9 15 base gate T ng fv 5 0 4 T tq 9 15 base tq 9 15"

/-- Names, chunk 2. -/
noncomputable def namesCore2 : List W := prefix_terms% W V "
base gate F gate T fv 5 0 4 T tp 9 15 F gate T ng fv 5 0 4 T tq 9 15 base tq 9 25 base gate T ng fv 4 0 6 T tq 10 15
base tq 10 15 base gate T fv 4 0 6 T tp 10 15 base gate F gate T fv 4 0 6 T tp 10 15 F gate T ng fv 4 0 6 T tq 10 15
base tp 11 20 base tq 11 16 base tp 11 16 base tp 11 15 base tp 11 14 base gate T ng fv 1 2 5 T tq 11 15 base gate T
fv 1 2 5 T tp 11 15 base gate F gate T fv 1 2 5 T tp 11 15 F gate T ng fv 1 2 5 T tq 11 15 base gate T ng fv 1 2 5 T
tq 11 16 base gate F gate T fv 1 2 5 T tp 11 16 F gate T ng fv 1 2 5 T tq 11 16 base tq 11 20 base gate T kv 2 5 13 T
tp 11 20 base gate F gate T kv 2 5 13 T tp 11 20 F gate T ng kv 2 5 13 T tq 11 20 base tq 6 11 base tq 9 11 base tq 11
18 base gate T ng kv 6 16 19 T tp 11 20 base gate T kv 6 16 19 T tq 11 20 base gate F gate T kv 6 16 19 T tq 11 20 F
gate T ng kv 6 16 19 T tp 11 20 base tq 11 19 base tp 11 19 base gate T fv 3 2 3 T tq 7 11 base gate T ng fv 3 2 3 T
tp 7 11 base gate F gate T fv 3 2 3 T tq 7 11 F gate T ng fv 3 2 3 T tp 7 11 base gate T ng fv 3 2 5 T tp 11 15 base
gate T fv 3 2 5 T tq 11 15 base gate F gate T fv 3 2 5 T tq 11 15 F gate T ng fv 3 2 5 T tp 11 15 base gate T ng fv 4
0 6 T tq 11 19 base gate T fv 4 0 6 T tp 11 19 base gate F gate T fv 4 0 6 T tp 11 19 F gate T ng fv 4 0 6 T tq 11 19
base gate T fv 4 5 6 T tp 11 13 base gate T ng fv 4 5 6 T tq 11 13 base gate F gate T fv 4 5 6 T tp 11 13 F gate T ng
fv 4 5 6 T tq 11 13 base tp 11 22 base tq 11 15 base tp 11 25 base tp 0 11 base tq 11 25 base tp 12 15 base gate T kv
2 5 13 T tq 12 19 base gate T ng kv 2 5 13 T tp 12 19 base gate F gate T kv 2 5 13 T tq 12 19 F gate T ng kv 2 5 13 T
tp 12 19 base gate T ng lv 0 2 3 1 4 T tp 12 13 base ng lv 0 2 3 1 4 base gate T lv 0 2 3 1 4 T tq 12 13 base tq 12 13
base gate F gate T lv 0 2 3 1 4 T tq 12 13 F gate T ng lv 0 2 3 1 4 T tp 12 13 base gate T ng fv 5 4 6 T tq 12 15 base
gate T fv 5 4 6 T tp 12 15 base gate F gate T fv 5 4 6 T tp 12 15 F gate T ng fv 5 4 6 T tq 12 15 base tp 12 14 base
tp 13 14 base tp 13 18 base gate T ng fv 1 2 5 T tq 1 13 base gate T fv 1 2 5 T tp 1 13 base gate F gate T fv 1 2 5 T
tp 1 13 F gate T ng fv 1 2 5 T tq 1 13 base tq 8 13 base gate T ng fv 0 3 5 T tq 13 15 base gate T fv 0 3 5 T tp 13 15
base gate F gate T fv 0 3 5 T tp 13 15 F gate T ng fv 0 3 5 T tq 13 15 base gate T ng fv 0 3 5 T tp 13 15 base gate T
fv 0 3 5 T tq 13 15 base gate F gate T fv 0 3 5 T tq 13 15 F gate T ng fv 0 3 5 T tp 13 15 base gate T ng fv 0 3 4 T
tp 13 16 base gate F gate T fv 0 3 4 T tq 13 16 F gate T ng fv 0 3 4 T tp 13 16 base gate T ng fv 0 5 6 T tp 13 15
base gate T fv 0 5 6 T tq 13 15 base gate F gate T fv 0 5 6 T tq 13 15 F gate T ng fv 0 5 6 T tp 13 15 base gate T fv
0 5 6 T tp 13 16 base gate F gate T fv 0 5 6 T tp 13 16 F gate T ng fv 0 5 6 T tq 13 16 base gate T fv 1 2 5 T tq 11
13 base gate T ng fv 1 2 5 T tp 11 13 base gate F gate T fv 1 2 5 T tq 11 13 F gate T ng fv 1 2 5 T tp 11 13 base gate
T ng fv 1 2 5 T tq 13 16 base gate T fv 1 2 5 T tp 13 16 base gate F gate T fv 1 2 5 T tp 13 16 F gate T ng fv 1 2 5 T
tq 13 16 base gate T ng fv 1 2 5 T tp 13 20 base gate T fv 1 2 5 T tq 13 20 base gate F gate T fv 1 2 5 T tq 13 20 F
gate T ng fv 1 2 5 T tp 13 20 base gate T fv 1 5 6 T tq 13 16 base gate T ng fv 1 5 6 T tp 13 16 base gate F gate T fv
1 5 6 T tq 13 16 F gate T ng fv 1 5 6 T tp 13 16 base gate T fv 1 5 6 T tp 13 16 base gate T ng fv 1 5 6 T tq 13 16
base gate F gate T fv 1 5 6 T tp 13 16 F gate T ng fv 1 5 6 T tq 13 16 base tp 13 17 base gate T fv 2 1 4 T tp 13 15
base gate T ng fv 2 1 4 T tq 13 15 base gate F gate T fv 2 1 4 T tp 13 15 F gate T ng fv 2 1 4 T tq 13 15 base gate T
fv 2 3 4 T tq 13 19 base gate T ng fv 2 3 4 T tp 13 19 base tp 13 19 base gate F gate T fv 2 3 4 T tq 13 19 F gate T
ng fv 2 3 4 T tp 13 19 base tq 13 17 base gate T ng fv 3 2 3 T tq 13 15 base gate T fv 3 2 3 T tp 13 15 base gate F
gate T fv 3 2 3 T tp 13 15 F gate T ng fv 3 2 3 T tq 13 15 base gate T fv 5 0 4 T tp 13 19 base gate T ng fv 5 0 4 T
tq 13 19 base gate F gate T fv 5 0 4 T tp 13 19 F gate T ng fv 5 0 4 T tq 13 19 base gate T ng fv 3 2 5 T tq 13 16
base gate T fv 3 2 5 T tp 13 16 base gate F gate T fv 3 2 5 T tp 13 16 F gate T ng fv 3 2 5 T tq 13 16 base gate T ng
fv 4 0 5 T tp 13 15 base gate T fv 4 0 5 T tq 13 15 base gate F gate T fv 4 0 5 T tq 13 15 F gate T ng fv 4 0 5 T tp
13 15 base gate T fv 4 5 6 T tp 13 16 base gate F gate T fv 4 5 6 T tp 13 16 F gate T ng fv 4 5 6 T tq 13 16 base tp
13 23 base tq 13 25 base tp 13 25 base tq 13 28 base tp 13 28 base tq 13 29 base tq 14 16 base tp 14 16 base tq 15 20
base tp 15 20 base tp 14 15 base tq 15 18 base gate T ng fv 0 3 4 T tq 2 15 base gate T fv 0 3 4 T tp 2 15 base gate F
gate T fv 0 3 4 T tp 2 15 F gate T ng fv 0 3 4 T tq 2 15 base tp 15 17 base gate T fv 1 2 5 T tp 15 16 base gate F
gate T fv 1 2 5 T tp 15 16 F gate T ng fv 1 2 5 T tq 15 16 base gate T ng fv 1 2 5 T tp 15 16 base gate T fv 1 2 5 T
tq 15 16 base gate F gate T fv 1 2 5 T tq 15 16 F gate T ng fv 1 2 5 T tp 15 16 base gate T kv 2 5 13 T tp 15 20 base
gate T ng kv 2 5 13 T tq 15 20 base gate F gate T kv 2 5 13 T tp 15 20 F gate T ng kv 2 5 13 T tq 15 20 base gate T ng
fv 2 3 4 T tq 11 15 base gate T fv 2 3 4 T tp 11 15 base gate F gate T fv 2 3 4 T tp 11 15 F gate T ng fv 2 3 4 T tq
11 15 base gate T fv 2 3 4 T tq 15 16 base gate T ng fv 2 3 4 T tp 15 16 base gate F gate T fv 2 3 4 T tq 15 16 F gate
T ng fv 2 3 4 T tp 15 16 base gate T fv 5 0 4 T tp 15 16 base gate T ng fv 5 0 4 T tq 15 16 base gate F gate T fv 5 0
4 T tp 15 16 F gate T ng fv 5 0 4 T tq 15 16 base tp 4 15 base gate T ng fv 4 0 6 T tq 15 20 base gate F gate T fv 4 0
6 T tp 15 20 F gate T ng fv 4 0 6 T tq 15 20 base gate F gate F gate T fv 2 3 4 T kv 2 5 13 F gate T ng fv 2 3 4 T ng
kv 2 5 13 T tp 15 16 base gate F gate F gate T fv 2 3 4 T ng kv 2 5 13 F gate T kv 2 5 13 T ng fv 2 3 4 T tq 15 16
base gate F gate F gate F gate T fv 2 3 4 T kv 2 5 13 F gate T ng fv 2 3 4 T ng kv 2 5 13 T tp 15 16 F gate F gate F
gate T fv 2 3 4 T ng kv 2 5 13 F gate T kv 2 5 13 T ng fv 2 3 4 T tq 15 16 base tq 15 22 base tp 15 26 base tp 15 28
base tq 15 28 base tp 9 16 base tp 16 18 base tp 10 16 base gate T ng fv 0 3 5 T tq 9 16 base gate T fv 0 3 5 T tp 9
16 base gate F gate T fv 0 3 5 T tp 9 16 F gate T ng fv 0 3 5 T tq 9 16 base tq 16 18 base gate F gate T fv 1 2 5 T tq
16 20 F gate T ng fv 1 2 5 T tp 16 20 base gate T kv 2 5 13 T tp 16 20 base gate T ng kv 2 5 13 T tq 16 20 base gate F
gate T kv 2 5 13 T tp 16 20 F gate T ng kv 2 5 13 T tq 16 20 base gate T fv 2 1 3 T tq 16 20 base gate T ng fv 2 1 3 T
tp 16 20 base gate F gate T fv 2 1 3 T tq 16 20 F gate T ng fv 2 1 3 T tp 16 20 base gate T fv 2 3 4 T tp 16 20 base
gate T ng fv 2 3 4 T tq 16 20 base gate F gate T fv 2 3 4 T tp 16 20 F gate T ng fv 2 3 4 T tq 16 20 base tp 16 19
base gate T ng fv 3 3 5 T tq 16 18 base gate T fv 3 3 5 T tp 16 18 base gate F gate T fv 3 3 5 T tp 16 18 F gate T ng
fv 3 3 5 T tq 16 18 base tq 17 20 base tq 18 20 base tq 14 18 base tp 18 24 base tq 4 20 base tp 9 20 base tp 17 20
base gate T fv 1 5 6 T tp 5 20 base gate T ng fv 1 5 6 T tq 5 20 base gate F gate T fv 1 5 6 T tp 5 20 F gate T ng fv
1 5 6 T tq 5 20 base tq 10 20 base gate T fv 4 5 6 T tp 13 20 base gate T ng fv 4 5 6 T tq 13 20 base gate F gate T fv
4 5 6 T tp 13 20 F gate T ng fv 4 5 6 T tq 13 20 base gate T fv 4 5 6 T tp 16 20 base gate T ng fv 4 5 6 T tq 16 20
base gate F gate T fv 4 5 6 T tp 16 20 F gate T ng fv 4 5 6 T tq 16 20 base tq 6 20 base tp 24 25 base tp 0 25 base tp
10 25 base tp 7 25"

/-- Names, chunk 3. -/
noncomputable def namesCore3 : List W := prefix_terms% W V "
base tp 9 25 base gate T fv 5 0 1 T tq 2 25 base gate T ng fv 5 0 1 T tp 2 25 base gate F gate T fv 5 0 1 T tq 2 25 F
gate T ng fv 5 0 1 T tp 2 25 base gate T ng fv 1 2 5 T tp 16 25 base gate T fv 1 2 5 T tq 16 25 base gate F gate T fv
1 2 5 T tq 16 25 F gate T ng fv 1 2 5 T tp 16 25 base gate T fv 1 5 6 T tq 16 25 base gate T ng fv 1 5 6 T tp 16 25
base gate F gate T fv 1 5 6 T tq 16 25 F gate T ng fv 1 5 6 T tp 16 25 base gate T fv 1 5 6 T tp 16 25 base gate T ng
fv 1 5 6 T tq 16 25 base gate F gate T fv 1 5 6 T tp 16 25 F gate T ng fv 1 5 6 T tq 16 25 base gate T fv 1 5 6 T tp
19 25 base gate T ng fv 1 5 6 T tq 19 25 base tq 19 25 base gate F gate T fv 1 5 6 T tp 19 25 F gate T ng fv 1 5 6 T
tq 19 25 base gate T kv 2 5 13 T tp 20 25 base gate T ng kv 2 5 13 T tq 20 25 base gate F gate T kv 2 5 13 T tp 20 25
F gate T ng kv 2 5 13 T tq 20 25 base tq 5 25 base gate T ng lv 0 2 3 1 5 T tp 6 25 base gate T lv 0 2 3 1 5 T tq 6 25
base tq 6 25 base gate F gate T lv 0 2 3 1 5 T tq 6 25 F gate T ng lv 0 2 3 1 5 T tp 6 25 base gate T fv 2 3 4 T tp 3
25 base gate T ng fv 2 3 4 T tq 3 25 base gate F gate T fv 2 3 4 T tp 3 25 F gate T ng fv 2 3 4 T tq 3 25 base tq 4 25
base gate T ng lv 0 2 4 3 6 T tp 5 25 base gate T lv 0 2 4 3 6 T tq 5 25 base gate F gate T lv 0 2 4 3 6 T tq 5 25 F
gate T ng lv 0 2 4 3 6 T tp 5 25 base tp 17 25 base tq 8 25 base gate T ng lv 0 2 3 1 4 T tq 6 25 base gate F gate T
lv 0 2 3 1 4 T tp 6 25 F gate T ng lv 0 2 3 1 4 T tq 6 25 base tp 12 25 base gate T ng fv 5 0 4 T tq 2 25 base gate T
fv 5 0 4 T tp 2 25 base gate F gate T fv 5 0 4 T tp 2 25 F gate T ng fv 5 0 4 T tq 2 25 base gate T ng fv 3 3 5 T tp
15 25 base gate F gate T fv 3 3 5 T tq 15 25 F gate T ng fv 3 3 5 T tp 15 25 base gate T fv 5 0 4 T tq 15 25 base gate
T ng fv 5 0 4 T tp 15 25 base gate F gate T fv 5 0 4 T tq 15 25 F gate T ng fv 5 0 4 T tp 15 25 base tp 3 25 base tp 0
29 base tp 8 29 base tp 3 29 base tp 15 29 base gate T tp 0 2 T tp 2 13 base gate F gate T tp 0 2 T tp 2 13 F gate T
tq 0 2 T tq 2 13 base ng kv 1 2 13 base gate T tp 0 11 T tp 7 13 base gate F gate T tp 0 11 T tp 7 13 F gate T tq 0 11
T tq 7 13 base gate T tq 0 13 T tq 7 11 base gate T tp 0 13 T tp 7 11 base gate F gate T tp 0 13 T tp 7 11 F gate T tq
0 13 T tq 7 11 base ng kv 1 11 13 base gate T tp 5 15 T tq 2 19 base gate T tp 2 19 T tq 5 15 base gate F gate T tp 2
19 T tq 5 15 F gate T tp 5 15 T tq 2 19 base gate T tp 5 15 T tq 7 17 base gate T tp 7 17 T tq 5 15 base gate F gate T
tp 5 15 T tq 7 17 F gate T tp 7 17 T tq 5 15 base gate T tp 13 15 T tq 7 19 base gate T tp 7 19 T tq 13 15 base gate F
gate T tp 7 19 T tq 13 15 F gate T tp 13 15 T tq 7 19 base ng kv 1 2 15 base gate T ng kv 1 7 11 T tq 2 25 base gate T
kv 1 7 11 T tp 2 25 base gate F gate T kv 1 7 11 T tp 2 25 F gate T ng kv 1 7 11 T tq 2 25 base gate T kv 1 2 11 T tp
7 25 base kv 1 2 11 base gate F gate T kv 1 2 11 T tp 7 25 F gate T ng kv 1 2 11 T tq 7 25 base gate T ng kv 1 2 7 T
tq 11 25 base gate T kv 1 2 7 T tp 11 25 base gate F gate T kv 1 2 7 T tp 11 25 F gate T ng kv 1 2 7 T tq 11 25 base
gate T ng kv 1 11 12 T tq 2 25 base gate T kv 1 11 12 T tp 2 25 base gate F gate T kv 1 11 12 T tp 2 25 F gate T ng kv
1 11 12 T tq 2 25 base gate T kv 1 2 12 T tq 11 25 base gate T ng kv 1 2 12 T tp 11 25 base gate F gate T kv 1 2 12 T
tq 11 25 F gate T ng kv 1 2 12 T tp 11 25 base gate T ng kv 1 2 11 T tp 12 25 base ng kv 1 2 11 base gate F gate T kv
1 2 11 T tq 12 25 F gate T ng kv 1 2 11 T tp 12 25 base gate T ng kv 1 13 15 T tq 11 25 base gate T kv 1 13 15 T tp 11
25 base gate F gate T kv 1 13 15 T tp 11 25 F gate T ng kv 1 13 15 T tq 11 25 base gate T kv 1 11 15 T tq 13 25 base
gate T ng kv 1 11 15 T tp 13 25 base ng kv 1 11 15 base gate F gate T kv 1 11 15 T tq 13 25 F gate T ng kv 1 11 15 T
tp 13 25 base gate T ng kv 1 11 13 T tp 15 25 base gate F gate T kv 1 11 13 T tq 15 25 F gate T ng kv 1 11 13 T tp 15
25 z0 1 2 rh 1 2 11 T ka 1 2 5 T ka 1 2 5 F base kv 1 2 15 rh 1 11 2 T base gate T tp 0 19 T tq 5 15 base gate T tp 5
15 T tq 0 19 base gate F gate T tp 0 19 T tq 5 15 F gate T tp 5 15 T tq 0 19 base gate T tq 5 15 T tq 17 19 base gate
T tp 5 15 T tp 17 19 base gate F gate T tp 5 15 T tp 17 19 F gate T tq 5 15 T tq 17 19 base kv 5 5 15 base kv 5 11 15
base gate T tp 11 13 T tq 11 16 base gate F gate T tp 11 13 T tq 11 16 F gate T tp 11 16 T tq 11 13 base gate T tp 5
11 T tq 11 16 base gate F gate T tp 5 11 T tq 11 16 F gate T tp 11 16 T tq 5 11 base ng kv 5 5 11 base kv 5 11 13 base
gate T tq 5 13 T tq 13 16 base gate T tp 5 13 T tp 13 16 base gate F gate T tp 5 13 T tp 13 16 F gate T tq 5 13 T tq
13 16 base kv 5 5 13 base gate T tp 15 16 T tq 5 13 base gate T tp 5 13 T tq 15 16 base gate F gate T tp 5 13 T tq 15
16 F gate T tp 15 16 T tq 5 13 base gate T tq 5 16 T tq 13 15 base gate T tp 5 16 T tp 13 15 base gate F gate T tp 5
16 T tp 13 15 F gate T tq 5 16 T tq 13 15 base gate T tp 5 16 T tq 13 15 base gate T tp 13 15 T tq 5 16 base gate F
gate T tp 5 16 T tq 13 15 F gate T tp 13 15 T tq 5 16 base ng kv 5 5 15 base kv 5 12 15 base gate T tq 13 15 T tq 13
16 base gate T tp 13 15 T tp 13 16 base gate F gate T tp 13 15 T tp 13 16 F gate T tq 13 15 T tq 13 16 base kv 5 13 15
base gate T tq 13 16 T tq 15 16 base gate T tp 13 16 T tp 15 16 base gate F gate T tp 13 16 T tp 15 16 F gate T tq 13
16 T tq 15 16 base ng kv 5 15 16 base gate T ng kv 5 13 16 T tq 5 16 base gate T kv 5 13 16 T tp 5 16 base gate F gate
T kv 5 13 16 T tp 5 16 F gate T ng kv 5 13 16 T tq 5 16 base gate T kv 5 5 16 T tq 13 16 base gate T ng kv 5 5 16 T tp
13 16 base gate F gate T kv 5 5 16 T tq 13 16 F gate T ng kv 5 5 16 T tp 13 16 base ng kv 5 5 13 base ng kv 5 15 18 rh
5 13 5 T z0 5 15 ka 5 15 2 F ka 5 15 3 T ka 5 15 3 F base kv 6 5 7 base gate T tq 5 15 T tq 13 16 base gate T tp 5 15
T tp 13 16 base gate F gate T tp 5 15 T tp 13 16 F gate T tq 5 15 T tq 13 16 base kv 6 5 13 base gate T tq 5 15 T tq
15 16 base gate T tp 5 15 T tp 15 16 base gate F gate T tp 5 15 T tp 15 16 F gate T tq 5 15 T tq 15 16 base ng kv 6 5
15 base ng kv 6 7 13 base gate T tq 13 15 T tq 15 16 base gate T tp 13 15 T tp 15 16 base gate F gate T tp 13 15 T tp
15 16 F gate T tq 13 15 T tq 15 16 base ng kv 6 13 15 base gate T tp 5 17 T tq 7 15 base gate F gate T tp 5 17 T tq 7
15 F gate T tp 7 15 T tq 5 17 base gate T tp 13 17 T tq 5 15 base gate T tp 5 15 T tq 13 17 base gate F gate T tp 5 15
T tq 13 17 F gate T tp 13 17 T tq 5 15 base gate T tq 5 17 T tq 13 15 base gate T tp 5 17 T tp 13 15 base gate F gate
T tp 5 17 T tp 13 15 F gate T tq 5 17 T tq 13 15 base ng kv 6 5 13 base gate T tp 13 17 T tp 15 17 base gate F gate T
tp 13 17 T tp 15 17 F gate T tq 13 17 T tq 15 17 base ng kv 6 13 17 base gate T tp 5 19 T tq 0 15 base gate F gate T
tp 0 15 T tq 5 19 F gate T tp 5 19 T tq 0 15 base ng kv 6 0 5 base gate T tp 5 19 T tq 2 15 base gate F gate T tp 2 15
T tq 5 19 F gate T tp 5 19 T tq 2 15 base ng kv 6 2 5 base gate T tp 5 19 T tp 15 17 base gate F gate T tp 5 19 T tp
15 17 F gate T tq 5 19 T tq 15 17 base ng kv 6 5 17 base gate T tp 13 19 T tq 7 15 base gate F gate T tp 7 15 T tq 13
19 F gate T tp 13 19 T tq 7 15 z0 6 5 rh 6 5 13 T ka 6 5 1 T z0 6 13 ka 6 13 1 T base gate F kv 1 2 11 F ng kv 1 2 11
wgate T base gate F kv 1 2 11 F ng kv 1 2 11 T rh 1 2 11 T wgate F base ng kv 1 2 11 F wgate T base gate F kv 1 2 11 F
ng kv 1 2 11 T rh 1 2 11 T wgate F base ng kv 1 2 15 F wgate T base gate F kv 1 2 15 F ng kv 1 2 15 T rh 1 2 15 T
wgate F base tp 0 2 F wgate T base gate F tp 0 2 F tq 0 2 T ka 1 2 0 T wgate F base tq 2 24 F wgate T base gate F tp 2
24 F tq 2 24 T ka 1 2 2 F"

/-- Names, chunk 4. -/
noncomputable def namesCore4 : List W := prefix_terms% W V "
wgate F base tp 2 3 F wgate T base gate F tp 2 3 F tq 2 3 T ka 1 2 3 F wgate F base tp 2 7 F wgate T base gate F tp 2
7 F tq 2 7 T ka 1 2 4 T base gate F tp 2 25 F tq 2 25 wgate T base gate F tp 2 25 F tq 2 25 T ka 1 2 5 F wgate F base
tq 2 25 F wgate T base gate F tp 2 25 F tq 2 25 T ka 1 2 5 F wgate F base tq 2 15 F wgate T base gate F tp 2 15 F tq 2
15 T ka 1 2 6 F base gate F tp 5 15 F tq 5 15 base gate F tp 13 15 F tq 13 15 base gate F tp 15 28 F tq 15 28 wgate F
base kv 5 5 15 F wgate T base gate F kv 5 5 15 F ng kv 5 5 15 T rh 5 15 5 T wgate F base kv 5 11 15 F wgate T base
gate F kv 5 11 15 F ng kv 5 11 15 T rh 5 15 11 T wgate F base kv 5 12 15 F wgate T base gate F kv 5 12 15 F ng kv 5 12
15 T rh 5 15 12 T wgate F base tq 15 22 F wgate T base gate F tp 15 22 F tq 15 22 T ka 5 15 0 T wgate F base tq 15 25
F wgate T base gate F tp 15 25 F tq 15 25 T ka 5 15 1 T wgate T base gate F tp 13 15 F tq 13 15 T ka 5 15 2 F wgate F
base tq 13 15 F wgate T base gate F tp 13 15 F tq 13 15 T ka 5 15 2 F wgate T base gate F tp 15 28 F tq 15 28 T ka 5
15 3 F wgate F base tp 15 28 F wgate T base gate F tp 15 28 F tq 15 28 T ka 5 15 3 F wgate T base gate F tp 15 28 F tq
15 28 T ka 5 15 3 T wgate F base tq 15 28 F wgate T base gate F tp 15 28 F tq 15 28 T ka 5 15 3 T wgate F base tq 11
15 F wgate T base gate F tp 11 15 F tq 11 15 T ka 5 15 4 T wgate F base tp 15 16 F wgate T base gate F tp 15 16 F tq
15 16 T ka 5 15 6 F base gate F kv 6 5 13 F ng kv 6 5 13 wgate T base gate F kv 6 5 13 F ng kv 6 5 13 T rh 6 5 13 T
wgate T base gate F tp 5 15 F tq 5 15 T ka 6 5 1 T wgate F base ng kv 6 0 5 F wgate T base gate F kv 6 0 5 F ng kv 6 0
5 T rh 6 5 0 T wgate F base ng kv 6 2 5 F wgate T base gate F kv 6 2 5 F ng kv 6 2 5 T rh 6 5 2 T wgate F base kv 6 5
7 F wgate T base gate F kv 6 5 7 F ng kv 6 5 7 T rh 6 5 7 T wgate F base kv 6 5 13 F wgate T base gate F kv 6 5 13 F
ng kv 6 5 13 T rh 6 5 13 T wgate F base tp 5 23 F wgate T base gate F tp 5 23 F tq 5 23 T ka 6 5 0 T wgate F base tp 5
15 F wgate T base gate F tp 5 15 F tq 5 15 T ka 6 5 1 T wgate F base tq 5 20 F wgate T base gate F tp 5 20 F tq 5 20 T
ka 6 5 2 T wgate F base tp 5 19 F wgate T base gate F tp 5 19 F tq 5 19 T ka 6 5 3 T wgate F base tq 5 29 F wgate T
base gate F tp 5 29 F tq 5 29 T ka 6 5 4 F wgate F base tp 5 16 F wgate T base gate F tp 5 16 F tq 5 16 T ka 6 5 5 F
wgate T base gate F tp 13 15 F tq 13 15 T ka 6 13 1 T wgate F base ng kv 6 7 13 F wgate T base gate F kv 6 7 13 F ng
kv 6 7 13 T rh 6 13 7 T wgate F base tp 13 23 F wgate T base gate F tp 13 23 F tq 13 23 T ka 6 13 0 T wgate F base tp
13 15 F wgate T base gate F tp 13 15 F tq 13 15 T ka 6 13 1 T wgate F base tq 13 20 F wgate T base gate F tp 13 20 F
tq 13 20 T ka 6 13 2 T wgate F base tp 13 19 F wgate T base gate F tp 13 19 F tq 13 19 T ka 6 13 3 T wgate F base tq
13 29 F wgate T base gate F tp 13 29 F tq 13 29 T ka 6 13 4 F wgate F base tp 13 16 F wgate T base gate F tp 13 16 F
tq 13 16 T ka 6 13 5 F base tpv 1 5 0 base yv 1 1 5 2 3 base yv 1 2 3 1 5 base fail 1 [ 1 2 5 3 ] base yv 3 1 5 2 6
base yv 3 2 6 1 5 base yv 3 1 5 2 4 base yv 3 2 4 1 5 base yv 3 1 5 2 3 base yv 3 2 3 1 5 base yv 3 1 6 2 4 base yv 3
2 4 1 6 base yv 3 1 6 2 3 base yv 3 2 3 1 6 base yv 3 1 4 2 3 base yv 3 2 3 1 4 base yv 3 1 6 5 4 base yv 3 5 4 1 6
base yv 3 1 6 5 3 base yv 3 5 3 1 6 base yv 3 1 4 5 3 base yv 3 5 3 1 4 base yv 3 1 4 6 3 base yv 3 6 3 1 4 base yv 3
2 6 5 4 base yv 3 5 4 2 6 base yv 3 2 6 5 3 base yv 3 5 3 2 6 base yv 3 2 4 5 3 base yv 3 5 3 2 4 base yv 3 2 4 6 3
base yv 3 6 3 2 4 base yv 3 5 4 6 3 base yv 3 6 3 5 4 base fail 3 [ 1 2 5 6 4 3 ] base tpv 3 26 16 base yv 5 1 5 2 6
base yv 5 2 6 1 5 base yv 5 1 5 2 4 base yv 5 2 4 1 5 base yv 5 1 5 2 3 base yv 5 2 3 1 5 base yv 5 1 6 2 4 base yv 5
2 4 1 6 base yv 5 1 6 2 3 base yv 5 2 3 1 6 base yv 5 1 4 2 3 base yv 5 2 3 1 4 base yv 5 1 6 5 4 base yv 5 5 4 1 6
base yv 5 1 6 5 3 base yv 5 5 3 1 6 base yv 5 1 4 5 3 base yv 5 5 3 1 4 base yv 5 1 4 6 3 base yv 5 6 3 1 4 base yv 5
2 6 5 4 base yv 5 5 4 2 6 base yv 5 2 6 5 3 base yv 5 5 3 2 6 base yv 5 2 4 5 3 base yv 5 5 3 2 4 base yv 5 2 4 6 3
base yv 5 6 3 2 4 base yv 5 5 4 6 3 base yv 5 6 3 5 4 base fail 5 [ 1 2 5 6 4 3 ] base tpv 5 12 0 base yv 5 2 4 3 6
base yv 5 3 6 2 4 base yv 5 2 4 3 5 base yv 5 3 5 2 4 base yv 5 2 6 3 5 base yv 5 3 5 2 6 base yv 5 2 6 4 5 base yv 5
4 5 2 6 base yv 5 3 6 4 5 base yv 5 4 5 3 6 base fail 5 [ 2 3 4 6 5 ] base tpv 5 28 0 base yv 5 0 3 2 4 base yv 5 2 4
0 3 base yv 5 0 3 2 6 base yv 5 2 6 0 3 base yv 5 0 4 2 6 base yv 5 2 6 0 4 base yv 5 0 4 3 6 base yv 5 3 6 0 4 base
yv 5 2 4 3 6 base yv 5 3 6 2 4 base fail 5 [ 0 2 3 4 6 ] base yv 5 0 3 2 4 base yv 5 2 4 0 3 base fail 5 [ 0 2 3 4 ]
base tpv 5 28 16 base yv 5 3 6 4 5 base yv 5 4 5 3 6 base fail 5 [ 3 4 6 5 ] base yv 5 0 3 4 5 base yv 5 4 5 0 3 base
yv 5 0 3 4 6 base yv 5 4 6 0 3 base yv 5 0 5 4 6 base yv 5 4 6 0 5 base yv 5 0 5 3 6 base yv 5 3 6 0 5 base yv 5 4 5 3
6 base yv 5 3 6 4 5 base fail 5 [ 0 4 3 5 6 ] base tpv 5 44 8 base tpv 5 44 32 base tpv 5 44 0 base yv 6 0 3 2 4 base
yv 6 2 4 0 3 base fail 6 [ 0 2 3 4 ] base tpv 6 25 8 base yv 6 0 3 1 4 base yv 6 1 4 0 3 base yv 6 0 3 1 6 base yv 6 1
6 0 3 base yv 6 0 4 1 6 base yv 6 1 6 0 4 base yv 6 0 4 3 6 base yv 6 3 6 0 4 base yv 6 1 4 3 6 base yv 6 3 6 1 4 base
fail 6 [ 0 1 3 4 6 ] base tpv 7 18 0 base yv 7 2 4 3 6 base yv 7 3 6 2 4 base yv 7 2 4 3 5 base yv 7 3 5 2 4 base yv 7
2 6 3 5 base yv 7 3 5 2 6 base yv 7 2 6 4 5 base yv 7 4 5 2 6 base yv 7 3 6 4 5 base yv 7 4 5 3 6 base fail 7 [ 2 3 4
6 5 ] base yv 9 0 3 2 4 base yv 9 2 4 0 3 base fail 9 [ 0 2 3 4 ] base yv 11 0 2 1 5 base yv 11 1 5 0 2 base yv 11 0 2
1 6 base yv 11 1 6 0 2 base yv 11 0 5 1 6 base yv 11 1 6 0 5 base yv 11 0 5 2 6 base yv 11 2 6 0 5 base yv 11 1 5 2 6
base yv 11 2 6 1 5 base fail 11 [ 0 1 2 5 6 ] base tpv 11 48 0 base yv 11 0 2 1 5 base yv 11 1 5 0 2 base yv 11 0 2 1
6"

/-- Names, chunk 5. -/
noncomputable def namesCore5 : List W := prefix_terms% W V "
base yv 11 1 6 0 2 base yv 11 0 2 1 4 base yv 11 1 4 0 2 base yv 11 0 5 1 6 base yv 11 1 6 0 5 base yv 11 0 5 1 4 base
yv 11 1 4 0 5 base yv 11 0 6 1 4 base yv 11 1 4 0 6 base yv 11 0 5 2 6 base yv 11 2 6 0 5 base yv 11 0 5 2 4 base yv
11 2 4 0 5 base yv 11 0 6 2 4 base yv 11 2 4 0 6 base yv 11 0 6 5 4 base yv 11 5 4 0 6 base yv 11 1 5 2 6 base yv 11 2
6 1 5 base yv 11 1 5 2 4 base yv 11 2 4 1 5 base yv 11 1 6 2 4 base yv 11 2 4 1 6 base yv 11 1 6 5 4 base yv 11 5 4 1
6 base yv 11 2 6 5 4 base yv 11 5 4 2 6 base fail 11 [ 0 1 2 5 6 4 ] base tpv 11 56 48 base tpv 11 56 0 base tpv 13 36
0 base yv 13 0 3 1 2 base yv 13 1 2 0 3 base fail 13 [ 0 1 3 2 ] base tpv 13 38 36 base yv 13 0 3 2 4 base yv 13 2 4 0
3 base fail 13 [ 0 2 3 4 ] base yv 13 3 6 4 5 base yv 13 4 5 3 6 base fail 13 [ 3 4 6 5 ] base yv 14 0 5 2 3 base yv
14 2 3 0 5 base yv 14 0 5 2 4 base yv 14 2 4 0 5 base yv 14 0 3 2 4 base yv 14 2 4 0 3 base yv 14 0 3 5 4 base yv 14 5
4 0 3 base yv 14 2 3 5 4 base yv 14 5 4 2 3 base fail 14 [ 0 2 5 3 4 ] base yv 15 1 5 2 3 base yv 15 2 3 1 5 base fail
15 [ 1 2 5 3 ] base tpv 15 66 0 base yv 15 0 5 2 6 base yv 15 2 6 0 5 base yv 15 0 5 2 4 base yv 15 2 4 0 5 base yv 15
0 6 2 4 base yv 15 2 4 0 6 base yv 15 0 6 5 4 base yv 15 5 4 0 6 base yv 15 2 6 5 4 base yv 15 5 4 2 6 base fail 15 [
0 2 5 6 4 ] base tpv 15 67 64 base yv 15 0 5 2 3 base yv 15 2 3 0 5 base yv 15 0 5 2 4 base yv 15 2 4 0 5 base yv 15 0
3 2 4 base yv 15 2 4 0 3 base yv 15 0 3 5 4 base yv 15 5 4 0 3 base yv 15 2 3 5 4 base yv 15 5 4 2 3 base fail 15 [ 0
2 5 3 4 ] base tpv 15 66 64 base yv 15 0 3 1 5 base yv 15 1 5 0 3 base yv 15 0 3 1 6 base yv 15 1 6 0 3 base yv 15 0 5
1 6 base yv 15 1 6 0 5 base yv 15 0 5 3 6 base yv 15 3 6 0 5 base yv 15 1 5 3 6 base yv 15 3 6 1 5 base fail 15 [ 0 1
3 5 6 ] base tpv 15 70 4 base yv 16 0 2 1 5 base yv 16 1 5 0 2 base yv 16 0 2 1 6 base yv 16 1 6 0 2 base yv 16 0 2 1
4 base yv 16 1 4 0 2 base yv 16 0 5 1 6 base yv 16 1 6 0 5 base yv 16 0 5 1 4 base yv 16 1 4 0 5 base yv 16 0 6 1 4
base yv 16 1 4 0 6 base yv 16 0 5 2 6 base yv 16 2 6 0 5 base yv 16 0 5 2 4 base yv 16 2 4 0 5 base yv 16 0 6 2 4 base
yv 16 2 4 0 6 base yv 16 0 6 5 4 base yv 16 5 4 0 6 base yv 16 1 5 2 6 base yv 16 2 6 1 5 base yv 16 1 5 2 4 base yv
16 2 4 1 5 base yv 16 1 6 2 4 base yv 16 2 4 1 6 base yv 16 1 6 5 4 base yv 16 5 4 1 6 base yv 16 2 6 5 4 base yv 16 5
4 2 6 base fail 16 [ 0 1 2 5 6 4 ] base tpv 16 96 0 base yv 16 0 5 2 6 base yv 16 2 6 0 5 base yv 16 0 5 2 4 base yv
16 2 4 0 5 base yv 16 0 6 2 4 base yv 16 2 4 0 6 base yv 16 0 6 5 4 base yv 16 5 4 0 6 base yv 16 2 6 5 4 base yv 16 5
4 2 6 base fail 16 [ 0 2 5 6 4 ] base tpv 16 97 96 base yv 16 0 3 2 4 base yv 16 2 4 0 3 base fail 16 [ 0 2 3 4 ] base
yv 16 0 2 1 5 base yv 16 1 5 0 2 base yv 16 0 2 1 6 base yv 16 1 6 0 2 base yv 16 0 5 1 6 base yv 16 1 6 0 5 base yv
16 0 5 2 6 base yv 16 2 6 0 5 base yv 16 1 5 2 6 base yv 16 2 6 1 5 base fail 16 [ 0 1 2 5 6 ] base tpv 16 104 0 base
yv 16 0 5 2 6 base yv 16 2 6 0 5 base fail 16 [ 0 2 5 6 ] base tpv 16 105 104 base tpv 20 68 0 base yv 20 1 5 2 3 base
yv 20 2 3 1 5 base fail 20 [ 1 2 5 3 ] base tpv 20 84 16 base yv 20 0 3 1 5 base yv 20 1 5 0 3 base yv 20 0 3 1 6 base
yv 20 1 6 0 3 base yv 20 0 5 1 6 base yv 20 1 6 0 5 base yv 20 0 5 3 6 base yv 20 3 6 0 5 base yv 20 1 5 3 6 base yv
20 3 6 1 5 base fail 20 [ 0 1 3 5 6 ] base tpv 20 69 64 base tpv 20 68 64 base tpv 20 70 4 base yv 22 0 3 2 4 base yv
22 2 4 0 3 base fail 22 [ 0 2 3 4 ] base tpv 22 33 32 base tpv 24 6 0 base tpv 24 22 4 base yv 24 0 3 2 4 base yv 24 2
4 0 3 base fail 24 [ 0 2 3 4 ] base tpv 24 6 4 base yv 24 0 5 2 3 base yv 24 2 3 0 5 base yv 24 0 5 2 4 base yv 24 2 4
0 5 base yv 24 0 3 2 4 base yv 24 2 4 0 3 base yv 24 0 3 5 4 base yv 24 5 4 0 3 base yv 24 2 3 5 4 base yv 24 5 4 2 3
base fail 24 [ 0 2 5 3 4 ] base yv 25 0 3 2 4 base yv 25 2 4 0 3 base fail 25 [ 0 2 3 4 ] base tpv 25 34 32 base yv 25
0 3 1 2"

/-- Names, chunk 6. -/
noncomputable def namesCore6 : List W := prefix_terms% W V "
base yv 25 1 2 0 3 base fail 25 [ 0 1 3 2 ] base tpv 25 34 0 base yv 25 1 5 2 3 base yv 25 2 3 1 5 base fail 25 [ 1 2
5 3 ] base tpv 25 35 32 base yv 25 0 3 4 5 base yv 25 4 5 0 3 base yv 25 0 3 4 6 base yv 25 4 6 0 3 base yv 25 0 5 4 6
base yv 25 4 6 0 5 base yv 25 0 5 3 6 base yv 25 3 6 0 5 base yv 25 4 5 3 6 base yv 25 3 6 4 5 base fail 25 [ 0 4 3 5
6 ] base yv 25 0 3 1 5 base yv 25 1 5 0 3 base yv 25 0 3 1 6 base yv 25 1 6 0 3 base yv 25 0 5 1 6 base yv 25 1 6 0 5
base yv 25 0 5 3 6 base yv 25 3 6 0 5 base yv 25 1 5 3 6 base yv 25 3 6 1 5 base fail 25 [ 0 1 3 5 6 ] base tpv 25 38
36 base yv 25 3 6 4 5 base yv 25 4 5 3 6 base fail 25 [ 3 4 6 5 ] base yv 25 2 4 3 6 base yv 25 3 6 2 4 base yv 25 2 4
3 5 base yv 25 3 5 2 4 base yv 25 2 6 3 5 base yv 25 3 5 2 6 base yv 25 2 6 4 5 base yv 25 4 5 2 6 base yv 25 3 6 4 5
base yv 25 4 5 3 6 base fail 25 [ 2 3 4 6 5 ] base tpv 25 42 32 base yv 26 0 3 2 4 base yv 26 2 4 0 3 base fail 26 [ 0
2 3 4 ] base tpv 26 20 16 base yv 29 0 3 1 4 base yv 29 1 4 0 3 base fail 29 [ 0 1 3 4 ] base tpv 29 80 0 ty 1 2 0 0 3
2 4 ty 1 2 0 2 4 0 3 tfail 1 2 0 [ 0 2 3 4 ] ty 5 15 0 2 4 0 3 ty 5 15 0 0 3 2 6 ty 5 15 0 2 6 0 3 ty 5 15 0 0 4 2 6
ty 5 15 0 2 6 0 4 ty 5 15 0 0 4 3 6 ty 5 15 0 2 4 3 6 tfail 5 15 0 [ 0 2 3 4 6 ] ty 6 5 1 0 3 1 5 ty 6 5 1 1 5 0 3 ty
6 5 1 0 3 1 2 ty 6 5 1 1 2 0 3 ty 6 5 1 0 5 1 2 ty 6 5 1 1 2 0 5 ty 6 5 1 0 5 3 2 ty 6 5 1 3 2 0 5 ty 6 5 1 1 5 3 2 ty
6 5 1 3 2 1 5 tfail 6 5 1 [ 0 1 3 5 2 ] wgate F base tq 5 23 F wgate T base gate F tp 5 23 F tq 5 23 T ka 6 5 0 F ty 6
5 1 1 5 2 3 ty 6 5 1 2 3 1 5 tfail 6 5 1 [ 1 2 5 3 ] ty 6 13 1 2 3 1 5 tfail 6 13 1 [ 1 2 5 3 ]"

/-- The name chunks of the core. -/
noncomputable def chunksCore : List (List W) := [namesCore0, namesCore1, namesCore2, namesCore3, namesCore4, namesCore5, namesCore6]

/-- Rows, chunk 0. -/
noncomputable def rowsCore0 : List Nat := nats% "
0x13001100000016 0x10000700030000001400010006000200060019 0xc001700050014000f0001000600050019
0x1c001900060001000700030003000100060019 0x21001f00000016 0x24001f00040002000d00050003000200060019
0x22002100040002000d00050003000200060019 0x2c002b0003001300100003000600050019 0x30002f0003001300100003000600050019
0x32000d00030014000f0002000600050019 0x34002500030000000d00050005000200060019 0x36002300030000000d00050005000200060019
0x38003100020004001300100005000600060019 0x8001300020000000600020001000000060009
0xa001100020000000600020001000000060009 0x14000f00040003000600030002000100060009
0xe001500040003000600030002000100060009 0x16003300040003000600030002000100060009
0x28001b00040000000400030001000000060009 0x1c002700040000000400030001000000060009
0x20003700060000000500030002000000060009 0x1e003500060000000500030002000000060009
0x2c003b00060004000600050003000100060009 0x43004100000016 0x36004000060000000500020001000000060009
0x1900192019400000015 0x36019700000015 0x34019900000015 0x1960198019a00000015 0xbe016703e7000500010001001800010006000f
0xb2019c017003e7000d000b0001001900010006000f 0x177019c00b503e70010000d0001001900010006000f
0xb401a00001000d00010000001a00010006000f 0x1a3001701a600000015 0x1a701a900000015 0x1a5004301aa00000015
0x1ab01ad00000015 0x4001af00000015 0x1b201b100000015 0x1ae01b001b400000015 0xe01b900000015 0xc201bb00000015
0x1b801ba01bc00000015 0xcb004301be00000015 0x1bf01c100000015 0xe01c300000015 0x1b601c500000015 0x1c201c401c600000015
0x4401c900000015 0xc801cb00000015 0x23e00de00d200d700140010000d000c00050005000e
0x1a202c0026f03e7000200000000001800050006000f 0x1a200da02c303e7000f00020000001900050006000f
0x2c400da02c303e7000f00070000001900050006000f 0x24200de02c303e70010000b0001001900050006000f
0xda02c600df03e70010000f0001001d00050006000f 0x2ca012202c9000800070001000000060005000e 0x2202cf00000015
0x2402d100000015 0x2ce02d002d200000015 0x2202d500000015 0x2402d700000015 0x2d402d602d800000015
0x2c801ee00e7000f00080003000100060005000e 0x2cc02de02dd03e70010000b0001001900060006000f 0x2eb001702e800000015
0x2e902ed00000015 0x2e402ef00000015 0x2402f100000015 0x2ee02f002f200000015 0x2f302e202c50014000d0005000000070005000e
0xeb004702f400000015 0x2f502f700000015 0x2e002f900000015 0x4402fb00000015 0x3d800f600f900110010000f0002000d0005000e
0xfa00f603e900110010000f0002000d0005000e 0xfe03d700f700140010000f0002000d0005000e
0x3d700f400fd00140010000f0002000d0005000e 0x3d100f600ff00140010000f0002000d0005000e
0x39600f403e500130012000f0002000d0005000e 0xfe00f803970014001200100002000d0005000e
0xfc03e403d90014001300110002000d0005000e 0xf603eb00000015 0x8803ed00000015 0x3ea03ec03ee00000015 0x5403f100000015
0x5603f300000015 0x3f003f203f400000015 0x2003f700000015 0xf803f900000015 0x3f603f803fa00000015 0xf403fd00000015
0xf603ff00000015 0x3fc03fe040000000015 0xf90051040200000015 0x403040500000015
0x3e700f603940013000f000e000d000d0005000e 0x3ab040603ae03e70010000f00010017000d0006000f
0x3cb0100001703e70014000d00010018000d0006000f 0x49002e4010f00050003000100140004000d
0xfc0110032f00050003000200140004000d 0x110048700060005000300140004000d 0x20a015b02ff000700030001000000140005000e
0xe049500000015 0x23e049700000015 0x4940496049800000015 0x49900c8012c001400050002000000140005000e
0x2200fe023f0014000d0005000000140005000e 0x24023e00ff0014000d0005000000140005000e
0xfe02a200250014000d0005000000140005000e 0x49a0490012c02e5000a00090007000000140005000e
0x2e400c80315000800070002000100140005000e 0x41602fe00c9000f00070002000100140005000e
0x31902e401f9000800070003000100140005000e 0x488010e001400120010000200140005000e 0x47d041700140010000f000400140005000e
0x486023e049b00140011000a000500140005000e 0x10e032e023e003700140010000b000500140005000e 0xfc049d00000015
0x52049f00000015 0x49c049e04a000000015 0x10e04a300000015 0x5204a500000015 0x4a204a404a600000015 0x378056100000015
0x374056300000015 0x5600562056400000015 0x408056700000015 0x56a056900000015 0x5660568056c00000015
0x527010b056e00000015 0x56f057100000015 0x56d0565057000320000000f000d000b00050001000100080021
0x51b0573000d000000020001000000050024 0x5740527051b055c054400010001000d000b00020001000100070024
0x5790577000500020001000400040024 0x578040b051b01e601e40032000103e7000d000500020001000200080024
0x576010b057b01e601e4003200010001000f000500020001000200080024
0x57c051b05270544055c00010001000d0002000b0001000100070024 0x57d057a053a056b0544055c0001000f0002000b0001000100060024
0xdc057f00000015 0xda058100000015 0x57e0580058200000015 0xdc058500000015 0xda058700000015 0x5840586058800000015
0x33100ef058e00000015 0x58f059100000015 0x3310243059200000015 0x407068d00000015 0x689068f00000015 0xff069100000015
0x3e5069300000015 0x411069500000015 0xf9069700000015 0xbb069b0003000200050001000100050010
0xb5069d0005000100030002000100050010 0x69c069a069f00000011 0x69e069900110005004f000100030012
0x1ed06a10006000200050001000300050010 0x20b06a30005000100060002000300050010 0x1ed06a50004000200050001000300050010
0x1ff06a70005000100040002000300050010 0x1ed06a90003000200050001000300050010 0x1f306ab0005000100030002000300050010
0x1fb06ad0004000200060001000300050010 0x1fd06af0006000100040002000300050010 0x1fb06b10003000200060001000300050010
0x1f106b30006000100030002000300050010 0x1e906b50003000200040001000300050010 0x1f106b70004000100030002000300050010
0x20b06b90004000500060001000300050010 0x1fd06bb0006000100040005000300050010 0x20b06bd0003000500060001000300050010
0x74c0773003600340083002c001b000500030012 0x7520777003600340083002c0013000500030012
0x75a071f00350083000c003f000500030012 0x1ef07790004000200030000000600050010 0x349077b0003000000040002000600050010
0x77a0778077d00000011 0x77c077f00610074007800190013000600030012 0x12307810004000100030000000600050010
0x2cb07810004000100030000000600050010 0xe707830003000000040001000600050010 0x12307850006000100030000000600050010
0x2cb07850006000100030000000600050010 0x24707870003000000060001000600050010 0x2c907890006000100040000000600050010
0x247078b0004000000060001000600050010 0xe7078d0006000300040000000600050010 0x247078f0004000000060003000600050010
0xe707910006000300040001000600050010 0x2db07930004000100060003000600050010
0x7920790078e078c078a07880786078407820780079500000011 0x794077f0061007400780019000a000600030012
0x30307990006000300040002000700050010 0x2e7079b0004000200060003000700050010 0x2eb079d0005000300040002000700050010
0x2e7079f0004000200050003000700050010 0x2e708750003000000050001000f00050010 0x12908770006000100030000000f00050010
0x42508790003000000060001000f00050010 0x129087b0006000100050000000f00050010 0x419087d0005000000060001000f00050010
0xc7087f0006000300050000000f00050010 0x41908810005000000060003000f00050010 0x2e708830006000300050001000f00050010
0x41908850005000100060003000f00050010 0x88408820880087e087c087a0878087608740872088700000011
0x856088900320014000300460073000f00030012 0x886088900320014000300460035000f00030012 0x8410015000300420077000f00030012
0x2df088b0005000100020000001000050010 0x233088d0002000000050001001000050010 0x2df088f0006000100020000001000050010
0xdf08910002000000060001001000050010 0x2df08930004000100020000001000050010 0x20d08950002000000040001001000050010
0x45d08970006000100050000001000050010 0x11108970006000100050000001000050010 0xdf08990005000000060001001000050010
0x45f089b0004000100050000001000050010 0x20d089d0005000000040001001000050010 0x47f089f0004000100060000001000050010
0x10109530004000500030002001800050010 0x11309550003000200040005001800050010
0x95409520950094e094c094a0948094609440942095700000011 0x956094100170041003d0006004c001800030012
0x19d09590004000200030000001900050010 0x22f09590004000200030000001900050010 0x37509590004000200030000001900050010
0x10d09590004000200030000001900050010 0x50d095b0003000000040002001900050010 0x10b095b0003000000040002001900050010
0x95a0958095d00000011 0x95c095f00570043004700220013001900030012 0x16309610002000100030000001900050010
0x4b109610002000100030000001900050010 0x19f09630003000000020001001900050010 0x37909630003000000020001001900050010
0x9620960096500000011 0x964096700570043004700220011001900030012 0x11709690003000200050001001900050010
0x2dd096b0005000100030002001900050010 0x96a0968096d00000011 0x96c096f005700430046004400230030001900030012
0x95c096f005700430046004400230013001900030012 0x96700570043004500220010001900030012
0x22f09710005000400030000001900050010 0x94000020001000000040006001800060014 0x93800020001000000040016001800060014
0x96600020001000200000022001900060014 0x95e000203e7000200200022001900060014 0x96e000103e7000100200023001900060014
0x99c000403e7000100240026001900060014 0x9ba000203e700020020002a001900060014 0x9c2000403e7000100100014001a00060014
0x9ca00100001000700000050001d00060014"

/-- Rows, chunk 1. -/
noncomputable def rowsCore1 : List Nat := nats% "
0x47004500000016 0x42004900000015 0x4c004b00000015 0x48004a004e00000015 0x46004f00060003000500020001000000060009
0x10000b00020000000600020001000000060009 0x2000f00030000000600020001000000060009
0x2001600030000000600020001000000060009 0x57005500000016 0x360054005900060000000500030001000000060009
0x36005a005700060000000500030001000000060009 0x46004d00060003000500040001000000060009 0x5f0021006400000015
0x65006700000015 0x1e006900000015 0x20006b00000015 0x68006a006c00000015 0x6d0058003900060004000500030002000000060009
0x6d003a005b00060004000500030002000000060009 0x58003a006600060004000500030002000000060009 0xa006f00000015
0x2c007100000015 0x6e0070007200000015 0x5e0073006300050003000600030002000000060009 0x790037007600000015
0x1c801ca01cc00000015 0xca01c700c700140010000f000200020005000e 0x5401d100000015 0x1b601d300000015
0x1b7005701d200000015 0x1d301d500000015 0x1d001d201d400000015 0x5401d700000015 0xca01d900000015 0x1d601d801da00000015
0x3601dd00000015 0x3401df00000015 0x1dc01de01e000000015 0xca00ce01a803e7001400050001001800020006000f
0x1bd00ce01c003e70014000d0001001800020006000f 0x15401e4004703e7000200000000001900020006000f
0x1e201e6005703e7000300020000001900020006000f 0x1ce01e603e7000700020000001900020006000f
0x1b501e600c303e7000d000b0001001900020006000f 0xc001e601ac03e7000d000b0001001900020006000f
0x1a401e601b703e70010000b0001001900020006000f 0x1f401f001f300050003000100030004000d
0x1fa01f801ed00060005000200030004000d 0x204020300000015 0x2020700000015 0x2f802fa02fc00000015
0x2fe02e602ec00140012000f000200070005000e 0x2e402ea0301001400120010000200070005000e 0x2a030500000015 0x2e4030700000015
0x3040306030800000015 0x30903020301001400130010000200070005000e 0x3010051030a00000015 0x30b030d00000015
0xea030e030103e70010000b0001001900070006000f 0x2e40310030c0001001400100001001d00070006000f 0x314031300000015
0x18031700000015 0x3120316031800000015 0x54031d00000015 0x320031f00000015 0x31c031e032200000015
0x1f40323032503e7000f00030000001900090006000f 0x328032700000015 0x82032b00000015 0x326032a032c00000015
0xea02cd000300020001000b0004000d 0xee0330000500030002000b0004000d 0xee0333000500030002000b0004000d
0x20901240335000f000300010000000b0005000e 0x12a02fd040903e70007000000000019000d0006000f
0x3c5040a03e70010000d00010019000d0006000f 0x22903f5040d03e7001300030000001c000d0006000f
0x3fb040e002d03e70010000d0001001c000d0006000f 0xf4041000f903e70010000f0001001d000d0006000f
0x41603200329000600050001000f0004000d 0x37a0335000400030002000f0004000d 0x102033400f5000500030002000f0004000d
0x102041c000500040003000f0004000d 0x4041f00000015 0xc4042100000015 0x41e0420042200000015
0x4230128000f000200010000000f0005000e 0xf600da0182000d000500010000000f0005000e
0xdc018300f7000d000500010000000f0005000e 0x25500b6012804250011000500010000000f0005000e
0xf400b8041b000e000d00010000000f0005000e 0x1030041042600000015 0x427042900000015 0x42042b00000015 0x104042d00000015
0x42a042c042e00000015 0xf4023c04190014000d00040000000f0005000e 0x22043100000015 0x24043300000015
0x4a1034204a80014000d000b000600140005000e 0x4a702e4034300140010000b000700140005000e
0x4a7032e02e400140010000b000700140005000e 0x47700fc02e400140010000d000700140005000e
0x492010f001400110010000e00140005000e 0x1cd011c012f03e7000200000000001900140006000f
0x1db020a011b03e7000300020000001900140006000f 0x1db011c01f903e7000300020000001900140006000f
0xc8011c041703e7000f00020000001900140006000f 0xca011a041903e7000f00020000001900140006000f
0x2e4011a041903e7000f00070000001900140006000f 0x32e010e011b03e70010000b0001001900140006000f
0xfc046b011b03e70010000d0001001900140006000f 0x11400f2010100050003000200180004000d
0xcc022c011f03e7000300020000001800180006000f 0xbe02c103e7000500010001001800180006000f
0x10804aa00cd03e7000f00020000001900180006000f 0x4ae04ac02c300060001000000190004000d
0x378019c01e700030002000000190004000d 0x374019e01e500030002000000190004000d 0x4b2011804b100050003000100190004000d
0x4404b500000015 0x1e404b700000015 0x4b404b604b800000015 0x4204bb00000015 0x593059500000015
0xe0059605940001000b00050010000b00050006001f 0xfa059805900001000d000b0010000b00050006001f 0xd8059b00000015
0xf8059d00000015 0x59a059c059e00000015 0xe0059f05a10001000d00050010000d00050006001f 0xd805a300000015 0x10405a500000015
0x5a205a405a600000015 0xe005a900000015 0xde05ab00000015 0x5a805aa05ac00000015 0xf605af00000015 0xe005b100000015
0x5ae05b005b200000015 0x5ad05a705b50001000f00050010000d00050006001f 0xf605b900000015 0xf805bb00000015
0x5b805ba05bc00000015 0x5bd05be01030001000f000d0010000d00050006001f 0x10405c100000015 0xf805c300000015
0x5c005c205c400000015 0x5c500f605c700010010000f0010000d00050006001f 0x1f106bf0006000100030005000300050010
0x1ff06c10003000500040001000300050010 0x1f106c30004000100030005000300050010 0x1fd06c50003000600040001000300050010
0x1f106c70004000100030006000300050010 0x20b06c90004000500060002000300050010 0x1ed06cb0006000200040005000300050010
0x20b06cd0003000500060002000300050010 0x1f706cf0006000200030005000300050010 0x1ff06d10003000500040002000300050010
0x1f706d30004000200030005000300050010 0x1fd06d50003000600040002000300050010 0x1f706d70004000200030006000300050010
0x1fd06d90003000600040005000300050010 0x20b06db0004000500030006000300050010
0x6da06d806d606d406d206d006ce06cc06ca06c806c606c406c206c006be06bc06ba06b806b606b406b206b006ae06ac06aa06a806a606a406a206a006dd00000011
0x6dc06df005700260028001a000f000300030012 0xd706e10006000200050001000500050010 0x23f06e10006000200050001000500050010
0x24706e30005000100060002000500050010 0xd706e50004000200050001000500050010 0x26506e50004000200050001000500050010
0x24706e70005000100040002000500050010 0xdf06e90003000200050001000500050010 0x24706eb0005000100030002000500050010
0x2ff07a10005000300060002000700050010 0xeb07a30006000200050003000700050010 0x2ff07a50005000400060002000700050010
0x30307a70006000200050004000700050010 0x2ff07a90005000400060003000700050010 0x30307ab0006000300050004000700050010
0x7aa07a807a607a407a207a0079e079c079a079807ad00000011 0x7ac0797001b003d0012001f000700030012
0x1f507af0004000200030000000900050010 0x32107af0004000200030000000900050010 0x34b07b10003000000040002000900050010
0x7b007ae07b300000011 0x7b2009f0013000900020012 0x23107b50005000100020000000b00050010
0x34907b70002000000050001000b00050010 0x29507b90006000100020000000b00050010 0x34907bb0002000000060001000b00050010
0x29507bd0006000100050000000b00050010 0x32f07bf0005000000060001000b00050010 0x29507c10006000200050000000b00050010
0x32f07c30005000000060002000b00050010 0x34907c50006000200050001000b00050010 0x32f07c70005000100060002000b00050010
0x7c607c407c207c007be07bc07ba07b807b607b407c900000011 0x7c807cb008700300005000b00030012
0x20d08a10006000000040001001000050010 0xf908a30006000200050000001000050010 0x11108a30006000200050000001000050010
0xdf08a50005000000060002001000050010 0x45f08a70004000200050000001000050010 0xbb08a90005000000040002001000050010
0x47f08ab0004000200060000001000050010 0xbb08ad0006000000040002001000050010 0x47f08af0004000500060000001000050010
0x23308b10006000000040005001000050010 0xf908b30006000200050001001000050010 0x11108b30006000200050001001000050010
0x2df08b50005000100060002001000050010 0x45f08b70004000200050001001000050010 0x2df08b90005000100040002001000050010
0x47f08bb0004000200060001001000050010 0x2df08bd0006000100040002001000050010 0x47f08bf0004000500060001001000050010
0x45d08c10006000100040005001000050010 0x11108c10006000100040005001000050010 0x47f08c30004000500060002001000050010
0xf908c50006000200040005001000050010 0x11108c50006000200040005001000050010
0x8c408c208c008be08bc08ba08b808b608b408b208b008ae08ac08aa08a808a608a408a208a0089e089c089a08980896089408920890088e088c088a08c700000011
0x8c608c9002f006300600072001000030012 0x10b09730003000000050004001900050010 0x22f09750006000400030000001900050010
0x10b09770003000000060004001900050010 0x22f09790006000400050000001900050010 0x11b097b0005000000060004001900050010
0x1e7097d0006000300050000001900050010 0x11b097f0005000000060003001900050010 0x10b09810006000300050004001900050010
0x11b09830005000400060003001900050010 0x9820980097e097c097a09780976097409720970098500000011
0x16309870005000100030000001900050010 0x4b109870005000100030000001900050010 0x11709890003000000050001001900050010
0x163098b0006000100030000001900050010 0x4b1098b0006000100030000001900050010 0x2c3098d0003000000060001001900050010
0x4f3098d0003000000060001001900050010 0x163098f0006000100050000001900050010 0x4b3098f0006000100050000001900050010
0x2c309910005000000060001001900050010 0x11b09910005000000060001001900050010 0x11709930006000300050000001900050010
0x2c309950005000000060003001900050010 0x11b09950005000000060003001900050010 0x11709970006000300050001001900050010"

/-- Rows, chunk 2. -/
noncomputable def rowsCore2 : List Nat := nats% "
0x77007b00000015 0x5a007f00000015 0x82008100000015 0x7e0080008400000015 0x850086007a00060000000500040003000000060009
0x58001e008900030002000500030002000000060009 0x86001e005b00030002000500030002000000060009 0x8c008b00000015
0x5c008f00000015 0x8a008e009000000015 0x60009300000015 0x2c009500000015 0x920094009600000015
0x970091005f00050003000600040003000000060009 0x1e0040005600030000000500030002000100060009
0x16001200020000000600030002000100060009 0x16009900000015 0xe009b00000015 0x98009a009c00000015
0x40009d00060000000600050002000100060009 0x56001d00030000000500040003000100060009
0x56001a00030000000500040003000100060009 0x82009e0086002100050001000500040003000200060009
0x20008200050002000400030002000000060009 0x3a00a300000015 0x2020206020800000015 0xe020f00000015 0x1f2021100000015
0x20e0210021200000015 0x1ea021500000015 0x14021700000015 0x2140216021800000015
0x1f8021300d100140010000f000200030005000e 0x1fe020c020b001400120010000200030005000e 0x20b002f021a00000015
0x21b021d00000015 0x1fc020c021c001400130010000300030005000e 0x36021f00000015 0x34022100000015 0x21e0220022200000015
0x3a022500000015 0x38022700000015 0x2240226022800000015 0x1f801ea01e801f300140010000d000c00030005000e
0x1ec022a01f703e7000d000b0001001600030006000f 0x1f6022e01f303e70010000b0001001900030006000f
0x20c022e020503e70010000b0001001900030006000f 0xa023500000015 0x238023700000015 0x2340236023a00000015
0x23b0168032f0014000400010000000b0005000e 0x242017d00ef000d000500010000000b0005000e 0x42033900000015 0x334033b00000015
0x338033a033c00000015 0x3310043033e00000015 0x33f034100000015 0x34200ee02390014000d00040000000b0005000e
0xee0230032f0014000d00040000000b0005000e 0x32f0023034400000015 0x345034700000015
0xee029403460014000d00050000000b0005000e 0x2a034f00000015 0x342035100000015 0x34e0350035200000015
0x353035403310014001300100002000b0005000e 0x353033203570014001300100002000b0005000e 0xec035900000015 0x86035b00000015
0x358035a035c00000015 0x20035f00000015 0x1e036100000015 0x35e0360036200000015 0x7c036500000015 0x356036700000015
0x4300432043400000015 0x43500f600dd0014000d00050000000f0005000e 0x41803b500e601290014000d00060000000f0005000e
0x102032002e70010000900070000000f0005000e 0x372043700000015 0x14043900000015 0x4360438043a00000015 0x14043d00000015
0x102043f00000015 0x43c043e044000000015 0x3df019502b0000d000800050001000f0005000e
0x10200dc019b03730010000b00050001000f0005000e 0x33400dc019b01050010000b00050001000f0005000e
0xf4043b00b7000f000d000b0001000f0005000e 0x37200da01e101030010000b00050002000f0005000e
0x10400da00c60010000f00050002000f0005000e 0x424010400110010000f0002000f0005000e
0x1060102003100130010000f0002000f0005000e 0x41800da00d004250014001100050003000f0005000e 0x54044300000015
0x1030055044200000015 0x104044500000015 0x443044700000015 0x4420444044600000015
0x40100e804480335000d000b00060004000f0005000e 0x11804bd00000015 0x4ba04bc04be00000015 0xe04c100000015
0x11604c300000015 0x4c004c204c400000015 0xe04c700000015 0x11804c900000015 0x4c604c804ca00000015 0xe04cd00000015
0x4d004cf00000015 0x4cc04ce04d200000015 0x11a04d500000015 0x2404d700000015 0x4d404d604d800000015
0x4d902c2040b0014000d0005000000190005000e 0x1160324030f001000090007000000190005000e 0x2dc04dd00000015
0x4e004df00000015 0x4dc04de04e200000015 0x1404e500000015 0x22e04e700000015 0x4e404e604e800000015
0x10c04e9019c04eb000f00040003000100190005000e 0x10c04e9019c04db000f00050003000100190005000e 0x2c204ed00000015
0xe005c900000015 0xde05cb00000015 0x5c805ca05cc00000015 0xfa05cf00000015 0xf805d100000015 0x5ce05d005d200000015
0x5d305cd05d50010000d000500100000000500060021 0x5c6058c05bf000500030002000f000500050022
0x5d605b605bf000500040002000f000500050022 0x5c605d7000500040003000f000500050022
0x5d80597059905a005d400010001000b0005000d0005000100070024 0x5d9058a05b405bf05a005d403e7000f0005000d0005000100060024
0x5bf05db000d0000000f0005000000050024 0x5dc05bf00f600f4001a000103e7000d0002000f0005000200080024
0x5de040f05bf0458045a003903e703e7000d0003000f0005000200080024
0x5e1040e040c05bf0458045a0039000003e7000d0003000f0005000200080024 0xdc05e500000015 0xda05e700000015
0x5e405e605e800000015 0x5b305e905eb0001000d00050010000f00060006001f 0xdc05ed00000015 0xda05ef00000015
0x5ec05ee05f000000015 0x5f105f200df0001000f00050010000f00060006001f 0x10405f700000015
0x2af06ed0004000200060001000500050010 0xe306ed0004000200060001000500050010 0x24706ef0006000100040002000500050010
0x24506f10003000200060001000500050010 0x24706f30006000100030002000500050010 0xdb06f50003000200040001000500050010
0x24706f70004000100030002000500050010 0x2a306f90004000500060001000500050010 0xe306f90004000500060001000500050010
0x2ad06fb0006000100040005000500050010 0x23f06fb0006000100040005000500050010 0x24506fd0003000500060001000500050010
0x2ad06ff0006000100030005000500050010 0x23f06ff0006000100030005000500050010 0xdb07010003000500040001000500050010
0x2ad07030004000100030005000500050010 0x26507030004000100030005000500050010 0xdb07050003000600040001000500050010
0x2b307070004000100030006000500050010 0xe307070004000100030006000500050010 0x2a307090004000500060002000500050010
0xe307090004000500060002000500050010 0xd7070b0006000200040005000500050010 0x23f070b0006000200040005000500050010
0x245070d0003000500060002000500050010 0x23107cd0005000100020000000b00050010 0x34907cf0002000000050001000b00050010
0x29507d10006000100020000000b00050010 0x34907d30002000000060001000b00050010 0x12507d50004000100020000000b00050010
0x34907d70002000000040001000b00050010 0x29507d90006000100050000000b00050010 0x32f07db0005000000060001000b00050010
0x12507dd0004000100050000000b00050010 0x34d07df0005000000040001000b00050010 0x12507e10004000100060000000b00050010
0x35507e30006000000040001000b00050010 0x29507e50006000200050000000b00050010 0x32f07e70005000000060002000b00050010
0x16907e90004000200050000000b00050010 0x34d07eb0005000000040002000b00050010 0x16907ed0004000200060000000b00050010
0x35507ef0006000000040002000b00050010 0x32f07f10004000500060000000b00050010 0x35507f30006000000040005000b00050010
0x34907f50006000200050001000b00050010 0x32f07f70005000100060002000b00050010 0x34907f90004000200050001000b00050010
0x34d07fb0005000100040002000b00050010 0x34907fd0004000200060001000b00050010 0xf908cb0006000200050000001000050010
0x11108cb0006000200050000001000050010 0xdf08cd0005000000060002001000050010 0x45f08cf0004000200050000001000050010
0xbb08d10005000000040002001000050010 0x47f08d30004000200060000001000050010 0xbb08d50006000000040002001000050010
0x47f08d70004000500060000001000050010 0x23308d90006000000040005001000050010 0x47f08db0004000500060002001000050010
0xf908dd0006000200040005001000050010 0x11108dd0006000200040005001000050010
0x8dc08da08d808d608d408d208d008ce08cc08ca08df00000011 0x8c608e1002f0062005c00610072001000030012
0x1f308e30004000200030000001000050010 0x33108e50003000000040002001000050010 0x8e408e208e700000011
0x8e608e1002f0062005c00610013001000030012 0x8de08c9002f005d00600073001000030012 0x12708e90005000100020000001000050010
0x2df08e90005000100020000001000050010 0x23308eb0002000000050001001000050010 0x12708ed0006000100020000001000050010
0x2df08ed0006000100020000001000050010 0xdf08ef0002000000060001001000050010 0x4b109990005000100060003001900050010
0x4af09990005000100060003001900050010 0x11b09990005000100060003001900050010
0x9980996099409920990098e098c098a09880986099b00000011 0x99a099d005700420040004700260035001900030012
0x984096700570041004700220037001900030012 0x99a095f00570041004700220035001900030012
0x11b099f0005000400060003001900050010 0x10b09a10006000300050004001900050010 0x4d109a10006000300050004001900050010
0x9a0099e09a300000011 0x10b09a50006000300040002001900050010 0x37509a70004000200060003001900050010
0x10b09a90005000300040002001900050010 0x37509ab0004000200050003001900050010 0x11b09ad0005000300060002001900050010
0x37509af0006000200050003001900050010 0x11b09b10005000400060002001900050010 0x4d109b30006000200050004001900050010
0x11b09b50005000400060003001900050010 0x10b09b70006000300050004001900050010
0x9b609b409b209b009ae09ac09aa09a809a609a409b900000011 0x99a09bb0056005400410047002a0035001900030012
0x9b809bb0056005400410047002a001f001900030012 0x9a209670055004100470022003f001900030012"

/-- Rows, chunk 3. -/
noncomputable def rowsCore3 : List Nat := nats% "
0x8200a500000015 0xa200a400a600000015 0xa000a900000015 0x1e00ab00000015 0xa800aa00ac00000015 0x8d002100ae00000015
0xaf00b100000015 0xad00a7008900060004000500040003000200060009 0x8600a700b000060004000500040003000200060009
0x10005300020000000600050004000200060009 0x10005000020000000600050004000200060009 0xcb00c9001400020002000c
0xd500d3000c00050002000c 0xdd00db000f00050002000c 0xe100df001000050002000c 0xe500e3001300050002000c
0xed00eb000b00070002000c 0xfb00f90010000d0002000c 0xff00fd0014000d0002000c 0x10501030010000f0002000c
0x10d010b0019000f0002000c 0x111010f001400100002000c 0x1190117001900100002000c 0x11d011b001900140002000c
0x11e001800010017 0xe2020000060004000000050004000d 0x240023f00060005000000050004000d
0x24400dc00e300060004000300050004000d 0x1660249000500040001000000050005000e 0x22024b00000015 0x24024d00000015
0x24a024c024e00000015 0x24f00d9000d00050001000000050005000e 0xdc025100000015 0xda025300000015 0x2500252025400000015
0xe025700000015 0xdc025900000015 0x2560258025a00000015 0xdf0017025c00000015 0x25d025f00000015 0xe026100000015
0x264026300000015 0x2600262026600000015 0xe026900000015 0xe2026b00000015 0x268026a026c00000015
0x246000a026e023f001400060005000000050005000e 0xe0027100000015 0x24027300000015 0x3640366036800000015
0x369035d02b9001d0013000b00070005000b0005000e 0xee036b00000015 0x52036d00000015 0x36a036c036e00000015
0x36f0348032f0014000d000b0006000b0005000e 0x33200ee034a032f00140010000d0009000b0005000e
0x33600f000140335000f000e000d000b000b0005000e 0x34c00ee032f00140012000d000b000b0005000e
0xee037003e7000d000b00010016000b0006000f 0x16a00f2024303e70005000100010018000b0006000f
0x376037402f603e70007000000000019000b0006000f 0x1a4037400eb03e70007000200000019000b0006000f
0xea037801a503e70007000200000019000b0006000f 0xec037401b303e70007000200000019000b0006000f
0x372037400eb03e7000f000700000019000b0006000f 0xee0378034003e70010000d00010019000b0006000f 0x22037d00000015
0x24037f00000015 0x37c037e038000000015 0x384038300000015 0x388038700000015 0x3820386038a00000015
0x381002400d403890013000d000c0005000c0005000e 0x38038d00000015 0x44100f404490010000f000d0004000f0005000e
0x418044100140010000f0004000f0005000e 0x32d00e600dc02e7000a000700060005000f0005000e 0x417007d044a00000015
0x44b044d00000015 0x141044f00000015 0x147045100000015 0x44e0450045200000015
0x453002200da00f50010000f000d0005000f0005000e 0x10600f4039103350013000d000c000b000f0005000e
0x441041a00f60010000f000e000d000f0005000e 0x3a50454010303e70010000d00010016000f0006000f
0x25b0108041903e70014000500010018000f0006000f 0x10a00c503e7000f000200000019000f0006000f
0x2e6010a03e7000f000700000019000f0006000f 0x33d00f4010b03e7000d000b00010019000f0006000f
0x102010c037303e70010000b00010019000f0006000f 0xf4042f010b03e70010000d00010019000f0006000f
0xf4010c042803e70010000d00010019000f0006000f 0x2bf0456044c0001001400050000001a000f0006000f
0x22302ab045903e7000500030000001c000f0006000f 0x36303ef045b03e7000d000b0001001c000f0006000f
0xf8033000050003000200100004000d 0x23200bc00df000500040001000000100005000e 0x46000e00127000a00050001000000100005000e
0x4da04ef00000015 0x4ec04ee04f000000015 0x4f1022e019c04f3001100050003000100190005000e
0x10c022e04f5000f00080003000100190005000e 0x38504e104f600000015 0x4f704f900000015
0x37404f4019c04f8000b00080006000100190005000e 0x37404e3019c04b3000b00090006000100190005000e
0x4fa0378019e02dd000c000b0006000100190005000e 0x40a0378019e02dd000d000b0006000100190005000e
0x37402dc019c040b000d000b0006000100190005000e 0x1e604fd00000015 0x5404ff00000015 0x4fc04fe050000000015
0x4f2010c011700110010000f000200190005000e 0x11a04c5010b00140010000f000200190005000e
0x4cb010a011b00140010000f000200190005000e 0x4d3010a011b00140013000f000200190005000e 0x10b002f050200000015
0x503050500000015 0x54050700000015 0x10a050900000015 0x5060508050a00000015 0x4d00116050400130010000f000300190005000e
0x40804b204ea01170010000d0009000400190005000e 0xf405f900000015 0x5f605f805fa00000015
0x5fb05fc00f90001000f000d0010000f00060006001f 0x2e7024505fe00000015 0x5ff060100000015
0x53305e206000001000700050011000f00060006001f 0xdc060300000015 0x3e8060500000015 0x6020604060600000015
0x296060900000015 0xf4060b00000015 0x608060a060c00000015 0x60d0607060f0001000d00050011000f00060006001f
0x42503d9061000000015 0x611061300000015 0xf40614061200010011000d0011000f00060006001f 0xe30129061600000015
0x617061900000015 0x583061a06180001000500000013000f00060006001f 0xe300c7061c00000015 0x61d061f00000015
0x52d0620061e0001000500020013000f00060006001f 0x42500e3062200000015 0x623062500000015
0x589062606240001001100050013000f00060006001f 0xd7070f0006000200030005000500050010
0x23f070f0006000200030005000500050010 0xdb07110003000500040002000500050010 0xd707130004000200030005000500050010
0x26507130004000200030005000500050010 0xdb07150003000600040002000500050010 0x2af07170004000200030006000500050010
0xe307170004000200030006000500050010 0xdf07190003000600040005000500050010 0x2a3071b0004000500030006000500050010
0xe3071b0004000500030006000500050010
0x71a07180716071407120710070e070c070a0708070607040702070006fe06fc06fa06f806f606f406f206f006ee06ec06ea06e806e606e406e206e0071d00000011
0x71c071f0037007d000c000f000500030012 0x29507210006000300040002000500050010 0xdb07210006000300040002000500050010
0x2af07230004000200060003000500050010 0xe307230004000200060003000500050010 0x29507250005000300040002000500050010
0xdb07250005000300040002000500050010 0xd707270004000200050003000500050010 0x26507270004000200050003000500050010
0x24507290005000300060002000500050010 0xd7072b0006000200050003000500050010 0x23f072b0006000200050003000500050010
0xe3072d0005000400060002000500050010 0x35507ff0006000100040002000b00050010 0x32f08010004000500060001000b00050010
0x35508030006000100040005000b00050010 0x32f08050004000500060002000b00050010 0x35508070006000200040005000b00050010
0x80608040802080007fe07fc07fa07f807f607f407f207f007ee07ec07ea07e807e607e407e207e007de07dc07da07d807d607d407d207d007ce07cc080900000011
0x808080b008600880038000d000b00030012 0x7c8080d0086008800380005000b00030012 0x80807cb00890030000d000b00030012
0xef08110002000100030000000d00050010 0x12b08130003000000020001000d00050010 0x2e108130003000000020001000d00050010
0xb308130003000000020001000d00050010 0x8120810081500000011 0x814080f0021004300240011000d00030012
0xb508190004000200030000000d00050010 0x1eb08190004000200030000000d00050010 0xef08190004000200030000000d00050010
0xf708190004000200030000000d00050010 0xb3081b0003000000040002000d00050010 0xf1081b0003000000040002000d00050010
0x1ed081b0003000000040002000d00050010 0xf5081b0003000000040002000d00050010 0x81a0818081d00000011
0x81c081700210042004000260013000d00030012 0x45d08f10006000100050000001000050010 0x11108f10006000100050000001000050010
0xdf08f30005000000060001001000050010 0xf908f50006000200050000001000050010 0x11108f50006000200050000001000050010
0xdf08f70005000000060002001000050010 0xf908f90006000200050001001000050010 0x11108f90006000200050001001000050010
0x2df08fb0005000100060002001000050010 0x46108fb0005000100060002001000050010
0x8fa08f808f608f408f208f008ee08ec08ea08e808fd00000011 0x8fc08ff002e002c00630068007a001000030012
0xf909010006000200050000001000050010 0x11109010006000200050000001000050010 0xdf09030005000000060002001000050010
0x9020900090500000011 0x8fc0907002e002c0062005c0069007a001000030012 0x90408ff002e002c005d0068007b001000030012
0x8fc08c9002d00630060007a001000030012 0x8fc08e1002d0062005c0061007a001000030012 0x90408c9002d005d0060007b001000030012
0x90900530017000b00440020001400030012 0x4a9090b0003000200050001001400050010 0x2e5090b0003000200050001001400050010
0x10f090b0003000200050001001400050010 0x1a109bd0004000200030000001a00050010 0x45709bf0003000000040002001a00050010
0x9be09bc09c100000011 0x9c009c30051007d003d0014006c001a00030012 0x31109c50004000100030000001d00050010
0x50f09c70003000000040001001d00050010 0x51309c70003000000040001001d00050010 0x51509c70003000000040001001d00050010
0x9c609c409c900000011 0x9c809cb00a1005100610050007d001d00030012 0x63c09cd0004000200030000000000020001000000080027
0x63a09cf0003000000040002000000020001000000080027 0x9ce09cc09d10004000000020001000000050028
0x9d00572064c064a064406420640063e03e70002006c00000002000100060018 0x65609d300030000000400020000000f0005000000080027
0x65409d500060002000300000000000f0005000000080027 0x65609d700030000000600020000000f0005000000080027
0x65409d900060002000400000000000f0005000000080027 0x65809db00040000000600020000000f0005000000080027
0x65409dd00060003000400000000000f0005000000080027 0x65609df00060003000400020000000f0005000000080027
0x9de09dc09da09d809d609d409d209e100050000000f0005000000050028
0x9e005da066c066a06680660065c065a03e7002000640000000f000500060018
0x9e005da066c066a066906650660065c065a0003002800640000000f000500060018
0x67809e30005000100030000000100050006000000080027"

/-- Rows, chunk 4. -/
noncomputable def rowsCore4 : List Nat := nats% "
0x1200004001900020017 0x24013100000015 0x22013300000015 0x1300132013400000015 0x24013700000015 0x22013900000015
0x1360138013a00000015 0x24013d00000015 0x14013f00000015 0x13c013e014000000015 0x14014300000015 0x22014500000015
0x1420144014600000015 0x22014900000015 0x24014b00000015 0x148014a014c00000015 0x22014f00000015 0x24015100000015
0x14e0150015200000015 0x12e015700000015 0x18015900000015 0x1560158015a00000015 0x7c015d00000015 0x82015f00000015
0x15c015e016000000015 0x2700272027400000015 0x264027700000015 0x24027900000015 0x2760278027a00000015 0x23e027d00000015
0x24027f00000015 0x27c027e028000000015 0x28100d60014000d0005000000050005000e 0xe0028300000015 0x6028500000015
0x2820284028600000015 0x32028900000015 0x14028b00000015 0x288028a028c00000015 0x14028f00000015 0xe2029100000015
0x28e0290029200000015 0xd8024601660295000d000b0006000100050005000e 0x2420246016600d7000d000b0006000100050005000e
0xdc0242024601a3000f000b0006000200050005000e 0x24400dc00df00110010000f000200050005000e
0xde00da024500110010000f000200050005000e 0xe000dc029700110010000f000200050005000e 0xda029900000015 0x30029b00000015
0x3a038f00000015 0x38c038e039000000015 0x39203880014037b000f000e000d000c000c0005000e 0xf800f1000500030002000d0004000d
0xf800ee000500030002000d0004000d 0x42039900000015 0xb2039b00000015 0x398039a039c00000015
0x2e0012a039f0008000700010000000d0005000e 0xfe00b4000b0014000d00010000000d0005000e
0x800b400fd0014000d00010000000d0005000e 0xf603a100000015 0xf403a300000015 0x3a003a203a400000015 0xf403a700000015
0xf603a900000015 0x3a603a803aa00000015 0xf9000503ac00000015 0x3ad03af00000015 0xa03b100000015 0xf603b300000015
0x3b003b203b400000015 0xf9000903b600000015 0x3b703b900000015 0xf003bb00000015 0xf800e00188000d00050001000000100005000e
0xf8018f00df000d00050001000000100005000e 0xde018900f9000d00050001000000100005000e 0x31a046300000015 0x5c046500000015
0x4620464046600000015 0x41200f800bb000e000d0001000000100005000e 0xf800bc0415000e000d0001000000100005000e
0x10e00ba03b80014000d0001000000100005000e 0x10e023200f90014000d0004000000100005000e
0x2d300e0014d00fb000d00060005000000100005000e 0x10e046d00000015 0x24046f00000015 0x46c046e047000000015
0x47100de00f90014000d0005000000100005000e 0x110041400df0014000e0005000000100005000e
0x46702de0126001000090006000000100005000e 0x28700ba0111001400050002000100100005000e 0x3c047300000015 0x10e047500000015
0x4720474047600000015 0x14047900000015 0x110047b00000015 0x478047a047c00000015 0x10e045e001400120010000200100005000e
0x4e9010c04ab03e7000f00030000001800190006000f 0x16204b9012103e7000200000000001900190006000f
0x4b904ad03e7000200000000001900190006000f 0x501022f03e7000300020000001900190006000f
0x1e604b0012103e7000700020000001900190006000f 0x4b001e503e7000700020000001900190006000f
0x1e4010a012103e7000f00020000001900190006000f 0x10a01e703e7000f00020000001900190006000f
0x50c050b012103e7000f00030000001900190006000f 0x10a030f03e7000f00070000001900190006000f
0x3740116012103e70010000b0001001900190006000f 0x40a04bf012103e70010000d0001001900190006000f
0x510050e03110008000700010000001d0005000e 0x51405120511000f000800030001001d0005000e 0xc10155051600000015
0x517051900000015 0x12a051a051803e7000d00020002000000010006001f 0x2e30377051c00000015 0x51d051f00000015
0xec052100000015 0x12a052300000015 0x5200522052400000015 0x5250526051e03e7000d000b0007000000010006001f
0xda052900000015 0xdc052b00000015 0x3e502e7062800000015 0x629062b00000015
0x53905f4062a0001000d00070013000f00060006001f 0x5f3062d000f000000050006000000050024
0x62e06150627060e05ea000100010011000d00050006000100070024 0x63005f300da00dc001f03e703e7000f000100050006000200080024
0x5fd0633000f0000000d0006000000050024 0x63405fd00f400f6001f03e703e7000f0001000d0006000200080024 0x544055c063600000015
0x6370575063800000015 0x639063b00000015 0x53b063d00000015 0x155063f00000015 0xcf064100000015 0x1e3064300000015
0x1cf064500000015 0x1e401e6064600000015 0x6470579064800000015 0x649064b00000015 0xc7064d00000015 0xda00dc064e00000015
0xf400f6065000000015 0x458045a065200000015 0x58b065500000015 0x58d065700000015 0x2a3072d0005000400060002000500050010
0xd7072f0006000200050004000500050010 0x23f072f0006000200050004000500050010 0xe307310005000400060003000500050010
0x2a307310005000400060003000500050010 0xdb07330006000300050004000500050010 0xdf07330006000300050004000500050010
0x7320730072e072c072a07280726072407220720073500000011 0x73407370037007c0082001c001f000500030012
0x24307390004000200030000000500050010 0x201073b0003000000040002000500050010 0x243073d0006000200030000000500050010
0x73f0003000000060002000500050010 0xd307410006000200040000000500050010 0xe507410006000200040000000500050010
0x7430004000000060002000500050010 0xdb07450006000300040000000500050010 0xe507450006000300040000000500050010
0x7470004000000060003000500050010 0xdb07490006000300040002000500050010 0xe507490006000300040002000500050010
0x243074b0004000200060003000500050010 0x74a07480746074407420740073e073c073a0738074d00000011
0x243074f0004000200030000000500050010 0xdd074f0004000200030000000500050010 0x81c080f0021004100240013000d00030012
0xf7081f0005000400060003000d00050010 0x3e5081f0005000400060003000d00050010 0xff08210006000300050004000d00050010
0x820081e082300000011 0x822080f001f00410024003f000d00030012 0x39508250003000200050000000e00050010
0x41308270005000000030002000e00050010 0x39508290004000200050000000e00050010 0x48b082b0005000000040002000e00050010
0x337082d0004000200030000000e00050010 0x41b082f0003000000040002000e00050010 0x41308310004000500030000000e00050010
0x41b08330003000000040005000e00050010 0x41308350004000500030002000e00050010 0x39308370003000200040005000e00050010
0x836083408320830082e082c082a082808260824083900000011 0x838016d00040033000e00030012
0xe9083b0003000200050001000f00050010 0x105083d0005000100030002000f00050010 0x83c083a083f00000011
0x83e08410033000500420030000f00030012 0xb908430006000200050000000f00050010 0xf508430006000200050000000f00050010
0x41908450005000000060002000f00050010 0xff090d0005000100030002001400050010 0x111090d0005000100030002001400050010
0x90c090a090f00000011 0x90e0911005200500017000b00540030001400030012 0x12d09130005000100030000001400050010
0x48f09130005000100030000001400050010 0x2ff09130005000100030000001400050010 0x2e509150003000000050001001400050010
0x10f09150003000000050001001400050010 0x12d09170006000100030000001400050010 0x23f09170006000100030000001400050010
0x2ff09170006000100030000001400050010 0x2e509190003000000060001001400050010 0x49309190003000000060001001400050010
0x12d091b0006000100050000001400050010 0x23f091b0006000100050000001400050010 0x491091b0006000100050000001400050010
0x91d0005000000060001001400050010 0xcb091f0006000300050000001400050010 0x23f091f0006000300050000001400050010
0x10f091f0006000300050000001400050010 0x9210005000000060003001400050010 0x2e509230006000300050001001400050010
0x10f09230006000300050001001400050010 0x9250005000100060003001400050010
0x67409e50003000000050001000100050006000000080027 0x67809e70002000100030000000100050006000000080027
0x67409e90003000000020001000100050006000000080027 0x67a09eb0002000100050000000100050006000000080027
0x67409ed0005000000020001000100050006000000080027 0x67a09ef0002000300050000000100050006000000080027
0x67609f10005000000020003000100050006000000080027 0x67a09f30002000300050001000100050006000000080027
0x67809f50005000100020003000100050006000000080027
0x9f409f209f009ee09ec09ea09e809e609e409e209f70005000100050006000000050028
0x9f6062c0686068406820680067e09f803e70040004e00010005000600060018 0x67a09fb0003000200050001000100050006000000080027
0x67809fd0005000100030002000100050006000000080027 0x9fc09fa09ff0004000100050006000000050028
0x9fe062c0686068406820680067e067c03e70040004f00010005000600060018
0x9f6062c0686068406820680067e09f9067d0041004e00010005000600050018 0x68a0a0100050001000300020001000d0006000000080027
0xa000a0300040001000d0006000000050028 0xa0206320696069406920690068e068c03e70040004f0001000d000600060018
0x698000103e7000000000005000100060014 0x6de000203e700000010001a000300060014 0x71e000403e700010000000c000500060014
0x290736000803e700030000001c000500060014 0x7507360010000100060000001c000500060014
0x754000403e700010010001c000500060014"

/-- Rows, chunk 5. -/
noncomputable def rowsCore5 : List Nat := nats% "
0xb401640023000d00050001000000010005000e 0xb400240167000d00050001000000010005000e 0x16b0043016e00000015
0x16f017100000015 0xba017300000015 0x40017500000015 0x1720174017600000015 0x24017900000015 0x22017b00000015
0x178017a017c00000015 0x22017f00000015 0xb70023017e00000015 0x24018100000015 0x17f018300000015 0x17e0180018200000015
0x22018500000015 0xbd0023018400000015 0x24018700000015 0x185018900000015 0x1840186018800000015 0x22018b00000015
0x24018d00000015 0x18a018c018e00000015 0x13b019100000015 0x135019300000015 0x298029a029c00000015
0xe4029d00e100130010000f000200050005000e 0x23e00da025e00140010000f000200050005000e
0xe4026400dd00130012000f000200050005000e 0x26d00dc023f00140013000f000200050005000e 0x2a029f00000015 0x3002a100000015
0x29e02a002a400000015 0x2a500e200df001400130010000200050005000e 0x2a200e20245001400130011000200050005000e
0xe4024402a3001400130011000200050005000e 0x5402a700000015 0xda02a900000015 0x2a602a802aa00000015
0xe002ac024800d70010000d0009000400050005000e 0x2b1028d016c02af000f000e0008000500050005000e
0x29602b202af0011000e000a000500050005000e 0x27b027500d600120010000d000500050005000e
0x29300dc02ae0013000f000e000500050005000e 0x8c02b500000015 0x24202b700000015 0x2b402b602b800000015 0xda02bb00000015
0x5202bd00000015 0x2ba02bc02be00000015 0x4203bd00000015 0x3ba03bc03be00000015 0xfa03c100000015 0x4003c300000015
0x3c003c203c400000015 0x4203c700000015 0xfe03c900000015 0x3c603c803ca00000015 0xe03cd00000015 0xf803cf00000015
0x3cc03ce03d000000015 0xe03d300000015 0xfa03d500000015 0x3d203d403d600000015 0x1ec039d00c1000d000300020001000d0005000e
0xf6021900b400d9000f000500030001000d0005000e 0xf403db00000015 0xf603dd00000015 0x3da03dc03de00000015 0x1403e100000015
0x3e403e300000015 0x3e003e203e600000015 0x38b039e00b200ef000c000b00080001000d0005000e
0xf000b20389000d000c000b0001000d0005000e 0xf403bf00c0000f000d000b0002000d0005000e
0x10e0469001400120010000200100005000e 0x468048100000015 0x2c048300000015 0x4800482048400000015
0x47e0485001300120010000300100005000e 0x10e0032010300140010000f000400100005000e
0x10e033202de04040014000d000b000600100005000e 0x10e003c00fa030100140010000d000700100005000e
0x10e00fa031b00140010000d000900100005000e 0x10e045c00f900140010000d000900100005000e
0x1100102000d00140010000f000900100005000e 0x25f010e011503e7001400050001001800100006000f
0x3d10112046a03e70014000d0001001800100006000f 0x1d5020c011703e7000300020000001900100006000f
0x1f2011601d403e7000300020000001900100006000f 0x300011601b703e7000700020000001900100006000f
0x1b60116010303e7000f00020000001900100006000f 0x1f20447011903e7000f00030000001900100006000f
0x20c0118044603e7000f00030000001900100006000f 0x40011600f903e70010000d0001001900100006000f
0x48a0396048900060005000200120004000d 0x39602d901530265000d00060005000000120005000e
0x267048c048903e7001400050001001800120006000f 0x2da00e401610303000700060005000000130005000e
0x48e023f00060005000000140004000d 0x528052a052c00000015 0xda052f00000015 0xdc053100000015 0x52e0530053200000015
0xf4053500000015 0xf6053700000015 0x5340536053800000015 0x1e6053d00000015 0x1e4053f00000015 0x53c053e054000000015
0x54504b1054200000015 0x543054700000015 0x378054900000015 0x374054b00000015 0x548054a054c00000015
0x54d0541054600320000000b0007000200050001000100080021 0x1e6054f00000015 0x1e4055100000015 0x54e0550055200000015
0x378055500000015 0x374055700000015 0x5540556055800000015 0x55d04fb055a00000015 0x55b055f00000015
0x5590553055e00320000000c000b000200050001000100080021 0x5b7065900000015 0x455065b00000015 0x10d065d00000015
0x65105dd065e00000015 0x65f066100000015 0x5e0066300000015 0x4580662066400000015 0x65305df066600000015
0x667066900000015 0x373066b00000015 0x103066d00000015 0x5ea060e066e00000015 0x66f062f067000000015
0x64f0631067200000015 0x61b067500000015 0x621067700000015 0x5e3067900000015 0x671067b00000015 0x673067f00000015
0x23f068100000015 0xe3068300000015 0x2c7068500000015 0xdf068700000015 0x6510635068800000015 0x5f5068b00000015
0x16507510003000000040002000500050010 0x20107510003000000040002000500050010 0x750074e075300000011
0x75207550037007c0082001c0013000500030012 0x71c07550037007c0082001c000f000500030012
0x734071f00370083000c001f000500030012 0x752071f00370083000c0013000500030012 0x2a307570005000400060003000500050010
0xdb07590006000300050004000500050010 0xe507590006000300050004000500050010 0xdf07590006000300050004000500050010
0x7580756075b00000011 0xdd075d0005000400030000000500050010 0x241075f0003000000050004000500050010
0xdd07610006000400030000000500050010 0x7630003000000060004000500050010 0x26507650006000400050000000500050010
0x7670005000000060004000500050010 0x23f07690006000300050000000500050010 0x76b0005000000060003000500050010
0x23f076d0006000300050004000500050010 0xdd076f0005000400060003000500050010
0x76e076c076a07680766076407620760075e075c077100000011 0x7700773003600340083002c0037000500030012
0x7340775003600340083002c001f000500030012 0xb908470004000200050000000f00050010 0xf508470004000200050000000f00050010
0x41d08490005000000040002000f00050010 0x41b084b0004000200060000000f00050010 0x107084d0006000000040002000f00050010
0x419084f0004000500060000000f00050010 0x10708510006000000040005000f00050010 0x41908530004000500060002000f00050010
0x10708550006000200040005000f00050010 0x85408520850084e084c084a0848084608440842085700000011
0xb9085b0003000200050000000f00050010 0x105085d0005000000030002000f00050010 0xb9085f0004000200050000000f00050010
0x41d08610005000000040002000f00050010 0xb908630004000200030000000f00050010 0x8650003000000040002000f00050010
0x23d08670004000500030000000f00050010 0x8690003000000040005000f00050010 0x105086b0004000500030002000f00050010
0x86d0003000200040005000f00050010 0x86c086a08680866086408620860085e085c085a086f00000011
0x86e085900330004000200430033000f00030012 0x85608410033000300420073000f00030012 0x86e08710033000300420033000f00030012
0x23d08730005000100030000000f00050010 0x92409220920091e091c091a0918091609140912092700000011
0x90e090900510017000b00440030001400030012 0x926092900510017000a000800450035001400030012
0x926092b00510017000900440035001400030012 0x926092d00510016000e000900460035001400030012
0x371092f0004000200030000001600050010 0x22b09310003000000040002001600050010 0x930092e093300000011
0x93209350063005900470021006c001600030012 0x93700170043003f0006007e001800030012 0x22d093b0004000200030000001800050010
0x109093b0004000200030000001800050010 0xbf093d0003000000040002001800050010 0xf3093d0003000000040002001800050010
0x93c093a093f00000011 0x93e093900170043003e003c0016006c001800030012 0x93e094100170043003d0006006c001800030012
0x11309430003000200050000001800050010 0x10109450005000000030002001800050010 0x48d09470004000200050000001800050010
0x10109490005000000040002001800050010 0x109094b0004000200030000001800050010 0xf3094d0003000000040002001800050010
0x109094f0004000500030000001800050010 0x11309510003000000040005001800050010 0x550776000803e700030000002c000500060014
0x7720004000100010008002c000500060014 0x774000403e700010020002c000500060014 0x77e00010001000000080019000600060014
0x79600020001000000000012000700060014 0x7ca00100001000600000030000b00060014
0x37007d080c00080001000500000038000b00060014 0x21080a00200001000d00300038000b00060014
0x80e00040001000100000024000d00060014 0x816000403e7000100240026000d00060014 0x84000020001000200000042000f00060014
0x870000203e7000200400042000f00060014 0x858000203e7000200400043000f00060014 0x88800020001000200040046000f00060014
0x8c800200001000b00000060001000060014 0x8e0002003e7000b00600061001000060014 0x2108fe00200001000d00000068001000060014
0x210906002003e7000d00680069001000060014 0x90800040001000400000044001400060014 0x92a000403e7000400400044001400060014
0x928000403e7000400400045001400060014 0x92c00020001000200040046001400060014 0x91000040001000d00100054001400060014
0x934000103e7000100200021001600060014 0x936000203e7000000000006001800060014"

/-- Packed rows of core Core, in chunks. -/
noncomputable def rowsCore : List (List Nat) := [rowsCore0, rowsCore1, rowsCore2, rowsCore3, rowsCore4, rowsCore5]

end Minimality.H09.SAT
