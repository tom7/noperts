-- Generated; do not edit by hand.
module

public meta import Minimality.SAT.Data
public import Minimality.SignSAT.ClassDec
public import Minimality.Type16SAT.RuleData

@[expose] public section

/-!
Core ONEH of type 16: untrusted data, every row is checked in Lean.

Names: terms of `W` (TCore) in the prefix notation of `prefix_terms%` (Minimality/SAT/Data.lean); variable `i` of a row is name `i`,
counted from 1.  Rows: one number per clause, as `Minimality.SATRow.decRow` reads it: 16 bit digits, low digit first: family + 1,
the number of parameters, the parameters, and a code for each literal, `2 i + (1 if negated)`.
-/

set_option maxRecDepth 100000
open Minimality.H16T.SAT Minimality.H16.SAT Minimality.H29.SAT

open Minimality.SignSAT
attribute [local instance] Minimality.H16.SAT.shape Minimality.H16.SAT.ruleData Minimality.H16.SAT.tieData
namespace Minimality.H16K.SAT

/-- Names, chunk 0. -/
noncomputable def namesONEH0 : List W := prefix_terms% W V "
base fv 2 3 5 base ng fv 2 3 5 base kv 0 1 16 base ng kv 0 1 16 base fv 1 0 2 base ng fv 1 0 2 base kv 1 10 16 base ng
kv 1 10 16 base fv 0 1 6 base ng fv 0 1 6 base gate T ng fv 0 1 6 T ng kv 0 1 16 base gate T fv 0 1 6 T kv 0 1 16 base
gate F gate T fv 0 1 6 T kv 0 1 16 F gate T ng fv 0 1 6 T ng kv 0 1 16 base gate T fv 0 1 6 T ng kv 0 1 16 base gate T
kv 0 1 16 T ng fv 0 1 6 base gate F gate T fv 0 1 6 T ng kv 0 1 16 F gate T kv 0 1 16 T ng fv 0 1 6 base kv 0 2 13
base ng kv 0 2 13 base fv 3 2 5 base ng fv 3 2 5 base fv 3 1 5 base ng fv 3 1 5 base kv 1 9 17 base ng kv 1 9 17 base
fv 7 0 3 base ng fv 7 0 3 base fv 5 3 6 base ng fv 5 3 6 base fv 6 3 5 base ng fv 6 3 5 base fv 2 3 6 base ng fv 2 3 6
base fv 3 1 2 base fv 0 1 4 base ng fv 0 1 4 base fv 3 1 4 base ng fv 3 1 4 base fv 3 4 5 base ng fv 3 4 5 base fv 0 4
6 base ng fv 0 4 6 base fv 4 3 5 base ng fv 4 3 5 base fv 1 0 4 base ng fv 1 0 4 base fv 4 1 2 base fv 2 1 3 base ng
fv 2 1 3 base gate T ng fv 2 1 3 T ng fv 4 3 5 base gate T fv 2 1 3 T fv 4 3 5 base gate F gate T fv 2 1 3 T fv 4 3 5
F gate T ng fv 2 1 3 T ng fv 4 3 5 base gate T fv 4 1 3 T ng fv 1 0 2 base gate T fv 1 0 2 T ng fv 4 1 3 base gate F
gate T fv 1 0 2 T ng fv 4 1 3 F gate T fv 4 1 3 T ng fv 1 0 2 base fv 2 1 6 base ng fv 2 1 6 base gate T ng fv 2 1 6 T
ng fv 4 3 5 base gate T fv 2 1 6 T fv 4 3 5 base gate F gate T fv 2 1 6 T fv 4 3 5 F gate T ng fv 2 1 6 T ng fv 4 3 5
base gate T fv 1 0 4 T ng fv 0 1 6 base gate T fv 0 1 6 T ng fv 1 0 4 base gate F gate T fv 0 1 6 T ng fv 1 0 4 F gate
T fv 1 0 4 T ng fv 0 1 6 base gate T ng fv 2 3 6 T ng fv 4 3 5 base gate T fv 2 3 6 T fv 4 3 5 base gate F gate T fv 2
3 6 T fv 4 3 5 F gate T ng fv 2 3 6 T ng fv 4 3 5 base gate T fv 4 3 5 T ng fv 2 3 6 base gate F gate T fv 2 3 6 T ng
fv 4 3 5 F gate T fv 4 3 5 T ng fv 2 3 6 base fv 2 5 6 base fv 2 1 5 base ng fv 2 1 5 base fv 5 0 2 base ng fv 5 0 2
base fv 5 0 6 base ng fv 5 0 6 base fv 6 0 2 base ng fv 6 0 2 base fv 1 2 4 base ng fv 1 2 4 base fv 7 0 6 base ng fv
7 0 6 base fv 3 2 4 base ng fv 3 2 4 base fv 5 0 3 base ng fv 5 0 3 base ng fv 6 0 3 base fv 7 3 6 base ng fv 7 3 6
base fv 4 1 5 base ng fv 4 1 5 base nv 0 4 5 base ng nv 0 4 5 base fv 4 2 5 base ng fv 4 2 5 base nv 1 4 7 base ng nv
1 4 7 base gate T fv 7 0 6 T ng fv 4 3 5 base gate T fv 4 3 5 T ng fv 7 0 6 base gate F gate T fv 4 3 5 T ng fv 7 0 6
F gate T fv 7 0 6 T ng fv 4 3 5 base fv 6 2 5 base ng fv 6 2 5 base fv 7 1 6 base ng fv 7 1 6 base gate T fv 7 0 3 T
ng fv 0 1 6 base gate T fv 0 1 6 T ng fv 7 0 3 base gate F gate T fv 0 1 6 T ng fv 7 0 3 F gate T fv 7 0 3 T ng fv 0 1
6 base nv 2 3 5 base ng nv 2 3 5 base nv 2 3 6 base ng nv 2 3 6 base gate T ng fv 2 3 5 T ng fv 6 0 3 base gate T fv 2
3 5 T fv 6 0 3 base gate F gate T fv 2 3 5 T fv 6 0 3 F gate T ng fv 2 3 5 T ng fv 6 0 3 base gate T ng fv 2 3 5 T ng
nv 0 4 5 base gate T fv 2 3 5 T nv 0 4 5 base gate F gate T fv 2 3 5 T nv 0 4 5 F gate T ng fv 2 3 5 T ng nv 0 4 5
base gate T fv 4 3 5 T ng fv 5 0 2 base gate T fv 5 0 2 T ng fv 4 3 5 base gate F gate T fv 4 3 5 T ng fv 5 0 2 F gate
T fv 5 0 2 T ng fv 4 3 5 base gate T ng fv 3 1 5 T ng nv 0 4 5 base gate T fv 3 1 5 T nv 0 4 5 base gate F gate T fv 3
1 5 T nv 0 4 5 F gate T ng fv 3 1 5 T ng nv 0 4 5 base gate T fv 3 1 5 T ng nv 0 4 5 base gate F gate T fv 3 1 5 T ng
nv 0 4 5 F gate T nv 0 4 5 T ng fv 3 1 5 base gate T ng fv 4 1 5 T ng fv 5 0 3 base gate T fv 4 1 5 T fv 5 0 3 base
gate F gate T fv 4 1 5 T fv 5 0 3 F gate T ng fv 4 1 5 T ng fv 5 0 3 base gate T fv 5 3 6 T ng fv 3 2 5 base gate T fv
3 2 5 T ng fv 5 3 6 base gate F gate T fv 3 2 5 T ng fv 5 3 6 F gate T fv 5 3 6 T ng fv 3 2 5 base gate T ng fv 5 0 3
T ng fv 7 3 6 base gate T fv 5 0 3 T fv 7 3 6 base gate F gate T fv 5 0 3 T fv 7 3 6 F gate T ng fv 5 0 3 T ng fv 7 3
6 base nv 3 6 7 base ng nv 3 6 7 base gate T fv 4 2 5 T ng fv 5 0 2 base gate T fv 5 0 2 T ng fv 4 2 5 base gate F
gate T fv 4 2 5 T ng fv 5 0 2 F gate T fv 5 0 2 T ng fv 4 2 5 base gate T fv 2 3 6 T fv 4 1 5 base gate F gate T fv 2
3 6 T fv 4 1 5 F gate T ng fv 2 3 6 T ng fv 4 1 5 base gate T ng fv 1 0 4 T ng fv 3 1 5 base gate T fv 1 0 4 T fv 3 1
5 base gate F gate T fv 1 0 4 T fv 3 1 5 F gate T ng fv 1 0 4 T ng fv 3 1 5 base gate T fv 3 1 5 T ng fv 2 3 5 base
gate T fv 2 3 5 T ng fv 3 1 5 base gate F gate T fv 2 3 5 T ng fv 3 1 5 F gate T fv 3 1 5 T ng fv 2 3 5 base gate T ng
fv 2 3 5 T ng nv 1 4 7 base gate T fv 2 3 5 T nv 1 4 7 base gate F gate T fv 2 3 5 T nv 1 4 7 F gate T ng fv 2 3 5 T
ng nv 1 4 7 base gate T nv 1 4 7 T ng fv 2 3 5 base gate T fv 2 3 5 T ng nv 1 4 7 base gate F gate T fv 2 3 5 T ng nv
1 4 7 F gate T nv 1 4 7 T ng fv 2 3 5 base gate T ng fv 1 2 4 T ng fv 4 3 5 base gate T fv 1 2 4 T fv 4 3 5 base gate
F gate T fv 1 2 4 T fv 4 3 5 F gate T ng fv 1 2 4 T ng fv 4 3 5 base gate T fv 1 2 4 T ng fv 4 3 5 base gate T fv 4 3
5 T ng fv 1 2 4 base gate F gate T fv 1 2 4 T ng fv 4 3 5 F gate T fv 4 3 5 T ng fv 1 2 4 base gate T fv 6 3 5 T ng fv
2 1 5 base gate T fv 2 1 5 T ng fv 6 3 5 base gate F gate T fv 2 1 5 T ng fv 6 3 5 F gate T fv 6 3 5 T ng fv 2 1 5
base gate T ng fv 1 2 4 T ng fv 5 3 6 base gate T fv 1 2 4 T fv 5 3 6 base gate F gate T fv 1 2 4 T fv 5 3 6 F gate T
ng fv 1 2 4 T ng fv 5 3 6 base gate T ng fv 2 1 5 T ng fv 7 3 6 base gate T fv 2 1 5 T fv 7 3 6 base gate F gate T fv
2 1 5 T fv 7 3 6 F gate T ng fv 2 1 5 T ng fv 7 3 6 base gate T fv 1 2 4 T fv 6 3 5 base gate F gate T fv 1 2 4 T fv 6
3 5 F gate T ng fv 1 2 4 T ng fv 6 3 5 base gate T fv 7 1 6 T ng fv 2 3 5 base gate T fv 2 3 5 T ng fv 7 1 6 base gate
F gate T fv 2 3 5 T ng fv 7 1 6 F gate T fv 7 1 6 T ng fv 2 3 5 base gate T ng fv 3 2 4 T ng nv 1 4 7 base gate T fv 3
2 4 T nv 1 4 7 base gate F gate T fv 3 2 4 T nv 1 4 7 F gate T ng fv 3 2 4 T ng nv 1 4 7 base gate T nv 1 4 7 T ng fv
3 2 4 base gate T fv 3 2 4 T ng nv 1 4 7 base gate F gate T fv 3 2 4 T ng nv 1 4 7 F gate T nv 1 4 7 T ng fv 3 2 4
base gate T ng fv 1 2 4 T ng fv 7 0 6 base gate T fv 1 2 4 T fv 7 0 6 base gate F gate T fv 1 2 4 T fv 7 0 6 F gate T
ng fv 1 2 4 T ng fv 7 0 6 base gate T fv 1 2 4 T ng fv 7 0 6 base gate T fv 7 0 6 T ng fv 1 2 4 base gate F gate T fv
1 2 4 T ng fv 7 0 6 F gate T fv 7 0 6 T ng fv 1 2 4 base gate T nv 1 4 7 T ng fv 3 2 5 base gate T fv 3 2 5 T ng nv 1
4 7 base gate F gate T fv 3 2 5 T ng nv 1 4 7 F gate T nv 1 4 7 T ng fv 3 2 5 base gate T fv 4 2 5 T fv 7 3 6 base
gate F gate T fv 4 2 5 T fv 7 3 6 F gate T ng fv 4 2 5 T ng fv 7 3 6 base gate T nv 1 4 7 T ng fv 3 4 5 base gate T fv
3 4 5 T ng nv 1 4 7 base gate F gate T fv 3 4 5 T ng nv 1 4 7 F gate T nv 1 4 7 T ng fv 3 4 5 base gate T fv 3 4 5 T
ng fv 2 1 5 base gate T fv 2 1 5 T ng fv 3 4 5 base gate F gate T fv 2 1 5 T ng fv 3 4 5 F gate T fv 3 4 5 T ng fv 2 1
5 base gate T ng fv 3 4 5 T ng fv 6 2 5 base gate T fv 3 4 5 T fv 6 2 5 base gate F gate T fv 3 4 5 T fv 6 2 5 F gate
T ng fv 3 4 5 T ng fv 6 2 5 base gate T fv 6 2 5 T ng fv 3 4 5 base gate T fv 3 4 5 T ng fv 6 2 5 base gate F gate T
fv 3 4 5 T ng fv 6 2 5 F gate T fv 6 2 5 T ng fv 3 4 5"

/-- Names, chunk 1. -/
noncomputable def namesONEH1 : List W := prefix_terms% W V "
base tp 0 1 base tq 0 2 base tp 0 3 base tp 0 5 base tp 0 9 base tq 0 9 base tq 0 10 base tp 0 16 base tq 0 16 base tp
0 17 base tq 0 17 base tp 0 18 base tq 0 18 base tq 0 20 base tq 0 25 base tp 1 2 base tq 1 2 base tp 1 3 base tq 1 3
base tp 1 4 base tp 1 5 base tq 1 5 base tq 1 7 base tp 1 8 base tp 1 9 base tq 1 10 base tp 1 12 base tq 1 12 base tp
1 13 base tq 1 13 base tq 1 14 base tq 1 15 base tp 1 16 base tq 1 16 base tp 1 17 base tq 1 17 base tp 1 18 base tq 1
18 base tp 1 19 base tq 1 19 base tp 1 21 base tq 1 22 base tp 1 24 base tq 1 24 base tp 1 25 base tq 1 25 base tp 1
26 base tq 1 26 base tq 1 27 base tp 1 28 base tq 1 30 base tq 1 31 base tp 1 32 base tp 1 33 base tq 1 33 base tp 1
34 base tq 1 34 base tp 1 35 base tq 1 35 base tp 2 3 base tq 2 3 base tp 2 4 base tp 2 5 base tq 2 5 base tp 2 6 base
tp 2 8 base tq 2 8 base tp 2 9 base tq 2 9 base tp 2 10 base tq 2 10 base tp 2 12 base tq 2 12 base tp 2 13 base tq 2
13 base tq 2 15 base tp 2 16 base tq 2 16 base tp 2 17 base tq 2 17 base tp 2 18 base tq 2 18 base tp 2 19 base tq 2
19 base tq 2 22 base tp 2 24 base tq 2 24 base tp 2 25 base tq 2 25 base tp 2 26 base tq 2 26 base tp 2 27 base tq 2
27 base tp 2 28 base tq 2 30 base tq 2 31 base tq 2 32 base tp 2 33 base tp 2 34 base tq 2 34 base tp 3 4 base tq 3 4
base tp 3 5 base tq 3 5 base tp 3 6 base tq 3 6 base tp 3 7 base tp 3 8 base tp 3 9 base tq 3 9 base tp 3 10 base tq 3
10 base tp 3 12 base tq 3 12 base tp 3 13 base tq 3 13 base tp 3 16 base tq 3 16 base tp 3 17 base tq 3 17 base tp 3
18 base tq 3 18 base tp 3 20 base tp 3 21 base tq 3 22 base tp 3 24 base tq 3 24 base tp 3 25 base tq 3 25 base tp 3
26 base tq 3 26 base tp 3 27 base tq 3 27 base tp 3 28 base tp 3 30 base tp 3 33 base tq 3 33 base tp 3 34 base tq 3
34 base tp 4 5 base tq 4 5 base tq 4 10 base tp 4 13 base tp 4 16 base tq 4 16 base tp 4 18 base tq 4 22 base tp 4 25
base tq 4 25 base tq 4 27 base tp 5 7 base tp 5 8 base tq 5 8 base tp 5 9 base tq 5 9 base tp 5 10 base tq 5 10 base
tp 5 11 base tq 5 11 base tp 5 12 base tq 5 12 base tp 5 13 base tq 5 13 base tp 5 14 base tp 5 15 base tq 5 15 base
tp 5 16 base tq 5 16 base tp 5 17 base tq 5 17 base tp 5 18 base tq 5 18 base tp 5 19 base tq 5 19 base tp 5 20 base
tq 5 20 base tp 5 21 base tq 5 21 base tp 5 23 base tp 5 24 base tq 5 24 base tp 5 25 base tq 5 25 base tp 5 26 base
tp 5 27 base tq 5 27 base tp 5 28 base tp 5 31 base tp 5 32 base tp 5 33 base tq 5 33 base tp 5 34 base tq 5 34 base
tp 5 35 base tq 5 35 base tp 6 9 base tp 6 16 base tq 6 16 base tq 6 17 base tp 6 18"

/-- Names, chunk 2. -/
noncomputable def namesONEH2 : List W := prefix_terms% W V "
base tq 6 18 base tq 6 19 base tp 6 21 base tp 6 25 base tq 7 8 base tp 7 9 base tq 7 10 base tp 7 16 base tq 7 16
base tp 7 17 base tq 7 17 base tp 7 19 base tp 7 20 base tq 7 21 base tp 8 9 base tq 8 9 base tp 8 10 base tq 8 10
base tp 8 12 base tp 8 13 base tp 8 16 base tq 8 16 base tp 8 17 base tq 8 17 base tq 8 18 base tq 8 19 base tp 8 20
base tq 8 20 base tp 8 22 base tp 8 23 base tp 8 24 base tp 8 25 base tq 8 25 base tp 8 26 base tq 8 26 base tq 8 28
base tp 8 33 base tq 8 34 base tp 9 10 base tq 9 10 base tp 9 12 base tq 9 12 base tq 9 13 base tp 9 16 base tq 9 16
base tp 9 17 base tq 9 17 base tp 9 18 base tq 9 18 base tp 9 19 base tq 9 19 base tp 9 20 base tp 9 21 base tq 9 21
base tp 9 24 base tp 9 25 base tq 9 25 base tq 9 26 base tq 9 27 base tq 9 33 base tp 9 34 base tq 9 34 base tp 9 35
base tq 9 35 base tp 10 12 base tq 10 12 base tq 10 13 base tp 10 16 base tq 10 16 base tp 10 17 base tq 10 17 base tp
10 18 base tq 10 18 base tp 10 19 base tq 10 19 base tq 10 22 base tp 10 23 base tp 10 24 base tp 10 25 base tq 10 25
base tq 10 26 base tp 10 30 base tq 10 32 base tp 10 34 base tq 10 34 base tp 10 35 base tq 10 35 base tp 11 13 base
tp 11 16 base tq 11 16 base tq 11 17 base tp 11 25 base tp 11 26 base tq 11 34 base tp 12 13 base tp 12 14 base tp 12
16 base tq 12 16 base tp 12 17 base tq 12 17 base tq 12 18 base tq 12 19 base tp 12 23 base tq 12 23 base tp 12 24
base tq 12 24 base tq 12 25 base tp 12 27 base tq 12 28 base tq 12 29 base tp 12 30 base tq 12 30 base tp 12 31 base
tq 12 32 base tq 12 34 base tq 13 14 base tp 13 16 base tq 13 16 base tp 13 17 base tq 13 17 base tp 13 18 base tq 13
18 base tp 13 19 base tq 13 19 base tp 13 20 base tp 13 21 base tq 13 21 base tp 13 22 base tq 13 23 base tp 13 25
base tq 13 25 base tp 13 26 base tp 13 27 base tq 13 27 base tq 13 30 base tq 13 31 base tq 13 32 base tp 13 33 base
tq 13 33 base tp 13 34 base tq 13 34 base tp 14 16 base tq 14 16 base tp 14 17 base tq 14 17 base tp 14 18 base tq 14
18 base tp 14 25 base tp 14 27 base tq 14 34 base tp 15 16 base tq 15 16 base tp 15 17 base tq 15 17 base tp 15 27
base tq 15 30 base tq 15 33 base tp 16 17 base tq 16 17 base tp 16 18 base tq 16 18 base tp 16 19 base tq 16 19 base
tp 16 20 base tq 16 20 base tp 16 21 base tq 16 21 base tp 16 22 base tq 16 22 base tp 16 24 base tq 16 24 base tp 16
25 base tq 16 25 base tp 16 26 base tq 16 26 base tp 16 27 base tp 16 28 base tq 16 30 base tq 16 31 base tp 16 33
base tq 16 33 base tp 16 34 base tq 16 34 base tq 16 35 base tp 17 18 base tq 17 18 base tp 17 19 base tq 17 19 base
tp 17 20 base tq 17 21 base tp 17 22 base tq 17 22 base tp 17 23 base tq 17 23 base tq 17 24 base tp 17 25 base tq 17
25 base tq 17 26 base tp 17 27 base tq 17 27"

/-- Names, chunk 3. -/
noncomputable def namesONEH3 : List W := prefix_terms% W V "
base tq 17 28 base tp 17 30 base tp 17 31 base tp 17 33 base tq 17 33 base tp 17 34 base tq 17 34 base tp 17 35 base
tp 18 19 base tq 18 19 base tp 18 20 base tq 18 20 base tq 18 21 base tq 18 22 base tq 18 23 base tp 18 24 base tp 18
25 base tq 18 25 base tp 18 27 base tq 18 27 base tq 18 30 base tq 18 31 base tq 18 32 base tp 18 33 base tq 18 33
base tp 18 34 base tq 18 34 base tp 19 20 base tq 19 21 base tp 19 22 base tq 19 22 base tp 19 23 base tq 19 25 base
tp 19 30 base tp 19 33 base tq 19 33 base tp 19 34 base tp 20 25 base tq 20 25 base tp 20 26 base tp 22 22 base tp 22
25 base tp 22 33 base tp 25 25 base tp 25 34 base tq 25 34 base tp 26 26 base tp 28 30 base tq 28 34 base tq 30 33
base tp 33 33 base tp 34 34 base br 0 1 3 4 base br 0 1 2 6 base ng br 0 1 2 6 base ng lv 0 1 2 4 5 base gate T ng kv
0 1 16 T tp 0 3 base gate T kv 0 1 16 T tq 0 3 base gate F gate T kv 0 1 16 T tq 0 3 F gate T ng kv 0 1 16 T tp 0 3
base lv 0 1 4 3 6 base lv 0 1 4 5 6 base lv 0 1 5 3 6 base ng lv 0 1 5 3 6 base ng lv 0 2 6 1 5 base lv 0 1 6 3 5 base
ng lv 0 1 6 3 5 base lv 0 2 6 4 5 base ng lv 0 2 6 4 5 base lv 0 1 6 4 5 base lv 0 1 2 3 5 base ng lv 0 1 2 3 5 base
lv 0 1 3 2 5 base ng lv 0 1 3 2 5 base gate T fv 1 0 2 T ng kv 1 9 17 base gate T kv 1 9 17 T ng fv 1 0 2 base gate F
gate T fv 1 0 2 T ng kv 1 9 17 F gate T kv 1 9 17 T ng fv 1 0 2 base lv 3 4 5 0 2 base ng lv 3 4 5 0 2 base gate T kv
0 1 16 T tp 0 19 base gate T ng kv 0 1 16 T tq 0 19 base gate F gate T kv 0 1 16 T tp 0 19 F gate T ng kv 0 1 16 T tq
0 19 base lv 0 3 4 5 6 base lv 1 2 5 0 3 base ng lv 1 2 5 0 3 base lv 2 5 6 0 3 base ng lv 2 5 6 0 3 base gate T fv 1
0 4 T kv 1 9 17 base gate F gate T fv 1 0 4 T kv 1 9 17 F gate T ng fv 1 0 4 T ng kv 1 9 17 base gate T fv 1 0 4 T ng
kv 1 9 17 base gate T kv 1 9 17 T ng fv 1 0 4 base gate F gate T fv 1 0 4 T ng kv 1 9 17 F gate T kv 1 9 17 T ng fv 1
0 4 base gate T ng fv 1 0 4 T ng kv 1 10 16 base gate T fv 1 0 4 T kv 1 10 16 base gate F gate T fv 1 0 4 T kv 1 10 16
F gate T ng fv 1 0 4 T ng kv 1 10 16 base gate T fv 1 0 4 T ng kv 1 10 16 base gate T kv 1 10 16 T ng fv 1 0 4 base
gate F gate T fv 1 0 4 T ng kv 1 10 16 F gate T kv 1 10 16 T ng fv 1 0 4 base lv 0 3 4 2 5 base ng lv 0 3 4 2 5 base
lv 1 2 5 0 6 base mv 5 8 16 base lv 0 2 6 3 5 base ng lv 0 2 6 3 5 base lv 3 4 5 0 6 base ng lv 3 4 5 0 6 base ng lv 1
2 6 4 5 base lv 1 2 5 3 6 base ng lv 1 2 5 3 6 base lv 1 2 6 3 5 base ng lv 1 2 6 3 5 base lv 2 3 6 1 5 base ng lv 2 3
6 1 5 base lv 3 4 6 1 5 base ng lv 3 4 6 1 5 base lv 3 4 5 1 6 base ng lv 3 4 5 1 6 base br 2 3 4 6 base gate T ng fv
0 1 6 T tp 0 12 base gate T fv 0 1 6 T tq 0 12 base gate F gate T fv 0 1 6 T tq 0 12 F gate T ng fv 0 1 6 T tp 0 12
base gate T br 0 1 2 6 T tq 1 3 base gate T ng br 0 1 2 6 T tp 1 3 base gate F gate T br 0 1 2 6 T tq 1 3 F gate T ng
br 0 1 2 6 T tp 1 3 base gate T kv 0 1 16 T tq 0 1 base gate T ng kv 0 1 16 T tp 0 1 base gate F gate T kv 0 1 16 T tq
0 1 F gate T ng kv 0 1 16 T tp 0 1 base gate T kv 0 1 16 T tp 0 1 base gate T ng kv 0 1 16 T tq 0 1 base gate F gate T
kv 0 1 16 T tp 0 1 F gate T ng kv 0 1 16 T tq 0 1 base gate T ng kv 0 1 16 T tq 1 5 base gate T kv 0 1 16 T tp 1 5
base gate F gate T kv 0 1 16 T tp 1 5 F gate T ng kv 0 1 16 T tq 1 5 base gate T ng kv 0 1 16 T tq 1 6 base gate T kv
0 1 16 T tp 1 6 base gate F gate T kv 0 1 16 T tp 1 6 F gate T ng kv 0 1 16 T tq 1 6 base gate T ng kv 0 1 16 T tp 1 6
base gate T kv 0 1 16 T tq 1 6 base gate F gate T kv 0 1 16 T tq 1 6 F gate T ng kv 0 1 16 T tp 1 6 base gate T ng kv
0 1 16 T tp 1 14 base gate T kv 0 1 16 T tq 1 14 base gate F gate T kv 0 1 16 T tq 1 14 F gate T ng kv 0 1 16 T tp 1
14 base gate T ng kv 1 9 17 T tp 1 2 base gate T kv 1 9 17 T tq 1 2 base gate F gate T kv 1 9 17 T tq 1 2 F gate T ng
kv 1 9 17 T tp 1 2 base gate T lv 0 1 5 2 4 T tp 1 18 base gate T ng lv 0 1 5 2 4 T tq 1 18 base gate F gate T lv 0 1
5 2 4 T tp 1 18 F gate T ng lv 0 1 5 2 4 T tq 1 18 base gate T ng kv 1 10 16 T tp 1 7 base gate T kv 1 10 16 T tq 1 7
base gate F gate T kv 1 10 16 T tq 1 7 F gate T ng kv 1 10 16 T tp 1 7 base gate T ng kv 1 9 17 T tp 1 16 base gate F
gate T kv 1 9 17 T tq 1 16 F gate T ng kv 1 9 17 T tp 1 16 base gate T fv 2 3 6 T tp 1 2 base gate F gate T fv 2 3 6 T
tp 1 2 F gate T ng fv 2 3 6 T tq 1 2 base gate T ng fv 1 0 2 T tq 1 3 base gate T fv 1 0 2 T tp 1 3 base gate F gate T
fv 1 0 2 T tp 1 3 F gate T ng fv 1 0 2 T tq 1 3 base gate F gate T fv 2 3 6 T tq 1 7 F gate T ng fv 2 3 6 T tp 1 7
base gate T fv 2 1 3 T tp 1 17 base gate T ng fv 2 1 3 T tq 1 17 base gate F gate T fv 2 1 3 T tp 1 17 F gate T ng fv
2 1 3 T tq 1 17 base gate F gate T fv 2 3 6 T tq 1 10 F gate T ng fv 2 3 6 T tp 1 10 base gate T fv 2 1 6 T tp 1 17
base gate T ng fv 2 1 6 T tq 1 17 base gate F gate T fv 2 1 6 T tp 1 17 F gate T ng fv 2 1 6 T tq 1 17 base gate T ng
fv 1 0 2 T tq 1 12 base gate T fv 1 0 2 T tp 1 12 base gate F gate T fv 1 0 2 T tp 1 12 F gate T ng fv 1 0 2 T tq 1 12
base gate T fv 5 0 2 T tq 1 12 base gate T ng fv 5 0 2 T tp 1 12 base gate F gate T fv 5 0 2 T tq 1 12 F gate T ng fv
5 0 2 T tp 1 12 base gate T ng fv 5 0 6 T tp 1 2 base gate T fv 5 0 6 T tq 1 2 base gate F gate T fv 5 0 6 T tq 1 2 F
gate T ng fv 5 0 6 T tp 1 2 base gate T fv 5 0 3 T tp 1 5 base gate T ng fv 5 0 3 T tq 1 5 base gate F gate T fv 5 0 3
T tp 1 5 F gate T ng fv 5 0 3 T tq 1 5 base gate T ng fv 3 4 5 T tp 1 8 base gate F gate T fv 3 4 5 T tq 1 8 F gate T
ng fv 3 4 5 T tp 1 8 base gate T ng fv 3 1 4 T tp 1 18 base gate T fv 3 1 4 T tq 1 18 base gate F gate T fv 3 1 4 T tq
1 18 F gate T ng fv 3 1 4 T tp 1 18 base gate T ng fv 3 2 4 T tp 1 13 base gate T fv 3 2 4 T tq 1 13 base gate F gate
T fv 3 2 4 T tq 1 13 F gate T ng fv 3 2 4 T tp 1 13 base gate T ng fv 3 2 4 T tq 1 17 base gate T fv 3 2 4 T tp 1 17
base gate F gate T fv 3 2 4 T tp 1 17 F gate T ng fv 3 2 4 T tq 1 17 base gate T ng fv 3 4 5 T tp 1 12 base gate F
gate T fv 3 4 5 T tq 1 12 F gate T ng fv 3 4 5 T tp 1 12 base gate T ng fv 3 2 4 T tp 1 18 base gate T fv 3 2 4 T tq 1
18 base gate F gate T fv 3 2 4 T tq 1 18 F gate T ng fv 3 2 4 T tp 1 18 base gate T fv 3 4 5 T tq 1 15 base gate T ng
fv 3 4 5 T tp 1 15 base gate F gate T fv 3 4 5 T tq 1 15 F gate T ng fv 3 4 5 T tp 1 15 base gate T fv 4 1 2 T tp 1 16
base gate T ng fv 4 1 2 T tq 1 16 base gate F gate T fv 4 1 2 T tp 1 16 F gate T ng fv 4 1 2 T tq 1 16 base gate F
gate T fv 1 0 4 T tp 1 5 F gate T ng fv 1 0 4 T tq 1 5"

/-- Names, chunk 4. -/
noncomputable def namesONEH4 : List W := prefix_terms% W V "
base gate T fv 4 2 5 T tp 1 18 base gate F gate T fv 4 2 5 T tp 1 18 F gate T ng fv 4 2 5 T tq 1 18 base gate T ng fv
1 0 4 T tp 1 16 base gate T fv 1 0 4 T tq 1 16 base gate F gate T fv 1 0 4 T tq 1 16 F gate T ng fv 1 0 4 T tp 1 16
base gate T ng fv 1 0 4 T tq 1 18 base gate T fv 1 0 4 T tp 1 18 base gate F gate T fv 1 0 4 T tp 1 18 F gate T ng fv
1 0 4 T tq 1 18 base gate T fv 5 0 6 T tq 1 12 base gate T ng fv 5 0 6 T tp 1 12 base gate F gate T fv 5 0 6 T tq 1 12
F gate T ng fv 5 0 6 T tp 1 12 base gate T fv 5 0 6 T tq 1 19 base gate T ng fv 5 0 6 T tp 1 19 base gate F gate T fv
5 0 6 T tq 1 19 F gate T ng fv 5 0 6 T tp 1 19 base gate T ng fv 7 0 6 T tp 1 12 base gate F gate T fv 7 0 6 T tq 1 12
F gate T ng fv 7 0 6 T tp 1 12 base gate T ng fv 1 2 4 T tp 1 16 base gate T fv 1 2 4 T tq 1 16 base gate F gate T fv
1 2 4 T tq 1 16 F gate T ng fv 1 2 4 T tp 1 16 base gate T ng fv 1 2 4 T tp 1 18 base gate T fv 1 2 4 T tq 1 18 base
gate F gate T fv 1 2 4 T tq 1 18 F gate T ng fv 1 2 4 T tp 1 18 base gate F gate T fv 6 2 5 T tq 1 12 F gate T ng fv 6
2 5 T tp 1 12 base gate T fv 7 1 6 T tp 1 12 base gate F gate T fv 7 1 6 T tp 1 12 F gate T ng fv 7 1 6 T tq 1 12 base
gate T ng kv 0 1 16 T tq 2 5 base gate T kv 0 1 16 T tp 2 5 base gate F gate T kv 0 1 16 T tp 2 5 F gate T ng kv 0 1
16 T tq 2 5 base gate T ng br 0 1 2 6 T tp 2 16 base gate T br 0 1 2 6 T tq 2 16 base gate F gate T br 0 1 2 6 T tq 2
16 F gate T ng br 0 1 2 6 T tp 2 16 base gate T ng kv 0 1 16 T tq 2 10 base gate T kv 0 1 16 T tp 2 10 base gate F
gate T kv 0 1 16 T tp 2 10 F gate T ng kv 0 1 16 T tq 2 10 base gate T ng kv 0 1 16 T tq 2 12 base gate T kv 0 1 16 T
tp 2 12 base gate F gate T kv 0 1 16 T tp 2 12 F gate T ng kv 0 1 16 T tq 2 12 base gate T kv 0 1 16 T tq 2 17 base
gate T ng kv 0 1 16 T tp 2 17 base gate F gate T kv 0 1 16 T tq 2 17 F gate T ng kv 0 1 16 T tp 2 17 base gate T kv 0
1 16 T tp 2 17 base gate F gate T kv 0 1 16 T tp 2 17 F gate T ng kv 0 1 16 T tq 2 17 base gate T kv 0 1 16 T tq 2 18
base gate T ng kv 0 1 16 T tp 2 18 base gate F gate T kv 0 1 16 T tq 2 18 F gate T ng kv 0 1 16 T tp 2 18 base gate T
kv 0 1 16 T tp 2 19 base gate T ng kv 0 1 16 T tq 2 19 base gate F gate T kv 0 1 16 T tp 2 19 F gate T ng kv 0 1 16 T
tq 2 19 base gate T kv 0 2 13 T tq 0 2 base gate T ng kv 0 2 13 T tp 0 2 base gate F gate T kv 0 2 13 T tq 0 2 F gate
T ng kv 0 2 13 T tp 0 2 base gate T kv 0 2 13 T tp 0 2 base gate T ng kv 0 2 13 T tq 0 2 base gate F gate T kv 0 2 13
T tp 0 2 F gate T ng kv 0 2 13 T tq 0 2 base gate T ng kv 0 2 13 T tq 2 3 base gate T kv 0 2 13 T tp 2 3 base gate F
gate T kv 0 2 13 T tp 2 3 F gate T ng kv 0 2 13 T tq 2 3 base gate T ng kv 0 2 13 T tp 2 3 base gate T kv 0 2 13 T tq
2 3 base gate F gate T kv 0 2 13 T tq 2 3 F gate T ng kv 0 2 13 T tp 2 3 base gate T ng kv 0 2 13 T tq 2 7 base gate T
kv 0 2 13 T tp 2 7 base gate F gate T kv 0 2 13 T tp 2 7 F gate T ng kv 0 2 13 T tq 2 7 base gate T ng kv 0 2 13 T tp
2 7 base gate T kv 0 2 13 T tq 2 7 base gate F gate T kv 0 2 13 T tq 2 7 F gate T ng kv 0 2 13 T tp 2 7 base gate T kv
0 2 13 T tq 2 15 base gate T ng kv 0 2 13 T tp 2 15 base gate F gate T kv 0 2 13 T tq 2 15 F gate T ng kv 0 2 13 T tp
2 15 base gate T kv 0 2 13 T tp 2 15 base gate T ng kv 0 2 13 T tq 2 15 base gate F gate T kv 0 2 13 T tp 2 15 F gate
T ng kv 0 2 13 T tq 2 15 base gate T ng kv 1 10 16 T tp 2 9 base gate T kv 1 10 16 T tq 2 9 base gate F gate T kv 1 10
16 T tq 2 9 F gate T ng kv 1 10 16 T tp 2 9 base gate T kv 1 9 17 T tp 2 16 base gate F gate T kv 1 9 17 T tp 2 16 F
gate T ng kv 1 9 17 T tq 2 16 base gate T kv 1 10 16 T tp 2 12 base gate T ng kv 1 10 16 T tq 2 12 base gate F gate T
kv 1 10 16 T tp 2 12 F gate T ng kv 1 10 16 T tq 2 12 base gate T ng kv 1 10 16 T tq 2 19 base gate T kv 1 10 16 T tp
2 19 base gate F gate T kv 1 10 16 T tp 2 19 F gate T ng kv 1 10 16 T tq 2 19 base gate T fv 2 1 3 T tp 2 16 base gate
T ng fv 2 1 3 T tq 2 16 base gate F gate T fv 2 1 3 T tp 2 16 F gate T ng fv 2 1 3 T tq 2 16 base gate T fv 5 0 2 T tq
2 12 base gate T ng fv 5 0 2 T tp 2 12 base gate F gate T fv 5 0 2 T tq 2 12 F gate T ng fv 5 0 2 T tp 2 12 base gate
T fv 5 0 3 T tq 2 5 base gate T ng fv 5 0 3 T tp 2 5 base gate F gate T fv 5 0 3 T tq 2 5 F gate T ng fv 5 0 3 T tp 2
5 base gate F gate T fv 3 1 4 T tq 2 12 F gate T ng fv 3 1 4 T tp 2 12 base gate T ng fv 3 1 5 T tq 2 12 base gate F
gate T fv 3 1 5 T tp 2 12 F gate T ng fv 3 1 5 T tq 2 12 base gate T ng fv 3 2 4 T tp 2 13 base gate F gate T fv 3 2 4
T tq 2 13 F gate T ng fv 3 2 4 T tp 2 13 base gate T ng fv 7 0 3 T tq 2 5 base gate T fv 7 0 3 T tp 2 5 base gate F
gate T fv 7 0 3 T tp 2 5 F gate T ng fv 7 0 3 T tq 2 5 base gate T fv 3 4 5 T tq 2 16 base gate T ng fv 3 4 5 T tp 2
16 base gate F gate T fv 3 4 5 T tq 2 16 F gate T ng fv 3 4 5 T tp 2 16 base gate T fv 4 2 5 T tp 2 4 base gate F gate
T fv 4 2 5 T tp 2 4 F gate T ng fv 4 2 5 T tq 2 4 base gate T fv 4 3 5 T tq 2 9 base gate F gate T fv 4 3 5 T tq 2 9 F
gate T ng fv 4 3 5 T tp 2 9 base gate T fv 4 1 5 T tq 2 16 base gate T ng fv 4 1 5 T tp 2 16 base gate F gate T fv 4 1
5 T tq 2 16 F gate T ng fv 4 1 5 T tp 2 16 base gate T ng fv 7 0 6 T tp 2 3 base gate F gate T fv 7 0 6 T tq 2 3 F
gate T ng fv 7 0 6 T tp 2 3 base gate T fv 4 3 5 T tq 2 17 base gate T ng fv 4 3 5 T tp 2 17 base gate F gate T fv 4 3
5 T tq 2 17 F gate T ng fv 4 3 5 T tp 2 17 base gate T fv 4 3 5 T tp 2 17 base gate T ng fv 4 3 5 T tq 2 17 base gate
F gate T fv 4 3 5 T tp 2 17 F gate T ng fv 4 3 5 T tq 2 17 base gate T ng fv 4 3 5 T tq 2 5 base gate T fv 4 3 5 T tp
2 5 base gate F gate T fv 4 3 5 T tp 2 5 F gate T ng fv 4 3 5 T tq 2 5 base gate T ng fv 4 3 5 T tp 2 5 base gate T fv
4 3 5 T tq 2 5 base gate F gate T fv 4 3 5 T tq 2 5 F gate T ng fv 4 3 5 T tp 2 5 base gate T fv 4 3 5 T tq 2 19 base
gate T ng fv 4 3 5 T tp 2 19 base gate F gate T fv 4 3 5 T tq 2 19 F gate T ng fv 4 3 5 T tp 2 19 base gate T fv 1 0 4
T tq 2 8 base gate T ng fv 1 0 4 T tp 2 8 base gate F gate T fv 1 0 4 T tq 2 8 F gate T ng fv 1 0 4 T tp 2 8 base gate
T fv 2 3 5 T tq 2 7 base gate T ng fv 2 3 5 T tp 2 7 base gate F gate T fv 2 3 5 T tq 2 7 F gate T ng fv 2 3 5 T tp 2
7 base gate T ng fv 5 0 6 T tp 2 13 base gate F gate T fv 5 0 6 T tq 2 13 F gate T ng fv 5 0 6 T tp 2 13 base gate T
fv 5 0 6 T tq 2 16 base gate T ng fv 5 0 6 T tp 2 16 base gate F gate T fv 5 0 6 T tq 2 16 F gate T ng fv 5 0 6 T tp 2
16 base gate T fv 5 0 6 T tq 2 17 base gate T ng fv 5 0 6 T tp 2 17 base gate F gate T fv 5 0 6 T tq 2 17 F gate T ng
fv 5 0 6 T tp 2 17 base gate T fv 5 0 6 T tp 2 17 base gate T ng fv 5 0 6 T tq 2 17 base gate F gate T fv 5 0 6 T tp 2
17 F gate T ng fv 5 0 6 T tq 2 17 base gate T fv 5 0 6 T tp 2 18 base gate T ng fv 5 0 6 T tq 2 18 base gate F gate T
fv 5 0 6 T tp 2 18 F gate T ng fv 5 0 6 T tq 2 18 base gate T ng fv 6 3 5 T tp 2 5 base gate T fv 6 3 5 T tq 2 5 base
gate F gate T fv 6 3 5 T tq 2 5 F gate T ng fv 6 3 5 T tp 2 5 base gate T fv 5 3 6 T tq 2 5 base gate T ng fv 5 3 6 T
tp 2 5 base gate F gate T fv 5 3 6 T tq 2 5 F gate T ng fv 5 3 6 T tp 2 5 base gate T fv 3 2 5 T tq 2 12 base gate T
ng fv 3 2 5 T tp 2 12 base gate F gate T fv 3 2 5 T tq 2 12 F gate T ng fv 3 2 5 T tp 2 12 base gate T ng fv 7 0 6 T
tp 2 13 base gate F gate T fv 7 0 6 T tq 2 13 F gate T ng fv 7 0 6 T tp 2 13 base gate T fv 1 2 4 T tp 2 6 base gate T
ng fv 1 2 4 T tq 2 6 base gate F gate T fv 1 2 4 T tp 2 6 F gate T ng fv 1 2 4 T tq 2 6 base gate T ng lv 1 2 4 3 6 T
tq 2 10 base gate T lv 1 2 4 3 6 T tp 2 10 base gate F gate T lv 1 2 4 3 6 T tp 2 10 F gate T ng lv 1 2 4 3 6 T tq 2
10 base gate T fv 1 2 4 T tp 2 18 base gate F gate T fv 1 2 4 T tp 2 18 F gate T ng fv 1 2 4 T tq 2 18 base gate T ng
fv 6 3 5 T tq 2 18 base gate T fv 6 3 5 T tp 2 18 base gate F gate T fv 6 3 5 T tp 2 18 F gate T ng fv 6 3 5 T tq 2 18
base gate T fv 7 1 6 T tp 2 9 base gate T ng fv 7 1 6 T tq 2 9 base gate F gate T fv 7 1 6 T tp 2 9 F gate T ng fv 7 1
6 T tq 2 9 base gate T fv 7 3 6 T tq 2 16 base gate T ng fv 7 3 6 T tp 2 16 base gate F gate T fv 7 3 6 T tq 2 16 F
gate T ng fv 7 3 6 T tp 2 16 base gate T fv 7 3 6 T tp 2 16 base gate T ng fv 7 3 6 T tq 2 16 base gate F gate T fv 7
3 6 T tp 2 16 F gate T ng fv 7 3 6 T tq 2 16 base gate T br 0 1 2 6 T tq 3 5 base gate T ng br 0 1 2 6 T tp 3 5 base
gate F gate T br 0 1 2 6 T tq 3 5 F gate T ng br 0 1 2 6 T tp 3 5 base gate T ng kv 0 1 16 T tp 3 5 base gate T kv 0 1
16 T tq 3 5 base gate F gate T kv 0 1 16 T tq 3 5 F gate T ng kv 0 1 16 T tp 3 5 base gate T ng br 0 1 2 6 T tp 3 16
base gate T br 0 1 2 6 T tq 3 16 base gate F gate T br 0 1 2 6 T tq 3 16 F gate T ng br 0 1 2 6 T tp 3 16 base gate T
ng br 0 1 2 6 T tq 3 18 base gate T br 0 1 2 6 T tp 3 18 base gate F gate T br 0 1 2 6 T tp 3 18 F gate T ng br 0 1 2
6 T tq 3 18 base gate T ng kv 0 1 16 T tp 3 9 base gate T kv 0 1 16 T tq 3 9 base gate F gate T kv 0 1 16 T tq 3 9 F
gate T ng kv 0 1 16 T tp 3 9 base gate T ng lv 0 1 2 4 5 T tq 3 12 base gate F gate T lv 0 1 2 4 5 T tp 3 12 F gate T
ng lv 0 1 2 4 5 T tq 3 12 base gate T kv 0 2 13 T tq 3 16 base gate T ng kv 0 2 13 T tp 3 16 base gate F gate T kv 0 2
13 T tq 3 16 F gate T ng kv 0 2 13 T tp 3 16 base gate T ng kv 1 10 16 T tq 3 9 base gate T kv 1 10 16 T tp 3 9"

/-- Names, chunk 5. -/
noncomputable def namesONEH5 : List W := prefix_terms% W V "
base gate F gate T kv 1 10 16 T tp 3 9 F gate T ng kv 1 10 16 T tq 3 9 base gate T ng kv 1 10 16 T tp 3 9 base gate T
kv 1 10 16 T tq 3 9 base gate F gate T kv 1 10 16 T tq 3 9 F gate T ng kv 1 10 16 T tp 3 9 base gate T kv 1 9 17 T tp
3 16 base gate F gate T kv 1 9 17 T tp 3 16 F gate T ng kv 1 9 17 T tq 3 16 base gate T ng fv 0 1 4 T tq 3 9 base gate
T fv 0 1 4 T tp 3 9 base gate F gate T fv 0 1 4 T tp 3 9 F gate T ng fv 0 1 4 T tq 3 9 base gate T fv 0 1 4 T tq 3 9
base gate F gate T fv 0 1 4 T tq 3 9 F gate T ng fv 0 1 4 T tp 3 9 base gate T ng fv 0 1 6 T tq 3 17 base gate T fv 0
1 6 T tp 3 17 base gate F gate T fv 0 1 6 T tp 3 17 F gate T ng fv 0 1 6 T tq 3 17 base gate T fv 0 1 6 T tp 3 20 base
gate F gate T fv 0 1 6 T tp 3 20 F gate T ng fv 0 1 6 T tq 3 20 base gate T ng fv 2 3 6 T tq 3 5 base gate T fv 2 3 6
T tp 3 5 base gate F gate T fv 2 3 6 T tp 3 5 F gate T ng fv 2 3 6 T tq 3 5 base gate T ng fv 2 1 5 T tq 3 6 base gate
T fv 2 1 5 T tp 3 6 base gate F gate T fv 2 1 5 T tp 3 6 F gate T ng fv 2 1 5 T tq 3 6 base gate T fv 2 1 3 T tq 3 16
base gate T ng fv 2 1 3 T tp 3 16 base gate F gate T fv 2 1 3 T tq 3 16 F gate T ng fv 2 1 3 T tp 3 16 base gate T ng
fv 2 1 5 T tp 3 16 base gate F gate T fv 2 1 5 T tq 3 16 F gate T ng fv 2 1 5 T tp 3 16 base gate T fv 2 1 5 T tq 3 18
base gate T ng fv 2 1 5 T tp 3 18 base gate F gate T fv 2 1 5 T tq 3 18 F gate T ng fv 2 1 5 T tp 3 18 base gate T ng
fv 1 0 2 T tp 3 5 base gate T fv 1 0 2 T tq 3 5 base gate F gate T fv 1 0 2 T tq 3 5 F gate T ng fv 1 0 2 T tp 3 5
base gate T fv 5 0 2 T tq 3 5 base gate T ng fv 5 0 2 T tp 3 5 base gate F gate T fv 5 0 2 T tq 3 5 F gate T ng fv 5 0
2 T tp 3 5 base gate T ng fv 5 0 2 T tq 3 5 base gate F gate T fv 5 0 2 T tp 3 5 F gate T ng fv 5 0 2 T tq 3 5 base
gate T lv 0 2 6 4 5 T tp 3 5 base gate T ng lv 0 2 6 4 5 T tq 3 5 base gate F gate T lv 0 2 6 4 5 T tp 3 5 F gate T ng
lv 0 2 6 4 5 T tq 3 5 base gate T ng lv 0 2 6 4 5 T tp 3 16 base gate F gate T lv 0 2 6 4 5 T tq 3 16 F gate T ng lv 0
2 6 4 5 T tp 3 16 base gate T ng fv 1 0 2 T tp 3 18 base gate T fv 1 0 2 T tq 3 18 base gate F gate T fv 1 0 2 T tq 3
18 F gate T ng fv 1 0 2 T tp 3 18 base gate T fv 3 2 4 T tq 3 9 base gate T ng fv 3 2 4 T tp 3 9 base gate F gate T fv
3 2 4 T tq 3 9 F gate T ng fv 3 2 4 T tp 3 9 base gate T fv 3 2 4 T tp 3 5 base gate T ng fv 3 2 4 T tq 3 5 base gate
F gate T fv 3 2 4 T tp 3 5 F gate T ng fv 3 2 4 T tq 3 5 base gate T ng fv 1 0 4 T tp 3 5 base gate T fv 1 0 4 T tq 3
5 base gate F gate T fv 1 0 4 T tq 3 5 F gate T ng fv 1 0 4 T tp 3 5 base gate T fv 4 1 5 T tq 3 10 base gate F gate T
fv 4 1 5 T tq 3 10 F gate T ng fv 4 1 5 T tp 3 10 base gate T fv 4 1 5 T tp 3 10 base gate T ng fv 4 1 5 T tq 3 10
base gate F gate T fv 4 1 5 T tp 3 10 F gate T ng fv 4 1 5 T tq 3 10 base gate T fv 4 3 5 T tq 3 9 base gate F gate T
fv 4 3 5 T tq 3 9 F gate T ng fv 4 3 5 T tp 3 9 base gate T fv 4 1 5 T tq 3 16 base gate T ng fv 4 1 5 T tp 3 16 base
gate F gate T fv 4 1 5 T tq 3 16 F gate T ng fv 4 1 5 T tp 3 16 base gate T fv 4 1 5 T tq 3 18 base gate F gate T fv 4
1 5 T tq 3 18 F gate T ng fv 4 1 5 T tp 3 18 base gate T fv 4 2 5 T tq 3 18 base gate T ng fv 4 2 5 T tp 3 18 base
gate F gate T fv 4 2 5 T tq 3 18 F gate T ng fv 4 2 5 T tp 3 18 base gate T fv 2 3 5 T tp 3 7 base gate T ng fv 2 3 5
T tq 3 7 base gate F gate T fv 2 3 5 T tp 3 7 F gate T ng fv 2 3 5 T tq 3 7 base gate T fv 2 3 5 T tq 3 9 base gate T
ng fv 2 3 5 T tp 3 9 base gate F gate T fv 2 3 5 T tq 3 9 F gate T ng fv 2 3 5 T tp 3 9 base gate T fv 5 0 6 T tq 3 16
base gate T ng fv 5 0 6 T tp 3 16 base gate F gate T fv 5 0 6 T tq 3 16 F gate T ng fv 5 0 6 T tp 3 16 base gate T fv
5 0 6 T tp 3 16 base gate T ng fv 5 0 6 T tq 3 16 base gate F gate T fv 5 0 6 T tp 3 16 F gate T ng fv 5 0 6 T tq 3 16
base gate T fv 5 0 6 T tq 3 17 base gate T ng fv 5 0 6 T tp 3 17 base gate F gate T fv 5 0 6 T tq 3 17 F gate T ng fv
5 0 6 T tp 3 17 base gate T fv 5 0 6 T tp 3 18 base gate T ng fv 5 0 6 T tq 3 18 base gate F gate T fv 5 0 6 T tp 3 18
F gate T ng fv 5 0 6 T tq 3 18 base gate T fv 5 3 6 T tp 3 5 base gate T ng fv 5 3 6 T tq 3 5 base gate F gate T fv 5
3 6 T tp 3 5 F gate T ng fv 5 3 6 T tq 3 5 base gate T ng fv 7 0 6 T tq 3 9 base gate T fv 7 0 6 T tp 3 9 base gate F
gate T fv 7 0 6 T tp 3 9 F gate T ng fv 7 0 6 T tq 3 9 base gate T fv 7 0 6 T tq 3 9 base gate F gate T fv 7 0 6 T tq
3 9 F gate T ng fv 7 0 6 T tp 3 9 base gate T ng fv 7 0 6 T tq 3 16 base gate T fv 7 0 6 T tp 3 16 base gate F gate T
fv 7 0 6 T tp 3 16 F gate T ng fv 7 0 6 T tq 3 16 base gate T ng fv 7 0 6 T tp 3 17 base gate T fv 7 0 6 T tq 3 17
base gate F gate T fv 7 0 6 T tq 3 17 F gate T ng fv 7 0 6 T tp 3 17 base gate T ng fv 7 0 6 T tq 3 18 base gate F
gate T fv 7 0 6 T tp 3 18 F gate T ng fv 7 0 6 T tq 3 18 base gate T fv 7 0 6 T tq 3 18 base gate F gate T fv 7 0 6 T
tq 3 18 F gate T ng fv 7 0 6 T tp 3 18 base gate T ng lv 3 4 5 0 6 T tp 3 16 base gate T lv 3 4 5 0 6 T tq 3 16 base
gate F gate T lv 3 4 5 0 6 T tq 3 16 F gate T ng lv 3 4 5 0 6 T tp 3 16 base gate T fv 1 2 4 T tp 3 9 base gate T ng
fv 1 2 4 T tq 3 9 base gate F gate T fv 1 2 4 T tp 3 9 F gate T ng fv 1 2 4 T tq 3 9 base gate T ng fv 1 2 4 T tq 3 18
base gate T fv 1 2 4 T tp 3 18 base gate F gate T fv 1 2 4 T tp 3 18 F gate T ng fv 1 2 4 T tq 3 18 base gate T ng fv
7 3 6 T tp 3 16 base gate F gate T fv 7 3 6 T tq 3 16 F gate T ng fv 7 3 6 T tp 3 16 base gate T kv 0 1 16 T tp 4 5
base gate F gate T kv 0 1 16 T tp 4 5 F gate T ng kv 0 1 16 T tq 4 5 base gate T ng lv 0 1 2 4 5 T tp 4 16 base gate T
lv 0 1 2 4 5 T tq 4 16 base gate F gate T lv 0 1 2 4 5 T tq 4 16 F gate T ng lv 0 1 2 4 5 T tp 4 16 base gate T ng lv
0 2 6 1 5 T tp 4 16 base gate F gate T lv 0 2 6 1 5 T tq 4 16 F gate T ng lv 0 2 6 1 5 T tp 4 16 base gate T ng lv 0 3
4 5 6 T tq 4 16 base gate T lv 0 3 4 5 6 T tp 4 16 base gate F gate T lv 0 3 4 5 6 T tp 4 16 F gate T ng lv 0 3 4 5 6
T tq 4 16 base gate T ng fv 4 3 5 T tq 4 5 base gate T fv 4 3 5 T tp 4 5 base gate F gate T fv 4 3 5 T tp 4 5 F gate T
ng fv 4 3 5 T tq 4 5 base gate T ng fv 7 0 6 T tp 4 16 base gate T fv 7 0 6 T tq 4 16 base gate F gate T fv 7 0 6 T tq
4 16 F gate T ng fv 7 0 6 T tp 4 16 base gate T lv 3 4 5 0 6 T tp 4 16 base gate F gate T lv 3 4 5 0 6 T tp 4 16 F
gate T ng lv 3 4 5 0 6 T tq 4 16 base gate T fv 6 3 5 T tp 4 18 base gate F gate T fv 6 3 5 T tp 4 18 F gate T ng fv 6
3 5 T tq 4 18 base gate T ng kv 0 1 16 T tp 5 13 base gate T kv 0 1 16 T tq 5 13 base gate F gate T kv 0 1 16 T tq 5
13 F gate T ng kv 0 1 16 T tp 5 13 base gate T kv 0 1 16 T tq 5 17 base gate T ng kv 0 1 16 T tp 5 17 base gate F gate
T kv 0 1 16 T tq 5 17 F gate T ng kv 0 1 16 T tp 5 17 base gate T kv 0 1 16 T tp 5 17 base gate T ng kv 0 1 16 T tq 5
17 base gate F gate T kv 0 1 16 T tp 5 17 F gate T ng kv 0 1 16 T tq 5 17 base gate T kv 0 2 13 T tq 5 16 base gate T
ng kv 0 2 13 T tp 5 16 base gate F gate T kv 0 2 13 T tq 5 16 F gate T ng kv 0 2 13 T tp 5 16 base gate T kv 0 2 13 T
tp 5 16 base gate T ng kv 0 2 13 T tq 5 16 base gate F gate T kv 0 2 13 T tp 5 16 F gate T ng kv 0 2 13 T tq 5 16 base
gate T ng kv 1 10 16 T tp 5 9 base gate T kv 1 10 16 T tq 5 9 base gate F gate T kv 1 10 16 T tq 5 9 F gate T ng kv 1
10 16 T tp 5 9 base gate T kv 1 9 17 T tq 5 16 base gate T ng kv 1 9 17 T tp 5 16 base gate F gate T kv 1 9 17 T tq 5
16 F gate T ng kv 1 9 17 T tp 5 16 base gate T kv 1 9 17 T tp 5 16 base gate T ng kv 1 9 17 T tq 5 16 base gate F gate
T kv 1 9 17 T tp 5 16 F gate T ng kv 1 9 17 T tq 5 16 base gate T ng kv 1 10 16 T tp 5 18 base gate T kv 1 10 16 T tq
5 18 base gate F gate T kv 1 10 16 T tq 5 18 F gate T ng kv 1 10 16 T tp 5 18 base gate T kv 1 10 16 T tp 5 20 base
gate F gate T kv 1 10 16 T tp 5 20 F gate T ng kv 1 10 16 T tq 5 20 base gate T fv 0 1 4 T tq 5 16 base gate F gate T
fv 0 1 4 T tq 5 16 F gate T ng fv 0 1 4 T tp 5 16 base gate T fv 0 1 6 T tp 5 9 base gate T ng fv 0 1 6 T tq 5 9 base
gate F gate T fv 0 1 6 T tp 5 9 F gate T ng fv 0 1 6 T tq 5 9 base gate T fv 0 1 6 T tp 5 16 base gate F gate T fv 0 1
6 T tp 5 16 F gate T ng fv 0 1 6 T tq 5 16 base gate T ng fv 0 1 6 T tp 5 16 base gate T fv 0 1 6 T tq 5 16 base gate
F gate T fv 0 1 6 T tq 5 16 F gate T ng fv 0 1 6 T tp 5 16 base gate T ng fv 0 1 6 T tp 5 19 base gate T fv 0 1 6 T tq
5 19 base gate F gate T fv 0 1 6 T tq 5 19 F gate T ng fv 0 1 6 T tp 5 19 base gate T fv 2 1 3 T tp 5 16 base gate T
ng fv 2 1 3 T tq 5 16 base gate F gate T fv 2 1 3 T tp 5 16 F gate T ng fv 2 1 3 T tq 5 16 base gate T ng fv 2 3 6 T
tq 5 16 base gate T fv 2 3 6 T tp 5 16 base gate F gate T fv 2 3 6 T tp 5 16 F gate T ng fv 2 3 6 T tq 5 16 base gate
T fv 2 3 6 T tq 5 18 base gate T ng fv 2 3 6 T tp 5 18 base gate F gate T fv 2 3 6 T tq 5 18 F gate T ng fv 2 3 6 T tp
5 18 base gate T ng fv 1 0 2 T tp 5 16 base gate T fv 1 0 2 T tq 5 16 base gate F gate T fv 1 0 2 T tq 5 16 F gate T
ng fv 1 0 2 T tp 5 16 base gate T ng fv 1 0 2 T tq 5 18 base gate T fv 1 0 2 T tp 5 18 base gate F gate T fv 1 0 2 T
tp 5 18 F gate T ng fv 1 0 2 T tq 5 18 base gate T ng fv 1 0 2 T tp 5 18 base gate F gate T fv 1 0 2 T tq 5 18 F gate
T ng fv 1 0 2 T tp 5 18 base gate T ng fv 3 1 5 T tq 5 8 base gate F gate T fv 3 1 5 T tp 5 8 F gate T ng fv 3 1 5 T
tq 5 8 base gate T ng fv 3 1 4 T tq 5 12 base gate T fv 3 1 4 T tp 5 12"

/-- Names, chunk 6. -/
noncomputable def namesONEH6 : List W := prefix_terms% W V "
base gate F gate T fv 3 1 4 T tp 5 12 F gate T ng fv 3 1 4 T tq 5 12 base gate T ng fv 3 1 5 T tp 5 18 base gate F
gate T fv 3 1 5 T tq 5 18 F gate T ng fv 3 1 5 T tp 5 18 base gate T ng fv 3 4 5 T tp 5 12 base gate F gate T fv 3 4 5
T tq 5 12 F gate T ng fv 3 4 5 T tp 5 12 base gate T ng fv 3 2 4 T tp 5 18 base gate T fv 3 2 4 T tq 5 18 base gate F
gate T fv 3 2 4 T tq 5 18 F gate T ng fv 3 2 4 T tp 5 18 base gate T fv 5 0 3 T tq 5 13 base gate T ng fv 5 0 3 T tp 5
13 base gate F gate T fv 5 0 3 T tq 5 13 F gate T ng fv 5 0 3 T tp 5 13 base gate T fv 5 0 3 T tp 5 16 base gate T ng
fv 5 0 3 T tq 5 16 base gate F gate T fv 5 0 3 T tp 5 16 F gate T ng fv 5 0 3 T tq 5 16 base gate T ng fv 5 0 3 T tq 5
18 base gate F gate T fv 5 0 3 T tp 5 18 F gate T ng fv 5 0 3 T tq 5 18 base gate T ng fv 6 0 3 T tp 5 13 base gate T
fv 6 0 3 T tq 5 13 base gate F gate T fv 6 0 3 T tq 5 13 F gate T ng fv 6 0 3 T tp 5 13 base gate T ng fv 6 0 3 T tq 5
16 base gate T fv 6 0 3 T tp 5 16 base gate F gate T fv 6 0 3 T tp 5 16 F gate T ng fv 6 0 3 T tq 5 16 base gate T fv
7 0 3 T tq 5 13 base gate T ng fv 7 0 3 T tp 5 13 base gate F gate T fv 7 0 3 T tq 5 13 F gate T ng fv 7 0 3 T tp 5 13
base gate T ng fv 5 0 6 T tp 3 5 base gate T fv 5 0 6 T tq 3 5 base gate F gate T fv 5 0 6 T tq 3 5 F gate T ng fv 5 0
6 T tp 3 5 base gate T ng fv 4 1 5 T tq 5 8 base gate T fv 4 1 5 T tp 5 8 base gate F gate T fv 4 1 5 T tp 5 8 F gate
T ng fv 4 1 5 T tq 5 8 base gate T ng fv 4 3 5 T tq 5 8 base gate T fv 4 3 5 T tp 5 8 base gate F gate T fv 4 3 5 T tp
5 8 F gate T ng fv 4 3 5 T tq 5 8 base gate T ng fv 4 3 5 T tq 5 9 base gate T fv 4 3 5 T tp 5 9 base gate F gate T fv
4 3 5 T tp 5 9 F gate T ng fv 4 3 5 T tq 5 9 base gate T ng fv 4 3 5 T tp 5 9 base gate T fv 4 3 5 T tq 5 9 base gate
F gate T fv 4 3 5 T tq 5 9 F gate T ng fv 4 3 5 T tp 5 9 base gate T fv 4 1 5 T tq 5 16 base gate T ng fv 4 1 5 T tp 5
16 base gate F gate T fv 4 1 5 T tq 5 16 F gate T ng fv 4 1 5 T tp 5 16 base gate T fv 4 2 5 T tq 5 18 base gate F
gate T fv 4 2 5 T tq 5 18 F gate T ng fv 4 2 5 T tp 5 18 base gate T fv 4 3 5 T tp 5 17 base gate T ng fv 4 3 5 T tq 5
17 base gate F gate T fv 4 3 5 T tp 5 17 F gate T ng fv 4 3 5 T tq 5 17 base gate T fv 4 3 5 T tq 5 18 base gate T ng
fv 4 3 5 T tp 5 18 base gate F gate T fv 4 3 5 T tq 5 18 F gate T ng fv 4 3 5 T tp 5 18 base gate T fv 4 3 5 T tp 5 20
base gate T ng fv 4 3 5 T tq 5 20 base gate F gate T fv 4 3 5 T tp 5 20 F gate T ng fv 4 3 5 T tq 5 20 base gate T ng
fv 1 0 4 T tq 5 9 base gate T fv 1 0 4 T tp 5 9 base gate F gate T fv 1 0 4 T tp 5 9 F gate T ng fv 1 0 4 T tq 5 9
base gate T ng fv 1 0 4 T tp 5 9 base gate T fv 1 0 4 T tq 5 9 base gate F gate T fv 1 0 4 T tq 5 9 F gate T ng fv 1 0
4 T tp 5 9 base gate T fv 1 0 4 T tp 5 10 base gate F gate T fv 1 0 4 T tp 5 10 F gate T ng fv 1 0 4 T tq 5 10 base
gate T ng fv 1 0 4 T tp 5 16 base gate T fv 1 0 4 T tq 5 16 base gate F gate T fv 1 0 4 T tq 5 16 F gate T ng fv 1 0 4
T tp 5 16 base gate T ng fv 1 0 4 T tp 5 17 base gate T fv 1 0 4 T tq 5 17 base gate F gate T fv 1 0 4 T tq 5 17 F
gate T ng fv 1 0 4 T tp 5 17 base gate T ng fv 1 0 4 T tq 5 18 base gate T fv 1 0 4 T tp 5 18 base gate F gate T fv 1
0 4 T tp 5 18 F gate T ng fv 1 0 4 T tq 5 18 base gate T ng fv 1 0 4 T tp 5 18 base gate T fv 1 0 4 T tq 5 18 base
gate F gate T fv 1 0 4 T tq 5 18 F gate T ng fv 1 0 4 T tp 5 18 base gate T fv 2 3 5 T tq 5 7 base gate T ng fv 2 3 5
T tp 5 7 base gate F gate T fv 2 3 5 T tq 5 7 F gate T ng fv 2 3 5 T tp 5 7 base gate T ng fv 2 3 5 T tq 5 13 base
gate T fv 2 3 5 T tp 5 13 base gate F gate T fv 2 3 5 T tp 5 13 F gate T ng fv 2 3 5 T tq 5 13 base gate T mv 5 8 16 T
tp 5 19 base gate F gate T mv 5 8 16 T tp 5 19 F gate T ng mv 5 8 16 T tq 5 19 base gate T ng fv 3 2 5 T tp 5 12 base
gate F gate T fv 3 2 5 T tq 5 12 F gate T ng fv 3 2 5 T tp 5 12 base gate T ng fv 7 0 6 T tq 5 19 base gate T fv 7 0 6
T tp 5 19 base gate F gate T fv 7 0 6 T tp 5 19 F gate T ng fv 7 0 6 T tq 5 19 base gate T ng fv 3 2 5 T tq 5 18 base
gate F gate T fv 3 2 5 T tp 5 18 F gate T ng fv 3 2 5 T tq 5 18 base gate T fv 5 3 6 T tq 5 15 base gate F gate T fv 5
3 6 T tq 5 15 F gate T ng fv 5 3 6 T tp 5 15 base gate T fv 7 3 6 T tp 5 16 base gate T ng fv 7 3 6 T tq 5 16 base
gate F gate T fv 7 3 6 T tp 5 16 F gate T ng fv 7 3 6 T tq 5 16 base gate T ng fv 7 3 6 T tq 5 12 base gate T fv 7 3 6
T tp 5 12 base gate F gate T fv 7 3 6 T tp 5 12 F gate T ng fv 7 3 6 T tq 5 12 base gate T ng fv 7 3 6 T tp 5 18 base
gate T fv 7 3 6 T tq 5 18 base gate F gate T fv 7 3 6 T tq 5 18 F gate T ng fv 7 3 6 T tp 5 18 base gate T lv 0 2 6 1
5 T tq 6 17 base gate T ng lv 0 2 6 1 5 T tp 6 17 base gate F gate T lv 0 2 6 1 5 T tq 6 17 F gate T ng lv 0 2 6 1 5 T
tp 6 17 base gate T ng fv 5 0 6 T tp 6 18 base gate F gate T fv 5 0 6 T tq 6 18 F gate T ng fv 5 0 6 T tp 6 18 base
gate T ng fv 0 1 6 T tp 7 12 base gate T fv 0 1 6 T tq 7 12 base gate F gate T fv 0 1 6 T tq 7 12 F gate T ng fv 0 1 6
T tp 7 12 base gate T ng fv 3 1 4 T tq 7 17 base gate T fv 3 1 4 T tp 7 17 base gate F gate T fv 3 1 4 T tp 7 17 F
gate T ng fv 3 1 4 T tq 7 17 base gate T fv 6 0 3 T tq 7 10 base gate T ng fv 6 0 3 T tp 7 10 base gate F gate T fv 6
0 3 T tq 7 10 F gate T ng fv 6 0 3 T tp 7 10 base gate T fv 1 0 4 T tq 7 17 base gate F gate T fv 1 0 4 T tq 7 17 F
gate T ng fv 1 0 4 T tp 7 17 base gate T fv 1 0 4 T tp 7 20 base gate F gate T fv 1 0 4 T tp 7 20 F gate T ng fv 1 0 4
T tq 7 20 base gate T kv 1 10 16 T tq 8 9 base gate F gate T kv 1 10 16 T tq 8 9 F gate T ng kv 1 10 16 T tp 8 9 base
gate T ng kv 1 9 17 T tq 8 10 base gate F gate T kv 1 9 17 T tp 8 10 F gate T ng kv 1 9 17 T tq 8 10 base gate T kv 1
9 17 T tp 8 16 base gate T ng kv 1 9 17 T tq 8 16 base gate F gate T kv 1 9 17 T tp 8 16 F gate T ng kv 1 9 17 T tq 8
16 base gate T ng kv 1 10 16 T tq 8 18 base gate T kv 1 10 16 T tp 8 18 base gate F gate T kv 1 10 16 T tp 8 18 F gate
T ng kv 1 10 16 T tq 8 18 base gate T ng fv 0 1 4 T tq 8 10 base gate T fv 0 1 4 T tp 8 10 base gate F gate T fv 0 1 4
T tp 8 10 F gate T ng fv 0 1 4 T tq 8 10 base gate T fv 0 1 6 T tq 8 9 base gate T ng fv 0 1 6 T tp 8 9 base gate F
gate T fv 0 1 6 T tq 8 9 F gate T ng fv 0 1 6 T tp 8 9 base gate T fv 0 1 6 T tp 8 9 base gate T ng fv 0 1 6 T tq 8 9
base gate F gate T fv 0 1 6 T tp 8 9 F gate T ng fv 0 1 6 T tq 8 9 base gate T ng fv 0 1 6 T tp 8 16 base gate T fv 0
1 6 T tq 8 16 base gate F gate T fv 0 1 6 T tq 8 16 F gate T ng fv 0 1 6 T tp 8 16 base gate T fv 2 3 6 T tp 8 16 base
gate F gate T fv 2 3 6 T tp 8 16 F gate T ng fv 2 3 6 T tq 8 16 base gate T ng lv 0 3 4 5 6 T tq 8 16 base gate T lv 0
3 4 5 6 T tp 8 16 base gate F gate T lv 0 3 4 5 6 T tp 8 16 F gate T ng lv 0 3 4 5 6 T tq 8 16 base gate T fv 3 1 4 T
tq 5 8 base gate F gate T fv 3 1 4 T tq 5 8 F gate T ng fv 3 1 4 T tp 5 8 base gate T ng fv 3 1 5 T tp 8 10 base gate
T fv 3 1 5 T tq 8 10 base gate F gate T fv 3 1 5 T tq 8 10 F gate T ng fv 3 1 5 T tp 8 10 base gate T ng fv 3 1 5 T tp
8 17 base gate T fv 3 1 5 T tq 8 17 base gate F gate T fv 3 1 5 T tq 8 17 F gate T ng fv 3 1 5 T tp 8 17 base gate T
fv 3 4 5 T tp 8 10 base gate T ng fv 3 4 5 T tq 8 10 base gate F gate T fv 3 4 5 T tp 8 10 F gate T ng fv 3 4 5 T tq 8
10 base gate T fv 4 1 5 T tq 8 10 base gate F gate T fv 4 1 5 T tq 8 10 F gate T ng fv 4 1 5 T tp 8 10 base gate T fv
4 1 5 T tp 8 16 base gate F gate T fv 4 1 5 T tp 8 16 F gate T ng fv 4 1 5 T tq 8 16 base gate T fv 2 3 5 T tp 8 17
base gate T ng fv 2 3 5 T tq 8 17 base gate F gate T fv 2 3 5 T tp 8 17 F gate T ng fv 2 3 5 T tq 8 17 base gate T ng
fv 7 0 6 T tp 8 10 base gate T fv 7 0 6 T tq 8 10 base gate F gate T fv 7 0 6 T tq 8 10 F gate T ng fv 7 0 6 T tp 8 10
base gate T fv 7 1 6 T tp 8 9 base gate T ng fv 7 1 6 T tq 8 9 base gate F gate T fv 7 1 6 T tp 8 9 F gate T ng fv 7 1
6 T tq 8 9 base gate T ng fv 7 1 6 T tp 8 17 base gate T fv 7 1 6 T tq 8 17 base gate F gate T fv 7 1 6 T tq 8 17 F
gate T ng fv 7 1 6 T tp 8 17 base gate T ng br 0 1 2 6 T tq 9 17 base gate T br 0 1 2 6 T tp 9 17 base gate F gate T
br 0 1 2 6 T tp 9 17 F gate T ng br 0 1 2 6 T tq 9 17 base gate T ng br 0 1 2 6 T tq 9 18 base gate T br 0 1 2 6 T tp
9 18 base gate F gate T br 0 1 2 6 T tp 9 18 F gate T ng br 0 1 2 6 T tq 9 18 base gate T ng br 0 1 2 6 T tp 9 18 base
gate T br 0 1 2 6 T tq 9 18 base gate F gate T br 0 1 2 6 T tq 9 18 F gate T ng br 0 1 2 6 T tp 9 18 base gate T kv 0
1 16 T tp 9 19 base gate T ng kv 0 1 16 T tq 9 19 base gate F gate T kv 0 1 16 T tp 9 19 F gate T ng kv 0 1 16 T tq 9
19 base gate T kv 1 9 17 T tq 0 9 base gate T ng kv 1 9 17 T tp 0 9 base gate F gate T kv 1 9 17 T tq 0 9 F gate T ng
kv 1 9 17 T tp 0 9 base gate T kv 1 9 17 T tp 0 9 base gate T ng kv 1 9 17 T tq 0 9 base gate F gate T kv 1 9 17 T tp
0 9 F gate T ng kv 1 9 17 T tq 0 9 base gate T ng kv 0 2 13 T tp 9 16 base gate F gate T kv 0 2 13 T tq 9 16 F gate T
ng kv 0 2 13 T tp 9 16 base gate T ng kv 1 9 17 T tq 4 9 base gate T kv 1 9 17 T tp 4 9 base gate F gate T kv 1 9 17 T
tp 4 9 F gate T ng kv 1 9 17 T tq 4 9 base gate T ng kv 1 9 17 T tp 4 9 base gate T kv 1 9 17 T tq 4 9 base gate F
gate T kv 1 9 17 T tq 4 9 F gate T ng kv 1 9 17 T tp 4 9 base gate T ng kv 1 9 17 T tq 6 9 base gate T kv 1 9 17 T tp
6 9"

/-- Names, chunk 7. -/
noncomputable def namesONEH7 : List W := prefix_terms% W V "
base gate F gate T kv 1 9 17 T tp 6 9 F gate T ng kv 1 9 17 T tq 6 9 base gate T ng kv 1 9 17 T tp 6 9 base gate T kv
1 9 17 T tq 6 9 base gate F gate T kv 1 9 17 T tq 6 9 F gate T ng kv 1 9 17 T tp 6 9 base gate T kv 1 9 17 T tq 9 13
base gate T ng kv 1 9 17 T tp 9 13 base gate F gate T kv 1 9 17 T tq 9 13 F gate T ng kv 1 9 17 T tp 9 13 base gate T
kv 1 9 17 T tp 9 13 base gate T ng kv 1 9 17 T tq 9 13 base gate F gate T kv 1 9 17 T tp 9 13 F gate T ng kv 1 9 17 T
tq 9 13 base gate T kv 1 10 16 T tp 9 18 base gate F gate T kv 1 10 16 T tp 9 18 F gate T ng kv 1 10 16 T tq 9 18 base
gate T ng kv 1 10 16 T tp 9 18 base gate T kv 1 10 16 T tq 9 18 base gate F gate T kv 1 10 16 T tq 9 18 F gate T ng kv
1 10 16 T tp 9 18 base gate T ng fv 0 1 4 T tq 9 10 base gate T fv 0 1 4 T tp 9 10 base gate F gate T fv 0 1 4 T tp 9
10 F gate T ng fv 0 1 4 T tq 9 10 base gate T ng fv 0 1 4 T tq 9 16 base gate T fv 0 1 4 T tp 9 16 base gate F gate T
fv 0 1 4 T tp 9 16 F gate T ng fv 0 1 4 T tq 9 16 base gate T ng fv 0 1 4 T tp 9 16 base gate F gate T fv 0 1 4 T tq 9
16 F gate T ng fv 0 1 4 T tp 9 16 base gate T ng fv 0 1 4 T tp 9 17 base gate T fv 0 1 4 T tq 9 17 base gate F gate T
fv 0 1 4 T tq 9 17 F gate T ng fv 0 1 4 T tp 9 17 base gate T ng fv 0 1 6 T tp 9 16 base gate T fv 0 1 6 T tq 9 16
base gate F gate T fv 0 1 6 T tq 9 16 F gate T ng fv 0 1 6 T tp 9 16 base gate T ng fv 2 1 5 T tp 8 9 base gate T fv 2
1 5 T tq 8 9 base gate F gate T fv 2 1 5 T tq 8 9 F gate T ng fv 2 1 5 T tp 8 9 base gate T fv 3 1 4 T tq 9 10 base
gate F gate T fv 3 1 4 T tq 9 10 F gate T ng fv 3 1 4 T tp 9 10 base gate T fv 3 1 4 T tq 9 17 base gate F gate T fv 3
1 4 T tq 9 17 F gate T ng fv 3 1 4 T tp 9 17 base gate T fv 4 1 5 T tq 9 10 base gate T ng fv 4 1 5 T tp 9 10 base
gate F gate T fv 4 1 5 T tq 9 10 F gate T ng fv 4 1 5 T tp 9 10 base gate T fv 4 1 5 T tp 9 16 base gate T ng fv 4 1 5
T tq 9 16 base gate F gate T fv 4 1 5 T tp 9 16 F gate T ng fv 4 1 5 T tq 9 16 base gate T fv 4 3 5 T tq 9 13 base
gate F gate T fv 4 3 5 T tq 9 13 F gate T ng fv 4 3 5 T tp 9 13 base gate T fv 4 3 5 T tp 9 18 base gate T ng fv 4 3 5
T tq 9 18 base gate F gate T fv 4 3 5 T tp 9 18 F gate T ng fv 4 3 5 T tq 9 18 base gate T ng fv 1 0 4 T tp 9 12 base
gate T fv 1 0 4 T tq 9 12 base gate F gate T fv 1 0 4 T tq 9 12 F gate T ng fv 1 0 4 T tp 9 12 base gate F gate T fv 1
0 4 T tq 9 17 F gate T ng fv 1 0 4 T tp 9 17 base gate T ng fv 1 0 4 T tp 9 18 base gate T fv 1 0 4 T tq 9 18 base
gate F gate T fv 1 0 4 T tq 9 18 F gate T ng fv 1 0 4 T tp 9 18 base gate F gate F gate T fv 1 0 4 T ng kv 1 9 17 F
gate T kv 1 9 17 T ng fv 1 0 4 T tq 9 10 base gate F gate F gate T fv 1 0 4 T kv 1 9 17 F gate T ng fv 1 0 4 T ng kv 1
9 17 T tp 9 10 base gate F gate F gate F gate T fv 1 0 4 T kv 1 9 17 F gate T ng fv 1 0 4 T ng kv 1 9 17 T tp 9 10 F
gate F gate F gate T fv 1 0 4 T ng kv 1 9 17 F gate T kv 1 9 17 T ng fv 1 0 4 T tq 9 10 base gate T fv 2 3 5 T tp 9 18
base gate T ng fv 2 3 5 T tq 9 18 base gate F gate T fv 2 3 5 T tp 9 18 F gate T ng fv 2 3 5 T tq 9 18 base gate T ng
fv 1 2 4 T tp 9 18 base gate T fv 1 2 4 T tq 9 18 base gate F gate T fv 1 2 4 T tq 9 18 F gate T ng fv 1 2 4 T tp 9 18
base gate T ng fv 7 1 6 T tq 9 19 base gate T fv 7 1 6 T tp 9 19 base gate F gate T fv 7 1 6 T tp 9 19 F gate T ng fv
7 1 6 T tq 9 19 base gate T ng lv 0 1 4 3 6 T tp 10 16 base gate T lv 0 1 4 3 6 T tq 10 16 base gate F gate T lv 0 1 4
3 6 T tq 10 16 F gate T ng lv 0 1 4 3 6 T tp 10 16 base gate T kv 1 10 16 T tq 0 10 base gate T ng kv 1 10 16 T tp 0
10 base gate F gate T kv 1 10 16 T tq 0 10 F gate T ng kv 1 10 16 T tp 0 10 base gate T kv 1 10 16 T tp 0 10 base gate
T ng kv 1 10 16 T tq 0 10 base gate F gate T kv 1 10 16 T tp 0 10 F gate T ng kv 1 10 16 T tq 0 10 base gate T ng kv 1
10 16 T tq 5 10 base gate T kv 1 10 16 T tp 5 10 base gate F gate T kv 1 10 16 T tp 5 10 F gate T ng kv 1 10 16 T tq 5
10 base gate T ng kv 1 10 16 T tp 5 10 base gate T kv 1 10 16 T tq 5 10 base gate F gate T kv 1 10 16 T tq 5 10 F gate
T ng kv 1 10 16 T tp 5 10 base gate T ng kv 1 10 16 T tq 6 10 base gate T kv 1 10 16 T tp 6 10 base gate F gate T kv 1
10 16 T tp 6 10 F gate T ng kv 1 10 16 T tq 6 10 base gate T ng kv 1 10 16 T tp 6 10 base gate T kv 1 10 16 T tq 6 10
base gate F gate T kv 1 10 16 T tq 6 10 F gate T ng kv 1 10 16 T tp 6 10 base gate T kv 1 10 16 T tq 10 14 base gate T
ng kv 1 10 16 T tp 10 14 base gate F gate T kv 1 10 16 T tq 10 14 F gate T ng kv 1 10 16 T tp 10 14 base gate T kv 1
10 16 T tp 10 14 base gate T ng kv 1 10 16 T tq 10 14 base gate F gate T kv 1 10 16 T tp 10 14 F gate T ng kv 1 10 16
T tq 10 14 base gate T fv 0 1 6 T tp 8 10 base gate T ng fv 0 1 6 T tq 8 10 base gate F gate T fv 0 1 6 T tp 8 10 F
gate T ng fv 0 1 6 T tq 8 10 base gate T fv 0 1 4 T tq 10 16 base gate F gate T fv 0 1 4 T tq 10 16 F gate T ng fv 0 1
4 T tp 10 16 base gate T ng fv 0 4 6 T tq 10 16 base gate F gate T fv 0 4 6 T tp 10 16 F gate T ng fv 0 4 6 T tq 10 16
base gate T fv 0 4 6 T tp 10 17 base gate T ng fv 0 4 6 T tq 10 17 base gate F gate T fv 0 4 6 T tp 10 17 F gate T ng
fv 0 4 6 T tq 10 17 base gate T ng fv 2 1 6 T tq 7 10 base gate T fv 2 1 6 T tp 7 10 base gate F gate T fv 2 1 6 T tp
7 10 F gate T ng fv 2 1 6 T tq 7 10 base gate T ng fv 2 1 6 T tq 1 10 base gate F gate T fv 2 1 6 T tp 1 10 F gate T
ng fv 2 1 6 T tq 1 10 base gate T fv 2 1 6 T tp 10 17 base gate T ng fv 2 1 6 T tq 10 17 base gate F gate T fv 2 1 6 T
tp 10 17 F gate T ng fv 2 1 6 T tq 10 17 base gate F gate T lv 0 2 6 1 5 T tq 10 18 F gate T ng lv 0 2 6 1 5 T tp 10
18 base gate T ng fv 3 1 4 T tq 10 16 base gate F gate T fv 3 1 4 T tp 10 16 F gate T ng fv 3 1 4 T tq 10 16 base gate
T fv 3 1 4 T tp 10 17 base gate F gate T fv 3 1 4 T tp 10 17 F gate T ng fv 3 1 4 T tq 10 17 base gate T ng fv 3 1 4 T
tp 10 18 base gate T fv 3 1 4 T tq 10 18 base gate F gate T fv 3 1 4 T tq 10 18 F gate T ng fv 3 1 4 T tp 10 18 base
gate T ng fv 3 4 5 T tq 10 13 base gate F gate T fv 3 4 5 T tp 10 13 F gate T ng fv 3 4 5 T tq 10 13 base gate T fv 5
0 3 T tq 10 16 base gate F gate T fv 5 0 3 T tq 10 16 F gate T ng fv 5 0 3 T tp 10 16 base gate T fv 4 3 5 T tp 10 18
base gate T ng fv 4 3 5 T tq 10 18 base gate F gate T fv 4 3 5 T tp 10 18 F gate T ng fv 4 3 5 T tq 10 18 base gate F
gate T fv 1 0 4 T tp 10 20 F gate T ng fv 1 0 4 T tq 10 20 base gate T fv 5 0 6 T tp 10 16 base gate T ng fv 5 0 6 T
tq 10 16 base gate F gate T fv 5 0 6 T tp 10 16 F gate T ng fv 5 0 6 T tq 10 16 base gate T fv 3 2 5 T tp 10 18 base
gate T ng fv 3 2 5 T tq 10 18 base gate F gate T fv 3 2 5 T tp 10 18 F gate T ng fv 3 2 5 T tq 10 18 base gate T ng lv
3 4 5 0 6 T tq 10 16 base gate F gate T lv 3 4 5 0 6 T tp 10 16 F gate T ng lv 3 4 5 0 6 T tq 10 16 base gate T fv 7 1
6 T tq 8 10 base gate T ng fv 7 1 6 T tp 8 10 base gate F gate T fv 7 1 6 T tq 8 10 F gate T ng fv 7 1 6 T tp 8 10
base gate T kv 0 2 13 T tp 11 17 base gate T ng kv 0 2 13 T tq 11 17 base gate F gate T kv 0 2 13 T tp 11 17 F gate T
ng kv 0 2 13 T tq 11 17 base gate T fv 2 1 3 T tp 12 16 base gate T ng fv 2 1 3 T tq 12 16 base gate F gate T fv 2 1 3
T tp 12 16 F gate T ng fv 2 1 3 T tq 12 16 base gate T ng fv 2 1 5 T tq 12 18 base gate F gate T fv 2 1 5 T tp 12 18 F
gate T ng fv 2 1 5 T tq 12 18 base gate T ng fv 6 0 2 T tq 12 13 base gate T fv 6 0 2 T tp 12 13 base gate F gate T fv
6 0 2 T tp 12 13 F gate T ng fv 6 0 2 T tq 12 13 base gate T fv 3 1 4 T tp 12 17 base gate F gate T fv 3 1 4 T tp 12
17 F gate T ng fv 3 1 4 T tq 12 17 base gate T fv 3 2 4 T tp 5 12 base gate F gate T fv 3 2 4 T tp 5 12 F gate T ng fv
3 2 4 T tq 5 12 base gate T fv 3 4 5 T tq 12 16 base gate F gate T fv 3 4 5 T tq 12 16 F gate T ng fv 3 4 5 T tp 12 16
base gate T fv 3 4 5 T tp 12 16 base gate T ng fv 3 4 5 T tq 12 16 base gate F gate T fv 3 4 5 T tp 12 16 F gate T ng
fv 3 4 5 T tq 12 16 base gate T fv 2 3 5 T tq 7 12 base gate T ng fv 2 3 5 T tp 7 12 base gate F gate T fv 2 3 5 T tq
7 12 F gate T ng fv 2 3 5 T tp 7 12 base gate T ng fv 5 0 6 T tq 12 18 base gate F gate T fv 5 0 6 T tp 12 18 F gate T
ng fv 5 0 6 T tq 12 18 base gate T fv 7 0 6 T tp 12 17 base gate F gate T fv 7 0 6 T tp 12 17 F gate T ng fv 7 0 6 T
tq 12 17 base gate T ng fv 7 0 6 T tq 12 18 base gate F gate T fv 7 0 6 T tp 12 18 F gate T ng fv 7 0 6 T tq 12 18
base gate T kv 0 1 16 T tp 13 17 base gate T ng kv 0 1 16 T tq 13 17 base gate F gate T kv 0 1 16 T tp 13 17 F gate T
ng kv 0 1 16 T tq 13 17 base gate T kv 0 1 16 T tq 13 18 base gate T ng kv 0 1 16 T tp 13 18 base gate F gate T kv 0 1
16 T tq 13 18 F gate T ng kv 0 1 16 T tp 13 18 base gate T kv 0 1 16 T tp 13 18 base gate T ng kv 0 1 16 T tq 13 18
base gate F gate T kv 0 1 16 T tp 13 18 F gate T ng kv 0 1 16 T tq 13 18 base gate T ng kv 0 2 13 T tq 6 13 base gate
T kv 0 2 13 T tp 6 13 base gate F gate T kv 0 2 13 T tp 6 13 F gate T ng kv 0 2 13 T tq 6 13 base gate T ng kv 0 2 13
T tp 6 13 base gate T kv 0 2 13 T tq 6 13 base gate F gate T kv 0 2 13 T tq 6 13 F gate T ng kv 0 2 13 T tp 6 13 base
gate T ng kv 0 2 13 T tq 9 13 base gate T kv 0 2 13 T tp 9 13 base gate F gate T kv 0 2 13 T tp 9 13 F gate T ng kv 0
2 13 T tq 9 13 base gate T ng kv 0 2 13 T tp 9 13 base gate T kv 0 2 13 T tq 9 13 base gate F gate T kv 0 2 13 T tq 9
13 F gate T ng kv 0 2 13 T tp 9 13 base gate T kv 0 2 13 T tq 13 14 base gate T ng kv 0 2 13 T tp 13 14 base gate F
gate T kv 0 2 13 T tq 13 14 F gate T ng kv 0 2 13 T tp 13 14 base gate T kv 0 2 13 T tp 13 14 base gate T ng kv 0 2 13
T tq 13 14 base gate F gate T kv 0 2 13 T tp 13 14 F gate T ng kv 0 2 13 T tq 13 14 base gate T kv 0 2 13 T tq 13 20
base gate T ng kv 0 2 13 T tp 13 20 base gate F gate T kv 0 2 13 T tq 13 20 F gate T ng kv 0 2 13 T tp 13 20 base gate
T kv 0 2 13 T tp 13 20 base gate T ng kv 0 2 13 T tq 13 20 base gate F gate T kv 0 2 13 T tp 13 20 F gate T ng kv 0 2
13 T tq 13 20"

/-- Names, chunk 8. -/
noncomputable def namesONEH8 : List W := prefix_terms% W V "
base gate T ng fv 2 1 5 T tp 13 19 base gate F gate T fv 2 1 5 T tq 13 19 F gate T ng fv 2 1 5 T tp 13 19 base gate T
fv 3 4 5 T tq 13 16 base gate T ng fv 3 4 5 T tp 13 16 base gate F gate T fv 3 4 5 T tq 13 16 F gate T ng fv 3 4 5 T
tp 13 16 base gate T fv 4 1 5 T tq 13 16 base gate T ng fv 4 1 5 T tp 13 16 base gate F gate T fv 4 1 5 T tq 13 16 F
gate T ng fv 4 1 5 T tp 13 16 base gate T fv 4 2 5 T tp 13 16 base gate T ng fv 4 2 5 T tq 13 16 base gate F gate T fv
4 2 5 T tp 13 16 F gate T ng fv 4 2 5 T tq 13 16 base gate T fv 4 3 5 T tq 13 17 base gate T ng fv 4 3 5 T tp 13 17
base gate F gate T fv 4 3 5 T tq 13 17 F gate T ng fv 4 3 5 T tp 13 17 base gate T fv 4 3 5 T tp 13 17 base gate F
gate T fv 4 3 5 T tp 13 17 F gate T ng fv 4 3 5 T tq 13 17 base gate T fv 4 3 5 T tp 13 20 base gate F gate T fv 4 3 5
T tp 13 20 F gate T ng fv 4 3 5 T tq 13 20 base gate T fv 5 0 6 T tq 13 19 base gate T ng fv 5 0 6 T tp 13 19 base
gate F gate T fv 5 0 6 T tq 13 19 F gate T ng fv 5 0 6 T tp 13 19 base gate T lv 1 2 5 0 6 T tp 14 17 base gate T ng
lv 1 2 5 0 6 T tq 14 17 base gate F gate T lv 1 2 5 0 6 T tp 14 17 F gate T ng lv 1 2 5 0 6 T tq 14 17 base gate T fv
5 0 6 T tq 15 17 base gate T ng fv 5 0 6 T tp 15 17 base gate F gate T fv 5 0 6 T tq 15 17 F gate T ng fv 5 0 6 T tp
15 17 base gate T ng fv 1 2 4 T tq 15 16 base gate T fv 1 2 4 T tp 15 16 base gate F gate T fv 1 2 4 T tp 15 16 F gate
T ng fv 1 2 4 T tq 15 16 base gate T ng kv 0 1 16 T tp 2 16 base gate T kv 0 1 16 T tq 2 16 base gate F gate T kv 0 1
16 T tq 2 16 F gate T ng kv 0 1 16 T tp 2 16 base gate T ng kv 0 1 16 T tp 3 16 base gate T kv 0 1 16 T tq 3 16 base
gate F gate T kv 0 1 16 T tq 3 16 F gate T ng kv 0 1 16 T tp 3 16 base gate T ng kv 0 1 16 T tp 5 16 base gate T kv 0
1 16 T tq 5 16 base gate F gate T kv 0 1 16 T tq 5 16 F gate T ng kv 0 1 16 T tp 5 16 base gate T ng br 0 1 2 6 T tp
16 17 base gate T br 0 1 2 6 T tq 16 17 base gate F gate T br 0 1 2 6 T tq 16 17 F gate T ng br 0 1 2 6 T tp 16 17
base gate T ng kv 0 1 16 T tp 9 16 base gate T kv 0 1 16 T tq 9 16 base gate F gate T kv 0 1 16 T tq 9 16 F gate T ng
kv 0 1 16 T tp 9 16 base gate F gate F gate T fv 0 1 6 T kv 0 1 16 F gate T ng fv 0 1 6 T ng kv 0 1 16 T tp 0 16 base
gate F gate F gate T fv 0 1 6 T ng kv 0 1 16 F gate T kv 0 1 16 T ng fv 0 1 6 T tq 0 16 base gate F gate F gate F gate
T fv 0 1 6 T kv 0 1 16 F gate T ng fv 0 1 6 T ng kv 0 1 16 T tp 0 16 F gate F gate F gate T fv 0 1 6 T ng kv 0 1 16 F
gate T kv 0 1 16 T ng fv 0 1 6 T tq 0 16 base gate T kv 1 10 16 T tp 1 16 base gate F gate T kv 1 10 16 T tp 1 16 F
gate T ng kv 1 10 16 T tq 1 16 base gate T ng kv 1 10 16 T tp 1 16 base gate T kv 1 10 16 T tq 1 16 base gate F gate T
kv 1 10 16 T tq 1 16 F gate T ng kv 1 10 16 T tp 1 16 base gate T ng kv 0 1 16 T tq 10 16 base gate F gate T kv 0 1 16
T tp 10 16 F gate T ng kv 0 1 16 T tq 10 16 base gate T ng kv 0 1 16 T tp 10 16 base gate T kv 0 1 16 T tq 10 16 base
gate F gate T kv 0 1 16 T tq 10 16 F gate T ng kv 0 1 16 T tp 10 16 base gate T ng kv 0 1 16 T tp 12 16 base gate T kv
0 1 16 T tq 12 16 base gate F gate T kv 0 1 16 T tq 12 16 F gate T ng kv 0 1 16 T tp 12 16 base gate T ng kv 0 1 16 T
tp 13 16 base gate T kv 0 1 16 T tq 13 16 base gate F gate T kv 0 1 16 T tq 13 16 F gate T ng kv 0 1 16 T tp 13 16
base gate T ng kv 0 1 16 T tq 14 16 base gate T kv 0 1 16 T tp 14 16 base gate F gate T kv 0 1 16 T tp 14 16 F gate T
ng kv 0 1 16 T tq 14 16 base gate T kv 0 1 16 T tq 14 16 base gate F gate T kv 0 1 16 T tq 14 16 F gate T ng kv 0 1 16
T tp 14 16 base gate T ng kv 0 1 16 T tq 15 16 base gate T kv 0 1 16 T tp 15 16 base gate F gate T kv 0 1 16 T tp 15
16 F gate T ng kv 0 1 16 T tq 15 16 base gate T ng kv 0 1 16 T tp 15 16 base gate T kv 0 1 16 T tq 15 16 base gate F
gate T kv 0 1 16 T tq 15 16 F gate T ng kv 0 1 16 T tp 15 16 base gate T kv 0 1 16 T tq 16 18 base gate T ng kv 0 1 16
T tp 16 18 base gate F gate T kv 0 1 16 T tq 16 18 F gate T ng kv 0 1 16 T tp 16 18 base gate T kv 0 1 16 T tp 16 18
base gate T ng kv 0 1 16 T tq 16 18 base gate F gate T kv 0 1 16 T tp 16 18 F gate T ng kv 0 1 16 T tq 16 18 base gate
T kv 0 1 16 T tq 16 20 base gate F gate T kv 0 1 16 T tq 16 20 F gate T ng kv 0 1 16 T tp 16 20 base gate T ng kv 1 10
16 T tp 2 16 base gate T kv 1 10 16 T tq 2 16 base gate F gate T kv 1 10 16 T tq 2 16 F gate T ng kv 1 10 16 T tp 2 16
base gate T kv 0 2 13 T tq 16 17 base gate T ng kv 0 2 13 T tp 16 17 base gate F gate T kv 0 2 13 T tq 16 17 F gate T
ng kv 0 2 13 T tp 16 17 base gate T kv 0 2 13 T tp 16 18 base gate T ng kv 0 2 13 T tq 16 18 base gate F gate T kv 0 2
13 T tp 16 18 F gate T ng kv 0 2 13 T tq 16 18 base gate T ng lv 0 1 4 5 6 T tp 16 19 base gate T lv 0 1 4 5 6 T tq 16
19 base gate F gate T lv 0 1 4 5 6 T tq 16 19 F gate T ng lv 0 1 4 5 6 T tp 16 19 base gate T ng kv 1 10 16 T tp 5 16
base gate T kv 1 10 16 T tq 5 16 base gate F gate T kv 1 10 16 T tq 5 16 F gate T ng kv 1 10 16 T tp 5 16 base gate T
kv 1 10 16 T tq 15 16 base gate T ng kv 1 10 16 T tp 15 16 base gate F gate T kv 1 10 16 T tq 15 16 F gate T ng kv 1
10 16 T tp 15 16 base gate T kv 1 10 16 T tp 15 16 base gate T ng kv 1 10 16 T tq 15 16 base gate F gate T kv 1 10 16
T tp 15 16 F gate T ng kv 1 10 16 T tq 15 16 base gate T ng kv 1 10 16 T tq 16 18 base gate T kv 1 10 16 T tp 16 18
base gate F gate T kv 1 10 16 T tp 16 18 F gate T ng kv 1 10 16 T tq 16 18 base gate T ng kv 1 10 16 T tp 16 18 base
gate T kv 1 10 16 T tq 16 18 base gate F gate T kv 1 10 16 T tq 16 18 F gate T ng kv 1 10 16 T tp 16 18 base gate T ng
kv 1 10 16 T tq 16 20 base gate T kv 1 10 16 T tp 16 20 base gate F gate T kv 1 10 16 T tp 16 20 F gate T ng kv 1 10
16 T tq 16 20 base gate T ng fv 0 1 4 T tq 16 17 base gate T fv 0 1 4 T tp 16 17 base gate F gate T fv 0 1 4 T tp 16
17 F gate T ng fv 0 1 4 T tq 16 17 base gate T ng fv 0 1 6 T tq 16 19 base gate T fv 0 1 6 T tp 16 19 base gate F gate
T fv 0 1 6 T tp 16 19 F gate T ng fv 0 1 6 T tq 16 19 base gate T fv 2 1 5 T tq 16 18 base gate T ng fv 2 1 5 T tp 16
18 base gate F gate T fv 2 1 5 T tq 16 18 F gate T ng fv 2 1 5 T tp 16 18 base gate F gate F gate T fv 0 1 6 T ng kv 0
1 16 F gate T kv 0 1 16 T ng fv 0 1 6 T tq 5 16 base gate F gate F gate T fv 0 1 6 T kv 0 1 16 F gate T ng fv 0 1 6 T
ng kv 0 1 16 T tp 5 16 base gate F gate F gate F gate T fv 0 1 6 T kv 0 1 16 F gate T ng fv 0 1 6 T ng kv 0 1 16 T tp
5 16 F gate F gate F gate T fv 0 1 6 T ng kv 0 1 16 F gate T kv 0 1 16 T ng fv 0 1 6 T tq 5 16 base gate T lv 0 2 6 3
5 T tp 1 16 base gate F gate T lv 0 2 6 3 5 T tp 1 16 F gate T ng lv 0 2 6 3 5 T tq 1 16 base gate T ng lv 0 2 6 3 5 T
tp 1 16 base gate T lv 0 2 6 3 5 T tq 1 16 base gate F gate T lv 0 2 6 3 5 T tq 1 16 F gate T ng lv 0 2 6 3 5 T tp 1
16 base gate F gate F gate T fv 0 1 6 T kv 0 1 16 F gate T ng fv 0 1 6 T ng kv 0 1 16 T tp 14 16 base gate F gate F
gate T fv 0 1 6 T ng kv 0 1 16 F gate T kv 0 1 16 T ng fv 0 1 6 T tq 14 16 base gate F gate F gate F gate T fv 0 1 6 T
kv 0 1 16 F gate T ng fv 0 1 6 T ng kv 0 1 16 T tp 14 16 F gate F gate F gate T fv 0 1 6 T ng kv 0 1 16 F gate T kv 0
1 16 T ng fv 0 1 6 T tq 14 16 base gate T ng mv 5 8 16 T tq 2 16 base gate T mv 5 8 16 T tp 2 16 base gate F gate T mv
5 8 16 T tp 2 16 F gate T ng mv 5 8 16 T tq 2 16 base gate T fv 3 1 4 T tq 16 17 base gate F gate T fv 3 1 4 T tq 16
17 F gate T ng fv 3 1 4 T tp 16 17 base gate T ng fv 3 1 5 T tq 16 17 base gate T fv 3 1 5 T tp 16 17 base gate F gate
T fv 3 1 5 T tp 16 17 F gate T ng fv 3 1 5 T tq 16 17 base gate T fv 3 2 4 T tp 16 18 base gate F gate T fv 3 2 4 T tp
16 18 F gate T ng fv 3 2 4 T tq 16 18 base gate T ng fv 3 2 4 T tp 16 18 base gate T fv 3 2 4 T tq 16 18 base gate F
gate T fv 3 2 4 T tq 16 18 F gate T ng fv 3 2 4 T tp 16 18 base gate T fv 5 0 3 T tp 16 17 base gate T ng fv 5 0 3 T
tq 16 17 base gate F gate T fv 5 0 3 T tp 16 17 F gate T ng fv 5 0 3 T tq 16 17 base gate T ng fv 6 0 3 T tp 16 18
base gate T fv 6 0 3 T tq 16 18 base gate F gate T fv 6 0 3 T tq 16 18 F gate T ng fv 6 0 3 T tp 16 18 base gate T fv
4 3 5 T tp 4 16 base gate T ng fv 4 3 5 T tq 4 16 base gate F gate T fv 4 3 5 T tp 4 16 F gate T ng fv 4 3 5 T tq 4 16
base gate T ng fv 4 3 5 T tq 9 16 base gate T fv 4 3 5 T tp 9 16 base gate F gate T fv 4 3 5 T tp 9 16 F gate T ng fv
4 3 5 T tq 9 16 base gate T fv 4 1 5 T tq 16 18 base gate T ng fv 4 1 5 T tp 16 18 base gate F gate T fv 4 1 5 T tq 16
18 F gate T ng fv 4 1 5 T tp 16 18 base gate T fv 4 1 5 T tp 16 18 base gate T ng fv 4 1 5 T tq 16 18 base gate F gate
T fv 4 1 5 T tp 16 18 F gate T ng fv 4 1 5 T tq 16 18 base gate T fv 4 2 5 T tp 16 18 base gate T ng fv 4 2 5 T tq 16
18 base gate F gate T fv 4 2 5 T tp 16 18 F gate T ng fv 4 2 5 T tq 16 18 base gate T fv 4 3 5 T tp 16 18 base gate T
ng fv 4 3 5 T tq 16 18 base gate F gate T fv 4 3 5 T tp 16 18 F gate T ng fv 4 3 5 T tq 16 18 base gate T ng fv 1 0 4
T tq 16 20 base gate T fv 1 0 4 T tp 16 20 base gate F gate T fv 1 0 4 T tp 16 20 F gate T ng fv 1 0 4 T tq 16 20 base
gate T fv 2 3 5 T tp 7 16 base gate T ng fv 2 3 5 T tq 7 16 base gate F gate T fv 2 3 5 T tp 7 16 F gate T ng fv 2 3 5
T tq 7 16 base gate T ng fv 6 0 5 T tq 16 18 base gate T fv 6 0 5 T tp 16 18 base gate F gate T fv 6 0 5 T tp 16 18 F
gate T ng fv 6 0 5 T tq 16 18 base gate T ng fv 7 0 6 T tp 16 17 base gate T fv 7 0 6 T tq 16 17 base gate F gate T fv
7 0 6 T tq 16 17 F gate T ng fv 7 0 6 T tp 16 17 base gate T lv 1 2 6 4 5 T tp 16 19 base gate T ng lv 1 2 6 4 5 T tq
16 19 base gate F gate T lv 1 2 6 4 5 T tp 16 19 F gate T ng lv 1 2 6 4 5 T tq 16 19 base gate T ng fv 1 2 4 T tq 16
18 base gate T fv 1 2 4 T tp 16 18 base gate F gate T fv 1 2 4 T tp 16 18 F gate T ng fv 1 2 4 T tq 16 18 base gate T
ng br 0 1 2 6 T tq 17 18 base gate T br 0 1 2 6 T tp 17 18 base gate F gate T br 0 1 2 6 T tp 17 18 F gate T ng br 0 1
2 6 T tq 17 18 base gate T lv 0 1 4 3 6 T tp 8 17 base gate F gate T lv 0 1 4 3 6 T tp 8 17 F gate T ng lv 0 1 4 3 6 T
tq 8 17 base gate T kv 1 9 17 T tq 11 17 base gate T ng kv 1 9 17 T tp 11 17 base gate F gate T kv 1 9 17 T tq 11 17 F
gate T ng kv 1 9 17 T tp 11 17 base gate T kv 1 9 17 T tp 11 17 base gate T ng kv 1 9 17 T tq 11 17 base gate F gate T
kv 1 9 17 T tp 11 17 F gate T ng kv 1 9 17 T tq 11 17 base gate T kv 1 9 17 T tq 14 17"

/-- Names, chunk 9. -/
noncomputable def namesONEH9 : List W := prefix_terms% W V "
base gate T ng kv 1 9 17 T tp 14 17 base gate F gate T kv 1 9 17 T tq 14 17 F gate T ng kv 1 9 17 T tp 14 17 base gate
T kv 1 9 17 T tp 14 17 base gate T ng kv 1 9 17 T tq 14 17 base gate F gate T kv 1 9 17 T tp 14 17 F gate T ng kv 1 9
17 T tq 14 17 base gate T kv 1 9 17 T tq 15 17 base gate T ng kv 1 9 17 T tp 15 17 base gate F gate T kv 1 9 17 T tq
15 17 F gate T ng kv 1 9 17 T tp 15 17 base gate T kv 1 9 17 T tp 15 17 base gate T ng kv 1 9 17 T tq 15 17 base gate
F gate T kv 1 9 17 T tp 15 17 F gate T ng kv 1 9 17 T tq 15 17 base gate T kv 1 9 17 T tq 16 17 base gate T ng kv 1 9
17 T tp 16 17 base gate F gate T kv 1 9 17 T tq 16 17 F gate T ng kv 1 9 17 T tp 16 17 base gate T ng kv 1 9 17 T tq
17 19 base gate T kv 1 9 17 T tp 17 19 base gate F gate T kv 1 9 17 T tp 17 19 F gate T ng kv 1 9 17 T tq 17 19 base
gate T ng kv 1 9 17 T tp 17 19 base gate T kv 1 9 17 T tq 17 19 base gate F gate T kv 1 9 17 T tq 17 19 F gate T ng kv
1 9 17 T tp 17 19 base gate T ng fv 0 1 6 T tp 17 19 base gate T fv 0 1 6 T tq 17 19 base gate F gate T fv 0 1 6 T tq
17 19 F gate T ng fv 0 1 6 T tp 17 19 base gate T fv 2 1 5 T tq 17 18 base gate T ng fv 2 1 5 T tp 17 18 base gate F
gate T fv 2 1 5 T tq 17 18 F gate T ng fv 2 1 5 T tp 17 18 base gate T ng fv 2 1 5 T tq 17 18 base gate F gate T fv 2
1 5 T tp 17 18 F gate T ng fv 2 1 5 T tq 17 18 base gate T fv 2 3 6 T tp 10 17 base gate F gate T fv 2 3 6 T tp 10 17
F gate T ng fv 2 3 6 T tq 10 17 base gate T fv 3 2 4 T tq 17 18 base gate F gate T fv 3 2 4 T tq 17 18 F gate T ng fv
3 2 4 T tp 17 18 base gate T fv 5 0 6 T tp 17 18 base gate T ng fv 5 0 6 T tq 17 18 base gate F gate T fv 5 0 6 T tp
17 18 F gate T ng fv 5 0 6 T tq 17 18 base gate T ng fv 7 0 6 T tq 17 18 base gate T fv 7 0 6 T tp 17 18 base gate F
gate T fv 7 0 6 T tp 17 18 F gate T ng fv 7 0 6 T tq 17 18 base gate T ng fv 7 0 6 T tp 17 18 base gate T fv 7 0 6 T
tq 17 18 base gate F gate T fv 7 0 6 T tq 17 18 F gate T ng fv 7 0 6 T tp 17 18 base gate T ng fv 3 2 5 T tq 17 18
base gate F gate T fv 3 2 5 T tp 17 18 F gate T ng fv 3 2 5 T tq 17 18 base gate T lv 0 1 6 4 5 T tp 6 18 base gate F
gate T lv 0 1 6 4 5 T tp 6 18 F gate T ng lv 0 1 6 4 5 T tq 6 18 base gate F gate T lv 0 1 6 4 5 T tq 14 18 F gate T
ng lv 0 1 6 4 5 T tp 14 18 base gate F gate T kv 1 10 16 T tq 18 19 F gate T ng kv 1 10 16 T tp 18 19 base gate T ng
lv 0 2 6 4 5 T tq 10 18 base gate T lv 0 2 6 4 5 T tp 10 18 base gate F gate T lv 0 2 6 4 5 T tp 10 18 F gate T ng lv
0 2 6 4 5 T tq 10 18 base gate T lv 0 2 6 4 5 T tq 1 18 base gate F gate T lv 0 2 6 4 5 T tq 1 18 F gate T ng lv 0 2 6
4 5 T tp 1 18 base gate T fv 3 4 5 T tq 13 18 base gate T ng fv 3 4 5 T tp 13 18 base gate F gate T fv 3 4 5 T tq 13
18 F gate T ng fv 3 4 5 T tp 13 18 base gate T fv 4 2 5 T tq 18 19 base gate T ng fv 4 2 5 T tp 18 19 base gate F gate
T fv 4 2 5 T tq 18 19 F gate T ng fv 4 2 5 T tp 18 19 base gate T ng lv 1 2 6 4 5 T tq 5 18 base gate F gate T lv 1 2
6 4 5 T tp 5 18 F gate T ng lv 1 2 6 4 5 T tq 5 18 base gate T fv 5 0 6 T tp 18 19 base gate F gate T fv 5 0 6 T tp 18
19 F gate T ng fv 5 0 6 T tq 18 19 base gate T fv 5 3 6 T tq 5 18 base gate T ng fv 5 3 6 T tp 5 18 base gate F gate T
fv 5 3 6 T tq 5 18 F gate T ng fv 5 3 6 T tp 5 18 base gate T ng fv 7 0 6 T tq 18 20 base gate T fv 7 0 6 T tp 18 20
base gate F gate T fv 7 0 6 T tp 18 20 F gate T ng fv 7 0 6 T tq 18 20 base gate T ng fv 0 4 6 T tp 10 19 base gate F
gate T fv 0 4 6 T tq 10 19 F gate T ng fv 0 4 6 T tp 10 19 base gate T lv 0 3 4 5 6 T tq 0 20 base gate F gate T lv 0
3 4 5 6 T tq 0 20 F gate T ng lv 0 3 4 5 6 T tp 0 20 base gate T lv 0 1 4 5 6 T tq 8 20 base gate F gate T lv 0 1 4 5
6 T tq 8 20 F gate T ng lv 0 1 4 5 6 T tp 8 20 base gate T lv 0 3 4 5 6 T tp 7 20 base gate F gate T lv 0 3 4 5 6 T tp
7 20 F gate T ng lv 0 3 4 5 6 T tq 7 20 base gate T fv 4 3 5 T tq 17 22 base gate T ng fv 4 3 5 T tp 17 22 base gate F
gate T fv 4 3 5 T tq 17 22 F gate T ng fv 4 3 5 T tp 17 22 base gate T fv 7 0 6 T tp 3 23 base gate T ng fv 7 0 6 T tq
3 23 base gate F gate T fv 7 0 6 T tp 3 23 F gate T ng fv 7 0 6 T tq 3 23 base gate T fv 4 2 5 T tq 18 23 base gate F
gate T fv 4 2 5 T tq 18 23 F gate T ng fv 4 2 5 T tp 18 23 base gate T ng fv 7 0 6 T tp 19 23 base gate T fv 7 0 6 T
tq 19 23 base gate F gate T fv 7 0 6 T tq 19 23 F gate T ng fv 7 0 6 T tp 19 23 base gate T ng kv 0 1 16 T tq 2 24
base gate T kv 0 1 16 T tp 2 24 base gate F gate T kv 0 1 16 T tp 2 24 F gate T ng kv 0 1 16 T tq 2 24 base gate T ng
kv 0 1 16 T tq 3 24 base gate T kv 0 1 16 T tp 3 24 base gate F gate T kv 0 1 16 T tp 3 24 F gate T ng kv 0 1 16 T tq
3 24 base gate T kv 0 1 16 T tp 18 24 base gate T ng kv 0 1 16 T tq 18 24 base gate F gate T kv 0 1 16 T tp 18 24 F
gate T ng kv 0 1 16 T tq 18 24 base gate T fv 2 1 5 T tq 18 24 base gate T ng fv 2 1 5 T tp 18 24 base gate F gate T
fv 2 1 5 T tq 18 24 F gate T ng fv 2 1 5 T tp 18 24 base gate T ng fv 5 0 6 T tp 3 24 base gate F gate T fv 5 0 6 T tq
3 24 F gate T ng fv 5 0 6 T tp 3 24 base gate T ng kv 0 1 16 T tq 2 25 base gate T kv 0 1 16 T tp 2 25 base gate F
gate T kv 0 1 16 T tp 2 25 F gate T ng kv 0 1 16 T tq 2 25 base gate T ng kv 0 1 16 T tq 4 25 base gate T kv 0 1 16 T
tp 4 25 base gate F gate T kv 0 1 16 T tp 4 25 F gate T ng kv 0 1 16 T tq 4 25 base gate T kv 0 1 16 T tq 4 25 base
gate F gate T kv 0 1 16 T tq 4 25 F gate T ng kv 0 1 16 T tp 4 25 base gate T ng kv 0 1 16 T tq 11 25 base gate T kv 0
1 16 T tp 11 25 base gate F gate T kv 0 1 16 T tp 11 25 F gate T ng kv 0 1 16 T tq 11 25 base gate T ng kv 0 1 16 T tq
13 25 base gate T kv 0 1 16 T tp 13 25 base gate F gate T kv 0 1 16 T tp 13 25 F gate T ng kv 0 1 16 T tq 13 25 base
gate T kv 0 2 13 T tq 16 25 base gate F gate T kv 0 2 13 T tq 16 25 F gate T ng kv 0 2 13 T tp 16 25 base gate T ng fv
1 0 4 T tp 5 25 base gate T fv 1 0 4 T tq 5 25 base gate F gate T fv 1 0 4 T tq 5 25 F gate T ng fv 1 0 4 T tp 5 25
base gate T fv 4 1 5 T tp 20 25 base gate T ng fv 4 1 5 T tq 20 25 base gate F gate T fv 4 1 5 T tp 20 25 F gate T ng
fv 4 1 5 T tq 20 25 base gate T fv 7 0 6 T tp 3 25 base gate T ng fv 7 0 6 T tq 3 25 base gate F gate T fv 7 0 6 T tp
3 25 F gate T ng fv 7 0 6 T tq 3 25 base gate T ng fv 7 0 6 T tq 16 25 base gate T fv 7 0 6 T tp 16 25 base gate F
gate T fv 7 0 6 T tp 16 25 F gate T ng fv 7 0 6 T tq 16 25 base gate T lv 3 4 5 0 6 T tp 13 25 base gate T ng lv 3 4 5
0 6 T tq 13 25 base gate F gate T lv 3 4 5 0 6 T tp 13 25 F gate T ng lv 3 4 5 0 6 T tq 13 25 base gate T fv 3 1 4 T
tp 16 26 base gate F gate T fv 3 1 4 T tp 16 26 F gate T ng fv 3 1 4 T tq 16 26 base gate T mv 5 8 16 T tp 17 26 base
gate T ng mv 5 8 16 T tq 17 26 base gate F gate T mv 5 8 16 T tp 17 26 F gate T ng mv 5 8 16 T tq 17 26 base gate T ng
kv 0 2 13 T tq 1 27 base gate F gate T kv 0 2 13 T tp 1 27 F gate T ng kv 0 2 13 T tq 1 27 base gate T ng fv 5 0 6 T
tq 2 28 base gate T fv 5 0 6 T tp 2 28 base gate F gate T fv 5 0 6 T tp 2 28 F gate T ng fv 5 0 6 T tq 2 28 base gate
T fv 5 0 3 T tq 5 28 base gate T ng fv 5 0 3 T tp 5 28 base gate F gate T fv 5 0 3 T tq 5 28 F gate T ng fv 5 0 3 T tp
5 28 base gate T fv 7 0 6 T tp 3 28 base gate T ng fv 7 0 6 T tq 3 28 base gate F gate T fv 7 0 6 T tp 3 28 F gate T
ng fv 7 0 6 T tq 3 28 base gate T ng kv 1 10 16 T tq 3 30 base gate T kv 1 10 16 T tp 3 30 base gate F gate T kv 1 10
16 T tp 3 30 F gate T ng kv 1 10 16 T tq 3 30 base gate T fv 0 1 6 T tp 7 30 base gate T ng fv 0 1 6 T tq 7 30 base
gate F gate T fv 0 1 6 T tp 7 30 F gate T ng fv 0 1 6 T tq 7 30 base gate T ng fv 5 0 2 T tq 12 30 base gate F gate T
fv 5 0 2 T tp 12 30 F gate T ng fv 5 0 2 T tq 12 30 base gate T ng fv 2 3 5 T tq 2 30 base gate T fv 2 3 5 T tp 2 30
base gate F gate T fv 2 3 5 T tp 2 30 F gate T ng fv 2 3 5 T tq 2 30 base gate F gate F gate T fv 1 0 4 T kv 1 10 16 F
gate T ng fv 1 0 4 T ng kv 1 10 16 T tp 5 30 base gate F gate F gate T fv 1 0 4 T ng kv 1 10 16 F gate T kv 1 10 16 T
ng fv 1 0 4 T tq 5 30 base gate F gate F gate F gate T fv 1 0 4 T kv 1 10 16 F gate T ng fv 1 0 4 T ng kv 1 10 16 T tp
5 30 F gate F gate F gate T fv 1 0 4 T ng kv 1 10 16 F gate T kv 1 10 16 T ng fv 1 0 4 T tq 5 30 base gate T fv 4 3 5
T tp 10 30 base gate F gate T fv 4 3 5 T tp 10 30 F gate T ng fv 4 3 5 T tq 10 30 base gate T ng kv 0 1 16 T tq 2 31
base gate T kv 0 1 16 T tp 2 31 base gate F gate T kv 0 1 16 T tp 2 31 F gate T ng kv 0 1 16 T tq 2 31 base gate T kv
0 1 16 T tq 13 33 base gate F gate T kv 0 1 16 T tq 13 33 F gate T ng kv 0 1 16 T tp 13 33 base gate T kv 1 9 17 T tp
16 33 base gate T ng kv 1 9 17 T tq 16 33 base gate F gate T kv 1 9 17 T tp 16 33 F gate T ng kv 1 9 17 T tq 16 33
base gate T ng fv 3 1 5 T tp 8 33 base gate F gate T fv 3 1 5 T tq 8 33 F gate T ng fv 3 1 5 T tp 8 33 base gate T ng
fv 3 1 4 T tp 9 33 base gate T fv 3 1 4 T tq 9 33 base gate F gate T fv 3 1 4 T tq 9 33 F gate T ng fv 3 1 4 T tp 9 33
base gate T fv 3 4 5 T tq 16 33 base gate T ng fv 3 4 5 T tp 16 33 base gate F gate T fv 3 4 5 T tq 16 33 F gate T ng
fv 3 4 5 T tp 16 33 base gate T fv 5 0 6 T tp 19 33 base gate T ng fv 5 0 6 T tq 19 33 base gate F gate T fv 5 0 6 T
tp 19 33 F gate T ng fv 5 0 6 T tq 19 33 base gate T ng fv 7 0 6 T tq 16 33 base gate T fv 7 0 6 T tp 16 33 base gate
F gate T fv 7 0 6 T tp 16 33 F gate T ng fv 7 0 6 T tq 16 33 base gate T lv 3 4 5 0 6 T tp 13 33 base gate T ng lv 3 4
5 0 6 T tq 13 33 base gate F gate T lv 3 4 5 0 6 T tp 13 33 F gate T ng lv 3 4 5 0 6 T tq 13 33 base gate T fv 7 3 6 T
tp 16 33 base gate T ng fv 7 3 6 T tq 16 33 base gate F gate T fv 7 3 6 T tp 16 33 F gate T ng fv 7 3 6 T tq 16 33
base gate T kv 0 1 16 T tp 9 34 base gate F gate T kv 0 1 16 T tp 9 34 F gate T ng kv 0 1 16 T tq 9 34 base gate T ng
kv 0 1 16 T tp 9 34 base gate T kv 0 1 16 T tq 9 34 base gate F gate T kv 0 1 16 T tq 9 34 F gate T ng kv 0 1 16 T tp
9 34 base gate T kv 0 1 16 T tp 18 34 base gate T ng kv 0 1 16 T tq 18 34 base gate F gate T kv 0 1 16 T tp 18 34 F
gate T ng kv 0 1 16 T tq 18 34"

/-- Names, chunk 10. -/
noncomputable def namesONEH10 : List W := prefix_terms% W V "
base gate T ng kv 0 2 13 T tq 16 34 base gate F gate T kv 0 2 13 T tp 16 34 F gate T ng kv 0 2 13 T tq 16 34 base gate
T fv 5 0 2 T tp 12 34 base gate T ng fv 5 0 2 T tq 12 34 base gate F gate T fv 5 0 2 T tp 12 34 F gate T ng fv 5 0 2 T
tq 12 34 base gate T fv 5 0 2 T tq 16 34 base gate T ng fv 5 0 2 T tp 16 34 base gate F gate T fv 5 0 2 T tq 16 34 F
gate T ng fv 5 0 2 T tp 16 34 base gate T ng fv 4 3 5 T tp 2 34 base gate T fv 4 3 5 T tq 2 34 base gate F gate T fv 4
3 5 T tq 2 34 F gate T ng fv 4 3 5 T tp 2 34 base gate T fv 7 0 6 T tq 3 34 base gate T ng fv 7 0 6 T tp 3 34 base
gate F gate T fv 7 0 6 T tq 3 34 F gate T ng fv 7 0 6 T tp 3 34 base gate T fv 4 2 5 T tp 18 34 base gate T ng fv 4 2
5 T tq 18 34 base gate F gate T fv 4 2 5 T tp 18 34 F gate T ng fv 4 2 5 T tq 18 34 base gate T fv 4 3 5 T tq 17 34
base gate F gate T fv 4 3 5 T tq 17 34 F gate T ng fv 4 3 5 T tp 17 34 base gate T fv 4 3 5 T tp 17 34 base gate T ng
fv 4 3 5 T tq 17 34 base gate F gate T fv 4 3 5 T tp 17 34 F gate T ng fv 4 3 5 T tq 17 34 base gate T ng fv 1 0 2 T
tp 2 35 base gate T fv 1 0 2 T tq 2 35 base gate F gate T fv 1 0 2 T tq 2 35 F gate T ng fv 1 0 2 T tp 2 35 base gate
T fv 0 1 6 T tq 9 35 base gate T ng fv 0 1 6 T tp 9 35 base gate F gate T fv 0 1 6 T tq 9 35 F gate T ng fv 0 1 6 T tp
9 35 base tpv 1 5 0 base fail 1 [ 2 4 6 3 5 ] base yv 1 2 6 4 3 base yv 1 4 3 2 6 base yv 1 2 6 4 5 base yv 1 4 5 2 6
base yv 1 2 3 4 5 base yv 1 4 5 2 3 base yv 1 2 3 6 5 base yv 1 6 5 2 3 base yv 1 4 3 6 5 base yv 1 6 5 4 3 base fail
1 [ 0 3 6 4 ] base yv 1 0 6 3 4 base yv 1 3 4 0 6 base tpv 1 7 0 base tpv 1 69 64 base fail 1 [ 0 3 6 1 4 ] base yv 1
0 6 3 1 base yv 1 3 1 0 6 base yv 1 0 6 3 4 base yv 1 3 4 0 6 base yv 1 0 1 3 4 base yv 1 3 4 0 1 base yv 1 0 1 6 4
base yv 1 6 4 0 1 base yv 1 3 1 6 4 base yv 1 6 4 3 1 sf 0 1 0 0 [ 0 3 6 1 4 ] base tpv 2 9 0 base fail 2 [ 0 2 4 6 ]
base yv 2 0 4 2 6 base yv 2 2 6 0 4 base tpv 3 20 0 base tpv 3 22 20 base fail 3 [ 0 2 5 1 6 ] base yv 3 0 5 2 1 base
yv 3 2 1 0 5 base yv 3 0 5 2 6 base yv 3 2 6 0 5 base yv 3 0 1 2 6 base yv 3 2 6 0 1 base yv 3 0 1 5 6 base yv 3 5 6 0
1 base yv 3 2 1 5 6 base yv 3 5 6 2 1 base tpv 5 24 0 base fail 5 [ 2 4 6 3 5 ] base yv 5 2 6 4 3 base yv 5 4 3 2 6
base yv 5 2 6 4 5 base yv 5 4 5 2 6 base yv 5 2 3 4 5 base yv 5 4 5 2 3 base yv 5 2 3 6 5 base yv 5 6 5 2 3 base yv 5
4 3 6 5 base yv 5 6 5 4 3 sf 0 5 0 0 [ 2 4 6 3 5 ] base fail 5 [ 0 3 5 2 4 ] base yv 5 0 5 3 2 base yv 5 3 2 0 5 base
yv 5 0 5 3 4 base yv 5 3 4 0 5 base yv 5 0 2 3 4 base yv 5 3 4 0 2 base yv 5 0 2 5 4 base yv 5 5 4 0 2 base yv 5 3 2 5
4 base yv 5 5 4 3 2 base tpv 5 56 0 base tpv 5 56 32 base tpv 5 152 0 base fail 5 [ 3 5 4 6 ] base yv 5 3 4 5 6 base
yv 5 5 6 3 4 base tpv 5 152 128 base fail 5 [ 0 3 5 4 ] base yv 5 0 5 3 4 base yv 5 3 4 0 5 base fail 5 [ 1 4 6 3 5 ]
base yv 5 1 6 4 3 base yv 5 4 3 1 6 base yv 5 1 6 4 5 base yv 5 4 5 1 6 base yv 5 1 3 4 5 base yv 5 4 5 1 3 base yv 5
1 3 6 5 base yv 5 6 5 1 3 base yv 5 4 3 6 5 base yv 5 6 5 4 3 base fail 5 [ 0 3 5 1 4 ] base yv 5 0 5 3 1 base yv 5 3
1 0 5 base yv 5 0 5 3 4 base yv 5 3 4 0 5 base yv 5 0 1 3 4 base yv 5 3 4 0 1 base yv 5 0 1 5 4 base yv 5 5 4 0 1 base
yv 5 3 1 5 4 base yv 5 5 4 3 1 sf 0 5 0 0 [ 0 3 5 1 4 ] base fail 6 [ 0 3 5 4 ] base yv 6 0 5 3 4 base yv 6 3 4 0 5
base tpv 8 96 0 base fail 8 [ 3 5 4 6 ] base yv 8 3 4 5 6 base yv 8 5 6 3 4 base tpv 8 104 96 base tpv 9 34 0 base tpv
9 38 0 base tpv 9 38 4 base tpv 9 42 8 base gate F gate F gate T fv 1 0 4 T kv 1 9 17 F gate T ng fv 1 0 4 T ng kv 1 9
17 T tq 9 17 base gate F gate F gate F gate T fv 1 0 4 T kv 1 9 17 F gate T ng fv 1 0 4 T ng kv 1 9 17 T tq 9 17 F
gate F gate F gate T fv 1 0 4 T ng kv 1 9 17 F gate T kv 1 9 17 T ng fv 1 0 4 T tp 9 17 base tpv 9 50 16 base fail 9 [
0 4 1 6 ] base yv 9 0 1 4 6 base yv 9 4 6 0 1 base fail 9 [ 0 2 4 1 6 ] base yv 9 0 4 2 1 base yv 9 2 1 0 4 base yv 9
0 4 2 6 base yv 9 2 6 0 4 base yv 9 0 1 2 6 base yv 9 2 6 0 1 base yv 9 0 1 4 6 base yv 9 4 6 0 1 base yv 9 2 1 4 6
base yv 9 4 6 2 1 base fail 9 [ 0 3 5 4 ] base yv 9 0 5 3 4 base yv 9 3 4 0 5 base fail 9 [ 0 3 6 1 4 ] base yv 9 0 6
3 1 base yv 9 3 1 0 6 base yv 9 0 6 3 4 base yv 9 3 4 0 6 base yv 9 0 1 3 4 base yv 9 3 4 0 1 base yv 9 0 1 6 4 base
yv 9 6 4 0 1 base yv 9 3 1 6 4 base yv 9 6 4 3 1 base tpv 10 66 0 base fail 10 [ 0 3 6 4 ] base yv 10 0 6 3 4 base yv
10 3 4 0 6 base fail 10 [ 0 3 5 1 4 ] base yv 10 0 5 3 1 base yv 10 3 1 0 5 base yv 10 0 5 3 4 base yv 10 3 4 0 5 base
yv 10 0 1 3 4 base yv 10 3 4 0 1 base yv 10 0 1 5 4 base yv 10 5 4 0 1 base yv 10 3 1 5 4 base yv 10 5 4 3 1 base tpv
13 129 0 base fail 13 [ 0 2 5 4 ] base yv 13 0 5 2 4 base yv 13 2 4 0 5 base tpv 13 145 128 base fail 13 [ 0 2 4 6 ]
base yv 13 0 4 2 6 base yv 13 2 6 0 4 base fail 13 [ 3 5 4 6 ] base yv 13 3 4 5 6 base yv 13 5 6 3 4"

/-- Names, chunk 11. -/
noncomputable def namesONEH11 : List W := prefix_terms% W V "
base tpv 16 3 0 base fail 16 [ 0 2 5 1 6 ] base yv 16 0 5 2 1 base yv 16 2 1 0 5 base yv 16 0 5 2 6 base yv 16 2 6 0 5
base yv 16 0 1 2 6 base yv 16 2 6 0 1 base yv 16 0 1 5 6 base yv 16 5 6 0 1 base yv 16 2 1 5 6 base yv 16 5 6 2 1 base
tpv 16 3 2 base tpv 16 7 0 base tpv 16 7 2 base tpv 16 7 4 base tpv 16 19 16 base fail 16 [ 0 3 6 4 ] base yv 16 0 6 3
4 base yv 16 3 4 0 6 base fail 16 [ 0 2 4 6 1 5 3 ] base yv 16 0 4 2 6 base yv 16 2 6 0 4 base yv 16 0 4 2 1 base yv
16 2 1 0 4 base yv 16 0 4 2 5 base yv 16 2 5 0 4 base yv 16 0 4 2 3 base yv 16 2 3 0 4 base yv 16 0 6 2 1 base yv 16 2
1 0 6 base yv 16 0 6 2 5 base yv 16 2 5 0 6 base yv 16 0 6 2 3 base yv 16 2 3 0 6 base yv 16 0 1 2 5 base yv 16 2 5 0
1 base yv 16 0 1 2 3 base yv 16 2 3 0 1 base yv 16 0 5 2 3 base yv 16 2 3 0 5 base yv 16 0 6 4 1 base yv 16 4 1 0 6
base yv 16 0 6 4 5 base yv 16 4 5 0 6 base yv 16 0 6 4 3 base yv 16 4 3 0 6 base yv 16 0 1 4 5 base yv 16 4 5 0 1 base
yv 16 0 1 4 3 base yv 16 4 3 0 1 base yv 16 0 5 4 3 base yv 16 4 3 0 5 base yv 16 0 1 6 5 base yv 16 6 5 0 1 base yv
16 0 1 6 3 base yv 16 6 3 0 1 base yv 16 0 5 6 3 base yv 16 6 3 0 5 base yv 16 0 5 1 3 base yv 16 1 3 0 5 base yv 16 2
6 4 1 base yv 16 4 1 2 6 base yv 16 2 6 4 5 base yv 16 4 5 2 6 base yv 16 2 6 4 3 base yv 16 4 3 2 6 base yv 16 2 1 4
5 base yv 16 4 5 2 1 base yv 16 2 1 4 3 base yv 16 4 3 2 1 base yv 16 2 5 4 3 base yv 16 4 3 2 5 base yv 16 2 1 6 5
base yv 16 6 5 2 1 base yv 16 2 1 6 3 base yv 16 6 3 2 1 base yv 16 2 5 6 3 base yv 16 6 3 2 5 base yv 16 2 5 1 3 base
yv 16 1 3 2 5 base yv 16 4 1 6 5 base yv 16 6 5 4 1 base yv 16 4 1 6 3 base yv 16 6 3 4 1 base yv 16 4 5 6 3 base yv
16 6 3 4 5 base yv 16 4 5 1 3 base yv 16 1 3 4 5 base yv 16 6 5 1 3 base yv 16 1 3 6 5 base fail 16 [ 2 4 6 3 5 ] base
yv 16 2 6 4 3 base yv 16 4 3 2 6 base yv 16 2 6 4 5 base yv 16 4 5 2 6 base yv 16 2 3 4 5 base yv 16 4 5 2 3 base yv
16 2 3 6 5 base yv 16 6 5 2 3 base yv 16 4 3 6 5 base yv 16 6 5 4 3 base fail 16 [ 0 2 4 6 3 ] base yv 16 0 4 2 6 base
yv 16 2 6 0 4 base yv 16 0 4 2 3 base yv 16 2 3 0 4 base yv 16 0 6 2 3 base yv 16 2 3 0 6 base yv 16 0 6 4 3 base yv
16 4 3 0 6 base yv 16 2 6 4 3 base yv 16 4 3 2 6 base tpv 16 67 66 base tpv 16 67 64 base tpv 16 71 68 base tpv 16 71
66 base tpv 16 71 64 base fail 16 [ 0 3 5 1 4 ] base yv 16 0 5 3 1 base yv 16 3 1 0 5 base yv 16 0 5 3 4 base yv 16 3
4 0 5 base yv 16 0 1 3 4 base yv 16 3 4 0 1 base yv 16 0 1 5 4 base yv 16 5 4 0 1 base yv 16 3 1 5 4 base yv 16 5 4 3
1 base fail 16 [ 0 3 6 1 4 ] base yv 16 0 6 3 1 base yv 16 3 1 0 6 base yv 16 0 6 3 4 base yv 16 3 4 0 6 base yv 16 0
1 3 4 base yv 16 3 4 0 1 base yv 16 0 1 6 4 base yv 16 6 4 0 1 base yv 16 3 1 6 4 base yv 16 6 4 3 1 base fail 16 [ 1
4 2 5 ] base yv 16 1 2 4 5 base yv 16 4 5 1 2 base fail 16 [ 1 4 2 5 3 6 ] base yv 16 1 2 4 5 base yv 16 4 5 1 2 base
yv 16 1 2 4 3 base yv 16 4 3 1 2 base yv 16 1 2 4 6 base yv 16 4 6 1 2 base yv 16 1 5 4 3 base yv 16 4 3 1 5 base yv
16 1 5 4 6 base yv 16 4 6 1 5 base yv 16 1 3 4 6 base yv 16 4 6 1 3 base yv 16 1 5 2 3 base yv 16 2 3 1 5 base yv 16 1
5 2 6 base yv 16 2 6 1 5 base yv 16 1 3 2 6 base yv 16 2 6 1 3 base yv 16 1 3 5 6 base yv 16 5 6 1 3 base yv 16 4 5 2
3 base yv 16 2 3 4 5 base yv 16 4 5 2 6 base yv 16 2 6 4 5 base yv 16 4 3 2 6 base yv 16 2 6 4 3 base yv 16 4 3 5 6
base yv 16 5 6 4 3 base yv 16 2 3 5 6 base yv 16 5 6 2 3 base fail 16 [ 0 2 4 1 6 3 ] base yv 16 0 4 2 1 base yv 16 2
1 0 4 base yv 16 0 4 2 6 base yv 16 2 6 0 4 base yv 16 0 4 2 3 base yv 16 2 3 0 4 base yv 16 0 1 2 6 base yv 16 2 6 0
1 base yv 16 0 1 2 3 base yv 16 2 3 0 1 base yv 16 0 6 2 3 base yv 16 2 3 0 6 base yv 16 0 1 4 6 base yv 16 4 6 0 1
base yv 16 0 1 4 3 base yv 16 4 3 0 1 base yv 16 0 6 4 3 base yv 16 4 3 0 6 base yv 16 0 6 1 3 base yv 16 1 3 0 6 base
yv 16 2 1 4 6 base yv 16 4 6 2 1 base yv 16 2 1 4 3 base yv 16 4 3 2 1 base yv 16 2 6 4 3"

/-- Names, chunk 12. -/
noncomputable def namesONEH12 : List W := prefix_terms% W V "
base yv 16 4 3 2 6 base yv 16 2 6 1 3 base yv 16 1 3 2 6 base yv 16 4 6 1 3 base yv 16 1 3 4 6 base tpv 17 10 0 base
fail 17 [ 0 2 5 1 6 ] base yv 17 0 5 2 1 base yv 17 2 1 0 5 base yv 17 0 5 2 6 base yv 17 2 6 0 5 base yv 17 0 1 2 6
base yv 17 2 6 0 1 base yv 17 0 1 5 6 base yv 17 5 6 0 1 base yv 17 2 1 5 6 base yv 17 5 6 2 1 base tpv 17 14 4 base
fail 17 [ 0 4 1 6 ] base yv 17 0 1 4 6 base yv 17 4 6 0 1 base fail 17 [ 0 3 5 1 4 ] base yv 17 0 5 3 1 base yv 17 3 1
0 5 base yv 17 0 5 3 4 base yv 17 3 4 0 5 base yv 17 0 1 3 4 base yv 17 3 4 0 1 base yv 17 0 1 5 4 base yv 17 5 4 0 1
base yv 17 3 1 5 4 base yv 17 5 4 3 1 sf 0 17 0 0 [ 0 3 5 1 4 ] base tpv 18 160 0 base fail 18 [ 0 2 5 1 6 ] base yv
18 0 5 2 1 base yv 18 2 1 0 5 base yv 18 0 5 2 6 base yv 18 2 6 0 5 base yv 18 0 1 2 6 base yv 18 2 6 0 1 base yv 18 0
1 5 6 base yv 18 5 6 0 1 base yv 18 2 1 5 6 base yv 18 5 6 2 1 base fail 18 [ 0 2 4 1 6 ] base yv 18 0 4 2 1 base yv
18 2 1 0 4 base yv 18 0 4 2 6 base yv 18 2 6 0 4 base yv 18 0 1 2 6 base yv 18 2 6 0 1 base yv 18 0 1 4 6 base yv 18 4
6 0 1 base yv 18 2 1 4 6 base yv 18 4 6 2 1 sf 0 18 0 0 [ 0 2 4 1 6 ] base tpv 18 168 0 base tpv 18 168 160 base tpv
19 80 0 base fail 19 [ 0 2 5 1 6 ] base yv 19 0 5 2 1 base yv 19 2 1 0 5 base yv 19 0 5 2 6 base yv 19 2 6 0 5 base yv
19 0 1 2 6 base yv 19 2 6 0 1 base yv 19 0 1 5 6 base yv 19 5 6 0 1 base yv 19 2 1 5 6 base yv 19 5 6 2 1 base tpv 19
81 80 base fail 19 [ 0 3 5 1 4 ] base yv 19 0 5 3 1 base yv 19 3 1 0 5 base yv 19 0 5 3 4 base yv 19 3 4 0 5 base yv
19 0 1 3 4 base yv 19 3 4 0 1 base yv 19 0 1 5 4 base yv 19 5 4 0 1 base yv 19 3 1 5 4 base yv 19 5 4 3 1 sf 0 20 0 0
[ 0 3 6 1 4 ] base tpv 21 17 0 base tpv 21 17 16 base tpv 21 81 80 base fail 21 [ 0 3 5 1 4 ] base yv 21 0 5 3 1 base
yv 21 3 1 0 5 base yv 21 0 5 3 4 base yv 21 3 4 0 5 base yv 21 0 1 3 4 base yv 21 3 4 0 1 base yv 21 0 1 5 4 base yv
21 5 4 0 1 base yv 21 3 1 5 4 base yv 21 5 4 3 1 base fail 21 [ 0 3 5 4 ] base yv 21 0 5 3 4 base yv 21 3 4 0 5 base
fail 21 [ 0 2 5 1 6 ] base yv 21 0 5 2 1 base yv 21 2 1 0 5 base yv 21 0 5 2 6 base yv 21 2 6 0 5 base yv 21 0 1 2 6
base yv 21 2 6 0 1 base yv 21 0 1 5 6 base yv 21 5 6 0 1 base yv 21 2 1 5 6 base yv 21 5 6 2 1 base tpv 22 33 0 base
tpv 22 33 32 base fail 22 [ 1 5 3 6 ] base yv 22 1 3 5 6 base yv 22 5 6 1 3 base tpv 22 49 48 base tpv 22 97 96 base
fail 22 [ 3 5 4 6 ] base yv 22 3 4 5 6 base yv 22 5 6 3 4 base fail 22 [ 0 3 5 4 ] base yv 22 0 5 3 4 base yv 22 3 4 0
5 base tpv 25 18 0 base tpv 25 18 16 base tpv 25 19 18 base tpv 25 19 16 base tpv 25 22 20 base tpv 25 50 16 base tpv
25 50 32 base fail 25 [ 3 5 4 6 ] base yv 25 3 4 5 6 base yv 25 5 6 3 4 base fail 25 [ 1 5 4 6 ] base yv 25 1 4 5 6
base yv 25 5 6 1 4 base tpv 25 146 144 base tpv 25 146 128 base fail 25 [ 0 2 5 3 6 ] base yv 25 0 5 2 3 base yv 25 2
3 0 5 base yv 25 0 5 2 6 base yv 25 2 6 0 5 base yv 25 0 3 2 6 base yv 25 2 6 0 3 base yv 25 0 3 5 6 base yv 25 5 6 0
3 base yv 25 2 3 5 6 base yv 25 5 6 2 3 base fail 25 [ 0 2 5 1 6 ] base yv 25 0 5 2 1 base yv 25 2 1 0 5 base yv 25 0
5 2 6 base yv 25 2 6 0 5 base yv 25 0 1 2 6 base yv 25 2 6 0 1 base yv 25 0 1 5 6 base yv 25 5 6 0 1 base yv 25 2 1 5
6 base yv 25 5 6 2 1 base fail 25 [ 1 5 2 4 6 ] base yv 25 1 2 5 4 base yv 25 5 4 1 2 base yv 25 1 2 5 6 base yv 25 5
6 1 2 base yv 25 1 4 5 6 base yv 25 5 6 1 4 base yv 25 1 4 2 6 base yv 25 2 6 1 4 base yv 25 5 4 2 6 base yv 25 2 6 5
4 base tpv 26 130 0 base tpv 26 130 128 base tpv 26 134 0 base tpv 26 134 132 base fail 26 [ 0 2 5 3 ] base yv 26 0 5
2 3 base yv 26 2 3 0 5 base fail 26 [ 0 3 5 4 ] base yv 26 0 5 3 4 base yv 26 3 4 0 5 base tpv 27 12 8 base fail 27 [
0 2 5 1 6 ] base yv 27 0 5 2 1 base yv 27 2 1 0 5 base yv 27 0 5 2 6 base yv 27 2 6 0 5 base yv 27 0 1 2 6 base yv 27
2 6 0 1 base yv 27 0 1 5 6 base yv 27 5 6 0 1 base yv 27 2 1 5 6 base yv 27 5 6 2 1 base tpv 27 44 8 base fail 27 [ 0
3 5 1 4 ] base yv 27 0 5 3 1 base yv 27 3 1 0 5 base yv 27 0 5 3 4"

/-- Names, chunk 13. -/
noncomputable def namesONEH13 : List W := prefix_terms% W V "
base yv 27 3 4 0 5 base yv 27 0 1 3 4 base yv 27 3 4 0 1 base yv 27 0 1 5 4 base yv 27 5 4 0 1 base yv 27 3 1 5 4 base
yv 27 5 4 3 1 base tpv 28 36 0 base tpv 28 36 32 base fail 28 [ 0 3 5 4 ] base yv 28 0 5 3 4 base yv 28 3 4 0 5 base
fail 28 [ 0 4 1 6 ] base yv 28 0 1 4 6 base yv 28 4 6 0 1 base tpv 30 40 32 base fail 30 [ 3 5 4 6 ] base yv 30 3 4 5
6 base yv 30 5 6 3 4 base tpv 31 72 0 base tpv 31 76 72 base fail 31 [ 0 2 4 6 ] base yv 31 0 4 2 6 base yv 31 2 6 0 4
base tpv 33 48 0 base tpv 33 48 32 base tpv 33 49 48 base fail 33 [ 0 3 5 4 ] base yv 33 0 5 3 4 base yv 33 3 4 0 5
base tpv 33 56 32 base fail 33 [ 3 5 4 6 ] base yv 33 3 4 5 6 base yv 33 5 6 3 4 base tpv 34 144 0 base tpv 34 144 128
base tpv 34 145 16 base fail 34 [ 0 3 5 4 ] base yv 34 0 5 3 4 base yv 34 3 4 0 5 base tpv 34 152 128 base fail 34 [ 3
5 4 6 ] base yv 34 3 4 5 6 base yv 34 5 6 3 4 base tpv 35 192 128 base tpv 35 193 64 base fail 35 [ 3 5 4 6 ] base yv
35 3 4 5 6 base yv 35 5 6 3 4 base kv 0 1 3 base kv 0 1 12 base ng kv 0 2 5 base ng kv 0 2 17 base ng kv 0 3 5 base kv
0 3 12 base ng kv 0 3 17 base ng kv 0 4 13 base kv 0 5 12 base ng kv 0 5 15 base kv 0 5 16 base ng kv 0 5 17 base ng
kv 0 5 19 base ng kv 0 8 13 base kv 0 12 14 base kv 0 12 19 base kv 0 13 18 base ng kv 0 13 19 base kv 0 14 19 base ng
kv 0 15 17 base kv 0 15 19 base kv 0 16 19 base ng kv 0 16 19 base kv 0 17 19 base ng kv 0 17 19 base ng kv 0 18 19
base kv 1 0 3 base ng kv 1 0 3 base ng kv 1 0 8 base kv 1 1 9 base kv 1 2 3 base ng kv 1 2 3 base kv 1 2 8 base ng kv
1 2 8 base ng kv 1 2 10 base kv 1 2 15 base kv 1 2 16 base ng kv 1 2 17 base ng kv 1 2 19 base kv 1 3 8 base ng kv 1 3
8 base kv 1 3 9 base ng kv 1 3 10 base ng kv 1 3 15 base kv 1 3 16 base ng kv 1 3 17 base kv 1 4 9 base kv 1 5 8 base
ng kv 1 5 8 base ng kv 1 5 17 base kv 1 5 18 base ng kv 1 5 19 base ng kv 1 5 20 base ng kv 1 6 9 base kv 1 7 8 base
ng kv 1 7 9 base kv 1 8 9 base ng kv 1 8 10 base kv 1 8 15 base kv 1 8 16 base ng kv 1 8 17 base ng kv 1 8 19 base ng
kv 1 9 13 base kv 1 9 18 base kv 2 12 14 base ng kv 2 12 16 base kv 2 12 19 base kv 3 0 2 base kv 3 0 13 base kv 3 1 2
base ng kv 3 1 2 base ng kv 3 1 5 base kv 3 1 8 base ng kv 3 1 10 base ng kv 3 1 17 base kv 3 1 18 base kv 3 1 19 base
ng kv 3 1 19 base ng kv 3 2 5 base kv 3 2 6 base kv 3 2 9 base kv 3 2 13 base ng kv 3 2 13 base ng kv 3 2 14 base ng
kv 3 2 17 base kv 3 2 18 base kv 3 3 5 base kv 3 3 12 base ng kv 3 3 12 base kv 3 3 13 base ng kv 3 5 12 base kv 3 5
13 base kv 3 5 16 base kv 3 5 18 base kv 3 5 19 base kv 3 8 12 base kv 3 8 17 base kv 3 10 13 base kv 3 10 17 base kv
3 12 13 base ng kv 3 12 15 base kv 3 12 17 base kv 3 12 18 base ng kv 3 13 17 base kv 3 13 18 base kv 3 15 16 base kv
3 15 17 base kv 3 15 18 base kv 3 15 19 base ng kv 3 16 17 base kv 3 16 18 base ng kv 3 16 18 base kv 3 16 19 base kv
3 17 18 base ng kv 3 17 18 base kv 3 17 19 base ng kv 3 17 20 base kv 3 18 19 base ng kv 3 18 19 base ng kv 4 5 13
base kv 4 5 16 base ng kv 4 5 16 base kv 4 13 16 base kv 5 0 1 base ng kv 5 1 3 base ng kv 5 1 5 base kv 5 1 18 base
kv 6 10 12 base ng kv 6 12 17 base ng kv 7 0 1 base ng kv 7 0 5 base kv 7 1 3 base kv 7 1 5 base ng kv 7 1 18 base ng
kv 7 5 9 base kv 7 5 10 base ng kv 7 5 10 base kv 7 5 14 base kv 7 8 10 base ng kv 7 8 17 base ng kv 7 9 10 base kv 7
10 13 base kv 7 10 14 base kv 7 10 17 base kv 7 10 19 base gate T tp 1 2 T tq 1 3 base gate T tp 1 3 T tq 1 2 base
gate F gate T tp 1 2 T tq 1 3 F gate T tp 1 3 T tq 1 2 base gate T tp 1 2 T tq 1 12 base gate T tp 1 12 T tq 1 2 base
gate F gate T tp 1 2 T tq 1 12 F gate T tp 1 12 T tq 1 2"

/-- Names, chunk 14. -/
noncomputable def namesONEH14 : List W := prefix_terms% W V "
base gate T tp 1 2 T tp 2 5 base gate F gate T tp 1 2 T tp 2 5 F gate T tq 1 2 T tq 2 5 base gate T tp 2 17 T tq 1 2
base gate T tp 1 2 T tq 2 17 base gate F gate T tp 1 2 T tq 2 17 F gate T tp 2 17 T tq 1 2 base gate T tq 1 5 T tq 2 8
base gate T tp 1 5 T tp 2 8 base gate F gate T tp 1 5 T tp 2 8 F gate T tq 1 5 T tq 2 8 base gate T tq 1 5 T tq 2 17
base gate T tp 1 5 T tp 2 17 base gate F gate T tp 1 5 T tp 2 17 F gate T tq 1 5 T tq 2 17 base gate T tp 2 17 T tq 1
5 base gate T tp 1 5 T tq 2 17 base gate F gate T tp 1 5 T tq 2 17 F gate T tp 2 17 T tq 1 5 base gate T tq 1 17 T tq
2 5 base gate T tp 1 17 T tp 2 5 base gate F gate T tp 1 17 T tp 2 5 F gate T tq 1 17 T tq 2 5 base gate T tp 2 5 T tq
1 17 base gate F gate T tp 1 17 T tq 2 5 F gate T tp 2 5 T tq 1 17 base gate T tp 2 18 T tq 1 5 base gate T tp 1 5 T
tq 2 18 base gate F gate T tp 1 5 T tq 2 18 F gate T tp 2 18 T tq 1 5 base gate F tp 2 16 F tq 2 16 base gate T tp 2 9
T tp 3 16 base gate F gate T tp 2 9 T tp 3 16 F gate T tq 2 9 T tq 3 16 base gate T tp 2 17 T tp 3 16 base gate F gate
T tp 2 17 T tp 3 16 F gate T tq 2 17 T tq 3 16 base gate T tq 2 5 T tq 12 16 base gate T tp 2 5 T tp 12 16 base gate F
gate T tp 2 5 T tp 12 16 F gate T tq 2 5 T tq 12 16 base gate T tp 5 16 T tq 2 12 base gate T tp 2 12 T tq 5 16 base
gate F gate T tp 2 12 T tq 5 16 F gate T tp 5 16 T tq 2 12 base gate T tq 2 5 T tq 16 17 base gate T tp 2 5 T tp 16 17
base gate F gate T tp 2 5 T tp 16 17 F gate T tq 2 5 T tq 16 17 base gate T tp 2 5 T tq 16 19 base gate F gate T tp 2
5 T tq 16 19 F gate T tp 16 19 T tq 2 5 base gate T tp 5 16 T tq 2 19 base gate T tp 2 19 T tq 5 16 base gate F gate T
tp 2 19 T tq 5 16 F gate T tp 5 16 T tq 2 19 base gate T tq 2 17 T tq 10 16 base gate T tp 2 17 T tp 10 16 base gate F
gate T tp 2 17 T tp 10 16 F gate T tq 2 17 T tq 10 16 base gate T tq 2 15 T tq 16 17 base gate T tp 2 15 T tp 16 17
base gate F gate T tp 2 15 T tp 16 17 F gate T tq 2 15 T tq 16 17 base gate T tp 2 17 T tp 15 16 base gate F gate T tp
2 17 T tp 15 16 F gate T tq 2 17 T tq 15 16 base gate T tq 2 16 T tq 16 17 base gate T tp 2 16 T tp 16 17 base gate F
gate T tp 2 16 T tp 16 17 F gate T tq 2 16 T tq 16 17 base gate T tq 2 16 T tq 16 19 base gate T tp 2 16 T tp 16 19
base gate F gate T tp 2 16 T tp 16 19 F gate T tq 2 16 T tq 16 19 base gate T tp 2 17 T tq 16 19 base gate F gate T tp
2 17 T tq 16 19 F gate T tp 16 19 T tq 2 17 base gate T tp 16 17 T tq 2 19 base gate T tp 2 19 T tq 16 17 base gate F
gate T tp 2 19 T tq 16 17 F gate T tp 16 17 T tq 2 19 base gate T tp 4 13 T tp 4 16 base gate F gate T tp 4 13 T tp 4
16 F gate T tq 4 13 T tq 4 16 base gate T tq 4 8 T tq 13 16 base gate T tp 4 8 T tp 13 16 base gate F gate T tp 4 8 T
tp 13 16 F gate T tq 4 8 T tq 13 16 base gate T tq 4 7 T tq 9 16 base gate T tp 4 7 T tp 9 16 base gate F gate T tp 4
7 T tp 9 16 F gate T tq 4 7 T tq 9 16 base gate T tp 4 13 T tp 8 16 base gate F gate T tp 4 13 T tp 8 16 F gate T tq 4
13 T tq 8 16 base gate T tp 4 18 T tq 16 19 base gate F gate T tp 4 18 T tq 16 19 F gate T tp 16 19 T tq 4 18 base
gate T tp 16 18 T tq 4 19 base gate T tp 4 19 T tq 16 18 base gate F gate T tp 4 19 T tq 16 18 F gate T tp 16 18 T tq
4 19 base gate T tq 3 13 T tq 5 16 base gate T tp 3 13 T tp 5 16 base gate F gate T tp 3 13 T tp 5 16 F gate T tq 3 13
T tq 5 16 base gate T tp 3 16 T tq 5 13 base gate T tp 5 13 T tq 3 16 base gate F gate T tp 3 16 T tq 5 13 F gate T tp
5 13 T tq 3 16 base gate T tq 5 16 T tq 13 16 base gate T tp 5 16 T tp 13 16 base gate F gate T tp 5 16 T tp 13 16 F
gate T tq 5 16 T tq 13 16 base gate T tq 7 13 T tq 9 16 base gate T tp 7 13 T tp 9 16 base gate F gate T tp 7 13 T tp
9 16 F gate T tq 7 13 T tq 9 16 base gate F tp 13 16 F tq 13 16 base gate T tp 13 16 T tq 13 18 base gate T tp 13 18 T
tq 13 16 base gate F gate T tp 13 16 T tq 13 18 F gate T tp 13 18 T tq 13 16 base gate T ng kv 0 18 19 T tp 13 22 base
gate F gate T kv 0 18 19 T tq 13 22 F gate T ng kv 0 18 19 T tp 13 22 base gate T kv 0 13 19 T tq 18 22 base gate T ng
kv 0 13 19 T tp 18 22 base gate F gate T kv 0 13 19 T tq 18 22 F gate T ng kv 0 13 19 T tp 18 22 base gate T ng kv 0
13 18 T tq 19 22 base gate T kv 0 13 18 T tp 19 22 base gate F gate T kv 0 13 18 T tp 19 22 F gate T ng kv 0 13 18 T
tq 19 22 ka 0 3 3 T ka 0 5 1 T ka 0 5 1 F z0 0 13 ka 0 13 1 F z0 0 17 z0 0 19 base gate T tp 9 16 T tq 6 7 base gate T
tp 6 7 T tq 9 16 base gate F gate T tp 6 7 T tq 9 16 F gate T tp 9 16 T tq 6 7 base gate T tp 7 9 T tq 7 16 base gate
F gate T tp 7 9 T tq 7 16 F gate T tp 7 16 T tq 7 9 base gate T tq 3 7 T tq 8 10 base gate T tp 3 7 T tp 8 10 base
gate F gate T tp 3 7 T tp 8 10 F gate T tq 3 7 T tq 8 10 base gate T tq 3 10 T tq 7 8 base gate F gate T tp 3 10 T tp
7 8 F gate T tq 3 10 T tq 7 8 base gate T tp 4 16 T tp 7 9 base gate F gate T tp 4 16 T tp 7 9 F gate T tq 4 16 T tq 7
9 base gate T tq 5 7 T tq 8 16 base gate T tp 5 7 T tp 8 16 base gate F gate T tp 5 7 T tp 8 16 F gate T tq 5 7 T tq 8
16 base gate T tp 8 16 T tq 5 7 base gate T tp 5 7 T tq 8 16 base gate F gate T tp 5 7 T tq 8 16 F gate T tp 8 16 T tq
5 7 base gate T tq 5 16 T tq 7 8 base gate T tp 5 16 T tp 7 8 base gate F gate T tp 5 16 T tp 7 8 F gate T tq 5 16 T
tq 7 8 base gate T tp 5 16 T tq 7 8 base gate T tp 7 8 T tq 5 16 base gate F gate T tp 5 16 T tq 7 8 F gate T tp 7 8 T
tq 5 16 base gate T tp 16 18 T tq 5 7 base gate T tp 5 7 T tq 16 18 base gate F gate T tp 5 7 T tq 16 18 F gate T tp
16 18 T tq 5 7 base gate T tq 5 16 T tq 7 18 base gate T tp 5 16 T tp 7 18 base gate F gate T tp 5 16 T tp 7 18 F gate
T tq 5 16 T tq 7 18 base gate T tp 7 9 T tq 6 16 base gate F gate T tp 6 16 T tq 7 9 F gate T tp 7 9 T tq 6 16 base
gate T tp 8 16 T tq 7 17 base gate T tp 7 17 T tq 8 16 base gate F gate T tp 7 17 T tq 8 16 F gate T tp 8 16 T tq 7 17
base gate T tp 7 9 T tp 13 16 base gate F gate T tp 7 9 T tp 13 16 F gate T tq 7 9 T tq 13 16 base gate T tp 8 17 T tq
3 7 base gate T tp 3 7 T tq 8 17 base gate F gate T tp 3 7 T tq 8 17 F gate T tp 8 17 T tq 3 7 base gate T tp 3 17 T
tq 7 8 base gate F gate T tp 3 17 T tq 7 8 F gate T tp 7 8 T tq 3 17 base gate T tp 8 17 T tq 7 16 base gate F gate T
tp 7 16 T tq 8 17 F gate T tp 8 17 T tq 7 16 base gate T tp 3 10 T tq 9 10 base gate T tp 9 10 T tq 3 10 base gate F
gate T tp 3 10 T tq 9 10 F gate T tp 9 10 T tq 3 10 base gate T tp 8 10 T tq 9 10 base gate T tp 9 10 T tq 8 10 base
gate F gate T tp 8 10 T tq 9 10 F gate T tp 9 10 T tq 8 10 base gate T tp 10 18 T tq 9 12 base gate T tp 9 12 T tq 10
18 base gate F gate T tp 9 12 T tq 10 18 F gate T tp 10 18 T tq 9 12 base gate T tp 9 18 T tq 10 12 base gate F gate T
tp 9 18 T tq 10 12 F gate T tp 10 12 T tq 9 18 base gate T tq 1 9 T tq 9 16 base gate T tp 1 9 T tp 9 16 base gate F
gate T tp 1 9 T tp 9 16 F gate T tq 1 9 T tq 9 16 base gate T tq 2 16 T tq 3 9 base gate T tp 2 16 T tp 3 9 base gate
F gate T tp 2 16 T tp 3 9 F gate T tq 2 16 T tq 3 9 base gate T tp 9 16 T tq 3 9 base gate F gate T tp 3 9 T tq 9 16 F
gate T tp 9 16 T tq 3 9 base gate T tp 3 16 T tp 9 16 base gate F gate T tp 3 16 T tp 9 16 F gate T tq 3 16 T tq 9 16
base gate T tp 3 16 T tq 9 16 base gate T tp 9 16 T tq 3 16 base gate F gate T tp 3 16 T tq 9 16 F gate T tp 9 16 T tq
3 16 base gate T tq 5 9 T tq 16 20 base gate F gate T tp 5 9 T tp 16 20 F gate T tq 5 9 T tq 16 20 base gate T tq 5 16
T tq 9 20 base gate T tp 5 16 T tp 9 20 base gate F gate T tp 5 16 T tp 9 20 F gate T tq 5 16 T tq 9 20 base gate T tp
8 16 T tq 9 16 base gate T tp 9 16 T tq 8 16 base gate F gate T tp 8 16 T tq 9 16 F gate T tp 9 16 T tq 8 16 base gate
F tp 9 16 F tq 9 16 base gate T tp 9 16 T tp 9 18 base gate F gate T tp 9 16 T tp 9 18 F gate T tq 9 16 T tq 9 18 base
gate T tq 2 10 T tq 10 17 base gate T tp 2 10 T tp 10 17 base gate F gate T tp 2 10 T tp 10 17 F gate T tq 2 10 T tq
10 17 base gate T tp 5 17 T tp 10 17 base gate F gate T tp 5 17 T tp 10 17 F gate T tq 5 17 T tq 10 17 base gate T tq
8 10 T tq 10 17 base gate T tp 8 10 T tp 10 17 base gate F gate T tp 8 10 T tp 10 17 F gate T tq 8 10 T tq 10 17 base
gate T tq 8 17 T tq 10 12 base gate T tp 8 17 T tp 10 12 base gate F gate T tp 8 17 T tp 10 12 F gate T tq 8 17 T tq
10 12 base gate T tp 17 18 T tq 10 12 base gate T tp 10 12 T tq 17 18 base gate F gate T tp 10 12 T tq 17 18 F gate T
tp 17 18 T tq 10 12 base gate T tq 10 18 T tq 12 17"

/-- Names, chunk 15. -/
noncomputable def namesONEH15 : List W := prefix_terms% W V "
base gate T tp 10 18 T tp 12 17 base gate F gate T tp 10 18 T tp 12 17 F gate T tq 10 18 T tq 12 17 base gate T tp 3
17 T tq 0 16 base gate T tp 0 16 T tq 3 17 base gate F gate T tp 0 16 T tq 3 17 F gate T tp 3 17 T tq 0 16 base gate T
tp 3 16 T tq 0 17 base gate F gate T tp 0 17 T tq 3 16 F gate T tp 3 16 T tq 0 17 base gate T tq 2 16 T tq 3 17 base
gate T tp 2 16 T tp 3 17 base gate F gate T tp 2 16 T tp 3 17 F gate T tq 2 16 T tq 3 17 base gate T tp 2 16 T tp 5 17
base gate F gate T tp 2 16 T tp 5 17 F gate T tq 2 16 T tq 5 17 base gate T tp 2 16 T tp 10 17 base gate F gate T tp 2
16 T tp 10 17 F gate T tq 2 16 T tq 10 17 base gate T tp 3 16 T tq 16 17 base gate F gate T tp 3 16 T tq 16 17 F gate
T tp 16 17 T tq 3 16 base gate T tq 3 17 T tq 16 17 base gate T tp 3 17 T tp 16 17 base gate F gate T tp 3 17 T tp 16
17 F gate T tq 3 17 T tq 16 17 base gate T tp 15 17 T tq 5 16 base gate T tp 5 16 T tq 15 17 base gate F gate T tp 5
16 T tq 15 17 F gate T tp 15 17 T tq 5 16 base gate T tp 17 18 T tq 5 16 base gate T tp 5 16 T tq 17 18 base gate F
gate T tp 5 16 T tq 17 18 F gate T tp 17 18 T tq 5 16 base gate T tp 8 17 T tq 16 17 base gate T tp 16 17 T tq 8 17
base gate F gate T tp 8 17 T tq 16 17 F gate T tp 16 17 T tq 8 17 base gate T tp 3 16 T tp 8 20 base gate F gate T tp
3 16 T tp 8 20 F gate T tq 3 16 T tq 8 20 base gate T tq 3 20 T tq 8 16 base gate T tp 3 20 T tp 8 16 base gate F gate
T tp 3 20 T tp 8 16 F gate T tq 3 20 T tq 8 16 z0 1 2 ka 1 2 0 T ka 1 2 2 T ka 1 2 6 F z0 1 3 ka 1 3 2 T ka 1 3 2 F z0
1 8 z0 1 9 ka 1 9 0 F ka 1 19 3 F base gate T tp 1 8 T tq 3 18 base gate F gate T tp 1 8 T tq 3 18 F gate T tp 3 18 T
tq 1 8 base gate T tp 3 8 T tq 1 18 base gate T tp 1 18 T tq 3 8 base gate F gate T tp 1 18 T tq 3 8 F gate T tp 3 8 T
tq 1 18 base gate T tp 1 12 T tq 3 18 base gate F gate T tp 1 12 T tq 3 18 F gate T tp 3 18 T tq 1 12 base gate T tp 3
12 T tq 1 18 base gate T tp 1 18 T tq 3 12 base gate F gate T tp 1 18 T tq 3 12 F gate T tp 3 12 T tq 1 18 base gate T
tp 0 12 T tq 1 18 base gate T tp 1 18 T tq 0 12 base gate F gate T tp 0 12 T tq 1 18 F gate T tp 1 18 T tq 0 12 base
gate T tp 5 12 T tq 1 18 base gate T tp 1 18 T tq 5 12 base gate F gate T tp 1 18 T tq 5 12 F gate T tp 5 12 T tq 1 18
base gate T tq 1 12 T tq 12 19 base gate F gate T tp 1 12 T tp 12 19 F gate T tq 1 12 T tq 12 19 base gate T tq 3 12 T
tq 12 16 base gate T tp 3 12 T tp 12 16 base gate F gate T tp 3 12 T tp 12 16 F gate T tq 3 12 T tq 12 16 z0 2 12 base
gate T tp 5 8 T tq 1 2 base gate T tp 1 2 T tq 5 8 base gate F gate T tp 1 2 T tq 5 8 F gate T tp 5 8 T tq 1 2 base
gate T tp 1 2 T tp 5 17 base gate F gate T tp 1 2 T tp 5 17 F gate T tq 1 2 T tq 5 17 base gate T tp 1 2 T tq 5 18
base gate F gate T tp 1 2 T tq 5 18 F gate T tp 5 18 T tq 1 2 base gate F tp 2 5 F tq 2 5 base gate T tp 2 5 T tq 2 9
base gate T tp 2 9 T tq 2 5 base gate F gate T tp 2 5 T tq 2 9 F gate T tp 2 9 T tq 2 5 base gate T tq 2 5 T tq 2 13
base gate T tp 2 5 T tp 2 13 base gate F gate T tp 2 5 T tp 2 13 F gate T tq 2 5 T tq 2 13 base gate T tp 2 5 T tq 2
13 base gate T tp 2 13 T tq 2 5 base gate F gate T tp 2 5 T tq 2 13 F gate T tp 2 13 T tq 2 5 base gate T tq 2 5 T tq
2 17 base gate T tp 2 5 T tp 2 17 base gate F gate T tp 2 5 T tp 2 17 F gate T tq 2 5 T tq 2 17 base gate T tp 2 5 T
tq 2 18 base gate T tp 2 18 T tq 2 5 base gate F gate T tp 2 5 T tq 2 18 F gate T tp 2 18 T tq 2 5 base gate T tp 3 5
T tq 2 5 base gate T tp 2 5 T tq 3 5 base gate F gate T tp 2 5 T tq 3 5 F gate T tp 3 5 T tq 2 5 base gate T tq 2 3 T
tq 5 13 base gate T tp 2 3 T tp 5 13 base gate F gate T tp 2 3 T tp 5 13 F gate T tq 2 3 T tq 5 13 base gate T tp 2 13
T tp 3 5 base gate F gate T tp 2 13 T tp 3 5 F gate T tq 2 13 T tq 3 5 base gate T tq 2 5 T tq 5 13 base gate T tp 2 5
T tp 5 13 base gate F gate T tp 2 5 T tp 5 13 F gate T tq 2 5 T tq 5 13 base gate T tp 5 17 T tq 2 5 base gate T tp 2
5 T tq 5 17 base gate F gate T tp 2 5 T tq 5 17 F gate T tp 5 17 T tq 2 5 base gate T tq 2 5 T tq 5 18 base gate T tp
2 5 T tp 5 18 base gate F gate T tp 2 5 T tp 5 18 F gate T tq 2 5 T tq 5 18 base gate T tq 2 5 T tq 5 19 base gate T
tp 2 5 T tp 5 19 base gate F gate T tp 2 5 T tp 5 19 F gate T tq 2 5 T tq 5 19 base gate T tq 2 8 T tq 5 12 base gate
T tp 2 8 T tp 5 12 base gate F gate T tp 2 8 T tp 5 12 F gate T tq 2 8 T tq 5 12 base gate T tq 2 12 T tq 5 8 base
gate F gate T tp 2 12 T tp 5 8 F gate T tq 2 12 T tq 5 8 base gate T tq 2 12 T tq 5 13 base gate T tp 2 12 T tp 5 13
base gate F gate T tp 2 12 T tp 5 13 F gate T tq 2 12 T tq 5 13 base gate T tp 2 13 T tp 5 12 base gate F gate T tp 2
13 T tp 5 12 F gate T tq 2 13 T tq 5 12 base gate T tq 2 12 T tq 5 15 base gate F gate T tp 2 12 T tp 5 15 F gate T tq
2 12 T tq 5 15 base gate T tq 2 15 T tq 5 12 base gate T tp 2 15 T tp 5 12 base gate F gate T tp 2 15 T tp 5 12 F gate
T tq 2 15 T tq 5 12 base gate T tp 5 18 T tq 2 12 base gate F gate T tp 2 12 T tq 5 18 F gate T tp 5 18 T tq 2 12 base
gate T tp 5 12 T tq 2 18 base gate T tp 2 18 T tq 5 12 base gate F gate T tp 2 18 T tq 5 12 F gate T tp 5 12 T tq 2 18
base gate T tp 2 13 T tp 5 17 base gate F gate T tp 2 13 T tp 5 17 F gate T tq 2 13 T tq 5 17 base gate T tq 2 17 T tq
5 13 base gate T tp 2 17 T tp 5 13 base gate F gate T tp 2 17 T tp 5 13 F gate T tq 2 17 T tq 5 13 base gate T tq 2 13
T tq 5 18 base gate T tp 2 13 T tp 5 18 base gate F gate T tp 2 13 T tp 5 18 F gate T tq 2 13 T tq 5 18 base gate T tp
2 18 T tp 5 13 base gate F gate T tp 2 18 T tp 5 13 F gate T tq 2 18 T tq 5 13 base gate T tp 5 19 T tq 2 18 base gate
T tp 2 18 T tq 5 19 base gate F gate T tp 2 18 T tq 5 19 F gate T tp 5 19 T tq 2 18 base gate T tq 2 19 T tq 5 18 base
gate T tp 2 19 T tp 5 18 base gate F gate T tp 2 19 T tp 5 18 F gate T tq 2 19 T tq 5 18 base gate T tq 0 2 T tq 2 17
base gate T tp 0 2 T tp 2 17 base gate F gate T tp 0 2 T tp 2 17 F gate T tq 0 2 T tq 2 17 base gate T tp 2 17 T tq 2
6 base gate T tp 2 6 T tq 2 17 base gate F gate T tp 2 6 T tq 2 17 F gate T tp 2 17 T tq 2 6 base gate T tp 2 17 T tq
2 13 base gate T tp 2 13 T tq 2 17 base gate F gate T tp 2 13 T tq 2 17 F gate T tp 2 17 T tq 2 13 base gate F tp 2 17
F tq 2 17 base gate T tp 5 17 T tq 2 17 base gate F gate T tp 2 17 T tq 5 17 F gate T tp 5 17 T tq 2 17 base gate T tp
15 17 T tq 2 17 base gate T tp 2 17 T tq 15 17 base gate F gate T tp 2 17 T tq 15 17 F gate T tp 15 17 T tq 2 17 base
gate T tq 3 5 T tq 5 17 base gate T tp 3 5 T tp 5 17 base gate F gate T tp 3 5 T tp 5 17 F gate T tq 3 5 T tq 5 17
base gate T tq 5 12 T tq 5 17 base gate T tp 5 12 T tp 5 17 base gate F gate T tp 5 12 T tp 5 17 F gate T tq 5 12 T tq
5 17 base gate T tp 5 13 T tp 5 17 base gate F gate T tp 5 13 T tp 5 17 F gate T tq 5 13 T tq 5 17 base gate T tp 8 17
T tq 5 17 base gate T tp 5 17 T tq 8 17 base gate F gate T tp 5 17 T tq 8 17 F gate T tp 8 17 T tq 5 17 base gate T tp
5 17 T tp 12 17 base gate F gate T tp 5 17 T tp 12 17 F gate T tq 5 17 T tq 12 17 base gate T tp 5 15 T tq 16 17 base
gate F gate T tp 5 15 T tq 16 17 F gate T tp 16 17 T tq 5 15 base gate T tq 5 18 T tq 16 17 base gate T tp 5 18 T tp
16 17 base gate F gate T tp 5 18 T tp 16 17 F gate T tq 5 18 T tq 16 17 base gate T tp 5 18 T tq 16 17 base gate F
gate T tp 5 18 T tq 16 17 F gate T tp 16 17 T tq 5 18 base gate T tq 5 17 T tq 17 18 base gate T tp 5 17 T tp 17 18
base gate F gate T tp 5 17 T tp 17 18 F gate T tq 5 17 T tq 17 18 base gate T tq 5 18 T tq 17 19 base gate F gate T tp
5 18 T tp 17 19 F gate T tq 5 18 T tq 17 19 base gate T tq 5 19 T tq 17 18 base gate T tp 5 19 T tp 17 18 base gate F
gate T tp 5 19 T tp 17 18 F gate T tq 5 19 T tq 17 18 base gate T kv 3 17 18 T tp 15 27 base gate F gate T kv 3 17 18
T tp 15 27 F gate T ng kv 3 17 18 T tq 15 27 base gate T kv 3 15 18 T tp 17 27 base gate T ng kv 3 15 18 T tq 17 27
base gate F gate T kv 3 15 18 T tp 17 27 F gate T ng kv 3 15 18 T tq 17 27 base gate T ng kv 3 15 17 T tp 18 27 base
gate T kv 3 15 17 T tq 18 27 base gate F gate T kv 3 15 17 T tq 18 27 F gate T ng kv 3 15 17 T tp 18 27 base gate T kv
3 17 18 T tq 16 30 base gate T ng kv 3 17 18 T tp 16 30 base gate F gate T kv 3 17 18 T tq 16 30 F gate T ng kv 3 17
18 T tp 16 30 base gate T ng kv 3 16 18 T tp 17 30"

/-- Names, chunk 16. -/
noncomputable def namesONEH16 : List W := prefix_terms% W V "
base gate F gate T kv 3 16 18 T tq 17 30 F gate T ng kv 3 16 18 T tp 17 30 base gate T kv 3 16 17 T tq 18 30 base gate
T ng kv 3 16 17 T tp 18 30 base gate F gate T kv 3 16 17 T tq 18 30 F gate T ng kv 3 16 17 T tp 18 30 ka 3 1 1 F ka 3
1 4 T z0 3 2 rh 3 2 1 T rh 3 2 13 T ka 3 2 1 F ka 3 2 4 T ka 3 10 4 F z0 3 12 rh 3 12 3 T ka 3 12 4 F ka 3 12 5 T z0 3
13 rh 3 13 2 T ka 3 13 1 T ka 3 13 1 F ka 3 13 4 T ka 3 16 4 T z0 3 17 z0 3 18 rh 3 18 19 T base gate T tq 3 5 T tq 5
16 base gate T tp 3 5 T tp 5 16 base gate F gate T tp 3 5 T tp 5 16 F gate T tq 3 5 T tq 5 16 base gate T ng kv 4 13
16 T tp 5 21 base gate T kv 4 13 16 T tq 5 21 base gate F gate T kv 4 13 16 T tq 5 21 F gate T ng kv 4 13 16 T tp 5 21
base gate T ng kv 4 5 16 T tp 13 21 base gate F gate T kv 4 5 16 T tq 13 21 F gate T ng kv 4 5 16 T tp 13 21 base gate
T ng kv 4 5 13 T tp 16 21 base gate T kv 4 5 13 T tq 16 21 base gate F gate T kv 4 5 13 T tq 16 21 F gate T ng kv 4 5
13 T tp 16 21 base gate T ng kv 4 13 16 T tp 5 25 base gate T kv 4 13 16 T tq 5 25 base gate F gate T kv 4 13 16 T tq
5 25 F gate T ng kv 4 13 16 T tp 5 25 base gate T kv 4 5 16 T tp 13 25 base gate T ng kv 4 5 16 T tq 13 25 base gate F
gate T kv 4 5 16 T tp 13 25 F gate T ng kv 4 5 16 T tq 13 25 base gate T ng kv 4 5 13 T tq 16 25 base gate F gate T kv
4 5 13 T tp 16 25 F gate T ng kv 4 5 13 T tq 16 25 base gate T tp 1 18 T tq 0 8 base gate T tp 0 8 T tq 1 18 base gate
F gate T tp 0 8 T tq 1 18 F gate T tp 1 18 T tq 0 8 base gate T tp 1 8 T tq 0 18 base gate F gate T tp 0 18 T tq 1 8 F
gate T tp 1 8 T tq 0 18 base gate T tp 1 8 T tq 5 18 base gate F gate T tp 1 8 T tq 5 18 F gate T tp 5 18 T tq 1 8
base gate T tp 1 18 T tq 5 8 base gate T tp 5 8 T tq 1 18 base gate F gate T tp 1 18 T tq 5 8 F gate T tp 5 8 T tq 1
18 base gate T tq 1 18 T tq 8 18 base gate T tp 1 18 T tp 8 18 base gate F gate T tp 1 18 T tp 8 18 F gate T tq 1 18 T
tq 8 18 z0 5 1 ka 5 1 7 F base gate T tp 8 12 T tq 10 13 base gate F gate T tp 8 12 T tq 10 13 F gate T tp 10 13 T tq
8 12 base gate T tp 10 12 T tq 8 13 base gate T tp 8 13 T tq 10 12 base gate F gate T tp 8 13 T tq 10 12 F gate T tp
10 12 T tq 8 13 base gate T tp 8 12 T tp 10 17 base gate F gate T tp 8 12 T tp 10 17 F gate T tq 8 12 T tq 10 17 base
gate T tp 10 19 T tq 10 12 base gate T tp 10 12 T tq 10 19 base gate F gate T tp 10 12 T tq 10 19 F gate T tp 10 19 T
tq 10 12 base gate T tp 18 19 T tq 10 12 base gate F gate T tp 10 12 T tq 18 19 F gate T tp 18 19 T tq 10 12 base gate
T tp 12 19 T tq 10 18 base gate T tp 10 18 T tq 12 19 base gate F gate T tp 10 18 T tq 12 19 F gate T tp 12 19 T tq 10
18 ka 6 12 0 T base gate T tp 1 12 T tq 0 18 base gate F gate T tp 0 18 T tq 1 12 F gate T tp 1 12 T tq 0 18 base gate
T tp 1 12 T tq 5 18 base gate F gate T tp 1 12 T tq 5 18 F gate T tp 5 18 T tq 1 12 base gate T tq 1 18 T tq 12 18
base gate T tp 1 18 T tp 12 18 base gate F gate T tp 1 18 T tp 12 18 F gate T tq 1 18 T tq 12 18 base gate T tp 10 18
T tq 5 12 base gate T tp 5 12 T tq 10 18 base gate F gate T tp 5 12 T tq 10 18 F gate T tp 10 18 T tq 5 12 base gate T
tq 5 18 T tq 10 12 base gate T tp 5 18 T tp 10 12 base gate F gate T tp 5 18 T tp 10 12 F gate T tq 5 18 T tq 10 12
base gate T tp 5 18 T tq 10 12 base gate F gate T tp 5 18 T tq 10 12 F gate T tp 10 12 T tq 5 18 base gate T tp 13 18
T tq 10 13 base gate F gate T tp 10 13 T tq 13 18 F gate T tp 13 18 T tq 10 13 base gate T tp 14 18 T tq 10 13 base
gate F gate T tp 10 13 T tq 14 18 F gate T tp 14 18 T tq 10 13 base gate T tp 10 18 T tq 13 14 base gate T tp 13 14 T
tq 10 18 base gate F gate T tp 10 18 T tq 13 14 F gate T tp 13 14 T tq 10 18 base gate T ng kv 7 9 10 T tq 5 34 base
gate F gate T kv 7 9 10 T tp 5 34 F gate T ng kv 7 9 10 T tq 5 34 base gate T kv 7 5 10 T tp 9 34 base gate T ng kv 7
5 10 T tq 9 34 base gate F gate T kv 7 5 10 T tp 9 34 F gate T ng kv 7 5 10 T tq 9 34 base gate T ng kv 7 5 9 T tp 10
34 base gate T kv 7 5 9 T tq 10 34 base gate F gate T kv 7 5 9 T tq 10 34 F gate T ng kv 7 5 9 T tp 10 34 base gate T
ng kv 7 10 14 T tp 5 34 base gate T kv 7 10 14 T tq 5 34 base gate F gate T kv 7 10 14 T tq 5 34 F gate T ng kv 7 10
14 T tp 5 34 base gate T kv 7 5 14 T tp 10 34 base gate T ng kv 7 5 14 T tq 10 34 base gate F gate T kv 7 5 14 T tp 10
34 F gate T ng kv 7 5 14 T tq 10 34 base gate T ng kv 7 5 10 T tq 14 34 base gate F gate T kv 7 5 10 T tp 14 34 F gate
T ng kv 7 5 10 T tq 14 34 base gate T kv 7 10 17 T tp 8 34 base gate T ng kv 7 10 17 T tq 8 34 base gate F gate T kv 7
10 17 T tp 8 34 F gate T ng kv 7 10 17 T tq 8 34 base gate T ng kv 7 8 17 T tp 10 34 base gate T kv 7 8 17 T tq 10 34
base gate F gate T kv 7 8 17 T tq 10 34 F gate T ng kv 7 8 17 T tp 10 34 base gate T kv 7 8 10 T tq 17 34 base gate F
gate T kv 7 8 10 T tq 17 34 F gate T ng kv 7 8 10 T tp 17 34 z0 7 1 ka 7 1 5 F z0 7 5 ka 7 8 1 T ka 7 8 1 F ka 7 9 6 T
ka 7 9 6 F z0 7 10 ka 7 10 5 T base gate F tp 5 13 F tq 5 13 base gate F tp 2 10 F tq 2 10 wgate F base ng kv 0 8 13 F
wgate T base gate F kv 0 8 13 F ng kv 0 8 13 T rh 0 13 8 F wgate T base gate F tp 13 16 F tq 13 16 T ka 0 13 1 F wgate
F base tp 13 16 F wgate T base gate F tp 13 16 F tq 13 16 T ka 0 13 1 F wgate F base tq 1 13 F wgate T base gate F tp
1 13 F tq 1 13 T ka 0 13 2 F wgate F base tp 2 13 F wgate T base gate F tp 2 13 F tq 2 13 T ka 0 13 3 F wgate F base
tq 13 21 F wgate T base gate F tp 13 21 F tq 13 21 T ka 0 13 4 F wgate F base tp 13 22 F wgate T base gate F tp 13 22
F tq 13 22 T ka 0 13 5 T wgate F base tq 13 23 F wgate T base gate F tp 13 23 F tq 13 23 T ka 0 13 6 F tfail 0 13 0 [
1 4 2 5 ] ty 0 13 0 4 5 1 2 base gate F kv 0 16 19 F ng kv 0 16 19 wgate F base ng kv 0 2 17 F wgate T base gate F kv
0 2 17 F ng kv 0 2 17 T rh 0 17 2 T wgate F base ng kv 0 5 17 F wgate T base gate F kv 0 5 17 F ng kv 0 5 17 T rh 0 17
5 T wgate F base ng kv 0 15 17 F wgate T base gate F kv 0 15 17 F ng kv 0 15 17 T rh 0 17 15 T wgate F base ng kv 0 17
19 F wgate T base gate F kv 0 17 19 F ng kv 0 17 19 T rh 0 17 19 F wgate F base tq 16 17 F wgate T base gate F tp 16
17 F tq 16 17 T ka 0 17 1 F wgate F base tq 1 17 F wgate T base gate F tp 1 17 F tq 1 17 T ka 0 17 2 T wgate F base tp
2 17 F wgate T base gate F tp 2 17 F tq 2 17 T ka 0 17 3 T wgate F base tq 17 21 F wgate T base gate F tp 17 21 F tq
17 21 T ka 0 17 4 T wgate F base tp 17 22 F wgate T base gate F tp 17 22 F tq 17 22 T ka 0 17 5 F wgate F base tp 17
23 F wgate T base gate F tp 17 23 F tq 17 23 T ka 0 17 6 F wgate F base tp 13 17 F wgate T base gate F tp 13 17 F tq
13 17 T ka 0 17 7 F tfail 0 17 1 [ 0 2 4 6 3 ] ty 0 17 1 0 4 2 6 ty 0 17 1 2 6 0 4 ty 0 17 1 0 4 2 3 ty 0 17 1 2 3 0 4
ty 0 17 1 2 3 0 6 ty 0 17 1 4 3 0 6 ty 0 17 1 4 3 2 6 base gate F tp 1 18 F tq 1 18 wgate F base kv 0 12 19 F wgate T
base gate F kv 0 12 19 F ng kv 0 12 19 T rh 0 19 12 T wgate F base kv 0 14 19 F wgate T base gate F kv 0 14 19 F ng kv
0 14 19 T rh 0 19 14 T wgate T base gate F kv 0 16 19 F ng kv 0 16 19 T rh 0 19 16 F wgate F base ng kv 0 16 19 F
wgate T base gate F kv 0 16 19 F ng kv 0 16 19 T rh 0 19 16 F wgate F base ng kv 0 18 19 F wgate T base gate F kv 0 18
19 F ng kv 0 18 19 T rh 0 19 18 F wgate F base tq 16 19 F wgate T base gate F tp 16 19 F tq 16 19 T ka 0 19 1 T wgate
F base tq 1 19 F wgate T base gate F tp 1 19 F tq 1 19 T ka 0 19 2 F wgate F base tp 2 19 F wgate T base gate F tp 2
19 F tq 2 19 T ka 0 19 3 F wgate F base tq 19 21 F wgate T base gate F tp 19 21 F tq 19 21 T ka 0 19 4 F wgate F base
tp 19 22 F wgate T base gate F tp 19 22 F tq 19 22 T ka 0 19 5 T wgate F base tp 19 23 F wgate T base gate F tp 19 23
F tq 19 23 T ka 0 19 6 T wgate F base tp 13 19 F wgate T base gate F tp 13 19 F tq 13 19 T ka 0 19 7 T tfail 0 19 0 [
2 4 6 3 5 ] ty 0 19 0 2 6 4 3 ty 0 19 0 2 6 4 5 ty 0 19 0 2 3 4 5 ty 0 19 0 4 5 2 3 ty 0 19 0 2 3 6 5 ty 0 19 0 6 5 2
3 ty 0 19 0 6 5 4 3 wgate F base ng kv 0 13 19 F wgate T base gate F kv 0 13 19 F ng kv 0 13 19 T rh 0 19 13 T wgate F
base kv 0 15 19 F wgate T base gate F kv 0 15 19 F ng kv 0 15 19 T rh 0 19 15 F wgate F base kv 0 16 19 F wgate T base
gate F kv 0 16 19 F ng kv 0 16 19 T rh 0 19 16 F wgate F base kv 0 17 19 F wgate T base gate F kv 0 17 19 F ng kv 0 17
19 T rh 0 19 17 F wgate F base ng kv 0 19 20 F wgate T base gate F kv 0 19 20 F ng kv 0 19 20 T rh 0 19 20 F wgate F
base tq 16 19 F wgate T base gate F tp 16 19 F tq 16 19 T ka 0 19 1 F wgate F base tq 1 19 F wgate T base gate F tp 1
19 F tq 1 19 T ka 0 19 2 T wgate F base tp 2 19 F wgate T base gate F tp 2 19 F tq 2 19 T ka 0 19 3 T wgate F base tq
19 21 F wgate T base gate F tp 19 21 F tq 19 21 T ka 0 19 4 T wgate F base tp 19 22 F wgate T base gate F tp 19 22 F
tq 19 22 T ka 0 19 5 F wgate F base tp 19 23 F wgate T base gate F tp 19 23 F tq 19 23 T ka 0 19 6 F wgate F base tp
13 19 F wgate T base gate F tp 13 19 F tq 13 19 T ka 0 19 7 F tfail 0 19 1 [ 2 4 6 3 5 ] ty 0 19 1 4 3 2 6 ty 0 19 1 4
5 2 6 ty 0 19 1 2 3 4 5 ty 0 19 1 4 5 2 3"

/-- Names, chunk 17. -/
noncomputable def namesONEH17 : List W := prefix_terms% W V "
ty 0 19 1 2 3 6 5 ty 0 19 1 6 5 2 3 ty 0 19 1 4 3 6 5 wgate F base kv 1 2 3 F wgate T base gate F kv 1 2 3 F ng kv 1 2
3 T rh 1 2 3 F wgate F base ng kv 1 2 10 F wgate T base gate F kv 1 2 10 F ng kv 1 2 10 T rh 1 2 10 T wgate F base kv
1 2 15 F wgate T base gate F kv 1 2 15 F ng kv 1 2 15 T rh 1 2 15 F wgate F base ng kv 1 2 17 F wgate T base gate F kv
1 2 17 F ng kv 1 2 17 T rh 1 2 17 T wgate F base ng kv 1 2 19 F wgate T base gate F kv 1 2 19 F ng kv 1 2 19 T rh 1 2
19 T wgate T base gate F tp 2 16 F tq 2 16 T ka 1 2 0 T wgate F base tp 2 16 F wgate T base gate F tp 2 16 F tq 2 16 T
ka 1 2 0 T base gate F tp 2 24 F tq 2 24 wgate T base gate F tp 2 24 F tq 2 24 T ka 1 2 2 T wgate F base tp 2 24 F
wgate T base gate F tp 2 24 F tq 2 24 T ka 1 2 2 T wgate F base tp 2 17 F wgate T base gate F tp 2 17 F tq 2 17 T ka 1
2 3 F wgate F base tq 2 25 F wgate T base gate F tp 2 25 F tq 2 25 T ka 1 2 4 F wgate F base tq 2 9 F wgate T base
gate F tp 2 9 F tq 2 9 T ka 1 2 5 T wgate T base gate F tp 2 10 F tq 2 10 T ka 1 2 6 F wgate F base tq 2 10 F wgate T
base gate F tp 2 10 F tq 2 10 T ka 1 2 6 F wgate F base tp 2 26 F wgate T base gate F tp 2 26 F tq 2 26 T ka 1 2 7 T
tfail 1 2 0 [ 0 3 6 1 4 ] ty 1 2 0 3 1 0 6 ty 1 2 0 3 4 0 6 ty 1 2 0 3 4 0 1 ty 1 2 0 0 1 6 4 ty 1 2 0 6 4 0 1 ty 1 2
0 3 1 6 4 ty 1 2 0 6 4 3 1 wgate F base kv 1 0 3 F wgate T base gate F kv 1 0 3 F ng kv 1 0 3 T rh 1 3 0 T wgate F
base ng kv 1 2 3 F wgate T base gate F kv 1 2 3 F ng kv 1 2 3 T rh 1 3 2 F wgate F base kv 1 3 8 F wgate T base gate F
kv 1 3 8 F ng kv 1 3 8 T rh 1 3 8 F wgate F base kv 1 3 9 F wgate T base gate F kv 1 3 9 F ng kv 1 3 9 T rh 1 3 9 F
wgate F base ng kv 1 3 15 F wgate T base gate F kv 1 3 15 F ng kv 1 3 15 T rh 1 3 15 T wgate F base kv 1 3 16 F wgate
T base gate F kv 1 3 16 F ng kv 1 3 16 T rh 1 3 16 F wgate F base ng kv 1 3 17 F wgate T base gate F kv 1 3 17 F ng kv
1 3 17 T rh 1 3 17 T wgate F base tp 3 16 F wgate T base gate F tp 3 16 F tq 3 16 T ka 1 3 0 T wgate T base gate F tp
3 24 F tq 3 24 T ka 1 3 2 F wgate F base tq 3 24 F wgate T base gate F tp 3 24 F tq 3 24 T ka 1 3 2 F wgate T base
gate F tp 3 24 F tq 3 24 T ka 1 3 2 T wgate F base tp 3 24 F wgate T base gate F tp 3 24 F tq 3 24 T ka 1 3 2 T wgate
F base tp 3 17 F wgate T base gate F tp 3 17 F tq 3 17 T ka 1 3 3 F wgate F base tq 3 25 F wgate T base gate F tp 3 25
F tq 3 25 T ka 1 3 4 F wgate F base tq 3 9 F wgate T base gate F tp 3 9 F tq 3 9 T ka 1 3 5 T wgate F base tq 3 10 F
wgate T base gate F tp 3 10 F tq 3 10 T ka 1 3 6 F wgate F base tp 3 26 F wgate T base gate F tp 3 26 F tq 3 26 T ka 1
3 7 T tfail 1 3 0 [ 0 3 6 1 4 ] ty 1 3 0 0 6 3 1 ty 1 3 0 3 1 0 6 ty 1 3 0 3 4 0 6 ty 1 3 0 3 4 0 1 ty 1 3 0 6 4 0 1
ty 1 3 0 3 1 6 4 ty 1 3 0 6 4 3 1 tfail 1 3 0 [ 0 3 5 1 4 ] ty 1 3 0 0 5 3 1 ty 1 3 0 3 1 0 5 ty 1 3 0 3 4 0 5 ty 1 3
0 3 4 0 1 ty 1 3 0 5 4 0 1 ty 1 3 0 3 1 5 4 ty 1 3 0 5 4 3 1 wgate F base ng kv 1 0 3 F wgate T base gate F kv 1 0 3 F
ng kv 1 0 3 T rh 1 3 0 T wgate F base ng kv 1 3 8 F wgate T base gate F kv 1 3 8 F ng kv 1 3 8 T rh 1 3 8 F wgate F
base ng kv 1 3 10 F wgate T base gate F kv 1 3 10 F ng kv 1 3 10 T rh 1 3 10 F wgate F base kv 1 3 16 F wgate T base
gate F kv 1 3 16 F ng kv 1 3 16 T rh 1 3 16 T wgate F base tp 3 16 F wgate T base gate F tp 3 16 F tq 3 16 T ka 1 3 0
F wgate F base tq 3 24 F wgate T base gate F tp 3 24 F tq 3 24 T ka 1 3 2 T wgate F base tp 3 24 F wgate T base gate F
tp 3 24 F tq 3 24 T ka 1 3 2 F wgate F base tp 3 17 F wgate T base gate F tp 3 17 F tq 3 17 T ka 1 3 3 T wgate F base
tq 3 17 F wgate T base gate F tp 3 17 F tq 3 17 T ka 1 3 3 F wgate F base tq 3 25 F wgate T base gate F tp 3 25 F tq 3
25 T ka 1 3 4 T wgate F base tp 3 9 F wgate T base gate F tp 3 9 F tq 3 9 T ka 1 3 5 T wgate F base tq 3 9 F wgate T
base gate F tp 3 9 F tq 3 9 T ka 1 3 5 F wgate F base tq 3 10 F wgate T base gate F tp 3 10 F tq 3 10 T ka 1 3 6 T
wgate F base tp 3 26 F wgate T base gate F tp 3 26 F tq 3 26 T ka 1 3 7 F tfail 1 3 1 [ 0 4 1 6 ] ty 1 3 1 0 1 4 6
tfail 1 3 1 [ 0 3 5 1 4 ] ty 1 3 1 0 5 3 1 ty 1 3 1 3 1 0 5 ty 1 3 1 0 5 3 4 ty 1 3 1 0 1 3 4 ty 1 3 1 0 1 5 4 ty 1 3
1 3 1 5 4 ty 1 3 1 5 4 3 1 tfail 1 3 1 [ 0 3 5 4 ] ty 1 3 1 0 5 3 4 wgate F base ng kv 1 2 8 F wgate T base gate F kv
1 2 8 F ng kv 1 2 8 T rh 1 8 2 F wgate F base kv 1 8 9 F wgate T base gate F kv 1 8 9 F ng kv 1 8 9 T rh 1 8 9 F wgate
F base kv 1 8 16 F wgate T base gate F kv 1 8 16 F ng kv 1 8 16 T rh 1 8 16 F wgate F base tp 8 16 F wgate T base gate
F tp 8 16 F tq 8 16 T ka 1 8 0 T wgate F base tp 8 24 F wgate T base gate F tp 8 24 F tq 8 24 T ka 1 8 2 T wgate F
base tp 8 17 F wgate T base gate F tp 8 17 F tq 8 17 T ka 1 8 3 F wgate F base tq 8 25 F wgate T base gate F tp 8 25 F
tq 8 25 T ka 1 8 4 F wgate F base tq 8 9 F wgate T base gate F tp 8 9 F tq 8 9 T ka 1 8 5 T wgate F base tq 8 10 F
wgate T base gate F tp 8 10 F tq 8 10 T ka 1 8 6 F wgate F base tp 8 26 F wgate T base gate F tp 8 26 F tq 8 26 T ka 1
8 7 T tfail 1 8 0 [ 0 3 5 1 4 ] ty 1 8 0 0 5 3 1 ty 1 8 0 3 1 0 5 ty 1 8 0 0 5 3 4 ty 1 8 0 3 4 0 5 ty 1 8 0 3 4 0 1
ty 1 8 0 5 4 0 1 ty 1 8 0 5 4 3 1 wgate F base kv 1 2 8 F wgate T base gate F kv 1 2 8 F ng kv 1 2 8 T rh 1 8 2 F
wgate F base kv 1 7 8 F wgate T base gate F kv 1 7 8 F ng kv 1 7 8 T rh 1 8 7 F wgate F base ng kv 1 8 10 F wgate T
base gate F kv 1 8 10 F ng kv 1 8 10 T rh 1 8 10 F wgate F base ng kv 1 8 19 F wgate T base gate F kv 1 8 19 F ng kv 1
8 19 T rh 1 8 19 F wgate F base tp 8 16 F wgate T base gate F tp 8 16 F tq 8 16 T ka 1 8 0 F wgate F base tp 8 24 F
wgate T base gate F tp 8 24 F tq 8 24 T ka 1 8 2 F wgate F base tp 8 17 F wgate T base gate F tp 8 17 F tq 8 17 T ka 1
8 3 T wgate F base tq 8 17 F wgate T base gate F tp 8 17 F tq 8 17 T ka 1 8 3 F wgate F base tq 8 25 F wgate T base
gate F tp 8 25 F tq 8 25 T ka 1 8 4 T wgate F base tq 8 9 F wgate T base gate F tp 8 9 F tq 8 9 T ka 1 8 5 F wgate F
base tq 8 10 F wgate T base gate F tp 8 10 F tq 8 10 T ka 1 8 6 T wgate F base tp 8 26 F wgate T base gate F tp 8 26 F
tq 8 26 T ka 1 8 7 F tfail 1 8 1 [ 0 4 1 6 ] ty 1 8 1 0 1 4 6 tfail 1 8 1 [ 0 3 6 1 4 ] ty 1 8 1 0 6 3 1 ty 1 8 1 3 1
0 6 ty 1 8 1 0 6 3 4 ty 1 8 1 3 4 0 6 ty 1 8 1 0 1 3 4 ty 1 8 1 0 1 6 4 ty 1 8 1 3 1 6 4 wgate T base gate F tp 9 16 F
tq 9 16 T ka 1 9 0 F wgate F base kv 1 1 9 F wgate T base gate F kv 1 1 9 F ng kv 1 1 9 T rh 1 9 1 F wgate F base kv 1
4 9 F wgate T base gate F kv 1 4 9 F ng kv 1 4 9 T rh 1 9 4 F wgate F base ng kv 1 6 9 F wgate T base gate F kv 1 6 9
F ng kv 1 6 9 T rh 1 9 6 T wgate F base ng kv 1 9 13 F wgate T base gate F kv 1 9 13 F ng kv 1 9 13 T rh 1 9 13 F
wgate F base tp 9 16 F wgate T base gate F tp 9 16 F tq 9 16 T ka 1 9 0 F wgate F base tq 9 24 F wgate T base gate F
tp 9 24 F tq 9 24 T ka 1 9 2 T wgate F base tp 9 24 F wgate T base gate F tp 9 24 F tq 9 24 T ka 1 9 2 F wgate F base
tq 9 17 F wgate T base gate F tp 9 17 F tq 9 17 T ka 1 9 3 F wgate F base tp 9 25 F wgate T base gate F tp 9 25 F tq 9
25 T ka 1 9 4 F wgate F base tp 9 10 F wgate T base gate F tp 9 10 F tq 9 10 T ka 1 9 6 F wgate F base tq 9 26 F wgate
T base gate F tp 9 26 F tq 9 26 T ka 1 9 7 T tfail 1 9 1 [ 0 2 5 1 4 ] ty 1 9 1 2 1 0 5 ty 1 9 1 0 5 2 4 ty 1 9 1 2 4
0 5 ty 1 9 1 0 1 2 4 ty 1 9 1 2 4 0 1 ty 1 9 1 0 1 5 4 ty 1 9 1 2 1 5 4 tfail 1 9 1 [ 1 4 2 5 ] ty 1 9 1 1 2 4 5 base
gate F tp 10 18 F tq 10 18 base gate F tp 5 12 F tq 5 12 wgate F base kv 2 12 14 F wgate T base gate F kv 2 12 14 F ng
kv 2 12 14 T rh 2 12 14 T wgate F base ng kv 2 12 16 F wgate T base gate F kv 2 12 16 F ng kv 2 12 16 T rh 2 12 16 F
wgate F base kv 2 12 19 F wgate T base gate F kv 2 12 19 F ng kv 2 12 19 T rh 2 12 19 T wgate F base tq 1 12 F wgate T
base gate F tp 1 12 F tq 1 12 T ka 2 12 0 F wgate F base tp 12 24 F wgate T base gate F tp 12 24 F tq 12 24 T ka 2 12
1 T wgate F base tp 12 27 F wgate T base gate F tp 12 27 F tq 12 27 T ka 2 12 3 F wgate F base tp 3 12 F wgate T base
gate F tp 3 12 F tq 3 12 T ka 2 12 4 F wgate F base tq 12 28 F wgate T base gate F tp 12 28 F tq 12 28 T ka 2 12 5 T
wgate F base tq 12 29 F wgate T base gate F tp 12 29 F tq 12 29 T ka 2 12 6 T tfail 2 12 1 [ 2 4 6 3 5 ] ty 2 12 1 2 6
4 3 ty 2 12 1 2 6 4 5 ty 2 12 1 2 3 4 5 ty 2 12 1 2 3 6 5 ty 2 12 1 6 5 2 3 ty 2 12 1 4 3 6 5 ty 2 12 1 6 5 4 3 base
gate F kv 3 1 2 F ng kv 3 1 2 wgate T base gate F kv 3 1 2 F ng kv 3 1 2 T rh 3 2 1 T base gate F kv 3 2 13 F ng kv 3
2 13 wgate T base gate F kv 3 2 13 F ng kv 3 2 13 T rh 3 2 13 T wgate F base ng kv 3 2 13 F wgate T base gate F kv 3 2
13 F ng kv 3 2 13 T rh 3 2 13 T wgate F base ng kv 3 2 17 F wgate T base gate F kv 3 2 17 F ng kv 3 2 17 T rh 3 2 17 T
wgate F base kv 3 2 18 F wgate T base gate F kv 3 2 18 F ng kv 3 2 18 T rh 3 2 18 F wgate T base gate F tp 2 17 F tq 2
17 T ka 3 2 1 F wgate F base tq 2 17 F wgate T base gate F tp 2 17 F tq 2 17 T ka 3 2 1 F wgate F base tp 2 27 F wgate
T base gate F tp 2 27 F tq 2 27 T ka 3 2 2 F wgate T base gate F tp 2 27 F tq 2 27 T ka 3 2 2 T wgate F base tq 2 27 F
wgate T base gate F tp 2 27 F tq 2 27 T ka 3 2 2 T wgate F base tp 2 5 F wgate T base gate F tp 2 5 F tq 2 5 T ka 3 2
4 F wgate T base gate F tp 2 5 F tq 2 5 T ka 3 2 4 T wgate F base tq 2 5 F wgate T base gate F tp 2 5 F tq 2 5 T ka 3
2 4 T wgate F base tq 2 30 F wgate T base gate F tp 2 30 F tq 2 30 T ka 3 2 5 F wgate F base tq 2 31 F wgate T base
gate F tp 2 31 F tq 2 31 T ka 3 2 6 F wgate F base tq 2 32 F wgate T base gate F tp 2 32 F tq 2 32 T ka 3 2 7 F wgate
T base gate F tp 2 32 F tq 2 32 T ka 3 2 7 T wgate F base tp 2 32 F wgate T base gate F tp 2 32 F tq 2 32 T ka 3 2 7 T
tfail 3 2 0 [ 0 2 5 3 ] ty 3 2 0 2 3 0 5 tfail 3 2 0 [ 3 5 4 6 ] ty 3 2 0 3 4 5 6 ty 3 2 0 5 6 3 4 wgate F base ng kv
3 1 2 F wgate T base gate F kv 3 1 2 F ng kv 3 1 2 T rh 3 2 1 T wgate F base ng kv 3 2 5 F wgate T base gate F kv 3 2
5 F ng kv 3 2 5 T rh 3 2 5 F wgate F base kv 3 2 6 F wgate T base gate F kv 3 2 6 F ng kv 3 2 6 T rh 3 2 6 T wgate F
base kv 3 2 9 F wgate T base gate F kv 3 2 9 F ng kv 3 2 9 T rh 3 2 9 T wgate F base ng kv 3 2 14 F wgate T base gate
F kv 3 2 14 F ng kv 3 2 14 T rh 3 2 14 F wgate F base kv 3 2 18 F wgate T base gate F kv 3 2 18 F ng kv 3 2 18 T rh 3
2 18 T wgate F base tq 2 17 F wgate T base gate F tp 2 17 F tq 2 17 T ka 3 2 1 T wgate F base tp 2 17 F wgate T base
gate F tp 2 17 F tq 2 17 T ka 3 2 1 F"

/-- Names, chunk 18. -/
noncomputable def namesONEH18 : List W := prefix_terms% W V "
wgate F base tp 2 27 F wgate T base gate F tp 2 27 F tq 2 27 T ka 3 2 2 T wgate F base tq 2 27 F wgate T base gate F
tp 2 27 F tq 2 27 T ka 3 2 2 F wgate F base tp 2 5 F wgate T base gate F tp 2 5 F tq 2 5 T ka 3 2 4 T wgate F base tq
2 30 F wgate T base gate F tp 2 30 F tq 2 30 T ka 3 2 5 T wgate F base tq 2 31 F wgate T base gate F tp 2 31 F tq 2 31
T ka 3 2 6 T wgate F base tq 2 32 F wgate T base gate F tp 2 32 F tq 2 32 T ka 3 2 7 T wgate F base tp 2 32 F wgate T
base gate F tp 2 32 F tq 2 32 T ka 3 2 7 F tfail 3 2 1 [ 0 2 5 1 6 ] ty 3 2 1 0 5 2 1 ty 3 2 1 2 1 0 5 ty 3 2 1 0 5 2
6 ty 3 2 1 2 6 0 5 ty 3 2 1 0 1 2 6 ty 3 2 1 2 6 0 1 ty 3 2 1 0 1 5 6 ty 3 2 1 5 6 0 1 ty 3 2 1 2 1 5 6 ty 3 2 1 5 6 2
1 tfail 3 2 1 [ 0 3 5 4 ] ty 3 2 1 0 5 3 4 base gate F kv 3 3 12 F ng kv 3 3 12 wgate T base gate F kv 3 3 12 F ng kv
3 3 12 T rh 3 12 3 T wgate T base gate F tp 5 12 F tq 5 12 T ka 3 12 4 F base gate F tp 12 30 F tq 12 30 wgate T base
gate F tp 12 30 F tq 12 30 T ka 3 12 5 T qv 1 108 2 16 T qv 1 108 2 9 F qv 1 108 2 3 T qv 1 108 2 8 T wgate F base ng
kv 3 3 12 F wgate T base gate F kv 3 3 12 F ng kv 3 3 12 T rh 3 12 3 T wgate F base kv 3 8 12 F wgate T base gate F kv
3 8 12 F ng kv 3 8 12 T rh 3 12 8 F wgate F base ng kv 3 12 15 F wgate T base gate F kv 3 12 15 F ng kv 3 12 15 T rh 3
12 15 F wgate F base kv 3 12 18 F wgate T base gate F kv 3 12 18 F ng kv 3 12 18 T rh 3 12 18 T wgate F base tq 2 12 F
wgate T base gate F tp 2 12 F tq 2 12 T ka 3 12 0 T wgate F base tp 12 17 F wgate T base gate F tp 12 17 F tq 12 17 T
ka 3 12 1 F wgate F base tp 12 27 F wgate T base gate F tp 12 27 F tq 12 27 T ka 3 12 2 T wgate F base tq 5 12 F wgate
T base gate F tp 5 12 F tq 5 12 T ka 3 12 4 F wgate F base tq 12 30 F wgate T base gate F tp 12 30 F tq 12 30 T ka 3
12 5 T wgate F base tp 12 31 F wgate T base gate F tp 12 31 F tq 12 31 T ka 3 12 6 F wgate F base tq 12 32 F wgate T
base gate F tp 12 32 F tq 12 32 T ka 3 12 7 T wgate F wgate F base ng kv 3 12 15 F wgate T base gate F kv 3 12 15 F ng
kv 3 12 15 T rh 3 12 15 F T qv 1 108 2 16 T wgate F wgate F wgate F base kv 3 12 15 F wgate T base gate F kv 3 12 15 F
ng kv 3 12 15 T rh 3 12 15 T T qv 1 108 2 16 F F wgate F wgate F base ng kv 3 12 15 F wgate T base gate F kv 3 12 15 F
ng kv 3 12 15 T rh 3 12 15 F T qv 1 108 2 16 T wgate F wgate F base kv 3 12 18 F wgate T base gate F kv 3 12 18 F ng
kv 3 12 18 T rh 3 12 18 T T qv 1 108 2 16 T wgate F wgate F wgate F base kv 3 12 18 F wgate T base gate F kv 3 12 18 F
ng kv 3 12 18 T rh 3 12 18 T T qv 1 108 2 16 T F wgate F wgate F base ng kv 3 12 18 F wgate T base gate F kv 3 12 18 F
ng kv 3 12 18 T rh 3 12 18 F T qv 1 108 2 16 F wgate F wgate F base ng kv 3 3 12 F wgate T base gate F kv 3 3 12 F ng
kv 3 3 12 T rh 3 12 3 T T qv 1 108 2 3 T wgate F wgate F wgate F base kv 3 3 12 F wgate T base gate F kv 3 3 12 F ng
kv 3 3 12 T rh 3 12 3 F T qv 1 108 2 3 F F wgate F wgate F base ng kv 3 3 12 F wgate T base gate F kv 3 3 12 F ng kv 3
3 12 T rh 3 12 3 T T qv 1 108 2 3 T wgate F wgate F base kv 3 8 12 F wgate T base gate F kv 3 8 12 F ng kv 3 8 12 T rh
3 12 8 F T qv 1 108 2 9 F wgate F wgate F wgate F base kv 3 8 12 F wgate T base gate F kv 3 8 12 F ng kv 3 8 12 T rh 3
12 8 F T qv 1 108 2 9 F F wgate F wgate F base ng kv 3 8 12 F wgate T base gate F kv 3 8 12 F ng kv 3 8 12 T rh 3 12 8
T T qv 1 108 2 9 T wgate F wgate F base kv 3 12 18 F wgate T base gate F kv 3 12 18 F ng kv 3 12 18 T rh 3 12 18 T T
qv 1 108 2 9 F wgate F wgate F wgate F base kv 3 12 18 F wgate T base gate F kv 3 12 18 F ng kv 3 12 18 T rh 3 12 18 T
T qv 1 108 2 9 F F wgate F wgate F base ng kv 3 12 18 F wgate T base gate F kv 3 12 18 F ng kv 3 12 18 T rh 3 12 18 F
T qv 1 108 2 9 T wgate F wgate F base kv 3 8 12 F wgate T base gate F kv 3 8 12 F ng kv 3 8 12 T rh 3 12 8 F T qv 1
108 2 8 T wgate F wgate F wgate F base kv 3 8 12 F wgate T base gate F kv 3 8 12 F ng kv 3 8 12 T rh 3 12 8 F T qv 1
108 2 8 T F wgate F wgate F base ng kv 3 8 12 F wgate T base gate F kv 3 8 12 F ng kv 3 8 12 T rh 3 12 8 T T qv 1 108
2 8 F sf 1 3 12 1 [ 0 3 5 1 4 ] wgate T base gate F kv 3 2 13 F ng kv 3 2 13 T rh 3 13 2 T wgate T base gate F tp 5 13
F tq 5 13 T ka 3 13 4 T wgate F base ng kv 3 2 13 F wgate T base gate F kv 3 2 13 F ng kv 3 2 13 T rh 3 13 2 T wgate F
base kv 3 3 13 F wgate T base gate F kv 3 3 13 F ng kv 3 3 13 T rh 3 13 3 F wgate F base kv 3 12 13 F wgate T base
gate F kv 3 12 13 F ng kv 3 12 13 T rh 3 13 12 F wgate F base tp 2 13 F wgate T base gate F tp 2 13 F tq 2 13 T ka 3
13 0 F wgate F base tq 13 17 F wgate T base gate F tp 13 17 F tq 13 17 T ka 3 13 1 T wgate F base tq 13 27 F wgate T
base gate F tp 13 27 F tq 13 27 T ka 3 13 2 F wgate F base tp 5 13 F wgate T base gate F tp 5 13 F tq 5 13 T ka 3 13 4
T wgate F base tq 13 30 F wgate T base gate F tp 13 30 F tq 13 30 T ka 3 13 5 T wgate F base tq 13 31 F wgate T base
gate F tp 13 31 F tq 13 31 T ka 3 13 6 T wgate F base tq 13 32 F wgate T base gate F tp 13 32 F tq 13 32 T ka 3 13 7 T
tfail 3 13 1 [ 0 3 5 2 4 ] ty 3 13 1 3 2 0 5 ty 3 13 1 0 5 3 4 ty 3 13 1 3 4 0 5 ty 3 13 1 0 2 3 4 ty 3 13 1 3 4 0 2
ty 3 13 1 0 2 5 4 ty 3 13 1 3 2 5 4 wgate F base kv 3 15 17 F wgate T base gate F kv 3 15 17 F ng kv 3 15 17 T rh 3 17
15 T wgate F base ng kv 3 16 17 F wgate T base gate F kv 3 16 17 F ng kv 3 16 17 T rh 3 17 16 F wgate F base kv 3 17
18 F wgate T base gate F kv 3 17 18 F ng kv 3 17 18 T rh 3 17 18 F wgate F base kv 3 17 19 F wgate T base gate F kv 3
17 19 F ng kv 3 17 19 T rh 3 17 19 F wgate F base ng kv 3 17 20 F wgate T base gate F kv 3 17 20 F ng kv 3 17 20 T rh
3 17 20 T wgate F base tq 2 17 F wgate T base gate F tp 2 17 F tq 2 17 T ka 3 17 0 F wgate F base tp 17 27 F wgate T
base gate F tp 17 27 F tq 17 27 T ka 3 17 2 F wgate F base tp 5 17 F wgate T base gate F tp 5 17 F tq 5 17 T ka 3 17 4
F wgate F base tp 17 30 F wgate T base gate F tp 17 30 F tq 17 30 T ka 3 17 5 T wgate F base tp 17 31 F wgate T base
gate F tp 17 31 F tq 17 31 T ka 3 17 6 T wgate F base tq 17 32 F wgate T base gate F tp 17 32 F tq 17 32 T ka 3 17 7 F
wgate F base tp 17 32 F wgate T base gate F tp 17 32 F tq 17 32 T ka 3 17 7 T tfail 3 17 0 [ 2 4 6 3 5 ] ty 3 17 0 2 6
4 3 ty 3 17 0 2 6 4 5 ty 3 17 0 4 5 2 6 ty 3 17 0 2 3 4 5 ty 3 17 0 4 5 2 3 ty 3 17 0 6 5 2 3 ty 3 17 0 6 5 4 3 tfail
3 17 0 [ 3 5 4 6 ] ty 3 17 0 5 6 3 4 qv 1 114 13 17 T qv 1 114 16 17 F qv 1 114 12 17 F qv 1 114 17 19 F wgate F base
kv 3 12 18 F wgate T base gate F kv 3 12 18 F ng kv 3 12 18 T rh 3 18 12 F wgate F base kv 3 15 18 F wgate T base gate
F kv 3 15 18 F ng kv 3 15 18 T rh 3 18 15 F wgate F base ng kv 3 18 19 F wgate T base gate F kv 3 18 19 F ng kv 3 18
19 T rh 3 18 19 F wgate F base tp 2 18 F wgate T base gate F tp 2 18 F tq 2 18 T ka 3 18 0 F wgate F base tq 17 18 F
wgate T base gate F tp 17 18 F tq 17 18 T ka 3 18 1 T wgate F base tq 18 27 F wgate T base gate F tp 18 27 F tq 18 27
T ka 3 18 2 F wgate F base tq 5 18 F wgate T base gate F tp 5 18 F tq 5 18 T ka 3 18 4 F wgate F base tq 18 30 F wgate
T base gate F tp 18 30 F tq 18 30 T ka 3 18 5 T wgate F base tq 18 31 F wgate T base gate F tp 18 31 F tq 18 31 T ka 3
18 6 T wgate F base tq 18 32 F wgate T base gate F tp 18 32 F tq 18 32 T ka 3 18 7 T wgate F wgate F base kv 3 15 18 F
wgate T base gate F kv 3 15 18 F ng kv 3 15 18 T rh 3 18 15 F T qv 1 114 16 17 F wgate F wgate F wgate F base kv 3 15
18 F wgate T base gate F kv 3 15 18 F ng kv 3 15 18 T rh 3 18 15 F T qv 1 114 16 17 F F wgate F wgate F base ng kv 3
15 18 F wgate T base gate F kv 3 15 18 F ng kv 3 15 18 T rh 3 18 15 T T qv 1 114 16 17 T wgate F wgate F base kv 3 12
18 F wgate T base gate F kv 3 12 18 F ng kv 3 12 18 T rh 3 18 12 F T qv 1 114 12 17 F wgate F wgate F wgate F base kv
3 12 18 F wgate T base gate F kv 3 12 18 F ng kv 3 12 18 T rh 3 18 12 F T qv 1 114 12 17 F F wgate F wgate F base ng
kv 3 12 18 F wgate T base gate F kv 3 12 18 F ng kv 3 12 18 T rh 3 18 12 T T qv 1 114 12 17 T wgate F wgate F base kv
3 12 18 F wgate T base gate F kv 3 12 18 F ng kv 3 12 18 T rh 3 18 12 F T qv 1 114 13 17 T wgate F wgate F wgate F
base kv 3 12 18 F wgate T base gate F kv 3 12 18 F ng kv 3 12 18 T rh 3 18 12 F T qv 1 114 13 17 T F wgate F wgate F
base ng kv 3 12 18 F wgate T base gate F kv 3 12 18 F ng kv 3 12 18 T rh 3 18 12 T T qv 1 114 13 17 F wgate F wgate F
base ng kv 3 18 19 F wgate T base gate F kv 3 18 19 F ng kv 3 18 19 T rh 3 18 19 F T qv 1 114 17 19 F wgate F wgate F
wgate F base kv 3 18 19 F wgate T base gate F kv 3 18 19 F ng kv 3 18 19 T rh 3 18 19 T T qv 1 114 17 19 T F wgate F
wgate F base ng kv 3 18 19 F wgate T base gate F kv 3 18 19 F ng kv 3 18 19 T rh 3 18 19 F T qv 1 114 17 19 F sf 1 3
18 1 [ 2 4 6 3 5 ] wgate T base gate F tp 1 18 F tq 1 18 T ka 5 1 7 F qv 1 161 10 12 F qv 1 161 5 12 T qv 1 161 1 12 T
qv 1 161 8 12 T wgate F base kv 5 0 1 F wgate T base gate F kv 5 0 1 F ng kv 5 0 1 T rh 5 1 0 F wgate F base ng kv 5 1
3 F wgate T base gate F kv 5 1 3 F ng kv 5 1 3 T rh 5 1 3 F wgate F base ng kv 5 1 5 F wgate T base gate F kv 5 1 5 F
ng kv 5 1 5 T rh 5 1 5 F wgate F base tq 1 22 F wgate T base gate F tp 1 22 F tq 1 22 T ka 5 1 0 F wgate F base tp 1 9
F wgate T base gate F tp 1 9 F tq 1 9 T ka 5 1 1 F wgate F base tp 1 28 F wgate T base gate F tp 1 28 F tq 1 28 T ka 5
1 2 T wgate F base tq 1 30 F wgate T base gate F tp 1 30 F tq 1 30 T ka 5 1 3 F wgate F base tp 1 33 F wgate T base
gate F tp 1 33 F tq 1 33 T ka 5 1 4 T wgate F base tp 1 8 F wgate T base gate F tp 1 8 F tq 1 8 T ka 5 1 6 T wgate F
base tq 1 18 F wgate T base gate F tp 1 18 F tq 1 18 T ka 5 1 7 F wgate F wgate F base ng kv 5 1 5 F wgate T base gate
F kv 5 1 5 F ng kv 5 1 5 T rh 5 1 5 F T qv 1 161 10 12 F wgate F wgate F wgate F base kv 5 1 5 F wgate T base gate F
kv 5 1 5 F ng kv 5 1 5 T rh 5 1 5 T T qv 1 161 10 12 T F wgate F wgate F base ng kv 5 1 5 F wgate T base gate F kv 5 1
5 F ng kv 5 1 5 T rh 5 1 5 F T qv 1 161 10 12 F wgate F wgate F base kv 5 0 1 F wgate T base gate F kv 5 0 1 F ng kv 5
0 1 T rh 5 1 0 F T qv 1 161 10 12 F wgate F wgate F wgate F base kv 5 0 1 F wgate T base gate F kv 5 0 1 F ng kv 5 0 1
T rh 5 1 0 F T qv 1 161 10 12 F F wgate F wgate F base ng kv 5 0 1 F wgate T base gate F kv 5 0 1 F ng kv 5 0 1 T rh 5
1 0 T T qv 1 161 10 12 T wgate F wgate F base ng kv 5 1 5 F wgate T base gate F kv 5 1 5 F ng kv 5 1 5 T rh 5 1 5 F T
qv 1 161 5 12 T wgate F wgate F wgate F base kv 5 1 5 F wgate T base gate F kv 5 1 5 F ng kv 5 1 5 T rh 5 1 5 T T qv 1
161 5 12 F F wgate F wgate F base ng kv 5 1 5 F wgate T base gate F kv 5 1 5 F ng kv 5 1 5 T rh 5 1 5 F T qv 1 161 5
12 T sf 1 5 1 1 [ 0 2 4 1 6 ] wgate F wgate F base ng kv 5 1 3 F wgate T base gate F kv 5 1 3 F ng kv 5 1 3 T rh 5 1 3
F T qv 1 161 8 12 T wgate F wgate F wgate F base kv 5 1 3 F wgate T base gate F kv 5 1 3 F ng kv 5 1 3 T rh 5 1 3 T T
qv 1 161 8 12 F F wgate F wgate F base ng kv 5 1 3 F wgate T base gate F kv 5 1 3 F ng kv 5 1 3 T rh 5 1 3 F T qv 1
161 8 12 T wgate F wgate F base kv 5 0 1 F wgate T base gate F kv 5 0 1 F ng kv 5 0 1 T rh 5 1 0 F T qv 1 161 8 12 T
wgate F wgate F wgate F base kv 5 0 1 F wgate T base gate F kv 5 0 1 F ng kv 5 0 1 T rh 5 1 0 F T qv 1 161 8 12 T F
wgate F wgate F base ng kv 5 0 1 F wgate T base gate F kv 5 0 1 F ng kv 5 0 1 T rh 5 1 0 T T qv 1 161 8 12 F wgate F
base ng kv 7 0 1 F wgate T base gate F kv 7 0 1 F ng kv 7 0 1 T rh 7 1 0 F wgate F base kv 7 1 3 F wgate T base gate F
kv 7 1 3 F ng kv 7 1 3 T rh 7 1 3 F wgate F base kv 7 1 5 F wgate T base gate F kv 7 1 5 F ng kv 7 1 5 T rh 7 1 5 F
wgate F base tp 1 13 F wgate T base gate F tp 1 13 F tq 1 13 T ka 7 1 0 F wgate F base tp 1 26 F wgate T base gate F
tp 1 26 F tq 1 26 T ka 7 1 1 F wgate F base tp 1 12 F wgate T base gate F tp 1 12 F tq 1 12 T ka 7 1 2 T wgate F base
tp 1 32 F wgate T base gate F tp 1 32 F tq 1 32 T ka 7 1 3 F wgate F base tq 1 34 F wgate T base gate F tp 1 34 F tq 1
34 T ka 7 1 4 T wgate T base gate F tp 1 18 F tq 1 18 T ka 7 1 5 F wgate F base tq 1 18 F wgate T base gate F tp 1 18
F tq 1 18 T ka 7 1 5 F wgate F base tq 1 35 F wgate T base gate F tp 1 35 F tq 1 35 T ka 7 1 6 T qv 1 225 1 12 F qv 1
225 10 12 T wgate F wgate F base ng kv 7 0 1 F wgate T base gate F kv 7 0 1 F ng kv 7 0 1 T rh 7 1 0 F T qv 1 225 10
12 T wgate F wgate F wgate F base kv 7 0 1 F wgate T base gate F kv 7 0 1 F ng kv 7 0 1 T rh 7 1 0 T T qv 1 225 10 12
F F wgate F wgate F base ng kv 7 0 1 F wgate T base gate F kv 7 0 1 F ng kv 7 0 1 T rh 7 1 0 F T qv 1 225 10 12 T
wgate F wgate F base kv 7 1 5 F wgate T base gate F kv 7 1 5 F ng kv 7 1 5 T rh 7 1 5 F T qv 1 225 10 12 T wgate F
wgate F wgate F base kv 7 1 5 F wgate T base gate F kv 7 1 5 F ng kv 7 1 5 T rh 7 1 5 F T qv 1 225 10 12 T F wgate F
wgate F base ng kv 7 1 5 F wgate T base gate F kv 7 1 5 F ng kv 7 1 5 T rh 7 1 5 T T qv 1 225 10 12 F qv 1 225 5 12 F
wgate F wgate F base kv 7 1 5 F wgate T base gate F kv 7 1 5 F ng kv 7 1 5 T rh 7 1 5 F T qv 1 225 5 12 F wgate F
wgate F wgate F base kv 7 1 5 F wgate T base gate F kv 7 1 5 F ng kv 7 1 5 T rh 7 1 5 F T qv 1 225 5 12 F F wgate F
wgate F base ng kv 7 1 5 F wgate T base gate F kv 7 1 5 F ng kv 7 1 5 T rh 7 1 5 T T qv 1 225 5 12 T qv 1 225 8 12 F
wgate F wgate F base kv 7 1 3 F wgate T base gate F kv 7 1 3 F ng kv 7 1 3 T rh 7 1 3 F T qv 1 225 8 12 F wgate F
wgate F wgate F base kv 7 1 3 F wgate T base gate F kv 7 1 3 F ng kv 7 1 3 T rh 7 1 3 F T qv 1 225 8 12 F F wgate F
wgate F base ng kv 7 1 3 F wgate T base gate F kv 7 1 3 F ng kv 7 1 3 T rh 7 1 3 T T qv 1 225 8 12 T wgate F wgate F
base ng kv 7 0 1 F wgate T base gate F kv 7 0 1 F ng kv 7 0 1 T rh 7 1 0 F T qv 1 225 8 12 F wgate F wgate F wgate F
base kv 7 0 1 F wgate T base gate F kv 7 0 1 F ng kv 7 0 1 T rh 7 1 0 T T qv 1 225 8 12 T F wgate F wgate F base ng kv
7 0 1 F wgate T base gate F kv 7 0 1 F ng kv 7 0 1 T rh 7 1 0 F T qv 1 225 8 12 F sf 1 7 1 0 [ 0 2 4 1 6 ] wgate F
base ng kv 7 0 5 F wgate T base gate F kv 7 0 5 F ng kv 7 0 5 T rh 7 5 0 T wgate F base kv 7 1 5 F wgate T base gate F
kv 7 1 5 F ng kv 7 1 5 T rh 7 5 1 F wgate F base ng kv 7 5 10 F wgate T base gate F kv 7 5 10 F ng kv 7 5 10 T rh 7 5
10 F wgate F base kv 7 5 14 F wgate T base gate F kv 7 5 14 F ng kv 7 5 14 T rh 7 5 14 T wgate F base tp 5 13 F wgate
T base gate F tp 5 13 F tq 5 13 T ka 7 5 0 T wgate F base tp 5 26 F wgate T base gate F tp 5 26 F tq 5 26 T ka 7 5 1 T
wgate F base tp 5 12 F wgate T base gate F tp 5 12 F tq 5 12 T ka 7 5 2 F wgate F base tp 5 32 F wgate T base gate F
tp 5 32 F tq 5 32 T ka 7 5 3 T wgate F base tq 5 34 F wgate T base gate F tp 5 34 F tq 5 34 T ka 7 5 4 F wgate F base
tp 5 18 F wgate T base gate F tp 5 18 F tq 5 18 T ka 7 5 5 F wgate F base tq 5 35 F wgate T base gate F tp 5 35 F tq 5
35 T ka 7 5 6 F tfail 7 5 1 [ 0 2 5 1 6 ] ty 7 5 1 0 5 2 1 ty 7 5 1 2 1 0 5 ty 7 5 1 0 5 2 6 ty 7 5 1 0 1 2 6 ty 7 5 1
0 1 5 6 ty 7 5 1 2 1 5 6 ty 7 5 1 5 6 2 1 wgate F base ng kv 7 5 10 F wgate T base gate F kv 7 5 10 F ng kv 7 5 10 T
rh 7 10 5 F wgate F base kv 7 10 14 F wgate T base gate F kv 7 10 14 F ng kv 7 10 14 T rh 7 10 14 F wgate F base kv 7
10 19 F wgate T base gate F kv 7 10 19 F ng kv 7 10 19 T rh 7 10 19 F wgate F base tq 10 13 F wgate T base gate F tp
10 13 F tq 10 13 T ka 7 10 0 T wgate F base tq 10 26 F wgate T base gate F tp 10 26 F tq 10 26 T ka 7 10 1 T wgate F
base tq 10 12 F wgate T base gate F tp 10 12 F tq 10 12 T ka 7 10 2 F wgate F base tq 10 32 F wgate T base gate F tp
10 32 F tq 10 32 T ka 7 10 3 T wgate F base tp 10 34 F wgate T base gate F tp 10 34 F tq 10 34 T ka 7 10 4 F wgate T
base gate F tp 10 18 F tq 10 18 T ka 7 10 5 T wgate F base tp 10 18 F wgate T base gate F tp 10 18 F tq 10 18 T ka 7
10 5 T wgate F base tp 10 35 F wgate T base gate F tp 10 35 F tq 10 35 T ka 7 10 6 F"

/-- Names, chunk 19. -/
noncomputable def namesONEH19 : List W := prefix_terms% W V "
qv 1 234 8 12 T qv 1 234 1 8 F qv 1 234 8 10 F wgate F wgate F base kv 7 10 19 F wgate T base gate F kv 7 10 19 F ng
kv 7 10 19 T rh 7 10 19 F T qv 1 234 8 12 T wgate F wgate F wgate F base kv 7 10 19 F wgate T base gate F kv 7 10 19 F
ng kv 7 10 19 T rh 7 10 19 F T qv 1 234 8 12 T F wgate F wgate F base ng kv 7 10 19 F wgate T base gate F kv 7 10 19 F
ng kv 7 10 19 T rh 7 10 19 T T qv 1 234 8 12 F wgate F wgate F base kv 7 10 14 F wgate T base gate F kv 7 10 14 F ng
kv 7 10 14 T rh 7 10 14 F T qv 1 234 8 12 T wgate F wgate F wgate F base kv 7 10 14 F wgate T base gate F kv 7 10 14 F
ng kv 7 10 14 T rh 7 10 14 F T qv 1 234 8 12 T F wgate F wgate F base ng kv 7 10 14 F wgate T base gate F kv 7 10 14 F
ng kv 7 10 14 T rh 7 10 14 T T qv 1 234 8 12 F wgate F wgate F base ng kv 7 5 10 F wgate T base gate F kv 7 5 10 F ng
kv 7 5 10 T rh 7 10 5 F T qv 1 234 1 8 F wgate F wgate F wgate F base kv 7 5 10 F wgate T base gate F kv 7 5 10 F ng
kv 7 5 10 T rh 7 10 5 T T qv 1 234 1 8 T F wgate F wgate F base ng kv 7 5 10 F wgate T base gate F kv 7 5 10 F ng kv 7
5 10 T rh 7 10 5 F T qv 1 234 1 8 F wgate F wgate F base kv 7 10 14 F wgate T base gate F kv 7 10 14 F ng kv 7 10 14 T
rh 7 10 14 F T qv 1 234 1 8 F wgate F wgate F wgate F base kv 7 10 14 F wgate T base gate F kv 7 10 14 F ng kv 7 10 14
T rh 7 10 14 F T qv 1 234 1 8 F F wgate F wgate F base ng kv 7 10 14 F wgate T base gate F kv 7 10 14 F ng kv 7 10 14
T rh 7 10 14 T T qv 1 234 1 8 T qv 1 234 5 8 T wgate F wgate F base ng kv 7 5 10 F wgate T base gate F kv 7 5 10 F ng
kv 7 5 10 T rh 7 10 5 F T qv 1 234 5 8 T wgate F wgate F wgate F base kv 7 5 10 F wgate T base gate F kv 7 5 10 F ng
kv 7 5 10 T rh 7 10 5 T T qv 1 234 5 8 F F wgate F wgate F base ng kv 7 5 10 F wgate T base gate F kv 7 5 10 F ng kv 7
5 10 T rh 7 10 5 F T qv 1 234 5 8 T sf 1 7 10 0 [ 0 2 4 1 6 ]"

/-- The name chunks of core ONEH. -/
noncomputable def chunksONEH : List (List W) := [namesONEH0, namesONEH1, namesONEH2, namesONEH3, namesONEH4, namesONEH5, namesONEH6, namesONEH7,
  namesONEH8, namesONEH9, namesONEH10, namesONEH11, namesONEH12, namesONEH13, namesONEH14, namesONEH15,
  namesONEH16, namesONEH17, namesONEH18, namesONEH19]

/-- Rows, chunk 0. -/
noncomputable def rowsONEH0 : List Nat := nats% "
0x9000700000016 0x8000300040003001000010002000000060019 0x2000900040003001000010002000000060019
0x4000700040003001000010002000000060019 0x8000b00010000001000010001000000060019
0x6000d00010000001000010001000000060019 0x15001300000016 0x14001700000015 0x6001900000015 0x160018001a00000015
0x8001d00000015 0x12001d00000015 0x14001f00000015 0x1c001e002000000015 0x22002700060002000d00020003000000060019
0x24002900060002000d00020003000000060019 0x2e002d0001001100090003000100050019 0x30002b0001001100090003000100050019
0x2c002f0001001100090003000100050019 0x12000f00010010000a0000000100050019 0x14001100010010000a0000000100050019
0x34002500040000000d00020007000000060019 0x10003b000400030010000a0006000100060019
0xe003d000400030010000a0006000100060019 0xc000500050003000300020001000000060009 0x1da062f00000015 0x1dc063100000015
0x62e0630063200000015 0x1d0063500000015 0x4e063700000015 0x6340636063800000015
0x1da01d6063901b100120011000f000200010005000e 0x5c063b00000015 0x1d4063d00000015 0x63a063c063e00000015
0x1db00b9064200000015 0x643064500000015 0x5a064700000015 0x1d4064900000015 0x6460648064a00000015 0x1dc064d00000015
0x58064f00000015 0x64c064e065000000015 0x1da01c601c001b50012000c0008000300010005000e
0x5d701c601c201b90012000c0009000400010005000e 0x92065300000015 0x1c6065500000015 0x6520654065600000015
0x1e0065900000015 0x94065b00000015 0x282087d00000015 0x94087f00000015 0x2850095087e00000015 0x87f088100000015
0x87c087e088000000015 0x25e088300000015 0x38088500000015 0x8820884088600000015 0xa0088900000015 0x26a088b00000015
0x888088a088c00000015 0x26d009f088e00000015 0x88f089100000015 0xa0089300000015 0x27a089500000015 0x27b009f089400000015
0x895089700000015 0x8920894089600000015 0xa0089900000015 0x280089b00000015 0x898089a089c00000015 0x28500a1089e00000015
0x89f08a100000015 0x285009f08a200000015 0x8a308a500000015 0x3440a9700000015 0xa940a960a9800000015
0x34c0a6d03430010000a0009000200080005000e 0x34a0a7303450010000a0009000200080005000e
0x3420a73034d0010000a0009000200080005000e 0x34500b10a9a00000015 0xa9b0a9d00000015 0x34b00b10a9e00000015
0xa9f0aa100000015 0x20aa300000015 0x3500aa500000015 0xaa20aa40aa600000015 0xa00aa900000015 0x3440aab00000015
0xaa80aaa0aac00000015 0x3460342033e009b000c000a0009000800080005000e 0xa61034a000e034500120010000a000800080005000e
0x33e0aaf00000015 0xcc0ab100000015 0xaae0ab00ab200000015 0xcc0ab500000015 0x3500ab700000015 0xab40ab60ab800000015
0x140a67035d0001000a00080001001700080006000f 0xaa7035e0a7c03e7001100100000001800080006000f
0x2d40cab043700010013000500000021000d0006000f 0x4140434034903e70012000800010021000d0006000f 0x5780cad00000015
0x4420caf00000015 0xcac0cae0cb000000015 0x3e00444044d00010012000c00010022000e0006000f 0x920cb300000015
0x940cb500000015 0xcb20cb40cb600000015 0x4500cb900000015 0x9a0cbb00000015 0xcb80cba0cbc00000015
0xcb704580a1603e7001100050000001e000f0006000f 0x27c034a01a300040001000000100004000d
0x27c01a0034d00040001000000100004000d 0x2e001a003ab00060001000000100004000d 0x3d201d2022b00030002000000100004000d
0x2b0022c00050003000000100004000d 0x22c02b300050003000000100004000d 0x2de045e022b00060003000000100004000d
0x2e0045c022d00060003000000100004000d 0x2de022c045d00060003000000100004000d 0x2e0022a045f00060003000000100004000d
0x45e022c02e100060003000000100004000d 0x45c022a02df00060003000000100004000d 0xe150e0f05910011000e000b000900110005000e
0xe1b0e09058f0011000e000b000900110005000e 0xe390e21059300130011000f000900110005000e
0xe330e27059500130011000f000900110005000e 0x727049c045f0001001000020000001500110006000f
0xdab04a002310001001000020000001600110006000f 0x410049e045f00010010000d0000001600110006000f
0xbbf0e3f04a500010013000a0001001700110006000f 0x6e04a60e4c00010011000a0000001800110006000f
0x28009e904a903e7000500030001001900110006000f 0x1d6028004b10001000300010000001b00110006000f
0x62904ae03e70001000c00010000001b00110006000f 0x28003e604b30001000c00030000001c00110006000f
0x37c04b20e4803e7001200090001001c00110006000f 0xa9304b40b3803e7000900080001001e00110006000f
0x35004b60bd80001000a00080001001f00110006000f 0x35004b8049303e7001200080001002100110006000f
0x89d04be02e30001000500030000002200110006000f 0xab904c003ad03e7000a00080000002300110006000f
0x2e601aa03b100060001000000120004000d 0x3b001a802e700060001000000120004000d 0x44601dc02e900060002000000120004000d
0x3800322041300050002000100120004000d 0x4120320038100050002000100120004000d 0x446041204c900060005000200120004000d
0x1bc160900000015 0x234160b00000015 0x1608160a160c00000015 0x22a022c160e00000015 0x27b0219161000000015
0x1611161300000015 0x27b022f161400000015 0x1615161700000015 0x210161900000015 0x3e2161b00000015 0x1618161a161c00000015
0x2de161f00000015 0x2e0162100000015 0x161e1620162200000015 0x1623161d14c50001000c00050010000200000006001f
0x210162500000015 0x45c162700000015 0x16241626162800000015 0x467020f162a00000015 0x162b162d00000015 0x2de162f00000015
0x2e0163100000015 0x162e1630163200000015 0x163314cc162c0001001300050010000200000006001f 0x230163500000015
0x18731580186c03e70012000c0005000200030006001f 0x2e30225187400000015 0x1875187700000015 0x2d6187900000015
0x22e187b00000015 0x1878187a187c00000015 0x187d1582187603e70011000d0005000200030006001f 0x226187f00000015
0x2e6188100000015 0x187e1880188200000015 0x2d50233188400000015 0x1885188700000015
0x18831584188603e70012000d0005000200030006001f 0x234188900000015 0x2ec188b00000015 0x1888188a188c00000015
0x238188f00000015 0x2e6189100000015 0x188e1890189200000015 0x1893188d159f03e7001300120005000200030006001f
0x194189500000015 0x22e189700000015 0x18941896189800000015 0x1899153a01a503e7000200000011000200030006001f
0x1d615eb153f03e7000200010011000200030006001f 0x14ef1b9100000015 0x15111b9300000015 0x151f1b9500000015
0x15311b9700000015 0x1b8f1b9900000015 0x37f1b9f00000015 0x3911ba100000015 0x36f1ba300000015 0x3951ba500000015
0x3b003b21bba00000015 0x2d002d21bbc00000015 0x15351bbf00000015 0x15371bc100000015 0x15391bc300000015 0x1c91bc500000015
0x3f31bc700000015 0x3f91bc900000015 0x2731bcb00000015 0x3fb1bcd00000015 0x3fd1bcf00000015 0x153e15401be000000015
0x1be119111be200000015 0x155615581be400000015 0x1be519131be600000015 0x1be71be900000015
0x37510d50004000000060002000900050010 0x2c710d70006000200010000000900050010 0x31910d90001000000060002000900050010
0x2c710db0006000400010000000900050010 0x33f10dd0001000000060004000900050010 0x37510df0006000400010002000900050010
0x33f10e10001000200060004000900050010 0x10e010de10dc10da10d810d610d410d210d010ce10cd00000011
0x37910e50004000300050000000900050010 0x21910e70005000000040003000900050010 0x26b10e70005000000040003000900050010
0x10e610e410e300000011 0x19d10eb0001000300060000000900050010 0x37f10ed0006000000010003000900050010
0x26d10ef0004000300060000000900050010 0x37f10f10006000000040003000900050010 0x26d10f30004000300010000000900050010
0x33f10f50001000000040003000900050010 0x2c710f70004000600010000000900050010 0x33f10f90001000000040006000900050010
0x37f10fb0004000600010003000900050010 0x33f10fd0001000300040006000900050010
0x10fc10fa10f810f610f410f210f010ee10ec10ea10e900000011 0x10c610b900b1002d008d00220050000900030012
0x10c610bb00b1002d008c008a00260050000900030012 0x38513630001000000040005001300050010
0x46713650004000500010003001300050010 0x38513670001000300040005001300050010
0x1366136413621360135e135c135a135813561354135300000011 0x1352135100520050005100a5001300030012
0x135213390051005000a5001300030012 0xea40bee0bee0a4c0ea80ea0136900010003000400000014000000000007002a
0x136800890002000000a700000014000000060029 0x46d13730001000300050000001500050010 0x38d13750005000000010003001500050010
0x46d13770004000300050000001500050010 0x28913790005000000040003001500050010 0x33d137b0004000300010000001500050010
0x289137d0001000000040003001500050010 0x38d137f0004000500010000001500050010 0x28913810001000000040005001500050010
0x38d13830004000500010003001500050010 0x46d13850001000300040005001500050010
0x138413821380137e137c137a1378137613741372137100000011 0x46d13890004000300050000001500050010
0x4cb138b0005000000040003001500050010 0x138a1388138700000011 0x38b138f0001000200050000001500050010
0x41f13910005000000010002001500050010 0x2f513930006000200050000001500050010
0x1d7a1d990006000500010002000100050007000000080027 0x1d7c1d9b0001000200060005000100050007000000080027
0x1d9a1d981d961d941d921d901d8e1d8d0005000100050007000000050028
0x1d8c19f81d8a1d881d861d841d821d801d7e03e70080000b00010005000700060018
0x1dcc1db71dba1dbe1dc61dc21dcf000100040002000000ea000100000007002a
0x1dce1a021db01dae1daa1da81da61da41da203e700000054000000ea000100060029 0xfda000103e7000200000005000100060014
0x9b0ff8000403e7000c00000007000100060014 0xffa000403e7000300400045000100060014 0x1014000103e7000100000009000200060014
0x101c000403e7000100000014000300060014 0x101e00100001000500140016000300060014 0x1036000803e7000200000018000500060014
0x4d1066002003e7001200000038000500060014 0x1068001003e7000300200038000500060014
0xa5106a00800001000c00000098000500060014 0x4d106a008003e7001200000098000500060014
0x1072001003e7000300800098000500060014 0x10ae002003e7000900000060000800060014 0x10b600400001000a00600068000800060014
0x10b8000203e7000700000022000900060014 0x510ba00020001001000000026000900060014 0x10bc002003e7000800040026000900060014
0x10be000203e700070008002a000900060014 0x10c4000203e7000a00100032000900060014"

/-- Rows, chunk 1. -/
noncomputable def rowsONEH1 : List Nat := nats% "
0x3c001300050003000600030001000000060009 0x3a001500050003000600030001000000060009
0x26003300030000000700030001000000060009 0x38002b00060003000500030001000000060009
0x36002d00060003000500030001000000060009 0x2c003700060003000500030001000000060009
0x2a003900060003000500030001000000060009 0x4b004900000016 0x57005500000016 0x5b005900000016 0x56006300000015
0x5e006500000015 0x620064006600000015 0xc006900000015 0xa006b00000015 0x68006a006c00000015
0x6d0067005b00030001000400020001000000060009 0x56007300000015 0x6e007500000015 0x720074007600000015 0x14007900000015
0x5a007b00000015 0x78007a007c00000015 0x7d0077000d00060001000400020001000000060009
0x5a000a005400060000000400020001000000060009 0x658065a065c00000015 0x1c700a1065e00000015 0x65f066100000015
0x9c066300000015 0x1d4066500000015 0x6620664066600000015 0x1da066900000015 0x1dc066b00000015 0x668066a066c00000015
0x1c700cb067000000015 0x671067300000015 0x1ba01e201b503e7000500030001001500010006000f
0x1da01e401c303e7001200090001001600010006000f 0x5eb01e6005903e7000300010001001800010006000f
0x9c060101e903e7000c00010001001800010006000f 0x66d01ee01c700010012000c0001001a00010006000f
0x1b401f20001000300010000001b00010006000f 0x1ba01f201b10001000500020001001b00010006000f
0x1d601f205e40001001100020001001b00010006000f 0x1c601f401b50001000c00030000001c00010006000f
0x60d061301f703e7000500020000001e00010006000f 0x61d01f6061603e7001200080001001e00010006000f
0x1d601f801bb03e7001100050000001f00010006000f 0x63301fa062c00010012000c0001002000010006000f
0x1ba065d01ff0001001300050000002100010006000f 0x58208a700000015 0x27c08a900000015 0x8a608a808aa00000015
0x26a08ad00000015 0x9c08af00000015 0x8ac08ae08b000000015 0x9c08b300000015 0x28208b500000015 0x8b208b408b600000015
0x276026c02680273000d000c0009000800030005000e 0x27c0276026807e60010000d0009000800030005000e
0x27607e30268027b0010000d0009000800030005000e 0x8b7027c0272026d00120010000c000900030005000e
0x2840276026a027b00120010000d000900030005000e 0x27b00af08b800000015 0x8b908bb00000015
0x25e028803e7000500030001001500030006000f 0x276028a027b00010010000d0000001600030006000f
0x8630803028d03e7001000070000001800030006000f 0x869028c080603e7001000090000001800030006000f
0x26a084902910001000a00090000001900030006000f 0x26a029208420001000a00090000001900030006000f
0x8530292084c03e7001000090000001900030006000f 0x2700290028100010011000a0000001900030006000f
0x83f029103e7000500030001001900030006000f 0x33e03620a9c0001000a00090000001900080006000f
0x3420350036100010011000a0000001900080006000f 0x33e034c036703e7001000090000001a00080006000f
0x33e0364034b03e7001000090000001a00080006000f 0x340035803650001001400090000001a00080006000f
0x33e0368008d03e7000900080001001c00080006000f 0x340019c026d00040001000000090004000d 0x378032c00050003000100090004000d
0x3700384034100060004000100090004000d 0x36e0340038500060004000100090004000d 0x3860340037100060004000100090004000d
0x51e0abb00000015 0x37c0abd00000015 0xaba0abc0abe00000015 0x51e0ac100000015 0x51c0ac300000015 0xac00ac20ac400000015
0x51e0ac700000015 0x3820ac900000015 0xac60ac80aca00000015 0x60acd00000015 0x80acf00000015 0xacc0ace0ad000000015
0x37002c4019b000a00050002000000090005000e 0x2e0ad300000015 0x34c031a03e500040002000100100004000d
0x378031c040b00050002000100100004000d 0x378033100050003000100100004000d 0x378033200050003000100100004000d
0x466034c03ab00060004000100100004000d 0x40a03d400050003000200100004000d 0x46403e2043d00060004000200100004000d
0x43e040a046b00060005000200100004000d 0x460045100050004000300100004000d 0x460044e00050004000300100004000d
0x45c046a00060005000300100004000d 0x45c046900060005000300100004000d 0x80cbf00000015 0x22a0cbf00000015 0x60cc100000015
0x22c0cc100000015 0xcbe0cc00cc200000015 0xcc301d2001000020001000000100005000e 0x80cc500000015 0x27c0cc700000015
0xcc40cc60cc800000015 0x46208c501d401a1001200040001000000100005000e 0x80ccb00000015 0x2e00ccd00000015
0xcca0ccc0cce00000015 0x4c204c800060005000400120004000d 0x462069b01dd001000020001000000120005000e
0x7bd01da01aa02e9000500030001000000120005000e 0x4600c5101db0010000d0001000000120005000e
0x46201da0c500010000d0001000000120005000e 0xc4b01da04610010000d0001000000120005000e
0xd39041402350010000d0002000000120005000e 0xd39023204130010000d0002000000120005000e
0x46202b404130010000d0004000000120005000e 0x53b03210e6800000015 0xe690e6b00000015
0x3b00acb032001ab000a00090006000000120005000e 0x46203b20b080010000a0009000000120005000e
0x3b20b0f04610010000a0009000000120005000e 0x4c804620381001400100009000000120005000e
0x460038004c9001400100009000000120005000e 0xacb095501da0bd0000a00090005000100120005000e
0xdff03b001da09580011000a0005000100120005000e 0x5380e7100000015 0x3b00e7300000015 0xe700e720e7400000015
0x53701dd0e7600000015 0xe770e7900000015 0x4140e7b00000015 0x4e0e7d00000015 0x3a8163700000015 0x16341636163800000015
0x228163b00000015 0x45c163d00000015 0x163a163c163e00000015 0x44f022f164000000015 0x1641164300000015
0x163f14da164200010011000f0010000200000006001f 0x22c164500000015 0x45c164700000015 0x16441646164800000015
0x22c164b00000015 0x464164d00000015 0x164a164c164e00000015 0x238164f14df0001001300100010000200000006001f
0x164f14e002370001001300100010000200000006001f 0x467022f165000000015 0x1651165300000015 0x45c165500000015
0x236165700000015 0x16541656165800000015 0x165914e416520001001300110010000200000006001f 0x2b102af165a00000015
0x165b165d00000015 0x40c165f00000015 0x1603154217fe03e7000500010011000200030006001f
0x181d155002e303e7000500020011000200030006001f 0x22e189b00000015 0x212189d00000015 0x189a189c189e00000015
0x189f1552031f03e7000600020011000200030006001f 0x22618a100000015 0x23018a300000015 0x18a018a218a400000015
0x18a5040e155903e7000d00020011000200030006001f 0x22e023018a600000015 0x1629156c178803e7001000050011000200030006001f
0x2e3023118a800000015 0x18a918ab00000015 0x23018ad00000015 0x45418af00000015 0x18ac18ae18b000000015
0x18b11588022903e70011000f0011000200030006001f 0x183f1550023103e7000500020011000500030006001f
0x210155c18aa03e7001100020011000500030006001f 0x2e418b300000015 0x25e18b500000015 0x18b218b418b600000015
0x18b71560027f03e7000500030011000500030006001f 0x2e418b900000015 0x155d1beb00000015 0x155f1bed00000015
0x191518a71bee00000015 0x1bef1bf100000015 0x2311bf100000015 0x24b1bf700000015 0x24a1bf41bf600000015 0x20f1bf900000015
0x191718051bfa00000015 0x1bfb1bfd00000015 0x24f1bff00000015 0x2511c0100000015 0x2531c0300000015 0x1c051c0700000015
0x1bf71bf30002000000000002000300050025 0x1be31c1300000015 0x15511c1500000015 0x15531c1700000015 0x15551c1900000015
0x155b1c1b00000015 0x155f1c1d00000015 0x2311c1f00000015 0x1bef1c2100000015 0x1bf51c2300000015 0x24b1c2500000015
0x10cc10b900b1002d008b00220054000900030012 0x10e810bf00b1002c002a008d002a0058000900030012
0x10e210b900b1002b008d0022007a000900030012 0x10e210bd00b1002b008c008a0026007a000900030012
0x3ad11030004000300060000000a00050010 0x21d11050006000000040003000a00050010 0x26f11050006000000040003000a00050010
0x11041102110100000011 0x19f11090001000300050000000a00050010 0x3ab110b0005000000010003000a00050010
0x21f110d0004000300050000000a00050010 0x271110d0004000300050000000a00050010 0x3ab110f0005000000040003000a00050010
0x21f11110004000300010000000a00050010 0x27111110004000300010000000a00050010 0x34311130001000000040003000a00050010
0x2ad11150004000500010000000a00050010 0x34311170001000000040005000a00050010 0x3ab11190004000500010003000a00050010
0x343111b0001000300040005000a00050010 0x111a11181116111411121110110e110c110a1108110700000011
0x110010ff00cb006f0013004200e7000a00030012 0x110610ff00cb006f0013004200a5000a00030012
0x11210004000200050000000d00050010 0x27711230005000000040002000d00050010 0x41f13950005000000060002001500050010
0x2f513970006000200010000001500050010 0x1e313990001000000060002001500050010 0x32713990001000000060002001500050010
0x2f5139b0006000500010000001500050010 0x38b139d0001000000060005001500050010 0x41f139f0006000500010002001500050010
0x38b13a10001000200060005001500050010 0x13a0139e139c139a13981396139413921390138e138d00000011
0x1370136d00b9005300b700550011005a001500030012 0x1386136d00b9005300b500550011007a001500030012
0x138c136f00b90052005000b700550051000b001500030012 0x136b00b9005100b7005700110008001500030012
0x138c136d00b9005100b700550011000b001500030012 0x3b913a90006000500030001001600050010
0x4a113a90006000500030001001600050010 0x47113ab0003000100060005001600050010 0x13aa13a813a700000011
0x13a613a3004700b700a70091002100fd001600030012 0x4a113b30006000500040003001600050010
0x47113b50004000300060005001600050010 0x13b413b213b100000011 0x13b013af0046004400b700a700910061009d001600030012
0x28b13b90004000300050000001600050010 0x47313bb0005000000040003001600050010 0x10fe000203e7000700000042000a00060014
0x111c00010001000100000081000d00060014 0x1124000103e7000100800091000d00060014 0x113200010001000200000003001000060014
0x114a000103e7000200020003001000060014 0x61114c00020001000700000007001000060014 0x114e000103e7000200020007001000060014
0x115000010001000200040007001000060014 0x115200010001000200100013001000060014 0x121400020001000700420043001000060014
0x121600020001000700400043001000060014 0x5f121800020001000700440047001000060014
0x60005e121800060001000700440047001000060014 0xab121a000103e7000200420047001000060014
0x47121a00400001000800420047001000060014 0x460044121a00410001000800420047001000060014
0x51121a004003e7001300420047001000060014 0x520050121a004103e7001300420047001000060014
0x61121c00020001000700400047001000060014 0x12cc0002000100070000000a001100060014 0x12e40008000100020004000e001100060014
0x1304002000010008000000a0001200060014 0xa100951334000800010005000000a8001200060014
0x491336002003e7000800a000a8001200060014 0x271336008003e7000d00a000a8001200060014"

/-- Rows, chunk 2. -/
noncomputable def rowsONEH2 : List Nat := nats% "
0x56007f00000015 0x3e008100000015 0x55003f008000000015 0x81008300000015 0x7e0080008200000015 0x550041008400000015
0x85008700000015 0x5a000a008600060003000400020001000000060009 0x58000c008200060003000400020001000000060009
0x5a0083000d00060003000400020001000000060009 0xa0083005900060003000400020001000000060009 0x8d008b00000016
0x95009300000016 0x14000c0098006f00040003000600020001000000060009 0xc00700014009700040003000600020001000000060009
0xa1009f00000016 0x54001200060001000400030001000000060009 0xa900a700000016 0xac002a00050001000700030001000000060009
0xac002d00050001000700030001000000060009 0x2a00af00050001000700030001000000060009
0x5400b500050000000500040001000000060009 0x140054005300060004000400030001000000060009
0x140050005400060004000400030001000000060009 0xbb00b900000016 0x1dc01fc01c103e7001200080001002100010006000f
0x1dc020201c700010012000c0001002200010006000f 0x1ca0200064400010012000d0001002200010006000f
0x1ca0204066e0001000d000c0001002300010006000f 0x1dc020601c700010012000c0001002300010006000f
0x20c022c00050003000000020004000d 0x20e023000060003000000020004000d 0x2360208020f00060004000000020004000d
0x22c000801b3001000020001000000020005000e 0x22c01b00007001000020001000000020005000e
0x801b0022b001000020001000000020005000e 0x8067500000015 0x6067700000015 0x20f0007067600000015 0x677067900000015
0x6740676067800000015 0x51e067b00000015 0x22c067d00000015 0x67a067c067e00000015 0x8068100000015 0x21c068300000015
0x6800682068400000015 0x8068700000015 0x220068900000015 0x6860688068a00000015
0x26a0294027b03e7001000090000001a00030006000f 0x27e029608ba03e7001100100000001a00030006000f
0x7f70280029b0001001100050001001b00030006000f 0x7f70298027f0001001100050001001b00030006000f
0x26a080d029d03e7001200090001001c00030006000f 0x887087b029f03e7001100050000001e00030006000f
0x26c02a0085603e7001200090001002100030006000f 0x25e02a400a10001000500030000002200030006000f
0x801b802b1001000040001000000040005000e 0x2a9000708bc00000015 0x8bd08bf00000015 0x52008c100000015 0x2b208c300000015
0x8c008c208c400000015 0x53102b108c600000015 0x8c708c900000015 0x2b208cb00000015 0x55408cd00000015
0x8ca08cc08ce00000015 0x5608d100000015 0x2a808d300000015 0x8d008d208d400000015 0xa008d700000015 0x2b208d900000015
0x8d608d808da00000015 0x300ad500000015 0xad20ad40ad600000015 0x19a0ad900000015 0x300adb00000015 0xad80ada0adc00000015
0x37900250ade00000015 0xadf0ae100000015 0x37602180ae00010000d0002000000090005000e 0x300ae300000015 0x2e0ae500000015
0xae20ae40ae600000015 0x300ae900000015 0x2e0aeb00000015 0xae80aea0aec00000015
0xaed0add052d001100090004000000090005000e 0xae70ad7052f001100090004000000090005000e
0x3400318019d000900080006000000090005000e 0x300aef00000015 0x2e0af100000015 0xaee0af00af200000015 0x300af500000015
0x2e0af700000015 0xaf40af60af800000015 0x37e037a032d001100100007000000090005000e
0x378036e00110010000a0009000000090005000e 0x51e0cd100000015 0x45e0cd300000015 0xcd00cd20cd400000015 0x80cd700000015
0x60cd900000015 0xcd60cd80cda00000015 0x1b0cdd00000015 0x1a20cdf00000015 0xcdc0cde0ce000000015 0x1d3000f0ce200000015
0xce30ce500000015 0x100ce700000015 0x1d40ce900000015 0xce60ce80cea00000015 0x3ab00090cec00000015 0xced0cef00000015
0x80cf100000015 0x3a80cf100000015 0x60cf300000015 0xcf00cf20cf400000015 0x51e0ceb0ce10cee0010000a0001000000100005000e
0x80cf700000015 0x60cf900000015 0xcf60cf80cfa00000015 0x40a0cfd00000015 0xe7a0e7c0e7e00000015 0x4c40e8100000015
0xba0e8300000015 0xe800e820e8400000015 0x4c2046002840055001300120010000300120005000e 0x58502e90e8600000015
0xe870e8900000015 0x4c300930e8a00000015 0xe8b0e8d00000015 0x2e80e8f00000015 0x380e9100000015 0xe8e0e900e9200000015
0x4440bd10ac502e7000e000a0009000500120005000e 0x51e0e6d0e750e880012000e000a000500120005000e
0x4600bed09190e6e00130010000a000500120005000e 0x4c203b202e804c900140013000a000500120005000e 0xa00e9500000015
0x4c60e9700000015 0xe940e960e9800000015 0xe99041202e800140012000d000500120005000e
0xe03b00a61046300120010000a000800120005000e 0x4c2003c04600353001300120010000800120005000e
0x4620412038000120010000d000900120005000e 0xe6f046003b00011001300120010000a00120005000e
0x2e804ca028503e7000500030001001500120006000f 0x40a166100000015 0x165e1660166200000015
0x40a14c2165c0001000d00040010000400000006001f 0x37a166500000015 0x378166700000015 0x16641666166800000015
0x34b02af166a00000015 0x166b166d00000015 0x166314ce166c0001000d00080010000400000006001f 0x46702b5166e00000015
0x166f167100000015 0x460167300000015 0x462167500000015 0x16721674167600000015
0x167714e616700001001300120010000400000006001f 0x2e0167900000015 0x2de167b00000015 0x1678167a167c00000015
0x2d6167f00000015 0x27c168100000015 0x167e1680168200000015 0x2e0168500000015 0x2de168700000015 0x16841686168800000015
0x168914c802d50001001000050010000d00000006001f 0x2d018bb00000015 0x18b818ba18bc00000015
0x18bd156803e703e7000c00050011000500030006001f 0x2e302d518be00000015 0x18bf18c100000015
0x40e156a18c003e7000d00050011000500030006001f 0x2e418c300000015 0x35018c500000015 0x18c218c418c600000015
0x18c7157402c303e7001100080011000500030006001f 0x2c81578175c03e70011000a0011000500030006001f 0x3e702e318c800000015
0x18c918cb00000015 0x2d0157e18ca03e70011000c0011000500030006001f 0x45f02db18cc00000015 0x18cd18cf00000015
0x179d158618ce03e70010000f0011000500030006001f 0x2e818d100000015 0x45c18d300000015 0x18d018d218d400000015
0x45f02e718d600000015 0x18d718d900000015 0x18d517a3159103e7001200100011000500030006001f
0x17a3159218d803e7001200100011000500030006001f 0x2e418db00000015 0x1bfb1c2700000015 0x20f1c2700000015
0x24f1c2900000015 0x2511c2b00000015 0x2531c2d00000015 0x2521c041c2c00000015 0x156215641c4a00000015
0x1c4b191d1c4c00000015 0x1bbd191f1c4e00000015 0x3fe04001c5000000015 0x1c5119211c5200000015
0x1c54022300100002006c0003002c 0x1c5606fe00090002006c0003002c 0x1c58022300030002006c0003002c
0x1c5a06fa00080002006c0003002c 0x1c4d1c5d00000015 0x15731c5f00000015 0x157d1c6100000015 0x15811c6300000015
0x2231c6500000015 0x3e71c6700000015 0x3f91c6900000015 0x1c4f1c6b00000015 0x1c531c6d00000015 0x4031c6f00000015
0x11221120111f00000011 0x111e112500c900ba00b8002900910084000d00030012 0x3df11290006000200040000000d00050010
0x2d5112b0004000000060002000d00050010 0x112a1128112700000011 0x411112f0006000500040003000d00050010
0x41311310004000300060005000d00050010 0x1130112e112d00000011 0x1126111d00c900b9002900810014000d00030012
0x112c111d00c900b900270081009d000d00030012 0x37911370001000200050000001000050010 0x1d311390005000000010002001000050010
0x46b113b0006000200050000001000050010 0x1d3113d0005000000060002001000050010 0x3ab113f0006000200010000001000050010
0x1d311410001000000060002001000050010 0x3ab11430006000500010000001000050010 0x2b111450001000000060005001000050010
0x3ab11470006000500010002001000050010 0x37911490001000200060005001000050010
0x11481146114411421140113e113c113a11381136113500000011 0x22d11570004000300060000001000050010
0x27d11570004000300060000001000050010 0x45d11570004000300060000001000050010 0x46511570004000300060000001000050010
0x13ba13b813b700000011 0x13b013a5004500b700a700910021009d001600030012
0x13b613ad004500b600b400a9009100310085001600030012 0x13b613a5004500b500a9009100210085001600030012
0x13bd00bf00b30059005500120040001900030012 0x47b13cd0006000500040003001900050010 0x4ab13cd0006000500040003001900050010
0x4d313cf0004000300060005001900050010 0x13ce13cc13cb00000011 0x4f313d30006000500040001001900050010
0x39113d50004000100060005001900050010 0x13d413d213d100000011 0x13ca13c700bf00b200b00059005500320062001900030012
0x13d013c900bf00b200b00059005500320060001900030012 0x13ca13bf00bf00b10059005500120062001900030012
0x13d013bd00bf00b10059005500120060001900030012 0x1ed13dd0003000200050000001900050010
0x42513dd0003000200050000001900050010 0x47b13df0005000000030002001900050010 0x1ed13e10006000200050000001900050010
0x42513e10006000200050000001900050010 0x2fd13e30005000000060002001900050010 0x1ed13e50006000200030000001900050010
0x3d913e50006000200030000001900050010 0x2fd13e70003000000060002001900050010 0x133800100001000300000050001300060014
0x1350001003e7000300500051001300060014 0x136a000103e7000100000011001500060014 0x136c00010001000100100011001500060014
0x136e001003e7000300500051001500060014 0x13a200010001000400000021001600060014 0x13a4000103e7000400200021001600060014
0x13ac001003e7000300300031001600060014 0x13ae00200001000900600061001600060014 0x13bc00020001000a00000012001900060014
0x13be000203e7000a00100012001900060014 0x13c0000203e7001100120013001900060014 0x13c200010001000200100013001900060014
0x13c400100001000500140016001900060014 0x13c6000203e7000a00100032001900060014 0x13c800020001000a00200032001900060014
0x13d600100001001300900092001900060014 0x13d800020001001400800092001900060014 0x141c00020001000900000082001a00060014
0x141e000203e7000900800082001a00060014 0x5142000020001001000000086001a00060014 0x142200800001000d00840086001a00060014
0x14300004000100010008000c001b00060014 0x14480004000100030008002c001b00060014 0x146000040001000300000024001c00060014"

/-- Rows, chunk 3. -/
noncomputable def rowsONEH3 : List Nat := nats% "
0xbf00bd00000016 0x5600c100000015 0xa000c300000015 0xc000c200c400000015 0xc500b800bd00060000000700040001000000060009
0x5600be00b300050001000700040001000000060009 0xb800bc00050004000700040001000000060009
0x94009e00060000000700050001000000060009 0x1400cf00000015 0x1200d100000015 0xce00d000d200000015
0xc800d300ab00030000000700060001000000060009 0x400dd00000015 0xab000500dc00000015 0x200df00000015 0xdd00e100000015
0xdc00de00e000000015 0xe10096003b00050003000600030002000000060009 0xe1003c009900050003000600030002000000060009
0x98003a00e000050003000600030002000000060009 0x9400b500060000000500040002000000060009
0x9400b600060000000500040002000000060009 0x400e300000015 0xb400e500000015 0xe200e400e600000015 0x230068d00000015
0x8068f00000015 0x68c068e069000000015 0x22f0007069200000015 0x693069500000015 0x6069700000015 0x8069900000015
0x6960698069a00000015 0x6069d00000015 0x8069f00000015 0x69c069e06a000000015 0x2206a300000015 0x2406a500000015
0x6a206a406a600000015 0x2206a900000015 0x2406ab00000015 0x6a806aa06ac00000015 0x2406af00000015 0x2206b100000015
0x6ae06b006b200000015 0x2406b500000015 0x2206b700000015 0x6b406b606b800000015 0x2406bb00000015 0x2206bd00000015
0x58102b108dc00000015 0x8dd08df00000015 0x2b5003b08e000000015 0x8e108e300000015 0x2c8019800060001000000050004000d
0x26001ba02d300040002000000050004000d 0x2d001ba025f00040002000000050004000d 0x2dc0210026100040003000000050004000d
0x2da020e025f00040003000000050004000d 0x20e02e500060003000000050004000d 0x2e8026002ab00050004000000050004000d
0x2ea025e00060004000000050004000d 0x2c802ec02c100060004000100050004000d 0x2ca02ea02c300060004000100050004000d
0x2d402ce02df00050003000200050004000d 0x2de02e802db00050004000300050004000d 0x2de02dc02e700050004000300050004000d
0x2e002da02e900050004000300050004000d 0x2e402de02f100060005000300050004000d 0x2ee02e602eb00060005000400050004000d
0x2de067901bb001000020001000000050005000e 0x2e001ba0678001000020001000000050005000e
0x2e001ba08be001000040001000000050005000e 0x2d402ce01bb000d000b0001000000050005000e 0x808e500000015 0x2e0afb00000015
0x300afd00000015 0xafa0afc0afe00000015 0x2e0b0100000015 0x300b0300000015 0xb000b020b0400000015
0x37a0389001400100009000000090005000e 0x381000f0b0600000015 0xb070b0900000015 0x100b0b00000015 0x3820b0d00000015
0xb0a0b0c0b0e00000015 0x460b1100000015 0x36e0b1300000015 0xb100b120b1400000015 0x37a0b1700000015 0x440b1900000015
0xb160b180b1a00000015 0x37900470b1c00000015 0xb1d0b1f00000015 0x37c0b2100000015 0x440b2300000015 0xb200b220b2400000015
0x140b2700000015 0x120b2900000015 0x60cff00000015 0xcfc0cfe0d0000000015 0xd0101d20010000d0001000000100005000e
0x80d0300000015 0x43c0d0500000015 0xd020d040d0600000015 0x43f00070d0800000015 0xd090d0b00000015 0x4500d0d00000015
0x60d0f00000015 0xd0c0d0e0d1000000015 0x80d1300000015 0x60d1500000015 0xd120d140d1600000015 0x60d1900000015
0x80d1b00000015 0xd180d1a0d1c00000015 0x4600d1f00000015 0x80d2100000015 0xd1e0d200d2200000015 0x46b00070d2400000015
0xd250d2700000015 0x378022c01a3001000090002000000100005000e 0x378022c01a0001000090002000000100005000e 0x100d2900000015
0x414046004cd00010010000d0000001600120006000f 0x7930db104cf0001001000020000001700120006000f
0xde704ce08e20001001000040000001700120006000f 0xb690d7504d103e7001000090000001800120006000f
0x651082d04d103e7000300010001001800120006000f 0xb4f0dc304d303e7001000090000001900120006000f
0x3b004d4049300010011000a0000001900120006000f 0x3b004c804d300010014000a0000001900120006000f
0x49404d404c903e7001400110000001900120006000f 0x28409f504d303e7000500030001001900120006000f
0x9ef04d2028503e7000500030001001900120006000f 0x2e804c204d303e7001300050001001900120006000f
0x1dc04d802850001000300010000001b00120006000f 0x949049204d70001001100050001001b00120006000f
0x76704da098003e7000500020000001e00120006000f 0xe930e5704db03e7001100050000001e00120006000f
0x3b004dc04c300010013000a0001001f00120006000f 0xa290e5d04df03e7001100050000002000120006000f
0xe6304de0a2803e7001100050000002000120006000f 0xe7f04de002900010012000d0001002000120006000f
0x88104e002e90001000500030000002100120006000f 0x2e804e208800001000500030000002100120006000f
0x2e604e00e8c0001001300050000002100120006000f 0x2e604e408a40001000500030000002200120006000f
0x2e804e608a00001000500030000002200120006000f 0x37a168b00000015 0x378168d00000015 0x168a168c168e00000015
0x40a040c169000000015 0x414169300000015 0x40c169500000015 0x16921694169600000015
0x1697046014d500010012000d0010000d00000006001f 0x14e70421169800000015 0x1699169b00000015 0x4cc169d00000015
0x14d6169f00000015 0x169c169e16a000000015 0x4ee16a300000015 0x14d416a500000015 0x16a216a416a600000015
0x16a716a1169a002c000000130012000d00050001000000080021 0x14be14b50004000200000003000000050022
0x14bc14c614b90004000300000005000000050022 0x14c414d014b7000600020000000c000000050022
0x14c414d214bf000600040000000c000000050022 0x14d814d1000600040002000e000000050022
0x14ba14cb0006000300000011000000050022 0x14e214c014cb0006000400000011000000050022
0x14dc14e30006000400030013000000050022 0x49218dd00000015 0x18da18dc18de00000015
0x2e818df159903e7001200110011000500030006001f 0x18df159602e703e7001200110011000500030006001f 0x49902e918e000000015
0x18e118e300000015 0x2ec18e500000015 0x49218e700000015 0x18e418e618e800000015
0x18e915a018e203e7001300120011000500030006001f 0x1597045718ea00000015 0x18eb18ed00000015 0x158a18ef00000015
0x4b018f100000015 0x18ee18f018f200000015 0x4d618f500000015 0x158818f700000015 0x18f418f618f800000015
0x18f918f318ec0037000000120011000f00020001000300080021 0x48418fb00000015 0x159818fd00000015 0x18fa18fc18fe00000015
0x159304b5190000000015 0x1901190300000015 0x4da190500000015 0x4051c7100000015 0x1c551c601c7200000015
0x1c731c7500000015 0x1c551c621c7600000015 0x1c771c7900000015 0x1c591c5c1c7a00000015 0x1c7b1c7d00000015
0x1c571c5e1c7e00000015 0x1c7f1c8100000015 0x1c571c621c8200000015 0x1c831c8500000015 0x1c5b1c5e1c8600000015
0x1c871c8900000015 0x1be519251c8c00000015 0x1a07192b1c8e00000015 0x1c8d1c9100000015 0x15671c9300000015
0x157b1c9500000015 0x2251c9700000015 0x4111c9900000015 0x42d1c9b00000015 0x1c8f1c9d00000015 0x42f1c9f00000015
0x4311ca100000015 0x4331ca300000015 0x22b11590006000000040003001000050010 0x27b11590006000000040003001000050010
0x11581156115500000011 0x11541153003d00560054000500130018001000030012 0x11341153003d0056005400050013000b001000030012
0x1d5115d0006000200040000001000050010 0x2df115f0004000000060002001000050010 0x1d511610001000200040000001000050010
0x1a111630004000000010002001000050010 0x1d511650005000200040000001000050010 0x2b111670004000000050002001000050010
0x1d511690003000200040000001000050010 0x22b116b0004000000030002001000050010 0x1d5116d0001000200060000001000050010
0x1a1116f0006000000010002001000050010 0x1d511710005000200060000001000050010 0x2b111730006000000050002001000050010
0x1d511750003000200060000001000050010 0x22b11770006000000030002001000050010 0x1d511790005000200010000001000050010
0x2b1117b0001000000050002001000050010 0x1d5117d0003000200010000001000050010 0x22b117f0001000000030002001000050010
0x11810003000200050000001000050010 0x22b11830005000000030002001000050010 0x47b13e90006000500030000001900050010
0x2fd13eb0003000000060005001900050010 0x47b13ed0006000500030002001900050010 0x42513ef0003000200060005001900050010
0x44913ef0003000200060005001900050010 0x13ee13ec13ea13e813e613e413e213e013de13dc13db00000011
0x1af13f30001000200050000001900050010 0x39113f30001000200050000001900050010 0x42713f50005000000010002001900050010
0x39313f50005000000010002001900050010 0x1ed13f70006000200050000001900050010 0x2ff13f70006000200050000001900050010
0x42713f90005000000060002001900050010 0x4fd13f90005000000060002001900050010 0x1ed13fb0006000200010000001900050010
0x2ff13fb0006000200010000001900050010 0x32913fd0001000000060002001900050010 0x3bf13fd0001000000060002001900050010
0x2bb13ff0006000500010000001900050010 0x39313ff0006000500010000001900050010 0x39114010001000000060005001900050010
0x3bf14010001000000060005001900050010 0x42714030006000500010002001900050010 0x39314030006000500010002001900050010
0x39114050001000200060005001900050010 0x1462000403e7000300200024001c00060014 0x147003e7000000200028001e00050014
0x147800080001000500000048001f00060014 0x147a000803e700050048004c001f00060014 0x148200100001000300000030002100060014
0x1484001003e7000300200030002100060014 0x1486001003e7000300300031002100060014 0x148e001003e7000300200038002100060014
0x149600100001000300000090002200060014 0x1498001003e7000300800090002200060014 0x149a00010001000100100091002200060014
0x14a2001003e7000300800098002200060014 0x14aa004003e70008008000c0002300060014 0x14ac008003e7000c004000c1002300060014
0x51f0000001b
0x51a02ca02c8021e021c00d600d405980596059405920590058e003c003a00380036058c058a058805860094009200a800a6004e004c002c002a004a0048001400120010000e0030002e05340532052e052c0000001b
0x59a01bc01ba01d801d600040002010c010a00ae00ac057e057c00a0009e05760574055c055a0034003205580556004e004c0028002600a400a2054c054a000c000a05420540053e053c00240022000800060000001b"

/-- Rows, chunk 4. -/
noncomputable def rowsONEH4 : List Nat := nats% "
0x5400e900000015 0x8e00eb00000015 0xe800ea00ec00000015 0xed00e700050003000500040002000000060009
0x5200b600060004000500040002000000060009 0x90000200050003000700050002000000060009
0x2008f00050003000700050002000000060009 0x52008f00060004000700050002000000060009 0x2c00ef00000015 0xb400f100000015
0xee00f000f200000015 0xb7002b00f400000015 0xf500f700000015 0xb200f900000015 0xa600fb00000015 0xf800fa00fc00000015
0x9400fd00f600050001000500040003000000060009 0xfd00f3009300050001000500040003000000060009
0x2800b800a100050002000400030002000000060009 0x4e0042002600a900020001000700050003000000060009 0x2800ff00000015
0x38010100000015 0xfe0100010200000015 0xae010500000015 0xa6010700000015 0x6ba06bc06be00000015 0x2406c100000015
0x2206c300000015 0x6c006c206c400000015 0x6c506a70543000d00070002000000020005000e
0x6bf06ad0541000d00070002000000020005000e 0x22c02180195001000090002000000020005000e 0x2206c700000015 0x2406c900000015
0x6c606c806ca00000015 0x2206cd00000015 0x2406cf00000015 0x6cc06ce06d000000015 0x21806d300000015 0xe06d500000015
0x6d206d406d600000015 0x22c06d7021d0010000a0009000000020005000e 0x22b002f06d800000015 0x6d906db00000015
0x230021a06da001100100009000000020005000e 0x6db02180231001100100009000000020005000e 0xe06dd00000015 0x1006df00000015
0x6dc06de06e000000015 0x1006e300000015 0x2d608e700000015 0x8e408e608e800000015
0x2e008e901bd0010000d0001000000050005000e 0x608eb00000015 0x808ed00000015 0x8ea08ec08ee00000015 0x608f100000015
0x808f300000015 0x8f008f208f400000015 0x2de02cc020f0010000b0002000000050005000e
0x2de021002cf0010000b0002000000050005000e 0x2e008f700000015 0x2de08f900000015 0x8f608f808fa00000015 0x2de08fd00000015
0x2e008ff00000015 0x8fc08fe090000000015 0x90102d602110010000d0002000000050005000e
0x8fb02d4020f0010000d0002000000050005000e 0x901020e02d50010000d0002000000050005000e
0x2d602a802df0010000d0004000000050005000e 0x2d402aa02e10010000d0004000000050005000e
0x2f002be02c5001400090007000000050005000e 0x10090300000015 0xe090500000015 0xb260b280b2a00000015 0x8c0b2d00000015
0x3400b2f00000015 0xb2c0b2e0b3000000015 0x37100490b3200000015 0xb330b3500000015 0x37f00490b3600000015
0xb370b3900000015 0x37a0014036f0010000a0009000200090005000e 0x370001403790010000a0009000200090005000e 0xb00b3b00000015
0xb20b3d00000015 0xb3a0b3c0b3e00000015 0x3780b4100000015 0xb20b4300000015 0xb400b420b4400000015
0x38202c4088d03730012000c0005000300090005000e 0x37700550b4600000015 0xb470b4900000015 0x3800b4b00000015
0x560b4d00000015 0xb4a0b4c0b4e00000015 0x3720b5100000015 0x580b5300000015 0xb500b520b5400000015 0xe0d2b00000015
0x22c0d2b00000015 0xd280d2a0d2c00000015 0x3d4022d0010000b0002000000100005000e
0x40a022c00230010000d0002000000100005000e 0x220d2f00000015 0x45c0d3100000015 0xd2e0d300d3200000015 0x4600d3500000015
0x4620d3700000015 0xd340d360d3800000015 0x46602de027b001300050003000000100005000e 0x4640d3b00000015 0x52a0d3d00000015
0xd3a0d3c0d3e00000015 0x100d4100000015 0x2e00d4300000015 0xd400d420d4400000015
0x3aa037a0333000a00090007000000100005000e 0x332045d001100100007000000100005000e
0x45c0b7b034c01a10011000a0008000000100005000e 0x45c002e037b001100100009000000100005000e
0x45c03780031001100100009000000100005000e 0xe0d4700000015 0x100d4900000015
0x28404e604c30001001300030000002200120006000f 0x3ea04e600010012000c0001002200120006000f
0x41204e400b900010012000d0001002200120006000f 0x2ea0238049700060003000000130004000d
0x4180324038700050002000100130004000d 0x4640338038500050003000100130004000d 0x46406a101df001000020001000000130005000e
0xad101e005530467001000090001000000130005000e 0x4e804640387001400100009000000130005000e 0x3b500530e9a00000015
0xe9b0e9d00000015 0x3ec038601de0c84000d000c0009000100130005000e 0x3b4093706e704670010000a0005000200130005000e
0x73f04ea04670001001000020000001500130006000f 0x41804ec046700010010000d0000001600130006000f
0x1404f00e9c00010013000a0001001700130006000f 0xe8504fa041900010012000d0001002200130006000f 0x55501ad0e9e00000015
0xe9f0ea100000015 0x52b03590ea200000015 0xea30ea500000015 0x555033b0ea600000015 0xea70ea900000015
0xddb0bef056c00140010000a000300140005000e 0x41c0326038b00050002000100150004000d
0x16a8020f14bd0208020a000503e703e70005000300030000000200080024
0x16a9022e023014c10208020a0005000003e70011000300030000000200080024 0x16ad16ab000100050000000400040024
0x16aa044f14c702de02e0002103e703e7000f000100050000000200080024
0x16ac14c902de02e0002103e700010010000100050000000200080024 0x14c316af00040000000d0000000000050024
0x16b002b114c3040a040c002103e7000100040001000d0000000200080024 0x14cb16b30005000000110000000000050024
0x14cd16b50005000000130000000000050024 0x37816b700000015 0x37a16b900000015 0x16b616b816ba00000015
0x333032d16bc00000015 0x16bd16bf00000015 0x34416c100000015 0x26616c300000015 0x16c016c216c400000015
0x32b027116c600000015 0x16c716c900000015 0x16c5150416c8000100080003000a000700010006001f 0x32d02b116ca00000015
0x16cb16cd00000015 0x1669151016cc03e7000900040010000700010006001f 0x34c16cf00000015 0x34a16d100000015
0x158e190700000015 0x19041906190800000015 0x190918ff1902003c000000120011001000050001000300080021
0x15461544154f0006000400010001000300050022 0x155a153e15510006000200000002000300050022
0x1576153c156b000600010000000d000300050022 0x158a1587000500040003000f000300050022
0x158c1589000600040003000f000300050022 0x159a15890006000400030011000300050022 0x159c158f0006000500030011000300050022
0x158015850005000400020012000300050022 0x1590158b0005000400030012000300050022
0x159415a0158d0005000400030013000300050022 0x190b0230022e154101d801d60022000003e70002000100010003000200080024
0x190a02e3154301d801d60022000103e70005000100010003000200080024
0x190c154301ba01bc000b03e703e70005000400010003000200080024
0x190d02ea02ec154d01ba01bc000b000000010013000400010003000200080024 0x155d190f0011000000020003000000050024
0x19101549155d153e1540000100010011000100020003000100070024 0x1912153d153b15581556000100010000000d00020003000100070024
0x19140495155f0230022e002203e700010012000100020003000200080024
0x19161551020e0210000b03e703e70005000400020003000200080024
0x191901ba01bc154702c802ca000b0000000100010004000a0003000200080024
0x191802e3157902c802ca000b03e7000100110004000a0003000200080024 0x157f191b00110000000c0003000000050024
0x15891cb500000015 0x158f1cb700000015 0x15971cb900000015 0x159b1cbb00000015 0x159d1cbd00000015 0x2311cbf00000015
0x4af1cc100000015 0x2e31cc300000015 0x4b51cc500000015 0x4b71cc700000015 0x1ce00e660011000d00720003002c
0x1ce204950011001000720003002c 0x1ce40e500011000c00720003002c 0x1ce604950013001100720003002c 0x15811ce900000015
0x158b1ceb00000015 0x15a11ced00000015 0x2331cef00000015 0x4951cf100000015 0x4d91cf300000015 0x2e91cf500000015
0x4db1cf700000015 0x4dd1cf900000015 0x4df1cfb00000015 0x1ce31cea1cfc00000015 0x3a911850001000400060000001000050010
0x1a111870006000000010004001000050010 0x46911890005000400060000001000050010 0x2b1118b0006000000050004001000050010
0x45d118d0003000400060000001000050010 0x22b118f0006000000030004001000050010 0x37b11910005000400010000001000050010
0x2b111930001000000050004001000050010 0x33311950003000400010000001000050010 0x22b11970001000000030004001000050010
0x11990003000400050000001000050010 0x22b119b0005000000030004001000050010 0x37b119d0005000600010000001000050010
0x2b1119f0001000000050006001000050010 0x33311a10003000600010000001000050010 0x22b11a30001000000030006001000050010
0x11a50003000600050000001000050010 0x22b11a70005000000030006001000050010 0x11a90003000100050000001000050010
0x22b11ab0005000000030001001000050010 0x3a911ad0001000400060002001000050010 0x31d11af0006000200010004001000050010
0x46911b10005000400060002001000050010 0x40b11b30006000200050004001000050010 0x45d11b50003000400060002001000050010
0x3bf14050001000200060005001900050010 0x14041402140013fe13fc13fa13f813f613f413f213f100000011
0x42714090004000500020001001900050010 0x3f714090004000500020001001900050010 0x391140b0002000100040005001900050010
0x3c1140d0006000500020001001900050010 0x391140f0002000100060005001900050010 0x3c114110006000500040001001900050010
0x39114130004000100060005001900050010 0x3c114150006000200040001001900050010 0x32914170004000100060002001900050010
0x3f714170004000100060002001900050010 0x4ff14190006000200040005001900050010 0x427141b0004000500060002001900050010
0x3f7141b0004000500060002001900050010 0x141a14181416141414121410140e140c140a1408140700000011
0x140613d900be00bc00b100590055009200e0001900030012 0x13ca13d700be00bc00b10059005500920062001900030012
0x13da13c100bd00b1005b00560054001300f6001900030012 0x13f013c300bd00b1005b00560054001300f4001900030012
0x13da13bd00bd00b1005b0055001200f6001900030012 0x13f013bf00bd00b1005b0055001200f4001900030012
0x13f013c500bd00b1005a00580055001600f4001900030012 0x140613bd00bd00b100590055001200e0001900030012
0x1f114270003000200050000001a00050010"

/-- Rows, chunk 5. -/
noncomputable def rowsONEH5 : List Nat := nats% "
0x1040106010800000015 0x1090103004d00060003000700050003000000060009 0x4400b600050004000600050004000000060009
0xb8010f00000015 0x8e011100000015 0x10e0110011200000015 0x11300b700050002000500040002000000060009 0xb1003f011400000015
0x115011700000015 0x5a011900000015 0x2a011b00000015 0x118011a011c00000015
0x11d008c011600050001000400030002000100060009 0x4011f00000015 0x2b0005011e00000015 0x2012100000015 0x11f012300000015
0x11e0120012200000015 0x40008c012200050003000500030002000100060009 0x8a0123004100050003000500030002000100060009
0x6e00da00060004000600030002000100060009 0x5800bc009b00060002000700040002000100060009 0xbe012500000015 0x2012700000015
0x1240126012800000015 0xe06e500000015 0x6e206e406e600000015 0x21a054905d1022f001100090002000100020005000e
0x22a06e900000015 0x22c06eb00000015 0x6e806ea06ec00000015 0x8e06ef00000015 0x22006f100000015 0x6ee06f006f200000015
0x6cb06b30577000f000d0003000200020005000e 0x6d106b90575000f000d0003000200020005000e 0x21006f500000015
0x20e06f700000015 0x6f406f606f800000015 0x223002d06fc00000015 0x6fd06ff00000015 0x22500a5070000000015
0x701070300000015 0x210070500000015 0x20e070700000015 0x7040706070800000015 0x22c070b00000015 0x4e070d00000015
0x70a070c070e00000015 0x232022e070f001200110010000200020005000e 0x2c6090500000015 0x9020904090600000015
0x2e0090702c90010000a0009000000050005000e 0x2e0090900000015 0x2de090b00000015 0x908090a090c00000015 0x2de090f00000015
0x30091100000015 0x2e0091100000015 0x90e0910091200000015 0x2e2091302c7001100100009000000050005000e
0x91302c402e5001100100009000000050005000e 0x90d02c602e3001100100009000000050005000e 0x2e6091500000015 0xe091700000015
0x9140916091800000015 0x2ef000f091a00000015 0x91b091d00000015 0x2de02c8091c00140010000a000000050005000e
0x2e10045091e00000015 0x91f092100000015 0x2c4092300000015 0x14092500000015 0x9220924092600000015 0x2df0013092800000015
0x5a0b5900000015 0x3820b5b00000015 0xb580b5a0b5c00000015 0x3740b31026d000c00090008000300090005000e 0x5670b5f00000015
0x36e0b6100000015 0xb5e0b600b6200000015 0xb570b6300590011000a0009000300090005000e
0xb5d0378026c001200100009000300090005000e 0x20b6500000015 0x3820b6700000015 0xb640b660b6800000015
0xb69037a026a037300120010000c000300090005000e 0xaff0af905890011000d0009000600090005000e
0xb050af305870011000d0009000600090005000e 0x9c0b6b00000015 0x3820b6d00000015 0xb6a0b6c0b6e00000015 0xcc0b7100000015
0x3840b7300000015 0xb700b720b7400000015 0x218038a01c303e7000200010000001500090006000f
0x717038c037b0001001000020000001500090006000f 0x2c6038c026d03e7000500030001001500090006000f
0x8b10b55038f03e7000c00030001001800090006000f 0xd460d480d4a00000015 0xe0d4d00000015 0x100d4f00000015
0xd4c0d4e0d5000000015 0x100d5300000015 0x4600d5500000015 0xd520d540d5600000015 0x100d5900000015 0xe0d5b00000015
0xd580d5a0d5c00000015 0x100d5f00000015 0x4680d6100000015 0xd5e0d600d6200000015 0xd6303aa00140010000a000000100005000e
0x2de022c01d2027b000500030002000100100005000e 0x450027a022b000f00030002000100100005000e
0x3a80931067f01d5000a00050002000100100005000e 0x3a8067f01d2092a000a00050002000100100005000e 0x460d6500000015
0x45c0d6700000015 0xd640d660d6800000015 0x140d6b00000015 0x4640d6d00000015 0xd6a0d6c0d6e00000015
0x2e007b7063f031b000600050003000100100005000e 0x46e033c038d00050003000100150004000d
0x3b8035a04ef00060004000100160004000d 0x4a00eab00000015 0x560ead00000015 0xeaa0eac0eae00000015
0x2b60420050303e7000d00040000001600160006000f 0x47202b70001001000040000001600160006000f
0x4720eaf050503e7001100100000001900160006000f 0x4cc0506035b03e7001200080001002100160006000f
0x4f0035c03bb00060004000100170004000d 0x9e0eb100000015 0xa00eb300000015 0xeb00eb20eb400000015 0x4cf00b90eb600000015
0xeb70eb900000015 0x42202f60eb50eb80012000d0005000300170005000e 0xa00ebb00000015 0x9e0ebd00000015
0xeba0ebc0ebe00000015 0xebf04ce02f603ef00130012000c000500170005000e 0x3f401e8028f00040002000000180004000d
0x2fa023c04a700060003000000180004000d 0x80ec100000015 0x60ec300000015 0xec00ec20ec400000015 0x16ce16d016d200000015
0x34a16d500000015 0x34c16d700000015 0x16d416d616d800000015 0x2e016db00000015 0x2de16dd00000015 0x16da16dc16de00000015
0x2de16e100000015 0x2e016e300000015 0x16e016e216e400000015 0x16e516d3151503e7000800050010000700010006001f
0x16df16d9151303e7000800050010000700010006001f 0x46016e700000015 0x46216e900000015 0x16e616e816ea00000015
0x2e016ed00000015 0x2de16ef00000015 0x16ec16ee16f000000015 0x16f116eb151903e7001200050010000700010006001f
0x32d031d16f200000015 0x16f316f500000015 0x16bb151e16f403e7000900060010000700010006001f
0x37a152216be03e7000900070010000700010006001f 0x33616f700000015 0x34c16f900000015
0x191c156115691562156403e703e700050003000c0003000100070024
0x191f025e0260156302d002d2000b000003e700030004000c0003000200080024
0x191f025e0260156502d002d2000b0000000100030004000c0003000200080024
0x191e02e3157f02d002d2000b03e7000100110004000c0003000200080024
0x19200459157d040003fe003c03e703e7000f0005000c0003000200080024 0x156b192300050000000d0003000000050024
0x19241551156b155615580001000100050002000d0003000100070024 0x192919270001000d0003000400040024
0x19290230022e15570410040e0022000003e700020001000d0003000200080024
0x192603af15770410040e002203e703e7000a0001000d0003000200080024
0x192815830410040e0022000103e700110001000d0003000200080024 0x192a156b02d402d6000b03e703e700050004000d0003000200080024
0x192c156d02de02e0000b03e703e70005000400100003000200080024
0x192d02ea02ec159502de02e0000b000000010013000400100003000200080024 0x1575192f0008000000110003000000050024
0x156f19310005000000120003000000050024 0x1933154e154c154b15a0159e00010001001300120003000100060024
0x19321571156f15a0159e000100010005001300120003000100070024 0x2e0193500000015 0x2de193700000015 0x19341936193800000015
0x27c193915a50001001000050005000300040006001f 0x193915a6027b0001001000050005000300040006001f
0x1683167d15a900010010000d0005000300040006001f 0x2f2193b00000015 0x1cfd1cff00000015 0x1ce51ce81d0000000015
0x1d011d0300000015 0x1ce11ce81d0400000015 0x1d051d0700000015 0x1ce71cec1d0800000015 0x1d091d0b00000015
0x1a4719771d0e00000015 0x1c61d1001c5000c000a00a10003002c 0x6571d1201bb000c000500a10003002c
0x6071d14000c000100a10003002c 0x1d1601c1000c000800a10003002c 0x15ab1d1900000015 0x15ad1d1b00000015 0x15af1d1d00000015
0x1e51d1f00000015 0x1c31d2100000015 0x1f51d2300000015 0x1f71d2500000015 0x1fd1d2700000015 0x1c11d2900000015
0x1d0f1d2b00000015 0x1d111d1c1d2c00000015 0x1d2d1d2f00000015 0x1d111d181d3000000015
0x3d311b70006000200030004001000050010 0x37b11b90005000400010002001000050010 0x40b11bb0001000200050004001000050010
0x33311bd0003000400010002001000050010 0x3d311bf0001000200030004001000050010 0x11c10003000400050002001000050010
0x3d311c30005000200030004001000050010 0x37b11c50005000600010002001000050010 0x40b11c70001000200050006001000050010
0x33311c90003000600010002001000050010 0x3d311cb0001000200030006001000050010 0x11cd0003000600050002001000050010
0x3d311cf0005000200030006001000050010 0x11d10003000100050002001000050010 0x3d311d30005000200030001001000050010
0x37b11d50005000600010004001000050010 0x3a911d70001000400050006001000050010 0x33311d90003000600010004001000050010
0x3a911db0001000400030006001000050010 0x11dd0003000600050004001000050010 0x46911df0005000400030006001000050010
0x11e10003000100050004001000050010 0x37b11e30005000400030001001000050010 0x11e50003000100050006001000050010
0x37b11e70005000600030001001000050010 0x24714270003000200050000001a00050010 0x42914270003000200050000001a00050010
0x47f14290005000000030002001a00050010 0x14281426142500000011 0x247142d0004000300050000001a00050010
0x297142d0004000300050000001a00050010 0x47f142f0005000000040003001a00050010 0x142e142c142b00000011
0x1424141d00cb00bd00af009d00820001001a00030012 0x142a142300cb00bd00af009c009a00860085001a00030012
0x1424142100cb00bd00af009c009a00860001001a00030012 0x142a141f00cb00bd00af009b00820085001a00030012
0x1f314350001000200050000001b00050010 0x39714370005000000010002001b00050010 0x1f314390006000200050000001b00050010
0x303143b0005000000060002001b00050010 0x1f3143d0006000200010000001b00050010 0x303143f0001000000060002001b00050010
0x39714410006000500010000001b00050010 0x30314430001000000060005001b00050010 0x39714450006000500010002001b00050010
0x44b14470001000200060005001b00050010 0x1446144414421440143e143c143a143814361434143300000011
0x1432143100a500db00d7003f000c000b001b00030012 0x24b144d0001000300050000001b00050010"

/-- Rows, chunk 6. -/
noncomputable def rowsONEH6 : List Nat := nats% "
0x4012b00000015 0xbe012d00000015 0x12a012c012e00000015 0x56013100000015 0x9a013300000015 0x9b0055013200000015
0x133013500000015 0x1300132013400000015 0x56013700000015 0x9c013900000015 0x9d0055013800000015 0x139013b00000015
0x1360138013a00000015 0x5a0129013a00050003000700040002000100060009 0x58012f013400050003000700040002000100060009
0x1350129005900050003000700040002000100060009 0x13b012f005b00050003000700040002000100060009
0x9a00bc00050004000700040002000100060009 0x8c0070006100030001000600050002000100060009 0x3a013d00000015
0x3c013f00000015 0x13c013e014000000015 0x20141007100050003000600050002000100060009 0x9c014300000015 0x36014500000015
0x22e070f0235001200110010000200020005000e 0x20d00b9071000000015 0x711071300000015
0x224021002080712000d00050004000300020005000e 0x21b0055071400000015 0x715071700000015 0x22c071900000015
0xb2071b00000015 0x718071a071c00000015 0x20900a1071e00000015 0x71f072100000015 0x230072300000015 0x56072500000015
0x7220724072600000015 0x22e072900000015 0x56072b00000015 0x728072a072c00000015 0x56072f00000015 0x20e073100000015
0x20f0055073000000015 0x731073300000015 0x72e0730073200000015 0x56073500000015 0x210073700000015 0x7340736073800000015
0x929092b00000015 0x14092d00000015 0x2e0092f00000015 0x92c092e093000000015 0x14093300000015 0x12093500000015
0x9320934093600000015 0x2ca006e07ab01bb000a00050003000100050005000e 0x6e07ab01bc02c9000a00050003000100050005000e
0x82301bc02e9001200050003000100050005000e 0x2de093900000015 0x2e0093b00000015 0x938093a093c00000015 0x2e0093f00000015
0x2de094100000015 0x93e0940094200000015 0x8f5094307b10640001100100003000100050005000e 0x2e8094500000015
0x40094700000015 0x9440946094800000015 0xc094b00000015 0x2e0094d00000015 0x94a094c094e00000015 0xc095100000015
0xa095300000015 0xb3f03900001000a00090000001900090006000f 0x560b45039303e7001000090000001900090006000f
0xb450390005503e7001000090000001900090006000f 0x36e037e039100010011000a0000001900090006000f
0x26c09d9039103e7000500030001001900090006000f 0x26c039209d203e7000500030001001900090006000f
0x9d30390026d03e7000500030001001900090006000f 0x2c60384039103e7001300050001001900090006000f
0x378039403e7001000090000001a00090006000f 0x3740b6f039500010012000c0001001a00090006000f
0x26a039601c30001000300010000001b00090006000f 0x833039603750001000c00030000001b00090006000f
0x88d02c4039d0001000500030000002200090006000f 0x2c4039a08900001000500030000002200090006000f
0xab3036e039f03e7000a00080000002300090006000f 0x3700b7503a103e70013000a0000002300090006000f
0x26e019e0343000400010000000a0004000d 0x2ca03ac021f000600030000000a0004000d 0x2c8021e03ad000600030000000a0004000d
0x3b4026e02c9000600040000000a0004000d 0x36e034403b1000500040001000a0004000d 0x3b203440371000500040001000a0004000d
0x68501c403ab0010000200010000000a0005000e 0x2ac021c03ab0010000400020000000a0005000e
0x3ae02c8021d0011000500020000000a0005000e 0x46002e001d40826001200050003000100100005000e 0x4620d7100000015
0x4600d7300000015 0xd700d720d7400000015 0x880cc9064b0d26001400100003000100100005000e
0x37a02e001d408c8000900050004000100100005000e 0x210d7700000015 0x2e00d7700000015 0x1b0d7900000015
0xd760d780d7a00000015 0x51e0cf50d7b0ce40010000a0005000100100005000e 0x51e0d7b0ceb0cee0010000a0005000100100005000e
0xcd5094f01d403a90011000a0005000100100005000e 0x57d01d30d7c00000015 0xd7d0d7f00000015 0x57e0d8100000015
0x1d40d8300000015 0xd800d820d8400000015 0xd070ccf0d7e0010000e0005000100100005000e
0xccf0d850d0a0010000e0005000100100005000e 0xcfb0cdb0667008b0010000c0009000100100005000e 0x43c0d8700000015
0x210d8900000015 0xd860d880d8a00000015 0xd8b0cf50ceb051d0010000e000a000100100005000e
0x4740ec501e7001000020001000000180005000e 0x80ec700000015 0x60ec900000015 0xec60ec80eca00000015 0x60ecd00000015
0x80ecf00000015 0xecc0ece0ed000000015 0x8a0ed300000015 0x4d00ed500000015 0xed20ed40ed600000015
0xed10ecb01e80477001200100003000100180005000e 0x28d00950ed800000015 0xed90edb00000015
0x4d0035e02f80eda001200080005000300180005000e 0xed703f2038e028d0012000c0009000300180005000e
0x2fc01ae03bf00060001000000190004000d 0x44801ea02fd00060002000000190004000d 0x2fe024004ab00060003000000190004000d
0x4d2029002b900050004000000190004000d 0x3920328042700050002000100190004000d 0x4d20360039100050004000100190004000d
0x4f204d204ff00060005000400190004000d 0x80edd00000015 0x60edf00000015 0xedc0ede0ee000000015 0x16f616f816fa00000015
0x40b032d16fc00000015 0x16fd16ff00000015 0x168f153016fe03e7000d00090010000700010006001f 0x34e170100000015
0x350170300000015 0x17001702170400000015 0x32b027f170600000015 0x1707170900000015
0x1705150217080001000800030011000700010006001f 0x34f0333170a00000015 0x170b170d00000015 0x26e170f00000015
0x36e171100000015 0x170e1710171200000015 0x17131508026d0001000a0003000a000900010006001f 0x342171500000015
0x36e171700000015 0x17141716171800000015 0x1719152603410001000a0008000a000900010006001f 0x3b0171b00000015
0x372171d00000015 0x171a171c171e00000015 0x3a50381172000000015 0x1721172300000015 0x15a8193d00000015
0x193a193c193e00000015 0x15a7041d194000000015 0x1941194300000015 0x15a2194500000015 0x46e194700000015
0x19441946194800000015 0x1949193f1942002b00000010000d000500000001000400080021 0x2fc194b00000015 0x15a8194d00000015
0x194a194c194e00000015 0x15a4195100000015 0x426195300000015 0x19501952195400000015 0x15a3047b195600000015
0x1957195900000015 0x1955194f1958003300000010000d000500010001000400080021 0x1da195b00000015 0x1dc195d00000015
0x195a195c195e00000015 0x1c101ab196000000015 0x1961196300000015 0x195f15aa19620001000100000012000800050006001f
0x17d315ac17cc0001000300010012000800050006001f 0x2e901c1196400000015 0x1d311d3300000015 0x1d131d1c1d3400000015
0x1d351d3700000015 0x1d171d1a1d3a00000015 0x1d3b1d3d00000015 0x1d171d181d3e00000015 0x1d3f1d4100000015
0x15b71d4300000015 0x15bb1d4500000015 0x15bd1d4700000015 0x1cb1d4900000015 0x1ef1d4b00000015 0x1c71d4d00000015
0x1fb1d4f00000015 0x2031d5100000015 0x1a4719f71d5200000015 0x1d531d5500000015 0x2071d5700000015
0x1d5801c7000c000100e10003002c 0x1d5a0672000c000a00e10003002c 0x1d5b1d421d5c00000015 0x1d5d1d5f00000015
0x1d5b1d461d6000000015 0x1d611d6300000015 0x1d640660000c000500e10003002c
0x11e611e411e211e011de11dc11da11d811d611d411d211d011ce11cc11ca11c811c611c411c211c011be11bc11ba11b811b611b411b211b011ae11ac11aa11a811a611a411a211a0119e119c119a11981196119411921190118e118c118a11881186118411821180117e117c117a11781176117411721170116e116c116a11681166116411621160115e115c115b00000011
0x3e511eb0003000400060002001000050010 0x3d511eb0003000400060002001000050010 0x46711ed0006000200030004001000050010
0x3e511ef0005000400060002001000050010 0x40d11ef0005000400060002001000050010 0x46711f10006000200050004001000050010
0x3e511f30005000400030002001000050010 0x40d11f30005000400030002001000050010 0x11f50003000200050004001000050010
0x43f11f70005000600030002001000050010 0x11f90003000200050006001000050010 0x46711fb0005000600030004001000050010
0x11fd0003000400050006001000050010 0x11fc11fa11f811f611f411f211f011ee11ec11ea11e900000011
0x2e112010006000200040000001000050010 0x1d312030004000000060002001000050010 0x22d12050003000200040000001000050010
0x1d312070004000000030002001000050010 0x22d12090003000200060000001000050010 0x1d3120b0006000000030002001000050010
0x22d120d0003000400060000001000050010 0x467120f0006000000030004001000050010 0x3d512110003000400060002001000050010
0x46712130006000200030004001000050010 0x397144f0005000000010003001b00050010 0x24b14510004000300050000001b00050010
0x4d914530005000000040003001b00050010 0x24b14550004000300010000001b00050010 0x29914570001000000040003001b00050010
0x2bd14590004000500010000001b00050010 0x299145b0001000000040005001b00050010 0x397145d0004000500010003001b00050010
0x457145f0001000300040005001b00050010 0x145e145c145a14581456145414521450144e144c144b00000011
0x144a144900a300db00d600d40041002c00a5001b00030012 0x144a143100a300db00d50041000c00a5001b00030012
0x48314670004000300050000001c00050010 0x24d14690005000000040003001c00050010 0x14681466146500000011
0x1464146300d7008b00910024007a001c00030012 0x369146d0006000400010000001c00050010 0x307146f0001000000060004001c00050010
0x146e146c146b00000011 0x146a146100d5008d009100240050001c00030012 0x48514750006000500040003001e00050010
0x4f514770004000300060005001e00050010 0x14761474147300000011 0x14721471004f0049009300d5002d00a90028009d001e00030012
0x1f9147f0006000200040000001f00050010"

/-- Rows, chunk 7. -/
noncomputable def rowsONEH7 : List Nat := nats% "
0x1420144014600000015 0x8c014900000015 0xac014b00000015 0x148014a014c00000015
0x14d0147004100060003000700050002000100060009 0x9b003b014e00000015 0x14f015100000015 0x4015300000015 0xcc015500000015
0x1520154015600000015 0x700157015000050003000700060002000100060009 0xbe015900000015 0xa2015b00000015
0xbd00a3015a00000015 0x15b015d00000015 0x158015a015c00000015 0xa4015f00000015 0xbe016100000015 0x15e0160016200000015
0xa0016500000015 0x9e016700000015 0x1640166016800000015 0xa0016b00000015 0x9e016d00000015 0x16a016c016e00000015
0x238073b00000015 0x56073d00000015 0x73a073c073e00000015 0x58074100000015 0x5a074300000015 0x7400742074400000015
0x2074700000015 0x4074900000015 0x7460748074a00000015 0x2250095074c00000015 0x74d074f00000015 0x22c075100000015
0x94075300000015 0x7500752075400000015 0x92075700000015 0x22e075900000015 0x7560758075a00000015 0x92075d00000015
0x94075f00000015 0x75c075e076000000015 0x92076300000015 0x234076500000015 0x7620764076600000015 0x3c076900000015
0x210076b00000015 0x9500952095400000015 0x2e7000d095600000015 0x957095900000015
0x2e0025e0733001000050003000200050005000e 0x2e602e0025e020f001200100003000200050005000e 0x2c3002d095a00000015
0x95b095d00000015 0x4a095f00000015 0x2d0096100000015 0x95e0960096200000015 0x2e7002d096400000015 0x965096700000015
0x2ea02ca00aa020f0013000a0005000200050005000e 0x2d1004f096800000015 0x969096b00000015 0xa4096d00000015
0x2e8096f00000015 0x96c096e097000000015 0x2d6097300000015 0x2d4097500000015 0x9720974097600000015 0x2de097900000015
0xa8097b00000015 0x978097a097c00000015 0x2e900a9097e00000015 0x3a80b7700000015 0x5280b7900000015 0xb760b780b7a00000015
0xe0b7d00000015 0x100b7f00000015 0xb7c0b7e0b8000000015 0xe0b8300000015 0x100b8500000015 0xb820b840b8600000015
0x100b8900000015 0xe0b8b00000015 0xb880b8a0b8c00000015 0x100b8f00000015 0xe0b9100000015 0xb8e0b900b9200000015
0xb930b8705330010000a00050000000a0005000e 0xb8d0b8105350010000a00050000000a0005000e 0x100b9500000015 0xe0b9700000015
0xb940b960b9800000015 0x100b9b00000015 0xe0b9d00000015 0xb9a0b9c0b9e00000015 0xe0ba100000015 0x100ba300000015
0x464043e03e50013000e000c000100100005000e 0xd1d0d17054b00120010000f000100100005000e
0xd230d11054d00120010000f000100100005000e 0x2e0027a022a02b1000500040003000200100005000e
0x8cf027c022c046b001400040003000200100005000e 0x22c0d8d00000015 0x57a0d8f00000015 0xd8c0d8e0d9000000015
0x48034c0d910920001000080005000200100005000e 0x45f00490d9200000015 0xd930d9500000015
0x2c037802de022b001000090005000200100005000e 0x2c0378022c02e1001000090005000200100005000e
0x37a02e0022a002d001000090005000200100005000e 0x2c0d9700000015 0x45c0d9900000015 0xd960d980d9a00000015
0xd9b091306da001100090005000200100005000e 0x46100a30d9c00000015 0xd9d0d9f00000015 0xa40da100000015 0x4620da300000015
0xda00da20da400000015 0xa6034a022a0b1e001000090008000200100005000e 0x45c0da700000015
0xee101ec047b001000020001000000190005000e 0x80ee300000015 0x2b80ee500000015 0xee20ee40ee600000015
0x2bb00070ee800000015 0xee90eeb00000015 0x47801ec0eea001000040001000000190005000e
0xee701ec047b001000040001000000190005000e 0x80eed00000015 0x3d80eef00000015 0xeec0eee0ef000000015
0xef101ec047b0010000b0001000000190005000e 0x80ef300000015 0x4240ef500000015 0xef20ef40ef600000015
0xef701ec047b0010000d0001000000190005000e 0x4a802fe0243001100050002000000190005000e 0x47b00230ef800000015
0xef90efb00000015 0x42602400efa0010000d0002000000190005000e 0x47802ba04270010000d0004000000190005000e
0x478039004ff001400100009000000190005000e 0x47a039204fd001400100009000000190005000e 0x2fc0efd00000015 0x580eff00000015
0x37a172500000015 0x378172700000015 0x17241726172800000015 0x172914ee01d303e7000900010010000900010006001f
0x22c172b00000015 0x26a172d00000015 0x172a172c172e00000015 0x172f14f2161203e7000300020010000900010006001f
0x379026d173000000015 0x1731173300000015 0x27c1506173203e7000900030010000900010006001f 0x379027b173400000015
0x1735173700000015 0x37a173900000015 0x27c173b00000015 0x1738173a173c00000015
0x173d150c026d03e7001000030010000900010006001f 0x26a150c173603e7001000030010000900010006001f 0x46b02c7173e00000015
0x173f174100000015 0x2e0174300000015 0x388174500000015 0x17421744174600000015
0x1747151c174003e7001400050010000900010006001f 0x37a174900000015 0x1965196700000015 0x1da196900000015
0x1dc196b00000015 0x1968196a196c00000015 0x196d15ae19660001000500010012000800050006001f 0x1dc196f00000015
0x1da197100000015 0x196e1970197200000015 0x197315b001c10001001200010012000800050006001f
0x15b119750012000000010005000000050024 0x197615b101da01dc002503e700010012000700010005000200080024
0x3a70347197800000015 0x1979197b00000015 0x3a2197d00000015 0x348197f00000015 0x197c197e198000000015
0x3ad0347198200000015 0x1983198500000015 0x176915b4198403e70011000c000a000800060006001f 0x3a4198700000015
0x3b6198900000015 0x19861988198a00000015 0x198b15b203ed03e7000c000a0013000a00060006001f 0x4c303a5198c00000015
0x198d198f00000015 0x1d651d461d6600000015 0x1d671d6900000015 0x1d6a01c7000c000800e10003002c 0x1d6b1d441d6c00000015
0x1d6d1d6f00000015 0x1d6b1d421d7000000015 0x1d711d7300000015 0x15b91d7700000015 0x15bd1d7900000015 0x15c51d7b00000015
0x15c71d7d00000015 0x2d51d7f00000015 0x3011d8100000015 0x2d11d8300000015 0x30b1d8500000015 0x3131d8700000015
0x2e71d8900000015 0x3171d8b00000015 0x15c51d9d00000015 0x15d11d9f00000015 0x15d51da100000015 0x3a71da300000015
0x3c31da500000015 0x3a51da700000015 0x3c71da900000015 0x12121210120e120c120a1208120612041202120011ff00000011
0x11541133003d0055000500030018001000030012 0x115a114b003d005500030003001e001000030012
0x11fe1133003d005500030003001c001000030012 0x12210001000300050000001000050010 0x22b12230005000000010003001000050010
0x1a112230005000000010003001000050010 0x37b12230005000000010003001000050010 0x12250004000300050000001000050010
0x22b12270005000000040003001000050010 0x27b12270005000000040003001000050010 0x27d12290004000300010000001000050010
0x33312290004000300010000001000050010 0x34d12290004000300010000001000050010 0x22b122b0001000000040003001000050010
0x27b122b0001000000040003001000050010 0x27d122d0004000500010000001000050010 0x37b122d0004000500010000001000050010
0x34d122d0004000500010000001000050010 0x2b1122f0001000000040005001000050010 0x27b122f0001000000040005001000050010
0x45112310004000500010003001000050010 0x37b12310004000500010003001000050010 0x34d12310004000500010003001000050010
0x12330001000300040005001000050010 0x30914810004000000060002001f00050010 0x1480147e147d00000011
0x147c1479010b004900db00ab004800eb001f00030012 0x147c147b010b004900da00d800ab004c00eb001f00030012
0x1479010b004900d900ab004800ef001f00030012 0x489148b0004000300050000002100050010 0x255148d0005000000040003002100050010
0x2a1148d0005000000040003002100050010 0x4e3148d0005000000040003002100050010 0x148c148a148900000011
0x14881483009500b100b70030007a002100030012 0x14881487009500b100b600b40031007a002100030012
0x48b14930006000500040003002100050010 0x4bb14930006000500040003002100050010 0x4e314930006000500040003002100050010
0x4f914930006000500040003002100050010 0x48914950004000300060005002100050010 0x4e114950004000300060005002100050010
0x4b914950004000300060005002100050010 0x4f714950004000300060005002100050010 0x14941492149100000011
0x1490148f0094009200b100b700380062002100030012 0x14901485009300b100b700300062002100030012
0x259149f0004000300050000002200050010 0x2a7149f0004000300050000002200050010"

/-- Rows, chunk 8. -/
noncomputable def rowsONEH8 : List Nat := nats% "
0xac016f015c00040002000700040003000100060009 0x169015d00ad00040002000700040003000100060009
0x16f016300af00040002000700040003000100060009 0x28017100000015 0xbe017300000015 0x1700172017400000015
0xb900ad017600000015 0x177017900000015 0x9e0175017800050002000700040003000100060009 0x4e017b00000015
0xbd004f017a00000015 0xbe017d00000015 0x17b017f00000015 0x17a017c017e00000015
0xa000ac017e00050004000700040003000100060009 0x9e017f00ad00050004000700040003000100060009
0xae017f00a100050004000700040003000100060009 0x3600b000060003000600050004000100060009
0xbe00b000060004000700050004000100060009 0x9e00bc00060004000700040003000100060009
0xca00bd00050004000700060004000100060009 0xbe00cd00050004000700060004000100060009
0xca003a00050003000700060005000100060009 0xd600a500040002000500040003000200060009
0xda004e00050004000600040003000200060009 0x768076a076c00000015 0x210076f00000015 0x38077100000015
0x20f0039077000000015 0x771077300000015 0x76e0770077200000015 0x26077500000015 0x220077700000015 0x7740776077800000015
0x22500a1077a00000015 0x77b077d00000015 0x212077f00000015 0x9c078100000015 0x77e0780078200000015 0x21e078500000015
0x21c078700000015 0x7840786078800000015 0x22e0789078302210011000c000a000600020005000e 0x233009b078a00000015
0x78b078d00000015 0x3c078f00000015 0x3a079100000015 0x78e0790079200000015 0x218079500000015 0xcc079700000015
0x97f098100000015 0x2d4098300000015 0x2d6098500000015 0x9820984098600000015 0x2e0098900000015 0x2de098b00000015
0x988098a098c00000015 0x2de092702cb0010000a0009000200050005000e 0x2d6098f00000015 0x2d4099100000015
0x98e0990099200000015 0x94099500000015 0x260099700000015 0x9940996099800000015 0xb2099b00000015 0x2c0099d00000015
0x99a099c099e00000015 0x5609a100000015 0x2c009a300000015 0x9a009a209a400000015 0x5609a700000015 0x2c409a900000015
0x9a609a809aa00000015 0x5609ad00000015 0x2c609af00000015 0xba00ba20ba400000015 0xe0ba700000015 0x100ba900000015
0xba60ba80baa00000015 0x120bad00000015 0x140baf00000015 0xbac0bae0bb000000015 0x3ab00450bb200000015 0xbb30bb500000015
0x3ab00530bb600000015 0xbb70bb900000015 0x500bbb00000015 0x3ae0bbd00000015 0xbba0bbc0bbe00000015 0x700bc100000015
0x6e0bc300000015 0xbc00bc20bc400000015 0x1c500710bc600000015 0xbc70bc900000015 0x6e0bcb00000015 0x700bcd00000015
0xbca0bcc0bce00000015 0x3b20270021c03ab0012001000030002000a0005000e 0x3ab004b0bd200000015 0xbd30bd500000015
0xa80da900000015 0xda60da80daa00000015 0xaa0a790d2d0bb40010000a0008000200100005000e 0x4600dad00000015
0x4620daf00000015 0xdac0dae0db000000015 0xd690048022c034b001100100008000200100005000e
0x3aa0b2b0010000a0009000200100005000e 0x4620378022a00a9001200100009000200100005000e
0xd6f00aa0d2d0bb800130010000a000200100005000e 0x46203e4022a003500120010000c000200100005000e
0x460045c004e022b001200110010000200100005000e 0x460045c022c004d001200110010000200100005000e
0x462045e022a004f001200110010000200100005000e 0x460004e022c045f001200110010000200100005000e
0x45c004e022c0463001200110010000200100005000e 0x2b00db300000015 0x560db500000015 0xdb20db40db600000015
0x2e00db7027a001000050004000300100005000e 0x560db900000015 0x3780dbb00000015 0xdb80dba0dbc00000015 0x4620dbf00000015
0x46300b10dbe00000015 0xefc0efe0f0000000015 0x4fc0f0300000015 0xb20f0500000015 0xf020f040f0600000015 0x2900f0900000015
0xa00f0b00000015 0xf080f0a0f0c00000015 0x3f602fc0f0d04d30012000c0005000300190005000e
0x4d2047a0426029300120010000d000300190005000e 0xa00f0f00000015 0x4780f1100000015 0xf0e0f100f1200000015
0x5800f1500000015 0x4260f1700000015 0xf140f160f1800000015 0x4d20f130f1902ff00120010000d000500190005000e
0x4d204260392047b00120010000d000900190005000e 0x4260504047b00010010000d0000001600190006000f
0x3900f0705090001001400090000001900190006000f 0x3be04fe050900010014000a0000001900190006000f
0x4fe03c100010014000a0000001900190006000f 0x4aa04fc050903e7001400110000001900190006000f
0xf01029103e7000500030001001900190006000f 0x42801f003db000d000b00010000001a0005000e
0x3da0246047f0010000b00020000001a0005000e 0x34c174b00000015 0x1748174a174c00000015
0x174d152a034103e7001000080010000900010006001f 0x378037a174e00000015 0x3810379175000000015 0x1751175300000015
0x4601532175203e7001200090010000900010006001f 0x3ae175500000015 0x21c175700000015 0x17541756175800000015
0x175914f8022f0001000a00020011000a00010006001f 0x3ad02e3175a00000015 0x175b175d00000015
0x2c81516175c0001001100050011000a00010006001f 0x344175f00000015 0x342176100000015 0x175e1760176200000015
0x17631526034f0001000a00080011000a00010006001f 0x3a4176500000015 0x3a2176700000015 0x17641766176800000015
0x492176b00000015 0x3a2176d00000015 0x176a176c176e00000015 0x3e8177100000015 0x3b2199100000015 0x3b0199300000015
0x19901992199400000015 0x199603bb15b303ee03f0002f03e703e7000a0000000c0006000200080024
0x199704a204a415b503ee03f0002f000003e700110000000c0006000200080024 0x198115c8197a03e7000a0008000d000c00070006001f
0x1c701ab199800000015 0x1999199b00000015 0x17e315b6199a03e7000100000012000c00070006001f
0x17dd15ba17d603e7000300010012000c00070006001f 0x2e901c7199c00000015 0x199d199f00000015
0x17e915bc199e03e7000500010012000c00070006001f 0x1dc19a100000015 0x1da19a300000015 0x19a019a219a400000015
0x19a515be01c703e7001200010012000c00070006001f 0x3b019a700000015 0x3b219a900000015 0x19a619a819aa00000015
0x2e819ad00000015 0x3a219af00000015 0x19ac19ae19b000000015 0x3a502e719b200000015 0x19b319b500000015 0x3c91dab00000015
0x1bbb1a051dac00000015 0x1dad1daf00000015 0x3cd1db100000015 0x1db203a5000c000800ea0003002c
0x3441db401c50008000100ea0003002c 0xc051db6000a000800ea0003002c 0x1db31da01db800000015 0x1db91dbb00000015
0x1db31d9e1dbc00000015 0x1dbd1dbf00000015 0x1db51d9c1dc000000015 0x1dc11dc300000015 0x1db51d9e1dc400000015
0x1dc51dc700000015 0xaad1dc802c90008000500ea0003002c 0x1dc91d9c1dca00000015 0x1dcb1dcd00000015
0x1c90fdf0003000400060002000100050010 0x1e10fe10006000200030004000100050010 0x1c90fe30005000400060002000100050010
0x1cb0fe50006000200050004000100050010 0x1c90fe70005000400030002000100050010 0x1d30fe90003000200050004000100050010
0x1cf0feb0005000600030002000100050010 0x12321230122e122c122a12281226122412221220121f00000011
0x22d12370001000300060000001000050010 0x45d12370001000300060000001000050010 0x3ab12390006000000010003001000050010
0x22d123b0004000300060000001000050010 0x45d123b0004000300060000001000050010 0x27b123d0006000000040003001000050010
0x333123f0004000300010000001000050010 0x27b12410001000000040003001000050010 0x3ab12430004000600010000001000050010
0x27b12450001000000040006001000050010 0x3ab12470004000600010003001000050010 0x45d12490001000300040006001000050010
0x44f12490001000300040006001000050010 0x12481246124412421240123e123c123a12381236123500000011
0x34d124d0005000400020001001000050010 0x37b124d0005000400020001001000050010 0x3e5124d0005000400020001001000050010
0x34b124f0002000100050004001000050010 0x3e3124f0002000100050004001000050010 0x379124f0002000100050004001000050010
0x40b124f0002000100050004001000050010 0x124e124c124b00000011 0x3e512530005000400020001001000050010
0x37912550002000100050004001000050010 0x48d149f0004000300050000002200050010 0x4e5149f0004000300050000002200050010
0x25714a10005000000040003002200050010 0x48f14a10005000000040003002200050010 0x2a514a10005000000040003002200050010
0x4e714a10005000000040003002200050010 0x14a0149e149d00000011 0x149700a100bd00bb009000fb002200030012
0x149c149b00a100bd00ba00b80091007a002200030012 0x149c149900a100bd00b90090007a002200030012
0x48f14a70006000500040003002200050010 0x4bf14a70006000500040003002200050010 0x48d14a90004000300060005002200050010
0x4e514a90004000300060005002200050010 0x4bd14a90004000300060005002200050010 0x4fb14a90004000300060005002200050010
0x14a814a614a500000011 0x149c14a300a0009e00bd00b90098007a002200030012 0x14a41497009f00bd00b900900062002200030012
0x49114b10006000500040003002300050010 0x4c114b30004000300060005002300050010 0x14b214b014af00000011
0x14ae14ad010d00cb00c800c600c10062002300030012 0x14ae14ab010d00cb00c700c00062002300030012
0x1a0a1a1d00020001000500040000000d0000000000080027"

/-- Rows, chunk 9. -/
noncomputable def rowsONEH9 : List Nat := nats% "
0x9e004800a400040001000700040003000200060009 0x48004c00d700050004000600050003000200060009
0x4a004e00d500050004000600050003000200060009 0x4c018100000015 0x8a018300000015 0x1800182018400000015
0xd40185002d00050004000500030002000100060009 0xc800b800040002000700060004000000060009
0xb0008c00040001000500040002000100060009 0x4a009400a500040002000600050004000300060009
0x10c004800040001000700060004000300060009 0x10a009e00ad00060000000700060003000100060009 0x4e018700000015
0x4c018900000015 0x1860188018a00000015 0x4e018d00000015 0xc6018d00000015 0x4c018f00000015 0x18c018e019000000015
0x28018b010b00050004000700060003000000060009 0x260191010d00050004000700060003000000060009 0x1b701b5000300010002000c
0x1c901c7000c00010002000c 0x1d501d3001000010002000c 0x1dd01db001200010002000c 0x7940796079800000015
0x234022c0218022700120010000d000900020005000e 0x22c079b00000015 0xae079d00000015 0x79a079c079e00000015
0xac07a100000015 0x22c07a300000015 0x7a007a207a400000015 0x22e07a50222078c001200110010000c00020005000e
0x224023a020d03e7000d00040000001600020006000f 0x2180234023b03e7001200090001001600020006000f
0x74b06ed023f03e7001000070000001800020006000f 0x71d0242071603e7001000090000001900020006000f
0x22c0727024103e7001100100000001900020006000f 0x22a072d024303e7001100100000001900020006000f
0x7990244021f0001000a00090000001a00020006000f 0x2180244022b03e7001000090000001a00020006000f
0x7a5022e024503e7001100100000001a00020006000f 0x7a50246023103e7001100100000001a00020006000f
0x79f0244022f03e7001100100000001a00020006000f 0x1b0020a024b0001000300010000001b00020006000f
0x208024a01b10001000300010000001b00020006000f 0x20e024a0001000500020001001b00020006000f
0x3e0230024b0001001100020001001b00020006000f 0x22e024a003f0001001100020001001b00020006000f 0x2c7005509ae00000015
0x9af09b100000015 0x9ac09ae09b000000015 0x2e009b300000015 0x2e100b109b200000015 0xb209b500000015 0x9b309b700000015
0x9b209b409b600000015 0x2e900b909b800000015 0x9b909bb00000015 0x2e209bd00000015 0x5609bf00000015 0x9bc09be09c000000015
0x2e809c300000015 0x5609c500000015 0x9c209c409c600000015 0x2ee09c900000015 0x5609cb00000015 0x9c809ca09cc00000015
0x5a09cf00000015 0x2c7005b09ce00000015 0x2c409d100000015 0x9cf09d300000015 0x9ce09d009d200000015 0x5a09d500000015
0x3ad00490bd600000015 0xbd70bd900000015 0x3b00bdb00000015 0x3b20bdd00000015 0xbda0bdc0bde00000015
0x3a7004f0be000000015 0xbe10be300000015 0x3420a45021c051b000a000800070002000a0005000e 0x3ab00a70be400000015
0xbe50be700000015 0x3b00be900000015 0x560beb00000015 0xbe80bea0bec00000015
0x36e034202c80093000a000900080005000a0005000e 0x3a80bf100000015 0x940bf300000015 0xbf00bf20bf400000015
0x3ac034402ca00490011000a00080005000a0005000e 0x48034202c803ad0011000a00080005000a0005000e 0x3b00bf700000015
0x3b20bf900000015 0xbf60bf80bfa00000015 0x58303ab0bfc00000015 0xbfd0bff00000015
0xba50b9f058d0010000e000a0006000a0005000e 0xb20dc100000015 0xdbf0dc300000015 0xdbe0dc00dc200000015 0x4600dc500000015
0xb20dc700000015 0xdc40dc60dc800000015 0x464027a02df0013000c0005000300100005000e 0x4600dcb00000015 0xba0dcd00000015
0xdca0dcc0dce00000015 0x4600dd100000015 0x560dd300000015 0xdd00dd20dd400000015
0xdd502e008ab001200100005000300100005000e 0x5a0dd700000015 0x4680dd900000015 0xdd60dd80dda00000015 0x20ddd00000015
0x40ddf00000015 0xddc0dde0de000000015 0x46003e2034a027b0012000c0008000300100005000e
0xd3f034c027c046b001400130008000300100005000e 0x46202e008db040d0012000d0005000400100005000e
0x46202e008de001200100005000400100005000e 0x4620de300000015 0x47d00490f1a00000015 0xf1b0f1d00000015 0x57a0f1f00000015
0x4ac0f2100000015 0xf1e0f200f2200000015 0xf23036403000f1c0011001000080005001a0005000e
0x39405010001001400090000001a001a0006000f 0x47c0500050f03e7001400100000001a001a0006000f
0x45602480299000400030000001b0004000d 0x1f300250f2400000015 0xf250f2700000015
0x42a024a0f26000d000200010000001b0005000e 0x48002bc024b0010000400020000001b0005000e
0x456029a024b000f000300020001001b0005000e 0x44a030401f3000e000500020001001b0005000e 0x940f2900000015 0x920f2b00000015
0xf280f2a0f2c00000015 0xa60f2f00000015 0x3060f3100000015 0xf2e0f300f3200000015 0x29c0f3500000015 0xa00f3700000015
0xf340f360f3800000015 0xf2d0f33051103e7000500020000001e001c0006000f 0x3b0177300000015 0x17701772177400000015
0x1a2177700000015 0x280177900000015 0x17761778177a00000015 0x27b01a7177c00000015 0x177d177f00000015
0x177b14ea177e03e7000300000011001000010006001f 0x22c178100000015 0x22a178300000015 0x27e178300000015
0x17801782178400000015 0x178514f0161603e7000300020011001000010006001f 0x2e3022b178600000015 0x1787178900000015
0x3ad022b178a00000015 0x178b178d00000015 0x163914f8178c03e7000a00020011001000010006001f
0x164914fc022f03e7001000020011001000010006001f 0x45f027b178e00000015 0x178f179100000015
0x280150c179003e7001000030011001000010006001f 0x280179300000015 0x45c179500000015 0x17921794179600000015
0x19b119ab15c303e7000a00050012000c00070006001f 0x19ab15c419b403e7000a00050012000c00070006001f
0x171f15cc172203e7000a00090012000c00070006001f 0x1775176f15d303e70011000a0012000c00070006001f
0x199515d4198e03e70013000a0012000c00070006001f 0x41303a719b600000015 0x19b719b900000015
0x3b215ce19b803e7000d000a0012000d00070006001f 0x44503a719ba00000015 0x19bb19bd00000015 0x3b019bf00000015
0x3b219c100000015 0x19be19c019c200000015 0x19c315d019bc03e7000e000a0012000d00070006001f 0x15cd031319c400000015
0x19c519c700000015 0x15c219c900000015 0x39c19cb00000015 0x19c819ca19cc00000015 0x15c019cf00000015 0x3ca19d100000015
0x19ce19d019d200000015 0x19d319cd19c600450000000a0009000500040001000700080021 0x31019d500000015 0x15d019d700000015
0x1d30fed0003000200050006000100050010 0x1e10fef0005000600030004000100050010 0x1d30ff10003000400050006000100050010
0xff00fee0fec0fea0fe80fe60fe40fe20fe00fde0fdd00000011 0xfdc0fdb00990091000d0005001d000100030012
0x1b70ff50004000300060000000100050010 0x1d70ff50004000300060000000100050010 0x1df0ff50004000300060000000100050010
0x1b10ff70006000000040003000100050010 0xff60ff40ff300000011 0xff20fdb00990091000d00050018000100030012
0x1d70fff0001000300060000000100050010 0x1b110010006000000010003000100050010 0x1d710030004000300060000000100050010
0x1b510050006000000040003000100050010 0x1bf10070004000300010000000100050010 0x1b510090001000000040003000100050010
0x1c5100b0004000600010000000100050010 0x1b5100d0001000000040006000100050010 0x1c5100f0004000600010003000100050010
0x1d710110001000300040006000100050010 0x1010100e100c100a100810061004100210000ffe0ffd00000011
0xffc0ffb009800960091000d00450058000100030012 0x1c10bc805f405ec01bf0193101300010003000400000001000000000007002a
0xffc0fdb00970091000d00050058000100030012 0x3e512570003000400020001001000050010 0x34b12590002000100030004001000050010
0x3ab125b0006000400020001001000050010 0x34b125d0002000100060004001000050010 0x125f0003000400050001001000050010
0x34b12610005000100030004001000050010 0x3ab12630006000400050001001000050010 0x34b12650005000100060004001000050010
0x3ab12670006000400030001001000050010 0x34b12690003000100060004001000050010 0x126b0003000200050001001000050010
0x31b126d0005000100030002001000050010 0x3ab126f0006000200050001001000050010 0x31b12710005000100060002001000050010
0x3ab12730006000200030001001000050010 0x31b12750003000100060002001000050010 0x3ab12770006000500030001001000050010
0x12790003000100060005001000050010 0x127b0003000200050004001000050010 0x3e5127d0005000400030002001000050010
0x467127f0006000200050004001000050010 0x3e512810005000400060002001000050010 0x46712830006000200030004001000050010
0x3e512850003000400060002001000050010 0x46712870006000500030004001000050010 0x1a1c1a1b00040000000d0000000000050028
0x1a1a16ae1a181a161a141a121a101a0e03e70001005f0000000d000000060018 0x1a261a390006000200040000000100110000000000080027
0x1a221a3b0004000000060002000100110000000000080027 0x1a241a3d0003000200040000000100110000000000080027
0x1a201a3f0004000000030002000100110000000000080027 0x1a201a410006000000030002000100110000000000080027
0x1a201a430006000000030004000100110000000000080027 0x1a261a450006000200030004000100110000000000080027
0x1a441a421a401a3e1a3c1a3a1a381a370005000100110000000000050028
0x1a3616b21a341a321a301a2e1a2c1a2a1a2803e70001001c00010011000000060018
0x1a481a630003000400060002000000130000000000080027 0x1a481a650005000400060002000000130000000000080027
0x1a481a670005000400030002000000130000000000080027 0x1a4e1a690003000200050004000000130000000000080027
0x1a4a1a6b0005000600030002000000130000000000080027 0x1a4e1a6d0003000200050006000000130000000000080027
0x1a501a6f0003000400050006000000130000000000080027 0x1a6e1a6c1a6a1a681a661a641a621a610005000000130000000000050028
0x1a6016b41a5e1a5c1a5a1a581a561a541a5203e70001001d00000013000000060018
0x1a761a8b0006000200030004000100130000000000080027 0x1a781a8d0006000200050004000100130000000000080027
0x1a721a8f0005000400030002000100130000000000080027 0x1a701a910003000200050004000100130000000000080027
0x1a761a930005000600030002000100130000000000080027"

/-- Rows, chunk 10. -/
noncomputable def rowsONEH10 : List Nat := nats% "
0x1ed01eb001900010002000c 0x211020f000500020002000c 0x22d022b001000020002000c 0x24b0249001b00020002000c
0x261025f000500030002000c 0x26d026b000900030002000c 0x2790277000d00030002000c 0x27d027b001000030002000c
0x2850283001200030002000c 0x2c702c5000900050002000c 0x2d702d5000d00050002000c 0x2e102df001000050002000c
0x2e902e7001200050002000c 0x2ed02eb001300050002000c 0x2f102ef001400050002000c 0x2ff02fd001900050002000c
0x341033f000900080002000c 0x34d034b001000080002000c 0x37b0379001000090002000c 0x37f037d001100090002000c
0x3830381001200090002000c 0x3930391001900090002000c 0x3ab03a90010000a0002000c 0x3b303b10012000a0002000c
0x3b703b50013000a0002000c 0x6f3024c01b10001000c00010000001c00020006000f 0x6f9024e009503e7000500020000001e00020006000f
0x7730761024f03e7001100050000001e00020006000f 0x75b024e077203e7001100050000001e00020006000f
0x2100250023103e7001100050000001f00020006000f 0x22e0250020f03e7001100050000001f00020006000f
0xa00709025303e7000500020000002000020006000f 0x779025207020001000d000c0001002000020006000f
0x208025402390001001300030000002100020006000f 0x2160254023303e7001200080001002100020006000f
0x2340254021503e7001200080001002100020006000f 0x20e025607200001000500030000002200020006000f
0x26a0264027700050002000100030004000d 0x25c01b40196000400030001000000030005000e 0x26007a700000015 0x51e07a900000015
0x7a607a807aa00000015 0x807ad00000015 0x607af00000015 0x7ac07ae07b000000015 0x51e07b300000015 0x27c07b500000015
0x7b207b407b600000015 0x51e07b900000015 0x28207bb00000015 0x2c609d700000015 0x9d409d609d800000015
0x2c9005909da00000015 0x9db09dd00000015 0x2de09df00000015 0x5809e100000015 0x9de09e009e200000015 0x5a09e500000015
0x2e409e700000015 0x9e409e609e800000015 0x5a09eb00000015 0x2e609ed00000015 0x9ea09ec09ee00000015 0x2e609f100000015
0x5809f300000015 0x9f009f209f400000015 0x209f700000015 0x409f900000015 0x9f609f809fa00000015 0x2d609fd00000015
0x209ff00000015 0x9fc09fe0a0000000015 0x2e00a01025e02d10010000d000c000300050005000e
0x2ea09c702de025f001300120010000300050005000e 0x57b02eb0a0200000015 0xbab0b99058b0010000e000a0006000a0005000e
0x3440c0100000015 0xcc0c0300000015 0xc000c020c0400000015 0x3b603b2034403a300130012000c0008000a0005000e
0x3b203a4034403b500130012000c0008000a0005000e 0x3b003a6037003ab00120010000d0009000a0005000e
0x21c03b80be600010010000200000016000a0006000f 0x3420b1503b903e70009000800010016000a0006000f
0x36e03b203b903e70012000900010016000a0006000f 0xbb103ba00450001000a000800010017000a0006000f
0xbc503bc005f0001000a000700000018000a0006000f 0x400bcf03bd00010011000a00000018000a0006000f
0x36e00b003bf0001000a000900000019000a0006000f 0x27003c009dc03e70005000300010019000a0006000f
0x37003c203ab03e7001000090000001a000a0006000f 0xa8d03c40b3403e7000900080001001e000a0006000f
0xa990bdf03c503e7001200080001001e000a0006000f 0xbfb03c60be200010012000d00010020000a0006000f
0x3a203b003cb00010012000c00010022000a0006000f 0x3b003c803a500010012000c00010022000a0006000f
0x34403cc03b503e70013000800000023000a0006000f 0x3a203b003cf00010012000c00010023000a0006000f 0x220c0700000015
0x3d60c0900000015 0x4600de500000015 0xde20de40de600000015 0xbf5037a034c02df000a00090008000500100005000e
0x45c034c02e00bd40011000a0008000500100005000e 0x40a037a02e005790010000d0009000500100005000e
0xd57053a0d450bfe00120010000a000500100005000e 0x45c0de900000015 0x9e0deb00000015 0xde80dea0dec00000015
0xda50ded0a1d0c2600120011000c000500100005000e 0xded0c2d0a1d0d9e00120011000c000500100005000e
0x468046402de043d00140013000e000500100005000e 0x4640def00000015 0x5840df100000015 0xdee0df00df200000015
0x40a03e2031a043f000e000d000c000600100005000e 0x4620df500000015 0x9a0df700000015 0xdf40df60df800000015
0xdf3046003a8043f00130012000e000a00100005000e 0xd5d0d4b059700120010000f000a00100005000e
0xd570d51059900120010000f000a00100005000e 0x45c0cbd03e4059b00110010000f000c00100005000e
0x27c02de046f03e7000500030001001500100006000f 0x2de046c027b03e7000500030001001500100006000f
0xf390306051300010005000300000022001c0006000f 0x100f3b00000015 0x29e0f3d00000015 0xf3a0f3c0f3e00000015
0x120f4100000015 0x140f4300000015 0xf400f420f4400000015 0x40100910f4600000015 0xf470f4900000015 0x24e0f4b00000015
0x20f4d00000015 0xf4a0f4c0f4e00000015 0x484029e0f4f03ff0010000c00030002001e0005000e
0x3c40f4504850010000a00070002001e0005000e 0x56d0f5100000015 0x5730f5300000015 0xf500f520f5400000015
0x3c500550f5600000015 0xf570f5900000015 0x4840f550f3f0f580010000a00050003001e0005000e
0x1f605100f480001000c00010000001c001e0006000f 0x29e04f4051500010013000300000021001e0006000f 0x80f5b00000015
0x60f5d00000015 0xf5a0f5c0f5e00000015 0x1797150e027b03e7001100030011001000010006001f 0x2e0179900000015
0x2de179b00000015 0x1798179a179c00000015 0x492179f00000015 0x2de17a100000015 0x179e17a017a200000015
0x16fb1520170c03e7000800070011001000010006001f 0x45e17a500000015 0x35017a700000015 0x17a417a617a800000015
0x17a9034a152d03e7001100080011001000010006001f 0x357027b17aa00000015 0x17ab17ad00000015 0x34c17af00000015
0x34a17b100000015 0x17ae17b017b200000015 0x17b3150417ac03e7000800030014001000010006001f
0x14ea14ed0004000100000000000100050022 0x14fa14f10004000300000002000100050022
0x150014f614f90006000400010002000100050022 0x150414eb0004000100000003000100050022
0x14e815030004000100000003000100050022 0x14ea15050004000100000003000100050022 0x150a14f30004000300000003000100050022
0x19d419d619d800000015 0x15c619db00000015 0x3ca19dd00000015 0x19da19dc19de00000015 0x15c5044d19e000000015
0x19e119e300000015 0x19df19d919e200450000000e000a000500040001000700080021 0x15d219e500000015 0x36c19e700000015
0x19e419e619e800000015 0x15ca19eb00000015 0x3ca19ed00000015 0x19ea19ec19ee00000015 0x15c904bf19f000000015
0x19f119f300000015 0x19ef19e919f2004500000011000a000800040001000700080021 0x15b815c50006000100000005000700050022
0x15bc15c70006000200000005000700050022 0x15bf19f50012000000010007000000050024
0x19f615bf01dc01da0024000103e70012000500010007000200080024 0x15c519f9000a000000050007000000050024
0x19fd19fb000100080007000400040024 0x19fa03c315c903640366003500010001000a000100080007000200080024
0x19fc04ad15cb036403660035000103e70011000100080007000200080024 0x1a0119ff000600090007000400040024
0x10120ff900970091000c000a00070000005800000001000000060029 0x22110190006000200040000000200050010
0x23910190006000200040000000200050010 0x20f101b0004000000060002000200050010 0x101a1018101700000011
0x10161015003500ab00a900090014000200030012 0x27710230001000200050000000300050010 0x1b510250005000000010002000300050010
0x19710250005000000010002000300050010 0x27710270006000200050000000300050010 0x1b510290005000000060002000300050010
0x25f10290005000000060002000300050010 0x265102b0006000200010000000300050010 0x271102b0006000200010000000300050010
0x1b5102d0001000000060002000300050010 0x25f102d0001000000060002000300050010 0x26d102f0006000500010000000300050010
0x271102f0006000500010000000300050010 0x25b10310001000000060005000300050010 0x26d10330006000500010002000300050010
0x27110330006000500010002000300050010 0x27710350001000200060005000300050010
0x103410321030102e102c102a1028102610241022102100000011 0x1020101f005a00580016000b000300030012
0x1020101d00590014000b000300030012 0x12890003000400060005001000050010 0x43f128b0006000500030002001000050010
0x128d0003000200060005001000050010
0x128c128a12881286128412821280127e127c127a12781276127412721270126e126c126a12681266126412621260125e125c125a1258125612541252125100000011
0x3e312910001000200040000001000050010 0x34b12910001000200040000001000050010 0x1d312930004000000010002001000050010
0x46712950006000200040000001000050010 0x1d312970004000000060002001000050010 0x44f12990003000200040000001000050010
0x1d3129b0004000000030002001000050010 0x3ab129d0006000200010000001000050010 0x1d3129f0001000000060002001000050010
0x33312a10003000200010000001000050010 0x1d312a30001000000030002001000050010 0x22d12a50003000200060000001000050010
0x45d12a50003000200060000001000050010 0x1d312a70006000000030002001000050010 0x3ab12a90006000400010000001000050010
0x27b12ab0001000000060004001000050010 0x33312ad0003000400010000001000050010 0x27b12af0001000000030004001000050010
0x22d12b10003000400060000001000050010 0x45d12b10003000400060000001000050010 0x27b12b30006000000030004001000050010
0x1a701a950003000200050006000100130000000000080027 0x1a761a970005000600030004000100130000000000080027
0x1a961a941a921a901a8e1a8c1a8a1a890005000100130000000000050028
0x1a8816b41a861a841a821a801a7e1a7c1a7a03e70001001d00010013000000060018
0x1a9a1abb0006000000010003000000020001000000080027 0x1a9e1abd0006000000040003000000020001000000080027
0x1aa01abd0006000000040003000000020001000000080027 0x1a981abf0001000000040003000000020001000000080027
0x1a9a1ac10004000600010000000000020001000000080027 0x1a981ac30001000000040006000000020001000000080027
0x1a9a1ac50004000600010003000000020001000000080027 0x1a9c1ac70001000300040006000000020001000000080027
0x1ac61ac41ac21ac01abe1abc1aba1ab90005000000020001000000050028
0x1ab817b41ab61ab41ab01aae1aac1aaa1aa403e70002005800000002000100060018
0x1ac81aed0001000300060000000000030001000000080027 0x1ad41aef0006000000010003000000030001000000080027
0x1ad41af10006000000040003000000030001000000080027 0x1acc1af30001000000040003000000030001000000080027
0x1acc1af50001000000040006000000030001000000080027 0x1ad41af70004000600010003000000030001000000080027
0x1acc1af90001000300040006000000030001000000080027 0x1af81af61af41af21af01aee1aec1aeb0005000000030001000000050028
0x1aea17bc1ae81ae61ae41ae21ae01ade1ad603e70002005800000003000100060018
0x1ad21afd0001000300050000000000030001000000080027 0x1aca1aff0005000000010003000000030001000000080027"

/-- Rows, chunk 11. -/
noncomputable def rowsONEH11 : List Nat := nats% "
0x40d040b0010000d0002000c 0x41504130012000d0002000c 0x45f045d001100100002000c 0x4630461001200100002000c
0x4670465001300100002000c 0x47b0479001900100002000c 0x4c504c3001300120002000c 0x4c904c7001400120002000c
0x4d504d3001900120002000c 0x5020001001600020017 0x5080003001900020017 0x50e001a00010017 0x5160002002100020017
0x5180002002200020017 0x8052300000015 0x6052500000015 0x5220524052600000015 0xa054500000015 0xc054700000015
0x5440546054800000015 0x6054f00000015 0x8055100000015 0x54e0550055200000015 0x59002f055e00000015 0x55f056100000015
0x7b807ba07bc00000015 0x807bf00000015 0x607c100000015 0x7be07c007c200000015
0x7c301b40527027b001000090001000000030005000e 0x521027507c400000015 0x7c507c700000015
0x280025e0209001100050002000000030005000e 0x27c07c900000015 0x2407cb00000015 0x7c807ca07cc00000015
0x7cd027602090010000d0002000000030005000e 0x27c0278025d0010000d0004000000030005000e
0x27c025a02770010000d0004000000030005000e 0x27c026a0267001000090007000000030005000e 0x1007cf00000015 0x26a07d100000015
0x26b000f07d000000015 0x7d107d300000015 0x7ce07d007d200000015 0x1007d500000015 0xe07d700000015 0x26c07d700000015
0x26d000f07d600000015 0x7d707d900000015 0xa030a0500000015 0x2de09a5003a0a04001300100008000500050005000e
0x2d100290a0600000015 0xa070a0900000015 0x2ec0a0b00000015 0x9e0a0d00000015 0xa0a0a0c0a0e00000015 0x2e900290a1000000015
0xa110a1300000015 0x2f002ec02d800140013000e000500050005000e 0x2dd00370a1400000015 0xa150a1700000015
0x2e602e002c602eb001300120010000900050005000e 0xac0a1900000015 0x2e00a1b00000015 0xa180a1a0a1c00000015
0xae0a1f00000015 0x2d00a2100000015 0xa1e0a200a2200000015 0xae0a2500000015 0x2e80a2700000015 0x2e900ad0a2600000015
0xa270a2900000015 0xa240a260a2800000015 0x73902de02f30001001000020000001500050006000f 0xc060c080c0a00000015
0x2d001c803e1000600020000000c0004000d 0x2d0022203e7000600030000000c0004000d 0x68b01c803e50010000200010000000c0005000e
0x3e206e105a103a50010000a00020000000c0005000e 0x3e20c0d00000015 0x600c0f00000015 0xc0c0c0e0c1000000015
0x3eb008d0c1200000015 0xc130c1500000015 0x980c1700000015 0x960c1900000015 0xc160c180c1a00000015 0x3e700490c1c00000015
0xc1d0c1f00000015 0x96306fb0c1e0011000800050002000c0005000e 0x2d100a30c2000000015 0xc210c2300000015
0x3e5004d0c2400000015 0xc250c2700000015 0x3e20c2900000015 0x4e0c2b00000015 0xc280c2a0c2c00000015
0x3e40a3903a30010000a00070002000c0005000e 0x20c2f00000015 0x22c00a804730001001000020000001600100006000f
0x22c047000a70001001000020000001600100006000f 0x40a047200010010000d0000001600100006000f
0x34a0b1b047303e7000900080001001600100006000f 0x34a04700b1e03e7000900080001001600100006000f
0x3780462047303e7001200090001001600100006000f 0xde10060047503e7001000070000001800100006000f
0xdbd047a00b103e7001000090000001900100006000f 0x3aa0478046b00010014000a0000001900100006000f
0x9e3047a027b03e7000500030001001900100006000f 0x2e00464047903e7001300050001001900100006000f
0x2e0047a046703e7001300050001001900100006000f 0x378047f03e7001000090000001a00100006000f
0x378047c03e7001000090000001a00100006000f 0xac045c047d03e7001100100000001a00100006000f
0x45c047e00af03e7001100100000001a00100006000f 0xdf9047e03e500010012000c0001001a00100006000f
0x22c02de04810001000500020001001b00100006000f 0x3e20482027b0001000c00030000001c00100006000f
0x755097d048503e7000500020000001e00100006000f 0x2e00486045f03e7001100050000001f00100006000f
0x86f02e004890001000500030000002100100006000f 0x875048802e10001000500030000002100100006000f
0x2de0488086e0001000500030000002100100006000f 0x37a04880aa003e7000900080001002100100006000f
0xf5f01f804870010000200010000001f0005000e 0x30c04ba025500060003000000210004000d 0x43700070f6000000015
0xf610f6300000015 0x48801fe0f620010000d0001000000210005000e 0x4880f6500000015 0x300f6700000015 0xf640f660f6800000015
0x4b80f690399001100100009000000210005000e 0x36b002d0f6a00000015 0xf6b0f6d00000015 0x4a0f6f00000015 0x3980f7100000015
0xf6e0f700f7200000015 0x4c0f7500000015 0x4880f7700000015 0xf740f760f7800000015
0x4ba048a0254045b00110010000f000200210005000e 0x4e004b80f790255001200110010000200210005000e
0x4f804e2045a02a300130012000f000300210005000e 0x4f60f7b00000015 0x940f7d00000015 0xf7a0f7c0f7e00000015
0xa00f8100000015 0x4880f8300000015 0x151a1518151d0006000500040005000100050022
0x151214ec15270006000100000008000100050022 0x150414f415290004000300000008000100050022
0x1514152c14f70006000300000008000100050022 0x152815210004000300010008000100050022
0x152e15270006000400010008000100050022 0x152415330005000400010009000100050022 0x14fe15170006000300000011000100050022
0x14fd17b50010000000020001000000050024 0x17b614fd022c022a0020000100010010000000020001000200080024
0x17b8047514fd023e023c0030000100010010000200020001000200080024
0x17ba03ab14fd021e021c001403e700010010000600020001000200080024 0x150d17bd0010000000030001000000050024
0x17bf04760474150d028e028c0030000000010010000200030001000200080024
0x17c104760474150d028e028c0030000000010010000200030001000200080024 0x152717c3000a000000080001000000050024
0x152317c50007000000090001000000050024 0x17c603331523037a0378002003e700010007000000090001000200080024
0x17c9022e02301501049604980023000000010002000300130001000200080024
0x17c802e3151b04960498002303e700010005000300130001000200080024 0x28501c117ca00000015 0x17cb17cd00000015
0x1dc17cf00000015 0x1da17d100000015 0x17ce17d017d200000015
0x1a00031515c1039e03a0004703e700010005000600090007000200080024
0x19ff0314031615c1039e03a00047000000010005000600090007000200080024
0x19fe03cd15cd039e03a0004703e703e7000a000600090007000200080024 0x15cf1a03000d0000000a0007000000050024
0x1a04041315cf03b203b0002400010001000d0005000a0007000200080024 0x2d402d61a0600000015 0x21c021e1a0800000015
0x14cf1a0b00000015 0x16b116911a0c00000015 0x1a0d1a0f00000015 0x1cd1a1100000015 0x2251a1300000015 0x41f1a1500000015
0x4211a1700000015 0x4231a1900000015 0x14e11a1f00000015 0x14bb1a2100000015 0x14cb1a2300000015 0x14db1a2500000015
0x14e51a2700000015 0x45f1a2900000015 0x1d91a2b00000015 0x22f1a2d00000015 0x49d1a2f00000015 0x49f1a3100000015
0x2eb103b0003000400060002000500050010 0x2e3103b0003000400060002000500050010 0x2d1103d0006000200030004000500050010
0x2ed103d0006000200030004000500050010 0x2cd103d0006000200030004000500050010 0x2eb103f0005000400060002000500050010
0x2ef103f0005000400060002000500050010 0x2d110410006000200050004000500050010 0x2ed10410006000200050004000500050010
0x2d510410006000200050004000500050010 0x2d710430005000400030002000500050010 0x2e110430005000400030002000500050010
0x2d110450003000200050004000500050010 0x2db10450003000200050004000500050010 0x2d510450003000200050004000500050010
0x2d710470005000600030002000500050010 0x2e110470005000600030002000500050010 0x2d910490003000200050006000500050010
0x2e310490003000200050006000500050010 0x2d510490003000200050006000500050010 0x2e9104b0005000600030004000500050010
0x2e1104b0005000600030004000500050010 0x2eb104d0003000400050006000500050010 0x2e3104d0003000400050006000500050010
0x104c104a10481046104410421040103e103c103a103900000011 0x22d12b50003000100060000001000050010
0x45d12b50003000100060000001000050010 0x3ab12b70006000000030001001000050010 0x3ab12b90006000400010002001000050010
0x3e312bb0001000200060004001000050010 0x34b12bb0001000200060004001000050010 0x3d512bd0003000400010002001000050010
0x3e312bf0001000200030004001000050010 0x34b12bf0001000200030004001000050010 0x3d512c10003000400060002001000050010
0x46712c30006000200030004001000050010 0x3d512c50003000100060002001000050010 0x3ab12c70006000200030001001000050010
0x44f12c90003000100060004001000050010 0x3ab12cb0006000400030001001000050010
0x12ca12c812c612c412c212c012be12bc12ba12b812b612b412b212b012ae12ac12aa12a812a612a412a212a0129e129c129a12981296129412921290128f00000011
0x121e1215003c003a005500050043005a001000030012 0x12341217003c003a0055000500430058001000030012
0x128e1219003c003a0055000400020047005c001000030012 0x121e121b003c003a0055000400020047005a001000030012
0x1234121d003c003a00550004000200470058001000030012 0x11e8121b003c003a0055000400020047001d001000030012
0x121e114b003b005500050003005a001000030012 0x12341133003b0055000500030058001000030012
0x124a114d003b0055000400020007005f001000030012 0x1aca1b010005000000040003000000030001000000080027
0x1aca1b030001000000040003000000030001000000080027 0x1ace1b050001000000040005000000030001000000080027
0x1ad01b070004000500010003000000030001000000080027 0x1ad21b090001000300040005000000030001000000080027
0x1b081b061b041b021b001afe1afc1afb0005000000030001000000050028
0x1afa17bc1ae81ae61ae41ae21ae01ade1ad603e70002005a00000003000100060018
0x1afa17bc1ae81ae61ae41ae21ae01adf1adb1ad600020006005a00000003000100060018
0x1b0e1b290006000400010000000100030001000000080027 0x1b281b270004000100030001000000050028
0x1b2617bc1b241b221b201b1c1b1a1b161b1203e70002005000010003000100060018
0x1b101b2d0001000300050000000100030001000000080027 0x1b0a1b2f0005000000010003000100030001000000080027
0x1b101b310004000300050000000100030001000000080027 0x1b0c1b330004000300010000000100030001000000080027
0x1b0c1b350004000500010000000100030001000000080027 0x1b0c1b370004000500010003000100030001000000080027
0x1b101b390001000300040005000100030001000000080027 0x1b381b361b341b321b301b2e1b2c1b2b0005000100030001000000050028
0x1b2a17bc1b241b221b201b1c1b181b161b1203e70002005a00010003000100060018
0x1b101b3d0004000300050000000100030001000000080027 0x1b3c1b3b0004000100030001000000050028
0x1b2a17bc1b241b221b201b1c1b181b171b151b1200020006005a00010003000100060018
0x1b3a17bc1b241b221b1e1b1c1b181b171b151b1200020006007a00010003000100060018
0x1b421b550001000300050000000000080001000000080027"

/-- Rows, chunk 12. -/
noncomputable def rowsONEH12 : List Nat := nats% "
0x30056300000015 0x5a056500000015 0x5620564056600000015 0x5a056900000015 0x58056b00000015 0x59000f056a00000015
0x56b056d00000015 0x568056a056c00000015 0x10056f00000015 0x5a057100000015 0x56e0570057200000015
0x1ac01a401a1001400110010000000000005000e 0x14059d00000015 0x12059f00000015 0x59c059e05a000000015
0x1ba01ce00060002000000010004000d 0x1ba01b201d700060003000000010004000d 0x1cc01da01c900050004000200010004000d
0x1d401da01d100050004000300010004000d 0x1b605a300000015 0x51e05a500000015 0x5a205a405a600000015
0x1bc05a70192000500030001000000010005000e 0x605a900000015 0x805ab00000015 0x7d407d607d800000015
0x27c027007d20010000a0009000000030005000e 0x27a026e07d80010000a0009000000030005000e
0x27c07d9026f0010000a0009000000030005000e 0x27a07d302710010000a0009000000030005000e
0x27007d9027b0010000a0009000000030005000e 0x27b002f07da00000015 0x7db07dd00000015
0x280026c07dc001100100009000000030005000e 0x4607df00000015 0x26a07e100000015 0x7de07e007e200000015
0x26d004507e400000015 0x7e507e700000015 0x28007e900000015 0x1207eb00000015 0x7e807ea07ec00000015 0x287001307ee00000015
0x7ef07f100000015 0x25e025c01b4000500040003000100030005000e 0x4007f300000015 0x26007f300000015 0x3e07f500000015
0x25e07f500000015 0x7f207f407f600000015 0x2de02f407320001001000020000001500050006000f
0x8d502e002f50001001000040000001500050006000f 0x25e02f403e7000500030001001500050006000f
0x76d098d02f70001001000020000001700050006000f 0x9fb093d02fb03e7001000070000001800050006000f
0x641081302f903e7000300010001001800050006000f 0x9ab09b702fd03e7001000090000001900050006000f
0x9b102fc09b603e7001000090000001900050006000f 0x9b702fe09b003e7001000090000001900050006000f
0x2de09c102ff03e7001100100000001900050006000f 0x2de09cd02ff03e7001400100000001900050006000f
0x25e005802ff03e7000500030001001900050006000f 0x25e02fc005b03e7000500030001001900050006000f
0x2ea02fe03e7001300050001001900050006000f 0x2e0030002ef03e7001400100000001a00050006000f
0x83902d203050001000c00030000001b00050006000f 0x839030202d10001000c00030000001b00050006000f
0x1bc0306081c0001000300010000001c00050006000f 0x819030601bb0001000300010000001c00050006000f
0x2d00306025f0001000c00030000001c00050006000f 0x2ca030802ed00010013000a0001001f00050006000f
0x2ea030802c900010013000a0001001f00050006000f 0x971030a096a00010012000c0001002000050006000f
0x999030d0001000500030000002100050006000f 0x99f02c4030d03e7000900080001002100050006000f 0x40c3100000015
0xc2e0c300c3200000015 0x3eb00950c3400000015 0xc350c3700000015 0x3e7009f0c3800000015 0xc390c3b00000015
0x3eb00a10c3c00000015 0xc3d0c3f00000015 0x66f0c1b03f103e7000d000100000017000c0006000f
0xc330c1103f503e70010000700000018000c0006000f 0x2d203f802230001000500020001001b000c0006000f
0x37203fa0c1403e7001200090001001c000c0006000f 0x1c603fc00990001000c00010000001d000c0006000f
0x2d0040203e703e7001100050000001f000c0006000f 0xa2304040c3a03e70011000500000020000c0006000f
0x2d601ca0409000600020000000d0004000d 0x2d404100225000600030000000d0004000d 0x2d602760419000600040000000d0004000d
0x416027602d5000600040000000d0004000d 0x40a03d0000500030002000d0004000d 0x40c000801cd0010000d00010000000d0005000e
0x40a000601cb0010000d00010000000d0005000e 0x40a01cc00090010000d00010000000d0005000e 0x40e0c4100000015 0x80c4300000015
0x34c0488046103e7001200080001002100100006000f 0x37a04880dc203e7001200090001002100100006000f
0xdc90488037903e7001200090001002100100006000f 0x89702de048f0001000500030000002200100006000f
0x2e0048e08960001000500030000002200100006000f 0x466048e027b0001001300030000002200100006000f
0x3e4048e046100010012000c0001002200100006000f 0x462048e03e300010012000c0001002200100006000f
0xdcf048e040b00010012000d0001002200100006000f 0x34a0490046703e7001300080000002300100006000f
0x23001a4033700030001000000110004000d 0x27e035001a500040001000000110004000d 0x27e01a6034f00040001000000110004000d
0x2800452023100040003000000110004000d 0x2e2023000060003000000110004000d 0x23002e500060003000000110004000d
0x496027e02e300060004000000110004000d 0x3ac033500060003000100110004000d 0x4940350037f00050004000100110004000d
0x496045500060004000300110004000d 0x49a045c00060005000300110004000d 0x45e069101d9001000020001000000110005000e
0x45e01d60694001000020001000000110005000e 0x51e0dfb00000015 0x4920dfd00000015 0xf800f820f8400000015 0x4340f8700000015
0x4360f8900000015 0xf860f880f8a00000015 0x4e00f850f8b030f00120010000d000500210005000e 0x4880f8d00000015
0xae0f8f00000015 0xf8c0f8e0f9000000015 0x4e004b80f910435001200110010000d00210005000e
0x39804e0050703e7001200090001001600210006000f 0xf7305140f6c03e7000900080001001e00210006000f
0x2a204f805170001001300030000002100210006000f 0x30e0f7f05170001001300050000002100210006000f
0x36a04e0051703e7001200080001002100210006000f 0x48e03dc043b00050003000200220004000d
0x44c04fa040700060004000200220004000d 0x39b00070f9200000015 0xf930f9500000015 0x80f9700000015 0x39c0f9900000015
0xf960f980f9a00000015 0x4e40f9d00000015 0x80f9f00000015 0xf9c0f9e0fa000000015
0x48c025803dd0010000b0002000000220005000e 0x28501c717d400000015 0x17d517d700000015 0x1dc17d900000015 0x1da17db00000015
0x17d817da17dc00000015 0x1dc17df00000015 0x1da17e100000015 0x17de17e017e200000015 0x1dc17e500000015 0x2d217e700000015
0x17e417e617e800000015 0x3ed01c917ea00000015 0x17eb17ed00000015 0x1de153817ec00010013000c000c000100020006001f
0x27417ef00000015 0x3e217f100000015 0x17ee17f017f200000015 0x17f31536027b00010010000c000c000300020006001f
0x15341539000600040002000c000200050022 0x153717f500100000000c0002000000050024 0x1b217f700000015 0x2c217f900000015
0x17f617f817fa00000015 0x15f117fb154503e7000800010005000200030006001f 0x2e301b117fc00000015 0x4a31a3300000015
0x40f1a3500000015 0x1da01dc1a4600000015 0x14d31a4900000015 0x14d91a4b00000015 0x1a1e1a4d00000015 0x14e11a4f00000015
0x14e71a5100000015 0x4671a5300000015 0x1e11a5500000015 0x2371a5700000015 0x4eb1a5900000015 0x4ed1a5b00000015
0x4f11a5d00000015 0x4171a5f00000015 0x14d71a7100000015 0x14dd1a7300000015 0x14de1a4c1a7400000015 0x14e31a7700000015
0x1a791a751a7600060005000300010013000000060023 0x4671a7b00000015 0x1e11a7d00000015 0x2371a7f00000015 0x4eb1a8100000015
0x4ed1a8300000015 0x1038103700a100950018001d000500030012
0xa080a1202e902db02eb0c22104f03e70001000200000005000000000007002a 0x2df10530002000300050000000500050010
0x1bb10550005000000020003000500050010 0x2d710550005000000020003000500050010 0x2df10570004000300050000000500050010
0x25f10590005000000040003000500050010 0x2cf105b0004000300020000000500050010 0x2d3105b0004000300020000000500050010
0x25f105d0002000000040003000500050010 0x2d7105f0004000500020000000500050010 0x2d3105f0004000500020000000500050010
0x25f10610002000000040005000500050010 0x2d710630004000500020003000500050010 0x2d310630004000500020003000500050010
0x2df10650002000300040005000500050010 0x106410621060105e105c105a1058105610541052105100000011
0x1050103700a1009500180005000500030012 0x2e1106f0006000500040003000500050010 0x2e9106f0006000500040003000500050010
0x2e310710004000300060005000500050010 0x2eb10710004000300060005000500050010 0x1070106e106d00000011
0x106c106b00a0009e00950098009d000500030012 0x2df10770004000300050000000500050010
0x1250114f003b0055000400020007005d001000030012 0x128e1151003b0055000400020007005c001000030012
0x121e114f003b0055000400020007005a001000030012 0x124a1133003b005500030003005f001000030012
0x128e1133003b005500030003005c001000030012 0x40f12d10001000200050000001100050010 0x37f12d30005000000010002001100050010
0x40f12d50006000200050000001100050010 0x49b12d70005000000060002001100050010 0x31f12d90006000200010000001100050010
0x2e312db0001000000060002001100050010 0x37f12dd0006000500010000001100050010 0x2e312df0001000000060005001100050010
0x37f12e10006000500010002001100050010 0x44112e30001000200060005001100050010
0x12e212e012de12dc12da12d812d612d412d212d012cf00000011 0x12ce12cd00af00390041000a000b001100030012
0x12ce12e500af00390040003e000e000b001100030012 0x28112e90006000400010000001100050010
0x35112e90006000400010000001100050010 0x3ad12eb0001000000060004001100050010 0x12ea12e812e700000011
0x23112ef0001000300050000001100050010 0x37f12f10005000000010003001100050010 0x23112f30004000300050000001100050010
0x1b3e1b570005000000010003000000080001000000080027 0x1b421b590004000300050000000000080001000000080027
0x1b3e1b5b0005000000040003000000080001000000080027 0x1b3e1b5d0001000000040003000000080001000000080027
0x1b401b5f0001000000040005000000080001000000080027 0x1b421b610001000300040005000000080001000000080027
0x1b601b5e1b5c1b5a1b581b561b541b530005000000080001000000050028
0x1b5217c21b501b4e1b4c1b4a1b481b461b4403e70002005a00000008000100060018
0x1b661b7d0006000400010000000100080001000000080027 0x1b7c1b7b0004000100080001000000050028
0x1b7a17c21b781b761b741b721b701b6c1b6a03e70002005000010008000100060018
0x1b621b810001000300060000000100080001000000080027 0x1b661b830006000000010003000100080001000000080027
0x1b621b850004000300060000000100080001000000080027 0x1b681b870006000000040003000100080001000000080027
0x1b641b890004000300010000000100080001000000080027 0x1b661b8b0004000600010000000100080001000000080027
0x1b661b8d0004000600010003000100080001000000080027 0x1b8c1b8a1b881b861b841b821b801b7f0005000100080001000000050028
0x1b7e17c21b781b761b741b721b6e1b6c1b6a03e70002005800010008000100060018
0x1b961ba90005000000010002000100090001000000080027 0x1b901bab0004000200050000000100090001000000080027
0x1b961bad0005000000040002000100090001000000080027 0x1b901baf0004000200010000000100090001000000080027
0x1b941bb10001000000040002000100090001000000080027"

/-- Rows, chunk 13. -/
noncomputable def rowsONEH13 : List Nat := nats% "
0x5a805aa05ac00000015 0x605af00000015 0x805b100000015 0x5ae05b005b200000015 0x805b500000015 0x605b700000015
0x5b405b605b800000015 0x805bb00000015 0x605bd00000015 0x5ba05bc05be00000015 0x805c100000015 0x605c300000015
0x5c005c205c400000015 0x5c505ad053f001000060001000000010005000e 0x5bf05b3053d001000060001000000010005000e
0x805c700000015 0x605c900000015 0x5c605c805ca00000015 0x1b005cd00000015 0x1b205cf00000015 0x5cc05ce05d000000015
0x1da05d300000015 0x1dc05d500000015 0x5d205d405d600000015 0x1005d900000015 0x8c07f900000015 0x8a07fb00000015
0x7f807fa07fc00000015 0x27c07ff00000015 0x60080100000015 0x7fe0800080200000015 0x27b008d080400000015 0x805080700000015
0x8a080900000015 0x282080b00000015 0x808080a080c00000015 0xc080f00000015 0x260081100000015 0x80e0810081200000015
0x8e081500000015 0x25e081700000015 0x8140816081800000015 0x2610091081a00000015 0x81b081d00000015 0x536081f00000015
0x260082100000015 0x81e0820082200000015 0x539027b082400000015 0x825082700000015
0x272026a07fd01b5000c00090006000100030005000e 0x2c2030c02e703e7001200080001002100050006000f
0xa0f03120001001300050000002200050006000f 0x2d002e6031300010012000c0001002200050006000f
0x2d202e8031100010012000c0001002200050006000f 0x2e6031002d300010012000c0001002200050006000f
0x2d6031209ba00010012000d0001002200050006000f 0x31e0a2b00000015 0x5300a2d00000015 0xa2a0a2c0a2e00000015
0x32100950a3000000015 0xa310a3300000015 0x33a0336001400110007000000070005000e 0x140a3500000015 0x120a3700000015
0xa340a360a3800000015 0x4a0a3b00000015 0x3340a3d00000015 0xa3a0a3c0a3e00000015
0x3300012032f0010000a0007000200070005000e 0x32e0a4100000015 0xaa0a4300000015 0xa400a420a4400000015
0x33700590a4600000015 0xa470a4900000015 0x33b00590a4a00000015 0xc400c420c4400000015 0x4140c4700000015 0x80c4900000015
0xc460c480c4a00000015 0x60c4d00000015 0x41300070c4c00000015 0x4140c4f00000015 0xc4d0c5100000015 0xc4c0c4e0c5000000015
0x240c5300000015 0x220c5500000015 0xc520c540c5600000015 0x240c5900000015 0x220c5b00000015 0xc580c5a0c5c00000015
0x3760c5f00000015 0x220c6100000015 0xc5e0c600c6200000015 0x240c6500000015 0x220c6700000015 0xc640c660c6800000015
0x40c022403d10010000b00020000000d0005000e 0x220c6b00000015 0x240c6d00000015 0xc6a0c6c0c6e00000015
0xdfa0dfc0dfe00000015 0x45c0c4501d70010000d0001000000110005000e 0x45e023001a4037f001000090002000000110005000e
0xc0b02300411000d000b0002000000110005000e 0x45c023003d70010000b0002000000110005000e
0xd33040e022f0010000d0002000000110005000e 0x529034f0e0000000015 0xe010e0300000015 0x2e0e0500000015 0x300e0700000015
0xe040e060e0800000015 0x2e0e0b00000015 0x300e0d00000015 0xe0a0e0c0e0e00000015 0x4420e1100000015 0x300e1300000015
0xe100e120e1400000015 0x2e0e1700000015 0x300e1900000015 0xe160e180e1a00000015 0x2e0e1d00000015 0x300e1f00000015
0xe1c0e1e0e2000000015 0x2e0e2300000015 0x300e2500000015 0x48f00250fa200000015 0xfa30fa500000015
0x43802580fa40010000d0002000000220005000e 0x4e4039c036d001200090008000000220005000e 0x8e0fa700000015 0x4060fa900000015
0xfa60fa80faa00000015 0x8e0fad00000015 0x48c0faf00000015 0xfac0fae0fb000000015
0xfa10fb10f9b0201001200100009000100220005000e 0xfa10fb102020f94001200100009000100220005000e 0x560fb300000015
0x2580fb500000015 0xfb20fb40fb600000015 0x48c02a60fb70313001000050003000200220005000e
0x31002a60fb7048f001000050003000200220005000e 0x9e0fb900000015 0x2a40fbb00000015 0xfb80fba0fbc00000015
0x4e40fbf00000015 0xba0fc100000015 0xfbe0fc00fc200000015 0x4bf00550fc400000015 0xfc50fc700000015 0x17fd17ff00000015
0x15f7154817fe03e7001100010005000200030006001f 0x2e901b1180000000015 0x1801180300000015
0x160d154a180203e7001200010005000200030006001f 0x20e0210180400000015 0x21a180700000015 0x210180900000015
0x18061808180a00000015 0x180b155402c703e7000900020005000200030006001f 0x210180d00000015 0x20e180f00000015
0x180c180e181000000015 0x20e181300000015 0x210181500000015 0x18121814181600000015
0x181702d4155903e7000d00020005000200030006001f 0x181102d6155703e7000d00020005000200030006001f 0x210181900000015
0x22e181b00000015 0x1818181a181c00000015 0x181d155c02e303e7001100020005000200030006001f 0x20e181f00000015
0x234181f00000015 0x210182100000015 0x4f11a8500000015 0x4171a8700000015 0x14f11a9900000015 0x14f91a9b00000015
0x14fb1a9d00000015 0x14ff1a9f00000015 0x15011aa100000015 0x17b7160f1aa200000015 0x1aa31aa500000015 0x22b1aa500000015
0x23c023e1aa600000015 0x1aa717b91aa800000015 0x1aa91aab00000015 0x23d1aab00000015 0x22f1aad00000015 0x2431aaf00000015
0x21b1ab100000015 0x1a0917bb1ab200000015 0x1ab31ab500000015 0x21f1ab500000015 0x2451ab700000015 0x14e91ac900000015
0x14f31acb00000015 0x15031acd00000015 0x15071acf00000015 0x2e710770004000300050000000500050010
0x20f10790005000000040003000500050010 0x2e110790005000000040003000500050010 0x25f10790005000000040003000500050010
0x10781076107500000011 0x1074107300a0009e009500980085000500030012 0x1038107300a0009e00950098001d000500030012
0x104e107300a0009e009500980000001d00000005000000060029 0x2eb107d0003000400060001000500050010
0x2c1107f0006000100030004000500050010 0x2eb10810005000400060001000500050010 0x2c110830006000100050004000500050010
0x2e110850005000400030001000500050010 0x2c110870003000100050004000500050010 0x2e110890005000600030001000500050010
0x2c9108b0003000100050006000500050010 0x2e1108d0005000600030004000500050010 0x2eb108f0003000400050006000500050010
0x108e108c108a10881086108410821080107e107c107b00000011 0x2df10930001000300050000000500050010
0x2c510930001000300050000000500050010 0x20f10950005000000010003000500050010 0x2e110950005000000010003000500050010
0x19910950005000000010003000500050010 0x2c710950005000000010003000500050010 0x49512f50005000000040003001100050010
0x23112f70004000300010000001100050010 0x27f12f90001000000040003001100050010 0x37f12fb0004000500010000001100050010
0x27f12fd0001000000040005001100050010 0x37f12ff0004000500010003001100050010 0x45313010001000300040005001100050010
0x130012fe12fc12fa12f812f612f412f212f012ee12ed00000011
0xe0210c20b560a48033701a5130303e70003000400000011000000000007002a 0x12e612cd00ad0037003f000a00af001100030012
0x12ec12cd00ad0037003f000a00a5001100030012 0x130212cd00ad0037003f000a000000a500000011000000060029
0x41313090001000200050000001200050010 0x38113090001000200050000001200050010 0x1db130b0005000000010002001200050010
0x415130b0005000000010002001200050010 0x1a9130b0005000000010002001200050010 0x413130d0006000200050000001200050010
0x4c9130d0006000200050000001200050010 0x1db130f0005000000060002001200050010 0x415130f0005000000060002001200050010
0x2e7130f0005000000060002001200050010 0x2e913110006000200010000001200050010 0x32313110006000200010000001200050010
0x3b313110006000200010000001200050010 0x1b921bb30004000500010000000100090001000000080027
0x1b961bb50004000500010002000100090001000000080027 0x1bb41bb21bb01bae1bac1baa1ba81ba70005000100090001000000050028
0x1b961bb90005000400020001000100090001000000080027 0x1bb81bb70004000100090001000000050028
0x1bb617c41ba41ba21ba01b9e1b9c1b9803e7000200a000010009000100060018
0x1ba617c41ba41ba21ba01b9e1b9a1b9803e7000200a400010009000100060018
0x1ba617c41ba41ba21ba01b9e1b9d1b9b1b980002000600a400010009000100060018
0x1bc21bd300030004000600020001000c0002000000080027 0x1bc21bd500050004000600020001000c0002000000080027
0x1bc01bd700050004000300020001000c0002000000080027 0x1bc01bd900050006000300020001000c0002000000080027
0x1bbe1bdb00030002000500060001000c0002000000080027 0x1bc01bdd00050006000300040001000c0002000000080027
0x1bc21bdf00030004000500060001000c0002000000080027 0x1bde1bdc1bda1bd81bd61bd41bd21bd100050001000c0002000000050028
0x1bd017f41bce1bcc1bca1bc81bc61bc403e7000400e20001000c000200060018 0x1be81c0b0005000000030002000000020003000000080027
0x1c0a1c090004000000020003000000050028 0x1bea1c0f0006000500040003000000020003000000080027
0x1bec1c110004000300060005000000020003000000080027 0x1c101c0e1c0d0004000000020003000000050028
0x1c0c190e1c061c001bfe1bfc1bf61bf003e70008006200000002000300060018
0x1c08190e1c021c001bfe1bf81bf21bf003e7000800fe00000002000300060018 0x1c181c330001000200050000000100020003000000080027"

/-- Rows, chunk 14. -/
noncomputable def rowsONEH14 : List Nat := nats% "
0xe05db00000015 0x5d805da05dc00000015 0x1c405dd01d30010000a0007000000010005000e
0x1d801be01d3001100100007000000010005000e 0x1d401be01d7001100100007000000010005000e 0x1d3003105de00000015
0x5df05e100000015 0x1d601c205e0001100100009000000010005000e 0x1b1003f05e200000015 0x5e305e500000015
0x1da01b401b2001200030002000100010005000e 0xc05e700000015 0xa05e900000015 0x5e605e805ea00000015 0x1d605ef00000015
0x1d805f100000015 0x5ee05f005f200000015 0x1d605f700000015 0x1d805f900000015 0x5f605f805fa00000015
0x1cc01c801ba00a1000d000c0005000100010005000e 0x5cb05b9057f0010000e0005000100010005000e 0xc05fd00000015
0xa05ff00000015 0x5fc05fe060000000015 0x282026201b607c60012000c0006000100030005000e 0x282082900000015 0xa082b00000015
0x828082a082c00000015 0xa2082f00000015 0x26a083100000015 0x82e0830083200000015 0xa2083500000015 0x260083700000015
0x8340836083800000015 0x7ed0270027b00110010000a000200030005000e 0x27a026e07f000140010000a000200030005000e
0x5a083b00000015 0x260083d00000015 0x83a083c083e00000015 0x27100b1084000000015 0x841084300000015 0x26e084500000015
0xb2084700000015 0x8440846084800000015 0x26d0055084a00000015 0x84b084d00000015 0x27c084f00000015 0xb2085100000015
0x84e0850085200000015 0xa4b0a4d00000015 0x34c032a034100050003000100080004000d 0x33e035200050004000100080004000d
0x342035400060004000100080004000d 0x34e0358034b00060005000300080004000d 0x34e02c20217001100050002000000080005000e
0x341000f0a4e00000015 0xa4f0a5100000015 0x34a03420a500010000a0009000000080005000e 0x34500310a5200000015
0xa530a5500000015 0x34e033e0a540011000a0009000000080005000e 0x34a0a5700000015 0x34b002f0a5600000015 0x300a5900000015
0xa570a5b00000015 0xa560a580a5a00000015 0x35003400a5a001100100009000000080005000e
0xa5b033e0351001100100009000000080005000e 0x34a033e0359001400100009000000080005000e 0x100a5d00000015 0xe0a5f00000015
0xa5c0a5e0a6000000015 0x3440a6300000015 0x3420a6500000015 0x220c7100000015 0x4080c7300000015 0xc700c720c7400000015
0x220c7700000015 0x41a0c7900000015 0xc760c780c7a00000015 0x220c7d00000015 0x240c7f00000015 0xc7c0c7e0c8000000015
0x40c02ae0010000d00040000000d0005000e 0x417008d0c8200000015 0xc830c8500000015 0x40c0c8700000015 0x40a0c8900000015
0xc860c880c8a00000015 0xc690c570559000d000900060002000d0005000e 0xc630c5d0557000d000900060002000d0005000e
0xc810c6f055d0014000e000d0002000d0005000e 0xc7b0c75055b0014000e000d0002000d0005000e
0x412040e0c8b02250012001100100002000d0005000e 0x40c0c8d00000015 0xb20c8f00000015 0xc8c0c8e0c9000000015
0x40a0c9300000015 0xba0c9500000015 0xe220e240e2600000015 0x2e0e2900000015 0x45c0e2b00000015 0xe280e2a0e2c00000015
0xe2d037e001100100009000000110005000e 0x300e2f00000015 0x2e0e3100000015 0xe2e0e300e3200000015 0x300e3500000015
0x2e0e3700000015 0xe340e360e3800000015 0x140e3b00000015 0x120e3d00000015 0xe3a0e3c0e3e00000015 0x8a0e4100000015
0x4920e4300000015 0xe400e420e4400000015 0x495008d0e4600000015 0xe470e4900000015 0x3ad003f0e4a00000015
0xe4b0e4d00000015 0x6045e08ef01d9001100100005000100110005000e 0x808f501d8045f001100100005000100110005000e
0x49500a30e4e00000015 0xe4f0e5100000015 0x4bc0fc900000015 0x560fcb00000015 0xfc80fca0fcc00000015
0x48c0fcd050d03e7001100100000001900220006000f 0x48c050a0fc603e7001100100000001900220006000f
0x31204fa050b03e7001300050001001900220006000f 0x4fa050c031103e7001300050001001900220006000f
0xfab051202030001000c00010000001c00220006000f 0xfbd031205190001000500030000002200220006000f
0xfbd03110001000500030000002200220006000f 0x43a0fc3051900010012000d0001002200220006000f
0xfc3043900010012000d0001002200220006000f 0xc0fcf00000015 0xa0fd100000015 0xfce0fd00fd200000015 0x120fd500000015
0x140fd700000015 0xfd40fd60fd800000015 0x3ce0fd90fd30205000a00090002000100230005000e 0x37f056010c000000015
0x10c110c300000015 0x1b615d700000015 0x1b215d900000015 0x15d615d815da00000015
0x15db14b4020b03e7000300010002000100000006001f 0x181e1820182200000015 0x1823155e02e903e7001200020005000200030006001f
0x210182500000015 0x260182700000015 0x18241826182800000015 0x18291560020b03e7000500030005000200030006001f
0x2d6182b00000015 0x2d4182d00000015 0x182a182c182e00000015 0x25f0225183000000015 0x1831183300000015
0x182f1566183203e7000d00030005000200030006001f 0x210183500000015 0x20e183700000015 0x18341836183800000015
0x1839156a022503e7000d00050005000200030006001f 0x210183b00000015 0x2e4183d00000015 0x183a183c183e00000015
0x210184100000015 0x2e6184300000015 0x18401842184400000015 0x1845156e023303e7001200050005000200030006001f
0x210184700000015 0x2ea184900000015 0x150b1ad100000015 0x150d1ad300000015 0x150f1ad500000015 0x27b1ad700000015
0x17c01ad900000015 0x28e1ad81ada00000015 0x17be1add00000015 0x28d1adf00000015 0x27f1ae100000015 0x2931ae300000015
0x26d1ae500000015 0x2711ae700000015 0x2951ae900000015 0x14eb1b0b00000015 0x15051b0d00000015 0x15091b0f00000015
0x150d1b1100000015 0x27b1b1300000015 0x28e1adc1b1400000015 0x28d1b1700000015 0x28c1ad81b1600000015 0x27f1b1900000015
0x2931b1d00000015 0x26d1b2100000015 0x2711b2300000015 0x26110970004000300050000000500050010
0x2e710970004000300050000000500050010 0x20f10990005000000040003000500050010 0x2e110990005000000040003000500050010
0x25f10990005000000040003000500050010 0x261109b0004000300010000000500050010 0x2c3109b0004000300010000000500050010
0x20f109d0001000000040003000500050010 0x2bf109d0001000000040003000500050010 0x25f109d0001000000040003000500050010
0x261109f0004000500010000000500050010 0x2c3109f0004000500010000000500050010 0x2a910a10001000000040005000500050010
0x2c510a10001000000040005000500050010 0x25f10a10001000000040005000500050010 0x2e110a30004000500010003000500050010
0x2dd10a30004000500010003000500050010 0x2c310a30004000500010003000500050010 0x2df10a50001000300040005000500050010
0x2c510a50001000300040005000500050010 0x10a410a210a0109e109c109a1098109610941092109100000011
0x25f0a86095c096602e702dd10a700010004000000000005000000000007002a 0x106c1037009f00950018009d000500030012
0x10741037009f009500180085000500030012 0x10901069009f00940092003800a5000500030012
0x1db13130001000000060002001200050010 0x32113130001000000060002001200050010 0x2e713130001000000060002001200050010
0x2e913150006000500010000001200050010 0x38313150006000500010000001200050010 0x3b313150006000500010000001200050010
0x2b513170001000000060005001200050010 0x38113170001000000060005001200050010 0x44713190006000500010002001200050010
0x38313190006000500010002001200050010 0x3b313190006000500010002001200050010 0x413131b0001000200060005001200050010
0x381131b0001000200060005001200050010 0x131a13181316131413121310130e130c130a1308130700000011
0x13061305004f00a000f4001200030012 0x1ab131f0001000200040000001200050010 0x3eb13210004000000010002001200050010
0x2e913230006000200040000001200050010 0x3eb13250004000000060002001200050010 0x2e913270006000200010000001200050010
0x3b113290001000000060002001200050010 0x2e9132b0006000400010000001200050010 0x3b1132d0001000000060004001200050010
0x3eb132f0006000400010002001200050010 0x3b113310001000200060004001200050010
0x1c121c350005000000010002000100020003000000080027 0x1c141c370006000200050000000100020003000000080027
0x1c121c390005000000060002000100020003000000080027 0x1c141c3b0006000200010000000100020003000000080027
0x1c161c3d0001000000060002000100020003000000080027 0x1c141c3f0006000500010000000100020003000000080027
0x1c181c410001000000060005000100020003000000080027 0x1c1a1c430006000500010002000100020003000000080027
0x1c181c450001000200060005000100020003000000080027
0x1c441c421c401c3e1c3c1c3a1c381c361c341c321c310005000100020003000000050028
0x1c1c1c490004000300050000000100020003000000080027 0x1c481c470004000100020003000000050028
0x1c46190e1c2e1c2a1c281c261c241c1e03e70008007a00010002000300060018
0x1c30190e1c2c1c2a1c281c261c221c2003e7000800f400010002000300060018
0x1c46190e1c2f1c2d1c2a1c281c261c241c1e00070088007a00010002000300060018
0x1c7c1c881c801c841c781c741c8b0001000400000001006c000100000007002a
0x1c8a191a1c701c6e1c6c1c6a1c681c661c6403e7000000a50001006c000100060029
0x1c901ca700050000000200030001000d0003000000080027 0x1c921ca900040003000500000001000d0003000000080027
0x1c901cab00050000000400030001000d0003000000080027 0x1c921cad00040003000200000001000d0003000000080027
0x1c901caf00020000000400030001000d0003000000080027 0x1c921cb100040005000200000001000d0003000000080027
0x1c941cb300040005000200030001000d0003000000080027 0x1cb21cb01cae1cac1caa1ca81ca61ca500050001000d0003000000050028"

/-- Rows, chunk 15. -/
noncomputable def rowsONEH15 : List Nat := nats% "
0x5f3060105ed009b0011000c0007000100010005000e 0x8e060300000015 0x1c6060500000015 0x6020604060600000015
0x5fb060105f5009b0011000c000a000100010005000e 0x1dc01ca01c70012000d000c000100010005000e 0x94060900000015
0x92060b00000015 0x608060a060c00000015 0xa6060f00000015 0x1bc061100000015 0x60e0610061200000015 0x1c1004f061400000015
0x615061700000015 0x4a061900000015 0x1dc061b00000015 0x618061a061c00000015 0xa4061f00000015 0x1cc062100000015
0x61e0620062200000015 0xa4062500000015 0x1d6062700000015 0x6240626062800000015 0x1c7004f062a00000015 0x62b062d00000015
0x28500b1085400000015 0x855085700000015 0x2860270083f0014000a0005000300030005000e 0x284085900000015 0xba085b00000015
0x858085a085c00000015 0x85d02760260009f0012000d0005000300030005000e 0x2085f00000015 0x4086100000015
0x85e0860086200000015 0x2086500000015 0x26a086700000015 0x8640866086800000015 0x27c086b00000015 0x94086d00000015
0x27a086d00000015 0x27b0095086c00000015 0x86d086f00000015 0x86a086c086e00000015 0x27a087100000015 0x94087300000015
0x8700872087400000015 0x280087700000015 0x94087900000015 0x8760878087a00000015 0xa620a640a6600000015 0x120a6900000015
0x140a6b00000015 0xa680a6a0a6c00000015 0x33e0a6f00000015 0x140a7100000015 0xa6e0a700a7200000015 0x34a0a7500000015
0x120a7700000015 0xa740a760a7800000015 0x34b003f0a7a00000015 0xa7b0a7d00000015 0x34c0a7f00000015 0x34a0a8100000015
0xa7e0a800a8200000015 0x3560a8307450269001400100003000200080005000e 0x2c300490a8400000015 0xa850a8700000015
0x3420a8900000015 0x2a0a8b00000015 0xa880a8a0a8c00000015 0x34e0a8f00000015 0x2a0a9100000015 0xa8e0a900a9200000015
0x3420a9500000015 0xc920c940c9600000015 0x4100c9900000015 0x560c9b00000015 0xc980c9a0c9c00000015 0x40f00550c9e00000015
0xc9f0ca100000015 0x41b00550ca200000015 0xca30ca500000015 0x412040c027600120010000d0003000d0005000e 0x4180ca700000015
0x940ca900000015 0xca60ca80caa00000015 0xc97041e005500010010000d00000015000d0006000f
0x40a042000010010000d00000016000d0006000f 0xc9104260b4803e70010000900000019000d0006000f
0x40c04260ca003e70011001000000019000d0006000f 0xc9d0426040b03e70011001000000019000d0006000f
0x40c04260ca403e70014001000000019000d0006000f 0x2d60426041903e70013000500010019000d0006000f
0x416042602d503e70013000500010019000d0006000f 0x62303de042b0001000c00010000001b000d0006000f
0x2d4042c02250001000500020001001b000d0006000f 0x977042e074e03e7000500020000001e000d0006000f
0x9870430022503e7000500020000001f000d0006000f 0x9930432077c03e70005000200000020000d0006000f
0x34e0a3f022e051b001100080007000200110005000e 0xaa035002300bd80011000a0008000200110005000e
0x44035002300d94001100100008000200110005000e 0x14045c03af00110010000a000200110005000e
0x12045e03ad00110010000a000200110005000e 0x1403ac045f00110010000a000200110005000e
0x45c03ac001300110010000a000200110005000e 0x45e03ae001500110010000a000200110005000e
0xe45037c028003e90012000c0009000300110005000e 0xcb10abf0a2f02e3000e00090006000500110005000e 0x4920e5300000015
0x940e5500000015 0xe520e540e5600000015 0xa00e5900000015 0x4920e5b00000015 0xe580e5a0e5c00000015 0x4920e5f00000015
0x9e0e6100000015 0xe5e0e600e6200000015 0x49500290e6400000015 0xe650e6700000015
0x57c045c02e4044300110010000e000500110005000e 0x45c044002e4057f00110010000e000500110005000e
0x4100b250350045f0010000d0009000800110005000e 0x496003a045c0351001300110010000800110005000e 0x1c815dd00000015
0x1b215df00000015 0x15dc15de15e000000015 0x15e114b6022303e7000c00010002000100000006001f 0x20f01b115e200000015
0x15e315e500000015 0x1ba14b815e403e7000500020002000100000006001f 0x1b215e700000015 0x23015e900000015
0x15e615e815ea00000015 0x1bc15ed00000015 0x21415ef00000015 0x15ec15ee15f000000015 0x1bc15f300000015 0x22e15f500000015
0x15f215f415f600000015 0x1bc15f900000015 0x1ba15fb00000015 0x15f815fa15fc00000015 0x21015ff00000015 0x1d6160100000015
0x15fe1600160200000015 0x20f01d9160400000015 0x1605160700000015 0x15fd14ca160603e7001100050002000100000006001f
0x18461848184a00000015 0x184b1570023703e7001300050005000200030006001f 0x2d2184d00000015 0x214184f00000015
0x184c184e185000000015 0x2c30223185200000015 0x1853185500000015 0x18511572185403e7000c00080005000200030006001f
0x2d6185700000015 0x2d4185900000015 0x18561858185a00000015 0x2d10225185c00000015 0x185d185f00000015
0x185b157a185e03e7000d000c0005000200030006001f 0x2dd0223186000000015 0x1861186300000015 0x2d2186500000015
0x2d0186700000015 0x18641866186800000015 0x1869157c186203e7000f000c0005000200030006001f 0x2e70223186a00000015
0x186b186d00000015 0x234186f00000015 0x2d2187100000015 0x186e1870187200000015 0x2951b2500000015
0x1b1b1b190003000000010003000100050025 0x1b211b1f0005000000010003000100050025 0x14f71b3f00000015 0x15251b4100000015
0x152b1b4300000015 0x34b1b4500000015 0x35f1b4700000015 0x34f1b4900000015 0x3631b4b00000015 0x3411b4d00000015
0x3451b4f00000015 0x3651b5100000015 0x14f51b6300000015 0x15211b6500000015 0x15271b6700000015 0x152f1b6900000015
0x34b1b6b00000015 0x35f1b6d00000015 0x3631b7300000015 0x3411b7500000015 0x3451b7700000015 0x3651b7900000015
0x1b711b6f0003000000010008000100050025 0x17c7174f1b8e00000015 0x10a61069009f009400920038000000a500000005000000060029
0x106c1069009f009400920038009d000500030012 0x10741067009f0094009200380085000500030012
0x107a1037009f0093001800bd000500030012 0x10901037009f0093001800a5000500030012
0x10a61037009f00930018000000a500000005000000060029 0x31b10ab0004000300050000000600050010
0x21310ad0005000000040003000600050010 0x26310ad0005000000040003000600050010 0x10ac10aa10a900000011
0x10a8005d0043007a000600020012 0x35310b30006000500040003000800050010 0x34b10b50004000300060005000800050010
0x10b410b210b100000011 0x10b010af004b004700600062000800030012 0x10b010b7004a0048004700680062000800030012
0x26d10c90006000400010000000900050010 0x2c710c90006000400010000000900050010 0x33f10cb0001000000060004000900050010
0x36f10cb0001000000060004000900050010 0x10ca10c810c700000011 0x10c610c500b200b0002d008d00320050000900030012
0x33f10cf0001000200040000000900050010 0x37510d10004000000010002000900050010 0x2c710d30006000200040000000900050010
0x1330132e132c132a13281326132413221320131e131d00000011 0x131c1305004f00a00054001200030012
0xe6c0e6a0a320c360c3e0e78133300010001000400000012000000000007002a 0x13321305004f00a00000005400000012000000060029
0x13061337004e004c00a800f4001200030012 0x131c1335004e004c00a80054001200030012 0x417133d0001000200050000001300050010
0x387133f0005000000010002001300050010 0x41713410006000200050000001300050010 0x4e913430005000000060002001300050010
0x32513450006000200010000001300050010 0x3b513470001000000060002001300050010 0x38713490006000500010000001300050010
0x3b5134b0001000000060005001300050010 0x387134d0006000500010002001300050010 0x417134f0001000200060005001300050010
0x134e134c134a13481346134413421340133e133c133b00000011 0x133a13390053005000f4001300030012
0x38513550001000300050000001300050010 0x46713570005000000010003001300050010 0x4c313590004000300050000001300050010
0x467135b0005000000040003001300050010 0x355135d0004000300010000001300050010 0x339135f0001000000040003001300050010
0x35513610004000500010000001300050010 0x1ca419221ca21ca01c9e1c9c1c9a1c981c9603e7000800fa0001000d000300060018
0x1cba1ccf0003000400060002000000110003000000080027 0x1cba1cd10005000400060002000000110003000000080027
0x1cbc1cd30006000200050004000000110003000000080027 0x1cb41cd50005000400030002000000110003000000080027
0x1cb61cd70003000200050004000000110003000000080027 0x1cb61cd90003000200050006000000110003000000080027
0x1cb81cdb0003000400050006000000110003000000080027 0x1cda1cd81cd61cd41cd21cd01cce1ccd0005000000110003000000050028
0x1ccc192e1cca1cc61cc41cc21cc01cbe03e70008001d00000011000300060018 0x1cb81cdf0004000300060005000000110003000000080027
0x1cde1cdd0004000000110003000000050028 0x1cdc192e1cc81cc61cc41cc21cc01cbe03e70008009d00000011000300060018
0x1ccc192e1ccb1cc91cc61cc41cc21cc01cbe00070088001d00000011000300060018
0x1d061ce11ce31cfe1d0a1d021d0d03e70001000200010072000100000007002a
0x1d0c19301cfa1cf81cf61cf41cf21cf01cee03e7000000e200010072000100060029
0x1d361d2e1d321d401d3c1d151d3903e700000001000100a1000100000007002a
0x1d3819741d2a1d281d261d241d221d201d1e03e700000054000100a1000100060029
0x1d681d621d5e1d721d6e1d591d7503e700000001000000e1000100000007002a
0x1d7419f41d561d541d501d4e1d4c1d4a1d4803e7000000ab000000e1000100060029
0x1d781d8f0001000200050000000100050007000000080027 0x1d761d910005000000010002000100050007000000080027
0x1d781d930006000200050000000100050007000000080027 0x1d7a1d950006000200010000000100050007000000080027
0x1d7a1d970006000500010000000100050007000000080027"

/-- Packed rows of core ONEH, in chunks. -/
noncomputable def rowsONEH : List (List Nat) := [rowsONEH0, rowsONEH1, rowsONEH2, rowsONEH3, rowsONEH4, rowsONEH5, rowsONEH6, rowsONEH7, rowsONEH8, rowsONEH9,
  rowsONEH10, rowsONEH11, rowsONEH12, rowsONEH13, rowsONEH14, rowsONEH15]

/-- The unit of core ONEH: `[0126]` is not negative. -/
def unitsONEH : List LitW := [((false, W.base (V.ng (V.br 0 1 2 6))) : LitW)]

/-- The case clause of core ONEH: some entry of `Z` is nonzero, or `CaseT16`, or `[0134] > 0` (`¬ OnPL16`). -/
def clauseONEH : List LitW := [((true, W.base (V.lv 0 1 5 3 6)) : LitW), ((true, W.base (V.ng (V.lv 0 1 5 3 6))) : LitW), ((true, W.base (V.lv 0 1 6 3 5)) : LitW), ((true, W.base (V.ng (V.lv 0 1 6 3 5))) : LitW), ((true, W.base (V.kv 1 9 17)) : LitW), ((true, W.base (V.ng (V.kv 1 9 17))) : LitW), ((true, W.base (V.kv 1 10 16)) : LitW), ((true, W.base (V.ng (V.kv 1 10 16))) : LitW), ((true, W.base (V.fv 0 1 6)) : LitW), ((true, W.base (V.ng (V.fv 0 1 6))) : LitW), ((true, W.base (V.fv 3 1 4)) : LitW), ((true, W.base (V.ng (V.fv 3 1 4))) : LitW), ((true, W.base (V.fv 3 1 5)) : LitW), ((true, W.base (V.ng (V.fv 3 1 5))) : LitW), ((true, W.base (V.fv 3 4 5)) : LitW), ((true, W.base (V.ng (V.fv 3 4 5))) : LitW), ((true, W.base (V.fv 5 0 3)) : LitW), ((true, W.base (V.ng (V.fv 5 0 3))) : LitW), ((true, W.base (V.fv 5 0 6)) : LitW), ((true, W.base (V.ng (V.fv 5 0 6))) : LitW), ((true, W.base (V.lv 1 2 5 3 6)) : LitW), ((true, W.base (V.ng (V.lv 1 2 5 3 6))) : LitW), ((true, W.base (V.lv 1 2 6 3 5)) : LitW), ((true, W.base (V.ng (V.lv 1 2 6 3 5))) : LitW), ((true, W.base (V.fv 5 3 6)) : LitW), ((true, W.base (V.ng (V.fv 5 3 6))) : LitW), ((true, W.base (V.fv 6 3 5)) : LitW), ((true, W.base (V.ng (V.fv 6 3 5))) : LitW), ((true, W.base (V.lv 2 3 6 1 5)) : LitW), ((true, W.base (V.ng (V.lv 2 3 6 1 5))) : LitW), ((true, W.base (V.lv 3 4 6 1 5)) : LitW), ((true, W.base (V.ng (V.lv 3 4 6 1 5))) : LitW), ((true, W.base (V.lv 3 4 5 1 6)) : LitW), ((true, W.base (V.ng (V.lv 3 4 5 1 6))) : LitW), ((true, W.base (V.nv 2 3 5)) : LitW), ((true, W.base (V.ng (V.nv 2 3 5))) : LitW), ((true, W.base (V.tp 2 10)) : LitW), ((true, W.base (V.tq 2 10)) : LitW), ((true, W.base (V.tp 5 10)) : LitW), ((true, W.base (V.tq 5 10)) : LitW), ((true, W.base (V.br 0 1 3 4)) : LitW)]

/-- The case clause of core ONEH for the `sigma16` image. -/
def clause2ONEH : List LitW := [((true, W.base (V.kv 0 1 16)) : LitW), ((true, W.base (V.ng (V.kv 0 1 16))) : LitW), ((true, W.base (V.kv 0 2 13)) : LitW), ((true, W.base (V.ng (V.kv 0 2 13))) : LitW), ((true, W.base (V.lv 0 1 2 3 5)) : LitW), ((true, W.base (V.ng (V.lv 0 1 2 3 5))) : LitW), ((true, W.base (V.lv 0 1 3 2 5)) : LitW), ((true, W.base (V.ng (V.lv 0 1 3 2 5))) : LitW), ((true, W.base (V.fv 1 0 2)) : LitW), ((true, W.base (V.ng (V.fv 1 0 2))) : LitW), ((true, W.base (V.lv 3 4 5 0 2)) : LitW), ((true, W.base (V.ng (V.lv 3 4 5 0 2))) : LitW), ((true, W.base (V.fv 3 2 4)) : LitW), ((true, W.base (V.ng (V.fv 3 2 4))) : LitW), ((true, W.base (V.fv 3 2 5)) : LitW), ((true, W.base (V.ng (V.fv 3 2 5))) : LitW), ((true, W.base (V.fv 3 4 5)) : LitW), ((true, W.base (V.ng (V.fv 3 4 5))) : LitW), ((true, W.base (V.lv 1 2 5 0 3)) : LitW), ((true, W.base (V.ng (V.lv 1 2 5 0 3))) : LitW), ((true, W.base (V.fv 7 0 3)) : LitW), ((true, W.base (V.ng (V.fv 7 0 3))) : LitW), ((true, W.base (V.lv 2 5 6 0 3)) : LitW), ((true, W.base (V.ng (V.lv 2 5 6 0 3))) : LitW), ((true, W.base (V.lv 0 3 4 2 5)) : LitW), ((true, W.base (V.ng (V.lv 0 3 4 2 5))) : LitW), ((true, W.base (V.fv 7 0 6)) : LitW), ((true, W.base (V.ng (V.fv 7 0 6))) : LitW), ((true, W.base (V.lv 0 2 6 3 5)) : LitW), ((true, W.base (V.ng (V.lv 0 2 6 3 5))) : LitW), ((true, W.base (V.fv 7 3 6)) : LitW), ((true, W.base (V.ng (V.fv 7 3 6))) : LitW), ((true, W.base (V.nv 3 6 7)) : LitW), ((true, W.base (V.ng (V.nv 3 6 7))) : LitW), ((true, W.base (V.fv 2 3 5)) : LitW), ((true, W.base (V.ng (V.fv 2 3 5))) : LitW), ((true, W.base (V.tp 1 17)) : LitW), ((true, W.base (V.tq 1 17)) : LitW), ((true, W.base (V.tp 1 5)) : LitW), ((true, W.base (V.tq 1 5)) : LitW), ((true, W.base (V.br 2 3 4 6)) : LitW)]

end Minimality.H16K.SAT
