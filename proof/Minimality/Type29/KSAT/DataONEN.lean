module

public meta import Minimality.SAT.Data
public import Minimality.Type16SAT.TCore

@[expose] public section

/-!
Generated: untrusted data, every row is checked in Lean.

Names: terms of `W` (TCore) in the prefix notation of `prefix_terms%` (Minimality/SAT/Data.lean); variable `i` of a row is name `i`, counted from 1.
Rows: one number per clause, as `Minimality.SATRow.decRow` reads it: 16 bit digits, low digit first: family + 1, the number of
parameters, the parameters, and a code for each literal, `2 i + (1 if negated)`.  The quad relation rows (krelOK) are family 24.
-/

set_option maxRecDepth 100000

namespace Minimality.H29T.SAT
open Minimality.H16T.SAT

noncomputable def namesONEN0 : List W := prefix_terms% W Minimality.H29.SAT.V "
base fv 1 4 6 base ng fv 1 4 6 base kv 5 9 19 base ng kv 5 9 19 base kv 5 8 20 base ng kv 5 8 20 base fv 4 5 6 base ng
fv 4 5 6 base fv 8 1 4 base ng fv 8 1 4 base fv 7 1 5 base ng fv 7 1 5 base fv 3 1 4 base ng fv 3 1 4 base fv 2 1 4
base ng fv 2 1 4 base ng fv 3 1 6 base fv 2 1 6 base fv 3 2 4 base ng fv 3 2 4 base fv 1 2 4 base ng fv 1 2 4 base fv
0 3 4 base ng fv 0 3 4 base fv 1 3 4 base ng fv 1 3 4 base fv 0 3 6 base ng fv 0 3 6 base fv 1 3 6 base ng fv 1 3 6
base fv 3 4 6 base ng fv 3 4 6 base fv 0 4 6 base ng fv 0 4 6 base fv 2 4 6 base ng fv 2 4 6 base fv 0 5 6 base ng fv
0 5 6 base fv 2 5 6 base ng fv 2 5 6 base nv 1 2 4 base ng nv 1 2 4 base fv 4 3 5 base ng fv 4 3 5 base fv 0 3 5 base
ng fv 0 3 5 base fv 4 3 6 base ng fv 4 3 6 base fv 2 1 5 base ng fv 2 1 5 base fv 5 0 2 base ng fv 5 0 2 base fv 1 2 3
base ng fv 1 2 3 base fv 6 0 1 base ng fv 6 0 1 base ng fv 6 1 6 base fv 6 5 6 base ng fv 6 5 6 base ng fv 7 0 1 base
fv 7 0 2 base ng fv 7 0 2 base nv 1 2 7 base ng nv 1 2 7 base fv 8 0 1 base ng fv 8 0 1 base fv 8 0 2 base ng fv 8 0 2
base nv 1 2 8 base ng nv 1 2 8 base fv 8 2 4 base ng fv 8 2 4 base fv 3 1 2 base ng fv 3 1 2 base fv 4 0 5 base ng fv
4 0 5 base nv 0 3 5 base ng nv 0 3 5 base fv 5 0 3 base ng fv 5 0 3 base fv 5 2 3 base ng fv 5 2 3 base nv 0 3 6 base
ng nv 0 3 6 base fv 6 0 5 base ng fv 6 0 5 base nv 0 3 7 base ng nv 0 3 7 base fv 7 0 5 base ng fv 7 0 5 base fv 7 1 2
base ng fv 7 1 2 base fv 4 0 3 base ng fv 4 0 3 base nv 1 4 7 base ng nv 1 4 7 base ng fv 8 1 2 base nv 1 4 8 base ng
nv 1 4 8 base nv 0 5 6 base ng nv 0 5 6 base fv 6 1 5 base ng fv 6 1 5 base nv 0 6 8 base ng nv 0 6 8 base nv 1 6 8
base ng nv 1 6 8 base nv 2 4 7 base ng nv 2 4 7 base nv 2 4 8 base ng nv 2 4 8 base nv 3 4 7 base ng nv 3 4 7 base nv
3 5 6 base ng nv 3 5 6 base tp 0 1 base tp 0 2 base tp 0 4 base tq 0 4 base tp 0 5 base tp 0 6 base tq 0 6 base tq 0 7
base tp 0 8 base tq 0 8 base tp 0 9 base tq 0 9 base tp 0 11 base tq 0 11 base tp 0 12 base tq 0 12 base tp 0 13 base
tp 0 14 base tp 0 15 base tp 0 16 base tq 0 16 base tp 0 17 base tq 0 17 base tp 0 20 base tq 0 20 base tq 0 22 base
tp 0 26 base tq 0 26 base tq 0 27 base tp 0 29 base tp 0 30 base tp 0 31 base tq 0 32 base tq 0 36 base tp 0 37 base
tq 0 37 base tq 0 39 base tp 0 41 base tq 0 41 base tp 1 2 base tq 1 2 base tp 1 4 base tq 1 4 base tp 1 6 base tp 1 8
base tq 1 8 base tp 1 9 base tq 1 9 base tp 1 10 base tp 1 11 base tq 1 11 base tp 1 12 base tq 1 12 base tp 1 15 base
tq 1 15 base tp 1 16 base tq 1 16 base tq 1 18 base tp 1 19 base tp 1 20 base tp 1 23 base tq 1 23 base tq 1 26 base
tp 1 31 base tq 1 31 base tp 1 36 base tq 1 36 base tq 1 37 base tp 1 41 base tq 1 41 base tp 2 3 base tq 2 3 base tp
2 4 base tq 2 4 base tp 2 5 base tp 2 6 base tq 2 6 base tp 2 8 base tq 2 8 base tp 2 9 base tq 2 9 base tp 2 11 base
tq 2 11 base tp 2 12 base tq 2 12"

noncomputable def namesONEN1 : List W := prefix_terms% W Minimality.H29.SAT.V "
base tp 2 13 base tq 2 13 base tp 2 14 base tq 2 14 base tp 2 15 base tq 2 15 base tp 2 16 base tq 2 16 base tq 2 17
base tp 2 18 base tq 2 18 base tp 2 19 base tq 2 19 base tp 2 20 base tq 2 20 base tp 2 22 base tq 2 22 base tp 2 23
base tq 2 23 base tp 2 24 base tp 2 26 base tq 2 26 base tp 2 27 base tq 2 27 base tq 2 28 base tq 2 29 base tp 2 30
base tp 2 31 base tq 2 31 base tp 2 33 base tq 2 33 base tp 2 36 base tq 2 36 base tp 2 37 base tq 2 37 base tp 2 38
base tq 2 38 base tp 2 39 base tp 2 41 base tq 2 41 base tp 3 4 base tp 3 6 base tp 3 8 base tp 3 9 base tq 3 9 base
tq 3 11 base tp 3 12 base tq 3 12 base tp 3 15 base tp 3 16 base tq 3 16 base tq 3 23 base tp 3 31 base tq 3 36 base
tq 3 39 base tp 3 41 base tp 4 5 base tp 4 6 base tq 4 6 base tp 4 7 base tq 4 7 base tp 4 8 base tq 4 8 base tp 4 9
base tq 4 9 base tp 4 10 base tq 4 10 base tp 4 11 base tq 4 11 base tp 4 12 base tq 4 12 base tp 4 13 base tq 4 13
base tp 4 15 base tq 4 15 base tp 4 16 base tq 4 16 base tp 4 17 base tq 4 17 base tp 4 18 base tq 4 18 base tp 4 19
base tq 4 19 base tq 4 20 base tp 4 21 base tp 4 23 base tq 4 23 base tp 4 26 base tq 4 26 base tq 4 28 base tp 4 31
base tq 4 31 base tq 4 35 base tp 4 36 base tq 4 36 base tp 4 37 base tq 4 37 base tp 4 38 base tq 4 38 base tp 4 39
base tq 4 39 base tp 4 41 base tq 4 41 base tp 5 8 base tp 5 9 base tp 5 11 base tp 5 15 base tq 5 15 base tp 5 16
base tp 5 17 base tp 5 19 base tq 5 23 base tp 5 26 base tp 5 31 base tq 5 36 base tq 5 39 base tq 5 41 base tp 6 7
base tp 6 8 base tq 6 8 base tp 6 9 base tq 6 9 base tp 6 10 base tq 6 11 base tp 6 12 base tq 6 12 base tq 6 13 base
tp 6 18 base tq 6 18 base tp 6 19 base tp 6 20 base tq 6 20 base tq 6 22 base tp 6 26 base tp 6 27 base tp 6 31 base
tq 6 34 base tp 6 36 base tq 6 36 base tp 6 37 base tq 6 37 base tp 6 41 base tq 6 41 base tp 7 8 base tp 7 9 base tq
7 9 base tp 7 11 base tp 7 12 base tq 7 12 base tq 7 17 base tp 7 20 base tp 7 22 base tq 7 22 base tp 7 26 base tq 7
29 base tp 8 9 base tq 8 9 base tp 8 10 base tp 8 11 base tq 8 11 base tp 8 12 base tq 8 12 base tp 8 13 base tq 8 13
base tp 8 14 base tp 8 15 base tq 8 15 base tp 8 16 base tq 8 16 base tp 8 17 base tq 8 17 base tp 8 18 base tq 8 18
base tp 8 19 base tq 8 19 base tp 8 20 base tq 8 20 base tp 8 21 base tq 8 21 base tp 8 22 base tq 8 23 base tp 8 26
base tq 8 26 base tq 8 27 base tp 8 28 base tq 8 28 base tp 8 29 base tq 8 29 base tp 8 31 base tq 8 31 base tp 8 32
base tq 8 32 base tq 8 33 base tq 8 34 base tp 8 35 base tp 8 36 base tq 8 36 base tp 8 37 base tq 8 37 base tp 8 38"

noncomputable def namesONEN2 : List W := prefix_terms% W Minimality.H29.SAT.V "
base tq 8 38 base tp 8 39 base tq 8 39 base tp 8 41 base tq 8 41 base tq 8 42 base tp 9 10 base tp 9 11 base tq 9 11
base tp 9 12 base tq 9 12 base tp 9 13 base tp 9 14 base tp 9 15 base tq 9 15 base tp 9 16 base tq 9 16 base tp 9 17
base tq 9 17 base tp 9 18 base tq 9 18 base tp 9 19 base tp 9 20 base tq 9 20 base tp 9 21 base tp 9 22 base tq 9 22
base tq 9 23 base tp 9 26 base tq 9 26 base tp 9 27 base tq 9 27 base tp 9 28 base tp 9 29 base tq 9 29 base tq 9 30
base tp 9 31 base tq 9 31 base tp 9 34 base tp 9 35 base tp 9 36 base tq 9 36 base tp 9 37 base tq 9 37 base tp 9 38
base tq 9 38 base tp 9 39 base tq 9 39 base tp 9 41 base tq 9 41 base tp 9 42 base tq 9 42 base tp 10 16 base tp 10 17
base tp 10 19 base tp 10 22 base tp 10 26 base tp 10 31 base tq 10 39 base tp 11 12 base tq 11 12 base tp 11 13 base
tp 11 14 base tp 11 15 base tq 11 15 base tp 11 16 base tq 11 16 base tq 11 17 base tp 11 18 base tq 11 18 base tp 11
19 base tq 11 19 base tp 11 20 base tq 11 20 base tp 11 22 base tq 11 22 base tp 11 23 base tq 11 25 base tp 11 26
base tq 11 27 base tq 11 30 base tp 11 31 base tq 11 34 base tp 11 35 base tp 11 36 base tq 11 36 base tp 11 37 base
tq 11 37 base tp 11 41 base tq 11 41 base tp 11 42 base tq 11 42 base tp 12 13 base tp 12 15 base tq 12 15 base tp 12
16 base tq 12 16 base tp 12 17 base tq 12 18 base tp 12 19 base tp 12 20 base tq 12 20 base tp 12 21 base tq 12 21
base tp 12 22 base tp 12 23 base tq 12 23 base tp 12 26 base tq 12 26 base tq 12 29 base tp 12 30 base tp 12 31 base
tq 12 31 base tp 12 34 base tp 12 35 base tq 12 35 base tp 12 36 base tq 12 36 base tp 12 37 base tq 12 37 base tp 12
38 base tq 12 39 base tp 12 41 base tq 12 41 base tp 12 42 base tp 13 15 base tq 13 23 base tp 13 26 base tp 13 36
base tq 13 36 base tq 13 41 base tp 14 20 base tp 14 21 base tp 14 26 base tp 14 31 base tq 14 35 base tq 14 36 base
tq 14 41 base tp 15 16 base tp 15 17 base tq 15 18 base tp 15 19 base tq 15 19 base tp 15 20 base tq 15 20 base tp 15
22 base tq 15 22 base tq 15 26 base tq 15 27 base tp 15 28 base tq 15 28 base tp 15 29 base tq 15 29 base tp 15 30
base tp 15 36 base tq 15 36 base tp 15 37 base tq 15 37 base tp 15 38 base tq 15 38 base tp 15 41 base tq 15 42 base
tp 16 17 base tp 16 18 base tq 16 18 base tp 16 19 base tp 16 20 base tq 16 20 base tq 16 22 base tq 16 27 base tq 16
31 base tq 16 32 base tq 16 34 base tp 16 36 base tq 16 36 base tp 16 37 base tq 16 37 base tp 16 38 base tq 16 38
base tq 16 39 base tp 16 41 base tq 16 41 base tq 16 42 base tp 17 19 base tq 17 19 base tp 17 20 base tq 17 20 base
tq 17 26 base tp 17 34 base tq 17 36 base tp 17 38 base tq 17 41 base tp 18 19 base tq 18 19 base tp 18 20 base tp 18
31 base tq 18 31 base tp 18 36 base tq 18 36 base tp 18 38"

noncomputable def namesONEN3 : List W := prefix_terms% W Minimality.H29.SAT.V "
base tp 18 39 base tq 18 41 base tp 19 20 base tq 19 20 base tp 19 21 base tq 19 22 base tp 19 26 base tq 19 26 base
tp 19 28 base tp 19 31 base tq 19 31 base tq 19 32 base tq 19 34 base tq 19 35 base tp 19 36 base tq 19 36 base tp 19
37 base tp 19 38 base tp 19 39 base tq 19 39 base tp 19 41 base tq 19 41 base tq 19 42 base tp 20 22 base tp 20 23
base tq 20 23 base tp 20 26 base tp 20 31 base tq 20 31 base tp 20 36 base tq 20 36 base tp 20 39 base tq 20 39 base
tp 20 41 base tq 20 41 base tq 20 42 base tp 21 41 base tp 22 26 base tq 22 36 base tq 22 37 base tp 23 36 base tq 23
36 base tq 23 37 base tp 26 26 base tp 26 31 base tp 27 27 base tq 27 36 base tq 27 37 base tp 28 41 base tq 29 37
base tp 31 31 base tq 31 36 base tp 31 38 base tp 36 36 base tp 36 37 base tq 36 37 base tp 36 41 base tp 37 37 base
tp 37 41 base tp 38 38 base tp 39 39 base tp 41 41 base tp 42 42 base br 0 1 3 4 base ng br 0 1 3 4 base br 0 2 4 5
base ng br 0 2 4 5 base ng lv 0 3 4 1 5 base br 1 2 3 5 base ng br 1 2 3 5 base kv 1 2 4 base ng kv 1 2 15 base kv 1 2
16 base ng kv 1 7 9 base kv 1 7 15 base kv 1 8 15 base ng kv 1 9 12 base ng kv 1 9 16 base ng kv 1 11 15 base kv 1 15
17 base kv 1 15 19 base ng kv 2 0 2 base kv 2 0 8 base ng kv 2 0 8 base kv 2 2 8 base ng kv 2 8 11 base kv 3 4 8 base
ng kv 3 4 15 base kv 3 8 15 base ng kv 3 8 15 base kv 5 0 8 base kv 5 2 6 base kv 5 2 9 base ng kv 5 2 9 base kv 5 2
19 base kv 5 3 8 base kv 5 6 8 base kv 5 6 9 base ng kv 5 6 19 base kv 5 7 19 base kv 5 8 9 base kv 5 8 10 base kv 5 8
11 base kv 5 8 12 base kv 5 8 16 base kv 5 8 18 base kv 5 8 19 base kv 5 9 13 base kv 5 9 16 base kv 5 9 18 base kv 5
10 19 base kv 5 12 14 base kv 5 12 19 base kv 5 14 19 base ng kv 6 1 8 base ng kv 6 8 9 base ng kv 6 8 11 base ng kv 6
8 18 base ng kv 7 2 8 base kv 8 8 11 base ng kv 8 11 14 base ng kv 8 11 15 base ng kv 8 11 17 base ng kv 8 11 20 base
tpv 0 3 0 base tpv 0 259 256 base tpv 1 5 0 base tpv 1 133 128 base tpv 1 261 256 base tpv 2 12 0 base tpv 2 28 16
base tpv 2 44 32 base tpv 4 10 0 base tpv 4 26 16 base tpv 4 74 64 base tpv 4 90 80 base tpv 4 138 128 base tpv 4 154
144 base tpv 4 154 16 base tpv 6 17 0 base tpv 8 48 0 base tpv 8 52 48 base tpv 8 56 48 base tpv 8 60 48 base tpv 8
304 288 base tpv 8 304 256 base tpv 8 308 304 base tpv 8 308 48 base tpv 9 34 0 base tpv 9 38 0 base tpv 9 38 4 base
tpv 9 98 64 base tpv 9 102 68 base tpv 9 162 0 base tpv 9 162 160 base tpv 9 162 128 base tpv 9 166 4 base tpv 9 166
132 base tpv 11 68 0 base tpv 11 70 68 base tpv 11 100 32 base tpv 12 80 0 base tpv 12 82 80 base tpv 12 88 80 base
tpv 12 336 256 base tpv 12 338 256 base tpv 15 192 0 base tpv 15 194 192 base tpv 16 264 0 base tpv 17 384 0 base tpv
17 386 384 base tpv 17 400 384 base tpv 19 160 0 base tpv 19 164 160 base tpv 19 168 128 base tpv 20 288 0 base tpv 20
289 288 base tpv 21 9 8 base tpv 21 265 264 base tpv 22 33 0 base tpv 22 33 32 base tpv 22 161 128 base tpv 22 289 288
base tpv 22 289 256 base tpv 23 65 0 base tpv 23 65 64 base tpv 23 193 192 base tpv 23 321 256 base tpv 26 6 0 base
tpv 26 6 4 base tpv 26 38 4 base tpv 26 70 68 base tpv 26 134 132 base tpv 26 134 4 base tpv 26 262 256 base tpv 27 18
16 base tpv 28 66 0 base tpv 28 66 64 base tpv 28 322 256 base tpv 29 130 0"

noncomputable def namesONEN4 : List W := prefix_terms% W Minimality.H29.SAT.V "
base tpv 29 130 128 base tpv 30 258 256 base tpv 30 274 256 base tpv 31 20 0 base tpv 31 20 16 base tpv 31 276 16 base
tpv 33 132 128 base tpv 34 260 0 base tpv 34 260 256 base tpv 34 261 256 base tpv 35 24 16 base tpv 35 280 16 base tpv
35 281 264 base tpv 36 40 0 base tpv 36 40 32 base tpv 36 41 40 base tpv 36 44 32 base tpv 36 56 48 base tpv 36 56 16
base tpv 36 104 32 base tpv 36 104 64 base tpv 37 72 0 base tpv 37 72 64 base tpv 37 73 72 base tpv 37 74 64 base tpv
37 88 80 base tpv 38 136 0 base tpv 38 136 128 base tpv 38 137 136 base tpv 38 138 128 base tpv 38 168 160 base tpv 39
144 0 base tpv 39 144 128 base tpv 39 400 384 base tpv 41 96 0 base tpv 41 96 64 base tpv 41 98 64 base tpv 42 320 256
base yv 0 1 3 2 5 base yv 0 2 5 1 3 base yv 0 0 3 2 5 base yv 0 2 5 0 3 base yv 0 1 3 2 6 base yv 0 2 6 1 3 base yv 0
1 3 2 5 base yv 0 2 5 1 3 base yv 0 1 6 2 5 base yv 0 2 5 1 6 base yv 0 1 6 3 5 base yv 0 3 5 1 6 base yv 0 2 6 3 5
base yv 0 3 5 2 6 base yv 0 0 3 2 6 base yv 0 2 6 0 3 base yv 0 0 3 2 5 base yv 0 2 5 0 3 base yv 0 0 6 2 5 base yv 0
2 5 0 6 base yv 0 0 6 3 5 base yv 0 3 5 0 6 base yv 0 2 6 3 5 base yv 0 3 5 2 6 base yv 1 0 5 1 3 base yv 1 1 3 0 5
base yv 1 0 5 1 6 base yv 1 1 6 0 5 base yv 1 0 5 1 3 base yv 1 1 3 0 5 base yv 1 0 6 1 3 base yv 1 1 3 0 6 base yv 1
0 6 5 3 base yv 1 5 3 0 6 base yv 1 1 6 5 3 base yv 1 5 3 1 6 base yv 1 1 3 2 4 base yv 1 2 4 1 3 base yv 1 0 4 1 3
base yv 1 1 3 0 4 base yv 2 1 3 2 5 base yv 2 2 5 1 3 base yv 2 0 1 2 5 base yv 2 2 5 0 1 base yv 2 1 2 4 3 base yv 2
4 3 1 2 base yv 2 1 2 4 5 base yv 2 4 5 1 2 base yv 2 1 3 4 5 base yv 2 4 5 1 3 base yv 2 1 3 2 5 base yv 2 2 5 1 3
base yv 2 4 3 2 5 base yv 2 2 5 4 3 base yv 2 0 4 2 1 base yv 2 2 1 0 4 base yv 2 0 4 2 5 base yv 2 2 5 0 4 base yv 2
0 1 2 5 base yv 2 2 5 0 1 base yv 2 0 1 4 5 base yv 2 4 5 0 1 base yv 2 2 1 4 5 base yv 2 4 5 2 1 base yv 2 0 1 2 4
base yv 2 2 4 0 1 base yv 2 0 1 2 6 base yv 2 2 6 0 1 base yv 2 0 1 2 5 base yv 2 2 5 0 1 base yv 2 0 4 2 6 base yv 2
2 6 0 4 base yv 2 0 4 2 5 base yv 2 2 5 0 4 base yv 2 0 6 2 5 base yv 2 2 5 0 6 base yv 2 0 4 1 6 base yv 2 1 6 0 4
base yv 2 0 4 1 5 base yv 2 1 5 0 4 base yv 2 0 6 1 5 base yv 2 1 5 0 6 base yv 2 0 6 4 5 base yv 2 4 5 0 6 base yv 2
2 4 1 6 base yv 2 1 6 2 4 base yv 2 2 4 1 5 base yv 2 1 5 2 4 base yv 2 2 6 1 5 base yv 2 1 5 2 6 base yv 2 2 6 4 5
base yv 2 4 5 2 6 base yv 2 1 6 4 5 base yv 2 4 5 1 6 base yv 2 0 4 2 6 base yv 2 2 6 0 4 base yv 2 0 4 2 5 base yv 2
2 5 0 4 base yv 2 0 6 2 5 base yv 2 2 5 0 6 base yv 2 0 6 4 5 base yv 2 4 5 0 6 base yv 2 2 6 4 5 base yv 2 4 5 2 6
base yv 4 1 3 2 5 base yv 4 2 5 1 3 base yv 4 0 2 1 3 base yv 4 1 3 0 2 base yv 4 1 2 4 3 base yv 4 4 3 1 2 base yv 4
1 2 4 5 base yv 4 4 5 1 2 base yv 4 1 3 4 5 base yv 4 4 5 1 3 base yv 4 1 3 2 5 base yv 4 2 5 1 3 base yv 4 4 3 2 5
base yv 4 2 5 4 3 base yv 4 0 4 1 2 base yv 4 1 2 0 4 base yv 4 0 4 1 3 base yv 4 1 3 0 4 base yv 4 0 2 1 3 base yv 4
1 3 0 2 base yv 4 0 2 4 3 base yv 4 4 3 0 2 base yv 4 1 2 4 3 base yv 4 4 3 1 2 base yv 4 0 2 1 4 base yv 4 1 4 0 2
base yv 4 0 2 1 3 base yv 4 1 3 0 2 base yv 4 0 4 1 3 base yv 4 1 3 0 4 base yv 4 0 4 2 3 base yv 4 2 3 0 4 base yv 4
1 4 2 3 base yv 4 2 3 1 4 base yv 4 1 3 4 5 base yv 4 4 5 1 3 base yv 4 0 4 1 3 base yv 4 1 3 0 4 base yv 4 0 2 1 4
base yv 4 1 4 0 2 base yv 4 0 2 1 6 base yv 4 1 6 0 2 base yv 4 0 2 1 3 base yv 4 1 3 0 2 base yv 4 0 4 1 6 base yv 4
1 6 0 4 base yv 4 0 4 1 3 base yv 4 1 3 0 4 base yv 4 0 6 1 3 base yv 4 1 3 0 6 base yv 4 0 4 2 6 base yv 4 2 6 0 4
base yv 4 0 4 2 3 base yv 4 2 3 0 4 base yv 4 0 6 2 3 base yv 4 2 3 0 6 base yv 4 0 6 4 3 base yv 4 4 3 0 6"

noncomputable def namesONEN5 : List W := prefix_terms% W Minimality.H29.SAT.V "
base yv 4 1 4 2 6 base yv 4 2 6 1 4 base yv 4 1 4 2 3 base yv 4 2 3 1 4 base yv 4 1 6 2 3 base yv 4 2 3 1 6 base yv 4
1 6 4 3 base yv 4 4 3 1 6 base yv 4 2 6 4 3 base yv 4 4 3 2 6 base yv 4 1 6 4 3 base yv 4 4 3 1 6 base yv 4 1 6 4 5
base yv 4 4 5 1 6 base yv 4 1 3 4 5 base yv 4 4 5 1 3 base yv 4 1 3 6 5 base yv 4 6 5 1 3 base yv 4 4 3 6 5 base yv 4
6 5 4 3 base yv 4 0 4 1 6 base yv 4 1 6 0 4 base yv 4 0 4 1 3 base yv 4 1 3 0 4 base yv 4 0 6 1 3 base yv 4 1 3 0 6
base yv 4 0 6 4 3 base yv 4 4 3 0 6 base yv 4 1 6 4 3 base yv 4 4 3 1 6 base yv 6 0 4 1 6 base yv 6 1 6 0 4 base yv 6
0 4 1 5 base yv 6 1 5 0 4 base yv 6 0 6 1 5 base yv 6 1 5 0 6 base yv 6 0 6 4 5 base yv 6 4 5 0 6 base yv 6 1 6 4 5
base yv 6 4 5 1 6 base yv 8 0 4 2 6 base yv 8 2 6 0 4 base yv 8 0 4 2 5 base yv 8 2 5 0 4 base yv 8 0 6 2 5 base yv 8
2 5 0 6 base yv 8 0 6 4 5 base yv 8 4 5 0 6 base yv 8 2 6 4 5 base yv 8 4 5 2 6 base yv 8 0 1 2 5 base yv 8 2 5 0 1
base yv 8 0 2 3 4 base yv 8 3 4 0 2 base yv 8 0 2 3 6 base yv 8 3 6 0 2 base yv 8 0 2 3 5 base yv 8 3 5 0 2 base yv 8
0 4 3 6 base yv 8 3 6 0 4 base yv 8 0 4 3 5 base yv 8 3 5 0 4 base yv 8 0 6 3 5 base yv 8 3 5 0 6 base yv 8 0 4 2 6
base yv 8 2 6 0 4 base yv 8 0 4 2 5 base yv 8 2 5 0 4 base yv 8 0 6 2 5 base yv 8 2 5 0 6 base yv 8 0 6 4 5 base yv 8
4 5 0 6 base yv 8 3 4 2 6 base yv 8 2 6 3 4 base yv 8 3 4 2 5 base yv 8 2 5 3 4 base yv 8 3 6 2 5 base yv 8 2 5 3 6
base yv 8 3 6 4 5 base yv 8 4 5 3 6 base yv 8 2 6 4 5 base yv 8 4 5 2 6 base yv 8 0 2 3 1 base yv 8 3 1 0 2 base yv 8
0 2 3 5 base yv 8 3 5 0 2 base yv 8 0 1 3 5 base yv 8 3 5 0 1 base yv 8 0 1 2 5 base yv 8 2 5 0 1 base yv 8 3 1 2 5
base yv 8 2 5 3 1 base yv 8 2 5 3 6 base yv 8 3 6 2 5 base yv 8 2 5 3 4 base yv 8 3 4 2 5 base yv 8 2 6 3 4 base yv 8
3 4 2 6 base yv 8 2 6 5 4 base yv 8 5 4 2 6 base yv 8 3 6 5 4 base yv 8 5 4 3 6 base yv 8 1 3 2 5 base yv 8 2 5 1 3
base yv 8 0 4 2 6 base yv 8 2 6 0 4 base yv 8 0 4 2 3 base yv 8 2 3 0 4 base yv 8 0 6 2 3 base yv 8 2 3 0 6 base yv 8
0 6 4 3 base yv 8 4 3 0 6 base yv 8 2 6 4 3 base yv 8 4 3 2 6 base yv 8 2 6 3 4 base yv 8 3 4 2 6 base yv 8 1 3 2 6
base yv 8 2 6 1 3 base yv 8 1 3 2 4 base yv 8 2 4 1 3 base yv 8 1 6 2 4 base yv 8 2 4 1 6 base yv 8 1 6 3 4 base yv 8
3 4 1 6 base yv 8 2 6 3 4 base yv 8 3 4 2 6 base yv 8 1 3 2 6 base yv 8 2 6 1 3 base yv 8 1 3 2 5 base yv 8 2 5 1 3
base yv 8 1 6 2 5 base yv 8 2 5 1 6 base yv 8 1 6 3 5 base yv 8 3 5 1 6 base yv 8 2 6 3 5 base yv 8 3 5 2 6 base yv 9
0 4 2 6 base yv 9 2 6 0 4 base yv 9 0 4 2 5 base yv 9 2 5 0 4 base yv 9 0 6 2 5 base yv 9 2 5 0 6 base yv 9 0 6 4 5
base yv 9 4 5 0 6 base yv 9 2 6 4 5 base yv 9 4 5 2 6 base yv 9 0 4 1 2 base yv 9 1 2 0 4 base yv 9 0 2 3 4 base yv 9
3 4 0 2 base yv 9 0 2 3 6 base yv 9 3 6 0 2 base yv 9 0 2 3 5 base yv 9 3 5 0 2 base yv 9 0 4 3 6 base yv 9 3 6 0 4
base yv 9 0 4 3 5 base yv 9 3 5 0 4 base yv 9 0 6 3 5 base yv 9 3 5 0 6 base yv 9 0 4 2 6 base yv 9 2 6 0 4 base yv 9
0 4 2 5 base yv 9 2 5 0 4 base yv 9 0 6 2 5 base yv 9 2 5 0 6 base yv 9 0 6 4 5 base yv 9 4 5 0 6 base yv 9 3 4 2 6
base yv 9 2 6 3 4 base yv 9 3 4 2 5 base yv 9 2 5 3 4 base yv 9 3 6 2 5 base yv 9 2 5 3 6 base yv 9 3 6 4 5 base yv 9
4 5 3 6 base yv 9 2 6 4 5 base yv 9 4 5 2 6 base yv 9 0 4 1 2 base yv 9 1 2 0 4 base yv 9 0 4 1 3 base yv 9 1 3 0 4
base yv 9 0 2 1 3 base yv 9 1 3 0 2 base yv 9 0 2 4 3 base yv 9 4 3 0 2 base yv 9 1 2 4 3 base yv 9 4 3 1 2 base yv 9
0 3 2 4 base yv 9 2 4 0 3 base yv 9 0 3 2 6 base yv 9 2 6 0 3 base yv 9 0 3 2 5 base yv 9 2 5 0 3 base yv 9 0 4 2 6
base yv 9 2 6 0 4 base yv 9 0 4 2 5 base yv 9 2 5 0 4 base yv 9 0 6 2 5 base yv 9 2 5 0 6"

noncomputable def namesONEN6 : List W := prefix_terms% W Minimality.H29.SAT.V "
base yv 9 0 4 3 6 base yv 9 3 6 0 4 base yv 9 0 4 3 5 base yv 9 3 5 0 4 base yv 9 0 6 3 5 base yv 9 3 5 0 6 base yv 9
0 6 4 5 base yv 9 4 5 0 6 base yv 9 2 4 3 6 base yv 9 3 6 2 4 base yv 9 2 4 3 5 base yv 9 3 5 2 4 base yv 9 2 6 3 5
base yv 9 3 5 2 6 base yv 9 2 6 4 5 base yv 9 4 5 2 6 base yv 9 3 6 4 5 base yv 9 4 5 3 6 base yv 9 0 4 3 6 base yv 9
3 6 0 4 base yv 9 0 4 3 5 base yv 9 3 5 0 4 base yv 9 0 6 3 5 base yv 9 3 5 0 6 base yv 9 0 6 4 5 base yv 9 4 5 0 6
base yv 9 3 6 4 5 base yv 9 4 5 3 6 base yv 9 0 4 1 3 base yv 9 1 3 0 4 base yv 9 0 3 2 6 base yv 9 2 6 0 3 base yv 9
0 3 2 5 base yv 9 2 5 0 3 base yv 9 0 6 2 5 base yv 9 2 5 0 6 base yv 9 0 6 3 5 base yv 9 3 5 0 6 base yv 9 2 6 3 5
base yv 9 3 5 2 6 base yv 9 0 6 3 5 base yv 9 3 5 0 6 base yv 9 0 5 1 6 base yv 9 1 6 0 5 base yv 9 0 5 1 3 base yv 9
1 3 0 5 base yv 9 0 6 1 3 base yv 9 1 3 0 6 base yv 9 0 6 5 3 base yv 9 5 3 0 6 base yv 9 1 6 5 3 base yv 9 5 3 1 6
base yv 9 0 4 1 6 base yv 9 1 6 0 4 base yv 9 0 4 1 3 base yv 9 1 3 0 4 base yv 9 0 6 1 3 base yv 9 1 3 0 6 base yv 9
0 6 4 3 base yv 9 4 3 0 6 base yv 9 1 6 4 3 base yv 9 4 3 1 6 base yv 11 0 4 1 3 base yv 11 1 3 0 4 base yv 11 0 4 1 2
base yv 11 1 2 0 4 base yv 11 0 4 2 1 base yv 11 2 1 0 4 base yv 11 0 4 2 5 base yv 11 2 5 0 4 base yv 11 0 1 2 5 base
yv 11 2 5 0 1 base yv 11 0 1 4 5 base yv 11 4 5 0 1 base yv 11 2 1 4 5 base yv 11 4 5 2 1 base yv 11 0 4 2 6 base yv
11 2 6 0 4 base yv 11 0 4 2 5 base yv 11 2 5 0 4 base yv 11 0 6 2 5 base yv 11 2 5 0 6 base yv 11 0 6 4 5 base yv 11 4
5 0 6 base yv 11 2 6 4 5 base yv 11 4 5 2 6 base yv 12 0 4 1 3 base yv 12 1 3 0 4 base yv 12 0 2 1 3 base yv 12 1 3 0
2 base yv 12 0 4 3 1 base yv 12 3 1 0 4 base yv 12 0 4 3 5 base yv 12 3 5 0 4 base yv 12 0 1 3 5 base yv 12 3 5 0 1
base yv 12 0 1 4 5 base yv 12 4 5 0 1 base yv 12 3 1 4 5 base yv 12 4 5 3 1 base yv 12 0 2 3 1 base yv 12 3 1 0 2 base
yv 12 0 2 3 5 base yv 12 3 5 0 2 base yv 12 0 1 3 5 base yv 12 3 5 0 1 base yv 12 0 1 2 5 base yv 12 2 5 0 1 base yv
12 3 1 2 5 base yv 12 2 5 3 1 base yv 12 1 3 4 5 base yv 12 4 5 1 3 base yv 12 1 3 2 5 base yv 12 2 5 1 3 base yv 12 1
3 2 6 base yv 12 2 6 1 3 base yv 12 1 3 2 5 base yv 12 2 5 1 3 base yv 12 1 6 2 5 base yv 12 2 5 1 6 base yv 12 1 6 3
5 base yv 12 3 5 1 6 base yv 12 2 6 3 5 base yv 12 3 5 2 6 base yv 15 0 4 2 6 base yv 15 2 6 0 4 base yv 15 0 4 2 5
base yv 15 2 5 0 4 base yv 15 0 6 2 5 base yv 15 2 5 0 6 base yv 15 0 6 4 5 base yv 15 4 5 0 6 base yv 15 2 6 4 5 base
yv 15 4 5 2 6 base yv 15 0 3 2 6 base yv 15 2 6 0 3 base yv 15 0 3 2 5 base yv 15 2 5 0 3 base yv 15 0 6 2 5 base yv
15 2 5 0 6 base yv 15 0 6 3 5 base yv 15 3 5 0 6 base yv 15 2 6 3 5 base yv 15 3 5 2 6 base yv 16 0 4 2 6 base yv 16 2
6 0 4 base yv 16 0 4 2 3 base yv 16 2 3 0 4 base yv 16 0 6 2 3 base yv 16 2 3 0 6 base yv 16 0 6 4 3 base yv 16 4 3 0
6 base yv 16 2 6 4 3 base yv 16 4 3 2 6 base yv 16 0 4 1 6 base yv 16 1 6 0 4 base yv 16 0 4 1 5 base yv 16 1 5 0 4
base yv 16 0 6 1 5 base yv 16 1 5 0 6 base yv 16 0 6 4 5 base yv 16 4 5 0 6 base yv 16 1 6 4 5 base yv 16 4 5 1 6 base
yv 17 1 4 2 6 base yv 17 2 6 1 4 base yv 17 1 4 2 5 base yv 17 2 5 1 4 base yv 17 1 6 2 5 base yv 17 2 5 1 6 base yv
17 1 6 4 5 base yv 17 4 5 1 6 base yv 17 2 6 4 5 base yv 17 4 5 2 6 base yv 17 0 4 1 6 base yv 17 1 6 0 4 base yv 17 0
4 1 5 base yv 17 1 5 0 4 base yv 17 0 6 1 5 base yv 17 1 5 0 6 base yv 17 0 6 4 5 base yv 17 4 5 0 6 base yv 17 1 6 4
5 base yv 17 4 5 1 6 base yv 17 1 6 4 5 base yv 17 4 5 1 6 base yv 19 0 3 2 6 base yv 19 2 6 0 3 base yv 19 0 3 2 5
base yv 19 2 5 0 3 base yv 19 0 6 2 5 base yv 19 2 5 0 6 base yv 19 0 6 3 5 base yv 19 3 5 0 6 base yv 19 2 6 3 5 base
yv 19 3 5 2 6 base yv 19 0 5 1 6 base yv 19 1 6 0 5 base yv 19 0 5 1 3 base yv 19 1 3 0 5"

noncomputable def namesONEN7 : List W := prefix_terms% W Minimality.H29.SAT.V "
base yv 19 0 6 1 3 base yv 19 1 3 0 6 base yv 19 0 6 5 3 base yv 19 5 3 0 6 base yv 19 1 6 5 3 base yv 19 5 3 1 6 base
yv 19 0 4 1 3 base yv 19 1 3 0 4 base yv 19 0 6 3 5 base yv 19 3 5 0 6 base yv 19 3 6 4 5 base yv 19 4 5 3 6 base yv
20 0 5 1 3 base yv 20 1 3 0 5 base yv 20 0 1 2 5 base yv 20 2 5 0 1 base yv 20 0 1 2 3 base yv 20 2 3 0 1 base yv 20 0
5 2 3 base yv 20 2 3 0 5 base yv 20 0 5 1 3 base yv 20 1 3 0 5 base yv 20 2 5 1 3 base yv 20 1 3 2 5 base yv 20 1 3 2
6 base yv 20 2 6 1 3 base yv 20 1 3 2 4 base yv 20 2 4 1 3 base yv 20 1 6 2 4 base yv 20 2 4 1 6 base yv 20 1 6 3 4
base yv 20 3 4 1 6 base yv 20 2 6 3 4 base yv 20 3 4 2 6 base yv 20 1 3 2 5 base yv 20 2 5 1 3 base yv 20 2 6 3 4 base
yv 20 3 4 2 6 base yv 21 0 4 2 6 base yv 21 2 6 0 4 base yv 21 0 4 2 5 base yv 21 2 5 0 4 base yv 21 0 6 2 5 base yv
21 2 5 0 6 base yv 21 0 6 4 5 base yv 21 4 5 0 6 base yv 21 2 6 4 5 base yv 21 4 5 2 6 base yv 22 0 5 1 3 base yv 22 1
3 0 5 base yv 22 1 3 2 5 base yv 22 2 5 1 3 base yv 22 1 3 2 4 base yv 22 2 4 1 3 base yv 22 0 5 1 6 base yv 22 1 6 0
5 base yv 22 0 5 1 3 base yv 22 1 3 0 5 base yv 22 0 6 1 3 base yv 22 1 3 0 6 base yv 22 0 6 5 3 base yv 22 5 3 0 6
base yv 22 1 6 5 3 base yv 22 5 3 1 6 base yv 22 1 3 2 6 base yv 22 2 6 1 3 base yv 22 1 3 2 4 base yv 22 2 4 1 3 base
yv 22 1 6 2 4 base yv 22 2 4 1 6 base yv 22 1 6 3 4 base yv 22 3 4 1 6 base yv 22 2 6 3 4 base yv 22 3 4 2 6 base yv
23 0 3 2 6 base yv 23 2 6 0 3 base yv 23 0 3 2 5 base yv 23 2 5 0 3 base yv 23 0 6 2 5 base yv 23 2 5 0 6 base yv 23 0
6 3 5 base yv 23 3 5 0 6 base yv 23 2 6 3 5 base yv 23 3 5 2 6 base yv 23 0 4 2 6 base yv 23 2 6 0 4 base yv 23 0 4 2
5 base yv 23 2 5 0 4 base yv 23 0 6 2 5 base yv 23 2 5 0 6 base yv 23 0 6 4 5 base yv 23 4 5 0 6 base yv 23 2 6 4 5
base yv 23 4 5 2 6 base yv 23 0 3 2 5 base yv 23 2 5 0 3 base yv 26 0 4 1 2 base yv 26 1 2 0 4 base yv 26 0 4 2 6 base
yv 26 2 6 0 4 base yv 26 0 4 2 5 base yv 26 2 5 0 4 base yv 26 0 6 2 5 base yv 26 2 5 0 6 base yv 26 0 6 4 5 base yv
26 4 5 0 6 base yv 26 2 6 4 5 base yv 26 4 5 2 6 base yv 26 0 4 1 3 base yv 26 1 3 0 4 base yv 26 0 4 1 6 base yv 26 1
6 0 4 base yv 26 0 4 1 3 base yv 26 1 3 0 4 base yv 26 0 6 1 3 base yv 26 1 3 0 6 base yv 26 0 6 4 3 base yv 26 4 3 0
6 base yv 26 1 6 4 3 base yv 26 4 3 1 6 base yv 26 0 6 3 5 base yv 26 3 5 0 6 base yv 27 1 3 2 5 base yv 27 2 5 1 3
base yv 27 0 4 1 3 base yv 27 1 3 0 4 base yv 28 1 3 4 5 base yv 28 4 5 1 3 base yv 28 0 4 1 3 base yv 28 1 3 0 4 base
yv 29 0 4 1 3 base yv 29 1 3 0 4 base yv 29 1 3 4 5 base yv 29 4 5 1 3 base yv 30 1 2 4 3 base yv 30 4 3 1 2 base yv
30 1 2 4 5 base yv 30 4 5 1 2 base yv 30 1 3 4 5 base yv 30 4 5 1 3 base yv 30 1 3 2 5 base yv 30 2 5 1 3 base yv 30 4
3 2 5 base yv 30 2 5 4 3 base yv 30 1 3 2 5 base yv 30 2 5 1 3 base yv 31 0 1 2 5 base yv 31 2 5 0 1 base yv 31 1 3 2
5 base yv 31 2 5 1 3 base yv 31 0 4 2 6 base yv 31 2 6 0 4 base yv 31 0 4 2 5 base yv 31 2 5 0 4 base yv 31 0 6 2 5
base yv 31 2 5 0 6 base yv 31 0 6 4 5 base yv 31 4 5 0 6 base yv 31 2 6 4 5 base yv 31 4 5 2 6 base yv 31 1 3 2 6 base
yv 31 2 6 1 3 base yv 31 1 3 2 5 base yv 31 2 5 1 3 base yv 31 1 6 2 5 base yv 31 2 5 1 6 base yv 31 1 6 3 5 base yv
31 3 5 1 6 base yv 31 2 6 3 5 base yv 31 3 5 2 6 base yv 33 0 4 1 3 base yv 33 1 3 0 4 base yv 34 0 5 1 3 base yv 34 1
3 0 5 base yv 34 1 3 2 5 base yv 34 2 5 1 3 base yv 34 2 6 3 4 base yv 34 3 4 2 6 base yv 35 0 4 2 6 base yv 35 2 6 0
4 base yv 35 0 4 2 5 base yv 35 2 5 0 4 base yv 35 0 6 2 5 base yv 35 2 5 0 6 base yv 35 0 6 4 5 base yv 35 4 5 0 6
base yv 35 2 6 4 5 base yv 35 4 5 2 6 base yv 35 1 3 2 5 base yv 35 2 5 1 3 base yv 36 1 3 4 5 base yv 36 4 5 1 3 base
yv 36 3 6 4 5 base yv 36 4 5 3 6 base yv 36 0 1 2 5 base yv 36 2 5 0 1 base yv 36 1 3 2 5 base yv 36 2 5 1 3 base yv
36 0 4 2 1 base yv 36 2 1 0 4"

noncomputable def namesONEN8 : List W := prefix_terms% W Minimality.H29.SAT.V "
base yv 36 0 4 2 5 base yv 36 2 5 0 4 base yv 36 0 1 2 5 base yv 36 2 5 0 1 base yv 36 0 1 4 5 base yv 36 4 5 0 1 base
yv 36 2 1 4 5 base yv 36 4 5 2 1 base yv 36 0 4 2 6 base yv 36 2 6 0 4 base yv 36 0 4 2 5 base yv 36 2 5 0 4 base yv
36 0 6 2 5 base yv 36 2 5 0 6 base yv 36 0 6 4 5 base yv 36 4 5 0 6 base yv 36 2 6 4 5 base yv 36 4 5 2 6 base yv 36 1
2 4 3 base yv 36 4 3 1 2 base yv 36 1 2 4 5 base yv 36 4 5 1 2 base yv 36 1 3 4 5 base yv 36 4 5 1 3 base yv 36 1 3 2
5 base yv 36 2 5 1 3 base yv 36 4 3 2 5 base yv 36 2 5 4 3 base yv 36 2 5 3 6 base yv 36 3 6 2 5 base yv 36 2 5 3 4
base yv 36 3 4 2 5 base yv 36 2 6 3 4 base yv 36 3 4 2 6 base yv 36 2 6 5 4 base yv 36 5 4 2 6 base yv 36 3 6 5 4 base
yv 36 5 4 3 6 base yv 37 0 2 1 3 base yv 37 1 3 0 2 base yv 37 1 3 2 5 base yv 37 2 5 1 3 base yv 37 0 4 1 3 base yv
37 1 3 0 4 base yv 37 1 3 4 5 base yv 37 4 5 1 3 base yv 38 0 4 1 3 base yv 38 1 3 0 4 base yv 38 1 3 4 5 base yv 38 4
5 1 3 base yv 38 0 6 3 5 base yv 38 3 5 0 6 base yv 39 1 3 4 5 base yv 39 4 5 1 3 base yv 39 1 6 4 5 base yv 39 4 5 1
6 base yv 39 0 4 1 6 base yv 39 1 6 0 4 base yv 39 0 4 1 5 base yv 39 1 5 0 4 base yv 39 0 6 1 5 base yv 39 1 5 0 6
base yv 39 0 6 4 5 base yv 39 4 5 0 6 base yv 39 1 6 4 5 base yv 39 4 5 1 6 base yv 41 0 4 2 6 base yv 41 2 6 0 4 base
yv 41 0 4 2 5 base yv 41 2 5 0 4 base yv 41 0 6 2 5 base yv 41 2 5 0 6 base yv 41 0 6 4 5 base yv 41 4 5 0 6 base yv
41 2 6 4 5 base yv 41 4 5 2 6 base yv 41 0 4 1 3 base yv 41 1 3 0 4 base yv 41 0 4 3 6 base yv 41 3 6 0 4 base yv 41 0
4 3 5 base yv 41 3 5 0 4 base yv 41 0 6 3 5 base yv 41 3 5 0 6 base yv 41 0 6 4 5 base yv 41 4 5 0 6 base yv 41 3 6 4
5 base yv 41 4 5 3 6 base yv 42 1 3 4 5 base yv 42 4 5 1 3 z0 1 2 ka 1 2 5 F z0 1 9 ka 1 9 7 T z0 1 15 z0 2 8 rh 2 8 0
T ka 2 8 1 T ka 2 8 6 F z0 3 8 rh 3 8 15 F ka 3 8 1 T ka 3 8 6 F z0 5 8 ka 5 8 1 T z0 5 9 ka 5 9 4 T z0 5 16 ka 5 16 3
F ka 5 16 4 T z0 5 19 ka 5 19 4 T ka 5 19 8 F z0 6 8 ka 6 8 2 T z0 7 2 ka 7 2 5 T z0 8 11 ka 8 11 5 T qv 1 47 0 11 F
qv 1 47 0 2 F qv 1 47 0 1 F qv 1 47 0 8 F qv 1 47 0 19 F qv 1 47 0 17 T sf 1 1 15 1 [ 0 1 4 6 3 2 ] sf 1 1 15 1 [ 0 1
4 6 3 ] qv 1 179 6 11 T qv 1 179 8 11 T qv 1 179 11 19 F qv 1 179 11 17 T sf 1 5 19 1 [ 1 2 3 6 4 ] base fail 0 [ 1 2
3 5 ] base fail 0 [ 0 2 3 5 ] base fail 0 [ 1 2 3 6 5 ] base fail 0 [ 0 2 3 6 5 ] base fail 1 [ 0 1 5 3 ] base fail 1
[ 0 1 5 6 3 ] base fail 1 [ 1 2 3 4 ] base fail 1 [ 0 1 4 3 ] base fail 2 [ 1 2 3 5 ] base fail 2 [ 0 2 1 5 ] base
fail 2 [ 1 4 2 3 5 ] base fail 2 [ 0 2 4 1 5 ] base fail 2 [ 0 2 1 4 6 5 ] base fail 2 [ 0 2 4 6 5 ] base fail 4 [ 1 2
3 5 ] base fail 4 [ 0 1 2 3 ] base fail 4 [ 1 4 2 3 5 ] base fail 4 [ 0 1 4 2 3 ] base fail 4 [ 0 1 2 4 3 ] base fail
4 [ 1 4 3 5 ] base fail 4 [ 0 1 4 3 ] base fail 4 [ 0 1 2 4 6 3 ] base fail 4 [ 1 4 6 3 5 ] base fail 4 [ 0 1 4 6 3 ]
base fail 6 [ 0 1 4 6 5 ] base fail 8 [ 0 2 4 6 5 ] base fail 8 [ 0 2 1 5 ] base fail 8 [ 0 3 2 4 6 5 ] base fail 8 [
0 3 2 1 5 ] base fail 8 [ 2 3 5 6 4 ] base fail 8 [ 1 2 3 5 ] base fail 8 [ 0 2 4 6 3 ] base fail 8 [ 2 3 6 4 ] base
fail 8 [ 1 2 3 6 4 ] base fail 8 [ 1 2 3 6 5 ] base fail 9 [ 0 2 4 6 5 ] base fail 9 [ 0 1 4 2 ] base fail 9 [ 0 3 2 4
6 5 ] base fail 9 [ 0 1 4 2 3 ] base fail 9 [ 0 2 3 4 6 5 ] base fail 9 [ 0 3 4 6 5 ] base fail 9 [ 0 1 4 3 ] base
fail 9 [ 0 2 3 6 5 ] base fail 9 [ 0 3 6 5 ] base fail 9 [ 0 1 5 6 3 ] base fail 9 [ 0 1 4 6 3 ] base fail 11 [ 0 1 4
3 ] base fail 11 [ 0 1 4 2 ] base fail 11 [ 0 2 4 1 5 ] base fail 11 [ 0 2 4 6 5 ] base fail 12 [ 0 1 4 3 ] base fail
12 [ 0 1 2 3 ] base fail 12 [ 0 3 4 1 5 ] base fail 12 [ 0 3 2 1 5 ] base fail 12 [ 1 4 3 5 ] base fail 12 [ 1 2 3 5 ]
base fail 12 [ 1 2 3 6 5 ] base fail 15 [ 0 2 4 6 5 ] base fail 15 [ 0 2 3 6 5 ] base fail 16 [ 0 2 4 6 3 ] base fail
16 [ 0 1 4 6 5 ] base fail 17 [ 1 2 4 6 5 ] base fail 17 [ 0 1 4 6 5 ] base fail 17 [ 1 4 6 5 ] base fail 19 [ 0 2 3 6
5 ] base fail 19 [ 0 1 5 6 3 ] base fail 19 [ 0 1 4 3 ] base fail 19 [ 0 3 6 5 ]"

noncomputable def namesONEN9 : List W := prefix_terms% W Minimality.H29.SAT.V "
base fail 19 [ 3 4 6 5 ] base fail 20 [ 0 1 5 3 ] base fail 20 [ 0 2 1 5 3 ] base fail 20 [ 1 2 3 6 4 ] base fail 20 [
1 2 3 5 ] base fail 20 [ 2 3 6 4 ] base fail 21 [ 0 2 4 6 5 ] base fail 22 [ 0 1 5 3 ] base fail 22 [ 1 2 3 5 ] base
fail 22 [ 1 2 3 4 ] base fail 22 [ 0 1 5 6 3 ] base fail 22 [ 1 2 3 6 4 ] base fail 23 [ 0 2 3 6 5 ] base fail 23 [ 0
2 4 6 5 ] base fail 23 [ 0 2 3 5 ] base fail 26 [ 0 1 4 2 ] base fail 26 [ 0 2 4 6 5 ] base fail 26 [ 0 1 4 3 ] base
fail 26 [ 0 1 4 6 3 ] base fail 26 [ 0 3 6 5 ] base fail 27 [ 1 2 3 5 ] base fail 27 [ 0 1 4 3 ] base fail 28 [ 1 4 3
5 ] base fail 28 [ 0 1 4 3 ] base fail 29 [ 0 1 4 3 ] base fail 29 [ 1 4 3 5 ] base fail 30 [ 1 4 2 3 5 ] base fail 30
[ 1 2 3 5 ] base fail 31 [ 0 2 1 5 ] base fail 31 [ 1 2 3 5 ] base fail 31 [ 0 2 4 6 5 ] base fail 31 [ 1 2 3 6 5 ]
base fail 33 [ 0 1 4 3 ] base fail 34 [ 0 1 5 3 ] base fail 34 [ 1 2 3 5 ] base fail 34 [ 2 3 6 4 ] base fail 35 [ 0 2
4 6 5 ] base fail 35 [ 1 2 3 5 ] base fail 36 [ 1 4 3 5 ] base fail 36 [ 3 4 6 5 ] base fail 36 [ 0 2 1 5 ] base fail
36 [ 1 2 3 5 ] base fail 36 [ 0 2 4 1 5 ] base fail 36 [ 0 2 4 6 5 ] base fail 36 [ 1 4 2 3 5 ] base fail 36 [ 2 3 5 6
4 ] base fail 37 [ 0 1 2 3 ] base fail 37 [ 1 2 3 5 ] base fail 37 [ 0 1 4 3 ] base fail 37 [ 1 4 3 5 ] base fail 38 [
0 1 4 3 ] base fail 38 [ 1 4 3 5 ] base fail 38 [ 0 3 6 5 ] base fail 39 [ 1 4 3 5 ] base fail 39 [ 1 4 6 5 ] base
fail 39 [ 0 1 4 6 5 ] base fail 41 [ 0 2 4 6 5 ] base fail 41 [ 0 1 4 3 ] base fail 41 [ 0 3 4 6 5 ] base fail 42 [ 1
4 3 5 ] ty 1 2 0 3 5 0 6 ty 1 9 1 1 2 4 3 ty 1 9 1 4 3 1 2 ty 1 9 1 1 2 4 5 ty 1 9 1 1 3 4 5 ty 1 9 1 1 3 2 5 ty 1 9 1
4 3 2 5 ty 1 9 1 2 5 4 3 ty 1 9 1 1 3 4 5 ty 2 8 1 1 3 0 4 ty 3 8 1 1 3 0 4 ty 5 8 0 0 4 1 2 ty 5 8 0 0 4 1 2 ty 5 8 0
0 4 1 3 ty 5 8 0 0 2 1 3 ty 5 8 0 1 3 0 2 ty 5 8 0 0 2 4 3 ty 5 8 0 4 3 0 2 ty 5 8 0 4 3 1 2 ty 5 9 1 0 1 2 5 ty 5 9 1
0 2 3 1 ty 5 9 1 3 1 0 2 ty 5 9 1 0 2 3 5 ty 5 9 1 3 5 0 2 ty 5 9 1 0 1 3 5 ty 5 9 1 0 1 2 5 ty 5 9 1 3 1 2 5 ty 5 16
1 1 3 2 5 ty 5 19 0 2 6 3 4 ty 5 19 0 2 6 0 4 ty 5 19 0 0 4 2 3 ty 5 19 0 2 3 0 4 ty 5 19 0 0 6 2 3 ty 5 19 0 2 3 0 6
ty 5 19 0 0 6 4 3 ty 5 19 0 2 6 4 3 ty 6 8 1 1 2 0 4 ty 6 8 1 2 1 0 4 ty 6 8 1 0 4 2 5 ty 6 8 1 2 5 0 4 ty 6 8 1 0 1 2
5 ty 6 8 1 2 5 0 1 ty 6 8 1 0 1 4 5 ty 6 8 1 2 1 4 5 ty 7 2 0 1 3 0 4 ty 8 11 0 1 3 2 6 ty 8 11 0 1 3 2 4 ty 8 11 0 1
6 2 4 ty 8 11 0 2 4 1 6 ty 8 11 0 1 6 3 4 ty 8 11 0 3 4 1 6 ty 8 11 0 3 4 2 6 ty 8 11 0 3 4 2 6 tfail 1 2 0 [ 0 3 6 5
] tfail 1 9 1 [ 1 4 2 3 5 ] tfail 1 9 1 [ 1 4 3 5 ] tfail 2 8 1 [ 0 1 4 3 ] tfail 3 8 1 [ 0 1 4 3 ] tfail 5 8 0 [ 0 1
4 2 ] tfail 5 8 0 [ 0 1 4 2 3 ] tfail 5 9 1 [ 0 2 1 5 ] tfail 5 9 1 [ 0 3 2 1 5 ] tfail 5 16 1 [ 1 2 3 5 ] tfail 5 19
0 [ 2 3 6 4 ] tfail 5 19 0 [ 0 2 4 6 3 ] tfail 6 8 1 [ 0 1 4 2 ] tfail 6 8 1 [ 0 2 4 1 5 ] tfail 7 2 0 [ 0 1 4 3 ]
tfail 8 11 0 [ 1 2 3 6 4 ] tfail 8 11 0 [ 2 3 6 4 ] base gate T fv 1 2 3 T nv 0 3 6 base gate F gate T fv 1 2 3 T nv 0
3 6 F gate T ng fv 1 2 3 T ng nv 0 3 6 base gate T nv 0 3 6 T ng fv 1 2 3 base gate T fv 1 2 3 T ng nv 0 3 6 base gate
F gate T fv 1 2 3 T ng nv 0 3 6 F gate T nv 0 3 6 T ng fv 1 2 3 base gate T ng fv 1 2 4 T ng nv 0 3 6 base gate T fv 1
2 4 T nv 0 3 6 base gate F gate T fv 1 2 4 T nv 0 3 6 F gate T ng fv 1 2 4 T ng nv 0 3 6 base gate T nv 0 3 6 T ng fv
1 2 4 base gate T fv 1 2 4 T ng nv 0 3 6 base gate F gate T fv 1 2 4 T ng nv 0 3 6 F gate T nv 0 3 6 T ng fv 1 2 4
base gate T fv 3 2 4 T ng fv 6 0 1 base gate T fv 6 0 1 T ng fv 3 2 4 base gate F gate T fv 3 2 4 T ng fv 6 0 1 F gate
T fv 6 0 1 T ng fv 3 2 4 base gate T ng fv 1 2 3 T ng nv 0 5 6 base gate F gate T fv 1 2 3 T nv 0 5 6 F gate T ng fv 1
2 3 T ng nv 0 5 6 base gate T ng fv 5 2 3 T ng fv 6 0 1 base gate T fv 5 2 3 T fv 6 0 1 base gate F gate T fv 5 2 3 T
fv 6 0 1 F gate T ng fv 5 2 3 T ng fv 6 0 1 base gate T ng fv 1 3 6 T ng nv 0 6 8 base gate T fv 1 3 6 T nv 0 6 8 base
gate F gate T fv 1 3 6 T nv 0 6 8 F gate T ng fv 1 3 6 T ng nv 0 6 8 base gate T nv 1 6 8 T ng fv 0 3 6 base gate T fv
0 3 6 T ng nv 1 6 8 base gate F gate T fv 0 3 6 T ng nv 1 6 8 F gate T nv 1 6 8 T ng fv 0 3 6 base gate T ng fv 2 1 5
T ng nv 0 3 5 base gate T fv 2 1 5 T nv 0 3 5 base gate F gate T fv 2 1 5 T nv 0 3 5 F gate T ng fv 2 1 5 T ng nv 0 3
5 base gate T nv 0 3 5 T ng fv 2 1 5 base gate T fv 2 1 5 T ng nv 0 3 5 base gate F gate T fv 2 1 5 T ng nv 0 3 5 F
gate T nv 0 3 5 T ng fv 2 1 5 base gate T nv 0 3 5 T ng fv 2 5 6 base gate T fv 2 5 6 T ng nv 0 3 5 base gate F gate T
fv 2 5 6 T ng nv 0 3 5 F gate T nv 0 3 5 T ng fv 2 5 6 base gate T fv 5 0 3 T ng fv 0 5 6 base gate T fv 0 5 6 T ng fv
5 0 3 base gate F gate T fv 0 5 6 T ng fv 5 0 3 F gate T fv 5 0 3 T ng fv 0 5 6 base gate T ng fv 4 5 6 T ng fv 5 0 2
base gate T fv 4 5 6 T fv 5 0 2 base gate F gate T fv 4 5 6 T fv 5 0 2 F gate T ng fv 4 5 6 T ng fv 5 0 2 base gate T
ng fv 0 5 6 T ng fv 2 1 4 base gate F gate T fv 0 5 6 T fv 2 1 4 F gate T ng fv 0 5 6 T ng fv 2 1 4 base gate T ng fv
0 3 4 T ng nv 2 4 7 base gate T fv 0 3 4 T nv 2 4 7 base gate F gate T fv 0 3 4 T nv 2 4 7 F gate T ng fv 0 3 4 T ng
nv 2 4 7 base gate T fv 0 3 4 T ng nv 2 4 7 base gate F gate T fv 0 3 4 T ng nv 2 4 7 F gate T nv 2 4 7 T ng fv 0 3 4
base gate T nv 0 5 6 T ng fv 2 1 6 base gate T fv 2 1 6 T ng nv 0 5 6 base gate F gate T fv 2 1 6 T ng nv 0 5 6 F gate
T nv 0 5 6 T ng fv 2 1 6 base gate T fv 5 0 2 T ng fv 6 1 6 base gate F gate T fv 5 0 2 T ng fv 6 1 6 F gate T fv 6 1
6 T ng fv 5 0 2 base gate T nv 0 3 6 T ng fv 4 0 3 base gate F gate T fv 4 0 3 T ng nv 0 3 6 F gate T nv 0 3 6 T ng fv
4 0 3 base gate T ng fv 0 3 5 T ng fv 3 2 4 base gate T fv 0 3 5 T fv 3 2 4 base gate F gate T fv 0 3 5 T fv 3 2 4 F
gate T ng fv 0 3 5 T ng fv 3 2 4 base gate T fv 3 2 4 T ng fv 0 3 5 base gate T fv 0 3 5 T ng fv 3 2 4 base gate F
gate T fv 0 3 5 T ng fv 3 2 4 F gate T fv 3 2 4 T ng fv 0 3 5 base gate T ng fv 4 3 5 T ng nv 0 3 6 base gate T fv 4 3
5 T nv 0 3 6 base gate F gate T fv 4 3 5 T nv 0 3 6 F gate T ng fv 4 3 5 T ng nv 0 3 6 base gate T nv 0 3 6 T ng fv 4
3 5 base gate T fv 4 3 5 T ng nv 0 3 6 base gate F gate T fv 4 3 5 T ng nv 0 3 6 F gate T nv 0 3 6 T ng fv 4 3 5 base
gate T fv 6 1 5 T ng fv 7 1 2 base gate T fv 7 1 2 T ng fv 6 1 5 base gate F gate T fv 6 1 5 T ng fv 7 1 2 F gate T fv
7 1 2 T ng fv 6 1 5 base gate T fv 3 1 2 T nv 1 2 4"

noncomputable def namesONEN10 : List W := prefix_terms% W Minimality.H29.SAT.V "
base gate F gate T fv 3 1 2 T nv 1 2 4 F gate T ng fv 3 1 2 T ng nv 1 2 4 base gate T fv 4 0 5 T ng fv 2 1 4 base gate
T fv 2 1 4 T ng fv 4 0 5 base gate F gate T fv 2 1 4 T ng fv 4 0 5 F gate T fv 4 0 5 T ng fv 2 1 4 base gate T ng fv 3
1 4 T ng nv 1 2 4 base gate T fv 3 1 4 T nv 1 2 4 base gate F gate T fv 3 1 4 T nv 1 2 4 F gate T ng fv 3 1 4 T ng nv
1 2 4 base gate T ng fv 2 1 5 T ng fv 7 0 5 base gate F gate T fv 2 1 5 T fv 7 0 5 F gate T ng fv 2 1 5 T ng fv 7 0 5
base gate T ng fv 3 2 4 T ng nv 1 2 7 base gate T fv 3 2 4 T nv 1 2 7 base gate F gate T fv 3 2 4 T nv 1 2 7 F gate T
ng fv 3 2 4 T ng nv 1 2 7 base gate T ng fv 8 1 4 T ng nv 1 2 4 base gate T fv 8 1 4 T nv 1 2 4 base gate F gate T fv
8 1 4 T nv 1 2 4 F gate T ng fv 8 1 4 T ng nv 1 2 4 base gate T nv 1 4 8 T ng fv 2 1 4 base gate F gate T fv 2 1 4 T
ng nv 1 4 8 F gate T nv 1 4 8 T ng fv 2 1 4 base gate T ng fv 2 1 5 T ng fv 8 1 4 base gate T fv 2 1 5 T fv 8 1 4 base
gate F gate T fv 2 1 5 T fv 8 1 4 F gate T ng fv 2 1 5 T ng fv 8 1 4 base gate T ng fv 1 2 3 T ng fv 8 2 4 base gate T
fv 1 2 3 T fv 8 2 4 base gate F gate T fv 1 2 3 T fv 8 2 4 F gate T ng fv 1 2 3 T ng fv 8 2 4 base gate T fv 2 4 6 T
ng fv 1 3 6 base gate F gate T fv 1 3 6 T ng fv 2 4 6 F gate T fv 2 4 6 T ng fv 1 3 6 base gate T fv 4 0 3 T ng fv 7 0
5 base gate F gate T fv 4 0 3 T ng fv 7 0 5 F gate T fv 7 0 5 T ng fv 4 0 3 base gate T ng fv 3 1 4 T ng nv 1 4 7 base
gate T fv 3 1 4 T nv 1 4 7 base gate F gate T fv 3 1 4 T nv 1 4 7 F gate T ng fv 3 1 4 T ng nv 1 4 7 base gate T ng fv
4 0 5 T ng fv 7 1 5 base gate T fv 4 0 5 T fv 7 1 5 base gate F gate T fv 4 0 5 T fv 7 1 5 F gate T ng fv 4 0 5 T ng
fv 7 1 5 base gate T fv 7 1 5 T ng fv 4 0 5 base gate T fv 4 0 5 T ng fv 7 1 5 base gate F gate T fv 4 0 5 T ng fv 7 1
5 F gate T fv 7 1 5 T ng fv 4 0 5 base gate T fv 1 3 4 T ng nv 3 4 7 base gate F gate T fv 1 3 4 T ng nv 3 4 7 F gate
T nv 3 4 7 T ng fv 1 3 4 base gate T ng fv 3 2 4 T ng nv 1 6 8 base gate T fv 3 2 4 T nv 1 6 8 base gate F gate T fv 3
2 4 T nv 1 6 8 F gate T ng fv 3 2 4 T ng nv 1 6 8 base gate T nv 1 6 8 T ng fv 3 2 4 base gate T fv 3 2 4 T ng nv 1 6
8 base gate F gate T fv 3 2 4 T ng nv 1 6 8 F gate T nv 1 6 8 T ng fv 3 2 4 base gate T fv 6 0 5 T fv 8 2 4 base gate
F gate T fv 6 0 5 T fv 8 2 4 F gate T ng fv 6 0 5 T ng fv 8 2 4 base gate T fv 6 0 5 T ng fv 8 2 4 base gate F gate T
fv 6 0 5 T ng fv 8 2 4 F gate T fv 8 2 4 T ng fv 6 0 5 base gate T ng fv 1 4 6 T ng fv 4 0 5 base gate T fv 1 4 6 T fv
4 0 5 base gate F gate T fv 1 4 6 T fv 4 0 5 F gate T ng fv 1 4 6 T ng fv 4 0 5 base gate T fv 4 0 5 T ng fv 1 4 6
base gate T fv 1 4 6 T ng fv 4 0 5 base gate F gate T fv 1 4 6 T ng fv 4 0 5 F gate T fv 4 0 5 T ng fv 1 4 6 base gate
T nv 1 4 7 T ng fv 5 2 3 base gate T fv 5 2 3 T ng nv 1 4 7 base gate F gate T fv 5 2 3 T ng nv 1 4 7 F gate T nv 1 4
7 T ng fv 5 2 3 base gate T fv 4 5 6 T ng fv 1 2 4 base gate T fv 1 2 4 T ng fv 4 5 6 base gate F gate T fv 1 2 4 T ng
fv 4 5 6 F gate T fv 4 5 6 T ng fv 1 2 4 base gate T ng fv 1 2 4 T ng fv 8 1 4 base gate T fv 1 2 4 T fv 8 1 4 base
gate F gate T fv 1 2 4 T fv 8 1 4 F gate T ng fv 1 2 4 T ng fv 8 1 4 base gate T fv 6 1 5 T nv 1 4 8 base gate F gate
T fv 6 1 5 T nv 1 4 8 F gate T ng fv 6 1 5 T ng nv 1 4 8 base gate T nv 1 4 8 T ng fv 6 1 5 base gate T fv 6 1 5 T ng
nv 1 4 8 base gate F gate T fv 6 1 5 T ng nv 1 4 8 F gate T nv 1 4 8 T ng fv 6 1 5 base gate T ng fv 4 3 6 T ng nv 1 6
8 base gate F gate T fv 4 3 6 T nv 1 6 8 F gate T ng fv 4 3 6 T ng nv 1 6 8 base gate T nv 1 6 8 T ng fv 4 3 6 base
gate T fv 4 3 6 T ng nv 1 6 8 base gate F gate T fv 4 3 6 T ng nv 1 6 8 F gate T nv 1 6 8 T ng fv 4 3 6 base gate T fv
8 2 4 T ng fv 1 3 6 base gate T fv 1 3 6 T ng fv 8 2 4 base gate F gate T fv 1 3 6 T ng fv 8 2 4 F gate T fv 8 2 4 T
ng fv 1 3 6 base gate T ng fv 1 3 6 T ng fv 4 0 5 base gate T fv 1 3 6 T fv 4 0 5 base gate F gate T fv 1 3 6 T fv 4 0
5 F gate T ng fv 1 3 6 T ng fv 4 0 5 base gate T fv 4 0 5 T ng fv 1 3 6 base gate F gate T fv 1 3 6 T ng fv 4 0 5 F
gate T fv 4 0 5 T ng fv 1 3 6 base gate T ng fv 7 0 5 T ng nv 1 4 8 base gate T fv 7 0 5 T nv 1 4 8 base gate F gate T
fv 7 0 5 T nv 1 4 8 F gate T ng fv 7 0 5 T ng nv 1 4 8 base gate T ng fv 1 4 6 T ng fv 4 3 6 base gate T fv 1 4 6 T fv
4 3 6 base gate F gate T fv 1 4 6 T fv 4 3 6 F gate T ng fv 1 4 6 T ng fv 4 3 6 base gate T ng fv 1 4 6 T ng fv 6 0 5
base gate F gate T fv 1 4 6 T fv 6 0 5 F gate T ng fv 1 4 6 T ng fv 6 0 5 base gate T ng fv 6 1 5 T ng fv 7 0 5 base
gate T fv 6 1 5 T fv 7 0 5 base gate F gate T fv 6 1 5 T fv 7 0 5 F gate T ng fv 6 1 5 T ng fv 7 0 5 base gate T nv 1
6 8 T ng fv 5 2 3 base gate T fv 5 2 3 T ng nv 1 6 8 base gate F gate T fv 5 2 3 T ng nv 1 6 8 F gate T nv 1 6 8 T ng
fv 5 2 3 base gate T fv 6 5 6 T ng fv 1 2 3 base gate T fv 1 2 3 T ng fv 6 5 6 base gate F gate T fv 1 2 3 T ng fv 6 5
6 F gate T fv 6 5 6 T ng fv 1 2 3 base gate T ng fv 4 5 6 T ng fv 5 0 3 base gate T fv 4 5 6 T fv 5 0 3 base gate F
gate T fv 4 5 6 T fv 5 0 3 F gate T ng fv 4 5 6 T ng fv 5 0 3 base gate T fv 4 5 6 T ng fv 5 0 3 base gate T fv 5 0 3
T ng fv 4 5 6 base gate F gate T fv 4 5 6 T ng fv 5 0 3 F gate T fv 5 0 3 T ng fv 4 5 6 base gate T ng fv 2 5 6 T ng
fv 3 1 4 base gate T fv 2 5 6 T fv 3 1 4 base gate F gate T fv 2 5 6 T fv 3 1 4 F gate T ng fv 2 5 6 T ng fv 3 1 4
base gate T fv 3 1 4 T ng fv 2 5 6 base gate T fv 2 5 6 T ng fv 3 1 4 base gate F gate T fv 2 5 6 T ng fv 3 1 4 F gate
T fv 3 1 4 T ng fv 2 5 6 base gate T ng fv 5 0 3 T ng fv 6 1 5 base gate T fv 5 0 3 T fv 6 1 5 base gate F gate T fv 5
0 3 T fv 6 1 5 F gate T ng fv 5 0 3 T ng fv 6 1 5 base gate T fv 6 1 5 T ng fv 5 0 3 base gate T fv 5 0 3 T ng fv 6 1
5 base gate F gate T fv 5 0 3 T ng fv 6 1 5 F gate T fv 6 1 5 T ng fv 5 0 3 base gate T nv 3 5 6 T ng fv 2 1 5 base
gate T fv 2 1 5 T ng nv 3 5 6 base gate F gate T fv 2 1 5 T ng nv 3 5 6 F gate T nv 3 5 6 T ng fv 2 1 5 base gate T fv
5 2 3 T ng fv 3 4 6 base gate T fv 3 4 6 T ng fv 5 2 3 base gate F gate T fv 3 4 6 T ng fv 5 2 3 F gate T fv 5 2 3 T
ng fv 3 4 6 base gate T nv 3 5 6 T ng fv 2 4 6 base gate T fv 2 4 6 T ng nv 3 5 6 base gate F gate T fv 2 4 6 T ng nv
3 5 6 F gate T nv 3 5 6 T ng fv 2 4 6 base gate T ng fv 2 1 5 T ng fv 3 4 6 base gate T fv 2 1 5 T fv 3 4 6 base gate
F gate T fv 2 1 5 T fv 3 4 6 F gate T ng fv 2 1 5 T ng fv 3 4 6 base gate T fv 5 0 3 T fv 7 1 5 base gate F gate T fv
5 0 3 T fv 7 1 5 F gate T ng fv 5 0 3 T ng fv 7 1 5 base gate T fv 7 0 2 T ng fv 2 1 4 base gate T fv 2 1 4 T ng fv 7
0 2 base gate F gate T fv 2 1 4 T ng fv 7 0 2 F gate T fv 7 0 2 T ng fv 2 1 4 base gate T ng fv 5 0 2 T ng nv 2 4 7
base gate T fv 5 0 2 T nv 2 4 7 base gate F gate T fv 5 0 2 T nv 2 4 7 F gate T ng fv 5 0 2 T ng nv 2 4 7 base gate T
fv 7 1 5 T ng fv 2 1 4 base gate T fv 2 1 4 T ng fv 7 1 5 base gate F gate T fv 2 1 4 T ng fv 7 1 5 F gate T fv 7 1 5
T ng fv 2 1 4 base gate T ng fv 5 2 3 T ng nv 2 4 7 base gate T fv 5 2 3 T nv 2 4 7 base gate F gate T fv 5 2 3 T nv 2
4 7 F gate T ng fv 5 2 3 T ng nv 2 4 7 base gate T fv 5 2 3 T ng nv 2 4 7 base gate F gate T fv 5 2 3 T ng nv 2 4 7 F
gate T nv 2 4 7 T ng fv 5 2 3 base gate T ng fv 5 2 3 T ng nv 2 4 8 base gate T fv 5 2 3 T nv 2 4 8 base gate F gate T
fv 5 2 3 T nv 2 4 8 F gate T ng fv 5 2 3 T ng nv 2 4 8 base gate T ng fv 2 1 4 T ng fv 8 2 4 base gate T fv 2 1 4 T fv
8 2 4 base gate F gate T fv 2 1 4 T fv 8 2 4 F gate T ng fv 2 1 4 T ng fv 8 2 4 base gate T fv 8 2 4 T ng fv 2 1 4
base gate T fv 2 1 4 T ng fv 8 2 4 base gate F gate T fv 2 1 4 T ng fv 8 2 4 F gate T fv 8 2 4 T ng fv 2 1 4 base gate
T fv 6 0 5 T ng nv 2 4 8 base gate F gate T fv 6 0 5 T ng nv 2 4 8 F gate T nv 2 4 8 T ng fv 6 0 5 base gate T fv 6 5
6 T ng fv 2 1 4 base gate T fv 2 1 4 T ng fv 6 5 6 base gate F gate T fv 2 1 4 T ng fv 6 5 6 F gate T fv 6 5 6 T ng fv
2 1 4 base gate T ng fv 5 2 3 T ng fv 8 1 4 base gate T fv 5 2 3 T fv 8 1 4 base gate F gate T fv 5 2 3 T fv 8 1 4 F
gate T ng fv 5 2 3 T ng fv 8 1 4 base gate T ng fv 4 0 3 T ng nv 3 5 6 base gate T fv 4 0 3 T nv 3 5 6 base gate F
gate T fv 4 0 3 T nv 3 5 6 F gate T ng fv 4 0 3 T ng nv 3 5 6 base gate T nv 3 5 6 T ng fv 4 0 3 base gate T fv 4 0 3
T ng nv 3 5 6 base gate F gate T fv 4 0 3 T ng nv 3 5 6 F gate T nv 3 5 6 T ng fv 4 0 3 base gate T ng fv 3 2 4 T ng
fv 5 0 3 base gate T fv 3 2 4 T fv 5 0 3 base gate F gate T fv 3 2 4 T fv 5 0 3 F gate T ng fv 3 2 4 T ng fv 5 0 3
base gate T fv 5 0 3 T ng fv 3 2 4 base gate T fv 3 2 4 T ng fv 5 0 3 base gate F gate T fv 3 2 4 T ng fv 5 0 3 F gate
T fv 5 0 3 T ng fv 3 2 4 base gate T fv 8 2 4 T ng fv 3 1 4 base gate T fv 3 1 4 T ng fv 8 2 4 base gate F gate T fv 3
1 4 T ng fv 8 2 4 F gate T fv 8 2 4 T ng fv 3 1 4 base gate T ng fv 3 2 4 T ng fv 4 5 6 base gate T fv 3 2 4 T fv 4 5
6 base gate F gate T fv 3 2 4 T fv 4 5 6 F gate T ng fv 3 2 4 T ng fv 4 5 6 base gate T ng fv 8 1 4 T ng nv 3 4 7 base
gate T fv 8 1 4 T nv 3 4 7 base gate F gate T fv 8 1 4 T nv 3 4 7 F gate T ng fv 8 1 4 T ng nv 3 4 7 base gate T ng fv
3 1 4 T ng fv 4 3 6 base gate T fv 3 1 4 T fv 4 3 6 base gate F gate T fv 3 1 4 T fv 4 3 6 F gate T ng fv 3 1 4 T ng
fv 4 3 6 base gate T ng fv 1 2 3 T tp 0 1 base gate F gate T fv 1 2 3 T tq 0 1 F gate T ng fv 1 2 3 T tp 0 1 base gate
T fv 1 2 3 T tp 0 1 base gate F gate T fv 1 2 3 T tp 0 1 F gate T ng fv 1 2 3 T tq 0 1 base gate T fv 1 2 4 T tq 0 6
base gate F gate T fv 1 2 4 T tq 0 6 F gate T ng fv 1 2 4 T tp 0 6 base gate T fv 1 2 3 T tp 0 15 base gate F gate T
fv 1 2 3 T tp 0 15 F gate T ng fv 1 2 3 T tq 0 15 base gate T ng fv 1 3 6 T tp 0 15 base gate F gate T fv 1 3 6 T tq 0
15 F gate T ng fv 1 3 6 T tp 0 15 base gate T fv 1 4 6 T tp 0 15 base gate F gate T fv 1 4 6 T tp 0 15 F gate T ng fv
1 4 6 T tq 0 15 base gate T fv 8 0 1 T tq 0 4 base gate T ng fv 8 0 1 T tp 0 4 base gate F gate T fv 8 0 1 T tq 0 4 F
gate T ng fv 8 0 1 T tp 0 4"

noncomputable def namesONEN11 : List W := prefix_terms% W Minimality.H29.SAT.V "
base gate T fv 1 3 6 T tq 0 20 base gate T ng fv 1 3 6 T tp 0 20 base gate F gate T fv 1 3 6 T tq 0 20 F gate T ng fv
1 3 6 T tp 0 20 base gate T ng fv 2 1 4 T tq 0 6 base gate F gate T fv 2 1 4 T tp 0 6 F gate T ng fv 2 1 4 T tq 0 6
base gate T fv 2 1 5 T tp 0 1 base gate F gate T fv 2 1 5 T tp 0 1 F gate T ng fv 2 1 5 T tq 0 1 base gate T ng fv 2 5
6 T tq 0 9 base gate F gate T fv 2 5 6 T tp 0 9 F gate T ng fv 2 5 6 T tq 0 9 base gate T ng fv 2 1 5 T tq 0 20 base
gate T fv 2 1 5 T tp 0 20 base gate F gate T fv 2 1 5 T tp 0 20 F gate T ng fv 2 1 5 T tq 0 20 base gate T ng br 0 2 4
5 T tp 0 6 base gate T br 0 2 4 5 T tq 0 6 base gate F gate T br 0 2 4 5 T tq 0 6 F gate T ng br 0 2 4 5 T tp 0 6 base
gate T ng br 0 2 4 5 T tq 0 11 base gate T br 0 2 4 5 T tp 0 11 base gate F gate T br 0 2 4 5 T tp 0 11 F gate T ng br
0 2 4 5 T tq 0 11 base gate T br 0 2 4 5 T tp 0 4 base gate T ng br 0 2 4 5 T tq 0 4 base gate F gate T br 0 2 4 5 T
tp 0 4 F gate T ng br 0 2 4 5 T tq 0 4 base gate T ng fv 5 0 2 T tq 0 9 base gate T fv 5 0 2 T tp 0 9 base gate F gate
T fv 5 0 2 T tp 0 9 F gate T ng fv 5 0 2 T tq 0 9 base gate T ng fv 5 2 3 T tp 0 1 base gate T fv 5 2 3 T tq 0 1 base
gate F gate T fv 5 2 3 T tq 0 1 F gate T ng fv 5 2 3 T tp 0 1 base gate T fv 5 0 2 T tp 0 11 base gate T ng fv 5 0 2 T
tq 0 11 base gate F gate T fv 5 0 2 T tp 0 11 F gate T ng fv 5 0 2 T tq 0 11 base gate T fv 5 0 2 T tp 0 15 base gate
F gate T fv 5 0 2 T tp 0 15 F gate T ng fv 5 0 2 T tq 0 15 base gate T ng fv 4 0 5 T tq 0 2 base gate T fv 4 0 5 T tp
0 2 base gate F gate T fv 4 0 5 T tp 0 2 F gate T ng fv 4 0 5 T tq 0 2 base gate T ng fv 3 1 2 T tp 0 8 base gate T fv
3 1 2 T tq 0 8 base gate F gate T fv 3 1 2 T tq 0 8 F gate T ng fv 3 1 2 T tp 0 8 base gate T ng fv 3 1 2 T tp 0 9
base gate T fv 3 1 2 T tq 0 9 base gate F gate T fv 3 1 2 T tq 0 9 F gate T ng fv 3 1 2 T tp 0 9 base gate T fv 3 1 2
T tp 0 4 base gate T ng fv 3 1 2 T tq 0 4 base gate F gate T fv 3 1 2 T tp 0 4 F gate T ng fv 3 1 2 T tq 0 4 base gate
T fv 5 0 3 T tp 0 4 base gate T ng fv 5 0 3 T tq 0 4 base gate F gate T fv 5 0 3 T tp 0 4 F gate T ng fv 5 0 3 T tq 0
4 base gate T ng fv 3 1 4 T tp 0 11 base gate T fv 3 1 4 T tq 0 11 base gate F gate T fv 3 1 4 T tq 0 11 F gate T ng
fv 3 1 4 T tp 0 11 base gate T ng fv 6 0 5 T tp 0 2 base gate T fv 6 0 5 T tq 0 2 base gate F gate T fv 6 0 5 T tq 0 2
F gate T ng fv 6 0 5 T tp 0 2 base gate T fv 3 2 4 T tq 0 11 base gate T ng fv 3 2 4 T tp 0 11 base gate F gate T fv 3
2 4 T tq 0 11 F gate T ng fv 3 2 4 T tp 0 11 base gate T fv 4 0 3 T tq 0 11 base gate T ng fv 4 0 3 T tp 0 11 base
gate F gate T fv 4 0 3 T tq 0 11 F gate T ng fv 4 0 3 T tp 0 11 base gate T ng fv 5 0 3 T tq 0 9 base gate F gate T fv
5 0 3 T tp 0 9 F gate T ng fv 5 0 3 T tq 0 9 base gate T ng fv 4 0 5 T tq 0 6 base gate F gate T fv 4 0 5 T tp 0 6 F
gate T ng fv 4 0 5 T tq 0 6 base gate T fv 4 0 5 T tq 0 16 base gate T ng fv 4 0 5 T tp 0 16 base gate F gate T fv 4 0
5 T tq 0 16 F gate T ng fv 4 0 5 T tp 0 16 base gate T fv 7 1 5 T tp 0 4 base gate T ng fv 7 1 5 T tq 0 4 base gate F
gate T fv 7 1 5 T tp 0 4 F gate T ng fv 7 1 5 T tq 0 4 base gate T ng fv 7 0 5 T tq 0 9 base gate F gate T fv 7 0 5 T
tp 0 9 F gate T ng fv 7 0 5 T tq 0 9 base gate T fv 6 0 5 T tp 0 16 base gate T ng fv 6 0 5 T tq 0 16 base gate F gate
T fv 6 0 5 T tp 0 16 F gate T ng fv 6 0 5 T tq 0 16 base gate T ng fv 6 1 5 T tq 0 8 base gate T fv 6 1 5 T tp 0 8
base gate F gate T fv 6 1 5 T tp 0 8 F gate T ng fv 6 1 5 T tq 0 8 base gate T ng fv 6 1 5 T tp 0 8 base gate T fv 6 1
5 T tq 0 8 base gate F gate T fv 6 1 5 T tq 0 8 F gate T ng fv 6 1 5 T tp 0 8 base gate T ng fv 5 2 3 T tp 0 12 base
gate F gate T fv 5 2 3 T tq 0 12 F gate T ng fv 5 2 3 T tp 0 12 base gate T fv 0 3 4 T tq 1 11 base gate T ng fv 0 3 4
T tp 1 11 base gate F gate T fv 0 3 4 T tq 1 11 F gate T ng fv 0 3 4 T tp 1 11 base gate T ng fv 0 3 4 T tq 1 12 base
gate F gate T fv 0 3 4 T tp 1 12 F gate T ng fv 0 3 4 T tq 1 12 base gate T ng fv 1 2 4 T tp 1 8 base gate F gate T fv
1 2 4 T tq 1 8 F gate T ng fv 1 2 4 T tp 1 8 base gate T fv 1 2 3 T tp 1 4 base gate F gate T fv 1 2 3 T tp 1 4 F gate
T ng fv 1 2 3 T tq 1 4 base gate T ng fv 1 2 3 T tp 1 9 base gate T fv 1 2 3 T tq 1 9 base gate F gate T fv 1 2 3 T tq
1 9 F gate T ng fv 1 2 3 T tp 1 9 base gate T fv 6 0 1 T tp 1 4 base gate T ng fv 6 0 1 T tq 1 4 base gate F gate T fv
6 0 1 T tp 1 4 F gate T ng fv 6 0 1 T tq 1 4 base gate T fv 1 2 3 T tq 1 12 base gate T ng fv 1 2 3 T tp 1 12 base
gate F gate T fv 1 2 3 T tq 1 12 F gate T ng fv 1 2 3 T tp 1 12 base gate T fv 1 2 3 T tp 1 19 base gate T ng fv 1 2 3
T tq 1 19 base gate F gate T fv 1 2 3 T tp 1 19 F gate T ng fv 1 2 3 T tq 1 19 base gate T kv 5 8 20 T tp 1 9 base
gate F gate T kv 5 8 20 T tp 1 9 F gate T ng kv 5 8 20 T tq 1 9 base gate T fv 2 1 4 T tp 1 6 base gate T ng fv 2 1 4
T tq 1 6 base gate F gate T fv 2 1 4 T tp 1 6 F gate T ng fv 2 1 4 T tq 1 6 base gate T fv 4 0 3 T tq 1 4 base gate F
gate T fv 4 0 3 T tq 1 4 F gate T ng fv 4 0 3 T tp 1 4 base gate T fv 4 0 3 T tp 1 4 base gate T ng fv 4 0 3 T tq 1 4
base gate F gate T fv 4 0 3 T tp 1 4 F gate T ng fv 4 0 3 T tq 1 4 base gate T fv 3 2 4 T tq 1 11 base gate T ng fv 3
2 4 T tp 1 11 base gate F gate T fv 3 2 4 T tq 1 11 F gate T ng fv 3 2 4 T tp 1 11 base gate T ng fv 3 2 4 T tq 1 2
base gate T fv 3 2 4 T tp 1 2 base gate F gate T fv 3 2 4 T tp 1 2 F gate T ng fv 3 2 4 T tq 1 2 base gate T fv 4 0 3
T tp 1 8 base gate F gate T fv 4 0 3 T tp 1 8 F gate T ng fv 4 0 3 T tq 1 8 base gate T fv 4 0 3 T tp 1 12 base gate T
ng fv 4 0 3 T tq 1 12 base gate F gate T fv 4 0 3 T tp 1 12 F gate T ng fv 4 0 3 T tq 1 12 base gate T fv 4 0 3 T tq 1
16 base gate F gate T fv 4 0 3 T tq 1 16 F gate T ng fv 4 0 3 T tp 1 16 base gate T fv 4 0 3 T tp 1 16 base gate T ng
fv 4 0 3 T tq 1 16 base gate F gate T fv 4 0 3 T tp 1 16 F gate T ng fv 4 0 3 T tq 1 16 base gate T fv 4 0 3 T tp 1 20
base gate F gate T fv 4 0 3 T tp 1 20 F gate T ng fv 4 0 3 T tq 1 20 base gate T fv 5 0 3 T tp 1 8 base gate F gate T
fv 5 0 3 T tp 1 8 F gate T ng fv 5 0 3 T tq 1 8 base gate T ng fv 4 0 5 T tp 1 6 base gate F gate T fv 4 0 5 T tq 1 6
F gate T ng fv 4 0 5 T tp 1 6 base gate T fv 6 0 5 T tp 1 8 base gate T ng fv 6 0 5 T tq 1 8 base gate F gate T fv 6 0
5 T tp 1 8 F gate T ng fv 6 0 5 T tq 1 8 base gate T fv 6 0 5 T tq 1 11 base gate F gate T fv 6 0 5 T tq 1 11 F gate T
ng fv 6 0 5 T tp 1 11 base gate T fv 6 0 5 T tp 1 11 base gate T ng fv 6 0 5 T tq 1 11 base gate F gate T fv 6 0 5 T
tp 1 11 F gate T ng fv 6 0 5 T tq 1 11 base gate T ng fv 6 1 5 T tq 1 8 base gate T fv 6 1 5 T tp 1 8 base gate F gate
T fv 6 1 5 T tp 1 8 F gate T ng fv 6 1 5 T tq 1 8 base gate T fv 5 2 3 T tp 1 15 base gate T ng fv 5 2 3 T tq 1 15
base gate F gate T fv 5 2 3 T tp 1 15 F gate T ng fv 5 2 3 T tq 1 15 base gate T fv 0 3 5 T tp 2 8 base gate F gate T
fv 0 3 5 T tp 2 8 F gate T ng fv 0 3 5 T tq 2 8 base gate T fv 0 4 6 T tp 2 8 base gate T ng fv 0 4 6 T tq 2 8 base
gate F gate T fv 0 4 6 T tp 2 8 F gate T ng fv 0 4 6 T tq 2 8 base gate T fv 0 4 6 T tq 2 15 base gate F gate T fv 0 4
6 T tq 2 15 F gate T ng fv 0 4 6 T tp 2 15 base gate T ng fv 0 3 4 T tp 2 19 base gate T fv 0 3 4 T tq 2 19 base gate
F gate T fv 0 3 4 T tq 2 19 F gate T ng fv 0 3 4 T tp 2 19 base gate T ng fv 1 2 3 T tq 2 8 base gate T fv 1 2 3 T tp
2 8 base gate F gate T fv 1 2 3 T tp 2 8 F gate T ng fv 1 2 3 T tq 2 8 base gate T fv 1 2 4 T tp 2 8 base gate F gate
T fv 1 2 4 T tp 2 8 F gate T ng fv 1 2 4 T tq 2 8 base gate T ng fv 1 2 4 T tp 2 8 base gate F gate T fv 1 2 4 T tq 2
8 F gate T ng fv 1 2 4 T tp 2 8 base gate T ng fv 1 3 4 T tp 2 8 base gate T fv 1 3 4 T tq 2 8 base gate F gate T fv 1
3 4 T tq 2 8 F gate T ng fv 1 3 4 T tp 2 8 base gate T ng fv 1 4 6 T tq 2 8 base gate T fv 1 4 6 T tp 2 8 base gate F
gate T fv 1 4 6 T tp 2 8 F gate T ng fv 1 4 6 T tq 2 8 base gate T ng fv 1 4 6 T tp 2 8 base gate F gate T fv 1 4 6 T
tq 2 8 F gate T ng fv 1 4 6 T tp 2 8 base gate T ng fv 1 2 3 T tp 2 4 base gate F gate T fv 1 2 3 T tq 2 4 F gate T ng
fv 1 2 3 T tp 2 4 base gate T fv 1 2 3 T tp 2 4 base gate T ng fv 1 2 3 T tq 2 4 base gate F gate T fv 1 2 3 T tp 2 4
F gate T ng fv 1 2 3 T tq 2 4 base gate T fv 1 2 3 T tp 2 12 base gate T ng fv 1 2 3 T tq 2 12 base gate F gate T fv 1
2 3 T tp 2 12 F gate T ng fv 1 2 3 T tq 2 12 base gate T fv 1 2 3 T tq 2 15 base gate T ng fv 1 2 3 T tp 2 15 base
gate F gate T fv 1 2 3 T tq 2 15 F gate T ng fv 1 2 3 T tp 2 15 base gate T fv 1 2 4 T tp 2 18 base gate T ng fv 1 2 4
T tq 2 18 base gate F gate T fv 1 2 4 T tp 2 18 F gate T ng fv 1 2 4 T tq 2 18 base gate T ng fv 1 4 6 T tq 2 15 base
gate F gate T fv 1 4 6 T tp 2 15 F gate T ng fv 1 4 6 T tq 2 15 base gate T fv 1 3 4 T tp 2 19 base gate T ng fv 1 3 4
T tq 2 19 base gate F gate T fv 1 3 4 T tp 2 19 F gate T ng fv 1 3 4 T tq 2 19 base gate T ng fv 2 1 5 T tp 2 4 base
gate F gate T fv 2 1 5 T tq 2 4 F gate T ng fv 2 1 5 T tp 2 4 base gate T fv 2 1 5 T tp 2 4 base gate T ng fv 2 1 5 T
tq 2 4 base gate F gate T fv 2 1 5 T tp 2 4 F gate T ng fv 2 1 5 T tq 2 4 base gate T ng fv 4 0 3 T tp 1 2 base gate T
fv 4 0 3 T tq 1 2"

noncomputable def namesONEN12 : List W := prefix_terms% W Minimality.H29.SAT.V "
base gate F gate T fv 4 0 3 T tq 1 2 F gate T ng fv 4 0 3 T tp 1 2 base gate T fv 2 1 4 T tq 2 6 base gate T ng fv 2 1
4 T tp 2 6 base gate F gate T fv 2 1 4 T tq 2 6 F gate T ng fv 2 1 4 T tp 2 6 base gate T ng fv 2 1 4 T tp 2 12 base
gate T fv 2 1 4 T tq 2 12 base gate F gate T fv 2 1 4 T tq 2 12 F gate T ng fv 2 1 4 T tp 2 12 base gate T fv 2 4 6 T
tq 2 15 base gate F gate T fv 2 4 6 T tq 2 15 F gate T ng fv 2 4 6 T tp 2 15 base gate T ng br 0 2 4 5 T tp 2 9 base
gate T br 0 2 4 5 T tq 2 9 base gate F gate T br 0 2 4 5 T tq 2 9 F gate T ng br 0 2 4 5 T tp 2 9 base gate T ng br 0
2 4 5 T tq 2 12 base gate T br 0 2 4 5 T tp 2 12 base gate F gate T br 0 2 4 5 T tp 2 12 F gate T ng br 0 2 4 5 T tq 2
12 base gate T ng br 0 2 4 5 T tq 2 15 base gate T br 0 2 4 5 T tp 2 15 base gate F gate T br 0 2 4 5 T tp 2 15 F gate
T ng br 0 2 4 5 T tq 2 15 base gate T ng br 0 2 4 5 T tp 2 15 base gate T br 0 2 4 5 T tq 2 15 base gate F gate T br 0
2 4 5 T tq 2 15 F gate T ng br 0 2 4 5 T tp 2 15 base gate T ng br 0 2 4 5 T tp 2 16 base gate T br 0 2 4 5 T tq 2 16
base gate F gate T br 0 2 4 5 T tq 2 16 F gate T ng br 0 2 4 5 T tp 2 16 base gate T ng fv 5 0 2 T tp 2 6 base gate F
gate T fv 5 0 2 T tq 2 6 F gate T ng fv 5 0 2 T tp 2 6 base gate T fv 8 0 2 T tq 2 6 base gate T ng fv 8 0 2 T tp 2 6
base gate F gate T fv 8 0 2 T tq 2 6 F gate T ng fv 8 0 2 T tp 2 6 base gate T ng fv 5 0 2 T tq 2 8 base gate T fv 5 0
2 T tp 2 8 base gate F gate T fv 5 0 2 T tp 2 8 F gate T ng fv 5 0 2 T tq 2 8 base gate T fv 8 0 2 T tp 2 8 base gate
F gate T fv 8 0 2 T tp 2 8 F gate T ng fv 8 0 2 T tq 2 8 base gate T fv 8 0 2 T tp 2 12 base gate T ng fv 8 0 2 T tq 2
12 base gate F gate T fv 8 0 2 T tp 2 12 F gate T ng fv 8 0 2 T tq 2 12 base gate T ng fv 8 0 2 T tq 2 16 base gate F
gate T fv 8 0 2 T tp 2 16 F gate T ng fv 8 0 2 T tq 2 16 base gate T ng fv 3 2 4 T tq 2 3 base gate T fv 3 2 4 T tp 2
3 base gate F gate T fv 3 2 4 T tp 2 3 F gate T ng fv 3 2 4 T tq 2 3 base gate T fv 3 4 6 T tq 2 5 base gate T ng fv 3
4 6 T tp 2 5 base gate F gate T fv 3 4 6 T tq 2 5 F gate T ng fv 3 4 6 T tp 2 5 base gate T fv 4 0 3 T tp 2 4 base
gate F gate T fv 4 0 3 T tp 2 4 F gate T ng fv 4 0 3 T tq 2 4 base gate T fv 5 0 3 T tq 2 4 base gate T ng fv 5 0 3 T
tp 2 4 base gate F gate T fv 5 0 3 T tq 2 4 F gate T ng fv 5 0 3 T tp 2 4 base gate T ng fv 3 1 4 T tq 2 9 base gate T
fv 3 1 4 T tp 2 9 base gate F gate T fv 3 1 4 T tp 2 9 F gate T ng fv 3 1 4 T tq 2 9 base gate T ng fv 3 1 4 T tp 2 9
base gate T fv 3 1 4 T tq 2 9 base gate F gate T fv 3 1 4 T tq 2 9 F gate T ng fv 3 1 4 T tp 2 9 base gate T fv 3 2 4
T tq 2 8 base gate T ng fv 3 2 4 T tp 2 8 base gate F gate T fv 3 2 4 T tq 2 8 F gate T ng fv 3 2 4 T tp 2 8 base gate
T ng fv 3 1 4 T tq 2 12 base gate T fv 3 1 4 T tp 2 12 base gate F gate T fv 3 1 4 T tp 2 12 F gate T ng fv 3 1 4 T tq
2 12 base gate T fv 3 2 4 T tq 2 11 base gate T ng fv 3 2 4 T tp 2 11 base gate F gate T fv 3 2 4 T tq 2 11 F gate T
ng fv 3 2 4 T tp 2 11 base gate T ng fv 3 2 4 T tp 2 13 base gate T fv 3 2 4 T tq 2 13 base gate F gate T fv 3 2 4 T
tq 2 13 F gate T ng fv 3 2 4 T tp 2 13 base gate T ng fv 3 2 4 T tq 2 15 base gate F gate T fv 3 2 4 T tp 2 15 F gate
T ng fv 3 2 4 T tq 2 15 base gate T ng fv 3 2 4 T tq 2 18 base gate F gate T fv 3 2 4 T tp 2 18 F gate T ng fv 3 2 4 T
tq 2 18 base gate T ng fv 3 4 6 T tq 2 15 base gate F gate T fv 3 4 6 T tp 2 15 F gate T ng fv 3 4 6 T tq 2 15 base
gate T ng fv 3 4 6 T tp 2 20 base gate T fv 3 4 6 T tq 2 20 base gate F gate T fv 3 4 6 T tq 2 20 F gate T ng fv 3 4 6
T tp 2 20 base gate T ng fv 5 0 3 T tq 2 16 base gate F gate T fv 5 0 3 T tp 2 16 F gate T ng fv 5 0 3 T tq 2 16 base
gate T ng fv 6 0 5 T tp 2 3 base gate T fv 6 0 5 T tq 2 3 base gate F gate T fv 6 0 5 T tq 2 3 F gate T ng fv 6 0 5 T
tp 2 3 base gate T fv 4 0 5 T tp 2 9 base gate T ng fv 4 0 5 T tq 2 9 base gate F gate T fv 4 0 5 T tp 2 9 F gate T ng
fv 4 0 5 T tq 2 9 base gate F gate T fv 4 0 5 T tp 2 8 F gate T ng fv 4 0 5 T tq 2 8 base gate T ng fv 4 0 5 T tp 2 8
base gate T fv 4 0 5 T tq 2 8 base gate F gate T fv 4 0 5 T tq 2 8 F gate T ng fv 4 0 5 T tp 2 8 base gate T fv 4 0 5
T tp 2 12 base gate T ng fv 4 0 5 T tq 2 12 base gate F gate T fv 4 0 5 T tp 2 12 F gate T ng fv 4 0 5 T tq 2 12 base
gate T fv 6 0 5 T tq 2 8 base gate T ng fv 6 0 5 T tp 2 8 base gate F gate T fv 6 0 5 T tq 2 8 F gate T ng fv 6 0 5 T
tp 2 8 base gate T fv 6 0 5 T tp 2 8 base gate T ng fv 6 0 5 T tq 2 8 base gate F gate T fv 6 0 5 T tp 2 8 F gate T ng
fv 6 0 5 T tq 2 8 base gate T ng fv 7 0 5 T tq 2 8 base gate T fv 7 0 5 T tp 2 8 base gate F gate T fv 7 0 5 T tp 2 8
F gate T ng fv 7 0 5 T tq 2 8 base gate T fv 6 1 5 T tp 2 4 base gate F gate T fv 6 1 5 T tp 2 4 F gate T ng fv 6 1 5
T tq 2 4 base gate T fv 6 0 5 T tq 2 9 base gate T ng fv 6 0 5 T tp 2 9 base gate F gate T fv 6 0 5 T tq 2 9 F gate T
ng fv 6 0 5 T tp 2 9 base gate T fv 6 0 5 T tp 2 9 base gate T ng fv 6 0 5 T tq 2 9 base gate F gate T fv 6 0 5 T tp 2
9 F gate T ng fv 6 0 5 T tq 2 9 base gate T fv 7 1 5 T tp 2 4 base gate F gate T fv 7 1 5 T tp 2 4 F gate T ng fv 7 1
5 T tq 2 4 base gate T ng fv 7 0 5 T tq 2 9 base gate T fv 7 0 5 T tp 2 9 base gate F gate T fv 7 0 5 T tp 2 9 F gate
T ng fv 7 0 5 T tq 2 9 base gate T ng fv 7 0 5 T tp 2 9 base gate T fv 7 0 5 T tq 2 9 base gate F gate T fv 7 0 5 T tq
2 9 F gate T ng fv 7 0 5 T tp 2 9 base gate T fv 6 0 5 T tq 2 11 base gate T ng fv 6 0 5 T tp 2 11 base gate F gate T
fv 6 0 5 T tq 2 11 F gate T ng fv 6 0 5 T tp 2 11 base gate T fv 6 0 5 T tp 2 11 base gate T ng fv 6 0 5 T tq 2 11
base gate F gate T fv 6 0 5 T tp 2 11 F gate T ng fv 6 0 5 T tq 2 11 base gate T ng fv 6 0 5 T tq 2 12 base gate T fv
6 0 5 T tp 2 12 base gate F gate T fv 6 0 5 T tp 2 12 F gate T ng fv 6 0 5 T tq 2 12 base gate T ng fv 6 0 5 T tp 2 12
base gate T fv 6 0 5 T tq 2 12 base gate F gate T fv 6 0 5 T tq 2 12 F gate T ng fv 6 0 5 T tp 2 12 base gate T fv 6 0
5 T tq 2 15 base gate T ng fv 6 0 5 T tp 2 15 base gate F gate T fv 6 0 5 T tq 2 15 F gate T ng fv 6 0 5 T tp 2 15
base gate T fv 6 0 5 T tp 2 15 base gate T ng fv 6 0 5 T tq 2 15 base gate F gate T fv 6 0 5 T tp 2 15 F gate T ng fv
6 0 5 T tq 2 15 base gate T fv 6 0 5 T tq 2 18 base gate T ng fv 6 0 5 T tp 2 18 base gate F gate T fv 6 0 5 T tq 2 18
F gate T ng fv 6 0 5 T tp 2 18 base gate T fv 6 0 5 T tp 2 19 base gate T ng fv 6 0 5 T tq 2 19 base gate F gate T fv
6 0 5 T tp 2 19 F gate T ng fv 6 0 5 T tq 2 19 base gate T ng fv 7 0 5 T tq 2 15 base gate F gate T fv 7 0 5 T tp 2 15
F gate T ng fv 7 0 5 T tq 2 15 base gate T fv 4 3 5 T tp 2 19 base gate T ng fv 4 3 5 T tq 2 19 base gate F gate T fv
4 3 5 T tp 2 19 F gate T ng fv 4 3 5 T tq 2 19 base gate T ng fv 5 2 3 T tp 2 8 base gate F gate T fv 5 2 3 T tq 2 8 F
gate T ng fv 5 2 3 T tp 2 8 base gate T fv 5 2 3 T tp 2 8 base gate T ng fv 5 2 3 T tq 2 8 base gate F gate T fv 5 2 3
T tp 2 8 F gate T ng fv 5 2 3 T tq 2 8 base gate T fv 5 2 3 T tp 2 9 base gate T ng fv 5 2 3 T tq 2 9 base gate F gate
T fv 5 2 3 T tp 2 9 F gate T ng fv 5 2 3 T tq 2 9 base gate T fv 6 1 5 T tp 2 8 base gate F gate T fv 6 1 5 T tp 2 8 F
gate T ng fv 6 1 5 T tq 2 8 base gate T ng fv 6 1 5 T tp 2 8 base gate T fv 6 1 5 T tq 2 8 base gate F gate T fv 6 1 5
T tq 2 8 F gate T ng fv 6 1 5 T tp 2 8 base gate T fv 5 2 3 T tp 2 12 base gate T ng fv 5 2 3 T tq 2 12 base gate F
gate T fv 5 2 3 T tp 2 12 F gate T ng fv 5 2 3 T tq 2 12 base gate T ng fv 1 2 4 T tq 3 6 base gate T fv 1 2 4 T tp 3
6 base gate F gate T fv 1 2 4 T tp 3 6 F gate T ng fv 1 2 4 T tq 3 6 base gate T fv 1 2 4 T tp 3 4 base gate F gate T
fv 1 2 4 T tp 3 4 F gate T ng fv 1 2 4 T tq 3 4 base gate T ng fv 4 0 5 T tp 3 6 base gate F gate T fv 4 0 5 T tq 3 6
F gate T ng fv 4 0 5 T tp 3 6 base gate T ng fv 6 1 5 T tp 3 8 base gate F gate T fv 6 1 5 T tq 3 8 F gate T ng fv 6 1
5 T tp 3 8 base gate T ng fv 0 3 4 T tp 4 12 base gate F gate T fv 0 3 4 T tq 4 12 F gate T ng fv 0 3 4 T tp 4 12 base
gate T fv 0 3 4 T tp 4 12 base gate T ng fv 0 3 4 T tq 4 12 base gate F gate T fv 0 3 4 T tp 4 12 F gate T ng fv 0 3 4
T tq 4 12 base gate T ng br 0 1 3 4 T tq 4 9 base gate T br 0 1 3 4 T tp 4 9 base gate F gate T br 0 1 3 4 T tp 4 9 F
gate T ng br 0 1 3 4 T tq 4 9 base gate T ng br 0 1 3 4 T tp 4 11 base gate T br 0 1 3 4 T tq 4 11 base gate F gate T
br 0 1 3 4 T tq 4 11 F gate T ng br 0 1 3 4 T tp 4 11 base gate T ng br 0 1 3 4 T tq 4 12 base gate T br 0 1 3 4 T tp
4 12 base gate F gate T br 0 1 3 4 T tp 4 12 F gate T ng br 0 1 3 4 T tq 4 12 base gate T ng fv 1 4 6 T tp 4 8 base
gate T fv 1 4 6 T tq 4 8 base gate F gate T fv 1 4 6 T tq 4 8 F gate T ng fv 1 4 6 T tp 4 8 base gate T ng fv 6 0 5 T
tq 0 4 base gate T fv 6 0 5 T tp 0 4 base gate F gate T fv 6 0 5 T tp 0 4 F gate T ng fv 6 0 5 T tq 0 4 base gate T fv
7 0 5 T tq 0 4 base gate T ng fv 7 0 5 T tp 0 4 base gate F gate T fv 7 0 5 T tq 0 4 F gate T ng fv 7 0 5 T tp 0 4
base gate T ng fv 1 3 6 T tq 4 15 base gate T fv 1 3 6 T tp 4 15 base gate F gate T fv 1 3 6 T tp 4 15 F gate T ng fv
1 3 6 T tq 4 15 base gate T fv 1 3 4 T tq 4 17 base gate T ng fv 1 3 4 T tp 4 17 base gate F gate T fv 1 3 4 T tq 4 17
F gate T ng fv 1 3 4 T tp 4 17"

noncomputable def namesONEN13 : List W := prefix_terms% W Minimality.H29.SAT.V "
base gate T fv 2 1 5 T tq 4 8 base gate T ng fv 2 1 5 T tp 4 8 base gate F gate T fv 2 1 5 T tq 4 8 F gate T ng fv 2 1
5 T tp 4 8 base gate T fv 2 1 5 T tp 4 8 base gate T ng fv 2 1 5 T tq 4 8 base gate F gate T fv 2 1 5 T tp 4 8 F gate
T ng fv 2 1 5 T tq 4 8 base gate T ng fv 2 1 4 T tq 4 12 base gate T fv 2 1 4 T tp 4 12 base gate F gate T fv 2 1 4 T
tp 4 12 F gate T ng fv 2 1 4 T tq 4 12 base gate T ng fv 2 1 4 T tp 4 12 base gate T fv 2 1 4 T tq 4 12 base gate F
gate T fv 2 1 4 T tq 4 12 F gate T ng fv 2 1 4 T tp 4 12 base gate T ng fv 2 1 5 T tp 4 11 base gate T fv 2 1 5 T tq 4
11 base gate F gate T fv 2 1 5 T tq 4 11 F gate T ng fv 2 1 5 T tp 4 11 base gate T ng fv 2 1 5 T tq 4 12 base gate T
fv 2 1 5 T tp 4 12 base gate F gate T fv 2 1 5 T tp 4 12 F gate T ng fv 2 1 5 T tq 4 12 base gate T ng fv 2 1 5 T tp 4
12 base gate F gate T fv 2 1 5 T tq 4 12 F gate T ng fv 2 1 5 T tp 4 12 base gate T ng fv 2 1 5 T tp 4 15 base gate T
fv 2 1 5 T tq 4 15 base gate F gate T fv 2 1 5 T tq 4 15 F gate T ng fv 2 1 5 T tp 4 15 base gate T fv 2 1 5 T tp 4 17
base gate F gate T fv 2 1 5 T tp 4 17 F gate T ng fv 2 1 5 T tq 4 17 base gate T ng fv 2 1 5 T tq 4 19 base gate T fv
2 1 5 T tp 4 19 base gate F gate T fv 2 1 5 T tp 4 19 F gate T ng fv 2 1 5 T tq 4 19 base gate T ng br 0 2 4 5 T tq 4
16 base gate T br 0 2 4 5 T tp 4 16 base gate F gate T br 0 2 4 5 T tp 4 16 F gate T ng br 0 2 4 5 T tq 4 16 base gate
T ng lv 0 3 4 1 5 T tp 4 8 base gate T lv 0 3 4 1 5 T tq 4 8 base gate F gate T lv 0 3 4 1 5 T tq 4 8 F gate T ng lv 0
3 4 1 5 T tp 4 8 base gate T ng fv 4 0 5 T tq 2 4 base gate T fv 4 0 5 T tp 2 4 base gate F gate T fv 4 0 5 T tp 2 4 F
gate T ng fv 4 0 5 T tq 2 4 base gate T ng fv 3 1 4 T tq 4 9 base gate T fv 3 1 4 T tp 4 9 base gate F gate T fv 3 1 4
T tp 4 9 F gate T ng fv 3 1 4 T tq 4 9 base gate T ng fv 3 1 4 T tp 4 9 base gate F gate T fv 3 1 4 T tq 4 9 F gate T
ng fv 3 1 4 T tp 4 9 base gate T fv 3 2 4 T tq 4 8 base gate T ng fv 3 2 4 T tp 4 8 base gate F gate T fv 3 2 4 T tq 4
8 F gate T ng fv 3 2 4 T tp 4 8 base gate T ng fv 3 1 4 T tq 4 12 base gate T fv 3 1 4 T tp 4 12 base gate F gate T fv
3 1 4 T tp 4 12 F gate T ng fv 3 1 4 T tq 4 12 base gate T ng fv 3 4 6 T tq 4 8 base gate F gate T fv 3 4 6 T tp 4 8 F
gate T ng fv 3 4 6 T tq 4 8 base gate T ng fv 3 1 4 T tq 4 19 base gate T fv 3 1 4 T tp 4 19 base gate F gate T fv 3 1
4 T tp 4 19 F gate T ng fv 3 1 4 T tq 4 19 base gate T fv 6 0 5 T tp 2 4 base gate F gate T fv 6 0 5 T tp 2 4 F gate T
ng fv 6 0 5 T tq 2 4 base gate T ng fv 6 0 5 T tp 2 4 base gate T fv 6 0 5 T tq 2 4 base gate F gate T fv 6 0 5 T tq 2
4 F gate T ng fv 6 0 5 T tp 2 4 base gate T fv 3 2 4 T tq 4 11 base gate T ng fv 3 2 4 T tp 4 11 base gate F gate T fv
3 2 4 T tq 4 11 F gate T ng fv 3 2 4 T tp 4 11 base gate T ng fv 3 2 4 T tq 4 13 base gate T fv 3 2 4 T tp 4 13 base
gate F gate T fv 3 2 4 T tp 4 13 F gate T ng fv 3 2 4 T tq 4 13 base gate T ng fv 3 2 4 T tp 4 15 base gate T fv 3 2 4
T tq 4 15 base gate F gate T fv 3 2 4 T tq 4 15 F gate T ng fv 3 2 4 T tp 4 15 base gate T fv 7 0 5 T tq 2 4 base gate
T ng fv 7 0 5 T tp 2 4 base gate F gate T fv 7 0 5 T tq 2 4 F gate T ng fv 7 0 5 T tp 2 4 base gate T fv 3 4 6 T tq 4
15 base gate T ng fv 3 4 6 T tp 4 15 base gate F gate T fv 3 4 6 T tq 4 15 F gate T ng fv 3 4 6 T tp 4 15 base gate T
fv 3 4 6 T tp 4 15 base gate T ng fv 3 4 6 T tq 4 15 base gate F gate T fv 3 4 6 T tp 4 15 F gate T ng fv 3 4 6 T tq 4
15 base gate T fv 4 0 3 T tq 4 11 base gate T ng fv 4 0 3 T tp 4 11 base gate F gate T fv 4 0 3 T tq 4 11 F gate T ng
fv 4 0 3 T tp 4 11 base gate T fv 4 0 3 T tp 4 11 base gate T ng fv 4 0 3 T tq 4 11 base gate F gate T fv 4 0 3 T tp 4
11 F gate T ng fv 4 0 3 T tq 4 11 base gate T ng fv 4 0 3 T tq 4 8 base gate T fv 4 0 3 T tp 4 8 base gate F gate T fv
4 0 3 T tp 4 8 F gate T ng fv 4 0 3 T tq 4 8 base gate T ng fv 4 0 3 T tp 4 8 base gate T fv 4 0 3 T tq 4 8 base gate
F gate T fv 4 0 3 T tq 4 8 F gate T ng fv 4 0 3 T tp 4 8 base gate T fv 4 0 3 T tq 4 12 base gate T ng fv 4 0 3 T tp 4
12 base gate F gate T fv 4 0 3 T tq 4 12 F gate T ng fv 4 0 3 T tp 4 12 base gate T fv 4 0 3 T tp 4 12 base gate F
gate T fv 4 0 3 T tp 4 12 F gate T ng fv 4 0 3 T tq 4 12 base gate T ng fv 4 0 3 T tp 4 15 base gate F gate T fv 4 0 3
T tq 4 15 F gate T ng fv 4 0 3 T tp 4 15 base gate T ng fv 5 0 3 T tq 4 8 base gate T fv 5 0 3 T tp 4 8 base gate F
gate T fv 5 0 3 T tp 4 8 F gate T ng fv 5 0 3 T tq 4 8 base gate T ng fv 5 0 3 T tp 4 8 base gate T fv 5 0 3 T tq 4 8
base gate F gate T fv 5 0 3 T tq 4 8 F gate T ng fv 5 0 3 T tp 4 8 base gate T ng fv 5 0 3 T tq 4 9 base gate T fv 5 0
3 T tp 4 9 base gate F gate T fv 5 0 3 T tp 4 9 F gate T ng fv 5 0 3 T tq 4 9 base gate T ng fv 5 0 3 T tp 4 9 base
gate F gate T fv 5 0 3 T tq 4 9 F gate T ng fv 5 0 3 T tp 4 9 base gate T fv 5 0 3 T tp 4 11 base gate T ng fv 5 0 3 T
tq 4 11 base gate F gate T fv 5 0 3 T tp 4 11 F gate T ng fv 5 0 3 T tq 4 11 base gate T fv 5 0 3 T tq 4 12 base gate
T ng fv 5 0 3 T tp 4 12 base gate F gate T fv 5 0 3 T tq 4 12 F gate T ng fv 5 0 3 T tp 4 12 base gate T fv 5 0 3 T tp
4 12 base gate T ng fv 5 0 3 T tq 4 12 base gate F gate T fv 5 0 3 T tp 4 12 F gate T ng fv 5 0 3 T tq 4 12 base gate
T fv 5 0 3 T tq 4 15 base gate T ng fv 5 0 3 T tp 4 15 base gate F gate T fv 5 0 3 T tq 4 15 F gate T ng fv 5 0 3 T tp
4 15 base gate T fv 5 0 3 T tp 4 15 base gate T ng fv 5 0 3 T tq 4 15 base gate F gate T fv 5 0 3 T tp 4 15 F gate T
ng fv 5 0 3 T tq 4 15 base gate T fv 5 0 3 T tq 4 19 base gate T ng fv 5 0 3 T tp 4 19 base gate F gate T fv 5 0 3 T
tq 4 19 F gate T ng fv 5 0 3 T tp 4 19 base gate T ng kv 5 9 19 T tp 4 8 base gate T kv 5 9 19 T tq 4 8 base gate F
gate T kv 5 9 19 T tq 4 8 F gate T ng kv 5 9 19 T tp 4 8 base gate T fv 6 0 5 T tp 4 9 base gate T ng fv 6 0 5 T tq 4
9 base gate F gate T fv 6 0 5 T tp 4 9 F gate T ng fv 6 0 5 T tq 4 9 base gate T fv 7 0 5 T tp 4 16 base gate T ng fv
7 0 5 T tq 4 16 base gate F gate T fv 7 0 5 T tp 4 16 F gate T ng fv 7 0 5 T tq 4 16 base gate T ng fv 4 3 6 T tp 4 15
base gate T fv 4 3 6 T tq 4 15 base gate F gate T fv 4 3 6 T tq 4 15 F gate T ng fv 4 3 6 T tp 4 15 base gate T fv 7 1
5 T tp 4 7 base gate F gate T fv 7 1 5 T tp 4 7 F gate T ng fv 7 1 5 T tq 4 7 base gate T ng fv 6 1 5 T tq 4 8 base
gate T fv 6 1 5 T tp 4 8 base gate F gate T fv 6 1 5 T tp 4 8 F gate T ng fv 6 1 5 T tq 4 8 base gate T ng fv 6 1 5 T
tp 4 8 base gate T fv 6 1 5 T tq 4 8 base gate F gate T fv 6 1 5 T tq 4 8 F gate T ng fv 6 1 5 T tp 4 8 base gate T fv
5 2 3 T tq 4 12 base gate T ng fv 5 2 3 T tp 4 12 base gate F gate T fv 5 2 3 T tq 4 12 F gate T ng fv 5 2 3 T tp 4 12
base gate T fv 5 2 3 T tp 4 12 base gate F gate T fv 5 2 3 T tp 4 12 F gate T ng fv 5 2 3 T tq 4 12 base gate T fv 7 1
5 T tq 4 8 base gate F gate T fv 7 1 5 T tq 4 8 F gate T ng fv 7 1 5 T tp 4 8 base gate T fv 8 1 4 T tp 4 15 base gate
T ng fv 8 1 4 T tq 4 15 base gate F gate T fv 8 1 4 T tp 4 15 F gate T ng fv 8 1 4 T tq 4 15 base gate T fv 6 1 5 T tq
4 15 base gate T ng fv 6 1 5 T tp 4 15 base gate F gate T fv 6 1 5 T tq 4 15 F gate T ng fv 6 1 5 T tp 4 15 base gate
T fv 6 1 5 T tp 4 15 base gate T ng fv 6 1 5 T tq 4 15 base gate F gate T fv 6 1 5 T tp 4 15 F gate T ng fv 6 1 5 T tq
4 15 base gate T fv 6 1 5 T tp 4 19 base gate T ng fv 6 1 5 T tq 4 19 base gate F gate T fv 6 1 5 T tp 4 19 F gate T
ng fv 6 1 5 T tq 4 19 base gate T fv 7 1 5 T tp 4 12 base gate F gate T fv 7 1 5 T tp 4 12 F gate T ng fv 7 1 5 T tq 4
12 base gate T ng br 0 1 3 4 T tp 6 8 base gate F gate T br 0 1 3 4 T tq 6 8 F gate T ng br 0 1 3 4 T tp 6 8 base gate
T fv 1 2 4 T tq 6 18 base gate T ng fv 1 2 4 T tp 6 18 base gate F gate T fv 1 2 4 T tq 6 18 F gate T ng fv 1 2 4 T tp
6 18 base gate T fv 6 0 1 T tq 6 8 base gate T ng fv 6 0 1 T tp 6 8 base gate F gate T fv 6 0 1 T tq 6 8 F gate T ng
fv 6 0 1 T tp 6 8 base gate T ng fv 6 0 1 T tq 6 9 base gate F gate T fv 6 0 1 T tp 6 9 F gate T ng fv 6 0 1 T tq 6 9
base gate T ng fv 6 0 1 T tq 6 12 base gate F gate T fv 6 0 1 T tp 6 12 F gate T ng fv 6 0 1 T tq 6 12 base gate T ng
fv 6 0 1 T tp 6 12 base gate T fv 6 0 1 T tq 6 12 base gate F gate T fv 6 0 1 T tq 6 12 F gate T ng fv 6 0 1 T tp 6 12
base gate T ng fv 2 1 4 T tq 6 9 base gate T fv 2 1 4 T tp 6 9 base gate F gate T fv 2 1 4 T tp 6 9 F gate T ng fv 2 1
4 T tq 6 9 base gate T ng br 0 2 4 5 T tq 6 8 base gate T br 0 2 4 5 T tp 6 8 base gate F gate T br 0 2 4 5 T tp 6 8 F
gate T ng br 0 2 4 5 T tq 6 8 base gate T ng br 0 2 4 5 T tq 6 9 base gate T br 0 2 4 5 T tp 6 9 base gate F gate T br
0 2 4 5 T tp 6 9 F gate T ng br 0 2 4 5 T tq 6 9 base gate T ng br 0 2 4 5 T tp 6 9 base gate T br 0 2 4 5 T tq 6 9
base gate F gate T br 0 2 4 5 T tq 6 9 F gate T ng br 0 2 4 5 T tp 6 9 base gate T ng fv 5 0 2 T tq 6 8 base gate T fv
5 0 2 T tp 6 8 base gate F gate T fv 5 0 2 T tp 6 8 F gate T ng fv 5 0 2 T tq 6 8 base gate T ng fv 3 1 4 T tp 6 9
base gate T fv 3 1 4 T tq 6 9 base gate F gate T fv 3 1 4 T tq 6 9 F gate T ng fv 3 1 4 T tp 6 9 base gate T ng fv 3 1
6 T tp 6 8 base gate F gate T fv 3 1 6 T tq 6 8 F gate T ng fv 3 1 6 T tp 6 8"

noncomputable def namesONEN14 : List W := prefix_terms% W Minimality.H29.SAT.V "
base gate T ng fv 3 1 4 T tp 6 10 base gate T fv 3 1 4 T tq 6 10 base gate F gate T fv 3 1 4 T tq 6 10 F gate T ng fv
3 1 4 T tp 6 10 base gate T ng fv 3 1 4 T tp 6 18 base gate T fv 3 1 4 T tq 6 18 base gate F gate T fv 3 1 4 T tq 6 18
F gate T ng fv 3 1 4 T tp 6 18 base gate T ng fv 3 4 6 T tp 6 8 base gate F gate T fv 3 4 6 T tq 6 8 F gate T ng fv 3
4 6 T tp 6 8 base gate T ng fv 3 1 4 T tp 6 19 base gate T fv 3 1 4 T tq 6 19 base gate F gate T fv 3 1 4 T tq 6 19 F
gate T ng fv 3 1 4 T tp 6 19 base gate T fv 5 0 3 T tq 6 16 base gate T ng fv 5 0 3 T tp 6 16 base gate F gate T fv 5
0 3 T tq 6 16 F gate T ng fv 5 0 3 T tp 6 16 base gate T ng fv 4 0 5 T tq 6 18 base gate F gate T fv 4 0 5 T tp 6 18 F
gate T ng fv 4 0 5 T tq 6 18 base gate T ng fv 4 5 6 T tp 6 9 base gate F gate T fv 4 5 6 T tq 6 9 F gate T ng fv 4 5
6 T tp 6 9 base gate T ng fv 6 1 5 T tq 6 8 base gate T fv 6 1 5 T tp 6 8 base gate F gate T fv 6 1 5 T tp 6 8 F gate
T ng fv 6 1 5 T tq 6 8 base gate T ng fv 5 2 3 T tp 6 19 base gate F gate T fv 5 2 3 T tq 6 19 F gate T ng fv 5 2 3 T
tp 6 19 base gate T ng fv 7 0 5 T tq 7 9 base gate T fv 7 0 5 T tp 7 9 base gate F gate T fv 7 0 5 T tp 7 9 F gate T
ng fv 7 0 5 T tq 7 9 base gate T fv 0 3 4 T tq 8 11 base gate T ng fv 0 3 4 T tp 8 11 base gate F gate T fv 0 3 4 T tq
8 11 F gate T ng fv 0 3 4 T tp 8 11 base gate T fv 0 4 6 T tp 8 20 base gate F gate T fv 0 4 6 T tp 8 20 F gate T ng
fv 0 4 6 T tq 8 20 base gate T ng br 0 1 3 4 T tq 8 19 base gate F gate T br 0 1 3 4 T tp 8 19 F gate T ng br 0 1 3 4
T tq 8 19 base gate T fv 1 2 4 T tp 8 9 base gate F gate T fv 1 2 4 T tp 8 9 F gate T ng fv 1 2 4 T tq 8 9 base gate T
ng fv 1 2 4 T tp 8 9 base gate T fv 1 2 4 T tq 8 9 base gate F gate T fv 1 2 4 T tq 8 9 F gate T ng fv 1 2 4 T tp 8 9
base gate T ng fv 1 2 4 T tq 8 11 base gate T fv 1 2 4 T tp 8 11 base gate F gate T fv 1 2 4 T tp 8 11 F gate T ng fv
1 2 4 T tq 8 11 base gate T ng fv 1 2 4 T tp 8 11 base gate T fv 1 2 4 T tq 8 11 base gate F gate T fv 1 2 4 T tq 8 11
F gate T ng fv 1 2 4 T tp 8 11 base gate T fv 1 2 3 T tq 8 12 base gate T ng fv 1 2 3 T tp 8 12 base gate F gate T fv
1 2 3 T tq 8 12 F gate T ng fv 1 2 3 T tp 8 12 base gate T fv 1 2 3 T tp 8 12 base gate F gate T fv 1 2 3 T tp 8 12 F
gate T ng fv 1 2 3 T tq 8 12 base gate T ng fv 1 4 6 T tp 8 11 base gate T fv 1 4 6 T tq 8 11 base gate F gate T fv 1
4 6 T tq 8 11 F gate T ng fv 1 4 6 T tp 8 11 base gate T fv 1 2 4 T tq 8 18 base gate F gate T fv 1 2 4 T tq 8 18 F
gate T ng fv 1 2 4 T tp 8 18 base gate T fv 1 2 4 T tp 8 18 base gate T ng fv 1 2 4 T tq 8 18 base gate F gate T fv 1
2 4 T tp 8 18 F gate T ng fv 1 2 4 T tq 8 18 base gate T ng fv 1 4 6 T tp 8 12 base gate T fv 1 4 6 T tq 8 12 base
gate F gate T fv 1 4 6 T tq 8 12 F gate T ng fv 1 4 6 T tp 8 12 base gate T ng fv 1 4 6 T tq 8 15 base gate T fv 1 4 6
T tp 8 15 base gate F gate T fv 1 4 6 T tp 8 15 F gate T ng fv 1 4 6 T tq 8 15 base gate T fv 1 3 4 T tq 8 19 base
gate T ng fv 1 3 4 T tp 8 19 base gate F gate T fv 1 3 4 T tq 8 19 F gate T ng fv 1 3 4 T tp 8 19 base gate T ng fv 1
4 6 T tp 8 16 base gate T fv 1 4 6 T tq 8 16 base gate F gate T fv 1 4 6 T tq 8 16 F gate T ng fv 1 4 6 T tp 8 16 base
gate T ng fv 1 4 6 T tq 8 17 base gate T fv 1 4 6 T tp 8 17 base gate F gate T fv 1 4 6 T tp 8 17 F gate T ng fv 1 4 6
T tq 8 17 base gate T ng fv 1 3 6 T tq 8 19 base gate F gate T fv 1 3 6 T tp 8 19 F gate T ng fv 1 3 6 T tq 8 19 base
gate T fv 1 3 6 T tq 8 20 base gate T ng fv 1 3 6 T tp 8 20 base gate F gate T fv 1 3 6 T tq 8 20 F gate T ng fv 1 3 6
T tp 8 20 base gate T fv 1 3 6 T tp 8 20 base gate F gate T fv 1 3 6 T tp 8 20 F gate T ng fv 1 3 6 T tq 8 20 base
gate T kv 5 8 20 T tq 8 9 base gate T ng kv 5 8 20 T tp 8 9 base gate F gate T kv 5 8 20 T tq 8 9 F gate T ng kv 5 8
20 T tp 8 9 base gate T ng fv 2 1 4 T tq 8 12 base gate T fv 2 1 4 T tp 8 12 base gate F gate T fv 2 1 4 T tp 8 12 F
gate T ng fv 2 1 4 T tq 8 12 base gate T ng fv 2 1 5 T tq 8 12 base gate T fv 2 1 5 T tp 8 12 base gate F gate T fv 2
1 5 T tp 8 12 F gate T ng fv 2 1 5 T tq 8 12 base gate T ng fv 2 1 5 T tq 8 16 base gate T fv 2 1 5 T tp 8 16 base
gate F gate T fv 2 1 5 T tp 8 16 F gate T ng fv 2 1 5 T tq 8 16 base gate T fv 2 5 6 T tq 8 16 base gate T ng fv 2 5 6
T tp 8 16 base gate F gate T fv 2 5 6 T tq 8 16 F gate T ng fv 2 5 6 T tp 8 16 base gate T ng br 0 2 4 5 T tq 8 9 base
gate T br 0 2 4 5 T tp 8 9 base gate F gate T br 0 2 4 5 T tp 8 9 F gate T ng br 0 2 4 5 T tq 8 9 base gate T ng br 0
2 4 5 T tp 8 9 base gate T br 0 2 4 5 T tq 8 9 base gate F gate T br 0 2 4 5 T tq 8 9 F gate T ng br 0 2 4 5 T tp 8 9
base gate T ng br 0 2 4 5 T tq 8 11 base gate T br 0 2 4 5 T tp 8 11 base gate F gate T br 0 2 4 5 T tp 8 11 F gate T
ng br 0 2 4 5 T tq 8 11 base gate T ng br 0 2 4 5 T tp 8 16 base gate T br 0 2 4 5 T tq 8 16 base gate F gate T br 0 2
4 5 T tq 8 16 F gate T ng br 0 2 4 5 T tp 8 16 base gate T ng lv 0 3 4 1 5 T tq 8 16 base gate F gate T lv 0 3 4 1 5 T
tp 8 16 F gate T ng lv 0 3 4 1 5 T tq 8 16 base gate T ng fv 3 1 4 T tp 8 9 base gate T fv 3 1 4 T tq 8 9 base gate F
gate T fv 3 1 4 T tq 8 9 F gate T ng fv 3 1 4 T tp 8 9 base gate T ng fv 3 1 4 T tq 8 12 base gate T fv 3 1 4 T tp 8
12 base gate F gate T fv 3 1 4 T tp 8 12 F gate T ng fv 3 1 4 T tq 8 12 base gate T ng fv 3 1 4 T tp 8 12 base gate T
fv 3 1 4 T tq 8 12 base gate F gate T fv 3 1 4 T tq 8 12 F gate T ng fv 3 1 4 T tp 8 12 base gate T ng fv 3 1 4 T tq 8
18 base gate F gate T fv 3 1 4 T tp 8 18 F gate T ng fv 3 1 4 T tq 8 18 base gate T ng fv 3 1 4 T tp 8 19 base gate T
fv 3 1 4 T tq 8 19 base gate F gate T fv 3 1 4 T tq 8 19 F gate T ng fv 3 1 4 T tp 8 19 base gate T fv 3 2 4 T tp 8 9
base gate F gate T fv 3 2 4 T tp 8 9 F gate T ng fv 3 2 4 T tq 8 9 base gate T fv 3 2 4 T tq 8 11 base gate T ng fv 3
2 4 T tp 8 11 base gate F gate T fv 3 2 4 T tq 8 11 F gate T ng fv 3 2 4 T tp 8 11 base gate T ng fv 3 2 4 T tq 8 15
base gate T fv 3 2 4 T tp 8 15 base gate F gate T fv 3 2 4 T tp 8 15 F gate T ng fv 3 2 4 T tq 8 15 base gate T ng fv
3 2 4 T tp 8 15 base gate T fv 3 2 4 T tq 8 15 base gate F gate T fv 3 2 4 T tq 8 15 F gate T ng fv 3 2 4 T tp 8 15
base gate T ng fv 3 2 4 T tp 8 18 base gate T fv 3 2 4 T tq 8 18 base gate F gate T fv 3 2 4 T tq 8 18 F gate T ng fv
3 2 4 T tp 8 18 base gate T ng fv 3 4 6 T tq 8 15 base gate F gate T fv 3 4 6 T tp 8 15 F gate T ng fv 3 4 6 T tq 8 15
base gate T fv 3 4 6 T tq 8 17 base gate T ng fv 3 4 6 T tp 8 17 base gate F gate T fv 3 4 6 T tq 8 17 F gate T ng fv
3 4 6 T tp 8 17 base gate T fv 4 0 3 T tq 8 11 base gate T ng fv 4 0 3 T tp 8 11 base gate F gate T fv 4 0 3 T tq 8 11
F gate T ng fv 4 0 3 T tp 8 11 base gate T fv 4 0 3 T tp 8 11 base gate T ng fv 4 0 3 T tq 8 11 base gate F gate T fv
4 0 3 T tp 8 11 F gate T ng fv 4 0 3 T tq 8 11 base gate T fv 5 0 3 T tq 8 11 base gate T ng fv 5 0 3 T tp 8 11 base
gate F gate T fv 5 0 3 T tq 8 11 F gate T ng fv 5 0 3 T tp 8 11 base gate T ng mv 2 9 12 T tp 8 11 base gate T mv 2 9
12 T tq 8 11 base gate F gate T mv 2 9 12 T tq 8 11 F gate T ng mv 2 9 12 T tp 8 11 base gate T fv 4 0 5 T tq 8 9 base
gate T ng fv 4 0 5 T tp 8 9 base gate F gate T fv 4 0 5 T tq 8 9 F gate T ng fv 4 0 5 T tp 8 9 base gate T fv 4 0 5 T
tq 8 18 base gate T ng fv 4 0 5 T tp 8 18 base gate F gate T fv 4 0 5 T tq 8 18 F gate T ng fv 4 0 5 T tp 8 18 base
gate T fv 6 0 5 T tp 8 9 base gate T ng fv 6 0 5 T tq 8 9 base gate F gate T fv 6 0 5 T tp 8 9 F gate T ng fv 6 0 5 T
tq 8 9 base gate T ng fv 7 0 5 T tp 8 9 base gate T fv 7 0 5 T tq 8 9 base gate F gate T fv 7 0 5 T tq 8 9 F gate T ng
fv 7 0 5 T tp 8 9 base gate T fv 6 0 5 T tq 8 16 base gate T ng fv 6 0 5 T tp 8 16 base gate F gate T fv 6 0 5 T tq 8
16 F gate T ng fv 6 0 5 T tp 8 16 base gate T ng fv 7 0 5 T tp 8 20 base gate T fv 7 0 5 T tq 8 20 base gate F gate T
fv 7 0 5 T tq 8 20 F gate T ng fv 7 0 5 T tp 8 20 base gate T br 1 2 3 5 T tp 8 12 base gate F gate T br 1 2 3 5 T tp
8 12 F gate T ng br 1 2 3 5 T tq 8 12 base gate T ng br 1 2 3 5 T tp 8 12 base gate T br 1 2 3 5 T tq 8 12 base gate F
gate T br 1 2 3 5 T tq 8 12 F gate T ng br 1 2 3 5 T tp 8 12 base gate T fv 4 3 6 T tp 8 15 base gate F gate T fv 4 3
6 T tp 8 15 F gate T ng fv 4 3 6 T tq 8 15 base gate T ng fv 4 3 6 T tp 8 15 base gate T fv 4 3 6 T tq 8 15 base gate
F gate T fv 4 3 6 T tq 8 15 F gate T ng fv 4 3 6 T tp 8 15 base gate T fv 4 3 6 T tq 8 19 base gate T ng fv 4 3 6 T tp
8 19 base gate F gate T fv 4 3 6 T tq 8 19 F gate T ng fv 4 3 6 T tp 8 19 base gate T ng fv 4 3 6 T tq 8 19 base gate
F gate T fv 4 3 6 T tp 8 19 F gate T ng fv 4 3 6 T tq 8 19 base gate T ng fv 7 1 2 T tq 8 9 base gate T fv 7 1 2 T tp
8 9 base gate F gate T fv 7 1 2 T tp 8 9 F gate T ng fv 7 1 2 T tq 8 9 base gate T ng fv 7 1 2 T tp 8 20 base gate F
gate T fv 7 1 2 T tq 8 20 F gate T ng fv 7 1 2 T tp 8 20 base gate T fv 5 2 3 T tq 8 12 base gate T ng fv 5 2 3 T tp 8
12 base gate F gate T fv 5 2 3 T tq 8 12 F gate T ng fv 5 2 3 T tp 8 12 base gate T fv 5 2 3 T tp 8 12 base gate T ng
fv 5 2 3 T tq 8 12 base gate F gate T fv 5 2 3 T tp 8 12 F gate T ng fv 5 2 3 T tq 8 12 base gate T ng fv 5 2 3 T tp 8
15 base gate F gate T fv 5 2 3 T tq 8 15 F gate T ng fv 5 2 3 T tp 8 15 base gate T fv 5 2 3 T tp 8 15"

noncomputable def namesONEN15 : List W := prefix_terms% W Minimality.H29.SAT.V "
base gate F gate T fv 5 2 3 T tp 8 15 F gate T ng fv 5 2 3 T tq 8 15 base gate T ng fv 5 2 3 T tp 8 19 base gate F
gate T fv 5 2 3 T tq 8 19 F gate T ng fv 5 2 3 T tp 8 19 base gate T fv 6 1 5 T tq 8 11 base gate T ng fv 6 1 5 T tp 8
11 base gate F gate T fv 6 1 5 T tq 8 11 F gate T ng fv 6 1 5 T tp 8 11 base gate T fv 6 1 5 T tp 8 11 base gate T ng
fv 6 1 5 T tq 8 11 base gate F gate T fv 6 1 5 T tp 8 11 F gate T ng fv 6 1 5 T tq 8 11 base gate T ng fv 6 1 5 T tq 8
12 base gate T fv 6 1 5 T tp 8 12 base gate F gate T fv 6 1 5 T tp 8 12 F gate T ng fv 6 1 5 T tq 8 12 base gate T fv
6 1 5 T tp 8 15 base gate T ng fv 6 1 5 T tq 8 15 base gate F gate T fv 6 1 5 T tp 8 15 F gate T ng fv 6 1 5 T tq 8 15
base gate T fv 6 1 5 T tp 8 16 base gate T ng fv 6 1 5 T tq 8 16 base gate F gate T fv 6 1 5 T tp 8 16 F gate T ng fv
6 1 5 T tq 8 16 base gate T fv 6 1 5 T tp 8 17 base gate T ng fv 6 1 5 T tq 8 17 base gate F gate T fv 6 1 5 T tp 8 17
F gate T ng fv 6 1 5 T tq 8 17 base gate T ng fv 8 2 4 T tp 8 11 base gate T fv 8 2 4 T tq 8 11 base gate F gate T fv
8 2 4 T tq 8 11 F gate T ng fv 8 2 4 T tp 8 11 base gate T ng fv 6 5 6 T tq 8 17 base gate T fv 6 5 6 T tp 8 17 base
gate F gate T fv 6 5 6 T tp 8 17 F gate T ng fv 6 5 6 T tq 8 17 base gate T fv 8 2 4 T tq 8 15 base gate T ng fv 8 2 4
T tp 8 15 base gate F gate T fv 8 2 4 T tq 8 15 F gate T ng fv 8 2 4 T tp 8 15 base gate T fv 0 3 4 T tq 9 11 base
gate T ng fv 0 3 4 T tp 9 11 base gate F gate T fv 0 3 4 T tq 9 11 F gate T ng fv 0 3 4 T tp 9 11 base gate T fv 0 5 6
T tq 9 15 base gate T ng fv 0 5 6 T tp 9 15 base gate F gate T fv 0 5 6 T tq 9 15 F gate T ng fv 0 5 6 T tp 9 15 base
gate T fv 0 5 6 T tp 9 19 base gate F gate T fv 0 5 6 T tp 9 19 F gate T ng fv 0 5 6 T tq 9 19 base gate T fv 1 2 4 T
tq 9 18 base gate T ng fv 1 2 4 T tp 9 18 base gate F gate T fv 1 2 4 T tq 9 18 F gate T ng fv 1 2 4 T tp 9 18 base
gate T fv 1 2 4 T tp 9 18 base gate T ng fv 1 2 4 T tq 9 18 base gate F gate T fv 1 2 4 T tp 9 18 F gate T ng fv 1 2 4
T tq 9 18 base gate T ng fv 1 3 6 T tq 9 20 base gate F gate T fv 1 3 6 T tp 9 20 F gate T ng fv 1 3 6 T tq 9 20 base
gate T kv 5 8 20 T tq 9 11 base gate T ng kv 5 8 20 T tp 9 11 base gate F gate T kv 5 8 20 T tq 9 11 F gate T ng kv 5
8 20 T tp 9 11 base gate T kv 5 8 20 T tp 9 11 base gate T ng kv 5 8 20 T tq 9 11 base gate F gate T kv 5 8 20 T tp 9
11 F gate T ng kv 5 8 20 T tq 9 11 base gate T kv 5 8 20 T tp 9 12 base gate T ng kv 5 8 20 T tq 9 12 base gate F gate
T kv 5 8 20 T tp 9 12 F gate T ng kv 5 8 20 T tq 9 12 base gate T kv 5 8 20 T tq 9 15 base gate T ng kv 5 8 20 T tp 9
15 base gate F gate T kv 5 8 20 T tq 9 15 F gate T ng kv 5 8 20 T tp 9 15 base gate T kv 5 8 20 T tq 9 17 base gate T
ng kv 5 8 20 T tp 9 17 base gate F gate T kv 5 8 20 T tq 9 17 F gate T ng kv 5 8 20 T tp 9 17 base gate T fv 2 1 5 T
tp 4 9 base gate T ng fv 2 1 5 T tq 4 9 base gate F gate T fv 2 1 5 T tp 4 9 F gate T ng fv 2 1 5 T tq 4 9 base gate T
fv 2 1 5 T tq 8 9 base gate T ng fv 2 1 5 T tp 8 9 base gate F gate T fv 2 1 5 T tq 8 9 F gate T ng fv 2 1 5 T tp 8 9
base gate T ng fv 2 1 4 T tq 9 12 base gate T fv 2 1 4 T tp 9 12 base gate F gate T fv 2 1 4 T tp 9 12 F gate T ng fv
2 1 4 T tq 9 12 base gate T ng fv 2 1 4 T tp 9 12 base gate T fv 2 1 4 T tq 9 12 base gate F gate T fv 2 1 4 T tq 9 12
F gate T ng fv 2 1 4 T tp 9 12 base gate T fv 2 1 4 T tp 9 16 base gate F gate T fv 2 1 4 T tp 9 16 F gate T ng fv 2 1
4 T tq 9 16 base gate T fv 2 5 6 T tq 9 17 base gate T ng fv 2 5 6 T tp 9 17 base gate F gate T fv 2 5 6 T tq 9 17 F
gate T ng fv 2 5 6 T tp 9 17 base gate T fv 2 5 6 T tp 9 19 base gate F gate T fv 2 5 6 T tp 9 19 F gate T ng fv 2 5 6
T tq 9 19 base gate T ng br 0 2 4 5 T tp 9 16 base gate T br 0 2 4 5 T tq 9 16 base gate F gate T br 0 2 4 5 T tq 9 16
F gate T ng br 0 2 4 5 T tp 9 16 base gate T ng fv 3 1 4 T tp 9 11 base gate T fv 3 1 4 T tq 9 11 base gate F gate T
fv 3 1 4 T tq 9 11 F gate T ng fv 3 1 4 T tp 9 11 base gate T ng fv 3 1 4 T tq 9 12 base gate T fv 3 1 4 T tp 9 12
base gate F gate T fv 3 1 4 T tp 9 12 F gate T ng fv 3 1 4 T tq 9 12 base gate T ng fv 3 1 4 T tp 9 12 base gate T fv
3 1 4 T tq 9 12 base gate F gate T fv 3 1 4 T tq 9 12 F gate T ng fv 3 1 4 T tp 9 12 base gate T ng fv 3 1 4 T tp 9 15
base gate T fv 3 1 4 T tq 9 15 base gate F gate T fv 3 1 4 T tq 9 15 F gate T ng fv 3 1 4 T tp 9 15 base gate T ng fv
3 1 4 T tq 9 16 base gate T fv 3 1 4 T tp 9 16 base gate F gate T fv 3 1 4 T tp 9 16 F gate T ng fv 3 1 4 T tq 9 16
base gate T ng fv 3 1 4 T tp 9 16 base gate F gate T fv 3 1 4 T tq 9 16 F gate T ng fv 3 1 4 T tp 9 16 base gate T fv
3 2 4 T tq 9 11 base gate T ng fv 3 2 4 T tp 9 11 base gate F gate T fv 3 2 4 T tq 9 11 F gate T ng fv 3 2 4 T tp 9 11
base gate T ng fv 3 2 4 T tp 9 15 base gate T fv 3 2 4 T tq 9 15 base gate F gate T fv 3 2 4 T tq 9 15 F gate T ng fv
3 2 4 T tp 9 15 base gate T ng fv 3 2 4 T tp 9 18 base gate T fv 3 2 4 T tq 9 18 base gate F gate T fv 3 2 4 T tq 9 18
F gate T ng fv 3 2 4 T tp 9 18 base gate T ng fv 3 4 6 T tq 9 15 base gate F gate T fv 3 4 6 T tp 9 15 F gate T ng fv
3 4 6 T tq 9 15 base gate T fv 3 4 6 T tp 9 17 base gate T ng fv 3 4 6 T tq 9 17 base gate F gate T fv 3 4 6 T tp 9 17
F gate T ng fv 3 4 6 T tq 9 17 base gate T ng fv 3 4 6 T tp 9 18 base gate F gate T fv 3 4 6 T tq 9 18 F gate T ng fv
3 4 6 T tp 9 18 base gate T ng fv 4 0 3 T tp 9 11 base gate F gate T fv 4 0 3 T tq 9 11 F gate T ng fv 4 0 3 T tp 9 11
base gate T fv 4 0 3 T tp 9 11 base gate F gate T fv 4 0 3 T tp 9 11 F gate T ng fv 4 0 3 T tq 9 11 base gate T fv 5 0
3 T tp 9 11 base gate F gate T fv 5 0 3 T tp 9 11 F gate T ng fv 5 0 3 T tq 9 11 base gate T fv 5 0 3 T tp 9 16 base
gate T ng fv 5 0 3 T tq 9 16 base gate F gate T fv 5 0 3 T tp 9 16 F gate T ng fv 5 0 3 T tq 9 16 base gate T ng kv 5
9 19 T tq 8 9 base gate T kv 5 9 19 T tp 8 9 base gate F gate T kv 5 9 19 T tp 8 9 F gate T ng kv 5 9 19 T tq 8 9 base
gate T ng kv 5 9 19 T tq 9 20 base gate T kv 5 9 19 T tp 9 20 base gate F gate T kv 5 9 19 T tp 9 20 F gate T ng kv 5
9 19 T tq 9 20 base gate T fv 4 0 5 T tq 9 11 base gate T ng fv 4 0 5 T tp 9 11 base gate F gate T fv 4 0 5 T tq 9 11
F gate T ng fv 4 0 5 T tp 9 11 base gate T fv 4 0 5 T tq 9 15 base gate F gate T fv 4 0 5 T tq 9 15 F gate T ng fv 4 0
5 T tp 9 15 base gate T fv 4 0 5 T tq 9 18 base gate T ng fv 4 0 5 T tp 9 18 base gate F gate T fv 4 0 5 T tq 9 18 F
gate T ng fv 4 0 5 T tp 9 18 base gate T fv 4 0 5 T tp 9 18 base gate T ng fv 4 0 5 T tq 9 18 base gate F gate T fv 4
0 5 T tp 9 18 F gate T ng fv 4 0 5 T tq 9 18 base gate T ng fv 6 1 5 T tq 4 9 base gate T fv 6 1 5 T tp 4 9 base gate
F gate T fv 6 1 5 T tp 4 9 F gate T ng fv 6 1 5 T tq 4 9 base gate T fv 7 1 5 T tp 4 9 base gate F gate T fv 7 1 5 T
tp 4 9 F gate T ng fv 7 1 5 T tq 4 9 base gate T fv 6 0 5 T tq 9 15 base gate F gate T fv 6 0 5 T tq 9 15 F gate T ng
fv 6 0 5 T tp 9 15 base gate T ng fv 6 0 5 T tq 9 15 base gate F gate T fv 6 0 5 T tp 9 15 F gate T ng fv 6 0 5 T tq 9
15 base gate T fv 6 0 5 T tq 9 16 base gate F gate T fv 6 0 5 T tq 9 16 F gate T ng fv 6 0 5 T tp 9 16 base gate T fv
6 0 5 T tp 9 16 base gate T ng fv 6 0 5 T tq 9 16 base gate F gate T fv 6 0 5 T tp 9 16 F gate T ng fv 6 0 5 T tq 9 16
base gate T fv 6 0 5 T tp 9 19 base gate F gate T fv 6 0 5 T tp 9 19 F gate T ng fv 6 0 5 T tq 9 19 base gate T ng fv
7 0 5 T tq 9 12 base gate T fv 7 0 5 T tp 9 12 base gate F gate T fv 7 0 5 T tp 9 12 F gate T ng fv 7 0 5 T tq 9 12
base gate T ng fv 7 0 5 T tq 9 15 base gate T fv 7 0 5 T tp 9 15 base gate F gate T fv 7 0 5 T tp 9 15 F gate T ng fv
7 0 5 T tq 9 15 base gate T ng fv 4 3 6 T tq 9 15 base gate T fv 4 3 6 T tp 9 15 base gate F gate T fv 4 3 6 T tp 9 15
F gate T ng fv 4 3 6 T tq 9 15 base gate T ng fv 4 5 6 T tq 9 15 base gate T fv 4 5 6 T tp 9 15 base gate F gate T fv
4 5 6 T tp 9 15 F gate T ng fv 4 5 6 T tq 9 15 base gate T ng fv 4 5 6 T tp 9 15 base gate T fv 4 5 6 T tq 9 15 base
gate F gate T fv 4 5 6 T tq 9 15 F gate T ng fv 4 5 6 T tp 9 15 base gate T fv 4 3 6 T tp 9 19 base gate F gate T fv 4
3 6 T tp 9 19 F gate T ng fv 4 3 6 T tq 9 19 base gate T fv 6 1 5 T tp 8 9 base gate F gate T fv 6 1 5 T tp 8 9 F gate
T ng fv 6 1 5 T tq 8 9 base gate T fv 5 2 3 T tp 9 12 base gate T ng fv 5 2 3 T tq 9 12 base gate F gate T fv 5 2 3 T
tp 9 12 F gate T ng fv 5 2 3 T tq 9 12 base gate T fv 5 2 3 T tq 9 15 base gate T ng fv 5 2 3 T tp 9 15 base gate F
gate T fv 5 2 3 T tq 9 15 F gate T ng fv 5 2 3 T tp 9 15 base gate T fv 6 1 5 T tp 9 18 base gate T ng fv 6 1 5 T tq 9
18 base gate F gate T fv 6 1 5 T tp 9 18 F gate T ng fv 6 1 5 T tq 9 18 base gate T ng fv 8 2 4 T tp 9 11 base gate T
fv 8 2 4 T tq 9 11 base gate F gate T fv 8 2 4 T tq 9 11 F gate T ng fv 8 2 4 T tp 9 11 base gate T ng fv 6 5 6 T tq 9
16 base gate F gate T fv 6 5 6 T tp 9 16 F gate T ng fv 6 5 6 T tq 9 16 base gate T ng fv 6 5 6 T tp 9 17 base gate T
fv 6 5 6 T tq 9 17 base gate F gate T fv 6 5 6 T tq 9 17 F gate T ng fv 6 5 6 T tp 9 17 base gate T fv 0 5 6 T tq 11
16 base gate F gate T fv 0 5 6 T tq 11 16 F gate T ng fv 0 5 6 T tp 11 16 base gate T ng fv 0 3 5 T tp 11 20 base gate
T fv 0 3 5 T tq 11 20 base gate F gate T fv 0 3 5 T tq 11 20 F gate T ng fv 0 3 5 T tp 11 20 base gate T fv 1 2 3 T tp
2 11"

noncomputable def namesONEN16 : List W := prefix_terms% W Minimality.H29.SAT.V "
base gate T ng fv 1 2 3 T tq 2 11 base gate F gate T fv 1 2 3 T tp 2 11 F gate T ng fv 1 2 3 T tq 2 11 base gate T ng
fv 2 1 4 T tp 11 12 base gate T fv 2 1 4 T tq 11 12 base gate F gate T fv 2 1 4 T tq 11 12 F gate T ng fv 2 1 4 T tp
11 12 base gate T fv 2 5 6 T tq 11 16 base gate F gate T fv 2 5 6 T tq 11 16 F gate T ng fv 2 5 6 T tp 11 16 base gate
T fv 8 0 2 T tq 11 19 base gate T ng fv 8 0 2 T tp 11 19 base gate F gate T fv 8 0 2 T tq 11 19 F gate T ng fv 8 0 2 T
tp 11 19 base gate T ng fv 3 1 4 T tp 11 12 base gate F gate T fv 3 1 4 T tq 11 12 F gate T ng fv 3 1 4 T tp 11 12
base gate T fv 4 0 3 T tq 11 12 base gate T ng fv 4 0 3 T tp 11 12 base gate F gate T fv 4 0 3 T tq 11 12 F gate T ng
fv 4 0 3 T tp 11 12 base gate T fv 4 0 3 T tp 11 12 base gate T ng fv 4 0 3 T tq 11 12 base gate F gate T fv 4 0 3 T
tp 11 12 F gate T ng fv 4 0 3 T tq 11 12 base gate T fv 4 0 3 T tp 11 20 base gate T ng fv 4 0 3 T tq 11 20 base gate
F gate T fv 4 0 3 T tp 11 20 F gate T ng fv 4 0 3 T tq 11 20 base gate T ng fv 4 3 5 T tp 11 15 base gate T fv 4 3 5 T
tq 11 15 base gate F gate T fv 4 3 5 T tq 11 15 F gate T ng fv 4 3 5 T tp 11 15 base gate T fv 5 2 3 T tq 11 12 base
gate T ng fv 5 2 3 T tp 11 12 base gate F gate T fv 5 2 3 T tq 11 12 F gate T ng fv 5 2 3 T tp 11 12 base gate T ng fv
5 2 3 T tq 11 15 base gate F gate T fv 5 2 3 T tp 11 15 F gate T ng fv 5 2 3 T tq 11 15 base gate T ng fv 6 5 6 T tq
11 16 base gate T fv 6 5 6 T tp 11 16 base gate F gate T fv 6 5 6 T tp 11 16 F gate T ng fv 6 5 6 T tq 11 16 base gate
T ng fv 6 5 6 T tp 11 19 base gate T fv 6 5 6 T tq 11 19 base gate F gate T fv 6 5 6 T tq 11 19 F gate T ng fv 6 5 6 T
tp 11 19 base gate T fv 8 2 4 T tp 11 20 base gate T ng fv 8 2 4 T tq 11 20 base gate F gate T fv 8 2 4 T tp 11 20 F
gate T ng fv 8 2 4 T tq 11 20 base gate T ng fv 3 2 4 T tq 3 12 base gate T fv 3 2 4 T tp 3 12 base gate F gate T fv 3
2 4 T tp 3 12 F gate T ng fv 3 2 4 T tq 3 12 base gate T fv 3 2 4 T tq 6 12 base gate T ng fv 3 2 4 T tp 6 12 base
gate F gate T fv 3 2 4 T tq 6 12 F gate T ng fv 3 2 4 T tp 6 12 base gate T fv 3 2 4 T tp 11 12 base gate F gate T fv
3 2 4 T tp 11 12 F gate T ng fv 3 2 4 T tq 11 12 base gate T ng fv 3 2 4 T tq 12 15 base gate T fv 3 2 4 T tp 12 15
base gate F gate T fv 3 2 4 T tp 12 15 F gate T ng fv 3 2 4 T tq 12 15 base gate T ng fv 5 0 3 T tp 12 16 base gate F
gate T fv 5 0 3 T tq 12 16 F gate T ng fv 5 0 3 T tp 12 16 base gate T ng fv 8 2 4 T tp 11 12 base gate T fv 8 2 4 T
tq 11 12 base gate F gate T fv 8 2 4 T tq 11 12 F gate T ng fv 8 2 4 T tp 11 12 base gate T ng fv 6 5 6 T tq 12 16
base gate T fv 6 5 6 T tp 12 16 base gate F gate T fv 6 5 6 T tp 12 16 F gate T ng fv 6 5 6 T tq 12 16 base gate T fv
3 2 4 T tp 15 16 base gate F gate T fv 3 2 4 T tp 15 16 F gate T ng fv 3 2 4 T tq 15 16 base gate T fv 3 4 6 T tq 15
16 base gate T ng fv 3 4 6 T tp 15 16 base gate F gate T fv 3 4 6 T tq 15 16 F gate T ng fv 3 4 6 T tp 15 16 base gate
T fv 7 1 5 T tp 4 15 base gate F gate T fv 7 1 5 T tp 4 15 F gate T ng fv 7 1 5 T tq 4 15 base gate T fv 6 0 5 T tq 15
16 base gate T ng fv 6 0 5 T tp 15 16 base gate F gate T fv 6 0 5 T tq 15 16 F gate T ng fv 6 0 5 T tp 15 16 base gate
T fv 6 0 5 T tp 15 16 base gate F gate T fv 6 0 5 T tp 15 16 F gate T ng fv 6 0 5 T tq 15 16 base gate T fv 4 3 6 T tp
15 20 base gate F gate T fv 4 3 6 T tp 15 20 F gate T ng fv 4 3 6 T tq 15 20 base gate T fv 8 2 4 T tp 15 19 base gate
T ng fv 8 2 4 T tq 15 19 base gate F gate T fv 8 2 4 T tp 15 19 F gate T ng fv 8 2 4 T tq 15 19 base gate T fv 1 4 6 T
tq 16 20 base gate T ng fv 1 4 6 T tp 16 20 base gate F gate T fv 1 4 6 T tq 16 20 F gate T ng fv 1 4 6 T tp 16 20
base gate T fv 4 0 3 T tp 16 19 base gate F gate T fv 4 0 3 T tp 16 19 F gate T ng fv 4 0 3 T tq 16 19 base gate T fv
5 0 3 T tp 16 17 base gate F gate T fv 5 0 3 T tp 16 17 F gate T ng fv 5 0 3 T tq 16 17 base gate T ng br 1 2 3 5 T tq
16 18 base gate T br 1 2 3 5 T tp 16 18 base gate F gate T br 1 2 3 5 T tp 16 18 F gate T ng br 1 2 3 5 T tq 16 18
base gate T fv 5 2 3 T tp 16 17 base gate F gate T fv 5 2 3 T tp 16 17 F gate T ng fv 5 2 3 T tq 16 17 base gate T fv
1 3 6 T tp 17 20 base gate T ng fv 1 3 6 T tq 17 20 base gate F gate T fv 1 3 6 T tp 17 20 F gate T ng fv 1 3 6 T tq
17 20 base gate T fv 1 4 6 T tq 17 20 base gate T ng fv 1 4 6 T tp 17 20 base gate F gate T fv 1 4 6 T tq 17 20 F gate
T ng fv 1 4 6 T tp 17 20 base gate T fv 2 5 6 T tq 17 19 base gate T ng fv 2 5 6 T tp 17 19 base gate F gate T fv 2 5
6 T tq 17 19 F gate T ng fv 2 5 6 T tp 17 19 base gate T ng br 1 2 3 5 T tp 17 20 base gate T br 1 2 3 5 T tq 17 20
base gate F gate T br 1 2 3 5 T tq 17 20 F gate T ng br 1 2 3 5 T tp 17 20 base gate T fv 5 2 3 T tq 17 19 base gate T
ng fv 5 2 3 T tp 17 19 base gate F gate T fv 5 2 3 T tq 17 19 F gate T ng fv 5 2 3 T tp 17 19 base gate T ng fv 6 5 6
T tp 17 19 base gate T fv 6 5 6 T tq 17 19 base gate F gate T fv 6 5 6 T tq 17 19 F gate T ng fv 6 5 6 T tp 17 19 base
gate T kv 5 8 20 T tp 18 19 base gate T ng kv 5 8 20 T tq 18 19 base gate F gate T kv 5 8 20 T tp 18 19 F gate T ng kv
5 8 20 T tq 18 19 base gate T ng fv 1 4 6 T tq 8 19 base gate T fv 1 4 6 T tp 8 19 base gate F gate T fv 1 4 6 T tp 8
19 F gate T ng fv 1 4 6 T tq 8 19 base gate T ng fv 2 1 5 T tq 19 20 base gate T fv 2 1 5 T tp 19 20 base gate F gate
T fv 2 1 5 T tp 19 20 F gate T ng fv 2 1 5 T tq 19 20 base gate T fv 3 4 6 T tp 8 19 base gate T ng fv 3 4 6 T tq 8 19
base gate F gate T fv 3 4 6 T tp 8 19 F gate T ng fv 3 4 6 T tq 8 19 base gate T ng fv 3 4 6 T tq 19 20 base gate T fv
3 4 6 T tp 19 20 base gate F gate T fv 3 4 6 T tp 19 20 F gate T ng fv 3 4 6 T tq 19 20 base gate T ng kv 5 9 19 T tp
18 19 base gate F gate T kv 5 9 19 T tq 18 19 F gate T ng kv 5 9 19 T tp 18 19 base gate T fv 4 3 6 T tq 19 20 base
gate T ng fv 4 3 6 T tp 19 20 base gate F gate T fv 4 3 6 T tq 19 20 F gate T ng fv 4 3 6 T tp 19 20 base gate T ng fv
6 5 6 T tp 17 20 base gate F gate T fv 6 5 6 T tq 17 20 F gate T ng fv 6 5 6 T tp 17 20 base gate T ng fv 1 4 6 T tp 8
21 base gate T fv 1 4 6 T tq 8 21 base gate F gate T fv 1 4 6 T tq 8 21 F gate T ng fv 1 4 6 T tp 8 21 base gate T fv
2 1 5 T tq 0 22 base gate T ng fv 2 1 5 T tp 0 22 base gate F gate T fv 2 1 5 T tq 0 22 F gate T ng fv 2 1 5 T tp 0 22
base gate T kv 5 8 20 T tp 9 23 base gate T ng kv 5 8 20 T tq 9 23 base gate F gate T kv 5 8 20 T tp 9 23 F gate T ng
kv 5 8 20 T tq 9 23 base gate T fv 2 1 5 T tp 4 23 base gate T ng fv 2 1 5 T tq 4 23 base gate F gate T fv 2 1 5 T tp
4 23 F gate T ng fv 2 1 5 T tq 4 23 base gate T fv 5 0 3 T tq 4 23 base gate T ng fv 5 0 3 T tp 4 23 base gate F gate
T fv 5 0 3 T tq 4 23 F gate T ng fv 5 0 3 T tp 4 23 base gate T ng fv 1 4 6 T tp 5 26 base gate T fv 1 4 6 T tq 5 26
base gate F gate T fv 1 4 6 T tq 5 26 F gate T ng fv 1 4 6 T tp 5 26 base gate T fv 1 4 6 T tq 20 26 base gate T ng fv
1 4 6 T tp 20 26 base gate F gate T fv 1 4 6 T tq 20 26 F gate T ng fv 1 4 6 T tp 20 26 base gate T fv 2 1 5 T tq 4 26
base gate T ng fv 2 1 5 T tp 4 26 base gate F gate T fv 2 1 5 T tq 4 26 F gate T ng fv 2 1 5 T tp 4 26 base gate T ng
fv 4 0 3 T tp 1 26 base gate T fv 4 0 3 T tq 1 26 base gate F gate T fv 4 0 3 T tq 1 26 F gate T ng fv 4 0 3 T tp 1 26
base gate T ng fv 2 1 4 T tq 12 26 base gate T fv 2 1 4 T tp 12 26 base gate F gate T fv 2 1 4 T tp 12 26 F gate T ng
fv 2 1 4 T tq 12 26 base gate T ng fv 2 1 4 T tp 12 26 base gate T fv 2 1 4 T tq 12 26 base gate F gate T fv 2 1 4 T
tq 12 26 F gate T ng fv 2 1 4 T tp 12 26 base gate T ng fv 5 0 2 T tp 6 26 base gate F gate T fv 5 0 2 T tq 6 26 F
gate T ng fv 5 0 2 T tp 6 26 base gate T kv 5 9 19 T tp 4 26 base gate F gate T kv 5 9 19 T tp 4 26 F gate T ng kv 5 9
19 T tq 4 26 base gate T ng fv 6 1 5 T tp 8 26 base gate T fv 6 1 5 T tq 8 26 base gate F gate T fv 6 1 5 T tq 8 26 F
gate T ng fv 6 1 5 T tp 8 26 base gate T ng fv 1 4 6 T tq 8 28 base gate T fv 1 4 6 T tp 8 28 base gate F gate T fv 1
4 6 T tp 8 28 F gate T ng fv 1 4 6 T tq 8 28 base gate T fv 6 1 5 T tq 8 28 base gate F gate T fv 6 1 5 T tq 8 28 F
gate T ng fv 6 1 5 T tp 8 28 base gate T fv 2 1 5 T tq 0 31 base gate T ng fv 2 1 5 T tp 0 31 base gate F gate T fv 2
1 5 T tq 0 31 F gate T ng fv 2 1 5 T tp 0 31 base gate T ng fv 1 4 6 T tp 8 31 base gate F gate T fv 1 4 6 T tq 8 31 F
gate T ng fv 1 4 6 T tp 8 31 base gate T kv 5 8 20 T tq 18 31 base gate T ng kv 5 8 20 T tp 18 31 base gate F gate T
kv 5 8 20 T tq 18 31 F gate T ng kv 5 8 20 T tp 18 31 base gate T ng br 0 2 4 5 T tq 2 31 base gate T br 0 2 4 5 T tp
2 31 base gate F gate T br 0 2 4 5 T tp 2 31 F gate T ng br 0 2 4 5 T tq 2 31 base gate T fv 2 1 5 T tq 4 31 base gate
T ng fv 2 1 5 T tp 4 31 base gate F gate T fv 2 1 5 T tq 4 31 F gate T ng fv 2 1 5 T tp 4 31 base gate T fv 3 2 4 T tp
1 31 base gate T ng fv 3 2 4 T tq 1 31 base gate F gate T fv 3 2 4 T tp 1 31 F gate T ng fv 3 2 4 T tq 1 31 base gate
T ng fv 4 0 3 T tq 1 31 base gate T fv 4 0 3 T tp 1 31 base gate F gate T fv 4 0 3 T tp 1 31 F gate T ng fv 4 0 3 T tq
1 31 base gate T fv 2 1 4 T tp 12 31 base gate F gate T fv 2 1 4 T tp 12 31 F gate T ng fv 2 1 4 T tq 12 31 base gate
T fv 5 0 3 T tq 4 31 base gate T ng fv 5 0 3 T tp 4 31 base gate F gate T fv 5 0 3 T tq 4 31 F gate T ng fv 5 0 3 T tp
4 31 base gate T fv 7 0 5 T tq 16 31 base gate T ng fv 7 0 5 T tp 16 31 base gate F gate T fv 7 0 5 T tq 16 31 F gate
T ng fv 7 0 5 T tp 16 31 base gate T ng fv 4 5 6 T tp 9 31"

noncomputable def namesONEN17 : List W := prefix_terms% W Minimality.H29.SAT.V "
base gate T fv 4 5 6 T tq 9 31 base gate F gate T fv 4 5 6 T tq 9 31 F gate T ng fv 4 5 6 T tp 9 31 base gate T fv 0 3
5 T tq 2 36 base gate T ng fv 0 3 5 T tp 2 36 base gate F gate T fv 0 3 5 T tq 2 36 F gate T ng fv 0 3 5 T tp 2 36
base gate T fv 0 4 6 T tq 8 36 base gate T ng fv 0 4 6 T tp 8 36 base gate F gate T fv 0 4 6 T tq 8 36 F gate T ng fv
0 4 6 T tp 8 36 base gate T ng fv 6 0 1 T tq 1 36 base gate F gate T fv 6 0 1 T tp 1 36 F gate T ng fv 6 0 1 T tq 1 36
base gate T fv 1 2 3 T tq 2 36 base gate F gate T fv 1 2 3 T tq 2 36 F gate T ng fv 1 2 3 T tp 2 36 base gate T fv 1 2
4 T tq 8 36 base gate F gate T fv 1 2 4 T tq 8 36 F gate T ng fv 1 2 4 T tp 8 36 base gate T fv 6 0 1 T tp 6 36 base
gate T ng fv 6 0 1 T tq 6 36 base gate F gate T fv 6 0 1 T tp 6 36 F gate T ng fv 6 0 1 T tq 6 36 base gate T fv 3 1 2
T tp 1 36 base gate T ng fv 3 1 2 T tq 1 36 base gate F gate T fv 3 1 2 T tp 1 36 F gate T ng fv 3 1 2 T tq 1 36 base
gate T fv 2 1 5 T tq 4 36 base gate T ng fv 2 1 5 T tp 4 36 base gate F gate T fv 2 1 5 T tq 4 36 F gate T ng fv 2 1 5
T tp 4 36 base gate T fv 2 1 4 T tq 6 36 base gate T ng fv 2 1 4 T tp 6 36 base gate F gate T fv 2 1 4 T tq 6 36 F
gate T ng fv 2 1 4 T tp 6 36 base gate T fv 2 1 4 T tp 6 36 base gate T ng fv 2 1 4 T tq 6 36 base gate F gate T fv 2
1 4 T tp 6 36 F gate T ng fv 2 1 4 T tq 6 36 base gate T fv 2 1 5 T tp 6 36 base gate T ng fv 2 1 5 T tq 6 36 base
gate F gate T fv 2 1 5 T tp 6 36 F gate T ng fv 2 1 5 T tq 6 36 base gate T ng br 0 2 4 5 T tq 8 36 base gate T br 0 2
4 5 T tp 8 36 base gate F gate T br 0 2 4 5 T tp 8 36 F gate T ng br 0 2 4 5 T tq 8 36 base gate T ng br 0 2 4 5 T tp
8 36 base gate T br 0 2 4 5 T tq 8 36 base gate F gate T br 0 2 4 5 T tq 8 36 F gate T ng br 0 2 4 5 T tp 8 36 base
gate T ng br 0 2 4 5 T tq 11 36 base gate T br 0 2 4 5 T tp 11 36 base gate F gate T br 0 2 4 5 T tp 11 36 F gate T ng
br 0 2 4 5 T tq 11 36 base gate T ng br 0 2 4 5 T tp 11 36 base gate T br 0 2 4 5 T tq 11 36 base gate F gate T br 0 2
4 5 T tq 11 36 F gate T ng br 0 2 4 5 T tp 11 36 base gate T ng br 0 2 4 5 T tq 16 36 base gate T br 0 2 4 5 T tp 16
36 base gate F gate T br 0 2 4 5 T tp 16 36 F gate T ng br 0 2 4 5 T tq 16 36 base gate T ng fv 6 0 5 T tp 1 36 base
gate T fv 6 0 5 T tq 1 36 base gate F gate T fv 6 0 5 T tq 1 36 F gate T ng fv 6 0 5 T tp 1 36 base gate T ng br 1 2 3
5 T tq 1 36 base gate F gate T br 1 2 3 5 T tp 1 36 F gate T ng br 1 2 3 5 T tq 1 36 base gate T ng fv 5 0 2 T tq 6 36
base gate F gate T fv 5 0 2 T tp 6 36 F gate T ng fv 5 0 2 T tq 6 36 base gate T ng fv 3 1 2 T tp 11 36 base gate T fv
3 1 2 T tq 11 36 base gate F gate T fv 3 1 2 T tq 11 36 F gate T ng fv 3 1 2 T tp 11 36 base gate T fv 5 0 3 T tq 4 36
base gate T ng fv 5 0 3 T tp 4 36 base gate F gate T fv 5 0 3 T tq 4 36 F gate T ng fv 5 0 3 T tp 4 36 base gate T ng
fv 3 1 4 T tp 9 36 base gate T fv 3 1 4 T tq 9 36 base gate F gate T fv 3 1 4 T tq 9 36 F gate T ng fv 3 1 4 T tp 9 36
base gate T ng fv 3 1 4 T tp 18 36 base gate T fv 3 1 4 T tq 18 36 base gate F gate T fv 3 1 4 T tq 18 36 F gate T ng
fv 3 1 4 T tp 18 36 base gate T fv 3 2 4 T tq 11 36 base gate T ng fv 3 2 4 T tp 11 36 base gate F gate T fv 3 2 4 T
tq 11 36 F gate T ng fv 3 2 4 T tp 11 36 base gate T fv 3 2 4 T tp 11 36 base gate T ng fv 3 2 4 T tq 11 36 base gate
F gate T fv 3 2 4 T tp 11 36 F gate T ng fv 3 2 4 T tq 11 36 base gate T ng fv 3 2 4 T tq 18 36 base gate T fv 3 2 4 T
tp 18 36 base gate F gate T fv 3 2 4 T tp 18 36 F gate T ng fv 3 2 4 T tq 18 36 base gate T fv 3 4 6 T tq 18 36 base
gate T ng fv 3 4 6 T tp 18 36 base gate F gate T fv 3 4 6 T tq 18 36 F gate T ng fv 3 4 6 T tp 18 36 base gate T ng fv
3 4 6 T tq 20 36 base gate T fv 3 4 6 T tp 20 36 base gate F gate T fv 3 4 6 T tp 20 36 F gate T ng fv 3 4 6 T tq 20
36 base gate T ng fv 3 4 6 T tp 20 36 base gate F gate T fv 3 4 6 T tq 20 36 F gate T ng fv 3 4 6 T tp 20 36 base gate
T br 1 2 3 5 T tq 2 36 base gate F gate T br 1 2 3 5 T tq 2 36 F gate T ng br 1 2 3 5 T tp 2 36 base gate T br 1 2 3 5
T tp 2 36 base gate T ng br 1 2 3 5 T tq 2 36 base gate F gate T br 1 2 3 5 T tp 2 36 F gate T ng br 1 2 3 5 T tq 2 36
base gate T fv 4 0 3 T tq 11 36 base gate T ng fv 4 0 3 T tp 11 36 base gate F gate T fv 4 0 3 T tq 11 36 F gate T ng
fv 4 0 3 T tp 11 36 base gate T fv 4 0 3 T tp 11 36 base gate T ng fv 4 0 3 T tq 11 36 base gate F gate T fv 4 0 3 T
tp 11 36 F gate T ng fv 4 0 3 T tq 11 36 base gate T fv 5 0 3 T tq 16 36 base gate T ng fv 5 0 3 T tp 16 36 base gate
F gate T fv 5 0 3 T tq 16 36 F gate T ng fv 5 0 3 T tp 16 36 base gate T ng fv 4 0 5 T tq 3 36 base gate F gate T fv 4
0 5 T tp 3 36 F gate T ng fv 4 0 5 T tq 3 36 base gate T fv 4 0 5 T tq 9 36 base gate T ng fv 4 0 5 T tp 9 36 base
gate F gate T fv 4 0 5 T tq 9 36 F gate T ng fv 4 0 5 T tp 9 36 base gate T fv 4 0 5 T tq 18 36 base gate T ng fv 4 0
5 T tp 18 36 base gate F gate T fv 4 0 5 T tq 18 36 F gate T ng fv 4 0 5 T tp 18 36 base gate T fv 6 0 5 T tq 16 36
base gate T ng fv 6 0 5 T tp 16 36 base gate F gate T fv 6 0 5 T tq 16 36 F gate T ng fv 6 0 5 T tp 16 36 base gate T
fv 6 0 5 T tp 16 36 base gate T ng fv 6 0 5 T tq 16 36 base gate F gate T fv 6 0 5 T tp 16 36 F gate T ng fv 6 0 5 T
tq 16 36 base gate T ng fv 6 1 5 T tp 8 36 base gate T fv 6 1 5 T tq 8 36 base gate F gate T fv 6 1 5 T tq 8 36 F gate
T ng fv 6 1 5 T tp 8 36 base gate T fv 5 2 3 T tq 12 36 base gate T ng fv 5 2 3 T tp 12 36 base gate F gate T fv 5 2 3
T tq 12 36 F gate T ng fv 5 2 3 T tp 12 36 base gate T ng fv 5 0 2 T tq 0 37 base gate T fv 5 0 2 T tp 0 37 base gate
F gate T fv 5 0 2 T tp 0 37 F gate T ng fv 5 0 2 T tq 0 37 base gate T fv 0 3 4 T tq 12 37 base gate T ng fv 0 3 4 T
tp 12 37 base gate F gate T fv 0 3 4 T tq 12 37 F gate T ng fv 0 3 4 T tp 12 37 base gate T ng br 0 1 3 4 T tp 4 37
base gate F gate T br 0 1 3 4 T tq 4 37 F gate T ng br 0 1 3 4 T tp 4 37 base gate T fv 3 1 4 T tp 0 37 base gate T ng
fv 3 1 4 T tq 0 37 base gate F gate T fv 3 1 4 T tp 0 37 F gate T ng fv 3 1 4 T tq 0 37 base gate T fv 1 2 3 T tq 2 37
base gate T ng fv 1 2 3 T tp 2 37 base gate F gate T fv 1 2 3 T tq 2 37 F gate T ng fv 1 2 3 T tp 2 37 base gate T ng
fv 4 0 5 T tq 0 37 base gate T fv 4 0 5 T tp 0 37 base gate F gate T fv 4 0 5 T tp 0 37 F gate T ng fv 4 0 5 T tq 0 37
base gate T ng fv 4 0 5 T tp 0 37 base gate T fv 4 0 5 T tq 0 37 base gate F gate T fv 4 0 5 T tq 0 37 F gate T ng fv
4 0 5 T tp 0 37 base gate T ng fv 1 2 4 T tq 8 37 base gate T fv 1 2 4 T tp 8 37 base gate F gate T fv 1 2 4 T tp 8 37
F gate T ng fv 1 2 4 T tq 8 37 base gate T fv 7 0 5 T tp 0 37 base gate T ng fv 7 0 5 T tq 0 37 base gate F gate T fv
7 0 5 T tp 0 37 F gate T ng fv 7 0 5 T tq 0 37 base gate T ng fv 7 0 1 T tp 4 37 base gate T fv 7 0 1 T tq 4 37 base
gate F gate T fv 7 0 1 T tq 4 37 F gate T ng fv 7 0 1 T tp 4 37 base gate T ng fv 1 4 6 T tp 15 37 base gate T fv 1 4
6 T tq 15 37 base gate F gate T fv 1 4 6 T tq 15 37 F gate T ng fv 1 4 6 T tp 15 37 base gate T ng fv 1 3 4 T tp 19 37
base gate F gate T fv 1 3 4 T tq 19 37 F gate T ng fv 1 3 4 T tp 19 37 base gate T ng fv 6 0 1 T tq 6 37 base gate F
gate T fv 6 0 1 T tp 6 37 F gate T ng fv 6 0 1 T tq 6 37 base gate T fv 4 0 3 T tq 1 37 base gate F gate T fv 4 0 3 T
tq 1 37 F gate T ng fv 4 0 3 T tp 1 37 base gate T fv 2 1 4 T tp 6 37 base gate T ng fv 2 1 4 T tq 6 37 base gate F
gate T fv 2 1 4 T tp 6 37 F gate T ng fv 2 1 4 T tq 6 37 base gate T ng fv 2 1 4 T tq 12 37 base gate T fv 2 1 4 T tp
12 37 base gate F gate T fv 2 1 4 T tp 12 37 F gate T ng fv 2 1 4 T tq 12 37 base gate T ng br 0 2 4 5 T tq 6 37 base
gate T br 0 2 4 5 T tp 6 37 base gate F gate T br 0 2 4 5 T tp 6 37 F gate T ng br 0 2 4 5 T tq 6 37 base gate T ng fv
4 0 5 T tq 1 37 base gate T fv 4 0 5 T tp 1 37 base gate F gate T fv 4 0 5 T tp 1 37 F gate T ng fv 4 0 5 T tq 1 37
base gate T ng fv 3 1 4 T tq 9 37 base gate T fv 3 1 4 T tp 9 37 base gate F gate T fv 3 1 4 T tp 9 37 F gate T ng fv
3 1 4 T tq 9 37 base gate T ng fv 3 1 4 T tp 9 37 base gate F gate T fv 3 1 4 T tq 9 37 F gate T ng fv 3 1 4 T tp 9 37
base gate T ng fv 6 0 5 T tq 2 37 base gate T fv 6 0 5 T tp 2 37 base gate F gate T fv 6 0 5 T tp 2 37 F gate T ng fv
6 0 5 T tq 2 37 base gate T ng fv 3 2 4 T tp 15 37 base gate T fv 3 2 4 T tq 15 37 base gate F gate T fv 3 2 4 T tq 15
37 F gate T ng fv 3 2 4 T tp 15 37 base gate T ng fv 4 0 3 T tp 11 37 base gate F gate T fv 4 0 3 T tq 11 37 F gate T
ng fv 4 0 3 T tp 11 37 base gate T fv 6 0 5 T tq 16 37 base gate T ng fv 6 0 5 T tp 16 37 base gate F gate T fv 6 0 5
T tq 16 37 F gate T ng fv 6 0 5 T tp 16 37 base gate T ng fv 6 1 5 T tq 8 37 base gate T fv 6 1 5 T tp 8 37 base gate
F gate T fv 6 1 5 T tp 8 37 F gate T ng fv 6 1 5 T tq 8 37 base gate T ng fv 6 1 5 T tp 8 37 base gate T fv 6 1 5 T tq
8 37 base gate F gate T fv 6 1 5 T tq 8 37 F gate T ng fv 6 1 5 T tp 8 37 base gate T fv 5 2 3 T tq 15 37 base gate T
ng fv 5 2 3 T tp 15 37 base gate F gate T fv 5 2 3 T tq 15 37 F gate T ng fv 5 2 3 T tp 15 37 base gate T ng fv 1 4 6
T tq 8 38 base gate T fv 1 4 6 T tp 8 38 base gate F gate T fv 1 4 6 T tp 8 38 F gate T ng fv 1 4 6 T tq 8 38 base
gate T ng fv 2 1 4 T tp 12 38 base gate F gate T fv 2 1 4 T tq 12 38 F gate T ng fv 2 1 4 T tp 12 38 base gate T fv 3
4 6 T tq 15 38 base gate T ng fv 3 4 6 T tp 15 38 base gate F gate T fv 3 4 6 T tq 15 38 F gate T ng fv 3 4 6 T tp 15
38"

noncomputable def namesONEN18 : List W := prefix_terms% W Minimality.H29.SAT.V "
base gate T ng fv 6 1 5 T tp 8 38 base gate T fv 6 1 5 T tq 8 38 base gate F gate T fv 6 1 5 T tq 8 38 F gate T ng fv
6 1 5 T tp 8 38 base gate T ng fv 1 2 4 T tp 8 39 base gate T fv 1 2 4 T tq 8 39 base gate F gate T fv 1 2 4 T tq 8 39
F gate T ng fv 1 2 4 T tp 8 39 base gate T fv 2 1 5 T tq 0 41 base gate T ng fv 2 1 5 T tp 0 41 base gate F gate T fv
2 1 5 T tq 0 41 F gate T ng fv 2 1 5 T tp 0 41 base gate T fv 3 1 2 T tp 0 41 base gate T ng fv 3 1 2 T tq 0 41 base
gate F gate T fv 3 1 2 T tp 0 41 F gate T ng fv 3 1 2 T tq 0 41 base gate T fv 1 2 3 T tp 2 41 base gate T ng fv 1 2 3
T tq 2 41 base gate F gate T fv 1 2 3 T tp 2 41 F gate T ng fv 1 2 3 T tq 2 41 base gate T ng fv 1 2 4 T tp 8 41 base
gate T fv 1 2 4 T tq 8 41 base gate F gate T fv 1 2 4 T tq 8 41 F gate T ng fv 1 2 4 T tp 8 41 base gate T ng br 0 2 4
5 T tp 9 41 base gate T br 0 2 4 5 T tq 9 41 base gate F gate T br 0 2 4 5 T tq 9 41 F gate T ng br 0 2 4 5 T tp 9 41
base gate T ng br 0 2 4 5 T tp 11 41 base gate T br 0 2 4 5 T tq 11 41 base gate F gate T br 0 2 4 5 T tq 11 41 F gate
T ng br 0 2 4 5 T tp 11 41 base gate T ng fv 6 0 5 T tq 1 41 base gate F gate T fv 6 0 5 T tp 1 41 F gate T ng fv 6 0
5 T tq 1 41 base gate T fv 5 0 3 T tp 4 41 base gate T ng fv 5 0 3 T tq 4 41 base gate F gate T fv 5 0 3 T tp 4 41 F
gate T ng fv 5 0 3 T tq 4 41 base gate T fv 4 0 5 T tp 9 41 base gate T ng fv 4 0 5 T tq 9 41 base gate F gate T fv 4
0 5 T tp 9 41 F gate T ng fv 4 0 5 T tq 9 41 base gate T ng fv 6 1 5 T tp 4 41 base gate T fv 6 1 5 T tq 4 41 base
gate F gate T fv 6 1 5 T tq 4 41 F gate T ng fv 6 1 5 T tp 4 41 base gate T fv 6 0 5 T tp 9 41 base gate T ng fv 6 0 5
T tq 9 41 base gate F gate T fv 6 0 5 T tp 9 41 F gate T ng fv 6 0 5 T tq 9 41 base gate T ng fv 6 0 5 T tp 16 41 base
gate F gate T fv 6 0 5 T tq 16 41 F gate T ng fv 6 0 5 T tp 16 41 base gate T ng fv 6 1 5 T tp 8 41 base gate T fv 6 1
5 T tq 8 41 base gate F gate T fv 6 1 5 T tq 8 41 F gate T ng fv 6 1 5 T tp 8 41 base gate T ng fv 6 5 6 T tq 19 41
base gate T fv 6 5 6 T tp 19 41 base gate F gate T fv 6 5 6 T tp 19 41 F gate T ng fv 6 5 6 T tq 19 41 base gate T kv
5 8 20 T tq 9 42 base gate T ng kv 5 8 20 T tp 9 42 base gate F gate T kv 5 8 20 T tq 9 42 F gate T ng kv 5 8 20 T tp
9 42 base gate T ng fv 6 1 5 T tp 8 42 base gate T fv 6 1 5 T tq 8 42 base gate F gate T fv 6 1 5 T tq 8 42 F gate T
ng fv 6 1 5 T tp 8 42 base gate T fv 5 2 3 T tp 15 42 base gate T ng fv 5 2 3 T tq 15 42 base gate F gate T fv 5 2 3 T
tp 15 42 F gate T ng fv 5 2 3 T tq 15 42 base gate T ng fv 6 5 6 T tq 16 42 base gate T fv 6 5 6 T tp 16 42 base gate
F gate T fv 6 5 6 T tp 16 42 F gate T ng fv 6 5 6 T tq 16 42 base gate T tp 4 9 T tq 0 7 base gate F gate T tp 0 7 T
tq 4 9 F gate T tp 4 9 T tq 0 7 base gate T tp 4 7 T tq 0 9 base gate T tp 0 9 T tq 4 7 base gate F gate T tp 0 9 T tq
4 7 F gate T tp 4 7 T tq 0 9 base gate T tp 2 4 T tp 4 9 base gate F gate T tp 2 4 T tp 4 9 F gate T tq 2 4 T tq 4 9
base gate T tp 2 4 T tq 9 15 base gate F gate T tp 2 4 T tq 9 15 F gate T tp 9 15 T tq 2 4 base gate T tp 2 9 T tq 4
15 base gate T tp 4 15 T tq 2 9 base gate F gate T tp 2 9 T tq 4 15 F gate T tp 4 15 T tq 2 9 base gate T tp 4 9 T tp
7 9 base gate F gate T tp 4 9 T tp 7 9 F gate T tq 4 9 T tq 7 9 base gate T tp 9 15 T tq 4 8 base gate T tp 4 8 T tq 9
15 base gate F gate T tp 4 8 T tq 9 15 F gate T tp 9 15 T tq 4 8 base gate T tp 4 15 T tq 8 9 base gate F gate T tp 4
15 T tq 8 9 F gate T tp 8 9 T tq 4 15 base gate T tq 4 9 T tq 9 12 base gate T tp 4 9 T tp 9 12 base gate F gate T tp
4 9 T tp 9 12 F gate T tq 4 9 T tq 9 12 base gate T tq 4 11 T tq 9 15 base gate T tp 4 11 T tp 9 15 base gate F gate T
tp 4 11 T tp 9 15 F gate T tq 4 11 T tq 9 15 base gate T tp 4 15 T tp 9 11 base gate F gate T tp 4 15 T tp 9 11 F gate
T tq 4 15 T tq 9 11 base gate T tp 4 15 T tp 9 19 base gate F gate T tp 4 15 T tp 9 19 F gate T tq 4 15 T tq 9 19 base
gate T tq 4 19 T tq 9 15 base gate T tp 4 19 T tp 9 15 base gate F gate T tp 4 19 T tp 9 15 F gate T tq 4 19 T tq 9 15
base gate T tp 8 11 T tq 1 12 base gate T tp 1 12 T tq 8 11 base gate F gate T tp 1 12 T tq 8 11 F gate T tp 8 11 T tq
1 12 base gate T tp 0 2 T tp 2 11 base gate F gate T tp 0 2 T tp 2 11 F gate T tq 0 2 T tq 2 11 base gate T tp 8 11 T
tq 0 2 base gate T tp 0 2 T tq 8 11 base gate F gate T tp 0 2 T tq 8 11 F gate T tp 8 11 T tq 0 2 base gate T tq 0 11
T tq 2 8 base gate T tp 0 11 T tp 2 8 base gate F gate T tp 0 11 T tp 2 8 F gate T tq 0 11 T tq 2 8 base gate T tp 2 8
T tp 2 11 base gate F gate T tp 2 8 T tp 2 11 F gate T tq 2 8 T tq 2 11 base gate T tq 2 11 T tq 8 11 base gate T tp 2
11 T tp 8 11 base gate F gate T tp 2 11 T tp 8 11 F gate T tq 2 11 T tq 8 11 base gate T tq 2 4 T tq 4 8 base gate T
tp 2 4 T tp 4 8 base gate F gate T tp 2 4 T tp 4 8 F gate T tq 2 4 T tq 4 8 base gate T tp 4 15 T tq 2 4 base gate T
tp 2 4 T tq 4 15 base gate F gate T tp 2 4 T tq 4 15 F gate T tp 4 15 T tq 2 4 base gate T ng kv 3 4 15 T tq 4 8 base
gate T kv 3 4 15 T tp 4 8 base gate F gate T kv 3 4 15 T tp 4 8 F gate T ng kv 3 4 15 T tq 4 8 base gate T kv 3 4 8 T
tq 4 15 base gate T ng kv 3 4 8 T tp 4 15 base gate F gate T kv 3 4 8 T tq 4 15 F gate T ng kv 3 4 8 T tp 4 15 base
gate T tp 2 8 T tq 6 9 base gate T tp 6 9 T tq 2 8 base gate F gate T tp 2 8 T tq 6 9 F gate T tp 6 9 T tq 2 8 base
gate T tp 8 9 T tq 8 12 base gate F gate T tp 8 9 T tq 8 12 F gate T tp 8 12 T tq 8 9 base gate T tq 8 11 T tq 9 12
base gate T tp 8 11 T tp 9 12 base gate F gate T tp 8 11 T tp 9 12 F gate T tq 8 11 T tq 9 12 base gate T tq 8 19 T tq
10 12 base gate T tp 8 19 T tp 10 12 base gate F gate T tp 8 19 T tp 10 12 F gate T tq 8 19 T tq 10 12 base gate T tp
6 8 T tq 2 9 base gate F gate T tp 2 9 T tq 6 8 F gate T tp 6 8 T tq 2 9 base gate T tq 2 9 T tq 8 9 base gate T tp 2
9 T tp 8 9 base gate F gate T tp 2 9 T tp 8 9 F gate T tq 2 9 T tq 8 9 base gate T tp 2 8 T tp 9 19 base gate F gate T
tp 2 8 T tp 9 19 F gate T tq 2 8 T tq 9 19 base gate T tq 2 9 T tq 8 19 base gate T tp 2 9 T tp 8 19 base gate F gate
T tp 2 9 T tp 8 19 F gate T tq 2 9 T tq 8 19 base gate T tp 3 8 T tp 8 9 base gate F gate T tp 3 8 T tp 8 9 F gate T
tq 3 8 T tq 8 9 base gate T tq 3 9 T tq 8 18 base gate F gate T tp 3 9 T tp 8 18 F gate T tq 3 9 T tq 8 18 base gate F
tp 8 9 F tq 8 9 base gate T tq 8 9 T tq 8 16 base gate T tp 8 9 T tp 8 16 base gate F gate T tp 8 9 T tp 8 16 F gate T
tq 8 9 T tq 8 16 base gate T tp 8 9 T tp 9 16 base gate F gate T tp 8 9 T tp 9 16 F gate T tq 8 9 T tq 9 16 base gate
T tp 8 12 T tp 9 11 base gate F gate T tp 8 12 T tp 9 11 F gate T tq 8 12 T tq 9 11 base gate T tp 9 11 T tq 8 18 base
gate F gate T tp 8 18 T tq 9 11 F gate T tp 9 11 T tq 8 18 base gate T tp 8 12 T tp 10 19 base gate F gate T tp 8 12 T
tp 10 19 F gate T tq 8 12 T tq 10 19 base gate T tq 3 18 T tq 8 9 base gate T tp 3 18 T tp 8 9 base gate F gate T tp 3
18 T tp 8 9 F gate T tq 3 18 T tq 8 9 base gate T tp 11 18 T tq 8 9 base gate T tp 8 9 T tq 11 18 base gate F gate T
tp 8 9 T tq 11 18 F gate T tp 11 18 T tq 8 9 base gate T tq 2 19 T tq 8 17 base gate T tp 2 19 T tp 8 17 base gate F
gate T tp 2 19 T tp 8 17 F gate T tq 2 19 T tq 8 17 base gate F tp 8 19 F tq 8 19 base gate T tq 8 19 T tq 19 20 base
gate T tp 8 19 T tp 19 20 base gate F gate T tp 8 19 T tp 19 20 F gate T tq 8 19 T tq 19 20 base gate T tp 19 20 T tq
6 9 base gate T tp 6 9 T tq 19 20 base gate F gate T tp 6 9 T tq 19 20 F gate T tp 19 20 T tq 6 9 base gate T tp 9 19
T tq 6 20 base gate F gate T tp 6 20 T tq 9 19 F gate T tp 9 19 T tq 6 20 base gate T tq 7 9 T tq 19 20 base gate T tp
7 9 T tp 19 20 base gate F gate T tp 7 9 T tp 19 20 F gate T tq 7 9 T tq 19 20 base gate T tp 7 20 T tp 9 19 base gate
F gate T tp 7 20 T tp 9 19 F gate T tq 7 20 T tq 9 19 base gate F tp 19 20 F tq 19 20 base gate T ng kv 5 6 9 T tp 2
36 base gate T kv 5 6 9 T tq 2 36 base gate F gate T kv 5 6 9 T tq 2 36 F gate T ng kv 5 6 9 T tp 2 36 base gate T kv
5 2 9 T tp 6 36 base gate T ng kv 5 2 9 T tq 6 36 base gate F gate T kv 5 2 9 T tp 6 36 F gate T ng kv 5 2 9 T tq 6 36
base gate T kv 5 2 6 T tp 9 36 base gate F gate T kv 5 2 6 T tp 9 36 F gate T ng kv 5 2 6 T tq 9 36 base gate T tp 8
12 T tq 1 11 base gate F gate T tp 1 11 T tq 8 12 F gate T tp 8 12 T tq 1 11 base gate T tq 8 11 T tq 11 12 base gate
T tp 8 11 T tp 11 12 base gate F gate T tp 8 11 T tp 11 12 F gate T tq 8 11 T tq 11 12 base gate T tp 15 20 T tq 11 16
base gate F gate T tp 11 16 T tq 15 20 F gate T tp 15 20 T tq 11 16 base gate T tp 15 16 T tq 11 20 base gate T tp 11
20 T tq 15 16 base gate F gate T tp 11 20 T tq 15 16 F gate T tp 15 16 T tq 11 20 base gate T tq 2 17 T tq 8 19 base
gate F gate T tp 2 17 T tp 8 19 F gate T tq 2 17 T tq 8 19 base gate T tp 11 20 T tq 8 16"

noncomputable def namesONEN19 : List W := prefix_terms% W Minimality.H29.SAT.V "
base gate T tp 8 16 T tq 11 20 base gate F gate T tp 8 16 T tq 11 20 F gate T tp 11 20 T tq 8 16 base gate T tp 8 20 T
tq 11 16 base gate F gate T tp 8 20 T tq 11 16 F gate T tp 11 16 T tq 8 20 base gate T tp 14 20 T tq 11 16 base gate F
gate T tp 11 16 T tq 14 20 F gate T tp 14 20 T tq 11 16 base gate T tp 11 20 T tq 14 16 base gate T tp 14 16 T tq 11
20 base gate F gate T tp 11 20 T tq 14 16 F gate T tp 14 16 T tq 11 20 base gate T tp 11 20 T tq 16 20 base gate T tp
16 20 T tq 11 20 base gate F gate T tp 11 20 T tq 16 20 F gate T tp 16 20 T tq 11 20 wgate F base kv 1 2 4 F wgate T
base gate F kv 1 2 4 F ng kv 1 2 4 T rh 1 2 4 F wgate F base tp 0 2 F wgate T base gate F tp 0 2 F tq 0 2 T ka 1 2 0 F
wgate F base tq 2 26 F wgate T base gate F tp 2 26 F tq 2 26 T ka 1 2 2 F wgate F base tp 2 4 F wgate T base gate F tp
2 4 F tq 2 4 T ka 1 2 3 T wgate F base tq 2 27 F wgate T base gate F tp 2 27 F tq 2 27 T ka 1 2 4 F base gate F tp 2 9
F tq 2 9 wgate T base gate F tp 2 9 F tq 2 9 T ka 1 2 5 F wgate F base tp 2 9 F wgate T base gate F tp 2 9 F tq 2 9 T
ka 1 2 5 F wgate F base tq 2 28 F wgate T base gate F tp 2 28 F tq 2 28 T ka 1 2 6 F wgate F base tq 2 29 F wgate T
base gate F tp 2 29 F tq 2 29 T ka 1 2 7 F wgate F base tp 2 30 F wgate T base gate F tp 2 30 F tq 2 30 T ka 1 2 8 T
base gate F tp 8 26 F tq 8 26 base gate F tp 4 8 F tq 4 8 base gate F tp 9 29 F tq 9 29 wgate T base gate F tp 9 29 F
tq 9 29 T ka 1 9 7 T wgate F base ng kv 1 7 9 F wgate T base gate F kv 1 7 9 F ng kv 1 7 9 T rh 1 9 7 T wgate F base
ng kv 1 9 12 F wgate T base gate F kv 1 9 12 F ng kv 1 9 12 T rh 1 9 12 F wgate F base ng kv 1 9 16 F wgate T base
gate F kv 1 9 16 F ng kv 1 9 16 T rh 1 9 16 F wgate F base tq 0 9 F wgate T base gate F tp 0 9 F tq 0 9 T ka 1 9 0 F
wgate F base tp 9 26 F wgate T base gate F tp 9 26 F tq 9 26 T ka 1 9 2 F wgate F base tp 4 9 F wgate T base gate F tp
4 9 F tq 4 9 T ka 1 9 3 F wgate F base tp 9 27 F wgate T base gate F tp 9 27 F tq 9 27 T ka 1 9 4 F wgate F base tq 9
28 F wgate T base gate F tp 9 28 F tq 9 28 T ka 1 9 6 T wgate F base tp 9 28 F wgate T base gate F tp 9 28 F tq 9 28 T
ka 1 9 6 F wgate F base tq 9 29 F wgate T base gate F tp 9 29 F tq 9 29 T ka 1 9 7 T wgate F base tq 9 30 F wgate T
base gate F tp 9 30 F tq 9 30 T ka 1 9 8 T wgate F base ng kv 1 2 15 F wgate T base gate F kv 1 2 15 F ng kv 1 2 15 T
rh 1 15 2 T wgate F base kv 1 7 15 F wgate T base gate F kv 1 7 15 F ng kv 1 7 15 T rh 1 15 7 F wgate F base ng kv 1
11 15 F wgate T base gate F kv 1 11 15 F ng kv 1 11 15 T rh 1 15 11 T wgate F base kv 1 15 17 F wgate T base gate F kv
1 15 17 F ng kv 1 15 17 T rh 1 15 17 T wgate F base tp 0 15 F wgate T base gate F tp 0 15 F tq 0 15 T ka 1 15 0 T
wgate F base tq 15 26 F wgate T base gate F tp 15 26 F tq 15 26 T ka 1 15 2 T wgate F base tp 15 26 F wgate T base
gate F tp 15 26 F tq 15 26 T ka 1 15 2 F wgate F base tp 4 15 F wgate T base gate F tp 4 15 F tq 4 15 T ka 1 15 3 F
wgate F base tq 15 27 F wgate T base gate F tp 15 27 F tq 15 27 T ka 1 15 4 T wgate F base tq 9 15 F wgate T base gate
F tp 9 15 F tq 9 15 T ka 1 15 5 F wgate F base tq 15 28 F wgate T base gate F tp 15 28 F tq 15 28 T ka 1 15 6 T wgate
F base tq 15 29 F wgate T base gate F tp 15 29 F tq 15 29 T ka 1 15 7 T wgate F base tp 15 30 F wgate T base gate F tp
15 30 F tq 15 30 T ka 1 15 8 F wgate F wgate F base ng kv 1 11 15 F wgate T base gate F kv 1 11 15 F ng kv 1 11 15 T
rh 1 15 11 T T qv 1 47 0 11 F wgate F wgate F wgate F base kv 1 11 15 F wgate T base gate F kv 1 11 15 F ng kv 1 11 15
T rh 1 15 11 F T qv 1 47 0 11 T F wgate F wgate F base ng kv 1 11 15 F wgate T base gate F kv 1 11 15 F ng kv 1 11 15
T rh 1 15 11 T T qv 1 47 0 11 F wgate F wgate F base ng kv 1 2 15 F wgate T base gate F kv 1 2 15 F ng kv 1 2 15 T rh
1 15 2 T T qv 1 47 0 2 F wgate F wgate F wgate F base kv 1 2 15 F wgate T base gate F kv 1 2 15 F ng kv 1 2 15 T rh 1
15 2 F T qv 1 47 0 2 T F wgate F wgate F base ng kv 1 2 15 F wgate T base gate F kv 1 2 15 F ng kv 1 2 15 T rh 1 15 2
T T qv 1 47 0 2 F wgate F wgate F base ng kv 1 11 15 F wgate T base gate F kv 1 11 15 F ng kv 1 11 15 T rh 1 15 11 T T
qv 1 47 0 1 F wgate F wgate F wgate F base kv 1 11 15 F wgate T base gate F kv 1 11 15 F ng kv 1 11 15 T rh 1 15 11 F
T qv 1 47 0 1 T F wgate F wgate F base ng kv 1 11 15 F wgate T base gate F kv 1 11 15 F ng kv 1 11 15 T rh 1 15 11 T T
qv 1 47 0 1 F wgate F wgate F base ng kv 1 2 15 F wgate T base gate F kv 1 2 15 F ng kv 1 2 15 T rh 1 15 2 T T qv 1 47
0 1 F wgate F wgate F wgate F base kv 1 2 15 F wgate T base gate F kv 1 2 15 F ng kv 1 2 15 T rh 1 15 2 F T qv 1 47 0
1 T F wgate F wgate F base ng kv 1 2 15 F wgate T base gate F kv 1 2 15 F ng kv 1 2 15 T rh 1 15 2 T T qv 1 47 0 1 F
wgate F wgate F base kv 1 7 15 F wgate T base gate F kv 1 7 15 F ng kv 1 7 15 T rh 1 15 7 F T qv 1 47 0 8 F wgate F
wgate F wgate F base kv 1 7 15 F wgate T base gate F kv 1 7 15 F ng kv 1 7 15 T rh 1 15 7 F T qv 1 47 0 8 F F wgate F
wgate F base ng kv 1 7 15 F wgate T base gate F kv 1 7 15 F ng kv 1 7 15 T rh 1 15 7 T T qv 1 47 0 8 T wgate F wgate F
base kv 1 15 17 F wgate T base gate F kv 1 15 17 F ng kv 1 15 17 T rh 1 15 17 T T qv 1 47 0 19 F wgate F wgate F wgate
F base kv 1 15 17 F wgate T base gate F kv 1 15 17 F ng kv 1 15 17 T rh 1 15 17 T T qv 1 47 0 19 F F wgate F wgate F
base ng kv 1 15 17 F wgate T base gate F kv 1 15 17 F ng kv 1 15 17 T rh 1 15 17 F T qv 1 47 0 19 T wgate F wgate F
base kv 1 15 17 F wgate T base gate F kv 1 15 17 F ng kv 1 15 17 T rh 1 15 17 T T qv 1 47 0 17 T wgate F wgate F wgate
F base kv 1 15 17 F wgate T base gate F kv 1 15 17 F ng kv 1 15 17 T rh 1 15 17 T T qv 1 47 0 17 T F wgate F wgate F
base ng kv 1 15 17 F wgate T base gate F kv 1 15 17 F ng kv 1 15 17 T rh 1 15 17 F T qv 1 47 0 17 F base gate F kv 2 0
8 F ng kv 2 0 8 wgate T base gate F kv 2 0 8 F ng kv 2 0 8 T rh 2 8 0 T wgate T base gate F tp 8 26 F tq 8 26 T ka 2 8
1 T base gate F tp 8 11 F tq 8 11 wgate T base gate F tp 8 11 F tq 8 11 T ka 2 8 6 F wgate F base ng kv 2 0 8 F wgate
T base gate F kv 2 0 8 F ng kv 2 0 8 T rh 2 8 0 T wgate F base tp 1 8 F wgate T base gate F tp 1 8 F tq 1 8 T ka 2 8 0
F wgate F base tp 8 26 F wgate T base gate F tp 8 26 F tq 8 26 T ka 2 8 1 T wgate F base tp 2 8 F wgate T base gate F
tp 2 8 F tq 2 8 T ka 2 8 3 T wgate F base tp 8 31 F wgate T base gate F tp 8 31 F tq 8 31 T ka 2 8 4 F wgate F base tq
8 32 F wgate T base gate F tp 8 32 F tq 8 32 T ka 2 8 5 T wgate F base tp 8 11 F wgate T base gate F tp 8 11 F tq 8 11
T ka 2 8 6 F wgate F base tq 8 33 F wgate T base gate F tp 8 33 F tq 8 33 T ka 2 8 7 T wgate F base tq 8 34 F wgate T
base gate F tp 8 34 F tq 8 34 T ka 2 8 8 T base gate F tp 2 19 F tq 2 19 base gate F tp 11 20 F tq 11 20 base gate F
kv 3 8 15 F ng kv 3 8 15 wgate T base gate F kv 3 8 15 F ng kv 3 8 15 T rh 3 8 15 F wgate T base gate F tp 4 8 F tq 4
8 T ka 3 8 1 T base gate F tp 8 37 F tq 8 37 wgate T base gate F tp 8 37 F tq 8 37 T ka 3 8 6 F base gate F tp 8 16 F
tq 8 16 wgate F base ng kv 3 8 15 F wgate T base gate F kv 3 8 15 F ng kv 3 8 15 T rh 3 8 15 F wgate F base tq 8 21 F
wgate T base gate F tp 8 21 F tq 8 21 T ka 3 8 0 F wgate F base tp 4 8 F wgate T base gate F tp 4 8 F tq 4 8 T ka 3 8
1 T wgate F base tp 2 8 F wgate T base gate F tp 2 8 F tq 2 8 T ka 3 8 2 F wgate F base tp 8 35 F wgate T base gate F
tp 8 35 F tq 8 35 T ka 3 8 4 F wgate F base tq 8 36 F wgate T base gate F tp 8 36 F tq 8 36 T ka 3 8 5 T wgate F base
tp 8 37 F wgate T base gate F tp 8 37 F tq 8 37 T ka 3 8 6 F wgate F base tq 8 38 F wgate T base gate F tp 8 38 F tq 8
38 T ka 3 8 7 T wgate F base tq 8 16 F wgate T base gate F tp 8 16 F tq 8 16 T ka 3 8 8 T base gate F tp 16 36 F tq 16
36 wgate F base kv 5 0 8 F wgate T base gate F kv 5 0 8 F ng kv 5 0 8 T rh 5 8 0 T wgate F base kv 5 3 8 F wgate T
base gate F kv 5 3 8 F ng kv 5 3 8 T rh 5 8 3 T wgate F base kv 5 6 8 F wgate T base gate F kv 5 6 8 F ng kv 5 6 8 T
rh 5 8 6 T wgate F base kv 5 8 11 F wgate T base gate F kv 5 8 11 F ng kv 5 8 11 T rh 5 8 11 F wgate F base kv 5 8 12
F wgate T base gate F kv 5 8 12 F ng kv 5 8 12 T rh 5 8 12 F wgate F base tp 8 22 F wgate T base gate F tp 8 22 F tq 8
22 T ka 5 8 0 F wgate T base gate F tp 8 9 F tq 8 9 T ka 5 8 1 T wgate F base tp 8 9 F wgate T base gate F tp 8 9 F tq
8 9 T ka 5 8 1 T wgate F base tp 8 32 F wgate T base gate F tp 8 32 F tq 8 32 T ka 5 8 2 F wgate F base tq 8 32 F
wgate T base gate F tp 8 32 F tq 8 32 T ka 5 8 2 T wgate F base tq 8 36 F wgate T base gate F tp 8 36 F tq 8 36 T ka 5
8 3 T wgate F base tp 8 41 F wgate T base gate F tp 8 41 F tq 8 41 T ka 5 8 6 T wgate F base tq 8 19 F wgate T base
gate F tp 8 19 F tq 8 19 T ka 5 8 7 T wgate F base tp 8 20 F wgate T base gate F tp 8 20 F tq 8 20 T ka 5 8 8 T wgate
T base gate F tp 8 9 F tq 8 9 T ka 5 9 4 T wgate F base kv 5 2 9 F wgate T base gate F kv 5 2 9 F ng kv 5 2 9 T rh 5 9
2 F wgate F base kv 5 6 9 F wgate T base gate F kv 5 6 9 F ng kv 5 6 9 T rh 5 9 6 F wgate F base kv 5 9 13 F wgate T
base gate F kv 5 9 13 F ng kv 5 9 13 T rh 5 9 13 T wgate F base tq 9 22 F wgate T base gate F tp 9 22 F tq 9 22 T ka 5
9 0 F wgate F base tp 9 32 F wgate T base gate F tp 9 32 F tq 9 32 T ka 5 9 2 T wgate F base tq 9 32 F wgate T base
gate F tp 9 32 F tq 9 32 T ka 5 9 2 F wgate F base tp 9 36 F wgate T base gate F tp 9 36 F tq 9 36 T ka 5 9 3 T wgate
F base tp 8 9 F wgate T base gate F tp 8 9 F tq 8 9 T ka 5 9 4 T wgate F base tq 9 41 F wgate T base gate F tp 9 41 F
tq 9 41 T ka 5 9 6 T wgate F base tp 9 19 F wgate T base gate F tp 9 19 F tq 9 19 T ka 5 9 7 T wgate F base tq 9 20 F
wgate T base gate F tp 9 20 F tq 9 20 T ka 5 9 8 T wgate T base gate F tp 16 36 F tq 16 36 T ka 5 16 3 F wgate T base
gate F tp 8 16 F tq 8 16 T ka 5 16 4 T wgate F base kv 5 9 16 F wgate T base gate F kv 5 9 16 F ng kv 5 9 16 T rh 5 16
9 F wgate F base tq 16 22 F wgate T base gate F tp 16 22 F tq 16 22 T ka 5 16 0 F wgate F base tp 9 16 F wgate T base
gate F tp 9 16 F tq 9 16 T ka 5 16 1 F wgate F base tq 16 32 F wgate T base gate F tp 16 32 F tq 16 32 T ka 5 16 2 F
wgate F base tq 16 36 F wgate T base gate F tp 16 36 F tq 16 36 T ka 5 16 3 F wgate F base tp 8 16 F wgate T base gate
F tp 8 16 F tq 8 16 T ka 5 16 4 T wgate F base tq 16 41 F wgate T base gate F tp 16 41 F tq 16 41 T ka 5 16 6 T wgate
F base tp 16 19 F wgate T base gate F tp 16 19 F tq 16 19 T ka 5 16 7 T wgate F base tq 16 20 F wgate T base gate F tp
16 20 F tq 16 20 T ka 5 16 8 T wgate F base kv 5 2 19 F wgate T base gate F kv 5 2 19 F ng kv 5 2 19 T rh 5 19 2 T
wgate F base kv 5 12 19 F wgate T base gate F kv 5 12 19 F ng kv 5 12 19 T rh 5 19 12 T wgate F base kv 5 14 19 F
wgate T base gate F kv 5 14 19 F ng kv 5 14 19 T rh 5 19 14 T wgate F base tq 19 22 F wgate T base gate F tp 19 22 F
tq 19 22 T ka 5 19 0 T wgate F base tp 9 19 F wgate T base gate F tp 9 19 F tq 9 19 T ka 5 19 1 T wgate F base tp 19
32 F wgate T base gate F tp 19 32 F tq 19 32 T ka 5 19 2 F wgate F base tq 19 32 F wgate T base gate F tp 19 32 F tq
19 32 T ka 5 19 2 T wgate F base tq 19 36 F wgate T base gate F tp 19 36 F tq 19 36 T ka 5 19 3 T wgate T base gate F
tp 8 19 F tq 8 19 T ka 5 19 4 T wgate F base tq 8 19 F wgate T base gate F tp 8 19 F tq 8 19 T ka 5 19 4 T wgate F
base tq 19 41 F wgate T base gate F tp 19 41 F tq 19 41 T ka 5 19 6 F wgate T base gate F tp 19 20 F tq 19 20 T ka 5
19 8 F wgate F base tp 19 20 F wgate T base gate F tp 19 20 F tq 19 20 T ka 5 19 8 T wgate F base ng kv 5 6 19 F wgate
T base gate F kv 5 6 19 F ng kv 5 6 19 T rh 5 19 6 T wgate F base kv 5 7 19 F wgate T base gate F kv 5 7 19 F ng kv 5
7 19 T rh 5 19 7 F wgate F base kv 5 8 19 F wgate T base gate F kv 5 8 19 F ng kv 5 8 19 T rh 5 19 8 F wgate F base kv
5 10 19 F wgate T base gate F kv 5 10 19 F ng kv 5 10 19 T rh 5 19 10 F wgate F base tq 19 22 F wgate T base gate F tp
19 22 F tq 19 22 T ka 5 19 0 F wgate F base tp 9 19 F wgate T base gate F tp 9 19 F tq 9 19 T ka 5 19 1 F wgate F base
tq 19 32 F wgate T base gate F tp 19 32 F tq 19 32 T ka 5 19 2 F wgate F base tq 19 36 F wgate T base gate F tp 19 36
F tq 19 36 T ka 5 19 3 F wgate F base tp 8 19 F wgate T base gate F tp 8 19 F tq 8 19 T ka 5 19 4 T wgate F base tq 19
41 F wgate T base gate F tp 19 41 F tq 19 41 T ka 5 19 6 T wgate F base tp 19 20 F wgate T base gate F tp 19 20 F tq
19 20 T ka 5 19 8 F wgate F wgate F base ng kv 5 6 19 F wgate T base gate F kv 5 6 19 F ng kv 5 6 19 T rh 5 19 6 T T
qv 1 179 6 11 T wgate F wgate F wgate F base kv 5 6 19 F wgate T base gate F kv 5 6 19 F ng kv 5 6 19 T rh 5 19 6 F T
qv 1 179 6 11 F F wgate F wgate F base ng kv 5 6 19 F wgate T base gate F kv 5 6 19 F ng kv 5 6 19 T rh 5 19 6 T T qv
1 179 6 11 T wgate F wgate F base kv 5 8 19 F wgate T base gate F kv 5 8 19 F ng kv 5 8 19 T rh 5 19 8 F T qv 1 179 8
11 T wgate F wgate F wgate F base kv 5 8 19 F wgate T base gate F kv 5 8 19 F ng kv 5 8 19 T rh 5 19 8 F T qv 1 179 8
11 T F wgate F wgate F base ng kv 5 8 19 F wgate T base gate F kv 5 8 19 F ng kv 5 8 19 T rh 5 19 8 T T qv 1 179 8 11
F wgate F wgate F base kv 5 8 19 F wgate T base gate F kv 5 8 19 F ng kv 5 8 19 T rh 5 19 8 F T qv 1 179 11 19 F wgate
F wgate F wgate F base kv 5 8 19 F wgate T base gate F kv 5 8 19 F ng kv 5 8 19 T rh 5 19 8 F T qv 1 179 11 19 F F
wgate F wgate F base ng kv 5 8 19 F wgate T base gate F kv 5 8 19 F ng kv 5 8 19 T rh 5 19 8 T T qv 1 179 11 19 T
wgate F wgate F base kv 5 10 19 F wgate T base gate F kv 5 10 19 F ng kv 5 10 19 T rh 5 19 10 F T qv 1 179 11 19 F
wgate F wgate F wgate F base kv 5 10 19 F wgate T base gate F kv 5 10 19 F ng kv 5 10 19 T rh 5 19 10 F T qv 1 179 11
19 F F wgate F wgate F base ng kv 5 10 19 F wgate T base gate F kv 5 10 19 F ng kv 5 10 19 T rh 5 19 10 T T qv 1 179
11 19 T wgate F wgate F base kv 5 7 19 F wgate T base gate F kv 5 7 19 F ng kv 5 7 19 T rh 5 19 7 F T qv 1 179 11 17 T
wgate F wgate F wgate F base kv 5 7 19 F wgate T base gate F kv 5 7 19 F ng kv 5 7 19 T rh 5 19 7 F T qv 1 179 11 17 T
F wgate F wgate F base ng kv 5 7 19 F wgate T base gate F kv 5 7 19 F ng kv 5 7 19 T rh 5 19 7 T T qv 1 179 11 17 F
wgate F wgate F base kv 5 10 19 F wgate T base gate F kv 5 10 19 F ng kv 5 10 19 T rh 5 19 10 F T qv 1 179 11 17 T
wgate F wgate F wgate F base kv 5 10 19 F wgate T base gate F kv 5 10 19 F ng kv 5 10 19 T rh 5 19 10 F T qv 1 179 11
17 T F wgate F wgate F base ng kv 5 10 19 F wgate T base gate F kv 5 10 19 F ng kv 5 10 19 T rh 5 19 10 T T qv 1 179
11 17 F wgate T base gate F tp 8 11 F tq 8 11 T ka 6 8 2 T wgate F base ng kv 6 1 8 F wgate T base gate F kv 6 1 8 F
ng kv 6 1 8 T rh 6 8 1 T wgate F base ng kv 6 8 9 F wgate T base gate F kv 6 8 9 F ng kv 6 8 9 T rh 6 8 9 F wgate F
base ng kv 6 8 18 F wgate T base gate F kv 6 8 18 F ng kv 6 8 18 T rh 6 8 18 F wgate F base tq 8 23 F wgate T base
gate F tp 8 23 F tq 8 23 T ka 6 8 0 F wgate F base tp 8 28 F wgate T base gate F tp 8 28 F tq 8 28 T ka 6 8 1 T wgate
F base tq 8 28 F wgate T base gate F tp 8 28 F tq 8 28 T ka 6 8 1 F wgate F base tp 8 11 F wgate T base gate F tp 8 11
F tq 8 11 T ka 6 8 2 T wgate F base tp 8 37 F wgate T base gate F tp 8 37 F tq 8 37 T ka 6 8 3 T wgate F base tp 8 12
F wgate T base gate F tp 8 12 F tq 8 12 T ka 6 8 4 F wgate F base tp 8 41 F wgate T base gate F tp 8 41 F tq 8 41 T ka
6 8 5 T wgate F base tp 8 15 F wgate T base gate F tp 8 15 F tq 8 15 T ka 6 8 7 T wgate F base tq 8 42 F wgate T base
gate F tp 8 42 F tq 8 42 T ka 6 8 8 T wgate F base ng kv 7 2 8 F wgate T base gate F kv 7 2 8 F ng kv 7 2 8 T rh 7 2 8
T wgate F base tp 2 24 F wgate T base gate F tp 2 24 F tq 2 24 T ka 7 2 0 F wgate F base tq 2 29 F wgate T base gate F
tp 2 29 F tq 2 29 T ka 7 2 1 T wgate F base tp 2 33 F wgate T base gate F tp 2 33 F tq 2 33 T ka 7 2 2 F wgate F base
tq 2 38 F wgate T base gate F tp 2 38 F tq 2 38 T ka 7 2 3 T wgate F base tp 2 39 F wgate T base gate F tp 2 39 F tq 2
39 T ka 7 2 4 F wgate T base gate F tp 2 19 F tq 2 19 T ka 7 2 5 T wgate F base tp 2 19 F wgate T base gate F tp 2 19
F tq 2 19 T ka 7 2 5 T wgate F base tq 2 15 F wgate T base gate F tp 2 15 F tq 2 15 T ka 7 2 6 F wgate F base tq 2 17
F wgate T base gate F tp 2 17 F tq 2 17 T ka 7 2 8 T wgate F base kv 8 8 11 F wgate T base gate F kv 8 8 11 F ng kv 8
8 11 T rh 8 11 8 T wgate F base ng kv 8 11 14 F wgate T base gate F kv 8 11 14 F ng kv 8 11 14 T rh 8 11 14 T wgate F
base ng kv 8 11 15 F wgate T base gate F kv 8 11 15 F ng kv 8 11 15 T rh 8 11 15 T wgate F base ng kv 8 11 17 F wgate
T base gate F kv 8 11 17 F ng kv 8 11 17 T rh 8 11 17 T wgate F base tq 11 25 F wgate T base gate F tp 11 25 F tq 11
25 T ka 8 11 0 T wgate F base tq 11 30 F wgate T base gate F tp 11 30 F tq 11 30 T ka 8 11 1 T wgate F base tq 11 34 F
wgate T base gate F tp 11 34 F tq 11 34 T ka 8 11 2 T"

noncomputable def namesONEN20 : List W := prefix_terms% W Minimality.H29.SAT.V "
wgate F base tq 11 16 F wgate T base gate F tp 11 16 F tq 11 16 T ka 8 11 3 T wgate F base tp 11 40 F wgate T base
gate F tp 11 40 F tq 11 40 T ka 8 11 4 F wgate F base tq 11 40 F wgate T base gate F tp 11 40 F tq 11 40 T ka 8 11 4 T
wgate T base gate F tp 11 20 F tq 11 20 T ka 8 11 5 T wgate F base tq 11 20 F wgate T base gate F tp 11 20 F tq 11 20
T ka 8 11 5 T wgate F base tp 11 42 F wgate T base gate F tp 11 42 F tq 11 42 T ka 8 11 6 F wgate F base tq 11 17 F
wgate T base gate F tp 11 17 F tq 11 17 T ka 8 11 7 F"

/-- The name chunks of core ONEN. -/
noncomputable def chunksONEN : List (List W) := [namesONEN0, namesONEN1, namesONEN2, namesONEN3, namesONEN4, namesONEN5, namesONEN6, namesONEN7, namesONEN8, namesONEN9, namesONEN10, namesONEN11, namesONEN12, namesONEN13, namesONEN14, namesONEN15, namesONEN16, namesONEN17, namesONEN18, namesONEN19, namesONEN20]

noncomputable def rowsONEN0 : List Nat := nats% "
0x5000300000016 0x800030004001300090001000500050019 0x600050004001300090001000500050019 0xd000b00000016
0xe000b00020005001400080004000500060019 0xc001100020005001400080004000500060019
0xa001300030001001400080008000500060019 0x14000d00030001001400080008000500060019
0x18000700030001001300090007000500060019 0x16000900030001001300090007000500060019
0x2001700050001000700050001000000060009 0x4001900050001000700050001000000060009
0x10001500040001000800050004000000060009 0x12000f00040001000800050004000000060009 0x1d001b00000016 0x21001f00000016
0x29002700000016 0x2d002b00000016 0x31002f00000016 0x35003300000016 0x3d003b00000016 0x41003f00000016 0x4d004b00000016
0x55005300000016 0x52002000040001000400020001000000060009 0x5d005b00000016 0x65006300000016 0x69006700000016
0x6d006b00000016 0x71006f00000016 0x7d007b00000016 0x8c0088008500030000000800020001000000060009 0x91008f00000016
0x95009300000016 0x99009700000016 0x9d009b00000016 0xa1009f00000016 0xa0009c00030000000500030001000000060009
0xa500a300000016 0xad00ab00000016 0xac00a600030000000600030001000000060009 0xa7006b0f1600000015 0xf170f1900000015
0x6c0f1b00000015 0xa7006d0f1a00000015 0xa80f1d00000015 0xf1b0f1f00000015 0xf1a0f1c0f1e00000015
0xac006e0f1e00030002000600030001000000060009 0xaa00700f1800030002000600030001000000060009
0x700f1f00ad00030002000600030001000000060009 0xa80f2100000015 0x2a0f2300000015 0xf200f220f2400000015 0x2c0f2700000015
0xa80f2900000015 0xf260f280f2a00000015 0x700f2d00000015 0x7100270f2c00000015 0x280f2f00000015 0xf2d0f3100000015
0xf2c0f2e0f3000000015 0xf310f2500ab00040002000600030001000000060009 0xaa0f2b0f3000040002000600030001000000060009
0xb500b300000016 0xb400ae00030000000700030001000000060009 0xbd00bb00000016 0xc100bf00000016
0xbe00b800040001000700040001000000060009 0x18007800bf00050001000700040001000000060009
0xc4008200050001000800040001000000060009 0xcb00c900000016 0xcf00cd00000016
0xce00ca006f00040000000600050001000000060009 0x7200cc00cb00060001000600050001000000060009 0xcb006d0f3200000015
0xf330f3500000015 0x700f3700000015 0xa40f3700000015 0xa20f3900000015 0xf360f380f3a00000015
0xf3b00ce0f3400030002000600050001000000060009 0x2e00340078007100030000000700060001000000060009 0xd300d100000016
0xd700d500000016 0x3c0f3d00000015 0xd00f3f00000015 0xf3c0f3e0f4000000015 0xd40f4300000015 0x360f4500000015
0xf420f440f4600000015 0xf470f41008300060003000800060001000000060009 0x640f4900000015 0x9d00650f4800000015
0x9a0f4b00000015 0xf490f4d00000015 0xf480f4a0f4c00000015 0x9a0f4f00000015 0x620f5100000015 0xf4e0f500f5200000015
0x6600a00f4c00050001000500030002000000060009 0x680f4d00a100050001000500030002000000060009
0x660f53009f00050001000500030002000000060009 0xa00f53006900050001000500030002000000060009 0x9a0f5500000015
0x4e0f5700000015 0xf540f560f5800000015 0x4c0f5b00000015 0xa00f5d00000015 0xf5a0f5c0f5e00000015
0xf5f0f59006700060005000500030002000000060009 0x2800a900040002000600030002000000060009
0x2800a600040002000600030002000000060009 0x30007a00b100040003000700030002000000060009 0x680f6100000015 0xe0f6300000015
0xf600f620f6400000015 0x4d00210f6600000015 0xf670f6900000015 0x4e0f650f6800060005000500040002000000060009
0xdb00d900000016 0x300f6b00000015 0xd80f6d00000015 0xf6a0f6c0f6e00000015 0xdb002f0f7000000015 0xf710f7300000015
0xf6f007a00b700040003000700040002000000060009 0x7a00b80f7200040003000700040002000000060009 0xdf00dd00000016
0xa400ca006700040000000600050002000000060009 0xc80f7500000015 0x240f7700000015 0xf740f760f7800000015
0x7300670f7a00000015 0xf7b0f7d00000015 0xa40f790f7c00060001000600050002000000060009
0x6600a400ca00020001000600050002000000060009 0x9000d200040002000800060002000000060009
0x9c001c00040001000500030001000000060009 0x9a0022001d00060001000500040003000000060009 0xbd00a70f7e00000015
0xf7f0f8100000015 0x9400280f8000030000000600040003000000060009 0x280f8300000015 0x5a0f8500000015 0xf820f840f8600000015
0x5c0f8900000015 0x280f8b00000015 0xf880f8a0f8c00000015 0xa80f8f00000015 0x560f9100000015 0xf8e0f900f9200000015
0x580f9500000015 0xa80f9700000015 0xf940f960f9800000015 0xf990f87009300050003000600040003000000060009
0xf930f8d009500050003000600040003000000060009 0xe300e100000016 0xe700e500000016
0x30005a004a009d00040003000800050003000000060009 0x3600b0002f00060003000700060003000000060009
0xca006e00020001000600050001000000060009 0x42001700050001000700050004000000060009
0xc20010004a00060005000500040001000000060009 0x10004a00c300060005000500040001000000060009 0xb80f9b00000015
0xce0f9d00000015 0xf9a0f9c0f9e00000015 0xf9f0018003000050001000700060004000000060009
0x360042004a00060000000800070005000000060009 0x42004a003700030001000800070005000000060009
0x30003800d200040003000800060002000000060009 0x3000d2003900040003000800060002000000060009
0x52009800bb00030000000400020001000000060009 0x9300530fa000000015 0xfa10fa300000015
0x9800ba0fa200020001000400030002000100060009 0x9800ba005200050000000400020001000000060009 0x200fa500000015
0x980fa700000015 0xfa40fa60fa800000015 0x540fab00000015 0x1a0fad00000015 0xfaa0fac0fae00000015
0xfaf0fa900bb00040001000400030002000100060009 0xbc0052009900030000000400020001000000060009 0xb500650fb000000015
0xfb10fb300000015 0x1600800fb200050001000700030002000100060009 0x280fb500000015 0x7e0fb700000015 0xfb40fb60fb800000015
0xfb9002a00b400040002000700030002000100060009 0x62001e002500060001000500040002000100060009
0x52002a006c00030002000400020001000000060009 0x540fbb00000015 0x120fbd00000015 0xfba0fbc0fbe00000015
0xc500210fc000000015 0xfc10fc300000015"

noncomputable def rowsONEN1 : List Nat := nats% "
0xde0fbf0fc200040001000800040002000100060009 0x62006a00a400cd00020001000600050002000100060009
0xcc00a2006c006300020001000600050002000100060009 0xa2006c006400cf00020001000600050002000100060009
0x4e0062008c00050001000800030002000100060009 0x140fc500000015 0x620fc700000015 0xfc40fc60fc800000015
0x1e0fc9004f00040001000800050002000100060009 0x8c004f00060005000800030002000100060009
0x6a0080003500030002000700030002000100060009 0x6a0034008000030002000700030002000100060009 0x6c0fcb00000015
0x8e0fcd00000015 0xfca0fcc0fce00000015 0x2a0fcf00d700040002000800060002000100060009
0x8c00d400050003000800060002000100060009 0x3a008c008100030000000800070002000100060009 0x47003d0fd000000015
0xfd10fd300000015 0x7e00040fd200060003000700050002000100060009 0x1a001000060005000500040003000100060009
0x98002c00aa002900020000000600040003000100060009 0x2a002800ac009900020000000600040003000100060009
0xac00980026002d00030001000600040003000100060009 0xaa0026002c009700020000000600040003000100060009
0x28002a009600ab00020000000600040003000100060009 0xbb00b50fd400000015 0xfd50fd700000015
0xe000960fd600030000000700040003000100060009 0xe200b4009800bf00030001000700040003000100060009 0x1c0fd900000015
0x1a0fdb00000015 0xbe0fdb00000015 0xfd80fda0fdc00000015 0xe20fdd009700040001000700040003000100060009 0x980fdf00000015
0x160fe100000015 0xfde0fe00fe200000015 0x980fe500000015 0x180fe700000015 0xfe40fe60fe800000015
0xc00fe300b300050001000700040003000100060009 0xbe0fe900b500050001000700040003000100060009 0xe300330fea00000015
0xfeb0fed00000015 0xb400c00fec00040003000700040003000100060009 0xaa00e400050003000600050003000100060009
0xcc00e400050004000600050003000100060009 0xb20040000300030001000700050003000100060009
0xd400aa00cd00050001000800060003000100060009 0xd60fef00000015 0x260ff100000015 0xfee0ff00ff200000015 0x280ff500000015
0xd60ff700000015 0xff40ff60ff800000015 0xab008f0ffa00000015 0xffb0ffd00000015 0xab00910ffe00000015 0xfff100100000015
0x2a0ff3100000040002000800060003000100060009 0x2c0ff90ffc00040002000800060003000100060009
0x3c00d600060003000800060003000100060009 0xcc000400060004000600050004000100060009 0x98100300000015 0x2100500000015
0x10021004100600000015 0x96100900000015 0x2100b00000015 0x1008100a100c00000015
0x100700b400bf00050000000700050004000100060009 0x100d00be00b500050000000700050004000100060009 0xa4100f00000015
0xc0101100000015 0x100e1010101200000015 0x10130004006a00030002000700050004000100060009
0x2a00be00040002000700050004000100060009 0x34000400bf00040003000700050004000100060009
0x3200be000500040003000700050004000100060009 0x200be003500040003000700050004000100060009
0x9600c400050001000800040003000100060009 0xe101500000015 0x2a101700000015 0x2b0011101600000015 0x1017101900000015
0x10141016101800000015 0x101900c4009100040002000800050004000100060009 0x9000c6101800040002000800050004000100060009
0x2c101b00000015 0x12101d00000015 0x101a101c101e00000015 0x101f009000c500040001000800060004000100060009
0x101f00c6008f00040001000800060004000100060009 0xcd00c5102000000015 0x1021102300000015 0xce102500000015
0xc6102700000015 0x10241026102800000015 0x1029002a00d700050001000800060004000100060009
0x2a00d4102200050001000800060004000100060009 0xd70061102a00000015 0x102b102d00000015 0xd4102f00000015 0x5e103100000015
0x102e1030103200000015 0x3c103500000015 0x90103700000015 0x10341036103800000015
0xc41039102c00060003000800060004000100060009 0x1039103300c700060003000800060004000100060009 0x98103b00000015
0x3a103d00000015 0x103a103c103e00000015 0x97003d104000000015 0x1041104300000015 0xb4104500000015 0xc4104700000015
0x10441046104800000015 0x1049103f00c100050000000800070004000100060009 0x104900be104200050000000800070004000100060009
0x60104b00000015 0x2104d00000015 0x104a104c104e00000015 0xc0104f003b00060003000700050004000100060009
0xad0005105000000015 0x1051105300000015 0xce105500000015 0xb2105700000015 0x10541056105800000015
0x10590034105200050000000700060005000100060009 0xa4105b00000015 0xd6105d00000015 0x105a105c105e00000015
0x74106100000015 0x6a106300000015 0x10601062106400000015 0x1065105f00cd00030002000800060005000100060009
0x1c001e00ba009f00010000000500040003000200060009 0x1a002000bc00a100010000000500040003000200060009 0xa0106700000015
0xe106900000015 0x10661068106a00000015 0xa0106d00000015 0x10106f00000015 0x9e106f00000015 0x106c106e107000000015
0x1c107300000015 0x1a107500000015 0x4e107500000015 0x4f001b107400000015 0x1075107700000015 0x10721074107600000015
0x1a107900000015 0x50107900000015 0x1c107b00000015 0x4e107b00000015 0x1078107a107c00000015
0x107d106b002100060005000500040003000200060009 0x10771071001f00060005000500040003000200060009
0x1e106b107600060005000500040003000200060009 0xda00ba00030002000700040003000200060009
0xde00ba00030002000800040003000200060009 0xe400a2009f00040000000600050003000200060009 0xa0107f00000015
0xce107f00000015 0x9e108100000015 0xcc108100000015 0x107e1080108200000015 0xa0108500000015 0xce108700000015
0x10841086108800000015 0x64108b00000015 0xe50065108a00000015 0xe6108d00000015 0x108b108f00000015
0x108a108c108e00000015 0x108f108900a500050001000600050003000200060009 0x108300a4108e00050001000600050003000200060009
0xe4009e00050003000600050003000200060009 0xa2109100000015 0x3e109300000015 0x10901092109400000015 0x48109700000015
0xe6109900000015 0x10961098109a00000015 0x109b1095009f00060004000600050003000200060009 0x64109d00000015
0x3e109f00000015 0x109c109e10a000000015 0x9f001710a200000015 0x10a310a500000015
0x4610a110a400050001000700050003000200060009 0x40004600040003000700050003000200060009
0x26009000040002000800060003000200060009 0x7a10a700000015 0x1e10a900000015 0x10a610a810aa00000015 0x6810ad00000015
0xd810af00000015"

noncomputable def rowsONEN2 : List Nat := nats% "
0x10ac10ae10b000000015 0x10b110ab004700020000000700050004000200060009 0x1610b300000015 0x1e10b500000015
0x10b210b410b600000015 0x6410b7004900050001000700050004000200060009 0xa410b900000015 0xd810bb00000015
0x10b810ba10bc00000015 0xdb00a310be00000015 0x10bf10c100000015 0x10bd0046002100030002000700050004000200060009
0x46001e10c000030002000700050004000200060009 0x1e00da00040002000700050004000200060009 0xde10c300000015
0xa210c500000015 0x10c210c410c600000015 0x10c7001e004f00030002000800050004000200060009 0x2010c900000015
0x91002110c800000015 0x8e10cb00000015 0x10c910cd00000015 0x10c810ca10cc00000015 0x2010cf00000015 0x9010d100000015
0x10ce10d010d200000015 0xe10d300dd00040002000800050004000200060009 0xde10d3001100040002000800050004000200060009
0x1e005000de001100050002000800050004000200060009 0x7a00da00030002000700040002000000060009
0xda00b900040002000700040002000000060009 0x8600de00030002000800040002000000060009
0xde008900030002000800040002000000060009 0xdf00ab10d400000015 0x10d510d700000015
0x96009010d600050000000800060004000200060009 0x9000c200df00040002000800040002000000060009
0x1200de10cc00040001000800060004000200060009 0x1410cd00df00040001000800060004000200060009
0xdc10cd001300040001000800060004000200060009 0xdc0090006100060003000800060004000200060009
0x5e009000df00060003000800060004000200060009 0x7410d900000015 0x1e10db00000015 0x10d810da10dc00000015 0xa410df00000015
0x1210e100000015 0x10de10e010e200000015 0x10e310dd004f00040001000800060005000200060009
0xaa00b400030000000700060003000100060009 0xe610e500000015 0xba10e700000015 0x10e410e610e800000015 0xbc10eb00000015
0xe500bd10ea00000015 0xe610ed00000015 0x10eb10ef00000015 0x10ea10ec10ee00000015 0x2810f100000015 0xa010f100000015
0x2610f300000015 0x9e10f300000015 0x10f010f210f400000015 0x2810f700000015 0x9e10f700000015 0x2610f900000015
0xa010f900000015 0x10f610f810fa00000015 0x1c10f510ee00030000000600050004000300060009
0x10f510e9001b00030000000600050004000300060009 0x10fb10ef001d00030000000600050004000300060009
0x1a00e400050004000600050004000300060009 0x1c002600e300040002000700050004000300060009
0x4000e200040003000700050004000300060009 0x1c10fd00000015 0x9010ff00000015 0x10fc10fe110000000015 0x28110300000015
0xe110500000015 0x11021104110600000015 0x11071101005900040002000800050004000300060009 0x14110900000015
0xe0110b00000015 0x1108110a110c00000015 0x1c110f00000015 0x5e111100000015 0x110e1110111200000015
0x1113110d005700040001000800070004000300060009 0x6000e200060003000700060004000300060009
0xe6007500040003000800060005000300060009 0x7600e500040003000800060005000300060009
0x16004000050001000800070005000300060009 0x86007c00030000000800070002000000060009
0x76001200040001000800070006000500060009 0xef00ed000400000002000c 0xfb00f9000800000002000c 0xff00fd000900000002000c
0x1030101000b00000002000c 0x1150113001100000002000c 0x1390137000200010002000c 0x1430141000800010002000c
0x14d014b000b00010002000c 0x151014f000c00010002000c 0x1550153000f00010002000c 0x1630161001700010002000c
0x17b0179000400020002000c 0x181017f000600020002000c 0x1850183000800020002000c 0x1890187000900020002000c
0x18d018b000b00020002000c 0x191018f000c00020002000c 0x19d019b000f00020002000c 0x1a701a5001200020002000c
0x1ab01a9001300020002000c 0x1b301b1001600020002000c 0x1d301d1002400020002000c 0x1e101df002900020002000c
0x2070205000600040002000c 0x20f020d000800040002000c 0x2130211000900040002000c 0x21b0219000b00040002000c
0x21f021d000c00040002000c 0x2270225000f00040002000c 0x22b0229001000040002000c 0x22f022d001100040002000c
0x2330231001200040002000c 0x2370235001300040002000c 0x23f023d001700040002000c 0x24f024d002400040002000c
0x2530251002500040002000c 0x2570255002600040002000c 0x25b0259002700040002000c 0x25f025d002900040002000c
0x281027f000800060002000c 0x2850283000900060002000c 0x28d028b000c00060002000c 0x2ab02a9002500060002000c
0x2cb02c9000900080002000c 0x2d102cf000b00080002000c 0x2d502d3000c00080002000c 0x2df02dd000f00080002000c
0x2e302e1001000080002000c 0x2e702e5001100080002000c 0x2eb02e9001200080002000c 0x2ef02ed001300080002000c
0x2f302f1001400080002000c 0x30d030b001f00080002000c 0x31b0319002400080002000c 0x31f031d002500080002000c
0x32b0329002900080002000c 0x3330331000b00090002000c 0x3370335000c00090002000c 0x33f033d000f00090002000c
0x3430341001000090002000c 0x3470345001100090002000c 0x34b0349001200090002000c 0x351034f001400090002000c
0x35d035b001a00090002000c 0x361035f001b00090002000c 0x3750373002400090002000c 0x3790377002500090002000c
0x3850383002900090002000c 0x39b0399000c000b0002000c 0x3a303a1000f000b0002000c 0x3ad03ab0012000b0002000c
0x3b103af0013000b0002000c 0x3b503b30014000b0002000c 0x3b903b70016000b0002000c 0x3cd03cb0024000b0002000c
0x3d503d30029000b0002000c 0x3df03dd000f000c0002000c 0x3e303e10010000c0002000c 0x3fb03f9001a000c0002000c
0x4030401001f000c0002000c 0x40d040b0024000c0002000c 0x411040f0025000c0002000c 0x41904170029000c0002000c
0x45904570024000f0002000c 0x47f047d002400100002000c 0x4ab04a9001f00120002000c 0x4af04ad002400120002000c
0x4c104bf001a00130002000c 0x4d104cf002400130002000c 0x4dd04db002900130002000c 0x4e504e3001700140002000c
0x4eb04e9001f00140002000c 0x508001a00010017 0x50c001b00010017 0x516001f00010017 0x51c0001002400020017
0x5240002002500020017 0x5280002002600020017 0x52a0005002700020017 0x52c0004002900020017 0x52e0002002a00020017
0xe800f400020001000000000004000d 0x10000e800eb00030002000000000004000d 0xf000ee011700060005000000000004000d
0xf6010000f500030002000100000004000d 0x10c0100010500040003000200000004000d"

noncomputable def rowsONEN3 : List Nat := nats% "
0x10a0114010100060003000200000004000d 0xe9006d111400000015 0x1115111700000015 0xe9006b111800000015 0x1119111b00000015
0xf5002b111c00000015 0x111d111f00000015 0xfe00ec001400090004000000000005000e 0x10d006b112000000015 0x1121112300000015
0x10d003d112400000015 0x1125112700000015 0x10d0003112800000015 0x1129112b00000015 0xee112d00000015 0x84112f00000015
0x112c112e113000000015 0x3a113300000015 0x116113500000015 0x11321134113600000015 0xf50021113800000015
0x1139113b00000015 0xe90063113c00000015 0x113d113f00000015 0xff0051114000000015 0x1141114300000015 0x118114500000015
0x62114700000015 0x11441146114800000015 0xf2114b00000015 0x534114d00000015 0x114a114c114e00000015 0x102115100000015
0x534115300000015 0x11501152115400000015 0x534115700000015 0xee115900000015 0x11561158115a00000015
0x10000fa00e8113a000b00080006000100000005000e 0x68115d00000015 0xfc115f00000015 0x115c115e116000000015
0xe8116300000015 0xa2116500000015 0x11621164116600000015 0x100116900000015 0x68116b00000015 0x102116b00000015
0x1168116a116c00000015 0x10d0067116e00000015 0x116f117100000015 0x108115500e80105000d000c000b000100000005000e
0x98117300000015 0xea117500000015 0x11721174117600000015 0x94117900000015 0xfa117b00000015 0x1178117a117c00000015
0x94117f00000015 0xfe118100000015 0x117e1180118200000015 0xec118500000015 0xed0093118400000015 0x94118700000015
0x1185118900000015 0x11841186118800000015 0xec118b00000015 0xa0118d00000015 0x118a118c118e00000015 0x1c119100000015
0x102119300000015 0x11901192119400000015 0xea119700000015 0xaa119900000015 0x11961198119a00000015 0x102119d00000015
0x28119f00000015 0x119c119e11a000000015 0x10211a300000015 0x10011a500000015 0x11a211a411a600000015
0xff00a111a800000015 0x11a911ab00000015 0x10e010200ea010d0010000f000b000200000005000e
0x112010200ea010d0011000f000b000200000005000e 0xf5009911ac00000015 0x11ad11af00000015 0x11011b100000015
0x9811b300000015 0x11b011b211b400000015 0xec11b700000015 0x1811b900000015 0x11b611b811ba00000015 0xff00b511bc00000015
0x11bd11bf00000015 0xaa11c100000015 0x11011c300000015 0x11c011c211c400000015 0xfa11c700000015 0xcc11c900000015
0x11c611c811ca00000015 0xce11cd00000015 0xfa11cf00000015 0x11cc11ce11d000000015 0x10500a511d200000015
0x11d311d500000015 0x10000fe11d111d4000c000b0009000800000005000e 0xec011e0001000400000000001a00000006000f
0xfe011c00650001000900000000001a00000006000f 0xea011e00e90001000200010001001a00000006000f
0x102011c11160001000b00010001001a00000006000f 0x100011e111a0001000b00010001001a00000006000f
0x1060120111e03e7000c00060001001b00000006000f 0x11bb012211be0001000900040000001d00000006000f
0x113101240001000400000000001e00000006000f 0x1121137012503e7001400110001001e00000006000f
0xea11a7012703e7000b00020000001f00000006000f 0x1167116d012903e7000b00010000002000000006000f
0x1149012811420001001400090001002000000006000f 0xea118f012b03e7000400020000002400000006000f
0xec0110012b03e7001000040000002400000006000f 0x119b012c00ed03e7000400020000002500000006000f
0x11c5012c00ed03e7001000040000002500000006000f 0x11a1012c010503e7000c000b0001002500000006000f
0x11cb013200ff0001000900080000002900000006000f 0x136014c00030002000000010004000d 0x154014c015100040003000200010004000d
0x2e11d700000015 0x14a11d900000015 0x11d611d811da00000015 0x151003111dc00000015 0x11dd11df00000015
0x141002d11e000000015 0x11e111e300000015 0x13b006b11e400000015 0x11e511e700000015 0x6c11e900000015 0x14611eb00000015
0x11e811ea11ec00000015 0x13a11ef00000015 0x7011f100000015 0x11ee11f011f200000015 0x15011f500000015 0x6c11f700000015
0x11f411f611f800000015 0x15c11fb00000015 0x6c11fd00000015 0x11fa11fc11fe00000015
0x14801420145000a00090008000000010005000e 0x150014400e811e2000c00090008000000010005000e
0x15a01440141001200090008000000010005000e 0x145000b120000000015 0x1201120300000015
0x15e01421202001400090008000000010005000e 0x15e0146015b001400120009000000010005000e
0x15e015c014900140013000a000000010005000e 0x13e120500000015 0x20120700000015 0x12041206120800000015
0x14c01401209000b00080006000100010005000e 0x13d00bb120a00000015 0x120b120d00000015 0x13a120f00000015 0xbc121100000015
0x120e1210121200000015 0x14c121500000015 0x28121700000015 0x12141216121800000015 0x28121b00000015 0x136121d00000015
0x121a121c121e00000015 0x14100bb122000000015 0x1221122300000015 0x14e122500000015 0xbc122700000015
0x15100bd122600000015 0x1227122900000015 0x12241226122800000015 0x15900bb122a00000015 0x122b122d00000015
0x156122f00000015 0xbc123100000015 0x122e1230123200000015 0x15f00bb123400000015 0x1235123700000015
0x141009f123800000015 0x1239123b00000015 0x13f0099123c00000015 0x123d123f00000015 0x140124100000015 0xac124300000015
0x12401242124400000015 0x14d00ab124600000015 0x1247124900000015 0x14a124b00000015 0xac124d00000015
0x124a124c124e00000015 0xce125100000015 0x140125300000015 0x12501252125400000015"

noncomputable def rowsONEN4 : List Nat := nats% "
0xa2125700000015 0x154125900000015 0x12561258125a00000015 0xe80160007103e7000100000000001700010006000f
0x11db0160015503e7000f000b0001001700010006000f 0x152016011de03e7000f000c0001001700010006000f
0x1440164113e0001000900000000001a00010006000f 0x13601640001000200010001001a00010006000f
0x14c016603e7000b00010000001f00010006000f 0x12190150016f03e7000c000b0001002500010006000f
0x1255017001470001000900080000002900010006000f 0x1420172015d0001001300080000002900010006000f
0x125b0170014d03e7000f000b0001002900010006000f 0x17e00ea013700020001000000020004000d
0x18600ea017900050001000000020004000d 0x17a0192013900050002000000020004000d 0x17a0136019500050002000000020004000d
0x19c017700040003000000020004000d 0x178019f00050003000000020004000d 0x184018e018100040002000100020004000d
0x1820180018f00040002000100020004000d 0x18e017e018300040002000100020004000d 0x186018401a500050004000100020004000d
0x1a60184018900050004000100020004000d 0x18e019c018b00040003000200020004000d 0x194018e01a700050004000200020004000d
0x196019001a900060004000200020004000d 0x198018e01ab00060004000200020004000d 0x1a6019c01a100050004000300020004000d
0x1a201a8019d00060004000300020004000d 0x188017800eb000900040001000000020005000e 0x183005b125c00000015
0x125d125f00000015 0x42126100000015 0x184126300000015 0x12601262126400000015 0x19d0043126600000015 0x1267126900000015
0x1a8126b00000015 0x1aa126d00000015 0x126a126c126e00000015 0x184127100000015 0x6a127300000015 0x183006b127200000015
0x1273127500000015 0x12701272127400000015 0x183002b127600000015 0x1277127900000015 0x183002d127a00000015
0x127b127d00000015 0x34127f00000015 0x184128100000015 0x127e1280128200000015 0x184128500000015 0x2128700000015
0x1830003128600000015 0x1287128900000015 0x12841286128800000015 0x1830005128a00000015 0x128b128d00000015
0x179006d128e00000015 0x128f129100000015 0x6a129300000015 0x179006b129200000015 0x17a129500000015 0x1293129700000015
0x12921294129600000015 0x6a129900000015 0x190129b00000015 0x1298129a129c00000015 0x19c129f00000015 0x6c12a100000015
0x129e12a012a200000015 0x1a412a500000015 0x2c12a700000015 0x12a412a612a800000015 0x19d000512aa00000015
0x12ab12ad00000015 0x1a812af00000015 0x1aa12b100000015 0x12ae12b012b200000015
0x1aa0186128c001300090008000000020005000e 0x1a801881288001300090008000000020005000e
0x1aa12890189001300090008000000020005000e 0x186128901a9001300090008000000020005000e
0x1a6018401ab001300120008000000020005000e 0x179006512b400000015 0x12b512b700000015 0x6212b900000015
0x179006312b800000015 0x17a12bb00000015 0x12b912bd00000015 0x12b812ba12bc00000015
0x1900534121f017b000c00040002000100020005000e 0xbc12bf00000015 0x13812c100000015 0x12be12c012c200000015
0x18012c500000015 0x2012c700000015 0x12c412c612c800000015 0x18e12cb00000015 0x1e12cd00000015 0x12ca12cc12ce00000015
0x12cf018212c3000c00080002000100020005000e 0x18a01360010000b0002000100020005000e 0x19d004712d000000015
0x12d112d300000015 0x1aa007c013812d20013000f0002000100020005000e 0x18612d500000015 0x53412d700000015
0x12d412d612d800000015 0x19012db00000015 0x53412dd00000015 0x12da12dc12de00000015 0x19c12e100000015 0x53412e300000015
0x12e012e212e400000015 0x19a12e700000015 0x53412e900000015 0x12e612e812ea00000015 0x19e12ed00000015 0x53412ef00000015
0x12ec12ee12f000000015 0x17f006912f200000015 0x12f312f500000015 0x18012f700000015 0x8812f900000015
0x12f612f812fa00000015 0x18412fd00000015 0x6612ff00000015 0x12fc12fe130000000015 0x1830087130200000015
0x1303130500000015 0x18e130700000015 0x88130900000015 0x13061308130a00000015 0x1a10089130c00000015 0x130d130f00000015
0x28131100000015 0x26131300000015 0x174131300000015 0x13101312131400000015
0x17813150534018f000c00040003000200020005000e 0x3e131700000015 0x17c131900000015 0x13161318131a00000015
0x1a8131b017a001300050004000200020005000e 0x17900bb131c00000015 0x131d131f00000015 0x17a132100000015 0xa0132300000015
0x13201322132400000015 0x1c132700000015 0x188132700000015 0x1a132900000015 0x186132900000015 0x13261328132a00000015
0x1c132d00000015 0x186132d00000015 0x1a132f00000015 0x188132f00000015 0x132c132e133000000015 0x184133300000015
0x28133500000015 0x13321334133600000015 0x1c133900000015 0x18e133b00000015 0x1338133a133c00000015
0x133d13370096131e000c00080004000200020005000e 0x18c133f00000015 0x28134100000015 0x133e1340134200000015
0x28134500000015 0x194134700000015 0x13441346134800000015 0x19d0029134a00000015 0x134b134d00000015
0x1a70029134e00000015 0x134f135100000015 0x19d0041135200000015 0x1353135500000015
0x1a00178001400100004000200020005000e 0x1ac135700000015 0x3e135900000015 0x13561358135a00000015 0x1a100a1135c00000015
0x135d135f00000015 0xac136100000015 0x176136300000015 0x13601362136400000015
0x12e5018e13650179000f000c0004000300020005000e 0x186136700000015 0x188136900000015 0x13661368136a00000015
0x98136f00000015 0x184137100000015 0x136e1370137200000015 0x18e137500000015 0x98137700000015 0x13741376137800000015"

noncomputable def rowsONEN5 : List Nat := nats% "
0xaa137b00000015 0x18500ab137a00000015 0xac137d00000015 0x182137d00000015 0x18300ad137c00000015 0x137d137f00000015
0x137b137f00000015 0x137a137c137e00000015 0x182138100000015 0x18300ab138000000015 0xac138300000015 0x1381138500000015
0x13801382138400000015 0xb4138700000015 0x182138900000015 0x13861388138a00000015 0x17900cd138c00000015
0x138d138f00000015 0x188139100000015 0xac139300000015 0x13901392139400000015 0xaa139700000015 0x186139700000015
0xac139900000015 0x188139900000015 0x13961398139a00000015 0x12a9018e12d901790012000c0009000400020005000e
0x1790017139c00000015 0x139d139f00000015 0x18813a100000015 0x18613a300000015 0x13a013a213a400000015 0xb413a700000015
0x18813a900000015 0x13a613a813aa00000015 0x18c13ad00000015 0xac13af00000015 0x18b00ad13ae00000015 0x13af13b100000015
0x13ac13ae13b000000015 0xaa13b300000015 0x18c13b500000015 0x13b213b413b600000015 0xac13b900000015 0x19013b900000015
0xaa13bb00000015 0x18e13bb00000015 0x13b813ba13bc00000015 0xac13bf00000015 0x18e13bf00000015 0xaa13c100000015
0x19013c100000015 0x13be13c013c200000015 0xaa13c500000015 0xac13c700000015 0x13c413c613c800000015 0x19a13cb00000015
0xac13cd00000015 0x19d00ad13cc00000015 0x13cd13cf00000015 0x13ca13cc13ce00000015 0x1a613d100000015 0xac13d300000015
0x13d013d213d400000015 0xaa13d700000015 0x1aa13d900000015 0x13d613d813da00000015
0x12f113490178018f0010000d000c000400020005000e 0x13d512eb0190017b0012000f000c000400020005000e
0x13d512eb0178018f0012000f000c000400020005000e 0x12f101900178135000120010000c000400020005000e 0x19d00b513dc00000015
0x13dd13df00000015 0x1a813e100000015 0x1aa13e300000015 0x13e013e213e400000015 0x18300a513e600000015 0x13e713e900000015
0xa213eb00000015 0x18413ed00000015 0x13ea13ec13ee00000015 0x18613f100000015 0xa413f300000015 0x13f013f213f400000015
0x18300cd13f600000015 0x13f713f900000015 0xce13fb00000015 0x18413fd00000015 0x13fa13fc13fe00000015 0xa2140100000015
0x18e140100000015 0xa4140300000015 0x190140300000015 0x14001402140400000015
0x13801b012f403e7000600010000001600020006000f 0x126501aa01b103e7001300080001001600020006000f
0x126f01b8126800010013000f0001001800020006000f 0x12bd018801bd0001000900040000001a00020006000f
0x18801ba12b60001000900040000001a00020006000f 0x18601bc12bc0001000900040000001a00020006000f
0x1177017801c10001000400000000001b00020006000f 0x136b01c001790001000900040000001b00020006000f
0x19001c0127c03e7000c00080001001b00020006000f 0x18e01be127803e7000c00080001001b00020006000f
0x139b01c2138e0001000900040000001c00020006000f 0x13a501c4139e0001000900040000001d00020006000f
0x12b301c412ac00010013000f0001001d00020006000f 0x18601c601790001000900040000001e00020006000f
0x12c9018401cb03e7000800060001001f00020006000f 0x12c901c8018303e7000800060001001f00020006000f
0x18a01ce03e7000b00020000002100020006000f 0x1aa01cc12d200010013000f0001002100020006000f
0x132501d203e7000400020000002400020006000f 0x1d2135e03e7001000020000002400020006000f
0x182132b01d303e7000900080001002400020006000f 0x133101d2018303e7000900080001002400020006000f
0x1a601d0018903e7001200090001002400020006000f 0x1a401ac01d30001001400120001002400020006000f
0x1a8135b01d30001001400130001002400020006000f 0xac017a01d703e7000400020000002500020006000f
0xac01d4017903e7000400020000002500020006000f 0x17801d600ad03e7000400020000002500020006000f
0x1a001d403e7001000020000002500020006000f 0x134301d4018f03e7000c000b0001002500020006000f
0x18a01d6019d03e7000f000b0001002500020006000f 0x18e01d6134c03e7000f000c0001002500020006000f
0x1a801da135400010013000f0001002600020006000f 0x18e01dc01830001000c00080000002700020006000f
0x13ff01e001870001000900080000002900020006000f 0x18201de01a70001001200080000002900020006000f
0x1aa01e001830001001300080000002900020006000f 0x1aa01e001a703e7001300120000002900020006000f
0x18a140501e103e7000c000b0001002900020006000f 0x18e019c01e103e7000f000c0001002900020006000f
0x19001e0019d03e7000f000c0001002900020006000f 0x2c140700000015 0x1e4140900000015 0x14061408140a00000015
0x1e3002b140c00000015 0x140d140f00000015 0x1e50099141000000015 0x1411141300000015 0x1e700cf141400000015
0x1415141700000015 0x1e8020014160001000900080000002900030006000f 0x1e2020e00ed00040001000000040004000d
0x218013a017900030002000000040004000d 0x21c013a01e300040002000000040004000d 0x1e2017a022500040003000000040004000d
0x224017801e300040003000000040004000d 0x23001e200050004000000040004000d 0x21a0206020b00030002000100040004000d
0x20e021c020700040002000100040004000d 0x20c0206021d00040002000100040004000d 0x20c0226020900040003000100040004000d
0x20c020a022500040003000100040004000d 0x230020c021100050004000100040004000d 0x2160234020f00060004000100040004000d
0x214020e023500060004000100040004000d 0x2240218021d00040003000200040004000d 0x220021a022900050003000200040004000d
0x17800ec013b000400020001000000040005000e 0x178013c00ec000400020001000000040005000e
0x20a017800ed000700020001000000040005000e 0x21d0031141800000015 0x1419141b00000015 0x2e141d00000015 0x21e141f00000015
0x141c141e142000000015 0x212142300000015 0x530142500000015 0x14221424142600000015 0x532142900000015 0x21a142b00000015
0x1428142a142c00000015 0x21e142f00000015 0x530143100000015 0x142e1430143200000015
0x20601781189000600040002000000040005000e 0x218020400ec0179000b00060002000000040005000e
0x14270178118f020d000900080002000000040005000e 0x21c115b140e000c00040003000000040005000e 0x4143500000015
0x20c143500000015 0x20e143700000015 0x14341436143800000015 0x21000ec001400090004000000040005000e 0xac143b00000015
0xaa143d00000015 0x143a143c143e00000015 0xb2144100000015 0xec144300000015 0x14401442144400000015 0x226144700000015
0x3a144900000015 0x14461448144a00000015 0x22e144d00000015 0x34144f00000015 0x144c144e145000000015
0x1451144b144500790011000f0004000000040005000e"

noncomputable def rowsONEN6 : List Nat := nats% "
0x23414390211001300090008000000040005000e 0x21214390237001300090008000000040005000e
0x2280178001000040002000100040005000e 0x20e145300000015 0x64145500000015 0x14521454145600000015 0x62145900000015
0x20c145900000015 0x20e145b00000015 0x1458145a145c00000015 0x21e145f00000015 0x1e146100000015 0x145e1460146200000015
0x20146500000015 0x21e146700000015 0x14641466146800000015 0x1463020e0178120c000c00080002000100040005000e
0x64146b00000015 0x21a146d00000015 0x146a146c146e00000015 0x21e147100000015 0x62147300000015 0x14701472147400000015
0x21d0065147600000015 0x1477147900000015 0x224147b00000015 0x62147d00000015 0x147a147c147e00000015
0x22d0063148000000015 0x1481148300000015 0x236148500000015 0x62148700000015 0x14841486148800000015 0x22a148b00000015
0x534148d00000015 0x148a148c148e00000015 0x21c021a0204013b000c000b0006000100040005000e
0x202017a01e3000500040003000200040005000e 0x538149100000015 0x20e149300000015 0x14901492149400000015 0x98149700000015
0x178149900000015 0x14961498149a00000015 0x1c149d00000015 0x212149d00000015 0x210149f00000015 0x211001b149e00000015
0x149f14a100000015 0x149c149e14a000000015 0x211001d14a200000015 0x14a314a500000015 0x20e14a700000015 0x2814a900000015
0x14a614a814aa00000015 0x1c14ad00000015 0x21c14af00000015 0x14ac14ae14b000000015
0x14b114ab149b00bb000c00080004000200040005000e 0x20f004114b200000015 0x14b314b500000015 0x1c14b700000015
0x23414b900000015 0x14b614b814ba00000015 0x218021200621296000b00090004000200040005000e
0x21a021000641290000b00090004000200040005000e 0x17900ab14bc00000015 0x14bd14bf00000015 0x17814c100000015
0xaa14c300000015 0x14c014c214c400000015 0x21a14c700000015 0x2814c900000015 0x14c614c814ca00000015 0x22214cd00000015
0x2614cf00000015 0x14cc14ce14d000000015 0x2814d300000015 0x22614d500000015 0x14d214d414d600000015 0x17a14d900000015
0xb414db00000015 0x14d814da14dc00000015 0x3e14df00000015 0x22414e100000015 0x14de14e014e200000015 0x3e14e500000015
0x22614e700000015 0x14e414e614e800000015 0xba14eb00000015 0x21814ed00000015 0x14ea14ec14ee00000015 0xba14f100000015
0x21a14f300000015 0x14f014f214f400000015 0x20e14f700000015 0xba14f900000015 0x20c14f900000015 0x14f614f814fa00000015
0xbc14fd00000015 0x20e14ff00000015 0x14fc14fe150000000015 0x21e150300000015 0xbc150500000015 0x15021504150600000015
0x21d00bb150800000015 0x1509150b00000015 0x22500bd150c00000015 0x150d150f00000015
0x14ef02060178021d000c000b0006000200040005000e 0xa0151100000015 0x20e151100000015 0x9e151300000015 0x20c151300000015
0x15101512151400000015 0xa0151700000015 0x20c151700000015 0x9e151900000015 0x20e151900000015 0x15161518151a00000015
0xa0151d00000015 0x9e151f00000015 0x210151f00000015 0x211009f151e00000015 0x151f152100000015 0x151c151e152000000015
0x21100a1152200000015 0x1523152500000015 0x9e152700000015 0x218152700000015 0x219009f152600000015 0xa0152900000015
0x21a152900000015 0x1527152b00000015 0x15261528152a00000015 0x9e152d00000015 0xa0152f00000015 0x152c152e153000000015
0x9e153300000015 0x21c153300000015 0xa0153500000015 0x15321534153600000015 0x9e153900000015 0x226153900000015
0xa0153b00000015 0x224153b00000015 0x1538153a153c00000015 0x224153f00000015 0xa0154100000015 0x153e1540154200000015
0x236154500000015 0xa0154700000015 0x23500a1154600000015 0x1547154900000015 0x15441546154800000015
0x1433020e0178150e000f000c0008000200040005000e 0x20c154b00000015 0x20e154d00000015 0x154a154c154e00000015
0x236154f0213001300090008000300040005000e 0xaa155100000015 0xac155300000015 0x15501552155400000015
0x148f14d1021c0010000d000c000400040005000e 0x232148f022300120010000d000400040005000e 0xb2155700000015
0x22a155900000015 0x15561558155a00000015 0x60155d00000015 0x226155f00000015 0x155c155e156000000015
0x2090017156200000015 0x1563156500000015 0xce156700000015 0x20e156700000015 0xcc156900000015 0x20c156900000015
0x20d00cd156800000015 0x1569156b00000015 0x15661568156a00000015 0xce156d00000015 0x20e156f00000015
0x156c156e157000000015 0x21e157300000015 0xa4157500000015 0x15721574157600000015 0x21d00a3157800000015
0x1579157b00000015 0x20f0017157c00000015 0x157d157f00000015 0x12158100000015 0x226158300000015 0x15801582158400000015
0x22c1585020e022900110010000f000800040005000e 0x226158700000015 0xce158900000015 0x15861588158a00000015
0x224158d00000015 0xce158f00000015 0x158c158e159000000015"

noncomputable def rowsONEN7 : List Nat := nats% "
0x234159300000015 0xce159500000015 0x15921594159600000015 0x21d0017159800000015 0x1599159b00000015
0x204023a118803e7000600000000001500040006000f 0x178023a0001000400020001001500040006000f
0xec11f3023f03e7000100000000001700040006000f 0x218023e021d03e7000c000b0001001700040006000f
0x1421023e022503e7000f000c0001001700040006000f 0x226023e141a03e7000f000c0001001700040006000f
0x218024211e60001000b00010001001a00040006000f 0x1297021a02430001000b00020001001a00040006000f
0x21a024012900001000b00020001001a00040006000f 0x143f007002450001000400000000001c00040006000f
0x1555024400cd0001000900040000001c00040006000f 0x12130178024703e7000200010000001f00040006000f
0x14f50246017903e7000b00020000001f00040006000f 0x2060246021d03e7000c00060001001f00040006000f
0x20c1469024703e7000c00080001001f00040006000f 0x149b024a00bb03e7000400020000002300040006000f
0x17a00a0024d03e7000400020000002400040006000f 0x178009e024f03e7000400020000002400040006000f
0x178024c00a103e7000400020000002400040006000f 0x228024e03e7001000040000002400040006000f
0x20c14a1024f03e7000900080001002400040006000f 0x20e024e14a003e7000900080001002400040006000f
0x20c024c14a403e7000900080001002400040006000f 0x14a1024c020f03e7000900080001002400040006000f
0x14bb024c14b403e7001300080001002400040006000f 0x2100232024f03e7001200090001002400040006000f
0x14c5025003e7000400020000002500040006000f 0x25014be03e7000400020000002500040006000f
0x14cb0250021d03e7000c000b0001002500040006000f 0x2180224025103e7000f000b0001002500040006000f
0x21c14d7025103e7000f000c0001002500040006000f 0x14dd025403e7000400020000002600040006000f
0x155b025703e7001000040000002600040006000f 0x22c0256022500010011000f0001002600040006000f
0x14e90236025700010013000f0001002600040006000f 0x14e30234025500010013000f0001002600040006000f
0x1561025a022d00010011000f0001002700040006000f 0x156b0210025f0001000900080000002900040006000f
0x1571025e02110001000900080000002900040006000f 0x21a025e157a03e7000c000b0001002900040006000f
0x1577025e021903e7000c000b0001002900040006000f 0x224025e021d03e7000f000c0001002900040006000f
0x13e00f300020001000000060004000d 0x282028e00050002000100060004000d 0x13e00f4000c00060001000000060005000e
0x533027f159c00000015 0x159d159f00000015 0x28c140b114f0207000c00040003000000060005000e
0x28a002c020611ae000c00060004000000060005000e 0x29215a100000015 0x2c15a300000015 0x15a015a215a400000015
0x27e053000f4027d000800070006000000060005000e 0x6e15a700000015 0x27e15a900000015 0x15a615a815aa00000015
0x285007115ac00000015 0x15ad15af00000015 0x28d007115b000000015 0x15b115b300000015 0x28a15b500000015 0x6e15b700000015
0x15b415b615b800000015 0x2015bb00000015 0x28215bd00000015 0x15ba15bc15be00000015 0x28015c100000015 0x53415c300000015
0x15c015c215c400000015 0x28415c700000015 0x53415c900000015 0x15c615c815ca00000015 0x28215cd00000015 0x53415cf00000015
0x15cc15ce15d000000015 0x28c05340204123e000c00060004000100060005000e 0x28c0534013e028f000d000c0006000100060005000e
0x28015d300000015 0x6615d500000015 0x15d215d415d600000015 0x1c15d900000015 0x28215d900000015 0x1a15db00000015
0x15d815da15dc00000015 0x27f002315de00000015 0x15df15e100000015 0x28615e300000015 0x1a15e500000015
0x15e215e415e600000015 0x29015e900000015 0x1a15eb00000015 0x15e815ea15ec00000015 0x27f004115ee00000015
0x15ef15f100000015 0x29415f300000015 0x1a15f500000015 0x15f215f415f600000015 0x9e15f900000015 0xa015fb00000015
0x15f815fa15fc00000015 0x28c15c502041412000c00080004000300060005000e 0x293009915fe00000015 0x15ff160100000015
0x28c15c5020416000012000c0008000400060005000e 0x15a515cb0204028b0012000c0009000400060005000e
0x288027c000b00080007000600060005000e 0x2830011160200000015 0x1603160500000015
0x298027e1604001400090008000600060005000e 0x28c027e0013000c0008000600060005000e 0xce160700000015 0x27e160900000015
0x16061608160a00000015 0x29500a5160c00000015 0x160d160f00000015 0x27e029a028303e7000900080001001600060006000f
0x282029e00f50001000900000000001b00060006000f 0x27e029e03e7000800060001001b00060006000f
0x28802a0013f03e7000b00010000001f00060006000f 0x28c02a003e7000c00060001001f00060006000f
0x12fb02a2013f03e7000200010000002200060006000f 0x18015fd02a503e7001000020000002400060006000f
0x15dd02a6027f03e7000900080001002400060006000f 0x15e702a615e003e7000a00080001002400060006000f
0x15ed02a6027f03e7001200080001002400060006000f 0x15f702a615f003e7001300080001002400060006000f
0x29802a602830001001400090001002400060006000f 0x160b028202af0001000900080000002900060006000f
0x27e029402af0001001300080000002900060006000f 0x2b4161100000015 0xb2161300000015 0x16101612161400000015
0x161502c615640001000900040000001d00070006000f 0x2ce0140018300030002000000080004000d
0x1e6014202d300040002000000080004000d 0x20e014002d900050002000000080004000d 0x2dc018201e700040003000000080004000d
0x260018402e500060003000000080004000d 0x20c02ea01e700050004000000080004000d 0x20e01e602eb00050004000000080004000d
0x260020e02f100060005000000080004000d 0x2b002d0027f00030002000100080004000d 0x2d6027e02c900050002000100080004000d
0x2dc02b000040003000100080004000d 0x2cc02ee00060004000100080004000d 0x2d202de02cf00040003000200080004000d
0x2d402dc02d100040003000200080004000d 0x2d202d002dd00040003000200080004000d 0x2e002ce02d700050003000200080004000d
0x2da02d002e500060003000200080004000d 0x2d802d202eb00050004000200080004000d 0x2da02ee02d300060004000200080004000d
0x2e202dc02eb00050004000300080004000d 0x2e402ee02dd00060004000300080004000d 0x2e402e202f100060005000300080004000d
0x2c8020e00fb000900040001000000080005000e 0x2d0161700000015 0x30161900000015 0x16161618161a00000015
0x2f10043161c00000015 0x161d161f00000015 0x53302ef162000000015 0x1621162300000015 0x2c9002b162400000015
0x1625162700000015 0x2c8162900000015 0x2a162b00000015 0x1628162a162c00000015 0x2d0162f00000015 0x2a163100000015
0x2ce163100000015 0x162e1630163200000015 0x2ce163500000015 0x2a163700000015 0x2d0163700000015 0x16341636163800000015
0x2d4163b00000015 0x6c163d00000015 0x163a163c163e00000015 0x2d3006b164000000015 0x1641164300000015 0x4164500000015
0x2d0164700000015 0x16441646164800000015 0x2eb002b164a00000015 0x164b164d00000015 0x2e8164f00000015 0x2c165100000015
0x164e1650165200000015 0x2d2165500000015 0x2165700000015 0x16541656165800000015 0x4165b00000015 0x2dc165d00000015
0x165a165c165e00000015"

noncomputable def rowsONEN8 : List Nat := nats% "
0x32166100000015 0x2ec166300000015 0x16601662166400000015 0x2e0166700000015 0x2e2166900000015 0x16661668166a00000015
0x4166d00000015 0x2e4166f00000015 0x2e50003166e00000015 0x166f167100000015 0x166c166e167000000015
0x2ef003d167200000015 0x1673167500000015 0x2f2167700000015 0x3c167900000015 0x16761678167a00000015
0x2f1003b167c00000015 0x167d167f00000015 0x2dc003000fa159e000f00080006000000080005000e
0x2cc02c9000a00090008000000080005000e 0x2ee02c80005001300090008000000080005000e
0x2ec02ca0003001300090008000000080005000e 0x2ee000202cb001300090008000000080005000e
0x2c8000202ed001300090008000000080005000e 0xa168100000015 0x2ca168100000015 0xc168300000015 0x2c8168300000015
0x16801682168400000015 0x2f01685001400090008000000080005000e 0x2dc007800fa16220013000f0008000000080005000e
0x145d0182014202c9000900040002000100080005000e 0x2d4168700000015 0x1e168900000015 0x16861688168a00000015
0x2d4168d00000015 0x62168f00000015 0x168c168e169000000015 0x2e2169300000015 0x2e0169500000015 0x16921694169600000015
0x4e169900000015 0x2e0169b00000015 0x1698169a169c00000015 0x2f0169d01421304001400100002000100080005000e
0x2ca169f00000015 0x53416a100000015 0x169e16a016a200000015 0x2c816a500000015 0x53416a700000015 0x16a416a616a800000015
0x2d016ab00000015 0x53416ad00000015 0x16aa16ac16ae00000015 0x2e016b100000015 0x53416b300000015 0x16b016b216b400000015
0x16af020c124502d3000c000b0004000100080005000e 0x168b014002d1000c000b0008000100080005000e 0x53902e316b600000015
0x16b716b900000015 0x1c16bb00000015 0x2ca16bd00000015 0x16ba16bc16be00000015 0x1c16c100000015 0x2d216c300000015
0x16c016c216c400000015 0x2d216c700000015 0x1a16c900000015 0x16c616c816ca00000015
0x16cb14fb13730029000c00080004000200080005000e 0x16c51501136d0027000c00080004000200080005000e 0x2eb001d16cc00000015
0x16cd16cf00000015 0x1c16d100000015 0x2ee16d300000015 0x16d016d216d400000015
0x2c81457127502cf000b00090004000200080005000e 0x2c9002716d600000015 0x16d716d900000015
0x2c81495128302df000f00090004000200080005000e 0x2d016db00000015 0x2816dd00000015 0x16da16dc16de00000015
0x2df002916e000000015 0x2dd002716e200000015 0x16e316e500000015 0x16e116e500000015 0x2dc16e700000015 0x2616e900000015
0x16e616e816ea00000015 0x2e816ed00000015 0x2616ef00000015 0x16ec16ee16f000000015 0x2df004116f200000015
0x16f316f500000015 0x3e16f700000015 0x2e416f900000015 0x16f616f816fa00000015 0x2d016fd00000015 0xbc16ff00000015
0x16fc16fe170000000015 0xba170300000015 0x2d0170500000015 0x17021704170600000015 0x2d0170900000015 0x2ce170b00000015
0x1708170a170c00000015 0x168b17010182000c000b0008000200080005000e 0x2ce170f00000015 0x2d0171100000015
0x170e1710171200000015 0x1691171302ca13f8000c000b0009000200080005000e 0x2dc02c8018416b80010000f0009000200080005000e
0x2ca171500000015 0x98171700000015 0x2c90099171600000015 0x1717171900000015 0x17141716171800000015 0x96171b00000015
0x2e8171d00000015 0x171a171c171e00000015 0x2d2002c020e1718000c00090008000400080005000e
0x171f0534020c02d30012000c0008000400080005000e 0xaa172100000015 0x2c900ab172000000015 0x2ca172300000015
0x1721172500000015 0x17201722172400000015 0x165302d216a9020d0012000c0009000400080005000e
0x2d216a9020e164c0012000c0009000400080005000e 0xb4172700000015 0x2ca172900000015 0x17261728172a00000015
0x167b02e4020e02cb001400110009000400080005000e 0x2e402c8020e167e001400110009000400080005000e 0x2e2172d00000015
0xac172f00000015 0x172c172e173000000015 0x16f116b5020c02d300120010000c000400080005000e 0xb4173300000015
0x2f2173500000015 0x17321734173600000015 0x173702ec02e4020d001400130011000400080005000e 0x53b02d3173800000015
0x1739173b00000015 0x53c173d00000015 0x2d4173f00000015 0x173c173e174000000015 0x2d2027e000c000b0008000600080005000e
0x2dd005f174200000015 0x1743174500000015 0x60174700000015 0x2de174900000015 0x17461748174a00000015 0x2ee174d00000015
0x60174f00000015 0x174c174e175000000015 0x2ef0061175200000015 0x1753175500000015
0x175102e4027e00b9001300110008000600080005000e 0x2e400b6027e1754001300110008000600080005000e
0x174102c8160b02cf000c000b0009000600080005000e 0x2d002c8160b173a000c000b0009000600080005000e 0xb8175700000015
0x2c8175900000015 0x17561758175a00000015 0x2f100b9175c00000015 0x175d175f00000015 0x2d4176100000015 0xa4176300000015
0x17601762176400000015 0x2d2176700000015 0xa4176900000015 0x17661768176a00000015 0x2dd00a5176c00000015
0x176d176f00000015 0x2dd00a3177000000015 0x1771177300000015 0x2ed00a5177400000015 0x1775177700000015
0x2ea02c8001200100009000800080005000e 0x2ec02ea00130012000c000800080005000e 0x2d0177900000015 0xce177b00000015
0x1778177a177c00000015 0x2ce177f00000015 0x2d0178100000015 0x177e1780178200000015 0xce178500000015 0x2d4178500000015
0xcc178700000015 0x2d2178700000015 0x2d300cd178600000015 0x1787178900000015 0x17841786178800000015 0xcc178b00000015
0x2de178d00000015 0x178a178c178e00000015 0xcc179100000015"

noncomputable def rowsONEN9 : List Nat := nats% "
0x2e2179300000015 0x17901792179400000015 0xcc179700000015 0x2e6179900000015 0x17961798179a00000015 0x90179d00000015
0x2d0179f00000015 0x179c179e17a000000015 0x2e617a300000015 0x7417a500000015 0x17a217a417a600000015
0x2e402e202d002dd00110010000f000b00080005000e 0x2e602dc02ce02e300110010000f000b00080005000e 0x2de17a900000015
0x9017ab00000015 0x17a817aa17ac00000015 0x2e617ad02d202e300110010000f000c00080005000e
0x117d027e02f703e7000600000000001500080006000f 0x184020c02f50001000400020001001500080006000f
0x20c02f601830001000400020001001500080006000f 0x2e002f6125e0001001000020001001500080006000f
0xf8027e02f903e7000600000000001600080006000f 0x15d702f8014103e7000600010000001600080006000f
0x2c802f803e7000900080001001600080006000f 0x15ab02fa00f903e7000600000000001700080006000f
0x2ce02fa02d303e7000c000b0001001700080006000f 0x161b02dc02fb03e7000f000b0001001700080006000f
0x20c02fe00f90001000400000000001a00080006000f 0x145d02ca02ff0001000900040000001a00080006000f
0x145702c802fd0001000900040000001a00080006000f 0x145d02fc02c90001000900040000001a00080006000f
0x127502d002ff0001000b00020001001a00080006000f 0x2ce02fe12740001000b00020001001a00080006000f
0x20c171903010001000900040000001b00080006000f 0x156b030217240001000900040000001c00080006000f
0x17250304156a0001000900040000001c00080006000f 0x1633163f030303e7000c000b0001001c00080006000f
0x16330304164203e7000c000b0001001c00080006000f 0x172b0306157e0001000900040000001d00080006000f
0x165f1665030900010013000f0001001d00080006000f 0x1671030616740001001300110001001d00080006000f
0x184030a122203e7000200010000001f00080006000f 0x1707030a018303e7000b00020000001f00080006000f
0x1301030e123a03e7000200010000002000080006000f 0x13ef170d030f03e7000b00020000002000080006000f
0x170d031013e803e7000b00020000002000080006000f 0x2ce0312018303e7000b00020000002100080006000f
0x2ce0314018303e7000b00020000002200080006000f 0x14fb0316136c03e7000400020000002300080006000f
0x1821515031b03e7000400020000002400080006000f 0x151b031a018303e7000400020000002400080006000f
0x2e0031a020d03e7001000040000002400080006000f 0x16bf031a03e7000900080001002400080006000f
0x31a16ce03e7001200080001002400080006000f 0x16d5031a004103e7001300080001002400080006000f
0x2e802f0031b0001001400120001002400080006000f 0x137f020e031f03e7000400020000002500080006000f
0x1385031e020f03e7000400020000002500080006000f 0x137f031c020d03e7000400020000002500080006000f
0x20c031e137e03e7000400020000002500080006000f 0x20e031c138403e7000400020000002500080006000f
0x18202e0031d03e7001000020000002500080006000f 0x2e2031c018303e7001000020000002500080006000f
0x20c1731031d03e7001000040000002500080006000f 0x16df031c02d303e7000c000b0001002500080006000f
0x2ce02dc031d03e7000f000b0001002500080006000f 0x2ce031e02df03e7000f000b0001002500080006000f
0x2d216eb031d03e7000f000c0001002500080006000f 0x2d2031e16e403e7000f000c0001002500080006000f
0x138b0322020f03e7000400020000002600080006000f 0x18402e2032303e7001000020000002600080006000f
0x2ec032216f400010013000f0001002600080006000f 0x16fb032202ef0001001300110001002600080006000f
0x28000b803270001000800060000002700080006000f 0x174b02e6032500010011000f0001002700080006000f
0x2e60326174400010011000f0001002700080006000f 0xcc02c8032b0001000900080000002900080006000f
0xce032a02c90001000900080000002900080006000f 0x2ee032a0001001300080000002900080006000f
0x2d01765032903e7000c000b0001002900080006000f 0x2ce176b032b03e7000c000b0001002900080006000f
0x1765032a02cf03e7000c000b0001002900080006000f 0x176b032802d103e7000c000b0001002900080006000f
0x2d0032a177203e7000f000b0001002900080006000f 0x2ce0328176e03e7000f000b0001002900080006000f
0x2d202de032b03e7000f000c0001002900080006000f 0x17a1032c02d30001000c000b0000002a00080006000f
0x17a7032c02f103e7001400110001002a00080006000f 0x2ca00fe01eb00040001000000090004000d
0x1860146033100030002000000090004000d 0x334014401e900040002000000090004000d 0x2120338014700050002000000090004000d
0x2100146033900050002000000090004000d 0x1ea0186033f00040003000000090004000d 0x33e018801eb00040003000000090004000d
0x2120340018900050003000000090004000d 0x2100188034100050003000000090004000d 0x2620188034500060003000000090004000d
0x21001ea034900050004000000090004000d 0x2620350021100060005000000090004000d 0x2b20284033100030002000100090004000d
0x332028402b500030002000100090004000d 0x2ca0282033700040002000100090004000d 0x336028402cb00040002000100090004000d
0x338028200050002000100090004000d 0x2c8033e02b300040003000100090004000d 0x34802c800050004000100090004000d
0x334033e033100040003000200090004000d 0x336033c033300040003000200090004000d 0x33c0330033500040003000200090004000d
0x33a0332034500060003000200090004000d 0x3380336034900050004000200090004000d 0x33a0336034d00060004000200090004000d
0x340034a033d00050004000300090004000d 0x344033e034d00060004000300090004000d 0x34e0340034500060005000300090004000d
0x2b2018800ff000700020001000000090005000e 0x33217af00000015 0x3017b100000015 0x17ae17b017b200000015 0x4a17b500000015
0x33c17b700000015 0x17b417b617b800000015 0x34d004b17ba00000015 0x17bb17bd00000015
0x53202c8018811aa000900080002000000090005000e 0x21000fe001400090004000000090005000e 0x2a17bf00000015 0x2c17c100000015
0x17be17c017c200000015 0x2a17c500000015 0x349002b17c400000015 0x34a17c700000015 0x17c517c900000015
0x17c417c617c800000015 0x351003d17ca00000015 0x17cb17cd00000015 0x32e02c9000a00090008000000090005000e
0x350000a02cb001400090008000000090005000e 0x35002c8000d001400090008000000090005000e 0x33217cf00000015 0xc17d100000015
0x17ce17d017d200000015 0xa17d500000015 0x331000b17d400000015 0x33217d700000015 0x17d517d900000015
0x17d417d617d800000015 0x33417db00000015 0x33617dd00000015 0x17da17dc17de00000015 0xa17e100000015 0x33c17e300000015
0x17e017e217e400000015 0xa17e700000015 0x34617e700000015 0xc17e900000015 0x34417e900000015 0x17e617e817ea00000015
0x3480351001400120009000000090005000e 0x6217ed00000015 0x21217ef00000015 0x17ec17ee17f000000015
0x17f101860145000900040002000100090005000e 0x2ca17f300000015 0x6417f500000015 0x17f217f417f600000015 0x33617f900000015
0x1e17fb00000015 0x17f817fa17fc00000015 0x2017ff00000015 0x33417ff00000015 0x1e180100000015 0x336180100000015
0x17fe1800180200000015 0x341001f180400000015 0x1805180700000015 0x4e180900000015 0x344180b00000015
0x1808180a180c00000015 0x34d004f180e00000015 0x180f181100000015 0x340181300000015 0x534181500000015
0x18121814181600000015 0x33017f111ed000b00090004000100090005000e 0x33415d101460339000d000c0006000100090005000e
0x180302c801460331000c000b0008000100090005000e 0x1c181900000015 0x1a181b00000015 0x332181b00000015
0x1818181a181c00000015 0x1c181f00000015 0x336181f00000015 0x1a182100000015 0x334182100000015 0x181e1820182200000015
0x1c182500000015 0x336182700000015 0x18241826182800000015"

noncomputable def rowsONEN10 : List Nat := nats% "
0x1c182b00000015 0x33e182d00000015 0x33f001b182c00000015 0x182d182f00000015 0x182a182c182e00000015 0x1c183100000015
0x1a183300000015 0x340183300000015 0x341001b183200000015 0x1833183500000015 0x18301832183400000015
0x341001d183600000015 0x1837183900000015 0x332183b00000015 0x28183d00000015 0x183a183c183e00000015 0x28184100000015
0x33e184300000015 0x18401842184400000015 0x348184700000015 0x26184900000015 0x18461848184a00000015
0x33f0041184c00000015 0x184d184f00000015 0x3e185100000015 0x346185300000015 0x18501852185400000015
0x350034401860211001400110004000200090005000e 0x3490041185600000015 0x1857185900000015 0x33100bd185a00000015
0x185b185d00000015 0x33100bb185e00000015 0x185f186100000015 0x331009f186200000015 0x1863186500000015
0x1e17f713f51864000b00090008000200090005000e 0x340186700000015 0xa0186900000015 0x18661868186a00000015
0x34603400186033f00110010000f000200090005000e 0x2ca186d00000015 0x6186f00000015 0x186c186e187000000015
0x34c1871001300090008000300090005000e 0x33416a901ea03490012000c0008000300090005000e 0x8187300000015 0x34e187500000015
0x18721874187600000015 0x1877034c001400130009000300090005000e 0x332187900000015 0x98187b00000015
0x1878187a187c00000015 0x33f0097187e00000015 0x187f188100000015 0x96188300000015 0x348188500000015
0x18821884188600000015 0x96188900000015 0x34a188b00000015 0x1888188a188c00000015
0x334009602121626000c00090008000400090005000e 0x188d033416a902110012000c0008000400090005000e
0x1887033616a302130012000c0008000400090005000e 0xce188f00000015 0x210189100000015 0x188e1890189200000015
0x17c90334053602110012000c0009000400090005000e 0x17c30534021003350012000c0009000400090005000e
0x3360534021017c80012000c0009000400090005000e 0x2110017189400000015 0x1895189700000015 0x33f00ab189800000015
0x1899189b00000015 0x33f00ad189c00000015 0x189d189f00000015 0x34300ab18a000000015 0x18a118a300000015
0x34100ab18a400000015 0x34300ad18a600000015 0x18a718a900000015 0x18a518a900000015 0x34d00ab18aa00000015
0x18ab18ad00000015 0xb418af00000015 0x33418b100000015 0x18ae18b018b200000015
0x184b18170210033500120010000c000400090005000e 0xb418b500000015 0x33c18b700000015 0x18b418b618b800000015
0xe02c8034f001400090008000600090005000e 0x6018bb00000015 0x33c18bd00000015 0x18ba18bc18be00000015 0x1018c100000015
0x33f001118c000000015 0x33c18c300000015 0x18c118c500000015 0x18c018c218c400000015 0x1018c700000015 0x33e18c900000015
0x18c618c818ca00000015 0x34d005f18cc00000015 0x18cd18cf00000015 0x2c900cd18d000000015 0x18d118d300000015
0xa218d500000015 0x33418d500000015 0xa418d700000015 0x33618d700000015 0x18d418d618d800000015 0xa218db00000015
0x33c18dd00000015 0x18da18dc18de00000015 0xcc18e100000015 0x34a18e300000015 0x18e018e218e400000015 0x9018e700000015
0x33218e900000015 0x18e618e818ea00000015 0x343007718ec00000015 0x18ed18ef00000015 0x34418f100000015 0x7418f300000015
0x18f018f218f400000015 0x344033e0332034100110010000f000b00090005000e 0x11830352028503e7000600000000001500090006000f
0x186035202110001000400020001001500090006000f 0x11610356014703e7000100000000001600090006000f
0x2c8035603e7000900080001001600090006000f 0xfe035815ae03e7000600000000001700090006000f
0x3320334035903e7000c000b0001001700090006000f 0x17b3033c035903e7000f000b0001001700090006000f
0x17f1035a0001000900040000001a00090006000f 0x188035a01470001000200010001001a00090006000f
0xfe03600001000900000000001b00090006000f 0x28402c8036103e7000800060001001b00090006000f
0x162d035e033703e7000c00080001001b00090006000f 0x1893036200ab0001000900040000001c00090006000f
0xb2036618960001000900040000001d00090006000f 0xfe008403690001000900000000001e00090006000f
0x344036817cc03e7001400110001001e00090006000f 0x1440330036b03e7000b00010000001f00090006000f
0x186036c186003e7000b00020000001f00090006000f 0x188036a185c03e7000b00020000001f00090006000f
0x15bf02c8036b03e7000800060001001f00090006000f 0x2c81803036b03e7000c00080001001f00090006000f
0x2ca17fd036d03e7000c00080001001f00090006000f 0x17fd036a02c903e7000c00080001001f00090006000f
0x180d036e035103e7001400110001002200090006000f 0x1823037016d803e7000c00080001002300090006000f
0x1880374152003e7000400020000002400090006000f 0x1860372152403e7000400020000002400090006000f
0x15210372018903e7000400020000002400090006000f 0x186186b037503e7001000020000002400090006000f
0x2100342037503e7001000040000002400090006000f 0x35003740001001400090001002400090006000f
0x34c037218580001001300120001002400090006000f 0x139b0210037703e7000400020000002500090006000f
0x13950376021103e7000400020000002500090006000f 0x210037818a803e7001000040000002500090006000f
0x212037618a203e7001000040000002500090006000f 0x183f0336037903e7000c000b0001002500090006000f
0x3300378033f03e7000f000b0001002500090006000f 0x18450378033703e7000f000c0001002500090006000f
0x13ab037a021103e7000400020000002600090006000f 0x344037c033d00010011000f0001002600090006000f
0x34c037c184e00010013000f0001002600090006000f 0x1855037a034d0001001300110001002600090006000f
0x175b038002850001000800060000002700090006000f 0x2ca037e03370001000c00080000002700090006000f
0x334037e02c90001000c00080000002700090006000f 0x18bf0344038100010011000f0001002700090006000f
0x344037e18ce0001001300110001002700090006000f 0x38418d20001000900080000002900090006000f
0x2ca0384034d0001001300080000002900090006000f 0x18e503840001001200090000002900090006000f
0x33018d9038503e7000c000b0001002900090006000f 0x18df0384033103e7000f000b0001002900090006000f
0x18eb033603870001000c000b0000002a00090006000f 0x34e038618ee03e7001400100001002a00090006000f
0x18f50386035103e7001400110001002a00090006000f 0x18a010202b7000300010000000b0004000d
0x21a03300103000500010000000b0004000d 0x21801020331000500010000000b0004000d 0x18a014c000300020000000b0004000d
0x1ec0398014d000400020000000b0004000d 0x21a039c014d000500020000000b0004000d 0x21a03a4018d000500030000000b0004000d
0x264021a03b3000600050000000b0004000d 0x2d003980289000400020001000b0004000d 0x2ce02880399000400020001000b0004000d
0x2d002b603a3000400030001000b0004000d 0x3aa02ce0331000500040001000b0004000d 0x39e039a03af000600040002000b0004000d
0x2ce014c01000399000c000800010000000b0005000e 0x3a7004b18f600000015 0x18f718f900000015 0x3b218fb00000015"

noncomputable def rowsONEN11 : List Nat := nats% "
0x3b418fd00000015 0x18fa18fc18fe00000015 0x2ce142d1195018b0008000400020000000b0005000e 0x6a190100000015
0x18a190100000015 0x6c190300000015 0x18c190300000015 0x19001902190400000015
0x398163901020331000c000900080000000b0005000e 0x330163301000399000c000900080000000b0005000e
0x3ae164903310013000900080000000b0005000e 0x3b202d017d80014000900080000000b0005000e
0x17d902ce03b30014000900080000000b0005000e 0x17d302d003b50014000900080000000b0005000e 0x20190700000015
0x398190700000015 0x3990021190600000015 0x1e190900000015 0x39a190900000015 0x1907190b00000015 0x19061908190a00000015
0x3a7004f190c00000015 0x190d190f00000015 0x39a053402181248000c000b00040001000b0005000e
0x5340218124f0399000c000b00040001000b0005000e 0x190b02ce014c000c000b00080001000b0005000e 0x3b0191100000015
0x88191300000015 0x19101912191400000015 0x399001d191600000015 0x1917191900000015
0x330146f1905000b000900040002000b0005000e 0xba191b00000015 0x398191d00000015 0x191a191c191e00000015 0xba192100000015
0x39a192300000015 0x19201922192400000015 0xba192700000015 0x3b2192700000015 0xbc192900000015 0x3b4192900000015
0x19261928192a00000015 0x3b203a803a70014001100100002000b0005000e 0x187d163302180399000c000900080004000b0005000e
0x3a0192d00000015 0x56192f00000015 0x192c192e193000000015 0x39a193300000015 0xa4193500000015 0x19321934193600000015
0x3a300a5193800000015 0x1939193b00000015 0x3a6193102d0039b0010000f000c0008000b0005000e
0x3a203980010000f000c000b000b0005000e 0x3a6193d00000015 0x3a70077193c00000015 0x74193f00000015 0x193d194100000015
0x193c193e194000000015 0x3ae194300000015 0x74194500000015 0x19421944194600000015 0x3b2194900000015 0x90194b00000015
0x1948194a194c00000015 0x116d03b8014d03e70001000000000016000b0006000f 0x39803ba03e7000c000b00010017000b0006000f
0x18ff03bc18f803e70014001000010019000b0006000f 0x102021803bf0001000400000000001a000b0006000f
0x18c03be014d0001000200010001001a000b0006000f 0x190503be0001000b00020001001a000b0006000f
0x163303c0039903e7000c00080001001b000b0006000f 0x21803c203310001000900040000001e000b0006000f
0x3b203c203a703e7001400100001001e000b0006000f 0x14c03c403e7000b00010000001f000b0006000f
0x2d003c4190a03e7000c00080001001f000b0006000f 0x3b403c6190e03e70014001000010022000b0006000f
0x16df03c8191803e7000c000800010023000b0006000f 0x18a152b03cd03e70004000200000024000b0006000f
0x18c03cc152a03e70004000200000024000b0006000f 0x152b03ca018d03e70004000200000024000b0006000f
0x181d03cc02cf03e70009000800010024000b0006000f 0x3b403cc033100010014000900010024000b0006000f
0x13b7021803cf03e70004000200000025000b0006000f 0x13b103ce021903e70004000200000025000b0006000f
0x21803d013b003e70004000200000025000b0006000f 0x2803ce039903e7000c000b00010025000b0006000f
0x39803d0002903e7000c000b00010025000b0006000f 0x1783033003d500010009000800000029000b0006000f
0x177d03d4033100010009000800000029000b0006000f 0x194703b203d503e70014001300000029000b0006000f
0x193703d403e7000c000b00010029000b0006000f 0x3d4193a03e7000f000b00010029000b0006000f
0x39803d600910001000c000b0000002a000b0006000f 0x194103b403d703e7001400100001002a000b0006000f
0x3b203d6194003e7001400100001002a000b0006000f 0x19002b80107000300010000000c0004000d
0x2d2010401ef000400010000000c0004000d 0x21e03340107000500010000000c0004000d 0x3340104021d000500010000000c0004000d
0x18e01500399000300020000000c0004000d 0x1ee019003dd000400030000000c0004000d 0x3e0018e021d000500030000000c0004000d
0x2ba0398028d000300020001000c0004000d 0x33603da028d000500020001000c0004000d 0x2d203de02b9000400030001000c0004000d
0x3e602d40337000500040001000c0004000d 0x3e0039803db000500030002000c0004000d
0x21c0190010601510004000200010000000c0005000e 0x18e01500104021d0004000200010000000c0005000e
0x39801900151000b000200010000000c0005000e 0x3e8165903350013000900080000000c0005000e
0x3ec17df02d50014000900080000000c0005000e 0x28c018e1229000c000600020001000c0005000e
0x15001f1000c000800030001000c0005000e 0x1f0194f00000015 0x26195100000015 0x194e1950195200000015
0x21c195312df000c000400030002000c0005000e 0x28c195500000015 0x28195700000015 0x19541956195800000015
0x9219591379150a000c000600040002000c0005000e 0x3990027195a00000015 0x195b195d00000015 0x3de195f00000015
0x26196100000015 0x195e1960196200000015 0x191f028c018e000c000b00060002000c0005000e 0x3e100a1196400000015
0x1965196700000015 0x20192502d2018f000c000b00080002000c0005000e 0x2d2028c0013000c00080006000c0005000e
0x3dc03980010000f000c000b000c0005000e 0x90196900000015 0x39a196b00000015 0x1968196a196c00000015 0x3e2196f00000015
0x74197100000015 0x196e1970197200000015 0x18e021e03f100010004000200010015000c0006000f
0x18e03ee021d00010004000200010015000c0006000f 0x33403f202d303e70009000800010016000c0006000f
0x10615b903f503e70006000000000017000c0006000f 0x10603f615b203e70006000000000017000c0006000f
0x39803f503e7000c000b00010017000c0006000f 0x39803f603e7000c000b00010017000c0006000f
0x147503f803350001000900040000001a000c0006000f 0x33603f814780001000900040000001a000c0006000f
0x11f9039803f90001000b00010001001a000c0006000f 0x129d03f803990001000b00020001001a000c0006000f
0x18b303fc159a0001000900040000001d000c0006000f 0x33403fe021d0001000900040000001e000c0006000f
0x1900400122803e7000200010000001f000c0006000f 0x19250400018f03e7000b00020000001f000c0006000f
0x28c040003e7000c00060001001f000c0006000f 0x130b0404015103e70002000100000022000c0006000f
0x13791507040703e70004000200000023000c0006000f 0x13790408150a03e70004000200000023000c0006000f
0x1901531040b03e70004000200000024000c0006000f 0x18e1537040d03e70004000200000024000c0006000f
0x1537040a019103e70004000200000024000c0006000f 0x18e040a196603e70010000200000024000c0006000f
0x3e0040c021d03e70010000400000024000c0006000f 0x2d21823040d03e70009000800010024000c0006000f
0x1829040c02d303e70009000800010024000c0006000f 0x334040a03ed00010014000900010024000c0006000f
0x336040c03eb00010014000900010024000c0006000f 0x3ea040a033700010014000900010024000c0006000f
0x13bd021c040f03e70004000200000025000c0006000f 0x13c3040e021d03e70004000200000025000c0006000f
0x190040e03e103e70010000200000025000c0006000f 0x40e195c03e7000c000b00010025000c0006000f
0x1963040e03e7000f000c00010025000c0006000f 0x17890334041900010009000800000029000c0006000f
0x3360418178800010009000800000029000c0006000f 0x2d203e8041900010013000800000029000c0006000f
0x39800a2041903e7000c000b00010029000c0006000f 0xa40418039903e7000c000b00010029000c0006000f
0x3dc041803e7000f000c00010029000c0006000f 0x196d041b0001000c000b0000002a000c0006000f
0x3e4041a03e103e7001100100001002a000c0006000f 0x197303ec041b03e7001400100001002a000c0006000f
0x33c010c0225000500010000000f0004000d 0x1f2019c000400030000000f0004000d 0x2260436019d000500030000000f0004000d
0x26602260441000600050000000f0004000d 0x26802240443000600050000000f0004000d 0x436043a000500040003000f0004000d
0x44004360439000600050003000f0004000d 0x41c02260155000d000400010000000f0005000e
0x44017e502dd0014000900080000000f0005000e 0x22412e5015201f30004000300020001000f0005000e 0x4370027197400000015
0x1975197700000015 0x438022613de0011000f00040002000f0005000e 0x3e197900000015 0x40197b00000015 0x1978197a197c00000015"

noncomputable def rowsONEN12 : List Nat := nats% "
0x2250017197e00000015 0x197f198100000015 0xaa198300000015 0x436198500000015 0x19821984198600000015
0x43700ab198800000015 0x1989198b00000015 0x44018cb02dd0014000900080006000f0005000e
0x44218c502df0014000900080006000f0005000e 0x44002de18c40014000900080006000f0005000e 0x441005f198c00000015
0x198d198f00000015 0x3dc03a20010000f000c000b000f0005000e 0x43c199100000015 0x90199300000015 0x43f0091199200000015
0x1993199500000015 0x19901992199400000015 0x1540444117003e70001000000000016000f0006000f
0x2de033c044703e70009000800010016000f0006000f 0x17b90440044500010014000900010016000f0006000f
0x147f0448033f0001000900040000001a000f0006000f 0x1540448019d0001000200010001001a000f0006000f
0x12a3044803a30001000b00020001001a000f0006000f 0x226044a18800001000900040000001b000f0006000f
0x1591044c189e0001000900040000001c000f0006000f 0x158b044e189a0001000900040000001c000f0006000f
0x18b9045219800001000900040000001d000f0006000f 0x2260454033f0001000900040000001e000f0006000f
0x19c153d045703e70004000200000024000f0006000f 0x15430456019d03e70004000200000024000f0006000f
0x2240456043703e70010000400000024000f0006000f 0x4360458022503e70010000400000024000f0006000f
0x2de182f045703e70009000800010024000f0006000f 0x2dc0456182e03e70009000800010024000f0006000f
0x33e0442045700010014000900010024000f0006000f 0x4400456033f00010014000900010024000f0006000f
0x13cf045c022703e70004000200000025000f0006000f 0x13c9045a022503e70004000200000025000f0006000f
0x226045a13ce03e70004000200000025000f0006000f 0x19c045a043703e70010000200000025000f0006000f
0x224045c198a03e70010000400000025000f0006000f 0x1987045c022703e70010000400000025000f0006000f
0x3a2045a03e7000f000b00010025000f0006000f 0x226045e13de03e70004000200000026000f0006000f
0x438046000010011000f00010026000f0006000f 0x178f0462033f00010009000800000029000f0006000f
0x2dc0462043b00010012000800000029000f0006000f 0x3dc046203e7000f000c00010029000f0006000f
0x1f602e0011100040001000000100004000d 0x22a0340011100050001000000100004000d 0x1f403e2015700040002000000100004000d
0x2199700000015 0x46e199900000015 0x19961998199a00000015 0x38a02e20341000a00090008000000100005000e
0x46c166b0341001300090008000000100005000e 0x46c046a02e1001300120008000000100005000e
0x199b046c0341001400130009000000100005000e 0x46d00bb199c00000015 0x199d199f00000015 0x467009f19a000000015
0x19a119a300000015 0x342026a022a046b001200090005000400100005000e 0x53c19a500000015 0x46819a700000015
0x19a419a619a800000015 0x46700a319aa00000015 0x19ab19ad00000015 0x19a900a4034003a500120010000b000900100005000e
0x2e00472034103e7000900080001001600100006000f 0x11b5047402290001000400000000001b00100006000f
0x1233047601a103e7000200010000001f00100006000f 0x19e0476122c03e7000200010000001f00100006000f
0x16970478180603e7000900080001002000100006000f 0x158047a130e03e7000200010000002200100006000f
0x1a0047e009f03e7001000020000002400100006000f 0xa0047e019f03e7001000020000002400100006000f
0x228047c03e7001000040000002400100006000f 0x2e01835047f03e7000900080001002400100006000f
0x2e2047e183403e7000900080001002400100006000f 0x2e0047c183803e7000900080001002400100006000f
0x1835047c02e303e7000900080001002400100006000f 0x340047c046903e7001200090001002400100006000f
0x470047e03410001001400090001002400100006000f 0x228048200ab03e7001000040000002500100006000f
0x3e00482197603e7000f000c0001002500100006000f 0x4660486043700010011000f0001002600100006000f
0x197d046c048500010013000f0001002600100006000f 0x2e0048803e10001000c00080000002700100006000f
0x17950340048d0001000900080000002900100006000f 0x3440112022d00050001000000110004000d
0x26c022e049500060005000000110004000d 0x34402bc046700050003000100110004000d 0x3a19af00000015 0x49619b100000015
0x19ae19b019b200000015 0x219b500000015 0x49419b700000015 0x19b419b619b800000015
0x38c02e60345000a00090008000000110005000e 0x49003461670001300090008000000110005000e
0x34416710491001300090008000000110005000e 0x49417eb02e5001400090008000000110005000e
0x17eb02e60497001400090008000000110005000e 0x19b904900345001400130009000000110005000e 0x4e19bb00000015
0x49019bd00000015 0x19ba19bc19be00000015 0x494034401a219a2001400100009000200110005000e
0x19b3022c0345001400110009000400110005000e 0x49419c100000015 0x53a19c300000015 0x19c019c219c400000015 0xa219c700000015
0x49019c900000015 0x19c619c819ca00000015 0x19c503a8034419ac00140010000b000900110005000e
0x4940466001400110010000900110005000e 0x49019cd00000015 0x7419cf00000015 0x19cc19ce19d000000015
0x344049814820001000900040000001a00110006000f 0x494049a004f03e7001400110001002200110006000f
0x179b034404a10001000900080000002900110006000f 0xa19d300000015 0x4a3000b19d200000015 0x4a419d500000015
0x19d319d700000015 0x19d219d419d600000015 0x46c01a8023500050003000000130004000d 0x26e01aa049100060003000000130004000d
0x26e023604b700060005000000130004000d 0x490043e00060004000300130004000d 0x4b604a200060005000400130004000d
0x2ee19d900000015 0x219db00000015 0x19d819da19dc00000015 0x34c19dd001300090008000000130005000e
0x2ec04a5001300120008000000130005000e 0x4a202ec001300120008000000130005000e 0x4b602ee19d6001400120008000000130005000e
0x19d702ec04b7001400120008000000130005000e 0x38e04b700140013000a000000130005000e 0x4b819df00000015 0x6219e100000015
0x19de19e019e200000015 0x3e19e500000015 0x2ee19e700000015 0x19e419e619e800000015 0x4b819eb00000015 0x3e19ed00000015
0x19ea19ec19ee00000015 0x4b80490046d001400110010000200130005000e 0x4a3000919f000000015 0x19f119f300000015
0x34c19f2001300120009000300130005000e 0x5e19f500000015 0x4b619f700000015 0x19f419f619f800000015
0x492046c03e8199400110010000f000c00130005000e 0x2ec04bc034d03e7000900080001001600130006000f
0x4b604bc17bc0001001400090001001600130006000f 0x148904be034d0001000900040000001a00130006000f
0x11ff04be03af0001000b00010001001a00130006000f 0x159704c218ac0001000900040000001c00130006000f
0x19e304c818100001001400090001002000130006000f 0x191504ca015d03e7000b00010000002200130006000f
0x19bf04b604cb03e7001400110001002200130006000f 0x13e504cc199e03e7001000020000002300130006000f
0x1aa154904cf03e7000400020000002400130006000f 0x1a804ce154803e7000400020000002400130006000f
0x19e904d0001b03e7001300080001002400130006000f 0x34c04ce04a303e7001200090001002400130006000f
0x19ef04d00001001400130001002400130006000f 0x13db023404d303e7000400020000002500130006000f
0x3ae043c04d303e7000f000b0001002500130006000f 0x2ee04dc0001001300080000002900130006000f
0x199504de03e90001000f000c0000002a00130006000f 0x19d104b604df03e7001400110001002a00130006000f
0x3ea029602f100040002000100140004000d 0x44002be02f100040003000100140004000d 0x42803b4049500060003000200140004000d
0x4b60440049500060004000300140004000d 0x34e04a7001400120009000000140005000e 0x4b603500003001400130009000000140005000e
0x494023801ac001400110004000200140005000e 0x19f904940296175e001300110008000600140005000e
0x4a6044002f003eb0012000f000c000800140005000e 0x4940470001400110010000900140005000e 0x495007719fa00000015
0x19fb19fd00000015 0x4b604e0161e03e7001300080001001600140006000f 0x1ae04e8123603e7000200010000001f00140006000f
0x192b04e801ad03e7000b00020000001f00140006000f 0x49604f2198e00010011000f0001002700140006000f
0x194d03ea04f90001000c000b0000002a00140006000f 0x4f819fc03e7001400110001002a00140006000f
0x42a03f004bb00060004000200150004000d 0x2f419ff00000015"

noncomputable def rowsONEN13 : List Nat := nats% "
0x21a0100000015 0x19fe1a001a0200000015 0x4ba1a030353001300090008000000150005000e
0x4ba04fa02f70001001300080000002900150006000f 0x1b202c0011b00030001000000160004000d
0x2c203b6029b00030002000100160004000d 0x11a1a0500000015 0x641a0700000015 0x1a041a061a0800000015
0x39003550001000a00090001001600160006000f 0x1a09035404fd0001000900000000001a00160006000f
0x3b80446050103e7000f000b0001002500160006000f 0x1b4016203bb00030002000000170004000d
0x23c041e016100050002000000170004000d 0x27004e2023f00060005000000170004000d 0x3f401f80163000c00030001000000170005000e
0xa1a0b00000015 0x3581a0d00000015 0x1a0a1a0c1a0e00000015 0x4e41a0f02fb001400090008000000170005000e 0x621a1100000015
0x23e1a1300000015 0x1a101a121a1400000015 0x3581a15016201b7000900040002000100170005000e 0x23e1a1700000015
0xa01a1900000015 0x1a161a181a1a00000015 0x1b61a1b050303e7000400020000002400170006000f
0x35804e405030001001400090001002400170006000f 0x1bc02c4011f000300010000001a0004000d
0x42c04c003f9000600040002001a0004000d 0x42002420165000d000400010000001a0005000e 0x2721a1d00000015 0x21a1f00000015
0x1a1c1a1e1a2000000015 0x21a2300000015 0x4e61a2500000015 0x1a221a241a2600000015
0x39202fe035b000a000900080000001a0005000e 0x1a2704be035b0014001300090000001a0005000e 0x2421a2900000015
0x641a2b00000015 0x1a281a2a1a2c00000015 0xbc1a2f00000015 0x1641a3100000015 0x1a2e1a301a3200000015
0x3f8029c1a3301bb000c000600020001001a0005000e 0x3fa1a3500000015 0x1e1a3700000015 0x1a341a361a3800000015
0x3f81a3b00000015 0x1e1a3d00000015 0x1a3a1a3c1a3e00000015 0x29d00691a4000000015 0x1a411a4300000015
0x1a3f02fc016403bf000c000b00080001001a0005000e 0x24100071a4400000015 0x1a451a4700000015
0x4be035c1a211a460013000900050004001a0005000e 0xce1a4900000015 0x2fe1a4b00000015 0x1a481a4a1a4c00000015
0x44803f81a4d035b000f000c00090008001a0005000e 0x16404fc1a4203e70006000100000016001a0006000f
0x1a2d035a05090001000900040000001a001a0006000f 0x16401ba05090001000200010001001a001a0006000f
0x1a39050a02fd03e7000c00080001001f001a0006000f 0x1200360050d0001000900000000001b001b0006000f
0x29e0300050d03e7000800060001001b001b0006000f 0x1c00474051103e70010000200000025001b0006000f 0x41a4f00000015
0x3021a5100000015 0x1a4e1a501a5200000015 0x3621a5304c30013000900080000001c0005000e 0x30500cd1a5400000015
0x1a551a5700000015 0x36205121a5600010009000800000029001c0006000f 0x308045002c7000400030001001d0004000d
0x27404ea0247000600050000001f0004000d 0x621a5900000015 0x1261a5b00000015 0x1a581a5a1a5c00000015
0x40201fa0167000c000300010000001f0005000e 0x30b00051a5e00000015 0x1a5f1a6100000015
0x394030c036b000a000900080000001f0005000e 0x4aa036a030b0012000900080000001f0005000e
0x4c6036a1a600013000900080000001f0005000e 0xa1a6300000015 0x4a81a6500000015 0x1a621a641a6600000015
0x4e81a67030b0014001200080000001f0005000e 0x4e804c4039500140013000a0000001f0005000e 0x1ca1a6900000015
0x5341a6b00000015 0x1a681a6a1a6c00000015 0x621a6f00000015 0x2461a7100000015 0x1a6e1a701a7200000015
0x36a1a73016601c90009000400020001001f0005000e 0x1661a7500000015 0x281a7700000015 0x1a741a761a7800000015
0x2461a6d1a790401000c000400020001001f0005000e 0x1681a7b00000015 0xba1a7d00000015 0x1a7a1a7c1a7e00000015
0x401001f1a8000000015 0x1a811a8300000015 0x2481a8500000015 0xa01a8700000015 0x1a841a861a8800000015 0x4761a8b00000015
0xb41a8d00000015 0x1a8a1a8c1a8e00000015 0x101a9100000015 0x36c1a9300000015 0x1a901a921a9400000015
0x4e81a95030b0014000900080006001f0005000e 0x4e8042e040203950014000e000c000a001f0005000e
0x1a5d036a050b0001000900000000001a001f0006000f 0x1a7f01c8051703e7000200010000001f001f0006000f
0x30a1a8203e7000c00080001001f001f0006000f 0x1a89051801c903e70004000200000024001f0006000f
0x2461a8f051b03e70010000400000026001f0006000f 0x430040604cd00060004000200230004000d
0x3cc016c01d300030002000000240004000d 0x24c0424016b00050002000000240004000d 0x24c016c042300050002000000240004000d
0x276024c04ef00060005000000240004000d 0x40c02a6031b00040002000100240004000d 0x40c045603cd00040003000200240004000d
0x42403ca047f00050003000200240004000d 0x422040c04ad00050004000200240004000d 0x432040a04d100060004000200240004000d
0x47e045604af00050004000300240004000d 0x5a1a9700000015 0x1d01a9900000015 0x1a961a981a9a00000015
0x40a01fc016d000c00030001000000240005000e 0x421a9d00000015 0x3181a9f00000015 0x1a9c1a9e1aa000000015
0x16d00711aa200000015 0x1aa31aa500000015 0x1d3006b1aa600000015 0x1aa71aa900000015 0x31b002b1aaa00000015
0x1aab1aad00000015 0x37402a6012a031b000900080006000000240005000e 0x6e1aaf00000015 0x2a61ab100000015
0x1aae1ab01ab200000015 0x921ab500000015 0x16c1ab700000015 0x16d00951ab600000015 0x1ab71ab900000015
0x1ab41ab61ab800000015 0x2a6024e1ab901d3000600040002000100240005000e 0x621abb00000015 0x24c1abd00000015
0x1aba1abc1abe00000015 0x2a61ac100000015 0x201ac300000015 0x1ac01ac21ac400000015 0x2a41ac700000015 0x201ac900000015
0x1ac61ac81aca00000015 0x2a41acd00000015 0x641acf00000015 0x1acc1ace1ad000000015
0x47c02a41a9b1ab8001000060002000100240005000e 0x31a1ad300000015 0x5341ad500000015 0x1ad21ad41ad600000015
0x3181ad900000015 0x5341adb00000015 0x1ad81ada1adc00000015 0x3cc1adf00000015 0x5341ae100000015 0x1ade1ae01ae200000015
0x3ca1ae500000015 0x5341ae700000015 0x1ae41ae61ae800000015 0x47e1aeb00000015 0x5341aed00000015 0x1aea1aec1aee00000015
0xac1af100000015 0x16c1af300000015 0x16d00ab1af200000015 0x1af31af500000015 0x1af01af21af400000015
0x40c1ae3024c1af4000c000b0004000100240005000e 0x40a1ae91af5024d000c000b0004000100240005000e
0x1ae9024e1af5040d000c000b0004000100240005000e 0x53d016d1af600000015 0x1af71af900000015 0x2a700691afa00000015
0x1afb1afd00000015 0x3cc03721ad11af8000b00090006000100240005000e"

noncomputable def rowsONEN14 : List Nat := nats% "
0x3ca1aff00000015 0x921b0100000015 0x1afe1b001b0200000015 0x9e1b0500000015 0x24c1b0700000015 0x1b041b061b0800000015
0x3721b0b00000015 0x1a1b0d00000015 0x1b0a1b0c1b0e00000015 0x1c1b1100000015 0x4ae1b1300000015 0x1b101b121b1400000015
0x3cc03721abf1aa8000b00090004000200240005000e 0x3cc1b1700000015 0x3cd00271b1600000015 0x281b1900000015
0x1b171b1b00000015 0x1b161b181b1a00000015 0x3ca1b1d00000015 0x281b1f00000015 0x1b1c1b1e1b2000000015 0x281b2300000015
0x4ac1b2500000015 0x1b221b241b2600000015 0x3e1b2900000015 0x4ac1b2b00000015 0x1b281b2a1b2c00000015 0x4ee1b2f00000015
0x3e1b3100000015 0x1b2e1b301b3200000015 0x4ed00411b3400000015 0x1b351b3700000015 0x53b01d31b3800000015
0x1b391b3b00000015 0x1d01b3d00000015 0x53c1b3f00000015 0x1b3c1b3e1b4000000015 0xba1b4300000015 0x3ca1b4500000015
0x1b421b441b4600000015 0xba1b4900000015 0x3cc1b4b00000015 0x1b481b4a1b4c00000015
0x1b47031a1ac501d3000b00080006000200240005000e 0x1b4d1acb01d2031b000b00080006000200240005000e
0x47e1b0302a61b3a0010000b0006000200240005000e 0x1b0302a61b41047d0010000b0006000200240005000e 0x47e1b4f00000015
0xa01b5100000015 0x1b4e1b501b5200000015 0x4ec049c047f001400110010000200240005000e 0x1fd00991b5400000015
0x1b551b5700000015 0x40a1add024e1b56000c00080004000300240005000e 0x961b5900000015 0x3721b5b00000015
0x1b581b5a1b5c00000015 0x961b5f00000015 0x4ac1b6100000015 0x1b5e1b601b6200000015
0x1b63040c1ad7024f0012000c0008000400240005000e 0xaa1b6500000015 0x47c1b6700000015 0x1b641b661b6800000015
0xaa1b6b00000015 0x47e1b6d00000015 0x1b6a1b6c1b6e00000015 0x1b271aef040a024d00120010000c000400240005000e
0x3181b7100000015 0xcc1b7300000015 0x1b701b721b7400000015 0xa21b7700000015 0x40c1b7700000015 0x40d00a31b7600000015
0xa41b7900000015 0x40a1b7900000015 0x1b771b7b00000015 0x1b761b781b7a00000015
0x16a04fe1afc03e7000600010000001600240006000f 0x1aa104ce04ff03e7001300080001001600240006000f
0x12a05041aa403e7000100000000001700240006000f 0x1ab30502012b03e7000600000000001700240006000f
0x3cc040a050503e7000c000b0001001700240006000f 0x24c1b5d050f0001000900040000001b00240006000f
0x40c050e1aac03e7000c00080001001b00240006000f 0x16c03cc051903e7000b00010000001f00240006000f
0x1d21b09051d03e7000400020000002400240006000f 0x1d21b53051d03e7001000020000002400240006000f
0x24e047c051d03e7001000040000002400240006000f 0x31a1b0f051d03e7000900080001002400240006000f
0x31a1b15051d03e7001200080001002400240006000f 0x37404ac051d03e7001200090001002400240006000f
0x1b2d04cf0001001300120001002400240006000f 0x4d01b33051d0001001400130001002400240006000f
0x4d01b360001001400130001002400240006000f 0x24e1b6f052103e7001000040000002500240006000f
0x1b690520024f03e7001000040000002500240006000f 0x1b21040a051f03e7000c000b0001002500240006000f
0x1b1b040c052103e7000c000b0001002500240006000f 0x40a05201b1a03e7000c000b0001002500240006000f
0x1b75037405230001000900080000002900240006000f 0x4ce0522031b0001001300080000002900240006000f
0x3cc1b7b052303e7000c000b0001002900240006000f 0x3ca05221b7a03e7000c000b0001002900240006000f
0x376012c025100050001000000250004000d 0x31c02aa040f00040002000100250004000d
0x1d4016e012c0251000400020001000000250005000e 0x681b7d00000015 0x12c1b7f00000015 0x1b7c1b7e1b8000000015
0x4101b8300000015 0x301b8500000015 0x1b821b841b8600000015 0x53302511b8800000015 0x1b891b8b00000015 0x12c1b8d00000015
0x1c1b8f00000015 0x1b8c1b8e1b9000000015 0x31e01d41b911b8a000800040002000000250005000e 0x6a1b9300000015
0x1d41b9500000015 0x1b921b941b9600000015 0x3ce1b97012c0251000b00040002000000250005000e 0x981b9900000015
0x12c1b9b00000015 0x1b981b9a1b9c00000015 0x981b9f00000015 0x12e1ba100000015 0x1b9e1ba01ba200000015
0x31c02aa1ba30251000800060004000000250005000e 0x31e1ba500000015 0x2a1ba700000015 0x1ba41ba61ba800000015
0x1ba902501b9d040f000c00080004000000250005000e 0xb21bab00000015 0x12e1bad00000015 0x1baa1bac1bae00000015
0x781bb100000015 0x2521bb300000015 0x1bb01bb21bb400000015 0x45a1bb700000015 0x21bb900000015 0x1bb61bb81bba00000015
0x4d300351bbc00000015 0x1bbd1bbf00000015 0x2ab00711bc000000015 0x1bc11bc300000015 0x16f00bb1bc400000015
0x1bc51bc700000015 0x2a81bc900000015 0x201bcb00000015 0x1bc81bca1bcc00000015 0x4101bcf00000015 0x1e1bd100000015
0x1bce1bd01bd200000015 0x1bd3031e01d41bc6000c00080002000100250005000e 0x2aa1bd500000015 0x5341bd700000015
0x1bd41bd61bd800000015 0x16e1bdb00000015 0x961bdd00000015 0x1bda1bdc1bde00000015
0x1bd902501bdf040f000c00060004000100250005000e 0x41003ce02aa016f000c000b0006000100250005000e 0x1c1be100000015
0x3761be300000015 0x1be01be21be400000015 0x377001d1be600000015 0x1be71be900000015 0x1d61beb00000015 0xaa1bed00000015
0x1bea1bec1bee00000015 0x281bf100000015 0x45c1bf300000015 0x1bf01bf21bf400000015 0x3cf00bd1bf600000015
0x1bf71bf900000015 0x31c1bcd01d61bf8000b00080006000200250005000e 0x4801be5031c0251001000090008000400250005000e
0x4821bfb00000015 0xac1bfd00000015 0x1bfa1bfc1bfe00000015 0xce1c0100000015 0x31c1c0300000015 0x1c001c021c0400000015
0xce1c0700000015 0x31e1c0900000015 0x1c061c081c0a00000015 0xa21c0d00000015 0x45a1c0f00000015 0x1c0c1c0e1c1000000015
0x1c1103761c0503cf000f000b0009000800250005000e 0x4d2045a031c040f0013000f000c000800250005000e
0x1b810500016f03e7000100000000001600250006000f 0x12e05061bc203e7000600000000001700250006000f
0x1b87045a050703e7000f000c0001001700250006000f 0x1ba90510040f03e7000c00080001001b00250006000f
0x1baf1bb505150001000400000000001d00250006000f 0x1bbb05141bbe00010013000f0001001d00250006000f
0x31c051e1be803e7000900080001002400250006000f"

noncomputable def rowsONEN15 : List Nat := nats% "
0x1bef0250052503e7000400020000002500250006000f 0x2501bff052503e7001000040000002500250006000f
0x3ce045a052503e7000f000b0001002500250006000f 0x40e1bf5052503e7000f000c0001002500250006000f
0x1c0b037805270001000900080000002900250006000f 0x41c1300000015 0x3201c1500000015 0x1c121c141c1600000015
0x37a1c1704d5001300090008000000260005000e 0x4b0032004d5001300120008000000260005000e 0x41300211c1800000015
0x1c191c1b00000015 0x3e1c1d00000015 0x45e1c1f00000015 0x1c1c1c1e1c2000000015
0x484037a025604b1001200100009000400260005000e 0xce1c2300000015 0x3221c2500000015 0x1c221c241c2600000015
0x46004121c27037b000f000c0009000800260005000e 0x322051a1c1a03e7000c00080001001f00260006000f
0x1d80484052903e7001000020000002600260006000f 0x460049e052900010011000f0001002600260006000f
0x1c2104d4052900010013000f0001002600260006000f 0x1fe0324013100040001000000270004000d
0x278025804f300060005000000270004000d 0x3241c2900000015 0x2a1c2b00000015 0x1c281c2a1c2c00000015
0x396037e0327000a00090008000000270005000e 0x3801c2d01300415000c00090008000000270005000e
0x4d6032604b3001300120008000000270005000e 0x4f004b2037f001400120009000000270005000e
0x4f204d8039700140013000a000000270005000e 0x3240414052b0001000c00080000002700270006000f
0x3280132020100040001000000290004000d 0x25e0132038500050001000000290004000d 0x1e0017003d500030002000000290004000d
0x25c0426017100050002000000290004000d 0x25c01e0048b00050003000000290004000d 0x48c01e0025f00050003000000290004000d
0x27a025c04f700060005000000290004000d 0x328041802ad00040002000100290004000d 0x41802ae032b00040002000100290004000d
0x426048a03d500050003000200290004000d 0x43404da041900060004000200290004000d 0x4a0046204dd00060004000300290004000d
0x4a0048a04f700060005000300290004000d 0x1341c2f00000015 0x641c3100000015 0x1c2e1c301c3200000015 0x1321c3500000015
0x941c3700000015 0x1c341c361c3800000015 0x6a1c3b00000015 0x1e01c3d00000015 0x1c3a1c3c1c3e00000015
0x3d41c3f1c330385000b00090002000000290005000e 0x3281c4100000015 0x2a1c4300000015 0x1c401c421c4400000015
0x382032a013202af000900080006000000290005000e 0x32a02ac01320385000900080006000000290005000e 0x3821c4700000015
0x5341c4900000015 0x1c461c481c4a00000015 0x3d21c4d00000015 0x5341c4f00000015 0x1c4c1c4e1c5000000015
0x17300ad1c5200000015 0x1c531c5500000015 0x4161c51025e1c54000c000b0004000100290005000e
0x41802ae017003d5000c000b0006000100290005000e 0x25c1c5700000015 0xa01c5900000015 0x1c561c581c5a00000015
0x3821c5d00000015 0x981c5f00000015 0x1c5c1c5e1c6000000015 0x1c611c45025e0419000c00090008000400290005000e
0xce1c6300000015 0x25e1c6500000015 0x1c621c641c6600000015 0x3821c6900000015 0xac1c6b00000015 0x1c681c6a1c6c00000015
0x4b41c4b025e04270012000d0009000400290005000e 0x4f4048a025e0385001400100009000400290005000e 0x48b00ad1c6e00000015
0x1c6f1c7100000015 0x3281c7300000015 0xcc1c7500000015 0x1c721c741c7600000015 0x4dc1c7900000015 0x741c7b00000015
0x1c781c7a1c7c00000015 0x1c3902ae04fb03e7000600000000001500290006000f 0x1c671c6d05130001000900040000001c00290006000f
0x1c5b052201e103e7000400020000002400290006000f 0x25e05261c7003e7001000040000002500290006000f
0x1c770384052d0001000900080000002900290006000f 0x4dc04b503e7001300120000002900290006000f
0x1c7d04f6052d03e7001400130000002900290006000f 0x4180462052d03e7000f000c0001002900290006000f 0x3881c7f00000015
0xc1c8100000015 0x1c7e1c801c8200000015 0x1c83032c04f90014000900080000002a0005000e 0xce1c8500000015 0x32c1c8700000015
0x1c841c861c8800000015 0xa21c8b00000015 0x4641c8d00000015 0x1c8a1c8c1c8e00000015
0x1c8f03881c8903d9000f000b00090008002a0005000e 0x464041a1c890387000f000c00090008002a0005000e 0x48e1c9100000015
0x741c9300000015 0x1c901c921c9400000015 0x3d80464052f0001000f000b0000002a002a0006000f
0x1c9504f8052f03e7001400100001002a002a0006000f 0x21100f71c9600000015 0x1c971c9900000015 0x2081c9b00000015
0xfc1c9d00000015 0x1c9a1c9c1c9e00000015 0x1c9f05441c980001000900070004000000010006001f 0x21101791ca000000015
0x1ca11ca300000015 0x186053e1ca20001000400020009000400010006001f 0x33f01791ca400000015 0x1ca51ca700000015
0x2261ca900000015 0x1881cab00000015 0x1ca81caa1cac00000015 0x1cad05401ca60001000f00020009000400010006001f
0x2b302111cae00000015 0x1caf1cb100000015 0x20805441cb00001000900070009000400010006001f 0x33c1cb300000015
0x20c1cb500000015 0x1cb21cb41cb600000015 0x2cb02251cb800000015 0x1cb91cbb00000015
0x1cb705481cba0001000f00080009000400010006001f 0x2121cbd00000015 0x3341cbf00000015 0x1cbc1cbe1cc000000015
0x1cc1054a021d0001000c00090009000400010006001f 0x21a1cc300000015 0x33c1cc500000015 0x1cc21cc41cc600000015
0x33102251cc800000015 0x1cc91ccb00000015 0x1cc7054e1cca0001000f000b0009000400010006001f 0x34d02251ccc00000015
0x1ccd1ccf00000015 0x2361cd100000015 0x33c1cd300000015 0x1cd01cd21cd400000015
0x1cd505521cce00010013000f0009000400010006001f 0x542053f0005000300000002000100050022
0x54c05450005000300010009000100050022 0x5460549000400030001000f000100050022 0x5500553000600040003000f000100050022
0x5430d370010000000020001000000050024 0xd380341054301860188001303e700010010000500020001000200080024
0x54b0d3b000c000000090001000000050024 0xd3c03fd054b03660364003a03e703e7000c000700090001000200080024
0x5510d3f00110000000f0001000000050024 0x2ce1cd700000015 0x2d01cd900000015 0x1cd61cd81cda00000015 0x18b00eb1cdc00000015
0x1cdd1cdf00000015 0x10005541cde03e700020000000b000200020006001f 0x2ce1ce100000015 0x2d01ce300000015
0x1ce01ce21ce400000015 0x1841ce700000015 0x1001ce900000015 0x1ce61ce81cea00000015
0x1ceb1ce5055703e700080000000b000200020006001f 0x18b01831cec00000015 0x1ced1cef00000015
0x2ce055a1cee03e700080002000b000200020006001f 0x2d01cf100000015 0x2ce1cf300000015 0x1cf01cf21cf400000015
0x1cf5055c018303e7000b0008000b000200020006001f 0x55d0d41000b000000080002000000050024
0xd420555055b05560558000100010002000000080002000100070024
0xd4403bf055d02fc02fe003503e703e7000b000100080002000200080024
0xd46055d02d002ce0016000103e7000b000600080002000200080024 0x20e1cf700000015 0x20c1cf900000015 0x1cf61cf81cfa00000015
0x1cfb055e018303e7000800040004000200030006001f 0x2241cfd00000015 0x2261cff00000015"

noncomputable def rowsONEN16 : List Nat := nats% "
0x1cfc1cfe1d0000000015 0x1d010560019d03e7000f00040004000200030006001f 0x20e1d0300000015 0x20c1d0500000015
0x1d021d041d0600000015 0x2261d0900000015 0x2241d0b00000015 0x1d081d0a1d0c00000015
0x1d0d1d070563000f0008000400040000000300060021 0x55f0d490004000000080003000000050024
0xd4a0561055f0564056203e700010004000f00080003000100070024 0xd4c055f020c020e000903e703e70004000100080003000200080024
0xd4e0251055f031e031c004a000103e70004000600080003000200080024 0x2841d0f00000015 0x1841d1100000015
0x1d0e1d101d1200000015 0x2d502c91d1400000015 0x1d151d1700000015 0x2d01d1900000015 0x2ce1d1b00000015
0x1d181d1a1d1c00000015 0x2ee1d1f00000015 0x2ec1d2100000015 0x1d1e1d201d2200000015 0x27f01891d2400000015
0x1d251d2700000015 0x1d1305681d260001000600020009000800050006001f 0x2ca1d2900000015 0x1861d2b00000015
0x1d281d2a1d2c00000015 0x1d2d0184056d0001000900020009000800050006001f 0x1d2d056a01830001000900020009000800050006001f
0x34d01831d2e00000015 0x1d2f1d3100000015 0x2ee1d3300000015 0x2ec1d3500000015 0x1d321d341d3600000015
0x1d37056e1d300001001300020009000800050006001f 0x2c901e71d3800000015 0x1d391d3b00000015
0x1e805701d3a0001000800030009000800050006001f 0x2eb01eb1d3c00000015 0x1d3d1d3f00000015 0x2c802ca1d4000000015
0x1d41057a0001000900080009000800050006001f 0x33605801d160001000c00080009000800050006001f 0x2e21d4300000015
0x2e01d4500000015 0x1d421d441d4600000015 0x1d47058203410001001000080009000800050006001f 0x34102c91d4800000015
0x1d491d4b00000015 0x2e0058a1d4a0001001000090009000800050006001f 0x33102d31d4c00000015 0x1d4d1d4f00000015
0x33102eb1d5000000015 0x1d511d5300000015 0x38f02d31d5400000015 0x1d551d5700000015
0x1d2305921d5600010013000c000a000800050006001f 0x2ca1d5900000015 0x2c81d5b00000015 0x1d581d5a1d5c00000015
0x2ca1d5f00000015 0x3ac1d6100000015 0x1d5e1d601d6200000015 0x1aa1d6500000015 0x1a81d6700000015 0x1d641d661d6800000015
0x2ec02ee1d6a00000015 0x1d6b05860001001300080013000800050006001f 0x2ee1d6d00000015 0x4b61d6f00000015
0x1d6c1d6e1d7000000015 0x1d5d05701d3e0001000800030012000900050006001f 0x1d63057e1d520001000b00080012000900050006001f
0x2841d7300000015 0x4b81d7500000015 0x1d721d741d7600000015 0x34d02991d7800000015 0x1d791d7b00000015
0x1d7705761d7a03e7001300060014000900050006001f 0x2b41d7d00000015 0x4b61d7f00000015 0x1d7c1d7e1d8000000015
0x34d02bf1d8200000015 0x1d831d8500000015 0x1d8105781d8403e7001300070014000900050006001f
0x1d71058602f103e7001300080014001300050006001f 0x4b604b81d8600000015 0x1d01d8900000015 0x5741d8b00000015
0x1d881d8a1d8c00000015 0x2a41d8f00000015 0x56c1d9100000015 0x1d8e1d901d9200000015 0x56903731d9400000015
0x1d951d9700000015 0x1d931d8d1d960049000000090006000200030001000500080021 0x56605710004000100000008000500050022
0x57205810004000200010008000500050022 0x584057b0005000400010008000500050022 0x57c05870006000400010008000500050022
0x58805750005000200010009000500050022 0x58c057b0005000400010009000500050022 0x58e057d000600040001000a000500050022
0x5900593000600040002000c000500050022 0x5940591000600040002000e000500050022 0x5710d510003000000080005000000050024
0xd520349058502ca02c80012000100010012000100080005000200080024 0x5750d550006000000090005000000050024
0xd5602eb058d02c802ca0011000100010012000400090005000200080024 0x5830d590008000000100005000000050024
0xd5a031b0583047c047e0049000103e70008000300100005000200080024
0xd5c058302e002e2001103e703e70008000400100005000200080024 0x58f0d5f000a000000130005000000050024
0xd6002cd058f02ec02ee001103e703e7000a000400130005000200080024
0xd6202f1058704b804b60028000103e70008000800130005000200080024 0x2d3014d1d9800000015 0x1d991d9b00000015
0x1cdb05961d9a000100080001000c000b00060006001f 0x1d1d05981d4e000100090008000c000b00060006001f 0x2d01d9d00000015
0x2ce1d9f00000015 0x1d9c1d9e1da000000015 0x1da1059a02d30001000b0008000c000b00060006001f 0x44103a71da200000015
0x1da31da500000015 0x3b41da700000015 0x3b21da900000015 0x1da61da81daa00000015 0x59c05990005000400010008000600050022
0x59b0d65000b000000080006000000050024 0xd66059b02ce02d0001703e703e7000b000200080006000200080024 0x2ef01a31dac00000015
0x1dad1daf00000015 0x1d69059e1dae03e7000800020013001100070006001f 0x59f0d690008000000020007000000050024
0xd6a02ef059f01aa01a8002603e703e70008000500020007000200080024 0x3b21db100000015 0x3b41db300000015
0x1db01db21db400000015 0x3a702f11db600000015 0x1db71db900000015 0x1db505a01db80001000b00080014001000080006001f
0x42903a71dba00000015 0x1dbb1dbd00000015 0x3b21dbf00000015 0x3b41dc100000015 0x1dbe1dc01dc200000015
0x1dc305a21dbc0001000e000b0014001000080006001f 0x1dab05a41da40001000f000b0014001000080006001f 0x3b21dc500000015
0x3b41dc700000015 0x1dc41dc61dc800000015 0x1dc905a803a700010014000b0014001000080006001f
0x5a605a3000600030002000b000800050022 0x5a10d6d00080000000b0008000000050024
0xd6e05a903b203b4002903e703e700140005000b0008000200080024 0x53f1dcb00000015 0xeb1dcd00000015 0x1bd1dcf00000015
0x1791dd100000015 0x1c11dd300000015 0x18601881dd400000015 0x1dd50d391dd600000015 0x1dd71dd900000015 0x1c31ddb00000015
0x1c51ddd00000015 0x1c71ddf00000015 0x2fc02fe1de000000015 0x20c020e1de200000015 0x36403661de400000015
0x1de50d3d1de600000015 0x5451de900000015 0x54b1deb00000015 0x54d1ded00000015 0xff1def00000015 0x35b1df100000015
0x2111df300000015 0x35f1df500000015 0x1de71dfb00000015 0x3671dfb00000015 0x3691dfd00000015
0xd701122000b0000002f0003002c 0xd72010d00020000002f0003002c 0xd74010d00010000002f0003002c
0xd76010d00080000002f0003002c 0xd78112a00130000002f0003002c 0xd7a112600110000002f0003002c 0x5411dff00000015
0x5471e0100000015 0x54f1e0300000015 0x5511e0500000015 0x10d1e0700000015 0x4491e0900000015 0x2251e0d00000015
0x44b1e0f00000015 0x33f1e1100000015 0x44f1e1300000015"

noncomputable def rowsONEN17 : List Nat := nats% "
0x4531e1500000015 0x4551e1700000015 0x1e0b1e09000200000001000f000100050025 0xd711e021e1800000015 0x1e191e1b00000015
0xd731dfe1e1c00000015 0x1e1d1e1f00000015 0xd751e021e2000000015 0x1e211e2300000015 0xd751dfe1e2400000015
0x1e251e2700000015 0xd771e001e2800000015 0x1e291e2b00000015 0xd791e041e2c00000015 0x1e2d1e2f00000015
0xd7b1e041e3000000015 0x1e311e3300000015 0x55605581e3400000015 0x1e350d431e3600000015 0x1de10d451e3800000015
0x2ce02d01e3a00000015 0x1e3b0d471e3c00000015 0x1e371e3f00000015 0x5591e3f00000015 0x1411e4100000015 0x1e391e4300000015
0x2fd1e4300000015 0x1831e4500000015 0x30b1e4700000015 0x3111e4900000015 0x1e3d1e4b00000015 0x3131e4d00000015
0x3151e4f00000015 0x1a801aa1e5000000015 0x3b203b41e5200000015 0x56205641e5400000015 0x1e550d4b1e5600000015
0x1de30d4d1e5800000015 0x31c031e1e5a00000015 0x1e5b0d4f1e5c00000015 0x2e002e21e5e00000015 0x1e571e6100000015
0x5651e6100000015 0x2f71e6300000015 0x1e591e6500000015 0x1831e6700000015 0x3171e6900000015 0x31b1e6b00000015
0x1e5d1e6d00000015 0x3231e6f00000015 0x2e31e7100000015 0x47c047e1e7200000015 0x5671e7500000015 0x5711e7700000015
0x5731e7900000015 0x57f1e7b00000015 0x5811e7d00000015 0x2f91e7f00000015 0xd531d411e8000000015 0x1e811e8300000015
0x2c91e8300000015 0x31b1e8900000015 0x3291e8b00000015 0x2ef1e8d00000015 0x2f11e8f00000015 0xd571d411e9000000015
0x56b1e9300000015 0x5751e9500000015 0x5891e9700000015 0x3571e9900000015 0x3731e9f00000015 0x1e911ea100000015
0x2c91ea100000015 0x3851ea300000015 0x34d1ea500000015 0x3511ea700000015 0x1e730d5b1ea800000015 0x1e5f0d5d1eaa00000015
0x58b1ead00000015 0x4731eaf00000015 0x3411eb100000015 0x4791eb300000015 0x1ea91eb500000015 0x1eab1eb700000015
0x48d1eb900000015 0x46d1ebb00000015 0x4711ebd00000015 0x56f1ebf00000015 0x5931ec100000015 0x5951ec300000015
0x4bd1ec500000015 0x34d1ec700000015 0x4d11ecd00000015 0xd611d6b1ece00000015 0x1ecf1ed100000015 0x4dd1ed300000015
0xd631d871ed400000015 0x4b71ed700000015 0x3b00d80160e000b000600b30003002c 0xd821776000b000800b30003002c
0xd8400a50013000b00b30003002c 0x19cb0d8603af0011000b00b30003002c 0x5771ed900000015 0x5791edb00000015 0x5871edd00000015
0x58f1edf00000015 0x4bd1ee100000015 0x34d1ee300000015 0x4c91ee500000015 0x4d11ee700000015 0x2ed1ee900000015
0x4dd1eeb00000015 0x1ed51eed00000015 0xd811ed81eee00000015 0x1eef1ef100000015 0xd831edc1ef200000015 0x1ef31ef500000015
0xd851edc1ef600000015 0x1ef71ef900000015 0xd851ede1efa00000015 0x1efb1efd00000015 0xd871eda1efe00000015
0x1eff1f0100000015 0xd871ede1f0200000015 0x1f031f0500000015 0x1e3b0d671f0600000015 0x5971f0900000015 0x5991f0b00000015
0x59d1f0d00000015 0x2fb1f0f00000015 0x1f071f1500000015 0x31d1f1700000015 0x2d31f1900000015 0x3291f1b00000015
0x2dd1f1d00000015 0x32d1f1f00000015 0x59f1f2100000015 0x1b91f2300000015 0x1c51f2500000015 0x1cd1f2700000015
0x1db1f2900000015 0x1dd1f2b00000015 0x1e510d6b1f2c00000015 0x1f2d1f2f00000015 0x19d1f3100000015 0x1a31f3300000015
0x5a11f3500000015 0x5a31f3700000015 0x5a51f3900000015 0x5a71f3b00000015 0x3bd1f3d00000015 0x3c31f3f00000015
0x3c71f4100000015 0x3a71f4300000015 0x1e530d6f1f4800000015 0x1f491f4b00000015 0x3d71f4d00000015 0x3a91f4f00000015
0xff068f0005000200030001000000050010 0x10306910003000100050002000000050010 0x690068e0d8b00000011
0x10106930005000200030000000000050010 0x11106930005000200030000000000050010 0xe906950003000000050002000000050010
0xed06950003000000050002000000050010 0x69406920d8d00000011 0xd8c05ab0085007900710003000c000000030012
0xf506970006000200030001000000050010 0x11306990003000100060002000000050010 0xf5069b0005000200030001000000050010
0x10f069d0003000100050002000000050010 0xf5069f0005000200060001000000050010 0x11906a10006000100050002000000050010
0xf706a30005000300060001000000050010 0x11906a50006000100050003000000050010 0x11306a70005000300060002000000050010
0x10906a90006000200050003000000050010 0x6a806a606a406a206a0069e069c069a069806960d8f00000011
0x10106ab0006000200030000000000050010 0xf106ad0003000000060002000000050010 0x11306ad0003000000060002000000050010
0x10106af0005000200030000000000050010 0xe906b10003000000050002000000050010 0xed06b10003000000050002000000050010
0x10b06b30005000200060000000000050010 0x11706b30005000200060000000000050010 0xe906b50006000000050002000000050010
0xed06b50006000000050002000000050010 0x11306b70005000300060000000000050010 0x11706b70005000300060000000000050010
0xeb06b90006000000050003000000050010 0xed06b90006000000050003000000050010 0x11306bb0005000300060002000000050010
0x11706bb0005000300060002000000050010 0x10106bd0006000200050003000000050010
0x6bc06ba06b806b606b406b206b006ae06ac06aa0d9100000011 0xd9005ad00840082007900710103010c000000030012
0xd8a05ad00840082007900710103000f000000030012 0xd8e05ab0083007900710003010f000000030012
0xd9005ab0083007900710003010c000000030012"

noncomputable def rowsONEN18 : List Nat := nats% "
0x14506bf0003000100050000000100050010 0x13706c10005000000030001000100050010 0x6c006be0d9300000011
0xd9205af0089007d00690005000a000100030012 0x14506c30006000100050000000100050010 0x15f06c50005000000060001000100050010
0x14506c70003000100050000000100050010 0x13706c90005000000030001000100050010 0x14906cb0003000100060000000100050010
0x13706cd0006000000030001000100050010 0x15f06cf0003000500060000000100050010 0x13706d10006000000030005000100050010
0x15f06d30003000500060001000100050010 0x14506d50006000100030005000100050010
0x6d406d206d006ce06cc06ca06c806c606c406c20d9500000011 0xd9405b300880086007d00690105010a000100030012
0x15506d70004000200030001000100050010 0x13f06d90003000100040002000100050010 0x14d06d90003000100040002000100050010
0x6d806d60d9700000011 0x14106db0003000100040000000100050010 0x13706dd0004000000030001000100050010
0x6dc06da0d9900000011 0xd9405af0087007d00690005010a000100030012 0xd9805b10087007c007a0067008501aa000100030012
0xd9605af0087007b0067000501af000100030012 0xd9805af0087007b0067000501aa000100030012
0x18b06df0005000200030001000200050010 0x1a106df0005000200030001000200050010 0x17f06e10003000100050002000200050010
0x18706e10003000100050002000200050010 0x6e006de0d9b00000011 0xd9a05b500a100bd000c000f000200030012
0x18106e30005000200010000000200050010 0x18906e30005000200010000000200050010 0x17906e50001000000050002000200050010
0x6e406e20d9d00000011 0xd9c05b500a100bd000c0003000200030012 0x19106e70003000400020001000200050010
0x18306e90002000100030004000200050010 0x18b06e90002000100030004000200050010 0x19106eb0005000400020001000200050010
0x18306ed0002000100050004000200050010 0x18706ed0002000100050004000200050010 0x19d06ef0005000400030001000200050010
0x1a106ef0005000400030001000200050010 0x18306f10003000100050004000200050010 0x18706f10003000100050004000200050010
0x18b06f30005000200030001000200050010 0x1a106f30005000200030001000200050010 0x17f06f50003000100050002000200050010
0x18706f50003000100050002000200050010 0x18b06f70005000200030004000200050010 0x1a106f70005000200030004000200050010
0x19106f90003000400050002000200050010 0x6f806f606f406f206f006ee06ec06ea06e806e60d9f00000011
0x18306fb0001000200040000000200050010 0xeb06fd0004000000010002000200050010 0x1a706ff0005000200040000000200050010
0x17907010004000000050002000200050010 0x18907030005000200010000000200050010 0x17907050001000000050002000200050010
0x18907070005000400010000000200050010 0x17907090001000000050004000200050010 0x189070b0005000400010002000200050010
0x183070d0001000200050004000200050010 0x70c070a0708070607040702070006fe06fc06fa0da100000011
0xda005b700a100bc00ba001c0013000200030012 0xd9a05b700a100bc00ba001c000f000200030012
0xd9e05b500a100bb000c001f000200030012 0xda005b500a100bb000c0013000200030012 0x181070f0004000200010000000200050010
0x17507110001000000040002000200050010 0x18107130006000200010000000200050010 0x13707150001000000060002000200050010
0x18107170005000200010000000200050010 0x13707190001000000050002000200050010 0x18f071b0006000200040000000200050010
0x137071d0004000000060002000200050010 0x18f071f0005000200040000000200050010 0x13707210004000000050002000200050010
0x1ad07230005000200060000000200050010 0x13707250006000000050002000200050010 0x18307270006000100040000000200050010
0xeb07290004000000060001000200050010 0x1a7072b0005000100040000000200050010 0xeb072d0004000000050001000200050010
0x1ad072f0005000100060000000200050010 0xeb07310006000000050001000200050010 0x1ad07330005000400060000000200050010
0x17507350006000000050004000200050010 0x18307370006000100040002000200050010 0x18107390004000200060001000200050010
0x1a7073b0005000100040002000200050010 0x181073d0004000200050001000200050010 0x1ad073f0005000100060002000200050010
0x18107410006000200050001000200050010 0x1ad07430005000400060002000200050010 0x18f07450006000200050004000200050010
0x1ad07470005000400060001000200050010 0x18307490006000100050004000200050010
0x7480746074407420740073e073c073a07380736073407320730072e072c072a07280726072407220720071e071c071a07180716071407120710070e0da300000011
0xda205b900a0009e00bd002c0023000200030012 0x139074b0006000200040000000200050010 0x18f074b0006000200040000000200050010
0x1ab074b0006000200040000000200050010 0x137074d0004000000060002000200050010 0x191074d0004000000060002000200050010
0x17d074d0004000000060002000200050010 0x1a9074d0004000000060002000200050010 0x139074f0005000200040000000200050010
0x18f074f0005000200040000000200050010 0x1a7074f0005000200040000000200050010 0x13707510004000000050002000200050010
0x19107510004000000050002000200050010 0x17907510004000000050002000200050010 0x13907530005000200060000000200050010
0x17b07530005000200060000000200050010 0x19707530005000200060000000200050010 0x1ad07530005000200060000000200050010
0x13707550006000000050002000200050010 0x19907550006000000050002000200050010 0x17907550006000000050002000200050010
0x17b07570005000400060000000200050010 0x1a907570005000400060000000200050010 0x1ad07570005000400060000000200050010
0x17507590006000000050004000200050010 0x1ab07590006000000050004000200050010 0x17907590006000000050004000200050010
0x195075b0005000400060002000200050010 0x1a9075b0005000400060002000200050010 0x1ad075b0005000400060002000200050010
0x18f075d0006000200050004000200050010 0x1ab075d0006000200050004000200050010 0x193075d0006000200050004000200050010
0x75c075a07580756075407520750074e074c074a0da500000011 0xda405b900a0009e00bb002c0033000200030012
0xd9e05b900a0009e00bb002c001f000200030012 0xda205b5009f00bd000c0023000200030012
0xda405b7009f00bc00ba001c0033000200030012 0xda405b5009f00bb000c0033000200030012 0x207075f0005000200030001000400050010
0x219075f0005000200030001000400050010 0x21b07610003000100050002000400050010 0x21107610003000100050002000400050010
0x22907610003000100050002000400050010 0x760075e0da700000011 0xda605bb00b500ad0099000a000f000400030012
0x20507630003000100020000000400050010 0x21b07630003000100020000000400050010 0xed07650002000000030001000400050010
0x17907650002000000030001000400050010 0x76407620da900000011 0xda805bb00b500ad0099000a0005000400030012
0x20f07670003000400020001000400050010 0x21d07690002000100030004000400050010 0x21907690002000100030004000400050010
0x20f076b0005000400020001000400050010 0x211076d0002000100050004000400050010 0x221076d0002000100050004000400050010
0x20f076f0005000400030001000400050010 0x21107710003000100050004000400050010 0x22907710003000100050004000400050010
0x20707730005000200030001000400050010 0x21907730005000200030001000400050010 0x21107750003000100050002000400050010
0x22907750003000100050002000400050010 0x21d07770005000200030004000400050010 0x21907770005000200030004000400050010
0x23107790003000400050002000400050010 0x22907790003000400050002000400050010
0x7780776077407720770076e076c076a076807660dab00000011 0x21d077b0002000100040000000400050010
0x13b077d0004000000020001000400050010 0x225077f0003000100040000000400050010 0x17907810004000000030001000400050010
0x21b07830003000100020000000400050010 0x17907850002000000030001000400050010 0x21b07870003000400020000000400050010
0x21d07890002000000030004000400050010 0x21b078b0003000400020001000400050010 0x21d078d0002000100030004000400050010
0x78c078a07880786078407820780077e077c077a0dad00000011 0xdac05bd00b500ad00980096001a0015000400030012
0xda605bd00b500ad00980096001a000f000400030012 0xdaa05bb00b500ad0097000a001f000400030012
0xdac05bb00b500ad0097000a0015000400030012 0x205078f0004000100020000000400050010 0x21d07910002000000040001000400050010
0x20507930003000100020000000400050010 0xed07950002000000030001000400050010 0x20d07970003000100040000000400050010
0xed07990004000000030001000400050010 0x21d079b0003000200040000000400050010 0x13b079d0004000000030002000400050010
0x21d079f0003000200040001000400050010 0x20507a10004000100030002000400050010
0x7a0079e079c079a07980796079407920790078e0daf00000011 0xdae05bf00b500ac00aa0099004a0045000400030012
0xda605bf00b500ac00aa0099004a000f000400030012"

noncomputable def rowsONEN19 : List Nat := nats% "
0x20f07a30005000400030001000400050010 0x21307a30005000400030001000400050010 0x22707a30005000400030001000400050010
0x21107a50003000100050004000400050010 0x22907a50003000100050004000400050010 0x7a407a20db100000011
0x20d07a70003000100040000000400050010 0x22507a70003000100040000000400050010 0xed07a90004000000030001000400050010
0x17907a90004000000030001000400050010 0x7a807a60db300000011 0xdb205c100b500ac00aa00980096005a0055000400030012
0xda605c100b500ac00aa00980096005a000f000400030012 0xdaa05bf00b500ac00aa0097004a001f000400030012
0xdae05bb00b500ab0099000a0045000400030012 0xdb205bd00b500ab00980096001a0055000400030012
0xdb005bb00b500ab0097000a005f000400030012 0xdb205bb00b500ab0097000a0055000400030012
0x20507ab0004000100020000000400050010 0x21d07ad0002000000040001000400050010 0x20507af0006000100020000000400050010
0xed07b10002000000060001000400050010 0x20507b30003000100020000000400050010 0xed07b50002000000030001000400050010
0x20d07b70006000100040000000400050010 0xed07b90004000000060001000400050010 0x20d07bb0003000100040000000400050010
0xed07bd0004000000030001000400050010 0x22d07bf0003000100060000000400050010 0xed07c10006000000030001000400050010
0x21d07c30006000200040000000400050010 0x13b07c50004000000060002000400050010 0x21d07c70003000200040000000400050010
0x13b07c90004000000030002000400050010 0x22d07cb0003000200060000000400050010 0x13b07cd0006000000030002000400050010
0x22d07cf0003000400060000000400050010 0x1e307d10006000000030004000400050010 0x21d07d30006000200040001000400050010
0x20507d50004000100060002000400050010 0x21d07d70003000200040001000400050010 0x20507d90004000100030002000400050010
0x22d07db0003000200060001000400050010 0x20507dd0006000100030002000400050010 0x20b07df0003000400060001000400050010
0x20d07e10006000100030004000400050010 0x22d07e30003000400060002000400050010 0x21d07e50006000200030004000400050010
0x7e407e207e007de07dc07da07d807d607d407d207d007ce07cc07ca07c807c607c407c207c007be07bc07ba07b807b607b407b207b007ae07ac07aa0db500000011
0x20b07e70003000400060001000400050010 0x23707e90006000100030004000400050010 0x20f07eb0005000400060001000400050010
0x21307eb0005000400060001000400050010 0x23707ed0006000100050004000400050010 0x20f07ef0005000400030001000400050010
0x21307ef0005000400030001000400050010 0x22907f10003000100050004000400050010 0x21707f30005000600030001000400050010
0x21307f30005000600030001000400050010 0x22907f50003000100050006000400050010 0x23707f70005000600030004000400050010
0x22907f90003000400050006000400050010 0x7f807f607f407f207f007ee07ec07ea07e807e60db700000011
0x20d07fb0006000100040000000400050010 0xed07fd0004000000060001000400050010 0x20307fd0004000000060001000400050010
0x23507fd0004000000060001000400050010 0x20d07ff0003000100040000000400050010 0xed08010004000000030001000400050010
0x17908010004000000030001000400050010 0x21508030003000100060000000400050010 0x22d08030003000100060000000400050010
0xed08050006000000030001000400050010 0x17908050006000000030001000400050010 0x23508070003000400060000000400050010
0x22d08070003000400060000000400050010 0x1e308090006000000030004000400050010 0x17908090006000000030004000400050010
0x235080b0003000400060001000400050010 0x22d080b0003000400060001000400050010 0x20d080d0006000100030004000400050010
0x80c080a0808080608040802080007fe07fc07fa0db900000011 0xdb405c300b400b200ab0099008a00c5000400030012
0xdb805c500b400b200ab00980096009a00d5000400030012 0xdb205c700b400b200ab00980096009a0055000400030012
0xdb805c300b400b200ab0097008a00d5000400030012 0xdb005c300b400b200ab0097008a005f000400030012
0xdb405bb00b300ab0099000a00c5000400030012 0xdb805bd00b300ab00980096001a00d5000400030012
0xdb605bb00b300ab0097000a00df000400030012 0xdb805bb00b300ab0097000a00d5000400030012
0x27f080f0006000100040000000600050010 0x29508110004000000060001000600050010 0x27f08130005000100040000000600050010
0x29108150004000000050001000600050010 0x28708170005000100060000000600050010 0x29908190006000000050001000600050010
0x295081b0005000400060000000600050010 0x299081d0006000000050004000600050010 0x295081f0005000400060001000600050010
0x29908210006000100050004000600050010 0x820081e081c081a08180816081408120810080e0dbb00000011
0xdba05c900c300b9009500110022000600030012 0x2d308230006000200040000000800050010 0x2ef08230006000200040000000800050010
0x14108250004000000060002000800050010 0x26108250004000000060002000800050010 0x2ed08250004000000060002000800050010
0x2d308270005000200040000000800050010 0x2eb08270005000200040000000800050010 0x14108290004000000050002000800050010
0x20d08290004000000050002000800050010 0x2db082b0005000200060000000800050010 0x2f1082b0005000200060000000800050010
0x141082d0006000000050002000800050010 0x20d082d0006000000050002000800050010 0x2ed082f0005000400060000000800050010
0x2f1082f0005000400060000000800050010 0x1e708310006000000050004000800050010 0x20d08310006000000050004000800050010
0x2ed08330005000400060002000800050010 0x2f108330005000400060002000800050010 0x2d308350006000200050004000800050010
0x2ef08350006000200050004000800050010 0x83408320830082e082c082a08280826082408220dbd00000011
0xdbc05cb0015001d002100300033000800030012 0x14308370005000200010000000800050010 0x20f08370005000200010000000800050010
0x2cb08370005000200010000000800050010 0x27f08390001000000050002000800050010 0x2c908390001000000050002000800050010
0x83808360dbf00000011 0xdbe05cb0015001d002100300003000800030012 0x2d1083b0004000300020000000800050010
0x2d3083d0002000000040003000800050010 0x2d1083f0006000300020000000800050010 0x18308410002000000060003000800050010
0x2d108430005000300020000000800050010 0x18308450002000000050003000800050010 0x2dd08470006000300040000000800050010
0x18308490004000000060003000800050010 0x2dd084b0005000300040000000800050010 0x183084d0004000000050003000800050010
0x2f1084f0005000300060000000800050010 0x18308510006000000050003000800050010 0x2d308530006000200040000000800050010
0x14108550004000000060002000800050010 0x2d308570005000200040000000800050010 0x14108590004000000050002000800050010
0x2f1085b0005000200060000000800050010 0x141085d0006000000050002000800050010 0x2f1085f0005000400060000000800050010
0x1e708610006000000050004000800050010 0x2d308630006000200040003000800050010 0x2d108650004000300060002000800050010
0x2d308670005000200040003000800050010 0x2d108690004000300050002000800050010 0x2f1086b0005000200060003000800050010
0x2d1086d0006000300050002000800050010 0x2f1086f0005000400060003000800050010 0x2dd08710006000300050004000800050010
0x2f108730005000400060002000800050010 0x2d308750006000200050004000800050010
0x87408720870086e086c086a08680866086408620860085e085c085a08580856085408520850084e084c084a08480846084408420840083e083c083a0dc100000011
0xdbc05cd0015001d0020001e00340033000800030012 0x27f08770001000300020000000800050010
0x18308790002000000010003000800050010 0x20f087b0005000300020000000800050010 0x2d9087b0005000300020000000800050010
0x183087d0002000000050003000800050010 0x20f087f0005000300010000000800050010 0x2cb087f0005000300010000000800050010
0x18308810001000000050003000800050010 0x20f08830005000200010000000800050010 0x2cb08830005000200010000000800050010
0x27f08850001000000050002000800050010 0x2e308870005000200010003000800050010 0x27f08890001000300050002000800050010
0x8880886088408820880087e087c087a087808760dc300000011 0xdc205cd0015001d0020001e00340007000800030012
0xdc005cb0015001d001f00300037000800030012 0xdc205cb0015001d001f00300007000800030012
0xdbc05cf0015001c001a002100380033000800030012 0x2d1088b0006000300050002000800050010
0x2e1088b0006000300050002000800050010 0x2db088d0005000200060003000800050010 0x2f1088d0005000200060003000800050010
0x2d1088f0004000300050002000800050010 0x2e1088f0004000300050002000800050010 0x2d308910005000200040003000800050010
0x2eb08910005000200040003000800050010 0x2d108930004000300060002000800050010 0x2e508930004000300060002000800050010
0x2d308950006000200040003000800050010 0x2ef08950006000200040003000800050010 0x2f108970004000500060002000800050010
0x2ed08970004000500060002000800050010 0x2d308990006000200040005000800050010 0x2ef08990006000200040005000800050010
0x2f1089b0004000500060003000800050010"

noncomputable def rowsONEN20 : List Nat := nats% "
0x2ed089b0004000500060003000800050010 0x2dd089d0006000300040005000800050010
0x89c089a08980896089408920890088e088c088a0dc500000011 0xdbc05d10015001c001a0020001e003c0033000800030012
0x2cb089f0005000200030001000800050010 0x2cf089f0005000200030001000800050010 0x2e3089f0005000200030001000800050010
0x27f08a10003000100050002000800050010 0x2c908a10003000100050002000800050010 0x8a0089e0dc700000011
0xdc605d10015001c001a0020001e003c000f000800030012 0xdc005cf0015001c001a001f00380037000800030012
0xdc605cd0015001b0020001e0034000f000800030012 0xdc405cb0015001b001f0030003f000800030012
0xdc605cb0015001b001f0030000f000800030012 0x2d308a30006000200040000000800050010 0x14108a50004000000060002000800050010
0x26108a50004000000060002000800050010 0x2d308a70003000200040000000800050010 0x14108a90004000000030002000800050010
0x18308a90004000000030002000800050010 0x18508ab0003000200060000000800050010 0x2db08ab0003000200060000000800050010
0x2e508ab0003000200060000000800050010 0x14108ad0006000000030002000800050010 0x18308ad0006000000030002000800050010
0x18508af0003000400060000000800050010 0x2ed08af0003000400060000000800050010 0x2e508af0003000400060000000800050010
0x1e708b10006000000030004000800050010 0x2d108b30003000400060002000800050010 0x2ed08b30003000400060002000800050010
0x2e508b30003000400060002000800050010 0x2d308b50006000200030004000800050010
0x8b408b208b008ae08ac08aa08a808a608a408a20dc900000011 0x2d108b70004000300060002000800050010
0x2e508b70004000300060002000800050010 0x2ed08b70004000300060002000800050010 0x2d308b90006000200040003000800050010
0x2ef08b90006000200040003000800050010 0x8b808b60dcb00000011 0x2cf08bb0006000200030001000800050010
0x2cd08bd0003000100060002000800050010 0x2e508bd0003000100060002000800050010 0x2cf08bf0004000200030001000800050010
0x8c10003000100040002000800050010 0x2db08c30004000200060001000800050010 0x8c50006000100040002000800050010
0x2e508c70004000300060001000800050010 0x2ed08c70004000300060001000800050010 0x8c90006000100040003000800050010
0x2e508cb0004000300060002000800050010 0x2ed08cb0004000300060002000800050010 0x2d308cd0006000200040003000800050010
0x8cc08ca08c808c608c408c208c008be08bc08ba0dcd00000011 0x2cf08cf0006000200030001000800050010
0x2e708cf0006000200030001000800050010 0x27f08d10003000100060002000800050010 0x2cd08d10003000100060002000800050010
0x2cf08d30005000200030001000800050010 0x2e308d30005000200030001000800050010 0x27f08d50003000100050002000800050010
0x2c908d50003000100050002000800050010 0x2cb08d70005000200060001000800050010 0x2f108d70005000200060001000800050010
0x27f08d90006000100050002000800050010 0x2c908d90006000100050002000800050010 0x2cb08db0005000300060001000800050010
0x2f108db0005000300060001000800050010 0x2b108dd0006000100050003000800050010 0x2c908dd0006000100050003000800050010
0x2d908df0005000300060002000800050010 0x2f108df0005000300060002000800050010 0x2cf08e10006000200050003000800050010
0x2e708e10006000200050003000800050010 0x8e008de08dc08da08d808d608d408d208d008ce0dcf00000011
0xdce05d900140012001b0020001e0134010f000800030012 0xdc605d700140012001b0020001e0134000f000800030012
0xdcc05d300140012001b001f0130012f000800030012 0xdce05d500140012001b001f0130010f000800030012
0xdc405d500140012001b001f0130003f000800030012 0xdc805cb0013001b00210030013b000800030012
0xdc805cd0013001b0020001e0034013b000800030012 0xdce05cd0013001b0020001e0034010f000800030012
0xdca05cb0013001b001f0030013f000800030012 0xdce05cb0013001b001f0030010f000800030012
0x14708e30006000200040000000900050010 0x33508e30006000200040000000900050010 0x34d08e50004000000060002000900050010
0x14708e70005000200040000000900050010 0x33508e70005000200040000000900050010 0x21108e90004000000050002000900050010
0x34908e90004000000050002000900050010 0x14708eb0005000200060000000900050010 0x33b08eb0005000200060000000900050010
0x21108ed0006000000050002000900050010 0x35108ed0006000000050002000900050010 0x34d08ef0005000400060000000900050010
0x21108f10006000000050004000900050010 0x35108f10006000000050004000900050010 0x34d08f30005000400060002000900050010
0x33508f50006000200050004000900050010 0x33908f50006000200050004000900050010 0x35108f50006000200050004000900050010
0x8f408f208f008ee08ec08ea08e808e608e408e20dd100000011 0xdd005db001900cf006500220033000900030012
0xff08f70002000100040000000900050010 0x2c908f70002000100040000000900050010 0x2cb08f90004000000020001000900050010
0x14508f90004000000020001000900050010 0x33708f90004000000020001000900050010 0x8f808f60dd300000011
0xdd205db001900cf006500220011000900030012 0x18908fb0004000300020000000900050010 0x33108fd0002000000040003000900050010
0x18908ff0006000300020000000900050010 0x33109010002000000060003000900050010 0x18909030005000300020000000900050010
0x33109050002000000050003000900050010 0x18909070006000300040000000900050010 0x34d09090004000000060003000900050010
0x189090b0005000300040000000900050010 0x349090d0004000000050003000900050010 0x189090f0005000300060000000900050010
0x35109110006000000050003000900050010 0x14709130006000200040000000900050010 0x34d09150004000000060002000900050010
0x14709170005000200040000000900050010 0x34909190004000000050002000900050010 0x147091b0005000200060000000900050010
0x351091d0006000000050002000900050010 0x34d091f0005000400060000000900050010 0x35109210006000000050004000900050010
0x33109230006000200040003000900050010 0x34d09250004000300060002000900050010 0x33109270005000200040003000900050010
0x34109290004000300050002000900050010 0x331092b0005000200060003000900050010 0x341092d0006000300050002000900050010
0x34d092f0005000400060003000900050010 0x34109310006000300050004000900050010 0x34d09330005000400060002000900050010
0x35109350006000200050004000900050010
0x93409320930092e092c092a09280926092409220920091e091c091a09180916091409120910090e090c090a0908090609040902090008fe08fc08fa0dd500000011
0xdd005df001900cf0064006200260033000900030012 0xff09370002000100040000000900050010
0x2c909370002000100040000000900050010 0x33709390004000000020001000900050010 0xff093b0003000100040000000900050010
0x2c9093b0003000100040000000900050010 0x187093d0004000000030001000900050010 0xff093f0003000100020000000900050010
0x283093f0003000100020000000900050010 0x18709410002000000030001000900050010 0x33709430003000400020000000900050010
0x18709450002000000030004000900050010 0x33709470003000400020001000900050010 0x2c909490002000100030004000900050010
0x33109490002000100030004000900050010 0x9480946094409420940093e093c093a093809360dd700000011
0xdd605df001900cf0064006200260015000900030012 0xdd405db001900cf006300220037000900030012
0xdd605db001900cf006300220015000900030012 0x147094b0004000200030000000900050010 0x33d094d0003000000040002000900050010
0x147094f0006000200030000000900050010 0x34509510003000000060002000900050010 0x14709530005000200030000000900050010
0x34109550003000000050002000900050010 0x14709570006000200040000000900050010 0x34d09590004000000060002000900050010
0x147095b0005000200040000000900050010 0x349095d0004000000050002000900050010 0x147095f0005000200060000000900050010
0x35109610006000000050002000900050010 0x33d09630006000300040000000900050010 0x34d09650004000000060003000900050010
0x33d09670005000300040000000900050010 0x34909690004000000050003000900050010 0x345096b0005000300060000000900050010
0x351096d0006000000050003000900050010 0x34d096f0005000400060000000900050010 0x35109710006000000050004000900050010
0x33d09730006000300040002000900050010 0x34d09750004000200060003000900050010 0x33d09770005000300040002000900050010
0x34909790004000200050003000900050010 0x345097b0005000300060002000900050010 0x339097d0006000200050003000900050010
0x34d097f0005000400060002000900050010 0x33909810006000200050004000900050010 0x34d09830005000400060003000900050010
0x34109850006000300050004000900050010
0x98409820980097e097c097a09780976097409720970096e096c096a09680966096409620960095e095c095a09580956095409520950094e094c094a0dd900000011
0xdd005e1001900ce00cc006500620033000900030012 0x18909870006000300040000000900050010
0x33d09870006000300040000000900050010 0x26309890004000000060003000900050010 0x34d09890004000000060003000900050010
0x189098b0005000300040000000900050010"

noncomputable def rowsONEN21 : List Nat := nats% "
0x33d098b0005000300040000000900050010 0x211098d0004000000050003000900050010 0x349098d0004000000050003000900050010
0x189098f0005000300060000000900050010 0x345098f0005000300060000000900050010 0x21109910006000000050003000900050010
0x35109910006000000050003000900050010 0x34d09930005000400060000000900050010 0x34f09930005000400060000000900050010
0x21109950006000000050004000900050010 0x35109950006000000050004000900050010 0x34d09970005000400060003000900050010
0x34f09970005000400060003000900050010 0x34109990006000300050004000900050010
0x9980996099409920990098e098c098a098809860ddb00000011 0xff099b0003000100040000000900050010
0x2c9099b0003000100040000000900050010 0x187099d0004000000030001000900050010 0x33f099d0004000000030001000900050010
0x99c099a0ddd00000011 0xddc05e3001900ce00cc0064006200660055000900030012
0xdd005e3001900ce00cc0064006200660033000900030012 0xdd805db001900cd006500220073000900030012
0xdda05dd001900cd0064006200260077000900030012 0xddc05df001900cd0064006200260055000900030012
0xdda05db001900cd006300220077000900030012 0xddc05db001900cd006300220055000900030012
0x147099f0006000200030000000900050010 0x331099f0006000200030000000900050010 0x33309a10003000000060002000900050010
0x34509a10003000000060002000900050010 0x14709a30005000200030000000900050010 0x33109a30005000200030000000900050010
0x34109a50003000000050002000900050010 0x14709a70005000200060000000900050010 0x33b09a70005000200060000000900050010
0x21109a90006000000050002000900050010 0x35109a90006000000050002000900050010 0x18909ab0005000300060000000900050010
0x34509ab0005000300060000000900050010 0x21109ad0006000000050003000900050010 0x35109ad0006000000050003000900050010
0x33309af0005000300060002000900050010 0x34509af0005000300060002000900050010 0x33909b10006000200050003000900050010
0x35109b10006000200050003000900050010 0x9b009ae09ac09aa09a809a609a409a209a0099e0ddf00000011
0x18909b30005000300060000000900050010 0x34509b30005000300060000000900050010 0x21109b50006000000050003000900050010
0x35109b50006000000050003000900050010 0x9b409b20de100000011 0x9b70006000100050000000900050010
0x26309b90005000000060001000900050010 0x9bb0003000100050000000900050010 0x18709bd0005000000030001000900050010
0x34509bf0003000100060000000900050010 0x18709c10006000000030001000900050010 0x34509c30003000500060000000900050010
0x18709c50006000000030005000900050010 0x34509c70003000500060001000900050010 0x9c90006000100030005000900050010
0x9c809c609c409c209c009be09bc09ba09b809b60de300000011 0xff09cb0006000100040000000900050010
0x2c909cb0006000100040000000900050010 0x34d09cd0004000000060001000900050010 0xff09cf0003000100040000000900050010
0x2c909cf0003000100040000000900050010 0x18709d10004000000030001000900050010 0x33f09d10004000000030001000900050010
0xff09d30003000100060000000900050010 0x32f09d30003000100060000000900050010 0x18709d50006000000030001000900050010
0x34709d50006000000030001000900050010 0x34d09d70003000400060000000900050010 0x18709d90006000000030004000900050010
0x34709d90006000000030004000900050010 0x34d09db0003000400060001000900050010 0x2c909dd0006000100030004000900050010
0x2b309dd0006000100030004000900050010 0x9dc09da09d809d609d409d209d009ce09cc09ca0de500000011
0xdde05e50018001600cd006500a200f3000900030012 0xdde05eb0018001600cd0064006200a600f3000900030012
0xde405ed0018001600cd0064006200a600d5000900030012 0xddc05eb0018001600cd0064006200a60055000900030012
0xde005e50018001600cd006300a200f7000900030012 0xde205e70018001600cd006300a200f5000900030012
0xde405e90018001600cd006300a200d5000900030012 0xdda05e90018001600cd006300a20077000900030012
0xddc05e50018001600cd006300a20055000900030012 0xdde05db001700cd0065002200f3000900030012
0xde005dd001700cd00640062002600f7000900030012 0xdde05df001700cd00640062002600f3000900030012
0xde405df001700cd00640062002600d5000900030012 0xde005db001700cd0063002200f7000900030012
0xde405db001700cd0063002200d5000900030012 0x10309df0003000100040000000b00050010 0x2cf09df0003000100040000000b00050010
0x18b09e10004000000030001000b00050010 0x3a309e10004000000030001000b00050010 0x9e009de0de700000011
0xde605ef00a5006d00440055000b00030012 0x14d09e30002000100040000000b00050010 0x39909e30002000100040000000b00050010
0x10109e50004000000020001000b00050010 0x2d109e50004000000020001000b00050010 0x9e409e20de900000011
0xde805ef00a5006d00440011000b00030012 0xde605f100a5006c006a00460055000b00030012 0x14d09e70001000200040000000b00050010
0x39909e70001000200040000000b00050010 0x2d109e90004000000010002000b00050010 0x14d09eb0005000200040000000b00050010
0x39909eb0005000200040000000b00050010 0x3ab09ed0004000000050002000b00050010 0x14d09ef0005000200010000000b00050010
0x28909ef0005000200010000000b00050010 0x33109f10001000000050002000b00050010 0x2d109f30005000400010000000b00050010
0x33109f50001000000050004000b00050010 0x2d109f70005000400010002000b00050010 0x33109f90001000200050004000b00050010
0x9f809f609f409f209f009ee09ec09ea09e809e60deb00000011 0xdea05f100a5006c006a00460013000b00030012
0xdea05ef00a5006b00440013000b00030012 0xde605f300a400a2006d00640055000b00030012 0x14d09fb0006000200040000000b00050010
0x39909fb0006000200040000000b00050010 0x39b09fd0004000000060002000b00050010 0x26509fd0004000000060002000b00050010
0x3af09fd0004000000060002000b00050010 0x14d09ff0005000200040000000b00050010 0x39909ff0005000200040000000b00050010
0x14b0a010004000000050002000b00050010 0x2190a010004000000050002000b00050010 0x3ab0a010004000000050002000b00050010
0x14d0a030005000200060000000b00050010 0x39f0a030005000200060000000b00050010 0x3b30a030005000200060000000b00050010
0x2190a050006000000050002000b00050010 0x3b50a050006000000050002000b00050010 0x1ed0a070005000400060000000b00050010
0x3af0a070005000400060000000b00050010 0x3b30a070005000400060000000b00050010 0x2190a090006000000050004000b00050010
0x3b50a090006000000050004000b00050010 0x39b0a0b0005000400060002000b00050010 0x3af0a0b0005000400060002000b00050010
0x3b30a0b0005000400060002000b00050010 0x3990a0d0006000200050004000b00050010 0x39d0a0d0006000200050004000b00050010
0xa0c0a0a0a080a060a040a020a0009fe09fc09fa0ded00000011 0xdec05f300a400a2006b00640033000b00030012
0xdec05f100a3006c006a00460033000b00030012 0xdec05ef00a3006b00440033000b00030012 0x1070a0f0003000100040000000c00050010
0x1910a0f0003000100040000000c00050010 0x2d30a0f0003000100040000000c00050010 0x3dd0a0f0003000100040000000c00050010
0x1050a110004000000030001000c00050010 0x18f0a110004000000030001000c00050010 0x3df0a110004000000030001000c00050010
0xa100a0e0def00000011 0xdee05f500910029002d00500055000c00030012 0x1910a130003000100020000000c00050010
0x28d0a150002000000030001000c00050010 0x3990a150002000000030001000c00050010 0xa140a120df100000011
0xdf005f500910029002d00500005000c00030012 0x3dd0a170001000300040000000c00050010 0x2d30a170001000300040000000c00050010
0x1050a190004000000010003000c00050010 0x3dd0a1b0005000300040000000c00050010 0x3e70a1b0005000300040000000c00050010
0x21d0a1d0004000000050003000c00050010 0x3370a1f0005000300010000000c00050010 0x21d0a210001000000050003000c00050010
0x3370a230005000400010000000c00050010 0x21d0a250001000000050004000c00050010 0x3370a270005000400010003000c00050010
0x3dd0a290001000300050004000c00050010 0x2d30a290001000300050004000c00050010
0xa280a260a240a220a200a1e0a1c0a1a0a180a160df300000011 0xdee05f700910029002c002a00520055000c00030012
0x1910a2b0001000300020000000c00050010 0x39b0a2b0001000300020000000c00050010 0x3990a2d0002000000010003000c00050010
0x28d0a2d0002000000010003000c00050010 0x1910a2f0005000300020000000c00050010 0x39b0a2f0005000300020000000c00050010
0x21d0a310002000000050003000c00050010 0x1910a330005000300010000000c00050010 0x2bb0a330005000300010000000c00050010
0x21d0a350001000000050003000c00050010 0x1510a370005000200010000000c00050010 0x28d0a370005000200010000000c00050010
0x21d0a390001000000050002000c00050010 0x3990a3b0005000200010003000c00050010 0x28d0a3b0005000200010003000c00050010
0x3e10a3d0001000300050002000c00050010"

noncomputable def rowsONEN22 : List Nat := nats% "
0xa3c0a3a0a380a360a340a320a300a2e0a2c0a2a0df500000011 0xdf405f700910029002c002a00520007000c00030012
0xdf205f500910029002b00500057000c00030012 0xdf405f500910029002b00500007000c00030012
0x3370a3f0005000400030001000c00050010 0x2d30a410003000100050004000c00050010 0x3dd0a410003000100050004000c00050010
0xa400a3e0df700000011 0x28d0a430005000200030001000c00050010 0x3370a430005000200030001000c00050010
0x39b0a450003000100050002000c00050010 0x3350a450003000100050002000c00050010 0x3e10a450003000100050002000c00050010
0xa440a420df900000011 0xdf805f9009100280026002b0058000f000c00030012 0xdf805f700910027002c002a0052000f000c00030012
0xdf605f500910027002b0050005f000c00030012 0xdf805f500910027002b0050000f000c00030012
0x28d0a470006000200030001000c00050010 0x39b0a490003000100060002000c00050010 0x3e50a490003000100060002000c00050010
0x28d0a4b0005000200030001000c00050010 0x3e10a4d0003000100050002000c00050010 0x28d0a4f0005000200060001000c00050010
0x3350a510006000100050002000c00050010 0x3ed0a510006000100050002000c00050010 0x2bb0a530005000300060001000c00050010
0x3e50a530005000300060001000c00050010 0x3350a550006000100050003000c00050010 0x3ed0a550006000100050003000c00050010
0x39b0a570005000300060002000c00050010 0x3e50a570005000300060002000c00050010 0x3db0a590006000200050003000c00050010
0x3ed0a590006000200050003000c00050010 0xa580a560a540a520a500a4e0a4c0a4a0a480a460dfb00000011
0xdf605fd0090008e0027002c002a0152005f000c00030012 0xdfa05fb0090008e0027002b0150010f000c00030012
0xdf605fb0090008e0027002b0150005f000c00030012 0xdfa05f5008f0027002b0050010f000c00030012
0x3dd0a5b0006000200040000000f00050010 0x1530a5d0004000000060002000f00050010 0x2670a5d0004000000060002000f00050010
0x3dd0a5f0005000200040000000f00050010 0x1530a610004000000050002000f00050010 0x2250a610004000000050002000f00050010
0x4410a630005000200060000000f00050010 0x1530a650006000000050002000f00050010 0x2250a650006000000050002000f00050010
0x4410a670005000400060000000f00050010 0x1f30a690006000000050004000f00050010 0x2250a690006000000050004000f00050010
0x4410a6b0005000400060002000f00050010 0x3dd0a6d0006000200050004000f00050010
0xa6c0a6a0a680a660a640a620a600a5e0a5c0a5a0dfd00000011 0xdfc05ff0035003100c001cc000f00030012
0x1550a6f0006000200030000000f00050010 0x2690a6f0006000200030000000f00050010 0x3a30a710003000000060002000f00050010
0x4390a710003000000060002000f00050010 0x1550a730005000200030000000f00050010 0x2270a730005000200030000000f00050010
0x3a30a750003000000050002000f00050010 0x2250a750003000000050002000f00050010 0x1550a770005000200060000000f00050010
0x2270a770005000200060000000f00050010 0x2250a790006000000050002000f00050010 0x4430a790006000000050002000f00050010
0x19d0a7b0005000300060000000f00050010 0x2250a7d0006000000050003000f00050010 0x4430a7d0006000000050003000f00050010
0x3a30a7f0005000300060002000f00050010 0x4390a7f0005000300060002000f00050010 0x41d0a810006000200050003000f00050010
0x4430a810006000200050003000f00050010 0xa800a7e0a7c0a7a0a780a760a740a720a700a6e0dff00000011
0xdfe05ff0035003100c0010c000f00030012 0xdfc060100340032003100c201cc000f00030012 0x3e10a830006000200040000001000050010
0x1570a850004000000060002001000050010 0x3e10a870003000200040000001000050010 0x1570a890004000000030002001000050010
0x1a10a8b0003000200060000001000050010 0x1570a8d0006000000030002001000050010 0x1a10a8f0003000400060000001000050010
0x1f50a910006000000030004001000050010 0x4670a930003000400060002001000050010 0x3e10a950006000200030004001000050010
0xa940a920a900a8e0a8c0a8a0a880a860a840a820e0100000011 0xe0006030059005d010800c4001000030012
0x1110a970006000100040000001000050010 0x2e10a970006000100040000001000050010 0x2e30a990004000000060001001000050010
0x26b0a990004000000060001001000050010 0x46d0a990004000000060001001000050010 0x1110a9b0005000100040000001000050010
0x2e10a9b0005000100040000001000050010 0x2290a9d0004000000050001001000050010 0x1110a9f0005000100060000001000050010
0x38b0a9f0005000100060000001000050010 0x2290aa10006000000050001001000050010 0x1f70aa30005000400060000001000050010
0x46d0aa30005000400060000001000050010 0x46f0aa30005000400060000001000050010 0x2290aa50006000000050004001000050010
0x2e30aa70005000400060001001000050010 0x46d0aa70005000400060001001000050010 0x46f0aa70005000400060001001000050010
0x3410aa90006000100050004001000050010 0xaa80aa60aa40aa20aa00a9e0a9c0a9a0a980a960e0300000011
0xe0206030057005b010801dd001000030012 0x3e50aab0006000200040001001100050010 0x38d0aad0004000100060002001100050010
0x3e50aaf0005000200040001001100050010 0x3450ab10004000100050002001100050010 0x4950ab30005000200060001001100050010
0x3450ab50006000100050002001100050010 0x4950ab70005000400060001001100050010 0x3450ab90006000100050004001100050010
0x4950abb0005000400060002001100050010 0x3e50abd0006000200050004001100050010
0xabc0aba0ab80ab60ab40ab20ab00aae0aac0aaa0e0500000011 0x2e50abf0006000100040000001100050010
0x26d0ac10004000000060001001100050010 0x4910ac10004000000060001001100050010 0x2e50ac30005000100040000001100050010
0x22d0ac50004000000050001001100050010 0x38d0ac70005000100060000001100050010 0x22d0ac90006000000050001001100050010
0x4910acb0005000400060000001100050010 0x4950acb0005000400060000001100050010 0x22d0acd0006000000050004001100050010
0x4910acf0005000400060001001100050010 0x4950acf0005000400060001001100050010 0x2e50ad10006000100050004001100050010
0xad00ace0acc0aca0ac80ac60ac40ac20ac00abe0e0700000011 0x4910ad30005000400060001001100050010
0x4950ad30005000400060001001100050010 0x2e50ad50006000100050004001100050010 0xad40ad20e0900000011
0xe0406090060005e003b0037019001cf001100030012 0xe060605005f003d0037018001dd001100030012
0xe060607005f003c003a0037018201dd001100030012 0xe080605005f003b0037018001df001100030012
0x3af0ad70006000200030000001300050010 0x26f0ad90003000000060002001300050010 0x3af0adb0005000200030000001300050010
0x2350add0003000000050002001300050010 0x4b70adf0005000200060000001300050010 0x2350ae10006000000050002001300050010
0x4b70ae30005000300060000001300050010 0x2350ae50006000000050003001300050010 0x4b70ae70005000300060002001300050010
0x3af0ae90006000200050003001300050010 0xae80ae60ae40ae20ae00ade0adc0ada0ad80ad60e0b00000011
0xe0a060b004100490003004300a000f3001300030012 0x34d0aeb0006000100050000001300050010
0x26f0aed0005000000060001001300050010 0x34d0aef0003000100050000001300050010 0x1a90af10005000000030001001300050010
0x38f0af30003000100060000001300050010 0x4910af30003000100060000001300050010 0x1a90af50006000000030001001300050010
0x4b70af70003000500060000001300050010 0x4910af70003000500060000001300050010 0x2350af90006000000030005001300050010
0x4b70afb0003000500060001001300050010 0x4910afb0003000500060001001300050010 0x34d0afd0006000100030005001300050010
0xafc0afa0af80af60af40af20af00aee0aec0aea0e0d00000011 0x1ab0aff0003000100040000001300050010
0x43d0aff0003000100040000001300050010 0x2ef0b010004000000030001001300050010 0xb000afe0e0f00000011
0x4910b030005000300060000001300050010 0x4b70b030005000300060000001300050010 0x1a90b050006000000050003001300050010
0x2350b050006000000050003001300050010 0xb040b020e1100000011 0xe0a060d0041004800460003004300a400f3001300030012
0xe0c060b004100470005004300a000f5001300030012 0xe0e060b004100470005004300a00055001300030012
0xe10060b004100470003004300a000f7001300030012 0xb070005000400060003001300050010 0x46d0b090006000300050004001300050010
0xb080b060e1300000011 0xe12060f0040003e00470003004300a8007f001300030012 0x60b003f00470003004300a000ff001300030012
0x1190b0b0003000100050000001400050010 0x4710b0d0005000000030001001400050010 0xb0c0b0a0e1500000011
0xe140611007700110051004d0120000a001400030012 0x2390b0f0005000200010000001400050010
0x2970b110001000000050002001400050010 0x1af0b130003000200010000001400050010 0x2970b150001000000030002001400050010
0x1af0b170003000200050000001400050010 0x4710b190005000000030002001400050010 0x1af0b1b0003000100050000001400050010
0x4710b1d0005000000030001001400050010 0x2970b1f0003000100050002001400050010"

noncomputable def rowsONEN23 : List Nat := nats% "
0x4710b210005000200030001001400050010 0xb200b1e0b1c0b1a0b180b160b140b120b100b0e0e1700000011
0xe160613007700110051004c004a0121000b001400030012 0xe160611007700110051004b0120000b001400030012
0x2990b230006000200030001001400050010 0x3b30b230006000200030001001400050010 0x4950b250003000100060002001400050010
0x2990b270004000200030001001400050010 0x3b30b270004000200030001001400050010 0x2f10b290003000100040002001400050010
0x4290b2b0004000200060001001400050010 0x2f10b2d0006000100040002001400050010 0x4950b2f0004000300060001001400050010
0x2f10b310006000100040003001400050010 0x4950b330004000300060002001400050010 0x3eb0b350006000200040003001400050010
0xb340b320b300b2e0b2c0b2a0b280b260b240b220e1900000011 0x3510b370005000200030001001400050010
0x2970b390003000100050002001400050010 0x3b50b390003000100050002001400050010 0xb380b360e1b00000011
0xe18061100770011004f004b0120012f001400030012 0xe1a061100770011004f004b0120000f001400030012
0x4950b3b0004000300060002001400050010 0x4b70b3b0004000300060002001400050010 0x3b30b3d0006000200040003001400050010
0xb3c0b3a0e1d00000011 0xe1c06110077000f004f004b0120013f001400030012 0x3ef0b3f0006000200040000001500050010
0x4bb0b410004000000060002001500050010 0x3ef0b430005000200040000001500050010 0x23b0b450004000000050002001500050010
0x42b0b470005000200060000001500050010 0x23b0b490006000000050002001500050010 0x4bb0b4b0005000400060000001500050010
0x23b0b4d0006000000050004001500050010 0x4bb0b4f0005000400060002001500050010 0x3ef0b510006000200050004001500050010
0xb500b4e0b4c0b4a0b480b460b440b420b400b3e0e1f00000011 0xe1e0617005c005a00af00a7009d0093010901cc001500030012
0xe1e0615005b00af00a7009d0093000901cc001500030012 0x11b0b530003000100050000001600050010
0x3550b530003000100050000001600050010 0x1b10b550005000000030001001600050010 0xb540b520e2100000011
0x3570b570005000200030001001600050010 0x3b90b590003000100050002001600050010 0xb580b560e2300000011
0xe200619004d004300cb009d00690021000a001600030012 0xe22061b004d004300cb009d00670021000f001600030012
0x29b0b5b0004000200030001001600050010 0x3b90b5d0003000100040002001600050010 0xb5c0b5a0e2500000011
0x11b0b5f0006000100050000001600050010 0x3550b5f0006000100050000001600050010 0x4e10b610005000000060001001600050010
0x11b0b630003000100050000001600050010 0x3550b630003000100050000001600050010 0x1b10b650005000000030001001600050010
0x11b0b670003000100060000001600050010 0x3910b670003000100060000001600050010 0x1b10b690006000000030001001600050010
0x4e10b6b0003000500060000001600050010 0x1b10b6d0006000000030005001600050010 0x4e10b6f0003000500060001001600050010
0x3550b710006000100030005001600050010 0x2c10b710006000100030005001600050010
0xb700b6e0b6c0b6a0b680b660b640b620b600b5e0e2700000011 0x29b0b730006000200030001001600050010
0x3b90b750003000100060002001600050010 0x29b0b770004000200030001001600050010 0x3b90b790003000100040002001600050010
0x29b0b7b0004000200060001001600050010 0x2f90b7d0006000100040002001600050010 0x2c30b7f0004000300060001001600050010
0x2f90b810006000100040003001600050010 0x3b90b830004000300060002001600050010 0x3f30b850006000200040003001600050010
0xb840b820b800b7e0b7c0b7a0b780b760b740b720e2900000011 0xe260621004c004a004300cb009d00690121010a001600030012
0xe22061f004c004a004300cb009d00670121000f001600030012 0xe240619004b004500cb009d0067002101af001600030012
0xe28061d004b0044004200cb009d006700a1012f001600030012 0xe260619004b004300cb009d00690021010a001600030012
0xe280619004b004300cb009d00670021012f001600030012 0x2710b870006000200030000001700050010
0x3bb0b870006000200030000001700050010 0x1610b890003000000060002001700050010 0x23f0b8b0005000200030000001700050010
0x1610b8d0003000000050002001700050010 0x23f0b8f0005000200060000001700050010 0x1610b910006000000050002001700050010
0x23f0b930005000300060000001700050010 0x1b50b950006000000050003001700050010 0x4e50b950006000000050003001700050010
0x41f0b970005000300060002001700050010 0x3bb0b990006000200050003001700050010 0x4e50b990006000200050003001700050010
0xb980b960b940b920b900b8e0b8c0b8a0b880b860e2b00000011 0xe2a062300d3003100cb00a70071004100f3001700030012
0x1630b9b0006000200040000001700050010 0x2710b9b0006000200040000001700050010 0x3f70b9d0004000000060002001700050010
0x1630b9f0005000200040000001700050010 0x23f0b9f0005000200040000001700050010 0x3f70ba10004000000050002001700050010
0x1630ba30005000200060000001700050010 0x23f0ba30005000200060000001700050010 0x4e50ba50006000000050002001700050010
0x1f90ba70005000400060000001700050010 0x23f0ba70005000400060000001700050010 0x4e50ba90006000000050004001700050010
0x3f70bab0005000400060002001700050010 0x4e50bad0006000200050004001700050010
0xbac0baa0ba80ba60ba40ba20ba00b9e0b9c0b9a0e2d00000011 0xe2c062700d30030002e00cb00a7007100c10033001700030012
0xe2c062500d3002f00cb00a7007100410033001700030012 0x23f0baf0005000200030000001700050010
0x1610bb10003000000050002001700050010 0xbb00bae0e2f00000011 0xe2a062900d200d0003100cb00a70071014100f3001700030012
0xe2e062300d1003100cb00a70071004101f3001700030012 0x3f90bb30002000100040000001a00050010
0x11d0bb50004000000020001001a00050010 0xbb40bb20e3100000011 0xe30062b008d0081006d0065005300060011001a00030012
0x1650bb70006000200040000001a00050010 0x3f90bb70006000200040000001a00050010 0x2730bb90004000000060002001a00050010
0x4bf0bb90004000000060002001a00050010 0x1650bbb0005000200040000001a00050010 0x3f90bbb0005000200040000001a00050010
0x2410bbd0004000000050002001a00050010 0x1650bbf0005000200060000001a00050010 0x42d0bbf0005000200060000001a00050010
0x4e70bbf0005000200060000001a00050010 0x2410bc10006000000050002001a00050010 0x4bf0bc30005000400060000001a00050010
0x4e70bc30005000400060000001a00050010 0x2410bc50006000000050004001a00050010 0x4bf0bc70005000400060002001a00050010
0x4e70bc70005000400060002001a00050010 0x3f90bc90006000200050004001a00050010 0x4210bc90006000200050004001a00050010
0xbc80bc60bc40bc20bc00bbe0bbc0bba0bb80bb60e3300000011 0xe32062f008d0081006d00640062005300260033001a00030012
0xe32062d008d0081006d0063005300060033001a00030012 0x11f0bcb0003000100040000001a00050010
0x2fd0bcb0003000100040000001a00050010 0x2ff0bcd0004000000030001001a00050010 0x1bb0bcd0004000000030001001a00050010
0x4490bcd0004000000030001001a00050010 0xbcc0bca0e3500000011 0xe340631008d0081006c006a0065005300460055001a00030012
0xe34062d008d0081006b0065005300060055001a00030012 0x11f0bcf0006000100040000001a00050010
0x2fd0bcf0006000100040000001a00050010 0x4bf0bd10004000000060001001a00050010 0x11f0bd30003000100040000001a00050010
0x2fd0bd30003000100040000001a00050010 0x1bb0bd50004000000030001001a00050010 0x11f0bd70003000100060000001a00050010
0x3930bd70003000100060000001a00050010 0x1bb0bd90006000000030001001a00050010 0x4bf0bdb0003000400060000001a00050010
0x1bb0bdd0006000000030004001a00050010 0x4bf0bdf0003000400060001001a00050010 0x2fd0be10006000100030004001a00050010
0x2c50be10006000100030004001a00050010 0xbe00bde0bdc0bda0bd80bd60bd40bd20bd00bce0e3700000011
0x2430be30005000300060000001a00050010 0x4990be50006000000050003001a00050010 0xbe40be20e3900000011
0xe360633008d0080007e006b00650053008600d5001a00030012 0xe340635008d0080007e006b0065005300860055001a00030012
0xe36062d008d007f006b00650053000600d5001a00030012 0xe380637008c008a007f006b00630053010600f7001a00030012
0x3610be70005000200030001001b00050010 0x4750be70005000200030001001b00050010 0x29f0be90003000100050002001b00050010
0x3c10be90003000100050002001b00050010 0xbe80be60e3b00000011 0x1210beb0003000100040000001b00050010
0x1bf0bed0004000000030001001b00050010 0xbec0bea0e3d00000011 0xe3a063900c500bf002d00970053001201f0001b00030012
0xe3c063900c500bf002b00990053001201aa001b00030012 0x44f0bef0005000400030001001c00050010
0x3630bf10003000100050004001c00050010 0xbf00bee0e3f00000011 0x1c30bf30003000100040000001c00050010
0x44d0bf30003000100040000001c00050010 0x3050bf50004000000030001001c00050010 0xbf40bf20e4100000011
0xe3e063f00d600d4003500cd002d00ab006b0071014201a0001c00030012
0xe40063d00d5003500cd002d00ad006b0071004201aa001c00030012 0xe3e063b00d5003500cd002d00ab006b0071004201a0001c00030012
0x3070bf70003000100040000001d00050010 0x4510bf70003000100040000001d00050010 0x1230bf90004000000030001001d00050010"

noncomputable def rowsONEN24 : List Nat := nats% "
0xbf80bf60e4300000011 0x4530bfb0005000400030001001d00050010 0x3070bfd0003000100050004001d00050010
0x3650bfd0003000100050004001d00050010 0xbfc0bfa0e4500000011 0xe420641003d0035000300bf00b5007f0079008201aa001d00030012
0xe440643003d0035000300bf00b3007f0079008201a0001d00030012 0x3c30bff0003000400020001001e00050010
0x3ff0c010002000100030004001e00050010 0x3690c030005000400020001001e00050010 0x3ff0c050002000100050004001e00050010
0x3690c070005000400030001001e00050010 0x4550c090003000100050004001e00050010 0x3690c0b0005000200030001001e00050010
0x3c30c0d0003000100050002001e00050010 0x3ff0c0f0005000200030004001e00050010 0x3c30c110003000400050002001e00050010
0xc100c0e0c0c0c0a0c080c060c040c020c000bfe0e4700000011 0x3690c130005000200030001001e00050010
0x3c30c150003000100050002001e00050010 0xc140c120e4900000011 0xe460645003d00d500c7008d00830102001f001e00030012
0xe460647003d00d500c600c4008d00830112001f001e00030012 0xe480645003d00d500c5008d00830102000f001e00030012
0x1690c170005000200010000001f00050010 0x2490c170005000200010000001f00050010 0x36b0c190001000000050002001f00050010
0xc180c160e4b00000011 0xe4a064900df00db002100bd005300140003001f00030012 0x36d0c1b0005000200030001001f00050010
0x3c50c1b0005000200030001001f00050010 0x4770c1b0005000200030001001f00050010 0x2a10c1d0003000100050002001f00050010
0x36b0c1d0003000100050002001f00050010 0xc1c0c1a0e4d00000011 0xe4c064b00df00db002100bb00530014000f001f00030012
0x4010c1f0006000200040000001f00050010 0x4c70c1f0006000200040000001f00050010 0x1670c210004000000060002001f00050010
0x2750c210004000000060002001f00050010 0x4c50c210004000000060002001f00050010 0x4010c230005000200040000001f00050010
0x4ab0c230005000200040000001f00050010 0x1670c250004000000050002001f00050010 0x2470c250004000000050002001f00050010
0x42f0c270005000200060000001f00050010 0x4e90c270005000200060000001f00050010 0x1670c290006000000050002001f00050010
0x2470c290006000000050002001f00050010 0x4c50c2b0005000400060000001f00050010 0x4e90c2b0005000400060000001f00050010
0x1fb0c2d0006000000050004001f00050010 0x4c70c2d0006000000050004001f00050010 0x2470c2d0006000000050004001f00050010
0x4c50c2f0005000400060002001f00050010 0x4e90c2f0005000400060002001f00050010 0x4010c310006000200050004001f00050010
0x4c70c310006000200050004001f00050010 0xc300c2e0c2c0c2a0c280c260c240c220c200c1e0e4f00000011
0xe4e064b00df00db001f00bd005300140033001f00030012 0x3c50c330006000200030001001f00050010
0x3950c350003000100060002001f00050010 0x3c50c370005000200030001001f00050010 0x36b0c390003000100050002001f00050010
0x4e90c3b0005000200060001001f00050010 0x36b0c3d0006000100050002001f00050010 0x4e90c3f0005000300060001001f00050010
0x36b0c410006000100050003001f00050010 0x4e90c430005000300060002001f00050010 0x3c50c450006000200050003001f00050010
0xc440c420c400c3e0c3c0c3a0c380c360c340c320e5100000011 0xe50064d00de00dc00db002100bb00530114010f001f00030012
0xe50064b00dd00db002100bb00530014010f001f00030012 0x1cf0c470003000100040000002100050010
0x3130c490004000000030001002100050010 0xc480c460e5300000011 0xe52064f004900db0081007d00840055002100030012
0x36f0c4b0003000100050000002200050010 0x47b0c4d0005000000030001002200050010 0xc4c0c4a0e5500000011
0xe540651005100df008d0089010401f5002200030012 0x2a30c4f0005000200030001002200050010
0x36f0c510003000100050002002200050010 0xc500c4e0e5700000011 0xe560655005100df008d00880086010501f0002200030012
0xe560653005100df008d0087010401f0002200030012 0x651005100df008b0089010401f7002200030012
0x49b0c530004000300060002002200050010 0x4050c550006000200040003002200050010 0xc540c520e5900000011
0xe580651004f00dd008d0087010400c0002200030012 0x4cd0c570006000200040000002300050010
0x4090c590004000000060002002300050010 0x24b0c5b0005000200040000002300050010 0x4090c5d0004000000050002002300050010
0x24b0c5f0005000200060000002300050010 0x4310c610006000000050002002300050010 0x24b0c630005000400060000002300050010
0x4cd0c650006000000050004002300050010 0x4090c670005000400060002002300050010 0x4cd0c690006000200050004002300050010
0xc680c660c640c620c600c5e0c5c0c5a0c580c560e5b00000011 0x3c90c6b0005000200030001002300050010
0x3710c6d0003000100050002002300050010 0xc6c0c6a0e5d00000011
0xe5a06590058005600e30027001b00bb0097009501180033002300030012
0xe5a065b0058005600e30027001b00bb00970094009201190033002300030012
0xe5c0657005700e30027001d00bd009700950018000f002300030012 0x31b0c6f0005000400030001002400050010
0x3750c6f0005000400030001002400050010 0x4570c710003000100050004002400050010 0x3730c710003000100050004002400050010
0x47d0c710003000100050004002400050010 0xc700c6e0e5f00000011 0x47f0c730005000400060003002400050010
0x4d10c750006000300050004002400050010 0x4ef0c750006000300050004002400050010 0xc740c720e6100000011
0xe5e065f004100e7001b009f009d002801a0002400030012 0xe60065d004100e7001b009f009d00280180002400030012
0x16d0c770005000200010000002400050010 0x2a70c770005000200010000002400050010 0x24d0c790001000000050002002400050010
0x3730c790001000000050002002400050010 0xc780c760e6300000011 0x2a70c7b0005000200030001002400050010
0x3750c7b0005000200030001002400050010 0x3cb0c7b0005000200030001002400050010 0x47f0c7b0005000200030001002400050010
0x2a50c7d0003000100050002002400050010 0x3cd0c7d0003000100050002002400050010 0x3730c7d0003000100050002002400050010
0x47d0c7d0003000100050002002400050010 0xc7c0c7a0e6500000011 0x16d0c7f0001000200040000002400050010
0x40b0c7f0001000200040000002400050010 0x31b0c810004000000010002002400050010 0x16d0c830005000200040000002400050010
0x40b0c830005000200040000002400050010 0x24d0c850004000000050002002400050010 0x4ad0c850004000000050002002400050010
0x2a70c870005000200010000002400050010 0x24d0c890001000000050002002400050010 0x3730c890001000000050002002400050010
0x31b0c8b0005000400010000002400050010 0x24d0c8d0001000000050004002400050010 0x3730c8d0001000000050004002400050010
0x31b0c8f0005000400010002002400050010 0x40b0c910001000200050004002400050010 0x4230c910001000200050004002400050010
0xc900c8e0c8c0c8a0c880c860c840c820c800c7e0e6700000011 0x16d0c930006000200040000002400050010
0x2770c930006000200040000002400050010 0x4d10c930006000200040000002400050010 0x16b0c950004000000060002002400050010
0x40d0c950004000000060002002400050010 0x4cf0c950004000000060002002400050010 0x16d0c970005000200040000002400050010
0x24f0c970005000200040000002400050010 0x16b0c990004000000050002002400050010 0x40d0c990004000000050002002400050010
0x4ad0c990004000000050002002400050010 0x16d0c9b0005000200060000002400050010 0x24f0c9b0005000200060000002400050010
0x16b0c9d0006000000050002002400050010 0x4330c9d0006000000050002002400050010 0x4ef0c9d0006000000050002002400050010
0x1fd0c9f0005000400060000002400050010 0x24f0c9f0005000400060000002400050010 0x4cf0c9f0005000400060000002400050010
0x4d10ca10006000000050004002400050010 0x4ef0ca10006000000050004002400050010 0x40d0ca30005000400060002002400050010
0x4250ca30005000400060002002400050010 0x4cf0ca30005000400060002002400050010 0x4d10ca50006000200050004002400050010
0x4ef0ca50006000200050004002400050010 0xca40ca20ca00c9e0c9c0c9a0c980c960c940c920e6900000011
0x3cd0ca70003000400020001002400050010 0x40b0ca90002000100030004002400050010 0x31b0cab0005000400020001002400050010
0x40b0cad0002000100050004002400050010 0x31b0caf0005000400030001002400050010 0x4570cb10003000100050004002400050010
0x2a70cb30005000200030001002400050010 0x3cd0cb50003000100050002002400050010 0x40b0cb70005000200030004002400050010
0x3cd0cb90003000400050002002400050010 0xcb80cb60cb40cb20cb00cae0cac0caa0ca80ca60e6b00000011
0x3cd0cbb0006000300050002002400050010 0x4330cbb0006000300050002002400050010 0x4ef0cbb0006000300050002002400050010
0x47f0cbd0005000200060003002400050010 0x3cd0cbf0004000300050002002400050010 0x40d0cbf0004000300050002002400050010
0x47f0cc10005000200040003002400050010 0x3cd0cc30004000300060002002400050010 0x40d0cc30004000300060002002400050010
0x49d0cc50006000200040003002400050010 0x4d10cc50006000200040003002400050010"

noncomputable def rowsONEN25 : List Nat := nats% "
0x4250cc70004000500060002002400050010 0x40d0cc70004000500060002002400050010 0x4ef0cc90006000200040005002400050010
0x4d10cc90006000200040005002400050010 0x47f0ccb0004000500060003002400050010 0x4ef0ccd0006000300040005002400050010
0x4d10ccd0006000300040005002400050010 0xccc0cca0cc80cc60cc40cc20cc00cbe0cbc0cba0e6d00000011
0xe6c066b004100e600e4001b009f009d006801c0002400030012 0xe5e0669004100e600e4001b009f009d006801a0002400030012
0xe62065d004100e5001d00a1009d002801fc002400030012 0xe620661004100e5001d00a1009c009a002901fc002400030012
0x65d004100e5001d00a1009b002801fd002400030012 0xe640663004100e5001d00a0009e009d002c01f0002400030012
0xe64065f004100e5001d009f009d002801f0002400030012 0xe660667004100e5001c001a00a1009d003801ec002400030012
0xe640665004100e5001c001a009f009d003801f0002400030012 0xe66065d004100e5001b00a1009d002801ec002400030012
0xe68065f004100e5001b00a1009d002801cc002400030012 0xe6a065f004100e5001b009f009d002801e0002400030012
0xe6c065d004100e5001b009f009d002801c0002400030012 0x1d70ccf0003000100020000002500050010
0x3d10ccf0003000100020000002500050010 0x12d0cd10002000000030001002500050010 0x2ab0cd10002000000030001002500050010
0x1d50cd10002000000030001002500050010 0x3cf0cd10002000000030001002500050010 0xcd00cce0e6f00000011
0x2ab0cd30005000200030001002500050010 0x3cf0cd30005000200030001002500050010 0x3770cd50003000100050002002500050010
0x4810cd50003000100050002002500050010 0xcd40cd20e7100000011 0x12f0cd70003000100040000002500050010
0x1d70cd70003000100040000002500050010 0x31d0cd70003000100040000002500050010 0x45b0cd70003000100040000002500050010
0x12d0cd90004000000030001002500050010 0x31f0cd90004000000030001002500050010 0x1d50cd90004000000030001002500050010
0x45d0cd90004000000030001002500050010 0xcd80cd60e7300000011 0x31f0cdb0005000400030001002500050010
0x3790cdb0005000400030001002500050010 0x45d0cdb0005000400030001002500050010 0x4830cdb0005000400030001002500050010
0x31d0cdd0003000100050004002500050010 0x45b0cdd0003000100050004002500050010 0x3770cdd0003000100050004002500050010
0x4810cdd0003000100050004002500050010 0xcdc0cda0e7500000011 0x66d00e5002900ad00a900480004002500030012
0xe6e067100e5002900ad00a800a600490005002500030012 0xe6e066d00e5002900ad00a700480005002500030012
0xe70066f00e5002900ab00a70048000f002500030012 0xe72067500e50028002600ad00a700580055002500030012
0xe72066f00e5002700ad00a700480055002500030012 0xe72067300e5002700ac00aa00a7004a0055002500030012
0xe74066d00e5002700ab00a70048005f002500030012 0x45f0cdf0003000100040000002600050010
0x3230ce10004000000030001002600050010 0xce00cde0e7700000011 0xe76067b004100e300b500b000ae00890055002600030012
0xe760677004100e300b500af00880055002600030012 0x3230ce30005000400030001002600050010
0x37d0ce30005000400030001002600050010 0x4610ce30005000400030001002600050010 0x4870ce30005000400030001002600050010
0x3210ce50003000100050004002600050010 0x45f0ce50003000100050004002600050010 0x37b0ce50003000100050004002600050010
0x4850ce50003000100050004002600050010 0xce40ce20e7900000011 0xe78067d004100e300b400b200af008a005f002600030012
0xe780679004100e300b300af0088005f002600030012 0x49f0ce70005000300060000002600050010
0x1d90ce90006000000050003002600050010 0xce80ce60e7b00000011 0xe7a067f0040003e00e300b300af00a800f7002600030012
0xe78067f0040003e00e300b300af00a8005f002600030012 0x4890ceb0005000400030001002700050010
0x37f0ced0003000100050004002700050010 0xcec0cea0e7d00000011 0xe7c0683006100e300db00c100b9009001a0002700030012
0xe7c06850060005e00e300db00c100b9019001a0002700030012 0x3270cef0005000400060001002700050010
0x4d70cef0005000400060001002700050010 0x4f10cef0005000400060001002700050010 0x4d90cf10006000100050004002700050010
0x37f0cf10006000100050004002700050010 0x4f30cf10006000100050004002700050010 0xcf00cee0e7f00000011
0x1310cf30006000100040000002700050010 0x2790cf30006000100040000002700050010 0x3270cf50004000000060001002700050010
0x1310cf70005000100040000002700050010 0x25b0cf70005000100040000002700050010 0x3270cf90004000000050001002700050010
0x1310cfb0005000100060000002700050010 0x25b0cfb0005000100060000002700050010 0x4f30cfd0006000000050001002700050010
0x1ff0cff0005000400060000002700050010 0x25b0cff0005000400060000002700050010 0x4f30d010006000000050004002700050010
0x3270d030005000400060001002700050010 0x4f30d050006000100050004002700050010
0xd040d020d000cfe0cfc0cfa0cf80cf60cf40cf20e8100000011 0xe7e0681005f00e300db00c100b900900020002700030012
0xe800681005f00e300db00bf00b900900022002700030012 0x27b0d070006000200040000002900050010
0x4dd0d070006000200040000002900050010 0x1710d090004000000060002002900050010 0x4190d090004000000060002002900050010
0x25f0d0b0005000200040000002900050010 0x4b50d0b0005000200040000002900050010 0x1710d0d0004000000050002002900050010
0x4190d0d0004000000050002002900050010 0x25f0d0f0005000200060000002900050010 0x4f50d0f0005000200060000002900050010
0x1710d110006000000050002002900050010 0x4350d110006000000050002002900050010 0x4f70d110006000000050002002900050010
0x25f0d130005000400060000002900050010 0x4f50d130005000400060000002900050010 0x4dd0d150006000000050004002900050010
0x4f70d150006000000050004002900050010 0x4190d170005000400060002002900050010 0x4270d170005000400060002002900050010
0x4dd0d190006000200050004002900050010 0x4f70d190006000200050004002900050010
0xd180d160d140d120d100d0e0d0c0d0a0d080d060e8300000011 0x1350d1b0003000100040000002900050010
0x1e10d1b0003000100040000002900050010 0x4630d1b0003000100040000002900050010 0x1330d1d0004000000030001002900050010
0x32b0d1d0004000000030001002900050010 0xd1c0d1a0e8500000011 0x27b0d1f0006000300040000002900050010
0x4dd0d1f0006000300040000002900050010 0x1df0d210004000000060003002900050010 0x25f0d230005000300040000002900050010
0x1df0d250004000000050003002900050010 0x25f0d270005000300060000002900050010 0x1df0d290006000000050003002900050010
0x25f0d2b0005000400060000002900050010 0x4dd0d2d0006000000050004002900050010 0x4f70d2d0006000000050004002900050010
0x48d0d2f0005000400060003002900050010 0x4dd0d310006000300050004002900050010 0x4f70d310006000300050004002900050010
0xd300d2e0d2c0d2a0d280d260d240d220d200d1e0e8700000011 0xe820689007700e500a500cd00cb006001cc002900030012
0xe840689007700e500a300cf00cb006001aa002900030012 0xe84068b007700e500a300ce00cc00cb006201aa002900030012
0xe860687007700e500a300cd00cb00600188002900030012 0x687007500e700a300cd00cb00600080002900030012
0x32d0d330005000400030001002a00050010 0x3890d330005000400030001002a00050010 0x4650d330005000400030001002a00050010
0x48f0d330005000400030001002a00050010 0x3870d350003000100050004002a00050010 0xd340d320e8900000011
0xe88068d0077008f00d700d3014001a0002a00030012 0x1dca0e8b0006000000050003000000020001000000080027
0xe8a0ef50004000000020001000000050028 0xef40d361dde1ddc1dda1dd81dd21dd01dce1dcc03e7000200f700000002000100060018
0x1dea0e8d0003000400020001000100090001000000080027 0x1de80e8f0002000100030004000100090001000000080027
0x1dea0e910005000400020001000100090001000000080027 0x1dec0e930005000400030001000100090001000000080027
0x1dec0e950005000200030001000100090001000000080027 0x1dec0e970005000200030004000100090001000000080027
0x1dea0e990003000400050002000100090001000000080027 0xe980e960e940e920e900e8e0e8c0ef70005000100090001000000050028
0x1dec0e9b0005000400030001000100090001000000080027 0xe9a0ef90004000100090001000000050028
0xef80d3a1dfc1dfa1df81df41df21df01dee03e7000201a000010009000100060018
0xef60d3a1dfc1dfa1df61df41df21df01dee03e7000201e000010009000100060018
0xef60d3a1dfc1dfa1df91df71df41df21df01dee0006004201e000010009000100060018
0x1e261e221e1a1e321e2e0d790d771e2a0d7d03e7000400000001002f000100000007002a
0xd7c0d3e1e161e141e121e101e0e1e0c1e0a1e0603e7000000d10001002f000100060029
0x1e1e1e321e2e0d790d771e2a0d7f03e7000400000001002f000100000007002a
0xd7e0d3e1e161e141e121e101e0e1e0c1e081e0603e7000000d50001002f000100060029
0x1e3e0e9d0004000000030001000100080002000000080027 0xe9c0efb0004000100080002000000050028
0xefa0d401e4e1e4c1e4a1e481e461e441e421e4003e7000401aa00010008000200060018
0x1e600e9f0004000000030001000100080003000000080027 0xe9e0efd0004000100080003000000050028
0xefc0d481e701e6e1e6c1e6a1e681e661e641e6203e7000801aa00010008000300060018
0x1e740ea10002000100040000000000080005000000080027 0xea00eff0004000000080005000000050028
0xefe0d501e8e1e8c1e8a1e881e861e821e7e03e70020001100000008000500060018
0x1e740ea30002000100040000000000080005000000080027 0x1e740ea50003000100040000000000080005000000080027
0x1e740ea70003000100020000000000080005000000080027 0x1e780ea90002000000030001000000080005000000080027
0x1e7a0ea90002000000030001000000080005000000080027 0x1e760eab0003000400020000000000080005000000080027
0x1e7c0ead0002000000030004000000080005000000080027 0x1e7a0ead0002000000030004000000080005000000080027"

noncomputable def rowsONEN26 : List Nat := nats% "
0x1e7c0eaf0002000100030004000000080005000000080027 0x1e7a0eaf0002000100030004000000080005000000080027
0xeae0eac0eaa0ea80ea60ea40ea20f010005000000080005000000050028
0xf000d501e8e1e8c1e8a1e881e841e821e7e03e70020001500000008000500060018
0xf000d501e8e1e8c1e8a1e881e871e851e821e7e00020024001500000008000500060018
0x1e940eb10005000200010000000100090005000000080027 0xeb00f030004000100090005000000050028
0x1e920eb30001000300020000000100090005000000080027 0x1e940eb50002000000010003000100090005000000080027
0x1e920eb70005000300020000000100090005000000080027 0x1e960eb90002000000050003000100090005000000080027
0x1e920ebb0005000300010000000100090005000000080027 0x1e940ebd0005000200010000000100090005000000080027
0x1e940ebf0005000200010003000100090005000000080027 0xebe0ebc0eba0eb80eb60eb40eb20f050005000100090005000000050028
0xf040d541ea61ea41ea21ea01e9e1e9c1e9803e7002001f800010009000500060018
0xf020d541ea61ea41ea21ea01e9e1e9a1e9803e7002001fc00010009000500060018
0xf040d541ea61ea41ea21ea01e9e1e9d1e9b1e980002002401f800010009000500060018
0x1eac0ec10005000200030001000100100005000000080027 0xec00f070004000100100005000000050028
0xf060d581ebc1eba1eb81eb61eb41eb21eb01eae03e7002001f000010010000500060018
0x1ec00ec30004000300060002000000130005000000080027 0xec20f090004000000130005000000050028
0xf080d5e1ed61ed21ed01ecc1eca1ec61ec403e7002000c000000013000500060018
0x1ec00ec50004000000060002000000130005000000080027 0x1ebe0ec70003000200040000000000130005000000080027
0x1ec00ec90004000000030002000000130005000000080027 0x1ebe0ecb0003000200060000000000130005000000080027
0x1ec20ecd0006000000030002000000130005000000080027 0x1ebe0ecf0003000400060000000000130005000000080027
0x1ec00ed10003000400060002000000130005000000080027 0xed00ece0ecc0eca0ec80ec60ec40f0b0005000000130005000000050028
0xf0a0d5e1ed61ed21ed01ecc1ec81ec61ec403e7002000c400000013000500060018
0xf0a0d5e1ed61ed21ed01ecc1ecb1ec91ec61ec40002002400c400000013000500060018
0x1ef41ef81efc1f041f001ef00d8903e700000001000100b3000100000007002a
0xd880d5e1eec1eea1ee81ee61ee41ee21ee003e7000000d0000100b3000100060029
0x1f080ed30004000000020001000100080006000000080027 0xed20f0d0004000100080006000000050028
0x1f080ed50004000000010002000100080006000000080027 0x1f0c0ed70005000200040000000100080006000000080027
0x1f080ed90004000000050002000100080006000000080027 0x1f0a0edb0005000200010000000100080006000000080027
0x1f080edd0001000000050002000100080006000000080027 0x1f0a0edf0005000400010000000100080006000000080027
0x1f0a0ee10005000400010002000100080006000000080027 0xee00ede0edc0eda0ed80ed60ed40f0f0005000100080006000000050028
0xf0e0d641f1e1f1c1f1a1f181f161f141f121f0e03e7004001ec00010008000600060018
0xf0c0d641f1e1f1c1f1a1f181f161f141f101f0e03e7004001ee00010008000600060018
0xf0e0d641f1e1f1c1f1a1f181f161f141f131f111f0e0001004201ec00010008000600060018
0x1f200ee30004000000030001000000020007000000080027 0xee20f110004000000020007000000050028
0xf100d681f321f301f2e1f2a1f281f261f241f2203e70080005500000002000700060018
0x1f3a0ee500060002000300010000000b0008000000080027 0x1f380ee700040002000300010000000b0008000000080027
0x1f340ee900040002000600010000000b0008000000080027 0x1f360eeb00060001000400020000000b0008000000080027
0x1f340eed00040003000600010000000b0008000000080027 0x1f3a0eef00060001000400030000000b0008000000080027
0x1f3a0ef100060002000400030000000b0008000000080027 0xef00eee0eec0eea0ee80ee60ee40f1300050000000b0008000000050028
0x1f3a0ef300060002000400030000000b0008000000080027 0xef20f1500040000000b0008000000050028
0xf140d6c1f4e1f4c1f4a1f461f421f401f3e1f3c03e7010000c00000000b000800060018
0xf120d6c1f4e1f4c1f4a1f441f421f401f3e1f3c03e7010000d00000000b000800060018
0xf120d6c1f4e1f4c1f4a1f471f451f421f401f3e1f3c0004011000d00000000b000800060018 0x5aa000103e7000100000003000000060014
0x5ac000203e7000401000103000000060014 0x5ae000103e7000000000005000100060014 0x5b0000403e7000200800085000100060014
0x5b2000403e7000201000105000100060014 0x5b4000403e700010000000c000200060014 0x5b6000403e700010010001c000200060014
0x5b8000803e700040020002c000200060014 0x5ba000203e700000000000a000400060014 0x5bc000203e700000010001a000400060014
0x5be000803e700020040004a000400060014 0xbd05c0000803e700020050005a000400060014
0x1b05c0001003e700080050005a000400060014 0x1c001a05c0001803e700080050005a000400060014
0x5c2000803e700020080008a000400060014 0x1705c40002000100090090009a000400060014
0x18001605c40082000100090090009a000400060014 0x1905c60002000100090010009a000400060014
0x5c800010001000000000011000600060014 0x5ca001003e7000600000030000800060014 0x5cc00100001000600300034000800060014
0x5ce00200001000900300038000800060014 0x9905d0000803e700040030003c000800060014
0x2705d0001003e7000c0030003c000800060014 0x28002605d0001803e7000c0030003c000800060014
0x5d2002003e7000901200130000800060014 0x5d4002003e7000901000130000800060014 0x9105d6001003e7000c01300134000800060014
0xa400a205d800240001000b00300134000800060014 0x6505d800200001000900300134000800060014
0x5da00020001000000000022000900060014 0x1f05dc002003e7000800000026000900060014 0x5de00020001000000040026000900060014
0x5e0002003e7000800400062000900060014 0xab05e200020001000400440066000900060014
0xac00aa05e200420001000400440066000900060014 0x2d05e200400001000c00440066000900060014
0xb505e4000200010004000000a2000900060014 0x5e6002003e7000800a000a2000900060014 0x5e8002003e70008008000a2000900060014
0xb505ea000200010004000400a6000900060014 0x2105ec002003e70008008400a6000900060014
0x20001e05ec002403e70008008400a6000900060014 0x5ee00040001000100000044000b00060014
0x5f0000403e7000100440046000b00060014 0x5f2004003e7000c00200064000b00060014 0x5f400100001000600000050000c00060014
0x5f6001003e7000600500052000c00060014 0x5f800400001000b00500058000c00060014 0x5fa004003e7000b01000150000c00060014
0xcd05fc000203e7000901000152000c00060014 0x5fe00400001000b000000c0000f00060014
0xb400b200ab060000820001000400c000c2000f00060014 0x60200080001000200000108001000060014
0x604008003e7000f00000180001100060014 0x60601000001001001800182001100060014 0x60800800001000f01800190001100060014
0x60a002000010008000000a0001300060014 0x60c008003e7000f00a000a4001300060014 0x60e000800010010008000a8001300060014
0x61000200001000900000120001400060014 0x612002003e7000901200121001400060014 0x61400010001000000080009001500060014
0x616000803e7000201080109001500060014 0x61800010001000000000021001600060014 0x61a000103e7000000200021001600060014
0x61c002003e70008008000a1001600060014 0x61e002003e7000901200121001600060014 0x620002003e7000901000121001600060014
0x62200010001000100000041001700060014 0x624000103e7000100400041001700060014 0x626004003e7000b00c000c1001700060014
0x628004003e7000b01000141001700060014 0x62a000203e7000000000006001a00060014 0x62c00020001000000040006001a00060014
0x62e00020001000000040026001a00060014 0x630000403e7000100440046001a00060014 0x632000403e7000200840086001a00060014
0x35063400800001000f00040086001a00060014 0x636000203e7000401000106001a00060014 0x638000203e7000000100012001b00060014
0x6b063a004003e7000b00000042001c00060014 0x63c03e7000100400042001c00050014 0xab063e000203e7000401000142001c00060014
0xb5064000020001000400000082001d00060014 0x64203e7000200800082001d00050014 0x644000203e7000401000102001e00060014
0x646000203e7000901000112001e00060014 0x64800040001000100000014001f00060014 0x64a000403e7000100100014001f00060014
0x64c00040001000b00100114001f00060014 0x64e000403e7000200800084002100060014 0x65000040001000200000104002200060014
0x652000403e7000201000104002200060014 0x654000403e7000201000105002200060014 0x65603e7000000100018002300050014
0x140012001b0658011003e7000800100118002300060014 0x97065a000803e7000401080119002300060014
0x65c00080001000400000028002400060014 0x65e000803e7000400200028002400060014 0x660000803e7000400280029002400060014
0x662000803e700040020002c002400060014 0x66400200001000900300038002400060014 0x66600200001000900100038002400060014
0x668000803e7001000200068002400060014 0x66a00080001001000400068002400060014 0x66c00080001000200000048002500060014
0x66e000803e7000200400048002500060014 0x670000803e7000200480049002500060014 0x672000803e700020040004a002500060014
0x67400400001000b00500058002500060014 0x67600080001000200000088002600060014 0x678000803e7000200800088002600060014
0x67a000803e7000200880089002600060014 0x67c000803e700020080008a002600060014 0x67e00200001001200a000a8002600060014
0x68000100001000800000090002700060014 0x682001003e7000800800090002700060014 0x68400800001000f01800190002700060014
0x68600200001000800000060002900060014 0x688002003e7000800400060002900060014 0x68a002003e7000800400062002900060014
0x68c004003e7000b01000140002a00060014 0x5350000001b 0x49304b60494053d053705310000001b
0x49704b60490053d053705310000001b 0x4b904940490053d053705310000001b 0x4b804b6049604940492049002ed03a902bd01a30000001b
0x4b804b6049604940492049003e903a902bd01a30000001b 0x4b804b6049604940492049002ed01a300a400a20000001b
0x2b3028300ff020e020c00fa00f80034003200080006000c000a0000001b"

/-- Packed rows of core ONEN, in chunks. -/
noncomputable def rowsONEN : List (List Nat) := [rowsONEN0, rowsONEN1, rowsONEN2, rowsONEN3, rowsONEN4, rowsONEN5, rowsONEN6, rowsONEN7, rowsONEN8, rowsONEN9, rowsONEN10, rowsONEN11, rowsONEN12, rowsONEN13, rowsONEN14, rowsONEN15, rowsONEN16, rowsONEN17, rowsONEN18, rowsONEN19, rowsONEN20, rowsONEN21, rowsONEN22, rowsONEN23, rowsONEN24, rowsONEN25, rowsONEN26]

end Minimality.H29T.SAT
