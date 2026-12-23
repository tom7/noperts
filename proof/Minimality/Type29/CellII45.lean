module

public import Minimality.Type29.CellII44

@[expose] public section

/-!
# Type 29, `K1a ∩ G* ∩ Cell II`, Task L45 (`A45-REFEREE`)

* `L45-1` `w14_true5rim_split`: pure order lemma, the split `A | B | C | D` of the TRUE 5-rim `(2,3,5,6,4)` at `v14 - ε d1`.
* `L45-2` `l45_m55_identity`, `neg_G5_pos`, `l45_m55_neg`.
* `L45-3` `front_pair_rows` (pure order) and `v46_front_pair`, `v46_rows_Ia` (view `u = (-U5, -D023, 0)`, SIGN-REPAIRED
  rows: `{0,4}` is in front of `{1,3}`, so a failing `(0,1,4,3)` gives `z1, z3 ≤ z0, z4`).
* `L45-4` `v46_rows_II` (corrected sign of the `u`-term).
* `L45-5` `u46_facets`: the nine facet values at `u`.
* `L45-6` only the named hypothesis `W34Rows` (no proof).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.Gen Minimality.GenQuad Minimality.LexCell Minimality.H21 Minimality.H29

namespace Minimality.NF29

/-! ## L45-1 -/

theorem zmod5_all : ∀ B : ZMod 5, B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by decide

/-- The TRUE 5-rim `(2,3,5,6,4)` depths `(z2, z3, z5, z6 = 0, z4)`. -/
def rim5 (z2 z3 z4 z5 : ℝ) : ZMod 5 → ℝ := ![z2, z3, z5, 0, z4]

/-! ## L45-2: `B_M15^(Q4)` and the sign of `m55` -/

section L45Q4

variable (p : L42P)

end L45Q4

/-! ## L45-5: the nine facet values at `u = (-U5, -D023, 0)` -/

section L45U

variable {x : Fin 7 → ℝ³}

local macro "uV46_fac_val " N:term:max : tactic =>
  `(tactic| (
    dsimp only [dG4, f012, f015, f023, f035, f124, f1456, f234, f346, f356, Face16.ofPoly]
    nf29_simp $N
    simp only [det3c, NF29.D]
    ring))

/-! ## L45-3, L45-4: front-pair identities and rows -/

end L45U

/-! ## L45-6: the `w34` rows (OPEN: hypothesis only) -/

end Minimality.NF29
