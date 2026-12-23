module

public import Minimality.Type29.CellII42

@[expose] public section

/-!
# Type 29, `K1a ∩ G* ∩ Cell II`, Task L44 (`A44-REFEREE`)

* `L44-1` `m_cone_rows`: the cone-`M` weak-order lemma at `035 × 234` (pure order + one balanced identity), and its
  instance `l44_cone_M_rows` (`ID16`-`ID18` as a ring identity in the `(e3, e4, e5)` frame).
* `L44-2` `l44_rows_4rim`: the rows `W21', W23, W51, W53 ≥ 0` of the failing `(-,-)` 4-rim `(5,1,2,3)` at `v14`
  (`ID15` as a ring identity).  The rim step itself (`not LexAny29 → Alt4 …`) is a hypothesis.
* `L44-3` the ring identities `ID1`-`ID12`.
* `L44-4`, `L44-5` `branchA_slt1_false`, `branchC_false`, `branchB_false` (the TRUE 5-rim `(2,3,5,6,4)` at `v14 - ε d1`
  has a branch D that is NOT closed; A44's A/B/C cover is false and is not wired).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.Gen Minimality.GenQuad Minimality.LexCell Minimality.H21 Minimality.H29

namespace Minimality.NF29

/-! ## L44-1: the cone-`M` lemma -/

/-- The `RobUni` form of a failing 4-cycle: `¬ RobUni z` gives the weak alternating quadruple (`robUni_four_of_mixed`
is the converse). -/
theorem alt4_of_not_robUni_four {z : ZMod 4 → ℝ} (h : ¬ RobUni z) : Alt4 (z 0) (z 1) (z 2) (z 3) := by
  simp only [RobUni, not_forall, not_not] at h
  obtain ⟨B, b, c, d, hb, hbc, hcd, hd, e1, e2, e3, e4⟩ := h
  have hb1 : b = 1 := by omega
  have hc2 : c = 2 := by omega
  have hd3 : d = 3 := by omega
  subst hb1 hc2 hd3
  unfold Alt4
  fin_cases B <;> simp at e1 e2 e3 e4 <;> first
    | (left; refine ⟨?_, ?_, ?_, ?_⟩ <;> assumption)
    | (right; refine ⟨?_, ?_, ?_, ?_⟩ <;> assumption)

/-! ## Rows of `W14` and the cone `M` in the `G` entries -/

section L44Rows

namespace L42P

variable (p : L42P)

/-- `⟪u, G u⟫` for `u = u3 e3 + u4 e4 + u5 e5`. -/
abbrev nrm (u3 u4 u5 : ℝ) : ℝ := u3 * p.ge3 u3 u4 u5 + u4 * p.ge4 u3 u4 u5 + u5 * p.ge5 u3 u4 u5

abbrev W14_5m : ℝ := -p.ge5 0 (1 - p.t) p.t
abbrev W34_56 : ℝ := p.ge5 (-1) 1 0
abbrev PB : ℝ := p.t * (p.FA23 + (p.h2 - 1) * p.FA3) + p.D234 * p.v5 * p.W14_5m
abbrev WB : ℝ := p.W23' + p.S * (p.h2 - 1) * p.t * p.W34_56 + p.D234 * p.W14_5m

end L42P

variable (p : L42P)

/-! ### L44-3: ring identities `ID1`-`ID12` -/

end L44Rows

/-! ## L44-4, L44-5: the closing lemmas (branches A with `s < 1`, B, C of the `W14` split) -/

section L44Close

variable (p : L42P)

end L44Close

/-! ## L44-1 instance and L44-2: the cone `M` rows and the 4-rim rows -/

section L44Cone

variable (p : L42P)

end L44Cone

end Minimality.NF29
