module

public import Minimality.SeamInstances
public import Minimality.SeamView53

@[expose] public section

set_option autoImplicit false

namespace Minimality.SeamRoute

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame
  Minimality.T24.M4 Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst

/-- All literal hypotheses of the seam route, one named field each.
Group 1 (facings, 8): sign of a facet normal against the view; discharged by `facing_up_of_det` /
`facing_down_of_det` from metric-free determinant literals.
Group 2 (ParPair, 9): metric-free determinant signs at the two views.
Group 3 (multiplier signs, 5 fields; each is `∀ α β, x4 - x0 = α (x6-x0) + β (x3-x2) → ...`):
closed-form multiplier sign literals (rational functions of the frame data). -/
structure SeamLits (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  -- view 34, u = x4 - x3: facings
  fA34 : 0 < ⟪F.N 0, x 4 - x 3⟫
  fB34 : 0 < ⟪F.N 1, x 4 - x 3⟫
  fC34 : 0 < ⟪F.N 2, x 4 - x 3⟫
  fF34 : 0 < ⟪F.N 5, x 4 - x 3⟫
  -- view 34: ParPair literals for the two instances
  pa0 : 0 < det3 (x 2 - x 6) (x 5 - x 6) (x 4 - x 3)
  pa1 : det3 (x 2 - x 6) (x 0 - x 5) (x 4 - x 3) < 0
  pa2 : det3 (x 2 - x 6) (x 4 - x 5) (x 4 - x 3) < 0
  pb0 : 0 < det3 (x 0 - x 5) (x 2 - x 5) (x 4 - x 3)
  pb1 : det3 (x 0 - x 5) (x 4 - x 2) (x 4 - x 3) < 0
  pb2 : det3 (x 0 - x 5) (x 6 - x 2) (x 4 - x 3) < 0
  -- view 53, u = x3 - x5: facings
  fA53 : ⟪F.N 0, x 3 - x 5⟫ < 0
  fB53 : ⟪F.N 1, x 3 - x 5⟫ < 0
  fE53 : ⟪F.N 4, x 3 - x 5⟫ < 0
  fF53 : 0 < ⟪F.N 5, x 3 - x 5⟫
  -- view 53: ParPair literals
  pc0 : det3 (x 3 - x 2) (x 6 - x 2) (x 3 - x 5) < 0
  pc1 : 0 < det3 (x 3 - x 2) (x 1 - x 6) (x 3 - x 5)
  pc2 : 0 < det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5)
  -- multiplier-sign literals (P1 at view 34; P2a, P2b, P3, P4 at view 53)
  p1 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → (D53 x s t β α).Lits
  p1mu : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    (D53 x s t β α).dl ≤ (D53 x s t β α).m43
  p2a : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    P2Lits (D53 x s t β α) (p2T (D53 x s t β α) β (1 - α) 0)
  p2b : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    P2Lits (D53 x s t β α) (p2T (D53 x s t β α) (s * β) (1 - s * α) t)
  p3 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → P3Lits (D53 x s t β α)
  p4 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → P4Lits (D53 x s t β α)

/-- Case C': `z^34_5 < z^34_4 ≤ z^34_2` at `u = x4 - x3` (not yet proved empty). -/
def SeamCaseCp (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ ∧ ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫

/-- The seam route: the 13 hypotheses of `MidG0SeamR6'`, `1 < Y_{5,0}`, `1 < s`, the literals,
and case C' excluded give Rupert. -/
theorem seam_route (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hM : MidShape x F s t) (hg : gdet x = 0) (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h30 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 3, x 3 - x 2⟫)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s)
    (L : SeamLits x F s t) (hC : ¬ SeamCaseCp x) :
    IsRupert (univ.image x) := by
  obtain ⟨⟨hO, _, _, _, _, ht, hx3, _⟩, hb⟩ := hM
  have hs : 0 < s := by linarith
  by_cases hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫
  · -- case B: view 53
    have z64 := seam53_z6_lt_z4 F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hB L.p2a
    have z63 := seam53_z6_lt_z3 F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hB L.p2b
    have z16 := seam53_z1_lt_z6 F hO hs1 ht hx3 hb hg h5 h60 ha56 h30 h40' hB L.p3
    have z26 := seam53_z2_lt_z6 F hO hs1 ht hx3 hb hg h5 h60 h30 h43 hB L.p4
    refine isRupert_seam53 F L.fA53 L.fB53 L.fE53 L.fF53 L.pc0 L.pc1 L.pc2 ?_ ?_ ?_ ?_
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
  · push Not at hB
    have z24 : ⟪x 2, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ := by
      by_contra h
      exact hC ⟨hB, not_lt.1 h⟩
    have z50 := seam34_z5_lt_z0' F hs ht hx3 hb hg h5 h60 ha5 ha56 h40'
    have z56 := seam34_z5_lt_z6' F hs ht hx3 hb hg h5 h60 ha5 ha56 h40' h43
    have z26 := seam34_z2_lt_z6 F hO hs1 ht hx3 hb hg h5 h60 ha5 h43 hd L.p1
    have z20 := seam34_z2_lt_z0 F hO hs1 ht hx3 hb hg h5 h60 ha5 h43 hd
      (fun α β hq => ⟨L.p1 α β hq, L.p1mu α β hq⟩)
    refine isRupert_seam34 F L.fA34 L.fB34 L.fC34 L.fF34 L.pa0 L.pa1 L.pa2 L.pb0 L.pb1 L.pb2
      ?_ ?_ ?_ ?_ ?_ ?_
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith

/-- The seam route as an instance of the open Prop, assuming the literals and the exclusion of
case C' for every shape of the class. -/
theorem seamR6'_of_lits
    (hL : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), MidShape x F s t →
      frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2 → 1 < s → SeamLits x F s t ∧ ¬ SeamCaseCp x)
    (hother : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), MidShape x F s t →
      ¬ (frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2 ∧ 1 < s) → gdet x = 0 →
      1 < frameY x 1 0 2 6 5 0 → IsRupert (univ.image x)) :
    MidG0SeamR6' := by
  intro x F s t hM hg h5 h60 _ _ ha5 ha56 h30 _ _ h43 h40' hd _
  by_cases hc : frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2 ∧ 1 < s
  · obtain ⟨L, hC⟩ := hL x F s t hM hc.1 hc.2
    exact seam_route x F s t hM hg h5 h60 ha5 ha56 h30 h43 h40' hd hc.2 L hC
  · exact hother x F s t hM hc hg hd

end Minimality.SeamRoute

