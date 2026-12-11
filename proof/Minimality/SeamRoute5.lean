module

public import Minimality.SeamRouteOrient
public import Minimality.SeamCerts3

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.SeamRoute5

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame
  Minimality.T24.M4 Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute
  Minimality.SeamRoute2 Minimality.T24.ResidueRows Minimality.TailFlipFacet Minimality.SeamRoute3
  Minimality.SeamRoute4 Minimality.Seam311 Minimality.Seam316 Minimality.T24.A1

/-! ### Literal bundles (fields are disjunctions of certificate families) -/

/-- Case A' (`z5 < z4`, `z2 < z4` at view 34): per-fact disjunctions of certificate families.
`z26`: P1 | P1_h21 (with the facet fact `h21`) | P1c.
`z20`: P1 (+ `dl <= m43`) | P1_h21 (+ `dl <= h21m43`) | T5 Bc | T5 Cc (+ `(s-1) beta < 1`). -/
structure SeamLitsA5 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  z26 :
    (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → (D53 x s t β α).Lits) ∨
    (⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ ∧
      ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → H21Lits (D53 x s t β α)) ∨
    (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      PcLits (D53 x s t β α) (p1T (D53 x s t β α)))
  z20 :
    (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      (D53 x s t β α).Lits ∧ (D53 x s t β α).dl ≤ (D53 x s t β α).m43) ∨
    (⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ ∧
      ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
        H21Lits (D53 x s t β α) ∧ (D53 x s t β α).dl ≤ h21m43 (D53 x s t β α)) ∨
    (⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ ∧
      ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
        X5Lits (D53 x s t β α)
          ⟨-((s - 1) * β ^ 2), -((s - 1) * α ^ 2), t, 2 * (s - 1) * α * β, (t - s + 1) * α⟩) ∨
    (⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ ∧
      (∀ β α : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → (s - 1) * β < 1) ∧
      ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
        X5Lits (D53 x s t β α)
          ⟨-((s - 1) * β * (1 - (s - 1) * β)), (s - 1) ^ 2 * α ^ 2, t ^ 2,
            -((s - 1) * α * (2 * (s - 1) * β - 1)), -(2 * t * (s - 1) * α)⟩)

/-- Case B (`z4 <= z5`): as in `seam_route'''`. -/
abbrev SeamLitsB5 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  SeamLitsB' x F s t

/-- Case C' (`z5 < z4 <= z2`): view 53 with the Cp (z6<z4, z6<z3) and C4 (z1<z6, z2<z6) families. -/
structure SeamLitsC5 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  fF53 : 0 < ⟪F.N 5, x 3 - x 5⟫
  h21 : ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫
  p2a : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    CpLits (D53 x s t β α) (p2T (D53 x s t β α) β (1 - α) 0)
  p2b : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    CpLits (D53 x s t β α) (p2T (D53 x s t β α) (s * β) (1 - s * α) t)
  p3 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    C4Lits (D53 x s t β α) (p2T (D53 x s t β α) (D53 x s t β α).e (D53 x s t β α).L2
      (-(D53 x s t β α).q1))
  p4 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    C4Lits (D53 x s t β α) (p2T (D53 x s t β α) (D53 x s t β α).c6
      ((D53 x s t β α).d5 - (D53 x s t β α).d0) (-(D53 x s t β α).d0))

/-- `1 < t` and `pc1`, `pc2` from only the literal `dl < d0` (as `caseB_derived`, with a generic
`dl < d0` input, so it serves case B (`P2Lits`) and case C' (`CpLits`)). -/
theorem case_derived {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs1 : 1 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb : 1 < b3 x) (hg : gdet x = 0)
    (hnf : ¬ Minimality.T24.Z0.FacetCellF F) (hD : 0 < Delta x) (hd : 1 < frameY x 1 0 2 6 5 0)
    (hdl : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      (D53 x s t β α).dl < (D53 x s t β α).d0) :
    1 < t ∧ 0 < det3 (x 3 - x 2) (x 1 - x 6) (x 3 - x 5) ∧
      0 < det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5) := by
  have hs : 0 < s := by linarith
  have H := facts_of_fac F hs ht hx3
  have D := fd_of F hx3
  obtain ⟨c1, c2, c3⟩ := coords3 F hs ht hx3
  have hgq := gdet_eq F hs ht hx3
  have hid_t := t_id c1 c2 c3 (by rw [← hgq]; exact hg)
  obtain ⟨hA6, hF1⟩ := facts_poly H
  have hid := d0_eq c1 c2 c3 hid_t
  have hb' : 1 < frameY x 1 0 2 6 3 1 := hb
  have hDv : 0 < frameY x 1 0 2 6 5 1 * (frameY x 1 0 2 6 3 0 + frameY x 1 0 2 6 3 2)
      - (frameY x 1 0 2 6 3 1 - 1) * (frameY x 1 0 2 6 5 0 + frameY x 1 0 2 6 5 2 - 1) := by
    rw [Dv_eq c1 c2 c3]; nlinarith [mul_pos hs hA6, D.c6]
  have ht1 : 1 < t := by
    obtain ⟨α, β, hβ, hq⟩ := seam_decomp F hb hg
    have hlt : fDl (frameY x 1 0 2 6 3 0) (frameY x 1 0 2 6 3 1) (frameY x 1 0 2 6 3 2)
        (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2) <
        frameY x 1 0 2 6 3 0 + frameY x 1 0 2 6 3 1 + frameY x 1 0 2 6 3 2 - 1 :=
      hdl α β hq
    unfold fDl at hlt
    rw [hid] at hlt
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) hDv.le]
  refine ⟨ht1, ?_, ?_⟩
  · rw [D.pc1]
    refine mul_pos hD (pc1_pos c1 c2 c3 ht1.le hA6 D.c6 hs H.p30 hb' H.p32 hF1 hid)
  · rw [D.pc2, pc2_id hid_t]
    refine mul_pos hD (mul_pos (sub_pos.2 ht1) ?_)
    obtain ⟨-, -, -, h5⟩ := Minimality.NotFacetBundle.notFacet_bundle F hs ht hx3 hnf
    have h4 : 0 < dD (frameY x 1 0 2 6) 4 := H.d4
    rw [dD_formula H] at h4 h5
    rw [dD_formula H] at h5
    have y0 : frameY x 1 0 2 6 0 = ![1, 0, 0] := H.hY0
    have y00 : frameY x 1 0 2 6 0 0 = 1 := by simp [y0]
    have y01 : frameY x 1 0 2 6 0 1 = 0 := by simp [y0]
    have y02 : frameY x 1 0 2 6 0 2 = 0 := by simp [y0]
    rw [y00, y01, y02] at h5
    exact Dva2_pos hs1 hA6 H.p40 D.he D.hf hd
      (by linarith [H.p32] : 0 < frameY x 1 0 2 6 3 1 + frameY x 1 0 2 6 3 2 - 1) h4 (by linarith [h5])

/-- The positively oriented route. -/
theorem seam_core5 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hO : Minimality.H24K.SAT.OB1 x) (hnf : ¬ Minimality.T24.Z0.FacetCellF F) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb : 1 < b3 x)
    (hg : gdet x = 0) (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h30 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 3, x 3 - x 2⟫)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s)
    (hD : 0 < Delta x)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (LA : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → ⟪x 2, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ →
      SeamLitsA5 x F s t)
    (LB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫ → SeamLitsB5 x F s t)
    (LC : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫ →
      SeamLitsC5 x F s t) :
    IsRupert (univ.image x) := by
  have hs : 0 < s := by linarith
  have hK1 : K1 x < 0 := K1_neg F hs1 ht hx3 hd hQ
  have fA53 := fA53_of F hx3 hs
  have fB53 := fB53_of F hx3 hs
  have fE53 := fE53_of F hx3
  by_cases hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫
  · have L := LB hB
    obtain ⟨ht1, pc1, pc2⟩ := caseB_derived F hs1 ht hx3 hb hg hnf hD hd L.p2a
    have pc0 := pc0_of F hx3 hs ht1 hD hK1
    have z64 := seam53_z6_lt_z4 F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hB L.p2a
    have z63 := seam53_z6_lt_z3 F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hB L.p2b
    have z16 := seam53_z1_lt_z6 F hO hs1 ht hx3 hb hg h5 h60 ha56 h30 h40' hB L.p3
    have z26 := seam53_z2_lt_z6 F hO hs1 ht hx3 hb hg h5 h60 h30 h43 hB L.p4
    refine isRupert_seam53 F (fA53 ht1) (fB53 ht1) (fE53 ht1) L.fF53 pc0 pc1 pc2 ?_ ?_ ?_ ?_
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
  · push Not at hB
    by_cases hC : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫
    · -- case C'
      have L := LC hB hC
      obtain ⟨ht1, pc1, pc2⟩ := case_derived F hs1 ht hx3 hb hg hnf hD hd
        (fun α β hq => (L.p2a α β hq).2.1)
      have pc0 := pc0_of F hx3 hs ht1 hD hK1
      have z64 := seam53_z6_lt_z4_Cp F hO hs1 hx3 hb hg h5 h60 ha5 h43 L.h21 h40' hC L.p2a
      have z63 := seam53_z6_lt_z3_Cp F hO hs1 hx3 hb hg h5 h60 ha5 h43 L.h21 h40' hC L.p2b
      have z16 := seam53_z1_lt_z6_Cp F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hC L.p3
      have z26 := seam53_z2_lt_z6_Cp F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hC hd L.p4
      refine isRupert_seam53 F (fA53 ht1) (fB53 ht1) (fE53 ht1) L.fF53 pc0 pc1 pc2 ?_ ?_ ?_ ?_
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
    · -- case A'
      push Not at hC
      have L := LA hB hC
      have z50 := seam34_z5_lt_z0' F hs ht hx3 hb hg h5 h60 ha5 ha56 h40'
      have z56 := seam34_z5_lt_z6' F hs ht hx3 hb hg h5 h60 ha5 ha56 h40' h43
      have z26 : ⟪x 2, x 4 - x 3⟫ < ⟪x 6, x 4 - x 3⟫ := by
        rcases L.z26 with h | ⟨h21, h⟩ | h
        · exact seam34_z2_lt_z6 F hO hs1 ht hx3 hb hg h5 h60 ha5 h43 hd h
        · exact seam34_z2_lt_z6_h21 F hO hs1 ht hx3 hb hg h5 h60 ha5 h43 h21 hd h
        · exact seam34_z2_lt_z6_c F hO hs1 hx3 hb hg h5 h60 ha5 ha56 hB.le h
      have z20 : ⟪x 2, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫ := by
        rcases L.z20 with h | ⟨h21, h⟩ | ⟨h21, h⟩ | ⟨h21, hc, h⟩
        · exact seam34_z2_lt_z0 F hO hs1 ht hx3 hb hg h5 h60 ha5 h43 hd h
        · exact seam34_z2_lt_z0_h21 F hO hs1 ht hx3 hb hg h5 h60 ha5 h43 h21 hd h
        · exact seam34_z2_lt_z0_Bc F hO hs1 hx3 hb hg h5 h60 ha5 h21 h40' hB.le h
        · exact seam34_z2_lt_z0_Cc F hO hs1 hx3 hb hg h5 h60 ha5 h21 h40' hC.le hc h
      refine isRupert_seam34 F (fA34_of F hx3 hs1 ht) (fB34_of F hx3 hs1 ht) (fC34_of F hx3 hs1)
        (fF34_of F hs1 ht hx3 hS) (pa0_of F hx3 hs1 ht hD hK1) (pa1_of F hx3 hs1 hD hK1)
        (pa2_of F hx3 hs1 ht hD hK1) (pb0_of F hx3 hs1 hD) (pb1_of F hx3 hs1 hD)
        (pb2_of F hx3 hs1 hD hK1) ?_ ?_ ?_ ?_ ?_ ?_
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith


/-! ### Point reflection (private copies from `SeamRouteOrient`) -/

private theorem frameY_neg_eq' {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) :
    frameY (fun i => -x i) 1 0 2 6 = frameY x 1 0 2 6 := by
  have hE' : frameE (fun i => -x i) 1 0 2 6 = -frameE x 1 0 2 6 := by
    ext i c; simp [frameE]; ring
  have hinv : (-frameE x 1 0 2 6)⁻¹ = -(frameE x 1 0 2 6)⁻¹ :=
    Matrix.inv_eq_left_inv (by
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE))
  ext i j
  dsimp [frameY]
  have hx_eq : -(x i).ofLp - -(x 1).ofLp = -((x i).ofLp - (x 1).ofLp) := by abel
  rw [hE', hinv, hx_eq, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]

private theorem Delta_neg (x : Fin 7 → ℝ³) : Delta (fun i => -x i) = -Delta x := by
  simp [Delta, det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring

private theorem Delta_ne {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Delta x ≠ 0 := by
  have T := type24OfFac F
  have h : Delta x = det24 x := by
    simp [Delta, det24, vol3, det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring
  rw [h]; exact T.det_ne

private theorem i1 (a b c : ℝ³) : ⟪-a, -b - -c⟫ = ⟪a, b - c⟫ := by
  simp only [inner_sub_right, inner_neg_left, inner_neg_right]; ring

private theorem i2 (a b c d : ℝ³) : ⟪-a - -b, -c - -d⟫ = ⟪a - b, c - d⟫ := by
  simp only [inner_sub_right, inner_sub_left, inner_neg_left, inner_neg_right]; ring

private theorem q45_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (h : Minimality.T24.Q45.Q45HalfHyp (facNeg F) s t) : Minimality.T24.Q45.Q45HalfHyp F s t := by
  have hd1 : det3 (-x 5 - -x 6) (-x 2 - -x 6) (-x 4 - -x 6) =
      -det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) := by
    simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring
  have hd2 : det3 (-x 0 - -x 1) (-x 2 - -x 1) (-x 6 - -x 1) =
      -det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
    simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring
  have hi : ∀ u v : ℝ³, ⟪-F.N 5, -u - -v⟫ = ⟪F.N 5, u - v⟫ := fun u v => i1 _ _ _
  unfold Minimality.T24.Q45.Q45HalfHyp at h ⊢
  dsimp [facNeg] at h
  rw [hd1, hd2] at h
  simp only [hi, neg_mul_neg, neg_eq_zero] at h
  exact h

/-- **The seam route, version 5**: seam_route''' without `¬ SeamCaseCp`; the literal bundles are
per-case disjunctions of certificate families (`SeamLitsA5`, `SeamLitsB5`, `SeamLitsC5`). -/
theorem seam_route5 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hM : MidShape x F s t) (hg : gdet x = 0) (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h30 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 3, x 3 - x 2⟫)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (LA : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → ⟪x 2, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ →
      SeamLitsA5 x F s t)
    (LB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫ → SeamLitsB5 x F s t)
    (LC : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫ →
      SeamLitsC5 x F s t) :
    IsRupert (univ.image x) := by
  obtain ⟨⟨hO, hH, _, _, _, ht, hx3, _⟩, hb⟩ := hM
  have hnf : ¬ Minimality.T24.Z0.FacetCellF F := hH.1.2.1
  rcases lt_or_gt_of_ne (Delta_ne F) with hneg | hpos
  swap
  · exact seam_core5 x F s t hO hnf ht hx3 hb hg h5 h60 ha5 ha56 h30 h43 h40' hd hs1 hpos hS hQ
      LA LB LC
  refine isRupert_neg _ ?_
  let x' : Fin 7 → ℝ³ := fun i => -x i
  have himg : (univ.image x).image Neg.neg = univ.image x' := by ext v; simp [x']
  rw [himg]
  have hY : frameY x' 1 0 2 6 = frameY x 1 0 2 6 := frameY_neg_eq' (frameE_det_ne F)
  have e53 : ∀ β α : ℝ, D53 x' s t β α = D53 x s t β α := by
    intro β α; unfold D53; rw [hY]
  have hq_of : ∀ α β : ℝ, x' 4 - x' 0 = α • (x' 6 - x' 0) + β • (x' 3 - x' 2) →
      x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) := by
    intro α β hq
    simp only [x'] at hq
    linear_combination (norm := module) -hq
  -- transport of a family of literals
  have tr : ∀ P : ℝ → ℝ → P1Data → Prop,
      (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → P α β (D53 x s t β α)) →
      ∀ α β : ℝ, x' 4 - x' 0 = α • (x' 6 - x' 0) + β • (x' 3 - x' 2) → P α β (D53 x' s t β α) := by
    intro P h α β hq
    rw [e53]; exact h α β (hq_of α β hq)
  have h21tr : ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ → ⟪x' 2, x' 0 - x' 6⟫ ≤ ⟪x' 1, x' 0 - x' 6⟫ := by
    intro h; simp only [x', i1]; exact h
  have hFn : ¬ Minimality.T24.Z0.FacetCellF (facNeg F) := by
    rintro ⟨k, u, hu, hn⟩
    apply hnf
    refine ⟨k, -u, ?_, ?_⟩
    · simpa [facNeg, inner_neg_left, inner_neg_right] using hu
    · intro s' hs'
      simpa [facNeg, inner_neg_left, inner_neg_right] using hn s' hs'
  refine seam_core5 x' (facNeg F) s t ?_ hFn ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨a, b, c⟩ := hO
    refine ⟨?_, ?_, ?_⟩ <;> simp only [x', i2] <;> assumption
  · simp only [x']; linear_combination (norm := module) -hx3
  · unfold b3; rw [hY]; exact hb
  · unfold gdet; rw [hY]; exact hg
  · simp only [x', i1, i2] at h5 ⊢; exact h5
  · simp only [x', i1, i2] at h60 ⊢; exact h60
  · simp only [x', i1, i2] at ha5 ⊢; exact ha5
  · simp only [x', i1, i2] at ha56 ⊢; exact ha56
  · simp only [x', i1, i2] at h30 ⊢; exact h30
  · simp only [x', i1, i2] at h43 ⊢; exact h43
  · simp only [x', i1, i2] at h40' ⊢; exact h40'
  · rw [hY]; exact hd
  · exact hs1
  · rw [show x' = fun i => -x i from rfl, Delta_neg]; linarith
  · rw [hY]; exact hS
  · intro h; exact hQ (q45_neg F s t h)
  · intro h1 h2
    have h1' : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ := by
      simp only [x', i1, i2] at h1; exact h1
    have h2' : ⟪x 2, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ := by
      simp only [x', i1, i2] at h2; exact h2
    have L := LA h1' h2'
    refine ⟨?_, ?_⟩
    · rcases L.z26 with h | ⟨h21, h⟩ | h
      · exact Or.inl (tr (fun _ _ D => D.Lits) h)
      · exact Or.inr (Or.inl ⟨h21tr h21, tr (fun _ _ D => H21Lits D) h⟩)
      · exact Or.inr (Or.inr (tr (fun _ _ D => PcLits D (p1T D)) h))
    · rcases L.z20 with h | ⟨h21, h⟩ | ⟨h21, h⟩ | ⟨h21, hc, h⟩
      · exact Or.inl (tr (fun _ _ D => D.Lits ∧ D.dl ≤ D.m43) h)
      · exact Or.inr (Or.inl ⟨h21tr h21, tr (fun _ _ D => H21Lits D ∧ D.dl ≤ h21m43 D) h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h21tr h21, tr (fun α β D => X5Lits D
          ⟨-((s - 1) * β ^ 2), -((s - 1) * α ^ 2), t, 2 * (s - 1) * α * β, (t - s + 1) * α⟩) h⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨h21tr h21, fun β α hq => hc β α (hq_of α β hq), ?_⟩))
        exact tr (fun α β D => X5Lits D
          ⟨-((s - 1) * β * (1 - (s - 1) * β)), (s - 1) ^ 2 * α ^ 2, t ^ 2,
            -((s - 1) * α * (2 * (s - 1) * β - 1)), -(2 * t * (s - 1) * α)⟩) h
  · intro h
    have h' : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫ := by
      simp only [x', i1, i2] at h; exact h
    have L := LB h'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := L.fF53
      simp only [facNeg, x', i1]; exact this
    · exact tr (fun α β D => P2Lits D (p2T D β (1 - α) 0)) L.p2a
    · exact tr (fun α β D => P2Lits D (p2T D (s * β) (1 - s * α) t)) L.p2b
    · exact tr (fun _ _ D => P3Lits D) L.p3
    · exact tr (fun _ _ D => P4Lits D) L.p4
  · intro h1 h2
    have h1' : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ := by
      simp only [x', i1, i2] at h1; exact h1
    have h2' : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫ := by
      simp only [x', i1, i2] at h2; exact h2
    have L := LC h1' h2'
    refine ⟨?_, h21tr L.h21, ?_, ?_, ?_, ?_⟩
    · have := L.fF53
      simp only [facNeg, x', i1]; exact this
    · exact tr (fun α β D => CpLits D (p2T D β (1 - α) 0)) L.p2a
    · exact tr (fun α β D => CpLits D (p2T D (s * β) (1 - s * α) t)) L.p2b
    · exact tr (fun _ _ D => C4Lits D (p2T D D.e D.L2 (-D.q1))) L.p3
    · exact tr (fun _ _ D => C4Lits D (p2T D D.c6 (D.d5 - D.d0) (-D.d0))) L.p4

/-! ### Satisfiability at exact shapes (frame form; the facet literal `h21` and `fF53` are not frame data) -/

example : -- A' (z26 and z20 via P1_h21), shape s208seamR6P9001_000000
    let p : ℝ := 14935200715285790576397 / 17612703184437500000000
    let q : ℝ := 367864338275670326127909 / 281803250951000000000000
    let r : ℝ := 1642300750032550562266239 / 281803250951000000000000
    let a : ℝ := 36101 / 62500
    let b : ℝ := 113497 / 1000000
    let c : ℝ := 2903387 / 1000000
    let d : ℝ := 1073187 / 1000000
    let e : ℝ := 255033 / 1000000
    let f : ℝ := 267957 / 500000
    let s : ℝ := 1157547 / 1000000
    let t : ℝ := 1297250000000 / 281803250951
    let β : ℝ := 281803250951000000 / 758267507728577197
    let α : ℝ := 559243274429000000 / 758267507728577197
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    H21Lits (ofFrame p q r d e f s t β α) ∧ H21Lits (ofFrame p q r d e f s t β α) ∧ (ofFrame p q r d e f s t β α).dl ≤ h21m43 (ofFrame p q r d e f s t β α) := by
  intro p q r a b c d e f s t β α
  simp only [CpLits, C4Lits, H21Lits, PcLits, X5Lits, p1T, p2T, h21DP, h21N, h21m21, h21m43, h21m60, pcO, pcB, pch, pc56, pc60,
    cpC11, cpmC, cpmha, cpK, cpm0, cpm1, cpDC, cpN, cpnu2, cpm43,
    c4rr, c4w, c4u, c4k, c4c0, c4c1, c4h0, c4h1, c4m0, c4m1, c4N, c4Dn, c4n, c4mha, c4m43,
    ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.U22, P1Data.U23,
    P1Data.nu, P1Data.mha, sdf, sL1, spr, sKe, sKf, skB, sa1, p, q, r, d, e, f, s, t, β, α]
  norm_num

example : -- A' (z26 via P1c), shape 000000
    let p : ℝ := 14935200715285790576397 / 17612703184437500000000
    let q : ℝ := 367864338275670326127909 / 281803250951000000000000
    let r : ℝ := 1642300750032550562266239 / 281803250951000000000000
    let a : ℝ := 36101 / 62500
    let b : ℝ := 113497 / 1000000
    let c : ℝ := 2903387 / 1000000
    let d : ℝ := 1073187 / 1000000
    let e : ℝ := 255033 / 1000000
    let f : ℝ := 267957 / 500000
    let s : ℝ := 1157547 / 1000000
    let t : ℝ := 1297250000000 / 281803250951
    let β : ℝ := 281803250951000000 / 758267507728577197
    let α : ℝ := 559243274429000000 / 758267507728577197
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    PcLits (ofFrame p q r d e f s t β α) (p1T (ofFrame p q r d e f s t β α)) := by
  intro p q r a b c d e f s t β α
  simp only [CpLits, C4Lits, H21Lits, PcLits, X5Lits, p1T, p2T, h21DP, h21N, h21m21, h21m43, h21m60, pcO, pcB, pch, pc56, pc60,
    cpC11, cpmC, cpmha, cpK, cpm0, cpm1, cpDC, cpN, cpnu2, cpm43,
    c4rr, c4w, c4u, c4k, c4c0, c4c1, c4h0, c4h1, c4m0, c4m1, c4N, c4Dn, c4n, c4mha, c4m43,
    ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.U22, P1Data.U23,
    P1Data.nu, P1Data.mha, sdf, sL1, spr, sKe, sKf, skB, sa1, p, q, r, d, e, f, s, t, β, α]
  norm_num

example : -- C' P2a+P2b (CpLits) at shape 000001
    let p : ℝ := 255170125353915871389779 / 274172422181000000000000
    let q : ℝ := 358857390593027310589869 / 274172422181000000000000
    let r : ℝ := 1547177890027832003044919 / 274172422181000000000000
    let a : ℝ := 594253 / 1000000
    let b : ℝ := 112883 / 1000000
    let c : ℝ := 2808233 / 1000000
    let d : ℝ := 135791 / 125000
    let e : ℝ := 257111 / 1000000
    let f : ℝ := 13203 / 25000
    let s : ℝ := 1146803 / 1000000
    let t : ℝ := 1257684500000 / 274172422181
    let β : ℝ := 274172422181000000 / 750201256274437343
    let α : ℝ := 559562034483500000 / 750201256274437343
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    CpLits (ofFrame p q r d e f s t β α) (p2T (ofFrame p q r d e f s t β α) β (1 - α) 0) ∧ CpLits (ofFrame p q r d e f s t β α) (p2T (ofFrame p q r d e f s t β α) (s * β) (1 - s * α) t) := by
  intro p q r a b c d e f s t β α
  simp only [CpLits, C4Lits, H21Lits, PcLits, X5Lits, p1T, p2T, h21DP, h21N, h21m21, h21m43, h21m60, pcO, pcB, pch, pc56, pc60,
    cpC11, cpmC, cpmha, cpK, cpm0, cpm1, cpDC, cpN, cpnu2, cpm43,
    c4rr, c4w, c4u, c4k, c4c0, c4c1, c4h0, c4h1, c4m0, c4m1, c4N, c4Dn, c4n, c4mha, c4m43,
    ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.U22, P1Data.U23,
    P1Data.nu, P1Data.mha, sdf, sL1, spr, sKe, sKf, skB, sa1, p, q, r, d, e, f, s, t, β, α]
  norm_num

example : -- C' P3+P4 (C4Lits) at shape 000975
    let p : ℝ := 2429302229252782702089 / 2354930344217500000000
    let q : ℝ := 258669586881812898578119 / 235493034421750000000000
    let r : ℝ := 645074262628164590240571 / 235493034421750000000000
    let a : ℝ := 9329 / 10000
    let b : ℝ := 50159 / 1000000
    let c : ℝ := 1988931 / 1000000
    let d : ℝ := 263507 / 250000
    let e : ℝ := 495577 / 1000000
    let f : ℝ := 38543 / 250000
    let s : ℝ := 303743 / 250000
    let t : ℝ := 1971990000000 / 941972137687
    let β : ℝ := 235493034421750000 / 462061693017462441
    let α : ℝ := 91311520842250000 / 154020564339154147
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    C4Lits (ofFrame p q r d e f s t β α) (p2T (ofFrame p q r d e f s t β α) (ofFrame p q r d e f s t β α).e (ofFrame p q r d e f s t β α).L2 (-(ofFrame p q r d e f s t β α).q1)) ∧ C4Lits (ofFrame p q r d e f s t β α) (p2T (ofFrame p q r d e f s t β α) (ofFrame p q r d e f s t β α).c6 ((ofFrame p q r d e f s t β α).d5 - (ofFrame p q r d e f s t β α).d0) (-(ofFrame p q r d e f s t β α).d0)) := by
  intro p q r a b c d e f s t β α
  simp only [CpLits, C4Lits, H21Lits, PcLits, X5Lits, p1T, p2T, h21DP, h21N, h21m21, h21m43, h21m60, pcO, pcB, pch, pc56, pc60,
    cpC11, cpmC, cpmha, cpK, cpm0, cpm1, cpDC, cpN, cpnu2, cpm43,
    c4rr, c4w, c4u, c4k, c4c0, c4c1, c4h0, c4h1, c4m0, c4m1, c4N, c4Dn, c4n, c4mha, c4m43,
    ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.U22, P1Data.U23,
    P1Data.nu, P1Data.mha, sdf, sL1, spr, sKe, sKf, skB, sa1, p, q, r, d, e, f, s, t, β, α]
  norm_num

example : -- C' joint trial: P2a+P2b at shape 000975
    let p : ℝ := 2429302229252782702089 / 2354930344217500000000
    let q : ℝ := 258669586881812898578119 / 235493034421750000000000
    let r : ℝ := 645074262628164590240571 / 235493034421750000000000
    let a : ℝ := 9329 / 10000
    let b : ℝ := 50159 / 1000000
    let c : ℝ := 1988931 / 1000000
    let d : ℝ := 263507 / 250000
    let e : ℝ := 495577 / 1000000
    let f : ℝ := 38543 / 250000
    let s : ℝ := 303743 / 250000
    let t : ℝ := 1971990000000 / 941972137687
    let β : ℝ := 235493034421750000 / 462061693017462441
    let α : ℝ := 91311520842250000 / 154020564339154147
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    CpLits (ofFrame p q r d e f s t β α) (p2T (ofFrame p q r d e f s t β α) β (1 - α) 0) ∧ CpLits (ofFrame p q r d e f s t β α) (p2T (ofFrame p q r d e f s t β α) (s * β) (1 - s * α) t) := by
  intro p q r a b c d e f s t β α
  simp only [CpLits, C4Lits, H21Lits, PcLits, X5Lits, p1T, p2T, h21DP, h21N, h21m21, h21m43, h21m60, pcO, pcB, pch, pc56, pc60,
    cpC11, cpmC, cpmha, cpK, cpm0, cpm1, cpDC, cpN, cpnu2, cpm43,
    c4rr, c4w, c4u, c4k, c4c0, c4c1, c4h0, c4h1, c4m0, c4m1, c4N, c4Dn, c4n, c4mha, c4m43,
    ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.U22, P1Data.U23,
    P1Data.nu, P1Data.mha, sdf, sL1, spr, sKe, sKf, skB, sa1, p, q, r, d, e, f, s, t, β, α]
  norm_num

example : -- C' joint trial: P3+P4 at shape 000001
    let p : ℝ := 255170125353915871389779 / 274172422181000000000000
    let q : ℝ := 358857390593027310589869 / 274172422181000000000000
    let r : ℝ := 1547177890027832003044919 / 274172422181000000000000
    let a : ℝ := 594253 / 1000000
    let b : ℝ := 112883 / 1000000
    let c : ℝ := 2808233 / 1000000
    let d : ℝ := 135791 / 125000
    let e : ℝ := 257111 / 1000000
    let f : ℝ := 13203 / 25000
    let s : ℝ := 1146803 / 1000000
    let t : ℝ := 1257684500000 / 274172422181
    let β : ℝ := 274172422181000000 / 750201256274437343
    let α : ℝ := 559562034483500000 / 750201256274437343
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    C4Lits (ofFrame p q r d e f s t β α) (p2T (ofFrame p q r d e f s t β α) (ofFrame p q r d e f s t β α).e (ofFrame p q r d e f s t β α).L2 (-(ofFrame p q r d e f s t β α).q1)) ∧ C4Lits (ofFrame p q r d e f s t β α) (p2T (ofFrame p q r d e f s t β α) (ofFrame p q r d e f s t β α).c6 ((ofFrame p q r d e f s t β α).d5 - (ofFrame p q r d e f s t β α).d0) (-(ofFrame p q r d e f s t β α).d0)) := by
  intro p q r a b c d e f s t β α
  simp only [CpLits, C4Lits, H21Lits, PcLits, X5Lits, p1T, p2T, h21DP, h21N, h21m21, h21m43, h21m60, pcO, pcB, pch, pc56, pc60,
    cpC11, cpmC, cpmha, cpK, cpm0, cpm1, cpDC, cpN, cpnu2, cpm43,
    c4rr, c4w, c4u, c4k, c4c0, c4c1, c4h0, c4h1, c4m0, c4m1, c4N, c4Dn, c4n, c4mha, c4m43,
    ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.U22, P1Data.U23,
    P1Data.nu, P1Data.mha, sdf, sL1, spr, sKe, sKf, skB, sa1, p, q, r, d, e, f, s, t, β, α]
  norm_num


end Minimality.SeamRoute5
