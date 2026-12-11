module

public import Minimality.SeamRouteFrame
public import Minimality.Type24A1Tie

@[expose] public section

set_option autoImplicit false

namespace Minimality.SeamRoute4

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame
  Minimality.T24.M4 Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute
  Minimality.SeamRoute2 Minimality.T24.ResidueRows Minimality.TailFlipFacet Minimality.SeamRoute3 Minimality.T24.A1

/-- `seam_route''` with `hM` replaced by the five pieces it uses (so it can be applied to `-x`). -/
theorem seam_core (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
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
    (LA : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → SeamLitsA' x F s t)
    (LB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫ → SeamLitsB' x F s t)
    (hC : ¬ SeamCaseCp x) :
    IsRupert (univ.image x) := by
  have hs : 0 < s := by linarith
  have hK1 : K1 x < 0 := K1_neg F hs1 ht hx3 hd hQ
  by_cases hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫
  · have L := LB hB
    obtain ⟨ht1, pc1, pc2⟩ := caseB_derived F hs1 ht hx3 hb hg hnf hD hd L.p2a
    have fA53 := fA53_of F hx3 hs ht1
    have fB53 := fB53_of F hx3 hs ht1
    have fE53 := fE53_of F hx3 ht1
    have pc0 := pc0_of F hx3 hs ht1 hD hK1
    have z64 := seam53_z6_lt_z4 F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hB L.p2a
    have z63 := seam53_z6_lt_z3 F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hB L.p2b
    have z16 := seam53_z1_lt_z6 F hO hs1 ht hx3 hb hg h5 h60 ha56 h30 h40' hB L.p3
    have z26 := seam53_z2_lt_z6 F hO hs1 ht hx3 hb hg h5 h60 h30 h43 hB L.p4
    refine isRupert_seam53 F fA53 fB53 fE53 L.fF53 pc0 pc1 pc2 ?_ ?_ ?_ ?_
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
  · push Not at hB
    have L := LA hB
    have z24 : ⟪x 2, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ := by
      by_contra h
      exact hC ⟨hB, not_lt.1 h⟩
    have z50 := seam34_z5_lt_z0' F hs ht hx3 hb hg h5 h60 ha5 ha56 h40'
    have z56 := seam34_z5_lt_z6' F hs ht hx3 hb hg h5 h60 ha5 ha56 h40' h43
    have z26 := seam34_z2_lt_z6 F hO hs1 ht hx3 hb hg h5 h60 ha5 h43 hd L.p1
    have z20 := seam34_z2_lt_z0 F hO hs1 ht hx3 hb hg h5 h60 ha5 h43 hd
      (fun α β hq => ⟨L.p1 α β hq, L.p1mu α β hq⟩)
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


/-! ### Point reflection -/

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

/-- `seam_route''` without the orientation hypothesis `0 < Delta x`. -/
theorem seam_route''' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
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
    (LA : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → SeamLitsA' x F s t)
    (LB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫ → SeamLitsB' x F s t)
    (hC : ¬ SeamCaseCp x) :
    IsRupert (univ.image x) := by
  obtain ⟨⟨hO, hH, _, _, _, ht, hx3, _⟩, hb⟩ := hM
  have hnf : ¬ Minimality.T24.Z0.FacetCellF F := hH.1.2.1
  rcases lt_or_gt_of_ne (Delta_ne F) with hneg | hpos
  swap
  · exact seam_core x F s t hO hnf ht hx3 hb hg h5 h60 ha5 ha56 h30 h43 h40' hd hs1 hpos hS hQ
      LA LB hC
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
  have hFn : ¬ Minimality.T24.Z0.FacetCellF (facNeg F) := by
    rintro ⟨k, u, hu, hn⟩
    apply hnf
    refine ⟨k, -u, ?_, ?_⟩
    · simpa [facNeg, inner_neg_left, inner_neg_right] using hu
    · intro s' hs'
      simpa [facNeg, inner_neg_left, inner_neg_right] using hn s' hs'
  refine seam_core x' (facNeg F) s t ?_ hFn ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  · intro h
    have h' : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ := by
      simp only [x', i1, i2] at h; exact h
    have L := LA h'
    refine ⟨fun α β hq => ?_, fun α β hq => ?_⟩
    · rw [e53]; exact L.p1 α β (hq_of α β hq)
    · rw [e53]; exact L.p1mu α β (hq_of α β hq)
  · intro h
    have h' : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫ := by
      simp only [x', i1, i2] at h; exact h
    have L := LB h'
    refine ⟨?_, fun α β hq => ?_, fun α β hq => ?_, fun α β hq => ?_, fun α β hq => ?_⟩
    · have := L.fF53
      simp only [facNeg, x', i1]; exact this
    · rw [e53]; exact L.p2a α β (hq_of α β hq)
    · rw [e53]; exact L.p2b α β (hq_of α β hq)
    · rw [e53]; exact L.p3 α β (hq_of α β hq)
    · rw [e53]; exact L.p4 α β (hq_of α β hq)
  · rintro ⟨a, b⟩
    apply hC
    simp only [x', i1, i2] at a b
    exact ⟨a, b⟩

end Minimality.SeamRoute4
