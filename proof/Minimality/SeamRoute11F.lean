module

public import Minimality.SeamF62
public import Minimality.SeamRoute11

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.SeamRoute11F

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame
  Minimality.T24.M4 Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute
  Minimality.SeamRoute2 Minimality.T24.ResidueRows Minimality.TailFlipFacet Minimality.SeamRoute3
  Minimality.SeamRoute4 Minimality.Seam311 Minimality.Seam316 Minimality.T24.A1
  Minimality.Seam321 Minimality.Seam333 Minimality.Seam336 Minimality.SeamRoute5
  Minimality.SeamRoute6 Minimality.Seam341 Minimality.Seam353 Minimality.Seam356
  Minimality.Seam330 Minimality.Seam337 Minimality.Seam358 Minimality.SeamGeCert
  Minimality.SeamGeBase Minimality.SeamAFull Minimality.SeamView32One
  Minimality.SeamF62 Minimality.SeamRoute11 Minimality.SeamView32Frame

/-! ### Lemma C'-Q (REPORT389): two-row certificate for `f62` in case C' -/

/-- `Q := ⟪x 3 - x 2, x 3 - x 4⟫` in the seam basis. -/
theorem row_Q {x : Fin 7 → ℝ³} {B A s t : ℝ} (C : Coord x B A s t) :
    ⟪x 3 - x 2, x 3 - x 4⟫ = (s - 1) * (B * gm x 0 0 - A * gm x 0 1) + t * gm x 0 2 := by
  rw [C.ip 3 2 3 4 (by decide) (by decide) (by decide) (by decide)]; gev

/-- Pure algebra for Lemma C'-Q:
`(s - 1) * B * f62 = (s - 1) * (A - B) * g12 + (1 - s * B) * Q` when `g13 = 0`. -/
theorem f62_caseCQ_alg {A B s t g11 g12 g13 : ℝ} (hB : 0 < B) (hAB : 0 < A - B)
    (hs : 1 < s) (hom : 0 < 1 - s * B) (h5 : g13 = 0) (h60 : 0 < g12)
    (hQ : 0 ≤ (s - 1) * (B * g11 - A * g12) + t * g13) :
    0 < (1 - s * B) * g11 - (1 - s * A) * g12 - t * g13 := by
  subst h5
  have key : (s - 1) * B * ((1 - s * B) * g11 - (1 - s * A) * g12 - t * 0) =
      (s - 1) * (A - B) * g12 + (1 - s * B) * ((s - 1) * (B * g11 - A * g12) + t * 0) := by
    ring
  have hpos : 0 < (s - 1) * B * ((1 - s * B) * g11 - (1 - s * A) * g12 - t * 0) := by
    rw [key]
    have h1 : 0 < (s - 1) * (A - B) * g12 := mul_pos (mul_pos (sub_pos.2 hs) hAB) h60
    have h2 : 0 ≤ (1 - s * B) * ((s - 1) * (B * g11 - A * g12) + t * 0) :=
      mul_nonneg hom.le hQ
    linarith
  exact (mul_pos_iff_of_pos_left (mul_pos (sub_pos.2 hs) hB)).1 hpos

/-- Coordinate-level Lemma C'-Q: `c2 : ⟪x 2 - x 4, x 3 - x 4⟫ ≤ 0` gives `Q ≥ 0`, hence `f62 > 0`. -/
theorem f62_caseCQ_coord {x : Fin 7 → ℝ³} {B A s t : ℝ} (C : Coord x B A s t)
    (hB : 0 < B) (hAB : 0 < A - B) (hs : 1 < s) (hom : 0 < 1 - s * B)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (c2 : ⟪x 2 - x 4, x 3 - x 4⟫ ≤ 0) :
    0 < ⟪x 2 - x 6, x 2 - x 3⟫ := by
  have g13 := r_h5 C h5
  have e := f62_eq C h5
  have hQ_vec : 0 ≤ ⟪x 3 - x 2, x 3 - x 4⟫ := by
    have hsplit : ⟪x 3 - x 2, x 3 - x 4⟫ = ⟪x 3 - x 4, x 3 - x 4⟫ - ⟪x 2 - x 4, x 3 - x 4⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    rw [hsplit]
    linarith [real_inner_self_nonneg (x := x 3 - x 4)]
  rw [row_Q C] at hQ_vec
  have := f62_caseCQ_alg (t := t) hB hAB hs hom g13 (r_h60 C h60) hQ_vec
  rw [e]; rw [g13] at this; linarith

/-- Frame-level Lemma C'-Q (no `N` split, no `psdMult`, no `ha5`/`ha56`/`h40p`). -/
theorem f62_caseCQ_frame {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs1 : 1 < s) (ht1 : 1 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (hD : 0 < Delta x) (hK1 : K1 x < 0)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (c2 : ⟪x 2 - x 4, x 3 - x 4⟫ ≤ 0)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t) :
    0 < ⟪x 2 - x 6, x 2 - x 3⟫ := by
  have hs : 0 < s := by linarith
  obtain ⟨B, A, C, hB, hA0, hA1⟩ := seam_base0 F hs (by linarith) hx3 hg
  have hpc0 := pc0_of F hx3 hs ht1 hD hK1
  have hDv := Dv_pos C hA0 hs ht1 hpc0
  exact f62_caseCQ_coord C hB (AB_pos F C hs ht1 hx3 hD hDv hd hQ) hs1
    (one_sub_sB_pos F C hD hDv) h5 h60 c2

/-- Case C' closer with no `hC`/`psdMult` split and no `ha5`/`ha56`/`h40p`. -/
theorem isRupert_seam32_of_Cp''' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hM : MidShape x F s t) (hg : gdet x = 0)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s) (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (hD : 0 < Delta x) (L : SeamLitsC5' x F s t)
    (c2 : ⟪x 2 - x 4, x 3 - x 4⟫ ≤ 0) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨⟨_, hH, _, _, _, ht, hx3, _⟩, hb⟩ := hM
  have hnf : ¬ Minimality.T24.Z0.FacetCellF F := hH.1.2.1
  obtain ⟨ht1, -, -⟩ := case_derived F hs1 ht hx3 hb hg hnf hD hd
    (fun α β hq => (L.p2a α β hq).2.1)
  have hK1 := K1_neg F hs1 ht hx3 hd hQ
  exact isRupert_seam32_frame' F hs1 ht1 hx3 hg hD hK1 h60 h5
    (f62_caseCQ_frame F hs1 ht1 hx3 hg hD hK1 h60 h5 c2 hd hQ)

/-! ### Mirror orientation helpers for discharging `f62` -/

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

private theorem facetCell_neg {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (hnf : ¬ Minimality.T24.Z0.FacetCellF F) : ¬ Minimality.T24.Z0.FacetCellF (facNeg F) := by
  rintro ⟨k, u, hu, hn⟩
  apply hnf
  refine ⟨k, -u, ?_, ?_⟩
  · simpa [facNeg, inner_neg_left, inner_neg_right] using hu
  · intro s' hs'
    simpa [facNeg, inner_neg_left, inner_neg_right] using hn s' hs'

private theorem f62_caseB_neg (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hM : MidShape x F s t) (hg : gdet x = 0)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫) (hcB : 0 ≤ ⟪x 4 - x 5, x 3 - x 4⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s) (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (hD : Delta x < 0) (L : SeamLitsB6' x F s t ∨ SeamLitsB7' x F s t) :
    0 < ⟪x 2 - x 6, x 2 - x 3⟫ := by
  obtain ⟨⟨_, hH, _, _, _, ht, hx3, _⟩, hb⟩ := hM
  have hnf : ¬ Minimality.T24.Z0.FacetCellF F := hH.1.2.1
  let x' : Fin 7 → ℝ³ := fun i => -x i
  have hY : frameY x' 1 0 2 6 = frameY x 1 0 2 6 := frameY_neg_eq' (frameE_det_ne F)
  have e53 : ∀ β α : ℝ, D53 x' s t β α = D53 x s t β α := by
    intro β α; unfold D53; rw [hY]
  have hq_of : ∀ α β : ℝ, x' 4 - x' 0 = α • (x' 6 - x' 0) + β • (x' 3 - x' 2) →
      x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) := by
    intro α β hq; simp only [x'] at hq; linear_combination (norm := module) -hq
  have hdl : ∀ α β : ℝ, x' 4 - x' 0 = α • (x' 6 - x' 0) + β • (x' 3 - x' 2) →
      (D53 x' s t β α).dl < (D53 x' s t β α).d0 := by
    intro α β hq
    rw [e53]
    rcases L with L | L
    · exact L.hdl α β (hq_of α β hq)
    · exact L.hdl α β (hq_of α β hq)
  have hx3' : x' 3 - x' 0 = s • (x' 4 - x' 0) + t • (x' 5 - x' 0) := by
    simp only [x']; linear_combination (norm := module) -hx3
  have hb' : 1 < b3 x' := by unfold b3; rw [hY]; exact hb
  have hg' : gdet x' = 0 := by unfold gdet; rw [hY]; exact hg
  have hD' : 0 < Delta x' := by rw [show x' = fun i => -x i from rfl, Delta_neg]; linarith
  have hd' : 1 < frameY x' 1 0 2 6 5 0 := by rw [hY]; exact hd
  have hQ' : ¬ Minimality.T24.Q45.Q45HalfHyp (facNeg F) s t := fun h => hQ (q45_neg F s t h)
  obtain ⟨ht1, -, -⟩ := case_derived (facNeg F) hs1 ht hx3' hb' hg' (facetCell_neg hnf) hD' hd' hdl
  have hf62' := f62_caseB_frame (facNeg F) hs1 ht1 hx3' hg' hD'
    (K1_neg (facNeg F) hs1 ht hx3' hd' hQ')
    (by simp only [x', i1, i2] at h60 ⊢; exact h60)
    (by simp only [x', i1, i2] at h5 ⊢; exact h5)
    (by simp only [x', i1, i2] at ha5 ⊢; exact ha5)
    (by simp only [x', i1, i2] at ha56 ⊢; exact ha56)
    (by simp only [x', i1, i2] at h43 ⊢; exact h43)
    (by simp only [x', i1, i2] at hcB ⊢; exact hcB)
    hd' hQ'
  simpa only [x', i2] using hf62'

private theorem f62_caseCQ_neg (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hM : MidShape x F s t) (hg : gdet x = 0)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (c2 : ⟪x 2 - x 4, x 3 - x 4⟫ ≤ 0)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s) (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (hD : Delta x < 0) (L : SeamLitsC5' x F s t) :
    0 < ⟪x 2 - x 6, x 2 - x 3⟫ := by
  obtain ⟨⟨_, hH, _, _, _, ht, hx3, _⟩, hb⟩ := hM
  have hnf : ¬ Minimality.T24.Z0.FacetCellF F := hH.1.2.1
  let x' : Fin 7 → ℝ³ := fun i => -x i
  have hY : frameY x' 1 0 2 6 = frameY x 1 0 2 6 := frameY_neg_eq' (frameE_det_ne F)
  have e53 : ∀ β α : ℝ, D53 x' s t β α = D53 x s t β α := by
    intro β α; unfold D53; rw [hY]
  have hq_of : ∀ α β : ℝ, x' 4 - x' 0 = α • (x' 6 - x' 0) + β • (x' 3 - x' 2) →
      x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) := by
    intro α β hq; simp only [x'] at hq; linear_combination (norm := module) -hq
  have hdl : ∀ α β : ℝ, x' 4 - x' 0 = α • (x' 6 - x' 0) + β • (x' 3 - x' 2) →
      (D53 x' s t β α).dl < (D53 x' s t β α).d0 := by
    intro α β hq; rw [e53]; exact (L.p2a α β (hq_of α β hq)).2.1
  have hx3' : x' 3 - x' 0 = s • (x' 4 - x' 0) + t • (x' 5 - x' 0) := by
    simp only [x']; linear_combination (norm := module) -hx3
  have hb' : 1 < b3 x' := by unfold b3; rw [hY]; exact hb
  have hg' : gdet x' = 0 := by unfold gdet; rw [hY]; exact hg
  have hD' : 0 < Delta x' := by rw [show x' = fun i => -x i from rfl, Delta_neg]; linarith
  have hd' : 1 < frameY x' 1 0 2 6 5 0 := by rw [hY]; exact hd
  have hQ' : ¬ Minimality.T24.Q45.Q45HalfHyp (facNeg F) s t := fun h => hQ (q45_neg F s t h)
  obtain ⟨ht1, -, -⟩ := case_derived (facNeg F) hs1 ht hx3' hb' hg' (facetCell_neg hnf) hD' hd' hdl
  have hf62' := f62_caseCQ_frame (facNeg F) hs1 ht1 hx3' hg' hD'
    (K1_neg (facNeg F) hs1 ht hx3' hd' hQ')
    (by simp only [x', i1, i2] at h60 ⊢; exact h60)
    (by simp only [x', i1, i2] at h5 ⊢; exact h5)
    (by simp only [x', i2] at c2 ⊢; exact c2)
    hd' hQ'
  simpa only [x', i2] using hf62'

private theorem f62_caseB_pos (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hM : MidShape x F s t) (hg : gdet x = 0)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫) (hcB : 0 ≤ ⟪x 4 - x 5, x 3 - x 4⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s) (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (hD : 0 < Delta x) (L : SeamLitsB6' x F s t ∨ SeamLitsB7' x F s t) :
    0 < ⟪x 2 - x 6, x 2 - x 3⟫ := by
  obtain ⟨⟨_, hH, _, _, _, ht, hx3, _⟩, hb⟩ := hM
  have hnf : ¬ Minimality.T24.Z0.FacetCellF F := hH.1.2.1
  have hdl : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      (D53 x s t β α).dl < (D53 x s t β α).d0 := by
    rcases L with L | L
    · exact L.hdl
    · exact L.hdl
  obtain ⟨ht1, -, -⟩ := case_derived F hs1 ht hx3 hb hg hnf hD hd hdl
  exact f62_caseB_frame F hs1 ht1 hx3 hg hD (K1_neg F hs1 ht hx3 hd hQ) h60 h5 ha5 ha56 h43 hcB hd hQ

private theorem f62_caseCQ_pos (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hM : MidShape x F s t) (hg : gdet x = 0)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (c2 : ⟪x 2 - x 4, x 3 - x 4⟫ ≤ 0)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s) (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (hD : 0 < Delta x) (L : SeamLitsC5' x F s t) :
    0 < ⟪x 2 - x 6, x 2 - x 3⟫ := by
  obtain ⟨⟨_, hH, _, _, _, ht, hx3, _⟩, hb⟩ := hM
  have hnf : ¬ Minimality.T24.Z0.FacetCellF F := hH.1.2.1
  obtain ⟨ht1, -, -⟩ := case_derived F hs1 ht hx3 hb hg hnf hD hd
    (fun α β hq => (L.p2a α β hq).2.1)
  exact f62_caseCQ_frame F hs1 ht1 hx3 hg hD (K1_neg F hs1 ht hx3 hd hQ) h60 h5 c2 hd hQ

/-! ### The seam route, version 11' (f62 discharged) -/

/-- **The seam route, version 11' (`f62` discharged):** `seam_route11` with `f62` discharged
in case B by `SeamF62.f62_caseB_frame` and in case C' by Lemma C'-Q (`f62_caseCQ_frame`), in both
orientations (`Delta > 0` and `Delta < 0`). -/
theorem seam_route11' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hM : MidShape x F s t) (hg : gdet x = 0) (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (LB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫ → SeamLitsB6' x F s t ∨ SeamLitsB7' x F s t)
    (LC : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫ →
      SeamLitsC5' x F s t) :
    IsRupert (univ.image x) := by
  obtain ⟨⟨_, -, -, -, -, ht, hx3, _⟩, hb⟩ := id hM
  rcases lt_or_gt_of_ne (Delta_ne F) with hneg | hpos
  · by_cases hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫
    · have hcB : 0 ≤ ⟪x 4 - x 5, x 3 - x 4⟫ := by
        rw [show x 3 - x 4 = -(x 4 - x 3) by abel, inner_neg_right, inner_sub_left]; linarith
      have hf62 := f62_caseB_neg x F s t hM hg h60 h5 ha5 ha56 h43 hcB hd hs1 hQ hneg (LB hB)
      exact isRupert_seam32_of_B'_neg x F s t hM hg h60 h5 hd hs1 hQ hneg (LB hB) hf62
    · push Not at hB
      by_cases hC : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫
      · have c2 : ⟪x 2 - x 4, x 3 - x 4⟫ ≤ 0 := by
          rw [show x 3 - x 4 = -(x 4 - x 3) by abel, inner_neg_right, inner_sub_left]; linarith
        have hf62 := f62_caseCQ_neg x F s t hM hg h60 h5 c2 hd hs1 hQ hneg (LC hB hC)
        exact isRupert_seam32_of_Cp'_neg x F s t hM hg h60 h5 hd hs1 hQ hneg (LC hB hC) hf62
      · push Not at hC
        exact seamA_full_neg x F s t ht hx3 hb hg h5 h60 ha5 ha56 h43 h40' hd hs1 hneg hS hQ hB hC
  · by_cases hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫
    · have hcB : 0 ≤ ⟪x 4 - x 5, x 3 - x 4⟫ := by
        rw [show x 3 - x 4 = -(x 4 - x 3) by abel, inner_neg_right, inner_sub_left]; linarith
      have hf62 := f62_caseB_pos x F s t hM hg h60 h5 ha5 ha56 h43 hcB hd hs1 hQ hpos (LB hB)
      exact isRupert_seam32_of_B' x F s t hM hg h60 h5 hd hs1 hQ hpos (LB hB) hf62
    · push Not at hB
      by_cases hC : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫
      · have c2 : ⟪x 2 - x 4, x 3 - x 4⟫ ≤ 0 := by
          rw [show x 3 - x 4 = -(x 4 - x 3) by abel, inner_neg_right, inner_sub_left]; linarith
        have hf62 := f62_caseCQ_pos x F s t hM hg h60 h5 c2 hd hs1 hQ hpos (LC hB hC)
        exact isRupert_seam32_of_Cp' x F s t hM hg h60 h5 hd hs1 hQ hpos (LC hB hC) hf62
      · push Not at hC
        exact seamA_full x F s t ht hx3 hb hg h5 h60 ha5 ha56 h43 h40' hd hs1 hpos hS hQ hB hC

/-! ### Satisfiability -/

/-- Satisfiability of `f62_caseCQ_alg` (`(A, B, s, t, g11, g12, g13) = (1/2, 1/4, 2, 2, 1, 1/2, 0)`). -/
theorem sat_CQ_alg : ∃ A B s t g11 g12 g13 : ℝ,
    0 < B ∧ 0 < A - B ∧ 1 < s ∧ 0 < 1 - s * B ∧ g13 = 0 ∧ 0 < g12 ∧
    0 ≤ (s - 1) * (B * g11 - A * g12) + t * g13 ∧
    0 < (1 - s * B) * g11 - (1 - s * A) * g12 - t * g13 := by
  refine ⟨1/2, 1/4, 2, 2, 1, 1/2, 0, by norm_num, by norm_num, by norm_num, by norm_num, rfl,
    by norm_num, by norm_num, ?_⟩
  exact f62_caseCQ_alg (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num)

/-- View-32 and `p = d` tie satisfiability from `SeamRoute11`. -/
theorem sat_view32_and_tie :
    IsRupert (Finset.univ.image SeamView32.x32) ∧
    IsRupert (Finset.univ.image (fun i => -SeamView32.x32 i)) ∧
    IsRupert (Finset.univ.image xtie) :=
  ⟨sat_view32.1, sat_view32.2, sat_tie⟩

end Minimality.SeamRoute11F
