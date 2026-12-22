module
public import Minimality.SeamView32One
public import Minimality.SeamRoute9
public import Minimality.FaceTieBridge
public import Minimality.SeamGeBase
public import Minimality.EdgeViewLink
public import Minimality.SeamRoute11F


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.SeamGeView32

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

/-! ### (1) The `h40` row and `f62` -/

/-- `h40 := <x4 - x0, x3 - x2>` in Gram form. -/
theorem row_h40 {x : Fin 7 → ℝ³} {B A s t : ℝ} (C : Coord x B A s t) :
    ⟪x 4 - x 0, x 3 - x 2⟫ = B * gm x 0 0 - A * gm x 0 1 := by
  rw [C.ip 4 0 3 2 (by decide) (by decide) (by decide) (by decide)]; gev

/-- pure algebra: `B f62 = (A - B) g12 + (1 - sB) h40 - B t g13` with `f62 = om g11 - (1-sA) g12`. -/
theorem f62_ge_id {A B s g11 g12 : ℝ} :
    B * ((1 - s * B) * g11 - (1 - s * A) * g12) =
      (A - B) * g12 + (1 - s * B) * (B * g11 - A * g12) := by ring

theorem f62_ge_alg {A B s g11 g12 : ℝ} (hB : 0 < B) (hAB : 0 < A - B) (hom : 0 < 1 - s * B)
    (h60 : 0 < g12) (h40 : 0 ≤ B * g11 - A * g12) :
    0 < (1 - s * B) * g11 - (1 - s * A) * g12 := by
  have : 0 < B * ((1 - s * B) * g11 - (1 - s * A) * g12) := by
    rw [f62_ge_id]; nlinarith [mul_pos hAB h60, mul_nonneg hom.le h40]
  exact (mul_pos_iff_of_pos_left hB).1 this

theorem f62_ge_coord {x : Fin 7 → ℝ³} {B A s t : ℝ} (C : Coord x B A s t) (hB : 0 < B)
    (hAB : 0 < A - B) (hom : 0 < 1 - s * B)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h40 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫) :
    0 < ⟪x 2 - x 6, x 2 - x 3⟫ := by
  rw [f62_eq C h5]
  refine f62_ge_alg hB hAB hom (r_h60 C h60) ?_
  have := r_h40 C h40
  exact this

theorem K1_neg_gen {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 1 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hd : 1 < frameY x 1 0 2 6 5 0) (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t) : K1 x < 0 := by
  have D := fd_of F hx3
  exact K1_neg_of (a_le_one F hs (by linarith) (by linarith) hx3 hd hQ) D.hb D.hc hd D.he D.hf

/-- `f62` from frame data on the seam, any `s > 0` (no `s > 1`, no `c >= r`). -/
theorem f62_ge_frame {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht1 : 1 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (hD : 0 < Delta x)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h40 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t) :
    0 < ⟪x 2 - x 6, x 2 - x 3⟫ := by
  obtain ⟨B, A, C, hB, hA0, hA1⟩ := seam_base0 F hs (by linarith) hx3 hg
  have hK1 := K1_neg_gen F hs ht1 hx3 hd hQ
  have hpc0 := pc0_of F hx3 hs ht1 hD hK1
  have hDv := Dv_pos C hA0 hs ht1 hpc0
  exact f62_ge_coord C hB (AB_pos F C hs ht1 hx3 hD hDv hd hQ) (one_sub_sB_pos F C hD hDv) h5 h60 h40

/-! ### (2) The seam closer -/

/-- `isRupert_seam32_frame'` with `0 < s` in place of `1 < s` (only `0 < s` was used). -/
theorem isRupert_seam32_frame_gen {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht1 : 1 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (hD : 0 < Delta x) (hK1 : K1 x < 0)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (f62 : 0 < ⟪x 2 - x 6, x 2 - x 3⟫) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨B, A, C, hB, hA0, hA1⟩ := seam_base0 F hs (by linarith) hx3 hg
  have hpc0 := pc0_of F hx3 hs ht1 hD hK1
  have hDv := Dv_pos C hA0 hs ht1 hpc0
  exact isRupert_seam32_one F (lit_fB F C hB) (lit_fE F C hB) (lit_g0 C hA0 hs ht1 hDv)
    (lit_g1 C ht1 hDv) (lit_g2 C hA1 ht1 hDv) (lit_f06 h60) (lit_f46 C hB hA1 h60) f62
    (f56_of_h5_h60 h5 h60)

/-- positive orientation closer. -/
theorem isRupert_seamGe32_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht1 : 1 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (hD : 0 < Delta x)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h40 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t) :
    IsRupert (Finset.univ.image x) :=
  isRupert_seam32_frame_gen F hs ht1 hx3 hg hD (K1_neg_gen F hs ht1 hx3 hd hQ) h60 h5
    (f62_ge_frame F hs ht1 hx3 hg hD h5 h60 h40 hd hQ)

/-! mirror helpers (the originals are private) -/

theorem fY_neg {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) :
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

theorem Delta_neg' (x : Fin 7 → ℝ³) : Delta (fun i => -x i) = -Delta x := by
  simp [Delta, det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring

theorem Delta_ne' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Delta x ≠ 0 := by
  have T := type24OfFac F
  have h : Delta x = det24 x := by
    simp [Delta, det24, vol3, det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring
  rw [h]; exact T.det_ne

theorem i1' (a b c : ℝ³) : ⟪-a, -b - -c⟫ = ⟪a, b - c⟫ := by
  simp only [inner_sub_right, inner_neg_left, inner_neg_right]; ring

theorem i2' (a b c d : ℝ³) : ⟪-a - -b, -c - -d⟫ = ⟪a - b, c - d⟫ := by
  simp only [inner_sub_right, inner_sub_left, inner_neg_left, inner_neg_right]; ring

theorem q45_neg' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (h : Minimality.T24.Q45.Q45HalfHyp (facNeg F) s t) : Minimality.T24.Q45.Q45HalfHyp F s t := by
  have hd1 : det3 (-x 5 - -x 6) (-x 2 - -x 6) (-x 4 - -x 6) =
      -det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) := by
    simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring
  have hd2 : det3 (-x 0 - -x 1) (-x 2 - -x 1) (-x 6 - -x 1) =
      -det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
    simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring
  have hi : ∀ u v : ℝ³, ⟪-F.N 5, -u - -v⟫ = ⟪F.N 5, u - v⟫ := fun u v => i1' _ _ _
  unfold Minimality.T24.Q45.Q45HalfHyp at h ⊢
  dsimp [facNeg] at h
  rw [hd1, hd2] at h
  simp only [hi, neg_mul_neg, neg_eq_zero] at h
  exact h

/-- negative orientation closer, by `x ↦ -x`. -/
theorem isRupert_seamGe32_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht1 : 1 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (hD : Delta x < 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h40 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t) :
    IsRupert (Finset.univ.image x) := by
  refine isRupert_neg _ ?_
  let x' : Fin 7 → ℝ³ := fun i => -x i
  have himg : (Finset.univ.image x).image Neg.neg = Finset.univ.image x' := by
    ext v; simp [x']
  rw [himg]
  have hY : frameY x' 1 0 2 6 = frameY x 1 0 2 6 := fY_neg (frameE_det_ne F)
  refine isRupert_seamGe32_pos (facNeg F) hs ht1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [x']; linear_combination (norm := module) -hx3
  · unfold gdet; rw [hY]; exact hg
  · rw [show x' = fun i => -x i from rfl, Delta_neg']; linarith
  · simp only [x', i1', i2'] at h5 ⊢; exact h5
  · simp only [x', i1', i2'] at h60 ⊢; exact h60
  · simp only [x', i1', i2'] at h40 ⊢; exact h40
  · rw [hY]; exact hd
  · intro h; exact hQ (q45_neg' F s t h)

/-- **The c >= r seam closer (view 32), both orientations.**  `hcr` is not needed. -/
theorem isRupert_seamGe32 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht1 : 1 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h40 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t) :
    IsRupert (Finset.univ.image x) := by
  rcases lt_or_gt_of_ne (Delta_ne' F) with hneg | hpos
  · exact isRupert_seamGe32_neg F hs ht1 hx3 hg hneg h5 h60 h40 hd hQ
  · exact isRupert_seamGe32_pos F hs ht1 hx3 hg hpos h5 h60 h40 hd hQ

/-- Same, with `1 < t` derived (SeamGeBase.seam_t_gt_one) from `ha5`, `ha56` and one strict. -/
theorem isRupert_seamGe32_of_ha {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h40 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (hstr : ⟪x 5 - x 0, x 5 - x 2⟫ < 0 ∨ ⟪x 5 - x 0, x 6 - x 0⟫ < 0)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨B, A, C, hB, hA0, hA1⟩ := seam_base0 F hs ht hx3 hg
  have hinj := EdgeViewLink.inj_of_fac24 F
  have ht1 : 1 < t := seam_t_gt_one C hA0 hs (hinj.ne (by decide)) h5 ha5 ha56 hstr
  exact isRupert_seamGe32 F hs ht1 hx3 hg h5 h60 h40 hd hQ

/-! ### (3) Satisfiability of the pure algebra -/

theorem sat395_alg : ∃ A B s g11 g12 : ℝ, 0 < B ∧ 0 < A - B ∧ 0 < 1 - s * B ∧ 0 < g12 ∧
    0 ≤ B * g11 - A * g12 ∧ 0 < (1 - s * B) * g11 - (1 - s * A) * g12 := by
  refine ⟨1/2, 1/4, 1/2, 1, 1/2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact f62_ge_alg (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Minimality.SeamGeView32
