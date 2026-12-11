module

public import Minimality.SeamView32Frame

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.SeamView32One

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
  Minimality.SeamGeBase Minimality.SeamView32 Minimality.SeamView32Frame

/-- (1) one-instance cover: with `z5 < z6` forced by `f56`, `I32a` alone covers. -/
theorem cover32_one {m : ℕ} {S : Fin m → Finset (Fin 7)} {x : Fin 7 → ℝ³} (u : ℝ³)
    (I1 : EdgeInst m 7 S) (s1 : InstShape I1 6 {0, 4, 5} {2})
    (f06 : 0 < ⟪x 6 - x 0, u⟫) (f46 : 0 < ⟪x 6 - x 4, u⟫) (f62 : 0 < ⟪x 2 - x 6, u⟫)
    (f56 : 0 < ⟪x 6 - x 5, u⟫) :
    ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ ({I1} : Set (EdgeInst m 7 S)), DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b := by
  intro w hw _
  have g : ∀ a b, 0 < ⟪x b - x a, u⟫ → ⟪x a, w⟫ < ⟪x b, w⟫ := fun a b h => by
    have := hw a b h; rw [inner_sub_left] at this; linarith
  refine ⟨I1, rfl, depthSepZ_of_shape I1 s1 (fun v => ⟪x v, w⟫) ?_ ?_⟩
  · intro i hi; simp at hi
    rcases hi with rfl | rfl | rfl <;> [exact g _ _ f06; exact g _ _ f46; exact g _ _ f56]
  · intro j hj; simp at hj; subst hj; exact g _ _ f62

/-- (1) **View 32 closer with one instance** (`h2`, `I32b`, `pp32b` gone; `f56` added). -/
theorem isRupert_seam32_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (fB : 0 < ⟪F.N 1, x 2 - x 3⟫) (fE : ⟪F.N 4, x 2 - x 3⟫ = 0)
    (g0 : 0 < det3 (x 5 - x 2) (x 6 - x 2) (x 2 - x 3))
    (g1 : det3 (x 5 - x 2) (x 0 - x 6) (x 2 - x 3) < 0)
    (g2 : det3 (x 5 - x 2) (x 4 - x 6) (x 2 - x 3) < 0)
    (f06 : 0 < ⟪x 6 - x 0, x 2 - x 3⟫) (f46 : 0 < ⟪x 6 - x 4, x 2 - x 3⟫)
    (f62 : 0 < ⟪x 2 - x 6, x 2 - x 3⟫) (f56 : 0 < ⟪x 6 - x 5, x 2 - x 3⟫) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨z6, z7, hOne⟩ := tie32_data F
  refine Minimality.FaceTieBridge.isRupert_edgeOn_closedTie F (EdgeViewLink.inj_of_fac24 F)
    (u := x 2 - x 3) {4} {6, 7} ?_ ?_ hOne {I32a} (Set.finite_singleton _) ?_ ?_ ?_ ?_ ?_
  · intro t ht; rw [Finset.mem_singleton] at ht; subst ht; exact fE
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact z6
    · exact z7
  · intro I hI
    obtain rfl := Set.mem_singleton_iff.1 hI
    exact cyc32a
  · intro I hI t ht
    have hU : ∀ t ∈ ({0, 1, 2, 4, 5} : Finset (Fin 9)),
        t ∈ ({4} : Finset (Fin 9)) ∨ 0 < ⟪F.N t, x 2 - x 3⟫ := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (face_up_of_mem F (by decide) (by decide))
      · exact Or.inr fB
      · exact Or.inr (face_up_of_mem F (by decide) (by decide))
      · exact Or.inl (by simp)
      · exact Or.inr (face_up_of_mem F (by decide) (by decide))
    obtain rfl := Set.mem_singleton_iff.1 hI
    exact hU t ht
  · intro I hI t ht
    have hD : ∀ t ∈ ({3, 6, 7, 8} : Finset (Fin 9)),
        t ∈ ({6, 7} : Finset (Fin 9)) ∨ ⟪F.N t, x 2 - x 3⟫ < 0 := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact Or.inr (face_down_of_mem F (by decide) (by decide))
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inr (face_down_of_mem F (by decide) (by decide))
    obtain rfl := Set.mem_singleton_iff.1 hI
    exact hD t ht
  · intro I hI
    obtain rfl := Set.mem_singleton_iff.1 hI
    exact pp32a g0 g1 g2
  · exact cover32_one (x := x) (x 2 - x 3) I32a shape32a f06 f46 f62 f56

/-- (2) `f56` from the seam equality `h5` and `h60`. -/
theorem f56_of_h5_h60 {x : Fin 7 → ℝ³}
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) :
    0 < ⟪x 6 - x 5, x 2 - x 3⟫ := by
  rw [show x 2 - x 3 = -(x 3 - x 2) by abel, inner_neg_right, inner_sub_left]; linarith

/-- (3) `1 - s B > 0` on the seam: `det3 (x6-x2) (x0-x6) (x5-x0) = Dv (1 - s B) = Delta (d+e+f-1)`. -/
theorem one_sub_sB_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {B A s t : ℝ}
    (C : Coord x B A s t) (hD : 0 < Delta x) (hDv : 0 < Dv x) : 0 < 1 - s * B := by
  have hFD := fd_of F C.h3
  have e1 := det_vb C 6 2 0 6 5 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have e2 := Minimality.SeamRoute2.det3_frame
    (cvf (frameY x 1 0 2 6 4 0) (frameY x 1 0 2 6 4 1) (frameY x 1 0 2 6 4 2)
      (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2) s t)
    (cvf_dec (frame_decomp209 (frameE_det_ne F) 4) (frame_decomp209 (frameE_det_ne F) 5) C.h3)
    6 2 0 6 5 0
  have c6 := hFD.c6
  have e3 : det3 (x 6 - x 2) (x 0 - x 6) (x 5 - x 0) = Delta x *
      (frameY x 1 0 2 6 5 0 + frameY x 1 0 2 6 5 1 + frameY x 1 0 2 6 5 2 - 1) := by
    rw [e2]; congr 1; simp [cvf]; ring
  have e4 : det3 (x 6 - x 2) (x 0 - x 6) (x 5 - x 0) = Dv x * (1 - s * B) := by
    rw [e1]; congr 1; simp [cfx]; try ring
  have : 0 < Dv x * (1 - s * B) := by
    rw [← e4, e3]; exact mul_pos hD (by linarith)
  exact (mul_pos_iff_of_pos_left hDv).1 this

/-- (5) `f62` is automatic at `s A = 1`: `f62 = (1 - s B) |x3 - x2|^2 > 0`. -/
theorem f62_of_sA_eq_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {B A s t : ℝ}
    (C : Coord x B A s t) (hD : 0 < Delta x) (hDv : 0 < Dv x)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫) (hsA : s * A = 1) :
    0 < ⟪x 2 - x 6, x 2 - x 3⟫ := by
  have e := f62_eq C h5
  have hB := one_sub_sB_pos F C hD hDv
  have hne : x 3 - x 2 ≠ 0 := sub_ne_zero.2 (fun h => by
    have := EdgeViewLink.inj_of_fac24 F h
    exact absurd this (by decide))
  have g00 : 0 < gm x 0 0 := real_inner_self_pos.2 (by simpa [vb] using hne)
  rw [e, hsA]
  nlinarith [mul_pos hB g00]

/-- (4) **View 32 closer from frame data, one instance.**  `h2` replaced by `h5`. -/
theorem isRupert_seam32_frame' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs1 : 1 < s) (ht1 : 1 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (hD : 0 < Delta x) (hK1 : K1 x < 0)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (f62 : 0 < ⟪x 2 - x 6, x 2 - x 3⟫) :
    IsRupert (Finset.univ.image x) := by
  have hs : 0 < s := by linarith
  obtain ⟨B, A, C, hB, hA0, hA1⟩ := seam_base0 F hs (by linarith) hx3 hg
  have hpc0 := pc0_of F hx3 hs ht1 hD hK1
  have hDv := Dv_pos C hA0 hs ht1 hpc0
  exact isRupert_seam32_one F (lit_fB F C hB) (lit_fE F C hB) (lit_g0 C hA0 hs ht1 hDv)
    (lit_g1 C ht1 hDv) (lit_g2 C hA1 ht1 hDv) (lit_f06 h60) (lit_f46 C hB hA1 h60) f62
    (f56_of_h5_h60 h5 h60)

theorem isRupert_seam32_of_B' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hM : MidShape x F s t) (hg : gdet x = 0)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s) (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (hD : 0 < Delta x) (L : SeamLitsB6' x F s t ∨ SeamLitsB7' x F s t)
    (f62 : 0 < ⟪x 2 - x 6, x 2 - x 3⟫) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨⟨hO, hH, _, _, _, ht, hx3, _⟩, hb⟩ := hM
  have hnf : ¬ Minimality.T24.Z0.FacetCellF F := hH.1.2.1
  have hdl : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      (D53 x s t β α).dl < (D53 x s t β α).d0 := by
    rcases L with L | L
    · exact L.hdl
    · exact L.hdl
  obtain ⟨ht1, -, -⟩ := case_derived F hs1 ht hx3 hb hg hnf hD hd hdl
  exact isRupert_seam32_frame' F hs1 ht1 hx3 hg hD (K1_neg F hs1 ht hx3 hd hQ) h60 h5 f62

theorem isRupert_seam32_of_Cp' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hM : MidShape x F s t) (hg : gdet x = 0)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s) (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (hD : 0 < Delta x) (L : SeamLitsC5' x F s t)
    (f62 : 0 < ⟪x 2 - x 6, x 2 - x 3⟫) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨⟨hO, hH, _, _, _, ht, hx3, _⟩, hb⟩ := hM
  have hnf : ¬ Minimality.T24.Z0.FacetCellF F := hH.1.2.1
  obtain ⟨ht1, -, -⟩ := case_derived F hs1 ht hx3 hb hg hnf hD hd
    (fun α β hq => (L.p2a α β hq).2.1)
  exact isRupert_seam32_frame' F hs1 ht1 hx3 hg hD (K1_neg F hs1 ht hx3 hd hQ) h60 h5 f62

/-! ### Satisfiability -/

/-- the new hypothesis `f56` holds on the exact shape `x32` of `SeamView32.sat32`
(so all 9 hypotheses of `isRupert_seam32_one` hold there). -/
theorem sat384 : ⟪F32.N 1, x32 2 - x32 3⟫ > 0 ∧ ⟪F32.N 4, x32 2 - x32 3⟫ = 0 ∧
    (0 < det3 (x32 5 - x32 2) (x32 6 - x32 2) (x32 2 - x32 3) ∧
      det3 (x32 5 - x32 2) (x32 0 - x32 6) (x32 2 - x32 3) < 0 ∧
      det3 (x32 5 - x32 2) (x32 4 - x32 6) (x32 2 - x32 3) < 0) ∧
    (0 < ⟪x32 6 - x32 0, x32 2 - x32 3⟫ ∧ 0 < ⟪x32 6 - x32 4, x32 2 - x32 3⟫ ∧
      0 < ⟪x32 2 - x32 6, x32 2 - x32 3⟫ ∧ 0 < ⟪x32 6 - x32 5, x32 2 - x32 3⟫) := by
  simp only [F32, N32, x32, Minimality.EdgeTieBridge.SeamInst.inner3, det3_expand, PiLp.sub_apply]
  norm_num

end Minimality.SeamView32One
