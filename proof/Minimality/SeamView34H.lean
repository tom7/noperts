module

public import Minimality.SeamView34

@[expose] public section

set_option autoImplicit false

namespace Minimality.MidG0SeamS

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4

/-- Vector decomposition on `g = 0`: `x4 - x0 = α (x6 - x0) + β (x3 - x2)` with `β = Y4_1/(b3-1)`. -/
theorem seam_decomp {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hb : 1 < b3 x) (hg : gdet x = 0) :
    ∃ α β : ℝ, 0 < β ∧ x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) := by
  have hE := frameE_det_ne F
  have D := frame_decomp209 hE
  have p4 := coord_pos_1 F 4 (by decide)
  have hb' : 1 < frameY x 1 0 2 6 3 1 := hb
  have hg' := hg
  simp only [gdet, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hg'
  rw [T24.TailCerts.frameY_0 hE, T24.TailCerts.frameY_2 hE, T24.TailCerts.frameY_6 hE] at hg'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg'
  set β := frameY x 1 0 2 6 4 1 / (frameY x 1 0 2 6 3 1 - 1) with hβ
  have hbpos : 0 < β := div_pos p4 (by linarith)
  have hβ2 : frameY x 1 0 2 6 4 1 = β * (frameY x 1 0 2 6 3 1 - 1) := by
    rw [hβ]; field_simp
  have key : frameY x 1 0 2 6 4 0 - 1 + frameY x 1 0 2 6 4 2
      = β * (frameY x 1 0 2 6 3 0 + frameY x 1 0 2 6 3 2) := by
    have h0 : (frameY x 1 0 2 6 3 1 - 1) * ((frameY x 1 0 2 6 4 0 - 1 + frameY x 1 0 2 6 4 2)
        - β * (frameY x 1 0 2 6 3 0 + frameY x 1 0 2 6 3 2)) = 0 := by
      rw [hβ2] at hg'; linear_combination -hg'
    have := (mul_eq_zero.1 h0).resolve_left (by linarith)
    linarith
  refine ⟨frameY x 1 0 2 6 4 2 - β * frameY x 1 0 2 6 3 2, β, hbpos, ?_⟩
  have s : ∀ i j : Fin 7, x i - x j = (x i - x 1) - (x j - x 1) := fun i j => by abel
  rw [s 4 0, s 6 0, s 3 2, D 4, D 0, D 6, D 3, D 2, T24.TailCerts.frameY_0 hE,
    T24.TailCerts.frameY_2 hE, T24.TailCerts.frameY_6 hE]
  match_scalars <;> simp <;> linarith [key, hβ2]

theorem seam_alpha_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {α β : ℝ} (hβ : 0 < β)
    (hq : x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2))
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h4006 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫) : 0 < α := by
  have hx := EdgeViewLink.inj_of_fac24 F
  have n : x 0 - x 6 ≠ 0 := sub_ne_zero.2 (fun h => by have := hx h; exact absurd this (by decide))
  have hn : 0 < ⟪x 0 - x 6, x 0 - x 6⟫ := real_inner_self_pos.2 n
  have h1 : ⟪x 4 - x 0, x 0 - x 6⟫ = -α * ⟪x 0 - x 6, x 0 - x 6⟫ + β * ⟪x 3 - x 2, x 0 - x 6⟫ := by
    have e : x 6 - x 0 = -(x 0 - x 6) := by abel
    rw [hq, e, inner_add_left, inner_smul_left, inner_smul_left, inner_neg_left]
    simp
  have h2 : 0 < ⟪x 3 - x 2, x 0 - x 6⟫ := by
    rw [real_inner_comm, inner_sub_left]; linarith
  have h3 : ⟪x 4 - x 0, x 0 - x 6⟫ ≤ 0 := by rw [inner_sub_left]; linarith
  by_contra hα
  push Not at hα
  nlinarith [mul_pos hβ h2, mul_nonneg (neg_nonneg.2 hα) hn.le]

theorem seam_hq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hb : 1 < b3 x) (hg : gdet x = 0)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h4006 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫) :
    ∃ α β : ℝ, 0 ≤ α ∧ x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) := by
  obtain ⟨α, β, hβ, hq⟩ := seam_decomp F hb hg
  exact ⟨α, β, (seam_alpha_pos F hβ hq h60 h4006).le, hq⟩

theorem seam34_z5_lt_z0' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h4006 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫) :
    ⟪x 5, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫ :=
  seam34_z5_lt_z0 F hs ht hx3 h5 ha5 ha56 (seam_hq F hb hg h60 h4006)

theorem seam34_z5_lt_z6' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h4006 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫) :
    ⟪x 5, x 4 - x 3⟫ < ⟪x 6, x 4 - x 3⟫ :=
  seam34_z5_lt_z6 F hs ht hx3 h5 ha5 ha56 (seam_hq F hb hg h60 h4006) h43

end Minimality.MidG0SeamS
