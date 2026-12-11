module

public import Minimality.NotFacetBundle
public import Minimality.TailFlipFacet

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Minimality.FacetCell236

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Z0
  Minimality.T24.ResidueRows Minimality.T24.TailCerts Minimality.Frame Minimality.TailQNonpos
  Minimality.RimCell Minimality.TailFlipFacet Minimality.NotFacetBundle

/-- `F_i = - det (Y3 - Y2, Y5 - Y2, Yi - Y2)` (`F6 = d5`). -/
noncomputable def FD (Y : Fin 7 → Fin 3 → ℝ) (i : Fin 7) : ℝ :=
  -(Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y i - Y 2]).det

/-- Carbon's `D_H = p F4 + (a - p) d5` (`p = Y 3 0`, `a = Y 4 0`). -/
noncomputable def DH (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  Y 3 0 * FD Y 4 + (Y 4 0 - Y 3 0) * dD Y 5

theorem FD_6 (Y : Fin 7 → Fin 3 → ℝ) : FD Y 6 = dD Y 5 := by
  simp only [FD, dD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
  ring

/-- alternative form 1 (no `s`, `t`): `D_H = F1 d4 - d5 (d4 - e1)`. -/
theorem DH_alt1 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    DH Y = FD Y 1 * dD Y 4 - dD Y 5 * (dD Y 4 -
      (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det) := by
  simp only [DH, FD, dD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
  ring

/-- alternative form 2: `D_H = p (s+t-1) a2 - (p - a) d5`. -/
theorem DH_alt2 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    DH Y = Y 3 0 * (s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det
      - (Y 3 0 - Y 4 0) * dD Y 5 := by
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  simp only [DH, FD, dD, h3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    H.hY0, H.hY1, H.hY2, H.hY6]
  ring

/-- the four-normal identity, componentwise (`W = q + r - 1`, `n_H = (W,-p,-p)`,
`n_126 = (1,0,0)`, `n_G = (F0-F1, -F1, F6-F1)`, `n_I = (e0-e1, e2-e1, -e1)`). -/
theorem four_normal {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    let p := Y 3 0
    let W := Y 3 1 + Y 3 2 - 1
    let e : Fin 7 → ℝ := fun i => (Matrix.of ![Y 6 - Y 4, Y i - Y 4, Y 6 - Y 3]).det
    DH Y * W = dD Y 4 * dD Y 5 * 1 + p * dD Y 4 * (FD Y 0 - FD Y 1) + p * dD Y 5 * (e 0 - e 1) ∧
    DH Y * (-p) = dD Y 4 * dD Y 5 * 0 + p * dD Y 4 * (-FD Y 1) + p * dD Y 5 * (e 2 - e 1) ∧
    DH Y * (-p) = dD Y 4 * dD Y 5 * 0 + p * dD Y 4 * (FD Y 6 - FD Y 1) + p * dD Y 5 * (-e 1) := by
  intro p W e
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [p, W, e, DH, FD, dD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
    ring

/-- affine dependence of every facet function on the frame coordinates (origin `x 1`). -/
theorem affine_f {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (k : Fin 9) (i : Fin 7) :
    F.f k (x i) = F.f k (x 1) + frameY x 1 0 2 6 i 0 * (F.f k (x 0) - F.f k (x 1))
      + frameY x 1 0 2 6 i 1 * (F.f k (x 2) - F.f k (x 1))
      + frameY x 1 0 2 6 i 2 * (F.f k (x 6) - F.f k (x 1)) := by
  obtain ⟨Y, hY_eq⟩ : ∃ Y, Y = frameY x 1 0 2 6 := ⟨_, rfl⟩
  have H : Facts Y s t := hY_eq ▸ facts_of_fac F hs ht hx3
  rw [← hY_eq]
  let c : Fin 7 → ℝ := fun j => (if j = i then 1 else 0) - (if j = 0 then Y i 0 else 0)
    - (if j = 2 then Y i 1 else 0) - (if j = 6 then Y i 2 else 0)
  have hc : ∑ j, c j • frameY x 1 0 2 6 j = 0 := by
    rw [← hY_eq]
    fin_cases i <;> (ext l; fin_cases l <;>
      simp [Fin.sum_univ_seven, c, H.hY0, H.hY1, H.hY2, H.hY6])
  have h := rel_f F c hc k
  fin_cases i <;> (simp [Fin.sum_univ_seven, c] at h ⊢) <;>
    linear_combination h

/-- **(1)** `D_H < 0` gives a facet cell at facet `236` (index 7). -/
theorem facetCellF_of_DH_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hD : DH (frameY x 1 0 2 6) < 0) : FacetCellF F := by
  obtain ⟨Y, hY_eq⟩ : ∃ Y, Y = frameY x 1 0 2 6 := ⟨_, rfl⟩
  have H : Facts Y s t := hY_eq ▸ facts_of_fac F hs ht hx3
  have aff : ∀ k i, F.f k (x i) = F.f k (x 1) + Y i 0 * (F.f k (x 0) - F.f k (x 1))
      + Y i 1 * (F.f k (x 2) - F.f k (x 1)) + Y i 2 * (F.f k (x 6) - F.f k (x 1)) := by
    intro k i; rw [hY_eq]; exact affine_f F hs ht hx3 k i
  rw [← hY_eq] at hD
  have hd0 : 0 < dD Y 0 := H.d0
  have hd1 : 0 < dD Y 1 := H.d1
  have hd4 : 0 < dD Y 4 := H.d4
  have hd5 : 0 < dD Y 5 := H.d5
  have hF0 : 0 < FD Y 0 := by unfold FD; linarith [H.f0]
  have hF1 : 0 < FD Y 1 := by unfold FD; linarith [H.f1]
  have hp : 0 < Y 3 0 := H.p30
  obtain ⟨ε, hε, hc1, hc2⟩ := small_eps (-DH Y) (dD Y 4 * dD Y 5) (1 - Y 3 0) (-dD Y 0)
    (neg_pos.mpr hD) (mul_pos hd4 hd5)
  let u : ℝ³ := FD Y 4 • (x 6 - x 3) + dD Y 5 • (x 3 - x 4) + ε • (x 0 - x 3)
  have hin : ∀ k, ⟪F.N k, u⟫ = FD Y 4 * (F.f k (x 6) - F.f k (x 3))
      + dD Y 5 * (F.f k (x 3) - F.f k (x 4)) + ε * (F.f k (x 0) - F.f k (x 3)) := by
    intro k
    simp only [u, inner_add_right, real_inner_smul_right, F.inner_sub]
  -- facet 8 (346)
  have h8 : ⟪F.N 8, u⟫ < 0 := by
    rw [hin, F.zero 8 6 (by decide), F.zero 8 3 (by decide), F.zero 8 4 (by decide)]
    have := F.neg 8 0 (by decide)
    nlinarith
  -- facet 5 (126)
  have h5 : ⟪F.N 5, u⟫ < 0 := by
    have z0 := F.neg 5 0 (by decide)
    have a3 := aff 5 3
    have a4 := aff 5 4
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at a3 a4
    rw [hin, F.zero 5 6 (by decide), a3, a4]
    have hpos : 0 < -DH Y + ε * (1 - Y 3 0) := by linarith
    have := mul_neg_of_neg_of_pos z0 hpos
    simp only [DH] at this
    nlinarith [this]
  -- facet 7 (236)
  have h7 : 0 < ⟪F.N 7, u⟫ := by
    have hm : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
    have a3 := aff 7 3
    have a4 := aff 7 4
    rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide), F.zero 7 3 (by decide)] at a3
    rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at a4
    have key : Y 3 0 * (⟪F.N 7, u⟫ * dD Y 1) =
        Y 3 0 * ((-F.f 7 (x 1)) * (dD Y 4 * dD Y 5 - ε * dD Y 0)) := by
      rw [hin, F.zero 7 6 (by decide), F.zero 7 3 (by decide), a4]
      linear_combination (norm := skip)
        (-(dD Y 1) * (ε - dD Y 5 * Y 4 0)) * a3
      simp only [dD, FD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
      ring
    have key' := mul_left_cancel₀ hp.ne' key
    have : 0 < ⟪F.N 7, u⟫ * dD Y 1 := by
      rw [key']; nlinarith [mul_pos (neg_pos.mpr hm) hc2]
    by_contra hneg; push Not at hneg
    nlinarith [mul_nonneg (neg_nonneg.mpr hneg) hd1.le]
  -- facet 6 (235)
  have h6 : ⟪F.N 6, u⟫ < 0 := by
    have hm : F.f 6 (x 1) < 0 := F.neg 6 1 (by decide)
    have a3 := aff 6 3
    have a5 := aff 6 5
    have a4 := aff 6 4
    rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at a3
    rw [F.zero 6 2 (by decide), F.zero 6 5 (by decide)] at a5
    rw [F.zero 6 2 (by decide)] at a4
    have key : ⟪F.N 6, u⟫ * FD Y 1 = F.f 6 (x 1) * ε * FD Y 0 := by
      rw [hin, F.zero 6 3 (by decide), a4]
      linear_combination (norm := skip)
        ((ε - dD Y 5 * Y 4 0) * Y 5 2 - (FD Y 4 - dD Y 5 * Y 4 2) * Y 5 0) * a3 +
        ((FD Y 4 - dD Y 5 * Y 4 2) * Y 3 0 - (ε - dD Y 5 * Y 4 0) * Y 3 2) * a5
      simp only [dD, FD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
      ring
    have : ⟪F.N 6, u⟫ * FD Y 1 < 0 := by
      rw [key]; exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hm hε) hF0
    by_contra hneg; push Not at hneg
    nlinarith [mul_nonneg hneg hF1.le]
  refine ⟨7, u, h7, fun k hk => ?_⟩
  have hk' : k = 6 ∨ k = 8 ∨ k = 5 := by simpa [nb] using hk
  rcases hk' with rfl | rfl | rfl
  · exact h6
  · exact h8
  · exact h5

/-- **(3a)** `¬ FacetCellF F` gives `D_H ≥ 0`. -/
theorem DH_nonneg_of_not_facetCellF {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hno : ¬ FacetCellF F) :
    0 ≤ DH (frameY x 1 0 2 6) := by
  by_contra h; push Not at h
  exact hno (facetCellF_of_DH_neg F hs ht hx3 h)

/-- **(3)** extended bundle: `q ≥ b`, `r ≥ f`, `d4 ≤ d0`, `d5 ≤ d0`, `D_H ≥ 0`. -/
theorem notFacet_bundle_DH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hno : ¬ FacetCellF F) :
    frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
    frameY x 1 0 2 6 5 2 ≤ frameY x 1 0 2 6 3 2 ∧
    dD (frameY x 1 0 2 6) 4 ≤ dD (frameY x 1 0 2 6) 0 ∧
    dD (frameY x 1 0 2 6) 5 ≤ dD (frameY x 1 0 2 6) 0 ∧
    0 ≤ DH (frameY x 1 0 2 6) := by
  obtain ⟨h1, h2, h3, h4⟩ := notFacet_bundle F hs ht hx3 hno
  exact ⟨h1, h2, h3, h4, DH_nonneg_of_not_facetCellF F hs ht hx3 hno⟩

end Minimality.FacetCell236
