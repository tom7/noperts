import Minimality.PStarPivot

/-!
# Tail `Lam > 0` Conv-Pair Facts `R2`, `R3` (`TailLamPos.lean`, HT158)

Formalizes `fable160_DESIGN182.md` §2 and `fable160_REPORT189.md` §1–3:
* **`r2_of_not_rupert`** (and **`r2_of_tr024`**):
  `0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 5)) ⬝ᵥ ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]`
  using `RimCell.isRupert_of_conv_pair_closure` on `y = ![Y 0, Y 5, Y 3, Y 6]`,
  `ρ₁ = ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]`, `σ = Y 0 - Y 5`.
* **`r3_of_not_rupert`**:
  `0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 5)) ⬝ᵥ ![Y 3 0 * (Y 4 0 + Y 4 1 + Y 4 2 - 1), Y 4 1 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1)), (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 3 0 * Y 4 1]`
  from `Facts Y s t`, `0 < W`, `g < 0`, `0 < Lam`, `0 < E.det`, `¬ IsRupert`.
-/

namespace Minimality.TailLamPos

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows

private lemma det_y053 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (v : Fin 3 → ℝ) :
    (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, v]).det =
      s * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, v]).det := by
  rw [H.hx3]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]; ring

private lemma det_y530 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (v : Fin 3 → ℝ) :
    (Matrix.of ![Y 3 - Y 5, Y 0 - Y 5, v]).det =
      s * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, v]).det := by
  have h1 : Y 3 - Y 5 = s • (Y 4 - Y 0) + (t - 1) • (Y 5 - Y 0) := by
    have hsub : Y 3 - Y 5 = (Y 3 - Y 0) - (Y 5 - Y 0) := by abel
    rw [hsub, H.hx3]; module
  rw [h1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]; ring

private lemma det_y534 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (v : Fin 3 → ℝ) :
    (Matrix.of ![Y 3 - Y 5, Y 4 - Y 5, v]).det =
      (s + t - 1) * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, v]).det := by
  have h1 : Y 3 - Y 5 = s • (Y 4 - Y 0) + (t - 1) • (Y 5 - Y 0) := by
    have hsub : Y 3 - Y 5 = (Y 3 - Y 0) - (Y 5 - Y 0) := by abel
    rw [hsub, H.hx3]; module
  have h4 : Y 4 - Y 5 = (Y 4 - Y 0) - (Y 5 - Y 0) := by abel
  rw [h1, h4]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]; ring

private def y0536 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 5, Y 3, Y 6]

private lemma hy_mem_image {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 4, y0536 Y i ∈ Finset.univ.image Y := by
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

private lemma det3_add_smul (a b u v : Fin 3 → ℝ) (ε : ℝ) :
    (Matrix.of ![a, b, u + ε • v]).det =
      (Matrix.of ![a, b, u]).det + ε * (Matrix.of ![a, b, v]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma sigma05_mem_closure_convSet {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    {q₀ : Fin 3 → ℝ} (hy_inj : Function.Injective (y0536 Y))
    (hq₀ : q₀ ∈ cellSet (Finset.univ.image Y) (y0536 Y)) :
    Y 0 - Y 5 ∈ closure (convSet (y0536 Y)) := by
  have hy0 : y0536 Y 0 = Y 0 := rfl
  have hy1 : y0536 Y 1 = Y 5 := rfl
  have hy2 : y0536 Y 2 = Y 3 := rfl
  have hy3 : y0536 Y 3 = Y 6 := rfl
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) hy_inj hy_mem_image hq₀) fun i => ?_
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) i
  rcases hi with rfl | rfl | rfl | rfl
  · dsimp [omega]
    rw [show (0 : ZMod 4) + 1 = 1 by decide, show (0 : ZMod 4) + 2 = 2 by decide, hy0, hy1, hy2]
    have heq : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, Y 0 - Y 5]).det = 0 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]
  · dsimp [omega]
    rw [show (1 : ZMod 4) + 1 = 2 by decide, show (1 : ZMod 4) + 2 = 3 by decide, hy1, hy2, hy3]
    have heq : (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, Y 0 - Y 5]).det =
        -s * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det := by
      have h35 : Y 3 - Y 5 = (Y 3 - Y 0) - (Y 5 - Y 0) := by abel
      rw [h35, H.hx3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul]; ring
    rw [heq]; simpa only [mul_neg, neg_mul] using (mul_pos H.hs (neg_pos.mpr H.b5)).le
  · dsimp [omega]
    rw [show (2 : ZMod 4) + 1 = 3 by decide, show (2 : ZMod 4) + 2 = 0 by decide, hy2, hy3, hy0]
    have heq : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, Y 0 - Y 5]).det =
        -s * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det := by
      have h63 : Y 6 - Y 3 = (Y 6 - Y 0) - (Y 3 - Y 0) := by abel
      have h03 : Y 0 - Y 3 = -(Y 3 - Y 0) := by abel
      rw [h63, h03, H.hx3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
        Pi.neg_apply, smul_eq_mul]; ring
    rw [heq]; simpa only [mul_neg, neg_mul] using (mul_pos H.hs (neg_pos.mpr H.b5)).le
  · dsimp [omega]
    rw [show (3 : ZMod 4) + 1 = 0 by decide, show (3 : ZMod 4) + 2 = 1 by decide, hy3, hy0, hy1]
    have heq : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, Y 0 - Y 5]).det = 0 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]

/-- **HT158 (`r2_of_not_rupert`)**:
`0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 5)) ⬝ᵥ ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]`. -/
theorem r2_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hw : 0 < Y 3 1 + Y 3 2 - 1) (hq1 : 1 < Y 3 1)
    (hXi : 0 < (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hLam : 0 < (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hOm1 : 0 < (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 5)) ⬝ᵥ ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1] := by
  obtain ⟨hy_inj, _, ⟨q₀, hq₀⟩, hρ_mem⟩ :=
    Minimality.PStarPivot.rho1_mem_closure_cellSet H hw hq1 hXi hLam hOm1
  have hσ_mem := sigma05_mem_closure_convSet H hy_inj hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE (y0536 Y)
    hy_inj (Finset.univ.image Y) hy_mem_image hρ_mem hσ_mem hlt)

/-- Derives `Xi > 0` and `Om1 > 0` from `Facts Y s t`, `0 < W`, `1 < Y 3 1`, `0 < Lam`, and
`Tr024 < 0`. -/
theorem xi_om1_of_tr024 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hw : 0 < Y 3 1 + Y 3 2 - 1) (hq1 : 1 < Y 3 1)
    (hLam : 0 < (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (htr024 : (Matrix.of ![Y 5 - Y 3, Y 2 - Y 0, Y 4 - Y 0]).det < 0) :
    0 < (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det ∧
    0 < (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det := by
  have hXi_id : (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
      s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
      (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) * (Y 3 1 - 1) := by
    have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
    rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, H.hY0, H.hY2, H.hY6]; ring
  have hXi : 0 < (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det := by
    rw [hXi_id]
    exact add_pos (mul_pos H.hs H.a2) (mul_pos (neg_pos.mpr H.c6) (sub_pos.mpr hq1))
  have htr_id : (Matrix.of ![Y 5 - Y 3, Y 2 - Y 0, Y 4 - Y 0]).det =
      (1 - t) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
    have h53 : Y 5 - Y 3 = (Y 5 - Y 0) - (Y 3 - Y 0) := by abel
    rw [h53, H.hx3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]; ring
  have ht_gt : 1 < t := by
    rw [htr_id] at htr024
    have hneg : 1 - t < 0 := by
      by_contra hle; push Not at hle
      linarith [mul_nonneg hle H.a2.le]
    linarith
  have hOm1_id : (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
      s * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det +
      (Y 3 1 + Y 3 2 - 1) * (s * Y 4 1 + (t - 1) * Y 5 1) := by
    have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
    have h35 : Y 3 - Y 5 = (Y 3 - Y 0) - (Y 5 - Y 0) := by abel
    rw [h35, H.hx3, h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, H.hY0, H.hY1]; ring
  have hOm1 : 0 < (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det := by
    rw [hOm1_id]
    exact add_pos (mul_pos H.hs hLam)
      (mul_pos hw (add_pos (mul_pos H.hs H.p41) (mul_pos (sub_pos.mpr ht_gt) H.p51)))
  exact ⟨hXi, hOm1⟩

/-- **HT158 (`r2_of_tr024`)**: derives `Xi > 0` and `Om1 > 0` from `1 < Y 3 1`, `0 < Lam`,
and `Tr024 = det(Y 5 - Y 3, Y 2 - Y 0, Y 4 - Y 0) < 0`. -/
theorem r2_of_tr024 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hw : 0 < Y 3 1 + Y 3 2 - 1) (hq1 : 1 < Y 3 1)
    (hLam : 0 < (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (htr024 : (Matrix.of ![Y 5 - Y 3, Y 2 - Y 0, Y 4 - Y 0]).det < 0)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 5)) ⬝ᵥ ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1] := by
  obtain ⟨hXi, hOm1⟩ := xi_om1_of_tr024 H hw hq1 hLam htr024
  exact r2_of_not_rupert H hw hq1 hXi hLam hOm1 E hE hnot

set_option maxHeartbeats 400000 in
/-- Shared `cellSet` closure membership for `ρ₄` on `y = ![Y 0, Y 5, Y 3, Y 6]`, needing only
`0 < Q` in place of `0 < Lam`. -/
theorem rho4_mem_closure_cellSet {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hw : 0 < Y 3 1 + Y 3 2 - 1)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hQ : 0 < (Y 4 0 + Y 4 1 + Y 4 2 - 1) -
      t * ((Y 4 0 - 1) * (Y 5 1 + Y 5 2) - (Y 5 0 - 1) * (Y 4 1 + Y 4 2))) :
    Function.Injective (y0536 Y) ∧
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0536 Y)) ∧
    ![Y 3 0 * (Y 4 0 + Y 4 1 + Y 4 2 - 1),
      Y 4 1 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1)),
      (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 3 0 * Y 4 1] ∈
      closure (cellSet (Finset.univ.image Y) (y0536 Y)) := by
  let p := Y 3 0
  let q := Y 3 1
  let r := Y 3 2
  let W := q + r - 1
  let a := Y 4 0
  let b := Y 4 1
  let c := Y 4 2
  let d := Y 5 0
  let e := Y 5 1
  let f := Y 5 2
  let ρ₄ : Fin 3 → ℝ := ![p * (a + b + c - 1), b * (p + W), W * (a + c - 1) - p * b]
  let y := y0536 Y
  have hy0 : y 0 = Y 0 := rfl
  have hy1 : y 1 = Y 5 := rfl
  have hy2 : y 2 = Y 3 := rfl
  have hy3 : y 3 = Y 6 := rfl
  have hy01 : y (0 + 1) = Y 5 := rfl
  have hy11 : y (1 + 1) = Y 3 := rfl
  have hy21 : y (2 + 1) = Y 6 := rfl
  have hy31 : y (3 + 1) = Y 0 := rfl
  let B' : ℝ := (a - 1) * (e + f) - (d - 1) * (b + c)
  let Q : ℝ := (a + b + c - 1) - t * B'
  change 0 < Q at hQ
  have hmg : 0 < -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := neg_pos.mpr hg
  have hmb2 : 0 < -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := neg_pos.mpr H.b2
  have hmc6 : 0 < -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := neg_pos.mpr H.c6
  have hmf1 : 0 < -(Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 1 - Y 2]).det := by
    have h := H.f1; linarith
  have hdet_pos : ∀ (i : ZMod 4) (v : Fin 7), Y v ≠ y i → Y v ≠ y (i + 1) →
      ¬ ((i = 2 ∧ v = 2) ∨ (i = 3 ∧ v = 4)) →
      0 < (Matrix.of ![y (i + 1) - y i, Y v - y i, ρ₄]).det := by
    intro i v hvi hvi1 hnz
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) i
    have hv7 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 :=
      (by decide : ∀ u : Fin 7, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6) v
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hv7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      try (exact absurd rfl hvi)
      try (exact absurd rfl hvi1)
      try (exact absurd (Or.inl ⟨rfl, rfl⟩) hnz)
      try (exact absurd (Or.inr ⟨rfl, rfl⟩) hnz)
    · -- E05 v=1: b*s*a2 + e*(-g) + r*a6
      rw [hy0, hy01]
      have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
      have h : (Matrix.of ![Y 5 - Y 0, Y 1 - Y 0, ρ₄]).det =
          b * s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
          e * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) +
          r * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
        dsimp [ρ₄, W, p, q, r, a, b, c, d, e, f]; rw [h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          H.hY0, H.hY1, H.hY2, H.hY6]; ring
      rw [h]; exact add_pos (add_pos (mul_pos (mul_pos H.p41 H.hs) H.a2) (mul_pos H.p51 hmg))
        (mul_pos H.p32 H.a6)
    · -- E05 v=2: s*a2*(-b2) + (-c6)*(-g)
      rw [hy0, hy01]
      have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
      have h : (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ρ₄]).det =
          s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det *
            (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) +
          (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) *
            (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) := by
        dsimp [ρ₄, W, p, q, r, a, b, c, d, e, f]; rw [h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          H.hY0, H.hY2, H.hY6]; ring
      rw [h]; exact add_pos (mul_pos (mul_pos H.hs H.a2) hmb2) (mul_pos hmc6 hmg)
    · -- E05 v=3: s*a6*Q
      rw [hy0, hy01]
      have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
      have h : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, ρ₄]).det =
          s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det * Q := by
        dsimp [ρ₄, Q, B', W, p, q, r, a, b, c, d, e, f]; rw [h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          H.hY0, H.hY6]; ring
      rw [h]; exact mul_pos (mul_pos H.hs H.a6) hQ
    · -- E05 v=4: a6*Q
      rw [hy0, hy01]
      have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
      have h : (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ρ₄]).det =
          (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det * Q := by
        dsimp [ρ₄, Q, B', W, p, q, r, a, b, c, d, e, f]; rw [h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          H.hY0, H.hY6]; ring
      rw [h]; exact mul_pos H.a6 hQ
    · -- E05 v=6: a6*d0
      rw [hy0, hy01]
      have h : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ρ₄]).det =
          (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
        dsimp [ρ₄, W, p, q, r, a, b, c, d, e, f]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos H.a6 H.d0
    · -- E53 v=0: s*a6*Q
      rw [hy1, hy11]
      have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
      have h : (Matrix.of ![Y 3 - Y 5, Y 0 - Y 5, ρ₄]).det =
          s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det * Q := by
        have h35 : Y 3 - Y 5 = (Y 3 - Y 0) - (Y 5 - Y 0) := by abel
        have h05 : Y 0 - Y 5 = -(Y 5 - Y 0) := by abel
        dsimp [ρ₄, Q, B', W, p, q, r, a, b, c, d, e, f]; rw [h35, h05, h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul,
          H.hY0, H.hY6]; ring
      rw [h]; exact mul_pos (mul_pos H.hs H.a6) hQ
    · -- E53 v=1: a2 * E53v1 = (-f1)*a6*Q + a1*d5*(-g)
      rw [hy1, hy11]
      have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
      have h : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det *
            (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ρ₄]).det =
          (-(Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 1 - Y 2]).det) *
            (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det * Q +
          (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det *
            (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) := by
        have h35 : Y 3 - Y 5 = (Y 3 - Y 0) - (Y 5 - Y 0) := by abel
        dsimp [ρ₄, Q, B', W, p, q, r, a, b, c, d, e, f]; rw [h35, h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          H.hY0, H.hY1, H.hY2, H.hY6]; ring
      have hprod : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det *
          (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ρ₄]).det := by
        rw [h]; exact add_pos (mul_pos (mul_pos hmf1 H.a6) hQ) (mul_pos (mul_pos H.a1 H.d5) hmg)
      exact pos_of_mul_pos_right hprod H.a2.le
    · -- E53 v=2: d5*(-g)
      rw [hy1, hy11]
      have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
      have h : (Matrix.of ![Y 3 - Y 5, Y 2 - Y 5, ρ₄]).det =
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det *
            (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) := by
        have h35 : Y 3 - Y 5 = (Y 3 - Y 0) - (Y 5 - Y 0) := by abel
        dsimp [ρ₄, W, p, q, r, a, b, c, d, e, f]; rw [h35, h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          H.hY0, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos H.d5 hmg
    · -- E53 v=4: (s+t-1)*a6*Q
      rw [hy1, hy11]
      have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
      have h : (Matrix.of ![Y 3 - Y 5, Y 4 - Y 5, ρ₄]).det =
          (s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det * Q := by
        have h35 : Y 3 - Y 5 = (Y 3 - Y 0) - (Y 5 - Y 0) := by abel
        have h45 : Y 4 - Y 5 = (Y 4 - Y 0) - (Y 5 - Y 0) := by abel
        dsimp [ρ₄, Q, B', W, p, q, r, a, b, c, d, e, f]; rw [h35, h45, h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          H.hY0, H.hY6]; ring
      rw [h]; exact mul_pos (mul_pos H.hst H.a6) hQ
    · -- E53 v=6: t*a6*d5
      rw [hy1, hy11]
      have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
      have h : (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ρ₄]).det =
          t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
        have h35 : Y 3 - Y 5 = (Y 3 - Y 0) - (Y 5 - Y 0) := by abel
        dsimp [ρ₄, W, p, q, r, a, b, c, d, e, f]; rw [h35, h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          H.hY0, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos (mul_pos H.ht H.a6) H.d5
    · -- E36 v=0: t*a6*d0
      rw [hy2, hy21]
      have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
      have h : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, ρ₄]).det =
          t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
        have h63 : Y 6 - Y 3 = (Y 6 - Y 0) - (Y 3 - Y 0) := by abel
        have h03 : Y 0 - Y 3 = -(Y 3 - Y 0) := by abel
        dsimp [ρ₄, W, p, q, r, a, b, c, d, e, f]; rw [h63, h03, h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul,
          H.hY0, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos (mul_pos H.ht H.a6) H.d0
    · -- E36 v=1: t*p*a6
      rw [hy2, hy21]
      have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
      have h : (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, ρ₄]).det =
          t * p * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
        have h63 : Y 6 - Y 3 = (Y 6 - Y 0) - (Y 3 - Y 0) := by abel
        have h13 : Y 1 - Y 3 = (Y 1 - Y 0) - (Y 3 - Y 0) := by abel
        dsimp [ρ₄, W, p, q, r, a, b, c, d, e, f]; rw [h63, h13, h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          H.hY0, H.hY1, H.hY6]; ring
      rw [h]; exact mul_pos (mul_pos H.ht H.p30) H.a6
    · -- E36 v=4: t*a6*d4
      rw [hy2, hy21]
      have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
      have h : (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ρ₄]).det =
          t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
        have h63 : Y 6 - Y 3 = (Y 6 - Y 0) - (Y 3 - Y 0) := by abel
        have h43 : Y 4 - Y 3 = (Y 4 - Y 0) - (Y 3 - Y 0) := by abel
        dsimp [ρ₄, W, p, q, r, a, b, c, d, e, f]; rw [h63, h43, h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          H.hY0, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos (mul_pos H.ht H.a6) H.d4
    · -- E36 v=5: t*a6*d5
      rw [hy2, hy21]
      have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
      have h : (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, ρ₄]).det =
          t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
        have h63 : Y 6 - Y 3 = (Y 6 - Y 0) - (Y 3 - Y 0) := by abel
        have h53 : Y 5 - Y 3 = (Y 5 - Y 0) - (Y 3 - Y 0) := by abel
        dsimp [ρ₄, W, p, q, r, a, b, c, d, e, f]; rw [h63, h53, h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          H.hY0, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos (mul_pos H.ht H.a6) H.d5
    · -- E60 v=1: b*d0
      rw [hy3, hy31]
      have h : (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, ρ₄]).det =
          b * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
        dsimp [ρ₄, W, p, q, r, a, b, c, d, e, f]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos H.p41 H.d0
    · -- E60 v=2: (-b2)*d0
      rw [hy3, hy31]
      have h : (Matrix.of ![Y 0 - Y 6, Y 2 - Y 6, ρ₄]).det =
          (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
        dsimp [ρ₄, W, p, q, r, a, b, c, d, e, f]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos hmb2 H.d0
    · -- E60 v=3: t*a6*d0
      rw [hy3, hy31]
      have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
      have h : (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, ρ₄]).det =
          t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
        have h36 : Y 3 - Y 6 = (Y 3 - Y 0) - (Y 6 - Y 0) := by abel
        dsimp [ρ₄, W, p, q, r, a, b, c, d, e, f]; rw [h36, h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          H.hY0, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos (mul_pos H.ht H.a6) H.d0
    · -- E60 v=5: a6*d0
      rw [hy3, hy31]
      have h : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, ρ₄]).det =
          (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
        dsimp [ρ₄, W, p, q, r, a, b, c, d, e, f]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos H.a6 H.d0
  have hdet_nonneg : ∀ (i : ZMod 4) (v : Fin 7), Y v ≠ y i → Y v ≠ y (i + 1) →
      0 ≤ (Matrix.of ![y (i + 1) - y i, Y v - y i, ρ₄]).det := by
    intro i v hvi hvi1
    by_cases hnz : (i = 2 ∧ v = 2) ∨ (i = 3 ∧ v = 4)
    · rcases hnz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hy2, hy21]
        have h : (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, ρ₄]).det = 0 := by
          dsimp [ρ₄, W, p, q, r, a, b, c]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6]; ring
        rw [h]
      · rw [hy3, hy31]
        have h : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, ρ₄]).det = 0 := by
          dsimp [ρ₄, W, p, q, r, a, b, c]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6]; ring
        rw [h]
    · exact (hdet_pos i v hvi hvi1 hnz).le
  have hy_inj : Function.Injective y := by
    intro i j hij
    have hZ4 : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
    have hi := hZ4 i
    have hj := hZ4 j
    have h05 : Y 0 ≠ Y 5 := fun h => by
      have := congrArg (fun v => v 1) h; rw [H.hY0] at this; simp at this; linarith [H.p51]
    have h03 : Y 0 ≠ Y 3 := fun h => by
      have := congrArg (fun v => v 1) h; rw [H.hY0] at this; simp at this; linarith [H.p31]
    have h06 : Y 0 ≠ Y 6 := fun h => by
      have := congrArg (fun v => v 0) h; rw [H.hY0, H.hY6] at this; simp at this
    have h53 : Y 5 ≠ Y 3 := fun h => by
      have hdet : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, ρ₄]).det = 0 := by
        rw [h]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      have heq : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, ρ₄]).det =
          s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det * Q := by
        have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
        dsimp [ρ₄, Q, B', W, p, q, r, a, b, c, d, e, f]; rw [h3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          H.hY0, H.hY6]; ring
      rw [heq] at hdet; exact absurd hdet (mul_pos (mul_pos H.hs H.a6) hQ).ne'
    have h56 : Y 5 ≠ Y 6 := fun h => by
      have := congrArg (fun v => v 1) h; rw [H.hY6] at this; simp at this; linarith [H.p51]
    have h36 : Y 3 ≠ Y 6 := fun h => by
      have := congrArg (fun v => v 1) h; rw [H.hY6] at this; simp at this; linarith [H.p31]
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
    all_goals first | rfl | (
      simp only [hy0, hy1, hy2, hy3] at hij
      first | exact absurd hij h05 | exact absurd hij h03 | exact absurd hij h06 |
              exact absurd hij h53 | exact absurd hij h56 | exact absurd hij h36 |
              exact absurd hij.symm h05 | exact absurd hij.symm h03 | exact absurd hij.symm h06 |
              exact absurd hij.symm h53 | exact absurd hij.symm h56 | exact absurd hij.symm h36)
  -- Interior witness `q₀ = ρ₄ + ε • ![1, 0, 0]` in `cellSet (univ.image Y) y`
  let dv : Fin 3 → ℝ := ![1, 0, 0]
  let detFn : ZMod 4 × Fin 7 → (Fin 3 → ℝ) → ℝ := fun p_iv q_v =>
    (Matrix.of ![y (p_iv.1 + 1) - y p_iv.1, Y p_iv.2 - y p_iv.1, q_v]).det
  let S : Finset (ZMod 4 × Fin 7) := Finset.univ.filter (fun p_iv => 0 < detFn p_iv ρ₄)
  have hS_ne : S.Nonempty := by
    refine ⟨(0, 6), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    dsimp [detFn]
    rw [show (0 : ZMod 4) + 1 = 1 by decide, hy0, hy1]
    have h : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ρ₄]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
      dsimp [ρ₄, W, p, q, r, a, b, c, d, e, f]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
    rw [h]; exact mul_pos H.a6 H.d0
  let ε : ℝ := (S.inf' hS_ne fun p_iv => detFn p_iv ρ₄ / (|detFn p_iv dv| + 1)) / 2
  have hε : 0 < ε := by
    apply half_pos
    rw [Finset.lt_inf'_iff]
    intro p_iv hp_iv
    exact div_pos (Finset.mem_filter.mp hp_iv).2 (add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos)
  have hq₀ : (ρ₄ + ε • dv) ∈ cellSet (Finset.univ.image Y) y := by
    intro i v hv hvi hvi1
    rcases Finset.mem_image.mp hv with ⟨v', _, rfl⟩
    by_cases hzero : (i = 2 ∧ v' = 2) ∨ (i = 3 ∧ v' = 4)
    · rcases hzero with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hy2, hy21, det3_add_smul]
        have h0 : (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, ρ₄]).det = 0 := by
          dsimp [ρ₄, W, p, q, r, a, b, c]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6]; ring
        have hd : (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, dv]).det = W := by
          dsimp [W, p, q, r, dv]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6]; ring
        rw [h0, hd, zero_add]; exact mul_pos hε hw
      · rw [hy3, hy31, det3_add_smul]
        have h0 : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, ρ₄]).det = 0 := by
          dsimp [ρ₄, W, p, q, r, a, b, c]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6]; ring
        have hd : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, dv]).det = b := by
          dsimp [b, dv]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6]; ring
        rw [h0, hd, zero_add]; exact mul_pos hε H.p41
    · have hpos := hdet_pos i v' hvi hvi1 hzero
      have hp_mem : (i, v') ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      have hle_ε : ε ≤ detFn (i, v') ρ₄ / (|detFn (i, v') dv| + 1) / 2 :=
        div_le_div_of_nonneg_right (Finset.inf'_le _ hp_mem) (by norm_num)
      have hlin := det3_add_smul (y (i + 1) - y i) (Y v' - y i) ρ₄ dv ε
      change (Matrix.of ![y (i + 1) - y i, Y v' - y i, ρ₄ + ε • dv]).det =
        detFn (i, v') ρ₄ + ε * detFn (i, v') dv at hlin
      rw [hlin]
      have hden : 0 < |detFn (i, v') dv| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
      have hmul_ub : ε * |detFn (i, v') dv| < detFn (i, v') ρ₄ := by
        calc ε * |detFn (i, v') dv|
            ≤ (detFn (i, v') ρ₄ / (|detFn (i, v') dv| + 1) / 2) * |detFn (i, v') dv| :=
              mul_le_mul_of_nonneg_right hle_ε (abs_nonneg _)
          _ = (detFn (i, v') ρ₄ / 2) * (|detFn (i, v') dv| / (|detFn (i, v') dv| + 1)) := by ring
          _ < (detFn (i, v') ρ₄ / 2) * 1 := by
              apply mul_lt_mul_of_pos_left _ (half_pos hpos)
              rw [div_lt_one hden]; linarith
          _ < detFn (i, v') ρ₄ := by linarith
      have habs : -(ε * |detFn (i, v') dv|) ≤ ε * detFn (i, v') dv := by
        have := mul_le_mul_of_nonneg_left (neg_abs_le (detFn (i, v') dv)) hε.le
        linarith
      linarith
  have hρ_mem : ρ₄ ∈ closure (cellSet (Finset.univ.image Y) y) := by
    refine Minimality.CornerEQ.mem_closure_cellSet hq₀ fun i v hv hvi hvi1 => ?_
    rcases Finset.mem_image.mp hv with ⟨w', _, rfl⟩
    exact hdet_nonneg i w' hvi hvi1
  exact ⟨hy_inj, ⟨_, hq₀⟩, hρ_mem⟩

/-- Helper: `0 < Q` from `Facts Y s t` and `0 < Lam`. -/
theorem q_pos_of_lam_pos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hLam : 0 < (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det) :
    0 < (Y 4 0 + Y 4 1 + Y 4 2 - 1) -
      t * ((Y 4 0 - 1) * (Y 5 1 + Y 5 2) - (Y 5 0 - 1) * (Y 4 1 + Y 4 2)) := by
  have hQ_id : Y 3 1 * ((Y 4 0 + Y 4 1 + Y 4 2 - 1) -
      t * ((Y 4 0 - 1) * (Y 5 1 + Y 5 2) - (Y 5 0 - 1) * (Y 4 1 + Y 4 2))) =
      Y 4 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det +
      t * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det := by
    have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
    rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, H.hY0, H.hY2, H.hY6]; ring
  have hprod : 0 < Y 3 1 * ((Y 4 0 + Y 4 1 + Y 4 2 - 1) -
      t * ((Y 4 0 - 1) * (Y 5 1 + Y 5 2) - (Y 5 0 - 1) * (Y 4 1 + Y 4 2))) := by
    rw [hQ_id]; exact add_pos (mul_pos H.p41 H.d0) (mul_pos H.ht hLam)
  exact pos_of_mul_pos_right hprod H.p31.le

/-- **HT161(a) (`r3_of_not_rupert_of_Q`)**:
`R3` with `0 < Q` in place of `0 < Lam` (valid on all in-domain tail shapes, including `Lam ≤ 0`). -/
theorem r3_of_not_rupert_of_Q {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hw : 0 < Y 3 1 + Y 3 2 - 1)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hQ : 0 < (Y 4 0 + Y 4 1 + Y 4 2 - 1) -
      t * ((Y 4 0 - 1) * (Y 5 1 + Y 5 2) - (Y 5 0 - 1) * (Y 4 1 + Y 4 2)))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 5)) ⬝ᵥ
      ![Y 3 0 * (Y 4 0 + Y 4 1 + Y 4 2 - 1),
        Y 4 1 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1)),
        (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 3 0 * Y 4 1] := by
  obtain ⟨hy_inj, ⟨_, hq₀⟩, hρ_mem⟩ := rho4_mem_closure_cellSet H hw hg hQ
  have hσ_mem := sigma05_mem_closure_convSet H hy_inj hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE (y0536 Y) hy_inj
    (Finset.univ.image Y) hy_mem_image hρ_mem hσ_mem hlt)

/-- **HT158 (`r3_of_not_rupert`)**:
`0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 5)) ⬝ᵥ ρ₄`. -/
theorem r3_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hw : 0 < Y 3 1 + Y 3 2 - 1)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hLam : 0 < (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 5)) ⬝ᵥ
      ![Y 3 0 * (Y 4 0 + Y 4 1 + Y 4 2 - 1),
        Y 4 1 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1)),
        (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 3 0 * Y 4 1] :=
  r3_of_not_rupert_of_Q H hw hg (q_pos_of_lam_pos H hLam) E hE hnot

/-- **HT161(b) (`r4_of_not_rupert_of_Q`)**:
`0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ ρ₄` (same cell side as `R3`, `σ = Y 0 - Y 6` conv side as `P*`). -/
theorem r4_of_not_rupert_of_Q {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hw : 0 < Y 3 1 + Y 3 2 - 1)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hQ : 0 < (Y 4 0 + Y 4 1 + Y 4 2 - 1) -
      t * ((Y 4 0 - 1) * (Y 5 1 + Y 5 2) - (Y 5 0 - 1) * (Y 4 1 + Y 4 2)))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ
      ![Y 3 0 * (Y 4 0 + Y 4 1 + Y 4 2 - 1),
        Y 4 1 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1)),
        (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 3 0 * Y 4 1] := by
  obtain ⟨hy_inj, ⟨_, hq₀⟩, hρ_mem⟩ := rho4_mem_closure_cellSet H hw hg hQ
  have hσ_mem := PStarPivot.sigma06_mem_closure_convSet H rfl rfl rfl rfl hy_inj hy_mem_image hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE (y0536 Y) hy_inj
    (Finset.univ.image Y) hy_mem_image hρ_mem hσ_mem hlt)

end Minimality.TailLamPos

