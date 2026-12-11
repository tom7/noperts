module

public import Minimality.CornerEQCert
public import Minimality.ResidueRows

@[expose] public section

/-!
# Tail Pivot Fact `P*` (`PStarPivot.lean`, HT154)

Formalizes Section 1–2 of `fable160_REPORT166.md` (`pstar_of_not_rupert`):
from `Facts Y s t`, `0 < Y 3 1 + Y 3 2 - 1` (`w > 0`), `1 < Y 3 1`, `Xi > 0`, `Lam > 0`, `Om1 > 0`,
`0 < E.det`, and `¬ IsRupert ((Finset.univ.image Y).image (emb E))`, concludes
`0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]`.
-/

namespace Minimality.PStarPivot

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows

lemma det_y053 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (v : Fin 3 → ℝ) :
    (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, v]).det =
      s * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, v]).det := by
  rw [H.hx3]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]; ring

lemma det_y530 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (v : Fin 3 → ℝ) :
    (Matrix.of ![Y 3 - Y 5, Y 0 - Y 5, v]).det =
      s * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, v]).det := by
  have h1 : Y 3 - Y 5 = s • (Y 4 - Y 0) + (t - 1) • (Y 5 - Y 0) := by
    have hsub : Y 3 - Y 5 = (Y 3 - Y 0) - (Y 5 - Y 0) := by abel
    rw [hsub, H.hx3]; module
  rw [h1]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]; ring

lemma det_y534 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (v : Fin 3 → ℝ) :
    (Matrix.of ![Y 3 - Y 5, Y 4 - Y 5, v]).det =
      (s + t - 1) * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, v]).det := by
  have h1 : Y 3 - Y 5 = s • (Y 4 - Y 0) + (t - 1) • (Y 5 - Y 0) := by
    have hsub : Y 3 - Y 5 = (Y 3 - Y 0) - (Y 5 - Y 0) := by abel
    rw [hsub, H.hx3]; module
  have h4 : Y 4 - Y 5 = (Y 4 - Y 0) - (Y 5 - Y 0) := by abel
  rw [h1, h4]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]; ring

/-- Shared cell-cone membership for `ρ₁ = ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]` on `y = ![Y 0, Y 5, Y 3, Y 6]`. -/
lemma rho1_mem_closure_cellSet {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hw : 0 < Y 3 1 + Y 3 2 - 1) (hq1 : 1 < Y 3 1)
    (hXi : 0 < (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hLam : 0 < (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hOm1 : 0 < (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det) :
    let y : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 5, Y 3, Y 6]
    Function.Injective y ∧ (∀ i : ZMod 4, y i ∈ Finset.univ.image Y) ∧
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) y) ∧
    (![Y 3 0, 0, Y 3 1 + Y 3 2 - 1] : Fin 3 → ℝ) ∈
      closure (cellSet (Finset.univ.image Y) y) := by
  let p := Y 3 0
  let q := Y 3 1
  let r := Y 3 2
  let w := q + r - 1
  let Z := p + w
  let ρ : Fin 3 → ℝ := ![p, 0, w]
  let σ : Fin 3 → ℝ := Y 0 - Y 6
  let y : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 5, Y 3, Y 6]
  have hy0 : y 0 = Y 0 := rfl
  have hy1 : y 1 = Y 5 := rfl
  have hy2 : y 2 = Y 3 := rfl
  have hy3 : y 3 = Y 6 := rfl
  have hy01 : y (0 + 1) = Y 5 := rfl
  have hy11 : y (1 + 1) = Y 3 := rfl
  have hy21 : y (2 + 1) = Y 6 := rfl
  have hy31 : y (3 + 1) = Y 0 := rfl
  have hZ : 0 < Z := add_pos H.p30 hw
  have hq0 : 0 < q := H.p31
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq1
  have hp0 : 0 < p := H.p30
  have he0 : 0 < Y 5 1 := H.p51
  have hb0 : 0 < Y 4 1 := H.p41
  have ha6 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := H.a6
  have hd4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := H.d4
  have hf6 : 0 < -(Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det := by
    have h := H.f6; linarith
  have hs0 : 0 < s := H.hs
  have hst0 : 0 < s + t - 1 := H.hst
  have hyY : ∀ i : ZMod 4, y i ∈ (Finset.univ.image Y) := by
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
    rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)
  -- The 18 strictly positive cell determinants
  have hdet_pos : ∀ (i : ZMod 4) (v : Fin 7), Y v ≠ y i → Y v ≠ y (i + 1) →
      ¬ ((i = 2 ∧ v = 2) ∨ (i = 3 ∧ v = 1)) →
      0 < (Matrix.of ![y (i + 1) - y i, Y v - y i, ρ]).det := by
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
    · -- i=0, v=1: e * w
      rw [hy0, hy01]
      have h : (Matrix.of ![Y 5 - Y 0, Y 1 - Y 0, ρ]).det = Y 5 1 * w := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, ρ, p, q, r, w]; ring
      rw [h]; exact mul_pos he0 hw
    · -- i=0, v=2: Xi
      rw [hy0, hy01]; exact hXi
    · -- i=0, v=3: s * Lam
      rw [hy0, hy01, det_y053 H ρ]; exact mul_pos hs0 hLam
    · -- i=0, v=4: Lam
      rw [hy0, hy01]; exact hLam
    · -- i=0, v=6: e * Z
      rw [hy0, hy01]
      have h : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ρ]).det = Y 5 1 * Z := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6, ρ, p, q, r, w, Z]; ring
      rw [h]; exact mul_pos he0 hZ
    · -- i=1, v=0: s * Lam
      rw [hy1, hy11, det_y530 H ρ]; exact mul_pos hs0 hLam
    · -- i=1, v=1: Om1
      rw [hy1, hy11]; exact hOm1
    · -- i=1, v=2: (q - 1) * (-f6)
      rw [hy1, hy11]
      have h : (Matrix.of ![Y 3 - Y 5, Y 2 - Y 5, ρ]).det =
          (q - 1) * -(Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6, ρ, p, q, r, w]; ring
      rw [h]; exact mul_pos hqm1 hf6
    · -- i=1, v=4: (s + t - 1) * Lam
      rw [hy1, hy11, det_y534 H ρ]; exact mul_pos hst0 hLam
    · -- i=1, v=6: q * (-f6)
      rw [hy1, hy11]
      have h : (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ρ]).det =
          q * -(Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6, ρ, p, q, r, w]; ring
      rw [h]; exact mul_pos hq0 hf6
    · -- i=2, v=0: q * Z
      rw [hy2, hy21]
      have h : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, ρ]).det = q * Z := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6, ρ, p, q, r, w, Z]; ring
      rw [h]; exact mul_pos hq0 hZ
    · -- i=2, v=1: q * p
      rw [hy2, hy21]
      have h : (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, ρ]).det = q * p := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY1, H.hY6, ρ, p, q, r, w]; ring
      rw [h]; exact mul_pos hq0 hp0
    · -- i=2, v=4: q * d4
      rw [hy2, hy21]
      have h : (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ρ]).det =
          q * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6, ρ, p, q, r, w]; ring
      rw [h]; exact mul_pos hq0 hd4
    · -- i=2, v=5: q * (-f6)
      rw [hy2, hy21]
      have h : (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, ρ]).det =
          q * -(Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6, ρ, p, q, r, w]; ring
      rw [h]; exact mul_pos hq0 hf6
    · -- i=3, v=2: Z
      rw [hy3, hy31]
      have h : (Matrix.of ![Y 0 - Y 6, Y 2 - Y 6, ρ]).det = Z := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6, ρ, p, q, r, w, Z]; ring
      rw [h]; exact hZ
    · -- i=3, v=3: q * Z
      rw [hy3, hy31]
      have h : (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, ρ]).det = q * Z := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6, ρ, p, q, r, w, Z]; ring
      rw [h]; exact mul_pos hq0 hZ
    · -- i=3, v=4: b * Z
      rw [hy3, hy31]
      have h : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, ρ]).det = Y 4 1 * Z := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6, ρ, p, q, r, w, Z]; ring
      rw [h]; exact mul_pos hb0 hZ
    · -- i=3, v=5: e * Z
      rw [hy3, hy31]
      have h : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, ρ]).det = Y 5 1 * Z := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6, ρ, p, q, r, w, Z]; ring
      rw [h]; exact mul_pos he0 hZ
  -- All 20 cell determinants ≥ 0
  have hdet_nonneg : ∀ (i : ZMod 4) (v : Fin 7), Y v ≠ y i → Y v ≠ y (i + 1) →
      0 ≤ (Matrix.of ![y (i + 1) - y i, Y v - y i, ρ]).det := by
    intro i v hvi hvi1
    by_cases hnz : (i = 2 ∧ v = 2) ∨ (i = 3 ∧ v = 1)
    · rcases hnz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hy2, hy21]
        have h : (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, ρ]).det = 0 := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6, ρ, p, q, r, w]; ring
        rw [h]
      · rw [hy3, hy31]
        have h : (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, ρ]).det = 0 := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6, ρ]; ring
        rw [h]
    · exact (hdet_pos i v hvi hvi1 hnz).le
  -- Injectivity of `y`
  have hy_inj : Function.Injective y := by
    intro i j hij
    have hZ4 : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
    have hi := hZ4 i
    have hj := hZ4 j
    have h05 : Y 0 ≠ Y 5 := fun h => by
      have := congrArg (fun v => v 1) h; rw [H.hY0] at this; simp at this; linarith
    have h03 : Y 0 ≠ Y 3 := fun h => by
      have := congrArg (fun v => v 1) h; rw [H.hY0] at this; simp at this; linarith
    have h06 : Y 0 ≠ Y 6 := fun h => by
      have := congrArg (fun v => v 0) h; rw [H.hY0, H.hY6] at this; simp at this
    have h53 : Y 5 ≠ Y 3 := fun h => by
      have hdet : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, ρ]).det = 0 := by
        rw [h]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [det_y053 H ρ] at hdet; nlinarith [mul_pos hs0 hLam]
    have h56 : Y 5 ≠ Y 6 := fun h => by
      have := congrArg (fun v => v 1) h; rw [H.hY6] at this; simp at this; linarith
    have h36 : Y 3 ≠ Y 6 := fun h => by
      have := congrArg (fun v => v 1) h; rw [H.hY6] at this; simp at this; linarith
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
    all_goals first | rfl | (
      simp only [hy0, hy1, hy2, hy3] at hij
      first | exact absurd hij h05 | exact absurd hij h03 | exact absurd hij h06 |
              exact absurd hij h53 | exact absurd hij h56 | exact absurd hij h36 |
              exact absurd hij.symm h05 | exact absurd hij.symm h03 | exact absurd hij.symm h06 |
              exact absurd hij.symm h53 | exact absurd hij.symm h56 | exact absurd hij.symm h36)
  -- Witness `q₀ = ρ + ε • ![0, 1, -2]` in `cellSet (univ.image Y) y`
  let dv : Fin 3 → ℝ := ![0, 1, -2]
  have hcell_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (ρ + ε • dv) ∈ cellSet (Finset.univ.image Y) y := by
    have hfin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p_iv ∈ (Finset.univ : Finset (ZMod 4 × Fin 7)),
        Y p_iv.2 ≠ y p_iv.1 → Y p_iv.2 ≠ y (p_iv.1 + 1) →
        0 < (Matrix.of ![y (p_iv.1 + 1) - y p_iv.1, Y p_iv.2 - y p_iv.1, ρ + ε • dv]).det := by
      refine Filter.eventually_all_finset (Finset.univ : Finset (ZMod 4 × Fin 7)) |>.2 fun ⟨i, v⟩ _ => ?_
      by_cases hvi : Y v = y i
      · exact Filter.Eventually.of_forall fun _ h => absurd hvi h
      by_cases hvi1 : Y v = y (i + 1)
      · exact Filter.Eventually.of_forall fun _ _ h => absurd hvi1 h
      by_cases hzero : (i = 2 ∧ v = 2) ∨ (i = 3 ∧ v = 1)
      · rcases hzero with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · filter_upwards [self_mem_nhdsWithin] with ε hε _ _
          have heq : (Matrix.of ![y (2 + 1) - y 2, Y 2 - y 2, ρ + ε • dv]).det = ε * p := by
            rw [hy2, hy21]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, H.hY2, H.hY6, ρ, dv, p, q, r, w]; ring
          rw [heq]; exact mul_pos hε hp0
        · filter_upwards [self_mem_nhdsWithin] with ε hε _ _
          have heq : (Matrix.of ![y (3 + 1) - y 3, Y 1 - y 3, ρ + ε • dv]).det = ε := by
            rw [hy3, hy31]; simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, H.hY0, H.hY1, H.hY6, ρ, dv]; ring
          rw [heq]; exact hε
      · have hpos := hdet_pos i v hvi hvi1 hzero
        have hcont : Continuous fun ε : ℝ =>
            (Matrix.of ![y (i + 1) - y i, Y v - y i, ρ + ε • dv]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          fun_prop
        filter_upwards [(hcont.continuousAt.eventually (lt_mem_nhds (by simpa using hpos))).filter_mono
          nhdsWithin_le_nhds] with ε hε _ _
        exact hε
    filter_upwards [hfin] with ε hε i v hv hvi hvi1
    rcases Finset.mem_image.mp hv with ⟨v', _, rfl⟩
    exact hε (i, v') (Finset.mem_univ _) hvi hvi1
  obtain ⟨ε, hq₀⟩ := hcell_ev.exists
  have hρ_mem : ρ ∈ closure (cellSet (Finset.univ.image Y) y) := by
    refine Minimality.CornerEQ.mem_closure_cellSet hq₀ fun i v hv hvi hvi1 => ?_
    rcases Finset.mem_image.mp hv with ⟨w', _, rfl⟩
    exact hdet_nonneg i w' hvi hvi1
  exact ⟨hy_inj, hyY, ⟨_, hq₀⟩, hρ_mem⟩

/-- Shared `convSet` closure membership for `σ = Y 0 - Y 6` on `y = ![Y 0, Y 5, Y 3, Y 6]`. -/
theorem sigma06_mem_closure_convSet {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    {y : ZMod 4 → Fin 3 → ℝ} (hy0 : y 0 = Y 0) (hy1 : y 1 = Y 5) (hy2 : y 2 = Y 3) (hy3 : y 3 = Y 6)
    {q₀ : Fin 3 → ℝ} (hy_inj : Function.Injective y)
    (hyY : ∀ i : ZMod 4, y i ∈ Finset.univ.image Y)
    (hq₀ : q₀ ∈ cellSet (Finset.univ.image Y) y) :
    Y 0 - Y 6 ∈ closure (convSet y) := by
  have hs0 : 0 < s := H.hs
  have ha6 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := H.a6
  refine Minimality.CornerEQ.mem_closure_convSet (cellSet_subset_convSet (by norm_num) hy_inj hyY hq₀) fun i => ?_
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
    (by decide : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) i
  rcases hi with rfl | rfl | rfl | rfl
  · rw [show (0 : ZMod 4) + 1 = 1 by decide, show (0 : ZMod 4) + 2 = 2 by decide, hy0, hy1, hy2]
    dsimp [omega]; rw [det_y053 H]
    have heq : (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, Y 0 - Y 6]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]; exact (mul_pos hs0 ha6).le
  · rw [show (1 : ZMod 4) + 1 = 2 by decide, show (1 : ZMod 4) + 2 = 3 by decide, hy1, hy2, hy3]
    dsimp [omega]
    have heq : (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, Y 0 - Y 6]).det =
        s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      rw [show Y 3 - Y 5 = s • (Y 4 - Y 0) + (t - 1) • (Y 5 - Y 0) by
        have hsub : Y 3 - Y 5 = (Y 3 - Y 0) - (Y 5 - Y 0) := by abel
        rw [hsub, H.hx3]; module]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul]; ring
    rw [heq]; exact (mul_pos hs0 ha6).le
  · rw [show (2 : ZMod 4) + 1 = 3 by decide, show (2 : ZMod 4) + 2 = 0 by decide, hy2, hy3, hy0]
    dsimp [omega]
    have heq : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, Y 0 - Y 6]).det = 0 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]
  · rw [show (3 : ZMod 4) + 1 = 0 by decide, show (3 : ZMod 4) + 2 = 1 by decide, hy3, hy0, hy1]
    dsimp [omega]
    have heq : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, Y 0 - Y 6]).det = 0 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]

theorem pstar_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hw : 0 < Y 3 1 + Y 3 2 - 1) (hq1 : 1 < Y 3 1)
    (hXi : 0 < (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hLam : 0 < (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hOm1 : 0 < (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1] := by
  let y : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 5, Y 3, Y 6]
  obtain ⟨hy_inj, hyY, ⟨_, hq₀⟩, hρ_mem⟩ := rho1_mem_closure_cellSet H hw hq1 hXi hLam hOm1
  have hσ_mem := sigma06_mem_closure_convSet H rfl rfl rfl rfl hy_inj hyY hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE y hy_inj
    (Finset.univ.image Y) hyY hρ_mem hσ_mem hlt)

end Minimality.PStarPivot

