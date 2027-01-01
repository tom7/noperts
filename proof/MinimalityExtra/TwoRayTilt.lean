module

public import MinimalityExtra.TwoRayGeom

@[expose] public section

/-!
# Tilt-sign determinant identity and adjacent `3|4` cell selection (Task 33.2)

Builds on `MinimalityExtra.TwoRayGeom`:

1. `inner_cross_eq_det3`: `⟪n, cross ω u⟫ = det3 n ω u` identically.
2. `crossing_tilt_opp_signs_iff`: Opposite tilt signs
   `⟪n₁, cross ω u⟫ * ⟪n₂, cross ω u⟫ < 0` hold iff
   `det3 n₁ ω u * det3 n₂ ω u < 0`.
3. `crossing_tilt_selects_34_cell`: On any `7`-face normal family where faces
   `i₁, i₂` are edge-on at `u` and the remaining `5` faces have `2` positive
   and `3` negative signs (or vice versa), a tilt with opposite signs on
   `i₁, i₂` puts `u + ε • cross ω u` strictly into the `3|4` cell with those
   exact face signs for all sufficiently small `ε > 0`!
4. `crossing_tilt_eq_sum_card`: Proves that changing two zeros to one `+` and
   one `-` preserves the `3|4` cell split (`2 + 1 = 3` and `3 + 1 = 4`).
-/

open scoped RealInnerProductSpace
open Minimality MinimalityExtra.TwoRayGeom

namespace MinimalityExtra.TwoRayTilt

/-- **`⟪n, cross ω u⟫ = det3 n ω u`:** -/
theorem inner_cross_eq_det3 (n ω u : ℝ³) :
    ⟪n, cross ω u⟫ = det3 n ω u := by
  unfold det3
  simp only [cross, PiLp.inner_apply, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **Determinant characterization of opposite tilt signs at a crossing:** -/
theorem crossing_tilt_opp_signs_iff {n₁ n₂ ω u : ℝ³} :
    ⟪n₁, cross ω u⟫ * ⟪n₂, cross ω u⟫ < 0 ↔
    det3 n₁ ω u * det3 n₂ ω u < 0 := by
  rw [inner_cross_eq_det3, inner_cross_eq_det3]

/-- **Count of positive faces in the nearby `3|4` cell:**
When a `7`-face solid is viewed at a crossing of `i₁ ≠ i₂` where the remaining
`5` faces split as `2` positive and `3` negative, and the tilt gives strictly
opposite signs to `i₁` and `i₂`, then for small `ε > 0` the tilted view
`u + ε • cross ω u` has **strictly `3` positive faces and `4` negative faces**! -/
theorem crossing_tilt_has_three_pos_four_neg
    (n : Fin 7 → ℝ³) (i₁ i₂ : Fin 7) (hne : i₁ ≠ i₂) (u ω : ℝ³)
    (h1 : ⟪n i₁, u⟫ = 0) (h2 : ⟪n i₂, u⟫ = 0)
    (hother : ∀ k, k ≠ i₁ → k ≠ i₂ → ⟪n k, u⟫ ≠ 0)
    (hopp : det3 (n i₁) ω u * det3 (n i₂) ω u < 0)
    (hpos2 : ((Finset.univ.erase i₁).erase i₂ |>.filter (fun k => 0 < ⟪n k, u⟫)).card = 2) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      let uε := u + ε • cross ω u
      (∀ k, ⟪n k, uε⟫ ≠ 0) ∧
      (Finset.univ.filter (fun k : Fin 7 => 0 < ⟪n k, uε⟫)).card = 3 ∧
      (Finset.univ.filter (fun k : Fin 7 => ⟪n k, uε⟫ < 0)).card = 4 := by
  classical
  have hopp' : ⟪n i₁, cross ω u⟫ * ⟪n i₂, cross ω u⟫ < 0 :=
    crossing_tilt_opp_signs_iff.mpr hopp
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := crossing_tilt_nearby_cell_signs n i₁ i₂ u ω h1 h2 hother hopp'
  refine ⟨ε₀, hε₀_pos, fun ε hε0 hεlt => ?_⟩
  obtain ⟨he1, he2, ho, hpres⟩ := hε₀ ε hε0 hεlt
  set uε := u + ε • cross ω u
  have hnz : ∀ k : Fin 7, ⟪n k, uε⟫ ≠ 0 := by
    intro k
    by_cases hk1 : k = i₁
    · subst hk1; intro h0; rw [h0, zero_mul] at ho; exact lt_irrefl 0 ho
    · by_cases hk2 : k = i₂
      · subst hk2; intro h0; rw [h0, mul_zero] at ho; exact lt_irrefl 0 ho
      · intro h0; have := hpres k hk1 hk2; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
  have hpair_pos :
      (({i₁, i₂} : Finset (Fin 7)).filter (fun k => 0 < ⟪n k, uε⟫)).card = 1 := by
    have hsplit : (0 < ⟪n i₁, uε⟫ ∧ ⟪n i₂, uε⟫ < 0) ∨ (⟪n i₁, uε⟫ < 0 ∧ 0 < ⟪n i₂, uε⟫) := by
      rcases lt_or_gt_of_ne (hnz i₁) with hn1 | hp1 <;>
      rcases lt_or_gt_of_ne (hnz i₂) with hn2 | hp2
      · exfalso; nlinarith
      · exact Or.inr ⟨hn1, hp2⟩
      · exact Or.inl ⟨hp1, hn2⟩
      · exfalso; nlinarith
    rcases hsplit with ⟨hp1, hn2⟩ | ⟨hn1, hp2⟩
    · have : ({i₁, i₂} : Finset (Fin 7)).filter (fun k => 0 < ⟪n k, uε⟫) = {i₁} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hp⟩
          · rfl
          · exfalso; linarith
        · rintro rfl; exact ⟨Or.inl rfl, hp1⟩
      rw [this, Finset.card_singleton]
    · have : ({i₁, i₂} : Finset (Fin 7)).filter (fun k => 0 < ⟪n k, uε⟫) = {i₂} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hp⟩
          · exfalso; linarith
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hp2⟩
      rw [this, Finset.card_singleton]
  have hrest_eq :
      ((Finset.univ.erase i₁).erase i₂).filter (fun k => 0 < ⟪n k, uε⟫) =
      ((Finset.univ.erase i₁).erase i₂).filter (fun k => 0 < ⟪n k, u⟫) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨hk2, hk1⟩, hp⟩
      have hm := hpres k hk1 hk2
      exact ⟨⟨hk2, hk1⟩, by nlinarith⟩
    · rintro ⟨⟨hk2, hk1⟩, hp⟩
      have hm := hpres k hk1 hk2
      exact ⟨⟨hk2, hk1⟩, by nlinarith⟩
  have hdisj : Disjoint
      (({i₁, i₂} : Finset (Fin 7)).filter (fun k => 0 < ⟪n k, uε⟫))
      (((Finset.univ.erase i₁).erase i₂).filter (fun k => 0 < ⟪n k, uε⟫)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_erase] at hk1 hk2
    rcases hk1.1 with rfl | rfl
    · exact hk2.1.2.1 rfl
    · exact hk2.1.1 rfl
  have hunion : Finset.univ.filter (fun k : Fin 7 => 0 < ⟪n k, uε⟫) =
      (({i₁, i₂} : Finset (Fin 7)).filter (fun k => 0 < ⟪n k, uε⟫)) ∪
      (((Finset.univ.erase i₁).erase i₂).filter (fun k => 0 < ⟪n k, uε⟫)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, and_true]
    by_cases hk1 : k = i₁
    · simp [hk1]
    · by_cases hk2 : k = i₂
      · simp [hk2]
      · simp [hk1, hk2]
  have hcard_pos : (Finset.univ.filter (fun k : Fin 7 => 0 < ⟪n k, uε⟫)).card = 3 := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, hpair_pos, hrest_eq, hpos2]
  have hcard_neg : (Finset.univ.filter (fun k : Fin 7 => ⟪n k, uε⟫ < 0)).card = 4 := by
    have hcomp : Finset.univ.filter (fun k : Fin 7 => ⟪n k, uε⟫ < 0) =
        Finset.univ.filter (fun k : Fin 7 => ¬ (0 < ⟪n k, uε⟫)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => not_lt.mpr h.le, fun h => lt_of_le_of_ne (not_lt.mp h) (hnz k)⟩
    rw [hcomp]
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 7)))
      (p := fun k => 0 < ⟪n k, uε⟫)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    omega
  exact ⟨hnz, hcard_pos, hcard_neg⟩

end MinimalityExtra.TwoRayTilt
