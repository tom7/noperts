module

public import MinimalityExtra.ThreefoldBoxes

/-!
# Solids with one front face, and the family with seven faces and a threefold axis

A solid is given by a face `⟪n, x⟫ = b` and any number of other half-spaces. If some direction goes in at this face and out at all the others,
then this face hides the rest, and the solid is locally Rupert. For the solids `sevenFaces g β s h` this settles `β < 0` and `1 + s < β`
for every `g`, also for those `g` for which the horizontal face is a hexagon.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.ThreefoldBoxes

/-- **One front face.** The solid lies on one side of its face `⟪n, x⟫ = b`, and the direction `d` goes in at this face and out at all other
faces. Then the solid is locally Rupert. The list of the other half-spaces may be redundant, and the vertices may have any degree. -/
theorem isLocallyRupert_of_oneFrontFace {ι : Type*} [Finite ι] {V : Finset ℝ³} (hV : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hcard : 3 ≤ V.card)
    {n d : ℝ³} {b : ℝ} {k : ι → ℝ³} {c : ι → ℝ} (hn : 0 < ⟪n, d⟫) (hk : ∀ i, 0 < ⟪k i, d⟫)
    (hS : convexHull ℝ (V : Set ℝ³) = {x | b ≤ ⟪n, x⟫ ∧ ∀ i, ⟪k i, x⟫ ≤ c i}) : IsLocallyRupert V := by
  have hle : ∀ v ∈ V, b ≤ ⟪n, v⟫ ∧ ∀ i, ⟪k i, v⟫ ≤ c i := fun v hv => by
    have h1 : v ∈ convexHull ℝ (V : Set ℝ³) := subset_convexHull ℝ _ hv
    rwa [hS] at h1
  refine faceThatHidesTheRestIsLocallyRupert V n d b hV hcard hn.ne' fun v hv => ?_
  rcases (hle v hv).1.lt_or_eq with hlt | heq
  swap
  · exact Or.inl heq.symm
  right
  let T : ℝ³ → ℝ := fun x => (b - ⟪n, x⟫) / ⟪n, d⟫
  have hTc : Continuous T := by fun_prop
  rw [mem_interior]
  refine ⟨{x | ∀ i, ⟪k i, x + T x • d⟫ < c i}, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨T x, ?_⟩
    have ho : ⟪n, x + T x • d⟫ = b := by
      rw [inner_add_right, inner_smul_right, div_mul_cancel₀ _ hn.ne']; ring
    have hmem : x + T x • d ∈ convexHull ℝ (V : Set ℝ³) := by
      rw [hS]; exact ⟨ho.ge, fun i => (hx i).le⟩
    rw [Finset.mem_convexHull'] at hmem
    obtain ⟨a, ha, ha1, hax⟩ := hmem
    have hz : ∑ y ∈ V, a y * (⟪n, y⟫ - b) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ha1]
      rw [one_mul, ← ho, ← hax, inner_sum]; simp only [inner_smul_right, sub_self]
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg fun y hy => mul_nonneg (ha y hy) (sub_nonneg.2 (hle y hy).1)).1 hz
    have hne : ∀ y ∈ V, a y ≠ 0 → ⟪n, y⟫ = b := fun y hy h0 => by
      rcases mul_eq_zero.1 (hz' y hy) with h1 | h1
      · exact absurd h1 h0
      · linarith
    rw [← hax]
    classical
    rw [← Finset.sum_filter_of_ne (p := fun y => ⟪n, y⟫ = b) fun y hy h0 => hne y hy fun h1 => h0 (by rw [h1, zero_smul])]
    refine (convex_convexHull ℝ _).sum_mem (fun y hy => ha y (Finset.mem_filter.1 hy).1) ?_ fun y hy =>
      subset_convexHull ℝ _ (Finset.mem_filter.1 hy)
    rw [← ha1]
    exact Finset.sum_filter_of_ne hne
  · rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  · intro i
    have hT : T v < 0 := div_neg_of_neg_of_pos (by linarith) hn
    rw [inner_add_right, inner_smul_right]
    linarith only [(hle v hv).2 i, mul_pos (neg_pos.2 hT) (hk i)]

/-- The half-spaces of `sevenFaces`: the three upper ones and the three lower ones. -/
noncomputable def side (β s h : ℝ) : Fin 3 ⊕ Fin 3 → ℝ³ :=
  Sum.elim (fun i => third i + (1 / h) • !₂[0, 0, 1]) (fun i => s • third (i + 1) - (1 - s) • third (i + 2) - (β / h) • !₂[0, 0, 1])

theorem inner_axis (x : ℝ³) : ⟪(!₂[0, 0, 1] : ℝ³), x⟫ = x 2 := by simp [PiLp.inner_apply, Fin.sum_univ_three]

theorem inner_side_inl (β s h : ℝ) (i : Fin 3) (x : ℝ³) : ⟪side β s h (Sum.inl i), x⟫ = ⟪third i, x⟫ + x 2 / h := by
  simp only [side, Sum.elim_inl, inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_axis]; ring

theorem inner_side_inr (β s h : ℝ) (i : Fin 3) (x : ℝ³) :
    ⟪side β s h (Sum.inr i), x⟫ = ⟪s • third (i + 1) - (1 - s) • third (i + 2), x⟫ - β * (x 2 / h) := by
  rw [side, Sum.elim_inr, inner_sub_left _ ((β / h) • _), inner_smul_left, RCLike.conj_to_real, inner_axis]; ring

/-- If all six other faces lean inwards, then the horizontal face hides the rest. There is no condition on `g` and `s`. -/
theorem isLocallyRupert_of_neg {g β s h : ℝ} (hh : 0 < h) (hβ : β < 0) {V : Finset ℝ³} (hV : ConvexIndependent ℝ ((↑) : V → ℝ³))
    (hcard : 3 ≤ V.card) (hS : convexHull ℝ (V : Set ℝ³) = sevenFaces g β s h) : IsLocallyRupert V := by
  refine isLocallyRupert_of_oneFrontFace (n := !₂[0, 0, 1]) (d := !₂[0, 0, 1]) (b := 0) (k := side β s h)
    (c := Sum.elim (fun _ => 1) fun _ => g * (1 - s + s * s) / (2 - s)) hV hcard (by simp) (fun i => ?_) ?_
  · have h1 : 0 < 1 / h := by positivity
    have h2 : β * (1 / h) < 0 := mul_neg_of_neg_of_pos hβ h1
    rcases i with i | i
    · rw [inner_side_inl]; fin_cases i <;> simpa [third, PiLp.inner_apply, Fin.sum_univ_three] using h1
    · rw [inner_side_inr]; fin_cases i <;> simpa [third, PiLp.inner_apply, Fin.sum_univ_three] using h2
  · rw [hS]; ext x
    simp only [sevenFaces, Set.mem_ofPred_eq, inner_axis, Sum.forall, inner_side_inl, inner_side_inr, Sum.elim_inl, Sum.elim_inr, forall_and]

/-- If the lower faces lean outwards enough, then one of the upper faces hides the rest. There is no condition on `g`. -/
theorem isLocallyRupert_of_steep' {g β s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (hβ : 1 + s < β) {V : Finset ℝ³}
    (hV : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hcard : 3 ≤ V.card) (hS : convexHull ℝ (V : Set ℝ³) = sevenFaces g β s h) :
    IsLocallyRupert V := by
  set D := 1 + β / (1 + s) with hD
  have hs0 : 0 < 1 + s := by linarith
  have hD2 : 2 < D := by rw [hD]; linarith [(one_lt_div hs0).2 hβ]
  have hDβ : (1 + s) * D < 2 * β := by rw [hD]; field_simp; linarith
  -- the other half-spaces: the horizontal one, two upper ones, and the lower ones
  let k : Option (Fin 2 ⊕ Fin 3) → ℝ³ := fun o => o.elim (-!₂[0, 0, 1])
    (Sum.elim (fun i => side β s h (Sum.inl i.succ)) fun i => side β s h (Sum.inr i))
  refine isLocallyRupert_of_oneFrontFace (n := -side β s h (Sum.inl 0)) (d := -!₂[D, 0, h]) (b := -1) (k := k)
    (c := fun o => o.elim 0 (Sum.elim (fun _ => 1) fun _ => g * (1 - s + s * s) / (2 - s))) hV hcard ?_ (fun o => ?_) ?_
  · rw [inner_neg_neg, inner_side_inl]
    simp [third, PiLp.inner_apply, Fin.sum_univ_three, hh.ne']; linarith
  · rw [inner_neg_right, neg_pos]
    rcases o with _ | i | i
    · simp only [k, Option.elim_none, inner_neg_left, inner_axis]; simpa using hh
    · simp only [k, Option.elim_some, Sum.elim_inl, inner_side_inl]
      fin_cases i <;> simp [third, PiLp.inner_apply, Fin.sum_univ_three, hh.ne'] <;> linarith
    · simp only [k, Option.elim_some, Sum.elim_inr, inner_side_inr]
      fin_cases i <;> simp [third, PiLp.inner_apply, Fin.sum_univ_three, hh.ne'] <;> nlinarith
  · rw [hS]; ext x
    simp only [sevenFaces, Set.mem_ofPred_eq, Option.forall, Sum.forall, k, Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr,
      inner_neg_left, inner_axis, inner_side_inl, inner_side_inr, neg_le_neg_iff, neg_nonpos, forall_and, Fin.forall_fin_succ (n := 2)]
    tauto

end MinimalityExtra.ThreefoldBoxes
