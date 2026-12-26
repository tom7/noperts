module

public import MinimalityExtra.MirrorSlidePassage
public import MinimalityExtra.MirrorSlideQuadrilateral
public import MinimalityExtra

/-!
# Close to the family of the Septopert, only the family is not Rupert

The solid has the vertices `p 0`, `p 1`, `p 2` (perpendicular, of the same length), the tip `t (p 0 + p 1 + p 2)` and the points `∑ j, q i j • p j`, where `q` is close to a matrix with `z` on the diagonal and `x` elsewhere: The errors are at most `3 / 500 * (1 - 16 t)`.

* `isRupert_of_slideTest`: One slide, for any order of the axes. The inner copy is the mirror image, or the outer one is.
* `eq_of_not_isRupert`: If the solid is not Rupert, then `q` does not change under the exchange of the axes 0 and 1.
* `solidNearTheSeptopertWithoutAMirrorIsRupert`: The same for any two axes.
* `nopertNearTheSeptopertIsInTheFamily`: If the solid is not Rupert, then the diagonal entries of `q` are equal, and so are the others.
* `Example.isRupert`: A solid that satisfies all hypotheses, close to the SeptopertM7.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset Minimality

namespace SlideCore

variable {p : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {z x t L : ℝ}

theorem image_coords (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (t : ℝ) : (univ.image fun i => ∑ k, coords q t i k • p k) = solid p q t := by
  have h1 : ∀ l, ∑ k, (Pi.single l 1 : Fin 3 → ℝ) k • p k = p l := fun l => by simp [Pi.single_apply]
  ext x
  simp only [solid, coords, mem_image, mem_univ, true_and, Sum.exists, Sum.elim_inl, Sum.elim_inr, mem_union, mem_insert, exists_const, h1]
  rw [← smul_sum, Fin.sum_univ_three, eq_comm (a := x)]

theorem perp_perm (hp : ∀ i j, ⟪p i, p j⟫ = if i = j then L ^ 2 else 0) (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) : ⟪p (σ i), p (σ j)⟫ = if i = j then L ^ 2 else 0 := by
  rw [hp]; simp only [EmbeddingLike.apply_eq_iff_eq]

theorem Close.perm {e : ℝ} (hq : Close e q z x) (σ : Equiv.Perm (Fin 3)) : Close e (fun i j => q (σ i) (σ j)) z x := fun i j => by
  simpa only [EmbeddingLike.apply_eq_iff_eq] using hq (σ i) (σ j)

/-- Three different axes are a permutation. -/
theorem exists_perm {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : ∃ π : Equiv.Perm (Fin 3), π 0 = i ∧ π 1 = j ∧ π 2 = k := by
  revert i j k; decide

/-- The third axis. -/
theorem exists_third : ∀ i j : Fin 3, ∃ m, j ≠ m ∧ i ≠ m := by decide

/-- Half of the difference between the copy after the permutation `σ` of the axes and the solid. -/
noncomputable def diff (q : Fin 3 → Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) : ℝ := (q (σ i) (σ j) - q i j) / 2

/-- The slide for any order `i`, `j`, `k` of the axes. -/
theorem isRupert_of_slideTest (hL : L ≠ 0) (hp : ∀ i j, ⟪p i, p j⟫ = if i = j then L ^ 2 else 0) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 24) (h : Tri z x) {m M κ : ℝ} (hm : Range z m M κ) (hq : Close (radius t) q z x)
    (σ : Equiv.Perm (Fin 3)) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hT : SlideTest κ (radius t) (diff q σ) i j k) : IsRupert (solid p q t) := by
  obtain ⟨π, rfl, rfl, rfl⟩ := exists_perm hij hjk hik
  rw [← solid_perm π, ← image_coords]
  obtain ⟨hT, hQ⟩ := hT
  refine isRupert_of_test hL (perp_perm hp π) h0 h1 h hm (hq.perm π) (π.trans (σ.trans π.symm)) ?_ ?_
  · convert hT using 1 <;> simp only [sx, sy, diff, Function.comp, Equiv.trans_apply, Equiv.apply_symm_apply] <;> ring
  · convert hQ using 1 <;> simp only [sx, sy, diff, Function.comp, Equiv.trans_apply, Equiv.apply_symm_apply] <;> ring

/-- The exchange of the axes 0 and 1. -/
theorem odd_eq_diff (q : Fin 3 → Fin 3 → ℝ) : odd ((q 0 0 - q 1 1) / 2) ((q 0 1 - q 1 0) / 2) ((q 0 2 - q 1 2) / 2) ((q 2 0 - q 2 1) / 2) = diff q (Equiv.swap 0 1) := by
  have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;> simp [odd, diff, h2] <;> ring

/-- If the solid is not Rupert, then `q` does not change under the exchange of the axes 0 and 1. -/
theorem eq_of_not_isRupert (hL : 0 < L) (hp : ∀ i j, ⟪p i, p j⟫ = if i = j then L ^ 2 else 0) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 24) (h : Tri z x) (hq : Close (radius t) q z x) (hR : ¬ IsRupert (solid p q t)) :
    q 0 0 = q 1 1 ∧ q 0 1 = q 1 0 ∧ q 0 2 = q 1 2 ∧ q 2 0 = q 2 1 := by
  obtain ⟨m, M, κ, hm, b1, b2⟩ := blocked_of_not_isRupert hL hp h0 h1 h hq hR
  by_contra hne
  have half : ∀ i j k l : Fin 3, (i = j ↔ k = l) → |(q i j - q k l) / 2| ≤ radius t := fun i j k l e => by
    have k1 := abs_le.1 (hq i j)
    have k2 := abs_le.1 (hq k l)
    simp only [e] at k1
    rw [abs_le]; constructor <;> linarith
  obtain ⟨i, j, k, hij, hjk, hik, hT⟩ := exists_slideTest (d := (q 2 0 - q 2 1) / 2) hm b1 b2 (half 0 1 1 0 (by decide)) (half 0 2 1 2 (by decide)) (half 2 0 2 1 (by decide))
    (fun ⟨e1, e2, e3, e4⟩ => hne ⟨by linarith, by linarith, by linarith, by linarith⟩)
  rcases hT with hT | hT
  · rw [odd_eq_diff] at hT
    exact hR (isRupert_of_slideTest hL.ne' hp h0 h1 h hm hq _ hij hjk hik hT)
  · -- the outer copy is the mirror image, so exchange the axes first
    refine hR ?_
    rw [← solid_perm (Equiv.swap 0 1)]
    refine isRupert_of_slideTest hL.ne' (perp_perm hp _) h0 h1 h hm (hq.perm _) (Equiv.swap 0 1) hij hjk hik ?_
    convert hT using 1
    have e : ∀ a b c d : ℝ, odd (-a) (-b) (-c) (-d) = fun i j => -odd a b c d i j := fun a b c d => by
      ext i j; fin_cases i <;> fin_cases j <;> simp [odd]
    rw [e, odd_eq_diff]
    ext i j
    simp only [diff, Equiv.swap_apply_self]
    ring

/-- **One mirror.** If the exchange of the axes `i` and `j` changes `q`, then the solid is Rupert. -/
theorem isRupert_of_exchange (hL : 0 < L) (hp : ∀ i j, ⟪p i, p j⟫ = if i = j then L ^ 2 else 0) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 24) (h : Tri z x) (hq : Close (radius t) q z x) {i j : Fin 3}
    (hne : ∃ k l, q (Equiv.swap i j k) (Equiv.swap i j l) ≠ q k l) : IsRupert (solid p q t) := by
  by_contra hR
  obtain ⟨k, l, hkl⟩ := hne
  have hij : i ≠ j := by rintro rfl; simp at hkl
  obtain ⟨m, hjm, him⟩ := exists_third i j
  obtain ⟨π, rfl, rfl, rfl⟩ := exists_perm hij hjm him
  rw [← solid_perm π] at hR
  obtain ⟨e1, e2, e3, e4⟩ := eq_of_not_isRupert hL (perp_perm hp π) h0 h1 h (hq.perm π) hR
  obtain ⟨k, rfl⟩ := π.surjective k
  obtain ⟨l, rfl⟩ := π.surjective l
  refine hkl ?_
  have h2 : Equiv.swap (π 0) (π 1) (π 2) = π 2 := Equiv.swap_apply_of_ne_of_ne him.symm hjm.symm
  have cases3 : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 := by decide
  rcases cases3 k with rfl | rfl | rfl <;> rcases cases3 l with rfl | rfl | rfl <;> simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, h2] <;> simp only [e1, e2, e3, e4]

/-- **Only the family.** If the solid is not Rupert, then the diagonal entries of `q` are equal, and so are the others. -/
theorem family_of_not_isRupert (hL : 0 < L) (hp : ∀ i j, ⟪p i, p j⟫ = if i = j then L ^ 2 else 0) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 24) (h : Tri z x) (hq : Close (radius t) q z x) (hR : ¬ IsRupert (solid p q t)) :
    ∃ z' x', ∀ i j, q i j = if i = j then z' else x' := by
  have key : ∀ i j k l, q (Equiv.swap i j k) (Equiv.swap i j l) = q k l := fun i j k l => by
    by_contra hne
    exact hR (isRupert_of_exchange hL hp h0 h1 h hq ⟨k, l, hne⟩)
  obtain ⟨a1, a2, a3, a4⟩ := eq_of_not_isRupert hL hp h0 h1 h hq hR
  have b1 : q 2 2 = q 1 1 := key 1 2 1 1
  have b2 : q 0 2 = q 0 1 := key 1 2 0 1
  have b3 : q 2 0 = q 1 0 := key 1 2 1 0
  refine ⟨q 0 0, q 0 1, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem solid_eq (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (t : ℝ) : ({t • (p 0 + p 1 + p 2), p 0, p 1, p 2} ∪ univ.image fun i => ∑ j, q i j • p j) = solid p q t := by
  have h : univ.image p = {p 0, p 1, p 2} := by
    ext x; simp [Fin.exists_fin_succ, eq_comm]
  rw [solid, h, insert_union]

end SlideCore

namespace MinimalityExtra

/-- `SolidNearTheSeptopertWithoutAMirrorIsRupert` is true. -/
theorem solidNearTheSeptopertWithoutAMirrorIsRupert : SolidNearTheSeptopertWithoutAMirrorIsRupert := by
  intro p q z x t L i j hL hp h0 h1 a b c hq hne
  rw [SlideCore.solid_eq]
  exact SlideCore.isRupert_of_exchange hL hp h0 h1 ⟨a, b, c⟩ hq hne

/-- `NopertNearTheSeptopertIsInTheFamily` is true. -/
theorem nopertNearTheSeptopertIsInTheFamily : NopertNearTheSeptopertIsInTheFamily := by
  intro p q z x t L hL hp h0 h1 a b c hq hR
  rw [SlideCore.solid_eq] at hR
  exact SlideCore.family_of_not_isRupert hL hp h0 h1 ⟨a, b, c⟩ hq hR

end MinimalityExtra

namespace SlideCore.Example

/-- The matrix of the SeptopertM7, with one entry changed by `1 / 200`. -/
noncomputable def q : Fin 3 → Fin 3 → ℝ := ![![2 / 7, 11 / 14 + 1 / 200, 11 / 14], ![11 / 14, 2 / 7, 11 / 14], ![11 / 14, 11 / 14, 2 / 7]]

/-- The SeptopertM7 with one changed entry is Rupert. So the hypotheses of the theorem can hold. -/
theorem isRupert : IsRupert ({(0 : ℝ) • (axis 0 + axis 1 + axis 2), axis 0, axis 1, axis 2} ∪ univ.image fun i => ∑ j, q i j • axis j) := by
  refine MinimalityExtra.solidNearTheSeptopertWithoutAMirrorIsRupert axis q (2 / 7) (11 / 14) 0 1 0 1 one_pos ?_ le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ⟨0, 1, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [axis, EuclideanSpace.inner_single_left]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [q, abs_le]
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; norm_num [q]

end SlideCore.Example
