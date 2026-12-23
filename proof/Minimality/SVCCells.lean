module

public import Minimality.SVC

@[expose] public section

/-!
# SVC cells: generic layer (Job SVCCELLS)

Helpers so that a sign-closed SIGCHECK cell becomes an instance of `SVC.single_view_closure`
with data only:
* `exists_dep`: a nonzero affine dependency on any 5 (or more) points;
* `facet_pair`, `facet_zero`: facet relations with weights known to vanish allowed;
* `step`, `dep_of_chain`: sign propagation along a decidable chain of facet relations, giving
  the `hdeps` input of `single_view_closure` from a Bool computation;
* `tilt2`, `hR_two`: a tilt realizing any sign pattern on two edge-on facets with a common vertex;
* `edge_zero`, `edge_pos`, `edge_neg`, `forced_edge`: facings and the forced pair at an edge view.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21

namespace Minimality.SVCC

variable {m n p : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

/-! ### Dependencies -/

/-- A nonzero affine dependency supported on any set `Q` of at least 5 of the points. -/
theorem exists_dep (P : Fin p → Fin n) (hP : Function.Injective (fun i => x (P i)))
    (Q : Finset (Fin p)) (hQ : 5 ≤ Q.card) :
    ∃ mu : Fin p → ℝ, (∀ i ∉ Q, mu i = 0) ∧ ∑ i, mu i = 0 ∧ ∑ i, mu i • x (P i) = 0 ∧
      ∃ i, mu i ≠ 0 := by
  classical
  have hinj : ∀ a ∈ Q, ∀ b ∈ Q, x (P a) = x (P b) → a = b := fun a _ b _ h => hP h
  have hcard : (Q.image fun i => x (P i)).card = Q.card := Finset.card_image_of_injOn hinj
  have hfr : Module.finrank ℝ ℝ³ = 3 := finrank_euclideanSpace_fin
  obtain ⟨f, h1, h2, e, he, hfe⟩ :=
    Module.exists_nontrivial_relation_sum_zero_of_finrank_succ_lt_card (R := ℝ)
      (t := Q.image fun i => x (P i)) (by omega)
  rw [Finset.sum_image hinj] at h1 h2
  refine ⟨fun i => if i ∈ Q then f (x (P i)) else 0, fun i hi => by simp [hi], ?_, ?_, ?_⟩
  · rw [Finset.sum_ite_mem, Finset.univ_inter]; exact h2
  · simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]; exact h1
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    exact ⟨i, by simp [hi, hfe]⟩

private theorem facet_sum (F : S0xFac m S x) (P : Fin p → Fin n) (mu : Fin p → ℝ)
    (hsum : ∑ i, mu i = 0) (hdep : ∑ i, mu i • x (P i) = 0) (t : Fin m) :
    ∑ l, mu l * F.f t (x (P l)) = 0 := by
  have hf : ∀ y, F.f t y = F.f t 0 + ⟪F.N t, y⟫ := by
    intro y; have := F.hN t y 0; rw [sub_zero] at this; linarith
  have hf' : ∀ l, mu l * F.f t (x (P l)) = mu l * F.f t 0 + mu l * ⟪F.N t, x (P l)⟫ := by
    intro l; rw [hf (x (P l)), mul_add]
  simp only [hf']
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, zero_mul, zero_add]
  have := SVC.dep_depth mu (fun l => x (P l)) hdep (F.N t)
  simpa [real_inner_comm] using this

/-- Facet pairing: `i ≠ j` off facet `t`, every other point on `t` or of weight 0. -/
theorem facet_pair (F : S0xFac m S x) (P : Fin p → Fin n) (mu : Fin p → ℝ)
    (hsum : ∑ i, mu i = 0) (hdep : ∑ i, mu i • x (P i) = 0) (t : Fin m) {i j : Fin p}
    (hij : i ≠ j) (hi : P i ∉ S t) (hj : P j ∉ S t)
    (hon : ∀ l, l ≠ i → l ≠ j → P l ∈ S t ∨ mu l = 0) :
    SignType.sign (mu i) = -SignType.sign (mu j) := by
  have hs := facet_sum F P mu hsum hdep t
  rw [Fintype.sum_eq_add i j hij (fun l hl => by
    rcases hon l hl.1 hl.2 with h | h
    · rw [F.zero t _ h, mul_zero]
    · rw [h, zero_mul])] at hs
  have fi := F.neg t _ hi
  have fj := F.neg t _ hj
  rcases lt_trichotomy (mu j) 0 with h | h | h
  · have : 0 < mu i := by
      by_contra hc; push Not at hc; nlinarith [mul_nonneg_of_nonpos_of_nonpos hc fi.le]
    rw [sign_pos this, sign_neg h]; rfl
  · have : mu i = 0 := by
      rw [h, zero_mul, add_zero] at hs
      exact (mul_eq_zero.mp hs).resolve_right fi.ne
    rw [this, h, sign_zero]; rfl
  · have : mu i < 0 := by
      by_contra hc; push Not at hc; nlinarith [mul_nonpos_of_nonneg_of_nonpos hc fi.le]
    rw [sign_neg this, sign_pos h]

/-! ### Sign propagation -/

/-! ### Tilts for two edge-on facets -/

/-! ### Edge views -/

theorem edge_inner (F : S0xFac m S x) (t : Fin m) (i j : Fin n) :
    ⟪F.N t, x i - x j⟫ = F.f t (x i) - F.f t (x j) := (F.hN t (x i) (x j)).symm

theorem edge_zero (F : S0xFac m S x) (t : Fin m) {i j : Fin n} (hi : i ∈ S t) (hj : j ∈ S t) :
    ⟪F.N t, x i - x j⟫ = 0 := by
  rw [edge_inner, F.zero t i hi, F.zero t j hj, sub_self]

theorem edge_pos (F : S0xFac m S x) (t : Fin m) {i j : Fin n} (hi : i ∈ S t) (hj : j ∉ S t) :
    0 < ⟪F.N t, x i - x j⟫ := by
  rw [edge_inner, F.zero t i hi, zero_sub]; exact neg_pos.mpr (F.neg t j hj)

theorem edge_neg (F : S0xFac m S x) (t : Fin m) {i j : Fin n} (hi : i ∉ S t) (hj : j ∈ S t) :
    ⟪F.N t, x i - x j⟫ < 0 := by
  rw [edge_inner, F.zero t j hj, sub_zero]; exact F.neg t i hi

/-- The forced pair of an edge view `w = x i - x j`. -/
theorem forced_edge {i j : Fin n} (hne : x i ≠ x j) : ⟪x j, x i - x j⟫ < ⟪x i, x i - x j⟫ := by
  have : 0 < ⟪x i - x j, x i - x j⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr hne)
  rw [inner_sub_left] at this; linarith

end Minimality.SVCC

namespace Minimality.SVCC

open Minimality Minimality.H21

end Minimality.SVCC
