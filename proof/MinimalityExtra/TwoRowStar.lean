module

public import MinimalityExtra.CrossingOnASegment

/-!
# Two outlines: one vector from the second one

`locallyRupert_of_two_rows` is a test for a solid with any number of vertices, with no lengths or angles. It uses two outlines and two vectors.
It is a special case of `SumsOfRowsAreNonnegative`: The two rows `(w, -(w + λ u))` and `(u, λ w)` add up to the pair `(w, -w)`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.TwoRowStar

/-- **Two rows.** Let `r` and `r'` be outlines, `w ≠ 0`, `λ ≥ 0` and `u` any vector. Suppose:
* `w` is a view with the outline `r`, or a limit of such views, and no turn of `r` at `-(w + λ u)` has the wrong sign.
* `u` is a view with the outline `r'`, or a limit of such views, and no turn of `r'` at `w` has the wrong sign.

Then the solid is locally Rupert, and so is its image under every linear bijection `A`. -/
theorem locallyRupert_of_two_rows {n k l : ℕ} (x : Fin n → ℝ³) (r : Fin (k + 3) → Fin n) (r' : Fin (l + 3) → Fin n) (w u : ℝ³) (lam : ℝ)
    (hr : Function.Injective r) (hr' : Function.Injective r') (hlam : 0 ≤ lam) (h0 : w ≠ 0)
    (h1 : let b := fun i => det3 (x (r (i + 1)) - x (r i)) (x (r (i + 2)) - x (r (i + 1)))
      w ∈ closure {v | HasOutline x v r ∧ ∀ i, 0 ≤ b i v * b i (-(w + lam • u))})
    (h2 : let b' := fun i => det3 (x (r' (i + 1)) - x (r' i)) (x (r' (i + 2)) - x (r' (i + 1)))
      u ∈ closure {v | HasOutline x v r' ∧ ∀ i, 0 ≤ b' i v * b' i w})
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (x i)) := by
  dsimp only at h1 h2
  by_contra hL
  have S : IsSumOfRows x w (-w) := by
    refine ⟨2, ![w, u], ![-(w + lam • u), lam • w], fun j => ?_, fun s t => ?_⟩
    · fin_cases j
      · exact Or.inr ⟨k, r, hr, h1⟩
      · refine Or.inr ⟨l, r', hr', closure_mono ?_ h2⟩
        intro v hv
        refine ⟨hv.1, fun i => ?_⟩
        have e : ∀ a b c : ℝ³, det3 a b (lam • c) = lam * det3 a b c := fun a b c => by
          simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
        change 0 ≤ det3 _ _ v * det3 _ _ (lam • w)
        rw [e, mul_left_comm]
        exact mul_nonneg hlam (hv.2 i)
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.neg_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
  have h := (sumsOfRowsAreNonnegative n x w (-w) A hL).1 S
  rw [map_neg, inner_neg_right, neg_nonneg, real_inner_self_nonpos] at h
  exact h0 (A.map_eq_zero_iff.1 h)

end MinimalityExtra.TwoRowStar
