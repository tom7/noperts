module

public import Minimality.Type08Lemmas

@[expose] public section

/-!
# Type 08: the cases of Theorem 10.1

`K = O ∪ {d}`: the octahedron `O` with opposite pairs `(a, a')`, `(b, b')`,
`(c, c')` and the cap `d` (`IsCap`, `Type08Lemmas.lean`).  Each case of Theorem 10.1
ends in an edge crossing whose reduced polygon `K_v` is unimodal at the view
along the edge; Theorem 8.9 with Theorem 7.3 (`isRupert_of_edgeChords_unimodal`)
gives the passage unless `K_v` has a horizontal double normal there.

* `isRupert_of_edgeView`: Theorem 8.9 with a unimodal `K_v`, from determinant
  tests at the view (no rotation in the statement), excluding horizontal double
  normals by `NoHDNAt`.
* `isRupert_quad_edge_middle` (the case N2 of Theorem 10.1): Lemma 9.3 at a quad
  edge `x → y` of an octahedron with one extra point over the chord from `y` to a
  far end (a middle).  Lemma 2 makes the cap such a point at the QT edge `a' → c`.
* `isRupert_type08_Q` (Lemma 1 (c)): far ends `a` and `c` at the view along `d b`;
  `K_d` is the face `Q_ac`.
The third case (the T4 `K − a`, Lemma 5) is in `Type08T4.lean`.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-! ### Theorem 8.9 at an edge view, from determinant tests -/

/-- **No horizontal double normal at the view `±u`.**  For every rotation taking
`u` to a nonzero multiple of `e_z`, no strictly convex cycle of points of `V` has a
horizontal double normal.  At a fixed view this fails only in codimension 1
(Lemma 7.4); it is the exclusion of Theorem 10.1. -/
def NoHDNAt (V : Finset ℝ³) (u : ℝ³) : Prop :=
  ∀ R ∈ SO3, ∀ r : ℝ, r ≠ 0 → R.toEuclideanLin u = r • ez → ∀ (k : ℕ) (x : ZMod k → ℝ³),
    (∀ i, x i ∈ V) → IsCcwPolygon (fun i => proj_xy (R.toEuclideanLin (x i))) →
    ¬ HasHorizontalDoubleNormal (fun i => proj_xy (R.toEuclideanLin (x i)))
      (fun i => (R.toEuclideanLin (x i)) 2)

theorem IsCyclicUnimodal.smul {k : ℕ} [NeZero k] {z : ZMod k → ℝ} (hz : IsCyclicUnimodal z)
    {c : ℝ} (hc : 0 < c) : IsCyclicUnimodal (fun i => c * z i) := by
  refine ⟨fun i j hij => hz.1 (mul_left_cancel₀ hc.ne' hij), ?_⟩
  simp only [mul_lt_mul_iff_right₀ hc]
  exact hz.2

theorem zmod4_zero_add_one : (0 : ZMod 4) + 1 = 1 := by decide
theorem zmod4_zero_sub_one : (0 : ZMod 4) - 1 = 3 := by decide

/-! ### Case N2: Lemma 9.3 with a middle -/

/-! ### Case Q: far ends `a` and `c`; `K_d` is the face `Q_ac` -/

/-- Three affine functions with a nonsingular matrix of values on a frame make
the frame a basis. -/
theorem det3_ne_zero_of_affine3 {f₀ f₁ f₂ : ℝ³ → ℝ} {N₀ N₁ N₂ : ℝ³}
    (h₀ : ∀ y z, f₀ y - f₀ z = ⟪N₀, y - z⟫) (h₁ : ∀ y z, f₁ y - f₁ z = ⟪N₁, y - z⟫)
    (h₂ : ∀ y z, f₂ y - f₂ z = ⟪N₂, y - z⟫) (o e₀ e₁ e₂ : ℝ³)
    (hdet : (f₀ e₀ - f₀ o) * ((f₁ e₁ - f₁ o) * (f₂ e₂ - f₂ o) - (f₁ e₂ - f₁ o) * (f₂ e₁ - f₂ o)) -
      (f₀ e₁ - f₀ o) * ((f₁ e₀ - f₁ o) * (f₂ e₂ - f₂ o) - (f₁ e₂ - f₁ o) * (f₂ e₀ - f₂ o)) +
      (f₀ e₂ - f₀ o) * ((f₁ e₀ - f₁ o) * (f₂ e₁ - f₂ o) - (f₁ e₁ - f₁ o) * (f₂ e₀ - f₂ o)) ≠ 0) :
    det3 (e₀ - o) (e₁ - o) (e₂ - o) ≠ 0 := by
  rw [h₀ e₀, h₀ e₁, h₀ e₂, h₁ e₀, h₁ e₁, h₁ e₂, h₂ e₀, h₂ e₁, h₂ e₂, ← det3_mul_det3] at hdet
  exact right_ne_zero_of_mul hdet

end Minimality

end
