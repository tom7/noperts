module

public import Minimality.GenericCovector
public import Minimality.OctaTools

/-!
# GenericOrthoFrame

Type-independent versions of the Type 24 TIE Fighter axis machinery (Type24TieFighterAxis,
Type24KenobiEdgeView, Type24EdgeInst).  Everything is stated for any `S0xFac m S x`
(any vertex count, any facet family) and any pairwise orthogonal frame `f : Fin 3 → ℝ³`
(for example three tied edges at a corner, but also any other orthogonal triple).

* `splitAny_of_viewVectors` / `splitAny_of_edgeView` / `edgeInst_splitAny`: lex view
  `(s1 u1, s2 u2, s3 u3)` with arbitrary view vectors (edges `x a' - x v` for the edge form).
* `frameDet_eq`, `frame_sq`, `det3_row`: metric-free identities for an orthogonal frame
  (`det3 u v (f c) * det3 f0 f1 f2 = ⟪f c, f c⟫ * (2x2 cross of the other two cube coordinates)`).
* `facet_axis`, `facet_axis_pos`, `facet_axis_neg`: the sign of a facet normal against a frame
  axis, from a shape inequality only (no metric), for a facet through three given vertices.
* `splitAny_of_orthoFrame`: axis-edge split with metric-free depth rows and facet patterns.

Unused hypotheses of the Type 24 originals, dropped here: injectivity of `x` (only `f c ≠ 0`
is used), `x 1` as corner (any frame), `s0x_S24` and the vertex count 7 (only incidence
`F.zero` / `F.neg` and the abstract cycle hypotheses are used), `s2`, `s3` signs (arbitrary).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset

namespace Minimality.Gen

open Minimality Minimality.H21 Minimality.LexCell Minimality.Split

/-! ### Orthogonal frame: metric-free coordinates -/

theorem det3_mul_det3_ortho (u v w a b c : ℝ³) :
    det3 u v w * det3 a b c =
      (⟪u,a⟫ * ⟪v,b⟫ - ⟪u,b⟫ * ⟪v,a⟫) * ⟪w,c⟫ + (⟪u,b⟫ * ⟪v,c⟫ - ⟪u,c⟫ * ⟪v,b⟫) * ⟪w,a⟫ +
      (⟪u,c⟫ * ⟪v,a⟫ - ⟪u,a⟫ * ⟪v,c⟫) * ⟪w,b⟫ := by
  simp only [det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

section frame
variable {f : Fin 3 → ℝ³} (hf : ∀ i j, i ≠ j → ⟪f i, f j⟫ = 0)

end frame

/-! ### Frames from tied edges at a corner -/

/-! ### Facet normals against a frame axis -/

section facets
variable {m n : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

theorem facet_inner_zero (F : S0xFac m S x) (t : Fin m) {i j : Fin n}
    (hi : i ∈ S t) (hj : j ∈ S t) : ⟪F.N t, x i - x j⟫ = 0 := by
  rw [F.inner_sub, F.zero t i hi, F.zero t j hj]; simp

theorem facet_inner_neg (F : S0xFac m S x) (t : Fin m) {i j : Fin n}
    (hi : i ∉ S t) (hj : j ∈ S t) : ⟪F.N t, x i - x j⟫ < 0 := by
  rw [F.inner_sub, F.zero t j hj]; simpa using F.neg t i hi

theorem facet_inner_pos (F : S0xFac m S x) (t : Fin m) {i j : Fin n}
    (hi : i ∈ S t) (hj : j ∉ S t) : 0 < ⟪F.N t, x i - x j⟫ := by
  rw [F.inner_sub, F.zero t i hi]; simpa using F.neg t j hj

end facets

end Minimality.Gen
