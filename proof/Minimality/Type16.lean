module

public import Minimality.Type08Cases
public import Minimality.EdgeView

@[expose] public section

/-!
# Type 16: Lemma 11.U, the test at `35`

Type 16 (labels of `typeb_lib.load('16-8f')`): the quadrilaterals `0235` (cyclic
`2, 0, 3, 5`) and `1356` (cyclic `3, 6, 1, 5`), the triangles `024`, `036`, `046`,
`145`, `146`, `245` (`Type16`, facet functions on the seven points).  The two
quadrilaterals meet in the edge `35`, the line `ℓ`.

At the view along `ℓ` (depth `z = ⟪·, x 5 − x 3⟫`), each quadrilateral projects onto a
ray from the image `p` of `3` and `5`; its two other vertices are the *far end* and a
*middle* over the chord from the axle to the far end (`MidOf`).  With far ends
`A ∈ {0, 2}`, `B ∈ {1, 6}`, the reduced polygons are `conv {v, A, 4, B}`
(`v = 3` or `5`), or the triangles `v, A, B` when `4` is hidden.

* **Lemma 11.U** (`isRupert_type16_35`): unless *35 is bad* (`Type16Bad35`: `4` a
  corner and `min (z 3, z 4) > max (z A, z B)`), one closing at `35` is unimodal, and
  Theorem 8.9 with Theorem 7.3 gives a passage (in general position, without horizontal
  double normals).  Part (b), `max (z 5, z 4) > min (z A, z B)` at a corner, is
  `lemmaU_b_real`: the face `245` lies above the chord `A B` over the crossing of the
  diagonals (only this face is needed, and the inequality is strict).
* **Corollary 11.Ua** (`type16_not_bad35_of_far`, `type16_not_bad35_of_acute`): a far
  end above `3` (`z A > z 3`), in particular an acute angle at `3` of either
  quadrilateral, rules out "35 bad".

The core works in the screen coordinates `r = f_B / f_B A`, `q = f_A / f_A B` of the
view along `ℓ` (`frame_coords`, `det3_frame`): `p = (0, 0)`, `A = (1, 0)`, `B = (0, 1)`,
the middles on the two axes, `4 = (r, q)` with `r, q > 0`; `4` is a corner iff
`r + q > 1`.
-/

namespace Minimality

local notation "dec_rfl" => of_decide_eq_true rfl

open scoped RealInnerProductSpace Topology
open Finset Filter

/-! ### Tools -/

/-- An affine function at a point given in a frame of three directions. -/
theorem affine_frame3 {f : ℝ³ → ℝ} {N : ℝ³} (hf : ∀ y z, f y - f z = ⟪N, y - z⟫)
    (o p q w : ℝ³) (r s t : ℝ) :
    f (o + r • (p - o) + s • (q - o) + t • (w - o)) =
      f o + r * (f p - f o) + s * (f q - f o) + t * (f w - f o) := by
  have h := hf (o + r • (p - o) + s • (q - o) + t • (w - o)) o
  rw [show o + r • (p - o) + s • (q - o) + t • (w - o) - o =
      r • (p - o) + s • (q - o) + t • (w - o) by abel,
    inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, ← hf, ← hf, ← hf] at h
  linarith only [h]

/-! ### Closings at an edge view with no extra points -/

/-! ### Lemma 11.U (b), in reals -/

/-! ### Lemma 11.U in screen coordinates -/

section Core

variable {o v A mA B mB P : ℝ³} {s t s' t' r q τ : ℝ}

end Core

/-! ### Lemma 11.U from facet functions -/

/-! ### Type 16 -/

/-- A facet of the seven points `x i` with index set `S`: an affine function (with its
linear part) vanishing on `S` and negative off it. -/
structure Face16 (x : Fin 7 → ℝ³) (S : Finset (Fin 7)) where
  f : ℝ³ → ℝ
  N : ℝ³
  hN : ∀ y z, f y - f z = ⟪N, y - z⟫
  zero : ∀ i ∈ S, f (x i) = 0
  neg : ∀ i ∉ S, f (x i) < 0

/-- A facet from an affine map. -/
noncomputable def Face16.ofAffine {x : Fin 7 → ℝ³} {S : Finset (Fin 7)} (f : ℝ³ →ᵃ[ℝ] ℝ)
    (h : ∀ i, (i ∈ S → f (x i) = 0) ∧ (i ∉ S → f (x i) < 0)) : Face16 x S :=
  ⟨f, Classical.choose (exists_normal_of_affine f), Classical.choose_spec (exists_normal_of_affine f),
    fun i hi => (h i).1 hi, fun i hi => (h i).2 hi⟩

/-- Relabel a facet by `σ`. -/
def Face16.comp {x : Fin 7 → ℝ³} {S : Finset (Fin 7)} (F : Face16 x S) (σ : Fin 7 → Fin 7)
    (S' : Finset (Fin 7)) (hS : ∀ i, i ∈ S' ↔ σ i ∈ S) : Face16 (x ∘ σ) S' :=
  ⟨F.f, F.N, F.hN, fun i hi => F.zero (σ i) ((hS i).mp hi),
    fun i hi => F.neg (σ i) (fun h => hi ((hS i).mpr h))⟩

/-- **Type 16** (`typeb_lib.load('16-8f')`): seven distinct points with the facets
`0235`, `1356` (quadrilaterals, cyclic `2, 0, 3, 5` and `3, 6, 1, 5`) and `024`,
`036`, `046`, `145`, `146`, `245`. -/
structure Type16 (x : Fin 7 → ℝ³) where
  inj : Function.Injective x
  q0235 : Face16 x {0, 2, 3, 5}
  q1356 : Face16 x {1, 3, 5, 6}
  t024 : Face16 x {0, 2, 4}
  t036 : Face16 x {0, 3, 6}
  t046 : Face16 x {0, 4, 6}
  t145 : Face16 x {1, 4, 5}
  t146 : Face16 x {1, 4, 6}
  t245 : Face16 x {2, 4, 5}

/-- The automorphism `σ = (0 6)(1 2)` of type 16. -/
def sigma16 : Fin 7 → Fin 7 := ![6, 2, 1, 3, 4, 5, 0]

/-- The relabelled type-16 point set `x ∘ σ`. -/
def Type16.sigma {x : Fin 7 → ℝ³} (T : Type16 x) : Type16 (x ∘ sigma16) :=
  ⟨T.inj.comp (by intro i j h; revert i j; decide),
    T.q1356.comp sigma16 _ dec_rfl, T.q0235.comp sigma16 _ dec_rfl,
    T.t146.comp sigma16 _ dec_rfl, T.t036.comp sigma16 _ dec_rfl,
    T.t046.comp sigma16 _ dec_rfl, T.t245.comp sigma16 _ dec_rfl,
    T.t024.comp sigma16 _ dec_rfl, T.t145.comp sigma16 _ dec_rfl⟩

end Minimality

end
