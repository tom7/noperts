module

public import Minimality.Type16

@[expose] public section

/-!
# Type 16: Theorem M, the octahedral region

On the *octahedral region* `O = K − 5` is an octahedron: `12` is an edge of `conv O`,
with the faces `123`, `124` (`Oct16`).  Its opposite pairs are `(1, 0)`, `(2, 6)`,
`(3, 4)`; `Oct16.facets` bundles its eight facet functions (`OctFacets` with the labels
`a, a', b, b', c, c' = 1, 0, 2, 6, 3, 4` of §10, the cap face `{1, 2, 3}`).

* **Lemma 11.1** (`Oct16.five_beyond`, `Oct16.isCap`): `5` lies strictly beyond the
  planes of `123` and `124`, so the line `ℓ = 35` meets the plane `124` in a point
  `5* = 3 + λ (5 − 3)`, `0 < λ < 1` (`Oct16.star`), and `O ∪ {5*}` is a type-08 point
  set with the cap `5*` (`IsCap`).
* **Lemma 11.4 with §10's Lemma 7** (`isRupert_type16_N2`, the case N2 of S1 at the
  view along `ℓ`): in J's labelling `(a, b, c) = (1, 3, 2)` (`κ_1, κ_3 > 0`,
  `[3 2] < 0`), if the far end of `0235` along `35` is `0`, then `0 → 2` is a quad edge
  of `O` that is not bad, `5` is a middle at its view (it lies beneath `024`, on `023`,
  beyond `123`), and Lemma 9.3 with a middle applies.  By `σ = (0 6)(1 2)`:
  `isRupert_type16_N2σ` (test `61`).
* **Lemma 11.3 (a)** (`type16_not_bad35_thirdQuad`): far ends `2` and `1`: the plane
  quadrilateral `5*, 1, 4, 2` (on the plane `124`) has no saddle and `z 3 < z 5*`, so
  `35` is not bad (Lemma 11.U then gives the test at `35`).
* **Lemma 11.3 (b)** (`type16_not_bad35_T4`, `type16_not_bad35_T4σ`): far ends `0`, `1`
  with `[1 3] [2 6] > 0` (resp. `2`, `6` with `[2 3] [1 0] > 0`): §10's T4 argument for
  `K* = O ∪ {5*}` at its edge `5* 3` (Lemmas 9.7, 4, 3; `t4_not_bad'`, where `κ_b` need
  only be nonzero) shows `35` is not bad.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-! ### The octahedral region -/

/-! ### The case N2 of S1: the test at `02` -/

/-- `univ.image (x ∘ σ) = univ.image x`. -/
theorem image_sigma16 (x : Fin 7 → ℝ³) : univ.image (x ∘ sigma16) = univ.image x := by
  ext z
  simp only [mem_image, mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨sigma16 i, congrArg x (by fin_cases i <;> rfl)⟩

/-! ### Lemma 11.3 (a): the third quadrilateral -/

/-! ### Lemma 11.3 (b): §10's T4 case in `K*` -/

/-! ### Mirror-invariant forms, in the Gale data of `O` -/

/-! ### Proposition 11.V: Lemma 8 (the bonus edge `2 → 4`), R1, R2 -/

/-! ### Lemma 11.5: the N2 branch of S2 -/

/-! ### Theorem M′ (conditional) -/

end Minimality

end
