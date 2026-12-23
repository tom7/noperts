module
public import MathlibSubset
public import Minimality.EdgeSlide
public import Minimality.EdgeHDN
public import Minimality.Type08Rd
public import Minimality.Type21Limit

@[expose] public section

/-!
# Type 21: no horizontal-double-normal exception at `05`, `34` and the ridge `26` (§22)

The certificates of the tier cover at the views along `05` and its image `34` (under `σ1`) are
edge pairs of tier Q (Lemma 3 of §9 at `0 → 5`, `5 → 0` in `K − 2` and in `K − 6`), with Lemma E:
in case (a) from the dependency of the E-good edge (16.1 (ii)), in case (b) from the dependency
of `O` with `6` replaced by the cap (`lemmaE_far21`, Proposition 14.2 by a direct argument).  The
certificates at the ridge `26` are those of tier R (Lemma 16.5): an edge pair with Lemma E, or,
with `1` hidden, the two triangle closings.  The records of the cover carry them (`QEdge5`,
`REdge21`, `CertW21`).

At the ridge a triangle closing is realized on one face circle (quadrants `(5, 4)`, `(0, 3)`) or
on both (`(0, 4)`, `(5, 3)`).  Lemma 22.3 for a three-corner rim (`triSlide_or`): the slide on a
realizing circle fails only with a double normal of the rim perpendicular to that face, which is
a horizontal double normal of the shape (`hdnDir_of_rim`).  `K_6` and `K_2` (or one of them on
both circles) give two such slides on the two circles, and the two double normals would have two
directions, against `OneHDNDir` (`isRupert_ridgeTri`); Lemma 22.4 is not needed.

* `isRupert_qPair21`: an edge pair at a triangle–quadrilateral edge at the limit (§22.3–22.8,
  `isRupert_ePair_limit_facts`).
* `Q5Gen21`, `isRupert_q5Edge21`: the edges `05`, `34`.
* `triSlide_or`, `isRupert_ridgeTri`: triangle closings at a ridge view.
* `R26Gen21`, `isRupert_ridge21`: the ridge `26`.
* `isRupert_type21_limit_facets_codim2`: type 21 with every edge closed.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-! ### An edge pair at a triangle–quadrilateral edge -/

/-! ### The edges `05` and `34` -/

/-! ### A triangle closing on one realizing circle (Lemma 22.3 for three corners) -/

/-- Two vectors perpendicular to the same two independent vectors are parallel. -/
theorem cross_eq_zero_of_perp2 {ℓ N A U : ℝ³} (hℓA : ⟪ℓ, A⟫ = 0) (hℓU : ⟪ℓ, U⟫ = 0)
    (hNA : ⟪N, A⟫ = 0) (hNU : ⟪N, U⟫ = 0) (hAU : cross A U ≠ 0) : cross ℓ N = 0 := by
  have h1 : cross (cross A U) ℓ = 0 := by
    rw [cross_cross_eq, real_inner_comm ℓ A, real_inner_comm ℓ U, hℓA, hℓU, zero_smul, zero_smul,
      sub_zero]
  have h2 : cross (cross A U) N = 0 := by
    rw [cross_cross_eq, real_inner_comm N A, real_inner_comm N U, hNA, hNU, zero_smul, zero_smul,
      sub_zero]
  rw [eq_smul_of_cross_eq_zero hAU h1, eq_smul_of_cross_eq_zero hAU h2]
  ext j; fin_cases j <;> simp [cross] <;> ring

/-! ### Type 21 with the edges of tiers Q and R closed -/

end Minimality

end
