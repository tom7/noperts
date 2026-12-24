module
public import MathlibSubset
public import Minimality.EdgeSlide
public import Minimality.EdgeHDN
public import Minimality.Type08Rd
public import Minimality.Type21Limit

@[expose] public section

/-!
# Type 21: a fact about perpendicular vectors

`cross_eq_zero_of_perp2`: two vectors perpendicular to the same two independent vectors are parallel.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-! ### An edge pair at a triangle–quadrilateral edge -/

/-! ### The edges `05` and `34` -/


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
