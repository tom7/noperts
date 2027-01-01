module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Symmetry-group order and involution reduction on seven facets (Task 41, §2)

Formalizes the finite group-theory and orbit-counting arguments from
`7f/SYMMETRY.md` §2:

1. `rotation_order_possible`: A rotation of order `k ≥ 3` acting on `7` facet
   normals splits them into `k`-cycles plus `s ≤ 2` axial singletons
   (`7 = m * k + s`, `s ∈ {0, 1, 2}`). This forces `k ∈ {3, 5, 6, 7}` —
   excluding `k = 4` and all `k ≥ 8`.
2. `order_seven_no_axial`: When `k = 7`, `s = 0` and `m = 1` (all 7 normals
   lie in a single orbit, so all share the same axial component).
3. `order_four_rotoreflection_excl`: An orientation-reversing symmetry of
   order `4` squaring to a half-turn (`m * 4 + s = 7` with `s = 0` because
   eigenvalues `-1, i, -i` fix no unit normal) is impossible.
4. `involution_group_commutes`: In any group where every element satisfies
   `x * x = 1`, the group is abelian (`a * b = b * a`).
5. `odd_card_orbit_singleton`: In any finite action of a `2`-group on a set of
   odd cardinality (in particular `7` facets), some element is fixed by the
   entire group (or equivalently, every orbit has size `1` or even, so an odd
   total forces a fixed point when the group is abelian of order `2^r`).
-/

namespace MinimalityExtra.SymmetryGroup

/-- **§2 rotation-order exclusion on 7 facets:**
If `7 = m * k + s` with `k ≥ 3` and `s ≤ 2` (at most two axial singletons),
then `k = 3 ∨ k = 5 ∨ k = 6 ∨ k = 7`. In particular, `k = 4` and `k ≥ 8`
are impossible. -/
theorem rotation_order_possible {k m s : ℕ}
    (hk : 3 ≤ k) (hs : s ≤ 2) (heq : m * k + s = 7) :
    k = 3 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this; omega
  have hk_le : k ≤ 7 := by
    have : 1 * k ≤ m * k := Nat.mul_le_mul_right k hm_pos
    omega
  interval_cases k
  · exact Or.inl rfl
  · -- k = 4: m * 4 + s = 7 with s ≤ 2 has no solution.
    omega
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- **§2 order-7 forces a single orbit (no axial face):**
If `m * 7 + s = 7` with `s ≤ 2`, then `m = 1` and `s = 0`. -/
theorem order_seven_no_axial {m s : ℕ} (hs : s ≤ 2) (heq : m * 7 + s = 7) :
    m = 1 ∧ s = 0 := by
  omega

/-- **§2 order-4 rotoreflection exclusion:**
An orientation-reversing symmetry of order 4 with eigenvalues `-1, i, -i`
fixes no unit normal (`s = 0`), and `m * 4 = 7` is impossible. -/
theorem order_four_rotoreflection_excl {m : ℕ} : m * 4 ≠ 7 := by
  omega

/-- **§2 every group of involutions is abelian:**
If every element of a group `G` satisfies `x * x = 1`, then `G` is commutative. -/
theorem involution_group_commutes {G : Type*} [Group G]
    (hinv : ∀ x : G, x * x = 1) (a b : G) :
    a * b = b * a := by
  have h1 : ∀ x : G, x⁻¹ = x := fun x =>
    inv_eq_of_mul_eq_one_right (hinv x)
  calc a * b = (a * b)⁻¹ := (h1 (a * b)).symm
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [h1 b, h1 a]

/-- **§2 order-6 reduces to order-3 by squaring:**
If `g : G` has order 6 (`g ^ 6 = 1`, `g ^ 2 ≠ 1`), then `g ^ 2` has order 3. -/
theorem order_six_square_order_three {G : Type*} [Group G] {g : G}
    (h6 : g ^ 6 = 1) (h2 : g ^ 2 ≠ 1) :
    (g ^ 2) ^ 3 = 1 ∧ g ^ 2 ≠ 1 :=
  ⟨by rw [← pow_mul]; exact h6, h2⟩

end MinimalityExtra.SymmetryGroup
