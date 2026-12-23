module

public import Mathlib.GroupTheory.CosetCover
public import Minimality.L8T3
public import Minimality.OctaTools

@[expose] public section

/-!
# Type 08: the T4 case of Theorem 10.1

At the view along the QQ edge `d b`, with far ends `c'` (of `Q_ab`) and `c` (of
`Q_bc`), the middles are `a` and `a'`, and `K_v ⊂ K − a` (a T4).  In the frame
`d; a, c, b` everything is explicit: `b' = d + α (a − d) + β (c − d)`
(`IsCap.Qac_coords'`), `c' = d + α₁ (a − d) + β₁ (b − d)` with `α₁ > 1` (the far end
`c'`), and every determinant test at the view is a multiple of
`E = det3 (a − d) (c − d) (b − d)` (`IsCap.det_Qac_ne`).  The sign of
`κ' = α + α₁ (β − 1)` decides whether `b'` is a corner (`κ' > 0`, the rim
`v, c, b', c'`) or hidden (`κ' < 0`, the rim is a triangle).  At a corner, Lemma 5
is Lemma 9.3's closing with `x = d`, `y = b`: the T4 edge `d → b` is not bad
(`type08_t4_not_bad`: Lemmas 9.7, 4, 3), and the claim of Lemma 9.3 uses the face
`Q_ac` through `d b'` (`quad_lower_of_face`).
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

theorem tri_injective {α : Type*} {p₀ p₁ p₂ : α} (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂)
    (h12 : p₁ ≠ p₂) : Function.Injective (tri p₀ p₁ p₂) := by
  intro i j hij
  rcases zmod3_cases i with rfl | rfl | rfl <;> rcases zmod3_cases j with rfl | rfl | rfl <;>
    simp_all [tri_0, tri_1, tri_2]

theorem tri_inner (p₀ p₁ p₂ u : ℝ³) :
    (fun i => ⟪tri p₀ p₁ p₂ i, u⟫) = tri ⟪p₀, u⟫ ⟪p₁, u⟫ ⟪p₂, u⟫ := by
  funext i; rcases zmod3_cases i with rfl | rfl | rfl <;> rfl

theorem zmod3_zero_add_one : (0 : ZMod 3) + 1 = 1 := by decide
theorem zmod3_zero_sub_one : (0 : ZMod 3) - 1 = 2 := by decide

end Minimality

end
