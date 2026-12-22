module

public import Minimality.LeafB24b

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true
open scoped RealInnerProductSpace

namespace Minimality

namespace LeafB24

/-- A tilt with prescribed inner products `1` against two vectors exists when `det3 a b u ≠ 0`
(so `a`, `b` independent): `e = (b × n + n × a) / |n|²`, `n = a × b`.  (LeafB24b.md, open tilt item:
for the wedge `z6 < z2 < z0` take `a = x2 - x6`, `b = x0 - x2`; non-collinearity of the screen
triangle `x0, x6, x2` is `hcyc`.) -/
theorem exists_tilt {a b u : ℝ³} (h : det3 a b u ≠ 0) : ∃ e : ℝ³, ⟪a, e⟫ = 1 ∧ ⟪b, e⟫ = 1 := by
  have hN : ⟪cross a b, cross a b⟫ ≠ 0 := by
    intro h0
    apply h
    have : cross a b = 0 := inner_self_eq_zero.1 h0
    simp [det3, this]
  have ha : ⟪a, cross b (cross a b) + cross (cross a b) a⟫ = ⟪cross a b, cross a b⟫ := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.add_apply]
    ring
  have hb : ⟪b, cross b (cross a b) + cross (cross a b) a⟫ = ⟪cross a b, cross a b⟫ := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.add_apply]
    ring
  refine ⟨(⟪cross a b, cross a b⟫)⁻¹ • (cross b (cross a b) + cross (cross a b) a), ?_, ?_⟩
  · rw [real_inner_smul_right, ha]; field_simp
  · rw [real_inner_smul_right, hb]; field_simp

end LeafB24
end Minimality
