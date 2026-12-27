module

public import MathlibSubset
public import Minimality.Oct9Par

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality

/-!
# Vectors orthogonal to two others

If `W` and `Z` are orthogonal to `n` and `m`, and `n × m ≠ 0`, they are parallel (`par_uv`); `cross_ne` is a test for `n × m ≠ 0`.
-/

namespace Minimality.A49s1

variable {x : Fin 7 → ℝ³}

/-! ## cross product: two vectors orthogonal to two independent normals -/

theorem cross_ne {n m b : ℝ³} (hn : n ≠ 0) (hc : ⟪n, b⟫ = 0) (hd : ⟪m, b⟫ ≠ 0) :
    cross n m ≠ 0 := by
  intro h
  have e := eq_smul_of_cross_eq_zero hn h
  rw [e, real_inner_smul_left, hc, mul_zero] at hd
  exact hd rfl

theorem par_uv {n m W Z : ℝ³} (hc : cross n m ≠ 0) (hWn : ⟪W, n⟫ = 0) (hWm : ⟪W, m⟫ = 0)
    (hZn : ⟪Z, n⟫ = 0) (hZm : ⟪Z, m⟫ = 0) (u X : ℝ³) :
    ⟪u, W⟫ * ⟪X, Z⟫ = ⟪u, Z⟫ * ⟪X, W⟫ := by
  obtain ⟨s1, rfl⟩ := eq_smul_cross_of_perp hc hWn hWm
  obtain ⟨s2, rfl⟩ := eq_smul_cross_of_perp hc hZn hZm
  simp only [real_inner_smul_right]; ring

end Minimality.A49s1
