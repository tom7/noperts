module

public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

/-! Lexicographic tilt: an inner-product comparison that holds at a view `u`, or ties at `u` and
holds at the tilt direction `v`, holds at every view `u + ε v` for all small `ε > 0`.  Only the
inner product is used; no dimension, no polytope. -/

set_option autoImplicit false
open scoped RealInnerProductSpace Topology

namespace Minimality.GenericTiltLex

/-- **Lexicographic tilt of one depth comparison.** -/
theorem eventually_inner_lt_lex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b u v : E} (h : ⟪a, u⟫ < ⟪b, u⟫ ∨ (⟪a, u⟫ = ⟪b, u⟫ ∧ ⟪a, v⟫ < ⟪b, v⟫)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪a, u + ε • v⟫ < ⟪b, u + ε • v⟫ := by
  simp only [inner_add_right, real_inner_smul_right]
  rcases h with h | ⟨hu, hv⟩
  · have hc : Continuous fun ε : ℝ => (⟪b, u⟫ - ⟪a, u⟫) + ε * (⟪b, v⟫ - ⟪a, v⟫) := by fun_prop
    have h0 : 0 < (fun ε : ℝ => (⟪b, u⟫ - ⟪a, u⟫) + ε * (⟪b, v⟫ - ⟪a, v⟫)) 0 := by
      simpa using sub_pos.mpr h
    exact ((hc.continuousAt.eventually (lt_mem_nhds h0)).filter_mono
      nhdsWithin_le_nhds).mono fun ε hε => by linarith
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [hu]
    linarith [mul_lt_mul_of_pos_left hv hε]

end Minimality.GenericTiltLex

end
