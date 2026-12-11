module

public import Minimality.AxleRimK

@[expose] public section

set_option autoImplicit false

/-!
# Axle-rim form of Theorem 8.10 (`isRupert_of_edgeView_axleRim`)

Wrapper around `Minimality.AxleRimK.isRupert_of_edgeView_axleRim_of_k` (`k = 4, a = 1`),
preserving `rim5`, `tiltDir`, and the exact statement of `isRupert_of_edgeView_axleRim`.
-/

namespace Minimality.AxleRim

open scoped RealInnerProductSpace
open Finset Minimality Minimality.AxleRimK

/-- The tilted pentagon rim `p 0, p 1, p 2, p 3, w` (the axle end `w` inserted between `p 3` and `p 0`). -/
noncomputable def rim5 (p : ZMod 4 → ℝ³) (w : ℝ³) : ZMod 5 → ℝ³ := ![p 0, p 1, p 2, p 3, w]

/-- The tilt: `d = (p 3 - p 0) + η (p 0 - p 1)`. -/
noncomputable def tiltDir (p : ZMod 4 → ℝ³) (η : ℝ) : ℝ³ := (p 3 - p 0) + η • (p 0 - p 1)

/-- **Axle-rim form of Theorem 8.10 (s122).**  Corollary of `AxleRimK.isRupert_of_edgeView_axleRim_of_k`
(`k = 4, a = 1`). -/
theorem isRupert_of_edgeView_axleRim (V M : Finset ℝ³) (u : ℝ³) (hu : u ≠ 0)
    (p : ZMod 4 → ℝ³) (h : ℝ) (hh : 0 < h) (hwV : p 0 - h • u ∈ V) (hpV : ∀ i, p i ∈ V)
    (hcyc : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (p (i + 1) - p i) (p j - p i) u)
    (hrest : ∀ v ∈ V, v ∉ M → v ≠ p 0 - h • u → (∀ j, v ≠ p j) → ∀ i,
      0 < det3 (p (i + 1) - p i) (v - p i) u)
    (hM : ∀ m ∈ M, ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ 0 < δ ∧ m = p 3 + s • (p 0 - p 3) + δ • u)
    (hpp : ParPairAt p u 1 0)
    (hz1 : ⟪p 0, u⟫ < ⟪p 1, u⟫) (hz2 : ⟪p 2, u⟫ < ⟪p 0, u⟫) (hz3 : ⟪p 3, u⟫ < ⟪p 0, u⟫) :
    IsRupert V :=
  isRupert_of_edgeView_axleRim_of_k V M u hu p h hh hwV hpV hcyc hrest hM hpp hz1 hz2 hz3

end Minimality.AxleRim

#print axioms Minimality.AxleRim.isRupert_of_edgeView_axleRim
