module

public import Mathlib
public import Minimality.Tilt
public import Minimality.RimCellConv
public import Minimality.CornerEQCert

/-!
# Lemma PIV-DC + Spin-DC: pivot triples plus linear-motion tilt items, uniform over the OB1 cone

`isRupert_of_pivot_spin_ob1` extends `isRupert_of_pivot_ob1`.  Besides the pivot triples there are
finitely many items `i`, each a view `v i`, a spin `sg i` and a linear map `A i : R^6 -> R^3` of the six
Gram entries; the motion at the frame `E` is `ω = E^{-T} σ`, `τ = E (A g) / det E`.  The frame identity
(`tilt_row`) gives: the `TiltCert` row of the vertex `y` equals exactly `det(p, u(y), v)` with
`u(y) = σ × (G y) + A g` (factor `1`), and `tr(G M) = det(p, u(y), v)` for the explicit symmetric `M`
of `spinM` (`tr_spinM`).  The certificate is, for every choice of one corner row per item, weights with
`S = ∑ α N_t + ∑ μ_i M_i` in the dual cone (`S_aa ≥ 0`, some `S_aa > 0`, `S_ab ≤ √(S_aa S_bb)`).
-/

set_option autoImplicit false

namespace Minimality.CornerEQ

@[expose] public section

open Finset Matrix
open Minimality.RimCell

theorem trace_pos_sqrt {n : ℕ} (G S : Fin n → Fin n → ℝ)
    (hquad : ∀ r : Fin n → ℝ, r ≠ 0 → 0 < ∑ a, ∑ b, r a * G a b * r b)
    (hoff : ∀ a b, a ≠ b → G a b ≤ 0)
    (hdiag : ∀ a, 0 ≤ S a a) (hex : ∃ a, 0 < S a a)
    (hpair : ∀ a b, a ≠ b → S a b ≤ Real.sqrt (S a a * S b b)) :
    0 < ∑ a, ∑ b, G a b * S a b := by
  set r : Fin n → ℝ := fun a => Real.sqrt (S a a) with hr
  have key : ∀ a b, G a b * (r a * r b) ≤ G a b * S a b := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have : r a * r a = S a a := Real.mul_self_sqrt (hdiag a)
      rw [this]
    · have h1 : S a b ≤ r a * r b := by
        have := hpair a b hab
        rwa [Real.sqrt_mul (hdiag a)] at this
      exact mul_le_mul_of_nonpos_left h1 (hoff a b hab)
  obtain ⟨a0, ha0⟩ := hex
  have hr0 : r ≠ 0 := fun h => by
    have := congrFun h a0
    simp only [hr, Pi.zero_apply] at this
    exact ha0.ne' ((Real.sqrt_eq_zero (hdiag a0)).1 this)
  calc (0:ℝ) < ∑ a, ∑ b, r a * G a b * r b := hquad r hr0
    _ = ∑ a, ∑ b, G a b * (r a * r b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_; ring
    _ ≤ _ := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => key a b

end

end Minimality.CornerEQ
