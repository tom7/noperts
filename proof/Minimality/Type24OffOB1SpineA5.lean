module

public import MathlibSubset
public import Minimality.Q45J0Tilt
public import Minimality.Type24C3One
public import Minimality.Type24MerC2C5

/-!
# Type 24 off-`OB1`: the S3 sliver of the J0a locus (job SPINEA5, Lemma SA5-T)

nopert229 notes/SPINEA5-SPEC.md sections 4 and 6.

On `ResJ0a` with the lex monotone chain `Mid = J0MidLex x e5 e4` (`e5 = x 5 - x 0`, `e4 = x 4 - x 0`), write
`x 2 - x 6 = α e4 + β e5` (S3 makes `x 2 - x 6` parallel to the plane of `0345`; here the decomposition is a
hypothesis).  If `α ≤ -1` and `β < 1`, the first tilt `rimP0 = 6 4 0 5 2` is robustly unimodal, so `J0TiltOK` holds.
The affine fact `α ≤ -1` is NOT derived (spec Let A5-S3-aff).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Q45
  Minimality.LexCell

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- The strict pairs of the cycle `6 4 0 5 2` (positions `0..4`): all `i < j` except `(0,1)` and `(3,4)`. -/
def spa5R (i j : ZMod 5) : Bool :=
  decide (i.val < j.val) && !(decide (i = 0 ∧ j = 1)) && !(decide (i = 3 ∧ j = 4))

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem spa5_key : ∀ B : ZMod 5, ∀ b : ℕ, b < 5 → ∀ c : ℕ, c < 5 → ∀ d : ℕ, d < 5 → 0 < b → b < c → c < d →
    (spa5R B (B + b) = true ∨ spa5R (B + c) (B + b) = true ∨ spa5R B (B + d) = true ∨
      spa5R (B + c) (B + d) = true) := by
  decide

private theorem rimP0_0 : rimP0 0 = 6 := by decide
private theorem rimP0_1 : rimP0 1 = 4 := by decide
private theorem rimP0_2 : rimP0 2 = 0 := by decide
private theorem rimP0_3 : rimP0 3 = 5 := by decide
private theorem rimP0_4 : rimP0 4 = 2 := by decide

/-- **Core (i)**: `z4 < z0 < z5` (first level) with `z6 ≤ z4`, `z5 ≤ z2` make the rim `6 4 0 5 2` robustly unimodal. -/
theorem spa5_rob0 {B D N : ℝ³} (h64 : ⟪x 6, B⟫ ≤ ⟪x 4, B⟫) (h52 : ⟪x 5, B⟫ ≤ ⟪x 2, B⟫)
    (h40 : ⟪x 4, B⟫ < ⟪x 0, B⟫) (h05 : ⟪x 0, B⟫ < ⟪x 5, B⟫) :
    RobUniLex (fun i => (⟪x (rimP0 i), B⟫, ⟪x (rimP0 i), D⟫, ⟪x (rimP0 i), N⟫)) := by
  have hR : ∀ i j : ZMod 5, spa5R i j = true → ⟪x (rimP0 i), B⟫ < ⟪x (rimP0 j), B⟫ := by
    have hall : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    intro i j h
    rcases hall i with rfl | rfl | rfl | rfl | rfl <;> rcases hall j with rfl | rfl | rfl | rfl | rfl <;>
      first | (exfalso; revert h; decide) |
        (simp only [rimP0_0, rimP0_1, rimP0_2, rimP0_3, rimP0_4]; linarith)
  intro B' b c d hb hbc hcd hd
  have hb5 : b < 5 := by omega
  have hc5 : c < 5 := by omega
  have := spa5_key B' b hb5 c (by omega) d hd hb hbc hcd
  have hL : ∀ i j : ZMod 5, spa5R i j = true →
      LexLt3 (⟪x (rimP0 i), B⟫, ⟪x (rimP0 i), D⟫, ⟪x (rimP0 i), N⟫)
        (⟪x (rimP0 j), B⟫, ⟪x (rimP0 j), D⟫, ⟪x (rimP0 j), N⟫) := fun i j h =>
    Or.inl (sub_pos.2 (hR i j h))
  rcases this with h | h | h | h
  · exact Or.inl (hL _ _ h)
  · exact Or.inr (Or.inl (hL _ _ h))
  · exact Or.inr (Or.inr (Or.inl (hL _ _ h)))
  · exact Or.inr (Or.inr (Or.inr (hL _ _ h)))

end Minimality.T24.OSpec
