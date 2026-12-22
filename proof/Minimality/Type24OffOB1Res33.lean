module

public import Minimality.Type24OffOB1K0TieS
public import Minimality.Type24OffOB1Res32

/-!
# Type24OffOB1Res33

Open statement All33: K0AsmRest reduced to K0AsmRest2 (G1, R4, G2 and the tie stratum t = 1, DK = 0, s = 1) by the tie letters k0tie_S1a / S1b / S2 (k0asm_rest2), on both chords (K0RestRA3; chord 52 via pi24 as in Res32). open24Rupert_of_split_All33 : OpenOB1 -> OpenSpecialAll33 -> Open24Rupert.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym
namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

def K0AsmRest2 (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  (t < 1 ∧ s ≤ 1 ∧ oblX2 x 3 ≤ 1 ∧ vmC x * wKap7 x ≤ vmA x) ∨
  (1 < t ∧ s ≤ 1) ∨
  (1 < t ∧ 1 < s ∧ vmA x ≤ wKap7 x * vmC x ∧ (s + t - 1) * wKap6 x t * vmA x ≤ (t - 1) * vmC x ∧
      (1 < oblX0 x 4 → vmC x * vmGa x * (1 - 1 / oblX0 x 4) ≤ vmA x * vmAl x)) ∨
  (t = 1 ∧ k0DK x = 0 ∧ s = 1)

theorem k0asm_rest2 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
 (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (r : K0AsmRest x s t) :
    Gen.LexAny F ∨ K0AsmRest2 x s t := by
  rcases r with a | a | a | ⟨ht1, hDK0, hn⟩ | ⟨ht1, hs1, hk0⟩
  · exact Or.inr (Or.inl a)
  · exact Or.inr (Or.inr (Or.inl a))
  · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
  · rcases lt_trichotomy s 1 with h | h | h
    · exact Or.inl (k0tie_S1a F hkJ hc hRA hdec hs ht0 hst hB3 h4 ht1 hDK0 h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ht1, hDK0, h⟩)))
    · exact Or.inl (k0tie_S1b F hkJ hc hRA hdec ht0 hB3 h4 ht1 hDK0 h
        (by by_contra hh; exact hn ⟨h, by nlinarith [vm_ABC_pos F]⟩))
  · exact Or.inl (k0tie_S2 F hkJ hc hRA hdec hs ht0 hst h4 h5 ht1 hk0)

end Minimality.T24.OSpec
