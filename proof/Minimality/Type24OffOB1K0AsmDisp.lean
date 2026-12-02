module

public import Minimality.Type24OffOB1K0Close3
public import Minimality.Type24OffOB1K0W
public import Minimality.Type24OffOB1K0VS
public import Minimality.Type24OffOB1K0VmAC
public import Minimality.Type24OffOB1K0TC
public import Minimality.Type24OffOB1K0A130W
public import Minimality.Type24OffOB1K0A130P
public import Minimality.Type24OffOB1
public import Minimality.Type24Regions
public import Minimality.Type24OffOB1K0AsmReg

/-!
# Type24OffOB1K0AsmDisp

K0OpenRAr chord-64 dispatcher: Hole24 + the chord-64 branch of K0OpenRAr gives LexAny or K0AsmRest (G1, R4, G2, the tie strata t = 1 / DK = 0 and wKap7 = 0); K0 ASSEMBLY BY REGIME (RISK-OFFOB1-1201). (workflow lean-tiered: haiku 1/1; Haiku proved k0asm_chord64).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

/-! K0 ASSEMBLY BY REGIME (2026-12-02, scratch spec; nopert229/notes/RISK-OFFOB1-1201.md, last section). -/

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- What `k0asm_chord64` leaves open of the chord-64 branch of `K0OpenRAr` (regimes G1, R4, G2 and two tie strata). -/
def K0AsmRest (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  (t < 1 ∧ s ≤ 1 ∧ oblX2 x 3 ≤ 1 ∧ vmC x * wKap7 x ≤ vmA x) ∨
  (1 < t ∧ s ≤ 1) ∨
  (1 < t ∧ 1 < s ∧ vmA x ≤ wKap7 x * vmC x ∧ (s + t - 1) * wKap6 x t * vmA x ≤ (t - 1) * vmC x ∧
      (1 < oblX0 x 4 → vmC x * vmGa x * (1 - 1 / oblX0 x 4) ≤ vmA x * vmAl x)) ∨
  (t = 1 ∧ k0DK x = 0 ∧ ¬ (1 < s ∧ vmC x * wKap7 x < vmA x)) ∨
  (1 < t ∧ 1 < s ∧ wKap7 x = 0)

-- from h_k0asm_chord64_1.lean
theorem k0asm_chord64_lt (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4)
    (hΔ : 0 ≤ Delta24 x) (ht1 : t < 1) : Gen.LexAny F ∨ K0AsmRest x s t := by
  by_cases hs1 : 1 < s
  · exact Or.inl (k0asm_R1 F hkJ hc hRA hdec hs ht0 hst hDK hB3 h4 ht1 hs1)
  have hs1' : s ≤ 1 := not_lt.mp hs1
  by_cases hG1 : oblX2 x 3 ≤ 1 ∧ vmC x * wKap7 x ≤ vmA x
  · exact Or.inr (Or.inl ⟨ht1, hs1', hG1.1, hG1.2⟩)
  · exact Or.inl (k0asm_R2 F hkJ hc hRA hdec hs ht0 hst hDK hB3 h4 hΔ ht1 hs1' hG1)

theorem k0asm_chord64_eq (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0) (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4)
    (hΔ : 0 ≤ Delta24 x) (ht1 : t = 1) : Gen.LexAny F ∨ K0AsmRest x s t := by
  by_cases hDKs : k0DK x < 0
  · exact Or.inl (k0asm_R3 F hkJ hc hRA hdec hs ht0 hst hDK hB1 h4 hΔ ht1 hDKs)
  have hDK0 : k0DK x = 0 := le_antisymm hDK (not_lt.mp hDKs)
  by_cases hcase : 1 < s ∧ vmC x * wKap7 x < vmA x
  · exact Or.inl (k0asm_R3_dk0 F hkJ hc hRA hdec hs ht0 hst hDK hB3 h4 ht1 hDK0 hcase.1 hcase.2)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht1, hDK0, hcase⟩))))

theorem k0asm_chord64_gt (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0) (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4)
    (hΔ : 0 ≤ Delta24 x) (h5 : 1 ≤ oblX0 x 5) (hcell : ¬ K0Cell64 F t) (ht1 : 1 < t) :
    Gen.LexAny F ∨ K0AsmRest x s t := by
  by_cases hs1 : s ≤ 1
  · exact Or.inr (Or.inr (Or.inl ⟨ht1, hs1⟩))
  have hs1' : 1 < s := not_le.mp hs1
  have hk : 0 ≤ wKap7 x := k0asm_k7_nonneg F hkJ hc hRA hdec hs ht0 hst hDK h5 ht1 hcell
  by_cases hk0 : wKap7 x = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht1, hs1', hk0⟩))))
  have hk7 : 0 < wKap7 x := lt_of_le_of_ne hk (Ne.symm hk0)
  by_cases hG2 : vmA x ≤ wKap7 x * vmC x ∧ (s + t - 1) * wKap6 x t * vmA x ≤ (t - 1) * vmC x ∧
      (1 < oblX0 x 4 → vmC x * vmGa x * (1 - 1 / oblX0 x 4) ≤ vmA x * vmAl x)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ht1, hs1', hG2.1, hG2.2.1, hG2.2.2⟩)))
  · exact Or.inl (k0asm_R5 F hkJ hc hRA hdec hs ht0 hst hDK hB1 hB3 h4 hΔ ht1 hs1' hk7 hG2)

theorem k0asm_chord64 (F : S0xFac 9 s0x_S24 x) (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0) (hcell : ¬ K0Cell64 F t) : Gen.LexAny F ∨ K0AsmRest x s t := by
  obtain ⟨-, h4, h5⟩ := offWall_of_hole24 h hO
  obtain ⟨hB1, -, hB3⟩ := resid24_frame_signs h.2.2.1 hO
  have hΔ : 0 ≤ Delta24 x := h.1.1.2.2.2
  rcases lt_trichotomy t 1 with ht | ht | ht
  · exact k0asm_chord64_lt F hkJ hc hRA hdec hs ht0 hst hDK hB3 h4 hΔ ht
  · exact k0asm_chord64_eq F hkJ hc hRA hdec hs ht0 hst hDK hB1 hB3 h4 hΔ ht
  · exact k0asm_chord64_gt F hkJ hc hRA hdec hs ht0 hst hDK hB1 hB3 h4 hΔ h5 hcell ht

end Minimality.T24.OSpec
