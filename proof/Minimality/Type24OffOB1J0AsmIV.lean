module

public import Minimality.Type24OffOB1J0Asm4Id
public import Minimality.Type24OffOB1J0RAS1
public import Minimality.Type24OffOB1J0RASgt1

/-!
# Type24OffOB1J0AsmIV

J0 regime IV (t > 1; Delta_2 < 0 unused) case tree: Gen.LexAny or the residue J0AsmRestIV (RISK-OFFOB1-1201 J0 REGIME IV TREE; 0 leaf failures on 1550350 exact faces; residue 81033 faces, eval4 cuts 245 / 245 sampled).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

/-! J0 REGIME IV TREE (2026-12-02, scratch spec; nopert229/notes/RISK-OFFOB1-1201.md, section "J0 REGIME IV TREE").
Chord-64 frame (`J64RA64w`), x2 - x4 = (alpha, beta, gamma) = (vmAl, vmBe, vmGa), m = s + t - 1, Delta_2 = alpha - m beta.
Regime IV = (Delta_2 < 0, t > 1) (cell J0d x 64; the chord-52 cell J0b x 52 is the pi24 image); the theorem does not use Delta_2 < 0 (lint: hD unused), only t > 1.  No new identity group: every bracketed
hypothesis is supplied by an already landed fact (j0asm_cor, j0asm_band, vm_alpha_pos).  One theorem. -/

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- Regime IV residue after the tree (Delta_2 < 0, t > 1): `beta + gamma > 1`; `s > 1 -> 1 <= t beta` (else E_B); at `s = 1 , t beta < 1`
s1_nov fails; then none of D06m, D35p_w, LAC, D03m, sgt1_ppp (the `ppp` view), D20, W_tgt1, D36m, D36p, D15, V_N7^A, D23p, D03p, VBCm_4rim holds
(each: the letter's literal hypotheses minus the common block, minus `1 < t`, `1 < beta + gamma`, `0 < alpha` and LAC's band). -/
def J0AsmRestIV {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  1 < t ∧ 1 < vmBe x + vmGa x ∧ (1 < s → 1 ≤ t * vmBe x) ∧
  ¬ (s = 1 ∧ t * vmBe x < 1 ∧ 1 < oblX0 x 5 ∧
     (⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ ∨ ⟪x 3, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)) ∧
  ¬ (a131nC6 x s t < (t - 1) * vmGa x ∧ vmC x * vmGa x < vmAl x * vmA x ∧
     (1 < a131Al1 x - vmC x / vmA x * a131Ga1 x ∨
      vmAl x - vmC x / vmA x * vmGa x < a131Al1 x - vmC x / vmA x * a131Ga1 x)) ∧
  ¬ ((1 < oblX0 x 4 ∨ 1 < oblX0 x 5) ∧ a131nC6 x s t < 0 ∧
     (s + t - 1) * vmAl x * vmA x < (t - 1) * vmBe x * vmB x) ∧
  ¬ (1 ≤ s ∧ vmC x * (vmBe x + vmGa x - 1) < vmAl x * vmA x ∧
     ((-a131nC2 x s * vmA x < vmGa x * vmC x ∧ (t - 1) * vmGa x * vmC x < -a131nC6 x s t * vmA x) →
        (s + t - 1) ≤ t * (vmAl x + vmGa x))) ∧
  ¬ (1 < oblX0 x 3 ∧ s ≤ 1 ∧ vmB x * vmBe x < vmAl x * vmA x ∧
     (t * vmAl x - (s + t - 1)) * vmA x < vmB x * (t * vmBe x - 1)) ∧
  ¬ (1 < s ∧ 1 < oblX0 x 4 ∧ 1 < oblX0 x 5 ∧ ⟪F.N 7, x 5 - x 0⟫ ≤ 0 ∧
     (⟪x 5, -F.N 4⟫ ≤ ⟪x 3, -F.N 4⟫ ∧ ⟪x 5, -F.N 4⟫ ≤ ⟪x 2, -F.N 4⟫) ∧
     (⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ ∨ ⟪x 3, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫) ∧
     (⟪x 2, x 0 - x 5⟫ < ⟪x 0, x 0 - x 5⟫ ∨ ⟪x 2, x 0 - x 5⟫ < ⟪x 3, x 0 - x 5⟫)) ∧
  ¬ (1 ≤ vmAl x ∧ ⟪x 0, x 2 - x 0⟫ < ⟪x 1, x 2 - x 0⟫ ∧ ⟪x 1, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫ ∧
     ⟪x 0, x 2 - x 0⟫ < ⟪x 5, x 2 - x 0⟫ ∧ ⟪x 5, x 2 - x 0⟫ < ⟪x 3, x 2 - x 0⟫) ∧
  ¬ (s < 1 ∧ (0 < oblX6 x 4 ∧ (1 - oblX6 x 4) * vmA x < oblX6 x 4 * vmC x) ∧
     (a131nC2 x s < 0 → -a131nC2 x s * vmA x < vmGa x * vmC x) ∧
     (a131nC6 x s t < 0 → -a131nC6 x s t * vmA x < (t - 1) * vmGa x * vmC x) ∧
     vmAl x * vmA x < vmC x * (vmBe x + vmGa x - 1) ∧ (s + t - 1) ≤ t * (vmAl x + vmGa x)) ∧
  ¬ (a131nC2 x s < (1 - s) * vmGa x ∧ 1 ≤ oblX6 x 3 ∧
     (vmBe x * vmB x < vmC x * vmGa x ∨ (vmC x * vmGa x = vmBe x * vmB x ∧ 1 < vmAl x))) ∧
  ¬ (a131nC2 x s < (1 - s) * vmGa x ∧ 1 < oblX6 x 3 ∧ vmC x * vmGa x < vmBe x * vmB x) ∧
  ¬ (t * a131Be1 x < 1 ∧ s + t - 1 < t * a131Al1 x ∧ ⟪F.N 7, x 1 - x 5⟫ < 0 ∧
     ⟪x 4, x 1 - x 5⟫ < ⟪x 0, x 1 - x 5⟫ ∧ ⟪x 4, x 1 - x 5⟫ < ⟪x 6, x 1 - x 5⟫ ∧
     ⟪x 4, x 1 - x 5⟫ < ⟪x 2, x 1 - x 5⟫ ∧
     (⟪x 0, x 1 - x 5⟫ < ⟪x 2, x 1 - x 5⟫ ∨ ⟪x 6, x 1 - x 5⟫ < ⟪x 2, x 1 - x 5⟫)) ∧
  ¬ (1 ≤ s ∧ a131nC2 x s ≤ 0 ∧ vmAl x * vmA x ≤ vmC x * (vmBe x + vmGa x - 1) ∧
     vmC x / vmB x * (s + t - 1) * vmGa x <
        vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (t - 1) * vmGa x - a131nC6 x s t ∧
     oblX0 x 4 < vmC x / vmB x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) +
        vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (oblX0 x 4 - 1)) ∧
  ¬ (s ≤ 1 ∧ 1 < vmBe x ∧ 1 < oblX2 x 3 ∧
     ((s + t - 1) * vmAl x * vmA x < (t - 1) * (vmBe x - 1) * vmB x ∨
      vmB x * (vmBe x - 1) < (1 - s) * vmAl x * vmA x ∨
      vmC x * vmGa x < vmAl x * vmA x ∨ vmC x * vmGa x < (vmBe x - 1) * vmB x)) ∧
  ¬ (1 < oblX0 x 3 ∧ vmAl x * vmA x < vmB x * vmBe x ∧
     vmB x * (t * vmBe x - 1) < (t * vmAl x - (s + t - 1)) * vmA x) ∧
  ¬ (1 < s ∧ a131nC2 x s ≤ 0 ∧ 1 ≤ t * vmBe x ∧
     (oblX6 x 4 - 1) * vmB x < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) ∧
     oblX2 x 4 * vmB x < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) ∧
     oblX0 x 4 * vmB x < vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) ∧
     -a131nC6 x s t * vmB x < vmC x * (s + t - 1) * vmGa x)

/-- Regime IV tree (Delta_2 < 0, t > 1).  Leaves (first match): EA (1 < t, beta + gamma <= 1); EB (1 < s, t beta < 1; hcor from
j0asm_cor with hc5, hB1); j0ra_s1_nov (s = 1, t beta < 1); then a133_D06m, a132_D35p_w, a131_LAC (hband: j0asm_band), a133_D03m,
j0ra_sgt1_nv_ppp, a131_D20, a131_W_tgt1, a133_D36m, a133_D36p, a131_D15, a132_VN7A (0 < alpha: vm_alpha_pos), a133_D23p, a133_D03p,
a131_VBCm_4rim; rest -> J0AsmRestIV. -/
theorem j0asm_IV (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hc5 : 0 < oblX6 x 5)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (ht1 : 1 < t) :
    Gen.LexAny F ∨ J0AsmRestIV F s t := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hR : ⟪x 0 - x 4, x 3 - x 4⟫ = 0 := hRA.2.2
  have hal0 : 0 < vmAl x := vm_alpha_pos F hc hR hd
  by_cases hbg : vmBe x + vmGa x ≤ 1
  · exact Or.inl (a131_EA F hRA hd hs ht0 hst h4 h5 (Or.inr ⟨ht1, hbg⟩))
  replace hbg := not_le.1 hbg
  by_cases hEB : 1 < s ∧ t * vmBe x < 1
  · exact Or.inl (a131_EB F hRA hd hs ht0 hst h4 h5
      (j0asm_cor hd hEB.1 ht0 h4 h5 (lac_c4pos F) hc5 hB1) hEB.1 (Or.inr hEB.2))
  by_cases h1 : s = 1 ∧ t * vmBe x < 1 ∧ 1 < oblX0 x 5 ∧
     (⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ ∨ ⟪x 3, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)
  · exact Or.inl (j0ra_s1_nov F hRA hd h1.1 ht0 h1.2.2.1 h1.2.2.2)
  by_cases h2 : a131nC6 x s t < (t - 1) * vmGa x ∧ vmC x * vmGa x < vmAl x * vmA x ∧
     (1 < a131Al1 x - vmC x / vmA x * a131Ga1 x ∨
      vmAl x - vmC x / vmA x * vmGa x < a131Al1 x - vmC x / vmA x * a131Ga1 x)
  · exact Or.inl (a133_D06m F hRA hd hs ht0 hst h2.1 h2.2.1 h2.2.2)
  by_cases h3 : (1 < oblX0 x 4 ∨ 1 < oblX0 x 5) ∧ a131nC6 x s t < 0 ∧
     (s + t - 1) * vmAl x * vmA x < (t - 1) * vmBe x * vmB x
  · exact Or.inl (a132_D35p_w F hRA hd hs ht0 hst h4 h5 h3.1 ht1 h3.2.1 h3.2.2)
  by_cases h4' : 1 ≤ s ∧ vmC x * (vmBe x + vmGa x - 1) < vmAl x * vmA x ∧
     ((-a131nC2 x s * vmA x < vmGa x * vmC x ∧ (t - 1) * vmGa x * vmC x < -a131nC6 x s t * vmA x) →
        (s + t - 1) ≤ t * (vmAl x + vmGa x))
  · exact Or.inl (a131_LAC F hRA hd hs ht0 hst h4 h5 h4'.1 h4'.2.1
      (j0asm_band F hRA hd hs ht0 hst) (fun _ => h4'.2.2))
  by_cases h5' : 1 < oblX0 x 3 ∧ s ≤ 1 ∧ vmB x * vmBe x < vmAl x * vmA x ∧
     (t * vmAl x - (s + t - 1)) * vmA x < vmB x * (t * vmBe x - 1)
  · exact Or.inl (a133_D03m F hRA hd hs ht0 hst h5'.1 h5'.2.1 h5'.2.2.1 h5'.2.2.2)
  by_cases h6 : 1 < s ∧ 1 < oblX0 x 4 ∧ 1 < oblX0 x 5 ∧ ⟪F.N 7, x 5 - x 0⟫ ≤ 0 ∧
     (⟪x 5, -F.N 4⟫ ≤ ⟪x 3, -F.N 4⟫ ∧ ⟪x 5, -F.N 4⟫ ≤ ⟪x 2, -F.N 4⟫) ∧
     (⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ ∨ ⟪x 3, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫) ∧
     (⟪x 2, x 0 - x 5⟫ < ⟪x 0, x 0 - x 5⟫ ∨ ⟪x 2, x 0 - x 5⟫ < ⟪x 3, x 0 - x 5⟫)
  · exact Or.inl (j0ra_sgt1_nv_ppp F hRA hd h6.1 ht1.le h6.2.1 h6.2.2.1 h6.2.2.2.1 h6.2.2.2.2.1
      h6.2.2.2.2.2.1 h6.2.2.2.2.2.2)
  by_cases h7 : 1 ≤ vmAl x ∧ ⟪x 0, x 2 - x 0⟫ < ⟪x 1, x 2 - x 0⟫ ∧ ⟪x 1, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫ ∧
     ⟪x 0, x 2 - x 0⟫ < ⟪x 5, x 2 - x 0⟫ ∧ ⟪x 5, x 2 - x 0⟫ < ⟪x 3, x 2 - x 0⟫
  · exact Or.inl (a131_D20 F hRA hd hs ht0 hst h4 h5 h7.1 h7.2.1 h7.2.2.1 h7.2.2.2.1 h7.2.2.2.2)
  by_cases h8 : s < 1 ∧ (0 < oblX6 x 4 ∧ (1 - oblX6 x 4) * vmA x < oblX6 x 4 * vmC x) ∧
     (a131nC2 x s < 0 → -a131nC2 x s * vmA x < vmGa x * vmC x) ∧
     (a131nC6 x s t < 0 → -a131nC6 x s t * vmA x < (t - 1) * vmGa x * vmC x) ∧
     vmAl x * vmA x < vmC x * (vmBe x + vmGa x - 1) ∧ (s + t - 1) ≤ t * (vmAl x + vmGa x)
  · exact Or.inl (a131_W_tgt1 F hRA hd hs ht0 hst h4 h5 h8.1 ht1 hbg h8.2.1 h8.2.2.1 h8.2.2.2.1
      h8.2.2.2.2.1 h8.2.2.2.2.2)
  by_cases h9 : a131nC2 x s < (1 - s) * vmGa x ∧ 1 ≤ oblX6 x 3 ∧
     (vmBe x * vmB x < vmC x * vmGa x ∨ (vmC x * vmGa x = vmBe x * vmB x ∧ 1 < vmAl x))
  · exact Or.inl (a133_D36m F hRA hd hs ht0 hst hbg h9.1 h9.2.1 h9.2.2)
  by_cases h10 : a131nC2 x s < (1 - s) * vmGa x ∧ 1 < oblX6 x 3 ∧ vmC x * vmGa x < vmBe x * vmB x
  · exact Or.inl (a133_D36p F hRA hd hs ht0 hst hbg h10.1 h10.2.1 h10.2.2)
  by_cases h11 : t * a131Be1 x < 1 ∧ s + t - 1 < t * a131Al1 x ∧ ⟪F.N 7, x 1 - x 5⟫ < 0 ∧
     ⟪x 4, x 1 - x 5⟫ < ⟪x 0, x 1 - x 5⟫ ∧ ⟪x 4, x 1 - x 5⟫ < ⟪x 6, x 1 - x 5⟫ ∧
     ⟪x 4, x 1 - x 5⟫ < ⟪x 2, x 1 - x 5⟫ ∧
     (⟪x 0, x 1 - x 5⟫ < ⟪x 2, x 1 - x 5⟫ ∨ ⟪x 6, x 1 - x 5⟫ < ⟪x 2, x 1 - x 5⟫)
  · exact Or.inl (a131_D15 F hRA hd hs ht0 hst h4 h5 h11.1 h11.2.1 h11.2.2.1 h11.2.2.2.1
      h11.2.2.2.2.1 h11.2.2.2.2.2.1 h11.2.2.2.2.2.2)
  by_cases h12 : 1 ≤ s ∧ a131nC2 x s ≤ 0 ∧ vmAl x * vmA x ≤ vmC x * (vmBe x + vmGa x - 1) ∧
     vmC x / vmB x * (s + t - 1) * vmGa x <
        vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (t - 1) * vmGa x - a131nC6 x s t ∧
     oblX0 x 4 < vmC x / vmB x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) +
        vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (oblX0 x 4 - 1)
  · exact Or.inl (a132_VN7A F hRA hd hs ht0 hst h4 h5 h12.1 hbg hal0 h12.2.1 h12.2.2.1
      h12.2.2.2.1 h12.2.2.2.2)
  by_cases h13 : s ≤ 1 ∧ 1 < vmBe x ∧ 1 < oblX2 x 3 ∧
     ((s + t - 1) * vmAl x * vmA x < (t - 1) * (vmBe x - 1) * vmB x ∨
      vmB x * (vmBe x - 1) < (1 - s) * vmAl x * vmA x ∨
      vmC x * vmGa x < vmAl x * vmA x ∨ vmC x * vmGa x < (vmBe x - 1) * vmB x)
  · exact Or.inl (a133_D23p F hRA hd hs ht0 hst h13.1 ht1 h13.2.1 h13.2.2.1 h13.2.2.2)
  by_cases h14 : 1 < oblX0 x 3 ∧ vmAl x * vmA x < vmB x * vmBe x ∧
     vmB x * (t * vmBe x - 1) < (t * vmAl x - (s + t - 1)) * vmA x
  · exact Or.inl (a133_D03p F hRA hd hs ht0 hst h14.1 ht1.le h14.2.1 h14.2.2)
  by_cases h15 : 1 < s ∧ a131nC2 x s ≤ 0 ∧ 1 ≤ t * vmBe x ∧
     (oblX6 x 4 - 1) * vmB x < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) ∧
     oblX2 x 4 * vmB x < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) ∧
     oblX0 x 4 * vmB x < vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) ∧
     -a131nC6 x s t * vmB x < vmC x * (s + t - 1) * vmGa x
  · exact Or.inl (a131_VBCm_4rim F hRA hd hs ht0 hst h4 h5 h15.1 ht1 h15.2.1 h15.2.2.1
      h15.2.2.2.1 h15.2.2.2.2.1 h15.2.2.2.2.2.1 h15.2.2.2.2.2.2)
  refine Or.inr ⟨ht1, hbg, fun hs1 => ?_, h1, h2, h3, h4', h5', h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  by_contra hcon
  exact hEB ⟨hs1, not_le.1 hcon⟩

end Minimality.T24.OSpec
