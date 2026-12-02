module

public import Minimality.Type24OffOB1Res
public import Minimality.Type24OffOB1K0W
public import Minimality.Type24OffOB1K0VmAC
public import Minimality.Type24OffOB1SpineA5q
public import Minimality.Type24OffOB1J0LetA
public import Minimality.Type24OffOB1J0LetB
public import Minimality.Type24OffOB1J0LetC
public import Minimality.Type24OffOB1J0LetD
public import Minimality.Type24OffOB1J0LetE
public import Minimality.Type24OffOB1J0AsmId

/-!
# Type24OffOB1J0AsmII

J0 regime II case tree: J0 regime II -> Gen.LexAny F or the residue J0AsmRestII (pocket corner x >= x7 without V_N7^A's conic clauses); leaves a132_EAm, a131_EB, a133_D23m, a131_EA, a131_LAC, a132_VN7A (RISK-OFFOB1-1201 J0 ASSEMBLY BY REGIME). (workflow lean-tiered: haiku 1/1; Haiku proved j0asm_II).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

/-! J0 ASSEMBLY BY REGIME (2026-12-02, scratch spec; nopert229/notes/RISK-OFFOB1-1201.md, last section).
Chord-64 frame (`J64RA64w`): e_A = x0 - x4, e_B = x3 - x4, e_C = x6 - x4 orthogonal, A, B, C = vmA, vmB, vmC; x2 - x4 = (alpha, beta, gamma)
= (vmAl, vmBe, vmGa); Delta_2 = alpha - (s+t-1) beta; Regime II = (Delta_2 > 0, s > 1).
GROUP 1 (identities, land first): j0asm_nC2_id, j0asm_tal, j0asm_mid, j0asm_E_neg, j0asm_band, j0asm_cor.
GROUP 2 (regime): j0asm_II (imports group 1). -/

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- Regime II residue after the tree: the pocket corner `t > 1, t beta_2 >= 1, (beta_2 <= 1 or b3 < 1), beta_2 + gamma_2 > 1, x >= x7`
where V_N7^A's two conic clauses (hf6, hf5) do not both hold. -/
def J0AsmRestII (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  1 < t ∧ 1 ≤ t * vmBe x ∧ (vmBe x ≤ 1 ∨ oblX2 x 3 < 1) ∧ 1 < vmBe x + vmGa x ∧
    vmAl x * vmA x ≤ vmC x * (vmBe x + vmGa x - 1) ∧
    ¬ (vmC x / vmB x * (s + t - 1) * vmGa x <
          vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (t - 1) * vmGa x - a131nC6 x s t ∧
       oblX0 x 4 < vmC x / vmB x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) +
          vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (oblX0 x 4 - 1))

-- from h_j0asm_II_1.lean
variable {x : Fin 7 → ℝ³}

theorem j0asm_II (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hc5 : 0 < oblX6 x 5)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hD : (s + t - 1) * vmBe x < vmAl x) (hs1 : 1 < s) :
    Gen.LexAny F ∨ J0AsmRestII x s t := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hR : ⟪x 0 - x 4, x 3 - x 4⟫ = 0 := hRA.2.2
  have hm : 0 < s + t - 1 := by linarith
  by_cases ht1 : t ≤ 1
  · exact Or.inl (a132_EAm F hRA hd hs ht0 hst h4 h5 ht1 (Or.inr hs1))
  push_neg at ht1
  by_cases htb1 : t * vmBe x < 1
  · exact Or.inl (a131_EB F hRA hd hs ht0 hst h4 h5
      (j0asm_cor hd hs1 ht0 h4 h5 (lac_c4pos F) hc5 hB1) hs1 (Or.inr htb1))
  push_neg at htb1
  have hal0 : 0 < vmAl x := vm_alpha_pos F hc hR hd
  have hga : 0 < vmGa x := vm_gamma_pos F hc hR hd
  have hbe : 0 < vmBe x := j0la_beta_pos F hc hR hd
  have hal : s + t - 1 < t * vmAl x := j0asm_tal ht0 hst hD htb1
  by_cases hB3 : 1 < vmBe x ∧ 1 ≤ oblX2 x 3
  · exact Or.inl (a133_D23m F hRA hd hs ht0 hst hs1 ht1 hB3.1 hal hB3.2)
  have hpk : vmBe x ≤ 1 ∨ oblX2 x 3 < 1 := by
    rcases not_and_or.1 hB3 with h | h
    · exact Or.inl (not_lt.1 h)
    · exact Or.inr (not_le.1 h)
  by_cases hbg : vmBe x + vmGa x ≤ 1
  · exact Or.inl (a131_EA F hRA hd hs ht0 hst h4 h5 (Or.inr ⟨ht1, hbg⟩))
  push_neg at hbg
  by_cases hx7 : vmC x * (vmBe x + vmGa x - 1) < vmAl x * vmA x
  · exact Or.inl (a131_LAC F hRA hd hs ht0 hst h4 h5 hs1.le hx7
      (j0asm_band F hRA hd hs ht0 hst) (fun _ _ => j0asm_mid ht0 hst hD htb1 hga))
  push_neg at hx7
  have hn2 : a131nC2 x s ≤ 0 := by
    rw [j0asm_nC2_id]
    linarith
  by_cases hfb : (vmC x / vmB x * (s + t - 1) * vmGa x <
          vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (t - 1) * vmGa x - a131nC6 x s t ∧
       oblX0 x 4 < vmC x / vmB x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) +
          vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (oblX0 x 4 - 1))
  · exact Or.inl (a132_VN7A F hRA hd hs ht0 hst h4 h5 hs1.le hbg hal0 hn2 hx7 hfb.1 hfb.2)
  · exact Or.inr ⟨ht1, htb1, hpk, hbg, hx7, hfb⟩

end Minimality.T24.OSpec
