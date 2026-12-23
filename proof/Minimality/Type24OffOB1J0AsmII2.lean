module

public import MathlibSubset
public import Minimality.Type24OffOB1J0AsmII
public import Minimality.Type24OffOB1J0LetF

/-!
# Type24OffOB1J0AsmII2

J0 regime II residue J0AsmRestII reduced by the A134 letters (W^-, D23^- a/b, V_BC^- off ok6, D20 widened, D35p) to J0AsmRestII2 (RISK-OFFOB1-1201 A134 PART 3 CHECK: 1244 of 359952 exact residue faces left, 276 by no landed letter).  j0asm_restII carries hB1 as j0asm_II does (the D35 branch needs 1 < a4 or 1 < a5, from j0asm_cor; the corner a4 = a5 = 1 is not excluded otherwise); j0asm_restII_cor takes that fact directly.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

/-! A134 PART 3 CHECK (2026-12-02, scratch spec; nopert229/notes/RISK-OFFOB1-1201.md, last section).
Frame `J64RA64w`: e_A = x0 - x4, e_B = x3 - x4, e_C = x6 - x4 orthogonal; A, B, C = vmA, vmB, vmC; (alpha, beta, gamma) = (vmAl, vmBe, vmGa);
m = s + t - 1; x = C/A; x2 = -nC2/gamma, x6 = -nC6/((t-1) gamma), x7 = alpha/(beta + gamma - 1).  Depths of the D20 / D23 views are `<x v, w>` (w = x2 - x0, x2 - x3).
Group 1 (identities): j0r2_x6x7, j0r2_x7x2, j0r2_x7gt2_le1, j0r2_W_empty_le1, j0r2_nC6neg.  Group 2 (letters): a134_Wm, a134_D23m_a, a134_D23m_b, a134_VBCm_nok6, a134_D20w
(a132_D35p_w and a131_VBCm_4rim are landed).  Group 3: regions, J0AsmRestII2, j0asm_restII (imports 1, 2). -/

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- The A134 regions (negated in the smaller residue). -/
def RegWm (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  -a131nC2 x s * vmA x < vmGa x * vmC x ∧ vmC x * ((t - 1) * vmGa x) < -a131nC6 x s t * vmA x
def RegD23a (x : Fin 7 → ℝ³) : Prop :=
  vmBe x < 1 ∧ 1 ≤ oblX2 x 3 ∧
    (⟪x 0, x 2 - x 3⟫ < ⟪x 5, x 2 - x 3⟫ ∨ ⟪x 2, x 2 - x 3⟫ < ⟪x 5, x 2 - x 3⟫) ∧
    (⟪x 5, x 2 - x 3⟫ < ⟪x 2, x 2 - x 3⟫ ∨ ⟪x 6, x 2 - x 3⟫ < ⟪x 2, x 2 - x 3⟫)
def RegD23b (x : Fin 7 → ℝ³) : Prop :=
  1 < vmBe x ∧ oblX2 x 3 < 1 ∧ (⟪x 1, x 2 - x 3⟫ < ⟪x 0, x 2 - x 3⟫ ∨ ⟪x 1, x 2 - x 3⟫ < ⟪x 6, x 2 - x 3⟫)
def RegVBC (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  ¬ (vmC x / vmB x * (s + t - 1) * vmGa x <
      vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (t - 1) * vmGa x - a131nC6 x s t) ∧
  (oblX6 x 4 - 1) * vmB x < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) ∧
  oblX2 x 4 * vmB x < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) ∧
  oblX0 x 4 * vmB x < vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1))
def RegD20 (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  (⟪x 1, x 2 - x 0⟫ < ⟪x 0, x 2 - x 0⟫ ∨ ⟪x 1, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫) ∧
  ((s + t - 1) * (vmAl x - 1) * vmA x < (t - 1) * vmBe x * vmB x ∨ vmC x * vmGa x < vmBe x * vmB x)
def RegD35 (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  (s + t - 1) * vmAl x * vmA x < (t - 1) * vmBe x * vmB x

/-- The smaller residue: `J0AsmRestII` minus the six A134 regions.  Nonempty: the leftover stratum is `beta < 1, b3 >= 1, x >= x6, y not > (y1, y5), z <= m alpha/((t-1) beta)`
(plus the unsampled `beta = 1` tie of D23^-). -/
def J0AsmRestII2 (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  J0AsmRestII x s t ∧ ¬ RegWm x s t ∧ ¬ RegD23a x ∧ ¬ RegD23b x ∧ ¬ RegVBC x s t ∧ ¬ RegD20 x s t ∧ ¬ RegD35 x s t





private theorem j0asm_restII_nC6neg {s t : ℝ} (ht1 : 1 < t) (hD : (s + t - 1) * vmBe x < vmAl x)
    (htb : 1 ≤ t * vmBe x) (hst : 1 < s + t) : a131nC6 x s t < 0 := by
  unfold a131nC6
  have hm : 0 ≤ s + t - 1 := by linarith
  have h1 : 0 < (t - 1) * (vmAl x - (s + t - 1) * vmBe x) :=
    mul_pos (by linarith) (sub_pos.2 hD)
  have h2 : 0 ≤ (s + t - 1) * (t * vmBe x - 1) := mul_nonneg hm (by linarith)
  nlinarith [h1, h2]

/-- `j0asm_restII` with the D35 letter's corner fact `hcor : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5` in place of `hB1`
(`hc5` is not needed here: it enters only through `j0asm_cor`). -/
private theorem j0asm_restII_cor (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hD : (s + t - 1) * vmBe x < vmAl x) (hs1 : 1 < s) (hR : J0AsmRestII x s t)
    (hcor : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5) :
    Gen.LexAny F ∨ J0AsmRestII2 x s t := by
  have hR0 : J0AsmRestII x s t := hR
  unfold J0AsmRestII at hR
  obtain ⟨ht1, htb, hpk, hbg, hx7, hnot⟩ := hR
  by_cases hWm : RegWm x s t
  · exact Or.inl (a134_Wm F hRA hd ht0 h4 hs1 ht1 hD htb hbg hx7 hWm.1 hWm.2)
  by_cases hA : RegD23a x
  · exact Or.inl (a134_D23m_a F hRA hd ht0 hst hs1 ht1 hD htb hA.1 hA.2.1 hA.2.2.1 hA.2.2.2)
  by_cases hB : RegD23b x
  · exact Or.inl (a134_D23m_b F hRA hd ht0 hs1 ht1 hD htb hB.1 hB.2.1 hB.2.2)
  by_cases hV : RegVBC x s t
  · have hn2 : a131nC2 x s ≤ 0 := by
      rw [j0asm_nC2_id (x := x) s t]
      linarith [hD, htb]
    exact Or.inl (a134_VBCm_nok6 F hRA hd ht0 hst hs1 ht1 hn2 htb hD hx7
      hV.2.1 hV.2.2.1 hV.2.2.2 hV.1)
  by_cases hD20 : RegD20 x s t
  · exact Or.inl (a134_D20w F hRA hd ht0 hs1 hD htb hD20.1 hD20.2)
  by_cases hD35 : RegD35 x s t
  · exact Or.inl (a132_D35p_w F hRA hd hs ht0 h4 h5 hcor ht1
      (j0asm_restII_nC6neg ht1 hD htb hst) hD35)
  exact Or.inr ⟨hR0, hWm, hA, hB, hV, hD20, hD35⟩

/-- `j0asm_restII`: the regime II residue by the A134 letters, with `hB1` (the B1 sign, as in `j0asm_II`); `hcor` then follows from `j0asm_cor`. -/
theorem j0asm_restII (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hc5 : 0 < oblX6 x 5)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hD : (s + t - 1) * vmBe x < vmAl x) (hs1 : 1 < s) (hR : J0AsmRestII x s t) :
    Gen.LexAny F ∨ J0AsmRestII2 x s t :=
  j0asm_restII_cor F hRA hd hs ht0 hst h4 h5 hD hs1 hR
    (j0asm_cor hd hs1 ht0 h4 h5 (lac_c4pos F) hc5 hB1)

end Minimality.T24.OSpec
