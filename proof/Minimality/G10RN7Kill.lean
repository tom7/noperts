module

public import Minimality.G10RN7
public import Minimality.G13Corner8

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G10RN7Kill: shrinking `G10RN7Rem2` (Carbon A407)

On `RN7`: `h012 5 > 1`, so `V025 = r • V025v`, `r < 0`; `N7.V025 <= 0`, which kills the six `LC025Fail`
patterns with `0 < N7.V025`; `N1, N5 > 0` at `V025` are automatic; pattern `#11` splits in two branches and
the second dies when `Yf x 4 2 <= Yf x 3 2`.  `G10RN7Rem3` keeps `LC025Tie`, `#9`, `#11A`, `#11B`, `#14`.
-/

namespace Minimality.G10RN7Kill

open scoped RealInnerProductSpace
open Filter Topology
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.T24.Z0 Minimality.T24.ChamberAssembly
  Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain Minimality.MuReciprocal
  Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
  Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails6 Minimality.ChainTails13
  Minimality.ViewA Minimality.G13ViewA Minimality.G13ViewA2 Minimality.G13Carbon Minimality.W7Circle
  Minimality.G13Generic Minimality.G13Kill Minimality.G13Assembly2 Minimality.G13Tie Minimality.G13Q
  Minimality.RimCell Minimality.Circle012Lex Minimality.RimBridge24 Minimality.RimBridge Minimality.ViewP
  Minimality.EdgeOrient24 Minimality.G13TieProof Minimality.G13TieCProof Minimality.G13NoAlt
  Minimality.G13CornerProof Minimality.G13FinalProof Minimality.HeadAltitude Minimality.T24.ResidueRows
  Minimality.BoxV012Proof Minimality.G13Corner3Proof Minimality.G10DUWire Minimality.G10Core3
  Minimality.G10Core5 Minimality.G13Corner4Proof Minimality.G13Corner5Proof Minimality.G12Letter Minimality.G13Corner7Proof
  Minimality.MirrorSym Minimality.G10Corner Minimality.G10T246 Minimality.G13Corner8Proof Minimality.G10RN7


variable {x : Fin 7 → ℝ³}

theorem hh5_of_rn7 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : RN7 x F) : 1 < h012 x 5 := by
  have hch := chamber24_of_hole hCR
  have B := base_of_ob1 F hCR.1
  obtain ⟨_, _, _, _, _, _, _, hh3, _⟩ := hRN
  rcases l2_strict F B.hMpos.ne' hch (fr_of_chamber hch) with h | h
  · rw [B.hh2] at h; exact h
  · linarith

/-- `V025 = r W`, `r < 0`, `W = V025v`, on `RN7`. -/
theorem v025_r (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : RN7 x F) : ∃ r : ℝ, r < 0 ∧ V025 x = r • V025v x F :=
  v025_eq_neg_smul F hCR (hh5_of_rn7 F hCR hRN)

theorem den025_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) :
    0 < Den025 x := by
  have H : Minimality.T24.ResidueRows.Facts (Yf x) s t :=
    Minimality.T24.ResidueRows.facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  exact (v025_fixed_02 F hCR.1 H).2.2

/-- `h025 i < h025 j` iff `0 < <x i - x j, W>`. -/
theorem h025_lt_iff (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : RN7 x F) (i j : Fin 7) (h : h025 x i < h025 x j) : 0 < ⟪x i - x j, V025v x F⟫ := by
  obtain ⟨r, hr, hV⟩ := v025_r F hCR hRN
  have hD := den025_pos F hCR
  have hsub : h025 x i - h025 x j = ⟪x i - x j, V025 x⟫ / Den025 x := by
    unfold h025
    rw [← sub_div, ← inner_sub_left]
    congr 2; abel
  have h1 : ⟪x i - x j, V025 x⟫ / Den025 x < 0 := by rw [← hsub]; linarith
  have h2 : ⟪x i - x j, V025 x⟫ < 0 := by
    by_contra hge; push Not at hge
    exact absurd h1 (not_lt.2 (div_nonneg hge hD.le))
  rw [hV, real_inner_smul_right] at h2
  by_contra hw; push Not at hw
  nlinarith

theorem n7_V025_nonpos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : RN7 x F) : ⟪F.N 7, V025 x⟫ ≤ 0 := by
  obtain ⟨r, hr, hV⟩ := v025_r F hCR hRN
  have hch := chamber24_of_hole hCR
  have hτ := tau025_pos F hch hCR.1 (hh5_of_rn7 F hCR hRN)
  have hW : ⟪F.N 7, V025v x F⟫ ≥ 0 := by
    rw [n7_W F hRN.2.1]; exact mul_nonneg hτ.le hRN.2.2.1
  rw [hV, real_inner_smul_right]; nlinarith

theorem n5_V025_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : RN7 x F) : 0 < ⟪F.N 5, V025 x⟫ := by
  obtain ⟨r, hr, hV⟩ := v025_r F hCR hRN
  have hW := n5_W F (chamber24_of_hole hCR) hCR.1 (hh5_of_rn7 F hCR hRN)
  rw [hV, real_inner_smul_right]; nlinarith

theorem n1_V025_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : BoxR1a x F) : 0 < ⟪F.N 1, V025 x⟫ := by
  have hO := hCR.1
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have H := Minimality.T24.ResidueRows.facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1
    hCR.2.2.2.2.2.2.1
  exact g9_016_up F hO hO' H.p52 hR.1.1

/-- `<x4 - x3, W> < 0` when `c <= w3`. -/
theorem w43_neg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : RN7 x F) (hc : Yf x 4 2 ≤ Yf x 3 2) : ⟪x 4 - x 3, V025v x F⟫ < 0 := by
  have hO := hCR.1
  have B := base_of_ob1 F hO
  have hch := chamber24_of_hole hCR
  have hτ := tau025_pos F hch hO (hh5_of_rn7 F hCR hRN)
  obtain ⟨_, _, _, _, _, _, _, hh3, hh4⟩ := hRN
  rw [diff_W F hO 3 4]
  have h1 : M22_012 x * (h012 x 4 - h012 x 3) < 0 :=
    mul_neg_of_pos_of_neg B.hMpos (by linarith)
  have h2 : (Yf x 4 2 - Yf x 3 2) * (-F.f 0 (x 6)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) B.hK0.le
  nlinarith [mul_nonneg hτ.le (neg_nonneg.2 h2)]

/-! ### Surviving patterns -/

def P9 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 3, V025 x⟫ ∧ 0 < ⟪F.N 4, V025 x⟫ ∧ ⟪F.N 6, V025 x⟫ < 0 ∧ ⟪F.N 7, V025 x⟫ < 0 ∧
    0 < ⟪F.N 8, V025 x⟫ ∧ AltQuad025 (h025 x 2) (h025 x 6) (h025 x 3) (h025 x 5)

def P11A (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 3, V025 x⟫ < 0 ∧ 0 < ⟪F.N 4, V025 x⟫ ∧ ⟪F.N 6, V025 x⟫ < 0 ∧ ⟪F.N 7, V025 x⟫ < 0 ∧
    0 < ⟪F.N 8, V025 x⟫ ∧
    (h025 x 2 < h025 x 6 ∧ h025 x 3 < h025 x 6 ∧ h025 x 3 < h025 x 4 ∧ h025 x 2 < h025 x 4)

def P11B (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 3, V025 x⟫ < 0 ∧ 0 < ⟪F.N 4, V025 x⟫ ∧ ⟪F.N 6, V025 x⟫ < 0 ∧ ⟪F.N 7, V025 x⟫ < 0 ∧
    0 < ⟪F.N 8, V025 x⟫ ∧
    (h025 x 6 < h025 x 2 ∧ h025 x 6 < h025 x 3 ∧ h025 x 4 < h025 x 3 ∧ h025 x 4 < h025 x 2) ∧
    Yf x 3 2 < Yf x 4 2

def P14 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 3, V025 x⟫ ∧ 0 < ⟪F.N 4, V025 x⟫ ∧ ⟪F.N 6, V025 x⟫ < 0 ∧ ⟪F.N 7, V025 x⟫ < 0 ∧
    ⟪F.N 8, V025 x⟫ < 0 ∧
    (AltQuad025 (h025 x 2) (h025 x 6) (h025 x 4) (h025 x 5) ∨
     AltQuad025 (h025 x 2) (h025 x 4) (h025 x 3) (h025 x 5) ∨
     AltQuad025 (h025 x 2) (h025 x 6) (h025 x 3) (h025 x 5) ∨
     AltQuad025 (h025 x 6) (h025 x 4) (h025 x 3) (h025 x 5) ∨
     AltQuad025 (h025 x 2) (h025 x 6) (h025 x 4) (h025 x 3))

/-- The surviving alternatives of `¬ LetterOK` on `RN7`. -/
def Surv (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  LC025Tie x F ∨ P9 x F ∨ P11A x F ∨ P11B x F ∨ P14 x F

theorem surv_of_not_letterOK (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : BoxR1a x F) (hRN : RN7 x F) (h : ¬ LetterOK x F) : Surv x F := by
  have hN7 := n7_V025_nonpos F hCR hRN
  by_contra hS
  simp only [Surv, not_or] at hS
  apply h
  refine ⟨n1_V025_pos F hCR hR, n5_V025_pos F hCR hRN, hS.1, ?_⟩
  intro hf
  unfold LC025Fail at hf
  simp only at hf
  rcases hf with hf | hf | hf | hf | hf | hf | hf | hf | hf
  · exact absurd hf.2.2.2.1 (not_lt.2 hN7)
  · exact hS.2.1 hf
  · exact absurd hf.2.2.2.1 (not_lt.2 hN7)
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hf
    rcases a6 with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
    · exact hS.2.2.1 ⟨a1, a2, a3, a4, a5, b1, b2, b3, b4⟩
    · by_cases hc : Yf x 3 2 < Yf x 4 2
      · exact hS.2.2.2.1 ⟨a1, a2, a3, a4, a5, ⟨b1, b2, b3, b4⟩, hc⟩
      · have h1 := w43_neg F hCR hRN (not_lt.1 hc)
        have h2 := h025_lt_iff F hCR hRN 4 3 b3
        linarith
  · exact absurd hf.2.2.2.1 (not_lt.2 hN7)
  · exact absurd hf.2.2.2.1 (not_lt.2 hN7)
  · exact hS.2.2.2.2 hf
  · exact absurd hf.2.2.2.1 (not_lt.2 hN7)
  · exact absurd hf.2.2.2.1 (not_lt.2 hN7)

/-- **`G10RN7Rem3`**: `G10RN7Rem2` with `¬ LetterOK x F` replaced by `Surv x F`. -/
def G10RN7Rem3 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    BoxL1a x F → BoxR1a x F → RN7 x F → 1 < Yf x 3 2 → Yf x 4 0 ≤ 1 →
    Surv x F → ¬ LetterOK (x ∘ pi24) (sym24 F) →
    ¬ WCond x F → ¬ ACond x F → ¬ MCond x → IsRupert (univ.image x)

theorem g10RN7Rem2_of_rem3 (h : G10RN7Rem3) : G10RN7Rem2 := by
  intro x F s t hCR hL hR hN hr ha h1 h2 w a m
  exact h x F s t hCR hL hR hN hr ha (surv_of_not_letterOK F hCR hR hN h1) h2 w a m

end Minimality.G10RN7Kill
