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

/-!
# Type24OffOB1J0AsmId

J0 assembly identities (regime II case tree): n_C2 = 1 - t beta_2 - Delta_2, t alpha_2 - m identity, LAC hmid, the band identity (E_neg, band: LAC's hband vacuous on the J0 RA locus), E_B's hcor on s > 1 (RISK-OFFOB1-1201 J0 ASSEMBLY BY REGIME). (workflow lean-tiered: haiku 6/6; Haiku proved j0asm_nC2_id, j0asm_tal, j0asm_mid, j0asm_E_neg, j0asm_band, j0asm_cor).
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

-- from h_j0asm_nC2_id_1.lean
theorem j0asm_nC2_id (s t : ℝ) :
    a131nC2 x s = 1 - t * vmBe x - (vmAl x - (s + t - 1) * vmBe x) := by
  unfold a131nC2
  ring

-- from h_j0asm_tal_1.lean
theorem j0asm_tal {s t : ℝ} (ht0 : 0 < t) (hst : 1 < s + t)
    (hD : (s + t - 1) * vmBe x < vmAl x) (htb : 1 ≤ t * vmBe x) : s + t - 1 < t * vmAl x := by
  have h1 : 0 < t * (vmAl x - (s + t - 1) * vmBe x) := mul_pos ht0 (sub_pos.2 hD)
  have h2 : 0 ≤ (s + t - 1) * (t * vmBe x - 1) := mul_nonneg (by linarith) (by linarith)
  nlinarith [h1, h2]

-- from h_j0asm_mid_1.lean
theorem j0asm_mid {s t : ℝ} (ht0 : 0 < t) (hst : 1 < s + t)
    (hD : (s + t - 1) * vmBe x < vmAl x) (htb : 1 ≤ t * vmBe x) (hga : 0 < vmGa x) :
    s + t - 1 ≤ t * (vmAl x + vmGa x) := by
  have hm : 0 < s + t - 1 := by linarith
  have hsub : 0 < vmAl x - (s + t - 1) * vmBe x := by linarith
  have h1 : 0 < t * (vmAl x - (s + t - 1) * vmBe x) := mul_pos ht0 hsub
  have h2 : 0 ≤ (s + t - 1) * (t * vmBe x - 1) := mul_nonneg hm.le (by linarith)
  have h3 : 0 < t * vmGa x := mul_pos ht0 hga
  nlinarith [h1, h2, h3]

-- from h_j0asm_E_neg_1.lean
theorem j0asm_E_neg (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t) :
    (1 - oblX6 x 4) * vmGa x + a131nC2 x s * oblX6 x 4 < 0 := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  have hb : 0 < vmBe x := j0la_beta_pos F hc h3 hd
  have hw : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have hq : F.f 0 (x 5) < 0 := F.neg 0 5 (by decide)
  have hc4 : F.f 0 (x 4) = oblX6 x 4 * F.f 0 (x 6) := lac_g0 F
  have hF0 : F.f 0 (x 0) = 0 := F.zero 0 0 (by decide)
  have z2 : F.f 0 (x 2) = 0 := F.zero 0 2 (by decide)
  have e : F.f 0 (x 2) - F.f 0 (x 4) = vmAl x * (F.f 0 (x 0) - F.f 0 (x 4))
      + vmBe x * (F.f 0 (x 3) - F.f 0 (x 4)) + vmGa x * (F.f 0 (x 6) - F.f 0 (x 4)) :=
    vm_expand F hc h3 hd 0 2
  have hp : F.f 0 (x 3) - F.f 0 (x 0) = s * (F.f 0 (x 4) - F.f 0 (x 0))
      + t * (F.f 0 (x 5) - F.f 0 (x 0)) := by
    have h := congrArg (fun w => ⟪F.N 0, w⟫) hd
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h
    linarith [h]
  rw [hF0] at e hp
  rw [z2] at e
  have key : ((1 - oblX6 x 4) * vmGa x + a131nC2 x s * oblX6 x 4) * F.f 0 (x 6)
      = vmBe x * t * (-F.f 0 (x 5)) := by
    unfold a131nC2
    linear_combination (vmGa x - (1 - vmAl x + (s - 1) * vmBe x)) * hc4 + (-1 : ℝ) * e
      + (-vmBe x) * hp
  have hK : 0 < ((1 - oblX6 x 4) * vmGa x + a131nC2 x s * oblX6 x 4) * F.f 0 (x 6) := by
    rw [key]; exact mul_pos (mul_pos hb ht0) (neg_pos.2 hq)
  nlinarith

-- from h_j0asm_band_2.lean
theorem j0asm_band_E_neg (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) :
    (1 - oblX6 x 4) * vmGa x + a131nC2 x s * oblX6 x 4 < 0 := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  have hb : 0 < vmBe x := j0la_beta_pos F hc h3 hd
  have hw : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have hq : F.f 0 (x 5) < 0 := F.neg 0 5 (by decide)
  have hc4 : F.f 0 (x 4) = oblX6 x 4 * F.f 0 (x 6) := lac_g0 F
  have hF0 : F.f 0 (x 0) = 0 := F.zero 0 0 (by decide)
  have z2 : F.f 0 (x 2) = 0 := F.zero 0 2 (by decide)
  have e : F.f 0 (x 2) - F.f 0 (x 4) = vmAl x * (F.f 0 (x 0) - F.f 0 (x 4))
      + vmBe x * (F.f 0 (x 3) - F.f 0 (x 4)) + vmGa x * (F.f 0 (x 6) - F.f 0 (x 4)) :=
    vm_expand F hc h3 hd 0 2
  have hp : F.f 0 (x 3) - F.f 0 (x 0) = s * (F.f 0 (x 4) - F.f 0 (x 0))
      + t * (F.f 0 (x 5) - F.f 0 (x 0)) := by
    have h := congrArg (fun w => ⟪F.N 0, w⟫) hd
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h
    linarith [h]
  rw [hF0] at e hp
  rw [z2] at e
  have key : ((1 - oblX6 x 4) * vmGa x + a131nC2 x s * oblX6 x 4) * F.f 0 (x 6)
      = vmBe x * t * (-F.f 0 (x 5)) := by
    unfold a131nC2
    linear_combination (vmGa x - (1 - vmAl x + (s - 1) * vmBe x)) * hc4 + (-1 : ℝ) * e
      + (-vmBe x) * hp
  have hK : 0 < ((1 - oblX6 x 4) * vmGa x + a131nC2 x s * oblX6 x 4) * F.f 0 (x 6) := by
    rw [key]; exact mul_pos (mul_pos hb ht0) (neg_pos.2 hq)
  nlinarith

/-- The band conclusion from the sign identity `E < 0`. -/
theorem j0asm_band_of_E (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hE : (1 - oblX6 x 4) * vmGa x + a131nC2 x s * oblX6 x 4 < 0) :
    ¬ (a131nC2 x s < 0 ∧ 0 < oblX6 x 4 ∧ oblX6 x 4 < 1 ∧ -a131nC2 x s * vmA x ≤ vmGa x * vmC x ∧
      oblX6 x 4 * vmC x ≤ (1 - oblX6 x 4) * vmA x) := by
  rintro ⟨_, hc4, _, h1, h2⟩
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have hg : 0 < vmGa x := vm_gamma_pos F ⟨hRA.1, hRA.2.1⟩ hRA.2.2 hd
  have k1 := mul_le_mul_of_nonneg_left h1 hc4.le
  have k2 := mul_le_mul_of_nonneg_left h2 hg.le
  have hAE := mul_neg_of_pos_of_neg hA hE
  nlinarith [k1, k2, hAE]

theorem j0asm_band (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t) :
    ¬ (a131nC2 x s < 0 ∧ 0 < oblX6 x 4 ∧ oblX6 x 4 < 1 ∧ -a131nC2 x s * vmA x ≤ vmGa x * vmC x ∧
      oblX6 x 4 * vmC x ≤ (1 - oblX6 x 4) * vmA x) :=
  j0asm_band_of_E F hRA hd (j0asm_band_E_neg F hRA hd ht0)

-- from h_j0asm_cor_1.lean
theorem j0asm_cor {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : 1 < s) (ht0 : 0 < t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hc4 : 0 < oblX6 x 4) (hc5 : 0 < oblX6 x 5)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5 := by
  by_contra hcon
  push_neg at hcon
  have h5e : oblX0 x 5 = 1 := le_antisymm hcon.2 h5
  exact a132_wall_a5 hd h5e hs1.le ht0 h4 hc4 hc5 hB1

end Minimality.T24.OSpec
