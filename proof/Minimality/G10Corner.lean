module

public import Minimality.G10Core5
public import Minimality.G13Corner3

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G10Corner: Carbon A376 sec. 2 (hand), formalized: the `G10DUN7Corner` reduction.

On `BoxL1a`, `¬ K7` is `N7.V012 = 0 ∧ 0 ≤ ⟨N7, -N0⟩` (`corner_n7zero`).  Everything outside two residues closes:
`RN7` (G13Corner3, the A376 residue (N7-A)) and `N7B` (the A376 residue (N7-B)).
-/

namespace Minimality.G10Corner

open scoped RealInnerProductSpace
open Filter Topology
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.T24.Z0 Minimality.T24.ChamberAssembly
  Minimality.FootView126 Minimality.FootView025 Minimality.MuReciprocal
  Minimality.ChainAssembly Minimality.ChainTails2
  Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails13
  Minimality.ViewA Minimality.G13ViewA Minimality.G13ViewA2 Minimality.G13Carbon Minimality.W7Circle
  Minimality.G13Generic Minimality.G13Kill Minimality.G13Assembly2 Minimality.G13Tie Minimality.G13Q
  Minimality.RimCell Minimality.Circle012Lex Minimality.RimBridge24 Minimality.RimBridge Minimality.ViewP
  Minimality.EdgeOrient24 Minimality.G13TieProof Minimality.G13TieCProof Minimality.G13NoAlt
  Minimality.G13CornerProof Minimality.G13FinalProof Minimality.HeadAltitude Minimality.T24.ResidueRows
  Minimality.BoxV012Proof Minimality.G13Corner3Proof Minimality.G10DUWire Minimality.G10Core3
  Minimality.G10Core5

variable {x : Fin 7 → ℝ³}

/-! ### 1. Generalized flipped-view closers (`BoxL2` patterns with `N7` lex-positive at `v1p τ` only) -/

private theorem n7p_pp (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    {τ : ℝ} (hτ : 0 < τ)
    (hN7 : LexPos3 ⟪F.N 7, V012 x⟫ ⟪F.N 7, v1p F τ⟫ ⟪F.N 7, v2p F τ⟫)
    (hN4 : ⟪F.N 4, V012 x⟫ < 0)
    (h3 : LPv (V012 x) (v1p F τ) (v2p F τ) (F.N 3)) (h8 : LPv (V012 x) (v1p F τ) (v2p F τ) (F.N 8)) :
    IsRupert (univ.image x) := by
  obtain ⟨hO, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hd := kit_det_p F B hτ
  set zz : Fin 7 → Lex (ℝ × Lex (ℝ × ℝ)) := fun i => zl (V012 x) (v1p F τ) (v2p F τ) (x i) with hzz
  have hzinj : ∀ i j : Fin 7, zz i = zz j → i = j := fun i j h => hinj (zl_inj' hd h)
  have o20 : zz 2 < zz 0 := kit_o20p F B τ
  have o62 : zz 6 < zz 2 := zl_lt_of_h B.hMpos _ _ (by rw [B.hh6, B.hh2]; linarith [B.hmu])
  refine v012_rim0264 F _ _ _ B.hVne (kit_N0_p F B hτ) (Or.inl (neg_pos.2 (n5_neg F hO)))
    (Or.inl (neg_pos.2 hN4)) (Or.inl B.hf2) hN7 h8 h3 ?_
  exact uniP1 (fun i : ZMod 4 => zz ((![0, 2, 6, 4] : ZMod 4 → Fin 7) i))
    (inj_rim (by decide : Function.Injective (![0, 2, 6, 4] : ZMod 4 → Fin 7)) zz hzinj) o20 o62

private theorem n7p_nn (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    {τ : ℝ} (hτ : 0 < τ)
    (hN7 : LexPos3 ⟪F.N 7, V012 x⟫ ⟪F.N 7, v1p F τ⟫ ⟪F.N 7, v2p F τ⟫)
    (hN6 : 0 < ⟪F.N 6, V012 x⟫)
    (h3 : LPv (V012 x) (v1p F τ) (v2p F τ) (-F.N 3)) (h8 : LPv (V012 x) (v1p F τ) (v2p F τ) (-F.N 8)) :
    IsRupert (univ.image x) := by
  have hch := chamber24_of_hole hCR
  obtain ⟨hO, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hMne := B.hMpos.ne'
  have hfr := fr_of_chamber hch
  have hL2 := l2_strict F hMne hch hfr
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hd := kit_det_p F B hτ
  set zz : Fin 7 → Lex (ℝ × Lex (ℝ × ℝ)) := fun i => zl (V012 x) (v1p F τ) (v2p F τ) (x i) with hzz
  have hzinj : ∀ i j : Fin 7, zz i = zz j → i = j := fun i j h => hinj (zl_inj' hd h)
  have o20 : zz 2 < zz 0 := kit_o20p F B τ
  have o62 : zz 6 < zz 2 := zl_lt_of_h B.hMpos _ _ (by rw [B.hh6, B.hh2]; linarith [B.hmu])
  have hL : zz 0 < zz 5 ∨ zz 3 < zz 5 := by
    rcases hL2 with h | h
    · rw [B.hh2] at h
      exact Or.inl (zl_lt_of_h B.hMpos _ _ (by rw [B.hh0]; exact h))
    · exact Or.inr (zl_lt_of_h B.hMpos _ _ h)
  refine v012_rim02635 F _ _ _ B.hVne (kit_N0_p F B hτ) (Or.inl (neg_pos.2 (n5_neg F hO)))
    (lneg_of_LPv h8) (lneg_of_LPv h3) (Or.inl B.hf2) hN7 (Or.inl hN6) ?_
  exact uniP2 (fun i : ZMod 5 => zz ((![0, 2, 6, 3, 5] : ZMod 5 → Fin 7) i))
    (inj_rim (by decide : Function.Injective (![0, 2, 6, 3, 5] : ZMod 5 → Fin 7)) zz hzinj) o20 o62 hL

private theorem n7p_pn (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) {τ : ℝ} (hτ : 0 < τ)
    (hN7 : LexPos3 ⟪F.N 7, V012 x⟫ ⟪F.N 7, v1p F τ⟫ ⟪F.N 7, v2p F τ⟫)
    (hN4 : ⟪F.N 4, V012 x⟫ < 0)
    (hτ0 : 0 < ⟪x 4 - x 0, v1p F τ⟫)
    (h3 : LPv (V012 x) (v1p F τ) (v2p F τ) (F.N 3)) (h8 : LPv (V012 x) (v1p F τ) (v2p F τ) (-F.N 8)) :
    h012 x 4 < 1 ∧ h012 x 4 ≤ h012 x 3 ∧ h012 x 6 ≤ h012 x 3 := by
  obtain ⟨hO, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hd := kit_det_p F B hτ
  set zz : Fin 7 → Lex (ℝ × Lex (ℝ × ℝ)) := fun i => zl (V012 x) (v1p F τ) (v2p F τ) (x i) with hzz
  have hzinj : ∀ i j : Fin 7, zz i = zz j → i = j := fun i j h => hinj (zl_inj' hd h)
  have o20 : zz 2 < zz 0 := kit_o20p F B τ
  have o62 : zz 6 < zz 2 := zl_lt_of_h B.hMpos _ _ (by rw [B.hh6, B.hh2]; linarith [B.hmu])
  have hk : zz 4 < zz 0 ∧ zz 4 < zz 3 ∧ zz 6 < zz 3 := by
    by_contra hnot
    exact hR (v012_rim02634 F _ _ _ B.hVne (kit_N0_p F B hτ) (Or.inl (neg_pos.2 (n5_neg F hO)))
      (lneg_of_LPv h8) (Or.inl (neg_pos.2 hN4)) (Or.inl B.hf2) hN7 h3
      (uniP3 (fun i : ZMod 5 => zz ((![0, 2, 6, 3, 4] : ZMod 5 → Fin 7) i))
        (inj_rim (by decide : Function.Injective (![0, 2, 6, 3, 4] : ZMod 5 → Fin 7)) zz hzinj) o20 o62 hnot))
  have h43 := h_le_of_zl B.hMpos _ _ hk.2.1
  have h63 := h_le_of_zl B.hMpos _ _ hk.2.2
  have h40 := h_le_of_zl B.hMpos _ _ hk.1
  rw [B.hh0] at h40
  refine ⟨lt_of_le_of_ne h40 fun e => ?_, h43, h63⟩
  have := zl_lt_of_tie B.hMpos (v1p F τ) (v2p F τ) (i := 0) (j := 4) (by rw [B.hh0, e]) hτ0
  exact lt_asymm this hk.1

private theorem n7p_np (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) {τ : ℝ} (hτ : 0 < τ)
    (hN7 : LexPos3 ⟪F.N 7, V012 x⟫ ⟪F.N 7, v1p F τ⟫ ⟪F.N 7, v2p F τ⟫)
    (hN4 : ⟪F.N 4, V012 x⟫ < 0)
    (hN6 : 0 < ⟪F.N 6, V012 x⟫)
    (hτc : Yf x 4 2 < Yf x 3 2 → 0 < ⟪x 3 - x 4, v1p F τ⟫)
    (h3 : LPv (V012 x) (v1p F τ) (v2p F τ) (-F.N 3)) (h8 : LPv (V012 x) (v1p F τ) (v2p F τ) (F.N 8)) :
    h012 x 3 < 1 ∧ h012 x 3 < h012 x 4 ∧ h012 x 4 < 1 ∧ h012 x 6 ≤ h012 x 4 ∧ Yf x 4 2 < Yf x 3 2 := by
  have hch := chamber24_of_hole hCR
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hMne := B.hMpos.ne'
  have hfr := fr_of_chamber hch
  have hL2 := l2_strict F hMne hch hfr
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hd := kit_det_p F B hτ
  set zz : Fin 7 → Lex (ℝ × Lex (ℝ × ℝ)) := fun i => zl (V012 x) (v1p F τ) (v2p F τ) (x i) with hzz
  have hzinj : ∀ i j : Fin 7, zz i = zz j → i = j := fun i j h => hinj (zl_inj' hd h)
  have o20 : zz 2 < zz 0 := kit_o20p F B τ
  have o62 : zz 6 < zz 2 := zl_lt_of_h B.hMpos _ _ (by rw [B.hh6, B.hh2]; linarith [B.hmu])
  have hL : zz 0 < zz 5 ∨ zz 3 < zz 5 := by
    rcases hL2 with h | h
    · rw [B.hh2] at h
      exact Or.inl (zl_lt_of_h B.hMpos _ _ (by rw [B.hh0]; exact h))
    · exact Or.inr (zl_lt_of_h B.hMpos _ _ h)
  have hk : zz 3 < zz 4 ∧ zz 6 < zz 4 ∧ zz 3 < zz 5 := by
    by_contra hnot
    exact hR (v012_rim026435 F _ _ _ B.hVne (kit_N0_p F B hτ) (Or.inl (neg_pos.2 (n5_neg F hO)))
      (Or.inl (neg_pos.2 hN4)) (lneg_of_LPv h3) (Or.inl B.hf2) hN7 h8 (Or.inl hN6)
      (uniP4 (fun i : ZMod 6 => zz ((![0, 2, 6, 4, 3, 5] : ZMod 6 → Fin 7) i))
        (inj_rim (by decide : Function.Injective (![0, 2, 6, 4, 3, 5] : ZMod 6 → Fin 7)) zz hzinj) o20 o62 hL hnot))
  have h34 := h_le_of_zl B.hMpos _ _ hk.1
  have h64 := h_le_of_zl B.hMpos _ _ hk.2.1
  have h35 := h_le_of_zl B.hMpos _ _ hk.2.2
  have hid := h34_pos F B ht hx3
  have hrel := h_rel F B hx3
  have hc := x6_pos' F 4 (by simp)
  have hr := x6_pos' F 3 (by simp)
  have h31 : h012 x 3 < 1 := by
    by_contra h; push Not at h
    rcases h.lt_or_eq with h | h
    · exact no_valley_h hs ht hch.hst h hrel h34 h35
    · have h41 : 1 ≤ h012 x 4 := by linarith
      rw [← h] at hid
      nlinarith [mul_nonneg hr.le (sub_nonneg.2 h41)]
  have h34s : h012 x 3 < h012 x 4 := by
    refine lt_of_le_of_ne h34 fun e => ?_
    have hrc : Yf x 4 2 < Yf x 3 2 := by
      by_contra hh; push Not at hh
      rw [← e] at hid
      nlinarith [mul_nonneg (sub_nonneg.2 hh) (sub_nonneg.2 h31.le)]
    have := zl_lt_of_tie B.hMpos (v1p F τ) (v2p F τ) (i := 4) (j := 3) e.symm (hτc hrc)
    exact lt_asymm this hk.1
  obtain ⟨h4lt, hcr⟩ := r_gt_c_pure hc hr h31 h34s hid
  exact ⟨h31, h34s, h4lt, h64, hcr⟩

/-- Weak form of `s2_close_flipped` (BoxV012): `h4 ≥ 1` with the tie `h4 = 1` broken by `⟨x4 - x0, v1p τ⟩ > 0`. -/
private theorem s2_close_flipped_weak (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    {τ : ℝ} (hτ : 0 < τ)
    (hN4 : LexPos3 (-⟪F.N 4, V012 x⟫) (-⟪F.N 4, v1p F τ⟫) (-⟪F.N 4, v2p F τ⟫))
    (hN7 : LexPos3 (-⟪F.N 7, V012 x⟫) (-⟪F.N 7, v1p F τ⟫) (-⟪F.N 7, v2p F τ⟫))
    (hN8 : LexPos3 (-⟪F.N 8, V012 x⟫) (-⟪F.N 8, v1p F τ⟫) (-⟪F.N 8, v2p F τ⟫))
    (hN3 : LexPos3 ⟪F.N 3, V012 x⟫ ⟪F.N 3, v1p F τ⟫ ⟪F.N 3, v2p F τ⟫)
    (h3 : 1 < h012 x 3) (h4 : 1 ≤ h012 x 4) (hτ0 : 0 < ⟪x 4 - x 0, v1p F τ⟫) :
    IsRupert (univ.image x) := by
  have hch := chamber24_of_hole hCR
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hd := kit_det_p F B hτ
  have hrel := h_rel F B hx3
  set zz : Fin 7 → Lex (ℝ × Lex (ℝ × ℝ)) := fun i => zl (V012 x) (v1p F τ) (v2p F τ) (x i) with hzz
  have hzinj : ∀ i j : Fin 7, zz i = zz j → i = j := fun i j h => hinj (zl_inj' hd h)
  have o20 : zz 2 < zz 0 := kit_o20p F B τ
  have o04 : zz 0 < zz 4 := by
    rcases h4.lt_or_eq with h | h
    · exact zl_lt_of_h B.hMpos _ _ (by rw [B.hh0]; exact h)
    · exact zl_lt_of_tie B.hMpos _ _ (by rw [B.hh0]; exact h) hτ0
  have fN0 := kit_N0_p F B hτ
  have fN2 : LexPos3 ⟪F.N 2, V012 x⟫ ⟪F.N 2, v1p F τ⟫ ⟪F.N 2, v2p F τ⟫ := Or.inl B.hf2
  rcases LPv_trich (V012 x) (v1p F τ) (v2p F τ) (F.N 6) with h6 | h6 | h6
  · refine v012_rim34 F _ _ _ B.hVne fN0 hN7 hN8 hN4 fN2 h6 hN3 ?_
    exact uniP7 (fun i : ZMod 4 => zz ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i))
      (inj_rim (by decide : Function.Injective (![0, 2, 3, 4] : ZMod 4 → Fin 7)) zz hzinj) o20 o04
  · have hm : zz 5 < zz 3 ∨ zz 4 < zz 3 := by
      by_contra hnot; push Not at hnot
      have a : zz 3 < zz 5 := lt_of_le_of_ne hnot.1 (fun e => absurd (hzinj _ _ e) (by decide))
      have b : zz 3 < zz 4 := lt_of_le_of_ne hnot.2 (fun e => absurd (hzinj _ _ e) (by decide))
      exact no_valley_h hs ht hch.hst h3 hrel (h_le_of_zl B.hMpos _ _ b) (h_le_of_zl B.hMpos _ _ a)
    refine v012_rim534 F _ _ _ B.hVne fN0 (lneg_of_LPv h6) hN8 hN4 fN2 hN3 ?_
    exact uniP8 (fun i : ZMod 5 => zz ((![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) i))
      (inj_rim (by decide : Function.Injective (![0, 2, 5, 3, 4] : ZMod 5 → Fin 7)) zz hzinj) o20 o04 hm
  · exact absurd (zv_zero hd h6.1 h6.2.1 h6.2.2) (n6_ne F)

/-! ### 2. Facts on the corner -/

/-- `¬ K7` on `BoxL1`: `N7.V012 = 0` and `0 ≤ ⟨N7, -N0⟩`. -/
private theorem corner_n7zero {F : S0xFac 9 s0x_S24 x} (hL : BoxL1 x F) (hK : ¬ K7 x F) :
    ⟪F.N 7, V012 x⟫ = 0 ∧ 0 ≤ ⟪F.N 7, -F.N 0⟫ := by
  unfold K7 at hK
  push Not at hK
  have h7 : ⟪F.N 7, V012 x⟫ = 0 := le_antisymm hL.2 hK.1
  exact ⟨h7, hK.2 h7⟩

/-- Kill 1: `N4.V012 = 0` is impossible with `N7.V012 = 0` (`o3 o4 > 1`). -/
private theorem corner_n4_neg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hN4 : ⟪F.N 4, V012 x⟫ ≤ 0) (h7 : ⟪F.N 7, V012 x⟫ = 0) : ⟪F.N 4, V012 x⟫ < 0 := by
  rcases hN4.lt_or_eq with h | h
  · exact h
  · exact absurd h7 (n7_ne_of_n4 F (chamber24_of_hole hCR) hCR.1 h)

/-- At `N7.V012 = 0`, `r ≤ 1` forces `N3.V012 > 0` (A376 `[ID-N3-AT-N7ZERO]`). -/
private theorem n3_pos_of_r_le_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) (hO : OB1 x)
    (h7 : ⟪F.N 7, V012 x⟫ = 0) (hr1 : Yf x 3 2 ≤ 1) : 0 < ⟪F.N 3, V012 x⟫ := by
  have hp := hch.cham.pa3
  have hA : 0 < Gm x 1 1 - Gm x 0 1 := (v012_pos_of_ob1 F hO).1
  have hr := x6_pos' F 3 (by simp)
  have k6 : 0 < -F.f 3 (x 6) := neg_pos.mpr (F.neg 3 6 (by decide))
  have k2 : 0 < -F.f 3 (x 2) := neg_pos.mpr (F.neg 3 2 (by decide))
  have e := n3_at_n7zero F hch h7
  have h2 : 0 < Yf x 3 0 * ⟪F.N 3, V012 x⟫ := by
    rw [e]; exact mul_pos hA (by nlinarith [mul_pos hr k6, mul_nonneg (sub_nonneg.2 hr1) k2.le])
  by_contra h; push Not at h
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le h]

/-- At `N7.V012 = 0`: `0 ≤ N8.V012` forces `r ≤ 1` (A376 `[ID-N8-AT-N7ZERO]`). -/
private theorem r_le_one_of_n8_nonneg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) (hO : OB1 x)
    (h7 : ⟪F.N 7, V012 x⟫ = 0) (h8 : 0 ≤ ⟪F.N 8, V012 x⟫) : Yf x 3 2 ≤ 1 := by
  have hp := hch.cham.pa3
  have hA : 0 < Gm x 1 1 - Gm x 0 1 := (v012_pos_of_ob1 F hO).1
  have hf2 : F.f 8 (x 2) < 0 := F.neg 8 2 (by decide)
  have e := n8_at_n7zero F hch h7
  by_contra h; push Not at h
  have : (Gm x 1 1 - Gm x 0 1) * ((Yf x 3 2 - 1) * F.f 8 (x 2)) < 0 :=
    mul_neg_of_pos_of_neg hA (mul_neg_of_pos_of_neg (sub_pos.2 h) hf2)
  nlinarith [mul_nonneg hp.le h8]

/-- `h5 > 1` from `h3 ≥ 1` by the strict `L2` (`h2 = 1`). -/
theorem h5_gt_one_of_h3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (h3 : 1 ≤ h012 x 3) : 1 < h012 x 5 := by
  have hch := chamber24_of_hole hCR
  have B := Minimality.G13TieCProof.base_of_ob1 F hCR.1
  have hfr := Minimality.G13TieCProof.fr_of_chamber hch
  rcases Minimality.G13TieProof.l2_strict F B.hMpos.ne' hch hfr with h | h
  · rw [B.hh2] at h; exact h
  · linarith

/-- `N7` lex-negative at `v1p τ` for all `τ > 0` when `N7.V = 0` and `⟨N7, -N0⟩ = 0`. -/
private theorem n7_lexneg_p (F : S0xFac 9 s0x_S24 x) (τ : ℝ) (h7 : ⟪F.N 7, V012 x⟫ = 0)
    (hb : ⟪F.N 7, -F.N 0⟫ = 0) :
    LexPos3 (-⟪F.N 7, V012 x⟫) (-⟪F.N 7, v1p F τ⟫) (-⟪F.N 7, v2p F τ⟫) :=
  Or.inr ⟨by rw [h7]; simp, Or.inl (by rw [inner_v1p, hb]; linarith [np7 F])⟩

/-- `N7` lex-positive at `v1p τ` for large `τ` when `N7.V = 0` and `⟨N7, -N0⟩ > 0`. -/
private theorem n7_lexpos_p_ev (F : S0xFac 9 s0x_S24 x) (h7 : ⟪F.N 7, V012 x⟫ = 0)
    (hb : 0 < ⟪F.N 7, -F.N 0⟫) :
    ∀ᶠ τ : ℝ in atTop, LexPos3 ⟪F.N 7, V012 x⟫ ⟪F.N 7, v1p F τ⟫ ⟪F.N 7, v2p F τ⟫ := by
  have e := aff_pos (a := -⟪F.N 7, x 2 - x 0⟫) (b := ⟪F.N 7, -F.N 0⟫) (Or.inl hb)
  exact e.mono fun τ h => Or.inr ⟨h7, Or.inl (by rw [inner_v1p]; exact h)⟩

/-! ### 3. Kill 2: `⟨N7, -N0⟩ > 0` forces `h4 < 1` (the `BoxL2` patterns at `v1p τ`, `τ` large) -/

private theorem beta_pos_h4_lt_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hN4 : ⟪F.N 4, V012 x⟫ < 0) (hN6 : 0 < ⟪F.N 6, V012 x⟫)
    (h7 : ⟪F.N 7, V012 x⟫ = 0) (hb : 0 < ⟪F.N 7, -F.N 0⟫) : h012 x 4 < 1 := by
  have hCR' := hCR
  obtain ⟨hO, _⟩ := hCR
  have B := base_of_ob1 F hO
  have evc : ∀ᶠ τ : ℝ in atTop, (Yf x 4 2 < Yf x 3 2 → 0 < ⟪x 3 - x 4, v1p F τ⟫) := by
    by_cases h : Yf x 4 2 < Yf x 3 2
    · filter_upwards [ev_x34 F B h] with τ hτ _
      exact hτ
    · exact Filter.Eventually.of_forall fun τ h' => absurd h' h
  obtain ⟨τ, hτ7, hτ0, hτc, hτ⟩ :=
    ((n7_lexpos_p_ev F h7 hb).and ((ev_x40 F B).and (evc.and (Filter.eventually_gt_atTop (0 : ℝ))))).exists
  rcases LPv_trich (V012 x) (v1p F τ) (v2p F τ) (F.N 3) with h3 | h3 | h3
  · rcases LPv_trich (V012 x) (v1p F τ) (v2p F τ) (F.N 8) with h8 | h8 | h8
    · exact (hR (n7p_pp F hCR' hτ hτ7 hN4 h3 h8)).elim
    · exact (n7p_pn F hCR' hR hτ hτ7 hN4 hτ0 h3 h8).1
    · exact (n8_ne F (zv_zero (kit_det_p F B hτ) h8.1 h8.2.1 h8.2.2)).elim
  · rcases LPv_trich (V012 x) (v1p F τ) (v2p F τ) (F.N 8) with h8 | h8 | h8
    · exact (n7p_np F hCR' hR hτ hτ7 hN4 hN6 hτc h3 h8).2.2.1
    · exact (hR (n7p_nn F hCR' hτ hτ7 hN6 h3 h8)).elim
    · exact (n8_ne F (zv_zero (kit_det_p F B hτ) h8.1 h8.2.1 h8.2.2)).elim
  · exact (n3_ne F (zv_zero (kit_det_p F B hτ) h3.1 h3.2.1 h3.2.2)).elim

/-! ### 4. Kill 3: `⟨N7, -N0⟩ = 0`, `h4 ≥ 1`, `N3.V ≥ 0`, `N8.V < 0` -/

private theorem beta_zero_n8_neg_closed (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hN4 : ⟪F.N 4, V012 x⟫ < 0) (h7 : ⟪F.N 7, V012 x⟫ = 0) (hb : ⟪F.N 7, -F.N 0⟫ = 0)
    (h4 : 1 ≤ h012 x 4) (h8 : ⟪F.N 8, V012 x⟫ < 0) : IsRupert (univ.image x) := by
  have hCR' := hCR
  obtain ⟨hO, _⟩ := hCR
  have B := base_of_ob1 F hO
  have h3gt := h3_gt_one F hCR' h4
  obtain ⟨τ, hτ0, hτ⟩ := ((ev_x40 F B).and (Filter.eventually_gt_atTop (0 : ℝ))).exists
  have fN4 : LexPos3 (-⟪F.N 4, V012 x⟫) (-⟪F.N 4, v1p F τ⟫) (-⟪F.N 4, v2p F τ⟫) :=
    Or.inl (neg_pos.2 hN4)
  have fN8 : LexPos3 (-⟪F.N 8, V012 x⟫) (-⟪F.N 8, v1p F τ⟫) (-⟪F.N 8, v2p F τ⟫) :=
    Or.inl (neg_pos.2 h8)
  have fN7 := n7_lexneg_p F τ h7 hb
  rcases LPv_trich (V012 x) (v1p F τ) (v2p F τ) (F.N 3) with h3 | h3 | h3
  · exact s2_close_flipped_weak F hCR' hτ fN4 fN7 fN8 h3 h3gt h4 hτ0
  · exact flip_close F hCR' hτ fN7 (lneg_of_LPv h3)
  · exact (n3_ne F (zv_zero (kit_det_p F B hτ) h3.1 h3.2.1 h3.2.2)).elim

/-! ### 5. The residue `(N7-B)` and the corner theorem -/

/-- **(N7-B)** of A376 sec. 2b, with `h5 > 1` (the A376 `N6 > 0`, `N3 > 0` are automatic there). -/
def N7B (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 4, V012 x⟫ < 0 ∧ ⟪F.N 7, V012 x⟫ = 0 ∧ ⟪F.N 7, -F.N 0⟫ = 0 ∧ 0 < ⟪F.N 3, V012 x⟫ ∧
    0 < ⟪F.N 6, V012 x⟫ ∧ 0 ≤ ⟪F.N 8, V012 x⟫ ∧ Yf x 3 2 ≤ 1 ∧ 1 < h012 x 3 ∧ 1 ≤ h012 x 4 ∧
    1 < h012 x 5

/-- **Corner reduction (A376 sec. 2).**  On `BoxL1a`, either `IsRupert`, or `K7`, or one of the two residues. -/
theorem corner_status (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hL : BoxL1a x F) : IsRupert (univ.image x) ∨ K7 x F ∨ RN7 x F ∨ N7B x F := by
  by_cases hK : K7 x F
  · exact Or.inr (Or.inl hK)
  by_contra hcon
  push Not at hcon
  obtain ⟨hnotR, -, hnRN, hnB⟩ := hcon
  have hch := chamber24_of_hole hCR
  have hO : OB1 x := hCR.1
  obtain ⟨h7, hb7⟩ := corner_n7zero hL.1 hK
  have hN4 := corner_n4_neg F hCR hL.1.1 h7
  have h6 := n6_pos_at_n7zero F hch hO h7
  rcases lt_or_ge ⟪F.N 3, V012 x⟫ 0 with h3 | h3
  · exact hnotR (b_close F hCR h7 h3)
  by_cases hh4 : h012 x 4 < 1
  · by_cases hh3 : h012 x 3 < 1
    · exact hnotR (e_close3 F hCR hN4 hh4 h7 h3 h6 hh3)
    · have h31 := not_lt.1 hh3
      by_cases h8 : ⟪F.N 8, V012 x⟫ ≤ 0
      · exact hnRN ⟨hN4, h7, hb7, h3, h8, h6, (n8_le_iff F hch hO h7).1 h8, h31, hh4⟩
      · push Not at h8
        exact hnotR (c_close F hCR hN4 hh4 h7 hb7 (n3_pos_of_n8_pos F hch hO h7 h8) h8)
  · have h4ge := not_lt.1 hh4
    rcases hb7.lt_or_eq with hb | hb
    · exact hh4 (beta_pos_h4_lt_one F hCR hnotR hN4 h6 h7 hb)
    · have hb0 : ⟪F.N 7, -F.N 0⟫ = 0 := hb.symm
      rcases lt_or_ge ⟪F.N 8, V012 x⟫ 0 with h8 | h8
      · exact hnotR (beta_zero_n8_neg_closed F hCR hN4 h7 hb0 h4ge h8)
      · have hr1 := r_le_one_of_n8_nonneg F hch hO h7 h8
        have h3gt := h3_gt_one F hCR h4ge
        exact hnB ⟨hN4, h7, hb0, n3_pos_of_r_le_one F hch hO h7 hr1, h6, h8, hr1, h3gt, h4ge,
          h5_gt_one_of_h3 F hCR h3gt.le⟩

/-! ### 6. The w7 route on the residues, and the leaf-2 summary -/

end Minimality.G10Corner
