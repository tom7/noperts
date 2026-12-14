module

public import Minimality.G13Corner3
public import Minimality.BoxV012

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G13Corner4: formalization of Carbon A380 (hand): the RH4 slice reduction and the V025 identities
-/

namespace Minimality.G13Corner4Proof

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
  Minimality.G13CornerProof Minimality.HeadAltitude Minimality.T24.ResidueRows Minimality.G13FinalProof
  Minimality.BoxV012Proof Minimality.G13Corner3Proof

variable {x : Fin 7 → ℝ³}

/-! ### 1. `-N0` on the `g02 = g12 = 0` slice -/

theorem neg_n0_eq_smul (F : S0xFac 9 s0x_S24 x) (hO : OB1 x)
    (hg02 : Gm x 0 2 = 0) (hg12 : Gm x 1 2 = 0) :
    ∃ κ : ℝ, 0 < κ ∧ -F.N 0 = κ • (x 6 - x 1) := by
  have B := base_of_ob1 F hO
  have hd3 : Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 := by
    have hdet := frameE_det_ne_of_fac F
    intro h; apply hdet
    rw [← h]
    simp only [frameE, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply, Minimality.det3_expand]
    ring
  have hg22 : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have i0 : ⟪x 6 - x 1, x 0 - x 1⟫ = 0 := by
    rw [real_inner_comm]; simpa [Gm, frameGram] using hg02
  have i1 : ⟪x 6 - x 1, x 2 - x 1⟫ = 0 := by
    rw [real_inner_comm]; simpa [Gm, frameGram] using hg12
  have n0e0 : ⟪F.N 0, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide), F.zero 0 1 (by decide)]; ring
  have n0e1 : ⟪F.N 0, x 2 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 1 (by decide)]; ring
  have n0e2 : ⟪F.N 0, x 6 - x 1⟫ = F.f 0 (x 6) := by
    rw [F.inner_sub, F.zero 0 1 (by decide)]; ring
  set κ : ℝ := (-F.f 0 (x 6)) / ⟪x 6 - x 1, x 6 - x 1⟫ with hκ
  have hκpos : 0 < κ := div_pos B.hK0 hg22
  have hw : -F.N 0 - κ • (x 6 - x 1) = 0 := by
    refine zv_zero hd3 ?_ ?_ ?_
    · rw [inner_sub_left, inner_neg_left, real_inner_smul_left, i0, n0e0]
      ring
    · rw [inner_sub_left, inner_neg_left, real_inner_smul_left, i1, n0e1]
      ring
    · rw [inner_sub_left, inner_neg_left, real_inner_smul_left, n0e2, hκ]
      field_simp
      ring
  exact ⟨κ, hκpos, sub_eq_zero.mp hw⟩

/-- **A380 (2a), first line.**  With `g02 = g12 = 0`: `⟨N7, -N0⟩ > 0` strictly. -/
theorem n7_n0_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x)
    (hg02 : Gm x 0 2 = 0) (hg12 : Gm x 1 2 = 0) : 0 < ⟪F.N 7, -F.N 0⟫ := by
  obtain ⟨κ, hκ, hN⟩ := neg_n0_eq_smul F hO hg02 hg12
  rw [hN, real_inner_smul_right, F.inner_sub 7 6 1, F.zero 7 6 (by decide)]
  have hk7 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  nlinarith [mul_pos hκ hk7]

/-! ### 2. The `BoxL2` four-pattern analysis with a lex-positive `N7` -/

theorem boxL2g_pp (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    {τ : ℝ} (hτ : 0 < τ)
    (hN4 : ⟪F.N 4, V012 x⟫ < 0)
    (hN7 : LexPos3 ⟪F.N 7, V012 x⟫ ⟪F.N 7, v1p F τ⟫ ⟪F.N 7, v2p F τ⟫)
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

theorem boxL2g_nn (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    {τ : ℝ} (hτ : 0 < τ)
    (hN6 : 0 < ⟪F.N 6, V012 x⟫)
    (hN7 : LexPos3 ⟪F.N 7, V012 x⟫ ⟪F.N 7, v1p F τ⟫ ⟪F.N 7, v2p F τ⟫)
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

theorem boxL2g_pn (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) {τ : ℝ} (hτ : 0 < τ)
    (hN4 : ⟪F.N 4, V012 x⟫ < 0)
    (hN7 : LexPos3 ⟪F.N 7, V012 x⟫ ⟪F.N 7, v1p F τ⟫ ⟪F.N 7, v2p F τ⟫)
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

theorem boxL2g_np (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) {τ : ℝ} (hτ : 0 < τ)
    (hN4 : ⟪F.N 4, V012 x⟫ < 0) (hN6 : 0 < ⟪F.N 6, V012 x⟫)
    (hN7 : LexPos3 ⟪F.N 7, V012 x⟫ ⟪F.N 7, v1p F τ⟫ ⟪F.N 7, v2p F τ⟫)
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
/-- `BoxL2` analysis for an arbitrary lex-positive `N7` at the flipped view, giving `h4 < 1` for
large `τ` (A380 (2a): the kill of `N7.V012 = 0` on RH4). -/
theorem boxL2g_h4lt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hN4 : ⟪F.N 4, V012 x⟫ < 0) (hN6 : 0 < ⟪F.N 6, V012 x⟫)
    (h7 : ∀ᶠ τ : ℝ in atTop,
      LexPos3 ⟪F.N 7, V012 x⟫ ⟪F.N 7, v1p F τ⟫ ⟪F.N 7, v2p F τ⟫) : h012 x 4 < 1 := by
  have hCR' := hCR
  obtain ⟨hO, _⟩ := hCR
  have B := base_of_ob1 F hO
  have evc : ∀ᶠ τ : ℝ in atTop, (Yf x 4 2 < Yf x 3 2 → 0 < ⟪x 3 - x 4, v1p F τ⟫) := by
    by_cases h : Yf x 4 2 < Yf x 3 2
    · filter_upwards [ev_x34 F B h] with τ hτ _
      exact hτ
    · exact Filter.Eventually.of_forall fun τ h' => absurd h' h
  obtain ⟨τ, hτ0, hτc, h7τ, hτ⟩ :=
    ((ev_x40 F B).and (evc.and (h7.and (Filter.eventually_gt_atTop (0 : ℝ))))).exists
  rcases LPv_trich (V012 x) (v1p F τ) (v2p F τ) (F.N 3) with h3 | h3 | h3
  · rcases LPv_trich (V012 x) (v1p F τ) (v2p F τ) (F.N 8) with h8 | h8 | h8
    · exact (hR (boxL2g_pp F hCR' hτ hN4 h7τ h3 h8)).elim
    · exact (boxL2g_pn F hCR' hR hτ hN4 h7τ hτ0 h3 h8).1
    · exact (n8_ne F (zv_zero (kit_det_p F B hτ) h8.1 h8.2.1 h8.2.2)).elim
  · rcases LPv_trich (V012 x) (v1p F τ) (v2p F τ) (F.N 8) with h8 | h8 | h8
    · exact (boxL2g_np F hCR' hR hτ hN4 hN6 h7τ hτc h3 h8).2.2.1
    · exact (hR (boxL2g_nn F hCR' hτ hN6 h7τ h3 h8)).elim
    · exact (n8_ne F (zv_zero (kit_det_p F B hτ) h8.1 h8.2.1 h8.2.2)).elim
  · exact (n3_ne F (zv_zero (kit_det_p F B hτ) h3.1 h3.2.1 h3.2.2)).elim

/-! ### 3. The RH4 kills -/

/-- **A380 (2a): kill of `N7.V012 = 0` on RH4.**  `⟨N7,-N0⟩ > 0` makes `N7` lex-positive at `v1p τ`
for large `τ`, and the `BoxL2` rims force `h4 < 1`. -/
theorem rh4_n7_ne_zero (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hg02 : Gm x 0 2 = 0) (hg12 : Gm x 1 2 = 0)
    (hN4 : ⟪F.N 4, V012 x⟫ < 0) (h4 : h012 x 4 = 1) (h7 : ⟪F.N 7, V012 x⟫ = 0) : False := by
  have hch := chamber24_of_hole hCR
  have hO : OB1 x := hCR.1
  have hN6 := n6_pos_at_n7zero F hch hO h7
  have hb := n7_n0_pos F hO hg02 hg12
  have ev := aff_pos (a := -⟪F.N 7, x 2 - x 0⟫) (b := ⟪F.N 7, -F.N 0⟫) (Or.inl hb)
  have e7 : ∀ᶠ τ : ℝ in atTop,
      LexPos3 ⟪F.N 7, V012 x⟫ ⟪F.N 7, v1p F τ⟫ ⟪F.N 7, v2p F τ⟫ := by
    filter_upwards [ev] with τ hτ
    exact Or.inr ⟨h7, Or.inl (by rw [inner_v1p]; exact hτ)⟩
  have := boxL2g_h4lt F hCR hR hN4 hN6 e7
  linarith

/-- **A380 (2a): kill of `N3.V012 ≤ 0` on RH4** (with `N7 < 0`, `h3 > 1`): rim `0-2-3-5` at `v1t`
(`z0 < z2 < z3`; for `N3 = 0` a small `τ`). -/
theorem rh4_n3_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hN7 : ⟪F.N 7, V012 x⟫ < 0) (hh3 : 1 < h012 x 3) :
    0 < ⟪F.N 3, V012 x⟫ := by
  by_contra h; push Not at h
  apply hR
  have hO : OB1 x := hCR.1
  have B := base_of_ob1 F hO
  have o23 : ∀ τ : ℝ, zl (V012 x) (v1t F τ) (v2t F τ) (x 2) < zl (V012 x) (v1t F τ) (v2t F τ) (x 3) :=
    fun τ => zl_lt_of_h B.hMpos _ _ (by rw [B.hh2]; exact hh3)
  have fN7 : ∀ τ : ℝ, LexPos3 (-⟪F.N 7, V012 x⟫) (-⟪F.N 7, v1t F τ⟫) (-⟪F.N 7, v2t F τ⟫) :=
    fun τ => Or.inl (by linarith)
  rcases h.lt_or_eq with h3 | h3
  · exact v1t_close F hCR one_pos (fN7 1) (Or.inl (by linarith)) (o23 1)
  · have e := ev_small_neg (a := ⟪F.N 3, x 2 - x 0⟫) (b := ⟪F.N 3, -F.N 0⟫) (np3 F)
    obtain ⟨τ, he, hτ⟩ := (e.and small_pos).exists
    exact v1t_close F hCR hτ (fN7 τ)
      (Or.inr ⟨by rw [h3]; simp, Or.inl (by rw [inner_v1t_gen]; linarith)⟩) (o23 τ)

/-- Rim `0-2-3-4` (`f = z0, z2, z3, z4`): `z0 < z2 < z4 < z3`. -/
theorem uni034 {α : Type*} [LinearOrder α] (f : ZMod 4 → α) (h01 : f 0 < f 1) (h13 : f 1 < f 3)
    (h32 : f 3 < f 2) : UniC f :=
  uniC4_of f 2 (by cl) (by cl) (by cl) (by cl)

/-- Rim `0-2-5-3-4` (`f = z0, z2, z5, z3, z4`): `z0 < z2 < z4 < z5, z3`, `z5 ≠ z3`. -/
theorem uni0534 {α : Type*} [LinearOrder α] (f : ZMod 5 → α) (h01 : f 0 < f 1) (h14 : f 1 < f 4)
    (h42 : f 4 < f 2) (h43 : f 4 < f 3) (n23 : f 2 ≠ f 3) : UniC f := by
  rcases lt_or_gt_of_ne n23 with h | h
  · exact uniC5_of f 3 (by cl) (by cl) (by cl) (by cl) (by cl)
  · exact uniC5_of f 2 (by cl) (by cl) (by cl) (by cl) (by cl)

/-- **A380 (2a): kill of `N8.V012 < 0` on RH4** (with `N4, N7 < 0`, `N3 > 0`, `h4 = 1 < h3, h5`):
rims `0-2-3-4` / `0-2-5-3-4` at `v1t τ` for large `τ` (`z0 < z2 < z4 < min(z3, z5)`). -/
theorem rh4_n8_nonneg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hN4 : ⟪F.N 4, V012 x⟫ < 0) (hN7 : ⟪F.N 7, V012 x⟫ < 0)
    (hN3 : 0 < ⟪F.N 3, V012 x⟫) (h4 : h012 x 4 = 1) (hh3 : 1 < h012 x 3) (hh5 : 1 < h012 x 5) :
    0 ≤ ⟪F.N 8, V012 x⟫ := by
  by_contra h8; push Not at h8
  apply hR
  have hO : OB1 x := hCR.1
  have B := base_of_ob1 F hO
  have hc := x6_pos' F 4 (by simp)
  have ev := aff_pos (a := ⟪x 4 - x 2, x 2 - x 0⟫) (b := (Yf x 4 2 - Yf x 2 2) * (-F.f 0 (x 6)))
    (Or.inl (mul_pos (by rw [B.hY22]; linarith) B.hK0))
  obtain ⟨τ, hτ4, hτ⟩ := (ev.and (Filter.eventually_gt_atTop (0 : ℝ))).exists
  rw [← inner_v1t F τ 2 4] at hτ4
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hd := kit_det F B hτ
  set zz : Fin 7 → Lex (ℝ × Lex (ℝ × ℝ)) := fun i => zl (V012 x) (v1t F τ) (v2t F τ) (x i) with hzz
  have hzinj : ∀ i j : Fin 7, zz i = zz j → i = j := fun i j h => hinj (zl_inj' hd h)
  have o02 : zz 0 < zz 2 := kit_o20 F B τ
  have o24 : zz 2 < zz 4 := zl_lt_of_tie B.hMpos _ _ (by rw [B.hh2, h4]) hτ4
  have o43 : zz 4 < zz 3 := zl_lt_of_h B.hMpos _ _ (by rw [h4]; exact hh3)
  have o45 : zz 4 < zz 5 := zl_lt_of_h B.hMpos _ _ (by rw [h4]; exact hh5)
  have fN0 := kit_N0 F B hτ
  have fN7 : LexPos3 (-⟪F.N 7, V012 x⟫) (-⟪F.N 7, v1t F τ⟫) (-⟪F.N 7, v2t F τ⟫) :=
    Or.inl (by linarith)
  have fN8 : LexPos3 (-⟪F.N 8, V012 x⟫) (-⟪F.N 8, v1t F τ⟫) (-⟪F.N 8, v2t F τ⟫) :=
    Or.inl (by linarith)
  have fN4 : LexPos3 (-⟪F.N 4, V012 x⟫) (-⟪F.N 4, v1t F τ⟫) (-⟪F.N 4, v2t F τ⟫) :=
    Or.inl (by linarith)
  have fN2 : LexPos3 ⟪F.N 2, V012 x⟫ ⟪F.N 2, v1t F τ⟫ ⟪F.N 2, v2t F τ⟫ := Or.inl B.hf2
  have fN3 : LexPos3 ⟪F.N 3, V012 x⟫ ⟪F.N 3, v1t F τ⟫ ⟪F.N 3, v2t F τ⟫ := Or.inl hN3
  rcases LPv_trich (V012 x) (v1t F τ) (v2t F τ) (F.N 6) with h6 | h6 | h6
  · exact v012_rim34 F _ _ _ B.hVne fN0 fN7 fN8 fN4 fN2 h6 fN3
      (uni034 (fun i : ZMod 4 => zz ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i)) o02 o24 o43)
  · have hN6 : LexPos3 (-⟪F.N 6, V012 x⟫) (-⟪F.N 6, v1t F τ⟫) (-⟪F.N 6, v2t F τ⟫) := by
      have h' := h6
      unfold LPv at h'
      simpa only [inner_neg_left] using h'
    exact v012_rim534 F _ _ _ B.hVne fN0 hN6 fN8 fN4 fN2 fN3
      (uni0534 (fun i : ZMod 5 => zz ((![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) i)) o02 o24 o45 o43
        (fun e => absurd (hzinj _ _ e) (by decide)))
  · exact absurd (zv_zero hd h6.1 h6.2.1 h6.2.2) (n6_ne F)

/-- **The RH4 slice (A380 (2a)).** -/
def RH4Slice (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  Yf x 4 0 + Yf x 4 1 = 1 ∧ Gm x 0 2 = 0 ∧ Gm x 1 2 = 0 ∧ ⟪F.N 4, V012 x⟫ < 0 ∧
    ⟪F.N 7, V012 x⟫ < 0 ∧ 0 < ⟪F.N 3, V012 x⟫ ∧ 0 ≤ ⟪F.N 8, V012 x⟫

/-- **Target (1).**  `RH4 → RH4Slice` for a non-Rupert core-rest point. -/
theorem rh4_slice_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (h : RH4 x F) : RH4Slice x F := by
  obtain ⟨hab, g02, g12, hN4, hN7le⟩ := h
  have hO : OB1 x := hCR.1
  have B := base_of_ob1 F hO
  have hmu : mu012 x = 0 := by rw [mu012_eq]; simp [g02, g12]
  have h4 : h012 x 4 = 1 := by rw [h012_eq F B.hMpos.ne' 4, hmu]; linarith
  have hnot : ¬ (1 < Yf x 4 0 + Yf x 4 1 ∧ 1 < Yf x 3 0 + Yf x 3 1) := fun h' => by linarith [h'.1]
  obtain ⟨_, _, _, h5, h3gt⟩ := h4one_facts F hCR hnot h4
  have hN7 : ⟪F.N 7, V012 x⟫ < 0 := by
    refine lt_of_le_of_ne hN7le fun e => ?_
    exact rh4_n7_ne_zero F hCR hR g02 g12 hN4 h4 e
  have hN3 := rh4_n3_pos F hCR hR hN7 h3gt
  exact ⟨hab, g02, g12, hN4, hN7, hN3, rh4_n8_nonneg F hCR hR hN4 hN7 hN3 h4 h3gt h5⟩

/-! ### 4. `⟨N0, N5⟩ ≥ 0` on an obtuse corner (private in `Type24QuadNormal`, reproved) -/

theorem ob1_normal_inner_nonneg' {u v w N₀ N₁ : ℝ³}
    (h0u : ⟪N₀, u⟫ = 0) (h0v : ⟪N₀, v⟫ = 0) (h0w : ⟪N₀, w⟫ < 0)
    (h1u : ⟪N₁, u⟫ = 0) (h1w : ⟪N₁, w⟫ = 0) (h1v : ⟪N₁, v⟫ < 0)
    (huv : ⟪u, v⟫ ≤ 0) (huw : ⟪u, w⟫ ≤ 0) (hvw : ⟪v, w⟫ ≤ 0)
    (hdet : det3 u v w ≠ 0) : 0 ≤ ⟪N₀, N₁⟫ := by
  have e : ∀ a b : ℝ³, ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b => by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
  have hN0 : det3 u v w • N₀ = ⟪N₀, w⟫ • cross u v := by
    simp only [e] at h0u h0v
    ext i
    fin_cases i <;> simp [cross, det3_expand, e]
    · linear_combination (v 1 * w 2 - v 2 * w 1) * h0u - (u 1 * w 2 - u 2 * w 1) * h0v
    · linear_combination (v 2 * w 0 - v 0 * w 2) * h0u - (u 2 * w 0 - u 0 * w 2) * h0v
    · linear_combination (v 0 * w 1 - v 1 * w 0) * h0u - (u 0 * w 1 - u 1 * w 0) * h0v
  have hN1 : det3 u v w • N₁ = (-⟪N₁, v⟫) • cross u w := by
    simp only [e] at h1u h1w
    ext i
    fin_cases i <;> simp [cross, det3_expand, e]
    · linear_combination (-(w 1 * v 2 - w 2 * v 1)) * h1u + (u 1 * v 2 - u 2 * v 1) * h1w
    · linear_combination (-(w 2 * v 0 - w 0 * v 2)) * h1u + (u 2 * v 0 - u 0 * v 2) * h1w
    · linear_combination (-(w 0 * v 1 - w 1 * v 0)) * h1u + (u 0 * v 1 - u 1 * v 0) * h1w
  have hid : (det3 u v w) ^ 2 * ⟪N₀, N₁⟫ =
      (⟪N₀, w⟫ * (-⟪N₁, v⟫)) * (⟪u, u⟫ * ⟪v, w⟫ - ⟪u, w⟫ * ⟪u, v⟫) := by
    have hinn : ⟪det3 u v w • N₀, det3 u v w • N₁⟫ =
        ⟪⟪N₀, w⟫ • cross u v, (-⟪N₁, v⟫) • cross u w⟫ := by rw [hN0, hN1]
    simp only [real_inner_smul_left, real_inner_smul_right] at hinn
    have hlag : ⟪cross u v, cross u w⟫ = ⟪u, u⟫ * ⟪v, w⟫ - ⟪u, w⟫ * ⟪u, v⟫ := by
      simp only [e, cross]; simp; ring
    rw [hlag] at hinn
    linear_combination hinn
  have hdet2 : 0 < (det3 u v w) ^ 2 := sq_pos_of_ne_zero hdet
  have hcoef : ⟪N₀, w⟫ * (-⟪N₁, v⟫) < 0 := mul_neg_of_neg_of_pos h0w (neg_pos.2 h1v)
  have hlag_le : ⟪u, u⟫ * ⟪v, w⟫ - ⟪u, w⟫ * ⟪u, v⟫ ≤ 0 := by
    have huu : 0 ≤ ⟪u, u⟫ := real_inner_self_nonneg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos huu hvw, mul_nonneg (neg_nonneg.2 huw) (neg_nonneg.2 huv)]
  have hrhs : 0 ≤ (det3 u v w) ^ 2 * ⟪N₀, N₁⟫ := by
    rw [hid]
    exact mul_nonneg_of_nonpos_of_nonpos hcoef.le hlag_le
  exact nonneg_of_mul_nonneg_right hrhs hdet2

theorem det_e026 (F : S0xFac 9 s0x_S24 x) : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 := by
  have hdet := frameE_det_ne_of_fac F
  intro h; apply hdet
  rw [← h]
  simp only [frameE, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply, Minimality.det3_expand]
  ring

/-- `⟨N5, N0⟩ ≥ 0` for an obtuse (`OB1`) corner at `x1`. -/
theorem n0_n5_nonneg (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) : 0 ≤ ⟪F.N 0, F.N 5⟫ := by
  have hdet206 : det3 (x 2 - x 1) (x 0 - x 1) (x 6 - x 1) ≠ 0 := by
    have : det3 (x 2 - x 1) (x 0 - x 1) (x 6 - x 1) = -det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
      simp only [det3_expand]; ring
    rw [this]; exact neg_ne_zero.2 (det_e026 F)
  have g01 : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 := by simpa [Gm, frameGram] using hO.1
  have g02 : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0 := by simpa [Gm, frameGram] using hO.2.1
  have g12 : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0 := by simpa [Gm, frameGram] using hO.2.2
  have h00 : ⟪F.N 0, x 0 - x 1⟫ = 0 := by rw [F.inner_sub, F.zero 0 0 (by decide), F.zero 0 1 (by decide), sub_self]
  have h02 : ⟪F.N 0, x 2 - x 1⟫ = 0 := by rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 1 (by decide), sub_self]
  have h06 : ⟪F.N 0, x 6 - x 1⟫ < 0 := by rw [F.inner_sub, F.zero 0 1 (by decide), sub_zero]; exact F.neg 0 6 (by decide)
  have h52 : ⟪F.N 5, x 2 - x 1⟫ = 0 := by rw [F.inner_sub, F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_self]
  have h56 : ⟪F.N 5, x 6 - x 1⟫ = 0 := by rw [F.inner_sub, F.zero 5 6 (by decide), F.zero 5 1 (by decide), sub_self]
  have h50 : ⟪F.N 5, x 0 - x 1⟫ < 0 := by rw [F.inner_sub, F.zero 5 1 (by decide), sub_zero]; exact F.neg 5 0 (by decide)
  exact ob1_normal_inner_nonneg' h02 h00 h06 h52 h56 h50 (by rw [real_inner_comm]; exact g01) g12 g02 hdet206

/-! ### 5. `[ID-N2-NEG-N0]`: `N2 ∈ span(V012, -N0)` and `⟨N2, -N0⟩ < 0` when `h5 > 1` -/

/-- Inner products of `V012` with the frame edges. -/
theorem inner_V_edge (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (i : Fin 7) :
    ⟪x i - x 1, V012 x⟫ = M22_012 x * h012 x i := by
  have B := base_of_ob1 F hO
  rw [h012_eq_def]; field_simp [B.hMpos.ne']

/-- **[ID-N2-NEG-N0], vector form.**  `N2 = (k2/M) V012 + (k2 (mu - o5)/K0) (-N0)`, `k2 = -f2(x1)`. -/
theorem n2_decomp (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) (hO : OB1 x) :
    F.N 2 = ((-F.f 2 (x 1)) / M22_012 x) • V012 x +
      ((-F.f 2 (x 1)) * (mu012 x - omega5 x) / (-F.f 0 (x 6))) • (-F.N 0) := by
  have B := base_of_ob1 F hO
  have hM := B.hMpos.ne'
  have hK := B.hK0.ne'
  have hK' : F.f 0 (x 6) ≠ 0 := fun h => hK (by rw [h]; ring)
  have hk2 : 0 < -F.f 2 (x 1) := neg_pos.2 (F.neg 2 1 (by decide))
  have hf5 := x6_pos' F 5 (by simp)
  have e5 := hch.cham.e5
  have v0 := inner_V_edge F hO 0
  have v2 := inner_V_edge F hO 2
  have v6 := inner_V_edge F hO 6
  rw [B.hh0] at v0
  rw [B.hh2] at v2
  rw [B.hh6] at v6
  have n20 : ⟪F.N 2, x 0 - x 1⟫ = -F.f 2 (x 1) := by
    rw [F.inner_sub, F.zero 2 0 (by decide)]; ring
  have n22 : ⟪F.N 2, x 2 - x 1⟫ = -F.f 2 (x 1) := by
    rw [F.inner_sub, F.zero 2 2 (by decide)]; ring
  have n26 : ⟪F.N 2, x 6 - x 1⟫ = -omega5 x * (-F.f 2 (x 1)) := by
    have ex := f_expand'' F 2 5
    rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ex
    have h6 : ⟪F.N 2, x 6 - x 1⟫ = F.f 2 (x 6) - F.f 2 (x 1) := F.inner_sub 2 6 1
    rw [← h6] at ex
    apply mul_left_cancel₀ hf5.ne'
    nlinarith [ex, e5]
  have w0 : ⟪-F.N 0, x 0 - x 1⟫ = 0 := by
    rw [inner_neg_left, F.inner_sub, F.zero 0 0 (by decide), F.zero 0 1 (by decide)]; ring
  have w2 : ⟪-F.N 0, x 2 - x 1⟫ = 0 := by
    rw [inner_neg_left, F.inner_sub, F.zero 0 2 (by decide), F.zero 0 1 (by decide)]; ring
  have w6 : ⟪-F.N 0, x 6 - x 1⟫ = -F.f 0 (x 6) := by
    rw [inner_neg_left, F.inner_sub, F.zero 0 1 (by decide)]; ring
  have hw : F.N 2 - (((-F.f 2 (x 1)) / M22_012 x) • V012 x +
      ((-F.f 2 (x 1)) * (mu012 x - omega5 x) / (-F.f 0 (x 6))) • (-F.N 0)) = 0 := by
    refine zv_zero (det_e026 F) ?_ ?_ ?_
    · rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (x 0 - x 1) (V012 x), v0, w0, n20]
      field_simp; ring
    · rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (x 2 - x 1) (V012 x), v2, w2, n22]
      field_simp; ring
    · rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (x 6 - x 1) (V012 x), v6, w6, n26]
      field_simp; ring
  exact sub_eq_zero.mp hw

/-- `mu012 < omega5` when `h5 > 1`. -/
theorem mu_lt_o5 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) (hO : OB1 x)
    (h5 : 1 < h012 x 5) : mu012 x < omega5 x := by
  have B := base_of_ob1 F hO
  have hf5 := x6_pos' F 5 (by simp)
  have e5 := hch.cham.e5
  rw [h012_eq F B.hMpos.ne' 5] at h5
  by_contra h; push Not at h
  nlinarith [mul_nonneg hf5.le (sub_nonneg.2 h)]

/-- **[ID-N2-NEG-N0].**  `⟨N2, -N0⟩ < 0` when `h5(V012) > 1`. -/
theorem n2_n0_neg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) (hO : OB1 x)
    (h5 : 1 < h012 x 5) : ⟪F.N 2, -F.N 0⟫ < 0 := by
  have B := base_of_ob1 F hO
  have hk2 : 0 < -F.f 2 (x 1) := neg_pos.2 (F.neg 2 1 (by decide))
  have hmo := mu_lt_o5 F hch hO h5
  have hV : ⟪V012 x, -F.N 0⟫ = 0 := by rw [inner_neg_right, real_inner_comm, B.hf0, neg_zero]
  have hnn : ⟪-F.N 0, -F.N 0⟫ = ⟪F.N 0, F.N 0⟫ := by simp
  have e := n2_decomp F hch hO
  have : ⟪F.N 2, -F.N 0⟫ = ((-F.f 2 (x 1)) * (mu012 x - omega5 x) / (-F.f 0 (x 6))) * ⟪F.N 0, F.N 0⟫ := by
    conv_lhs => rw [e]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hV, hnn]; ring
  rw [this]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk2 (by linarith)) B.hK0) B.hN0sq

/-! ### 6. The vector `W = V025 = V012 + τ (-N0)` -/

/-- `V025 = V012 + τ (-N0)`, `τ = ⟨N2, V012⟩ / (-⟨N2, -N0⟩)`. -/
noncomputable def V025v (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : ℝ³ :=
  V012 x + (⟪F.N 2, V012 x⟫ / (-⟪F.N 2, -F.N 0⟫)) • (-F.N 0)

theorem tau025_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) (hO : OB1 x)
    (h5 : 1 < h012 x 5) : 0 < ⟪F.N 2, V012 x⟫ / (-⟪F.N 2, -F.N 0⟫) :=
  div_pos (base_of_ob1 F hO).hf2 (neg_pos.2 (n2_n0_neg F hch hO h5))

theorem n2_W (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) (hO : OB1 x)
    (h5 : 1 < h012 x 5) : ⟪F.N 2, V025v x F⟫ = 0 := by
  have hd := n2_n0_neg F hch hO h5
  have hne : ⟪F.N 2, -F.N 0⟫ ≠ 0 := hd.ne
  unfold V025v
  rw [inner_add_right, real_inner_smul_right]
  field_simp
  ring

theorem n0_W (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) (hO : OB1 x)
    (h5 : 1 < h012 x 5) : ⟪F.N 0, V025v x F⟫ < 0 := by
  have B := base_of_ob1 F hO
  have hτ := tau025_pos F hch hO h5
  have hnn : ⟪F.N 0, -F.N 0⟫ = -⟪F.N 0, F.N 0⟫ := inner_neg_right _ _
  unfold V025v
  rw [inner_add_right, real_inner_smul_right, B.hf0, hnn]
  nlinarith [mul_pos hτ B.hN0sq]

theorem n7_W (F : S0xFac 9 s0x_S24 x) (h7 : ⟪F.N 7, V012 x⟫ = 0) :
    ⟪F.N 7, V025v x F⟫ = (⟪F.N 2, V012 x⟫ / (-⟪F.N 2, -F.N 0⟫)) * ⟪F.N 7, -F.N 0⟫ := by
  unfold V025v
  rw [inner_add_right, real_inner_smul_right, h7]; ring

theorem n5_W (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) (hO : OB1 x)
    (h5 : 1 < h012 x 5) : ⟪F.N 5, V025v x F⟫ < 0 := by
  have hτ := tau025_pos F hch hO h5
  have h05 := n0_n5_nonneg F hO
  have : ⟪F.N 5, -F.N 0⟫ ≤ 0 := by
    rw [inner_neg_right, real_inner_comm]; linarith
  unfold V025v
  rw [inner_add_right, real_inner_smul_right]
  nlinarith [n5_neg F hO, mul_nonneg hτ.le (neg_nonneg.2 this)]

/-- Depth differences at `W`. -/
theorem diff_W (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (i j : Fin 7) :
    ⟪x j - x i, V025v x F⟫ = M22_012 x * (h012 x j - h012 x i) +
      (⟪F.N 2, V012 x⟫ / (-⟪F.N 2, -F.N 0⟫)) * ((Yf x j 2 - Yf x i 2) * (-F.f 0 (x 6))) := by
  have B := base_of_ob1 F hO
  have h : ⟪x j - x i, -F.N 0⟫ = (Yf x j 2 - Yf x i 2) * (-F.f 0 (x 6)) := by
    rw [inner_neg_right, real_inner_comm, inner_N0_diff F i j]; ring
  unfold V025v
  rw [inner_add_right, real_inner_smul_right, inner_diff_h B.hMpos.ne', h]

/-! ### 7. `BoxL2` at an arbitrary lex view -/

/-- **`BoxL2` at an arbitrary lex view.**  With `N0` lex-negative, `N2`, `N7` lex-positive, `N5`, `N4`
lex-negative and `z2 < z0`, `z6 < z2`, `z0 < z5 ∨ z3 < z5`: either `IsRupert` or one of the two
rims `0-2-6-3-4`, `0-2-6-4-3-5` is not unimodal, i.e. the displayed residue. -/
theorem boxL2_view (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F) (u v1 v2 : ℝ³) (hu : u ≠ 0)
    (hd : Minimality.det3 u v1 v2 ≠ 0)
    (fN0 : LexPos3 (-⟪F.N 0, u⟫) (-⟪F.N 0, v1⟫) (-⟪F.N 0, v2⟫))
    (fN2 : LexPos3 ⟪F.N 2, u⟫ ⟪F.N 2, v1⟫ ⟪F.N 2, v2⟫)
    (fN4 : LexPos3 (-⟪F.N 4, u⟫) (-⟪F.N 4, v1⟫) (-⟪F.N 4, v2⟫))
    (fN5 : LexPos3 (-⟪F.N 5, u⟫) (-⟪F.N 5, v1⟫) (-⟪F.N 5, v2⟫))
    (fN7 : LexPos3 ⟪F.N 7, u⟫ ⟪F.N 7, v1⟫ ⟪F.N 7, v2⟫)
    (o20 : zl u v1 v2 (x 2) < zl u v1 v2 (x 0)) (o62 : zl u v1 v2 (x 6) < zl u v1 v2 (x 2))
    (hL : zl u v1 v2 (x 0) < zl u v1 v2 (x 5) ∨ zl u v1 v2 (x 3) < zl u v1 v2 (x 5)) :
    IsRupert (univ.image x) ∨
    (LPv u v1 v2 (F.N 3) ∧ LPv u v1 v2 (-F.N 8) ∧ zl u v1 v2 (x 4) < zl u v1 v2 (x 0) ∧
      zl u v1 v2 (x 4) < zl u v1 v2 (x 3) ∧ zl u v1 v2 (x 6) < zl u v1 v2 (x 3)) ∨
    (LPv u v1 v2 (-F.N 3) ∧ LPv u v1 v2 (F.N 8) ∧ zl u v1 v2 (x 3) < zl u v1 v2 (x 4) ∧
      zl u v1 v2 (x 6) < zl u v1 v2 (x 4) ∧ zl u v1 v2 (x 3) < zl u v1 v2 (x 5)) := by
  have hinj := Minimality.H24.SAT.inj_of_fac F
  set zz : Fin 7 → Lex (ℝ × Lex (ℝ × ℝ)) := fun i => zl u v1 v2 (x i) with hzz
  have hzinj : ∀ i j : Fin 7, zz i = zz j → i = j := fun i j h => hinj (zl_inj' hd h)
  -- `N6` is lex-positive
  have hN6 : LexPos3 ⟪F.N 6, u⟫ ⟪F.N 6, v1⟫ ⟪F.N 6, v2⟫ := by
    rcases LPv_trich u v1 v2 (F.N 6) with h6 | h6 | h6
    · exact h6
    · exfalso
      have hN6 : LexPos3 (-⟪F.N 6, u⟫) (-⟪F.N 6, v1⟫) (-⟪F.N 6, v2⟫) := by
        have h' := h6
        unfold LPv at h'
        simpa only [inner_neg_left] using h'
      rcases LPv_trich u v1 v2 (F.N 8) with h8 | h8 | h8
      · rcases LPv_trich u v1 v2 (F.N 3) with h3 | h3 | h3
        · refine facetCell_of_lex3_neg hFC 6 _ _ _ hN6 ?_
          intro s hs
          have e : Minimality.T24.Z0.nb 6 = {2, 3, 7} := by decide
          rw [e] at hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl
          · exact fN2
          · exact h3
          · exact fN7
        · exact facet2_false hFC fN2 fN0 hN6 (lneg_of_LPv h3)
        · exact n3_ne F (zv_zero hd h3.1 h3.2.1 h3.2.2)
      · refine facetCell_of_lex3 hFC 7 _ _ _ fN7 ?_
        intro s hs
        have e : Minimality.T24.Z0.nb 7 = {6, 8, 5} := by decide
        rw [e] at hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · exact hN6
        · exact lneg_of_LPv h8
        · exact fN5
      · exact n8_ne F (zv_zero hd h8.1 h8.2.1 h8.2.2)
    · exact absurd (zv_zero hd h6.1 h6.2.1 h6.2.2) (n6_ne F)
  rcases LPv_trich u v1 v2 (F.N 3) with h3 | h3 | h3
  · rcases LPv_trich u v1 v2 (F.N 8) with h8 | h8 | h8
    · left
      refine v012_rim0264 F _ _ _ hu fN0 fN5 fN4 fN2 fN7 h8 h3 ?_
      exact uniP1 (fun i : ZMod 4 => zz ((![0, 2, 6, 4] : ZMod 4 → Fin 7) i))
        (inj_rim (by decide : Function.Injective (![0, 2, 6, 4] : ZMod 4 → Fin 7)) zz hzinj) o20 o62
    · by_cases hk : zz 4 < zz 0 ∧ zz 4 < zz 3 ∧ zz 6 < zz 3
      · exact Or.inr (Or.inl ⟨h3, h8, hk⟩)
      · left
        refine v012_rim02634 F _ _ _ hu fN0 fN5 (lneg_of_LPv h8) fN4 fN2 fN7 h3 ?_
        exact uniP3 (fun i : ZMod 5 => zz ((![0, 2, 6, 3, 4] : ZMod 5 → Fin 7) i))
          (inj_rim (by decide : Function.Injective (![0, 2, 6, 3, 4] : ZMod 5 → Fin 7)) zz hzinj) o20 o62 hk
    · exact (n8_ne F (zv_zero hd h8.1 h8.2.1 h8.2.2)).elim
  · rcases LPv_trich u v1 v2 (F.N 8) with h8 | h8 | h8
    · by_cases hk : zz 3 < zz 4 ∧ zz 6 < zz 4 ∧ zz 3 < zz 5
      · exact Or.inr (Or.inr ⟨h3, h8, hk⟩)
      · left
        refine v012_rim026435 F _ _ _ hu fN0 fN5 fN4 (lneg_of_LPv h3) fN2 fN7 h8 hN6 ?_
        exact uniP4 (fun i : ZMod 6 => zz ((![0, 2, 6, 4, 3, 5] : ZMod 6 → Fin 7) i))
          (inj_rim (by decide : Function.Injective (![0, 2, 6, 4, 3, 5] : ZMod 6 → Fin 7)) zz hzinj)
          o20 o62 hL hk
    · left
      refine v012_rim02635 F _ _ _ hu fN0 fN5 (lneg_of_LPv h8) (lneg_of_LPv h3) fN2 fN7 hN6 ?_
      exact uniP2 (fun i : ZMod 5 => zz ((![0, 2, 6, 3, 5] : ZMod 5 → Fin 7) i))
        (inj_rim (by decide : Function.Injective (![0, 2, 6, 3, 5] : ZMod 5 → Fin 7)) zz hzinj) o20 o62 hL
    · exact (n8_ne F (zv_zero hd h8.1 h8.2.1 h8.2.2)).elim
  · exact (n3_ne F (zv_zero hd h3.1 h3.2.1 h3.2.2)).elim

/-! ### 8. RN7 at `V025`: closure under explicit conditions, and the residue `RN7m13` -/

/-- **A380 (1a), corrected.**  On RN7 with `⟨N7,-N0⟩ > 0`: at the lex view `(V025, v1, v2)`,
`v1 = (x0 - x2) + N0`, the `BoxL2` rims close unless `⟨N4, V025⟩ ≥ 0`, or `z6 ≥ z2` (**not** automatic:
A380 omits this), or the `m13` / `m28` rims survive (`z4 < z0`, resp. `z4 > z3`, at `V025`). -/
theorem rn7_closed_W (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : RN7 x F) (hb7 : 0 < ⟪F.N 7, -F.N 0⟫) (h4W : ⟪F.N 4, V025v x F⟫ < 0)
    (hz62 : 0 < ⟪x 2 - x 6, V025v x F⟫) (hz40 : 0 < ⟪x 4 - x 0, V025v x F⟫)
    (hz43 : ⟪x 4 - x 3, V025v x F⟫ < 0) : IsRupert (univ.image x) := by
  have hch := chamber24_of_hole hCR
  have hFC := noFC hCR
  have hO : OB1 x := hCR.1
  have B := base_of_ob1 F hO
  obtain ⟨_, h7, _, _, _, _, _, hh3, _⟩ := hRN
  have hMne := B.hMpos.ne'
  have hh5 : 1 < h012 x 5 := by
    rcases l2_strict F hMne hch (fr_of_chamber hch) with h | h
    · rw [B.hh2] at h; exact h
    · linarith
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hτ := tau025_pos F hch hO hh5
  have hN0W := n0_W F hch hO hh5
  have hN2W := n2_W F hch hO hh5
  have hN5W := n5_W F hch hO hh5
  have hN7W : 0 < ⟪F.N 7, V025v x F⟫ := by rw [n7_W F h7]; exact mul_pos hτ hb7
  have hN2N0 := n2_n0_neg F hch hO hh5
  have hu : V025v x F ≠ 0 := fun h => by rw [h, inner_zero_right] at hN0W; exact lt_irrefl _ hN0W
  set W := V025v x F with hW
  set v1w : ℝ³ := (x 0 - x 2) + F.N 0 with hv1w
  have tie : ⟪x 0 - x 2, W⟫ = 0 := by
    rw [hW, diff_W F hO 2 0, B.hh0, B.hh2, B.hY02, B.hY22]; ring
  have hp : ⟪x 0 - x 2, F.N 0⟫ = 0 := by
    rw [real_inner_comm, show x 0 - x 2 = -(x 2 - x 0) by abel, inner_neg_right, B.hP0, neg_zero]
  have hpos : 0 < ⟪x 0 - x 2, x 0 - x 2⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr (hinj.ne (by decide)))
  have hv1 : ⟪x 0 - x 2, v1w⟫ = ⟪x 0 - x 2, x 0 - x 2⟫ := by
    rw [hv1w, inner_add_right, hp, add_zero]
  have hN2v : 0 < ⟪F.N 2, v1w⟫ := by
    have e : ⟪F.N 2, x 0 - x 2⟫ = 0 := by
      rw [F.inner_sub, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]; ring
    rw [hv1w, inner_add_right, e, zero_add]
    have : ⟪F.N 2, F.N 0⟫ = -⟪F.N 2, -F.N 0⟫ := by rw [inner_neg_right]; ring
    rw [this]; linarith
  have hcr : Minimality.cross W v1w ≠ 0 := by
    intro hz
    have h1 := inner_cross_cross' W v1w W (x 0 - x 2)
    rw [hz, inner_zero_left, real_inner_comm (x 0 - x 2) W, tie, (real_inner_comm (x 0 - x 2) v1w).trans hv1] at h1
    have hWW : 0 < ⟪W, W⟫ := real_inner_self_pos.mpr hu
    nlinarith [mul_pos hWW hpos]
  have hd : Minimality.det3 W v1w (Minimality.cross W v1w) ≠ 0 := by
    have : Minimality.det3 W v1w (Minimality.cross W v1w) =
        ⟪Minimality.cross W v1w, Minimality.cross W v1w⟫ := rfl
    rw [this]; exact (real_inner_self_pos.mpr hcr).ne'
  have h05 : 0 < ⟪x 5 - x 0, W⟫ := by
    rw [hW, diff_W F hO 0 5, B.hh0, B.hY02]
    have hf := x6_pos' F 5 (by simp)
    nlinarith [mul_pos B.hMpos (sub_pos.2 hh5), mul_pos hτ (mul_pos hf B.hK0)]
  have fN0 : LexPos3 (-⟪F.N 0, W⟫) (-⟪F.N 0, v1w⟫) (-⟪F.N 0, Minimality.cross W v1w⟫) :=
    Or.inl (neg_pos.2 hN0W)
  have fN2 : LexPos3 ⟪F.N 2, W⟫ ⟪F.N 2, v1w⟫ ⟪F.N 2, Minimality.cross W v1w⟫ :=
    Or.inr ⟨hN2W, Or.inl hN2v⟩
  have fN4 : LexPos3 (-⟪F.N 4, W⟫) (-⟪F.N 4, v1w⟫) (-⟪F.N 4, Minimality.cross W v1w⟫) :=
    Or.inl (neg_pos.2 h4W)
  have fN5 : LexPos3 (-⟪F.N 5, W⟫) (-⟪F.N 5, v1w⟫) (-⟪F.N 5, Minimality.cross W v1w⟫) :=
    Or.inl (neg_pos.2 hN5W)
  have fN7 : LexPos3 ⟪F.N 7, W⟫ ⟪F.N 7, v1w⟫ ⟪F.N 7, Minimality.cross W v1w⟫ := Or.inl hN7W
  have o20 : zl W v1w (Minimality.cross W v1w) (x 2) < zl W v1w (Minimality.cross W v1w) (x 0) :=
    (LPv_iff_lt _ _ _ _ _).1 (Or.inr ⟨tie, Or.inl (by rw [hv1]; exact hpos)⟩)
  have o62 : zl W v1w (Minimality.cross W v1w) (x 6) < zl W v1w (Minimality.cross W v1w) (x 2) :=
    (LPv_iff_lt _ _ _ _ _).1 (Or.inl hz62)
  have hL : zl W v1w (Minimality.cross W v1w) (x 0) < zl W v1w (Minimality.cross W v1w) (x 5) ∨
      zl W v1w (Minimality.cross W v1w) (x 3) < zl W v1w (Minimality.cross W v1w) (x 5) :=
    Or.inl ((LPv_iff_lt _ _ _ _ _).1 (Or.inl h05))
  rcases boxL2_view F hFC W v1w _ hu hd fN0 fN2 fN4 fN5 fN7 o20 o62 hL with h | ⟨_, _, hk, _⟩ | ⟨_, _, hk, _⟩
  · exact h
  · exfalso
    have h' := (LPv_iff_lt _ _ _ _ _).2 hk
    have e : ⟪x 0 - x 4, W⟫ = -⟪x 4 - x 0, W⟫ := by rw [← inner_neg_left, neg_sub]
    unfold LPv LexPos3 at h'
    rcases h' with h' | ⟨h', _⟩ <;> linarith
  · exfalso
    have h' := (LPv_iff_lt _ _ _ _ _).2 hk
    unfold LPv LexPos3 at h'
    rcases h' with h' | ⟨h', _⟩ <;> linarith

/-- **`RN7m13`**: what remains of `RN7` after the `V025` closure of A380 (1a). -/
def RN7m13 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  RN7 x F ∧ ¬ (0 < ⟪F.N 7, -F.N 0⟫ ∧ ⟪F.N 4, V025v x F⟫ < 0 ∧ 0 < ⟪x 2 - x 6, V025v x F⟫ ∧
    0 < ⟪x 4 - x 0, V025v x F⟫ ∧ ⟪x 4 - x 3, V025v x F⟫ < 0)

/-! ### 9. The corner `B1LCorner4` -/

/-- **`B1LCorner4`**: `RN7m13 ∨ RH4Slice`. -/
def B1LCorner4 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop := RN7m13 x F ∨ RH4Slice x F

theorem b1l_closed4 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hL1b : BoxL1b x F) (hc : ¬ B1LCorner4 x F) : IsRupert (univ.image x) := by
  by_contra hR
  have h3 : B1LCorner3 x F := by
    by_contra h
    exact hR (b1l_closed3 F hCR hL1b h)
  apply hc
  rcases h3 with hRN | hRH
  · left
    refine ⟨hRN, fun ⟨a, b, c, d, e⟩ => hR (rn7_closed_W F hCR hRN a b c d e)⟩
  · right
    exact rh4_slice_of F hCR hR hRH

/-- **Open corner (left), A380.** -/
def G13TieB1L_open4 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxL1b x F → (H3_num x ≤ 0 ∨ H4_num x ≤ 0) → LC012Tie x F → B1LCorner4 x F →
    G13b1 (x ∘ pi24) (sym24 F)

/-- **Open corner (right, mirror), A380.** -/
def G13TieB1R_open4 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxR1b x F → (H3_num (x ∘ pi24) ≤ 0 ∨ H4_num (x ∘ pi24) ≤ 0) →
    LC012Tie (x ∘ pi24) (sym24 F) → B1LCorner4 (x ∘ pi24) (sym24 F) → G13b1 x F

theorem g13TieB1L_of_open4 (h : G13TieB1L_open4) : Minimality.G13Tie.G13TieB1L := by
  intro x F s t hh hbox hH ht
  by_cases hc : B1LCorner4 x F
  · exact h x F s t hh hbox hH ht hc
  · exact (hh.1.2.2.2.2.2.2.2 (Or.inl (b1l_closed4 F hh.1 hbox hc))).elim

theorem g13TieB1R_of_open4 (h : G13TieB1R_open4) : Minimality.G13Tie.G13TieB1R := by
  intro x F s t hh hbox hH ht
  by_cases hc : B1LCorner4 (x ∘ pi24) (sym24 F)
  · exact h x F s t hh hbox hH ht hc
  · have hR : ¬ IsRupert (univ.image x) := fun h => hh.1.2.2.2.2.2.2.2 (Or.inl h)
    exact (hR (isRupert_of_comp_pi24 (b1l_closed4 (sym24 F) (coreRest_mirror hh.1 hR) hbox hc))).elim

/-- **Assembly 8.**  `ChainTailG13_leaf2` from the two A380 corner Props. -/
theorem chainTailG13_leaf2_of_props8 (hL : G13TieB1L_open4) (hR : G13TieB1R_open4) :
    ChainTailG13_leaf2 := by
  refine chainTailG13_leaf2_of_props2 ?_ ?_ g13TieC_proof g13TieC'_proof (g13TieB1L_of_open4 hL)
    (g13TieB1R_of_open4 hR)
  · intro x F s t hh hb _
    exact g13Props_of_b1 F hh.1 (fun h => hh.1.2.2.2.2.2.2.2 (Or.inl h)) hb
  · intro x F s t hh hb _
    have hR : ¬ IsRupert (univ.image x) := fun h => hh.1.2.2.2.2.2.2.2 (Or.inl h)
    exact g13Props_of_b1 (sym24 F) (coreRest_mirror hh.1 hR)
      (fun h => hR (isRupert_of_comp_pi24 h)) hb


end Minimality.G13Corner4Proof
