module

public import Minimality.G13Corner4
public import Minimality.W7Mid
public import Minimality.Type24ViewGen
public import Minimality.GenericLeaves
public import Minimality.TailFacetTieE04

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G13Corner5: formalization of Carbon A385 (hand): Half A of `RN7m13` at the flipped tiebreak
-/

namespace Minimality.G13Corner5Proof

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
  Minimality.BoxV012Proof Minimality.G13Corner3Proof Minimality.G13Corner4Proof Minimality.W7Mid
  Minimality.Gen

variable {x : Fin 7 → ℝ³}

/-! ### 1. Unimodality at the increasing order `z0 < z2 < z6` -/

/-- Rim `0-2-6-4` with `0` the minimum and `z2 < z6`. -/
theorem uniQ1 {α : Type*} [LinearOrder α] (f : ZMod 4 → α) (hf : Function.Injective f)
    (h01 : f 0 < f 1) (h12 : f 1 < f 2) (h03 : f 0 < f 3) : UniC f := by
  have n13 : f 1 ≠ f 3 := fun e => absurd (hf e) (by decide)
  have n23 : f 2 ≠ f 3 := fun e => absurd (hf e) (by decide)
  rcases lt_or_gt_of_ne n13 with a | a <;> rcases lt_or_gt_of_ne n23 with b | b <;> unitry4 f

set_option maxHeartbeats 8000000 in
/-- Rim `0-2-6-3-4` with `z0 < z2 < z6`, `z0 < z4 < z3`. -/
theorem uniQ3 {α : Type*} [LinearOrder α] (f : ZMod 5 → α) (hf : Function.Injective f)
    (h01 : f 0 < f 1) (h12 : f 1 < f 2) (h04 : f 0 < f 4) (h43 : f 4 < f 3) : UniC f := by
  have n13 : f 1 ≠ f 3 := fun e => absurd (hf e) (by decide)
  have n14 : f 1 ≠ f 4 := fun e => absurd (hf e) (by decide)
  have n23 : f 2 ≠ f 3 := fun e => absurd (hf e) (by decide)
  have n24 : f 2 ≠ f 4 := fun e => absurd (hf e) (by decide)
  rcases lt_or_gt_of_ne n13 with a | a <;> rcases lt_or_gt_of_ne n14 with b | b <;>
    rcases lt_or_gt_of_ne n23 with c | c <;> rcases lt_or_gt_of_ne n24 with d | d <;> unitry5 f

/-! ### 2. The view lemma -/

/-- **`BoxL2` at the increasing view (A385 (1a)).**  With `N0` lex-negative, `N2`, `N3`, `N7`
lex-positive, `N4`, `N5` lex-negative and `z0 < z2 < z6`, `z0 < z4 < z3`: `IsRupert`. -/
theorem boxA_view (F : S0xFac 9 s0x_S24 x) (u v1 v2 : ℝ³) (hu : u ≠ 0)
    (hd : Minimality.det3 u v1 v2 ≠ 0)
    (fN0 : LexPos3 (-⟪F.N 0, u⟫) (-⟪F.N 0, v1⟫) (-⟪F.N 0, v2⟫))
    (fN2 : LexPos3 ⟪F.N 2, u⟫ ⟪F.N 2, v1⟫ ⟪F.N 2, v2⟫)
    (fN4 : LexPos3 (-⟪F.N 4, u⟫) (-⟪F.N 4, v1⟫) (-⟪F.N 4, v2⟫))
    (fN5 : LexPos3 (-⟪F.N 5, u⟫) (-⟪F.N 5, v1⟫) (-⟪F.N 5, v2⟫))
    (fN7 : LexPos3 ⟪F.N 7, u⟫ ⟪F.N 7, v1⟫ ⟪F.N 7, v2⟫)
    (fN3 : LexPos3 ⟪F.N 3, u⟫ ⟪F.N 3, v1⟫ ⟪F.N 3, v2⟫)
    (o02 : zl u v1 v2 (x 0) < zl u v1 v2 (x 2)) (o26 : zl u v1 v2 (x 2) < zl u v1 v2 (x 6))
    (o04 : zl u v1 v2 (x 0) < zl u v1 v2 (x 4)) (o43 : zl u v1 v2 (x 4) < zl u v1 v2 (x 3)) :
    IsRupert (univ.image x) := by
  have hinj := Minimality.H24.SAT.inj_of_fac F
  set zz : Fin 7 → Lex (ℝ × Lex (ℝ × ℝ)) := fun i => zl u v1 v2 (x i) with hzz
  have hzinj : ∀ i j : Fin 7, zz i = zz j → i = j := fun i j h => hinj (zl_inj' hd h)
  rcases LPv_trich u v1 v2 (F.N 8) with h8 | h8 | h8
  · exact v012_rim0264 F _ _ _ hu fN0 fN5 fN4 fN2 fN7 h8 fN3
      (uniQ1 (fun i : ZMod 4 => zz ((![0, 2, 6, 4] : ZMod 4 → Fin 7) i))
        (inj_rim (by decide : Function.Injective (![0, 2, 6, 4] : ZMod 4 → Fin 7)) zz hzinj) o02 o26
        o04)
  · exact v012_rim02634 F _ _ _ hu fN0 fN5 (lneg_of_LPv h8) fN4 fN2 fN7 fN3
      (uniQ3 (fun i : ZMod 5 => zz ((![0, 2, 6, 3, 4] : ZMod 5 → Fin 7) i))
        (inj_rim (by decide : Function.Injective (![0, 2, 6, 3, 4] : ZMod 5 → Fin 7)) zz hzinj) o02 o26
        o04 o43)
  · exact (n8_ne F (zv_zero hd h8.1 h8.2.1 h8.2.2)).elim

/-! ### 3. Half A of `RN7m13` -/

/-- **A385 Half A.**  On RN7 with `⟨N7,-N0⟩ > 0`, `⟨N4,W⟩ < 0`, `⟨N3,W⟩ > 0`, `z2 < z6`
(`⟨x2-x6,W⟩ < 0`, strict), `z0 < z4 < z3` at `W = V025`: the lex view `(W, v1, v2)`,
`v1 = (x2 - x0) + N0` (so `z0 < z2`), is Rupert on the rims `0-2-6-4` / `0-2-6-3-4`. -/
theorem rn7_closed_A (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : RN7 x F) (hb7 : 0 < ⟪F.N 7, -F.N 0⟫) (h4W : ⟪F.N 4, V025v x F⟫ < 0)
    (h3W : 0 < ⟪F.N 3, V025v x F⟫)
    (hz26 : ⟪x 2 - x 6, V025v x F⟫ < 0) (hz40 : 0 < ⟪x 4 - x 0, V025v x F⟫)
    (hz43 : ⟪x 4 - x 3, V025v x F⟫ < 0) : IsRupert (univ.image x) := by
  have hch := chamber24_of_hole hCR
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
  set v1w : ℝ³ := (x 2 - x 0) + F.N 0 with hv1w
  have tie : ⟪x 2 - x 0, W⟫ = 0 := by
    rw [hW, diff_W F hO 0 2, B.hh0, B.hh2, B.hY02, B.hY22]; ring
  have hp : ⟪x 2 - x 0, F.N 0⟫ = 0 := by
    rw [real_inner_comm, B.hP0]
  have hpos : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr (hinj.ne (by decide)))
  have hv1 : ⟪x 2 - x 0, v1w⟫ = ⟪x 2 - x 0, x 2 - x 0⟫ := by
    rw [hv1w, inner_add_right, hp, add_zero]
  have hN2v : 0 < ⟪F.N 2, v1w⟫ := by
    have e : ⟪F.N 2, x 2 - x 0⟫ = 0 := by
      rw [F.inner_sub, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]; ring
    rw [hv1w, inner_add_right, e, zero_add]
    have : ⟪F.N 2, F.N 0⟫ = -⟪F.N 2, -F.N 0⟫ := by rw [inner_neg_right]; ring
    rw [this]; linarith
  have hcr : Minimality.cross W v1w ≠ 0 := by
    intro hz
    have h1 := inner_cross_cross' W v1w W (x 2 - x 0)
    rw [hz, inner_zero_left, real_inner_comm (x 2 - x 0) W, tie, (real_inner_comm (x 2 - x 0) v1w).trans hv1] at h1
    have hWW : 0 < ⟪W, W⟫ := real_inner_self_pos.mpr hu
    nlinarith [mul_pos hWW hpos]
  have hd : Minimality.det3 W v1w (Minimality.cross W v1w) ≠ 0 := by
    have : Minimality.det3 W v1w (Minimality.cross W v1w) =
        ⟪Minimality.cross W v1w, Minimality.cross W v1w⟫ := rfl
    rw [this]; exact (real_inner_self_pos.mpr hcr).ne'
  have fN0 : LexPos3 (-⟪F.N 0, W⟫) (-⟪F.N 0, v1w⟫) (-⟪F.N 0, Minimality.cross W v1w⟫) :=
    Or.inl (neg_pos.2 hN0W)
  have fN2 : LexPos3 ⟪F.N 2, W⟫ ⟪F.N 2, v1w⟫ ⟪F.N 2, Minimality.cross W v1w⟫ :=
    Or.inr ⟨hN2W, Or.inl hN2v⟩
  have fN4 : LexPos3 (-⟪F.N 4, W⟫) (-⟪F.N 4, v1w⟫) (-⟪F.N 4, Minimality.cross W v1w⟫) :=
    Or.inl (neg_pos.2 h4W)
  have fN5 : LexPos3 (-⟪F.N 5, W⟫) (-⟪F.N 5, v1w⟫) (-⟪F.N 5, Minimality.cross W v1w⟫) :=
    Or.inl (neg_pos.2 hN5W)
  have fN7 : LexPos3 ⟪F.N 7, W⟫ ⟪F.N 7, v1w⟫ ⟪F.N 7, Minimality.cross W v1w⟫ := Or.inl hN7W
  have fN3 : LexPos3 ⟪F.N 3, W⟫ ⟪F.N 3, v1w⟫ ⟪F.N 3, Minimality.cross W v1w⟫ := Or.inl h3W
  have o02 : zl W v1w (Minimality.cross W v1w) (x 0) < zl W v1w (Minimality.cross W v1w) (x 2) :=
    (LPv_iff_lt _ _ _ _ _).1 (Or.inr ⟨tie, Or.inl (by rw [hv1]; exact hpos)⟩)
  have o26 : zl W v1w (Minimality.cross W v1w) (x 2) < zl W v1w (Minimality.cross W v1w) (x 6) :=
    (LPv_iff_lt _ _ _ _ _).1 (Or.inl (by rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_left]; linarith))
  have o04 : zl W v1w (Minimality.cross W v1w) (x 0) < zl W v1w (Minimality.cross W v1w) (x 4) :=
    (LPv_iff_lt _ _ _ _ _).1 (Or.inl hz40)
  have o43 : zl W v1w (Minimality.cross W v1w) (x 4) < zl W v1w (Minimality.cross W v1w) (x 3) :=
    (LPv_iff_lt _ _ _ _ _).1 (Or.inl (by rw [show x 3 - x 4 = -(x 4 - x 3) by abel, inner_neg_left]; linarith))
  exact boxA_view F W v1w _ hu hd fN0 fN2 fN4 fN5 fN7 fN3 o02 o26 o04 o43

/-! ### 4. The circle-236 view on the RH4 slice (A385 section 2) -/

theorem w7g (u : ℝ³) (t : ℝ) :
    ⟪u, w7 x t⟫ = ⟪u, x 0 - x 1⟫ + t * ⟪u, x 2 - x 1⟫ + (omega3 x - t) * ⟪u, x 6 - x 1⟫ := by
  simp [w7, inner_add_right, real_inner_smul_right]

theorem zg0 (t : ℝ) :
    ⟪x 0 - x 1, w7 x t⟫ = Gm x 0 0 + t * Gm x 0 1 + (omega3 x - t) * Gm x 0 2 := by
  rw [w7g]
  simp only [Gm, frameGram, Matrix.of_apply, Function.comp_apply, Fin.succ_zero_eq_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem zg2 (t : ℝ) :
    ⟪x 2 - x 1, w7 x t⟫ = Gm x 0 1 + t * Gm x 1 1 + (omega3 x - t) * Gm x 1 2 := by
  have hs01 : Gm x 1 0 = Gm x 0 1 := by
    simpa [Gm] using (congr_fun (congr_fun (Gm_symm x) 1) 0).symm
  rw [w7g]
  change Gm x 1 0 + t * Gm x 1 1 + (omega3 x - t) * Gm x 1 2 = _
  rw [hs01]

theorem zg6 (t : ℝ) :
    ⟪x 6 - x 1, w7 x t⟫ = Gm x 0 2 + t * Gm x 1 2 + (omega3 x - t) * Gm x 2 2 := by
  have hs02 : Gm x 2 0 = Gm x 0 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Gm_symm x) 2) 0).symm
  have hs12 : Gm x 2 1 = Gm x 1 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Gm_symm x) 2) 1).symm
  rw [w7g]
  change Gm x 2 0 + t * Gm x 2 1 + (omega3 x - t) * Gm x 2 2 = _
  rw [hs02, hs12]

theorem p3pos (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 0 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  rw [show Yf x 3 0 = oblX0 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)

theorem p4pos (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 4 0 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 4
  rw [show Yf x 4 0 = oblX0 x 4 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := 4) (by decide)

/-- `z4 = a z0 + b z2 + c z6` on the circle. -/
theorem zt4_eq (F : S0xFac 9 s0x_S24 x) (t : ℝ) :
    zt x t 4 = Yf x 4 0 * zt x t 0 + Yf x 4 1 * zt x t 2 + Yf x 4 2 * zt x t 6 := by
  unfold zt
  rw [frame_vec F 4]
  simp only [inner_add_left, real_inner_smul_left]

theorem zt1_eq (t : ℝ) : zt x t 1 = 0 := by simp [zt]

/-- **The automatic inequalities (A385 section 2).**  On the `g02 = g12 = 0`, `N7 < 0` slice, for every
`t > omega3`: `0 = z1 < z2`, `z0 < z2`, `z4 < z2` (the last with `a + b <= 1`). -/
theorem rh4_z_facts (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hg02 : Gm x 0 2 = 0) (hg12 : Gm x 1 2 = 0)
    (hN7 : ⟪F.N 7, V012 x⟫ < 0) (hab : Yf x 4 0 + Yf x 4 1 ≤ 1) {t : ℝ} (ht : omega3 x < t) :
    0 < zt x t 2 ∧ zt x t 0 < zt x t 2 ∧ zt x t 4 < zt x t 2 := by
  obtain ⟨hA, hB, hM, -⟩ := v012_pos_of_ob1 F hO
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hg00 : 0 < Gm x 0 0 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr (sub_ne_zero.mpr (hinj.ne (show (0 : Fin 7) ≠ 1 by decide)))
  have hg11 : 0 < Gm x 1 1 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr (sub_ne_zero.mpr (hinj.ne (show (2 : Fin 7) ≠ 1 by decide)))
  have hg22 : 0 < Gm x 2 2 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr (sub_ne_zero.mpr (hinj.ne (show (6 : Fin 7) ≠ 1 by decide)))
  have hk7 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  have hs : (Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1) < 0 := by
    rw [n7_v012_eq F] at hN7
    by_contra h; push Not at h
    exact absurd hN7 (not_lt.2 (mul_nonneg hk7.le h))
  have z0e : zt x t 0 = Gm x 0 0 + t * Gm x 0 1 := by unfold zt; rw [zg0, hg02]; ring
  have z2e : zt x t 2 = Gm x 0 1 + t * Gm x 1 1 := by unfold zt; rw [zg2, hg12]; ring
  have z6e : zt x t 6 = (omega3 x - t) * Gm x 2 2 := by unfold zt; rw [zg6, hg02, hg12]; ring
  have htA : 0 < t * (Gm x 1 1 - Gm x 0 1) - (Gm x 0 0 - Gm x 0 1) := by
    nlinarith [mul_pos (sub_pos.2 ht) hA]
  have h20 : zt x t 0 < zt x t 2 := by rw [z0e, z2e]; linarith
  have h2pos : 0 < zt x t 2 := by
    by_contra h; push Not at h
    rw [z2e] at h
    have key : (Gm x 0 1 + t * Gm x 1 1) * (Gm x 1 1 - Gm x 0 1) =
        (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) +
          Gm x 1 1 * (t * (Gm x 1 1 - Gm x 0 1) - (Gm x 0 0 - Gm x 0 1)) := by ring
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hA.le, mul_pos hg11 htA]
  refine ⟨h2pos, h20, ?_⟩
  have ha := p4pos F
  have hc := x6_pos' F 4 (by simp)
  have z6neg : zt x t 6 < 0 := by rw [z6e]; exact mul_neg_of_neg_of_pos (by linarith) hg22
  rw [zt4_eq F t]
  nlinarith [mul_pos ha (sub_pos.2 h20), mul_pos hc (neg_pos.2 z6neg),
    mul_nonneg (sub_nonneg.2 hab) h2pos.le]

theorem trip_ne (F : S0xFac 9 s0x_S24 x) {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) {i j : Fin 7} (hij : i ≠ j) :
    ((⟪x i, w7 x t⟫, ⟪x i, w7v1 x ε⟫, ⟪x i, -(w7v2 x)⟫) : ℝ × ℝ × ℝ) ≠
      (⟪x j, w7 x t⟫, ⟪x j, w7v1 x ε⟫, ⟪x j, -(w7v2 x)⟫) := by
  intro h
  apply hij
  apply Minimality.H24.SAT.inj_of_fac F
  simp only [Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2⟩ := h
  have e0 : ⟪x i - x j, w7 x t⟫ = 0 := by rw [inner_sub_left, h0]; ring
  have e1 : ⟪x i - x j, w7v1 x ε⟫ = 0 := by rw [inner_sub_left, h1]; ring
  have e2 : ⟪x i - x j, w7v2 x⟫ = 0 := by
    rw [inner_sub_left]; rw [inner_neg_right, inner_neg_right] at h2; linarith
  set p := x i - x j with hpdef
  have eu : ⟪p, w7 x t⟫ = ⟪p, x 0 - x 1⟫ + t * ⟪p, x 2 - x 1⟫ + (omega3 x - t) * ⟪p, x 6 - x 1⟫ := by
    simp [w7, inner_add_right, real_inner_smul_right]
  have ev1 : ⟪p, w7v1 x ε⟫ = ε * (⟪p, x 2 - x 1⟫ - ⟪p, x 6 - x 1⟫) := by
    rw [w7v1, real_inner_smul_right, show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel,
      inner_sub_right]
  have ev2 : ⟪p, w7v2 x⟫ = ⟪p, x 2 - x 1⟫ + ⟪p, x 6 - x 1⟫ := by
    rw [w7v2, inner_add_right]
  rw [ev1] at e1
  rw [ev2] at e2
  rw [eu] at e0
  have hd : ⟪p, x 2 - x 1⟫ - ⟪p, x 6 - x 1⟫ = 0 := by
    rcases mul_eq_zero.mp e1 with h | h
    · exact absurd h hε
    · exact h
  have P1 : ⟪p, x 2 - x 1⟫ = 0 := by linarith
  have P2 : ⟪p, x 6 - x 1⟫ = 0 := by linarith
  have P0 : ⟪p, x 0 - x 1⟫ = 0 := by rw [P1, P2] at e0; linarith
  have hp : p = (Yf x i 0 - Yf x j 0) • (x 0 - x 1) + (Yf x i 1 - Yf x j 1) • (x 2 - x 1) +
      (Yf x i 2 - Yf x j 2) • (x 6 - x 1) := by
    have e1 := frame_vec F i
    have e2 := frame_vec F j
    calc p = (x i - x 1) - (x j - x 1) := by rw [hpdef]; abel
      _ = _ := by rw [e1, e2]; module
  have hpp : ⟪p, p⟫ = 0 := by
    calc ⟪p, p⟫ = ⟪p, (Yf x i 0 - Yf x j 0) • (x 0 - x 1) + (Yf x i 1 - Yf x j 1) • (x 2 - x 1) +
        (Yf x i 2 - Yf x j 2) • (x 6 - x 1)⟫ := by rw [← hp]
      _ = 0 := by
        simp only [inner_add_right, real_inner_smul_right, P0, P1, P2]; ring
  have := inner_self_eq_zero.mp hpp
  rw [hpdef] at this
  exact sub_eq_zero.mp this

/-- Rim `0-1-2-3-4`. -/
def c01234r : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
theorem c01234r_inj : Function.Injective c01234r := by decide
theorem cyc01234r : S0xCycUD s0x_S24 c01234r {0, 2, 3, 6} {1, 4, 5, 7, 8} := by decide

theorem lt0_of_zt {t : ℝ} {a c : Fin 7} (h : zt x t a < zt x t c) : ⟪x a, w7 x t⟫ < ⟪x c, w7 x t⟫ := by
  unfold zt at h; rw [inner_sub_left, inner_sub_left] at h; linarith

/-- **A385 section 2 closer (strict form).**  On the `g02 = g12 = 0`, `N7 < 0` slice, the lex view
`(w7 t, eps (x2 - x6), -(E1 + E2))` is Rupert on the rim `0-1-2-3-4` as soon as `t > max(o3, t8)`,
`N3 . w7 t > 0`, `z2 <= z3`, and `0` is not a peak (`z0 < z1`, or `z0 < z4`, or `z0 = z4` broken by
`eps`). -/
theorem rh4_w7_close (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x)
    (hg02 : Gm x 0 2 = 0) (hg12 : Gm x 1 2 = 0) (hN7 : ⟪F.N 7, V012 x⟫ < 0)
    (hab : Yf x 4 0 + Yf x 4 1 ≤ 1) {t ε : ℝ} (hε : ε ≠ 0) (ht3 : omega3 x < t) (ht8 : t8 x < t)
    (hN3 : 0 < ⟪F.N 3, w7 x t⟫) (h23 : zt x t 2 ≤ zt x t 3)
    (h0 : zt x t 0 < 0 ∨ zt x t 0 < zt x t 4 ∨
      (zt x t 0 = zt x t 4 ∧ ε * ⟪x 0 - x 4, x 2 - x 6⟫ < 0)) :
    IsRupert (univ.image x) := by
  obtain ⟨hz2, hz02, hz42⟩ := rh4_z_facts F hO hg02 hg12 hN7 hab ht3
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hom := hC.1
  have ht2 : t2 x < t := lt_trans (t2_lt_o3 hC) ht3
  have ht4 : t4 x < t := lt_of_le_of_lt (t4_le_t2 hC) ht2
  have ht6 : t6 x < t := by
    have h1 := t8_sub_t6 F
    have h2 : 0 < 1 / Yf x 3 0 := one_div_pos.2 (p3pos F)
    linarith
  have hN0 : 0 < ⟪F.N 0, w7 x t⟫ := by
    rw [w7_f0]; exact mul_pos_of_neg_of_neg (by linarith) (F.neg 0 6 (by decide))
  have hN1 := w7_f1_neg F (by linarith : 0 < t)
  have hN2 := w7_f2_pos F hC ht2
  have hN4 := w7_f4_neg F hC ht4
  have hN5 := w7_f5_neg F t
  have hN6 := w7_f6_pos F ht6
  have hN8 : ⟪F.N 8, w7 x t⟫ < 0 := by
    rw [w7_f8]; exact mul_neg_of_pos_of_neg (neg_pos.2 (F.neg 8 2 (by decide))) (by linarith)
  refine lexAny_isRupert F hinj ⟨5, inferInstance, c01234r, {0, 2, 3, 6}, {1, 4, 5, 7, 8}, w7 x t,
    w7v1 x ε, -(w7v2 x), by norm_num, c01234r_inj, cyc01234r, ?_, ?_, ?_⟩
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact Or.inl hN0
    · exact Or.inl hN2
    · exact Or.inl hN3
    · exact Or.inl hN6
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 hN1)
    · exact Or.inl (neg_pos.2 hN4)
    · exact Or.inl (neg_pos.2 hN5)
    · refine Or.inr ⟨by rw [w7_f7 F t, neg_zero], Or.inr ⟨by rw [w7v1_n7 F ε, neg_zero], ?_⟩⟩
      rw [inner_neg_right, neg_neg]; exact w7v2_n7 F
    · exact Or.inl (neg_pos.2 hN8)
  · have l23 := TailFacetTieE04.lexLt3_or_of_ne (trip_ne F hε t (show (2 : Fin 7) ≠ 3 by decide))
    have l12 : LexCell.LexLt3 (⟪x 1, w7 x t⟫, ⟪x 1, w7v1 x ε⟫, ⟪x 1, -(w7v2 x)⟫)
        (⟪x 2, w7 x t⟫, ⟪x 2, w7v1 x ε⟫, ⟪x 2, -(w7v2 x)⟫) :=
      Or.inl (sub_pos.2 (lt0_of_zt (by rw [zt1_eq]; exact hz2)))
    have l43 : LexCell.LexLt3 (⟪x 4, w7 x t⟫, ⟪x 4, w7v1 x ε⟫, ⟪x 4, -(w7v2 x)⟫)
        (⟪x 3, w7 x t⟫, ⟪x 3, w7v1 x ε⟫, ⟪x 3, -(w7v2 x)⟫) :=
      Or.inl (sub_pos.2 (lt0_of_zt (lt_of_lt_of_le hz42 h23)))
    have l0 : LexCell.LexLt3 (⟪x 0, w7 x t⟫, ⟪x 0, w7v1 x ε⟫, ⟪x 0, -(w7v2 x)⟫)
        (⟪x 1, w7 x t⟫, ⟪x 1, w7v1 x ε⟫, ⟪x 1, -(w7v2 x)⟫) ∨
      LexCell.LexLt3 (⟪x 0, w7 x t⟫, ⟪x 0, w7v1 x ε⟫, ⟪x 0, -(w7v2 x)⟫)
        (⟪x 4, w7 x t⟫, ⟪x 4, w7v1 x ε⟫, ⟪x 4, -(w7v2 x)⟫) := by
      rcases h0 with h | h | ⟨h, h'⟩
      · exact Or.inl (Or.inl (sub_pos.2 (lt0_of_zt (by rw [zt1_eq]; exact h))))
      · exact Or.inr (Or.inl (sub_pos.2 (lt0_of_zt h)))
      · refine Or.inr (Or.inr ⟨?_, Or.inl ?_⟩)
        · have : ⟪x 0, w7 x t⟫ = ⟪x 4, w7 x t⟫ := by
            unfold zt at h; rw [inner_sub_left, inner_sub_left] at h; linarith
          show ⟪x 4, w7 x t⟫ - ⟪x 0, w7 x t⟫ = 0
          linarith
        · show 0 < ⟪x 4, w7v1 x ε⟫ - ⟪x 0, w7v1 x ε⟫
          rw [← inner_sub_left, show x 4 - x 0 = -(x 0 - x 4) by abel, inner_neg_left, w7v1,
            real_inner_smul_right]
          nlinarith
    exact T24.ViewGen.robUniLex_of_cnf _ [[(1, 2)], [(4, 3)], [(0, 1), (0, 4)], [(2, 3), (3, 2)]]
      ⟨l12, l43, l0, l23⟩ (by decide)

/-- **The good set on the RH4 slice (A385 `t32` / `t04` views).** -/
def RH4Good (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ t ε : ℝ, ε ≠ 0 ∧ omega3 x < t ∧ t8 x < t ∧ 0 < ⟪F.N 3, w7 x t⟫ ∧ zt x t 2 ≤ zt x t 3 ∧
    (zt x t 0 < 0 ∨ zt x t 0 < zt x t 4 ∨ (zt x t 0 = zt x t 4 ∧ ε * ⟪x 0 - x 4, x 2 - x 6⟫ < 0))

theorem rh4_closed_of_good (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x)
    (hS : RH4Slice x F) (hG : RH4Good x F) : IsRupert (univ.image x) := by
  obtain ⟨hab, g02, g12, -, hN7, -⟩ := hS
  obtain ⟨t, ε, hε, h3, h8, hN3, h23, h0⟩ := hG
  exact rh4_w7_close F hO hC g02 g12 hN7 hab.le hε h3 h8 hN3 h23 h0

/-- **`RH4Rem`**: the RH4 slice minus the good set. -/
def RH4Rem (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop := RH4Slice x F ∧ ¬ RH4Good x F

/-! ### 5. The corner `B1LCorner5` and the assembly -/

/-- **`RN7m13_5`**: what remains of `RN7m13` after Half A (A385 (1a)). -/
def RN7m13_5 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  RN7m13 x F ∧ ¬ (0 < ⟪F.N 7, -F.N 0⟫ ∧ ⟪F.N 4, V025v x F⟫ < 0 ∧ 0 < ⟪F.N 3, V025v x F⟫ ∧
    ⟪x 2 - x 6, V025v x F⟫ < 0 ∧ 0 < ⟪x 4 - x 0, V025v x F⟫ ∧ ⟪x 4 - x 3, V025v x F⟫ < 0)

/-- **Half B (A385 (1b)).**  Under the side conditions `⟨N7,-N0⟩ > 0`, `⟨N4,W⟩ < 0`, `⟨N3,W⟩ > 0`,
`z4 < z3`, what is left of `RN7m13_5` has `z4 <= z0` (Half B) or the tie `z2 = z6`. -/
theorem rn7m13_5_split {F : S0xFac 9 s0x_S24 x} (hh : RN7m13_5 x F) (hb7 : 0 < ⟪F.N 7, -F.N 0⟫)
    (h4W : ⟪F.N 4, V025v x F⟫ < 0) (h3W : 0 < ⟪F.N 3, V025v x F⟫)
    (hz43 : ⟪x 4 - x 3, V025v x F⟫ < 0) :
    ⟪x 4 - x 0, V025v x F⟫ ≤ 0 ∨ ⟪x 2 - x 6, V025v x F⟫ = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨h40, h26⟩ := hc
  rcases lt_or_gt_of_ne h26 with h | h
  · exact hh.2 ⟨hb7, h4W, h3W, h, h40, hz43⟩
  · exact hh.1.2 ⟨hb7, h4W, h, h40, hz43⟩

/-- **`B1LCorner5`**: `RN7m13_5 ∨ RH4Rem`. -/
def B1LCorner5 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop := RN7m13_5 x F ∨ RH4Rem x F

theorem b1l_closed5 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hL1b : BoxL1b x F) (hc : ¬ B1LCorner5 x F) : IsRupert (univ.image x) := by
  by_contra hR
  have h4 : B1LCorner4 x F := by
    by_contra h
    exact hR (b1l_closed4 F hCR hL1b h)
  apply hc
  rcases h4 with hrn | hrh
  · left
    exact ⟨hrn, fun ⟨a, b, c, d, e, f⟩ => hR (rn7_closed_A F hCR hrn.1 a b c d e f)⟩
  · right
    exact ⟨hrh, fun hG => hR (rh4_closed_of_good F hCR.1 (cbarIn_of_coreRestDomain hCR) hrh hG)⟩

/-- **Open corner (left), A385.** -/
def G13TieB1L_open5 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxL1b x F → (H3_num x ≤ 0 ∨ H4_num x ≤ 0) → LC012Tie x F → B1LCorner5 x F →
    G13b1 (x ∘ pi24) (sym24 F)

/-- **Open corner (right, mirror), A385.** -/
def G13TieB1R_open5 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxR1b x F → (H3_num (x ∘ pi24) ≤ 0 ∨ H4_num (x ∘ pi24) ≤ 0) →
    LC012Tie (x ∘ pi24) (sym24 F) → B1LCorner5 (x ∘ pi24) (sym24 F) → G13b1 x F

theorem open4_of_open5L (h : G13TieB1L_open5) : G13TieB1L_open4 := by
  intro x F s t hh hbox hH ht hc4
  by_cases hc : B1LCorner5 x F
  · exact h x F s t hh hbox hH ht hc
  · exact (hh.1.2.2.2.2.2.2.2 (Or.inl (b1l_closed5 F hh.1 hbox hc))).elim

theorem open4_of_open5R (h : G13TieB1R_open5) : G13TieB1R_open4 := by
  intro x F s t hh hbox hH ht hc4
  by_cases hc : B1LCorner5 (x ∘ pi24) (sym24 F)
  · exact h x F s t hh hbox hH ht hc
  · have hR : ¬ IsRupert (univ.image x) := fun h => hh.1.2.2.2.2.2.2.2 (Or.inl h)
    exact (hR (isRupert_of_comp_pi24 (b1l_closed5 (sym24 F) (coreRest_mirror hh.1 hR) hbox hc))).elim

/-- **Assembly 9.**  `ChainTailG13_leaf2` from the two A385 corner Props. -/
theorem chainTailG13_leaf2_of_props9 (hL : G13TieB1L_open5) (hR : G13TieB1R_open5) :
    ChainTailG13_leaf2 :=
  chainTailG13_leaf2_of_props8 (open4_of_open5L hL) (open4_of_open5R hR)

end Minimality.G13Corner5Proof
