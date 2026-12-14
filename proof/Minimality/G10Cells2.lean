module

public import Minimality.G10T246

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.G10Cells2

open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.ChainAssembly Minimality.W7Circle Minimality.W7Mid Minimality.W6Circle Minimality.G10Core2
  Minimality.G10DUWire Minimality.G10Core5 Minimality.TriView246 Minimality.G13Assembly2
  Minimality.RimBridge24 Minimality.TailK2Close Minimality.T24.ViewGen Minimality.G10T246
  Minimality.W6Views Minimality.G10Core1 Minimality.G10Core4 Minimality.G13ViewA2 Minimality.G13TieProof

variable {x : Fin 7 → ℝ³}

/-! ## 1. `hpos`: `o3 (d - 1) <= e + f` is a chamber fact (`L2 <= L1` of `NoCellIneqs`) -/

theorem hpos_of_hole (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) :
    omega3 x * (Yf x 5 0 - 1) ≤ Yf x 5 1 + Yf x 5 2 := by
  have Ch := chamber24_of_hole hCR
  have hc := Ch.cham
  have nc := Ch.noCell.1.2.2.2.2.2.1
  simp only [Minimality.NoCell24.L1, Minimality.NoCell24.L2, Minimality.NoCell24.Cfg.p,
    Minimality.NoCell24.Cfg.q, Minimality.NoCell24.Cfg.r, Minimality.NoCell24.cfgY] at nc
  have hp := hc.pa3
  have e3 : Yf x 3 1 + Yf x 3 2 - omega3 x * Yf x 3 0 = 1 := hc.e3
  have nc' : (Yf x 3 1 - 1) * (Yf x 5 0 - 1) - Yf x 3 0 * Yf x 5 1 ≤
      Yf x 3 0 * Yf x 5 2 - Yf x 3 2 * (Yf x 5 0 - 1) := by
    have h1 : 1 + s * (Yf x 4 0 - 1) + t * (Yf x 5 0 - 1) = Yf x 3 0 := by linarith [hc.qa]
    have h2 : s * Yf x 4 1 + t * Yf x 5 1 = Yf x 3 1 := hc.qb.symm
    have h3 : s * Yf x 4 2 + t * Yf x 5 2 = Yf x 3 2 := hc.qc.symm
    rw [h1, h2, h3] at nc
    exact nc
  have eq : Yf x 3 0 * (omega3 x * (Yf x 5 0 - 1) - (Yf x 5 1 + Yf x 5 2)) =
      ((Yf x 3 1 - 1) * (Yf x 5 0 - 1) - Yf x 3 0 * Yf x 5 1) -
        (Yf x 3 0 * Yf x 5 2 - Yf x 3 2 * (Yf x 5 0 - 1)) := by
    linear_combination (-(Yf x 5 0 - 1)) * e3
  have hp' : 0 < Yf x 3 0 := hp
  by_contra hcon
  push Not at hcon
  nlinarith [mul_pos hp' (sub_pos.2 hcon)]

/-! ## 2. The sign `z0 - z1`, `z6 - z1` at `w6(0)` for `q < 1` -/

theorem zt6_eq (x : Fin 7 → ℝ³) (u : ℝ) (i : Fin 7) :
    zt6 x u i = ⟪x i, w6 x u⟫ - ⟪x 1, w6 x u⟫ := by
  unfold zt6; rw [inner_sub_left]

theorem zt6_le_of_zv_lt {u : ℝ} {i j : Fin 7} (h : zv x u i < zv x u j) : zt6 x u i ≤ zt6 x u j := by
  by_contra hc
  push Not at hc
  exact lt_asymm h (zv_lt_of_zt6 hc)

theorem key_one (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hq : Yf x 3 1 < 1) :
    0 < Yf x 3 0 * zt6 x 0 0 + Yf x 3 2 * zt6 x 0 6 := by
  have hE := frameE_det_ne_of_fac F
  have p0 := yf3_0_pos' F
  have p2 := yf3_2_pos' F
  obtain ⟨h01, h02, h12⟩ := hO
  have hw : (![Yf x 3 0, 0, Yf x 3 2] : Fin 3 → ℝ) ≠ 0 := by
    intro h; have := congrFun h 0; simp at this; linarith
  have h := Minimality.CoverOB1.frameGram_quad x 1 0 2 6 hE _ hw
  simp [Fin.sum_univ_three, Minimality.CoverOB1.frameGram] at h
  have c := real_inner_comm (x 0 - x 1) (x 6 - x 1)
  have c01 := real_inner_comm (x 0 - x 1) (x 2 - x 1)
  have c12 := real_inner_comm (x 2 - x 1) (x 6 - x 1)
  have e0 : zt6 x 0 0 = Yf x 3 0 * ⟪x 0 - x 1, x 0 - x 1⟫ + (Yf x 3 1 - 1) * ⟪x 0 - x 1, x 2 - x 1⟫ +
      Yf x 3 2 * ⟪x 0 - x 1, x 6 - x 1⟫ := by
    unfold zt6; rw [w6_frame F 0]
    simp only [inner_add_right, real_inner_smul_right]; ring
  have e6 : zt6 x 0 6 = Yf x 3 0 * ⟪x 6 - x 1, x 0 - x 1⟫ + (Yf x 3 1 - 1) * ⟪x 6 - x 1, x 2 - x 1⟫ +
      Yf x 3 2 * ⟪x 6 - x 1, x 6 - x 1⟫ := by
    unfold zt6; rw [w6_frame F 0]
    simp only [inner_add_right, real_inner_smul_right]; ring
  rw [c] at h
  rw [e0, e6, c, c12, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  nlinarith [h, mul_nonneg (mul_nonneg (sub_nonneg.2 hq.le) p0.le) (neg_nonneg.2 h01),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hq.le) p2.le) (neg_nonneg.2 h12)]

/-! ## 3. Injectivity of the lex heights `zv x 0` -/

theorem zv_ne (F : S0xFac 9 s0x_S24 x) {i j : Fin 7} (hij : i ≠ j) : zv x 0 i ≠ zv x 0 j := by
  intro h
  apply hij
  apply Minimality.H24.SAT.inj_of_fac F
  unfold zv zl at h
  have h' := toLex_inj.mp h
  rw [Prod.mk.injEq] at h'
  have h'' := toLex_inj.mp h'.2
  rw [Prod.mk.injEq] at h''
  have e0 : ⟪x i - x j, w6 x 0⟫ = 0 := by rw [inner_sub_left, h'.1]; ring
  have e1 : ⟪x i - x j, x 1 - x 3⟫ = 0 := by rw [inner_sub_left, h''.1]; ring
  have e2 : ⟪x i - x j, x 6 - x 1⟫ = 0 := by rw [inner_sub_left, h''.2]; ring
  set p := x i - x j with hpdef
  have hp3 : x 1 - x 3 = -(Yf x 3 0 • (x 0 - x 1) + Yf x 3 1 • (x 2 - x 1) + Yf x 3 2 • (x 6 - x 1)) := by
    rw [← frame_vec F 3]; abel
  have ew : ⟪p, w6 x 0⟫ = Yf x 3 0 * ⟪p, x 0 - x 1⟫ + (Yf x 3 1 - 1) * ⟪p, x 2 - x 1⟫ +
      Yf x 3 2 * ⟪p, x 6 - x 1⟫ := by
    rw [w6_frame F 0]
    simp only [inner_add_right, real_inner_smul_right]; ring
  have e3 : ⟪p, x 1 - x 3⟫ = -(Yf x 3 0 * ⟪p, x 0 - x 1⟫ + Yf x 3 1 * ⟪p, x 2 - x 1⟫ +
      Yf x 3 2 * ⟪p, x 6 - x 1⟫) := by
    rw [hp3, inner_neg_right]
    simp only [inner_add_right, real_inner_smul_right]
  have P2 : ⟪p, x 6 - x 1⟫ = 0 := e2
  have P1 : ⟪p, x 2 - x 1⟫ = 0 := by rw [ew, P2] at e0; rw [e3, P2] at e1; linarith
  have P0 : ⟪p, x 0 - x 1⟫ = 0 := by
    have p0 := yf3_0_pos' F
    rw [ew, P2, P1] at e0
    rcases mul_eq_zero.mp (show Yf x 3 0 * ⟪p, x 0 - x 1⟫ = 0 by linarith) with h0 | h0
    · exact absurd h0 p0.ne'
    · exact h0
  have hp : p = (Yf x i 0 - Yf x j 0) • (x 0 - x 1) + (Yf x i 1 - Yf x j 1) • (x 2 - x 1) +
      (Yf x i 2 - Yf x j 2) • (x 6 - x 1) := by
    have e1' := frame_vec F i
    have e2' := frame_vec F j
    calc p = (x i - x 1) - (x j - x 1) := by rw [hpdef]; abel
      _ = _ := by rw [e1', e2']; module
  have hpp : ⟪p, p⟫ = 0 := by
    calc ⟪p, p⟫ = ⟪p, (Yf x i 0 - Yf x j 0) • (x 0 - x 1) + (Yf x i 1 - Yf x j 1) • (x 2 - x 1) +
        (Yf x i 2 - Yf x j 2) • (x 6 - x 1)⟫ := by rw [← hp]
      _ = 0 := by
        simp only [inner_add_right, real_inner_smul_right, P0, P1, P2]; ring
  have := inner_self_eq_zero.mp hpp
  rw [hpdef] at this
  exact sub_eq_zero.mp this

/-! ## 4. Pattern II at an edge-on view (self-dot), general `w` -/

theorem patII_gen (F : S0xFac 9 s0x_S24 x) (w : ℝ³) (hw : w ≠ 0) (hN3 : 0 ≤ ⟪F.N 3, w⟫)
    (hN6 : ⟪F.N 6, w⟫ ≤ 0) (hN7 : ⟪F.N 7, w⟫ = 0) (hz : ⟪x 0, w⟫ ≤ ⟪x 5, w⟫)
    (hpos : 0 ≤ omega3 x * (1 - Yf x 5 0) + Yf x 5 1 + Yf x 5 2) :
    ¬ (⟪x 3, w⟫ ≤ ⟪x 5, w⟫ ∧ ⟪x 3, w⟫ ≤ ⟪x 6, w⟫) := by
  rintro ⟨h35, h36⟩
  obtain ⟨a5, a6, a0, hw'⟩ := utr_span F w
  obtain ⟨⟨p71, p72, p73⟩, ⟨p31, p32, p33⟩, ⟨p61, p62, p63⟩⟩ := utr_pair F
  have d7 : 0 < -F.f 7 (x 5) := neg_pos.2 (F.neg 7 5 (by decide))
  have d3 : 0 < -F.f 3 (x 6) := neg_pos.2 (F.neg 3 6 (by decide))
  have d6 : 0 < -F.f 6 (x 0) := neg_pos.2 (F.neg 6 0 (by decide))
  have k7 : 0 < -F.f 7 (x 1) := neg_pos.2 (F.neg 7 1 (by decide))
  have q3 := congrArg (fun v => ⟪F.N 3, v⟫) hw'
  have q6 := congrArg (fun v => ⟪F.N 6, v⟫) hw'
  have q7 := congrArg (fun v => ⟪F.N 7, v⟫) hw'
  simp only [inner_add_right, real_inner_smul_right] at q3 q6 q7
  rw [p31, p32, p33] at q3
  rw [p61, p62, p63] at q6
  rw [p71, p72, p73, hN7] at q7
  have ha6 : 0 ≤ a6 := by
    have : 0 ≤ a6 * (-F.f 3 (x 6)) := by nlinarith
    exact nonneg_of_mul_nonneg_left this d3
  have f6' : 0 < -F.f 6 (x 6) := neg_pos.2 (F.neg 6 6 (by decide))
  have ha0 : a0 ≤ 0 := by
    have : a0 * (-F.f 6 (x 0)) ≤ 0 := by nlinarith [mul_nonneg ha6 f6'.le]
    exact nonpos_of_mul_nonpos_left this d6
  have h7 := n7_x5_sub_x0 F
  have hN7' : 0 ≤ F.f 7 (x 5) - F.f 7 (x 0) := by rw [← p73, h7]; exact mul_nonneg k7.le hpos
  have ha5 : 0 ≤ a5 := by
    have : 0 ≤ a5 * (-F.f 7 (x 5)) := by nlinarith [mul_nonneg (neg_nonneg.2 ha0) hN7']
    exact nonneg_of_mul_nonneg_left this d7
  have hww : 0 < ⟪w, w⟫ := real_inner_self_pos.2 hw
  have key : ⟪w, w⟫ = a5 * (⟪x 3, w⟫ - ⟪x 5, w⟫) + a6 * (⟪x 3, w⟫ - ⟪x 6, w⟫) +
      a0 * (⟪x 5, w⟫ - ⟪x 0, w⟫) := by
    have : ⟪w, w⟫ = ⟪a5 • (x 3 - x 5) + a6 • (x 3 - x 6) + a0 • (x 5 - x 0), w⟫ := by
      rw [← hw']
    rw [this]
    simp only [inner_add_left, real_inner_smul_left, inner_sub_left]
  nlinarith [mul_nonneg ha5 (sub_nonneg.2 h35), mul_nonneg ha6 (sub_nonneg.2 h36),
    mul_nonneg (neg_nonneg.2 ha0) (sub_nonneg.2 hz)]

/-! ## 5. Unimodality of a 5-cycle from the five non-adjacent pair exclusions -/

theorem noTwoMax5_of {α : Type*} [LinearOrder α] (f : ZMod 5 → α)
    (P02 : ¬ (f 4 < f 0 ∧ f 1 < f 0 ∧ f 1 < f 2 ∧ f 3 < f 2))
    (P13 : ¬ (f 0 < f 1 ∧ f 2 < f 1 ∧ f 2 < f 3 ∧ f 4 < f 3))
    (P24 : ¬ (f 1 < f 2 ∧ f 3 < f 2 ∧ f 3 < f 4 ∧ f 0 < f 4))
    (P30 : ¬ (f 2 < f 3 ∧ f 4 < f 3 ∧ f 4 < f 0 ∧ f 1 < f 0))
    (P41 : ¬ (f 3 < f 4 ∧ f 0 < f 4 ∧ f 0 < f 1 ∧ f 2 < f 1)) : NoTwoMaxC f := by
  apply noTwoMaxC5
  intro i h
  have t : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  rcases t i with rfl | rfl | rfl | rfl | rfl
  · exact P02 ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  · exact P13 ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  · exact P24 ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  · exact P30 ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  · exact P41 ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

/-! ## 6. F7B cell for `q < 1` -/

theorem isRupert_F7B_of_lt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 < 1) (hz : zt6 x 0 0 < zt6 x 0 5) : IsRupert (univ.image x) := by
  have hN1 : 0 < ⟪F.N 1, w6 x 0⟫ := by
    rw [w6_f1_frame, pos_mul_pos_iff' (F.neg 1 2 (by decide))]
    linarith
  have hinj : Function.Injective
      (fun i : ZMod 5 => zv x 0 ((![0, 5, 3, 6, 1] : ZMod 5 → Fin 7) i)) := by
    intro i j h
    by_contra hne
    have hr : Function.Injective (![0, 5, 3, 6, 1] : ZMod 5 → Fin 7) := by decide
    exact zv_ne F (fun e => hne (hr e)) h
  have hO := hCR.1
  have hk := key_one F hO hq
  have z05 : zv x 0 0 < zv x 0 5 := zv_lt_of_zt6 hz
  have hpos := hpos_of_hole F hCR
  have hw := w6_ne_zero F 0
  have hN3 : 0 ≤ ⟪F.N 3, w6 x 0⟫ := (w6_f3_pos F (by norm_num)).le
  have hN6 : ⟪F.N 6, w6 x 0⟫ ≤ 0 := (w6_f6 F 0).le
  have hN7 := n7_zero F
  have no1 : ¬ (zv x 0 6 < zv x 0 1 ∧ zv x 0 0 < zv x 0 1) := by
    rintro ⟨a, b⟩
    have a' := zt6_le_of_zv_lt a
    have b' := zt6_le_of_zv_lt b
    have z1 : zt6 x 0 1 = 0 := by simp [zt6]
    have p0 := yf3_0_pos' F
    have p2 := yf3_2_pos' F
    rw [z1] at a' b'
    nlinarith [mul_nonneg p0.le (neg_nonneg.2 b'), mul_nonneg p2.le (neg_nonneg.2 a')]
  have hn := noTwoMax5_of (fun i : ZMod 5 => zv x 0 ((![0, 5, 3, 6, 1] : ZMod 5 → Fin 7) i))
    (fun h => lt_asymm z05 h.2.1)
    (by
      rintro ⟨-, h2, h3, -⟩
      have h2' : zv x 0 3 < zv x 0 5 := h2
      have h3' : zv x 0 3 < zv x 0 6 := h3
      have a := zt6_le_of_zv_lt h2'
      have b := zt6_le_of_zv_lt h3'
      rw [zt6_eq, zt6_eq] at a b
      have hz' : ⟪x 0, w6 x 0⟫ ≤ ⟪x 5, w6 x 0⟫ := by rw [zt6_eq, zt6_eq] at hz; linarith
      exact patII_gen F (w6 x 0) hw hN3 hN6 hN7 hz' (by linarith) ⟨by linarith, by linarith⟩)
    (fun h => no1 ⟨h.2.2.1, h.2.2.2⟩)
    (fun h => lt_asymm z05 h.2.2.2)
    (fun h => no1 ⟨h.1, h.2.1⟩)
  exact isRupert_F7_rimB_ntm F hN1 hinj hn

/-! ## 7. Restated cells and the assembly -/

/-- **R1 pair cell** (OPEN; replaces `R1CellOpen`, whose `hz` conjunct fails at `x` on 12 / 1548 sampled records, all
closed by the mirror R1).  For `q > 1`, `d > 1`: `z0 < z5` at `w7(t*)` at `x`, or the mirror is in its own R1 cell
(`r > 1`, `a > 1`) with `z0 < z5` at `w7(t*)` of the mirror.  The `hpos` conjunct of the old cell is proved
(`hpos_of_hole`). -/
def R1PairOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    1 < Yf x 3 1 → 1 < Yf x 5 0 →
    zt x (tstar x) 0 < zt x (tstar x) 5 ∨
      (1 < Yf x 3 2 ∧ 1 < Yf x 4 0 ∧
        zt (x ∘ pi24) (tstar (x ∘ pi24)) 0 < zt (x ∘ pi24) (tstar (x ∘ pi24)) 5)

/-- **F7B tie** (OPEN): `q = 1` (so `N1 . w6(0) = 0` and `isRupert_F7_rimB` does not apply), `z0 < z5` at `w6(0)`. -/
def F7BTieOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    Yf x 3 1 = 1 → zt6 x 0 0 < zt6 x 0 5 → IsRupert (univ.image x)

/-- `F7BCellOpen` for `q < 1` (proved). -/
theorem f7BCell_of_lt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hz : zt6 x 0 0 < zt6 x 0 5) (hTie : F7BTieOpen) : IsRupert (univ.image x) := by
  rcases hq.lt_or_eq with h | h
  · exact isRupert_F7B_of_lt F hCR h hz
  · exact hTie x F s t hCR h hz

/-- **Assembly.**  `G10DUOpenSym` from the (restated) R1 pair cell, the F7B tie and the leftover cell `L`. -/
theorem g10DUOpenSym_of_cells2 (hR1 : R1PairOpen) (hTie : F7BTieOpen) (hL : LCellOpen) :
    G10DUOpenSym := by
  intro x F s t hCR _ _ _ _ _ hd1 hd2
  have hnot := notRupert_of_coreRest hCR
  have hCR' := coreRest_mirror hCR hnot
  have hq' : Yf (x ∘ pi24) 3 1 = Yf x 3 2 := (Minimality.G13Q.yf_pi24_swapQ F 3 3 rfl).2.1
  have hr' : Yf (x ∘ pi24) 3 2 = Yf x 3 1 := (Minimality.G13Q.yf_pi24_swapQ F 3 3 rfl).2.2
  have hd' : Yf (x ∘ pi24) 5 0 = Yf x 4 0 := (Minimality.G13Q.yf_pi24_swapQ F 5 4 rfl).1
  by_contra hcon
  by_cases c1 : 1 < Yf x 3 1
  · have hd := hd1.resolve_left (not_le.2 c1)
    rcases hR1 x F s t hCR c1 hd with hz | ⟨hr, ha, hz'⟩
    · exact hcon (cell_dgt1_rupert F hCR c1 (hpos_of_hole F hCR) hz)
    · have hq1 : 1 < Yf (x ∘ pi24) 3 1 := by rw [hq']; exact hr
      exact hcon (isRupert_of_comp_pi24
        (cell_dgt1_rupert (sym24 F) hCR' hq1 (hpos_of_hole (sym24 F) hCR') hz'))
  by_cases c2 : 1 < Yf x 3 2
  · have hq1 : 1 < Yf (x ∘ pi24) 3 1 := by rw [hq']; exact c2
    have hd : 1 < Yf (x ∘ pi24) 5 0 := by rw [hd']; exact hd2.resolve_left (not_le.2 c2)
    rcases hR1 (x ∘ pi24) (sym24 F) t s hCR' hq1 hd with hz | ⟨hr, -, -⟩
    · exact hcon (isRupert_of_comp_pi24
        (cell_dgt1_rupert (sym24 F) hCR' hq1 (hpos_of_hole (sym24 F) hCR') hz))
    · rw [hr'] at hr; exact absurd hr c1
  push Not at c1 c2
  by_cases z1 : zt6 x 0 0 < zt6 x 0 5
  · exact hcon (f7BCell_of_lt F hCR c1 z1 hTie)
  by_cases z2 : zt6 (x ∘ pi24) 0 0 < zt6 (x ∘ pi24) 0 5
  · exact hcon (isRupert_of_comp_pi24
      (f7BCell_of_lt (sym24 F) hCR' (by rw [hq']; exact c2) z2 hTie))
  push Not at z1 z2
  rcases hL x F s t hCR ⟨c1, c2, z1⟩ ⟨by rw [hq']; exact c2, by rw [hr']; exact c1, z2⟩ with h | h
  · exact hcon (isRupert_of_T246Signs F h)
  · exact hcon (isRupert_of_comp_pi24 (isRupert_of_T246Signs (sym24 F) h))

end Minimality.G10Cells2
