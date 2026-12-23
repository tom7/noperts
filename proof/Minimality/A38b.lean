module

public import Minimality.A38
public import Minimality.B2Pos
public import Minimality.Edge02

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.CoverOB1 Minimality.B17Bridge Minimality.O38Pencil
open Minimality.C2E36 Minimality.B2Pos Minimality.NSCrown Minimality.V025N7 Minimality.NSCrown2

namespace Minimality.A38b

variable {x : Fin 7 → ℝ³}

/-! ## A. `b2 > 0` on the crown for `a > 1` (A38 sec. 1a) -/

theorem inner_EE (x : Fin 7 → ℝ³) : ⟪x 2 - x 0, x 2 - x 0⟫ = A025 x + B025 x := by
  rw [show x 2 - x 0 = (-1 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) by module,
    b2_inner_obl]
  unfold A025 B025; ring

private theorem b2_formula (F : S0xFac 9 s0x_S24 x) :
    ⟪x 5 - x 0, x 2 - x 0⟫ =
      -(Yf x 5 0 - 1) * B025 x + Yf x 5 1 * A025 x + Yf x 5 2 * delta012 x := by
  rw [hN5 F, show x 2 - x 0 = (-1 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) by module,
    b2_inner_obl]
  unfold A025 B025 delta012; ring

theorem N_decomp (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    x 5 - x 0 = Yf x 5 2 • Wn x + (⟪x 5 - x 0, x 2 - x 0⟫ / (A025 x + B025 x)) • (x 2 - x 0) := by
  obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO
  have hAB : 0 < A025 x + B025 x := by unfold A025 B025; linarith
  have hf := yf52_pos' F
  have ho := yf52_mul_o5 F
  have hb2 := b2_formula F
  have hW : Wn x = -(Yf x 5 2 * (A025 x + B025 x))⁻¹ • (-(Yf x 5 2 * (A025 x * o5_of x + delta012 x)) • (x 0 - x 1)
      + (-(Yf x 5 2 * (B025 x * o5_of x - delta012 x))) • (x 2 - x 1) + (-(Yf x 5 2 * (A025 x + B025 x))) • (x 6 - x 1)) := by
    unfold Wn V025
    rw [TailR0Cells.emb_frameE_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  have hc : (Yf x 5 2 * (A025 x + B025 x)) ≠ 0 := (mul_pos hf hAB).ne'
  have e0 : Yf x 5 0 - 1 = Yf x 5 2 * (-(Yf x 5 2 * (A025 x + B025 x))⁻¹ * (-(Yf x 5 2 * (A025 x * o5_of x + delta012 x))))
      + (⟪x 5 - x 0, x 2 - x 0⟫ / (A025 x + B025 x)) * (-1) := by
    rw [hb2]; unfold o5_of; field_simp; ring
  have e1 : Yf x 5 1 = Yf x 5 2 * (-(Yf x 5 2 * (A025 x + B025 x))⁻¹ * (-(Yf x 5 2 * (B025 x * o5_of x - delta012 x))))
      + (⟪x 5 - x 0, x 2 - x 0⟫ / (A025 x + B025 x)) * 1 := by
    rw [hb2]; unfold o5_of; field_simp; ring
  have e2 : Yf x 5 2 = Yf x 5 2 * (-(Yf x 5 2 * (A025 x + B025 x))⁻¹ * (-(Yf x 5 2 * (A025 x + B025 x)))) := by
    field_simp
  generalize ⟪x 5 - x 0, x 2 - x 0⟫ / (A025 x + B025 x) = μ at e0 e1 ⊢
  rw [hW, hN5 F, show x 2 - x 0 = (-1 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) by module]
  linear_combination (norm := module) e0 • (x 0 - x 1) + e1 • (x 2 - x 1) + e2 • (x 6 - x 1)

theorem inner_N_decomp (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (v : ℝ³) :
    ⟪v, x 5 - x 0⟫ = Yf x 5 2 * ⟪v, Wn x⟫ + (⟪x 5 - x 0, x 2 - x 0⟫ / (A025 x + B025 x)) * ⟪v, x 2 - x 0⟫ := by
  have h := congrArg (fun y => ⟪v, y⟫) (N_decomp F hO)
  simp only [inner_add_right, real_inner_smul_right] at h
  exact h

theorem c_gt_one_b2neg {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : 1 < Yf x 3 2) (hb2 : ⟪x 5 - x 0, x 2 - x 0⟫ < 0) (h8 : 0 ≤ ⟪F.N 8, Wn x⟫) : 1 < Yf x 4 2 := by
  rcases le_or_gt s 1 with hs1 | hs1
  · exact c_gt_one hCR hr hs1
  · have hO := hCR.1
    have hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
    have ht : 0 < t := hCR.2.2.2.2.2.1
    obtain ⟨h1, -, -⟩ := n8_F5_sign F hM ht
    have h8N := h1 hs1
    have hD := inner_N_decomp F hO (F.N 8)
    have hf := yf52_pos' F
    obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO
    have hAB : 0 < A025 x + B025 x := by unfold A025 B025; linarith
    have hlam : ⟪x 5 - x 0, x 2 - x 0⟫ / (A025 x + B025 x) < 0 := div_neg_of_neg_of_pos hb2 hAB
    have hE : 0 < ⟪F.N 8, x 2 - x 0⟫ := by
      by_contra hn
      push Not at hn
      linarith only [mul_nonneg hf.le h8, mul_nonneg_of_nonpos_of_nonpos hlam.le hn, h8N, hD, hf,
        h8, hlam, hn]
    have hr' : 1 < oblX6 x 3 := by rw [← (yf_obl F 3).2.2]; exact hr
    have := Edge02.e02_c_gt_one F hr' hE.le
    rwa [(yf_obl F 4).2.2]

/-- `cl3d_inc` with `6 < 4` only needed when facet `8` is up at the base view. -/
theorem cl3d_inc' (F : S0xFac 9 s0x_S24 x) (b d : ℝ³) (hb : WSig F b) (hd2 : 0 < ⟪F.N 2, d⟫)
    (h3 : FD F b d (x 6 - x 1) 3)
    (h02 : LL x b d (x 6 - x 1) 0 2) (h26 : LL x b d (x 6 - x 1) 2 6)
    (h63 : LL x b d (x 6 - x 1) 6 3) (h64 : 0 ≤ ⟪F.N 8, b⟫ → LL x b d (x 6 - x 1) 6 4)
    (h5 : LL x b d (x 6 - x 1) 4 3 ∨ (LL x b d (x 6 - x 1) 5 3 ∧ LL x b d (x 6 - x 1) 0 5)) :
    Gen.LexAny F := by
  have f2 : FU F b d (x 6 - x 1) 2 := lp_tie hb.n2 hd2
  have f6 : FU F b d (x 6 - x 1) 6 := lp_pos hb.n6
  have f7 : FU F b d (x 6 - x 1) 7 := lp_pos hb.n7
  have g0 : FD F b d (x 6 - x 1) 0 := lp_neg hb.n0
  have g4 : FD F b d (x 6 - x 1) 4 := lp_neg hb.n4
  have g5 : FD F b d (x 6 - x 1) 5 := lp_neg hb.n5
  rcases class8 (a := ⟪F.N 8, b⟫) (b := ⟪F.N 8, d⟫) (c := ⟪F.N 8, x 6 - x 1⟫) (v36_t8 F) with ⟨hu, h8⟩ | hdn
  · have h64 := h64 h8
    rcases h5 with h4 | ⟨h5, h05⟩
    · refine b2Rim6_closer F b d _ f2 f6 f7 hu g0 h3 g4 g5 [(0, 1), (1, 2), (2, 3), (3, 4)] ?_ (by decide)
      intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact h02
      · exact h26
      · exact h64
      · exact h4
    · refine b2Rim6_closer F b d _ f2 f6 f7 hu g0 h3 g4 g5 [(0, 1), (1, 2), (2, 3), (5, 4), (0, 5)] ?_
        (by decide)
      intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact h02
      · exact h26
      · exact h64
      · exact h5
      · exact h05
  · refine b2Rim5_closer F b d _ f2 f6 f7 g0 h3 g5 hdn [(0, 1), (1, 2), (2, 3)] ?_ (by decide)
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h02
    · exact h26
    · exact h63

private theorem exists_h (α β w : ℝ) (hα : 0 < α) (hw : 0 < w) (h : 0 < α + w * β) :
    ∃ h : ℝ, 0 < h ∧ 0 < β + h * α ∧ h * w < 1 := by
  have hm : max 0 (-β / α) < 1 / w := by
    refine max_lt (by positivity) ?_
    rw [div_lt_div_iff₀ hα hw]; nlinarith
  obtain ⟨h, h1, h2⟩ := exists_between hm
  have h0 : 0 < h := lt_of_le_of_lt (le_max_left _ _) h1
  have h3 : -β / α < h := lt_of_le_of_lt (le_max_right _ _) h1
  refine ⟨h, h0, ?_, ?_⟩
  · rw [div_lt_iff₀ hα] at h3; linarith
  · rw [lt_div_iff₀ hw] at h2; linarith

/-- the tilt `d = B + h A`, `0 < h < 1/w`, with `n2, n3 > 0` and `E . d > 0` (A38 sec. 1a, `b2 = 0`). -/
theorem exists_tiltB {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hk3 : 0 < ⟪F.N 3, bE9 x⟫) :
    ∃ d : ℝ³, 0 < ⟪F.N 2, d⟫ ∧ 0 < ⟪F.N 3, d⟫ ∧ ⟪x 0, d⟫ < ⟪x 2, d⟫ := by
  have hO := hCR.1
  have hw := w_pos hCR
  obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO
  have eb : bE9 x = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by
    simp only [bE9, capView, one_smul, zero_smul, add_zero]
  have hα : 0 < ⟪F.N 3, x 0 - x 1⟫ := by
    have := mA3 F; rw [inner_neg_right] at this; linarith
  have h3H : 0 < ⟪F.N 3, x 0 - x 1⟫ + omega3 x * ⟪F.N 3, x 2 - x 1⟫ := by
    rw [eb, inner_add_right, real_inner_smul_right] at hk3; exact hk3
  obtain ⟨h, h0, h1, h2⟩ := exists_h _ _ _ hα hw h3H
  refine ⟨(x 2 - x 1) + h • (x 0 - x 1), ?_, ?_, ?_⟩
  · rw [inner_add_right, real_inner_smul_right]
    have h2B := (tB_facts F hO).1
    have h2A : 0 < ⟪F.N 2, x 0 - x 1⟫ := by
      have := mA2 F; rw [inner_neg_right] at this; linarith
    linarith only [mul_pos h0 h2A, h2B, h0, h2A]
  · rw [inner_add_right, real_inner_smul_right]; linarith
  · have hBw := rn7_B F hRN
    have e : ⟪x 2 - x 0, (x 2 - x 1) + h • (x 0 - x 1)⟫ = A025 x * (1 - h * omega3 x) := by
      rw [show x 2 - x 0 = (-1 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) by module,
        show (x 2 - x 1) + h • (x 0 - x 1) = h • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) by module,
        b2_inner_obl]
      simp only [A025, B025] at hBw ⊢
      linear_combination (-h) * hBw
    have : 0 < A025 x * (1 - h * omega3 x) := mul_pos hA (by linarith)
    rw [inner_sub_left] at e
    linarith

/-- **`b2 > 0` on the crown (A38 sec. 1a)**: `LexAny ∨ b2 > 0`; no hypothesis on `a` or `d`,
but `n3 . bE9 > 0`. -/
theorem b2_lex_gen {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) (hk3 : 0 < ⟪F.N 3, bE9 x⟫) :
    Gen.LexAny F ∨ 0 < ⟪x 5 - x 0, x 2 - x 0⟫ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hnl, hb2⟩ := hcon
  apply hnl
  have hO := hCR.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hb := wsig_of hCR hRN hr
  obtain ⟨z02, z05, z03, z63⟩ := b2_w_depth hCR hRN hr
  have hst : 1 < s + t := hst_of_fac F hM hs ht
  have h5 := five_of hs ht hst hM (Wn x) z03
  obtain ⟨dd, hd2, hd3, hdd20, hdd62⟩ := exists_dd hCR hRN hr
  obtain ⟨hB2, hB02⟩ := tB_facts F hO
  have hP := P_pos hCR hRN
  obtain ⟨zr6, zr4⟩ := z_rel F hO
  have hsum := sum4_pos F hCR
  have T := T24.M4.type24OfFac F
  obtain ⟨a0, a1, a2⟩ := yf_obl F 4
  have ha4 : 0 < Yf x 4 0 := by rw [a0]; exact T.X0_pos (v := 4) (by decide)
  have hb4 : 0 < Yf x 4 1 := by rw [a1]; exact T.X2_pos (v := 4) (by decide)
  have h5L : LL x (Wn x) dd (x 6 - x 1) 4 3 ∨ LL x (Wn x) dd (x 6 - x 1) 5 3 :=
    h5.imp ll_of_lt ll_of_lt
  have h20 : LL x (Wn x) dd (x 6 - x 1) 2 0 := ll_of_eq_lt z02.symm hdd20
  have h05 : LL x (Wn x) dd (x 6 - x 1) 0 5 := ll_of_lt z05
  rcases hb2.lt_or_eq with hb2l | hb2e
  · have h3d : FD F (Wn x) dd (x 6 - x 1) 3 := lp_neg (n3W_neg F hO hb2l)
    rcases lt_trichotomy ⟪x 6, Wn x⟫ ⟪x 2, Wn x⟫ with hR | hR | hR
    · exact cl3d_dec F (Wn x) dd hb hd2 h3d (ll_of_lt hR) h20 h05 h5L
    · exact cl3d_dec F (Wn x) dd hb hd2 h3d (ll_of_eq_lt hR hdd62) h20 h05 h5L
    · have hS : P17 x < S17 x := by linarith
      have h64 : 0 ≤ ⟪F.N 8, Wn x⟫ → LL x (Wn x) (x 2 - x 1) (x 6 - x 1) 6 4 := by
        intro h8
        have hc := c_gt_one_b2neg hCR hr hb2l h8
        exact ll_of_lt (by linarith only [mul_pos (add_pos ha4 hb4) hP, mul_pos (sub_pos.2 hc) (hP.trans hS), zr6, zr4, ha4, hb4, hP, hc, hS])
      exact cl3d_inc' F (Wn x) (x 2 - x 1) hb hB2 (lp_neg (n3W_neg F hO hb2l)) (ll_of_eq_lt z02 hB02)
        (ll_of_lt hR) (ll_of_lt z63) h64 (h5.imp ll_of_lt (fun h => ⟨ll_of_lt h, ll_of_lt z05⟩))
  · have n3z := n3W_zero F hb2e
    rcases lt_trichotomy ⟪x 6, Wn x⟫ ⟪x 2, Wn x⟫ with hR | hR | hR
    · exact cl_mm F (Wn x) hb n3z (by linarith) hR z63 h5
    · have hS : S17 x = P17 x := by linarith
      have h04 : ⟪x 0, Wn x⟫ < ⟪x 4, Wn x⟫ := by
        have : 0 < (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1) * P17 x := mul_pos hsum hP
        rw [hS] at zr4
        linarith only [zr4, this]
      exact cl3u_dec_dn F (Wn x) dd hb hd2 (lp_tie n3z hd3) (ll_of_eq_lt hR hdd62) h20 (ll_of_lt h04)
    · obtain ⟨d, hd2', hd3', hd02⟩ := exists_tiltB hCR hRN hk3
      exact cl3u_inc F (Wn x) d hb hd2' (lp_tie n3z hd3') (ll_of_eq_lt z02 hd02) (ll_of_lt hR)
        (ll_of_lt z63)

theorem b2_pos_gen {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) (hk3 : 0 < ⟪F.N 3, bE9 x⟫) :
    0 < ⟪x 5 - x 0, x 2 - x 0⟫ :=
  (b2_lex_gen hCR hRN hr hk3).resolve_left hCR.2.1.1.2.2.2.1

theorem b2_lt_EE_a38b {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) (hq : Yf x 3 1 ≤ 1)
    (hpq : 1 < Yf x 3 0 + Yf x 3 1) (hres : Cell2TieRes x) :
    ⟪x 5 - x 0, x 2 - x 0⟫ < ⟪x 2 - x 0, x 2 - x 0⟫ := by
  have hO := hCR.1
  obtain ⟨y30, y31, y32⟩ := yf_obl F 3
  have hq' : oblX2 x 3 ≤ 1 := by rw [← y31]; exact hq
  have hr' : 1 < oblX6 x 3 := by rw [← y32]; exact hr
  have hpq' : 1 < oblX0 x 3 + oblX2 x 3 := by rw [← y30, ← y31]; exact hpq
  obtain ⟨-, h62⟩ := A11.tie_e_rows hCR hr' hq' hpq' hres.1 hres.2.2.2.2.1
  have hd := wd_pos F
  obtain ⟨d0, d1, d2⟩ := yf_obl F 5
  rw [← d0, ← d1, ← d2] at hd
  obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO
  have hdel : delta012 x < A025 x := by
    have e : ⟪x 6 - x 2, x 2 - x 0⟫ = delta012 x - A025 x := by
      rw [show x 6 - x 2 = (0 : ℝ) • (x 0 - x 1) + (-1 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) by module,
        show x 2 - x 0 = (-1 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) by module,
        b2_inner_obl]
      unfold A025 delta012; ring
    rw [inner_sub_left] at e
    linarith
  have hf := yf52_pos' F
  have hA' : 0 < A025 x := by unfold A025; exact hA
  rw [b2_formula F, inner_EE, rn7_B F hRN]
  linarith only [mul_pos hA' hd, mul_lt_mul_of_pos_left hdel hf, hA', hd, hdel, hf]

/-! ## B. the decisive `04` view -/

private theorem mu_eq_rho (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) : mu012 x = rho17 x := by
  obtain ⟨hA, hB, hM, -⟩ := v012_pos_of_ob1 F hO
  rw [mu012_eq]
  unfold rho17 T17 Z17 A025 B025
  have h1 : Gm x 1 1 - Gm x 0 1 ≠ 0 := hA.ne'
  have h2 : Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 ≠ 0 := hM.ne'
  field_simp

theorem crown_rows {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) (hpq : 1 < Yf x 3 0 + Yf x 3 1) :
    0 ≤ rho17 x ∧ omega3 x * rho17 x ≤ 1 ∧ Yf x 4 0 + Yf x 4 1 - 1 < Yf x 4 2 * rho17 x ∧
      omega3 x * (Yf x 4 0 + Yf x 4 1 - 1) < Yf x 4 2 := by
  have hO := hCR.1
  have hρ0 := rho_nonneg hCR hRN
  have hρr := rho_r hCR hRN hr
  have hw := w_pos hCR
  have hwp := w_mul_p F
  obtain ⟨hq, -⟩ := A11.crown_data_of_rgt1 hCR hr
  obtain ⟨-, -, -, -, -, -, -, -, h4⟩ := hRN
  have hM : M22_012 x ≠ 0 := by
    obtain ⟨-, -, hM, -⟩ := v012_pos_of_ob1 F hO
    rw [M22_012_eq]; exact hM.ne'
  rw [h012_eq F hM, mu_eq_rho F hO] at h4
  have hc : 0 < Yf x 4 2 := (yf_pos' F 4 (by decide)).2.2
  have hge : omega3 x * (Yf x 3 0 + Yf x 3 1 - 1) ≤ Yf x 3 2 := by
    linarith only [mul_nonneg (sub_nonneg.2 hq) (by linarith : (0 : ℝ) ≤ 1 + omega3 x), hw,
      hwp, hq]
  have hw1 : omega3 x * rho17 x ≤ 1 := by
    by_contra hn; push Not at hn
    have hpos : 0 < Yf x 3 0 + Yf x 3 1 - 1 := by linarith
    linarith only [mul_le_mul_of_nonneg_right hge hρ0, mul_lt_mul_of_pos_right hn hpos, hρr, hge,
      hρ0, hn, hpos]
  refine ⟨hρ0, hw1, by linarith, ?_⟩
  have h1 : Yf x 4 0 + Yf x 4 1 - 1 < Yf x 4 2 * rho17 x := by linarith
  linarith only [mul_lt_mul_of_pos_left h1 hw, mul_le_mul_of_nonneg_left hw1 hc.le, h1, hw, hw1,
    hc]

theorem mN0 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 0, x 4 - x 0⟫ < 0 := by
  rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 4 (by decide)]

theorem mN1 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 1, x 4 - x 0⟫ < 0 := by
  rw [F.inner_sub, F.zero 1 0 (by decide)]; linarith [F.neg 1 4 (by decide)]

theorem mN4 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
  rw [F.inner_sub, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]; ring

theorem mA4 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 4, -(x 0 - x 1)⟫ < 0 := by
  rw [inner_neg_right, F.inner_sub, F.zero 4 0 (by decide)]
  have := F.neg 4 1 (by decide)
  linarith

theorem mN5 (F : S0xFac 9 s0x_S24 x) (ha : 1 < Yf x 4 0) : ⟪F.N 5, x 4 - x 0⟫ < 0 := by
  have e := b17_frep F 5 4
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
  have h0 := F.neg 5 0 (by decide)
  rw [(yf_obl F 4).1] at ha
  rw [F.inner_sub]
  nlinarith [mul_pos (sub_pos.2 ha) (neg_pos.2 h0)]

theorem mN6 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (ht1 : t < 1) :
    0 < ⟪F.N 6, x 4 - x 0⟫ := by
  have hs : 0 < s := hCR.2.2.2.2.1
  have hk : F.f 6 (x 1) < 0 := F.neg 6 1 (by decide)
  obtain ⟨c0, c1, c2⟩ := A38.coords_comb' F hCR
  obtain ⟨e1, e2⟩ := Kc_eqs F
  have hL1 := A38.L_lt_one F
  have n6 : s * ((Yf x 4 0 - 1) * Lc F + Yf x 4 1 + Yf x 4 2 * Kc F) = (1 - t) * (1 - Lc F) := by
    linear_combination e1 - t * e2 - Lc F * c0 - Kc F * c2 - c1
  have hpos : 0 < (Yf x 4 0 - 1) * Lc F + Yf x 4 1 + Yf x 4 2 * Kc F := by
    have : 0 < s * ((Yf x 4 0 - 1) * Lc F + Yf x 4 1 + Yf x 4 2 * Kc F) := by
      rw [n6]; exact mul_pos (by linarith) (by linarith)
    exact pos_of_mul_pos_right this hs.le
  have e := b17_frep F 6 4
  rw [F.zero 6 2 (by decide)] at e
  obtain ⟨a0, a1, a2⟩ := yf_obl F 4
  rw [← a0, ← a1, ← a2] at e
  have hk' : F.f 6 (x 1) ≠ 0 := hk.ne
  have hL : F.f 6 (x 0) - F.f 6 (x 1) = Lc F * (-F.f 6 (x 1)) := by
    unfold Lc; field_simp
  have hK : F.f 6 (x 6) - F.f 6 (x 1) = Kc F * (-F.f 6 (x 1)) := by
    unfold Kc; field_simp
  have : ⟪F.N 6, x 4 - x 0⟫ = (-F.f 6 (x 1)) * ((Yf x 4 0 - 1) * Lc F + Yf x 4 1 + Yf x 4 2 * Kc F) := by
    rw [F.inner_sub]
    linear_combination e + (Yf x 4 0 - 1) * hL + Yf x 4 2 * hK
  rw [this]
  exact mul_pos (neg_pos.2 hk) hpos

theorem mN7 {F : S0xFac 9 s0x_S24 x}
    (hcw : omega3 x * (Yf x 4 0 + Yf x 4 1 - 1) < Yf x 4 2) (hb : 0 < Yf x 4 1) (hwp : 0 < omega3 x) :
    0 < ⟪F.N 7, x 4 - x 0⟫ := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hwp' := omega3_mul_X0 F
  have e73 := b17_frep F 7 3
  have e74 := b17_frep F 7 4
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e73
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e74
  have hk7 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have hΔ : F.f 7 (x 0) - F.f 7 (x 1) = -(omega3 x * (-F.f 7 (x 1))) := by
    apply mul_left_cancel₀ hp.ne'
    linear_combination (-1 : ℝ) * e73 + (-F.f 7 (x 1)) * hwp'
  have e : ⟪F.N 7, x 4 - x 0⟫ = (-F.f 7 (x 1)) * (oblX2 x 4 + oblX6 x 4 + omega3 x * (1 - oblX0 x 4)) := by
    rw [F.inner_sub]
    linear_combination e74 + (oblX0 x 4 - 1) * hΔ
  rw [e]
  obtain ⟨a0, a1, a2⟩ := yf_obl F 4
  rw [← a0, ← a1, ← a2]
  exact mul_pos (neg_pos.2 hk7) (by nlinarith only [hcw, hb, hwp])

/-- the nine facet inputs of the rim `0625` at `(M, A, e)` and the generic closer. -/
theorem rimM_close (F : S0xFac 9 s0x_S24 x) (ha : 1 < Yf x 4 0) (h6 : 0 < ⟪F.N 6, x 4 - x 0⟫)
    (h7 : 0 < ⟪F.N 7, x 4 - x 0⟫) (e : ℝ³) (prs : List (ℕ × ℕ))
    (h : ∀ p ∈ prs, LL x (x 4 - x 0) (x 0 - x 1) e (A38.rimM0625 (p.1 : ℕ)) (A38.rimM0625 (p.2 : ℕ)))
    (hok : pairsRU 4 prs = true) : Gen.LexAny F := by
  have a3 : 0 < ⟪F.N 3, x 0 - x 1⟫ := by have := mA3 F; rw [inner_neg_right] at this; linarith
  have a4 : 0 < ⟪F.N 4, x 0 - x 1⟫ := by have := mA4 F; rw [inner_neg_right] at this; linarith
  refine A38.rimM0625_closer F (x 4 - x 0) (x 0 - x 1) e ?_ ?_ prs h hok
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact lp_tie (f4_n3 F) a3
    · exact lp_tie (mN4 F) a4
    · exact lp_pos h6
    · exact lp_pos h7
    · exact lp_pos (n8_F4_pos F)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_neg (mN0 F)
    · exact lp_neg (mN1 F)
    · exact lp_neg (f4_n2 F)
    · exact lp_neg (mN5 F ha)

example : pairsRU 4 [(0, 3), (3, 2)] = true := by decide
example : pairsRU 4 [(3, 0), (0, 1)] = true := by decide
example : pairsRU 4 [(2, 1), (3, 2)] = true := by decide
example : pairsRU 5 [(2, 1), (3, 2), (4, 0)] = true := by decide

/-! ## C. `d <= 1`: `(C - A) . M > 0` (A38 sec. 2b, (7)) -/

theorem pure_2b (w g G01 G02 G11 G12 G22 a b c d e f m : ℝ) (hw : 0 < w)
    (h01 : G01 ≤ 0) (h02 : G02 ≤ 0) (h12 : G12 ≤ 0)
    (hg : g = w * G11 + (1 - w) * G01) (hY : 0 < G22)
    (hcap : g - G02 ≤ w * (G22 - G02))
    (hNP : 0 ≤ (d - 1) * (g + w * G02) + e * (G01 + w * G12) + f * (G02 + w * G22))
    (hjk : w * (-G02 - w * G12) ≤ w * G11 + G01)
    (hd : d ≤ 1) (ha : 1 < a) (hb : 0 < b) (hf : 0 < f)
    (hm : f * m = d + e - 1) (hwm : 1 < w * m) (hcw : w * (a + b - 1) < c) :
    0 < (a - 1) * (G02 - g) + b * (G12 - G01) + c * (G22 - G02) := by
  have hgQ : w * G11 + G01 ≤ g := by linarith only [mul_nonneg hw.le (neg_nonneg.2 h01), hg, hw, h01]
  have hgw : 0 ≤ g + w * G02 := by
    linarith only [mul_nonneg (mul_nonneg hw.le hw.le) (neg_nonneg.2 h12), hjk, hgQ, hw, h12]
  have hm0 : 0 < m := by
    by_contra hn; push Not at hn
    linarith only [mul_nonpos_of_nonneg_of_nonpos hw.le hn, hwm, hw, hn]
  have hik : 0 ≤ -G01 + w * (-G12) := by linarith only [mul_nonneg hw.le (neg_nonneg.2 h12), h01, hw, h12]
  have hef : f * m ≤ e := by linarith
  have h1 : f * m * (-G01 + w * (-G12)) ≤ e * (-G01 + w * (-G12)) := mul_le_mul_of_nonneg_right hef hik
  have h2 : f * (G02 + w * G22) ≥ f * m * (-G01 + w * (-G12)) := by
    linarith only [mul_nonneg (sub_nonneg.2 hd) hgw, hNP, h1, hd, hgw]
  have h3 : G02 + w * G22 ≥ m * (-G01 + w * (-G12)) := by
    by_contra hn; push Not at hn
    linarith only [mul_lt_mul_of_pos_left hn hf, h2, hn, hf]
  have h4 : m * (-G01 + w * (-G12)) ≥ -G12 := by
    linarith only [mul_nonneg hm0.le (neg_nonneg.2 h01),
      mul_nonneg (neg_nonneg.2 h12) (sub_nonneg.2 hwm.le), mul_nonneg hw.le (neg_nonneg.2 h12),
      mul_nonneg (mul_nonneg hw.le (neg_nonneg.2 h12)) (sub_nonneg.2 hwm.le), hm0, h01, h12, hwm]
  have hk : w * G22 ≥ -G12 := by linarith
  have h5 : (a - 1) * (g - G02) ≤ (a - 1) * (w * (G22 - G02)) :=
    mul_le_mul_of_nonneg_left hcap (by linarith)
  have hY2 : 0 < G22 - G02 := by linarith
  have h6 : w * b * (G22 - G02) < (c - w * (a - 1)) * (G22 - G02) :=
    mul_lt_mul_of_pos_right (by linarith) hY2
  linarith only [mul_nonneg hb.le (sub_nonneg.2 hk), mul_nonneg hb.le (neg_nonneg.2 h01),
    mul_nonneg (mul_nonneg hb.le hw.le) (neg_nonneg.2 h02), h5, h6, hb, hk, h01, hw, h02]

theorem cz_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) (hd : Yf x 5 0 ≤ 1) (ha : 1 < Yf x 4 0)
    (hw1 : omega3 x * rho17 x ≤ 1) (hcw : omega3 x * (Yf x 4 0 + Yf x 4 1 - 1) < Yf x 4 2) :
    0 < ⟪x 4 - x 0, x 6 - x 0⟫ := by
  have hO := hCR.1
  have hw := w_pos hCR
  obtain ⟨hq, -⟩ := A11.crown_data_of_rgt1 hCR hr
  obtain ⟨hcap, hNP⟩ := mirror_rows hCR hq
  have hQ := qw_pos hO hRN
  have hg := g00_eq hRN
  have hρ := b2_rho_eq hO hRN
  have hρ0 := rho_nonneg hCR hRN
  have hjk : omega3 x * (-Gm x 0 2 - omega3 x * Gm x 1 2) ≤ omega3 x * Gm x 1 1 + Gm x 0 1 := by
    have e : -Gm x 0 2 - omega3 x * Gm x 1 2 = rho17 x * (omega3 x * Gm x 1 1 + Gm x 0 1) := by
      rw [hρ]; field_simp; ring
    rw [e]; linarith only [mul_le_mul_of_nonneg_right hw1 hQ.le, hw1, hQ]
  have hm := yf52_mul_o5 F
  have hwm : 1 < omega3 x * o5_of x := by
    rw [o5_eq_omega5 F]; exact ChainTails3.omega35_gt_one (ChainTails3.cbarIn_of_coreRestDomain hCR)
  have hb : 0 < Yf x 4 1 := (yf_pos' F 4 (by decide)).2.1
  have hc : 0 < Yf x 4 2 := (yf_pos' F 4 (by decide)).2.2
  have he : 0 < Yf x 5 1 := (yf_pos' F 5 (by decide)).2.1
  have hf := yf52_pos' F
  have hY : 0 < Gm x 2 2 := Axis24.gm_pos F 2
  have hNP' : 0 ≤ (Yf x 5 0 - 1) * (Gm x 0 0 + omega3 x * Gm x 0 2) + Yf x 5 1 * (Gm x 0 1 + omega3 x * Gm x 1 2)
      + Yf x 5 2 * (Gm x 0 2 + omega3 x * Gm x 2 2) := by
    have e : ⟪x 5 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ =
        (Yf x 5 0 - 1) * (Gm x 0 0 + omega3 x * Gm x 0 2) + Yf x 5 1 * (Gm x 0 1 + omega3 x * Gm x 1 2)
        + Yf x 5 2 * (Gm x 0 2 + omega3 x * Gm x 2 2) := by
      rw [hN5 F, show (x 0 - x 1) + omega3 x • (x 6 - x 1) =
        (1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + omega3 x • (x 6 - x 1) by module, b2_inner_obl]
      ring
    rw [← e]; exact hNP
  have hcap' : Gm x 0 0 - Gm x 0 2 ≤ omega3 x * (Gm x 2 2 - Gm x 0 2) := by
    have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
    have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := rfl
    have g22 : Gm x 2 2 = ⟪x 6 - x 1, x 6 - x 1⟫ := rfl
    rw [g00, g02, g22]; exact hcap
  have key := pure_2b (omega3 x) (Gm x 0 0) (Gm x 0 1) (Gm x 0 2) (Gm x 1 1) (Gm x 1 2) (Gm x 2 2)
    (Yf x 4 0) (Yf x 4 1) (Yf x 4 2) (Yf x 5 0) (Yf x 5 1) (Yf x 5 2) (o5_of x) hw hO.1 hO.2.1 hO.2.2
    hg hY hcap' hNP' hjk hd ha hb hf hm hwm hcw
  have e : ⟪x 4 - x 0, x 6 - x 0⟫ = (Yf x 4 0 - 1) * (Gm x 0 2 - Gm x 0 0) + Yf x 4 1 * (Gm x 1 2 - Gm x 0 1)
      + Yf x 4 2 * (Gm x 2 2 - Gm x 0 2) := by
    rw [show x 4 - x 0 = (Yf x 4 0 - 1) • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + Yf x 4 2 • (x 6 - x 1) by
        have := hxY F 4
        rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, this]; module,
      show x 6 - x 0 = (-1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) by module,
      b2_inner_obl]
    ring
  rw [e]; exact key

theorem ll3_tie {b d e : ℝ³} {v w : Fin 7} (h0 : ⟪x v, b⟫ = ⟪x w, b⟫) (h1 : ⟪x v, d⟫ = ⟪x w, d⟫)
    (h2 : ⟪x v, e⟫ < ⟪x w, e⟫) : LL x b d e v w :=
  Or.inr ⟨by simpa [sub_eq_zero] using h0.symm, Or.inr ⟨by simpa [sub_eq_zero] using h1.symm, by simpa using h2⟩⟩

/-! ## D. `d > 1`, `b4 <= 0`: the `N` view (A38 sec. 2a) -/

theorem close_N {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) (hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫)
    (hd : 1 < Yf x 5 0) (ht1 : t < 1) (hb4 : ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0) : Gen.LexAny F := by
  have hO := hCR.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hf := yf52_pos' F
  obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO
  have hAB : 0 < A025 x + B025 x := by unfold A025 B025; linarith
  have hD7 := inner_N_decomp F hO (F.N 7)
  have hW7 := (b2_w_signs hCR hRN hr).1
  have hE7 : 0 < ⟪F.N 7, x 2 - x 0⟫ := by
    rw [F.inner_sub, F.zero 7 2 (by decide)]; linarith [F.neg 7 0 (by decide)]
  have h7N : 0 < ⟪F.N 7, x 5 - x 0⟫ := by
    rw [hD7]; linarith only [mul_pos hf hW7, mul_pos (div_pos hb2 hAB) hE7, hf, hW7, hb2, hAB, hE7]
  have h5 := (n5_F5_neg_iff F).2 hd
  have hb63 := b63 hCR hRN hr
  have hz62 := z62_N hCR hRN hr hb2
  have hb5 := inner_F5_pos F
  have b3e := b3_eq hM
  have ll35 : ⟪x 3, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ := by
    have : ⟪x 3 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫ := by
      linarith only [mul_nonneg hs.le (neg_nonneg.2 hb4), mul_pos (sub_pos.2 ht1) hb5, b3e, hs,
        hb4, ht1, hb5]
    simp only [inner_sub_left] at this; linarith
  have ll63 : ⟪x 6, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫ := by
    simp only [inner_sub_left] at hb63; linarith
  have f6 : FU F (x 5 - x 0) (-(x 0 - x 1)) (x 6 - x 1) 6 := lp_pos (f5_n6 F)
  have f7 : FU F (x 5 - x 0) (-(x 0 - x 1)) (x 6 - x 1) 7 := lp_pos h7N
  have g2 : FD F (x 5 - x 0) (-(x 0 - x 1)) (x 6 - x 1) 2 := fd_of (f5_n2 F).le (fun _ => mA2 F)
  have g3 : FD F (x 5 - x 0) (-(x 0 - x 1)) (x 6 - x 1) 3 := fd_of (f5_n3 F).le (fun _ => mA3 F)
  have g4 : FD F (x 5 - x 0) (-(x 0 - x 1)) (x 6 - x 1) 4 := lp_neg (f5_n4 F)
  have g5 : FD F (x 5 - x 0) (-(x 0 - x 1)) (x 6 - x 1) 5 := lp_neg h5
  rcases class8 (a := ⟪F.N 8, x 5 - x 0⟫) (b := ⟪F.N 8, -(x 0 - x 1)⟫) (c := ⟪F.N 8, x 6 - x 1⟫)
      (v36_t8 F) with ⟨hu, h8⟩ | hdn
  · have hs1 : s ≤ 1 := by
      by_contra hn; push Not at hn
      have := (n8_F5_sign F hM ht).1 hn
      linarith
    have ll43 : ⟪x 4, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫ := by
      have : ⟪x 4 - x 0, x 5 - x 0⟫ < ⟪x 3 - x 0, x 5 - x 0⟫ := by
        linarith only [mul_nonneg (sub_nonneg.2 hs1) (neg_nonneg.2 hb4), mul_pos ht hb5, b3e, hs1,
          hb4, ht, hb5]
      simp only [inner_sub_left] at this; linarith
    refine gen_closer F mmLong (by norm_num) mmLong_inj _ _ mmLong_cyc (x 5 - x 0) (-(x 0 - x 1))
      (x 6 - x 1) ?_ ?_ [(2, 1), (3, 2), (4, 0)] ?_ (by decide)
    · intro u hu'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
      rcases hu' with rfl | rfl | rfl <;> assumption
    · intro u hu'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
      rcases hu' with rfl | rfl | rfl | rfl <;> assumption
    · intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ll_of_lt ll35
      · exact ll_of_lt ll43
      · exact ll_of_lt hz62
  · refine gen_closer F mmShort (by norm_num) mmShort_inj _ _ mmShort_cyc (x 5 - x 0) (-(x 0 - x 1))
      (x 6 - x 1) ?_ ?_ [(2, 1), (3, 2)] ?_ (by decide)
    · intro u hu'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
      rcases hu' with rfl | rfl <;> assumption
    · intro u hu'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
      rcases hu' with rfl | rfl | rfl | rfl <;> assumption
    · intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl
      · exact ll_of_lt ll35
      · exact ll_of_lt ll63

/-! ## E. the assembly -/

theorem tLt1Closed : A38.TLt1Closed := by
  intro x F s t C hk hres ht1
  have hCR := C.1
  have hnl : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  obtain ⟨hRN, -, -, -⟩ := A11.c2Ctx_facts C
  have hq : Yf x 3 1 ≤ 1 := C.2.2.2.2.2.2.1
  have hr : 1 < Yf x 3 2 := C.2.2.2.2.2.2.2.1
  have ha : 1 < Yf x 4 0 := C.2.2.2.2.2.2.2.2.1
  have hpq : 1 < Yf x 3 0 + Yf x 3 1 := C.2.2.1.2.2
  have hO := hCR.1
  apply hnl
  have hb2 := b2_pos_gen hCR hRN hr hk
  have hlt := b2_lt_EE_a38b hCR hRN hr hq hpq hres
  obtain ⟨-, hw1, -, hcw⟩ := crown_rows hCR hRN hr hpq
  obtain ⟨-, hMW, -⟩ := w_rows_of_b2 hCR hRN hr hb2
  obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO
  have hAB : 0 < A025 x + B025 x := by unfold A025 B025; linarith
  have hlam0 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫ / (A025 x + B025 x) := div_pos hb2 hAB
  have hlam1 : ⟪x 5 - x 0, x 2 - x 0⟫ / (A025 x + B025 x) < 1 := by
    rw [div_lt_one hAB, ← inner_EE]; exact hlt
  have hb : 0 < Yf x 4 1 := (yf_pos' F 4 (by decide)).2.1
  have hw := w_pos hCR
  have h6 := mN6 hCR ht1
  have h7 := mN7 (F := F) hcw hb hw
  have hf := yf52_pos' F
  by_cases hb4 : 0 < ⟪x 4 - x 0, x 5 - x 0⟫
  · have hdec := inner_N_decomp F hO (x 4 - x 0)
    have hMW' : ⟪x 4 - x 0, Wn x⟫ ≤ 0 := by rw [inner_sub_left]; linarith
    have hle : ⟪x 4 - x 0, x 5 - x 0⟫ ≤
        ⟪x 5 - x 0, x 2 - x 0⟫ / (A025 x + B025 x) * ⟪x 4 - x 0, x 2 - x 0⟫ := by
      rw [hdec]; linarith only [mul_nonpos_of_nonneg_of_nonpos hf.le hMW', hf, hMW']
    have hME : ⟪x 4 - x 0, x 5 - x 0⟫ < ⟪x 4 - x 0, x 2 - x 0⟫ := by
      by_contra hn; push Not at hn
      nlinarith only [mul_le_mul_of_nonneg_left hn hlam0.le, hle, hn, hlam0, hlam1, hb4]
    have h05 : ⟪x 0, x 4 - x 0⟫ < ⟪x 5, x 4 - x 0⟫ := by
      have := real_inner_comm (x 4 - x 0) (x 5 - x 0)
      rw [inner_sub_left] at this; linarith
    have h52 : ⟪x 5, x 4 - x 0⟫ < ⟪x 2, x 4 - x 0⟫ := by
      have h1 := real_inner_comm (x 4 - x 0) (x 5 - x 0)
      have h2 := real_inner_comm (x 4 - x 0) (x 2 - x 0)
      rw [inner_sub_left] at h1 h2
      linarith
    refine rimM_close F ha h6 h7 (x 6 - x 1) [(0, 3), (3, 2)] ?_ (by decide)
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact ll_of_lt h05
    · exact ll_of_lt h52
  · push Not at hb4
    rcases lt_or_ge 1 (Yf x 5 0) with hd | hd
    · exact close_N hCR hRN hr hb2 hd ht1 hb4
    · have hcz := cz_pos hCR hRN hr hd ha hw1 hcw
      have cM6 : ⟪x 6 - x 0, x 4 - x 0⟫ = ⟪x 4 - x 0, x 6 - x 0⟫ := real_inner_comm _ _
      have dM6 : ⟪x 6 - x 0, x 4 - x 0⟫ = ⟪x 6, x 4 - x 0⟫ - ⟪x 0, x 4 - x 0⟫ := inner_sub_left _ _ _
      have cN : ⟪x 5 - x 0, x 4 - x 0⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ := real_inner_comm _ _
      have dN : ⟪x 5 - x 0, x 4 - x 0⟫ = ⟪x 5, x 4 - x 0⟫ - ⟪x 0, x 4 - x 0⟫ := inner_sub_left _ _ _
      have h06 : LL x (x 4 - x 0) (x 0 - x 1) (-(x 2 - x 1)) 0 6 := ll_of_lt (by linarith)
      have eA : ⟪x 5 - x 0, x 0 - x 1⟫ = ⟪x 5, x 0 - x 1⟫ - ⟪x 0, x 0 - x 1⟫ := inner_sub_left _ _ _
      have eB : ⟪x 5 - x 0, x 2 - x 1⟫ = ⟪x 5, x 2 - x 1⟫ - ⟪x 0, x 2 - x 1⟫ := inner_sub_left _ _ _
      have eBE : ⟪x 5 - x 0, x 2 - x 1⟫ = ⟪x 5 - x 0, x 2 - x 0⟫ + ⟪x 5 - x 0, x 0 - x 1⟫ := by
        rw [← inner_add_right]; congr 1; abel
      have hNA : ⟪x 5 - x 0, x 0 - x 1⟫ ≤ 0 := by
        have e := b2_inner_obl x (Yf x 5 0 - 1) (Yf x 5 1) (Yf x 5 2) 1 0 0
        simp only [one_smul, zero_smul, add_zero] at e
        rw [hN5 F, e]
        have hg : 0 < Gm x 0 0 := Axis24.gm_pos F 0
        have he : 0 < Yf x 5 1 := (yf_pos' F 5 (by decide)).2.1
        have t1 := mul_nonneg (sub_nonneg.2 hd) hg.le
        have t2 := mul_nonneg he.le (neg_nonneg.2 (show Gm x 0 1 ≤ 0 from hO.1))
        have t3 := mul_nonneg hf.le (neg_nonneg.2 (show Gm x 0 2 ≤ 0 from hO.2.1))
        ring_nf at t1 t2 t3 ⊢
        linarith
      have h50 : LL x (x 4 - x 0) (x 0 - x 1) (-(x 2 - x 1)) 5 0 := by
        rcases hb4.lt_or_eq with h | h
        · exact ll_of_lt (by linarith)
        · have t1 : ⟪x 5, x 4 - x 0⟫ = ⟪x 0, x 4 - x 0⟫ := by linarith
          rcases hNA.lt_or_eq with h' | h'
          · exact ll_of_eq_lt t1 (by linarith)
          · have t2 : ⟪x 5, x 0 - x 1⟫ = ⟪x 0, x 0 - x 1⟫ := by linarith
            refine ll3_tie t1 t2 ?_
            rw [inner_neg_right, inner_neg_right]
            linarith
      exact rimM_close F ha h6 h7 (-(x 2 - x 1)) [(3, 0), (0, 1)] (by
        intro p hp
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl
        · exact h50
        · exact h06) (by decide)

end Minimality.A38b
