module

public import MathlibSubset
public import Minimality.Type24OffOB1K0Asm
public import Minimality.Type24OffOB1K0Branch2b1

/-!
# Type24OffOB1K0C4le

ResK0K assembly leaf M5: lexAny_of_v4603_c4le. Rim 0 1 2 3 4 on view k0V4L, CNF clauses B, C-min, C1', C2, closed by lexAny_of_view (decide-checked) in both the c4<1 and c4=1 cases. B, C-min, C1' as in round 2. C2 uses Carbon's Id-C2, which holds exactly (checked with exact rationals): c2 c6 L NN Q = c2 T6 NN (A2 (T2-L) + L a4 (s c6 + m c5)) + c6 A2 L g6^2, with Q = m S4 P2 + a4 (P2-P3) and c2 = c6 + a4 - a5 from kJ=0. It is proved as m5_c2_real by field_simp and ring. The positivity inputs come from the facets: m5_b34 gets c2>0 and c6>0 from facets 025 and 046 plus kJ (a4 S5 = a5 S4), and m5_obl_comb gets B1 from hb1 via the affine relations of the frame coordinates a3 and c3 along hdec. (workflow k0-leaves-haiku-escalation, haiku:PARTIAL -> haiku:PARTIAL -> sonnet:PARTIAL).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- Real core of C1' (Id-C1'): with `W_v = <x_v - x_1, e>`, `L6 = <e,e>`, `e = x6 - x4`. -/
private theorem m5_c1_real (W0 W2 W4 a4 b4 c4 L6 : ℝ)
    (R : a4 * W0 + b4 * W2 - (1 - c4) * W4 + c4 * L6 = 0)
    (h4 : 1 ≤ a4) (hb : 0 < b4) (hc : 0 < c4) (hc1 : c4 ≤ 1) (hL : 0 < L6) :
    W0 < 0 ∨ W0 < W4 ∨ W2 < 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hW0, hW04, hW2⟩ := hcon
  rcases le_total 0 W4 with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h4) h, mul_nonneg (by linarith : (0:ℝ) ≤ a4) (sub_nonneg.2 hW04),
      mul_pos hc hL, mul_nonneg hc.le h, mul_nonneg hb.le hW2]
  · nlinarith [mul_nonneg (sub_nonneg.2 hc1) (neg_nonneg.2 h), mul_nonneg (by linarith : (0:ℝ) ≤ a4) hW0,
      mul_pos hc hL, mul_nonneg hb.le hW2]

/-- Letter C1' on the view 4:603 (rim 01234), `e = x6 - x4`. -/
private theorem m5_C1 (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (hc4 : oblX6 x 4 ≤ 1) :
    LexLt3 (lexZ F k0V4L ![0, 0, 0] 0) (lexZ F k0V4L ![0, 0, 0] 1) ∨
      LexLt3 (lexZ F k0V4L ![0, 0, 0] 0) (lexZ F k0V4L ![0, 0, 0] 4) ∨
      LexLt3 (lexZ F k0V4L ![0, 0, 0] 2) (lexZ F k0V4L ![0, 0, 0] 1) := by
  have hb : 0 < oblX2 x 4 := (M4.type24OfFac F).X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := (M4.type24OfFac F).X6_pos (v := 4) (by decide)
  have hL : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ := real_inner_self_pos.2 (k0p3_ne F 6 4 (by decide))
  have R4 := M4.inner_rep F 4 (x 6 - x 4)
  have hW6 : ⟪x 6 - x 1, x 6 - x 4⟫ = ⟪x 4 - x 1, x 6 - x 4⟫ + ⟪x 6 - x 4, x 6 - x 4⟫ := by
    rw [← inner_add_left, show x 4 - x 1 + (x 6 - x 4) = x 6 - x 1 by abel]
  rw [hW6] at R4
  have R : oblX0 x 4 * ⟪x 0 - x 1, x 6 - x 4⟫ + oblX2 x 4 * ⟪x 2 - x 1, x 6 - x 4⟫
      - (1 - oblX6 x 4) * ⟪x 4 - x 1, x 6 - x 4⟫ + oblX6 x 4 * ⟪x 6 - x 4, x 6 - x 4⟫ = 0 := by
    linear_combination (-1 : ℝ) * R4
  rcases m5_c1_real _ _ _ _ _ _ _ R h4 hb hc hc4 hL with h | h | h
  · exact Or.inl (k0p2_lexLt_of_w F 0 1 (by
      rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith))
  · exact Or.inr (Or.inl (k0p2_lexLt_of_w F 0 4 (by
      rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith)))
  · exact Or.inr (Or.inr (k0p2_lexLt_of_w F 2 1 (by
      rw [show x 1 - x 2 = -(x 2 - x 1) by abel, inner_neg_left]; linarith)))

/-- Letter C-min: `Z0 < Z2` or `Z3 < Z2`. -/
private theorem m5_Cmin (F : S0xFac 9 s0x_S24 x)
    (hdecK : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) (hth2 : ‖x 5 - x 4‖ ^ 2 < ⟪x 2 - x 4, x 5 - x 4⟫) :
    LexLt3 (lexZ F k0V4L ![0, 0, 0] 0) (lexZ F k0V4L ![0, 0, 0] 2) ∨
      LexLt3 (lexZ F k0V4L ![0, 0, 0] 3) (lexZ F k0V4L ![0, 0, 0] 2) := by
  rcases k0p3_hA0_lem F hdecK s t hs ht hst hdec hth6 hth2 with h | h
  · exact Or.inl (k0p2_lexLt_of_w F 0 2 (by
      rw [show x 2 - x 0 = -(x 0 - x 2) by abel, inner_neg_left]; linarith))
  · exact Or.inr (k0p2_lexLt_of_w F 3 2 (by
      rw [show x 2 - x 3 = -(x 3 - x 2) by abel, inner_neg_left]; linarith))

/-- Letter B: `Z4 < Z0` or `Z4 < Z3`. -/
private theorem m5_B (F : S0xFac 9 s0x_S24 x)
    (hdecK : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3)
    {s t : ℝ} (ht : 0 < t) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) :
    LexLt3 (lexZ F k0V4L ![0, 0, 0] 4) (lexZ F k0V4L ![0, 0, 0] 0) ∨
      LexLt3 (lexZ F k0V4L ![0, 0, 0] 4) (lexZ F k0V4L ![0, 0, 0] 3) := by
  rcases lt_or_ge 0 (⟪x 0 - x 4, x 5 - x 4⟫) with h | h
  · exact Or.inl (k0p4_z4_lt_z0 F hdecK hth6 h)
  · exact Or.inr (k0p4_z4_lt_z3 F hdecK s t ht hst hdec hth6 h)

/-- Real core of C2 (Carbon Id-C2, exact form).  `c2 = c6 + a4 - a5` replaces the `b5` bookkeeping. -/
private theorem m5_c2_real (a4 b4 c4 a5 c5 s t L NN T6 T2 W0 W1 W3 g1 g2 g6 P2 P3 c2 c6 : ℝ)
    (hc6 : c6 = a5 * c4 - a4 * c5) (hc2 : c2 = c6 + a4 - a5)
    (K4 : c6 * T6 + a4 * L = c2 * T2) (K3 : c6 * g6 = c2 * g2)
    (S1 : (a4 + b4 + c4 - 1) * W1 = a4 * W0 + b4 * T2 + c4 * T6)
    (S2 : (a4 + b4 + c4 - 1) * g1 = b4 * g2 + c4 * g6)
    (hW3 : W3 = t * L - (s + t - 1) * W0)
    (hP2 : L * NN * P2 = T6 * NN * (T2 - W1) + L * g6 * (g2 - g1))
    (hP3 : L * NN * P3 = T6 * NN * (W3 - W1) + L * g6 * (0 - g1))
    (ha4 : 0 < a4) (hc5 : 0 < c5) (hs : 0 < s)
    (hm : 0 < s + t - 1) (hS4 : 0 < a4 + b4 + c4 - 1) (hc2p : 0 < c2) (hc6p : 0 < c6)
    (hB1 : (s + t - 1) * c4 < t * c6) (hL : 0 < L) (hNN : 0 < NN) (hT6 : 0 < T6) (hT2 : L ≤ T2)
    (hg6 : g6 < 0) :
    0 < (s + t - 1) * (a4 + b4 + c4 - 1) * P2 + a4 * (P2 - P3) := by
  have hc2ne : c2 ≠ 0 := hc2p.ne'
  have hS4ne : a4 + b4 + c4 - 1 ≠ 0 := hS4.ne'
  have hLNN : L * NN ≠ 0 := (mul_pos hL hNN).ne'
  have eT2 : T2 = (c6 * T6 + a4 * L) / c2 := by field_simp; linarith
  have eg2 : g2 = c6 * g6 / c2 := by field_simp; linarith
  have eW1 : W1 = (a4 * W0 + b4 * T2 + c4 * T6) / (a4 + b4 + c4 - 1) := by field_simp; linarith
  have eg1 : g1 = (b4 * g2 + c4 * g6) / (a4 + b4 + c4 - 1) := by field_simp; linarith
  have eP2 : P2 = (T6 * NN * (T2 - W1) + L * g6 * (g2 - g1)) / (L * NN) := by
    field_simp; linarith
  have eP3 : P3 = (T6 * NN * (W3 - W1) + L * g6 * (0 - g1)) / (L * NN) := by
    field_simp; linarith
  have key : c2 * c6 * L * NN * ((s + t - 1) * (a4 + b4 + c4 - 1) * P2 + a4 * (P2 - P3)) =
      c2 * T6 * NN * (a4 * (s * c6 + (s + t - 1) * c5 + (t * c6 - (s + t - 1) * c4)) * (T2 - L)
        + L * a4 * (s * c6 + (s + t - 1) * c5))
      + c6 * (a4 * (s * c6 + (s + t - 1) * c5 + (t * c6 - (s + t - 1) * c4))) * L * g6 ^ 2 := by
    rw [eP2, eP3, hW3, eW1, eg1]
    rw [eg2]
    have e2 : T2 = (c6 * T6 + a4 * L) / c2 := eT2
    rw [e2]
    field_simp
    subst hc6
    subst hc2
    ring
  have hA : 0 < a4 * (s * c6 + (s + t - 1) * c5 + (t * c6 - (s + t - 1) * c4)) := by
    apply mul_pos ha4
    have := mul_pos hs hc6p
    have := mul_pos hm hc5
    linarith
  have hB : 0 < a4 * (s * c6 + (s + t - 1) * c5) := by
    apply mul_pos ha4
    have := mul_pos hs hc6p
    have := mul_pos hm hc5
    linarith
  have hR : 0 < c2 * c6 * L * NN * ((s + t - 1) * (a4 + b4 + c4 - 1) * P2 + a4 * (P2 - P3)) := by
    rw [key]
    have t1 : 0 < c2 * T6 * NN * (a4 * (s * c6 + (s + t - 1) * c5 + (t * c6 - (s + t - 1) * c4)) * (T2 - L)
        + L * a4 * (s * c6 + (s + t - 1) * c5)) := by
      apply mul_pos (mul_pos (mul_pos hc2p hT6) hNN)
      have := mul_nonneg hA.le (sub_nonneg.2 hT2)
      have := mul_pos hL hB
      linarith
    have t2 : 0 < c6 * (a4 * (s * c6 + (s + t - 1) * c5 + (t * c6 - (s + t - 1) * c4))) * L * g6 ^ 2 :=
      mul_pos (mul_pos (mul_pos hc6p hA) hL) (by have : g6 ≠ 0 := hg6.ne; positivity)
    linarith
  exact (mul_pos_iff_of_pos_left (mul_pos (mul_pos (mul_pos hc2p hc6p) hL) hNN)).1 hR

/-- Frame coordinates `a_v`, `c_v` are affine along `hdec`: used to read `B1` off `b1`. -/
private theorem m5_obl_comb (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    oblX0 x 3 = (1 - s - t) + s * oblX0 x 4 + t * oblX0 x 5 ∧
      oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
  have aff : ∀ k : Fin 9, F.f k (x 3) - F.f k (x 0) =
      s * (F.f k (x 4) - F.f k (x 0)) + t * (F.f k (x 5) - F.f k (x 0)) := by
    intro k
    have h1 : F.f k (x 3) - F.f k (x 0) = ⟪F.N k, x 3 - x 0⟫ := F.hN k _ _
    have h2 : F.f k (x 4) - F.f k (x 0) = ⟪F.N k, x 4 - x 0⟫ := F.hN k _ _
    have h3 : F.f k (x 5) - F.f k (x 0) = ⟪F.N k, x 5 - x 0⟫ := F.hN k _ _
    rw [h1, h2, h3, hdec, inner_add_right, inner_smul_right, inner_smul_right]
  have e5 := fun v => fac_eval F 5 v
  have e0 := fun v => fac_eval F 0 v
  have z5 : F.f 5 (x 1) = 0 ∧ F.f 5 (x 2) = 0 ∧ F.f 5 (x 6) = 0 :=
    ⟨F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)⟩
  have z0 : F.f 0 (x 0) = 0 ∧ F.f 0 (x 1) = 0 ∧ F.f 0 (x 2) = 0 :=
    ⟨F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)⟩
  have n5 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have n0 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have a3 := e5 3
  have a4 := e5 4
  have a5 := e5 5
  have c3 := e0 3
  have c4 := e0 4
  have c5 := e0 5
  have f5 := aff 5
  have f0 := aff 0
  obtain ⟨z51, z52, z56⟩ := z5
  obtain ⟨z00, z01, z02⟩ := z0
  rw [z51, z52, z56] at a3 a4 a5
  rw [z00, z01, z02] at c3 c4 c5
  rw [z00] at f0
  constructor
  · apply mul_right_cancel₀ n5.ne
    linear_combination (-1 : ℝ) * a3 + f5 + s * a4 + t * a5
  · apply mul_right_cancel₀ n0.ne
    linear_combination (-1 : ℝ) * c3 + f0 + s * c4 + t * c5

/-- `b3 = [c2 > 0]` and `b4 = [c6 > 0]` from facets 025 and 046 (and `kJ = 0`, `1 <= a4`). -/
private theorem m5_b34 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : 1 ≤ oblX0 x 4) : 0 < k0c2 x ∧ 0 < k0c6 x := by
  have T := M4.type24OfFac F
  have ha5 : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hb5 : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hK := kJ_obl F hkJ
  have hS4 : 0 < oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1 := by linarith
  have hS5e : oblX0 x 4 * (oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1) =
      oblX0 x 5 * (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) := by linear_combination (-1 : ℝ) * hK
  have hS5 : 0 < oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1 := by
    have : 0 < oblX0 x 4 * (oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1) := by
      rw [hS5e]; exact mul_pos ha5 hS4
    exact (mul_pos_iff_of_pos_left (by linarith)).1 this
  -- facet 2 (025)
  have g4 := fac_eval F 2 4
  have g5 := fac_eval F 2 5
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at g5
  have n4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at g4
  have f1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have f6 : F.f 2 (x 6) < 0 := F.neg 2 6 (by decide)
  have key6 : F.f 2 (x 6) * (oblX6 x 4 * (oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1)
      - oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1)) < 0 := by
    have : F.f 2 (x 6) * (oblX6 x 4 * (oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1)
      - oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1)) =
        (oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1) * F.f 2 (x 4) := by
      linear_combination (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) * g5 - (oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1) * g4
    rw [this]; exact mul_neg_of_pos_of_neg hS5 n4
  have X6pos : 0 < oblX6 x 4 * (oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1)
      - oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) := by
    by_contra hcon
    have := mul_nonneg_of_nonpos_of_nonpos f6.le (not_lt.1 hcon)
    linarith
  -- facet 4 (046)
  have h4a := fac_eval F 4 4
  have h4b := fac_eval F 4 5
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at h4a
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at h4b
  have m5 : F.f 4 (x 5) < 0 := F.neg 4 5 (by decide)
  have g1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have key2 : F.f 4 (x 1) * (oblX2 x 5 * (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1)
      - oblX2 x 4 * (oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1)) < 0 := by
    have : oblX2 x 4 * F.f 4 (x 5) = F.f 4 (x 1) * (oblX2 x 5 * (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1)
      - oblX2 x 4 * (oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1)) := by
      linear_combination oblX2 x 4 * h4b - oblX2 x 5 * h4a
    rw [← this]; exact mul_neg_of_pos_of_neg hb4 m5
  have Y2pos : 0 < oblX2 x 5 * (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1)
      - oblX2 x 4 * (oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1) := by
    by_contra hcon
    have := mul_nonneg_of_nonpos_of_nonpos g1.le (not_lt.1 hcon)
    linarith
  constructor
  · have : k0c2 x * (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) =
        oblX0 x 4 * (oblX2 x 5 * (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1)
          - oblX2 x 4 * (oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1)) := by
      unfold k0c2; linear_combination (oblX2 x 4) * hS5e
    have h2 : 0 < k0c2 x * (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) := by
      rw [this]; exact mul_pos (by linarith) Y2pos
    exact (mul_pos_iff_of_pos_right hS4).1 h2
  · have : k0c6 x * (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) =
        oblX0 x 4 * (oblX6 x 4 * (oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1)
          - oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1)) := by
      unfold k0c6; linear_combination (-(oblX6 x 4)) * hS5e
    have h2 : 0 < k0c6 x * (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) := by
      rw [this]; exact mul_pos (by linarith) X6pos
    exact (mul_pos_iff_of_pos_right hS4).1 h2

/-- Letter C2 (Carbon Id-C2) with the three frame signs `b3`, `b4`, `B1` as hypotheses. -/
private theorem m5_C2 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hdecK : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3)
    {s t : ℝ} (hs : 0 < s) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h4 : 1 ≤ oblX0 x 4)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) (hth2 : ‖x 5 - x 4‖ ^ 2 < ⟪x 2 - x 4, x 5 - x 4⟫)
    (hb1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) :
    LexLt3 (lexZ F k0V4L ![0, 0, 0] 1) (lexZ F k0V4L ![0, 0, 0] 2) ∨
      LexLt3 (lexZ F k0V4L ![0, 0, 0] 3) (lexZ F k0V4L ![0, 0, 0] 2) := by
  have T := M4.type24OfFac F
  obtain ⟨hb3, hb4⟩ := m5_b34 F hkJ h4
  obtain ⟨ha3, hc3⟩ := m5_obl_comb F hdec
  have hB1 : (s + t - 1) * oblX6 x 4 < t * k0c6 x := by
    have : t * k0c6 x - (s + t - 1) * oblX6 x 4 = -(oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4) := by
      rw [ha3, hc3]; unfold k0c6; ring
    linarith
  have hL := k0p2_L_pos x hth6
  have hNN := k0p2_NN_pos F
  have hee : ⟪x 5 - x 4, x 5 - x 4⟫ = ‖x 5 - x 4‖ ^ 2 := real_inner_self_eq_norm_sq _
  obtain ⟨K4a, -⟩ := k0_K4 F hkJ
  rw [hee] at K4a
  have K3 := k0_K3 F hkJ
  have hKa := k0_Kaff_zero F hkJ
  have hR2 := k0_R2 x
  have S1' := M4.inner_rep F 4 (x 5 - x 4)
  have hF4 := fac_eval F 3 4
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at hF4
  have hd2 := k0p3_decomp_inner F hdecK (x 2 - x 1)
  have hd3 := k0p3_decomp_inner F hdecK (x 3 - x 1)
  have hw3 := k0p4_w3 x s t hdec
  rw [hee] at hw3
  have n21 : ⟪F.N 3, x 2 - x 1⟫ = F.f 3 (x 2) - F.f 3 (x 1) := by rw [← F.hN]
  have n31 : ⟪F.N 3, x 3 - x 1⟫ = F.f 3 (x 3) - F.f 3 (x 1) := by rw [← F.hN]
  have f3z : F.f 3 (x 3) = 0 := F.zero 3 3 (by decide)
  have e21 : ⟪x 5 - x 4, x 2 - x 1⟫ = ⟪x 2 - x 4, x 5 - x 4⟫ - ⟪x 1 - x 4, x 5 - x 4⟫ := by
    rw [real_inner_comm (x 2 - x 1) (x 5 - x 4), show x 2 - x 1 = (x 2 - x 4) - (x 1 - x 4) by abel,
      inner_sub_left]
  have e31 : ⟪x 5 - x 4, x 3 - x 1⟫ = ⟪x 3 - x 4, x 5 - x 4⟫ - ⟪x 1 - x 4, x 5 - x 4⟫ := by
    rw [real_inner_comm (x 3 - x 1) (x 5 - x 4), show x 3 - x 1 = (x 3 - x 4) - (x 1 - x 4) by abel,
      inner_sub_left]
  have c21 : ⟪x 6 - x 4, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 4⟫ := real_inner_comm _ _
  have c31 : ⟪x 6 - x 4, x 3 - x 1⟫ = ⟪x 3 - x 1, x 6 - x 4⟫ := real_inner_comm _ _
  rw [e21, n21, c21] at hd2
  rw [e31, n31, c31, f3z] at hd3
  have i0 : ⟪x 0 - x 1, x 5 - x 4⟫ = ⟪x 0 - x 4, x 5 - x 4⟫ - ⟪x 1 - x 4, x 5 - x 4⟫ := by
    rw [show x 0 - x 1 = (x 0 - x 4) - (x 1 - x 4) by abel, inner_sub_left]
  have i2 : ⟪x 2 - x 1, x 5 - x 4⟫ = ⟪x 2 - x 4, x 5 - x 4⟫ - ⟪x 1 - x 4, x 5 - x 4⟫ := by
    rw [show x 2 - x 1 = (x 2 - x 4) - (x 1 - x 4) by abel, inner_sub_left]
  have i6 : ⟪x 6 - x 1, x 5 - x 4⟫ = ⟪x 6 - x 4, x 5 - x 4⟫ - ⟪x 1 - x 4, x 5 - x 4⟫ := by
    rw [show x 6 - x 1 = (x 6 - x 4) - (x 1 - x 4) by abel, inner_sub_left]
  have i4 : ⟪x 4 - x 1, x 5 - x 4⟫ = -⟪x 1 - x 4, x 5 - x 4⟫ := by
    rw [show x 4 - x 1 = -(x 1 - x 4) by abel, inner_neg_left]
  rw [i0, i2, i6, i4] at S1'
  have ha4 : 0 < oblX0 x 4 := by linarith
  have hb4' : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc4' : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hf6 := k0p2_facet3_six_neg F
  have hc6def : k0c6 x = oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 := rfl
  have hQ := m5_c2_real (oblX0 x 4) (oblX2 x 4) (oblX6 x 4) (oblX0 x 5) (oblX6 x 5) s t
    (‖x 5 - x 4‖ ^ 2) ⟪F.N 3, F.N 3⟫ ⟪x 6 - x 4, x 5 - x 4⟫ ⟪x 2 - x 4, x 5 - x 4⟫
    ⟪x 0 - x 4, x 5 - x 4⟫ ⟪x 1 - x 4, x 5 - x 4⟫ ⟪x 3 - x 4, x 5 - x 4⟫
    (F.f 3 (x 1)) (F.f 3 (x 2)) (F.f 3 (x 6)) ⟪x 2 - x 1, x 6 - x 4⟫ ⟪x 3 - x 1, x 6 - x 4⟫
    (k0c2 x) (k0c6 x) hc6def (by linarith) K4a K3
    (by linear_combination S1')
    (by linear_combination hF4)
    hw3 (by linear_combination hd2) (by linear_combination hd3)
    ha4 hc5 hs (by linarith) (by linarith) hb3 hb4 hB1 hL hNN hth6 hth2.le hf6
  rcases lt_or_ge 0 ⟪x 2 - x 1, x 6 - x 4⟫ with h | h
  · exact Or.inl (k0p2_lexLt_of_w F 1 2 h)
  · refine Or.inr (k0p2_lexLt_of_w F 3 2 ?_)
    by_contra hcon
    have h' : ⟪x 2 - x 3, x 6 - x 4⟫ = ⟪x 2 - x 1, x 6 - x 4⟫ - ⟪x 3 - x 1, x 6 - x 4⟫ := by
      rw [show x 2 - x 3 = (x 2 - x 1) - (x 3 - x 1) by abel, inner_sub_left]
    have hm : 0 < s + t - 1 := by linarith
    have hS4 : 0 < oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1 := by linarith
    have hcon' : ⟪x 2 - x 3, x 6 - x 4⟫ ≤ 0 := not_lt.1 hcon
    have q1 : (s + t - 1) * (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) * ⟪x 2 - x 1, x 6 - x 4⟫ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hm hS4).le h
    have q2 : oblX0 x 4 * (⟪x 2 - x 1, x 6 - x 4⟫ - ⟪x 3 - x 1, x 6 - x 4⟫) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ha4.le (by linarith)
    linarith

/-- Facets 2 and 6 (down), no `c4` hypothesis. -/
private theorem m5_f26 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hD : k0DK x < 0) :
    ⟪F.N 2, x 6 - x 4⟫ < 0 ∧ ⟪F.N 6, x 6 - x 4⟫ < 0 := by
  have h5 : 0 < oblX0 x 5 := (M4.type24OfFac F).X0_pos (v := 5) (by decide)
  refine ⟨?_, ?_⟩
  · have h := k0_S48_2 F hkJ
    have h' : oblX0 x 5 * ⟪F.N 2, x 6 - x 4⟫ < 0 := by
      rw [h]; exact mul_neg_of_neg_of_pos hD (neg_pos.2 (F.neg 2 6 (by decide)))
    exact neg_of_mul_neg_right h' h5.le
  · have h := k0_S48_6 F hkJ
    have h' : oblX0 x 5 * ⟪F.N 6, x 6 - x 4⟫ < 0 := by
      rw [h]; exact mul_neg_of_neg_of_pos hD (neg_pos.2 (F.neg 6 6 (by decide)))
    exact neg_of_mul_neg_right h' h5.le

/-- Facet 0 at `c4 = 1`: edge-on at level 0, down at level 1 (`<N0, x4 - x0> = f0 x4 < 0`). -/
private theorem m5_f0_eq (F : S0xFac 9 s0x_S24 x) (hc4 : oblX6 x 4 = 1) :
    ⟪F.N 0, x 6 - x 4⟫ = 0 ∧ ⟪F.N 0, x 4 - x 0⟫ < 0 := by
  refine ⟨?_, ?_⟩
  · rw [k0_v4_f0, hc4]; ring
  · rw [F.inner_sub, F.zero 0 0 (by decide), sub_zero]
    exact F.neg 0 4 (by decide)

/-- The rim letters of the view, in CNF. -/
private theorem m5_rim (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hdecK : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h4 : 1 ≤ oblX0 x 4) (hc4 : oblX6 x 4 ≤ 1)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) (hth2 : ‖x 5 - x 4‖ ^ 2 < ⟪x 2 - x 4, x 5 - x 4⟫)
    (hb1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) :
    LexRimFacts F k0V4L ![0, 0, 0] [[(4, 0), (4, 3)], [(0, 2), (3, 2)], [(0, 1), (0, 4), (2, 1)], [(1, 2), (3, 2)]] := by
  unfold LexRimFacts CnfP
  exact ⟨m5_B F hdecK ht hst hdec hth6, m5_Cmin F hdecK hs ht hst hdec hth6 hth2, m5_C1 F h4 hc4,
    m5_C2 F hkJ hdecK hs hst hdec h4 hth6 hth2 hb1⟩

/-- **M5**: Regime I with `c4 <= 1`: view 4:603 on rim 0 1 2 3 4 (CNF (B), (C-min), (C1'), (C2)). -/
theorem lexAny_of_v4603_c4le (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hI : K0RegI F) {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (h4 : 1 ≤ oblX0 x 4)
    (hD : k0DK x < 0) (hc4 : oblX6 x 4 ≤ 1)
    (hb1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) : Gen.LexAny F := by
  obtain ⟨hdecK, hth6, hth2⟩ := hI
  have hlr := m5_rim F hkJ hdecK hs ht hst hdec h4 hc4 hth6 hth2 hb1
  rcases lt_or_eq_of_le hc4 with hlt | heq
  · obtain ⟨f0, f2, f6⟩ : ⟪F.N 0, x 6 - x 4⟫ < 0 ∧ ⟪F.N 2, x 6 - x 4⟫ < 0 ∧ ⟪F.N 6, x 6 - x 4⟫ < 0 :=
      ⟨(k0p4_facets F hkJ hD hlt).1, (k0p4_facets F hkJ hD hlt).2.1, (k0p4_facets F hkJ hD hlt).2.2⟩
    exact lexAny_of_view F k0V4L ![0, 0, 0] k0p4Rim k0p4U k0p4Dn
      [(0, 0, .neg), (2, 0, .neg), (6, 0, .neg)] ⟨f0, f2, f6⟩ [] trivial [] trivial
      [[(4, 0), (4, 3)], [(0, 2), (3, 2)], [(0, 1), (0, 4), (2, 1)], [(1, 2), (3, 2)]] hlr (by decide)
  · obtain ⟨f0, f1⟩ := m5_f0_eq F heq
    obtain ⟨f2, f6⟩ := m5_f26 F hkJ hD
    exact lexAny_of_view F k0V4L ![0, 0, 0] k0p4Rim k0p4U k0p4Dn
      [(0, 0, .zero), (0, 1, .neg), (2, 0, .neg), (6, 0, .neg)] ⟨f0, f1, f2, f6⟩ [] trivial [] trivial
      [[(4, 0), (4, 3)], [(0, 2), (3, 2)], [(0, 1), (0, 4), (2, 1)], [(1, 2), (3, 2)]] hlr (by decide)

end Minimality.T24.OSpec
