module

public import Minimality.B17Bridge
public import Minimality.MidG0SeamT1B

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge

namespace Minimality.ResS37

variable {x : Fin 7 → ℝ³}

/-- (9): `D . M = D . N = M . v = 0` with `D = x4 - x6`, `M = x4 - x0`, `N = x5 - x0`, `v = x3 - x6`. -/
def P9 (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 4 - x 6, x 4 - x 0⟫ = 0 ∧ ⟪x 4 - x 6, x 5 - x 0⟫ = 0 ∧ ⟪x 4 - x 0, x 3 - x 6⟫ = 0

/-! ## 1. algebra: `n8 . E >= 0` gives `c > 1`, `m (c - 1) > a + b` -/

theorem cm_alg (p q r a b c w m I J : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 1 < r) (ha : 0 < a) (hb : 0 < b)
    (hw : w * p = q + r - 1) (hmr : p + q < m * (r - 1)) (hJ : J < 1)
    (e1 : p * I + q * J + r = 1) (e2 : a * I + b * J + c = 1)
    (hX : 0 < w * a - b - c + 1) (hJI : 0 ≤ J - I) : 1 < c ∧ a + b < m * (c - 1) := by
  have D1 : (a * q - b * p) * (1 - J) = p * (w * a - b - c + 1) := by
    linear_combination (-a) * hw - a * e1 + p * e2
  have D2 : (a * q - b * p) * (J - I) = (p + q) * (c - 1) - (a + b) * (r - 1) := by
    linear_combination (a + b) * e1 - (p + q) * e2
  have hD : 0 < a * q - b * p := by
    have h1 : 0 < (a * q - b * p) * (1 - J) := by rw [D1]; exact mul_pos hp hX
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (neg_nonneg.2 h) (sub_pos.2 hJ).le]
  have h2 : 0 ≤ (p + q) * (c - 1) - (a + b) * (r - 1) := by rw [← D2]; exact mul_nonneg hD.le hJI
  have hc : 1 < c := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ p + q) (sub_nonneg.2 h), mul_pos (by linarith : (0 : ℝ) < a + b)
      (sub_pos.2 hr)]
  refine ⟨hc, ?_⟩
  by_contra h
  push Not at h
  nlinarith [mul_nonneg (sub_pos.2 hr).le (sub_nonneg.2 h), mul_pos (sub_pos.2 hc) (sub_pos.2 hmr)]

theorem c_m_of_n8E (F : S0xFac 9 s0x_S24 x) (hr : 1 < Yf x 3 2)
    (hmr : Yf x 3 0 + Yf x 3 1 < o5_of x * (Yf x 3 2 - 1)) (h8 : 0 ≤ ⟪F.N 8, x 2 - x 0⟫) :
    1 < Yf x 4 2 ∧ Yf x 4 0 + Yf x 4 1 < o5_of x * (Yf x 4 2 - 1) := by
  have T := M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have ha : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  obtain ⟨a0, a1, a2⟩ := yf_obl F 3
  obtain ⟨b0, b1, b2⟩ := yf_obl F 4
  have hg : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
  set g := -F.f 8 (x 1) with hgdef
  set u0 := F.f 8 (x 0) - F.f 8 (x 1) with hu0
  set u2 := F.f 8 (x 2) - F.f 8 (x 1) with hu2
  have hJ : u2 / g < 1 := by
    rw [div_lt_one hg]; have := F.neg 8 2 (by decide); linarith
  have e3 := b17_frep F 8 3
  have e4 := b17_frep F 8 4
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  have e1 : oblX0 x 3 * (u0 / g) + oblX2 x 3 * (u2 / g) + oblX6 x 3 = 1 := by
    field_simp
    linear_combination (-1 : ℝ) * e3
  have e2 : oblX0 x 4 * (u0 / g) + oblX2 x 4 * (u2 / g) + oblX6 x 4 = 1 := by
    field_simp
    linear_combination (-1 : ℝ) * e4
  have hX := wd4_pos F
  have hwp := omega3_mul_X0 F
  have hmr' : oblX0 x 3 + oblX2 x 3 < o5_of x * (oblX6 x 3 - 1) := by rw [a0, a1, a2] at hmr; exact hmr
  have hr' : 1 < oblX6 x 3 := by rw [← a2]; exact hr
  have hJI : 0 ≤ u2 / g - u0 / g := by
    rw [← sub_div]
    apply div_nonneg _ hg.le
    have := F.inner_sub 8 2 0
    linarith
  have := cm_alg (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4) (omega3 x) (o5_of x)
    (u0 / g) (u2 / g) hp hq hr' ha hb hwp hmr' hJ e1 e2 hX hJI
  rw [b0, b1, b2]
  exact this

theorem n8N_alg (A B C m d e f b2 U0 U2 g n8N : ℝ) (hn : n8N = d * U0 + e * U2 + f * g - U0)
    (ho : f * m = d + e - 1) (hb : b2 = e * (A + B) - f * (m * B - C)) :
    (A + B) * n8N = f * ((A * m + C) * U0 + (B * m - C) * U2 + (A + B) * g) + b2 * (U2 - U0) := by
  subst hn hb
  linear_combination (-(A + B) * U0) * ho

theorem gram_aux (Av Bv Cv : ℝ³) (d e f : ℝ) :
    ⟪(d - 1) • Av + e • Bv + f • Cv, Bv - Av⟫ =
      (d - 1) * (⟪Av, Bv⟫ - ⟪Av, Av⟫) + e * (⟪Bv, Bv⟫ - ⟪Av, Bv⟫) + f * (⟪Cv, Bv⟫ - ⟪Cv, Av⟫) := by
  simp only [inner_add_left, inner_sub_right, real_inner_smul_left]
  rw [real_inner_comm Av Bv]; ring

theorem b2_frame (F : S0xFac 9 s0x_S24 x) :
    ⟪x 5 - x 0, x 2 - x 0⟫ =
      Yf x 5 1 * (A025 x + B025 x) - Yf x 5 2 * (o5_of x * B025 x - delta012 x) := by
  have h5 : x 5 - x 0 = (Yf x 5 0 - 1) • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) + Yf x 5 2 • (x 6 - x 1) := by
    have := hxY F 5
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, this]; module
  have hE : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  have ho := yf52_mul_o5 F
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := rfl
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  have c02 : ⟪x 6 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have c12 : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  rw [h5, hE, gram_aux, c02, c12]
  simp only [A025, B025, delta012, g00, g01, g11, g02, g12]
  linear_combination (⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) * ho

theorem facts_ws {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : B17Facts x F s t) : ⟪F.N 8, Wn x⟫ ≤ 0 := by
  unfold B17Facts at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hws, -, -⟩ := h; exact hws.2

theorem facts_h2 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : B17Facts x F s t) : 0 < ⟪F.N 2, x 6 - x 3⟫ := by
  unfold B17Facts at h
  obtain ⟨-, -, -, -, h2, -⟩ := h; exact h2

theorem facts_s35 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : B17Facts x F s t) : Wire60.Surv35 x := by
  unfold B17Facts at h
  obtain ⟨-, -, -, -, -, -, h, -⟩ := h; exact h

theorem facts_b2' {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : B17Facts x F s t) :
    0 < ⟪x 5 - x 0, x 2 - x 0⟫ := by
  unfold B17Facts at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hb2, -⟩ := h; exact hb2

/-- `n8 . N >= 0` and the Wsign survivor `n8 . W <= 0` give `n8 . E >= 0`. -/
theorem n8E_nonneg {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : B17Facts x F s t)
    (h8 : 0 ≤ ⟪F.N 8, x 5 - x 0⟫) : 0 ≤ ⟪F.N 8, x 2 - x 0⟫ := by
  have hws := facts_ws hF
  have hb2 := facts_b2' hF
  have hO : OB1 x := (facts_dom hF).1
  obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO
  have hg : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
  have hne : F.f 8 (x 1) ≠ 0 := (F.neg 8 1 (by decide)).ne
  have hk := yf52_pos' F
  have hA0 : 0 < A025 x := by unfold A025; exact hA
  have hB0 : 0 < B025 x := by unfold B025; exact hB
  have hAB : 0 < A025 x + B025 x := by linarith
  have hinner : ⟪F.N 8, Wn x⟫ = (Yf x 5 2 * (A025 x + B025 x))⁻¹ * (Yf x 5 2 * (-F.f 8 (x 1)) *
      ((A025 x * o5_of x + delta012 x) * ((F.f 8 (x 0) - F.f 8 (x 1)) / (-F.f 8 (x 1))) +
        (B025 x * o5_of x - delta012 x) * ((F.f 8 (x 2) - F.f 8 (x 1)) / (-F.f 8 (x 1))) +
        (A025 x + B025 x))) := by
    rw [Wn, real_inner_smul_right, inner_neg_right, inner_N_V025 F 8, F.zero 8 6 (by decide)]
    have : F.f 8 (x 1) ≠ 0 := (F.neg 8 1 (by decide)).ne
    field_simp
    ring
  have hS : (A025 x * o5_of x + delta012 x) * (F.f 8 (x 0) - F.f 8 (x 1)) +
      (B025 x * o5_of x - delta012 x) * (F.f 8 (x 2) - F.f 8 (x 1)) + (A025 x + B025 x) * (-F.f 8 (x 1)) ≤ 0 := by
    rw [hinner] at hws
    have hc : 0 < (Yf x 5 2 * (A025 x + B025 x))⁻¹ * (Yf x 5 2 * (-F.f 8 (x 1))) :=
      mul_pos (inv_pos.2 (mul_pos hk hAB)) (mul_pos hk hg)
    by_contra hn
    push Not at hn
    have hn' : 0 < ((A025 x * o5_of x + delta012 x) * ((F.f 8 (x 0) - F.f 8 (x 1)) / (-F.f 8 (x 1))) +
        (B025 x * o5_of x - delta012 x) * ((F.f 8 (x 2) - F.f 8 (x 1)) / (-F.f 8 (x 1))) +
        (A025 x + B025 x)) := by
      have e : ((A025 x * o5_of x + delta012 x) * ((F.f 8 (x 0) - F.f 8 (x 1)) / (-F.f 8 (x 1))) +
        (B025 x * o5_of x - delta012 x) * ((F.f 8 (x 2) - F.f 8 (x 1)) / (-F.f 8 (x 1))) +
        (A025 x + B025 x)) = ((A025 x * o5_of x + delta012 x) * (F.f 8 (x 0) - F.f 8 (x 1)) +
      (B025 x * o5_of x - delta012 x) * (F.f 8 (x 2) - F.f 8 (x 1)) + (A025 x + B025 x) * (-F.f 8 (x 1))) /
        (-F.f 8 (x 1)) := by
        field_simp
        ring
      rw [e]; exact div_pos hn hg
    nlinarith [mul_pos hc hn']
  have e5 := b17_frep F 8 5
  rw [F.zero 8 6 (by decide)] at e5
  obtain ⟨y0, y1, y2⟩ := yf_obl F 5
  rw [← y0, ← y1, ← y2] at e5
  have hn : ⟪F.N 8, x 5 - x 0⟫ = Yf x 5 0 * (F.f 8 (x 0) - F.f 8 (x 1)) + Yf x 5 1 * (F.f 8 (x 2) - F.f 8 (x 1)) +
      Yf x 5 2 * (-F.f 8 (x 1)) - (F.f 8 (x 0) - F.f 8 (x 1)) := by
    rw [F.inner_sub]; linear_combination e5
  have key := n8N_alg (A025 x) (B025 x) (delta012 x) (o5_of x) (Yf x 5 0) (Yf x 5 1) (Yf x 5 2) ⟪x 5 - x 0, x 2 - x 0⟫
    (F.f 8 (x 0) - F.f 8 (x 1)) (F.f 8 (x 2) - F.f 8 (x 1)) (-F.f 8 (x 1)) ⟪F.N 8, x 5 - x 0⟫ hn
    (yf52_mul_o5 F) (b2_frame F)
  have hn8E : ⟪F.N 8, x 2 - x 0⟫ = (F.f 8 (x 2) - F.f 8 (x 1)) - (F.f 8 (x 0) - F.f 8 (x 1)) := by
    rw [F.inner_sub]; ring
  rw [hn8E]
  by_contra hneg
  push Not at hneg
  nlinarith [mul_pos hb2 (neg_pos.2 hneg), mul_nonneg hAB.le h8, mul_nonneg hk.le (neg_nonneg.2 hS)]

/-! ## 2. `k < 0` when `D . M = D . N = 0` -/

theorem k_neg (F : S0xFac 9 s0x_S24 x) (hDM : ⟪x 4 - x 6, x 4 - x 0⟫ = 0)
    (hDN : ⟪x 4 - x 6, x 5 - x 0⟫ = 0) : ⟪x 4 - x 6, x 2 - x 0⟫ < 0 := by
  have hPM : ⟪F.N 3, x 4 - x 0⟫ = 0 := perp24 F 3 4 0 (by decide) (by decide)
  have hPN : ⟪F.N 3, x 5 - x 0⟫ = 0 := perp24 F 3 5 0 (by decide) (by decide)
  have hPD : 0 < ⟪F.N 3, x 4 - x 6⟫ := by
    rw [F.inner_sub, F.zero 3 4 (by decide)]; linarith [F.neg 3 6 (by decide)]
  have hPE : ⟪F.N 3, x 2 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 2 (by decide)]
  have hMD : ⟪x 4 - x 0, x 4 - x 6⟫ = 0 := by rw [real_inner_comm]; exact hDM
  have hND : ⟪x 5 - x 0, x 4 - x 6⟫ = 0 := by rw [real_inner_comm]; exact hDN
  obtain ⟨ε, -, hε, -⟩ := MidG0SeamT1B.sgn_dets F
  have hdet : det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) ≠ 0 := by
    intro h; rw [h, mul_zero] at hε; exact lt_irrefl _ hε
  have hPP := nn24 F 3
  have hDD : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have q1 := det_perp' (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) (F.N 3) hPM hPN
  have hδ : det3 (x 4 - x 0) (x 5 - x 0) (F.N 3) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at q1
    rcases mul_eq_zero.1 q1 with h | h
    · exact hdet h
    · exact hPP.ne' h
  have qa := det_perp' (x 4 - x 0) (x 5 - x 0) (x 4 - x 6) (F.N 3) hPM hPN
  have qb := det_perp' (x 4 - x 0) (x 5 - x 0) (x 2 - x 0) (F.N 3) hPM hPN
  have qc := det_perp' (x 4 - x 0) (x 5 - x 0) (x 2 - x 0) (x 4 - x 6) hDM hDN
  have key : det3 (x 4 - x 0) (x 5 - x 0) (F.N 3) *
      (⟪x 4 - x 6, x 2 - x 0⟫ * ⟪F.N 3, x 4 - x 6⟫ - ⟪F.N 3, x 2 - x 0⟫ * ⟪x 4 - x 6, x 4 - x 6⟫) = 0 := by
    linear_combination (-⟪x 4 - x 6, x 2 - x 0⟫) * qa - ⟪F.N 3, F.N 3⟫ * qc + ⟪x 4 - x 6, x 4 - x 6⟫ * qb
  have key' := (mul_eq_zero.1 key).resolve_left hδ
  by_contra h
  push Not at h
  nlinarith [mul_nonneg h hPD.le, mul_pos (neg_pos.2 hPE) hDD]

/-! ## 3. the D-view -/

theorem lp_or {a b c : ℝ} (hc : 0 < c) : LexPos3 a b c ∨ LexPos3 (-a) (-b) (-c) := by
  rcases lt_trichotomy a 0 with h | h | h
  · exact Or.inr (Or.inl (neg_pos.2 h))
  · rcases lt_trichotomy b 0 with h' | h' | h'
    · exact Or.inr (Or.inr ⟨by rw [h, neg_zero], Or.inl (neg_pos.2 h')⟩)
    · exact Or.inl (Or.inr ⟨h, Or.inr ⟨h', hc⟩⟩)
    · exact Or.inl (Or.inr ⟨h, Or.inl h'⟩)
  · exact Or.inl (Or.inl h)

def rimDa : ZMod 5 → Fin 7 := ![0, 4, 3, 2, 5]
def rimDb : ZMod 4 → Fin 7 := ![0, 4, 3, 5]
theorem rimDa_inj : Function.Injective rimDa := by decide
theorem rimDb_inj : Function.Injective rimDb := by decide
theorem rimDa_cyc : S0xCycUD s0x_S24 rimDa {3, 6} {0, 1, 2, 4, 5, 7, 8} := by decide +kernel
theorem rimDb_cyc : S0xCycUD s0x_S24 rimDb {3} {0, 1, 2, 4, 5, 6, 7, 8} := by decide +kernel

example : pairsRU 5 [(1, 0), (2, 1), (3, 2), (3, 4), (4, 0)] = true := by decide
example : pairsRU 4 [(1, 0), (2, 1), (3, 0)] = true := by decide
example : pairsRU 4 [(0, 1), (3, 2)] = true := by decide
example : pairsRU 4 [(0, 1), (2, 1), (3, 0)] = true := by decide
example : pairsRU 4 [(0, 1), (1, 2), (0, 3)] = true := by decide

theorem dview_lexAny (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hs : s ≤ 1)
    (hDM : ⟪x 4 - x 6, x 4 - x 0⟫ = 0) (hDN : ⟪x 4 - x 6, x 5 - x 0⟫ = 0)
    (hMv : 0 < ⟪x 4 - x 0, x 3 - x 6⟫) (hk : ⟪x 4 - x 6, x 2 - x 0⟫ < 0)
    (hc : 1 < Yf x 4 2) (hmc : Yf x 4 0 + Yf x 4 1 < o5_of x * (Yf x 4 2 - 1)) : Gen.LexAny F := by
  have hMD : ⟪x 4 - x 0, x 4 - x 6⟫ = 0 := by rw [real_inner_comm]; exact hDM
  have hND : ⟪x 5 - x 0, x 4 - x 6⟫ = 0 := by rw [real_inner_comm]; exact hDN
  have hED : ⟪x 2 - x 0, x 4 - x 6⟫ < 0 := by rw [real_inner_comm]; exact hk
  have e34 : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
    have : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
    rw [this, hx3, sub_smul, one_smul]; abel
  have hM3 : ⟪x 4 - x 0, x 3 - x 4⟫ = ⟪x 4 - x 0, x 3 - x 6⟫ := by
    have : x 3 - x 6 = (x 3 - x 4) + (x 4 - x 6) := by abel
    rw [this, inner_add_right, hMD, add_zero]
  have hM3' : ⟪x 4 - x 0, x 3 - x 4⟫ = (s - 1) * ⟪x 4 - x 0, x 4 - x 0⟫ + t * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [e34, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hMM : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hb4 : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 hs) hMM.le, mul_nonneg ht.le (neg_nonneg.2 h)]
  have hx3D : ⟪x 3 - x 0, x 4 - x 6⟫ = 0 := by
    rw [hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left, hMD, hND]; ring
  have hx34D : ⟪x 3 - x 4, x 4 - x 6⟫ = 0 := by
    rw [e34, inner_add_left, real_inner_smul_left, real_inner_smul_left, hMD, hND]; ring
  -- facet signs at D
  have hf0 : ⟪F.N 0, x 4 - x 6⟫ < 0 := by
    have e4 := b17_frep F 0 4
    rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e4
    obtain ⟨-, -, y2⟩ := yf_obl F 4
    rw [← y2] at e4
    have h6 := F.neg 0 6 (by decide)
    rw [F.inner_sub]
    nlinarith [mul_pos (sub_pos.2 hc) (neg_pos.2 h6)]
  have hf1 : ⟪F.N 1, x 4 - x 6⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 6 (by decide)]; linarith [F.neg 1 4 (by decide)]
  have hf5 : ⟪F.N 5, x 4 - x 6⟫ < 0 := by
    rw [F.inner_sub, F.zero 5 6 (by decide)]; linarith [F.neg 5 4 (by decide)]
  have hf7 : ⟪F.N 7, x 4 - x 6⟫ < 0 := by
    rw [F.inner_sub, F.zero 7 6 (by decide)]; linarith [F.neg 7 4 (by decide)]
  have hf3 : 0 < ⟪F.N 3, x 4 - x 6⟫ := by
    rw [F.inner_sub, F.zero 3 4 (by decide)]; linarith [F.neg 3 6 (by decide)]
  have hf4D : ⟪F.N 4, x 4 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 4 (by decide), F.zero 4 6 (by decide)]; ring
  have hf4M : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
  have hf8D : ⟪F.N 8, x 4 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring
  have hf2 : ⟪F.N 2, x 4 - x 6⟫ < 0 := by
    have e4 := b17_frep F 2 4
    have e5 := b17_frep F 2 5
    rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e4 e5
    rw [F.zero 2 5 (by decide)] at e5
    obtain ⟨a0, a1, a2⟩ := yf_obl F 4
    obtain ⟨d0, d1, d2⟩ := yf_obl F 5
    rw [← a0, ← a1, ← a2] at e4
    rw [← d0, ← d1, ← d2] at e5
    have ho := yf52_mul_o5 F
    have hk5 := yf52_pos' F
    have h1 := F.neg 2 1 (by decide)
    have h6 : F.f 2 (x 6) = (o5_of x + 1) * F.f 2 (x 1) := by
      apply mul_left_cancel₀ hk5.ne'
      linear_combination (-1 : ℝ) * e5 + (-F.f 2 (x 1)) * ho
    rw [h6] at e4
    have : F.f 2 (x 4) - F.f 2 (x 6) =
        F.f 2 (x 1) * (o5_of x * (Yf x 4 2 - 1) - (Yf x 4 0 + Yf x 4 1)) := by
      rw [h6]; linear_combination e4
    rw [F.inner_sub, this]
    exact mul_neg_of_neg_of_pos h1 (by linarith)
  -- tilt facets
  have g4 : LexPos3 (-⟪F.N 4, x 4 - x 6⟫) (-⟪F.N 4, -(x 4 - x 0)⟫) (-⟪F.N 4, x 5 - x 0⟫) :=
    lp_tie2 (by rw [hf4D, neg_zero]) (by rw [inner_neg_right, hf4M]; simp) (neg_pos.2 (f5_n4 F))
  have g8 : LexPos3 (-⟪F.N 8, x 4 - x 6⟫) (-⟪F.N 8, -(x 4 - x 0)⟫) (-⟪F.N 8, x 5 - x 0⟫) :=
    lp_tie (by rw [hf8D, neg_zero]) (by rw [inner_neg_right, neg_neg]; exact n8_F4_pos F)
  -- depth comparisons
  have l40 : LL x (x 4 - x 6) (-(x 4 - x 0)) (x 5 - x 0) 4 0 := by
    refine ll_tie x ?_ (Or.inl ?_)
    · rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left, hMD, neg_zero]
    · rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left, inner_neg_right, neg_neg]; exact hMM
  have l34 : LL x (x 4 - x 6) (-(x 4 - x 0)) (x 5 - x 0) 3 4 := by
    refine ll_tie x ?_ (Or.inl ?_)
    · rw [show x 4 - x 3 = -(x 3 - x 4) by abel, inner_neg_left, hx34D, neg_zero]
    · rw [show x 4 - x 3 = -(x 3 - x 4) by abel, inner_neg_left, inner_neg_right, neg_neg,
        real_inner_comm, hM3]; exact hMv
  have l23 : LL x (x 4 - x 6) (-(x 4 - x 0)) (x 5 - x 0) 2 3 := llb x (by rw [hx3D]; exact hED)
  have l25 : LL x (x 4 - x 6) (-(x 4 - x 0)) (x 5 - x 0) 2 5 := llb x (by rw [hND]; exact hED)
  have l50 : LL x (x 4 - x 6) (-(x 4 - x 0)) (x 5 - x 0) 5 0 := by
    refine ll_tie x ?_ (Or.inl ?_)
    · rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_left, hND, neg_zero]
    · rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_left, inner_neg_right, neg_neg, real_inner_comm]
      exact hb4
  have c0 : rimDa ((0 : ℕ) : ZMod 5) = 0 := by decide
  have c1 : rimDa ((1 : ℕ) : ZMod 5) = 4 := by decide
  have c2 : rimDa ((2 : ℕ) : ZMod 5) = 3 := by decide
  have c3 : rimDa ((3 : ℕ) : ZMod 5) = 2 := by decide
  have c4 : rimDa ((4 : ℕ) : ZMod 5) = 5 := by decide
  have d0 : rimDb ((0 : ℕ) : ZMod 4) = 0 := by decide
  have d1 : rimDb ((1 : ℕ) : ZMod 4) = 4 := by decide
  have d2 : rimDb ((2 : ℕ) : ZMod 4) = 3 := by decide
  have d3 : rimDb ((3 : ℕ) : ZMod 4) = 5 := by decide
  rcases lp_or (a := ⟪F.N 6, x 4 - x 6⟫) (b := ⟪F.N 6, -(x 4 - x 0)⟫) (f5_n6 F) with h6 | h6
  · refine gen_closer F rimDa (by norm_num) rimDa_inj _ _ rimDa_cyc (x 4 - x 6) (-(x 4 - x 0)) (x 5 - x 0)
      ?_ ?_ [(1, 0), (2, 1), (3, 2), (3, 4), (4, 0)] ?_ (by decide)
    · intro t' ht'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl
      · exact lp_pos hf3
      · exact h6
    · intro t' ht'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact lp_neg hf0
      · exact lp_neg hf1
      · exact lp_neg hf2
      · exact g4
      · exact lp_neg hf5
      · exact lp_neg hf7
      · exact g8
    · intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl | rfl
      · simp only [c1, c0]; exact l40
      · simp only [c2, c1]; exact l34
      · simp only [c3, c2]; exact l23
      · simp only [c3, c4]; exact l25
      · simp only [c4, c0]; exact l50
  · refine gen_closer F rimDb (by norm_num) rimDb_inj _ _ rimDb_cyc (x 4 - x 6) (-(x 4 - x 0)) (x 5 - x 0)
      ?_ ?_ [(1, 0), (2, 1), (3, 0)] ?_ (by decide)
    · intro t' ht'
      simp only [Finset.mem_singleton] at ht'
      subst ht'
      exact lp_pos hf3
    · intro t' ht'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact lp_neg hf0
      · exact lp_neg hf1
      · exact lp_neg hf2
      · exact g4
      · exact lp_neg hf5
      · exact h6
      · exact lp_neg hf7
      · exact g8
    · intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl
      · simp only [d1, d0]; exact l40
      · simp only [d2, d1]; exact l34
      · simp only [d3, d0]; exact l50

/-! ## 4. the `h = 0` reduction -/

theorem h0_reduce {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : B17Facts x F s t) (hs : s ≤ 1)
    (h8 : 0 ≤ ⟪F.N 8, x 5 - x 0⟫) (hDM : ⟪x 4 - x 6, x 4 - x 0⟫ = 0) (hDN : ⟪x 4 - x 6, x 5 - x 0⟫ = 0) :
    P9 x := by
  have hx3 := facts_hx3 hF
  have ht := facts_ht hF
  have hk := k_neg F hDM hDN
  have e34 : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
    have : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
    rw [this, hx3, sub_smul, one_smul]; abel
  have hDv : 0 < ⟪x 4 - x 6, x 3 - x 6⟫ := by
    have : x 3 - x 6 = (x 3 - x 4) + (x 4 - x 6) := by abel
    have hDD : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ :=
      real_inner_self_pos.2 (sub_ne_zero.2 ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
    rw [this, inner_add_right, e34, inner_add_right, real_inner_smul_right, real_inner_smul_right, hDM, hDN]
    linarith
  have hMv0 : 0 ≤ ⟪x 4 - x 0, x 3 - x 6⟫ := by
    rcases facts_s35 hF with h | h
    · exact h
    · exfalso
      have e : x 4 - x 6 = (x 4 - x 0) - (x 6 - x 0) := by abel
      rw [e, inner_sub_left] at hDv
      linarith
  refine ⟨hDM, hDN, ?_⟩
  rcases hMv0.lt_or_eq with h | h
  · exfalso
    have hO := (facts_dom hF).1
    obtain ⟨hc, hmc⟩ := c_m_of_n8E F (facts_hr hF) (Minimality.B17.m_r_gt F (facts_h2 hF)) (n8E_nonneg hF h8)
    exact facts_hnl hF (dview_lexAny F hx3 ht hs hDM hDN h hk hc hmc)
  · exact h.symm

/-- (2) the `s = 1` piece `P9h` of `resS1_reduce` is exactly `P9`. -/
theorem p9h_reduce {F : S0xFac 9 s0x_S24 x} {t : ℝ} (hF : B17Facts x F 1 t) (hP : P9h x) : P9 x := by
  obtain ⟨h46, hh, -⟩ := hP
  have hDN : ⟪x 4 - x 6, x 5 - x 0⟫ = 0 := by
    have : x 4 - x 6 = (x 4 - x 0) - (x 6 - x 0) := by abel
    rw [this, inner_sub_left]; linarith
  have h8 : 0 ≤ ⟪F.N 8, x 5 - x 0⟫ :=
    ((n8_F5_sign F (facts_hx3 hF) (facts_ht hF)).2.2 rfl).ge
  exact h0_reduce hF le_rfl h8 hh hDN


/-! ## 5. ResS37 -/

theorem s37_close (F : S0xFac 9 s0x_S24 x)
    (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫) (h8 : 0 < ⟪F.N 8, x 5 - x 0⟫)
    (prs : List (ℕ × ℕ)) (h : ∀ p ∈ prs, LL x (x 5 - x 0) (-(x 4 - x 0)) (-(x 2 - x 0))
      (ppShort (p.1 : ℕ)) (ppShort (p.2 : ℕ))) (hok : pairsRU 4 prs = true) : Gen.LexAny F := by
  refine gen_closer F ppShort (by norm_num) ppShort_inj _ _ ppShort_cyc (x 5 - x 0) (-(x 4 - x 0))
    (-(x 2 - x 0)) ?_ ?_ prs h hok
  · intro t' ht'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl | rfl
    · exact f5_up_neg F h7 2 (by decide)
    · exact f5_up_neg F h7 3 (by decide)
    · exact f5_up_neg F h7 6 (by decide)
    · exact f5_up_neg F h7 7 (by decide)
    · rw [inner_neg_right, inner_neg_right]; exact lp_pos h8
  · intro t' ht'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl
    · exact lp_neg (f5_n0 F)
    · exact lp_neg (f5_n1 F)
    · exact lp_neg (f5_n4 F)
    · exact lp_neg h5

theorem resS37_reduce' {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : B17Facts x F s t)
    (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0) (hs : s < 1) (h8 : 0 < ⟪F.N 8, x 5 - x 0⟫) (hst : Stratum37 x) :
    P8 x ∨ P9 x := by
  have hx3 := facts_hx3 hF
  have ht := facts_ht hF
  have h7 := facts_h7 hF
  have hnl := facts_hnl hF
  have hb2 := facts_hb2 hF
  have hb5 := inner_F5_pos F
  have hst' : ⟪x 4 - x 0, x 5 - x 0⟫ = ⟪x 6 - x 0, x 5 - x 0⟫ := hst
  have hDN : ⟪x 4 - x 6, x 5 - x 0⟫ = 0 := by
    have : x 4 - x 6 = (x 4 - x 0) - (x 6 - x 0) := by abel
    rw [this, inner_sub_left]; linarith
  have e0 : ppShort ((0 : ℕ) : ZMod 4) = 0 := by decide
  have e1 : ppShort ((1 : ℕ) : ZMod 4) = 2 := by decide
  have e2 : ppShort ((2 : ℕ) : ZMod 4) = 6 := by decide
  have e3 : ppShort ((3 : ℕ) : ZMod 4) = 4 := by decide
  have l02 : LL x (x 5 - x 0) (-(x 4 - x 0)) (-(x 2 - x 0)) 0 2 := llb0 x hb2
  have t46 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0 := by
    rw [show x 6 - x 4 = -(x 4 - x 6) by abel, inner_neg_left, hDN, neg_zero]
  -- (A) 4 < 6 resolved by the tilts of the 0264 sector
  have hA : LL x (x 5 - x 0) (-(x 4 - x 0)) (-(x 2 - x 0)) 4 6 → False := by
    intro l46
    refine hnl (s37_close F h5 h7 h8 [(0, 1), (3, 2)] ?_ (by decide))
    intro pr hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl
    · simp only [e0, e1]; exact l02
    · simp only [e3, e2]; exact l46
  have hPD : ⟪x 4 - x 6, x 4 - x 0⟫ = ⟪x 4 - x 6, x 4 - x 0⟫ := rfl
  rcases lt_trichotomy ⟪x 4 - x 6, x 4 - x 0⟫ 0 with hh | hh | hh
  · -- h < 0
    left
    by_cases hneg : ⟪x 4 - x 0, x 5 - x 0⟫ < 0
    · exfalso
      refine hnl (s37_close F h5 h7 h8 [(0, 1), (2, 1), (3, 0)] ?_ (by decide))
      intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl
      · simp only [e0, e1]; exact l02
      · simp only [e2, e1]; exact llb x (by linarith)
      · simp only [e3, e0]
        exact ll_of_lt (by simp only [inner_sub_left] at hneg; linarith)
    by_cases hc2 : ⟪x 2 - x 0, x 5 - x 0⟫ < ⟪x 6 - x 0, x 5 - x 0⟫
    · exfalso
      refine hnl (s37_close F h5 h7 h8 [(0, 1), (1, 2), (0, 3)] ?_ (by decide))
      intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl
      · simp only [e0, e1]; exact l02
      · simp only [e1, e2]; exact llb x hc2
      · simp only [e0, e3]; exact llb0 x (by linarith)
    push Not at hneg hc2
    have c0 : rimN ((0 : ℕ) : ZMod 5) = 0 := by decide
    have c1 : rimN ((1 : ℕ) : ZMod 5) = 4 := by decide
    have c2 : rimN ((2 : ℕ) : ZMod 5) = 6 := by decide
    have c3 : rimN ((3 : ℕ) : ZMod 5) = 2 := by decide
    have c4 : rimN ((4 : ℕ) : ZMod 5) = 5 := by decide
    have l46 : LL x (x 5 - x 0) (x 4 - x 0) (-(x 2 - x 0)) 4 6 :=
      ll_tie x t46 (Or.inl (by
        rw [show x 6 - x 4 = -(x 4 - x 6) by abel, inner_neg_left]; linarith))
    by_cases hc : ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 2 - x 0, x 5 - x 0⟫ ∨
        ⟪x 5 - x 0, x 5 - x 0⟫ < ⟪x 2 - x 0, x 5 - x 0⟫
    · exfalso
      apply hnl
      rcases hc with hc | hc
      · refine sectorN_closer F hx3 ht hs.le h5 h7 [(1, 2), (2, 3), (0, 4)] ?_ (by decide)
        intro pr hpr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl | rfl
        · simp only [c1, c2]; exact l46
        · simp only [c2, c3]; exact llb x hc
        · simp only [c0, c4]; exact llb0 x hb5
      · refine sectorN_closer F hx3 ht hs.le h5 h7 [(1, 2), (4, 3), (0, 4)] ?_ (by decide)
        intro pr hpr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl | rfl
        · simp only [c1, c2]; exact l46
        · simp only [c4, c3]; exact llb x hc
        · simp only [c0, c4]; exact llb0 x hb5
    · push Not at hc
      exact ⟨hh, hst', le_antisymm hc2 hc.1, hc.2⟩
  · right
    by_cases hk : 0 < ⟪x 4 - x 6, x 2 - x 0⟫
    · exfalso
      refine hA (ll_tie x t46 (Or.inr ⟨?_, ?_⟩))
      · rw [show x 6 - x 4 = -(x 4 - x 6) by abel, inner_neg_left, inner_neg_right, neg_neg]
        exact hh
      · rw [show x 6 - x 4 = -(x 4 - x 6) by abel, inner_neg_left, inner_neg_right, neg_neg]; exact hk
    · exact h0_reduce hF hs.le h8.le hh hDN
  · exfalso
    refine hA (ll_tie x t46 (Or.inl ?_))
    rw [show x 6 - x 4 = -(x 4 - x 6) by abel, inner_neg_left, inner_neg_right, neg_neg]; exact hh

theorem resS37_reduce {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : B17Facts x F s t)
    (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0) (hs : s < 1) (h8 : 0 < ⟪F.N 8, x 5 - x 0⟫) (hst : Stratum37 x) :
    Open38 x ∨ P8 x ∨ P9 x :=
  Or.inr (resS37_reduce' hF h5 hs h8 hst)

theorem resS37_of {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hE : B17Facts x F s t → 1 < Yf x 5 0 → s < 1 → P8 x ∨ P9 x → False) : ResS37 x F s t := by
  intro hF hd h5 hs h8 hst
  exact hE hF hd hs (resS37_reduce' hF h5 hs h8 hst)

theorem resS1_of_P9 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h38 : ResOpen38 x F s t)
    (hE : B17Facts x F s t → 1 < Yf x 5 0 → s = 1 → P11 x ∨ P8 x ∨ P9 x → False) : ResS1 x F s t := by
  refine resS1_of h38 ?_
  intro hF hd hs1 e
  subst hs1
  refine hE hF hd rfl ?_
  rcases e with e | e | e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (p9h_reduce hF e))

end Minimality.ResS37
