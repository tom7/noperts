module

public import Minimality.Type24ViewGen
public import Minimality.A581
public import Minimality.A8
public import Minimality.R13Kill

/-!
# A583: `R13` / `R14` on `CoreRestDomain` via a lex view at `V025`

Referee of Carbon A583 (w727/a583t; exact census w727/a581t/np_m0.txt, 13,843 R13-oriented points).
* `n4_v025_neg` (Theorem 1, Fact 1): `⟪N4, V025⟫ < 0` from `R13`'s `n3 < 0`, `n4 > 0` at `V126`, `OB1`, `CbarIn`,
  Lemma M, `a, d ≤ 1`, `q, r ≤ 1`, `d + f > 1`, hole rows `2, 3`, and `M1` only when `K = o4 o5 - o5 - 2 ≤ 0`
  (pure core `n4_f1_pos`: Carbon's two certificates, with `≤` where Carbon had `<`).
* `fact3` / `fact3'` (Lemma 3): `h025 4 ≤ 1` (or `s ≤ 1`) ⇒ `h3 < h4 ∨ h3 < 0`.  NOTE: `h025 4 ≤ 1` is NOT a fact of
  `R13`: it fails on 8,341 of the 13,843 census points.
* `lexAny_v025` (Theorem 2, simplified): view `V025`, tilt `x0 - x2` (`x2 - x0` on one `D, D` branch), second tilt
  `x1 - x0`: `LexAny` from the `V025` census signs, the `V025` facts with closed guards, and no double tie
  `h3 = h6 = 1`.  No `LC025Tie` / `LC025Fail` case split is needed (ties included).  `n8_nondeg`: the lex sign of `346`
  is never zero.
* `r13_false`, `r14_false`, `lc126_red_core'`: on `CoreRestDomain`, `R13` and `R14` are empty modulo `RegionA583`
  (region bits) and `OpenA583` (`N3 < 0`, `N7 > 0` at `V025`, the facts, the double tie): SAMPLED, not proved.
-/

@[expose] public section

namespace Minimality.A583

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.FootView126
  Minimality.FootView025 Minimality.LC126Red Minimality.TailK2Close Minimality.T24.ResidueRows
  Minimality.T24.TailCerts Minimality.TailR0Cells Minimality.H24K.SAT Minimality.Frame Minimality.CoverOB1
  Minimality.T24.Corner Minimality.T24.Sym

variable {x : Fin 7 → ℝ³}

/-! ### Fact 1, pure part -/

/-- **Step 1 (pure).**  Lemma M (`p - 1 = s (a - 1) + t (d - 1)`, `q = s b + t e`), `e (1 - a) ≤ b (1 - d)`,
`q ≤ 1`, `d ≤ 1` ⇒ `d + e - 1 ≤ e p`. -/
theorem step1_ep {a b d e p q s t : ℝ} (hs : 0 < s)
    (hp : p - 1 = s * (a - 1) + t * (d - 1)) (hq : q = s * b + t * e)
    (hw : e * (1 - a) ≤ b * (1 - d)) (hq1 : q ≤ 1) (hd : d ≤ 1) : d + e - 1 ≤ e * p := by
  have key : e - e * p = s * (e * (1 - a) - b * (1 - d)) + q * (1 - d) := by
    linear_combination (-e) * hp + (d - 1) * hq
  nlinarith [mul_nonneg hs.le (sub_nonneg.2 hw), mul_nonneg (sub_nonneg.2 hq1) (sub_nonneg.2 hd)]

/-- **Theorem 1 (pure).**  With `T = o4 (o5 + 1) / o3`, `K = o4 o5 - o5 - 2`:
`K ≤ 0`: `F1 = (o5+1) n4 + T hole4 + (T - (o4 o5 - 1)) (G00 + h02) - K (h01 - h12)`;
`K > 0`: `F1 = (o5+1) n4 + (K/e) hole5 + (T - (K/e) f) hole4 + C00 G00 + C02 h02 + K (1 + o3) h12`.
`F1 = A (o5 + 1) + (o4 + 1) δ - B (o4 o5 - 1)` (`A = G11 + h01`, `B = G00 + h01`, `δ = h02 - h12`). -/
theorem n4_f1_pos {g00 g11 g22 h01 h02 h12 d e f o3 o4 o5 : ℝ}
    (hg00 : 0 < g00) (h02p : 0 ≤ h02) (h12p : 0 ≤ h12)
    (ho3 : 0 < o3) (ho4 : 0 < o4) (ho5 : 0 < o5) (he : 0 < e)
    (ho5d : f * o5 = d + e - 1) (hdf : 1 < d + f) (hst : o3 * (f * o5) ≤ e)
    (hole4 : 0 ≤ -g00 + o3 * g22 + (o3 - 1) * h02)
    (hole5 : 0 ≤ (d - 1) * g00 + f * o3 * g22 - e * h01 - ((d - 1) * o3 + f) * h02 - e * o3 * h12)
    (hn4 : 0 < g11 - o4 * g22 - (o4 - 1) * h12)
    (hM1 : o4 * o5 - o5 - 2 ≤ 0 → h12 ≤ h01) :
    0 < (g11 + h01) * (o5 + 1) + (o4 + 1) * (h02 - h12) - (g00 + h01) * (o4 * o5 - 1) := by
  set T := o4 * (o5 + 1) / o3 with hTdef
  have hT : T * o3 = o4 * (o5 + 1) := by rw [hTdef]; field_simp
  have hTpos : 0 < T := by positivity
  have hTe : o4 * (o5 + 1) * (f * o5) ≤ T * e := by
    have h1 := mul_le_mul_of_nonneg_left hst hTpos.le
    have h2 : T * (o3 * (f * o5)) = o4 * (o5 + 1) * (f * o5) := by
      linear_combination (f * o5) * hT
    linarith
  have hlowE : e * (T - (o4 * o5 - 1)) - (o4 * o5 * (d + f - 1) + e) =
      T * e - o4 * (o5 + 1) * (f * o5) := by
    linear_combination (o4 * o5) * ho5d
  have hlow : o4 * o5 * (d + f - 1) + e ≤ e * (T - (o4 * o5 - 1)) := by linarith
  have hP : 0 < o4 * o5 * (d + f - 1) + e := by
    have := mul_pos (mul_pos ho4 ho5) (sub_pos.2 hdf); linarith
  have hTm : 0 < T - (o4 * o5 - 1) := by
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos he.le h]
  by_cases hK : o4 * o5 - o5 - 2 ≤ 0
  · have hM := hM1 hK
    have key : (g11 + h01) * (o5 + 1) + (o4 + 1) * (h02 - h12) - (g00 + h01) * (o4 * o5 - 1) =
        (o5 + 1) * (g11 - o4 * g22 - (o4 - 1) * h12) + T * (-g00 + o3 * g22 + (o3 - 1) * h02) +
        (T - (o4 * o5 - 1)) * (g00 + h02) + (-(o4 * o5 - o5 - 2)) * (h01 - h12) := by
      linear_combination (-(g22 + h02)) * hT
    rw [key]
    have t1 := mul_pos (by linarith : (0 : ℝ) < o5 + 1) hn4
    have t2 := mul_nonneg hTpos.le hole4
    have t3 := mul_pos hTm (by linarith : (0 : ℝ) < g00 + h02)
    have t4 := mul_nonneg (by linarith : (0 : ℝ) ≤ -(o4 * o5 - o5 - 2)) (sub_nonneg.2 hM)
    linarith
  · push Not at hK
    set κ := (o4 * o5 - o5 - 2) / e with hκdef
    have hκ : κ * e = o4 * o5 - o5 - 2 := by rw [hκdef]; field_simp
    have hκpos : 0 < κ := by positivity
    have key : (g11 + h01) * (o5 + 1) + (o4 + 1) * (h02 - h12) - (g00 + h01) * (o4 * o5 - 1) =
        (o5 + 1) * (g11 - o4 * g22 - (o4 - 1) * h12) +
        κ * ((d - 1) * g00 + f * o3 * g22 - e * h01 - ((d - 1) * o3 + f) * h02 - e * o3 * h12) +
        (T - κ * f) * (-g00 + o3 * g22 + (o3 - 1) * h02) +
        ((T - (o4 * o5 - 1)) - κ * (d + f - 1)) * g00 +
        ((T - (o4 * o5 - 1)) + κ * o3 * (d + f - 1)) * h02 +
        (o4 * o5 - o5 - 2) * (1 + o3) * h12 := by
      linear_combination (-(g22 + h02)) * hT + (h01 + o3 * h12) * hκ
    -- `T - κ f > 0`
    have hc4 : 0 < T - κ * f := by
      have h1 := mul_le_mul_of_nonneg_left hst hκpos.le
      have h2 : (T - κ * f) * (o3 * o5) = o4 * (o5 + 1) * o5 - κ * (o3 * (f * o5)) := by
        linear_combination o5 * hT
      have h3 : 0 < (T - κ * f) * (o3 * o5) := by
        rw [h2]; nlinarith [mul_pos (mul_pos ho4 ho5) ho5]
      exact (pos_iff_pos_of_mul_pos h3).2 (mul_pos ho3 ho5)
    -- `C00 > 0`
    have hC00 : 0 < (T - (o4 * o5 - 1)) - κ * (d + f - 1) := by
      have h1 : e * ((T - (o4 * o5 - 1)) - κ * (d + f - 1)) =
          e * (T - (o4 * o5 - 1)) - (o4 * o5 - o5 - 2) * (d + f - 1) := by
        linear_combination (-(d + f - 1)) * hκ
      have h2 : 0 < e * ((T - (o4 * o5 - 1)) - κ * (d + f - 1)) := by
        rw [h1]; nlinarith [mul_pos (by linarith : (0 : ℝ) < o5 + 2) (sub_pos.2 hdf)]
      exact (pos_iff_pos_of_mul_pos h2).1 he
    have hC02 : 0 < (T - (o4 * o5 - 1)) + κ * o3 * (d + f - 1) := by
      have := mul_pos (mul_pos hκpos ho3) (sub_pos.2 hdf); linarith
    rw [key]
    have t1 := mul_pos (by linarith : (0 : ℝ) < o5 + 1) hn4
    have t2 := mul_nonneg hκpos.le hole5
    have t3 := mul_nonneg hc4.le hole4
    have t4 := mul_pos hC00 hg00
    have t5 := mul_nonneg hC02.le h02p
    have t6 := mul_nonneg (mul_nonneg hK.le (by linarith : (0 : ℝ) ≤ 1 + o3)) h12p
    linarith

/-! ### Fact 3 -/

/-- **Lemma 3 (pure).**  `h3 - 1 = s (h4 - 1) - t`, `s, t > 0`, `s + t > 1`, `h4 ≤ 1` ⇒ `h3 < h4 ∨ h3 < 0`. -/
theorem fact3_pure {h3 h4 s t : ℝ} (hL : h3 - 1 = s * (h4 - 1) - t) (hs : 0 ≤ s) (ht : 0 < t) (hst : 1 < s + t)
    (h4le : h4 ≤ 1) : h3 < h4 ∨ h3 < 0 := by
  by_cases h0 : h4 ≤ 0
  · right; nlinarith [mul_nonpos_of_nonneg_of_nonpos hs h0]
  · left
    push Not at h0
    by_cases hs1 : s ≤ 1
    · nlinarith [mul_nonneg (sub_nonneg.2 hs1) h0.le]
    · push Not at hs1
      nlinarith [mul_nonneg (sub_nonneg.2 hs1.le) (sub_nonneg.2 h4le)]

/-- **Fact 3.**  `h025 4 ≤ 1` ⇒ `h025 3 < h025 4 ∨ h025 3 < 0` (Lemma M, `Den025 ≠ 0`). -/
theorem fact3 (F : S0xFac 9 s0x_S24 x) (hD : Den025 x ≠ 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h4 : h025 x 4 ≤ 1) :
    h025 x 3 < h025 x 4 ∨ h025 x 3 < 0 :=
  fact3_pure (h025_L5 F hD hx3) hs.le ht (by linarith [(facts_of_fac F hs ht hx3).hst]) h4

/-- **Lemma 3, extended (pure).**  As `fact3_pure` with `s ≤ 1 ∨ h4 ≤ 1` (`s ≤ 1` alone suffices). -/
theorem fact3_pure' {h3 h4 s t : ℝ} (hL : h3 - 1 = s * (h4 - 1) - t) (hs : 0 ≤ s) (ht : 0 < t)
    (hst : 1 < s + t) (hor : s ≤ 1 ∨ h4 ≤ 1) : h3 < h4 ∨ h3 < 0 := by
  rcases hor with hs1 | h4le
  · by_cases h0 : h4 ≤ 0
    · right; nlinarith [mul_nonpos_of_nonneg_of_nonpos hs h0]
    · left; push Not at h0; nlinarith [mul_nonneg (sub_nonneg.2 hs1) h0.le]
  · exact fact3_pure hL hs ht hst h4le

/-- **Fact 3, extended.**  `s ≤ 1 ∨ h025 4 ≤ 1` ⇒ `h025 3 < h025 4 ∨ h025 3 < 0`. -/
theorem fact3' (F : S0xFac 9 s0x_S24 x) (hD : Den025 x ≠ 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hor : s ≤ 1 ∨ h025 x 4 ≤ 1) :
    h025 x 3 < h025 x 4 ∨ h025 x 3 < 0 :=
  fact3_pure' (h025_L5 F hD hx3) hs.le ht (by linarith [(facts_of_fac F hs ht hx3).hst]) hor

/-! ### Fact 1, geometric form -/

theorem a583_yf_obl (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    Yf x v 0 = oblX0 x v ∧ Yf x v 1 = oblX2 x v ∧ Yf x v 2 = oblX6 x v := by
  have hob := frameY_eq_obl (frameE_det_ne_of_fac F) v
  refine ⟨?_, ?_, ?_⟩ <;> simp [Yf, hob]

theorem omega3_yf (F : S0xFac 9 s0x_S24 x) : omega3 x = (Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0 := by
  obtain ⟨h0, h1, h2⟩ := a583_yf_obl F 3
  rw [h0, h1, h2]; rfl

theorem omega4_yf (F : S0xFac 9 s0x_S24 x) : omega4 x = (Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1 := by
  obtain ⟨h0, h1, h2⟩ := a583_yf_obl F 4
  rw [h0, h1, h2]; rfl

/-- **Theorem 1 (A583).**  On `R13`'s facet signs at `V126` (`n3 < 0`, `n4 > 0`), with `OB1`, `CbarIn`, Lemma M,
`a, d ≤ 1`, `q ≤ 1`, `q + r ≤ 2`, `d + f > 1` (`BoxR1a` shape), hole rows `2, 3` and `M1` when `K = o4 o5 - o5 - 2 ≤ 0`:
facet `046` is strictly down at `V025`. -/
theorem n4_v025_neg (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : T24.CbarIn x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hq : Yf x 3 1 ≤ 1) (hqr : Yf x 3 1 + Yf x 3 2 ≤ 2)
    (hdf : 1 < Yf x 5 0 + Yf x 5 2) (hR : HoleRows x)
    (hn3 : ⟪F.N 3, V126 x⟫ < 0) (hn4 : 0 < ⟪F.N 4, V126 x⟫)
    (hM1 : (Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1 * o5_of x - o5_of x - 2 ≤ 0 → -Gm x 1 2 ≤ -Gm x 0 1) :
    ⟪F.N 4, V025 x⟫ < 0 := by
  have H : Facts (Yf x) s t := facts_of_fac F hs ht hx3
  have hp := H.p30
  have hb := H.p41
  have hc := H.p42
  have he := H.p51
  have hf := H.p52
  have hM0 : Yf x 3 0 - 1 = s * (Yf x 4 0 - 1) + t * (Yf x 5 0 - 1) := by
    have := congrFun H.hx3 0; simp [H.hY0, Matrix.vecHead, Matrix.vecTail] at this; linarith
  have hM1' : Yf x 3 1 = s * Yf x 4 1 + t * Yf x 5 1 := by
    have := congrFun H.hx3 1; simp [H.hY0, Matrix.vecHead, Matrix.vecTail] at this; linarith
  obtain ⟨hA, hB, -, -⟩ := v126_pos_of_ob1 F hO
  have hac : 0 < Yf x 4 0 + Yf x 4 2 - 1 := by
    have h4 := hC.2.1; rw [omega4_yf F] at h4; exact (div_pos_iff_of_pos_right hb).mp h4
  -- facet `0345` through `x4`, `x5`
  have hk3 : 0 < -F.f 3 (x 1) := neg_pos.mpr (F.neg 3 1 (by decide))
  have h36 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have ev34 := fac_eval_Yf F 3 4
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at ev34
  have ev35 := fac_eval_Yf F 3 5
  rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at ev35
  have hN3V : ⟪F.N 3, V126 x⟫ =
      A126 x * (F.f 3 (x 2) - F.f 3 (x 1)) + B126 x * (F.f 3 (x 6) - F.f 3 (x 1)) := by
    unfold V126; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub, F.inner_sub]
  -- facet `046` at `V126`
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have ev44 := fac_eval_Yf F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev44
  have hf42 : Yf x 4 1 * ⟪F.N 4, x 2 - x 1⟫ = (1 - Yf x 4 0 - Yf x 4 2) * (-F.f 4 (x 1)) := by
    rw [F.inner_sub]; linear_combination -ev44
  have hev4 : Yf x 4 1 * ⟪F.N 4, V126 x⟫ =
      (-F.f 4 (x 1)) * ((1 - Yf x 4 0 - Yf x 4 2) * A126 x + Yf x 4 1 * B126 x) := by
    unfold V126; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 4 6 1, F.zero 4 6 (by decide), zero_sub]
    linear_combination A126 x * hf42
  have hn4' : 0 < (1 - Yf x 4 0 - Yf x 4 2) * A126 x + Yf x 4 1 * B126 x := by
    have h := mul_pos hb hn4; rw [hev4] at h; exact (pos_iff_pos_of_mul_pos h).1 hk4
  obtain ⟨hz, -⟩ := A581.n3_core (vy := F.f 3 (x 2) - F.f 3 (x 1)) (vz := F.f 3 (x 6) - F.f 3 (x 1))
    (k := -F.f 3 (x 1)) (A := A126 x) (B := B126 x) hb hac ha (by linarith) hA (by linear_combination -ev34) (by linarith)
    (by rw [hN3V] at hn3; exact hn3)
  have hec_fb : 0 < Yf x 5 1 * Yf x 4 2 - Yf x 5 2 * Yf x 4 1 := by
    have ha1 := H.a1
    simp only [H.hY0, H.hY1] at ha1
    rw [show (![0, 0, 0] : Fin 3 → ℝ) - ![1, 0, 0] = ![-1, 0, 0] from by
      ext i; fin_cases i <;> norm_num] at ha1
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at ha1
    simp at ha1
    linarith
  have hwk : (-F.f 3 (x 1)) * (Yf x 5 1 * (1 - Yf x 4 0) - Yf x 4 1 * (1 - Yf x 5 0)) =
      (Yf x 5 1 * Yf x 4 2 - Yf x 5 2 * Yf x 4 1) * (F.f 3 (x 6) - F.f 3 (x 1)) := by
    linear_combination Yf x 5 1 * ev34 - Yf x 4 1 * ev35
  have hw : Yf x 5 1 * (1 - Yf x 4 0) ≤ Yf x 4 1 * (1 - Yf x 5 0) := by
    have h1 : (Yf x 5 1 * Yf x 4 2 - Yf x 5 2 * Yf x 4 1) * (F.f 3 (x 6) - F.f 3 (x 1)) < 0 :=
      mul_neg_of_pos_of_neg hec_fb hz
    rw [← hwk] at h1
    have := (mul_neg_iff.mp h1)
    rcases this with ⟨-, h⟩ | ⟨h, -⟩
    · linarith
    · linarith
  have hep := step1_ep hs hM0 hM1' hw hq hd
  -- `ω3`
  have ho3 : 0 < omega3 x := hC.1
  have ho3p : omega3 x * Yf x 3 0 = Yf x 3 1 + Yf x 3 2 - 1 := by
    rw [omega3_yf F]; field_simp
  have ho5f : Yf x 5 2 * o5_of x = Yf x 5 0 + Yf x 5 1 - 1 := by
    rw [o5_of]; field_simp
  have ho5 : 0 < o5_of x := by
    have := hC.2.2.1
    have hob := a583_yf_obl F 5
    rw [o5_of, hob.1, hob.2.1, hob.2.2]; exact this
  have hst : omega3 x * (Yf x 5 2 * o5_of x) ≤ Yf x 5 1 := by
    rw [ho5f]
    have h1 := mul_le_mul_of_nonneg_left hep ho3.le
    have h2 : omega3 x * (Yf x 5 1 * Yf x 3 0) = Yf x 5 1 * (Yf x 3 1 + Yf x 3 2 - 1) := by
      linear_combination Yf x 5 1 * ho3p
    nlinarith
  set o4 := (Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1 with ho4def
  have ho4b : o4 * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := by rw [ho4def]; field_simp
  have ho4 : 0 < o4 := div_pos hac hb
  have hg00 : 0 < Gm x 0 0 := by
    have := gm_quad F 1 0 0 (by norm_num); simpa using this
  have hO' : 0 ≤ -Gm x 0 1 ∧ 0 ≤ -Gm x 0 2 ∧ 0 ≤ -Gm x 1 2 := by
    have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := by simp [Gm, frameGram]
    have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := by simp [Gm, frameGram]
    have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := by simp [Gm, frameGram]
    rw [g01, g02, g12]; exact ⟨by linarith [hO.1], by linarith [hO.2.1], by linarith [hO.2.2]⟩
  have hn4g : 0 < Gm x 1 1 - o4 * Gm x 2 2 - (o4 - 1) * (-Gm x 1 2) := by
    have e1 : Yf x 4 1 * (Gm x 1 1 - o4 * Gm x 2 2 - (o4 - 1) * (-Gm x 1 2)) =
        (1 - Yf x 4 0 - Yf x 4 2) * A126 x + Yf x 4 1 * B126 x := by
      unfold A126 B126; linear_combination (-(Gm x 2 2 - Gm x 1 2)) * ho4b
    have h := hn4'; rw [← e1] at h; exact (pos_iff_pos_of_mul_pos h).1 hb
  have hF1 := n4_f1_pos (g11 := Gm x 1 1) hg00 hO'.2.1 hO'.2.2 ho3 ho4 ho5 he ho5f
    (by linarith) hst hR.2.2.1 hR.2.2.2 hn4g hM1
  have hX : A025 x * Yf x 4 1 * (Yf x 5 0 + Yf x 5 1 - 1 + Yf x 5 2) +
      B025 x * (Yf x 4 1 * Yf x 5 2 - (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1)) +
      (Yf x 4 1 + (Yf x 4 0 + Yf x 4 2 - 1)) * Yf x 5 2 * delta012 x =
      Yf x 4 1 * Yf x 5 2 * ((Gm x 1 1 + -Gm x 0 1) * (o5_of x + 1) + (o4 + 1) * (-Gm x 0 2 - -Gm x 1 2) -
        (Gm x 0 0 + -Gm x 0 1) * (o4 * o5_of x - 1)) := by
    unfold A025 B025 delta012
    linear_combination (-(Yf x 4 1 * (Gm x 1 1 - Gm x 0 1)) + (Gm x 0 0 - Gm x 0 1) * o4 * Yf x 4 1) * ho5f +
      ((Gm x 0 0 - Gm x 0 1) * (Yf x 5 0 + Yf x 5 1 - 1) - Yf x 5 2 * (-Gm x 0 2 - -Gm x 1 2)) * ho4b
  have hk : 0 < (-F.f 4 (x 1)) / Yf x 4 1 := div_pos hk4 hb
  have hXpos : 0 < A025 x * Yf x 4 1 * (Yf x 5 0 + Yf x 5 1 - 1 + Yf x 5 2) +
      B025 x * (Yf x 4 1 * Yf x 5 2 - (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1)) +
      (Yf x 4 1 + (Yf x 4 0 + Yf x 4 2 - 1)) * Yf x 5 2 * delta012 x := by
    rw [hX]; exact mul_pos (mul_pos hb hf) hF1
  rw [ChainTails.n4_V025_eq F hb hf, neg_mul, neg_lt_zero]
  exact mul_pos hk hXpos

/-! ### Theorem 2: lex view `(V025, ±(x0 - x2), x1 - x0)` -/

/-- The four rims of the `V025` view with `025` pushed down (`6`, `8` down / up). -/
def rDD : ZMod 4 → Fin 7 := ![0, 2, 3, 6]
def rUD : ZMod 5 → Fin 7 := ![0, 2, 5, 3, 6]
def rDU : ZMod 5 → Fin 7 := ![0, 2, 3, 4, 6]
def rUU : ZMod 6 → Fin 7 := ![0, 2, 5, 3, 4, 6]

theorem rDD_inj : Function.Injective rDD := by intro a b h; revert a b h; decide
theorem rUD_inj : Function.Injective rUD := by intro a b h; revert a b h; decide
theorem rDU_inj : Function.Injective rDU := by intro a b h; revert a b h; decide
theorem rUU_inj : Function.Injective rUU := by intro a b h; revert a b h; decide

theorem rDD_cyc : S0xCycUD s0x_S24 rDD {0, 1, 5, 7} {2, 3, 4, 6, 8} := by decide
theorem rUD_cyc : S0xCycUD s0x_S24 rUD {0, 1, 5, 6, 7} {2, 3, 4, 8} := by decide
theorem rDU_cyc : S0xCycUD s0x_S24 rDU {0, 1, 5, 7, 8} {2, 3, 4, 6} := by decide
theorem rUU_cyc : S0xCycUD s0x_S24 rUU {0, 1, 5, 6, 7, 8} {2, 3, 4} := by decide

theorem a583_lx1 {a b c a' b' c' : ℝ} (h : a < a') : LexCell.LexLt3 (a, b, c) (a', b', c') :=
  Or.inl (by simp only; linarith)
theorem a583_lx2 {a b c a' b' c' : ℝ} (h1 : a = a') (h : b < b') : LexCell.LexLt3 (a, b, c) (a', b', c') :=
  Or.inr ⟨by simp only; linarith, Or.inl (by simp only; linarith)⟩

/-- Rim `0-2-3-6`, `z2 < z0` at level 1. -/
theorem ru_DDp (b d g : Fin 7 → ℝ) (e02 : b 0 = b 2) (l : d 2 < d 0)
    (hc : b 3 < b 2 ∨ b 0 < b 6 ∨ b 3 < b 6) :
    LexCell.RobUniLex (fun i => (b (rDD i), d (rDD i), g (rDD i))) :=
  ViewGen.robUniLex_of_cnf (fun i => (b (rDD i), d (rDD i), g (rDD i)))
    [[(1, 0)], [(2, 1), (0, 3), (2, 3)]]
    ⟨a583_lx2 e02.symm l, hc.imp a583_lx1 (Or.imp a583_lx1 a583_lx1)⟩ (by decide)

/-- Rim `0-2-3-6`, `z0 < z2` at level 1. -/
theorem ru_DDm (b d g : Fin 7 → ℝ) (e02 : b 0 = b 2) (l : d 0 < d 2)
    (hc : b 2 < b 3 ∨ b 6 < b 0 ∨ b 6 < b 3) :
    LexCell.RobUniLex (fun i => (b (rDD i), d (rDD i), g (rDD i))) :=
  ViewGen.robUniLex_of_cnf (fun i => (b (rDD i), d (rDD i), g (rDD i)))
    [[(0, 1)], [(1, 2), (3, 0), (3, 2)]]
    ⟨a583_lx2 e02 l, hc.imp a583_lx1 (Or.imp a583_lx1 a583_lx1)⟩ (by decide)

/-- Rim `0-2-5-3-6`. -/
theorem ru_UD (b d g : Fin 7 → ℝ) (e02 : b 0 = b 2) (l : d 2 < d 0) (h52 : b 5 < b 2)
    (hc : b 3 < b 6 ∨ b 3 < b 5) :
    LexCell.RobUniLex (fun i => (b (rUD i), d (rUD i), g (rUD i))) :=
  ViewGen.robUniLex_of_cnf (fun i => (b (rUD i), d (rUD i), g (rUD i)))
    [[(1, 0)], [(2, 1)], [(3, 4), (3, 2)]]
    ⟨a583_lx2 e02.symm l, a583_lx1 h52, hc.imp a583_lx1 a583_lx1⟩ (by decide)

/-- Rim `0-2-3-4-6`. -/
theorem ru_DU (b d g : Fin 7 → ℝ) (e02 : b 0 = b 2) (l : d 2 < d 0)
    (h46 : LexCell.LexLt3 (b 4, d 4, g 4) (b 6, d 6, g 6))
    (hc : b 3 < b 4 ∨ b 3 < b 2) :
    LexCell.RobUniLex (fun i => (b (rDU i), d (rDU i), g (rDU i))) :=
  ViewGen.robUniLex_of_cnf (fun i => (b (rDU i), d (rDU i), g (rDU i)))
    [[(1, 0)], [(3, 4)], [(2, 3), (2, 1)]]
    ⟨a583_lx2 e02.symm l, h46, hc.imp a583_lx1 a583_lx1⟩ (by decide)

/-- Rim `0-2-5-3-4-6`. -/
theorem ru_UU (b d g : Fin 7 → ℝ) (e02 : b 0 = b 2) (l : d 2 < d 0) (h52 : b 5 < b 2)
    (h46 : LexCell.LexLt3 (b 4, d 4, g 4) (b 6, d 6, g 6))
    (hc : b 3 < b 4 ∨ b 3 < b 5) :
    LexCell.RobUniLex (fun i => (b (rUU i), d (rUU i), g (rUU i))) :=
  ViewGen.robUniLex_of_cnf (fun i => (b (rUU i), d (rUU i), g (rUU i)))
    [[(1, 0)], [(2, 1)], [(4, 5)], [(3, 4), (3, 2)]]
    ⟨a583_lx2 e02.symm l, a583_lx1 h52, h46, hc.imp a583_lx1 a583_lx1⟩ (by decide)

theorem perp2 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 2, x 0 - x 2⟫ = 0 := by
  rw [F.inner_sub, F.zero 2 0 (by decide), F.zero 2 2 (by decide), sub_self]

/-! ### The degenerate facet-`346` case is impossible -/

theorem a583_perp_identity (e nU nD v1 v2 : ℝ³) (hU : ⟪nU, e⟫ = 0) (hD : ⟪nD, e⟫ = 0) :
    ⟪e, e⟫ * (⟪nU, v1⟫ * ⟪nD, v2⟫ - ⟪nD, v1⟫ * ⟪nU, v2⟫) = Split.det3 e nU nD * Split.det3 e v1 v2 := by
  linear_combination (norm := skip) (⟪e, v2⟫ * ⟪nU, v1⟫ - ⟪e, v1⟫ * ⟪nU, v2⟫) * hD -
    (⟪e, v2⟫ * ⟪nD, v1⟫ - ⟪e, v1⟫ * ⟪nD, v2⟫) * hU
  simp only [Split.det3, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, star_trivial]
  ring

theorem a583_zero_of_perp {b d1 d2 y : ℝ³} (hdet : Split.det3 b d1 d2 ≠ 0)
    (h0 : ⟪y, b⟫ = 0) (h1 : ⟪y, d1⟫ = 0) (h2 : ⟪y, d2⟫ = 0) : y = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h0 h1 h2
  simp only [star_trivial] at h0 h1 h2
  have key : ∀ i, Split.det3 b d1 d2 * y i = 0 := by
    intro i
    simp only [Split.det3]
    fin_cases i
    · simp only [Fin.zero_eta]
      linear_combination
        (d1 1 * d2 2 - d1 2 * d2 1) * h0 + (d2 1 * b 2 - d2 2 * b 1) * h1 + (b 1 * d1 2 - b 2 * d1 1) * h2
    · simp only [Fin.mk_one]
      linear_combination
        (d1 2 * d2 0 - d1 0 * d2 2) * h0 + (d2 2 * b 0 - d2 0 * b 2) * h1 + (b 2 * d1 0 - b 0 * d1 2) * h2
    · simp only [Fin.reduceFinMk]
      linear_combination
        (d1 0 * d2 1 - d1 1 * d2 0) * h0 + (d2 0 * b 1 - d2 1 * b 0) * h1 + (b 0 * d1 1 - b 1 * d1 0) * h2
  ext i
  exact (mul_eq_zero.1 (key i)).resolve_left hdet

/-- `(V025, x0 - x2, x1 - x0)` is a basis (`012` up, `025` edge-on at `V025`). -/
theorem det_v025_ne (F : S0xFac 9 s0x_S24 x) (hN0 : 0 < ⟪F.N 0, V025 x⟫) (hN2 : ⟪F.N 2, V025 x⟫ = 0) :
    Split.det3 (V025 x) (x 0 - x 2) (x 1 - x 0) ≠ 0 := by
  have h0e : ⟪F.N 0, x 0 - x 2⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide), F.zero 0 2 (by decide), sub_self]
  have hI := a583_perp_identity (x 0 - x 2) (F.N 0) (F.N 2) (V025 x) (x 1 - x 0) h0e (perp2 F)
  have n2d : ⟪F.N 2, x 1 - x 0⟫ < 0 := A581.dn_of_mem F (by decide) (by decide)
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hne : x 0 - x 2 ≠ 0 := sub_ne_zero.2 (fun h => absurd (hx h) (by decide))
  have hsq := real_inner_self_pos.2 hne
  intro h
  have hsw : Split.det3 (x 0 - x 2) (V025 x) (x 1 - x 0) = 0 := by
    have : Split.det3 (x 0 - x 2) (V025 x) (x 1 - x 0) = -Split.det3 (V025 x) (x 0 - x 2) (x 1 - x 0) := by
      simp only [Split.det3]; ring
    rw [this, h, neg_zero]
  rw [hsw, mul_zero, hN2, zero_mul, sub_zero] at hI
  have : 0 < ⟪x 0 - x 2, x 0 - x 2⟫ * (⟪F.N 0, V025 x⟫ * -⟪F.N 2, x 1 - x 0⟫) :=
    mul_pos hsq (mul_pos hN0 (neg_pos.2 n2d))
  nlinarith

/-- The `346` degenerate exclusion of `OpenA583` holds. -/
theorem n8_nondeg (F : S0xFac 9 s0x_S24 x) (hN0 : 0 < ⟪F.N 0, V025 x⟫) (hN2 : ⟪F.N 2, V025 x⟫ = 0) :
    ¬ (⟪F.N 8, V025 x⟫ = 0 ∧ ⟪F.N 8, x 0 - x 2⟫ = 0 ∧ ⟪F.N 8, x 1 - x 0⟫ = 0) := by
  rintro ⟨a, b, c⟩
  have h0 := a583_zero_of_perp (y := F.N 8) (det_v025_ne F hN0 hN2) a b c
  have h13 : ⟪F.N 8, x 1 - x 3⟫ < 0 := A581.dn_of_mem F (by decide) (by decide)
  rw [h0, inner_zero_left] at h13
  exact lt_irrefl _ h13

/-- Generic `V025` lex view `(V025, d1, x1 - x0)` on a rim. -/
theorem lexAny_v025_rim {k : ℕ} [NeZero k] (hk : 4 ≤ k) (F : S0xFac 9 s0x_S24 x) {c : ZMod k → Fin 7}
    (hc : Function.Injective c) {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn) (d1 : ℝ³)
    (hU : ∀ t ∈ U, LexCell.LexPos3 ⟪F.N t, V025 x⟫ ⟪F.N t, d1⟫ ⟪F.N t, x 1 - x 0⟫)
    (hD : ∀ t ∈ Dn, LexCell.LexPos3 (-⟪F.N t, V025 x⟫) (-⟪F.N t, d1⟫) (-⟪F.N t, x 1 - x 0⟫))
    (hR : LexCell.RobUniLex (fun i => (⟪x (c i), V025 x⟫, ⟪x (c i), d1⟫, ⟪x (c i), x 1 - x 0⟫))) :
    Gen.LexAny F :=
  ⟨k, inferInstance, c, U, Dn, V025 x, d1, x 1 - x 0, hk, hc, hcyc, hU, hD, hR⟩

/-- **Theorem 2 (A583), lex view at `V025`.**  Census signs at `V025` (`0, 1, 5, 7` up, `3, 4` down, `025` edge-on),
the `V025` facts with closed guards (`h4 ≤ h6` and `h3 < h4 ∨ h3 < 0` when `0 ≤ ⟪N6, V⟫ ∨ 0 ≤ ⟪N8, V⟫`; `h4 < h6`
lexicographically when `0 ≤ ⟪N8, V⟫`) and no double tie `h3 = h6 = 1` ⇒ `LexAny` (tilt `x0 - x2`, or `x2 - x0` on
the `D, D` rim when `N6, N8 < 0` and `h3 ≥ 1 ≥ h6`). -/
theorem lexAny_v025 (F : S0xFac 9 s0x_S24 x) (hDen : 0 < Den025 x)
    (hN0 : 0 < ⟪F.N 0, V025 x⟫) (hN1 : 0 < ⟪F.N 1, V025 x⟫) (hN2 : ⟪F.N 2, V025 x⟫ = 0)
    (hN3 : ⟪F.N 3, V025 x⟫ < 0) (hN4 : ⟪F.N 4, V025 x⟫ < 0) (hN5 : 0 < ⟪F.N 5, V025 x⟫)
    (hN7 : 0 < ⟪F.N 7, V025 x⟫)
    (hFC : 0 ≤ ⟪F.N 6, V025 x⟫ ∨ 0 ≤ ⟪F.N 8, V025 x⟫ →
      h025 x 4 ≤ h025 x 6 ∧ (h025 x 3 < h025 x 4 ∨ h025 x 3 < 0))
    (hF8 : 0 ≤ ⟪F.N 8, V025 x⟫ →
      h025 x 4 < h025 x 6 ∨ (h025 x 4 = h025 x 6 ∧ ⟪x 4, x 0 - x 2⟫ < ⟪x 6, x 0 - x 2⟫))
    (hQ : ¬ (h025 x 3 = 1 ∧ h025 x 6 = 1)) :
    Gen.LexAny F := by
  have h8 := n8_nondeg F hN0 hN2
  have hbl : ∀ i j, h025 x i < h025 x j → ⟪x i, V025 x⟫ < ⟪x j, V025 x⟫ := by
    intro i j h
    simp only [h025] at h
    have := (div_lt_div_iff_of_pos_right hDen).1 h
    rw [inner_sub_left, inner_sub_left] at this; linarith
  obtain ⟨h5, h0, h2⟩ := h025_502 F hDen.ne'
  have e02 : ⟪x 0, V025 x⟫ = ⟪x 2, V025 x⟫ := by
    have h := h0.trans h2.symm
    simp only [h025] at h
    have := (div_left_inj₀ hDen.ne').1 h
    rw [inner_sub_left, inner_sub_left] at this; linarith
  have hbe : ∀ i j, h025 x i = h025 x j → ⟪x i, V025 x⟫ = ⟪x j, V025 x⟫ := by
    intro i j h
    simp only [h025] at h
    have := (div_left_inj₀ hDen.ne').1 h
    rw [inner_sub_left, inner_sub_left] at this; linarith
  have L46 : (h025 x 4 < h025 x 6 ∨ (h025 x 4 = h025 x 6 ∧ ⟪x 4, x 0 - x 2⟫ < ⟪x 6, x 0 - x 2⟫)) →
      LexCell.LexLt3 (⟪x 4, V025 x⟫, ⟪x 4, x 0 - x 2⟫, ⟪x 4, x 1 - x 0⟫)
        (⟪x 6, V025 x⟫, ⟪x 6, x 0 - x 2⟫, ⟪x 6, x 1 - x 0⟫) := by
    rintro (h | ⟨h, h'⟩)
    · exact a583_lx1 (hbl 4 6 h)
    · exact a583_lx2 (hbe 4 6 h) h'
  have h52 : ⟪x 5, V025 x⟫ < ⟪x 2, V025 x⟫ := hbl 5 2 (by rw [h5, h2]; norm_num)
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hne : x 0 - x 2 ≠ 0 := sub_ne_zero.2 (fun h => absurd (hx h) (by decide))
  have hsq := real_inner_self_pos.2 hne
  have hd02 : ⟪x 2, x 0 - x 2⟫ < ⟪x 0, x 0 - x 2⟫ := by
    rw [inner_sub_left] at hsq; linarith
  have e20 : x 2 - x 0 = -(x 0 - x 2) := by abel
  have hd20 : ⟪x 0, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫ := by
    rw [e20, inner_neg_right, inner_neg_right]; linarith
  have p2 := perp2 F
  have p2' : ⟪F.N 2, x 2 - x 0⟫ = 0 := by rw [e20, inner_neg_right, p2, neg_zero]
  have n2d : ⟪F.N 2, x 1 - x 0⟫ < 0 := A581.dn_of_mem F (by decide) (by decide)
  have L2 : ∀ d1 : ℝ³, ⟪F.N 2, d1⟫ = 0 →
      LexCell.LexPos3 (-⟪F.N 2, V025 x⟫) (-⟪F.N 2, d1⟫) (-⟪F.N 2, x 1 - x 0⟫) := fun d1 h =>
    Or.inr ⟨by rw [hN2, neg_zero], Or.inr ⟨by rw [h, neg_zero], neg_pos.2 n2d⟩⟩
  have n6d : ⟪F.N 6, x 0 - x 2⟫ < 0 := A581.dn_of_mem F (by decide) (by decide)
  -- the lex sign of facet `8` at `(V025, x0 - x2, x1 - x0)`
  have h8c : LexCell.LexPos3 ⟪F.N 8, V025 x⟫ ⟪F.N 8, x 0 - x 2⟫ ⟪F.N 8, x 1 - x 0⟫ ∨
      LexCell.LexPos3 (-⟪F.N 8, V025 x⟫) (-⟪F.N 8, x 0 - x 2⟫) (-⟪F.N 8, x 1 - x 0⟫) := by
    unfold LexCell.LexPos3
    rcases lt_trichotomy ⟪F.N 8, V025 x⟫ 0 with a | a | a
    · right; left; linarith
    · rcases lt_trichotomy ⟪F.N 8, x 0 - x 2⟫ 0 with b | b | b
      · right; right; exact ⟨by rw [a, neg_zero], Or.inl (by linarith)⟩
      · rcases lt_trichotomy ⟪F.N 8, x 1 - x 0⟫ 0 with c | c | c
        · right; right; exact ⟨by rw [a, neg_zero], Or.inr ⟨by rw [b, neg_zero], by linarith⟩⟩
        · exact absurd ⟨a, b, c⟩ h8
        · left; right; exact ⟨a, Or.inr ⟨b, c⟩⟩
      · left; right; exact ⟨a, Or.inl b⟩
    · left; left; exact a
  have u8 : LexCell.LexPos3 ⟪F.N 8, V025 x⟫ ⟪F.N 8, x 0 - x 2⟫ ⟪F.N 8, x 1 - x 0⟫ →
      0 ≤ ⟪F.N 8, V025 x⟫ := by
    rintro (h | ⟨h, -⟩) <;> linarith
  -- facts ⇒ the comparisons used on the up rims
  have F36 : (h025 x 3 < h025 x 4 ∨ h025 x 3 < 0) → h025 x 4 ≤ h025 x 6 →
      ⟪x 3, V025 x⟫ < ⟪x 6, V025 x⟫ ∨ ⟪x 3, V025 x⟫ < ⟪x 5, V025 x⟫ := by
    rintro (h | h) h46
    · exact Or.inl (hbl 3 6 (by linarith))
    · exact Or.inr (hbl 3 5 (by rw [h5]; exact h))
  have F34 : (h025 x 3 < h025 x 4 ∨ h025 x 3 < 0) →
      ⟪x 3, V025 x⟫ < ⟪x 4, V025 x⟫ ∨ ⟪x 3, V025 x⟫ < ⟪x 5, V025 x⟫ := by
    rintro (h | h)
    · exact Or.inl (hbl 3 4 h)
    · exact Or.inr (hbl 3 5 (by rw [h5]; exact h))
  have F32 : (h025 x 3 < h025 x 4 ∨ h025 x 3 < 0) →
      ⟪x 3, V025 x⟫ < ⟪x 4, V025 x⟫ ∨ ⟪x 3, V025 x⟫ < ⟪x 2, V025 x⟫ := by
    rintro (h | h)
    · exact Or.inl (hbl 3 4 h)
    · exact Or.inr (hbl 3 2 (by rw [h2]; linarith))
  rcases lt_or_ge 0 ⟪F.N 6, V025 x⟫ with h6p | h6n
  · -- `236`... facet `235` up
    obtain ⟨f46, f3⟩ := hFC (Or.inl h6p.le)
    rcases h8c with u | dn
    · refine lexAny_v025_rim (k := 6) (by norm_num) F rUU_inj rUU_cyc (x 0 - x 2) ?_ ?_
        (ru_UU (fun i => ⟪x i, V025 x⟫) (fun i => ⟪x i, x 0 - x 2⟫) (fun i => ⟪x i, x 1 - x 0⟫)
          e02 hd02 h52 (L46 (hF8 (u8 u))) (F34 f3))
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [Or.inl hN0, Or.inl hN1, Or.inl hN5, Or.inl h6p, Or.inl hN7, u]
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        exacts [L2 _ p2, Or.inl (neg_pos.2 hN3), Or.inl (neg_pos.2 hN4)]
    · refine lexAny_v025_rim (k := 5) (by norm_num) F rUD_inj rUD_cyc (x 0 - x 2) ?_ ?_
        (ru_UD (fun i => ⟪x i, V025 x⟫) (fun i => ⟪x i, x 0 - x 2⟫) (fun i => ⟪x i, x 1 - x 0⟫)
          e02 hd02 h52 (F36 f3 f46))
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl
        exacts [Or.inl hN0, Or.inl hN1, Or.inl hN5, Or.inl h6p, Or.inl hN7]
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl
        exacts [L2 _ p2, Or.inl (neg_pos.2 hN3), Or.inl (neg_pos.2 hN4), dn]
  · -- facet `235` down at `(V025, x0 - x2)`
    have d6 : LexCell.LexPos3 (-⟪F.N 6, V025 x⟫) (-⟪F.N 6, x 0 - x 2⟫) (-⟪F.N 6, x 1 - x 0⟫) := by
      rcases h6n.lt_or_eq with h | h
      · exact Or.inl (neg_pos.2 h)
      · exact Or.inr ⟨by rw [h, neg_zero], Or.inl (neg_pos.2 n6d)⟩
    rcases h8c with u | dn
    · obtain ⟨f46, f3⟩ := hFC (Or.inr (u8 u))
      refine lexAny_v025_rim (k := 5) (by norm_num) F rDU_inj rDU_cyc (x 0 - x 2) ?_ ?_
        (ru_DU (fun i => ⟪x i, V025 x⟫) (fun i => ⟪x i, x 0 - x 2⟫) (fun i => ⟪x i, x 1 - x 0⟫)
          e02 hd02 (L46 (hF8 (u8 u))) (F32 f3))
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl
        exacts [Or.inl hN0, Or.inl hN1, Or.inl hN5, Or.inl hN7, u]
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl
        exacts [L2 _ p2, Or.inl (neg_pos.2 hN3), Or.inl (neg_pos.2 hN4), d6]
    · -- the `D, D` rim `0-2-3-6`
      have hDD : ⟪x 3, V025 x⟫ < ⟪x 2, V025 x⟫ ∨ ⟪x 0, V025 x⟫ < ⟪x 6, V025 x⟫ ∨
          ⟪x 3, V025 x⟫ < ⟪x 6, V025 x⟫ ∨
          (⟪F.N 6, V025 x⟫ < 0 ∧ ⟪F.N 8, V025 x⟫ < 0 ∧
            (⟪x 2, V025 x⟫ < ⟪x 3, V025 x⟫ ∨ ⟪x 6, V025 x⟫ < ⟪x 0, V025 x⟫)) := by
        by_cases hg : 0 ≤ ⟪F.N 6, V025 x⟫ ∨ 0 ≤ ⟪F.N 8, V025 x⟫
        · obtain ⟨f46, f3 | f3⟩ := hFC hg
          · exact Or.inr (Or.inr (Or.inl (hbl 3 6 (by linarith))))
          · exact Or.inl (hbl 3 2 (by rw [h2]; linarith))
        · push Not at hg
          by_cases c3 : h025 x 3 < 1
          · exact Or.inl (hbl 3 2 (by rw [h2]; exact c3))
          by_cases c6 : 1 < h025 x 6
          · exact Or.inr (Or.inl (hbl 0 6 (by rw [h0]; exact c6)))
          push Not at c3 c6
          refine Or.inr (Or.inr (Or.inr ⟨hg.1, hg.2, ?_⟩))
          rcases c3.lt_or_eq with c3 | c3
          · exact Or.inl (hbl 2 3 (by rw [h2]; exact c3))
          · rcases c6.lt_or_eq with c6 | c6
            · exact Or.inr (hbl 6 0 (by rw [h0]; exact c6))
            · exact absurd ⟨c3.symm, c6⟩ hQ
      rcases hDD with c | c | c | ⟨g6, g8, c⟩
      rotate_right
      · -- tilt `x2 - x0`
        refine lexAny_v025_rim (k := 4) (by norm_num) F rDD_inj rDD_cyc (x 2 - x 0) ?_ ?_
          (ru_DDm (fun i => ⟪x i, V025 x⟫) (fun i => ⟪x i, x 2 - x 0⟫) (fun i => ⟪x i, x 1 - x 0⟫)
            e02 hd20 (c.imp id (fun h => Or.inl h)))
        · intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl
          exacts [Or.inl hN0, Or.inl hN1, Or.inl hN5, Or.inl hN7]
        · intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl
          exacts [L2 _ p2', Or.inl (neg_pos.2 hN3), Or.inl (neg_pos.2 hN4), Or.inl (neg_pos.2 g6),
            Or.inl (neg_pos.2 g8)]
      all_goals
        refine lexAny_v025_rim (k := 4) (by norm_num) F rDD_inj rDD_cyc (x 0 - x 2) ?_ ?_
          (ru_DDp (fun i => ⟪x i, V025 x⟫) (fun i => ⟪x i, x 0 - x 2⟫) (fun i => ⟪x i, x 1 - x 0⟫)
            e02 hd02 (by first | exact Or.inl c | exact Or.inr (Or.inl c) | exact Or.inr (Or.inr c)))
        · intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl
          exacts [Or.inl hN0, Or.inl hN1, Or.inl hN5, Or.inl hN7]
        · intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl
          exacts [L2 _ p2, Or.inl (neg_pos.2 hN3), Or.inl (neg_pos.2 hN4), d6, dn]

/-! ### Wiring on `CoreRestDomain` -/

/-- Region bits used by Theorem 1 beyond `lc126_red`'s: Cell 1 (`q, r ≤ 1`), `BoxR1a` shape `d + f > 1`, and `M1`
(`h12 ≤ h01`) when `K = o4 o5 - o5 - 2 ≤ 0`. -/
def RegionA583 (x : Fin 7 → ℝ³) : Prop :=
  Yf x 3 1 ≤ 1 ∧ Yf x 3 2 ≤ 1 ∧ 1 < Yf x 5 0 + Yf x 5 2 ∧
  ((Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1 * o5_of x - o5_of x - 2 ≤ 0 → -Gm x 1 2 ≤ -Gm x 0 1)

/-- Facts at `V025` NOT proved here (SAMPLED: all hold on the 13,843 exact R13 census points and on 2,435 exact
`LC025Tie` points of w727/a583t; the third and fourth are `V025Facts`' second part with closed guards; the last
excludes the codimension-2 double tie `h3 = h6 = 1`). -/
def OpenA583 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 3, V025 x⟫ < 0 ∧ 0 < ⟪F.N 7, V025 x⟫ ∧
  (0 ≤ ⟪F.N 6, V025 x⟫ ∨ 0 ≤ ⟪F.N 8, V025 x⟫ →
    h025 x 4 ≤ h025 x 6 ∧ (h025 x 3 < h025 x 4 ∨ h025 x 3 < 0)) ∧
  (0 ≤ ⟪F.N 8, V025 x⟫ →
    h025 x 4 < h025 x 6 ∨ (h025 x 4 = h025 x 6 ∧ ⟪x 4, x 0 - x 2⟫ < ⟪x 6, x 0 - x 2⟫)) ∧
  ¬ (h025 x 3 = 1 ∧ h025 x 6 = 1)

/-- **Kill.**  `CoreRestDomain` + `a, d ≤ 1` + hole rows + `RegionA583` + `OpenA583` + the `R13` facet signs at
`V126` (`n2 ≤ 0`, `n3 < 0`, `n4 > 0`) is empty (`LexAny` at `V025`, Theorem 2, with `N4` down by Theorem 1). -/
theorem v025_kill {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hR : HoleRows x) (hG : RegionA583 x) (hP : OpenA583 x F)
    (h2 : ⟪F.N 2, V126 x⟫ ≤ 0) (hn3 : ⟪F.N 3, V126 x⟫ < 0) (hn4 : 0 < ⟪F.N 4, V126 x⟫) : False := by
  have hC := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  obtain ⟨hN0, hN2, hDen⟩ := v025_fixed_02 F hCR.1 H
  obtain ⟨-, -, hN1, hN5, -⟩ := A8.leafAnte_left hCR h2
  obtain ⟨hq, hr, hdf, hM1⟩ := hG
  obtain ⟨hN3, hN7, hFC, hF8, hQ⟩ := hP
  have hN4 := n4_v025_neg F hCR.1 hC hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1 ha hd hq (by linarith) hdf hR
    hn3 hn4 hM1
  exact G10DUWire.notRupert_of_coreRest hCR (Gen.lexAny_isRupert F (Minimality.H24.SAT.inj_of_fac F)
    (lexAny_v025 F hDen hN0 hN1 hN2 hN3 hN4 hN5 hN7 hFC hF8 hQ))

/-- **`R13` is empty on `CoreRestDomain`** (modulo `RegionA583`, `OpenA583`). -/
theorem r13_false {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hR : HoleRows x) (hG : RegionA583 x) (hP : OpenA583 x F)
    (hR13 : R13 ⟪F.N 2, V126 x⟫ ⟪F.N 3, V126 x⟫ ⟪F.N 4, V126 x⟫ ⟪F.N 6, V126 x⟫ ⟪F.N 8, V126 x⟫
      (h126 x 5)) : False :=
  v025_kill hCR ha hd hR hG hP hR13.1.le hR13.2.1 hR13.2.2.1

/-- **`R14` is empty on `CoreRestDomain`**: the mirror `x ∘ pi24` is an `R13`-signed point (hypotheses at the
mirror). -/
theorem r14_false {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf (x ∘ pi24) 4 0 ≤ 1) (hd : Yf (x ∘ pi24) 5 0 ≤ 1) (hR : HoleRows (x ∘ pi24))
    (hG : RegionA583 (x ∘ pi24)) (hP : OpenA583 (x ∘ pi24) (sym24 F))
    (hR14 : R14 ⟪F.N 2, V126 x⟫ ⟪F.N 3, V126 x⟫ ⟪F.N 4, V126 x⟫ ⟪F.N 6, V126 x⟫ ⟪F.N 8, V126 x⟫
      (h126 x 4)) : False := by
  have hCR' := Minimality.G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  refine v025_kill hCR' ha hd hR hG hP ?_ ?_ ?_
  · rw [Minimality.MirrorSym.lc126_atoms]; exact hR14.2.2.1.le
  · rw [Minimality.MirrorSym.lc126_atoms]; exact hR14.2.1
  · rw [Minimality.MirrorSym.lc126_atoms]; exact hR14.1

/-- **Wiring.**  `lc126_red` on `CoreRestDomain` with `RegionA583` / `OpenA583` at `x` and at the mirror: only the pinch,
`R15`, `R16` survive. -/
theorem lc126_red_core' {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hR : HoleRows x) (hF : LC126Fail x F)
    (hG : RegionA583 x) (hP : OpenA583 x F)
    (ha' : Yf (x ∘ pi24) 4 0 ≤ 1) (hd' : Yf (x ∘ pi24) 5 0 ≤ 1) (hR' : HoleRows (x ∘ pi24))
    (hG' : RegionA583 (x ∘ pi24)) (hP' : OpenA583 (x ∘ pi24) (sym24 F)) :
    let n2 := ⟪F.N 2, V126 x⟫; let n3 := ⟪F.N 3, V126 x⟫; let n4 := ⟪F.N 4, V126 x⟫
    let n6 := ⟪F.N 6, V126 x⟫; let n8 := ⟪F.N 8, V126 x⟫
    (1 < h126 x 4 ∧ 1 < h126 x 5) ∨ R15 n2 n3 n4 n6 n8 (h126 x 4) ∨ R16 n2 n3 n4 n6 n8 (h126 x 5) := by
  intro n2 n3 n4 n6 n8
  rcases lc126_red hCR.1 hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
      (Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR) ha hd hR hF with h | h | h | h | h
  · exact Or.inl h
  · exact (r13_false hCR ha hd hR hG hP h).elim
  · exact (r14_false hCR ha' hd' hR' hG' hP' h).elim
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end Minimality.A583
