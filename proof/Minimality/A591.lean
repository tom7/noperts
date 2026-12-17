module

public import Minimality.A590

/-!
# A591: `⟪N8, V025⟫ < 0` on `R13 ∧ c < 1` and `⟪N6, V025⟫ < 0` on `e ≤ 1` (Carbon A591, w727/A591.md)

Pure algebra: `l1a`, `l1b`, `l1c`, `l1d_o4M`, `l1d_dl`, `thmA_pure`, `thmB_pure`.  Geometry: `hst_of`, `n7_gram`,
`n8_eq`, `n6_eq`, `n8_v025_neg` (Theorem A), `n6_v025_neg` (Theorem B).  Assembly: `Rem590Rest`, `rem590_of`,
`r13_false'''`, `r14_false'''`.
-/

@[expose] public section

namespace Minimality.A591

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.FootView126
  Minimality.FootView025 Minimality.LC126Red Minimality.TailK2Close Minimality.T24.ResidueRows
  Minimality.T24.TailCerts Minimality.TailR0Cells Minimality.H24K.SAT Minimality.Frame Minimality.CoverOB1
  Minimality.T24.Corner Minimality.T24.Sym Minimality.C2Tie Minimality.A583
  Minimality.FootView012b Minimality.A586 Minimality.FootView012 Minimality.ChainAssembly Minimality.A590

variable {x : Fin 7 → ℝ³}

/-! ### Pure algebra -/

/-- Lemma 1(a): `o3 o5 < o5 + 1`. -/
theorem l1a {d e f o3 o5 : ℝ} (hf : 0 < f) (hfo5 : f * o5 = d + e - 1) (hdf : 1 < d + f)
    (hst : o3 * (f * o5) ≤ e) : o3 * o5 < o5 + 1 := by
  have h1 : f * (o3 * o5) < f * (o5 + 1) := by nlinarith
  exact lt_of_mul_lt_mul_left h1 hf.le

/-- Lemma 1(b): `o3 + o5 + 2 < o4 o5`. -/
theorem l1b {o3 o4 o5 : ℝ} (ho4 : 0 < o4) (hD : 0 ≤ o3 * o4 * o5 - o3 - o4 - o5 - 2)
    (h1a : o3 * o5 < o5 + 1) : o3 + o5 + 2 < o4 * o5 := by
  nlinarith [mul_lt_mul_of_pos_left h1a ho4]

theorem l1b' {o3 o4 o5 : ℝ} (ho3 : 0 < o3) (ho5 : 0 < o5) (h1a : o3 * o5 < o5 + 1)
    (h1b : o3 + o5 + 2 < o4 * o5) : 1 < o4 ∧ o3 < o4 := by
  constructor
  · by_contra h; push Not at h; nlinarith [mul_le_mul_of_nonneg_right h ho5.le]
  · by_contra h; push Not at h; nlinarith [mul_le_mul_of_nonneg_right h ho5.le]

/-- Lemma 1(c): `c < 1 ⇒ b < a`. -/
theorem l1c {a b c o4 : ℝ} (hb : 0 < b) (ho4 : 1 < o4) (ho4b : o4 * b = a + c - 1) (hc : c < 1) : b < a := by
  nlinarith

/-- Lemma 1(d), first part: `o4 M ≤ 1`. -/
theorem l1d_o4M {a b c o4 M : ℝ} (ha : a ≤ 1) (hb : 0 < b) (hc : 0 < c) (ho4 : 0 < o4)
    (ho4b : o4 * b = a + c - 1) (hM0 : 0 ≤ M) (hP2 : c * M ≤ a + b - 1) : o4 * M ≤ 1 := by
  have hab : 0 ≤ a + b - 1 := le_trans (mul_nonneg hc.le hM0) hP2
  have key : b * c - (a + c - 1) * (a + b - 1) = (1 - a) * (a + b + c - 1) := by ring
  have h1 : b * (o4 * (a + b - 1)) ≤ b * c := by
    have : 0 ≤ (1 - a) * (a + b + c - 1) := mul_nonneg (by linarith) (by linarith)
    have e : b * (o4 * (a + b - 1)) = (a + c - 1) * (a + b - 1) := by rw [← ho4b]; ring
    linarith
  have h2 : o4 * (a + b - 1) ≤ c := le_of_mul_le_mul_left h1 hb
  have h3 : c * (o4 * M) ≤ c * 1 := by nlinarith [mul_le_mul_of_nonneg_left hP2 ho4.le]
  exact le_of_mul_le_mul_left h3 hc

/-- Lemma 1(d), second part: `δ ≤ h02 ≤ G00 M ≤ B M`. -/
theorem l1d_dl {G00 G11 h01 h02 h12 M : ℝ} (hG00 : 0 < G00) (hG11 : 0 < G11) (h01p : 0 ≤ h01)
    (h12p : 0 ≤ h12) (hM0 : 0 ≤ M)
    (hM : M * (G00 * G11 - h01 ^ 2) = (G11 + h01) * h02 + (G00 + h01) * h12) :
    h02 - h12 ≤ (G00 + h01) * M := by
  have hA : 0 < G11 + h01 := by linarith
  have h1 : (G11 + h01) * h02 ≤ (G11 + h01) * (G00 * M) := by
    have e1 : (G00 * G11 - h01 ^ 2) * M ≤ G00 * (G11 + h01) * M := by
      apply mul_le_mul_of_nonneg_right _ hM0; nlinarith [sq_nonneg h01, mul_nonneg hG00.le h01p]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ G00 + h01) h12p]
  have h2 : h02 ≤ G00 * M := le_of_mul_le_mul_left h1 hA
  nlinarith [mul_nonneg h01p hM0]

/-- **Theorem A (pure).**  With `U0 = A o5 + δ`, `U2 = B o5 - δ`, `U6 = A + B`, `k > 0`, `u0, u2 < k`,
`a u0 + b u2 = (1 - c) k`: `U0 u0 + U2 u2 + U6 k > 0`. -/
theorem thmA_pure {a b c o3 o4 o5 A B dl k u0 u2 : ℝ} (hb : 0 < b) (hc : c < 1) (hk : 0 < k)
    (hu0 : u0 < k) (hu2 : u2 < k) (hrel : a * u0 + b * u2 = (1 - c) * k) (ho4b : o4 * b = a + c - 1)
    (hF1 : 0 < A * (o5 + 1) + (o4 + 1) * dl - B * (o4 * o5 - 1)) (hU2 : 0 < B * o5 - dl)
    (hA : 0 < A) (hB : 0 < B) (ho5 : 0 < o5) (ho3 : 0 < o3) (h34 : o3 < o4) (hab : b < a)
    (hAo4 : A ≤ o4 * B) (hBo3 : B ≤ o3 * A) (hdl : o4 * dl ≤ B) :
    0 < (A * o5 + dl) * u0 + (B * o5 - dl) * u2 + (A + B) * k := by
  set S := (A * o5 + dl) * u0 + (B * o5 - dl) * u2 + (A + B) * k with hS
  have ha : 0 < a := by linarith
  rcases le_or_gt 0 u0 with h0 | h0
  · have key : b * S = b * u0 * (A * (o5 + 1) + (o4 + 1) * dl - B * (o4 * o5 - 1)) +
        (k - u0) * (b * (A + B) + (1 - c) * (B * o5 - dl)) := by
      rw [hS]; linear_combination (B * o5 - dl) * hrel + (B * o5 - dl) * u0 * ho4b
    have t1 : 0 ≤ b * u0 * (A * (o5 + 1) + (o4 + 1) * dl - B * (o4 * o5 - 1)) :=
      mul_nonneg (mul_nonneg hb.le h0) hF1.le
    have t2 : 0 < (k - u0) * (b * (A + B) + (1 - c) * (B * o5 - dl)) :=
      mul_pos (by linarith) (by linarith [mul_pos (by linarith : (0 : ℝ) < 1 - c) hU2, mul_pos hb (by linarith : (0 : ℝ) < A + B)])
    have : 0 < b * S := by rw [key]; linarith
    exact pos_of_mul hb this
  · have key : b * S = u0 * (b * (A * o5 + dl) - a * (B * o5 - dl)) + (1 - c) * k * (B * o5 - dl) +
        b * (A + B) * k := by
      rw [hS]; linear_combination (B * o5 - dl) * hrel
    have t2 : 0 < (1 - c) * k * (B * o5 - dl) := mul_pos (mul_pos (by linarith) hk) hU2
    have t3 : 0 < b * (A + B) * k := mul_pos (mul_pos hb (by linarith)) hk
    rcases le_or_gt (b * (A * o5 + dl)) (a * (B * o5 - dl)) with hX | hX
    · have t1 : 0 ≤ u0 * (b * (A * o5 + dl) - a * (B * o5 - dl)) :=
        mul_nonneg_of_nonpos_of_nonpos h0.le (by linarith)
      have : 0 < b * S := by rw [key]; linarith
      exact pos_of_mul hb this
    · -- `a (-u0) < (b + c - 1) k`
      have hbu2 : b * u2 < b * k := mul_lt_mul_of_pos_left hu2 hb
      have hm : a * (-u0) < (b + c - 1) * k := by linarith
      have hm0 : 0 < a * (-u0) := mul_pos ha (by linarith)
      have hbc : 0 < b + c - 1 := by
        by_contra h; push Not at h; linarith [mul_le_mul_of_nonneg_right h hk.le]
      set X := b * (A * o5 + dl) - a * (B * o5 - dl) with hXdef
      have hXp : 0 < X := by rw [hXdef]; linarith
      -- `a b S > b k T`
      set T := a * ((B * o5 - dl) + (A + B)) - (b + c - 1) * (A * o5 + dl) with hT
      have e1 : a * (b * S) = -(a * (-u0)) * X + a * ((1 - c) * k * (B * o5 - dl)) + a * (b * (A + B) * k) := by
        rw [key]; ring
      have e2 : -((b + c - 1) * k) * X + a * ((1 - c) * k * (B * o5 - dl)) + a * (b * (A + B) * k) =
          b * k * T := by rw [hXdef, hT]; ring
      have i1 : -((b + c - 1) * k) * X < -(a * (-u0)) * X := by linarith [mul_lt_mul_of_pos_right hm hXp]
      -- `T > 0`
      have hT1 : 0 < a - (b + c - 1) * o4 := by
        have e : b * (a - (b + c - 1) * o4) = (1 - c) * (a + b + c - 1) := by
          linear_combination (-(b + c - 1)) * ho4b
        have : 0 < b * (a - (b + c - 1) * o4) := by
          rw [e]; apply mul_pos (by linarith); linarith [mul_pos (by linarith : (0 : ℝ) < o4) hb]
        exact pos_of_mul hb this
      have hT1' : 0 < a * B - (b + c - 1) * A := by
        linarith [mul_le_mul_of_nonneg_left hAo4 hbc.le, mul_pos hT1 hB]
      have ho4 : 0 < o4 := by linarith
      have hT2 : 0 < a * (A + B) - (a + b + c - 1) * dl := by
        have habc : a + b + c - 1 = b * (o4 + 1) := by linear_combination -ho4b
        rw [habc]
        have q1 : o4 * (b * (o4 + 1) * dl) ≤ b * (o4 + 1) * B := by
          linarith [mul_le_mul_of_nonneg_left hdl (by positivity : (0 : ℝ) ≤ b * (o4 + 1))]
        have q2 : o3 * (a * o4 * A) ≥ a * o4 * B := by
          linarith [mul_le_mul_of_nonneg_left hBo3 (by positivity : (0 : ℝ) ≤ a * o4)]
        have q3 : 0 < B * (o3 * o4 * (a - b) + (a * o4 - b * o3)) := by
          apply mul_pos hB
          have : 0 < a * o4 - b * o3 := by
            linarith [mul_lt_mul_of_pos_left h34 ha, mul_lt_mul_of_pos_right hab ho3]
          linarith [mul_pos (mul_pos ho3 ho4) (sub_pos.2 hab)]
        have q4 : 0 < o3 * o4 * (a * (A + B) - b * (o4 + 1) * dl) := by
          linarith [mul_le_mul_of_nonneg_left q1 ho3.le]
        exact pos_of_mul (mul_pos ho3 ho4) q4
      have hTp : 0 < T := by
        have e : T = o5 * (a * B - (b + c - 1) * A) + (a * (A + B) - (a + b + c - 1) * dl) := by rw [hT]; ring
        rw [e]; linarith [mul_pos ho5 hT1']
      have : 0 < a * (b * S) := by linarith [mul_pos (mul_pos hb hk) hTp]
      exact pos_of_mul hb (pos_of_mul ha this)

/-- **Theorem B (pure).**  With `U0 + U2 = o5 U6`, `d u0 + f u6 = (1 - e) k`: on `e ≤ 1`,
`U0 u0 + U2 k + U6 u6 > 0`. -/
theorem thmB_pure {A B dl d e f o5 M k u0 u6 : ℝ} (hu0 : u0 < k) (hf : 0 < f)
    (hrel : d * u0 + f * u6 = (1 - e) * k) (hfo5 : f * o5 = d + e - 1) (hAB : 0 < A + B) (hB : 0 < B)
    (hdl : dl ≤ B * M) (hM : M < o5) (he : e ≤ 1) :
    0 < (A * o5 + dl) * u0 + (B * o5 - dl) * k + (A + B) * u6 := by
  have key : f * ((A * o5 + dl) * u0 + (B * o5 - dl) * k + (A + B) * u6) =
      (k - u0) * (B * d - A * (e - 1) - f * dl) := by
    linear_combination (A + B) * hrel + (k * (A + B) - (k - u0) * A) * hfo5
  have h1 : f * dl < (d + e - 1) * B := by
    rw [← hfo5]; nlinarith [mul_le_mul_of_nonneg_left hdl hf.le, mul_lt_mul_of_pos_left hM (mul_pos hf hB)]
  have h2 : 0 < B * d - A * (e - 1) - f * dl := by nlinarith [mul_nonneg hAB.le (sub_nonneg.2 he)]
  have : 0 < f * ((A * o5 + dl) * u0 + (B * o5 - dl) * k + (A + B) * u6) := by
    rw [key]; exact mul_pos (by linarith) h2
  exact pos_of_mul hf this

/-! ### Geometry -/

/-- `A583`'s step 1 (inside `n4_v025_neg`): `o3 (f o5) ≤ e` from `n3 < 0` at `V126`, `a, d, q ≤ 1`. -/
theorem hst_of (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : T24.CbarIn x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hq : Yf x 3 1 ≤ 1) (hqr : Yf x 3 1 + Yf x 3 2 ≤ 2)
    (hn3 : ⟪F.N 3, V126 x⟫ < 0) (hn4 : 0 < ⟪F.N 4, V126 x⟫) :
    omega3 x * (Yf x 5 2 * o5_of x) ≤ Yf x 5 1 := by
  have H : Facts (Yf x) s t := facts_of_fac F hs ht hx3
  have hb := H.p41
  have hp := H.p30
  have hc := H.p42
  have he := H.p51
  have hf := H.p52
  have hM0 : Yf x 3 0 - 1 = s * (Yf x 4 0 - 1) + t * (Yf x 5 0 - 1) := by
    have := congrFun H.hx3 0; simp [H.hY0, Matrix.vecHead, Matrix.vecTail] at this; linarith
  have hM1' : Yf x 3 1 = s * Yf x 4 1 + t * Yf x 5 1 := by
    have := congrFun H.hx3 1; simp [H.hY0, Matrix.vecHead, Matrix.vecTail] at this; linarith
  obtain ⟨hA, -, -, -⟩ := v126_pos_of_ob1 F hO
  have hac : 0 < Yf x 4 0 + Yf x 4 2 - 1 := by
    have h4 := hC.2.1; rw [omega4_yf F] at h4; exact (div_pos_iff_of_pos_right hb).mp h4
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
    (k := -F.f 3 (x 1)) (A := A126 x) (B := B126 x) hb hac ha (by linarith) hA (by linear_combination -ev34)
    (by linarith) (by rw [hN3V] at hn3; exact hn3)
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
  have ho3 : 0 < omega3 x := hC.1
  have ho3p : omega3 x * Yf x 3 0 = Yf x 3 1 + Yf x 3 2 - 1 := by
    rw [omega3_yf F]; field_simp [H.p30.ne']
  have ho5f : Yf x 5 2 * o5_of x = Yf x 5 0 + Yf x 5 1 - 1 := o5f F
  rw [ho5f]
  have h1 := mul_le_mul_of_nonneg_left hep ho3.le
  have h2 : omega3 x * (Yf x 5 1 * Yf x 3 0) = Yf x 5 1 * (Yf x 3 1 + Yf x 3 2 - 1) := by
    linear_combination Yf x 5 1 * ho3p
  nlinarith

/-- `BoxL1`'s second row: `⟪N7, V012⟫ ≤ 0 ⇒ B ≤ o3 A`. -/
theorem n7_gram (F : S0xFac 9 s0x_S24 x) (hp : 0 < Yf x 3 0) (h : ⟪F.N 7, V012 x⟫ ≤ 0) :
    B025 x ≤ omega3 x * A025 x := by
  have hk : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  have ev73 := fac_eval_Yf F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev73
  have hV : ⟪F.N 7, V012 x⟫ = A025 x * (F.f 7 (x 0) - F.f 7 (x 1)) + B025 x * (-F.f 7 (x 1)) := by
    rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 7 0 1, F.inner_sub 7 2 1, F.zero 7 2 (by decide)]
    unfold A025 B025; ring
  have ho3p : omega3 x * Yf x 3 0 = Yf x 3 1 + Yf x 3 2 - 1 := by
    rw [omega3_yf F]; field_simp [hp.ne']
  have e : Yf x 3 0 * ⟪F.N 7, V012 x⟫ = (-F.f 7 (x 1)) * Yf x 3 0 * (B025 x - omega3 x * A025 x) := by
    rw [hV]; linear_combination (-A025 x) * ev73 + (A025 x) * (-F.f 7 (x 1)) * ho3p
  have h1 : (-F.f 7 (x 1)) * Yf x 3 0 * (B025 x - omega3 x * A025 x) ≤ 0 := by
    rw [← e]; exact mul_nonpos_of_nonneg_of_nonpos hp.le h
  have h2 : B025 x - omega3 x * A025 x ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith [mul_pos (mul_pos hk hp) hc]
  linarith

theorem n8_v025_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 8, V025 x⟫ = -(Yf x 5 2) * ((A025 x * o5_of x + delta012 x) * (F.f 8 (x 0) - F.f 8 (x 1)) +
      (B025 x * o5_of x - delta012 x) * (F.f 8 (x 2) - F.f 8 (x 1)) + (A025 x + B025 x) * (-F.f 8 (x 1))) := by
  have e0 : ⟪F.N 8, x 0 - x 1⟫ = F.f 8 (x 0) - F.f 8 (x 1) := (F.hN 8 _ _).symm
  have e2 : ⟪F.N 8, x 2 - x 1⟫ = F.f 8 (x 2) - F.f 8 (x 1) := (F.hN 8 _ _).symm
  have e6 : ⟪F.N 8, x 6 - x 1⟫ = F.f 8 (x 6) - F.f 8 (x 1) := (F.hN 8 _ _).symm
  rw [V025_eq, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, e0, e2, e6, F.zero 8 6 (by decide)]
  ring

theorem n6_v025_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 6, V025 x⟫ = -(Yf x 5 2) * ((A025 x * o5_of x + delta012 x) * (F.f 6 (x 0) - F.f 6 (x 1)) +
      (B025 x * o5_of x - delta012 x) * (-F.f 6 (x 1)) + (A025 x + B025 x) * (F.f 6 (x 6) - F.f 6 (x 1))) := by
  have e0 : ⟪F.N 6, x 0 - x 1⟫ = F.f 6 (x 0) - F.f 6 (x 1) := (F.hN 6 _ _).symm
  have e2 : ⟪F.N 6, x 2 - x 1⟫ = F.f 6 (x 2) - F.f 6 (x 1) := (F.hN 6 _ _).symm
  have e6 : ⟪F.N 6, x 6 - x 1⟫ = F.f 6 (x 6) - F.f 6 (x 1) := (F.hN 6 _ _).symm
  rw [V025_eq, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, e0, e2, e6, F.zero 6 2 (by decide)]
  ring

/-- `δ ≤ B M` (`M = mu012`) on `OB1`. -/
theorem dl_le_BM (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) : delta012 x ≤ B025 x * mu012 x := by
  obtain ⟨g0, g1, -, g01, g02, g12, -⟩ := gram_facts F hO
  have hv := v012_pos_of_ob1 F hO
  have hM0 : 0 ≤ mu012 x := by rw [mu012_eq]; exact hv.2.2.2
  have hM : mu012 x * (Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2) =
      (Gm x 1 1 + -Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 + -Gm x 0 1) * (-Gm x 1 2) := by
    rw [mu012_eq, neg_sq]; rw [div_mul_cancel₀ _ hv.2.2.1.ne']; ring
  have := l1d_dl g0 g1 (by linarith) (by linarith) hM0 hM
  unfold delta012 B025; linarith

/-- **Theorem B.**  On `CoreRestDomain`, `r ≤ 1`, `e ≤ 1`: `⟪N6, V025⟫ < 0`. -/
theorem n6_v025_neg {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : Yf x 3 2 ≤ 1)
    (he : Yf x 5 1 ≤ 1) : ⟪F.N 6, V025 x⟫ < 0 := by
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  obtain ⟨-, -, hP3, -⟩ := core_facts hCR hr
  have hv := v012_pos_of_ob1 F hCR.1
  have hk : 0 < -F.f 6 (x 1) := neg_pos.mpr (F.neg 6 1 (by decide))
  have h60 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  have ev65 := fac_eval_Yf F 6 5
  rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at ev65
  have hS := thmB_pure (A := A025 x) (B := B025 x) (dl := delta012 x) (M := mu012 x) (k := -F.f 6 (x 1))
    (u0 := F.f 6 (x 0) - F.f 6 (x 1)) (u6 := F.f 6 (x 6) - F.f 6 (x 1)) (by linarith) H.p52
    (by linear_combination -ev65) (o5f F) (by unfold A025 B025; linarith [hv.1, hv.2.1]) hv.2.1
    (dl_le_BM F hCR.1) hP3 he
  rw [n6_v025_eq]
  have := mul_pos H.p52 hS
  linarith

/-- **Theorem A.**  On `CoreRestDomain`, `a, d ≤ 1`, hole rows, `RegionA583`, `R13`'s `V126` signs
(`n2 ≤ 0`, `n3 < 0`, `n4 > 0`) and `c < 1`: `⟪N8, V025⟫ < 0`. -/
theorem n8_v025_neg {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hR : HoleRows x) (hG : RegionA583 x)
    (h2 : ⟪F.N 2, V126 x⟫ ≤ 0) (hn3 : ⟪F.N 3, V126 x⟫ < 0) (hn4 : 0 < ⟪F.N 4, V126 x⟫)
    (hc : Yf x 4 2 < 1) : ⟪F.N 8, V025 x⟫ < 0 := by
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  have hC := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
  obtain ⟨hq, hr, hdf, hM1⟩ := hG
  have hN4 := n4_v025_neg F hCR.1 hC hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1 ha hd hq (by linarith)
    hdf hR hn3 hn4 hM1
  have hF1 := a586_f1_pos F H.p41 hN4
  obtain ⟨-, -, hN1, -, -⟩ := A8.leafAnte_left hCR h2
  have hU2 := a586_n1 F hN1
  obtain ⟨hM0, hP2, -, hbox⟩ := core_facts hCR hr
  have hAo4 := boxL1_gram F H.p41 hbox.1
  have hBo3 := n7_gram F H.p30 hbox.2
  have hv := v012_pos_of_ob1 F hCR.1
  have hst := hst_of F hCR.1 hC hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1 ha hd hq (by linarith) hn3 hn4
  have ho5 : 0 < o5_of x := by rw [o5_of_eq F]; exact hC.2.2.1
  have hD : 0 ≤ omega3 x * omega4 x * o5_of x - omega3 x - omega4 x - o5_of x - 2 := by
    have := hC.2.2.2; unfold Minimality.Delta24 at this; rw [o5_of_eq F]; exact this
  have h1a := l1a H.p52 (o5f F) hdf hst
  have h1b := l1b hC.2.1 hD h1a
  obtain ⟨ho41, h34⟩ := l1b' hC.1 ho5 h1a h1b
  have ho4b : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := by
    rw [omega4_yf F]; field_simp [H.p41.ne']
  have hab := l1c H.p41 ho41 ho4b hc
  have ho4M := l1d_o4M ha H.p41 H.p42 hC.2.1 ho4b hM0 hP2
  have hdlM := dl_le_BM F hCR.1
  have hdl : omega4 x * delta012 x ≤ B025 x := by
    have hB : 0 < B025 x := hv.2.1
    have := mul_le_mul_of_nonneg_left hdlM hC.2.1.le
    linarith [mul_le_mul_of_nonneg_left ho4M hB.le]
  have hk : 0 < -F.f 8 (x 1) := neg_pos.mpr (F.neg 8 1 (by decide))
  have h80 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have h82 : F.f 8 (x 2) < 0 := F.neg 8 2 (by decide)
  have ev84 := fac_eval_Yf F 8 4
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at ev84
  have hS := thmA_pure (a := Yf x 4 0) (b := Yf x 4 1) (c := Yf x 4 2) (o3 := omega3 x) (o4 := omega4 x)
    (o5 := o5_of x) (A := A025 x) (B := B025 x) (dl := delta012 x) (k := -F.f 8 (x 1))
    (u0 := F.f 8 (x 0) - F.f 8 (x 1)) (u2 := F.f 8 (x 2) - F.f 8 (x 1)) H.p41 hc hk (by linarith) (by linarith)
    (by linear_combination -ev84) ho4b hF1 hU2 hv.1 hv.2.1 ho5 hC.1 h34 hab hAo4 hBo3 hdl
  rw [n8_v025_eq]
  have := mul_pos H.p52 hS
  linarith

/-! ### Assembly -/

/-- **The remainder after A591** (`c < 1`, `γ < 0`, `e > 1`, `N6 ≥ 0` at `V025`). -/
def Rem590Rest (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  Yf x 4 2 < 1 → ⟪x 6 - x 1, V025 x⟫ < 0 → 1 < Yf x 5 1 → 0 ≤ ⟪F.N 6, V025 x⟫ → h025 x 4 ≤ h025 x 6

theorem rem590_of {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hR : HoleRows x) (hG : RegionA583 x)
    (h2 : ⟪F.N 2, V126 x⟫ ≤ 0) (hn3 : ⟪F.N 3, V126 x⟫ < 0) (hn4 : 0 < ⟪F.N 4, V126 x⟫)
    (hRest : Rem590Rest x F) : Rem590 x F := by
  intro hc hg
  have h8 := n8_v025_neg hCR ha hd hR hG h2 hn3 hn4 hc
  refine ⟨fun h => ?_, fun h => absurd h (not_le.2 h8)⟩
  rcases h with h6 | h8'
  · by_cases he : Yf x 5 1 ≤ 1
    · exact absurd h6 (not_le.2 (n6_v025_neg hCR hG.2.1 he))
    · exact hRest hc hg (not_le.1 he) h6
  · exact absurd h8' (not_le.2 h8)

/-- `R13` is empty on `CoreRestDomain`, with only the remainder `Rem590Rest`. -/
theorem r13_false''' {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hR : HoleRows x) (hG : RegionA583 x)
    (hRest : Rem590Rest x F)
    (hR13 : R13 ⟪F.N 2, V126 x⟫ ⟪F.N 3, V126 x⟫ ⟪F.N 4, V126 x⟫ ⟪F.N 6, V126 x⟫ ⟪F.N 8, V126 x⟫
      (h126 x 5)) : False :=
  r13_false'' hCR ha hd hR hG (rem590_of hCR ha hd hR hG hR13.1.le hR13.2.1 hR13.2.2.1 hRest) hR13

/-- `R14` via the mirror. -/
theorem r14_false''' {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf (x ∘ pi24) 4 0 ≤ 1) (hd : Yf (x ∘ pi24) 5 0 ≤ 1) (hR : HoleRows (x ∘ pi24))
    (hG : RegionA583 (x ∘ pi24)) (hRest : Rem590Rest (x ∘ pi24) (sym24 F))
    (hR14 : R14 ⟪F.N 2, V126 x⟫ ⟪F.N 3, V126 x⟫ ⟪F.N 4, V126 x⟫ ⟪F.N 6, V126 x⟫ ⟪F.N 8, V126 x⟫
      (h126 x 4)) : False := by
  have hCR' := Minimality.G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  have h2 : ⟪(sym24 F).N 2, V126 (x ∘ pi24)⟫ ≤ 0 := by
    rw [Minimality.MirrorSym.lc126_atoms]; exact hR14.2.2.1.le
  have hn3 : ⟪(sym24 F).N 3, V126 (x ∘ pi24)⟫ < 0 := by
    rw [Minimality.MirrorSym.lc126_atoms]; exact hR14.2.1
  have hn4 : 0 < ⟪(sym24 F).N 4, V126 (x ∘ pi24)⟫ := by
    rw [Minimality.MirrorSym.lc126_atoms]; exact hR14.1
  exact r14_false'' hCR ha hd hR hG (rem590_of hCR' ha hd hR hG h2 hn3 hn4 hRest) hR14

end Minimality.A591
