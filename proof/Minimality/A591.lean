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

/-! ### Assembly -/

end Minimality.A591
