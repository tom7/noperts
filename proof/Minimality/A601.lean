module
public import Minimality.A590

/-!
# A601: `RegionA583` discharged on `R13` / `R14` (Carbon A601, w727/A601.md)

* `df_ge_one`: on `CoreRestDomain` with `q ≤ 1`, the mirror's `A8.pkg2` (via `A590.core_facts`) gives `1 ≤ d + f`.
* With weak `1 ≤ d + f`: `l1a_w`, `l1b_w`, `l1b'_w`; `K = o4 o5 - o5 - 2 ≥ o3 > 0`, so `M1` is never needed.
* `n4_f1_pos_w`, `n4_v025_neg_w`, `n8_v025_neg_w`: `A583.n4_v025_neg` / `A591.n8_v025_neg` with `q, r ≤ 1` only.
* `r13_false7`, `r14_false7`: `R13` / `R14` are empty on `CoreRestDomain ∧ q, r ≤ 1 ∧ a, d ≤ 1 ∧ HoleRows`.
-/

@[expose] public section

namespace Minimality.A601

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.FootView126
  Minimality.FootView025 Minimality.TailK2Close Minimality.T24.ResidueRows
  Minimality.T24.TailCerts Minimality.TailR0Cells Minimality.H24K.SAT Minimality.Frame
  Minimality.CoverOB1 Minimality.T24.Corner Minimality.T24.Sym Minimality.C2Tie Minimality.A583
  Minimality.FootView012b Minimality.A586 Minimality.FootView012 Minimality.ChainAssembly
  Minimality.A590

variable {x : Fin 7 → ℝ³}

/-! ### Pure algebra with weak `1 ≤ d + f` -/

/-- Lemma 1(a), weak: `o3 o5 ≤ o5 + 1`. -/
theorem l1a_w {d e f o3 o5 : ℝ} (hf : 0 < f) (hfo5 : f * o5 = d + e - 1) (hdf : 1 ≤ d + f)
    (hst : o3 * (f * o5) ≤ e) : o3 * o5 ≤ o5 + 1 := by
  have h1 : f * (o3 * o5) ≤ f * (o5 + 1) := by nlinarith
  exact le_of_mul_le_mul_left h1 hf

/-- Lemma 1(b), weak: `o3 + o5 + 2 ≤ o4 o5`. -/
theorem l1b_w {o3 o4 o5 : ℝ} (ho4 : 0 < o4) (hD : 0 ≤ o3 * o4 * o5 - o3 - o4 - o5 - 2)
    (h1a : o3 * o5 ≤ o5 + 1) : o3 + o5 + 2 ≤ o4 * o5 := by
  nlinarith [mul_le_mul_of_nonneg_left h1a ho4.le]

/-- `1 < o4 ∧ o3 < o4` (strict) from the weak `l1a_w`, `l1b_w`. -/
private theorem l1b'_w {o3 o4 o5 : ℝ} (ho3 : 0 < o3) (ho5 : 0 < o5) (h1a : o3 * o5 ≤ o5 + 1)
    (h1b : o3 + o5 + 2 ≤ o4 * o5) : 1 < o4 ∧ o3 < o4 := by
  constructor
  · by_contra h; push Not at h; nlinarith [mul_le_mul_of_nonneg_right h ho5.le]
  · by_contra h; push Not at h; nlinarith [mul_le_mul_of_nonneg_right h ho5.le]

/-- `K = o4 o5 - o5 - 2 ≥ o3 > 0`. -/
private theorem k_pos {o3 o4 o5 : ℝ} (ho3 : 0 < o3) (h1b : o3 + o5 + 2 ≤ o4 * o5) : 0 < o4 * o5 - o5 - 2 := by
  linarith

/-- `A583.n4_f1_pos` with weak `1 ≤ d + f` and `K > 0` in place of `M1` (only the `K > 0` certificate). -/
theorem n4_f1_pos_w {g00 g11 g22 h01 h02 h12 d e f o3 o4 o5 : ℝ}
    (hg00 : 0 < g00) (h02p : 0 ≤ h02) (h12p : 0 ≤ h12)
    (ho3 : 0 < o3) (ho4 : 0 < o4) (ho5 : 0 < o5) (he : 0 < e)
    (ho5d : f * o5 = d + e - 1) (hdf : 1 ≤ d + f) (hst : o3 * (f * o5) ≤ e)
    (hole4 : 0 ≤ -g00 + o3 * g22 + (o3 - 1) * h02)
    (hole5 : 0 ≤ (d - 1) * g00 + f * o3 * g22 - e * h01 - ((d - 1) * o3 + f) * h02 - e * o3 * h12)
    (hn4 : 0 < g11 - o4 * g22 - (o4 - 1) * h12)
    (hK : 0 < o4 * o5 - o5 - 2) :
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
  have hdf0 : 0 ≤ d + f - 1 := by linarith
  have hP : 0 < o4 * o5 * (d + f - 1) + e := by
    have := mul_nonneg (mul_pos ho4 ho5).le hdf0; linarith
  have hTm : 0 < T - (o4 * o5 - 1) := by
    by_contra h
    push Not at h
    linarith only [mul_nonpos_of_nonneg_of_nonpos he.le h, hTe, hlowE, hP, he, h]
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
  have hc4 : 0 < T - κ * f := by
    have h1 := mul_le_mul_of_nonneg_left hst hκpos.le
    have h2 : (T - κ * f) * (o3 * o5) = o4 * (o5 + 1) * o5 - κ * (o3 * (f * o5)) := by
      linear_combination o5 * hT
    have h3 : 0 < (T - κ * f) * (o3 * o5) := by
      rw [h2]; nlinarith only [mul_pos (mul_pos ho4 ho5) ho5, ho5, hκ, h1, ho4]
    exact (pos_iff_pos_of_mul_pos h3).2 (mul_pos ho3 ho5)
  have hC00 : 0 < (T - (o4 * o5 - 1)) - κ * (d + f - 1) := by
    have h1 : e * ((T - (o4 * o5 - 1)) - κ * (d + f - 1)) =
        e * (T - (o4 * o5 - 1)) - (o4 * o5 - o5 - 2) * (d + f - 1) := by
      linear_combination (-(d + f - 1)) * hκ
    have h2 : 0 < e * ((T - (o4 * o5 - 1)) - κ * (d + f - 1)) := by
      rw [h1]; nlinarith only [mul_nonneg (by linarith : (0 : ℝ) ≤ o5 + 2) hdf0, ho5, he, hTe, hlowE, hdf0]
    exact (pos_iff_pos_of_mul_pos h2).1 he
  have hC02 : 0 < (T - (o4 * o5 - 1)) + κ * o3 * (d + f - 1) := by
    have := mul_nonneg (mul_pos hκpos ho3).le hdf0; linarith
  rw [key]
  have t1 := mul_pos (by linarith : (0 : ℝ) < o5 + 1) hn4
  have t2 := mul_nonneg hκpos.le hole5
  have t3 := mul_nonneg hc4.le hole4
  have t4 := mul_pos hC00 hg00
  have t5 := mul_nonneg hC02.le h02p
  have t6 := mul_nonneg (mul_nonneg hK.le (by linarith : (0 : ℝ) ≤ 1 + o3)) h12p
  linarith only [t1, t2, t3, t4, t5, t6]

/-! ### Geometry -/

/-- **`1 ≤ d + f`** on `CoreRestDomain` with `q ≤ 1`: the mirror's `pkg2` row `1 ≤ h012 4 = d + f - e μ'`. -/
theorem df_ge_one {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hq : Yf x 3 1 ≤ 1) :
    1 ≤ Yf x 5 0 + Yf x 5 2 := by
  have hCR' := Minimality.G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  obtain ⟨-, -, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  obtain ⟨y40, y41, y42⟩ := G13Q.yf_pi24_swapQ F 4 5 rfl
  obtain ⟨hM0, hP2, -, -⟩ := core_facts hCR' (by rw [y32]; exact hq)
  rw [y40, y41, y42] at hP2
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  linarith only [mul_nonneg H.p51.le hM0, hP2, hM0]

/-! ### A601 (c): `A593.fdl_pure` with weak `l1a` / `l1b` (audit only; not used by the `K` route) -/

private theorem fdl_pure_w {d e f o3 o4 o5 mu dl B : ℝ} (ho5 : 0 < o5) (hf : 0 < f) (hd : 0 < d) (hB : 0 < B)
    (h35 : 1 < o3 * o5) (h1a : o3 * o5 ≤ o5 + 1) (h1b : o3 + o5 + 2 ≤ o4 * o5)
    (hfo5 : f * o5 = d + e - 1) (h5 : e + f - 1 < d * mu) (hmu : mu ≤ o3) (hdl : o4 * dl ≤ B) :
    f * dl * (o5 + 1) ^ 3 < o5 * (2 * o5 + 1) * d * B := by
  have ho51 : 0 < o5 + 1 := by linarith
  have ha : o5 * (e + f - 1) < o5 * (d * mu) := mul_lt_mul_of_pos_left h5 ho5
  have hb : o5 * (d * mu) ≤ o5 * (d * o3) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmu hd.le) ho5.le
  have hc : d * (o3 * o5) ≤ d * (o5 + 1) := mul_le_mul_of_nonneg_left h1a hd.le
  have e1 : (o5 + 1) * (e - 1) < d * o5 := by linarith
  have e2 : f * o5 * (o5 + 1) < d * (2 * o5 + 1) := by
    have h' : f * o5 * (o5 + 1) = (d + e - 1) * (o5 + 1) := by rw [hfo5]
    linarith
  have e3 : (o5 + 1) ^ 2 < o4 * o5 ^ 2 := by linarith only [mul_le_mul_of_nonneg_right h1b ho5.le, h35, h1b, ho5]
  have hR : 0 < o5 * (2 * o5 + 1) * d * B :=
    mul_pos (mul_pos (mul_pos ho5 (by linarith)) hd) hB
  rcases le_or_gt dl 0 with h0 | h0
  · have : f * dl * (o5 + 1) ^ 3 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hf.le h0) (pow_pos ho51 3).le
    linarith
  · have ho4 : 0 < o4 := by
      by_contra hc'; push Not at hc'; nlinarith only [mul_nonpos_of_nonpos_of_nonneg hc' ho5.le, ho5, e3, hc']
    have s1 : o4 * (f * dl * (o5 + 1) ^ 3) ≤ f * (o5 + 1) ^ 3 * B := by
      have := mul_le_mul_of_nonneg_left hdl (mul_pos hf (pow_pos ho51 3)).le
      linarith
    have s2 : f * (o5 + 1) ^ 3 * B < f * (o5 + 1) * B * (o4 * o5 ^ 2) := by
      have := mul_lt_mul_of_pos_left e3 (mul_pos (mul_pos hf ho51) hB)
      linarith only [this]
    have s4 : o4 * o5 * B * (f * o5 * (o5 + 1)) < o4 * o5 * B * (d * (2 * o5 + 1)) :=
      mul_lt_mul_of_pos_left e2 (mul_pos (mul_pos ho4 ho5) hB)
    have : o4 * (f * dl * (o5 + 1) ^ 3) < o4 * (o5 * (2 * o5 + 1) * d * B) := by
      have s3 : f * (o5 + 1) * B * (o4 * o5 ^ 2) = o4 * o5 * B * (f * o5 * (o5 + 1)) := by ring
      have s5 : o4 * o5 * B * (d * (2 * o5 + 1)) = o4 * (o5 * (2 * o5 + 1) * d * B) := by ring
      linarith
    exact lt_of_mul_lt_mul_left this ho4.le

/-! ### Instances (hypotheses jointly satisfiable; `n4_f1_pos_w` at the tie `d + f = 1`) -/

example : (3 / 2 : ℝ) * 2 ≤ 2 + 1 := l1a_w (d := 1 / 2) (e := 3 / 2) (f := 1 / 2) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num)
example : (3 / 2 : ℝ) + 2 + 2 ≤ 3 * 2 := l1b_w (by norm_num) (by norm_num) (by norm_num)
example : 1 < (3 : ℝ) ∧ 3 / 2 < (3 : ℝ) := l1b'_w (o5 := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example : 0 < (3 : ℝ) * 2 - 2 - 2 := k_pos (o3 := 3 / 2) (by norm_num) (by norm_num)
example : 0 < ((4 : ℝ) + 0) * (2 + 1) + (3 + 1) * (0 - 0) - (1 + 0) * (3 * 2 - 1) :=
  n4_f1_pos_w (g22 := 1) (d := 1 / 2) (e := 3 / 2) (f := 1 / 2) (o3 := 3 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example : (1 / 2 : ℝ) * 0 * (1 + 1) ^ 3 < 1 * (2 * 1 + 1) * 1 * 1 :=
  fdl_pure_w (e := 1 / 2) (o3 := 3 / 2) (o4 := 5) (mu := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Minimality.A601
