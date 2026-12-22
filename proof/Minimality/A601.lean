module
public import Minimality.A590
public import Minimality.A599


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
  Minimality.FootView025 Minimality.LC126Red Minimality.TailK2Close Minimality.T24.ResidueRows
  Minimality.T24.TailCerts Minimality.TailR0Cells Minimality.H24K.SAT Minimality.Frame Minimality.CoverOB1
  Minimality.T24.Corner Minimality.T24.Sym Minimality.C2Tie Minimality.A583
  Minimality.FootView012b Minimality.A586 Minimality.FootView012 Minimality.ChainAssembly Minimality.A590
  Minimality.A591 Minimality.A593 Minimality.A599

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
theorem l1b'_w {o3 o4 o5 : ℝ} (ho3 : 0 < o3) (ho5 : 0 < o5) (h1a : o3 * o5 ≤ o5 + 1)
    (h1b : o3 + o5 + 2 ≤ o4 * o5) : 1 < o4 ∧ o3 < o4 := by
  constructor
  · by_contra h; push Not at h; nlinarith [mul_le_mul_of_nonneg_right h ho5.le]
  · by_contra h; push Not at h; nlinarith [mul_le_mul_of_nonneg_right h ho5.le]

/-- `K = o4 o5 - o5 - 2 ≥ o3 > 0`. -/
theorem k_pos {o3 o4 o5 : ℝ} (ho3 : 0 < o3) (h1b : o3 + o5 + 2 ≤ o4 * o5) : 0 < o4 * o5 - o5 - 2 := by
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
    nlinarith [mul_nonpos_of_nonneg_of_nonpos he.le h]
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
      rw [h2]; nlinarith [mul_pos (mul_pos ho4 ho5) ho5]
    exact (pos_iff_pos_of_mul_pos h3).2 (mul_pos ho3 ho5)
  have hC00 : 0 < (T - (o4 * o5 - 1)) - κ * (d + f - 1) := by
    have h1 : e * ((T - (o4 * o5 - 1)) - κ * (d + f - 1)) =
        e * (T - (o4 * o5 - 1)) - (o4 * o5 - o5 - 2) * (d + f - 1) := by
      linear_combination (-(d + f - 1)) * hκ
    have h2 : 0 < e * ((T - (o4 * o5 - 1)) - κ * (d + f - 1)) := by
      rw [h1]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ o5 + 2) hdf0]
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
  linarith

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
  nlinarith [mul_nonneg H.p51.le hM0]

/-- `K = ω4 o5 - o5 - 2 > 0` on `CoreRestDomain`, `a, d, q, r ≤ 1`, `R13`'s `n3 < 0`, `n4 > 0`
(so `RegionA583`'s `M1` clause is vacuous). -/
theorem k_pos_geom {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1)
    (hn3 : ⟪F.N 3, V126 x⟫ < 0) (hn4 : 0 < ⟪F.N 4, V126 x⟫) :
    omega3 x * (Yf x 5 2 * o5_of x) ≤ Yf x 5 1 ∧ omega3 x * o5_of x ≤ o5_of x + 1 ∧
      omega3 x + o5_of x + 2 ≤ omega4 x * o5_of x ∧ 0 < omega4 x * o5_of x - o5_of x - 2 := by
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  have hC := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
  have hst := hst_of F hCR.1 hC hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1 ha hd hq (by linarith) hn3 hn4
  have hD : 0 ≤ omega3 x * omega4 x * o5_of x - omega3 x - omega4 x - o5_of x - 2 := by
    have := hC.2.2.2; unfold Minimality.Delta24 at this; rw [o5_of_eq F]; exact this
  have h1a := l1a_w H.p52 (o5f F) (df_ge_one hCR hq) hst
  have h1b := l1b_w hC.2.1 hD h1a
  exact ⟨hst, h1a, h1b, k_pos hC.1 h1b⟩

/-- `A583.n4_v025_neg` with `q, r ≤ 1` only (no `1 < d + f`, no `M1`). -/
theorem n4_v025_neg_w {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : HoleRows x)
    (hn3 : ⟪F.N 3, V126 x⟫ < 0) (hn4 : 0 < ⟪F.N 4, V126 x⟫) : ⟪F.N 4, V025 x⟫ < 0 := by
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  have hC := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
  have hb := H.p41
  have hf := H.p52
  obtain ⟨hst, -, -, hK⟩ := k_pos_geom hCR ha hd hq hr hn3 hn4
  have ho5 : 0 < o5_of x := by rw [o5_of_eq F]; exact hC.2.2.1
  have ho4b : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := by
    rw [omega4_yf F]; field_simp [H.p41.ne']
  have hg00 : 0 < Gm x 0 0 := by
    have := gm_quad F 1 0 0 (by norm_num); simpa using this
  have hO' : 0 ≤ -Gm x 0 1 ∧ 0 ≤ -Gm x 0 2 ∧ 0 ≤ -Gm x 1 2 := by
    have hg := gram_facts F hCR.1
    exact ⟨by linarith [hg.2.2.2.1], by linarith [hg.2.2.2.2.1], by linarith [hg.2.2.2.2.2.1]⟩
  have hn4g : 0 < Gm x 1 1 - omega4 x * Gm x 2 2 - (omega4 x - 1) * (-Gm x 1 2) := by
    have := n4_gram F hb hn4; unfold A126 B126 at this; linarith
  have hF1 := n4_f1_pos_w (g11 := Gm x 1 1) hg00 hO'.2.1 hO'.2.2 hC.1 hC.2.1 ho5 H.p51 (o5f F)
    (df_ge_one hCR hq) hst hR.2.2.1 hR.2.2.2 hn4g hK
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have hX : A025 x * Yf x 4 1 * (Yf x 5 0 + Yf x 5 1 - 1 + Yf x 5 2) +
      B025 x * (Yf x 4 1 * Yf x 5 2 - (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1)) +
      (Yf x 4 1 + (Yf x 4 0 + Yf x 4 2 - 1)) * Yf x 5 2 * delta012 x =
      Yf x 4 1 * Yf x 5 2 * ((Gm x 1 1 + -Gm x 0 1) * (o5_of x + 1) + (omega4 x + 1) * (-Gm x 0 2 - -Gm x 1 2) -
        (Gm x 0 0 + -Gm x 0 1) * (omega4 x * o5_of x - 1)) := by
    unfold A025 B025 delta012
    linear_combination (-(Yf x 4 1 * (Gm x 1 1 - Gm x 0 1)) + (Gm x 0 0 - Gm x 0 1) * omega4 x * Yf x 4 1) * (o5f F) +
      ((Gm x 0 0 - Gm x 0 1) * (Yf x 5 0 + Yf x 5 1 - 1) - Yf x 5 2 * (-Gm x 0 2 - -Gm x 1 2)) * ho4b
  have hk : 0 < (-F.f 4 (x 1)) / Yf x 4 1 := div_pos hk4 hb
  have hXpos : 0 < A025 x * Yf x 4 1 * (Yf x 5 0 + Yf x 5 1 - 1 + Yf x 5 2) +
      B025 x * (Yf x 4 1 * Yf x 5 2 - (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1)) +
      (Yf x 4 1 + (Yf x 4 0 + Yf x 4 2 - 1)) * Yf x 5 2 * delta012 x := by
    rw [hX]; exact mul_pos (mul_pos hb hf) hF1
  rw [ChainTails.n4_V025_eq F hb hf, neg_mul, neg_lt_zero]
  exact mul_pos hk hXpos

/-- `A586.v025_kill'` (= `A583.v025_kill ∘ A586.openA583_of`) with `q, r ≤ 1` in place of `RegionA583`. -/
theorem v025_kill_w {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : HoleRows x)
    (hRest : OpenA583Rest x F)
    (h2 : ⟪F.N 2, V126 x⟫ ≤ 0) (hn3 : ⟪F.N 3, V126 x⟫ < 0) (hn4 : 0 < ⟪F.N 4, V126 x⟫) : False := by
  have hC := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  obtain ⟨hN0, hN2, hDen⟩ := v025_fixed_02 F hCR.1 H
  obtain ⟨-, -, hN1, hN5, -⟩ := A8.leafAnte_left hCR h2
  have hN4 := n4_v025_neg_w hCR ha hd hq hr hR hn3 hn4
  have hP : OpenA583 x F := by
    refine ⟨a586_n3_neg F hCR.1 hd hN5, a586_n7_pos F hC H.p41 hN4 hN1, hRest.1, ?_,
      a586_not_double F hC H.p30 hDen⟩
    intro h8
    obtain ⟨hle, -⟩ := hRest.1 (Or.inr h8)
    rcases hle.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · obtain ⟨hα, hc, hBd⟩ := hRest.2 h8 heq
      exact Or.inr ⟨heq, a586_tie46 F hCR.1 hC H.p41 H.p40 hc hN4 hDen hBd hα heq⟩
  obtain ⟨hN3, hN7, hFC, hF8, hQ⟩ := hP
  exact G10DUWire.notRupert_of_coreRest hCR (Gen.lexAny_isRupert F (Minimality.H24.SAT.inj_of_fac F)
    (lexAny_v025 F hDen hN0 hN1 hN2 hN3 hN4 hN5 hN7 hFC hF8 hQ))

/-- `A591.n8_v025_neg` (Theorem A) with `q, r ≤ 1` in place of `RegionA583`. -/
theorem n8_v025_neg_w {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : HoleRows x)
    (h2 : ⟪F.N 2, V126 x⟫ ≤ 0) (hn3 : ⟪F.N 3, V126 x⟫ < 0) (hn4 : 0 < ⟪F.N 4, V126 x⟫)
    (hc : Yf x 4 2 < 1) : ⟪F.N 8, V025 x⟫ < 0 := by
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  have hC := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
  have hN4 := n4_v025_neg_w hCR ha hd hq hr hR hn3 hn4
  have hF1 := a586_f1_pos F H.p41 hN4
  obtain ⟨-, -, hN1, -, -⟩ := A8.leafAnte_left hCR h2
  have hU2 := a586_n1 F hN1
  obtain ⟨hM0, hP2, -, hbox⟩ := core_facts hCR hr
  have hAo4 := boxL1_gram F H.p41 hbox.1
  have hBo3 := n7_gram F H.p30 hbox.2
  have hv := v012_pos_of_ob1 F hCR.1
  obtain ⟨-, h1a, h1b, -⟩ := k_pos_geom hCR ha hd hq hr hn3 hn4
  have ho5 : 0 < o5_of x := by rw [o5_of_eq F]; exact hC.2.2.1
  obtain ⟨ho41, h34⟩ := l1b'_w hC.1 ho5 h1a h1b
  have ho4b : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := by
    rw [omega4_yf F]; field_simp [H.p41.ne']
  have hab := l1c H.p41 ho41 ho4b hc
  have hdl := o4dl_le hCR ha hr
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

/-- `A591.rem590_of` with `q, r ≤ 1` in place of `RegionA583`. -/
theorem rem590_of_w {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : HoleRows x)
    (h2 : ⟪F.N 2, V126 x⟫ ≤ 0) (hn3 : ⟪F.N 3, V126 x⟫ < 0) (hn4 : 0 < ⟪F.N 4, V126 x⟫)
    (hRest : Rem590Rest x F) : Rem590 x F := by
  intro hc hg
  have h8 := n8_v025_neg_w hCR ha hd hq hr hR h2 hn3 hn4 hc
  refine ⟨fun h => ?_, fun h => absurd h (not_le.2 h8)⟩
  rcases h with h6 | h8'
  · by_cases he : Yf x 5 1 ≤ 1
    · exact absurd h6 (not_le.2 (n6_v025_neg hCR hr he))
    · exact hRest hc hg (not_le.1 he) h6
  · exact absurd h8' (not_le.2 h8)

/-- **`R13` is empty** on `CoreRestDomain`, `q, r, a, d ≤ 1`, hole rows (no `RegionA583`, no remainder). -/
theorem r13_false7 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hR : HoleRows x)
    (hR13 : R13 ⟪F.N 2, V126 x⟫ ⟪F.N 3, V126 x⟫ ⟪F.N 4, V126 x⟫ ⟪F.N 6, V126 x⟫ ⟪F.N 8, V126 x⟫
      (h126 x 5)) : False :=
  v025_kill_w hCR ha hd hq hr hR
    (openRest_of_rem hCR hr hR13.2.2.1
      (rem590_of_w hCR ha hd hq hr hR hR13.1.le hR13.2.1 hR13.2.2.1
        (rem590Rest_of_K hCR ha hr hR13.2.2.2.2.2 (rem593K hCR hr))))
    hR13.1.le hR13.2.1 hR13.2.2.1

/-- **`R14` is empty** via the mirror (`a, d`, hole rows at the mirror as in `r14_false6`; `q, r ≤ 1` at `x`,
a mirror-symmetric condition). -/
theorem r14_false7 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1)
    (ha : Yf (x ∘ pi24) 4 0 ≤ 1) (hd : Yf (x ∘ pi24) 5 0 ≤ 1) (hR : HoleRows (x ∘ pi24))
    (hR14 : R14 ⟪F.N 2, V126 x⟫ ⟪F.N 3, V126 x⟫ ⟪F.N 4, V126 x⟫ ⟪F.N 6, V126 x⟫ ⟪F.N 8, V126 x⟫
      (h126 x 4)) : False := by
  have hCR' := Minimality.G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  obtain ⟨-, y31, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  have hq' : Yf (x ∘ pi24) 3 1 ≤ 1 := by rw [y31]; exact hr
  have hr' : Yf (x ∘ pi24) 3 2 ≤ 1 := by rw [y32]; exact hq
  have h2 : ⟪(sym24 F).N 2, V126 (x ∘ pi24)⟫ ≤ 0 := by
    rw [Minimality.MirrorSym.lc126_atoms]; exact hR14.2.2.1.le
  have hn3 : ⟪(sym24 F).N 3, V126 (x ∘ pi24)⟫ < 0 := by
    rw [Minimality.MirrorSym.lc126_atoms]; exact hR14.2.1
  have hn4 : 0 < ⟪(sym24 F).N 4, V126 (x ∘ pi24)⟫ := by
    rw [Minimality.MirrorSym.lc126_atoms]; exact hR14.1
  have h5 : h126 (x ∘ pi24) 5 < 1 := by
    rw [Minimality.MirrorSym.h126_mirror x 5]; exact hR14.2.2.2.2.2
  exact v025_kill_w hCR' ha hd hq' hr' hR
    (openRest_of_rem hCR' hr' hn4
      (rem590_of_w hCR' ha hd hq' hr' hR h2 hn3 hn4
        (rem590Rest_of_K hCR' ha hr' h5 (rem593K hCR' hr'))))
    h2 hn3 hn4

/-- `RegionA583` itself holds on `R13`'s signs given `q, r ≤ 1`, up to the tie `d + f = 1`: the `M1` clause is
vacuous (`K > 0`) and `1 ≤ d + f` always. -/
theorem regionA583_of_strict {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1)
    (hn3 : ⟪F.N 3, V126 x⟫ < 0) (hn4 : 0 < ⟪F.N 4, V126 x⟫) (hdf : 1 < Yf x 5 0 + Yf x 5 2) :
    RegionA583 x := by
  obtain ⟨-, -, -, hK⟩ := k_pos_geom hCR ha hd hq hr hn3 hn4
  refine ⟨hq, hr, hdf, fun h => ?_⟩
  rw [← omega4_yf F] at h
  linarith

/-! ### A601 (c): `A593.fdl_pure` with weak `l1a` / `l1b` (audit only; not used by the `K` route) -/

theorem fdl_pure_w {d e f o3 o4 o5 mu dl B : ℝ} (ho5 : 0 < o5) (hf : 0 < f) (hd : 0 < d) (hB : 0 < B)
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
  have e3 : (o5 + 1) ^ 2 < o4 * o5 ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right h1b ho5.le]
  have hR : 0 < o5 * (2 * o5 + 1) * d * B :=
    mul_pos (mul_pos (mul_pos ho5 (by linarith)) hd) hB
  rcases le_or_gt dl 0 with h0 | h0
  · have : f * dl * (o5 + 1) ^ 3 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hf.le h0) (pow_pos ho51 3).le
    linarith
  · have ho4 : 0 < o4 := by
      by_contra hc'; push Not at hc'; nlinarith [mul_nonpos_of_nonpos_of_nonneg hc' ho5.le]
    have s1 : o4 * (f * dl * (o5 + 1) ^ 3) ≤ f * (o5 + 1) ^ 3 * B := by
      have := mul_le_mul_of_nonneg_left hdl (mul_pos hf (pow_pos ho51 3)).le
      linarith
    have s2 : f * (o5 + 1) ^ 3 * B < f * (o5 + 1) * B * (o4 * o5 ^ 2) := by
      have := mul_lt_mul_of_pos_left e3 (mul_pos (mul_pos hf ho51) hB)
      nlinarith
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
