module

public import Minimality.SpinBridge
public import Minimality.A601

/-!
# SpinFacts: the scalar side facts of `SpinBridge`'s corollaries from Cell 1 (A14 sec. 1)

* `B = z6 > 0` and `u ≤ f` from the mirror's `A8.pkg2` (`h016(5) ≥ 1`), needing `q ≤ 1`;
* `K46 > 0` from `u ≤ f` and `CbarIn` (`m > 0`);
* `min P5 U5 < m6` from `f < 1` (`f < r ≤ 1`), `Z > 0`, `ω5 > 0`.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Minimality.SpinFacts

open Minimality Minimality.Split Minimality.H21 Minimality.T24.SAT Minimality.SpinQ Minimality.PEFree
  Minimality.PinchS Minimality.SpinCuts Minimality.SpinBridgeA14 Minimality.T24 Minimality.T24.Sym
  Minimality.T24.TailCerts Minimality.TailK2Close Minimality.A590 Minimality.FootView012
  Minimality.FootView012b Minimality.T24.Corner Minimality.CoverOB1

/-! ### Pure algebra -/

theorem pure_B {g Y i j k mu e u f : ℝ} (hY : 0 < Y) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hu : 0 < u) (he : 0 < e) (hmu : 0 ≤ mu) (hden : 0 < g * Y - j ^ 2)
    (hm : mu * (g * Y - j ^ 2) = (Y + j) * i + (g + j) * k) (hh : e * mu ≤ f - u) :
    u ≤ f ∧ 0 < f * Y + u * j - e * k := by
  have h1 : u ≤ f := by nlinarith [mul_nonneg he.le hmu]
  have h2 : k ≤ mu * Y := by
    by_contra h
    push Not at h
    have e1 : (mu * Y - k) * (g * Y - j ^ 2) = Y * (Y + j) * i + k * j * (Y + j) := by
      linear_combination Y * hm
    have : (mu * Y - k) * (g * Y - j ^ 2) < 0 := mul_neg_of_neg_of_pos (by linarith) hden
    have : 0 ≤ Y * (Y + j) * i + k * j * (Y + j) := by positivity
    linarith
  refine ⟨h1, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left h2 he.le, mul_le_mul_of_nonneg_right hh hY.le, mul_pos hu hY,
    mul_nonneg hu.le hj]

theorem pure_K {a c f u : ℝ} (ha : 0 < a) (hu : 0 < u) (huf : u ≤ f) (hac : 0 < a + c - 1) :
    0 < a * f + (c - 1) * u := by
  nlinarith [mul_le_mul_of_nonneg_left huf ha.le, mul_pos hac hu]

theorem pure_f {s t c f r : ℝ} (hs : 0 < s) (ht : 0 < t) (hc : 0 < c) (hf : 0 < f) (hst : 1 < s + t)
    (hr : r = s * c + t * f) (hrc : r < c) : f < r := by
  have h1 : t * f < t * c := by nlinarith
  have h2 : f < c := lt_of_mul_lt_mul_left h1 ht.le
  nlinarith [mul_pos (sub_pos.2 hst) hf]

/-! ### Coordinates and the mirror -/

theorem sf_yf_obl {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    Yf x v 0 = oblX0 x v ∧ Yf x v 1 = oblX2 x v ∧ Yf x v 2 = oblX6 x v := by
  have hE := frameE_det_ne_of_fac F
  refine ⟨?_, ?_, ?_⟩ <;> simp [Yf, frameY_eq_obl hE v]

theorem gm_inp (x : Fin 7 → ℝ³) :
    Gm x 0 0 = (inp x).g ∧ Gm x 1 1 = (inp x).X ∧ Gm x 2 2 = (inp x).Y ∧ Gm x 0 1 = -(inp x).i ∧
      Gm x 0 2 = -(inp x).j ∧ Gm x 1 2 = -(inp x).k := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Gm, frameGram, inp]

theorem inp_mir (x : Fin 7 → ℝ³) :
    (inp (x ∘ pi24)).g = (inp x).g ∧ (inp (x ∘ pi24)).X = (inp x).Y ∧ (inp (x ∘ pi24)).Y = (inp x).X ∧
      (inp (x ∘ pi24)).i = (inp x).j ∧ (inp (x ∘ pi24)).j = (inp x).i ∧ (inp (x ∘ pi24)).k = (inp x).k := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [inp, Function.comp, pi24, real_inner_comm]

/-- The mirror's `h016(5) ≥ 1` as data for consumer `x`: `e μ' ≤ d + f - 1`, `μ' · den = num`. -/
theorem mir1 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : oblX2 x 3 ≤ 1) :
    ∃ mu : ℝ, 0 ≤ mu ∧ 0 < (inp x).g * (inp x).Y - (inp x).j ^ 2 ∧
      mu * ((inp x).g * (inp x).Y - (inp x).j ^ 2) =
        ((inp x).Y + (inp x).j) * (inp x).i + ((inp x).g + (inp x).j) * (inp x).k ∧
      (inp x).e * mu ≤ (inp x).d + (inp x).f - 1 := by
  have hCR' := Minimality.G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  obtain ⟨-, -, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  obtain ⟨y40, y41, y42⟩ := G13Q.yf_pi24_swapQ F 4 5 rfl
  have hq' : Yf x 3 1 ≤ 1 := by rw [(sf_yf_obl F 3).2.1]; exact hq
  obtain ⟨hM0, hP2, -, -⟩ := core_facts hCR' (by rw [y32]; exact hq')
  have hv := v012_pos_of_ob1 (sym24 F) hCR'.1
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := gm_inp (x ∘ pi24)
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := inp_mir x
  have hv3 := hv.2.2.1
  have hden : 0 < (inp x).g * (inp x).Y - (inp x).j ^ 2 := by
    rw [m1, m2, m4, n1, n2, n4] at hv3
    simpa using hv3
  refine ⟨mu012 (x ∘ pi24), hM0, hden, ?_, ?_⟩
  · rw [mu012_eq, div_mul_eq_mul_div, div_eq_iff hv3.ne']
    rw [m1, m2, m4, m5, m6, n1, n2, n4, n5, n6]
    ring
  · rw [y40, y41, y42] at hP2
    obtain ⟨e0, e1, e2⟩ := sf_yf_obl F 5
    rw [e0, e1, e2] at hP2
    exact hP2

/-- Mirror data for consumer `x ∘ pi24`: `A8.pkg2` of `x` itself (`h012(4) ≥ 1`), needing `r ≤ 1`. -/
theorem mir2 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : oblX6 x 3 ≤ 1) :
    ∃ mu : ℝ, 0 ≤ mu ∧
      0 < (inp (x ∘ pi24)).g * (inp (x ∘ pi24)).Y - (inp (x ∘ pi24)).j ^ 2 ∧
      mu * ((inp (x ∘ pi24)).g * (inp (x ∘ pi24)).Y - (inp (x ∘ pi24)).j ^ 2) =
        ((inp (x ∘ pi24)).Y + (inp (x ∘ pi24)).j) * (inp (x ∘ pi24)).i +
          ((inp (x ∘ pi24)).g + (inp (x ∘ pi24)).j) * (inp (x ∘ pi24)).k ∧
      (inp (x ∘ pi24)).e * mu ≤ (inp (x ∘ pi24)).d + (inp (x ∘ pi24)).f - 1 := by
  have hr' : Yf x 3 2 ≤ 1 := by rw [(sf_yf_obl F 3).2.2]; exact hr
  obtain ⟨hM0, hP2, -, -⟩ := core_facts hCR hr'
  have hv := v012_pos_of_ob1 F hCR.1
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := gm_inp x
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := inp_mir x
  obtain ⟨y50, y51, y52⟩ := G13Q.yf_pi24_swapQ F 5 4 rfl
  obtain ⟨e0, e1, e2⟩ := sf_yf_obl (sym24 F) 5
  obtain ⟨f0, f1, f2⟩ := sf_yf_obl F 4
  have hv3 := hv.2.2.1
  have hden : 0 < (inp (x ∘ pi24)).g * (inp (x ∘ pi24)).Y - (inp (x ∘ pi24)).j ^ 2 := by
    rw [m1, m2, m4] at hv3
    rw [n1, n3, n5]
    nlinarith
  refine ⟨mu012 x, hM0, hden, ?_, ?_⟩
  · rw [mu012_eq, div_mul_eq_mul_div, div_eq_iff hv3.ne']
    rw [m1, m2, m4, m5, m6, n1, n3, n4, n5, n6]
    ring
  · have h1 : (inp (x ∘ pi24)).e = oblX6 x 4 := by
      show oblX2 (x ∘ pi24) 5 = _
      rw [← e1, y51, f2]
    have h2 : (inp (x ∘ pi24)).d = oblX0 x 4 := by
      show oblX0 (x ∘ pi24) 5 = _
      rw [← e0, y50, f0]
    have h3 : (inp (x ∘ pi24)).f = oblX2 x 4 := by
      show oblX6 (x ∘ pi24) 5 = _
      rw [← e2, y52, f1]
    rw [h1, h2, h3]
    rw [f0, f1, f2] at hP2
    exact hP2

/-! ### The facts, for any `y` with the pure data -/

theorem gpos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : Minimality.H24K.SAT.OB1 x) :
    0 < (inp x).g := by
  obtain ⟨-, hX, -, hal, -⟩ := SpinBridgeA14.gram_facts F hO
  have : 0 ≤ (inp x).i ^ 2 / (inp x).X := by positivity
  simp only [In.al] at hal; linarith

theorem B_u_of_data {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : Minimality.H24K.SAT.OB1 x)
    (hu : 0 < (inp x).u) (mu : ℝ) (hmu : 0 ≤ mu) (hden : 0 < (inp x).g * (inp x).Y - (inp x).j ^ 2)
    (hm : mu * ((inp x).g * (inp x).Y - (inp x).j ^ 2) =
        ((inp x).Y + (inp x).j) * (inp x).i + ((inp x).g + (inp x).j) * (inp x).k)
    (hh : (inp x).e * mu ≤ (inp x).d + (inp x).f - 1) :
    (inp x).u ≤ (inp x).f ∧ 0 < (inp x).B := by
  obtain ⟨-, -, -, -, -, -, hi, hj, hk⟩ := SpinBridgeA14.gram_facts F hO
  have TT := Minimality.T24.M4.type24OfFac F
  have he : 0 < (inp x).e := TT.X2_pos (v := 5) (by decide)
  have hg := gpos F hO
  have hY : 0 < (inp x).Y := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg hg.le (neg_nonneg.2 h), sq_nonneg (inp x).j]
  have hh' : (inp x).e * mu ≤ (inp x).f - (inp x).u := by simp only [In.u]; linarith
  obtain ⟨h1, h2⟩ := pure_B hY hi hj hk hu he hmu hden hm hh'
  refine ⟨h1, ?_⟩
  have : (inp x).B = (inp x).f * (inp x).Y + (inp x).u * (inp x).j - (inp x).e * (inp x).k := by
    simp only [In.B, In.z, In.ip]; ring
  rw [this]; exact h2

theorem K_of_uf {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hu : 0 < (inp x).u) (huf : (inp x).u ≤ (inp x).f) : 0 < (inp x).K46 := by
  have TT := Minimality.T24.M4.type24OfFac F
  have ha : 0 < (inp x).a := TT.X0_pos (v := 4) (by decide)
  have hb : 0 < (inp x).b := TT.X2_pos (v := 4) (by decide)
  have hC := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
  have h4 := hC.2.1
  unfold omega4 at h4
  have hac : 0 < (inp x).a + (inp x).c - 1 := (div_pos_iff_of_pos_right hb).1 h4
  exact pure_K ha hu huf hac

theorem f_lt_one {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hrc : oblX6 x 3 < oblX6 x 4) (hr : oblX6 x 3 ≤ 1) : (inp x).f < 1 := by
  obtain ⟨-, -, -, -, hs, ht, hx3, -⟩ := hCR
  have hst := (Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3).hst
  have TT := Minimality.T24.M4.type24OfFac F
  have hf : 0 < oblX6 x 5 := TT.X6_pos (v := 5) (by decide)
  have hc : 0 < oblX6 x 4 := TT.X6_pos (v := 4) (by decide)
  obtain ⟨-, -, c3c⟩ := Minimality.T24.OSpec.e26L_coords F hx3
  have := pure_f hs ht hc hf (by linarith) c3c hrc
  show oblX6 x 5 < 1
  linarith

/-- (4): `min P5 U5 < m6`. -/
theorem min_lt_m6 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hu : 0 < (inp x).u) (hV : 0 < (inp x).V) (hZ : 0 < (inp x).Z) (hf1 : (inp x).f < 1) :
    min (inp x).P5 (inp x).U5 < (inp x).m6 := by
  have TT := Minimality.T24.M4.type24OfFac F
  obtain ⟨-, hX, -, hal, hga, hbe, hi, hj, hk⟩ := SpinBridgeA14.gram_facts F hCR.1
  have hf : 0 < (inp x).f := TT.X6_pos (v := 5) (by decide)
  have he : 0 < (inp x).e := TT.X2_pos (v := 5) (by decide)
  have hd0 : 0 < (inp x).d := TT.X0_pos (v := 5) (by decide)
  have hC := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
  have h5 := hC.2.2.1
  unfold omega5 at h5
  have hn : 0 ≤ (inp x).n := le_of_lt ((div_pos_iff_of_pos_right hf).2 ((div_pos_iff_of_pos_right hf).1 h5))
  have hJ : 0 < (inp x).J := PinchS2.j_pos F
  have hv : 0 < (inp x).v := div_pos hV hJ
  have hlp : 0 < (inp x).l := div_pos hZ hJ
  have hA0 : 0 < (inp x).A0 := div_pos hlp (mul_pos hv hu)
  have hB0 : 0 ≤ (inp x).B0 := div_nonneg hn hu.le
  have hI : 0 ≤ (inp x).I := by simp only [In.I]; exact div_nonneg hi hX.le
  have hKk : 0 ≤ (inp x).K := by simp only [In.K]; exact div_nonneg hk hX.le
  have heu : 0 < (inp x).e / (inp x).u := div_pos he hu
  have hd6 : 0 ≤ (inp x).d6 := by
    simp only [In.d6]; nlinarith [mul_nonneg (add_nonneg heu.le hI) hbe, mul_nonneg hKk hal.le]
  have hm6 : 0 < (inp x).m6 := by
    simp only [In.m6]; nlinarith [mul_pos (add_pos_of_pos_of_nonneg heu hI) hga, mul_nonneg hKk hbe]
  have hXn : (inp x).X ≠ 0 := hX.ne'
  have hun : (inp x).u ≠ 0 := hu.ne'
  have psw := (inp x).idPSW hXn hun hV.ne' hJ.ne' (inp x).d (inp x).f
  have hS := (inp x).idS hXn hun (inp x).d (inp x).f
  have hS5 : (inp x).S (inp x).d (inp x).f ≤ (inp x).m6 * (inp x).f := by
    rw [hS]; nlinarith [mul_nonneg hd6 hd0.le]
  have hlt : (inp x).m6 * (inp x).f < (inp x).m6 := by nlinarith
  have hP5 : (inp x).P5 = (inp x).S (inp x).d (inp x).f + (inp x).A0 * (inp x).W (inp x).d (inp x).f := psw
  have hU5 : (inp x).U5 = (inp x).S (inp x).d (inp x).f - (inp x).B0 * (inp x).W (inp x).d (inp x).f := rfl
  rcases le_total 0 ((inp x).W (inp x).d (inp x).f) with hW | hW
  · exact lt_of_le_of_lt (min_le_right _ _) (by rw [hU5]; nlinarith [mul_nonneg hB0 hW])
  · exact lt_of_le_of_lt (min_le_left _ _) (by rw [hP5]; nlinarith [mul_nonneg hA0.le (neg_nonneg.2 hW)])

/-! ### Corollaries with the four scalar hypotheses discharged -/

/-- `x ∘ pi24` (abbreviation; defeq to the literal). -/
abbrev mirr (x : Fin 7 → ℝ³) : Fin 7 → ℝ³ := x ∘ pi24

theorem r_mir {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    oblX6 (mirr x) 3 = oblX2 x 3 ∧ oblX2 (mirr x) 3 = oblX6 x 3 := by
  obtain ⟨-, y31, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  obtain ⟨-, -, a2⟩ := sf_yf_obl (sym24 F) 3
  obtain ⟨-, a1, -⟩ := sf_yf_obl (sym24 F) 3
  obtain ⟨-, b1, b2⟩ := sf_yf_obl F 3
  constructor
  · rw [← a2, y32, b1]
  · rw [← a1, y31, b2]

/-- **`pinch_hard_core_of_11'` with `B > 0`, `K46 > 0` discharged** (Cell 1: `q ≤ 1`).  Remaining extras: `Z > 0`
(sel1), class (11), `W4 > 0`. -/
theorem pinch_hard_core_of_11'' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (hV : 0 < (1 - oblX0 x 5) * oblX6 x 4 - (1 - oblX0 x 4) * oblX6 x 5)
    (ha : oblX0 x 4 ≤ 1) (hrc : oblX6 x 3 < oblX6 x 4) (hq : oblX2 x 3 ≤ 1)
    (hZ : 0 < (inp x).Z)
    (hBz : (inp x).B < (inp x).z4) (hzE : (inp x).z4 < (inp x).E) (hz5 : (inp x).z4 < (inp x).z5)
    (hW4 : 0 < (inp x).W4) : False := by
  have hd1 := PinchS2.d_lt_one_of_V F hV ha
  have hu : 0 < (inp x).u := by simp only [In.u]; exact sub_pos.2 hd1
  obtain ⟨mu, hmu, hden, hm, hh⟩ := mir1 hCR hq
  obtain ⟨huf, hB⟩ := B_u_of_data F hCR.1 hu mu hmu hden hm hh
  exact SpinBridgeA14.pinch_hard_core_of_11' hCR hV ha hrc hZ (K_of_uf hCR hu huf) hB hBz hzE hz5 hW4

/-- **`pinch_hard_core_of_cuts'` with `B > 0`, `K46 > 0`, `min P5 U5 < m6` discharged** (Cell 1: `q, r ≤ 1`). -/
theorem pinch_hard_core_of_cuts'' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (hV : 0 < (1 - oblX0 x 5) * oblX6 x 4 - (1 - oblX0 x 4) * oblX6 x 5)
    (ha : oblX0 x 4 ≤ 1) (hrc : oblX6 x 3 < oblX6 x 4) (hq : oblX2 x 3 ≤ 1) (hr : oblX6 x 3 ≤ 1)
    (hZ : 0 < (inp x).Z) (hW4 : 0 < (inp x).W4)
    (hz4 : (inp x).z4 ≤ (inp x).B) (hPg : 0 < (inp x).P4 - (inp x).m6)
    (c2 : (inp x).m6 * ((inp x).B - (inp x).z4) < ((inp x).E - (inp x).B) * ((inp x).P4 - (inp x).m6))
    (c3 : ((inp x).m6 - min (inp x).P5 (inp x).U5) * ((inp x).B - (inp x).z4) <
      ((inp x).z5 - (inp x).B) * ((inp x).P4 - (inp x).m6)) : False := by
  have hd1 := PinchS2.d_lt_one_of_V F hV ha
  have hu : 0 < (inp x).u := by simp only [In.u]; exact sub_pos.2 hd1
  obtain ⟨mu, hmu, hden, hm, hh⟩ := mir1 hCR hq
  obtain ⟨huf, hB⟩ := B_u_of_data F hCR.1 hu mu hmu hden hm hh
  exact SpinBridgeA14.pinch_hard_core_of_cuts' hCR hV ha hrc hZ (K_of_uf hCR hu huf) hB hW4
    (min_lt_m6 hCR hu hV hZ (f_lt_one hCR hrc hr)) hz4 hPg c2 c3

theorem pinch_hard_core_mir_of_11'' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (G : S0xFac 9 s0x_S24 (mirr x))
    (hV : 0 < (1 - oblX0 (mirr x) 5) * oblX6 (mirr x) 4 - (1 - oblX0 (mirr x) 4) * oblX6 (mirr x) 5)
    (ha : oblX0 (mirr x) 4 ≤ 1) (hrc : oblX6 (mirr x) 3 < oblX6 (mirr x) 4) (hr : oblX6 x 3 ≤ 1)
    (hZ : 0 < (inp (mirr x)).Z)
    (hBz : (inp (mirr x)).B < (inp (mirr x)).z4) (hzE : (inp (mirr x)).z4 < (inp (mirr x)).E)
    (hz5 : (inp (mirr x)).z4 < (inp (mirr x)).z5) (hW4 : 0 < (inp (mirr x)).W4) : False := by
  have hCRy := Minimality.G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  have hd1 := PinchS2.d_lt_one_of_V G hV ha
  have hu : 0 < (inp (mirr x)).u := by simp only [In.u]; exact sub_pos.2 hd1
  obtain ⟨mu, hmu, hden, hm, hh⟩ := mir2 hCR hr
  obtain ⟨huf, hB⟩ := B_u_of_data (sym24 F) hCRy.1 hu mu hmu hden hm hh
  exact SpinBridgeA14.pinch_hard_core_mir_of_11' hCR G hV ha hrc hZ (K_of_uf hCRy hu huf) hB hBz hzE hz5 hW4

theorem pinch_hard_core_mir_of_cuts'' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (G : S0xFac 9 s0x_S24 (mirr x))
    (hV : 0 < (1 - oblX0 (mirr x) 5) * oblX6 (mirr x) 4 - (1 - oblX0 (mirr x) 4) * oblX6 (mirr x) 5)
    (ha : oblX0 (mirr x) 4 ≤ 1) (hrc : oblX6 (mirr x) 3 < oblX6 (mirr x) 4) (hq : oblX2 x 3 ≤ 1)
    (hr : oblX6 x 3 ≤ 1)
    (hZ : 0 < (inp (mirr x)).Z) (hW4 : 0 < (inp (mirr x)).W4)
    (hz4 : (inp (mirr x)).z4 ≤ (inp (mirr x)).B) (hPg : 0 < (inp (mirr x)).P4 - (inp (mirr x)).m6)
    (c2 : (inp (mirr x)).m6 * ((inp (mirr x)).B - (inp (mirr x)).z4) <
      ((inp (mirr x)).E - (inp (mirr x)).B) * ((inp (mirr x)).P4 - (inp (mirr x)).m6))
    (c3 : ((inp (mirr x)).m6 - min (inp (mirr x)).P5 (inp (mirr x)).U5) *
        ((inp (mirr x)).B - (inp (mirr x)).z4) <
      ((inp (mirr x)).z5 - (inp (mirr x)).B) * ((inp (mirr x)).P4 - (inp (mirr x)).m6)) : False := by
  have hCRy := Minimality.G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  have hd1 := PinchS2.d_lt_one_of_V G hV ha
  have hu : 0 < (inp (mirr x)).u := by simp only [In.u]; exact sub_pos.2 hd1
  obtain ⟨mu, hmu, hden, hm, hh⟩ := mir2 hCR hr
  obtain ⟨huf, hB⟩ := B_u_of_data (sym24 F) hCRy.1 hu mu hmu hden hm hh
  have hry : oblX6 (mirr x) 3 ≤ 1 := by rw [(r_mir F).1]; exact hq
  exact SpinBridgeA14.pinch_hard_core_mir_of_cuts' hCR G hV ha hrc hZ (K_of_uf hCRy hu huf) hB hW4
    (min_lt_m6 hCRy hu hV hZ (f_lt_one hCRy hrc hry)) hz4 hPg c2 c3


/-- `a14_facts` without `Z > 0`: `P0 < 0` and `A0 + C0 > 0` are hypotheses instead (both hold at all 3113 sampled
`V > 0`, `Z < 0` points of the strict-#8 census, except `P0 < 0` fails at 47). -/
theorem a14_facts_gen {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hd1 : oblX0 x 5 < 1) (hV : 0 < (inp x).V) (hK : 0 < (inp x).K46) :
    (inp x).z0 < 0 ∧
      (inp x).z3 = s * (inp x).z4 + t * (inp x).z5 + (s + t - 1) * (-(inp x).z0) ∧
      (inp x).P3 = s * (inp x).P4 + t * (inp x).P5 + (s + t - 1) * (-(inp x).P0) ∧
      0 < (inp x).m6 ∧ (inp x).L6 ≤ (inp x).m6 ∧
      (inp x).P4 - (inp x).L4 = ((inp x).A0 + (inp x).C0) * (inp x).W4 := by
  have TT := Minimality.T24.M4.type24OfFac F
  obtain ⟨-, hX, -, hal, hga, hbe, hi, hj, hk⟩ := SpinBridgeA14.gram_facts F hO
  set P := inp x with hP
  have hf : 0 < P.f := TT.X6_pos (v := 5) (by decide)
  have he : 0 < P.e := TT.X2_pos (v := 5) (by decide)
  have ha : 0 < P.a := TT.X0_pos (v := 4) (by decide)
  have hb : 0 < P.b := TT.X2_pos (v := 4) (by decide)
  have hJ : 0 < P.J := PinchS2.j_pos F
  have hu : 0 < P.u := by simp only [In.u]; exact sub_pos.2 hd1
  have hXn : P.X ≠ 0 := hX.ne'
  have hun : P.u ≠ 0 := hu.ne'
  obtain ⟨c3a, c3b, c3c⟩ := Minimality.T24.OSpec.e26L_coords F hx3
  have hp : P.p = 1 + s * (P.a - 1) + t * (P.d - 1) := by simp only [hP, inp]; linarith
  have hq : P.q = s * P.b + t * P.e := c3b
  have hr : P.r = s * P.c + t * P.f := c3c
  have hg : 0 < P.g := by
    have : 0 ≤ P.i ^ 2 / P.X := by positivity
    simp only [In.al] at hal; linarith
  have hI : 0 ≤ P.I := by simp only [In.I]; positivity
  have hKk : 0 ≤ P.K := by simp only [In.K]; positivity
  have heu : 0 < P.e / P.u := div_pos he hu
  have hR0p : 0 ≤ P.R0p := by simp only [In.R0p]; linarith [mul_nonneg hbe hu.le, mul_pos hga hf]
  have hm6 : 0 < P.m6 := by
    simp only [In.m6]; linarith [mul_pos (add_pos_of_pos_of_nonneg heu hI) hga, mul_nonneg hKk hbe]
  have hC0 : 0 < P.C0 := div_pos (by linarith [mul_pos ha he, mul_pos hb hu]) (mul_pos hu hK)
  have psw := P.idPSW hXn hun hV.ne' hJ.ne' P.a P.c
  have hS := P.idS hXn hun
  refine ⟨?_, ?_, ?_, hm6, ?_, ?_⟩
  · simp only [In.z0, In.z, In.ip]
    linarith [mul_pos hg hu, mul_nonneg hi he.le, mul_nonneg hj hf.le]
  · simp only [In.z3, In.z4, In.z5, In.z0, In.z, In.ip, hp, hq, hr]; ring
  · simp only [In.P3, In.P4, In.P5, In.P0, In.Pq, In.R1, In.R0, In.R2, hp, hr]; ring
  · have e : P.L6 = P.m6 - P.C0 * P.R0p := by simp only [In.L6]; rw [hS]; ring
    rw [e]; linarith [mul_nonneg hC0.le hR0p]
  · simp only [In.P4, In.L4, In.W4]; rw [psw]; ring

/-! ### `Z`-free variants (`P0 < 0`, `A0 + C0 > 0` replace `Z > 0`) -/

section ZFree
open SpinBridgeA14

theorem pinch_hard_core_of_11z {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (hV : 0 < (1 - oblX0 x 5) * oblX6 x 4 - (1 - oblX0 x 4) * oblX6 x 5)
    (ha : oblX0 x 4 ≤ 1) (hrc : oblX6 x 3 < oblX6 x 4)
    (hP0 : (inp x).P0 < 0) (hAC : 0 < (inp x).A0 + (inp x).C0) (hK : 0 < (inp x).K46) (hB : 0 < (inp x).B)
    (hBz : (inp x).B < (inp x).z4) (hzE : (inp x).z4 < (inp x).E) (hz5 : (inp x).z4 < (inp x).z5)
    (hW4 : 0 < (inp x).W4) : False := by
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := id hCR
  have hst := (Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3).hst
  have hd1 := PinchS2.d_lt_one_of_V F hV ha
  have hs1 := PinchS2.s_lt_one_of_rc F ht hx3 hrc
  have hV' : 0 < (inp x).V := hV
  obtain ⟨hz0, hz3, hP3, -, -, hPL⟩ := a14_facts_gen F hO hx3 hd1 hV' hK
  have hL : (inp x).L4 < (inp x).P4 := by nlinarith [mul_pos hAC hW4]
  exact pinch_hard_core_of_11 hCR hV ha hrc (spinBridge_a14 F hx3 hs hs1 hd1 hV' hK)
    hB hBz hzE hz5 hL hs ht (by linarith) hz0 hP0 hz3 hP3

/-- **`pinch_hard_core` with the three cuts on `x`** (case `z4 ≤ B`, `m5 = min(P5, U5)`).  Extra inputs as in
`pinch_hard_core_of_11z`, plus `m5 < m6` (A14 (8), not derived here). -/
theorem pinch_hard_core_of_cuts_z {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (hV : 0 < (1 - oblX0 x 5) * oblX6 x 4 - (1 - oblX0 x 4) * oblX6 x 5)
    (ha : oblX0 x 4 ≤ 1) (hrc : oblX6 x 3 < oblX6 x 4)
    (hP0 : (inp x).P0 < 0) (hAC : 0 < (inp x).A0 + (inp x).C0) (hK : 0 < (inp x).K46) (hB : 0 < (inp x).B) (hW4 : 0 < (inp x).W4)
    (hQ : min (inp x).P5 (inp x).U5 < (inp x).m6)
    (hz4 : (inp x).z4 ≤ (inp x).B) (hPg : 0 < (inp x).P4 - (inp x).m6)
    (c2 : (inp x).m6 * ((inp x).B - (inp x).z4) < ((inp x).E - (inp x).B) * ((inp x).P4 - (inp x).m6))
    (c3 : ((inp x).m6 - min (inp x).P5 (inp x).U5) * ((inp x).B - (inp x).z4) <
      ((inp x).z5 - (inp x).B) * ((inp x).P4 - (inp x).m6)) : False := by
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := id hCR
  have hst := (Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3).hst
  have hd1 := PinchS2.d_lt_one_of_V F hV ha
  have hs1 := PinchS2.s_lt_one_of_rc F ht hx3 hrc
  have hV' : 0 < (inp x).V := hV
  obtain ⟨hz0, hz3, hP3, hm6, hL6, hPL⟩ := a14_facts_gen F hO hx3 hd1 hV' hK
  have hL : (inp x).L4 < (inp x).P4 := by nlinarith [mul_pos hAC hW4]
  exact pinch_hard_core_of_cuts hCR hV ha hrc (spinBridge_a14 F hx3 hs hs1 hd1 hV' hK)
    hB hm6 hL6 hL hQ (min_le_left _ _) (min_le_right _ _) hs ht (by linarith) hz0 hP0 hz3 hP3 hz4 hPg c2 c3

/-! ## Mirror orientation (`x ∘ pi24`; quad coefficient of the mirrored `x 4` is `t`) -/

theorem pinch_hard_core_mir_of_11z {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (G : S0xFac 9 s0x_S24 (x ∘ Minimality.T24.Sym.pi24))
    (hV : 0 < (1 - oblX0 (x ∘ Minimality.T24.Sym.pi24) 5) * oblX6 (x ∘ Minimality.T24.Sym.pi24) 4 -
      (1 - oblX0 (x ∘ Minimality.T24.Sym.pi24) 4) * oblX6 (x ∘ Minimality.T24.Sym.pi24) 5)
    (ha : oblX0 (x ∘ Minimality.T24.Sym.pi24) 4 ≤ 1)
    (hrc : oblX6 (x ∘ Minimality.T24.Sym.pi24) 3 < oblX6 (x ∘ Minimality.T24.Sym.pi24) 4)
    (hP0 : (inp (x ∘ Minimality.T24.Sym.pi24)).P0 < 0)
    (hAC : 0 < (inp (x ∘ Minimality.T24.Sym.pi24)).A0 + (inp (x ∘ Minimality.T24.Sym.pi24)).C0) (hK : 0 < (inp (x ∘ Minimality.T24.Sym.pi24)).K46)
    (hB : 0 < (inp (x ∘ Minimality.T24.Sym.pi24)).B)
    (hBz : (inp (x ∘ Minimality.T24.Sym.pi24)).B < (inp (x ∘ Minimality.T24.Sym.pi24)).z4)
    (hzE : (inp (x ∘ Minimality.T24.Sym.pi24)).z4 < (inp (x ∘ Minimality.T24.Sym.pi24)).E)
    (hz5 : (inp (x ∘ Minimality.T24.Sym.pi24)).z4 < (inp (x ∘ Minimality.T24.Sym.pi24)).z5)
    (hW4 : 0 < (inp (x ∘ Minimality.T24.Sym.pi24)).W4) : False := by
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := id hCR
  have hst := (Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3).hst
  have hx3' : (x ∘ Minimality.T24.Sym.pi24) 3 - (x ∘ Minimality.T24.Sym.pi24) 0 =
      t • ((x ∘ Minimality.T24.Sym.pi24) 4 - (x ∘ Minimality.T24.Sym.pi24) 0) +
      s • ((x ∘ Minimality.T24.Sym.pi24) 5 - (x ∘ Minimality.T24.Sym.pi24) 0) := by
    simpa [Minimality.T24.Sym.pi24, add_comm] using hx3
  have hd1 := PinchS2.d_lt_one_of_V G hV ha
  have ht1 := PinchS2.s_lt_one_of_rc G hs hx3' hrc
  have hV' : 0 < (inp (x ∘ Minimality.T24.Sym.pi24)).V := hV
  obtain ⟨hz0, hz3, hP3, -, -, hPL⟩ := a14_facts_gen G (SpinBridgeA14.ob1_mir hO) hx3' hd1 hV' hK
  have hL : (inp (x ∘ Minimality.T24.Sym.pi24)).L4 < (inp (x ∘ Minimality.T24.Sym.pi24)).P4 := by
    nlinarith [mul_pos hAC hW4]
  exact pinch_hard_core_mir_of_11 hCR G hV ha hrc (spinBridge_a14 G hx3' ht ht1 hd1 hV' hK)
    hB hBz hzE hz5 hL ht hs (by linarith) hz0 hP0 hz3 hP3

theorem pinch_hard_core_mir_of_cuts_z {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (G : S0xFac 9 s0x_S24 (x ∘ Minimality.T24.Sym.pi24))
    (hV : 0 < (1 - oblX0 (x ∘ Minimality.T24.Sym.pi24) 5) * oblX6 (x ∘ Minimality.T24.Sym.pi24) 4 -
      (1 - oblX0 (x ∘ Minimality.T24.Sym.pi24) 4) * oblX6 (x ∘ Minimality.T24.Sym.pi24) 5)
    (ha : oblX0 (x ∘ Minimality.T24.Sym.pi24) 4 ≤ 1)
    (hrc : oblX6 (x ∘ Minimality.T24.Sym.pi24) 3 < oblX6 (x ∘ Minimality.T24.Sym.pi24) 4)
    (hP0 : (inp (x ∘ Minimality.T24.Sym.pi24)).P0 < 0)
    (hAC : 0 < (inp (x ∘ Minimality.T24.Sym.pi24)).A0 + (inp (x ∘ Minimality.T24.Sym.pi24)).C0) (hK : 0 < (inp (x ∘ Minimality.T24.Sym.pi24)).K46)
    (hB : 0 < (inp (x ∘ Minimality.T24.Sym.pi24)).B) (hW4 : 0 < (inp (x ∘ Minimality.T24.Sym.pi24)).W4)
    (hQ : min (inp (x ∘ Minimality.T24.Sym.pi24)).P5 (inp (x ∘ Minimality.T24.Sym.pi24)).U5 <
      (inp (x ∘ Minimality.T24.Sym.pi24)).m6)
    (hz4 : (inp (x ∘ Minimality.T24.Sym.pi24)).z4 ≤ (inp (x ∘ Minimality.T24.Sym.pi24)).B)
    (hPg : 0 < (inp (x ∘ Minimality.T24.Sym.pi24)).P4 - (inp (x ∘ Minimality.T24.Sym.pi24)).m6)
    (c2 : (inp (x ∘ Minimality.T24.Sym.pi24)).m6 *
        ((inp (x ∘ Minimality.T24.Sym.pi24)).B - (inp (x ∘ Minimality.T24.Sym.pi24)).z4) <
      ((inp (x ∘ Minimality.T24.Sym.pi24)).E - (inp (x ∘ Minimality.T24.Sym.pi24)).B) *
        ((inp (x ∘ Minimality.T24.Sym.pi24)).P4 - (inp (x ∘ Minimality.T24.Sym.pi24)).m6))
    (c3 : ((inp (x ∘ Minimality.T24.Sym.pi24)).m6 -
        min (inp (x ∘ Minimality.T24.Sym.pi24)).P5 (inp (x ∘ Minimality.T24.Sym.pi24)).U5) *
        ((inp (x ∘ Minimality.T24.Sym.pi24)).B - (inp (x ∘ Minimality.T24.Sym.pi24)).z4) <
      ((inp (x ∘ Minimality.T24.Sym.pi24)).z5 - (inp (x ∘ Minimality.T24.Sym.pi24)).B) *
        ((inp (x ∘ Minimality.T24.Sym.pi24)).P4 - (inp (x ∘ Minimality.T24.Sym.pi24)).m6)) : False := by
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := id hCR
  have hst := (Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3).hst
  have hx3' : (x ∘ Minimality.T24.Sym.pi24) 3 - (x ∘ Minimality.T24.Sym.pi24) 0 =
      t • ((x ∘ Minimality.T24.Sym.pi24) 4 - (x ∘ Minimality.T24.Sym.pi24) 0) +
      s • ((x ∘ Minimality.T24.Sym.pi24) 5 - (x ∘ Minimality.T24.Sym.pi24) 0) := by
    simpa [Minimality.T24.Sym.pi24, add_comm] using hx3
  have hd1 := PinchS2.d_lt_one_of_V G hV ha
  have ht1 := PinchS2.s_lt_one_of_rc G hs hx3' hrc
  have hV' : 0 < (inp (x ∘ Minimality.T24.Sym.pi24)).V := hV
  obtain ⟨hz0, hz3, hP3, hm6, hL6, hPL⟩ := a14_facts_gen G (SpinBridgeA14.ob1_mir hO) hx3' hd1 hV' hK
  have hL : (inp (x ∘ Minimality.T24.Sym.pi24)).L4 < (inp (x ∘ Minimality.T24.Sym.pi24)).P4 := by
    nlinarith [mul_pos hAC hW4]
  exact pinch_hard_core_mir_of_cuts hCR G hV ha hrc (spinBridge_a14 G hx3' ht ht1 hd1 hV' hK)
    hB hm6 hL6 hL hQ (min_le_left _ _) (min_le_right _ _) ht hs (by linarith) hz0 hP0 hz3 hP3 hz4 hPg c2 c3

/-- `Z`-free `_of_11''`: `P0 < 0` and `A0 + C0 > 0` replace `Z > 0` (`B`, `K46` still discharged). -/
theorem pinch_hard_core_of_11_noZ {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (hV : 0 < (1 - oblX0 x 5) * oblX6 x 4 - (1 - oblX0 x 4) * oblX6 x 5)
    (ha : oblX0 x 4 ≤ 1) (hrc : oblX6 x 3 < oblX6 x 4) (hq : oblX2 x 3 ≤ 1)
    (hP0 : (inp x).P0 < 0) (hAC : 0 < (inp x).A0 + (inp x).C0)
    (hBz : (inp x).B < (inp x).z4) (hzE : (inp x).z4 < (inp x).E) (hz5 : (inp x).z4 < (inp x).z5)
    (hW4 : 0 < (inp x).W4) : False := by
  have hd1 := PinchS2.d_lt_one_of_V F hV ha
  have hu : 0 < (inp x).u := by simp only [In.u]; exact sub_pos.2 hd1
  obtain ⟨mu, hmu, hden, hm, hh⟩ := mir1 hCR hq
  obtain ⟨huf, hB⟩ := B_u_of_data F hCR.1 hu mu hmu hden hm hh
  exact pinch_hard_core_of_11z hCR hV ha hrc hP0 hAC (K_of_uf hCR hu huf) hB hBz hzE hz5 hW4

/-- `Z`-free cuts (`min P5 U5 < m6` is a hypothesis again: its proof used `A0 > 0`). -/
theorem pinch_hard_core_of_cuts_noZ {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (hV : 0 < (1 - oblX0 x 5) * oblX6 x 4 - (1 - oblX0 x 4) * oblX6 x 5)
    (ha : oblX0 x 4 ≤ 1) (hrc : oblX6 x 3 < oblX6 x 4) (hq : oblX2 x 3 ≤ 1)
    (hQ : min (inp x).P5 (inp x).U5 < (inp x).m6)
    (hP0 : (inp x).P0 < 0) (hAC : 0 < (inp x).A0 + (inp x).C0) (hW4 : 0 < (inp x).W4)
    (hz4 : (inp x).z4 ≤ (inp x).B) (hPg : 0 < (inp x).P4 - (inp x).m6)
    (c2 : (inp x).m6 * ((inp x).B - (inp x).z4) < ((inp x).E - (inp x).B) * ((inp x).P4 - (inp x).m6))
    (c3 : ((inp x).m6 - min (inp x).P5 (inp x).U5) * ((inp x).B - (inp x).z4) <
      ((inp x).z5 - (inp x).B) * ((inp x).P4 - (inp x).m6)) : False := by
  have hd1 := PinchS2.d_lt_one_of_V F hV ha
  have hu : 0 < (inp x).u := by simp only [In.u]; exact sub_pos.2 hd1
  obtain ⟨mu, hmu, hden, hm, hh⟩ := mir1 hCR hq
  obtain ⟨huf, hB⟩ := B_u_of_data F hCR.1 hu mu hmu hden hm hh
  exact pinch_hard_core_of_cuts_z hCR hV ha hrc hP0 hAC (K_of_uf hCR hu huf) hB hW4
    hQ hz4 hPg c2 c3

theorem pinch_hard_core_mir_of_11_noZ {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (G : S0xFac 9 s0x_S24 (mirr x))
    (hV : 0 < (1 - oblX0 (mirr x) 5) * oblX6 (mirr x) 4 - (1 - oblX0 (mirr x) 4) * oblX6 (mirr x) 5)
    (ha : oblX0 (mirr x) 4 ≤ 1) (hrc : oblX6 (mirr x) 3 < oblX6 (mirr x) 4) (hr : oblX6 x 3 ≤ 1)
    (hP0 : (inp (mirr x)).P0 < 0) (hAC : 0 < (inp (mirr x)).A0 + (inp (mirr x)).C0)
    (hBz : (inp (mirr x)).B < (inp (mirr x)).z4) (hzE : (inp (mirr x)).z4 < (inp (mirr x)).E)
    (hz5 : (inp (mirr x)).z4 < (inp (mirr x)).z5) (hW4 : 0 < (inp (mirr x)).W4) : False := by
  have hCRy := Minimality.G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  have hd1 := PinchS2.d_lt_one_of_V G hV ha
  have hu : 0 < (inp (mirr x)).u := by simp only [In.u]; exact sub_pos.2 hd1
  obtain ⟨mu, hmu, hden, hm, hh⟩ := mir2 hCR hr
  obtain ⟨huf, hB⟩ := B_u_of_data (sym24 F) hCRy.1 hu mu hmu hden hm hh
  exact pinch_hard_core_mir_of_11z hCR G hV ha hrc hP0 hAC (K_of_uf hCRy hu huf) hB hBz hzE hz5 hW4

theorem pinch_hard_core_mir_of_cuts_noZ {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (G : S0xFac 9 s0x_S24 (mirr x))
    (hV : 0 < (1 - oblX0 (mirr x) 5) * oblX6 (mirr x) 4 - (1 - oblX0 (mirr x) 4) * oblX6 (mirr x) 5)
    (ha : oblX0 (mirr x) 4 ≤ 1) (hrc : oblX6 (mirr x) 3 < oblX6 (mirr x) 4) (hr : oblX6 x 3 ≤ 1)
    (hQ : min (inp (mirr x)).P5 (inp (mirr x)).U5 < (inp (mirr x)).m6)
    (hP0 : (inp (mirr x)).P0 < 0) (hAC : 0 < (inp (mirr x)).A0 + (inp (mirr x)).C0) (hW4 : 0 < (inp (mirr x)).W4)
    (hz4 : (inp (mirr x)).z4 ≤ (inp (mirr x)).B) (hPg : 0 < (inp (mirr x)).P4 - (inp (mirr x)).m6)
    (c2 : (inp (mirr x)).m6 * ((inp (mirr x)).B - (inp (mirr x)).z4) <
      ((inp (mirr x)).E - (inp (mirr x)).B) * ((inp (mirr x)).P4 - (inp (mirr x)).m6))
    (c3 : ((inp (mirr x)).m6 - min (inp (mirr x)).P5 (inp (mirr x)).U5) *
        ((inp (mirr x)).B - (inp (mirr x)).z4) <
      ((inp (mirr x)).z5 - (inp (mirr x)).B) * ((inp (mirr x)).P4 - (inp (mirr x)).m6)) : False := by
  have hCRy := Minimality.G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  have hd1 := PinchS2.d_lt_one_of_V G hV ha
  have hu : 0 < (inp (mirr x)).u := by simp only [In.u]; exact sub_pos.2 hd1
  obtain ⟨mu, hmu, hden, hm, hh⟩ := mir2 hCR hr
  obtain ⟨huf, hB⟩ := B_u_of_data (sym24 F) hCRy.1 hu mu hmu hden hm hh
  exact pinch_hard_core_mir_of_cuts_z hCR G hV ha hrc hP0 hAC (K_of_uf hCRy hu huf) hB hW4
    hQ hz4 hPg c2 c3


end ZFree

end Minimality.SpinFacts
