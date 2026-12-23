module

public import Minimality.Type24OffOB1Res37

/-!
# Type24OffOB1K0G2Lin

K0 regime G2 facts (x1 frame p, q, r; b = vmBe, g = vmGa, al2 = m b): k0g2_lin (linear facts from facets 1, 2 and brackets hB1, hB2, closed-form multipliers), k0g2_h236, k0g2_h16 (from G26 >= 0), k0g2_G01_of_psi (G01 <= 0 from psi = (1-p)(al2-p)(b+g-1) - al2 r (g-r) <= 0; psi itself open).  RISK-OFFOB1-1201 K0 REGIME G2 FACTS, PART 2.  Pure-real helpers k0g2r_* in namespace Minimality.T24.K0G2R.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.K0G2R

/-- Facet 1 = {0,1,6} data: E1 < 0 and the facet-1-at-x5 inequality. -/
private theorem k0g2r_g2F1 (p q r b g s t u w3 w2 w5 : ℝ) (hq : 0 < q) (ht : 0 < t) (hu : u < 0) (h2 : w2 < 0) (h5 : w5 < 0)
    (H1 : 0 - u = p * (0 - u) + q * (w3 - u) + r * (0 - u))
    (H2 : w2 - u = ((s + t - 1) * b) * (0 - u) + b * (w3 - u) + g * (0 - u))
    (H5 : t * (w5 - u) = (w3 - u) + (s + t - 1) * (0 - u)) :
    q * ((s + t - 1) * b + g - 1) + b * (1 - p - r) < 0 ∧ 0 < p + r - 1 - (s - 1) * q := by
  constructor
  · have key : q * w2 = -u * (q * ((s + t - 1) * b + g - 1) + b * (1 - p - r)) := by
      linear_combination q * H2 - b * H1
    by_contra h
    push Not at h
    nlinarith only [key, mul_nonneg (neg_nonneg.2 hu.le) h, mul_pos hq (neg_pos.2 h2)]
  · have key : q * t * w5 = u * (p + r - 1 - (s - 1) * q) := by
      linear_combination q * H5 - H1
    by_contra h
    push Not at h
    nlinarith only [key, mul_nonneg (neg_nonneg.2 hu.le) (neg_nonneg.2 h), mul_pos (mul_pos hq ht) (neg_pos.2 h5)]

/-- Facet 2 = {0,2,5}. -/
private theorem k0g2r_g2F2 (p q r b g s t u w3 w6 f1 : ℝ) (hg : 0 < g) (hu : u < 0) (hf : f1 < 0)
    (H1 : f1 - u = p * (0 - u) + q * (w3 - u) + r * (w6 - u))
    (H2 : 0 - u = ((s + t - 1) * b) * (0 - u) + b * (w3 - u) + g * (w6 - u))
    (H5 : t * (0 - u) = (w3 - u) + (s + t - 1) * (0 - u)) :
    0 < g - g * p + (s - 1) * g * q + (t * b - 1) * r ∧
    g * (f1 - (w6)) = u * (-(g * p) + (s - 1) * g * q + (t * b - 1) * r - (t * b - 1)) := by
  have e3 : w3 - u = u * (s - 1) := by linear_combination -H5
  have e6 : g * (w6 - u) = u * (t * b - 1) := by linear_combination -H2 - b * e3
  have key : g * f1 = u * (g - g * p + (s - 1) * g * q + (t * b - 1) * r) := by
    linear_combination g * H1 + g * q * e3 + r * e6
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    nlinarith only [key, mul_nonneg (neg_nonneg.2 hu.le) (neg_nonneg.2 h), mul_pos hg (neg_pos.2 hf)]
  · linear_combination key - e6


/-- Facet 6 = {2,3,5}: f6(x6) < f6(x1). -/
private theorem k0g2r_g2F6 (p q r b g s t u w0 w6 f1 : ℝ) (hm : 0 < s + t - 1) (hg : 0 < g) (hu : u < 0) (hp : 0 < p) (hq : 0 < q)
    (hr : r < 1) (ht1 : 1 < t) (htb : 1 ≤ t * b)
    (H1 : f1 - u = p * (w0 - u) + q * (0 - u) + r * (w6 - u))
    (H2 : 0 - u = ((s + t - 1) * b) * (w0 - u) + b * (0 - u) + g * (w6 - u))
    (H5 : t * (0 - u) = (0 - u) + (s + t - 1) * (w0 - u)) :
    w6 < f1 := by
  have e0 : (s + t - 1) * (w0 - u) = -(t - 1) * u := by linear_combination -H5
  have e6 : g * (w6 - u) = u * (t * b - 1) := by linear_combination -H2 - b * e0
  have key : (s + t - 1) * g * (f1 - w6) = -u * (g * (t - 1) * p + (s + t - 1) * g * q + (s + t - 1) * (t * b - 1) * (1 - r)) := by
    linear_combination (s + t - 1) * g * H1 + g * p * e0 + (s + t - 1) * (r - 1) * e6
  have hpos : 0 < -u * (g * (t - 1) * p + (s + t - 1) * g * q + (s + t - 1) * (t * b - 1) * (1 - r)) := by
    apply mul_pos (neg_pos.2 hu)
    have : 0 ≤ (t * b - 1) * (1 - r) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [mul_pos (mul_pos hg (sub_pos.2 ht1)) hp, mul_pos (mul_pos hm hg) hq, mul_nonneg hm.le this]
  have : 0 < (s + t - 1) * g * (f1 - w6) := by rw [key]; exact hpos
  have h2 : 0 < f1 - w6 := by
    by_contra h; push Not at h
    nlinarith only [this, mul_nonneg (mul_pos hm hg).le (neg_nonneg.2 h)]
  linarith

/-- The assembly: from the facet inequalities to the linear facts. -/
private theorem k0g2r_lin (p q r b g s t : ℝ) (hb : 0 < b) (hg : 0 < g) (hs1 : 1 < s) (ht1 : 1 < t) (hp : 0 < p) (hq : 0 < q)
    (htb : 1 ≤ t * b) (hmb : 1 ≤ (s + t - 1) * b)
    (E1 : q * ((s + t - 1) * b + g - 1) + b * (1 - p - r) < 0)
    (c2 : 0 < g - g * p + (s - 1) * g * q + (t * b - 1) * r)
    (P3 : 0 < g * p - (s + t - 1) * b * r)
    (L : (t - 1) * p + (s + t - 1) * q + (s + t - 1) * r - (s + t - 1) < 0) :
    r < 1 ∧ g * (p - 1) < ((s + t - 1) * b - 1) * r ∧ q * g < b * r ∧ r < g ∧ p < (s + t - 1) * b ∧ q < b := by
  have hm : 0 < s + t - 1 := by linarith
  have hr1 : r < 1 := by
    nlinarith only [L, hm, mul_pos (sub_pos.2 ht1) hp, mul_pos hm hq]
  have hden : 0 < t * b + g - 1 := by linarith
  have Y : g * (p - 1) - ((s + t - 1) * b - 1) * r < 0 := by
    have key : (t * b + g - 1) * (g * (p - 1) - ((s + t - 1) * b - 1) * r) =
        -((s + t - 1) * b + g - 1) * (g - g * p + (s - 1) * g * q + (t * b - 1) * r) + g * (s - 1) * (q * ((s + t - 1) * b + g - 1) + b * (1 - p - r)) := by
      ring
    have h1 : 0 < ((s + t - 1) * b + g - 1) * (g - g * p + (s - 1) * g * q + (t * b - 1) * r) := mul_pos (by nlinarith only [hden, hm, hmb, hs1]) c2
    have h2 : g * (s - 1) * (q * ((s + t - 1) * b + g - 1) + b * (1 - p - r)) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hg (sub_pos.2 hs1)) E1
    by_contra h; push Not at h
    nlinarith only [h1, h2, mul_nonneg hden.le h]
  have Z : q * g - b * r < 0 := by
    have key : (t * b + g - 1) * (q * g - b * r) = -b * (g - g * p + (s - 1) * g * q + (t * b - 1) * r) + g * (q * ((s + t - 1) * b + g - 1) + b * (1 - p - r)) := by
      ring
    have h1 : 0 < b * (g - g * p + (s - 1) * g * q + (t * b - 1) * r) := mul_pos hb c2
    have h2 : g * (q * ((s + t - 1) * b + g - 1) + b * (1 - p - r)) < 0 := mul_neg_of_pos_of_neg hg E1
    by_contra h; push Not at h
    nlinarith only [h1, h2, mul_nonneg hden.le h]
  have hrg : r < g := by nlinarith only [P3, Y]
  refine ⟨hr1, by linarith, by linarith, hrg, ?_, ?_⟩
  · by_contra h; push Not at h
    nlinarith only [Y, h, hg, mul_nonneg (sub_nonneg.2 hmb) (sub_nonneg.2 hrg.le)]
  · by_contra h; push Not at h
    nlinarith only [Z, mul_nonneg hb.le (sub_nonneg.2 hrg.le), mul_nonneg hg.le (sub_nonneg.2 h)]

end Minimality.T24.K0G2R

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}


theorem k0g2r_g2_vol3_det3 (a b c : ℝ³) : vol3 a b c = det3 a b c := by
  simp only [vol3, det3_expand]; ring

/-- The frame brackets of the K0 chord-64 frame (orthogonal frame at `x 4`). -/
theorem k0g2_brackets {s t : ℝ} (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (p q r b g : ℝ)
    (hspan : x 1 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + r • (x 6 - x 4))
    (hx2 : x 2 - x 4 = ((s + t - 1) * b) • (x 0 - x 4) + b • (x 3 - x 4) + g • (x 6 - x 4)) :
    det24 x = vol3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) * (q * ((s + t - 1) * b + g - 1) + b * (1 - p - r)) ∧
    b1356 x = vol3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) * (((t - 1) * p + (s + t - 1) * q + (s + t - 1) * r - (s + t - 1)) / t) ∧
    b1234 x = vol3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) * (g * p - (s + t - 1) * b * r) := by
  have h5 : x 5 - x 4 = ((s + t - 1) / t) • (x 0 - x 4) + (1 / t) • (x 3 - x 4) := by
    have h := w_t5 hdec
    calc x 5 - x 4 = t⁻¹ • (t • (x 5 - x 4)) := by rw [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
      _ = _ := by rw [h]; simp only [smul_add, smul_smul, div_eq_inv_mul, mul_one]; abel
  have v0 : x 0 - x 1 = (1 - p) • (x 0 - x 4) + (-q) • (x 3 - x 4) + (-r) • (x 6 - x 4) := by
    linear_combination (norm := module) (-1 : ℝ) • hspan
  have v2 : x 2 - x 1 = ((s + t - 1) * b - p) • (x 0 - x 4) + (b - q) • (x 3 - x 4) + (g - r) • (x 6 - x 4) := by
    linear_combination (norm := module) hx2 - hspan
  have v6 : x 6 - x 1 = (-p) • (x 0 - x 4) + (-q) • (x 3 - x 4) + (1 - r) • (x 6 - x 4) := by
    linear_combination (norm := module) (-1 : ℝ) • hspan
  have v3 : x 3 - x 1 = (-p) • (x 0 - x 4) + (1 - q) • (x 3 - x 4) + (-r) • (x 6 - x 4) := by
    linear_combination (norm := module) (-1 : ℝ) • hspan
  have v4 : x 4 - x 1 = (-p) • (x 0 - x 4) + (-q) • (x 3 - x 4) + (-r) • (x 6 - x 4) := by
    linear_combination (norm := module) (-1 : ℝ) • hspan
  have v5 : x 5 - x 1 = ((s + t - 1) / t - p) • (x 0 - x 4) + (1 / t - q) • (x 3 - x 4) + (-r) • (x 6 - x 4) := by
    linear_combination (norm := module) h5 - hspan
  refine ⟨?_, ?_, ?_⟩
  · unfold det24; rw [k0g2r_g2_vol3_det3, v0, v2, v6, det3_comb, k0g2r_g2_vol3_det3]; ring
  · unfold b1356; rw [v3, v5, v6, det3_comb]
    field_simp; ring
  · unfold b1234; rw [show x 2 - x 1 = ((s + t - 1) * b - p) • (x 0 - x 4) + (b - q) • (x 3 - x 4) + (g - r) • (x 6 - x 4) from v2, v3, v4, det3_comb]; ring


private theorem k0g2r_g2_pos (a w v : ℝ) (hw : w < 0) (hv : v < 0) (h : v = a * w) : 0 < a := by
  by_contra hn; push Not at hn; nlinarith only [h, hv, mul_nonneg (neg_nonneg.2 hn) (neg_nonneg.2 hw.le)]

theorem k0g2_al2 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (hDK : k0DK x ≤ 0) (h4 : 1 ≤ oblX0 x 4) (hs1 : 1 < s) :
    (1 ≤ vmAl x ∧ 0 < vmBe x ∧ vmAl x = (s + t - 1) * vmBe x ∧ 1 ≤ t * vmBe x) := by
  have hm : 0 < s + t - 1 := by linarith
  obtain ⟨h1, h2, -⟩ := w_rel F hkJ hc hRA hdec ht0
  have hc2 : 0 < k0c2 x := w_pos_c2 F hkJ hc hRA hdec ht0 hm
  have ha4 : 0 < oblX0 x 4 := by linarith
  have hDK' : k0c2 x - oblX0 x 4 ≤ 0 := by
    have e : k0DK x = k0c2 x - oblX0 x 4 := by unfold k0DK k0c2; ring
    linarith
  have hkt : 0 < k0c2 x * t := mul_pos hc2 ht0
  have hbe : 0 < vmBe x := by
    by_contra hn
    push Not at hn
    nlinarith only [h2, hDK', hc2, mul_nonneg hkt.le (neg_nonneg.2 hn)]
  have hal : vmAl x = (s + t - 1) * vmBe x := by
    apply mul_left_cancel₀ hkt.ne'
    linear_combination h1 - (s + t - 1) * h2
  have htb : 1 ≤ t * vmBe x := by
    by_contra hn
    push Not at hn
    nlinarith only [h2, hDK', mul_lt_mul_of_pos_left hn hc2]
  refine ⟨?_, hbe, hal, htb⟩
  rw [hal]
  nlinarith only [hs1, ht0, mul_le_mul_of_nonneg_left htb hm.le]

private theorem k0g2_pqr (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ∃ p q r : ℝ, (p = ⟪x 1 - x 4, x 0 - x 4⟫ / vmA x ∧ q = ⟪x 1 - x 4, x 3 - x 4⟫ / vmB x ∧
        r = ⟪x 1 - x 4, x 6 - x 4⟫ / vmC x) ∧
      x 1 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + r • (x 6 - x 4) ∧
      ∀ k : Fin 9, F.f k (x 1) - F.f k (x 4) = p * (F.f k (x 0) - F.f k (x 4)) +
        q * (F.f k (x 3) - F.f k (x 4)) + r * (F.f k (x 6) - F.f k (x 4)) :=
  ⟨_, _, _, ⟨rfl, rfl, rfl⟩, vm_span F hc hRA hdec (x 1 - x 4), fun k => vm_expand F hc hRA hdec k 1⟩

set_option maxHeartbeats 800000 in
/-- The linear facts in the frame coordinates `(p, q, r)` of `x 1` (G2). -/
theorem k0g2d_lin2 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (hDK : k0DK x ≤ 0)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hB2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4)
    (ht1 : 1 < t) (hs1 : 1 < s) :
    ∃ p q r : ℝ, (p = ⟪x 1 - x 4, x 0 - x 4⟫ / vmA x ∧ q = ⟪x 1 - x 4, x 3 - x 4⟫ / vmB x ∧
        r = ⟪x 1 - x 4, x 6 - x 4⟫ / vmC x) ∧
      x 1 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + r • (x 6 - x 4) ∧
      (∀ k : Fin 9, F.f k (x 1) - F.f k (x 4) = p * (F.f k (x 0) - F.f k (x 4)) +
        q * (F.f k (x 3) - F.f k (x 4)) + r * (F.f k (x 6) - F.f k (x 4))) ∧
      0 < p ∧ 0 < q ∧ 0 < r ∧ r < 1 ∧ r < vmGa x ∧ q < vmBe x ∧ p < vmAl x ∧
      vmGa x * (p - 1) < (vmAl x - 1) * r ∧ q * vmGa x < vmBe x * r ∧
      0 < p + r - 1 - (s - 1) * q ∧
      (F.f 2 (x 6) < F.f 2 (x 1) ∧ F.f 3 (x 6) < F.f 3 (x 1) ∧ F.f 6 (x 6) < F.f 6 (x 1)) ∧
      q * ((s + t - 1) * vmBe x + vmGa x - 1) + vmBe x * (1 - p - r) < 0 ∧
      0 < vmGa x * p - (s + t - 1) * vmBe x * r ∧
      (t - 1) * p + (s + t - 1) * q + (s + t - 1) * r - (s + t - 1) < 0 := by
  have hm : 0 < s + t - 1 := by linarith
  obtain ⟨hal1, hbe, hal, htb⟩ := k0g2_al2 F hkJ hc hRA hdec ht0 hDK h4 hs1
  have hg := vm_gamma_pos F hc hRA hdec
  obtain ⟨p, q, r, hdefs, hspan, hf⟩ := k0g2_pqr F hc hRA hdec
  have hx2 : x 2 - x 4 = vmAl x • (x 0 - x 4) + vmBe x • (x 3 - x 4) + vmGa x • (x 6 - x 4) :=
    vm_span F hc hRA hdec (x 2 - x 4)
  rw [hal] at hx2
  generalize hb : vmBe x = b at *
  generalize hgg : vmGa x = g at *
  -- positivity of p q r
  have hp : 0 < p := by
    have e := hf 8; have z3 := F.zero 8 3 (by decide); have z4 := F.zero 8 4 (by decide)
    have z6 := F.zero 8 6 (by decide); rw [z3, z4, z6] at e
    exact k0g2r_g2_pos p (F.f 8 (x 0)) (F.f 8 (x 1)) (F.neg 8 0 (by decide)) (F.neg 8 1 (by decide)) (by linarith)
  have hq : 0 < q := by
    have e := hf 4; have z0 := F.zero 4 0 (by decide); have z4 := F.zero 4 4 (by decide)
    have z6 := F.zero 4 6 (by decide); rw [z0, z4, z6] at e
    exact k0g2r_g2_pos q (F.f 4 (x 3)) (F.f 4 (x 1)) (F.neg 4 3 (by decide)) (F.neg 4 1 (by decide)) (by linarith)
  have hr : 0 < r := by
    have e := hf 3; have z0 := F.zero 3 0 (by decide); have z3 := F.zero 3 3 (by decide)
    have z4 := F.zero 3 4 (by decide); rw [z0, z3, z4] at e
    exact k0g2r_g2_pos r (F.f 3 (x 6)) (F.f 3 (x 1)) (F.neg 3 6 (by decide)) (F.neg 3 1 (by decide)) (by linarith)
  -- facet 1
  have z10 := F.zero 1 0 (by decide); have z11 := F.zero 1 1 (by decide); have z16 := F.zero 1 6 (by decide)
  have H1 := hf 1
  rw [z10, z11, z16] at H1
  have H2 := w_e2 F hc hRA hdec 1
  rw [z10, z16, hal, hb, hgg] at H2
  have H5 := w_e5 F hdec 1
  rw [z10] at H5
  obtain ⟨E1, C15⟩ := Minimality.T24.K0G2R.k0g2r_g2F1 p q r b g s t (F.f 1 (x 4)) (F.f 1 (x 3)) (F.f 1 (x 2)) (F.f 1 (x 5)) hq ht0
    (F.neg 1 4 (by decide)) (F.neg 1 2 (by decide)) (F.neg 1 5 (by decide)) H1 H2 H5
  -- facet 2
  have z20 := F.zero 2 0 (by decide); have z22 := F.zero 2 2 (by decide); have z25 := F.zero 2 5 (by decide)
  have K1 := hf 2
  rw [z20] at K1
  have K2 := w_e2 F hc hRA hdec 2
  rw [z20, z22, hal, hb, hgg] at K2
  have K5 := w_e5 F hdec 2
  rw [z20, z25] at K5
  obtain ⟨c2, c2b⟩ := Minimality.T24.K0G2R.k0g2r_g2F2 p q r b g s t (F.f 2 (x 4)) (F.f 2 (x 3)) (F.f 2 (x 6)) (F.f 2 (x 1)) hg
    (F.neg 2 4 (by decide)) (F.neg 2 1 (by decide)) K1 K2 K5
  -- brackets
  have hD : det24 x ≠ 0 := by
    intro hd; apply hB3.ne'; simp [oblX0, oblX2, hd]
  obtain ⟨b24, b56, b34⟩ := k0g2_brackets ht0 hdec p q r b g hspan hx2
  have hV : vol3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at b24; exact hD b24
  have hB2' := hB2; rw [frame1356 hD, b56, b24] at hB2'
  have hB1' := hB1; rw [frame1234 hD, b34, b24] at hB1'
  have hE0 : q * ((s + t - 1) * b + g - 1) + b * (1 - p - r) ≠ 0 := E1.ne
  rw [mul_div_mul_left _ _ hV] at hB2' hB1'
  have L : (t - 1) * p + (s + t - 1) * q + (s + t - 1) * r - (s + t - 1) < 0 := by
    have h := div_pos_iff.1 hB2'
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith
    · have : ((t - 1) * p + (s + t - 1) * q + (s + t - 1) * r - (s + t - 1)) / t < 0 := h1
      by_contra hn; push Not at hn
      have := div_nonneg hn ht0.le
      linarith
  have P3 : 0 < g * p - (s + t - 1) * b * r := by
    have h := div_neg_iff.1 hB1'
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1
    · linarith
  have hmb : 1 ≤ (s + t - 1) * b := by rw [hal] at hal1; exact hal1
  obtain ⟨hr1, Y, Z, hrg, hpm, hqb⟩ := Minimality.T24.K0G2R.k0g2r_lin p q r b g s t hbe hg hs1 ht1 hp hq htb hmb E1 c2 P3 L
  -- the three facet comparisons
  have f3 : F.f 3 (x 6) < F.f 3 (x 1) := by
    have e := hf 3; have z0 := F.zero 3 0 (by decide); have z3 := F.zero 3 3 (by decide)
    have z4 := F.zero 3 4 (by decide); rw [z0, z3, z4] at e
    have n6 := F.neg 3 6 (by decide)
    nlinarith only [e, mul_pos (sub_pos.2 hr1) (neg_pos.2 n6)]
  have f2 : F.f 2 (x 6) < F.f 2 (x 1) := by
    have hu := F.neg 2 4 (by decide)
    have hk : 0 ≤ (t * b - 1) * (1 - r) := mul_nonneg (by linarith) (by linarith)
    have hpq : 1 - r < p - (s - 1) * q := by linarith
    have hpos : 0 < g * p - (s - 1) * g * q + (t * b - 1) * (1 - r) := by
      have h1 := mul_pos hg (sub_pos.2 hpq)
      have h2 := mul_pos hg (sub_pos.2 hr1)
      linarith
    have : 0 < g * (F.f 2 (x 1) - F.f 2 (x 6)) := by
      rw [c2b]
      have h3 := mul_pos (neg_pos.2 hu) hpos
      linarith
    by_contra hn; push Not at hn
    have h4' := mul_nonneg hg.le (sub_nonneg.2 hn)
    linarith
  have f6 : F.f 6 (x 6) < F.f 6 (x 1) := by
    have z62 := F.zero 6 2 (by decide); have z63 := F.zero 6 3 (by decide); have z65 := F.zero 6 5 (by decide)
    have J1 := hf 6; rw [z63] at J1
    have J2 := w_e2 F hc hRA hdec 6; rw [z62, z63, hal, hb, hgg] at J2
    have J5 := w_e5 F hdec 6; rw [z63, z65] at J5
    exact Minimality.T24.K0G2R.k0g2r_g2F6 p q r b g s t (F.f 6 (x 4)) (F.f 6 (x 0)) (F.f 6 (x 6)) (F.f 6 (x 1)) hm hg
      (F.neg 6 4 (by decide)) hp hq hr1 ht1 htb J1 J2 J5
  rw [hal]
  exact ⟨p, q, r, hdefs, hspan, hf, hp, hq, hr, hr1, hrg, hqb, hpm, Y, Z, C15, ⟨f2, f3, f6⟩, E1, P3, L⟩


set_option maxHeartbeats 800000 in
/-- The linear facts in the frame coordinates `(p, q, r)` of `x 1` (G2). -/
theorem k0g2_lin (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (hDK : k0DK x ≤ 0)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hB2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4)
    (ht1 : 1 < t) (hs1 : 1 < s) :
    ∃ p q r : ℝ, (p = ⟪x 1 - x 4, x 0 - x 4⟫ / vmA x ∧ q = ⟪x 1 - x 4, x 3 - x 4⟫ / vmB x ∧
        r = ⟪x 1 - x 4, x 6 - x 4⟫ / vmC x) ∧
      x 1 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + r • (x 6 - x 4) ∧
      (∀ k : Fin 9, F.f k (x 1) - F.f k (x 4) = p * (F.f k (x 0) - F.f k (x 4)) +
        q * (F.f k (x 3) - F.f k (x 4)) + r * (F.f k (x 6) - F.f k (x 4))) ∧
      0 < p ∧ 0 < q ∧ 0 < r ∧ r < 1 ∧ r < vmGa x ∧ q < vmBe x ∧ p < vmAl x ∧
      vmGa x * (p - 1) < (vmAl x - 1) * r ∧ q * vmGa x < vmBe x * r ∧
      0 < p + r - 1 - (s - 1) * q ∧
      (F.f 2 (x 6) < F.f 2 (x 1) ∧ F.f 3 (x 6) < F.f 3 (x 1) ∧ F.f 6 (x 6) < F.f 6 (x 1)) := by
  obtain ⟨p, q, r, hdefs, hspan, hf, hp, hq, hr, hr1, hrg, hqb, hpm, Y, Z, C15, tri, -, -, -⟩ :=
    k0g2d_lin2 F hkJ hc hRA hdec ht0 hDK hB1 hB2 hB3 h4 ht1 hs1
  exact ⟨p, q, r, hdefs, hspan, hf, hp, hq, hr, hr1, hrg, hqb, hpm, Y, Z, C15, tri⟩


theorem k0g2_h236 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (hDK : k0DK x ≤ 0)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hB2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4)
    (ht1 : 1 < t) (hs1 : 1 < s) :
    (F.f 2 (x 6) < F.f 2 (x 1) ∧ F.f 3 (x 6) < F.f 3 (x 1) ∧ F.f 6 (x 6) < F.f 6 (x 1)) := by
  obtain ⟨p, q, r, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ :=
    k0g2_lin F hkJ hc hRA hdec ht0 hDK hB1 hB2 hB3 h4 ht1 hs1
  exact h


private theorem k0g2r_g2_h16 (A B C p q r b g M : ℝ) (hA : 0 < A) (hB : 0 < B) (hg : 0 < g) (hp : 0 < p) (hq : 0 < q) (hrg : r < g)
    (hY : g * (p - 1) < (M - 1) * r) (hZ : q * g < b * r)
    (hG : 0 ≤ A * (M - p) * (-p) + B * (b - q) * (-q) + C * (g - r) * (1 - r)) :
    A * p * (M - 1) + B * q * b - C * g * (1 - r) < 0 := by
  have key : (g - r) * (A * p * (M - 1) + B * q * b - C * g * (1 - r)) =
      A * p * (g * (p - 1) - (M - 1) * r) + B * q * (g * q - b * r) - g * (A * (M - p) * (-p) + B * (b - q) * (-q) + C * (g - r) * (1 - r)) := by
    ring
  have h1 : 0 < A * p * ((M - 1) * r - g * (p - 1)) := mul_pos (mul_pos hA hp) (sub_pos.2 hY)
  have h2 : 0 < B * q * (b * r - q * g) := mul_pos (mul_pos hB hq) (sub_pos.2 hZ)
  have h3 : 0 ≤ g * (A * (M - p) * (-p) + B * (b - q) * (-q) + C * (g - r) * (1 - r)) :=
    mul_nonneg hg.le hG
  have h4 : (g - r) * (A * p * (M - 1) + B * q * b - C * g * (1 - r)) < 0 := by
    rw [key]; nlinarith only [h1, h2, h3]
  by_contra hn; push Not at hn
  nlinarith only [h4, mul_nonneg (sub_nonneg.2 hrg.le) hn]

private theorem k0g2r_g2_G01 (A B C p q r b g M : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hq : 0 < q) (hr : 0 < r)
    (hM : 0 < M) (hqb : q < b) (hrg : r < g) (hpM : p < M) (hW : A * M ≤ (b + g - 1) * C)
    (hψ : (1 - p) * (M - p) * (b + g - 1) - M * r * (g - r) ≤ 0) :
    A * (1 - p) * (M - p) + B * (-q) * (b - q) + C * (-r) * (g - r) ≤ 0 := by
  have hBt : 0 ≤ B * q * (b - q) := (mul_pos (mul_pos hB hq) (sub_pos.2 hqb)).le
  have hCt : 0 < C * r * (g - r) := mul_pos (mul_pos hC hr) (sub_pos.2 hrg)
  by_cases hp1 : 1 ≤ p
  · have : A * (1 - p) * (M - p) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hA.le (by linarith)) (by linarith)
    nlinarith only [hBt, hCt, this]
  · push Not at hp1
    have h1 : 0 < (1 - p) * (M - p) := mul_pos (by linarith) (by linarith)
    have h2 : A * M * ((1 - p) * (M - p)) ≤ (b + g - 1) * C * ((1 - p) * (M - p)) :=
      mul_le_mul_of_nonneg_right hW h1.le
    have h3 : M * (A * (1 - p) * (M - p) + B * (-q) * (b - q) + C * (-r) * (g - r)) ≤ 0 := by
      nlinarith only [h2, mul_le_mul_of_nonneg_left hψ hC.le, mul_nonneg hM.le hBt]
    by_contra hn; push Not at hn
    nlinarith only [h3, mul_pos hM hn]

/-- Metric on the orthogonal frame at `x 4`. -/
theorem k0g2_inner {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (a0 a1 a2 c0 c1 c2 : ℝ) :
    ⟪a0 • (x 0 - x 4) + a1 • (x 3 - x 4) + a2 • (x 6 - x 4),
        c0 • (x 0 - x 4) + c1 • (x 3 - x 4) + c2 • (x 6 - x 4)⟫ =
      a0 * c0 * vmA x + a1 * c1 * vmB x + a2 * c2 * vmC x := by
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  exact k0s1_frame_inner (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) hRA hAC hBC a0 a1 a2 c0 c1 c2

theorem k0g2_vecs {s t : ℝ} (p q r b g : ℝ)
    (hspan : x 1 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + r • (x 6 - x 4))
    (hx2 : x 2 - x 4 = ((s + t - 1) * b) • (x 0 - x 4) + b • (x 3 - x 4) + g • (x 6 - x 4)) :
    x 6 - x 1 = (-p) • (x 0 - x 4) + (-q) • (x 3 - x 4) + (1 - r) • (x 6 - x 4) ∧
    x 2 - x 1 = ((s + t - 1) * b - p) • (x 0 - x 4) + (b - q) • (x 3 - x 4) + (g - r) • (x 6 - x 4) ∧
    x 0 - x 1 = (1 - p) • (x 0 - x 4) + (-q) • (x 3 - x 4) + (-r) • (x 6 - x 4) ∧
    x 2 - x 0 = ((s + t - 1) * b - 1) • (x 0 - x 4) + b • (x 3 - x 4) + g • (x 6 - x 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (norm := module) (-1 : ℝ) • hspan
  · linear_combination (norm := module) hx2 - hspan
  · linear_combination (norm := module) (-1 : ℝ) • hspan
  · linear_combination (norm := module) hx2

theorem k0g2_h16 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (hDK : k0DK x ≤ 0)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hB2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4)
    (ht1 : 1 < t) (hs1 : 1 < s) (hG26 : 0 ≤ ⟪x 2 - x 1, x 6 - x 1⟫) :
    ⟪x 1, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫ := by
  obtain ⟨p, q, r, -, hspan, -, hp, hq, hr, hr1, hrg, hqb, hpm, hY, hZ, -, -⟩ :=
    k0g2_lin F hkJ hc hRA hdec ht0 hDK hB1 hB2 hB3 h4 ht1 hs1
  obtain ⟨hal1, hbe, hal, htb⟩ := k0g2_al2 F hkJ hc hRA hdec ht0 hDK h4 hs1
  have hx2 : x 2 - x 4 = vmAl x • (x 0 - x 4) + vmBe x • (x 3 - x 4) + vmGa x • (x 6 - x 4) :=
    vm_span F hc hRA hdec (x 2 - x 4)
  rw [hal] at hx2
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨v6, v2, -, v20⟩ := k0g2_vecs p q r (vmBe x) (vmGa x) hspan hx2
  rw [v2, v6, k0g2_inner hc hRA hdec] at hG26
  have e : ⟪x 6, x 2 - x 0⟫ - ⟪x 1, x 2 - x 0⟫ = ⟪x 6 - x 1, x 2 - x 0⟫ := by rw [inner_sub_left]
  have e2 : ⟪x 6 - x 1, x 2 - x 0⟫ = -(vmA x * p * ((s + t - 1) * vmBe x - 1) + vmB x * q * vmBe x - vmC x * vmGa x * (1 - r)) := by
    rw [v6, v20, k0g2_inner hc hRA hdec]; ring
  have := k0g2r_g2_h16 (vmA x) (vmB x) (vmC x) p q r (vmBe x) (vmGa x) ((s + t - 1) * vmBe x) hA hB (vm_gamma_pos F hc hRA hdec) hp hq hrg
    (by rw [← hal]; exact hY) hZ (by linarith)
  linarith

/-- G01 <= 0 from the single remaining quadratic fact `psi <= 0`. -/
theorem k0g2_G01_of_psi (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (hDK : k0DK x ≤ 0)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hB2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4)
    (ht1 : 1 < t) (hs1 : 1 < s) (hW : vmA x ≤ wKap7 x * vmC x)
    (hψ : ∀ p r : ℝ, p = ⟪x 1 - x 4, x 0 - x 4⟫ / vmA x → r = ⟪x 1 - x 4, x 6 - x 4⟫ / vmC x →
      (1 - p) * (vmAl x - p) * (vmBe x + vmGa x - 1) - vmAl x * r * (vmGa x - r) ≤ 0) :
    ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 := by
  obtain ⟨p, q, r, ⟨hpd, -, hrd⟩, hspan, -, hp, hq, hr, hr1, hrg, hqb, hpm, hY, hZ, -, -⟩ :=
    k0g2_lin F hkJ hc hRA hdec ht0 hDK hB1 hB2 hB3 h4 ht1 hs1
  obtain ⟨hal1, hbe, hal, htb⟩ := k0g2_al2 F hkJ hc hRA hdec ht0 hDK h4 hs1
  have hg := vm_gamma_pos F hc hRA hdec
  have hx2 : x 2 - x 4 = vmAl x • (x 0 - x 4) + vmBe x • (x 3 - x 4) + vmGa x • (x 6 - x 4) :=
    vm_span F hc hRA hdec (x 2 - x 4)
  have hal0 : 0 < vmAl x := by linarith
  have hx2' := hx2
  rw [hal] at hx2'
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨-, v2, v0, -⟩ := k0g2_vecs p q r (vmBe x) (vmGa x) hspan hx2'
  rw [v2, v0, k0g2_inner hc hRA hdec]
  have hψ' := hψ p r hpd hrd
  have hW' : vmA x * vmAl x ≤ (vmBe x + vmGa x - 1) * vmC x := by
    have := hW; unfold wKap7 at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hal0] at this
    linarith
  have := k0g2r_g2_G01 (vmA x) (vmB x) (vmC x) p q r (vmBe x) (vmGa x) (vmAl x) hA hB hC hq hr hal0 hqb hrg hpm hW' hψ'
  rw [hal] at this
  linarith

end Minimality.T24.OSpec
