module

public import Minimality.Type24OffOB1K0G2Lin

/-!
# Type24OffOB1K0G2Psi

K0 regime G2: psi <= 0 (k0g2d_psi; triangle identities for b <= 1 (B1, Y, l1) and b > 1 (B1, Y, l2), checked by ring), M1 / M2 from hM, hW, hU (k0g2r_M12), l1 / l2 (k0g2r_l12, Farkas), the a4 = Delta5/Dd frame form (k0g2d_a4).  k0g2d_lin2 = k0g2_lin plus E1, B1, B2 outputs (TODO: merge into k0g2_lin).  RISK-OFFOB1-1201 K0 REGIME G2 FACTS, PART 3.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.T24.K0G2R

/-- Pure-real `psi <= 0` on the polygon, `b <= 1` branch: exact identity
`psi = -(a-p) L1 - (1-b)(a-p) - r LB` (a = m b). -/
theorem k0g2r_psi_le1 (p r b g a : ℝ) (hg : 0 < g) (ha : 1 ≤ a) (hb1 : b ≤ 1) (hr : 0 ≤ r)
    (B1 : a * r ≤ g * p) (Y : g * (p - 1) ≤ (a - 1) * r)
    (l1 : g ≤ (b + g - 1) * p + g * r) :
    (1 - p) * (a - p) * (b + g - 1) - a * r * (g - r) ≤ 0 := by
  have hap : 0 ≤ a - p := by
    have h : g * (a - p) = (a - 1) * (g * p - a * r) + a * ((a - 1) * r - g * (p - 1)) := by ring
    have : 0 ≤ g * (a - p) := by rw [h]; nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 B1), mul_nonneg (by linarith : (0:ℝ) ≤ a) (sub_nonneg.2 Y)]
    exact nonneg_of_mul_nonneg_right this hg
  have key : (1 - p) * (a - p) * (b + g - 1) - a * r * (g - r) =
      -((a - p) * ((b + g - 1) * p + g * r - g)) - (1 - b) * (a - p) - r * (g * p - a * r) := by ring
  rw [key]
  nlinarith [mul_nonneg hap (sub_nonneg.2 l1), mul_nonneg (sub_nonneg.2 hb1) hap, mul_nonneg hr (sub_nonneg.2 B1)]

/-- `b > 1` branch: degree-2 certificate with slacks LB = g p - a r, LY = (a-1) r - g (p-1),
L2 = u0 p + e (r - 1) (u0 = b (t-1), e = t b - 1). -/
theorem k0g2r_psi_gt1 (p r b g s t : ℝ) (hg : 0 < g) (hs1 : 1 < s) (ht1 : 1 < t) (hb1 : 1 < b)
    (B1 : (s + t - 1) * b * r ≤ g * p) (Y : g * (p - 1) ≤ ((s + t - 1) * b - 1) * r)
    (l2 : 0 ≤ b * (t - 1) * p + (t * b - 1) * (r - 1)) :
    (1 - p) * ((s + t - 1) * b - p) * (b + g - 1) - (s + t - 1) * b * r * (g - r) ≤ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, a = (s + t - 1) * b := ⟨_, rfl⟩
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 = b * (t - 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = t * b - 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = b + g - 1 := ⟨_, rfl⟩
  rw [← ha] at B1 Y ⊢
  rw [← hu0, ← he] at l2
  rw [← hc]
  have hu : 0 < u0 := by rw [hu0]; nlinarith
  have hee : 0 < e := by rw [he]; nlinarith
  have hc0 : 0 < c := by rw [hc]; linarith
  have hae : e < a := by rw [he, ha]; nlinarith
  have ha1 : 1 < a := by rw [ha]; nlinarith
  have hD : 0 < u0 * a + e * g := by positivity
  have hDp : 0 < u0 * a + e * g - u0 := by nlinarith [mul_pos hu (sub_pos.2 ha1), mul_pos hee hg]
  have hca : 0 ≤ c * a - e * g := by
    have : c * a - e * g = (b - 1) * a + g * (a - e) := by rw [hc]; ring
    rw [this]; nlinarith [mul_pos (sub_pos.2 hb1) (by linarith : (0:ℝ) < a), mul_pos hg (sub_pos.2 hae)]
  have hbe : e = u0 + b - 1 := by rw [he, hu0]; ring
  obtain ⟨D, hDdef⟩ : ∃ D, D = u0 * a + e * g := ⟨_, rfl⟩
  obtain ⟨Dp, hDpdef⟩ : ∃ Dp, Dp = u0 * a + e * g - u0 := ⟨_, rfl⟩
  rw [← hDdef] at hD
  rw [← hDpdef] at hDp
  have key : g * D * Dp * ((1 - p) * (a - p) * c - a * r * (g - r)) =
      -(a * (b - 1) * (c * a - e * g) * Dp) * ((a - 1) * r - g * (p - 1))
      - ((b - 1) * (c * (a - 1) * (a - 1) + a * g * g) * D) * (g * p - a * r)
      - (a * (c * a + g * g) * Dp) * (u0 * p + e * (r - 1)) * ((a - 1) * r - g * (p - 1))
      - ((c * (a - 1) * (a - 1) + a * g * g) * D) * (u0 * p + e * (r - 1)) * (g * p - a * r)
      - (g * (c * e * e + a * u0 * u0)) * ((a - 1) * r - g * (p - 1)) * (g * p - a * r) := by
    subst hDdef
    subst hDpdef
    subst hbe
    subst hc
    ring
  have hLB : 0 ≤ g * p - a * r := sub_nonneg.2 B1
  have hLY : 0 ≤ (a - 1) * r - g * (p - 1) := sub_nonneg.2 Y
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b - 1 := sub_pos.2 hb1
  have hq1 : 0 ≤ c * (a - 1) * (a - 1) + a * g * g := by positivity
  have t1 : 0 ≤ (a * (b - 1) * (c * a - e * g) * Dp) * ((a - 1) * r - g * (p - 1)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha0.le hb0.le) hca) hDp.le) hLY
  have t2 : 0 ≤ ((b - 1) * (c * (a - 1) * (a - 1) + a * g * g) * D) * (g * p - a * r) :=
    mul_nonneg (mul_nonneg (mul_nonneg hb0.le hq1) hD.le) hLB
  have t3 : 0 ≤ (a * (c * a + g * g) * Dp) * (u0 * p + e * (r - 1)) * ((a - 1) * r - g * (p - 1)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hDp.le) l2) hLY
  have t4 : 0 ≤ ((c * (a - 1) * (a - 1) + a * g * g) * D) * (u0 * p + e * (r - 1)) * (g * p - a * r) :=
    mul_nonneg (mul_nonneg (mul_nonneg hq1 hD.le) l2) hLB
  have t5 : 0 ≤ (g * (c * e * e + a * u0 * u0)) * ((a - 1) * r - g * (p - 1)) * (g * p - a * r) :=
    mul_nonneg (mul_nonneg (by positivity) hLY) hLB
  have h6 : g * D * Dp * ((1 - p) * (a - p) * c - a * r * (g - r)) ≤ 0 := by rw [key]; linarith
  have h7 : 0 < g * D * Dp := by positivity
  exact nonpos_of_mul_nonpos_right h6 h7



theorem k0g2r_aux1 (a b t e g : ℝ) (hb : 0 < b) (ht : 0 < t) (ha1 : 1 ≤ a) (he : e = t * b - 1) (hg : 0 < g) (he0 : 0 ≤ e) :
    0 < a * b * t - (1 - g) * e := by
  have h1 : 0 ≤ (a - 1) * (b * t) := mul_nonneg (sub_nonneg.2 ha1) (mul_pos hb ht).le
  have h2 : 0 ≤ g * e := mul_nonneg hg.le he0
  have : a * b * t - (1 - g) * e = (a - 1) * (b * t) + 1 + g * e := by rw [he]; ring
  rw [this]; linarith

theorem k0g2r_aux2 (a b c t e g u : ℝ) (hb : 0 < b) (hc : 0 < c) (hg : 0 < g) (ht1 : 1 < t) (ha1 : 1 ≤ a) (he : e = t * b - 1)
    (hu : u = b * (t - 1)) (h1 : a * c * t < (t - 1) * g * (1 - g)) (hh : 0 < 1 - g) : c * e ≤ u * g := by
  have h2 : b * (a * c * t) < b * ((t - 1) * g * (1 - g)) := mul_lt_mul_of_pos_left h1 hb
  have hbc : 0 < b * c := mul_pos hb hc
  have h3 : c * e < c * (t * b) := by rw [he]; nlinarith
  have h4 : c * (t * b) ≤ b * (a * c * t) := by
    have : 0 ≤ (a - 1) * (b * c * t) := mul_nonneg (sub_nonneg.2 ha1) (mul_pos hbc (by linarith)).le
    nlinarith
  have h5 : b * ((t - 1) * g * (1 - g)) ≤ u * g := by
    have : u * g - b * ((t - 1) * g * (1 - g)) = b * (t - 1) * g * g := by rw [hu]; ring
    have : 0 ≤ b * (t - 1) * g * g := by positivity
    linarith
  linarith

/-- The two projected facts `l1` (b <= 1) and `l2` (b > 1) from M1, M2, B2, `r < g`, `p < a`.
M1 = c Dd + (b-1) U, M2 = b (t-1) Dd - (b-1) U with Dd = b (p+r-1) - q (m b + g - 1), U = b (1-r) - q (1-g). -/
theorem k0g2r_l12 (p q r b g s t : ℝ) (hb : 0 < b) (hg : 0 < g) (hs1 : 1 < s) (ht1 : 1 < t) (hq : 0 < q)
    (htb : 1 ≤ t * b) (hc : 0 < b + g - 1)
    (B2 : (t - 1) * p + (s + t - 1) * q + (s + t - 1) * r - (s + t - 1) < 0)
    (hrg : r < g) (hpa : p < (s + t - 1) * b)
    (M1 : 0 ≤ (b + g - 1) * (b * (p + r - 1) - q * ((s + t - 1) * b + g - 1)) + (b - 1) * (b * (1 - r) - q * (1 - g)))
    (M2 : 0 ≤ b * (t - 1) * (b * (p + r - 1) - q * ((s + t - 1) * b + g - 1)) - (b - 1) * (b * (1 - r) - q * (1 - g))) :
    (b ≤ 1 → 0 ≤ (b + g - 1) * p + g * r - g) ∧ (1 < b → 0 ≤ b * (t - 1) * p + (t * b - 1) * (r - 1)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = s + t - 1 := ⟨_, rfl⟩
  rw [← hm] at B2 hpa M1 M2
  have hm0 : 1 < m := by rw [hm]; linarith
  obtain ⟨a, ha⟩ : ∃ a, a = m * b := ⟨_, rfl⟩
  rw [← ha] at hpa M1 M2
  obtain ⟨c, hcd⟩ : ∃ c, c = b + g - 1 := ⟨_, rfl⟩
  rw [← hcd] at hc M1
  obtain ⟨u, hu⟩ : ∃ u, u = b * (t - 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = t * b - 1 := ⟨_, rfl⟩
  rw [← hu] at M2 ⊢
  rw [← he]
  have hu0 : 0 < u := by rw [hu]; nlinarith
  have he0 : 0 ≤ e := by rw [he]; linarith
  have hea : 0 < a := by rw [ha]; positivity
  have hae : e < a := by rw [he, ha, hm]; nlinarith
  have ha1 : 1 ≤ a := by
    have : t * b < m * b := by nlinarith
    rw [ha]; linarith
  have hee : e = u + b - 1 := by rw [he, hu]; ring
  have e1 : b * (c * p + g * r - g) = c * (b * (p + r - 1) - q * (a + g - 1)) + (b - 1) * (b * (1 - r) - q * (1 - g)) + q * (c * a + g * g - g) := by
    subst hcd; ring
  have e2 : b * (u * p + e * (r - 1)) = u * (b * (p + r - 1) - q * (a + g - 1)) - (b - 1) * (b * (1 - r) - q * (1 - g)) + q * (u * a - (1 - g) * e) := by
    subst hu; subst he; ring
  have hmpos : 0 < m := by linarith
  have hegpos : 0 < e + g := by linarith
  rw [← hcd]
  constructor
  · intro hb1
    by_cases hK : 0 ≤ c * a + g * g - g
    · have : 0 ≤ b * (c * p + g * r - g) := by rw [e1]; nlinarith [mul_nonneg hq.le hK]
      exact nonneg_of_mul_nonneg_right this hb
    · exfalso
      push Not at hK
      obtain ⟨K, hKd⟩ : ∃ K, K = c * a + g * g - g := ⟨_, rfl⟩
      rw [← hKd] at hK
      have hh : 0 < 1 - g := by nlinarith [mul_pos hc hea]
      by_cases hX1 : 0 ≤ m * b * c + (t - 1) * K
      · have key : (-K) * (m - (t - 1) * p - m * q - m * r) + (m * b * c + (t - 1) * K) * (a - p) + (m * c * (g + a)) * (g - r)
            + m * (c * (b * (p + r - 1) - q * (a + g - 1)) + (b - 1) * (b * (1 - r) - q * (1 - g))) = m * (e + g) * K := by
          subst hKd; subst hu; subst he; subst ha; subst hcd; ring
        have f1 : 0 ≤ (-K) * (m - (t - 1) * p - m * q - m * r) := mul_nonneg (by linarith) (by linarith)
        have f2 : 0 ≤ (m * b * c + (t - 1) * K) * (a - p) := mul_nonneg hX1 (by linarith)
        have f3 : 0 ≤ (m * c * (g + a)) * (g - r) := mul_nonneg (by positivity) (by linarith)
        have f5 : 0 ≤ m * (c * (b * (p + r - 1) - q * (a + g - 1)) + (b - 1) * (b * (1 - r) - q * (1 - g))) := mul_nonneg hmpos.le M1
        have f4 : m * (e + g) * K < 0 := mul_neg_of_pos_of_neg (by positivity) hK
        linarith
      · push Not at hX1
        obtain ⟨K2, hK2d⟩ : ∃ K2, K2 = u * a - (1 - g) * e := ⟨_, rfl⟩
        have hl1 : 0 < (t - 1) * (m * b * b + K2) := by
          have e0 : m * b * b + K2 = a * b * t - (1 - g) * e := by subst hK2d; subst hu; subst ha; ring
          rw [e0]
          exact mul_pos (by linarith) (k0g2r_aux1 a b t e g hb (by linarith) ha1 he hg he0)
        have hu_g : c * e ≤ u * g := by
          have h1 : a * c * t < (t - 1) * g * (1 - g) := by
            have : m * b * c + (t - 1) * K = a * c * t - (t - 1) * g * (1 - g) := by subst hKd; subst ha; ring
            linarith
          exact k0g2r_aux2 a b c t e g u hb hc hg ht1 ha1 he hu h1 hh
        have hlB : 0 ≤ b * (c * K2 - u * K) := by
          have : c * K2 - u * K = (1 - g) * (u * g - c * e) := by subst hK2d; subst hKd; ring
          rw [this]; exact mul_nonneg hb.le (mul_nonneg hh.le (by linarith))
        have hlr : 0 < c * (g + a) * ((t - 1) * (m * b * b + K2)) + (e * c + b * b * m * (t - 1)) * (-(m * b * c + (t - 1) * K)) := by
          have : 0 < c * (g + a) * ((t - 1) * (m * b * b + K2)) := mul_pos (by positivity) hl1
          have : 0 ≤ (e * c + b * b * m * (t - 1)) * (-(m * b * c + (t - 1) * K)) := mul_nonneg (by positivity) (by linarith)
          linarith
        have key : b * (c * K2 - u * K) * (m - (t - 1) * p - m * q - m * r)
            + (c * (g + a) * ((t - 1) * (m * b * b + K2)) + (e * c + b * b * m * (t - 1)) * (-(m * b * c + (t - 1) * K))) * (g - r)
            + ((t - 1) * (m * b * b + K2)) * (c * (b * (p + r - 1) - q * (a + g - 1)) + (b - 1) * (b * (1 - r) - q * (1 - g)))
            + (-(m * b * c + (t - 1) * K)) * (u * (b * (p + r - 1) - q * (a + g - 1)) - (b - 1) * (b * (1 - r) - q * (1 - g)))
            = -(1 - g) * (c * (g + a) * ((t - 1) * (m * b * b + K2)) + (e * c + b * b * m * (t - 1)) * (-(m * b * c + (t - 1) * K))) := by
          subst hK2d; subst hKd; subst hu; subst he; subst ha; subst hcd; ring
        have f1 := mul_nonneg hlB (by linarith : (0:ℝ) ≤ m - (t - 1) * p - m * q - m * r)
        have f2 := mul_nonneg hlr.le (by linarith : (0:ℝ) ≤ g - r)
        have f3 := mul_nonneg hl1.le M1
        have f4 := mul_nonneg (by linarith : (0:ℝ) ≤ -(m * b * c + (t - 1) * K)) M2
        have f5 : -(1 - g) * (c * (g + a) * ((t - 1) * (m * b * b + K2)) + (e * c + b * b * m * (t - 1)) * (-(m * b * c + (t - 1) * K))) < 0 :=
          mul_neg_of_neg_of_pos (by linarith) hlr
        linarith
  · intro hb1
    by_cases hK : 0 ≤ u * a - (1 - g) * e
    · have : 0 ≤ b * (u * p + e * (r - 1)) := by rw [e2]; nlinarith [mul_nonneg hq.le hK]
      exact nonneg_of_mul_nonneg_right this hb
    · exfalso
      push Not at hK
      obtain ⟨K2, hK2d⟩ : ∃ K2, K2 = u * a - (1 - g) * e := ⟨_, rfl⟩
      rw [← hK2d] at hK
      have hh : 0 < 1 - g := by
        by_contra hn
        push Not at hn
        have h1 : (1 - g) * e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn he0
        have h2 : 0 < u * a := mul_pos hu0 hea
        linarith
      have hl : 0 ≤ m * b * u + (t - 1) * K2 := by
        have : m * b * u + (t - 1) * K2 = (t - 1) * (a * b * t - (1 - g) * e) := by subst hK2d; subst hu; subst ha; ring
        rw [this]
        exact mul_nonneg (by linarith) (k0g2r_aux1 a b t e g hb (by linarith) ha1 he hg he0).le
      have hlr : 0 ≤ m * (b * e + K2) := by
        have : b * e + K2 = e * (b + g - 1) + u * a := by subst hK2d; ring
        rw [this, ← hcd]; exact mul_nonneg hmpos.le (add_nonneg (mul_nonneg he0 hc.le) (mul_pos hu0 hea).le)
      have key : (-K2) * (m - (t - 1) * p - m * q - m * r) + (m * b * u + (t - 1) * K2) * (a - p) + (m * (b * e + K2)) * (g - r)
          + m * (u * (b * (p + r - 1) - q * (a + g - 1)) - (b - 1) * (b * (1 - r) - q * (1 - g))) = m * (e + g) * K2 := by
        subst hK2d; subst hu; subst he; subst ha; ring
      have f1 : 0 ≤ (-K2) * (m - (t - 1) * p - m * q - m * r) := mul_nonneg (by linarith) (by linarith)
      have f2 : 0 ≤ (m * b * u + (t - 1) * K2) * (a - p) := mul_nonneg hl (by linarith)
      have f3 : 0 ≤ (m * (b * e + K2)) * (g - r) := mul_nonneg hlr (by linarith)
      have f5 : 0 ≤ m * (u * (b * (p + r - 1) - q * (a + g - 1)) - (b - 1) * (b * (1 - r) - q * (1 - g))) := mul_nonneg hmpos.le M2
      have f4 : m * (e + g) * K2 < 0 := mul_neg_of_pos_of_neg (by positivity) hK
      linarith


/-- Metric feasibility (M1, M2) in the frame coordinates of `x 1`.  `Dd = -E1 > 0`, `a4 Dd = b p - m b q`. -/
theorem k0g2r_M12 (p q r b g s t A C a4 : ℝ) (hA : 0 < A) (hC : 0 < C) (hb : 0 < b) (hg : 0 < g) (hs1 : 1 < s) (ht1 : 1 < t)
    (htb : 1 ≤ t * b)
    (hDd : 0 < b * (p + r - 1) - q * ((s + t - 1) * b + g - 1))
    (ha4 : a4 * (b * (p + r - 1) - q * ((s + t - 1) * b + g - 1)) = b * p - (s + t - 1) * b * q)
    (h4 : 1 ≤ a4)
    (hM : 1 < a4 → C * g * (1 - 1 / a4) ≤ A * ((s + t - 1) * b))
    (hW : A * ((s + t - 1) * b) ≤ (b + g - 1) * C)
    (hU : (s + t - 1) * (t * b - 1) * A ≤ (t - 1) * g * C) :
    0 < b + g - 1 ∧
    0 ≤ (b + g - 1) * (b * (p + r - 1) - q * ((s + t - 1) * b + g - 1)) + (b - 1) * (b * (1 - r) - q * (1 - g)) ∧
    0 ≤ b * (t - 1) * (b * (p + r - 1) - q * ((s + t - 1) * b + g - 1)) - (b - 1) * (b * (1 - r) - q * (1 - g)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = s + t - 1 := ⟨_, rfl⟩
  rw [← hm] at hDd ha4 hM hW hU ⊢
  have hm0 : 1 < m := by rw [hm]; linarith
  obtain ⟨Dd, hDdd⟩ : ∃ Dd, Dd = b * (p + r - 1) - q * (m * b + g - 1) := ⟨_, rfl⟩
  obtain ⟨U, hUd⟩ : ∃ U, U = b * (1 - r) - q * (1 - g) := ⟨_, rfl⟩
  rw [← hDdd] at hDd ha4 ⊢
  rw [← hUd]
  have hN : b * p - m * b * q = Dd + U := by rw [hDdd, hUd]; ring
  rw [hN] at ha4
  have ha0 : 0 < m * b := by positivity
  have hc : 0 < b + g - 1 := by
    have h1 : 0 < (b + g - 1) * C := lt_of_lt_of_le (mul_pos hA ha0) hW
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg (neg_nonneg.2 hn) hC.le]
  have hfin : ∀ (hU0 : 0 ≤ U) , (U = 0 ∨ (0 < U ∧ C * g * U ≤ A * (m * b) * (Dd + U))) := by
    intro hU0
    rcases hU0.eq_or_lt with h | h
    · exact Or.inl h.symm
    · refine Or.inr ⟨h, ?_⟩
      have ha41 : 1 < a4 := by
        by_contra hn; push Not at hn
        have : a4 = 1 := le_antisymm hn h4
        rw [this] at ha4; linarith
      have hM' := hM ha41
      have hp4 : 0 < a4 := by linarith
      have e1 : 1 - 1 / a4 = (a4 - 1) / a4 := by field_simp
      rw [e1, mul_div_assoc'] at hM'
      rw [div_le_iff₀ hp4] at hM'
      have e2 : (a4 - 1) * Dd = U := by linarith
      have : C * g * (a4 - 1) * Dd ≤ A * (m * b) * a4 * Dd := by
        exact mul_le_mul_of_nonneg_right hM' hDd.le
      have e3 : C * g * (a4 - 1) * Dd = C * g * U := by linear_combination (C * g) * e2
      have e4 : A * (m * b) * a4 * Dd = A * (m * b) * (Dd + U) := by linear_combination (A * (m * b)) * ha4
      linarith
  have hU0 : 0 ≤ U := by
    have : 0 ≤ (a4 - 1) * Dd := mul_nonneg (by linarith) hDd.le
    nlinarith
  refine ⟨hc, ?_, ?_⟩
  · rcases hfin hU0 with h | ⟨h, h2⟩
    · rw [h]; nlinarith [mul_pos hc hDd]
    · have h3 : C * g * U ≤ (b + g - 1) * C * (Dd + U) := by
        have : A * (m * b) * (Dd + U) ≤ (b + g - 1) * C * (Dd + U) := mul_le_mul_of_nonneg_right hW (by linarith)
        linarith
      have h4' : 0 ≤ C * ((b + g - 1) * (Dd + U) - g * U) := by nlinarith
      have h5 := nonneg_of_mul_nonneg_right h4' hC
      nlinarith
  · rcases hfin hU0 with h | ⟨h, h2⟩
    · rw [h]; nlinarith [mul_pos hb (sub_pos.2 ht1), hDd]
    · have he0 : 0 ≤ t * b - 1 := by linarith
      have h3 : C * g * ((t * b - 1) * U) ≤ (t - 1) * g * C * b * (Dd + U) := by
        have h6 : (t * b - 1) * (C * g * U) ≤ (t * b - 1) * (A * (m * b) * (Dd + U)) := mul_le_mul_of_nonneg_left h2 he0
        have h7 : (m * (t * b - 1) * A) * (b * (Dd + U)) ≤ ((t - 1) * g * C) * (b * (Dd + U)) :=
          mul_le_mul_of_nonneg_right hU (by positivity)
        nlinarith
      have h4' : 0 ≤ C * g * ((t - 1) * b * Dd - (b - 1) * U) := by nlinarith
      have h5 := nonneg_of_mul_nonneg_right h4' (mul_pos hC hg)
      nlinarith

end Minimality.T24.K0G2R
open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

set_option maxHeartbeats 800000 in
/-- The linear facts in the frame coordinates `(p, q, r)` of `x 1` (G2). -/
theorem k0g2d_lin2 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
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
  obtain ⟨hal1, hbe, hal, htb⟩ := k0g2_al2 F hkJ hc hRA hdec ht0 hst hDK h4 hs1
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
  obtain ⟨hr1, Y, Z, hrg, hpm, hqb⟩ := Minimality.T24.K0G2R.k0g2r_lin p q r b g s t hbe hg hs1 ht1 hp hq hr htb hmb E1 c2 P3 L
  -- the three facet comparisons
  have f3 : F.f 3 (x 6) < F.f 3 (x 1) := by
    have e := hf 3; have z0 := F.zero 3 0 (by decide); have z3 := F.zero 3 3 (by decide)
    have z4 := F.zero 3 4 (by decide); rw [z0, z3, z4] at e
    have n6 := F.neg 3 6 (by decide)
    nlinarith [mul_pos (sub_pos.2 hr1) (neg_pos.2 n6)]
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



end Minimality.T24.OSpec
open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- `a4 = X0(4)` in the frame coordinates of `x 1`: `a4 * (-E1) = b p - m b q`. -/
theorem k0g2d_a4 {s t : ℝ} (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (p q r b g : ℝ)
    (hspan : x 1 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + r • (x 6 - x 4))
    (hx2 : x 2 - x 4 = ((s + t - 1) * b) • (x 0 - x 4) + b • (x 3 - x 4) + g • (x 6 - x 4))
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (E1 : q * ((s + t - 1) * b + g - 1) + b * (1 - p - r) < 0) :
    oblX0 x 4 * (b * (p + r - 1) - q * ((s + t - 1) * b + g - 1)) = b * p - (s + t - 1) * b * q := by
  obtain ⟨b24, -, -⟩ := k0g2_brackets ht0 hdec p q r b g hspan hx2
  have hD : det24 x ≠ 0 := by
    intro hd; apply hB3.ne'; simp [oblX0, oblX2, hd]
  have hV : vol3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at b24; exact hD b24
  have v4 : x 4 - x 1 = (-p) • (x 0 - x 4) + (-q) • (x 3 - x 4) + (-r) • (x 6 - x 4) := by
    linear_combination (norm := module) (-1 : ℝ) • hspan
  have v2 : x 2 - x 1 = ((s + t - 1) * b - p) • (x 0 - x 4) + (b - q) • (x 3 - x 4) + (g - r) • (x 6 - x 4) := by
    linear_combination (norm := module) hx2 - hspan
  have v6 : x 6 - x 1 = (-p) • (x 0 - x 4) + (-q) • (x 3 - x 4) + (1 - r) • (x 6 - x 4) := by
    linear_combination (norm := module) (-1 : ℝ) • hspan
  have hn : vol3 (x 4 - x 1) (x 2 - x 1) (x 6 - x 1) =
      vol3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) * (-(b * p - (s + t - 1) * b * q)) := by
    rw [k0g2r_g2_vol3_det3, v4, v2, v6, det3_comb, k0g2r_g2_vol3_det3]; ring
  unfold oblX0
  rw [hn, b24]
  have hE : q * ((s + t - 1) * b + g - 1) + b * (1 - p - r) ≠ 0 := E1.ne
  rw [mul_div_mul_left _ _ hV, div_mul_eq_mul_div, div_eq_iff hE]
  ring

theorem k0g2d_psi (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hB2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4) 
    (ht1 : 1 < t) (hs1 : 1 < s)
    (hW : vmA x ≤ wKap7 x * vmC x) (hU : (s + t - 1) * wKap6 x t * vmA x ≤ (t - 1) * vmC x)
    (hM : 1 < oblX0 x 4 → vmC x * vmGa x * (1 - 1 / oblX0 x 4) ≤ vmA x * vmAl x) :
    ∀ p r : ℝ, p = ⟪x 1 - x 4, x 0 - x 4⟫ / vmA x → r = ⟪x 1 - x 4, x 6 - x 4⟫ / vmC x →
      (1 - p) * (vmAl x - p) * (vmBe x + vmGa x - 1) - vmAl x * r * (vmGa x - r) ≤ 0 := by
  intro p0 r0 hp0 hr0
  obtain ⟨p, q, r, ⟨hpd, -, hrd⟩, hspan, -, hp, hq, hr, hr1, hrg, hqb, hpm, hY, hZ, -, -, E1, P3, L⟩ :=
    k0g2d_lin2 F hkJ hc hRA hdec ht0 hst hDK hB1 hB2 hB3 h4 ht1 hs1
  rw [← hpd] at hp0; rw [← hrd] at hr0
  rw [hp0, hr0]
  obtain ⟨hal1, hbe, hal, htb⟩ := k0g2_al2 F hkJ hc hRA hdec ht0 hst hDK h4 hs1
  have hg := vm_gamma_pos F hc hRA hdec
  have hx2 : x 2 - x 4 = vmAl x • (x 0 - x 4) + vmBe x • (x 3 - x 4) + vmGa x • (x 6 - x 4) :=
    vm_span F hc hRA hdec (x 2 - x 4)
  rw [hal] at hx2
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have ha4 := k0g2d_a4 ht0 hdec p q r (vmBe x) (vmGa x) hspan hx2 hB3 E1
  have hW' : vmA x * ((s + t - 1) * vmBe x) ≤ (vmBe x + vmGa x - 1) * vmC x := by
    have := hW; unfold wKap7 at this
    have hal0 : 0 < vmAl x := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hal0, hal] at this
    linarith
  have hU' : (s + t - 1) * (t * vmBe x - 1) * vmA x ≤ (t - 1) * vmGa x * vmC x := by
    have := hU; unfold wKap6 at this
    have e : vmGa x * ((s + t - 1) * ((t * vmBe x - 1) / vmGa x) * vmA x) = (s + t - 1) * (t * vmBe x - 1) * vmA x := by
      field_simp
    have := mul_le_mul_of_nonneg_left this hg.le
    rw [e] at this
    linarith
  have hM' : 1 < oblX0 x 4 → vmC x * vmGa x * (1 - 1 / oblX0 x 4) ≤ vmA x * ((s + t - 1) * vmBe x) := by
    intro h; have := hM h; rw [hal] at this; linarith
  obtain ⟨hc0, M1, M2⟩ := Minimality.T24.K0G2R.k0g2r_M12 p q r (vmBe x) (vmGa x) s t (vmA x) (vmC x) (oblX0 x 4)
    hA hC hbe hg hs1 ht1 htb (by linarith) ha4 h4 hM' hW' hU'
  have hpm' : p < (s + t - 1) * vmBe x := by rw [← hal]; exact hpm
  have hY' : vmGa x * (p - 1) ≤ ((s + t - 1) * vmBe x - 1) * r := by rw [← hal]; exact hY.le
  have hmb : 1 ≤ (s + t - 1) * vmBe x := by rw [← hal]; exact hal1
  obtain ⟨l1, l2⟩ := Minimality.T24.K0G2R.k0g2r_l12 p q r (vmBe x) (vmGa x) s t hbe hg hs1 ht1 hq htb hc0 L hrg hpm' M1 M2
  rw [hal]
  by_cases hb1 : vmBe x ≤ 1
  · exact Minimality.T24.K0G2R.k0g2r_psi_le1 p r (vmBe x) (vmGa x) ((s + t - 1) * vmBe x) hg hmb hb1 hr.le
      (by linarith) hY' (by linarith [l1 hb1])
  · push Not at hb1
    exact Minimality.T24.K0G2R.k0g2r_psi_gt1 p r (vmBe x) (vmGa x) s t hg hs1 ht1 hb1 (by linarith) hY' (l2 hb1)

end Minimality.T24.OSpec
