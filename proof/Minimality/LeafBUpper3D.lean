module

public import MathlibSubset
public import Minimality.LeafBUpper3G

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafB.Upper3D

/-- U = a1 + k1 V, V = a2 + k2 U with a1 + k1 < 1, a2 + k2 < 1 gives U <= a1 + k1 and V <= 1. -/
theorem uv_le_one {U V a1 k1 a2 k2 : ℝ} (ha1 : 0 ≤ a1) (hk1 : 0 ≤ k1) (ha2 : 0 ≤ a2) (hk2 : 0 ≤ k2)
    (h1 : a1 + k1 < 1) (h2 : a2 + k2 < 1) (hU : U = a1 + k1 * V) (hV : V = a2 + k2 * U) :
    U ≤ a1 + k1 ∧ V ≤ 1 := by
  have key : U ≤ 1 ∧ V ≤ 1 := by
    rcases le_total U V with h | h
    · have hk2' : k2 < 1 := by linarith
      have : V < 1 := by nlinarith [mul_le_mul_of_nonneg_left h hk2]
      exact ⟨by linarith, this.le⟩
    · have hk1' : k1 < 1 := by linarith
      have : U < 1 := by nlinarith only [ha1, h1, hU, mul_le_mul_of_nonneg_left h hk1]
      exact ⟨this.le, by linarith⟩
  refine ⟨?_, key.2⟩
  rw [hU]; linarith only [mul_le_mul_of_nonneg_left key.2 hk1]

/-- `d u <= w1 (f - β)` from the Gram data (cap5v, cap4v, uX = i + k v, vY = j + k u). -/
private theorem step18a {u v X Y k i j g e f β d C5 w w1 ba c : ℝ} (hX : 0 < X) (hY : 0 < Y) (hg : 0 < g)
    (hk : 0 ≤ k) (hi : 0 ≤ i) (hj : 0 ≤ j) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hie : i = u * X - v * k) (hje : j = v * Y - u * k)
    (he : 0 < e) (hfb : β ≤ f) (hfe : f - β < e) (hba0 : 0 ≤ ba) (hbac : ba < c) (hc : 0 < c)
    (cap5 : e * ((Y + j) * i + (g + j) * k) ≤ (f - β) * (g * Y - j ^ 2))
    (cap4 : c * ((X + i) * j + (g + i) * k) ≤ ba * (g * X - i ^ 2))
    (a20 : g + i ≤ w * (X + i)) (hgX : w < 1 → g < X)
    (hw1 : 1 ≤ w1) (hww1 : w ≤ w1) (hC5 : C5 = e + f - β) (hC5d : d * (1 + u) ≤ C5) :
    d * u ≤ w1 * (f - β) := by
  have hfb0 : 0 ≤ f - β := by linarith
  -- a1 + k1 <= (f-β)/e
  have s1 : i / g + k / Y ≤ (f - β) / e := by
    rw [div_add_div _ _ hg.ne' hY.ne', div_le_div_iff₀ (mul_pos hg hY) he]
    linarith only [cap5, mul_nonneg he.le (mul_nonneg hj (add_nonneg hi hk)), mul_nonneg hfb0 (sq_nonneg j)]
  have s2 : j / g + k / X ≤ ba / c := by
    rw [div_add_div _ _ hg.ne' hX.ne', div_le_div_iff₀ (mul_pos hg hX) hc]
    linarith only [cap4, mul_nonneg hc.le (mul_nonneg hi (add_nonneg hj hk)), mul_nonneg hba0 (sq_nonneg i)]
  have t1 : (f - β) / e < 1 := by rw [div_lt_one he]; exact hfe
  have t2 : ba / c < 1 := by rw [div_lt_one hc]; exact hbac
  have hUe : u * X / g = i / g + k / Y * (v * Y / g) := by
    field_simp; rw [hie]; ring
  have hVe : v * Y / g = j / g + k / X * (u * X / g) := by
    field_simp; rw [hje]; ring
  have uv := uv_le_one (U := u * X / g) (V := v * Y / g) (div_nonneg hi hg.le) (div_nonneg hk hY.le)
    (div_nonneg hj hg.le) (div_nonneg hk hX.le) (by linarith) (by linarith) hUe hVe
  have hU : u * X / g ≤ (f - β) / e := le_trans uv.1 s1
  have hU' : e * (u * X) ≤ (f - β) * g := by
    rw [div_le_div_iff₀ hg he] at hU; linarith only [hU]
  have hgw : g + u * X ≤ w1 * (X * (1 + u)) := by
    have huXi : i ≤ u * X := by rw [hie]; linarith only [mul_nonneg hv hk]
    by_cases hw : w < 1
    · have := hgX hw
      linarith only [this, mul_nonneg (sub_nonneg.2 hw1) (mul_nonneg hX.le (add_nonneg zero_le_one hu))]
    · have hw' : 1 ≤ w := not_lt.1 hw
      have P1 := mul_nonneg (sub_nonneg.2 hw') (sub_nonneg.2 huXi)
      have P2 := mul_nonneg (sub_nonneg.2 hww1) (mul_nonneg hX.le (add_nonneg zero_le_one hu))
      linarith
  have h3 : X * (e * u) ≤ X * ((f - β) * (w1 * (1 + u) - u)) := by
    have hg' : g ≤ w1 * (X * (1 + u)) - u * X := by linarith
    have := mul_le_mul_of_nonneg_left hg' hfb0
    linarith
  have h4 : e * u ≤ (f - β) * (w1 * (1 + u) - u) := le_of_mul_le_mul_left h3 hX
  have h5 : u * C5 ≤ w1 * (f - β) * (1 + u) := by rw [hC5]; linarith only [h4]
  have h6 : (d * u) * (1 + u) ≤ (w1 * (f - β)) * (1 + u) := by
    have := mul_le_mul_of_nonneg_left hC5d hu
    linarith
  exact le_of_mul_le_mul_right h6 (by linarith)

/-- `θ > h/(p + δ h)` with δ = 1 - p, in cleared form. -/
private theorem step17 {p a b c h m q r n θ : ℝ} (hp : 0 < p) (hp1 : p < 1) (ha0 : 0 ≤ a) (hap : a < p)
    (hh0 : 0 < h) (hh1 : h < 1) (hm : 0 < m) (hr : r ≤ 1)
    (hn : n = p + (m + h)) (hq : q + r - 1 = m + h) (hn1 : h < p * (n - 1))
    (hθ : p * θ = p - p * b - a * (1 - q))
    (hnb : n * b ≤ m * (b + c - (1 - a))) (hpb : p * b < m * a)
    (hαr : (1 - p) * c < (1 - a) * r) :
    h < θ * (p + (1 - p) * h) := by
  obtain ⟨z, hz⟩ : ∃ z, z = (p - a) / p := ⟨_, rfl⟩
  have hpz : p * z = p - a := by rw [hz]; field_simp
  have ha : a = p * (1 - z) := by linarith
  have hz0 : 0 < z := pos_of_mul_pos_right (hpz.symm ▸ sub_pos.2 hap) hp.le
  have hz1 : z ≤ 1 := le_of_mul_le_mul_left (by linarith only [hpz, ha0]) hp
  obtain ⟨L4, hL⟩ : ∃ L4, L4 = m * (1 - z) - b := ⟨_, rfl⟩
  have hb : b = m * (1 - z) - L4 := by linarith
  have hL4 : 0 < L4 := by
    have : 0 < p * L4 := by rw [hL]; linarith only [hpb, congrArg (m * ·) ha]
    exact (pos_iff_pos_of_mul_pos this).1 hp
  have hθ' : θ = 1 - b - (1 - z) * (1 - q) := by
    apply mul_left_cancel₀ hp.ne'
    rw [hθ, ha]; ring
  have hθge : h + (1 - h) * z + L4 ≤ θ := by
    have : 0 ≤ (1 - z) * (q - h - m) := mul_nonneg (by linarith) (by linarith)
    rw [hθ', hb]; linarith only [this]
  have hmc : m + m * h * (1 - z) - (p + h) * L4 ≤ m * c := by
    rw [hn, hb, ha] at hnb; linarith
  have hc1 : (1 - p) * c < (1 - p) + p * z := by
    linarith only [hαr, mul_le_mul_of_nonneg_left hr (by linarith only [hp1, hap] : (0:ℝ) ≤ 1 - a), hpz]
  have hA : m * (1 - p) * h < m * ((p + (1 - p) * h) * z) + (1 - p) * (p + h) * L4 := by
    have := mul_le_mul_of_nonneg_left hmc (by linarith : (0:ℝ) ≤ 1 - p)
    linarith only [this, mul_lt_mul_of_pos_left hc1 hm]
  have hkey : (1 - h) * (1 - p) * (p + h) ≤ (1 - p) * n * (p + (1 - p) * h) := by
    have : (1 - h) * (p + h) ≤ n * (p + (1 - p) * h) := by
      have hn' : 1 < n := by
        exact sub_pos.1 (pos_of_mul_pos_right (hh0.trans hn1) hp.le)
      linarith only [hn1, mul_nonneg (sub_nonneg.2 hp1.le) (mul_nonneg hh0.le (zero_lt_one.trans hn').le),
        mul_nonneg hh0.le (add_nonneg hp.le hh0.le)]
    have := mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ 1 - p)
    linarith
  have hpd : 0 < p + (1 - p) * h := by
    have := mul_pos (sub_pos.2 hp1) hh0
    linarith
  have hB : (1 - p) * n < m := by
    have := mul_le_mul_of_nonneg_left hr hm.le
    linarith
  have hC : (1 - h) * (1 - p) * (p + h) * L4 ≤ m * (p + (1 - p) * h) * L4 := by
    have h1 : (1 - h) * (1 - p) * (p + h) ≤ m * (p + (1 - p) * h) := by
      have := mul_lt_mul_of_pos_right hB hpd
      linarith
    exact mul_le_mul_of_nonneg_right h1 hL4.le
  -- goal * m
  have hgoal : m * h < m * (θ * (p + (1 - p) * h)) := by
    have e1 : (p + (1 - p) * h) * (h + (1 - h) * z + L4) ≤ (p + (1 - p) * h) * θ :=
      mul_le_mul_of_nonneg_left hθge hpd.le
    have e2 := mul_lt_mul_of_pos_left hA (by linarith : (0:ℝ) < 1 - h)
    have e1m := mul_le_mul_of_nonneg_left e1 hm.le
    linarith
  exact lt_of_mul_lt_mul_left hgoal hm.le

/-- bookkeeping identities and the two inequalities (I), (II), giving `p d g0 <= (r-h) ν + (h-l) J`. -/
theorem step18b_pre {x y H0 u v g0 p w K n h q r σ β d f l ν J X Y k i j g μ A1 A5 E D F0 : ℝ}
    (hH0 : 0 < H0) (hp : 0 < p) (hσ : 0 ≤ σ) (hμw : μ ≤ w)
    (hy : y = 1 - x) (hX : X = x ^ 2 + H0) (hY : Y = y ^ 2 + H0) (hk : k = x * y - H0)
    (hi : i = u * X - v * k) (hj : j = v * Y - u * k) (hg : g = g0 + u * i + v * j)
    (hμ : μ = u + v) (hA1 : A1 = 1 + μ) (hA5 : A5 = A1 + σ) (hJ : J = x + i - j)
    (hh : h = n * x - p * J) (hn : n = p + K) (hK : K = p * w) (hq : q = K + 1 - r)
    (hν : ν = J + d * v + σ * x - f) (hβ : d = 1 - β)
    (hE : E = A5 * H0 + x * ν) (hD : D = A5 * H0 - y * ν) (hF : F0 = μ * D + u * ν + β * g0)
    (a20 : p * (g + i) ≤ p * w * (X + i) - l * J)
    (P5 : -p * F0 - (1 - q) * E + r * D ≤ 0) :
    p * d * g0 ≤ (r - h) * ν + (h - l) * J := by
  have I : p * g0 ≤ p * (w - μ) * A1 * H0 + (h - l) * J := by
    subst hy hX hY hk hi hj hg hμ hA1 hJ hh hn hK; linarith only [a20]
  have II : p * (w - μ) * A5 * H0 - p * β * g0 ≤ (r - h) * ν := by
    subst hy hX hY hk hi hj hg hμ hA1 hA5 hJ hh hn hK hq hE hD hF hν; linarith only [P5]
  have hs : 0 ≤ p * (w - μ) * σ * H0 :=
    mul_nonneg (mul_nonneg (mul_nonneg hp.le (sub_nonneg.2 hμw)) hσ) hH0.le
  have hd : p * d * g0 = p * g0 - p * β * g0 := by rw [hβ]; ring
  have h5 : p * (w - μ) * A5 * H0 = p * (w - μ) * A1 * H0 + p * (w - μ) * σ * H0 := by rw [hA5]; ring
  linarith [I, II, hs]

/-- `(h - l) J <= h ν` -/
theorem hl_le {p n h x J v d σ f C5 K μ A1 l ν : ℝ}
    (hn : n = p + K) (hh : h = n * x - p * J) (hJ : J = A1 * x - v) (hA1 : A1 = 1 + μ)
    (hC5 : C5 = d * A1 + σ) (hl : l * C5 = n * f) (hν : ν = J + d * v + σ * x - f)
    (hJ0 : 0 < J) (hv : 0 ≤ v) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hσ : 0 ≤ σ) (hf : 0 ≤ f)
    (hnf : n * f ≤ h * C5) (hhx : h < n * x) (hK1 : K ≤ 1) (hμ : 0 ≤ μ) (hp : 0 < p) (hn1 : 1 ≤ n)
    (hC0 : 0 < C5) (hh0 : 0 < h) :
    (h - l) * J ≤ h * ν := by
  have hx1 : x * A1 = J + v := by rw [hJ]; ring
  have hA : h * A1 = n * v + (K - p * μ) * J := by
    rw [hh]; linear_combination n * hx1 + J * hn - J * p * hA1
  have hq1 : h * C5 - n * J ≤ n * d * v + h * σ := by
    have e1 : h * C5 - n * J = n * d * v + h * σ - J * (n - d * (K - p * μ)) := by
      rw [hC5]; linear_combination d * hA
    have e2 : 0 ≤ J * (n - d * (K - p * μ)) := by
      apply mul_nonneg hJ0.le
      linarith only [hd1, hn1, mul_nonneg hd0 (mul_nonneg hp.le hμ), mul_le_mul_of_nonneg_left hK1 hd0]
    linarith
  have hfx : f < x * C5 := by
    have : n * f < n * (x * C5) := by linarith only [hnf, mul_lt_mul_of_pos_right hhx hC0]
    exact lt_of_mul_lt_mul_left this (by linarith)
  have hdv : 0 ≤ d * v := mul_nonneg hd0 hv
  have key : f * (h * C5 - n * J) ≤ h * C5 * (d * v + σ * x) := by
    have k1 := mul_le_mul_of_nonneg_left hq1 hf
    have k2 := mul_le_mul_of_nonneg_left hnf hdv
    have k3 := mul_le_mul_of_nonneg_left hfx.le (mul_nonneg hh0.le hσ)
    linarith only [k1, k2, k3]
  have hfin : 0 ≤ C5 * (h * ν - (h - l) * J) := by
    have : C5 * (h * ν - (h - l) * J) = h * C5 * (d * v + σ * x) - f * (h * C5 - n * J) := by
      rw [hν]; linear_combination J * hl
    linarith
  have := (mul_nonneg_iff_of_pos_left hC0).1 hfin
  linarith

/-- T1 = n - h w1 > 1 -/
theorem T1_gt {p h n w1 : ℝ} (hp : 0 < p) (hh : 0 ≤ h) (hpw : p * w1 ≤ 1)
    (hn1 : h < p * (n - 1)) : 1 < n - h * w1 := by
  have h1 : p * (h * w1) ≤ h := by nlinarith [mul_le_mul_of_nonneg_left hpw hh]
  have : p * (h * w1) < p * (n - 1) := by linarith
  have := lt_of_mul_lt_mul_left this hp.le
  linarith

/-- Min-max of the two affine bounds. -/
private theorem minmax {y β T1 h p r w1 : ℝ} (hp : 0 < p) (hp1 : p < 1) (hh : 0 < h) (hh1 : h < 1)
    (hT1 : 1 < T1) (hβ : 0 ≤ β) (hr0 : 0 < r) (hr1 : r ≤ 1) (hpw : 1 < p * (1 + w1))
    (F1 : T1 * y ≤ p * h * (1 - (1 + w1) * β) + β * r * T1)
    (F2 : T1 * y < h * (1 - (1 + w1) * β)) :
    y * (p + (1 - p) * h) < p * h := by
  have hpd : 0 < p + (1 - p) * h := by have := mul_pos (sub_pos.2 hp1) hh; linarith
  have hpd1 : p + (1 - p) * h < 1 := by have := mul_pos (sub_pos.2 hp1) (sub_pos.2 hh1); linarith
  have hph : 0 < p * h := mul_pos hp hh
  by_cases hA : p * h * (1 + w1) ≤ r * T1
  · -- combine
    have a2 : 0 ≤ r * T1 - p * h * (1 + w1) := by linarith
    have a1 : 0 < h * (1 + w1) := by
      have : 0 < 1 + w1 := pos_of_mul_pos_right (zero_lt_one.trans hpw) hp.le
      positivity
    have c1 := mul_le_mul_of_nonneg_left F1 a1.le
    have c2 := mul_le_mul_of_nonneg_left F2.le a2
    have hcomb : T1 * y * (h * (1 + w1) + (r * T1 - p * h * (1 + w1))) ≤ h * (r * T1) := by
      linarith only [c1, c2]
    set D2 : ℝ := (1 - p) * h * (1 + w1) + r * T1 with hD2
    have hD2p : 0 < D2 := by
      have : 0 < 1 + w1 := pos_of_mul_pos_right (zero_lt_one.trans hpw) hp.le
      have := mul_pos (mul_pos (sub_pos.2 hp1) hh) this
      have := mul_pos hr0 (by linarith : (0:ℝ) < T1)
      linarith
    have hy1 : y * D2 ≤ r * h := by
      have : T1 * (y * D2) ≤ T1 * (r * h) := by
        have e : T1 * y * (h * (1 + w1) + (r * T1 - p * h * (1 + w1))) = T1 * (y * D2) := by
          rw [hD2]; ring
        linarith only [e, hcomb]
      exact le_of_mul_le_mul_left this (by linarith)
    have hcr : r * (p + (1 - p) * h) < p * D2 := by
      have e1 : p * D2 = p * (1 - p) * h * (1 + w1) + p * r * T1 := by rw [hD2]; ring
      have : r * (1 - p) * h < p * (1 - p) * h * (1 + w1) := by
        have : r < p * (1 + w1) := by linarith
        have := mul_lt_mul_of_pos_right this (mul_pos (sub_pos.2 hp1) hh)
        linarith only [this]
      linarith only [e1, this, mul_le_mul_of_nonneg_left hT1.le (mul_nonneg hp.le hr0.le)]
    have : (y * (p + (1 - p) * h)) * D2 < p * h * D2 := by
      have := mul_le_mul_of_nonneg_right hy1 hpd.le
      linarith only [this, mul_lt_mul_of_pos_left hcr hh]
    exact lt_of_mul_lt_mul_right this hD2p.le
  · push Not at hA
    have hy : T1 * y ≤ p * h := by linarith only [F1, mul_nonneg hβ (sub_nonneg.2 hA.le)]
    by_cases hy0 : y ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hy0 hpd.le).trans_lt hph
    · push Not at hy0
      linarith only [hy, mul_lt_mul_of_pos_left (by linarith : p + (1 - p) * h < T1) hy0]

/-- The two affine bounds F1, F2 (cleared by T1). -/
theorem affine_bounds {p h n w1 T1 f σ d β v u r lam y : ℝ} (hp : 0 < p) (hp1 : p < 1) (hh : 0 < h) (hhp : h < p)
    (hT1d : T1 = n - h * w1) (hT1 : 1 < T1) (hd : d = 1 - β) (hv : 0 ≤ v)
    (hσ : 0 ≤ σ) (hd0 : 0 ≤ d)
    (hnf : n * f ≤ h * (d * (1 + u + v) + σ)) (h18a : d * u ≤ w1 * (f - β))
    (h11 : β * r < (1 - p) * f) (hlam : lam * (p * T1) = h)
    (hy : y = p * (f - σ - lam * d * v) + β * r) :
    T1 * y ≤ p * h * (1 - (1 + w1) * β) + β * r * T1 ∧ T1 * y < h * (1 - (1 + w1) * β) := by
  have hT0 : 0 < T1 := by linarith
  have hdv : 0 ≤ d * v := mul_nonneg hd0 hv
  have hTf : T1 * f ≤ h * (1 - (1 + w1) * β + d * v + σ) := by
    have := mul_le_mul_of_nonneg_left h18a hh.le
    rw [hT1d]; rw [hd] at hnf this ⊢; linarith only [hnf, this]
  have hTy : T1 * y = p * (T1 * f) - p * T1 * σ - h * (d * v) + β * r * T1 := by
    rw [hy]; linear_combination (-(d * v)) * hlam
  constructor
  · have e1 := mul_le_mul_of_nonneg_left hTf hp.le
    have t1 := mul_nonneg (mul_nonneg hh.le hdv) (sub_nonneg.2 hp1.le)
    have t2 := mul_nonneg (mul_nonneg hp.le hσ) (sub_nonneg.2 (by linarith : h ≤ T1))
    rw [hTy]; linarith only [e1, t1, t2]
  · have e0 : y < f - p * σ - p * lam * d * v := by rw [hy]; linarith only [h11]
    have e1 := mul_lt_mul_of_pos_left e0 hT0
    have t3 := mul_nonneg hσ (sub_nonneg.2 (by nlinarith only [hp, hhp, hT1] : h ≤ p * T1))
    have hh2 : T1 * (p * lam * d * v) = h * (d * v) := by linear_combination (d * v) * hlam
    linarith only [hTf, e1, t3, hh2]

/-- Endgame: `R5 + d β g0 / ν < θ` for `d <= 1`. -/
private theorem endgame {p h n K w1 T1 f σ d β v u r g0 ν θ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hh : 0 < h) (hhp2 : h < p ^ 2)
    (hn : n = p + K) (hKw : K ≤ p * w1) (hpw1 : p * w1 ≤ 1) (hn1 : h < p * (n - 1))
    (hT1d : T1 = n - h * w1) (hd : d = 1 - β) (hβ : 0 ≤ β) (hd0 : 0 ≤ d) (hv : 0 ≤ v)
    (hσ : 0 ≤ σ) (hr0 : 0 < r) (hr1 : r ≤ 1) (hν : 0 < ν)
    (hnf : n * f ≤ h * (d * (1 + u + v) + σ)) (h18a : d * u ≤ w1 * (f - β))
    (h18b : p * d * g0 ≤ r * ν) (h11 : β * r < (1 - p) * f)
    (h17 : h < θ * (p + (1 - p) * h)) :
    f - d * v - σ + d * β * g0 / ν < θ := by
  have hhp : h < p := by linarith only [hhp2, mul_pos hp (sub_pos.2 hp1)]
  have hh1 : h < 1 := by linarith
  have hn0 : 1 < n := by
    by_contra hcon
    have : p * (n - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith)
    linarith
  have hT1 : 1 < T1 := by rw [hT1d]; exact T1_gt hp hh.le hpw1 hn1
  have hpw : 1 < p * (1 + w1) := by linarith
  have hT0 : 0 < T1 := by linarith
  obtain ⟨lam, hlam⟩ : ∃ lam, lam * (p * T1) = h := ⟨h / (p * T1), by field_simp⟩
  obtain ⟨y, hy⟩ : ∃ y, y = p * (f - σ - lam * d * v) + β * r := ⟨_, rfl⟩
  obtain ⟨F1, F2⟩ := affine_bounds hp hp1 hh hhp hT1d hT1 hd hv hσ hd0 hnf h18a h11 hlam hy
  have hm := minmax hp hp1 hh hh1 hT1 hβ hr0 hr1 hpw F1 F2
  have hlam1 : lam ≤ 1 := by
    have : lam * (p * T1) ≤ 1 * (p * T1) := by
      rw [hlam]; have := mul_lt_mul_of_pos_left hT1 hp; linarith
    exact le_of_mul_le_mul_right this (mul_pos hp hT0)
  obtain ⟨q, hq⟩ : ∃ q, q = d * β * g0 / ν := ⟨_, rfl⟩
  have hqν : q * ν = d * β * g0 := by rw [hq]; field_simp
  have hpq : p * q ≤ β * r := by
    have : (p * q) * ν ≤ (β * r) * ν := by
      have := mul_le_mul_of_nonneg_left h18b hβ
      have e : (p * q) * ν = p * (d * β * g0) := by rw [← hqν]; ring
      linarith
    exact le_of_mul_le_mul_right this hν
  have hdv : 0 ≤ d * v := mul_nonneg hd0 hv
  have hR : f - d * v - σ ≤ f - σ - lam * d * v := by have := mul_nonneg (sub_nonneg.2 hlam1) hdv; linarith
  have hpd : 0 < p + (1 - p) * h := by have := mul_pos (sub_pos.2 hp1) hh; linarith
  have hy2 : y < p * θ := by
    have h1 : p * h < p * (θ * (p + (1 - p) * h)) := mul_lt_mul_of_pos_left h17 hp
    have : y * (p + (1 - p) * h) < (p * θ) * (p + (1 - p) * h) := by linarith
    exact lt_of_mul_lt_mul_right this hpd.le
  rw [← hq]
  have : p * (f - d * v - σ + q) < p * θ := by
    have := mul_le_mul_of_nonneg_left hR hp.le
    linarith
  exact lt_of_mul_lt_mul_left this hp.le


/-! ### General metric: scaling to `|B-C|^2 = 1` -/

/-- `p d g0 <= r ν` for an unnormalized Gram data, via `step18b_pre` and `hl_le` at the scaled data. -/
theorem h18b_S {X Y k i j g u v g0 e f d p w r h l σ ν E D F0 q n K C5 J : ℝ}
    (hH0 : 0 < X * Y - k ^ 2) (hS : 0 < X + Y + 2 * k)
    (hi : i = u * X - v * k) (hj : j = v * Y - u * k) (hg : g = g0 + u * i + v * j)
    (hv0 : 0 ≤ v) (hσdef : σ = e + f - 1 - d * (u + v)) (hσ : 0 ≤ σ) (hp : 0 < p)
    (hμ0 : 0 ≤ u + v) (hμw : u + v ≤ w)
    (hJdef : J = X + i - j + k) (hJ : 0 < J)
    (hn : n = p + K) (hK : K = p * w) (hq : q = K + 1 - r)
    (hh : h * (X + Y + 2 * k) = n * (X + k) - p * J)
    (hν : ν = E - D) (hE : E = e * X + (1 - d) * i - f * k) (hD : D = f * Y + (1 - d) * j - e * k)
    (hF : F0 = (1 - d) * g + e * i + f * j)
    (a20 : p * (g + i) ≤ p * w * (X + i) - l * J)
    (P5 : -p * F0 + (q - 1) * E + r * D ≤ 0)
    (hC5 : C5 = d * (1 + (u + v)) + σ) (hl : l * C5 = n * f)
    (hnf : n * f ≤ h * C5) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hf : 0 ≤ f) (hK1 : K ≤ 1) (hn1 : 1 ≤ n)
    (hC0 : 0 < C5) (hh0 : 0 < h) :
    p * d * g0 ≤ r * ν := by
  obtain ⟨S, hSd⟩ : ∃ S, S = X + Y + 2 * k := ⟨_, rfl⟩
  rw [← hSd] at hS hh
  have hSn : S ≠ 0 := hS.ne'
  have hJ' : J / S = (X + k) / S + i / S - j / S := by rw [hJdef]; ring
  have hhx : h = n * ((X + k) / S) - p * (J / S) := by
    field_simp; linarith only [hh]
  have hy : 1 - (X + k) / S = (Y + k) / S := by field_simp; rw [hSd]; ring
  have hXe : X / S = ((X + k) / S) ^ 2 + (X * Y - k ^ 2) / S ^ 2 := by
    field_simp; rw [hSd]; ring
  have hYe : Y / S = (1 - (X + k) / S) ^ 2 + (X * Y - k ^ 2) / S ^ 2 := by
    field_simp; rw [hSd]; ring
  have hke : k / S = (X + k) / S * (1 - (X + k) / S) - (X * Y - k ^ 2) / S ^ 2 := by
    field_simp; rw [hSd]; ring
  have hH0' : 0 < (X * Y - k ^ 2) / S ^ 2 := by positivity
  have hie : i / S = u * (X / S) - v * (k / S) := by rw [hi]; ring
  have hje : j / S = v * (Y / S) - u * (k / S) := by rw [hj]; ring
  have hge : g / S = g0 / S + u * (i / S) + v * (j / S) := by rw [hg]; ring
  have hνe : ν / S = J / S + d * v + σ * ((X + k) / S) - f := by
    rw [hν, hE, hD, hσdef, hJdef, hi, hj]; field_simp; rw [hSd]; ring
  have hEe : E / S = (1 + (u + v) + σ) * ((X * Y - k ^ 2) / S ^ 2) + (X + k) / S * (ν / S) := by
    rw [hν, hE, hD, hσdef, hi, hj]; field_simp; rw [hSd]; ring
  have hDe : D / S = (1 + (u + v) + σ) * ((X * Y - k ^ 2) / S ^ 2) - (1 - (X + k) / S) * (ν / S) := by
    rw [hν, hE, hD, hσdef, hi, hj]; field_simp; rw [hSd]; ring
  have hFe : F0 / S = (u + v) * (D / S) + u * (ν / S) + (1 - d) * (g0 / S) := by
    rw [hF, hg, hD, hν, hE, hD, hi, hj]; field_simp; ring
  have a20' : p * (g / S + i / S) ≤ p * w * (X / S + i / S) - l * (J / S) := by
    rw [← sub_nonneg] at a20 ⊢
    have e : p * w * (X / S + i / S) - l * (J / S) - p * (g / S + i / S) =
        (p * w * (X + i) - l * J - p * (g + i)) / S := by field_simp
    rw [e]; exact div_nonneg a20 hS.le
  have P5' : -p * (F0 / S) - (1 - q) * (E / S) + r * (D / S) ≤ 0 := by
    have e : (-p * F0 + (q - 1) * E + r * D) / S = -p * (F0 / S) - (1 - q) * (E / S) + r * (D / S) := by
      field_simp; ring
    rw [← e]; exact div_nonpos_of_nonpos_of_nonneg P5 hS.le
  have hJe : J / S = (1 + (u + v)) * ((X + k) / S) - v := by
    rw [hJdef, hi, hj]; field_simp; rw [hSd]; ring
  have step := step18b_pre (x := (X + k) / S) (y := 1 - (X + k) / S) (H0 := (X * Y - k ^ 2) / S ^ 2)
    (u := u) (v := v) (g0 := g0 / S) (p := p) (w := w) (K := K) (n := n) (h := h) (q := q) (r := r)
    (σ := σ) (β := 1 - d) (d := d) (f := f) (l := l) (ν := ν / S) (J := J / S) (X := X / S) (Y := Y / S)
    (k := k / S) (i := i / S) (j := j / S) (g := g / S) (μ := u + v) (A1 := 1 + (u + v))
    (A5 := 1 + (u + v) + σ) (E := E / S) (D := D / S) (F0 := F0 / S)
    hH0' hp hσ hμw rfl hXe hYe hke hie hje hge rfl rfl rfl hJ' hhx hn hK hq hνe (by ring) hEe hDe hFe
    a20' P5'
  have hJS : 0 < J / S := by positivity
  have hxx : h < n * ((X + k) / S) := by
    have := mul_pos hp hJS
    linarith only [hhx, this]
  have hle := hl_le (p := p) (n := n) (h := h) (x := (X + k) / S) (J := J / S) (v := v) (d := d) (σ := σ)
    (f := f) (C5 := C5) (K := K) (μ := u + v) (A1 := 1 + (u + v)) (l := l) (ν := ν / S)
    hn hhx hJe rfl hC5 hl hνe hJS hv0 hd0 hd1 hσ hf hnf hxx hK1 hμ0 hp hn1 hC0 hh0
  have hfin : p * d * (g0 / S) ≤ r * (ν / S) := by linarith only [step, hle]
  have := mul_le_mul_of_nonneg_left hfin hS.le
  have e1 : S * (p * d * (g0 / S)) = p * d * g0 := by field_simp
  have e2 : S * (r * (ν / S)) = r * ν := by field_simp
  linarith only [this, e1, e2]

/-! ### pure scalar form for `d <= 1` -/

/-- shape facts for `d <= 1` (`W = αf - βc > 0`). -/
theorem shape_le1 {p K m h a b c d f r s t : ℝ} (hp : 0 < p) (hp1 : p < 1) (hm : 0 < m) (hh0 : 0 < h)
    (hs : 0 < s) (ht : 0 < t) (hα : 1 - a ≤ b) (hα0 : 0 < 1 - a) (hr1 : r ≤ 1)
    (hnb' : (p + K) * b ≤ m * (b + c - (1 - a))) (hmhK : m + h = K)
    (hW : 0 < (1 - a) * f - (1 - d) * c)
    (hqp : p = 1 + s * (a - 1) + t * (d - 1)) (hqr : r = s * c + t * f) :
    (1 - p) * c < (1 - a) * r ∧ (1 - d) * r < (1 - p) * f ∧ (1 - p) * (p + K) < m * r ∧
      h < p * ((p + K) - 1) := by
  have hnm : 0 < p + K - m := by linarith
  have hc : (p + K) * (1 - a) ≤ m * c := by
    linarith only [hnb', mul_le_mul_of_nonneg_left hα hnm.le]
  have e1 : (1 - a) * r - (1 - p) * c = t * ((1 - a) * f - (1 - d) * c) := by
    linear_combination (1 - a) * hqr + c * hqp
  have e2 : (1 - p) * f - (1 - d) * r = s * ((1 - a) * f - (1 - d) * c) := by
    linear_combination (-(1 - d)) * hqr + (-f) * hqp
  have hαr : (1 - p) * c < (1 - a) * r := by linarith [mul_pos ht hW]
  have h11 : (1 - d) * r < (1 - p) * f := by linarith [mul_pos hs hW]
  have hδ : (1 - p) * (p + K) < m * r := by
    have h1 : (1 - a) * ((1 - p) * (p + K)) < (1 - a) * (m * r) := by
      linarith only [mul_le_mul_of_nonneg_left hc (sub_pos.2 hp1).le, mul_lt_mul_of_pos_left hαr hm]
    exact lt_of_mul_lt_mul_left h1 hα0.le
  refine ⟨hαr, h11, hδ, ?_⟩
  linarith only [hmhK, hδ, mul_le_mul_of_nonneg_left hr1 hm.le]

/-- `f < e` and `(p+m) f <= h e` from the foot row (`β >= 0`). -/
theorem mf_le1 {p K m h d e f : ℝ} (hm : 0 < m) (hh0 : 0 < h) (hf : 0 < f) (hd1 : d ≤ 1)
    (hmhK : m + h = K) (hhp : h < p) (hnf : (p + K) * f ≤ h * (e + f - (1 - d))) :
    (p + m) * f ≤ h * e ∧ f < e := by
  have hKf : K * f = m * f + h * f := by rw [← hmhK]; ring
  have hβ : 0 ≤ 1 - d := by linarith
  have h1 : (p + m) * f ≤ h * e := by linarith only [hnf, hKf, mul_nonneg hh0.le hβ]
  refine ⟨h1, ?_⟩
  by_contra hneg; push Not at hneg
  linarith only [h1, mul_le_mul_of_nonneg_left hneg hh0.le, mul_pos hm hf, mul_pos (sub_pos.2 hhp) hf]

/-- The bound from the cleared row `h4a`. -/
theorem a20_le1 {g X i j k w f C5 : ℝ} (hX : 0 < X) (hi : 0 ≤ i) (hf : 0 < f) (hw : 0 < w)
    (hJ : 0 < X + i - j + k) (hC5p : 0 < C5)
    (h4a : (1 + w) * f * (X + i - j + k) + C5 * (g + i) ≤ C5 * w * (X + i)) :
    g + i ≤ w * (X + i) ∧ (w < 1 → g < X) := by
  have hC5J : 0 ≤ (1 + w) * f * (X + i - j + k) := by positivity
  have h1 : C5 * (g + i) ≤ C5 * (w * (X + i)) := by linarith
  have h2 := le_of_mul_le_mul_left h1 hC5p
  refine ⟨h2, fun hw1 => ?_⟩
  linarith only [h2, mul_nonneg hi (sub_nonneg.2 hw1.le), mul_pos hX (sub_pos.2 hw1)]

/-- The same bound in the `l` form. -/
theorem a20l_le1 {p K w g i X j k f C5 l : ℝ} (hp : 0 < p) (hnK : p * (1 + w) = p + K) (hC5p : 0 < C5)
    (hl : l * C5 = (p + K) * f)
    (h4a : (1 + w) * f * (X + i - j + k) + C5 * (g + i) ≤ C5 * w * (X + i)) :
    p * (g + i) ≤ p * w * (X + i) - l * (X + i - j + k) := by
  have e1' : C5 * (l * (X + i - j + k)) = (p + K) * f * (X + i - j + k) := by
    calc C5 * (l * (X + i - j + k)) = (l * C5) * (X + i - j + k) := by ring
      _ = _ := by rw [hl]
  have e2' : (p + K) * f * (X + i - j + k) = p * (1 + w) * f * (X + i - j + k) := by rw [hnK]
  have h1 : C5 * (p * (g + i)) ≤ C5 * (p * w * (X + i) - l * (X + i - j + k)) := by
    linarith only [e1', e2', mul_le_mul_of_nonneg_left h4a hp.le]
  exact le_of_mul_le_mul_left h1 hC5p

set_option maxHeartbeats 1600000 in
/-- **the pure scalar form of `Upper3` for `d <= 1`**. -/
theorem upper3_pure_le1 {g X Y i j k p q r a b c d e f s t w μ h m E D F0 : ℝ}
    (hE : E = e * X + (1 - d) * i - f * k) (hD : D = f * Y + (1 - d) * j - e * k)
    (hF : F0 = (1 - d) * g + e * i + f * j)
    (hg : 0 < g) (hX : 0 < X) (hY : 0 < Y) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hXY : k ^ 2 < X * Y) (hgX : i ^ 2 < g * X) (hgY : j ^ 2 < g * Y)
    (hdet : Y * i ^ 2 + 2 * k * i * j + X * j ^ 2 < g * (X * Y - k ^ 2))
    (ha0 : 0 < a) (hap : a < p) (hp1 : p < 1) (hb : 0 < b) (he : 0 < e) (hf : 0 < f)
    (hfr : f < r) (hrc : r ≤ c) (hs : 0 < s) (ht : 0 < t)
    (hqp : p = 1 + s * (a - 1) + t * (d - 1)) (hqr : r = s * c + t * f)
    (hr1 : r ≤ 1) (hq1 : q ≤ 1) (hd1 : d ≤ 1) (hpd : p < d)
    (hW : 0 < (1 - a) * f - (1 - d) * c)
    (hμ : μ * (X * Y - k ^ 2) = (Y + k) * i + (X + k) * j) (hwμ : μ < w) (hw : 0 < w)
    (cap5 : 1 + d * μ ≤ e + f)
    (c1b : c * ((X + i) * j + (g + i) * k) ≤ (b - (1 - a)) * (g * X - i ^ 2))
    (c1f : e * ((Y + j) * i + (g + j) * k) ≤ (f - (1 - d)) * (g * Y - j ^ 2))
    (h4a : (1 + w) * f * (X + i - j + k) + (e + f - (1 - d)) * (g + i) ≤
      (e + f - (1 - d)) * w * (X + i))
    (hJ : 0 < X + i - j + k) (hν : 0 < E - D) (hE0 : 0 < E)
    (hh : h * (X + Y + 2 * k) = p * (1 + w) * (X + k) - p * (X + i - j + k))
    (hnf : p * (1 + w) * f ≤ h * (e + f - (1 - d)))
    (hnb : p * (1 + w) * b ≤ m * (b + c - (1 - a)))
    (hm : 0 < m) (hh0 : 0 < h) (hh1 : h < 1) (hmh : m + h = q + r - 1) (hpb : p * b < m * a)
    (hG4 : 0 < 1 + a * w - b - c) (hP5 : -p * F0 + (q - 1) * E + r * D ≤ 0)
    (hwK : p * w = q + r - 1) (hN2 : 0 < -(d - 1) * F0 + e * E + f * D) :
    0 < -(d - a) * F0 + (e - b) * E + (f - c) * D ∧ 0 < -d * F0 + e * E + (f - 1) * D ∧
      0 < -d * F0 + e * E + f * D := by
  have hp : 0 < p := ha0.trans hap
  have hβ : 0 ≤ 1 - d := by linarith
  have hd0 : 0 < d := hp.trans hpd
  obtain ⟨u, v, hu, hv, hu0, hv0, huv⟩ := Upper3S.exists_uv hX hY hi hj hk hXY hμ
  obtain ⟨K, hK⟩ : ∃ K, K = q + r - 1 := ⟨_, rfl⟩
  have hK0 : 0 < K := by linarith
  have hK1 : K ≤ 1 := by linarith
  have hnK : p * (1 + w) = p + K := by linear_combination hwK - hK
  have hn0 : 0 < p + K := by linarith
  rw [hnK] at hh hnf hnb
  have hmhK : m + h = K := by linarith only [hmh, hK]
  have hKmh : K = m + h := hmhK.symm
  have hH0 : 0 < X * Y - k ^ 2 := by linarith
  have hu' : u * (X * Y - k ^ 2) = Y * i + k * j := by linear_combination Y * hu + k * hv
  have hv' : v * (X * Y - k ^ 2) = X * j + k * i := by linear_combination X * hv + k * hu
  obtain ⟨g0, hg0⟩ : ∃ g0, g0 = g - u * i - v * j := ⟨_, rfl⟩
  have hg0p : 0 < g0 := by
    have : g0 * (X * Y - k ^ 2) = g * (X * Y - k ^ 2) - (Y * i ^ 2 + 2 * k * i * j + X * j ^ 2) := by
      rw [hg0]; linear_combination (-i) * hu' + (-j) * hv'
    exact (pos_iff_pos_of_mul_pos (by rw [this]; linarith only [hdet])).2 hH0
  have hYj : 0 < Y + j := by linarith only [hY, hj]
  have hα : 1 - a ≤ b := Upper3S.alpha_b (by linarith only [hf, hfr, hrc]) hg hi hj hk hX hgX c1b
  have hα0 : 0 < 1 - a := by linarith only [hap, hp1]
  have hnb' : (p + K) * b ≤ m * (b + c - (1 - a)) := hnb
  obtain ⟨hαr, h11, hδ, hn1⟩ := shape_le1 hp hp1 hm hh0 hs ht hα hα0 hr1 hnb' hmhK hW hqp hqr
  have hhp2 : h < p ^ 2 := by linarith only [hn1, mul_nonneg hp.le (sub_nonneg.2 hK1)]
  have hhp : h < p := by linarith only [hhp2, mul_pos hp (sub_pos.2 hp1)]
  have hnn1 : 1 < p + K := by
    by_contra hneg; push Not at hneg
    have : p * (p + K - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith only [hneg])
    linarith only [hh0, hn1, this]
  obtain ⟨hmf', hfe'⟩ := mf_le1 hm hh0 hf hd1 hmhK hhp hnf
  have hmf : m * f < h * e := by linarith only [hmf', mul_pos hp hf]
  have hc0 : 0 < c := by linarith only [hf, hfr, hrc]
  have hbm : b < m := by
    have : p * b < p * m := by have := mul_lt_mul_of_pos_left hap hm; linarith only [hpb, this]
    exact lt_of_mul_lt_mul_left this hp.le
  have hμ0 : 0 ≤ μ := by rw [← huv]; linarith only [hu0, hv0]
  have hQ : 1 ≤ e + f := by have := mul_nonneg hd0.le hμ0; linarith only [cap5, this]
  have hKe : m < K * e := by
    have h1 : K * e = m * e + h * e := by rw [← hmhK]; ring
    have h2 := mul_le_mul_of_nonneg_left hQ hm.le
    linarith only [hmf, h1, h2]
  have heb : b < e := by
    have := mul_le_mul_of_nonneg_right hK1 he.le
    linarith only [hbm, hKe, this]
  have cap := Upper3S.lem_cap hD hF c1f
  have hF0 : F0 = (u + v) * D + u * (E - D) + (1 - d) * g0 := by
    rw [hF, hE, hD, hg0]; linear_combination (-e) * hu + (-f) * hv
  by_cases hD0 : D ≤ 0
  · have hF0le : F0 ≤ 0 := by
      by_contra hneg; push Not at hneg
      have := mul_pos hYj hneg
      have := mul_nonneg (by linarith only [hg, hj] : (0:ℝ) ≤ g + j) (neg_nonneg.2 hD0)
      linarith
    refine ⟨?_, ?_, ?_⟩
    · have t1 := mul_nonneg (sub_nonneg.2 (show a ≤ d by linarith only [hap, hpd])) (neg_nonneg.2 hF0le)
      have t2 := mul_pos (sub_pos.2 heb) hE0
      have t3 := mul_nonneg (sub_nonneg.2 (hfr.le.trans hrc)) (neg_nonneg.2 hD0)
      linarith only [t1, t2, t3]
    · linarith only [hN2, hF0le, hD0]
    · linarith only [hN2, hF0le]
  · push Not at hD0
    have hS : 0 < X + Y + 2 * k := by linarith only [hX, hY, hk]
    obtain ⟨σ, hσdef⟩ : ∃ σ, σ = e + f - 1 - d * (u + v) := ⟨_, rfl⟩
    have hσ : 0 ≤ σ := by rw [hσdef, huv]; linarith only [cap5]
    obtain ⟨R5, hR5def⟩ : ∃ R5, R5 = f - d * v - σ := ⟨_, rfl⟩
    obtain ⟨θ, hθ⟩ : ∃ θ, p * θ = p * (1 - b) - a * (1 - q) := ⟨(p * (1 - b) - a * (1 - q)) / p, by field_simp⟩
    obtain ⟨C5, hC5def⟩ : ∃ C5, C5 = e + f - (1 - d) := ⟨_, rfl⟩
    have hC5A : C5 = d * (1 + (u + v)) + σ := by rw [hC5def, hσdef]; ring
    have hC5p : 0 < C5 := by rw [hC5def]; linarith only [hQ, hd0]
    have hnf' : (p + K) * f ≤ h * C5 := by rw [hC5def]; exact hnf
    have hμK : p * μ < K := by have := mul_lt_mul_of_pos_left hwμ hp; linarith only [hwK, hK, this]
    have h17 := Upper3D.step17 (n := p + K) (q := q) (r := r) (θ := θ) hp hp1 ha0.le hap hh0 hh1 hm hr1
      (by linarith only [hmh, hK]) (by linarith only [hmh]) hn1 (by linarith only [hθ]) hnb' hpb hαr
    obtain ⟨w1, hw1, hww1, hpw1⟩ : ∃ w1, 1 ≤ w1 ∧ w ≤ w1 ∧ p * w1 ≤ 1 := by
      refine ⟨max 1 w, le_max_left _ _, le_max_right _ _, ?_⟩
      have hpwK : p * w = K := by linarith only [hwK, hK]
      rcases le_total 1 w with h1 | h1
      · rw [max_eq_right h1]; linarith only [hr1, hq1, hwK]
      · rw [max_eq_left h1]; linarith only [hp1]
    have hfb : 1 - d ≤ f := by
      by_contra hneg; push Not at hneg
      have h1 := mul_pos (sub_pos.2 hneg) (sub_pos.2 hgY)
      have h0 : 0 ≤ e * ((Y + j) * i + (g + j) * k) := by positivity
      linarith only [c1f, h1, h0]
    have hbac : b - (1 - a) < c := by
      have : m ≤ K := by linarith only [hh0, hmh, hK]
      have : K ≤ r := by linarith only [hq1, hK]
      linarith only [hap, hp1, hrc, hq1, hh0, hmh, hbm]
    obtain ⟨ha20, hgXw⟩ := a20_le1 (j := j) (k := k) (f := f) hX hi hf hw hJ hC5p (by rw [hC5def]; exact h4a)
    have h18a := Upper3D.step18a (u := u) (v := v) (X := X) (Y := Y) (k := k) (i := i) (j := j) (g := g)
      (e := e) (f := f) (β := 1 - d) (d := d) (C5 := C5) (w := w) (w1 := w1) (ba := b - (1 - a)) (c := c)
      hX hY hg hk hi hj hu0 hv0 hu.symm hv.symm he hfb (by linarith only [hd1, hfe']) (by linarith only [hα]) hbac hc0 c1f c1b ha20 hgXw
      hw1 hww1 hC5def (by rw [hC5A]; linarith only [hσ, mul_nonneg hd0.le hv0])
    obtain ⟨l, hl⟩ : ∃ l, l * C5 = (p + K) * f := ⟨(p + K) * f / C5, by field_simp⟩
    have a20l := a20l_le1 (g := g) (i := i) (X := X) (j := j) (k := k) (f := f) hp hnK hC5p hl (by rw [hC5def]; exact h4a)
    have hS' : h * (X + Y + 2 * k) = (p + K) * (X + k) - p * (X + i - j + k) := hh
    have h18b := h18b_S (g0 := g0) (u := u) (v := v) (e := e) (f := f) (d := d) (p := p) (w := w) (r := r)
      (h := h) (l := l) (σ := σ) (ν := E - D) (E := E) (D := D) (F0 := F0) (q := q) (n := p + K) (K := K)
      (C5 := C5) (J := X + i - j + k) hH0 hS hu.symm hv.symm (by rw [hg0]; ring) hv0 hσdef hσ hp
      (by linarith only [hu0, hv0]) (by linarith only [hwμ, huv]) rfl hJ rfl (by linarith only [hwK, hK])
        (by linarith only [hK]) hS' rfl hE hD hF a20l hP5 hC5A hl hnf' hd0.le hd1 hf.le hK1
      hnn1.le hC5p hh0
    -- endgame
    have hend := Upper3D.endgame (p := p) (h := h) (n := p + K) (K := K) (w1 := w1) (T1 := (p + K) - h * w1)
      (f := f) (σ := σ) (d := d) (β := 1 - d) (v := v) (u := u) (r := r) (g0 := g0) (ν := E - D) (θ := θ)
      hp hp1 hh0 hhp2 rfl (by have := mul_le_mul_of_nonneg_left hww1 hp.le; linarith only [hwK, hK, this]) hpw1 hn1 rfl
        (by ring) hβ hd0.le hv0
      hσ (by linarith only [hap, hp1, hq1, hh0, hmh, hα, hbm]) hr1 hν
        (by have := hnf'; rw [hC5A] at this; linarith only [this]) h18a h18b h11 h17
    have hR16 : R5 * (E - D) + d * (1 - d) * g0 < θ * (E - D) := by
      have := mul_lt_mul_of_pos_right hend hν
      have e : (f - d * v - σ + d * (1 - d) * g0 / (E - D)) * (E - D) = R5 * (E - D) + d * (1 - d) * g0 := by
        rw [hR5def]; field_simp
      linarith only [this, e]
    have hθ1 : θ < 1 := by
      have h1 := mul_pos hp hb
      have h2 := mul_nonneg ha0.le (sub_nonneg.2 hq1)
      have : 0 < p * (1 - θ) := by linarith only [hθ, h1, h2]
      have := (pos_iff_pos_of_mul_pos this).1 hp
      linarith only [this]
    have hT2 : -d * F0 + e * E + (f - 1) * D = (1 - R5) * (E - D) + σ * D - d * (1 - d) * g0 := by
      rw [hR5def, hσdef, hF0]; ring
    have hT2p : 0 < (1 - R5) * (E - D) + σ * D - d * (1 - d) * g0 := by
      have h1 := mul_pos (sub_pos.2 hθ1) hν
      have h2 := mul_nonneg hσ hD0.le
      linarith only [hR16, h1, h2]
    have hT1 : p * (-(d - a) * F0 + (e - b) * E + (f - c) * D) =
        p * (θ * (E - D) - (R5 * (E - D) + d * (1 - d) * g0)) + p * σ * D +
        p * (1 + a * w - b - c) * D - a * (-p * F0 + (q - 1) * E + r * D) := by
      rw [hR5def, hσdef]
      linear_combination (-(d * p)) * hF0 + (-(E - D)) * hθ + (-(a * D)) * hwK
    refine ⟨?_, ?_, ?_⟩
    · have h1 := mul_pos hp (sub_pos.2 hR16)
      have h2 := mul_nonneg (mul_nonneg hp.le hσ) hD0.le
      have h3 := mul_pos (mul_pos hp hG4) hD0
      have h4 := mul_nonneg ha0.le (neg_nonneg.2 hP5)
      have : 0 < p * (-(d - a) * F0 + (e - b) * E + (f - c) * D) := by rw [hT1]; linarith only [h1, h2, h3, h4]
      exact (pos_iff_pos_of_mul_pos this).1 hp
    · rw [hT2]; exact hT2p
    · have : -d * F0 + e * E + f * D = (-d * F0 + e * E + (f - 1) * D) + D := by ring
      rw [this, hT2]; exact add_pos hT2p hD0

/-! ### bridge from `PW` (d <= 1) -/

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC Minimality.T24.Corner
  Minimality.TailK2Close Minimality.Res236K Minimality.CoverOB1 Minimality.C2E36 Minimality.LeafB
  Minimality.LeafB.B2 Minimality.LeafB.Upper3S

set_option maxHeartbeats 1600000 in
theorem upper3_le1 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : PW x F s t)
    (hd : oblX0 x 5 ≤ 1) : E05.Upper3 x := by
  have hCR := h.cr
  have hq := h.q1
  have hr := h.r1
  have Tt := M4.type24OfFac F
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 := hCR.2.2.2.2.2.2.1
  obtain ⟨hp0, hr0, g11, g00, i0, j0, k0, e3', hwi, hrow1, hjJ, hiJ, -⟩ :=
    A81.ingredients F hCR hq hr
  obtain ⟨-, -, hY, -, -, -, hXY'⟩ := A590.gram_facts F hCR.1
  obtain ⟨-, -, hgX', -⟩ := FootView012b.v012_pos_of_ob1 F hCR.1
  have hgY' := b2gY_pos hCR
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  have hq' : oblX2 x 3 ≤ 1 := by rw [← Wire60.yq F]; exact hq
  obtain ⟨hq1, hq2, hq3⟩ := A61.quad_obl F hs ht hx3
  have hqp : oblX0 x 3 = 1 + s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by linarith only [hq1]
  have pa := P4c.pa_of h
  have hcap5 := A84.cap126_5 F hCR hq hr h.res h.s1 h.t1 h.tau hCR.2.1.1.2.2.2.1
  have hQ1 := q_lt F
  have hw : 0 < omega3 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).1
  have hwμ : A84.muCap x < omega3 x := by
    have hd0 : 0 < oblX0 x 5 := Tt.X0_pos (v := 5) (by decide)
    exact lt_of_mul_lt_mul_left (by linarith : oblX0 x 5 * A84.muCap x < oblX0 x 5 * omega3 x) hd0.le
  have hH : 0 < Gm x 1 1 * Gm x 2 2 - (-Gm x 1 2) ^ 2 := by rw [neg_sq]; exact hXY'
  have hμ : A84.muCap x * (Gm x 1 1 * Gm x 2 2 - (-Gm x 1 2) ^ 2) =
      (Gm x 2 2 + -Gm x 1 2) * (-Gm x 0 1) + (Gm x 1 1 + -Gm x 1 2) * (-Gm x 0 2) := by
    unfold A84.muCap; exact div_mul_cancel₀ _ hH.ne'
  have c1b := JE.cap4v hCR hr
  have c1f := cap5v hCR hq
  obtain ⟨-, hA20⟩ := a20row hCR hq hr h.res
  have hν := A46b.nu_pos F hCR hq hr h.res (HB.hB_of_core hCR hq hr).2
  have hP5' := b2_p5 F h.p5
  obtain ⟨hE0, hD0, hF0, hE1, hD1, hF1, hLA, hLB, hLC⟩ := b2_frameEq F
  have hnuE := b2_nuE x
  have hFoot := Rows.foot_h F
  have hnf := Rows.foot_nf F h
  have hnb := Rows.foot_nb F h
  obtain ⟨hm, hh0, -, -⟩ := A84.lam_range F hCR hq hr
  have hmh := Rows.m_add_h (x := x)
  have hpb := Rows.row_pb h
  have hhp := Rows.row_hp h
  have hs7 := Rows.supp7 F 4 (by decide)
  have hwK := omega3_mul_X0 F
  have hEpos : 0 < ⟪x 2 - x 1, x 5 - x 0⟫ := JE.sixIn_PW h |>.1
  have hinj := H24.SAT.inj_of_fac F
  have hN2 : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hinj.ne (by decide)))
  have hN5 : x 5 - x 0 = b2vec x (oblX0 x 5 - 1) (oblX2 x 5) (oblX6 x 5) := b2vN F 5
  have hN2e : ⟪x 5 - x 0, x 5 - x 0⟫ = (oblX0 x 5 - 1) * ⟪x 0 - x 1, x 5 - x 0⟫ +
      oblX2 x 5 * ⟪x 2 - x 1, x 5 - x 0⟫ + oblX6 x 5 * ⟪x 6 - x 1, x 5 - x 0⟫ := by
    have := Upper3S.inner_frame (x := x) (oblX0 x 5 - 1) (oblX2 x 5) (oblX6 x 5) (x 5 - x 0)
    rw [← hN5] at this
    exact this
  have hK := Tt
  have key := upper3_pure_le1 (g := Gm x 0 0) (X := Gm x 1 1) (Y := Gm x 2 2) (i := -Gm x 0 1)
    (j := -Gm x 0 2) (k := -Gm x 1 2) (p := oblX0 x 3) (q := oblX2 x 3) (r := oblX6 x 3)
    (a := oblX0 x 4) (b := oblX2 x 4) (c := oblX6 x 4) (d := oblX0 x 5) (e := oblX2 x 5)
    (f := oblX6 x 5) (s := s) (t := t) (w := omega3 x) (μ := A84.muCap x)
    (h := Rows.hF x) (m := Rows.mF x)
    (E := ⟪x 2 - x 1, x 5 - x 0⟫) (D := ⟪x 6 - x 1, x 5 - x 0⟫)
    (F0 := -⟪x 0 - x 1, x 5 - x 0⟫)
    hE0 hD0 hF0
    g00 g11 hY i0 j0 k0 (by rw [neg_sq]; linarith only [hXY']) (by rw [neg_sq]; linarith only [hgX'])
      (by rw [neg_sq]; linarith only [hgY'])
    (b2hdet_of F) (Tt.X0_pos (v := 4) (by decide)) pa h.p1 (Tt.X2_pos (v := 4) (by decide))
    (Tt.X2_pos (v := 5) (by decide)) (Tt.X6_pos (v := 5) (by decide)) (P4c.fr_of h)
    (A61.r_le_c F h.j8 pa hr') hs ht hqp hq3 hr' hq' hd (P4c.dp_of h) (by have := h.W; unfold WW at this; exact this) hμ hwμ hw hcap5
    (by linarith only [c1b]) (by linarith only [c1f]) (by linarith only [hA20]) (by linarith only [k0, hjJ])
    (by rw [← hnuE]; exact hν) hEpos hFoot hnf hnb hm hh0
    (lt_of_lt_of_le hhp (pow_lt_one₀ (Tt.X0_pos (v := 3) (by decide)).le h.p1 (by norm_num)).le) hmh hpb
    (by
      have hp3 := Tt.X0_pos (v := 3) (by decide)
      have e : oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1) = oblX0 x 3 * (oblX0 x 4 * omega3 x) := by
        rw [← hwK]; ring
      have h2 : oblX0 x 3 * (oblX2 x 4 + oblX6 x 4 - 1) < oblX0 x 3 * (oblX0 x 4 * omega3 x) := by
        rw [← e]; exact hs7
      have := lt_of_mul_lt_mul_left h2 hp3.le
      linarith only [this])
    hP5' (by linarith only [hwK]) (by rw [hN2e] at hN2; linarith only [hN2])
  obtain ⟨T1, T2, T3⟩ := key
  have hx54 : x 5 - x 4 = b2vec x (oblX0 x 5 - oblX0 x 4) (oblX2 x 5 - oblX2 x 4) (oblX6 x 5 - oblX6 x 4) :=
    b2vD F 5 4
  have hx51 : x 5 - x 1 = b2vec x (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) := by
    unfold b2vec; rw [A66.coord_eq F 5]
  have hx61 : x 6 - x 1 = b2vec x 0 0 1 := b2vC x
  refine ⟨?_, ?_, ?_⟩
  · have e : ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ = ⟪x 5 - x 4, x 5 - x 0⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    rw [hx54, Upper3S.inner_frame] at e
    linarith only [T1, e]
  · have e : ⟪x 5 - x 6, x 5 - x 0⟫ = ⟪x 5 - x 1, x 5 - x 0⟫ - ⟪x 6 - x 1, x 5 - x 0⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    rw [e, hx51, Upper3S.inner_frame]
    linarith only [T2]
  · rw [hx51, Upper3S.inner_frame]; linarith only [T3]


/-- **`Upper3` on `PW`** : both cases `d > 1` and `d <= 1`. -/
theorem upper3_all {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : PW x F s t) :
    E05.Upper3 x := by
  rcases lt_or_ge 1 (oblX0 x 5) with hd | hd
  · exact Upper3S.upper3_gt1 h hd
  · exact upper3_le1 h hd

end Minimality.LeafB.Upper3D
