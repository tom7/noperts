module

public import Mathlib

/-!
# Type 29, the perpendicular to edge 15 on the slide: the scalar core
`slide_scalar`: the Gram data at the view `W` (perpendicular to `x5 - x1` in the plane of facet 015, with `z3 <= z1`), the row
`z3 >= z4` at 035/234 and the row `z2 >= z1` at `x5 - x6` contradict the obtuse corner at `x6` as soon as one shape inequality holds.
Hand proof: consult answer A169 (Astra), (5) to (11).  Used by `Minimality.Type29.SlideRegion`.
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.H29.SlidePerp

/-- The correction F of (3). -/
noncomputable def Fval (n vP q : ℝ) : ℝ :=
  if q ≥ vP ∨ n ≤ 0 then 0 else n * (vP - q) / (vP - n)

lemma Fval_nonneg (n vP q : ℝ) (hn : n < vP) : 0 ≤ Fval n vP q := by
  unfold Fval
  split_ifs with h
  · exact le_rfl
  · push Not at h
    exact div_nonneg (mul_nonneg h.2.le (by linarith [h.1])) (by linarith)

/-- (v-q)/(v-n) * n <= F for q < v <= vP, n < q. -/
lemma key_F (n vP q v : ℝ) (hnq : n < q) (hqv : q < v) (hv : v ≤ vP) :
    (v - q) * n / (v - n) ≤ Fval n vP q := by
  unfold Fval
  split_ifs with h
  · have : n ≤ 0 := by
      rcases h with h | h
      · linarith
      · exact h
    have : (v - q) * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) this
    exact div_nonpos_of_nonpos_of_nonneg this (by linarith)
  · push Not at h
    obtain ⟨h1, h2⟩ := h
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg h2.le (mul_nonneg (sub_nonneg.2 hv) (sub_nonneg.2 hnq.le))]

set_option maxHeartbeats 1000000 in
/-- The scalar core of A169: (5) and (3) contradict. -/
theorem slide_core (s u v p q m n uQ vQ vP BB CC UT BT d i j l : ℝ)
    (hs : 1 < s) (hd : 0 < d) (hi : 0 ≤ i) (hj : 0 ≤ j) (hl : 0 ≤ l)
    (hu0 : 0 < u) (huQ : u ≤ uQ) (hvQ0 : 0 < vQ) (hvQ : vQ ≤ v) (hvP : v ≤ vP)
    (hpQ : uQ < p) (hqQ : vQ < q) (hrat : (1 + p) * vQ = q * (1 + uQ))
    (hnv : n < vQ) (h8 : n * (1 + u) < (1 + m) * v)
    (hBB : u * BB = (s - 1) * d + i + v * l) (hCC : v * CC = s * d + j + u * l)
    (hUT : UT ≤ s * d - (p - u) * i + (v - q) * j) (hBT : BT = -i + p * BB - q * l)
    (hcmp : BT ≤ UT) (hrow : 0 ≤ -j - m * l + n * CC)
    (h3 : s * uQ * (1 + Fval n vP q) < (s - 1) * p) : False := by
  have hv0 : 0 < v := by linarith
  have hq0 : 0 < q := by linarith
  have hpu : u < p := by linarith
  have hF : 0 ≤ Fval n vP q := Fval_nonneg n vP q (by linarith)
  have hpq : q * u < p * v := by
    have h1 : q * uQ < p * vQ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left huQ hq0.le, mul_le_mul_of_nonneg_left hvQ (by linarith : (0:ℝ) ≤ p)]
  -- multiplied form of the B/U comparison
  have hmain : p * (s - 1) * d ≤ u * s * d - (p - u) * (1 + u) * i - (p * v - q * u) * l
      + u * (v - q) * j := by
    have h1 : u * BT ≤ u * UT := mul_le_mul_of_nonneg_left hcmp hu0.le
    have h2 : u * UT ≤ u * (s * d - (p - u) * i + (v - q) * j) := mul_le_mul_of_nonneg_left hUT hu0.le
    have h3' : u * BT = -u * i + p * (u * BB) - q * u * l := by rw [hBT]; ring
    rw [hBB] at h3'
    nlinarith
  have hfin : u * (v - q) * j - (p * v - q * u) * l ≤ u * s * d * Fval n vP q := by
    by_cases hvq : v ≤ q
    · have : u * (v - q) * j ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hu0.le (by linarith)) hj
      have h2 : 0 ≤ (p * v - q * u) * l := mul_nonneg (by linarith) hl
      have : 0 ≤ u * s * d * Fval n vP q :=
        mul_nonneg (mul_nonneg (mul_nonneg hu0.le (by linarith)) hd.le) hF
      linarith
    · push Not at hvq
      have hnq : n < q := by linarith
      have hvn : 0 < v - n := by linarith
      have hrow2 : (v - n) * j ≤ n * s * d + (n * u - m * v) * l := by
        have := mul_nonneg hv0.le hrow
        have e : v * (-j - m * l + n * CC) = -v * j - m * v * l + n * (v * CC) := by ring
        rw [e, hCC] at this
        nlinarith
      have hjb : j ≤ (n * s * d + (n * u - m * v) * l) / (v - n) := by
        rw [le_div_iff₀ hvn]; linarith
      have hl1 : (n * u - m * v) * l / (v - n) ≤ l := by
        rw [div_le_iff₀ hvn]; nlinarith [mul_nonneg hl (by linarith : (0:ℝ) ≤ (v - n) - (n * u - m * v))]
      have hkF := key_F n vP q v hnq hvq hvP
      have hsplit : (n * s * d + (n * u - m * v) * l) / (v - n)
          = n * s * d / (v - n) + (n * u - m * v) * l / (v - n) := by ring
      have hvq0 : 0 ≤ v - q := by linarith
      have hA : (v - q) * j ≤ (v - q) * (n * s * d / (v - n)) + (v - q) * l := by
        have h1 := mul_le_mul_of_nonneg_left hjb hvq0
        have h2 := mul_le_mul_of_nonneg_left hl1 hvq0
        generalize n * s * d / (v - n) = X at *
        generalize (n * u - m * v) * l / (v - n) = Y at *
        rw [hsplit, mul_add] at h1
        linarith
      have hB : (v - q) * (n * s * d / (v - n)) ≤ s * d * Fval n vP q := by
        have e : (v - q) * (n * s * d / (v - n)) = s * d * ((v - q) * n / (v - n)) := by
          field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_left hkF (mul_nonneg (by linarith) hd.le)
      have hA' : (v - q) * j ≤ s * d * Fval n vP q + (v - q) * l := by linarith
      have hC := mul_le_mul_of_nonneg_left hA' hu0.le
      have h7 := mul_nonneg hl (mul_nonneg (by linarith : (0:ℝ) ≤ p - u) hv0.le)
      linarith [h7]
  have h4 : p * (s - 1) * d ≤ u * s * d * (1 + Fval n vP q) := by
    have h7 := mul_nonneg hi (mul_nonneg (by linarith : (0:ℝ) ≤ p - u) (by linarith : (0:ℝ) ≤ 1 + u))
    linarith [h7]
  have h5 : p * (s - 1) ≤ u * s * (1 + Fval n vP q) := by
    have : (p * (s - 1)) * d ≤ (u * s * (1 + Fval n vP q)) * d := by nlinarith
    exact le_of_mul_le_mul_right this hd
  have h6 : u * s * (1 + Fval n vP q) ≤ s * uQ * (1 + Fval n vP q) := by
    have : 0 ≤ s * (1 + Fval n vP q) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left huQ this]
  linarith


/-! ### The shape layer: the chart coordinates u, v and the facts (6) to (8) -/

noncomputable def uf (s t r w : ℝ) : ℝ := ((1 - t) * (r - s) + s * (w - t)) / (s + t - 1)
noncomputable def vf (s t r w : ℝ) : ℝ := (t * (r - s) - (s - 1) * (w - t)) / (s + t - 1)
noncomputable def mf (s t c k E : ℝ) : ℝ := ((1 - t) * (c / k - s) + s * (E - t)) / (s + t - 1)
noncomputable def nf (s t c k E : ℝ) : ℝ := (t * (c / k - s) - (s - 1) * (E - t)) / (s + t - 1)

section shape
variable {s t c k g A R w0 : ℝ}

lemma uf_diff (hS : s + t - 1 ≠ 0) :
    uf s t R (g * (R - 1)) - uf s t A (g * (A - 1)) = (R - A) * (1 - t + s * g) / (s + t - 1) := by
  unfold uf; field_simp; ring

lemma vf_diff (hS : s + t - 1 ≠ 0) :
    vf s t R (g * (R - 1)) - vf s t A (g * (A - 1)) = (R - A) * (t - (s - 1) * g) / (s + t - 1) := by
  unfold vf; field_simp; ring

lemma vf_Q (hS : s + t - 1 ≠ 0) :
    vf s t A (g * (A - 1)) = (A - 1) * (t - (s - 1) * g) / (s + t - 1) := by
  unfold vf; field_simp; ring

lemma vf_Q' (hS : s + t - 1 ≠ 0) :
    vf s t R (g * (R - 1)) = (R - 1) * (t - (s - 1) * g) / (s + t - 1) := vf_Q hS

lemma uf_Q1 (hS : s + t - 1 ≠ 0) :
    1 + uf s t A (g * (A - 1)) = (A - 1) * (1 - t + s * g) / (s + t - 1) := by
  unfold uf; field_simp; ring

lemma uf_Q1' (hS : s + t - 1 ≠ 0) :
    1 + uf s t R (g * (R - 1)) = (R - 1) * (1 - t + s * g) / (s + t - 1) := uf_Q1 hS

lemma shape_rat (hS : s + t - 1 ≠ 0) :
    (1 + uf s t R (g * (R - 1))) * vf s t A (g * (A - 1))
      = vf s t R (g * (R - 1)) * (1 + uf s t A (g * (A - 1))) := by
  rw [uf_Q1' hS, vf_Q hS, vf_Q' hS, uf_Q1 hS]; field_simp

lemma shape_vn (hS : 0 < s + t - 1) (hk : 0 < k) (hs : 1 < s) (hg0 : 0 < g) (hg : g * (s - 1) < t)
    (hAk : 1 + c < k * A) :
    nf s t c k (g * (1 + c - k) / k) < vf s t A (g * (A - 1)) := by
  have hL : (0:ℝ) < k * A - 1 - c := by linarith
  have h1 : vf s t A (g * (A - 1)) - nf s t c k (g * (1 + c - k) / k)
      = (t * (k * A - c) - (s - 1) * g * (k * A - 1 - c)) / k / (s + t - 1) := by
    unfold vf nf; field_simp; ring
  have h2 : 0 < (t * (k * A - c) - (s - 1) * g * (k * A - 1 - c)) / k / (s + t - 1) := by
    apply div_pos _ hS
    apply div_pos _ hk
    have : (s - 1) * g * (k * A - 1 - c) ≤ t * (k * A - 1 - c) := by
      have := mul_le_mul_of_nonneg_right hg.le hL.le
      nlinarith
    have ht : 0 < t := by nlinarith
    nlinarith
  linarith


lemma shape_h8 (hS : 0 < s + t - 1) (hk : 0 < k) (hg0 : 0 < g) (hL : k < 1 + c)
    (hAk : 1 + c < k * A) (hw0 : g * (1 + c - k) / k ≤ w0) (hw1 : w0 ≤ g * (A - 1)) :
    nf s t c k (g * (1 + c - k) / k) * (1 + uf s t A w0)
      < (1 + mf s t c k (g * (1 + c - k) / k)) * vf s t A w0 := by
  have hA1 : 1 < A := by
    by_contra h; push Not at h; nlinarith
  have e1 : (1 + mf s t c k (g * (1 + c - k) / k)) * vf s t A w0
      - nf s t c k (g * (1 + c - k) / k) * (1 + uf s t A w0)
      = ((A - 1) * (g * (1 + c - k) / k) - (c / k - 1) * w0) / (s + t - 1) := by
    unfold mf nf uf vf; field_simp; ring
  have hpos : 0 < (A - 1) * (g * (1 + c - k) / k) - (c / k - 1) * w0 := by
    have hE : 0 < g * (1 + c - k) / k := div_pos (mul_pos hg0 (by linarith)) hk
    by_cases hc : c / k - 1 ≤ 0
    · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - c / k) (by linarith : (0:ℝ) ≤ w0)]
    · push Not at hc
      have h1 := mul_le_mul_of_nonneg_left hw1 hc.le
      have h2 : (A - 1) * (g * (1 + c - k) / k) - (c / k - 1) * (g * (A - 1)) = (A - 1) * g / k := by
        field_simp; ring
      have : 0 < (A - 1) * g / k := div_pos (mul_pos (by linarith) hg0) hk
      linarith
  have : 0 < (1 + mf s t c k (g * (1 + c - k) / k)) * vf s t A w0
      - nf s t c k (g * (1 + c - k) / k) * (1 + uf s t A w0) := by rw [e1]; exact div_pos hpos hS
  linarith

lemma uf_mono (hS : 0 < s + t - 1) (hs : 1 < s) {w w' : ℝ} (h : w ≤ w') :
    uf s t A w ≤ uf s t A w' := by
  unfold uf; apply div_le_div_of_nonneg_right _ hS.le; nlinarith

lemma vf_anti (hS : 0 < s + t - 1) (hs : 1 < s) {w w' : ℝ} (h : w ≤ w') :
    vf s t A w' ≤ vf s t A w := by
  unfold vf; apply div_le_div_of_nonneg_right _ hS.le; nlinarith

end shape


/-- A169, scalar part: shape letters plus the depth data at W and T give False. -/
theorem slide_scalar (s t c k g A R w0 BB CC UT BT d i j l : ℝ)
    (hs : 1 < s) (ht1 : t < 1) (hg0 : 0 < g) (hk : 0 < k) (hL : k < 1 + c)
    (hg : g * (s - 1) < t) (hAk : 1 + c < k * A) (hAR : A < R)
    (hw0 : g * (1 + c - k) / k ≤ w0) (hw1 : w0 ≤ g * (A - 1))
    (huP : 0 < uf s t A (g * (1 + c - k) / k))
    (hd : 0 < d) (hi : 0 ≤ i) (hj : 0 ≤ j) (hl : 0 ≤ l)
    (hBB : uf s t A w0 * BB = (s - 1) * d + i + vf s t A w0 * l)
    (hCC : vf s t A w0 * CC = s * d + j + uf s t A w0 * l)
    (hUT : UT ≤ s * d - (uf s t R (g * (R - 1)) - uf s t A w0) * i
      + (vf s t A w0 - vf s t R (g * (R - 1))) * j)
    (hBT : BT = -i + uf s t R (g * (R - 1)) * BB - vf s t R (g * (R - 1)) * l)
    (hcmp : BT ≤ UT)
    (hrow : 0 ≤ -j - mf s t c k (g * (1 + c - k) / k) * l + nf s t c k (g * (1 + c - k) / k) * CC)
    (h3 : s * uf s t A (g * (A - 1)) * (1 + Fval (nf s t c k (g * (1 + c - k) / k))
        (vf s t A (g * (1 + c - k) / k)) (vf s t R (g * (R - 1))))
      < (s - 1) * uf s t R (g * (R - 1))) : False := by
  have ht0 : 0 < t := by nlinarith
  have hS : 0 < s + t - 1 := by linarith
  have hSne : s + t - 1 ≠ 0 := hS.ne'
  have hA1 : 1 < A := by
    by_contra h; push Not at h; nlinarith
  have hbr : 0 < t - (s - 1) * g := by nlinarith
  have hbr2 : 0 < 1 - t + s * g := by nlinarith
  have hpQ : uf s t A (g * (A - 1)) < uf s t R (g * (R - 1)) := by
    have := uf_diff (g := g) (s := s) (t := t) (A := A) (R := R) hSne
    have h2 : 0 < (R - A) * (1 - t + s * g) / (s + t - 1) :=
      div_pos (mul_pos (by linarith) hbr2) hS
    linarith
  have hqQ : vf s t A (g * (A - 1)) < vf s t R (g * (R - 1)) := by
    have := vf_diff (g := g) (s := s) (t := t) (A := A) (R := R) hSne
    have h2 : 0 < (R - A) * (t - (s - 1) * g) / (s + t - 1) :=
      div_pos (mul_pos (by linarith) hbr) hS
    linarith
  have hvQ0 : 0 < vf s t A (g * (A - 1)) := by
    rw [vf_Q hSne]; exact div_pos (mul_pos (by linarith) hbr) hS
  exact slide_core s _ _ _ _ _ _ _ _ _ BB CC UT BT d i j l hs hd hi hj hl
    (lt_of_lt_of_le huP (uf_mono hS hs hw0)) (uf_mono hS hs hw1) hvQ0 (vf_anti hS hs hw1)
    (vf_anti hS hs hw0) hpQ hqQ (shape_rat hSne) (shape_vn hS hk hs hg0 hg hAk)
    (shape_h8 hS hk hg0 hL hAk hw0 hw1) hBB hCC hUT hBT hcmp hrow h3

/-- The shape hypotheses of `slide_scalar` hold at the hand example
(a,b,h,c,e,k,s,t) = (3,2/5,1/2,3,1/2,1,3,1/2), with A = 6, R = 35/4, g = 1/6, w0 = 2/3. -/
example : (1:ℝ) < 3 ∧ (1/2:ℝ) < 1 ∧ (0:ℝ) < 1/6 ∧ (0:ℝ) < 1 ∧ (1:ℝ) < 1 + 3 ∧
    (1/6:ℝ) * (3 - 1) < 1/2 ∧ 1 + 3 < (1:ℝ) * 6 ∧ (6:ℝ) < 35/4 ∧
    (1/6:ℝ) * (1 + 3 - 1) / 1 ≤ 2/3 ∧ (2/3:ℝ) ≤ 1/6 * (6 - 1) ∧
    0 < uf 3 (1/2) 6 ((1/6) * (1 + 3 - 1) / 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  unfold uf; norm_num

end Minimality.H29.SlidePerp
