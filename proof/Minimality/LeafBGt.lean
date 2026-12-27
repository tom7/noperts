module

public import Minimality.LeafBP11d
public import Minimality.LeafBEl
public import Minimality.LeafBJK
public import Minimality.LeafBJGK

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.LeafB.P11d

/-- Row (a): `τ V ≥ s S` (A156 2a), `τ = t f`. -/
theorem gt_row_a {l h α b c E B v s t f p q r w y z V S : ℝ}
    (hp0 : 0 < p)
    (hpd : p = 1 - s * α - t * (f * B)) (hq : q = s * b + t * (f * E)) (hr : r = s * c + t * f)
    (hτ : t * f * v = 1 - s) (hpw : p * w = q + r - 1)
    (hy : y * (E - B + 1) = 1) (hW : 0 < E - B + 1)
    (hA20 : (E - B + 1) * l ≤ (E - B + 1) * w - (1 + w) * (1 - h))
    (hV : V = z - (1 + l) * v) (hz : z = E + l * B + h)
    (hS : S = (l * (c - α) - b) + (1 + l) * (1 - c) + (1 - h) * (y * (b + c - α))) :
    s * S ≤ t * f * V := by
  have hy0 : 0 < y := by
    by_contra hh; push Not at hh
    linarith only [mul_nonpos_of_nonpos_of_nonneg hh hW.le, hy, hh, hW]
  have h2 : y * ((1 + w) * (1 - h)) ≤ w - l := by
    have h1 : (1 + w) * (1 - h) ≤ (E - B + 1) * (w - l) := by linarith
    have := mul_le_mul_of_nonneg_left h1 hy0.le
    have e : y * ((E - B + 1) * (w - l)) = w - l := by linear_combination (w - l) * hy
    linarith
  have h3 : p * (1 + w) = s * (b + c - α) + t * f * (E - B + 1) := by
    have e1 : p + (q + r - 1) = s * (b + c - α) + t * f * (E - B + 1) := by
      rw [hpd, hq, hr]; ring
    linarith [hpw]
  have hP : (1 - h) * (s * (y * (b + c - α)) + t * f) ≤ p * (w - l) := by
    have := mul_le_mul_of_nonneg_left h2 hp0.le
    have e : p * (y * ((1 + w) * (1 - h))) = (1 - h) * (s * (y * (b + c - α)) + t * f) := by
      linear_combination (y * (1 - h)) * h3 + ((1 - h) * t * f) * hy
    linarith
  have hid : p * (w - l) = -s * ((l * (c - α) - b) + (1 + l) * (1 - c))
      + t * f * (V + (1 - h)) := by
    subst hpd hq hr hV hz
    linear_combination hpw + (1 + l) * hτ
  rw [hS]
  linarith [hP, hid]

/-- Row (b): `D S ≥ L C U`. -/
theorem gt_row_b {l h α b c v z V U D C S : ℝ}
    (hh1 : h < 1) (hVp : 0 < V) (hl : 0 < l)
    (hV : V = z - (1 + l) * v) (hU : U = z - (l + h) * v) (hD : D = z - (l + h))
    (hS : S = (l * (c - α) - b) + (1 + l) * (1 - c) + (1 - h) * C)
    (hTQC : (l + h) * C ≤ l * (c - α) - b)
    (hG : 0 ≤ (v - 1) * (l * (c - α) - b) - D * (c - 1)) :
    0 ≤ D * S - (1 + l) * C * U := by
  have e : D * S - (1 + l) * C * U = (V + (1 - h)) * ((l * (c - α) - b) - (l + h) * C)
      + (1 + l) * ((v - 1) * (l * (c - α) - b) - D * (c - 1)) := by
    rw [hS, hD, hU, hV]; ring
  rw [e]
  exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) hG)

/-- Row (c): `S ≥ L (1 - M1 C)`. -/
theorem gt_row_c {l h α b c E B μ y m1 C S : ℝ}
    (hμ0 : 0 ≤ μ) (hμM : μ < E - B) (hy : y * (E - B + 1) = 1) (hW : 0 < E - B + 1)
    (hm1 : m1 * (1 + μ) = E - B - μ) (hl : 0 < l)
    (hcμ : (1 + μ) * c ≤ b + c - α) (hC : C = y * (b + c - α))
    (hS : S = (l * (c - α) - b) + (1 + l) * (1 - c) + (1 - h) * C)
    (hTQC : (l + h) * C ≤ l * (c - α - 0) - b) :
    0 ≤ S - (1 + l) * (1 - m1 * C) := by
  have hy0 : 0 < y := by
    by_contra hh; push Not at hh
    linarith only [mul_nonpos_of_nonpos_of_nonneg hh hW.le, hy, hh, hW]
  have hm1p : 0 ≤ m1 := by
    by_contra hn; push Not at hn
    linarith only [mul_neg_of_neg_of_pos hn (by linarith : (0 : ℝ) < 1 + μ), hμ0, hμM, hm1,
      hn]
  have e : (1 + m1) * (1 + μ) = E - B + 1 := by linarith [hm1]
  have k1 : (1 + m1) * ((1 + μ) * c) ≤ (1 + m1) * (b + c - α) :=
    mul_le_mul_of_nonneg_left hcμ (by linarith)
  have k2 : c ≤ (1 + m1) * C := by
    have k3 := mul_le_mul_of_nonneg_left k1 hy0.le
    have e2 : y * ((1 + m1) * ((1 + μ) * c)) = c := by
      linear_combination c * hy + (y * c) * e
    have e3 : y * ((1 + m1) * (b + c - α)) = (1 + m1) * C := by rw [hC]; ring
    linarith
  rw [hS]
  linarith only [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + l) (sub_nonneg.2 k2), hl, hTQC, k2]

/-- The shape core (A156 2b), from rows (a), (b), (c). -/
theorem gt_shape_core {l h μ E B v s t f S C V U D z m1 b α c C4 : ℝ}
    (hl : 0 < l) (hh0 : 0 < h) (hh1 : h < 1) (hlμ : h ≤ l * μ) (hμ0 : 0 < μ)
    (hμM : μ < E - B) (hs : 0 < s) (ht : 0 < t) (hf : 0 < f)
    (hτ : t * f * v = 1 - s) (hv1 : 1 ≤ v)
    (hz : z = E + l * B + h) (hV : V = z - (1 + l) * v) (hU : U = z - (l + h) * v)
    (hD : D = z - (l + h)) (hVp : 0 < V)
    (hC : 0 < C) (hC4 : C4 = (E - B + 1) * C) (hC4d : C4 = b + c - α) (hα : 0 < α)
    (hcμ : (1 + μ) * c ≤ C4)
    (hq1 : s * b + t * f * E ≤ 1)
    (ha : s * S ≤ t * f * V) (hb : 0 ≤ D * S - (1 + l) * C * U)
    (hc : 0 ≤ S - (1 + l) * (1 - m1 * C)) (hm1 : m1 * (1 + μ) = E - B - μ) :
    μ * ((E - B) + 2) < E - B ∧ l + h + (1 + l) * (1 - B) < E - B := by
  have hM : 0 < E - B := by linarith
  have hτ0 : 0 < t * f := mul_pos ht hf
  obtain ⟨N, hNd⟩ : ∃ N, N = (E - B) - μ * ((E - B) + 2) := ⟨_, rfl⟩
  have hVd : t * f * V = t * f * z - (1 + l) * (1 - s) := by
    rw [hV]; linear_combination (-(1 + l)) * hτ
  have e1 : (1 + l) - s * (1 + l) * (m1 * C) ≤ t * f * z := by
    have := mul_nonneg hs.le hc
    linarith [this, ha, hVd]
  have e2 : t * f * ((1 + l) * E) ≤ (1 + l) - s * (1 + l) * b := by
    have := mul_le_mul_of_nonneg_left hq1 (by linarith : (0 : ℝ) ≤ 1 + l)
    linarith
  have e3 : t * f * ((1 + l) * E - z) ≤ s * (1 + l) * (m1 * C - b) := by linarith [e1, e2]
  have hb1 : μ * C4 + (1 + μ) * α ≤ (1 + μ) * b := by
    have e : (1 + μ) * b = (1 + μ) * C4 - (1 + μ) * c + (1 + μ) * α := by rw [hC4d]; ring
    linarith [e, hcμ]
  have e4 : (1 + μ) * (m1 * C - b) ≤ C * N := by
    have e5 : (1 + μ) * (m1 * C) = (E - B - μ) * C := by linear_combination C * hm1
    have e6 : μ * C4 = μ * (E - B + 1) * C := by rw [hC4]; ring
    have e7 : 0 < (1 + μ) * α := mul_pos (by linarith) hα
    rw [hNd]
    linarith only [e5, e6, hb1, e7]
  have e5' : t * f * (1 + μ) * ((1 + l) * E - z) ≤ s * (1 + l) * C * N := by
    have a1 := mul_le_mul_of_nonneg_left e3 (by linarith : (0 : ℝ) ≤ 1 + μ)
    have a2 := mul_le_mul_of_nonneg_left e4 (by positivity : (0 : ℝ) ≤ s * (1 + l))
    linarith only [a1, a2]
  have hLEz : (1 + l) * E - z = l * (E - B) - h := by rw [hz]; ring
  rw [hLEz] at e5'
  have hlM : l * (E - B - μ) ≤ l * (E - B) - h := by linarith
  have hlMpos : 0 < l * (E - B) - h := lt_of_lt_of_le (mul_pos hl (by linarith)) hlM
  have hN : 0 < N := by
    by_contra hn; push Not at hn
    have h1 : 0 < t * f * (1 + μ) * (l * (E - B) - h) :=
      mul_pos (mul_pos hτ0 (by linarith)) hlMpos
    have h2 : s * (1 + l) * C * N ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
    linarith
  have hsmall : μ * ((E - B) + 2) < E - B := by linarith [hN, hNd]
  refine ⟨hsmall, ?_⟩
  have hUp : 0 < U := by
    have he : U = V + (1 - h) * v := by rw [hU, hV]; ring
    linarith only [he, hVp, mul_pos (sub_pos.2 hh1) (by linarith only [hh0, hh1, hv1] : (0 : ℝ) < v)]
  have hDp : 0 < D := by
    have he : D = V + (1 - h) + (1 + l) * (v - 1) := by rw [hD, hV]; ring
    linarith only [he, hVp, hh1, mul_nonneg (by linarith only [hl, hh0, hh1] : (0 : ℝ) ≤ 1 + l) (sub_nonneg.2 hv1)]
  have hzL : 0 < z - (1 + l) := by
    have he : z - (1 + l) = V + (1 + l) * (v - 1) := by rw [hV]; ring
    linarith only [he, hVp, mul_nonneg (by linarith only [hl, hh0, hh1] : (0 : ℝ) ≤ 1 + l) (sub_nonneg.2 hv1)]
  have hz0 : 0 < z := by linarith
  have e6 : s * ((1 + l) * C * U) ≤ s * (D * S) :=
    mul_le_mul_of_nonneg_left (by linarith [hb]) hs.le
  have e7 : D * (s * S) ≤ D * (t * f * V) := mul_le_mul_of_nonneg_left ha hDp.le
  have e67 : s * ((1 + l) * C * U) ≤ D * (t * f * V) := by linarith [e6, e7]
  have e8 : t * f * (1 + μ) * (l * (E - B) - h) * U ≤ t * f * N * V * D := by
    have a1 := mul_le_mul_of_nonneg_right e5' hUp.le
    have a2 := mul_le_mul_of_nonneg_left e67 hN.le
    linarith only [a1, a2]
  have e9 : (1 + μ) * (l * (E - B) - h) * U ≤ N * V * D :=
    le_of_mul_le_mul_left (by linarith [e8]) hτ0
  have e10 : V * D ≤ (z - (1 + l)) * U := by
    have : (z - (1 + l)) * U - V * D = (1 - h) * z * (v - 1) := by
      rw [hU, hV, hD]; ring
    have : 0 ≤ (1 - h) * z * (v - 1) :=
      mul_nonneg (mul_nonneg (by linarith) hz0.le) (by linarith)
    linarith
  have e11 : (1 + μ) * (l * (E - B) - h) ≤ N * (z - (1 + l)) := by
    have : (1 + μ) * (l * (E - B) - h) * U ≤ (N * (z - (1 + l))) * U := by
      linarith only [e9, mul_le_mul_of_nonneg_left e10 hN.le]
    exact le_of_mul_le_mul_right this hUp
  have e12 : l * (1 + μ) * (E - B - μ) ≤ N * (z - (1 + l)) := by
    have := mul_le_mul_of_nonneg_left hlM (by linarith : (0 : ℝ) ≤ 1 + μ)
    linarith only [this, e11]
  have e13 : N = (E - B - μ) * (1 - μ) - μ * (1 + μ) := by rw [hNd]; ring
  have e14 : l * (1 + μ) < (1 - μ) * (z - (1 + l)) := by
    have : (E - B - μ) * (l * (1 + μ)) < (E - B - μ) * ((1 - μ) * (z - (1 + l))) := by
      rw [e13] at e12
      linarith only [e12, mul_pos (mul_pos hμ0 (by linarith only [hh0, hh1, hμ0] : (0 : ℝ) < 1 + μ)) hzL]
    exact lt_of_mul_lt_mul_left this (by linarith)
  have hμ1 : μ < 1 := by
    by_contra hh; push Not at hh
    linarith only [hsmall, mul_le_mul_of_nonneg_right hh (by linarith only [hh0, hh1, hμM, hh] : (0 : ℝ) ≤ (E - B) + 2)]
  have e15 : 2 * l * μ < (1 - μ) * (z - (1 + l) - l) := by linarith only [e14]
  have e16 : 2 * h < z - (1 + l) - l := by
    have hX0 : 0 < z - (1 + l) - l := by
      by_contra hx; push Not at hx
      linarith only [e15, mul_pos hl hμ0, mul_nonpos_of_nonneg_of_nonpos (by linarith only [hμ1] : (0 : ℝ) ≤ 1 - μ) hx]
    linarith only [e15, hlμ, mul_pos hμ0 hX0]
  rw [hz] at e16
  linarith

set_option maxHeartbeats 8000000 in
/-- Shape premises `μ (M+2) < M`, `Q + L δ < M` from the raw scaled rows (A156 2a-2b). -/
theorem gt_shape_of {l j k μ a b c d e f p q r s t w u y E B v : ℝ}
    (hl : 0 < l) (hkj : k < j) (hlμ : j - k ≤ l * μ) (hμ0 : 0 < μ) (hf : 0 < f)
    (hal : 0 < 1 - a) (hc : 0 < c) (hp0 : 0 < p) (hed : 1 - d < e)
    (hs : 0 < s) (ht : 0 < t) (hq1 : q ≤ 1)
    (hp : p = 1 - s * (1 - a) - t * (1 - d)) (hq : q = s * b + t * e) (hr : r = s * c + t * f)
    (hu : 1 - s = t * u) (hpw : p * w = q + r - 1)
    (hy : y * (e + f - (1 - d)) = f)
    (hcap4' : μ * c ≤ b - (1 - a))
    (hA20 : (e + f - (1 - d)) * l ≤ (e + f - (1 - d)) * w - (1 + w) * f * (1 - (j - k)))
    (hT8p : 0 ≤ (q - p * l) * (1 - c) + (a * l - b) * (1 - r))
    (hTR : (1 + l) * b ≤ (l - (l + (j - k)) * y) * (b + c - (1 - a)))
    (hE : e = f * E) (hB : 1 - d = f * B) (hv : u = f * v)
    (hv1 : 1 ≤ v) (hVp : 0 < (E + l * B + (j - k)) - (1 + l) * v) (hJ : 0 < 1 - (j - k))
    (hMp : μ < E - B) :
    μ * ((E - B) + 2) < E - B ∧ l + (j - k) + (1 + l) * (1 - B) < E - B := by
  have hh0 : 0 < j - k := by linarith
  have hh1 : j - k < 1 := by linarith
  have hfW : f * (E - B + 1) = e + f - (1 - d) := by rw [hE, hB]; ring
  have hW : 0 < E - B + 1 := by
    have : 0 < f * (E - B + 1) := by rw [hfW]; linarith
    exact pos_of_mul_pos_right this hf.le
  have hyW : y * (E - B + 1) = 1 := by
    have h1 : y * (f * (E - B + 1)) = f := by rw [hfW]; exact hy
    apply mul_left_cancel₀ hf.ne'
    linear_combination h1
  have hy0 : 0 < y := by
    by_contra hh; push Not at hh
    linarith only [mul_nonpos_of_nonpos_of_nonneg hh hW.le, hkj, hJ, hyW, hh, hW]
  have hτ : t * f * v = 1 - s := by rw [hu, hv]; ring
  have hC4pos : 0 < b + c - (1 - a) := by
    linarith [hcap4', mul_nonneg hμ0.le hc.le, hc]
  obtain ⟨C, hC⟩ : ∃ C, C = y * (b + c - (1 - a)) := ⟨_, rfl⟩
  have hCp : 0 < C := by rw [hC]; exact mul_pos hy0 hC4pos
  have hTQC : (l + (j - k)) * C ≤ l * (c - (1 - a)) - b := by rw [hC]; linarith [hTR]
  obtain ⟨z, hz⟩ : ∃ z, z = E + l * B + (j - k) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = z - (1 + l) * v := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = z - (l + (j - k)) * v := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = z - (l + (j - k)) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = (l * (c - (1 - a)) - b) + (1 + l) * (1 - c)
      + (1 - (j - k)) * C := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 * (1 + μ) = E - B - μ :=
    ⟨(E - B - μ) / (1 + μ), by field_simp⟩
  have hVp' : 0 < V := by rw [hV, hz]; exact hVp
  have hA20' : (E - B + 1) * l ≤ (E - B + 1) * w - (1 + w) * (1 - (j - k)) := by
    have h1 : f * ((E - B + 1) * l) ≤ f * ((E - B + 1) * w - (1 + w) * (1 - (j - k))) := by
      rw [hE, hB] at hA20; linarith [hA20]
    exact le_of_mul_le_mul_left h1 hf
  have hpd : p = 1 - s * (1 - a) - t * (f * B) := by rw [hp, hB]
  have hq' : q = s * b + t * (f * E) := by rw [hq, hE]
  have hSa : S = (l * (c - (1 - a)) - b) + (1 + l) * (1 - c)
      + (1 - (j - k)) * (y * (b + c - (1 - a))) := by rw [hS, hC]
  have ha := gt_row_a (h := j - k) (α := 1 - a) hp0 hpd hq' hr hτ hpw hyW hW
    hA20' hV hz hSa
  have hG : 0 ≤ (v - 1) * (l * (c - (1 - a)) - b) - D * (c - 1) := by
    have hF := (SingleJK.t8p_id (l := l) hu hp hq hr hpw).2
    have h1 : 0 ≤ t * ((u - f) * ((a * l - b) + l * (c - 1))
        - (e + l * (1 - d) - l * f) * (c - 1)) := by rw [← hF]; exact hT8p
    have h2 := (mul_nonneg_iff_of_pos_left ht).1 h1
    have h3 : f * ((v - 1) * (l * (c - (1 - a)) - b) - D * (c - 1))
        = (u - f) * ((a * l - b) + l * (c - 1)) - (e + l * (1 - d) - l * f) * (c - 1) := by
      rw [hv, hE, hB, hD, hz]; ring
    exact (mul_nonneg_iff_of_pos_left hf).1 (by rw [h3]; exact h2)
  have hb := gt_row_b (h := j - k) (α := 1 - a) hh1 hVp' hl hV hU hD hS hTQC hG
  have hcμ : (1 + μ) * c ≤ b + c - (1 - a) := by linarith [hcap4']
  have hc' := gt_row_c (h := j - k) (α := 1 - a) hμ0.le hMp hyW hW hm1 hl hcμ hC hS
    (by linarith [hTQC])
  have hq1' : s * b + t * f * E ≤ 1 := by
    have := hq1; rw [hq, hE] at this; linarith only [hq1, hq']
  have hC4 : b + c - (1 - a) = (E - B + 1) * C := by
    rw [hC]; linear_combination (-(b + c - (1 - a))) * hyW
  exact gt_shape_core (h := j - k) (α := 1 - a) (C4 := b + c - (1 - a)) hl hh0 hh1 hlμ hμ0 hMp
    hs ht hf hτ hv1 hz hV hU hD hVp' hCp hC4 rfl hal hcμ hq1' ha hb hc' hm1


/-- The closing step: `h19` (with `c1`) against `final_disc` and `sq_disc`. -/
theorem gt_final {l i j k Y E B μ R0 z G0 det c0 c1 M0 V ν : ℝ}
    (hl : 0 < l) (hi : 0 ≤ i) (hk0 : 0 ≤ k) (hg : 0 < l - i) (hXY : 0 < (1 - i) * Y - k ^ 2)
    (hkj : k < j) (hJ : 0 < 1 - (j - k)) (hB0 : 0 < B) (hB1 : B ≤ 1) (hkl : k < l)
    (hM0 : M0 = E - B) (hμpos : 0 < μ)
    (hΔ : 0 < (l - i) * (1 - i) - i ^ 2)
    (hμ : μ * ((l - i) * (1 - i) - i ^ 2) = j + l * k)
    (hsmall : μ * (M0 + 2) < M0)
    (hshape : l + (j - k) + (1 + l) * (1 - B) < M0)
    (hR0 : R0 = E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y)
    (hz : z = E + l * B + (j - k)) (hG0 : G0 = (1 + l) * R0 - z ^ 2)
    (hdet : det = (l - i) * ((1 - i) * Y - k ^ 2) - i ^ 2 * Y - 2 * i * j * k
      - j ^ 2 * (1 - i))
    (hdetpos : 0 < det)
    (hc0 : c0 = E + 1 - i * (M0 + 1))
    (hν : ν * ((1 - i) * Y - k ^ 2) = (Y + k) * i + ((1 - i) + k) * j)
    (hc1 : c1 = E + 1 - (M0 + 1) * ν / (1 + ν))
    (cap : E * ((Y + j) * i + ((l - i) + j) * k) ≤ (1 - B) * ((l - i) * Y - j ^ 2))
    (hV : 0 < V) (hG0p : 0 < G0) (hc1p : 0 < c1)
    (h19 : (c1 * G0 + R0 * V) * ((1 - (j - k)) * z + (l + (j - k)) * V)
      ≤ (1 + l) * (c1 * z - R0) * ((M0 - μ) / (1 + μ)) * (E - l * (1 - B)) * V) : False := by
  have hE : E = M0 + B := by linarith only [hM0]
  have hh0 : 0 < j - k := by linarith
  have hM0p : 0 < M0 := by
    linarith only [mul_nonneg (by linarith only [hl, hkj, hJ] : (0 : ℝ) ≤ 1 + l) (by linarith only [hB1] : (0 : ℝ) ≤ 1 - B), hl, hkj, hJ,
    hB1, hshape]
  have hz0 : 0 < z := by rw [hz]; linarith [mul_pos hl hB0]
  have hR0p : 0 < R0 := by
    by_contra hh; push Not at hh
    linarith only [mul_nonpos_of_nonneg_of_nonpos (by linarith only [hl, hkj, hJ] : (0 : ℝ) ≤ 1 + l) hh,
      sq_nonneg z, hl, hkj, hJ, hG0, hG0p, hh]
  have hQ : 0 < l + (j - k) := by linarith
  obtain ⟨M1, hM1d⟩ : ∃ M1, M1 = (M0 - μ) / (1 + μ) := ⟨_, rfl⟩
  have hM1 : M1 * (1 + μ) = M0 - μ := by rw [hM1d]; field_simp
  obtain ⟨T1, hT1⟩ : ∃ T1, T1 = (1 + l) * (c1 * z - R0) * M1 * ((M0 + B) - l * (1 - B))
      - c1 * (l + (j - k)) * G0 - (1 - (j - k)) * z * R0 := ⟨_, rfl⟩
  have fd := JGKCore.final_disc (l := l) (i := i) (j := j) (k := k) (Y := Y) (B := B) (M := M0)
    (μ := μ) (m := ν) (M1 := M1) (c0 := c0) (c1 := c1) (R0 := R0) (z := z) (G0 := G0)
    (det := det) (T1 := T1) hl hi hk0 hg hΔ hXY hdetpos hdet hh0 (by linarith only [hJ]) hB0 hB1
    (by rw [← hE]; exact cap) hkl hμ hsmall hshape (by rw [hc0, hE]) hν
    (by rw [hc1, hE]) (by rw [hR0, hE]; ring) (by rw [hz, hE]) hG0 hM1 hT1
  have hh19 : (c1 * G0 + R0 * V) * ((1 - (j - k)) * z + (l + (j - k)) * V)
      ≤ ((1 + l) * (c1 * z - R0) * M1 * (E - l * (1 - B))) * V := by rw [hM1d]; exact h19
  obtain ⟨s1, s2⟩ := JKCore.sq_disc (c0 := c1) (Q := l + (j - k)) (G0 := G0)
    (J := 1 - (j - k)) (z := z) (R0 := R0) (V := V)
    (W := (1 + l) * (c1 * z - R0) * M1 * (E - l * (1 - B))) hc1p hQ hG0p hJ hz0 hR0p hV hh19
  have hT1d : (1 + l) * (c1 * z - R0) * M1 * (E - l * (1 - B))
      - c1 * (l + (j - k)) * G0 - (1 - (j - k)) * z * R0 = T1 := by rw [hT1, hE]
  rw [hT1d] at s1 s2
  rcases fd with h | h
  · linarith only [s1, h]
  · linarith only [s2, h]

/-- The `j > k` closer of `P11d.Inputs`. -/
theorem gt_case {g X Y i j k a b c d e f p q r w s t : ℝ}
    (D : Inputs g X Y i j k a b c d e f p q r w s t) (hu : X + i = 1) (hkj : k < j) : False := by
  have hX : X = 1 - i := by linarith
  subst hX
  obtain ⟨l, hl⟩ : ∃ l, l = g + i := ⟨_, rfl⟩
  have hg' : g = l - i := by linarith
  subst hg'
  have hf := D.hf
  have hC5 : 0 < e + f - (1 - d) := by linarith [D.hbe, D.he, D.hfbe]
  have hlp : 0 < l := by linarith [D.hg, D.hi]
  have hi1 : i < 1 := by linarith [D.hX]
  have hΔ0' : 0 < (l - i) * (1 - i) - i ^ 2 := by linarith only [D.hgX]
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (l - i) * (1 - i) - i ^ 2 := ⟨_, rfl⟩
  have hΔ0 : 0 < Δ := by rw [hΔ]; exact hΔ0'
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (j + l * k) / Δ := ⟨_, rfl⟩
  have hμΔ : μ * Δ = j + l * k := by rw [hμ]; field_simp
  obtain ⟨det, hdet⟩ : ∃ det, det = (l - i) * ((1 - i) * Y - k ^ 2) - i ^ 2 * Y - 2 * i * j * k
      - j ^ 2 * (1 - i) := ⟨_, rfl⟩
  have hdet0 : 0 < det := by rw [hdet]; linarith [D.hdet]
  obtain ⟨u, hu'⟩ : ∃ u, u = (1 - s) / t := ⟨_, rfl⟩
  have hut : 1 - s = t * u := by rw [hu']; field_simp [D.ht.ne']
  obtain ⟨y, hy'⟩ : ∃ y, y = f / (e + f - (1 - d)) := ⟨_, rfl⟩
  have hy : y * (e + f - (1 - d)) = f := by rw [hy']; field_simp
  obtain ⟨E, hE'⟩ : ∃ E, E = e / f := ⟨_, rfl⟩
  obtain ⟨B, hB'⟩ : ∃ B, B = (1 - d) / f := ⟨_, rfl⟩
  obtain ⟨v, hv'⟩ : ∃ v, v = u / f := ⟨_, rfl⟩
  have hE : e = f * E := by rw [hE']; field_simp
  have hB : 1 - d = f * B := by rw [hB']; field_simp
  have hv : u = f * v := by rw [hv']; field_simp
  have hEp : 0 < E := by rw [hE']; exact div_pos D.he hf
  obtain ⟨M0, hM0⟩ : ∃ M0, M0 = E - B := ⟨_, rfl⟩
  have hM0p : 0 < M0 + 1 := by
    have : 0 < f * (M0 + 1) := by
      have : f * (M0 + 1) = e - (1 - d) + f := by rw [hM0, hE, hB]; ring
      rw [this]; linarith [D.hebe]
    exact pos_of_mul_pos_right this hf.le
  obtain ⟨ν, hν'⟩ : ∃ ν, ν = ((Y + k) * i + ((1 - i) + k) * j) / ((1 - i) * Y - k ^ 2) :=
    ⟨_, rfl⟩
  have hν : ν * ((1 - i) * Y - k ^ 2) = (Y + k) * i + ((1 - i) + k) * j := by
    rw [hν']; exact div_mul_cancel₀ _ D.hXY.ne'
  have hcap : 1 + (1 - (1 - d)) * ν ≤ e + f := by
    have h1 : d * ((Y + k) * i + ((1 - i) + k) * j) ≤ (e + f - 1) * ((1 - i) * Y - k ^ 2) :=
      D.cap126
    have h2 : (1 - (1 - d)) * ν * ((1 - i) * Y - k ^ 2) ≤
        (e + f - 1) * ((1 - i) * Y - k ^ 2) := by
      have : (1 - (1 - d)) * ν * ((1 - i) * Y - k ^ 2) =
          d * ((Y + k) * i + ((1 - i) + k) * j) := by rw [mul_assoc, hν]; ring
      linarith
    have := le_of_mul_le_mul_right h2 D.hXY
    linarith
  have hν0 : 0 ≤ ν := by
    have h1 : 0 < 1 - i := by linarith
    have : 0 ≤ ν * ((1 - i) * Y - k ^ 2) := by
      rw [hν]
      have := mul_nonneg (add_nonneg h1.le D.hk) D.hj
      have := mul_nonneg (add_nonneg D.hY.le D.hk) D.hi
      linarith
    exact (mul_nonneg_iff_of_pos_right D.hXY).1 this
  have h1ν : 0 < 1 + ν := by linarith
  have h1ν' : (1 + ν) ≠ 0 := h1ν.ne'
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = E + 1 - (M0 + 1) * ν / (1 + ν) := ⟨_, rfl⟩
  have hc1' : c1 * (1 + ν) = E + 1 + B * ν := by rw [hc1, hM0]; field_simp; ring
  have hc1f : 1 ≤ c1 * f := by
    have e1 : c1 * f * (1 + ν) = e + f + (1 - d) * ν := by
      rw [hE, hB]; linear_combination f * hc1'
    have e2 : 1 * (1 + ν) ≤ c1 * f * (1 + ν) := by rw [e1]; linarith [hcap]
    exact le_of_mul_le_mul_right e2 h1ν
  have hB0 : 0 < B := by
    have : 0 < f * B := by rw [← hB]; linarith [D.hbe]
    exact pos_of_mul_pos_right this hf.le
  have hc1p : 0 < c1 := by
    have : 0 < c1 * (1 + ν) := by rw [hc1']; linarith only [mul_nonneg hB0.le hν0, hEp, hB0, hν0]
    exact (mul_pos_iff_of_pos_right h1ν).1 this
  have hy0 : 0 < y := by
    by_contra hh; push Not at hh
    have := mul_nonpos_of_nonpos_of_nonneg hh hC5.le
    linarith
  have hΔl : Δ ≤ l := by rw [hΔ]; linarith [mul_nonneg hlp.le D.hi, D.hi]
  have hμpos : 0 < μ := by
    have : 0 < μ * Δ := by rw [hμΔ]; linarith [mul_nonneg hlp.le D.hk, D.hk]
    exact (mul_pos_iff_of_pos_right hΔ0).1 this
  have hμ0 : 0 ≤ μ := hμpos.le
  have hcap4' : μ * c ≤ b - (1 - a) := by
    by_contra hh; push Not at hh
    have e : μ * c * Δ = c * (j + l * k) := by linear_combination c * hμΔ
    have := mul_lt_mul_of_pos_right hh hΔ0
    have h4 : c * (j + l * k) ≤ (b - (1 - a)) * Δ := by rw [hΔ]; linarith only [D.cap4]
    linarith
  have hlμ : j - k ≤ l * μ := by
    have : Δ * μ ≤ l * μ := mul_le_mul_of_nonneg_right hΔl hμ0
    linarith [mul_nonneg hlp.le D.hk, D.hk]
  have hc0f' := JKCore.c0_ge_inv (i := i) (j := j) (k := k) (X := 1 - i) (Y := Y) (E := E)
    (B := B) (M0 := M0) (ν := ν) (e := e) (f := f) (bt := 1 - d) hf (by rw [hE]; ring)
    (by rw [hB]; ring) rfl D.hi hi1 D.hj D.hk D.hY D.hXY hν hM0 hM0p hcap
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = E + 1 - i * (M0 + 1) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (1 - d) ^ 2 * (l - i) + e ^ 2 * (1 - i) + f ^ 2 * Y
      + 2 * (1 - d) * e * i + 2 * (1 - d) * f * j - 2 * e * f * k := ⟨_, rfl⟩
  have hPN : (s + t) * R ≤ e + l * (1 - d) + f * (j - k) := by rw [hR]; linarith only [D.pn]
  have hTR : (1 + l) * b ≤ (l - (l + (j - k)) * y) * (b + c - (1 - a)) := by
    have h1 : (1 + l) * b * (e + f - (1 - d)) ≤
        (b + c - (1 - a)) * (l * (e + f - (1 - d)) - (l + (j - k)) * f) := by
      linarith only [D.tr]
    have h2 : (1 + l) * b * (e + f - (1 - d)) ≤
        ((l - (l + (j - k)) * y) * (b + c - (1 - a))) * (e + f - (1 - d)) := by
      have : ((l - (l + (j - k)) * y) * (b + c - (1 - a))) * (e + f - (1 - d)) =
          (b + c - (1 - a)) * (l * (e + f - (1 - d)) - (l + (j - k)) * f) := by
        linear_combination (-(b + c - (1 - a)) * (l + (j - k))) * hy
      linarith only [h1, this]
    exact le_of_mul_le_mul_right h2 hC5
  have hP := SingleJK.scaled_premises (l := l) (i := i) (j := j) (k := k) (Y := Y) (a := a)
    (b := b) (c := c) (d := d) (e := e) (f := f) (p := p) (q := q) (r := r) (s := s) (t := t)
    (w := w) (u := u) (y := y) (μ := μ) (Δ := Δ) (det := det) (E := E) (B := B) (v := v)
    (R := R) (c0 := c1) hlp D.hi D.hj D.hk (by linarith only [D.hji]) hΔ hΔ0 hμΔ hdet hdet0
    (by linarith only [D.hal]) D.hb D.hc (by linarith only [D.hbe]) D.hp D.hcal D.hebe D.hfbe D.hq1
    D.hr1 D.hs D.ht D.ht1 D.hst D.ep D.eq D.er hut D.hw0 D.hw hy
    (by rw [hΔ]; linarith only [D.cap4])
    (by linarith only [D.a20]) D.k8 (by linarith only [D.t8]) D.f2 hTR hR hPN hE hB hv hc1f
  obtain ⟨-, hB1, hMp, hv1, hVp, hJ, -, -, hG0, hQ, hkμ, -, h19⟩ := hP
  have hkl : k < l := by
    have hC4 : 0 < b + c - (1 - a) := by linarith only [mul_nonneg hμ0 D.hc.le, D.hc, hcap4', hμ0]
    have hTb : b < l * (c - (1 - a)) := by
      have h1 : 0 < (l + (j - k)) * y * (b + c - (1 - a)) :=
        mul_pos (mul_pos hQ hy0) hC4
      linarith only [hTR, h1]
    have : k * c < l * c := by
      linarith only [mul_le_mul_of_nonneg_right hkμ D.hc.le, D.hal, mul_pos hlp D.hal, hcap4', hTb,
        hkμ, hlp]
    exact lt_of_mul_lt_mul_right this D.hc.le
  obtain ⟨hsm, hsh⟩ := gt_shape_of (l := l) (j := j) (k := k) (μ := μ) (a := a) (b := b)
    (c := c) (d := d) (e := e) (f := f) (p := p) (q := q) (r := r) (s := s) (t := t) (w := w)
    (u := u) (y := y) (E := E) (B := B) (v := v) hlp hkj hlμ hμpos hf D.hal D.hc D.hp D.hebe
    D.hs D.ht D.hq1 D.ep D.eq D.er hut D.hw hy hcap4' (by linarith only [D.a20]) (by linarith only [D.t8])
    hTR hE hB hv hv1 hVp hJ hMp
  have hcap7 : E * ((Y + j) * i + ((l - i) + j) * k) ≤ (1 - B) * ((l - i) * Y - j ^ 2) := by
    have := JKCore.cap7_scaled (e := e) (f := f) (bt := 1 - d) (E := E) (B := B) (i := i)
      (j := j) (k := k) (Y := Y) (l := l) (δ := 1 - B) hf (by rw [hE]; ring)
      (by rw [hB]; ring) rfl (by linarith only [D.cap5])
    exact this
  exact gt_final (l := l) (i := i) (j := j) (k := k) (Y := Y) (E := E) (B := B) (μ := μ)
    (R0 := E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y)
    (z := E + l * B + (j - k))
    (G0 := (1 + l) * (E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y)
      - (E + l * B + (j - k)) ^ 2)
    (det := det) (c0 := c0) (c1 := c1) (M0 := M0) (V := (E + l * B + (j - k)) - (1 + l) * v)
    (ν := ν) hlp D.hi D.hk D.hg D.hXY hkj hJ hB0 hB1 hkl hM0 hμpos hΔ0'
    (by rw [← hΔ]; exact hμΔ) (by rw [hM0]; exact hsm) (by rw [hM0]; exact hsh) rfl rfl rfl
    hdet hdet0 hc0 hν hc1 hcap7 hVp hG0 hc1p (by rw [hM0]; exact h19)

end Minimality.LeafB.P11d
