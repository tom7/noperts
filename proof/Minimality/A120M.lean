module

public import Minimality.A103e
public import Minimality.A120L

@[expose] public section

set_option autoImplicit false

namespace Minimality.A120M

/-- scalar (Gram-normalised) hypotheses of A120 (1)-(3), `k > j >= 0`, `d < 1`, `q < e` -/
structure Sc120 (g i j k y p q r d e f s t a b c m h U V δ μ u0 v0 : ℝ) : Prop where
  hi : 0 ≤ i
  hj : 0 ≤ j
  hkj : j < k
  hY2 : 0 < y - k ^ 2
  hW : 0 < g - i ^ 2
  hΔ : 0 < g * y - j ^ 2
  hp0 : 0 < p
  hp1 : p < 1
  hq0 : 0 < q
  hq1 : q ≤ 1
  hr0 : 0 < r
  hr1 : r < 1
  hd0 : 0 < d
  hd1 : d < 1
  he0 : 0 < e
  hf0 : 0 < f
  hfr : f < r
  hde : 1 < d + e
  hs : 0 < s
  ht : 0 < t
  hb : 0 < b
  hc : 0 < c
  ha : a < 1
  hm : 0 < m
  hh : 0 < h
  hmh : m + h = q + r - 1
  ort : m * (1 + k) = p * (i - j) + h * (y + k)
  h5a : (p + h) * b ≤ m * (a + c - 1)
  h5b : (p + m) * f ≤ h * (d + e - 1)
  e1 : 1 - p = s * (1 - a) + t * (1 - d)
  e2 : q = s * b + t * e
  e3 : r = s * c + t * f
  cap1 : 1 - a + c * μ ≤ b
  hμ : μ * (g - i ^ 2) = (1 + i) * j + (g + i) * k
  cap2 : 1 - d + e * (u0 + v0) ≤ f
  hu0 : u0 * (g * y - j ^ 2) = i * y + j * k
  hv0 : v0 * (g * y - j ^ 2) = g * k + i * j
  hA : p * (g + i) + (k - j) * δ ≤ (1 + i) * ((q + r - 1) - δ)
  hδ : δ * (d + e + f - 1) = (p + (q + r - 1)) * f
  hB5 : (1 - e - f) * (y - k ^ 2) + d * ((y + k) * i + (1 + k) * j) ≤ 0
  hG : (p - 1) * p * g + ((p - 1) * q + q * p) * (-i) + ((p - 1) * (r - 1) + r * p) * (-j) + q ^ 2 +
    (q * (r - 1) + r * q) * (-k) + r * (r - 1) * y ≤ 0
  hP5 : (d - 1) * (p * g + (q - 1) * (-i) + r * (-j)) + e * (p * (-i) + (q - 1) * 1 + r * (-k)) +
    f * (p * (-j) + (q - 1) * (-k) + r * y) ≤ 0
  hA0 : 0 < p * g + (1 - q) * i - r * j
  i5 : p * (g * k + i * j) ≤ q * (i * k + j)
  hdγ : e * (1 + i) < d * (g + i)
  hqe : q < e

section
variable {g i j k y p q r d e f s t a b c m h U V δ μ u0 v0 : ℝ}
  (S : Sc120 g i j k y p q r d e f s t a b c m h U V δ μ u0 v0)
include S

private theorem basic : 0 < g ∧ 0 < y ∧ 0 < k ∧ 0 < d + e + f - 1 ∧ 0 < q + r - 1 ∧ 0 < δ ∧ 0 < v0 ∧ 0 ≤ u0 ∧
    g * u0 - j * v0 = i ∧ y * v0 - j * u0 = k ∧ 0 ≤ μ := by
  have hi := S.hi; have hj := S.hj; have hW := S.hW; have hY2 := S.hY2; have hΔ := S.hΔ
  have hg : 0 < g := by linarith [sq_nonneg i]
  have hy : 0 < y := by linarith [sq_nonneg k]
  have hk : 0 < k := lt_of_le_of_lt hj S.hkj
  have hD : 0 < d + e + f - 1 := by linarith [S.hde, S.hf0]
  have hK : 0 < q + r - 1 := by linarith [S.hmh, S.hm, S.hh]
  have hδ0 : 0 < δ := by
    have : 0 < δ * (d + e + f - 1) := by
      rw [S.hδ]; exact mul_pos (by linarith [S.hp0]) S.hf0
    exact pos_of_mul_pos_left this hD.le
  have hv : 0 < v0 := by
    have : 0 < v0 * (g * y - j ^ 2) := by rw [S.hv0]; positivity
    exact pos_of_mul_pos_left this hΔ.le
  have hu : 0 ≤ u0 := by
    have : 0 ≤ u0 * (g * y - j ^ 2) := by rw [S.hu0]; positivity
    exact nonneg_of_mul_nonneg_left this hΔ
  refine ⟨hg, hy, hk, hD, hK, hδ0, hv, hu, ?_, ?_, ?_⟩
  · apply mul_right_cancel₀ hΔ.ne'
    linear_combination g * S.hu0 - j * S.hv0
  · apply mul_right_cancel₀ hΔ.ne'
    linear_combination y * S.hv0 - j * S.hu0
  · have : 0 ≤ μ * (g - i ^ 2) := by rw [S.hμ]; positivity
    exact nonneg_of_mul_nonneg_left this hW

/-- (T2) `δ <= h` (the second foot sign) -/
private theorem delta_lt_h : δ ≤ h := by
  obtain ⟨hg, hy, hk, hD, hK, hδ0, -⟩ := basic S
  have h1 := S.h5b
  have h2 := S.hδ
  have hm := S.hmh
  have : δ * (d + e + f - 1) ≤ h * (d + e + f - 1) := by
    nlinarith only [S.hf0, S.hp0, h1, h2, hm]
  exact le_of_mul_le_mul_right this hD

/-- `p i < K`, `0 < q - p i` -/
private theorem pi_lt : p * i < q + r - 1 ∧ 0 < q - p * i := by
  obtain ⟨hg, hy, hk, hD, hK, hδ0, -⟩ := basic S
  have hi := S.hi
  have hW := S.hW
  have hA := S.hA
  have h1 : p * i * (1 + i) < (q + r - 1) * (1 + i) := by
    linarith only [mul_pos S.hp0 hW, mul_nonneg (sub_nonneg.2 S.hkj.le) hδ0.le,
      mul_pos (by linarith : (0:ℝ) < 1 + i) hδ0, hi, hA, hW, hδ0]
  have h2 : p * i < q + r - 1 := lt_of_mul_lt_mul_right h1 (by linarith)
  exact ⟨h2, by linarith [S.hr1]⟩

/-- (T1) `b0 μ ≥ (p+q) k` -/
private theorem b0mu : (p + q) * k ≤ (q - p * i) * μ := by
  obtain ⟨hg, hy, hk, hD, hK, hδ0, -⟩ := basic S
  obtain ⟨-, hb0⟩ := pi_lt S
  have hi := S.hi; have hW := S.hW; have hj := S.hj
  have i5 := S.i5
  have h1 : p * (g - i ^ 2) * k ≤ (q - p * i) * (j + i * k) := by linarith
  have key : (g - i ^ 2) * ((q - p * i) * μ) = (q - p * i) * ((1 + i) * (j + i * k) + (g - i ^ 2) * k) := by
    linear_combination (q - p * i) * S.hμ
  have h2 : (g - i ^ 2) * ((p + q) * k) ≤ (g - i ^ 2) * ((q - p * i) * μ) := by
    rw [key]
    linarith only [mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 1 + i)]
  exact le_of_mul_le_mul_left h2 hW

/-- (T3) strengthened `shape_103e` -/
private theorem shape120 : (p + h) * μ * r + h * (1 - q) < p * (p + m + h - 1) := by
  obtain ⟨hg, hy, hk, hD, hK, hδ0, hv, hu, -, -, hμ0⟩ := basic S
  have hp := S.hp0; have hr1 := S.hr1; have hq1 := S.hq1; have hs := S.hs; have ht := S.ht
  have hb := S.hb; have hc := S.hc; have hf := S.hf0; have ha := S.ha; have hm := S.hm
  have hh := S.hh; have hmh := S.hmh; have he := S.he0; have hr0 := S.hr0
  have hν : 0 ≤ u0 + v0 := by linarith
  have cap1 := S.cap1; have cap2 := S.cap2; have h5a := S.h5a; have h5b := S.h5b
  have e1 := S.e1; have e2 := S.e2; have e3 := S.e3
  have hn : 0 < p + m + h := by linarith
  have k1 : (p + m + h) * (1 - a) ≤ (m - (p + h) * μ) * c := by
    linarith only [mul_le_mul_of_nonneg_left cap1 (by linarith only [hp, hh] : 0 ≤ p + h), hp, hh, h5a,
      cap1]
  have br1 : 0 < m - (p + h) * μ := by
    by_contra hc'
    push Not at hc'
    have : (m - (p + h) * μ) * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc' hc.le
    linarith [mul_pos hn (sub_pos.2 ha)]
  have k2 : (p + m + h) * (1 - d) ≤ (h - (p + m) * (u0 + v0)) * e := by
    linarith [mul_le_mul_of_nonneg_left cap2 (by linarith only [hp, hm] : 0 ≤ p + m)]
  have T1 := mul_le_mul_of_nonneg_left k1 hs.le
  have T2 := mul_le_mul_of_nonneg_left k2 ht.le
  have E0 : (p + m + h) * (1 - p) = s * ((p + m + h) * (1 - a)) + t * ((p + m + h) * (1 - d)) := by
    linear_combination (p + m + h) * e1
  have hsc : s * c = r - t * f := by linarith
  have hte : t * e = q - s * b := by linarith
  have E : (p + m + h) * (1 - p) ≤ (m - (p + h) * μ) * (r - t * f) + (h - (p + m) * (u0 + v0)) * (q - s * b) := by
    rw [← hsc, ← hte]; linarith [T1, T2, E0]
  have t1 : 0 < m * (1 - r) := mul_pos hm (by linarith)
  have t3 : 0 < (m - (p + h) * μ) * (t * f) := mul_pos br1 (mul_pos ht hf)
  have t4 : 0 < h * (s * b) := mul_pos hh (mul_pos hs hb)
  have t5 : 0 ≤ (p + m) * (u0 + v0) * (t * e - 0) := by
    have : 0 ≤ t * e := (mul_pos ht he).le
    simpa using mul_nonneg (mul_nonneg (by linarith : 0 ≤ p + m) hν) this
  have hq' : q = 1 + (m + h) - r := by linarith only [hmh]
  have t5' : 0 ≤ (p + m) * (u0 + v0) * (q - s * b) := by rw [← hte]; simpa using t5
  have id : p * (p + m + h - 1) - (p + h) * μ * r - h * (1 - q) =
      ((m - (p + h) * μ) * (r - t * f) + (h - (p + m) * (u0 + v0)) * (q - s * b) - (p + m + h) * (1 - p)) +
      m * (1 - r) + (m - (p + h) * μ) * (t * f) + h * (s * b) +
      (p + m) * (u0 + v0) * (q - s * b) := by rw [hq']; ring
  linarith [E, t1, t3, t4, t5', id]

private theorem n_gt_one : 1 < p + (q + r - 1) ∧ r * μ < p + (q + r - 1) - 1 := by
  obtain ⟨hg, hy, hk, hD, hK, hδ0, hv, hu, -, -, hμ0⟩ := basic S
  have hsh := shape120 S
  have hh := S.hh; have hp := S.hp0; have hmh := S.hmh
  have hq := S.hq1
  have h1 : 0 ≤ (p + h) * μ * r := by have := S.hr0; positivity
  have h2 : 0 ≤ h * (1 - q) := mul_nonneg hh.le (by linarith)
  have hn : 1 < p + (q + r - 1) := by
    have : 0 < p * (p + m + h - 1) := by linarith
    have := pos_of_mul_pos_right this hp.le
    linarith
  refine ⟨hn, ?_⟩
  have : p * (r * μ) < p * (p + (q + r - 1) - 1) := by
    have e : p * (p + m + h - 1) = p * (p + (q + r - 1) - 1) := by rw [← hmh]; ring
    have h3 : p * (r * μ) ≤ (p + h) * μ * r := by
      have : 0 ≤ h * (μ * r) := mul_nonneg hh.le (mul_nonneg hμ0 S.hr0.le)
      linarith
    linarith
  exact lt_of_mul_lt_mul_left this hp.le

/-- (5) and `n c0 < n - 1`, `0 < c0 < 1` -/
private theorem c0_facts (c0 : ℝ) (hc0 : c0 * (q - p * i) = r * k) :
    0 < c0 ∧ c0 < 1 ∧ (p + δ) * ((p + (q + r - 1)) * c0 + (1 - q)) < p ^ 2 ∧
      (p + (q + r - 1)) * c0 < p + (q + r - 1) - 1 := by
  obtain ⟨hg, hy, hk, hD, hK, hδ0, hv, hu, -, -, hμ0⟩ := basic S
  obtain ⟨-, hb0⟩ := pi_lt S
  have hb := b0mu S
  have hsh := shape120 S
  obtain ⟨hn1, -⟩ := n_gt_one S
  have hδh := delta_lt_h S
  have hp := S.hp0; have hr0 := S.hr0; have hmh := S.hmh; have hq1 := S.hq1; have hr1 := S.hr1
  have hc00 : 0 < c0 := by
    have : 0 < c0 * (q - p * i) := by rw [hc0]; positivity
    exact pos_of_mul_pos_left this hb0.le
  -- (p+q) c0 <= mu r
  have h1 : (p + q) * c0 ≤ μ * r := by
    have : (q - p * i) * ((p + q) * c0) ≤ (q - p * i) * (μ * r) := by
      have e : (q - p * i) * ((p + q) * c0) = (p + q) * (r * k) := by rw [← hc0]; ring
      rw [e]; linarith only [mul_le_mul_of_nonneg_right hb hr0.le]
    exact le_of_mul_le_mul_left this hb0
  have hn : p + (q + r - 1) ≤ p + q := by linarith
  have h2 : (p + δ) * μ * r ≤ (p + h) * μ * r := by
    have : 0 ≤ μ * r := mul_nonneg hμ0 hr0.le
    nlinarith only [hδh, this]
  have h3 : δ * (1 - q) ≤ h * (1 - q) := mul_le_mul_of_nonneg_right hδh (by linarith)
  have h4 : (p + δ) * ((p + q) * c0) ≤ (p + δ) * (μ * r) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h5 : (p + δ) * ((p + (q + r - 1)) * c0) ≤ (p + δ) * ((p + q) * c0) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn hc00.le) (by linarith)
  have hA' : (p + δ) * ((p + (q + r - 1)) * c0) + δ * (1 - q) < p * (p + (q + r - 1) - 1) := by
    have e : p * (p + m + h - 1) = p * (p + (q + r - 1) - 1) := by rw [← hmh]; ring
    linarith
  have h6 : p * ((p + (q + r - 1)) * c0) < p * (p + (q + r - 1) - 1) := by
    have : 0 ≤ δ * ((p + (q + r - 1)) * c0) := by positivity
    have : 0 ≤ δ * (1 - q) := mul_nonneg hδ0.le (by linarith)
    linarith
  have hnc := lt_of_mul_lt_mul_left h6 hp.le
  refine ⟨hc00, ?_, ?_, hnc⟩
  · by_contra hcc; push Not at hcc
    nlinarith only [hq1, hr1, hnc, hcc, hK, hr0, hn1]
  · linarith [mul_nonneg hp.le (sub_nonneg.2 hr1.le), mul_nonneg hδ0.le (sub_nonneg.2 hq1), mul_pos hp hp]

private theorem zF (F z w : ℝ) (hF : F * e = f) (hz : z * f = 1 - d) (hw : w * e = 1 - d) :
    0 < F ∧ 0 < z ∧ z < 1 ∧ 0 < w ∧ w = F * z := by
  obtain ⟨hg, hy, hk, hD, hK, hδ0, hv, hu, -⟩ := basic S
  have he := S.he0; have hf := S.hf0; have hd1 := S.hd1
  have hF0 : 0 < F := by
    have : 0 < F * e := by rw [hF]; exact hf
    exact pos_of_mul_pos_left this he.le
  have hz0 : 0 < z := by
    have : 0 < z * f := by rw [hz]; linarith
    exact pos_of_mul_pos_left this hf.le
  have hw0 : 0 < w := by
    have : 0 < w * e := by rw [hw]; linarith
    exact pos_of_mul_pos_left this he.le
  have hz1 : z < 1 := by
    have : z * f < 1 * f := by rw [hz]; linarith only [S.cap2, mul_pos he hv, mul_nonneg he.le hu]
    exact lt_of_mul_lt_mul_right this hf.le
  have hwz : w = F * z := by
    apply mul_right_cancel₀ he.ne'
    linear_combination hw - hz - z * hF
  exact ⟨hF0, hz0, hz1, hw0, hwz⟩

private theorem shape4 (F z w : ℝ) (hF : F * e = f) (hz : z * f = 1 - d) (hw : w * e = 1 - d) :
    p * (1 + i + F) < (q + r - 1) * (1 - w) ∧ δ * (1 + (F - w)) = (p + (q + r - 1)) * F ∧
      (1 + i) ^ 2 < (g + i) * (1 + (F - w)) := by
  obtain ⟨hF0, hz0, hz1, hw0, hwz⟩ := zF S F z w hF hz hw
  obtain ⟨hg, hy, hk, hD, hK, hδ0, hv, hu, -⟩ := basic S
  have he := S.he0; have hf := S.hf0; have hd0 := S.hd0; have hi := S.hi; have hj := S.hj
  have hp := S.hp0
  obtain ⟨X, hX⟩ : ∃ X, X = F - w := ⟨_, rfl⟩
  rw [← hX]
  have hX0 : 0 < X := by rw [hX, hwz]; nlinarith only [hF0, hz1]
  have hDX : d + e + f - 1 = e * (1 + X) := by rw [hX]; linear_combination (-1) * hF + hw
  obtain ⟨lam, hlam⟩ : ∃ lam, lam * (y - k ^ 2) = (y + k) * i + (1 + k) * j :=
    ⟨((y + k) * i + (1 + k) * j) / (y - k ^ 2), div_mul_cancel₀ _ S.hY2.ne'⟩
  have hlami : i ≤ lam := by
    have e1 : (lam - i) * (y - k ^ 2) = k * i + k ^ 2 * i + (1 + k) * j := by linear_combination hlam
    have : 0 ≤ (lam - i) * (y - k ^ 2) := by rw [e1]; positivity
    linarith [nonneg_of_mul_nonneg_left this S.hY2]
  have hB5' : 1 - e - f + d * lam ≤ 0 := by
    have e1 : (1 - e - f + d * lam) * (y - k ^ 2) =
        (1 - e - f) * (y - k ^ 2) + d * ((y + k) * i + (1 + k) * j) := by linear_combination d * hlam
    exact le_of_mul_le_mul_right (by rw [e1, zero_mul]; exact S.hB5) S.hY2
  have hd1i : d * (1 + i) ≤ e * (1 + X) := by
    linarith [mul_le_mul_of_nonneg_left hlami hd0.le]
  have hg1 : (1 + i) ^ 2 < (g + i) * (1 + X) := by
    have h1 := mul_lt_mul_of_pos_right S.hdγ (by linarith : (0:ℝ) < 1 + X)
    have h2 := mul_le_mul_of_nonneg_right hd1i (by linarith : (0:ℝ) ≤ 1 + i)
    have : d * (1 + i) ^ 2 < d * ((g + i) * (1 + X)) := by linarith
    exact lt_of_mul_lt_mul_left this hd0.le
  have hδX : δ * (1 + X) = (p + (q + r - 1)) * F := by
    apply mul_right_cancel₀ he.ne'
    linear_combination S.hδ - δ * hDX - (p + (q + r - 1)) * hF
  have h3 : p * (1 + i) < ((q + r - 1) - δ) * (1 + X) := by
    have hA := S.hA
    have h0 : 0 ≤ (k - j) * δ := mul_nonneg (sub_nonneg.2 S.hkj.le) hδ0.le
    have h1 : p * (g + i) ≤ (1 + i) * ((q + r - 1) - δ) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0:ℝ) ≤ 1 + X)
    have h4 : p * (1 + i) ^ 2 < p * ((g + i) * (1 + X)) := mul_lt_mul_of_pos_left hg1 hp
    have : (1 + i) * (p * (1 + i)) < (1 + i) * (((q + r - 1) - δ) * (1 + X)) := by linarith
    exact lt_of_mul_lt_mul_left this (by linarith)
  refine ⟨?_, hδX, hg1⟩
  rw [hX] at h3 hδX
  linarith

private theorem pK (F z w : ℝ) (hF : F * e = f) (hz : z * f = 1 - d) (hw : w * e = 1 - d) :
    p < q + r - 1 := by
  obtain ⟨h4, -⟩ := shape4 S F z w hF hz hw
  obtain ⟨hF0, hz0, hz1, hw0, hwz⟩ := zF S F z w hF hz hw
  have := S.hi; have := S.hp0
  linarith only [mul_nonneg S.hp0.le S.hi, mul_pos S.hp0 hF0,
    mul_pos (by linarith [S.hmh, S.hm, S.hh] : (0:ℝ) < q + r - 1) hw0, h4, hF0, hw0]

set_option maxHeartbeats 4000000 in
private theorem Zgt (F z w : ℝ) (hF : F * e = f) (hz : z * f = 1 - d) (hw : w * e = 1 - d) :
    q < r * y - p * g + (1 - q) * (k - i) + (r - p) * j := by
  obtain ⟨hF0, hz0, hz1, hw0, hwz⟩ := zF S F z w hF hz hw
  obtain ⟨h4, hδX, hg1⟩ := shape4 S F z w hF hz hw
  obtain ⟨hn1, hrμ⟩ := n_gt_one S
  obtain ⟨hpi, -⟩ := pi_lt S
  obtain ⟨hg, hy, hk, hD, hK, hδ0, hv, hu, hu', hy', hμ0⟩ := basic S
  have hpK := pK S F z w hF hz hw
  have hA := S.hA; have hp := S.hp0; have hi := S.hi; have hj := S.hj
  have hr0 := S.hr0; have hr1 := S.hr1; have hq1 := S.hq1; have he := S.he0
  have h0 : 0 ≤ (k - j) * δ := mul_nonneg (sub_nonneg.2 S.hkj.le) hδ0.le
  have hAK : (1 + i) * δ ≤ (1 + i) * (q + r - 1) - p * (g + i) := by linarith only [hA, h0]
  have key1 : (1 - r) * ((r * y - p * g + (1 - q) * (k - i) + (r - p) * j) - q) ≥
      (q + r - 1) * (p + (q + r - 1) - 1) + ((1 - r) ^ 2 - p * (p - (1 - q))) * i -
      r * (p * j + (q + r - 1) * k) + (1 - r) ^ 2 * (k - j) +
      (1 - p + (1 - r)) * ((1 + i) * (q + r - 1) - p * (g + i)) := by
    linarith only [S.hG]
  have hQ : p * j + (q + r - 1) * k ≤ μ * ((q + r - 1) - p * i) := by
    have e : (g - i ^ 2) * (μ * ((q + r - 1) - p * i) - (p * j + (q + r - 1) * k)) =
        (j + i * k) * ((1 + i) * (q + r - 1) - p * (g + i)) := by
      linear_combination ((q + r - 1) - p * i) * S.hμ
    have : 0 ≤ (g - i ^ 2) * (μ * ((q + r - 1) - p * i) - (p * j + (q + r - 1) * k)) := by
      rw [e]; apply mul_nonneg (by positivity) (by linarith only [hAK, mul_nonneg (by linarith only [hi] : (0:ℝ) ≤ 1 + i) hδ0.le])
    have := nonneg_of_mul_nonneg_right this S.hW
    linarith
  have s3 : r * (p * j + (q + r - 1) * k) < (p + (q + r - 1) - 1) * ((q + r - 1) - p * i) := by
    linarith only [mul_le_mul_of_nonneg_left hQ hr0.le, mul_lt_mul_of_pos_right hrμ (sub_pos.2 hpi)]
  have s4 : (1 - r) * ((r * y - p * g + (1 - q) * (k - i) + (r - p) * j) - q) >
      -((1 - r) * (p - (1 - r)) * i) + (1 - p + (1 - r)) * ((1 + i) * δ) := by
    have a1 := mul_le_mul_of_nonneg_left hAK (by linarith : (0:ℝ) ≤ 1 - p + (1 - r))
    have a2 : 0 ≤ (1 - r) ^ 2 * (k - j) := mul_nonneg (sq_nonneg _) (sub_nonneg.2 S.hkj.le)
    linarith only [key1, s3, a1, a2]
  -- positivity of the right side, multiplied by 1 + X
  obtain ⟨X, hX⟩ : ∃ X, X = F - w := ⟨_, rfl⟩
  rw [← hX] at hδX hg1
  have hX0 : 0 < X := by rw [hX, hwz]; linarith only [mul_pos hF0 (sub_pos.2 hz1)]
  have hXF : X ≤ F := by rw [hX]; linarith
  have hnu : e * (u0 + v0) ≤ e * X := by
    have := S.cap2
    have e1 : e * X = f - (1 - d) := by rw [hX]; linear_combination hF - hw
    linarith only [this, e1]
  have hnuX : u0 + v0 ≤ X := le_of_mul_le_mul_left hnu he
  have hiX : i ≤ g * X := by
    have h1 : i ≤ g * u0 := by linarith [hu', mul_nonneg hj hv.le]
    have h2 : g * u0 ≤ g * X := mul_le_mul_of_nonneg_left (by linarith : u0 ≤ X) hg.le
    linarith
  have h1 : p * i * (1 + X) ≤ (1 + i) * (q + r - 1) * F := by
    have a1 : i * (1 + X) ≤ (g + i) * X := by linarith [hiX]
    have a2 : p * (i * (1 + X)) ≤ p * ((g + i) * X) := mul_le_mul_of_nonneg_left a1 hp.le
    have a3 : p * (g + i) * X ≤ (1 + i) * ((q + r - 1) - δ) * X :=
      mul_le_mul_of_nonneg_right (by linarith) hX0.le
    have a4 : (1 + i) * ((q + r - 1) - δ) * X ≤ (1 + i) * (q + r - 1) * F := by
      have : 0 ≤ (1 + i) * δ * X := by positivity
      have b2 : (1 + i) * (q + r - 1) * X ≤ (1 + i) * (q + r - 1) * F :=
        mul_le_mul_of_nonneg_left hXF (by have := hK; positivity)
      linarith only [this, b2]
    linarith only [a2, a3, a4]
  have hfin : (1 - r) * (p - (1 - r)) * i ≤ (1 - p + (1 - r)) * ((1 + i) * δ) := by
    have b1 : (1 - r) * (p - (1 - r)) * i * (1 + X) ≤ (1 - r) * (1 + i) * (q + r - 1) * F := by
      have : (1 - r) * (p - (1 - r)) * i * (1 + X) ≤ (1 - r) * (p * i * (1 + X)) := by
        have : 0 ≤ (1 - r) * ((1 - r) * i * (1 + X)) := by
          have : 0 ≤ 1 - r := by linarith
          positivity
        linarith
      linarith only [this, mul_le_mul_of_nonneg_left h1 (by linarith only [hr1] : (0:ℝ) ≤ 1 - r)]
    have b2 : (1 - p + (1 - r)) * ((1 + i) * δ) * (1 + X) =
        (1 - p + (1 - r)) * (1 + i) * ((p + (q + r - 1)) * F) := by
      rw [← hδX]; ring
    have b3 : (1 - r) * (1 + i) * (q + r - 1) * F ≤ (1 - p + (1 - r)) * (1 + i) * ((p + (q + r - 1)) * F) := by
      have c1 : 0 ≤ (1 + i) * F := by positivity
      have c2 : (1 - r) * (q + r - 1) ≤ (1 - p + (1 - r)) * (p + (q + r - 1)) := by
        linarith only [mul_nonneg (sub_nonneg.2 S.hp1.le) hK.le, mul_nonneg (sub_nonneg.2 hr1.le) hp.le, mul_nonneg (sub_nonneg.2 S.hp1.le) hp.le]
      linarith only [mul_le_mul_of_nonneg_right c2 c1]
    have := le_of_mul_le_mul_right (by linarith only [b1, b2, b3] : (1 - r) * (p - (1 - r)) * i * (1 + X) ≤
      (1 - p + (1 - r)) * ((1 + i) * δ) * (1 + X)) (by linarith : (0:ℝ) < 1 + X)
    exact this
  have hpos : 0 < (1 - r) * ((r * y - p * g + (1 - q) * (k - i) + (r - p) * j) - q) := by
    linarith only [s4, hfin]
  exact sub_pos.1 (pos_of_mul_pos_right hpos (sub_nonneg.2 hr1.le))

private theorem wZ (F z w : ℝ) (hF : F * e = f) (hz : z * f = 1 - d) (hw : w * e = 1 - d) :
    w * (r * y - p * g + (1 - q) * (k - i) + (r - p) * j) ≤ 1 - q := by
  obtain ⟨hF0, hz0, hz1, hw0, hwz⟩ := zF S F z w hF hz hw
  obtain ⟨hg, hy, hk, hD, hK, hδ0, hv, hu, hu', hy', hμ0⟩ := basic S
  have hZ := Zgt S F z w hF hz hw
  have he := S.he0; have hq1 := S.hq1; have hi := S.hi
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = r * y - p * g + (1 - q) * (k - i) + (r - p) * j := ⟨_, rfl⟩
  rw [← hZd] at hZ ⊢
  have ident : (d - 1) * (p * g + (q - 1) * (-i) + r * (-j)) + e * (p * (-i) + (q - 1) * 1 + r * (-k)) +
      f * (p * (-j) + (q - 1) * (-k) + r * y) =
      (d + f - 1 - e * (u0 + v0)) * (p * g + (1 - q) * i - r * j) + (f - e * v0) * Z -
        e * (1 - q) * (1 - i * u0 - k * v0) := by
    rw [hZd]; linear_combination (e * p) * hu' + (e * r) * hy'
  have P5 := S.hP5
  rw [ident] at P5
  have t1 : 0 ≤ (d + f - 1 - e * (u0 + v0)) * (p * g + (1 - q) * i - r * j) :=
    mul_nonneg (by linarith [S.cap2]) S.hA0.le
  have t2 : e * w * Z ≤ (f - e * v0) * Z := by
    apply mul_le_mul_of_nonneg_right _ (by linarith [S.hq0])
    linarith only [S.cap2, mul_nonneg he.le hu, hw]
  have t3 : 0 ≤ e * (1 - q) * (i * u0 + k * v0) := by
    have : 0 ≤ 1 - q := by linarith
    positivity
  have : e * (w * Z) ≤ e * (1 - q) := by linarith
  exact le_of_mul_le_mul_left this he

private theorem wbound (F z w : ℝ) (hF : F * e = f) (hz : z * f = 1 - d) (hw : w * e = 1 - d) :
    q * (F * z) ≤ 1 - q := by
  obtain ⟨hF0, hz0, hz1, hw0, hwz⟩ := zF S F z w hF hz hw
  have h := wZ S F z w hF hz hw
  have hZ := Zgt S F z w hF hz hw
  rw [← hwz]
  linarith [mul_le_mul_of_nonneg_left hZ.le hw0.le]

private theorem nuX (F w X : ℝ) (hF : F * e = f) (hw : w * e = 1 - d) (hX : X = F - w) :
    u0 + v0 ≤ X := by
  have he := S.he0
  have hnu : e * (u0 + v0) ≤ e * X := by
    have := S.cap2
    have e1 : e * X = f - (1 - d) := by rw [hX]; linear_combination hF - hw
    linarith
  exact le_of_mul_le_mul_left hnu he

private theorem alpha_rel (F z u : ℝ) (hF : F * e = f) (hz : z * f = 1 - d) (hu : u * (d + e + f - 1) = f) :
    F * (1 - u * (1 - z)) = u ∧ (1 - u * (1 - z)) * (d + e + f - 1) = e := by
  obtain ⟨hg, hy, hk, hD, hK, hδ0, -⟩ := basic S
  have hαD : (1 - u * (1 - z)) * (d + e + f - 1) = e := by
    linear_combination (-(1 - z)) * hu + hz
  refine ⟨?_, hαD⟩
  apply mul_right_cancel₀ hD.ne'
  linear_combination F * hαD + hF - hu

private theorem delta_eq (u : ℝ) (hu : u * (d + e + f - 1) = f) : δ = (p + (q + r - 1)) * u := by
  obtain ⟨hg, hy, hk, hD, hK, hδ0, -⟩ := basic S
  apply mul_right_cancel₀ hD.ne'
  linear_combination S.hδ - (p + (q + r - 1)) * hu

private theorem delta_lt_r : δ < r := by
  have := delta_lt_h S
  have := S.hmh; have := S.hm; have := S.hq1
  linarith

set_option maxHeartbeats 4000000 in
theorem hPalpha (F z w u c0 : ℝ) (hF : F * e = f) (hz : z * f = 1 - d) (hw : w * e = 1 - d)
    (hu : u * (d + e + f - 1) = f) (hc0 : c0 * (q - p * i) = r * k) :
    p * (1 - u * (1 - z)) < q - (1 - c0) * ((1 - r) + δ) := by
  obtain ⟨hc00, hc01, -⟩ := c0_facts S c0 hc0
  obtain ⟨hF0, hz0, hz1, hw0, hwz⟩ := zF S F z w hF hz hw
  obtain ⟨h4, hδX, hg1⟩ := shape4 S F z w hF hz hw
  obtain ⟨-, hb0⟩ := pi_lt S
  obtain ⟨hg, hy, hk, hD, hK, hδ0, hv, hu0', -⟩ := basic S
  obtain ⟨-, hαD⟩ := alpha_rel S F z u hF hz hu
  have he := S.he0; have hp := S.hp0; have hi := S.hi; have hr0 := S.hr0
  obtain ⟨X, hX⟩ : ∃ X, X = F - w := ⟨_, rfl⟩
  rw [← hX] at hg1
  have hX0 : 0 < X := by rw [hX, hwz]; nlinarith only [hF0, hz1]
  have hDX : d + e + f - 1 = e * (1 + X) := by rw [hX]; linear_combination (-1) * hF + hw
  obtain ⟨α, hα⟩ : ∃ α, α = 1 - u * (1 - z) := ⟨_, rfl⟩
  rw [← hα] at hαD ⊢
  have hα0 : 0 < α := by
    have : 0 < α * (d + e + f - 1) := by rw [hαD]; exact he
    exact pos_of_mul_pos_left this hD.le
  have hα1 : α * (1 + X) = 1 := by
    apply mul_right_cancel₀ he.ne'
    linear_combination hαD - α * hDX
  have hg2 : (1 + i) ^ 2 * α < g + i := by
    have := mul_lt_mul_of_pos_left hg1 hα0
    nlinarith only [hαD, hg, hDX, hD, he, hg1, hi]
  have i5 := S.i5
  have hrk : r * (k - j) ≤ c0 * ((1 + i) * q - p * (g + i)) := by
    have e1 : k * ((1 + i) * q - p * (g + i)) - (q - p * i) * (k - j) = q * (i * k + j) - p * (g * k + i * j) := by
      ring
    have h1 : (q - p * i) * (r * (k - j)) ≤ r * k * ((1 + i) * q - p * (g + i)) := by
      linarith only [mul_nonneg hr0.le (sub_nonneg.2 i5)]
    have h2 : (q - p * i) * (r * (k - j)) ≤ (q - p * i) * (c0 * ((1 + i) * q - p * (g + i))) := by
      have : r * k * ((1 + i) * q - p * (g + i)) = (q - p * i) * (c0 * ((1 + i) * q - p * (g + i))) := by
        rw [← hc0]; ring
      linarith
    exact le_of_mul_le_mul_left h2 hb0
  have hA := S.hA
  have h0 : 0 ≤ (k - j) * δ := mul_nonneg (sub_nonneg.2 S.hkj.le) hδ0.le
  have hP1 : p * (g + i) + r * (k - j) ≤ (1 + i) * (q - (1 - c0) * ((1 - r) + δ)) := by
    have a1 : p * (g + i) ≤ (1 + i) * ((q + r - 1) - δ) := by linarith
    have a2 : 0 ≤ (1 + i) * q - p * (g + i) := by
      linarith only [mul_nonneg (by linarith only [hc00, hc01, hi] : (0:ℝ) ≤ 1 + i) hδ0.le,
        mul_nonneg (by linarith only [hc00, hc01, hi] : (0:ℝ) ≤ 1 + i) (by linarith only [S.hr1] : (0:ℝ) ≤ 1 - r),
        hc00, hc01, hi, hA, h0, hδ0]
    have a3 := mul_le_mul_of_nonneg_left a1 (by linarith : (0:ℝ) ≤ 1 - c0)
    linarith
  have hk0 : 0 ≤ r * (k - j) := mul_nonneg hr0.le (sub_nonneg.2 S.hkj.le)
  have h5 : p * ((1 + i) ^ 2 * α) < p * (g + i) := mul_lt_mul_of_pos_left hg2 hp
  have h6 : (1 + i) * (p * ((1 + i) * α)) < (1 + i) * (q - (1 - c0) * ((1 - r) + δ)) := by linarith
  have h7 := lt_of_mul_lt_mul_left h6 (by linarith)
  have h8 : p * α ≤ p * ((1 + i) * α) := by linarith only [mul_nonneg (mul_nonneg hp.le hα0.le) hi]
  linarith

set_option maxHeartbeats 4000000 in
private theorem h13 (F z w c0 : ℝ) (hF : F * e = f) (hz : z * f = 1 - d) (hw : w * e = 1 - d)
    (hc0 : c0 * (q - p * i) = r * k) :
    δ * (1 - z) < p * z → q * c0 * z ≤ (1 - z) * ((1 - q) + q * (F * z)) := by
  intro H12
  obtain ⟨hF0, hz0, hz1, hw0, hwz⟩ := zF S F z w hF hz hw
  obtain ⟨-, hb0⟩ := pi_lt S
  obtain ⟨hn1, -⟩ := n_gt_one S
  obtain ⟨hg, hy, hk, hD, hK, hδ0, hv, hu, hu', hy', hμ0⟩ := basic S
  have hpK := pK S F z w hF hz hw
  have hwZ := wZ S F z w hF hz hw
  have he := S.he0; have hp := S.hp0; have hi := S.hi; have hj := S.hj; have hr0 := S.hr0
  have hr1 := S.hr1; have hq1 := S.hq1; have hq0 := S.hq0; have hA := S.hA
  have hδK : δ < q + r - 1 := by linarith [delta_lt_h S, S.hmh, S.hm]
  have hn0 : 0 < p + (q + r - 1) := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = F - w := ⟨_, rfl⟩
  have hXe : X = F * (1 - z) := by rw [hX, hwz]; ring
  have hX0 : 0 < X := by rw [hXe]; apply mul_pos hF0; linarith
  have hnuX := nuX S F w X hF hw hX
  have hAd : p * (g + i) ≤ (1 + i) * ((q + r - 1) - δ) := by
    have h0 : 0 ≤ (k - j) * δ := mul_nonneg (sub_nonneg.2 S.hkj.le) hδ0.le
    linarith
  have hFn : F * ((p + (q + r - 1)) - δ) ≤ δ := by
    have e1 : F * ((p + (q + r - 1)) - δ) * (d + e + f - 1) = F * (p + (q + r - 1)) * (d + e - 1) := by
      linear_combination (-F) * S.hδ
    have e2 : δ * (d + e + f - 1) = (p + (q + r - 1)) * (F * e) := by rw [S.hδ, hF]
    have : F * ((p + (q + r - 1)) - δ) * (d + e + f - 1) ≤ δ * (d + e + f - 1) := by
      rw [e1, e2]
      linarith only [mul_nonneg (mul_pos hF0 hn0).le (sub_nonneg.2 S.hd1.le)]
    exact le_of_mul_le_mul_right this hD
  have hXn : X * ((p + (q + r - 1)) - δ) ≤ p * z := by
    have := mul_le_mul_of_nonneg_right hFn (by linarith : (0:ℝ) ≤ 1 - z)
    rw [hXe]; linarith only [this, H12]
  have hnδ : 0 < (p + (q + r - 1)) - δ := by linarith
  have a2 : (g + i) * X * ((p + (q + r - 1)) - δ) ≤ (1 + i) * ((q + r - 1) - δ) * z := by
    have b1 : p * ((g + i) * X * ((p + (q + r - 1)) - δ)) ≤
        (1 + i) * ((q + r - 1) - δ) * (X * ((p + (q + r - 1)) - δ)) := by
      have := mul_le_mul_of_nonneg_right hAd (by positivity : 0 ≤ X * ((p + (q + r - 1)) - δ))
      linarith only [this]
    have b2 : (1 + i) * ((q + r - 1) - δ) * (X * ((p + (q + r - 1)) - δ)) ≤
        (1 + i) * ((q + r - 1) - δ) * (p * z) :=
      mul_le_mul_of_nonneg_left hXn (by have : 0 ≤ (q + r - 1) - δ := by linarith
                                        positivity)
    have : p * ((g + i) * X * ((p + (q + r - 1)) - δ)) ≤ p * ((1 + i) * ((q + r - 1) - δ) * z) := by
      linarith only [b1, b2]
    exact le_of_mul_le_mul_left this hp
  have a3 : (g + i) * X * (p + (q + r - 1)) ≤ (1 + i) * (q + r - 1) := by
    have t1 := mul_le_mul_of_nonneg_left a2 hn0.le
    have t2 : (p + (q + r - 1)) * ((1 + i) * ((q + r - 1) - δ)) ≤ (1 + i) * (q + r - 1) * ((p + (q + r - 1)) - δ) := by
      linarith only [mul_nonneg (mul_nonneg (by linarith only [hn1, hpK, hi, hr1, hq1] : (0:ℝ) ≤ 1 + i) hδ0.le) hp.le]
    have t3 := mul_le_mul_of_nonneg_right t2 hz0.le
    have t4 : (1 + i) * (q + r - 1) * ((p + (q + r - 1)) - δ) * z ≤ (1 + i) * (q + r - 1) * ((p + (q + r - 1)) - δ) :=
      mul_le_of_le_one_right (by positivity) hz1.le
    have : (g + i) * X * (p + (q + r - 1)) * ((p + (q + r - 1)) - δ) ≤ (1 + i) * (q + r - 1) * ((p + (q + r - 1)) - δ) := by
      linarith only [t1, t3, t4]
    exact le_of_mul_le_mul_right this hnδ
  have hgX : g * X ≤ (q - p * i) + i := by
    have c1 : (1 + i) * (q + r - 1) ≤ (p + (q + r - 1)) * ((q - p * i) + i) := by
      linarith only [mul_nonneg hb0.le (sub_nonneg.2 hn1.le), hr1]
    have : g * X * (p + (q + r - 1)) ≤ ((q - p * i) + i) * (p + (q + r - 1)) := by
      linarith only [a3, c1, mul_nonneg (mul_nonneg hi hX0.le) hn0.le]
    exact le_of_mul_le_mul_right this hn0
  have hv0le : v0 * ((q - p * i) + i) ≤ X * (q - p * i) := by
    have h1 : i ≤ g * u0 := by linarith [hu', mul_nonneg hj hv.le]
    have h2 : i * X ≤ u0 * ((q - p * i) + i) := by
      have := mul_le_mul_of_nonneg_right h1 hX0.le
      linarith only [this, mul_le_mul_of_nonneg_left hgX hu]
    linarith only [h2, mul_le_mul_of_nonneg_right hnuX (add_nonneg hb0.le hi)]
  have hT : p * g + (1 - q) * i + (p - r) * j - (1 - q) * k ≤ (q - p * i) + i := by
    have a1 : p * g ≤ q + (q - p) * i := by
      have := mul_le_mul_of_nonneg_left (by linarith : (q + r - 1) - δ ≤ q) (by linarith : (0:ℝ) ≤ 1 + i)
      linarith only [hAd, this]
    have hpr : (p - r) * j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hj
    have hqk : 0 ≤ (1 - q) * k := mul_nonneg (by linarith) hk.le
    linarith only [a1, hpr, hqk]
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = r * y - p * g + (1 - q) * (k - i) + (r - p) * j := ⟨_, rfl⟩
  rw [← hZd] at hwZ
  obtain ⟨M, hM⟩ : ∃ M, M = (q - p * i) + i := ⟨_, rfl⟩
  rw [← hM] at hgX hv0le hT
  have hM0 : q ≤ M := by rw [hM]; linarith only [mul_nonneg (sub_nonneg.2 S.hp1.le) hi]
  have hMpos : 0 < M := by linarith
  have e1 : r * y = Z + (p * g + (1 - q) * i + (p - r) * j - (1 - q) * k) := by rw [hZd]; ring
  have hyv : k ≤ y * v0 := by linarith only [hy', mul_nonneg hj hu]
  have s1 : r * k * w ≤ r * (y * v0) * w := by
    have := mul_le_mul_of_nonneg_left hyv hr0.le
    exact mul_le_mul_of_nonneg_right this hw0.le
  have s2 : r * (y * v0) * w ≤ v0 * ((1 - q) + M * w) := by
    have : r * y * w ≤ (1 - q) + M * w := by
      rw [e1]
      linarith only [hwZ, mul_le_mul_of_nonneg_right hT hw0.le]
    linarith only [mul_le_mul_of_nonneg_left this hv.le]
  have s3 : M * (r * k * w) ≤ X * (q - p * i) * ((1 - q) + M * w) := by
    have hpos : 0 ≤ (1 - q) + M * w := by positivity
    linarith only [mul_le_mul_of_nonneg_left (s1.trans s2) hMpos.le, mul_le_mul_of_nonneg_right hv0le hpos]
  have s4 : M * (q * (r * k * w)) ≤ M * (X * (q - p * i) * (q * w + (1 - q))) := by
    have := mul_le_mul_of_nonneg_left s3 hq0.le
    have h5 : 0 ≤ X * (q - p * i) * ((M - q) * (1 - q)) :=
      mul_nonneg (mul_nonneg hX0.le hb0.le) (mul_nonneg (by linarith) (by linarith))
    linarith only [this, h5]
  have s5 := le_of_mul_le_mul_left s4 hMpos
  have s6 : q * c0 * w * (q - p * i) ≤ X * (q - p * i) * (q * w + (1 - q)) := by
    have : q * c0 * w * (q - p * i) = q * (r * k * w) := by rw [← hc0]; ring
    linarith
  have s7 := le_of_mul_le_mul_right (by linarith : q * c0 * w * (q - p * i) ≤ (X * (q * w + (1 - q))) * (q - p * i)) hb0
  rw [hXe, hwz] at s7
  have s8 : F * (q * c0 * z) ≤ F * ((1 - z) * ((1 - q) + q * (F * z))) := by linarith [s7]
  exact le_of_mul_le_mul_left s8 hF0

private theorem ineq10_scalar (F z w u c0 : ℝ) (hF : F * e = f) (hz : z * f = 1 - d) (hw : w * e = 1 - d)
    (hu : u * (d + e + f - 1) = f) (hc0 : c0 * (q - p * i) = r * k) :
    (q - (1 - c0) * ((1 - r) + δ)) * (r - q * F) * (1 + u * z) < q * (r - δ) := by
  obtain ⟨hc00, hc01, h5, -⟩ := c0_facts S c0 hc0
  obtain ⟨hF0, hz0, hz1, hw0, hwz⟩ := zF S F z w hF hz hw
  obtain ⟨hn1, -⟩ := n_gt_one S
  obtain ⟨hg, hy, hk, hD, hK, hδ0, -⟩ := basic S
  have hu0 : 0 < u := by
    have : 0 < u * (d + e + f - 1) := by rw [hu]; exact S.hf0
    exact pos_of_mul_pos_left this hD.le
  obtain ⟨hα, -⟩ := alpha_rel S F z u hF hz hu
  exact Minimality.A120L.ineq10 (n := p + (q + r - 1)) (by ring) S.hp0 (pK S F z w hF hz hw) S.hq1 S.hr1 hz0 hz1
    hF0 hu0 (delta_eq S u hu) hα hn1 hc01 h5 (wbound S F z w hF hz hw) (h13 S F z w c0 hF hz hw hc0)
    (hPalpha S F z w u c0 hF hz hw hu hc0) (delta_lt_r S)

end

section Geo
open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.Sym
open Minimality.B17 Minimality.Res236K
open Minimality.A59 Minimality.A46 Minimality.A88 Minimality.A65 Minimality.A95 Minimality.T24.ViewGen
open Minimality.A97 Minimality.A66 Minimality.A99
open Minimality.A103 Minimality.A103c Minimality.A103e

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

set_option maxHeartbeats 4000000 in
/-- A120 (10) from `Ctx`: exactly the `h10` hypothesis of `A120N.guard_q_lt_e_120`. -/
theorem h10_of_ctx (c : Ctx F s t) (hp1 : Yf x 3 0 < 1) (hkk : Gm x 1 2 < Gm x 0 2)
    (hB5 : B5x x ≤ 0) (hqe : Yf x 3 1 < Yf x 5 1)
    (hA108 : Yf x 5 1 * (Gm x 1 1 - Gm x 0 1) < Yf x 5 0 * (Gm x 0 0 - Gm x 0 1)) :
    ∀ g i j k y c0 : ℝ, Gm x 0 0 = g * Gm x 1 1 → Gm x 0 1 = -(i * Gm x 1 1) →
      Gm x 0 2 = -(j * Gm x 1 1) → Gm x 1 2 = -(k * Gm x 1 1) → Gm x 2 2 = y * Gm x 1 1 →
      c0 * (Yf x 3 1 - Yf x 3 0 * i) = Yf x 3 2 * k → Yf x 5 0 < 1 →
      (Yf x 3 1 - (1 - c0) * ((1 - Yf x 3 2) + (Yf x 3 2 - A20.a20Lam F))) *
        (Yf x 3 2 - Yf x 3 1 * (Yf x 5 2 / Yf x 5 1)) *
        (1 + (Yf x 5 2 / (Yf x 5 0 + Yf x 5 1 + Yf x 5 2 - 1)) * ((1 - Yf x 5 0) / Yf x 5 2)) <
        Yf x 3 1 * (Yf x 3 2 - (Yf x 3 2 - A20.a20Lam F)) := by
  intro g i j k y c0 hg hi hj hk hy hc0 hd1
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F c.hCR.1
  have g22 := Gm22_pos (x := x) F
  have det12 := (Minimality.A590.gram_facts F c.hCR.1).2.2.2.2.2.2
  have det01 := (Minimality.FootView012b.v012_pos_of_ob1 F c.hCR.1).2.2.1
  have det02 := det02_103f F
  have hM22 : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact det01.ne'
  have hs : 0 < s := c.hCR.2.2.2.2.1
  have ht : 0 < t := c.hCR.2.2.2.2.2.1
  obtain ⟨e1, e2, e3⟩ := quad_103 c
  obtain ⟨m, h, hm, hh, ort0, hmh, h5a, h5b⟩ := foot_kj c
  have ha := a_lt_one_103f c hp1
  have hb : 0 < Yf x 4 1 := by
    have := (M4.type24OfFac F).X2_pos (v := 4) (by decide)
    rwa [(TailK1aClose.yf_obl F 4).2.1]
  have hcc : 0 < Yf x 4 2 := by
    have := (M4.type24OfFac F).X6_pos (v := 4) (by decide)
    rwa [(TailK1aClose.yf_obl F 4).2.2]
  have hr0 : 0 < Yf x 3 2 := lt_trans (yf52_pos F) (f_lt_r c)
  have h4 := (Minimality.A8.pkg2 c.hCR c.hr).2.1
  rw [h012_eq F hM22] at h4
  have hμM : mu012 x * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) =
      (Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2) := by
    rw [mu012_eq]; exact div_mul_cancel₀ _ det01.ne'
  obtain ⟨μ', hμ'M, h4'⟩ := cap2_kj c det02
  have rG := guard_raw_kj c
  have rA0 := A0_raw_kj c
  have rP := p5_raw_kj c
  have rA := a20_raw_kj c
  have hlam := lam_103 F
  have hV := Vq103_pos c hp1
  have hU1 := Uq103_lt_one F
  have hy3 := inc_103 F 3 (Or.inl rfl)
  have inc5 := inc_103 F 5 (Or.inr rfl)
  rw [ipV_103] at rP rA rG rA0
  have hi0 : 0 ≤ i := by
    by_contra hn; push Not at hn
    rw [hi] at g01; linarith only [g01, mul_pos (neg_pos.2 hn) g11]
  have hj0 : 0 ≤ j := by
    by_contra hn; push Not at hn
    rw [hj] at g02; linarith only [g02, mul_pos (neg_pos.2 hn) g11]
  have hjk : j < k := by
    by_contra hn; push Not at hn
    rw [hk, hj] at hkk; linarith only [hkk, mul_nonneg (sub_nonneg.2 hn) g11.le]
  have hG2 : 0 < Gm x 1 1 ^ 2 := by positivity
  have hW : 0 < g - i ^ 2 := by
    have : 0 < Gm x 1 1 ^ 2 * (g - i ^ 2) := by
      have e : Gm x 1 1 ^ 2 * (g - i ^ 2) = Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 := by rw [hg, hi]; ring
      rw [e]; exact det01
    exact pos_of_mul_pos_right this hG2.le
  have hY2 : 0 < y - k ^ 2 := by
    have : 0 < Gm x 1 1 ^ 2 * (y - k ^ 2) := by
      have e : Gm x 1 1 ^ 2 * (y - k ^ 2) = Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2 := by rw [hk, hy]; ring
      rw [e]; exact det12
    exact pos_of_mul_pos_right this hG2.le
  have hΔ : 0 < g * y - j ^ 2 := by
    have : 0 < Gm x 1 1 ^ 2 * (g * y - j ^ 2) := by
      have e : Gm x 1 1 ^ 2 * (g * y - j ^ 2) = Gm x 0 0 * Gm x 2 2 - Gm x 0 2 ^ 2 := by rw [hg, hy, hj]; ring
      rw [e]; exact det02
    exact pos_of_mul_pos_right this hG2.le
  have hμ : mu012 x * (g - i ^ 2) = (1 + i) * j + (g + i) * k := by
    have : Gm x 1 1 ^ 2 * (mu012 x * (g - i ^ 2) - ((1 + i) * j + (g + i) * k)) = 0 := by
      rw [hg, hi, hj, hk] at hμM; linear_combination hμM
    have := (mul_eq_zero.1 this).resolve_left hG2.ne'
    linarith only [this]
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 * (g * y - j ^ 2) = i * y + j * k := ⟨_, div_mul_cancel₀ _ hΔ.ne'⟩
  obtain ⟨v0, hv0⟩ : ∃ v0, v0 * (g * y - j ^ 2) = g * k + i * j := ⟨_, div_mul_cancel₀ _ hΔ.ne'⟩
  have hμ'eq : μ' = u0 + v0 := by
    have h1 : Gm x 1 1 ^ 2 * (μ' * (g * y - j ^ 2) - ((y + j) * i + (g + j) * k)) = 0 := by
      rw [hg, hy, hi, hj, hk] at hμ'M; linear_combination hμ'M
    have h2 := (mul_eq_zero.1 h1).resolve_left hG2.ne'
    have h3 : (μ' - (u0 + v0)) * (g * y - j ^ 2) = 0 := by linear_combination h2 - hu0 - hv0
    have := (mul_eq_zero.1 h3).resolve_right hΔ.ne'
    linarith only [this]
  rw [hμ'eq] at h4'
  have ort : m * (1 + k) = Yf x 3 0 * (i - j) + h * (y + k) := by
    have key : Gm x 1 1 * (m * (1 + k) - (Yf x 3 0 * (i - j) + h * (y + k))) = 0 := by
      rw [hi, hj, hk, hy] at ort0; linear_combination (-1) * ort0
    have := (mul_eq_zero.1 key).resolve_left g11.ne'
    linarith only [this]
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = Yf x 3 2 - A20.a20Lam F := ⟨_, rfl⟩
  have hA : Yf x 3 0 * (g + i) ≤ (1 + i) * ((Yf x 3 1 + Yf x 3 2 - 1) - δ) - (k - j) * δ := by
    have h0 : Gm x 1 1 * (Yf x 3 0 * (g + i) - ((1 + i) * ((Yf x 3 1 + Yf x 3 2 - 1) - δ) - (k - j) * δ)) ≤ 0 := by
      rw [hδd]; rw [hg, hi, hj, hk, hy] at rA; linarith only [rA]
    have := nonpos_of_scale_103f g11 h0
    linarith only [this]
  have hδ : δ * (Yf x 5 0 + Yf x 5 1 + Yf x 5 2 - 1) =
      (Yf x 3 0 + (Yf x 3 1 + Yf x 3 2 - 1)) * Yf x 5 2 := by rw [hδd]; exact hlam
  have hP5 : (Yf x 5 0 - 1) * (Yf x 3 0 * g + (Yf x 3 1 - 1) * (-i) + Yf x 3 2 * (-j)) +
      Yf x 5 1 * (Yf x 3 0 * (-i) + (Yf x 3 1 - 1) * 1 + Yf x 3 2 * (-k)) +
      Yf x 5 2 * (Yf x 3 0 * (-j) + (Yf x 3 1 - 1) * (-k) + Yf x 3 2 * y) ≤ 0 := by
    apply nonpos_of_scale_103f g11
    rw [hg, hi, hj, hk, hy] at rP; linarith only [rP]
  have hG : (Yf x 3 0 - 1) * Yf x 3 0 * g + ((Yf x 3 0 - 1) * Yf x 3 1 + Yf x 3 1 * Yf x 3 0) * (-i) +
      ((Yf x 3 0 - 1) * (Yf x 3 2 - 1) + Yf x 3 2 * Yf x 3 0) * (-j) + Yf x 3 1 ^ 2 +
      (Yf x 3 1 * (Yf x 3 2 - 1) + Yf x 3 2 * Yf x 3 1) * (-k) + Yf x 3 2 * (Yf x 3 2 - 1) * y ≤ 0 := by
    apply nonpos_of_scale_103f g11
    rw [hg, hi, hj, hk, hy] at rG; linarith only [rG]
  have hA0 : 0 < Yf x 3 0 * g + (1 - Yf x 3 1) * i - Yf x 3 2 * j := by
    have : 0 < Gm x 1 1 * (Yf x 3 0 * g + (1 - Yf x 3 1) * i - Yf x 3 2 * j) := by
      rw [hg, hi, hj, hk, hy] at rA0; linarith only [rA0]
    exact pos_of_mul_pos_right this g11.le
  have hB5' : (1 - Yf x 5 1 - Yf x 5 2) * (y - k ^ 2) + Yf x 5 0 * ((y + k) * i + (1 + k) * j) ≤ 0 := by
    apply nonpos_of_scale_103f hG2
    unfold B5x at hB5; rw [hi, hj, hk, hy] at hB5; linarith only [hB5]
  have h1 : Yf x 3 0 * (g * k + i * j) ≤ Yf x 3 1 * (i * k + j) := by
    have h := ineq5 c hkk
    have h0 : Gm x 1 1 ^ 2 * (Yf x 3 0 * (g * k + i * j) - Yf x 3 1 * (i * k + j)) ≤ 0 := by
      rw [hg, hi, hj, hk] at h; linarith only [h]
    have := nonpos_of_scale_103f hG2 h0
    linarith only [this]
  have hA108' : Yf x 5 1 * (1 + i) < Yf x 5 0 * (g + i) := by
    have : Gm x 1 1 * (Yf x 5 1 * (1 + i)) < Gm x 1 1 * (Yf x 5 0 * (g + i)) := by
      rw [hg, hi] at hA108; linarith only [hA108]
    exact lt_of_mul_lt_mul_left this g11.le
  have hcap1 : 1 - Yf x 4 0 + Yf x 4 2 * mu012 x ≤ Yf x 4 1 := by linarith only [h4]
  have hcap2 : 1 - Yf x 5 0 + Yf x 5 1 * (u0 + v0) ≤ Yf x 5 2 := by linarith only [h4']
  have hmh' : m + h = Yf x 3 1 + Yf x 3 2 - 1 := hmh
  have hg0 : 0 < g := by have := sq_nonneg i; linarith only [hW, this]
  have hk0 : 0 ≤ k := by linarith only [hj0, hjk]
  have hμ0 : 0 ≤ mu012 x := by
    by_contra hneg; push Not at hneg
    have : 0 ≤ (1 + i) * j + (g + i) * k := by positivity
    linarith only [mul_neg_of_neg_of_pos hneg hW, hμ, this]
  have hu00 : 0 ≤ u0 := by
    have hy0 : 0 ≤ y := by linarith only [hY2, sq_nonneg k]
    have : 0 ≤ u0 * (g * y - j ^ 2) := by rw [hu0]; positivity
    exact nonneg_of_mul_nonneg_left this hΔ
  have hv00 : 0 ≤ v0 := by
    have : 0 ≤ v0 * (g * y - j ^ 2) := by rw [hv0]; have := hg0; positivity
    exact nonneg_of_mul_nonneg_left this hΔ
  have hsh := shape_103e (A95.hp3 F) c.hr1 c.hq hs ht hb hcc (yf52_pos F) ha hm hh hmh' hμ0 (ν := u0 + v0)
    (by linarith only [hu00, hv00]) hr0 hcap1 (by linarith only [hcap2]) (yf51_pos F) h5a h5b e1 e2 e3
  have hSc : Sc120 g i j k y (Yf x 3 0) (Yf x 3 1) (Yf x 3 2) (Yf x 5 0) (Yf x 5 1) (Yf x 5 2) s t
      (Yf x 4 0) (Yf x 4 1) (Yf x 4 2) m h (Uq103 F) (Vq103 F) δ (mu012 x) u0 v0 :=
    ⟨hi0, hj0, hjk, hY2, hW, hΔ, (A95.hp3 F), hp1, (yf31_pos F), c.hq, hr0, c.hr1, (yf50_pos F), hd1, (yf51_pos F), (yf52_pos F), f_lt_r c,
      c.hde, hs, ht, hb, hcc, ha, hm, hh, hmh', ort, h5a, h5b, e1, e2, e3, hcap1, hμ, hcap2, hu0, hv0,
      by linarith only [hA], hδ, hB5', hG, hP5, hA0, h1, hA108', hqe⟩
  have hD : 0 < Yf x 5 0 + Yf x 5 1 + Yf x 5 2 - 1 := by linarith only [c.hde, (yf52_pos F)]
  have hc0' : c0 * (Yf x 3 1 - Yf x 3 0 * i) = Yf x 3 2 * k := hc0
  have := ineq10_scalar hSc (Yf x 5 2 / Yf x 5 1) ((1 - Yf x 5 0) / Yf x 5 2) ((1 - Yf x 5 0) / Yf x 5 1)
    (Yf x 5 2 / (Yf x 5 0 + Yf x 5 1 + Yf x 5 2 - 1)) c0
    (div_mul_cancel₀ _ (yf51_pos F).ne') (div_mul_cancel₀ _ (yf52_pos F).ne') (div_mul_cancel₀ _ (yf51_pos F).ne')
    (div_mul_cancel₀ _ hD.ne') hc0'
  rw [← hδd]
  exact this

end Geo

end Minimality.A120M
