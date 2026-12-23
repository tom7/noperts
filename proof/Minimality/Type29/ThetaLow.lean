module

public import Minimality.Type29.ThetaTails

/-!
# Type 29: the low-theta tail (A203 section 1b (6), 1c)
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.H29.ThetaTails

noncomputable section

set_option maxHeartbeats 2000000 in
/-- A203 (6), with `Σ` replaced by any `sg` dominating `Q^2/4`. -/
theorem six {k θ z h T v y ζ r : ℝ} (I : TailInputs k θ z h T v y ζ r) (sg : ℝ)
    (hsg : (1 + (2 * z - 1) * θ * ζ) ^ 2 / 4 ≤ sg) :
    y ≤ θ * (1 - z) + k * P θ z * sg / (S k θ z + z) := by
  have hk0 : 0 < k := lt_trans I.hh I.hhk
  have hz0 := I.hz0
  have hz1 := I.hz1
  have hθ0 := I.hθ0
  have hθ1 := I.hθ1
  have hP : 0 < P θ z := by unfold P U; nlinarith [mul_pos hθ0 hz0]
  have hl : 0 < l k θ z := by unfold l; exact mul_pos (mul_pos hk0 hθ0) hz0
  have hSdef : S k θ z = 1 + l k θ z := rfl
  have hS1 : 1 < S k θ z := by rw [hSdef]; linarith
  have hD : D k θ z = k * P θ z := rfl
  have hlD : l k θ z = k * θ * z := rfl
  have hDpos : 0 < D k θ z := by rw [hD]; exact mul_pos hk0 hP
  have hvpos : 0 < v := lt_of_lt_of_le hDpos I.hDv
  have hTpos := I.hT
  have hr0 := I.hr0
  have hrz := I.hrz
  have hy0 : 0 < y := lt_of_lt_of_le hr0 I.hry
  have hS2 : 0 < S k θ z ^ 2 := by positivity
  have hT3 : T * S k θ z ^ 2 ≤ z := by
    have := I.c3a
    rwa [le_div_iff₀ hS2] at this
  have hX : T * S k θ z ^ 2 * v ≤ z * v := mul_le_mul_of_nonneg_right hT3 hvpos.le
  have hX0 : 0 ≤ T * S k θ z ^ 2 * v := by positivity
  have h1 : v * S k θ z ^ 2 ≤ (l k θ z + r) * S k θ z ^ 2 + (1 - r) * (z * v) := by
    have c := mul_le_mul_of_nonneg_right I.cv hS2.le
    have a : (1 - r * ζ) * (T * S k θ z ^ 2 * v) ≤ (1 - r) * (T * S k θ z ^ 2 * v) := by
      nlinarith [mul_nonneg (mul_nonneg hr0.le (sub_nonneg.2 I.hζ1)) hX0]
    have b : (1 - r) * (T * S k θ z ^ 2 * v) ≤ (1 - r) * (z * v) :=
      mul_le_mul_of_nonneg_left hX (by linarith)
    nlinarith [c, a, b]
  have hw : 0 < (S k θ z) ^ 2 - (1 - r) * z := by
    have h1 : 1 < (S k θ z) ^ 2 := by nlinarith [hS1]
    have h2 : (1 - r) * z ≤ z := by nlinarith [mul_nonneg hr0.le hz0.le]
    linarith
  have key : (l k θ z + r) * ((S k θ z) + z) ≤ (S k θ z) ^ 2 - (1 - r) * z := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ (S k θ z)) (by linarith : 0 ≤ 1 - z - r)]
  have hvw : v * ((S k θ z) ^ 2 - (1 - r) * z) ≤ (l k θ z + r) * (S k θ z) ^ 2 := by nlinarith [h1]
  have hv : v * ((S k θ z) + z) ≤ (S k θ z) ^ 2 := by
    have : (v * ((S k θ z) + z)) * ((S k θ z) ^ 2 - (1 - r) * z) ≤ (S k θ z) ^ 2 * ((S k θ z) ^ 2 - (1 - r) * z) := by
      nlinarith [mul_le_mul_of_nonneg_right hvw (by linarith : (0:ℝ) ≤ (S k θ z) + z),
        mul_le_mul_of_nonneg_left key hS2.le]
    exact le_of_mul_le_mul_right this hw
  -- far comparison
  have hk2 : 0 < k * (S k θ z) ^ 2 * y := by positivity
  have hb : T * (k * (S k θ z) ^ 2 * y) ≤ l k θ z * D k θ z := by
    have := I.c3b
    rwa [le_div_iff₀ hk2] at this
  have hpy : T * v * y * k * ((S k θ z) + z) ≤ l k θ z * D k θ z := by
    have e : (T * (k * (S k θ z) ^ 2 * y)) * (v * ((S k θ z) + z)) ≤ (l k θ z * D k θ z) * (S k θ z) ^ 2 :=
      mul_le_mul hb hv (by positivity) (by positivity)
    have : (T * v * y * k * ((S k θ z) + z)) * (S k θ z) ^ 2 ≤ (l k θ z * D k θ z) * (S k θ z) ^ 2 := by nlinarith [e]
    exact le_of_mul_le_mul_right this hS2
  -- Wall18 comparison
  have h4 : 0 < 4 * θ * z := by positivity
  have h5 : (y - θ * (1 - z)) * (4 * θ * z) ≤ T * v * y * (1 + (2 * z - 1) * θ * ζ) ^ 2 := by
    have := I.c5
    rwa [le_div_iff₀ h4] at this
  have hsg : 0 ≤ sg := le_trans (by positivity) hsg
  have hTvy : 0 ≤ T * v * y := by positivity
  have h6 : (y - θ * (1 - z)) * (θ * z) ≤ sg * (T * v * y) := by
    nlinarith [mul_le_mul_of_nonneg_left hsg (by positivity : (0:ℝ) ≤ T * v * y)]
  have h7 : (y - θ * (1 - z)) * (θ * z) * (k * ((S k θ z) + z)) ≤ sg * (T * v * y * k * ((S k θ z) + z)) := by
    have := mul_le_mul_of_nonneg_right h6 (by positivity : (0:ℝ) ≤ k * ((S k θ z) + z))
    nlinarith [this]
  have h8 : (y - θ * (1 - z)) * ((S k θ z) + z) * (k * θ * z) ≤ (k * P θ z * sg) * (k * θ * z) := by
    have := mul_le_mul_of_nonneg_left hpy hsg
    rw [hlD, hD] at this
    nlinarith [h7, this]
  have h9 : (y - θ * (1 - z)) * ((S k θ z) + z) ≤ k * P θ z * sg :=
    le_of_mul_le_mul_right h8 (by positivity)
  have : y - θ * (1 - z) ≤ k * P θ z * sg / ((S k θ z) + z) := by
    rw [le_div_iff₀ (by positivity)]; exact h9
  linarith

/-- A203 (10) for any `θ ≤ 2/5`: `n < 4/9`. -/
theorem ten {k θ z h T v y ζ r : ℝ} (I : TailInputs k θ z h T v y ζ r) (hθ : θ ≤ 2 / 5) :
    5 / 9 < k := by
  have hk0 : 0 < k := lt_trans I.hh I.hhk
  have hz0 := I.hz0
  have hz1 := I.hz1
  have hθ0 := I.hθ0
  have hk1 := I.hk1
  have hl : 0 < l k θ z := by unfold l; exact mul_pos (mul_pos hk0 hθ0) hz0
  have hd0 : 0 < d k θ := by unfold d U; exact mul_pos hk0 (by linarith)
  have hy0 : 0 < y := lt_trans hd0 I.hdy
  have h1d : 0 < 1 - d k θ := by linarith [I.hdy, I.hy1]
  have hDpos : 0 < D k θ z := by
    unfold D P U; exact mul_pos hk0 (by nlinarith [mul_pos hθ0 hz0])
  have hvD : 1 ≤ v / D k θ z := by rw [le_div_iff₀ hDpos]; linarith [I.hDv]
  have hden : 0 < m k θ + n k * y := by unfold m n; nlinarith [mul_pos hk0 hθ0, mul_pos (sub_pos.2 hk1) hy0]
  -- A0 > U
  have hA : U θ < A0 k θ y := by
    unfold A0
    rw [lt_div_iff₀ hden]
    unfold d at h1d ⊢
    unfold U m n at *
    have hdy' : k * (1 - θ) < y := I.hdy
    nlinarith [mul_pos hθ0 (sub_pos.2 hdy')]
  have hmz : 1 - d k θ ≤ m k θ * ζ + n k := by
    have : m k θ ≤ m k θ * ζ := by
      have : 0 < m k θ := mul_pos hk0 hθ0
      nlinarith [I.hζ1]
    unfold m n d U at *; nlinarith
  have hX : (1 - d k θ) ≤ v / D k θ z * (m k θ * ζ + n k) := by
    have hm : 0 < m k θ * ζ + n k := lt_of_lt_of_le h1d hmz
    nlinarith
  have c1 := I.c1
  rw [div_lt_iff₀ h1d] at c1
  have hkl : 0 < k + l k θ z := by linarith
  have hA' : (k + l k θ z) * U θ * (1 - d k θ) < H k θ z h * (1 - d k θ) := by
    have : (k + l k θ z) * A0 k θ y * (1 - d k θ) ≤
        (k + l k θ z) * A0 k θ y * (v / D k θ z) * (m k θ * ζ + n k) := by
      have := mul_le_mul_of_nonneg_left hX (by nlinarith [hA, hkl, (by unfold U; linarith : 0 < U θ)] :
        0 ≤ (k + l k θ z) * A0 k θ y)
      nlinarith [this]
    have h2 : (k + l k θ z) * U θ * (1 - d k θ) < (k + l k θ z) * A0 k θ y * (1 - d k θ) := by
      have := mul_lt_mul_of_pos_left hA hkl
      exact mul_lt_mul_of_pos_right this h1d
    linarith
  have hG := I.c0
  have hSle : S k θ z ≤ 1 + θ * z := by unfold S l; nlinarith [mul_pos hθ0 hz0]
  have hSdef : S k θ z = 1 + k * θ * z := rfl
  have hmS : (k + l k θ z) * U θ * (1 - d k θ) < m k θ * S k θ z := by
    unfold G at hG; nlinarith [hA', hG]
  have hkθ : k * (1 + θ * z) * (U θ * (1 - d k θ)) < k * (1 + θ * z) * θ := by
    have e1 : k + l k θ z = k * (1 + θ * z) := by unfold l; ring
    have e2 : m k θ * S k θ z ≤ k * θ * (1 + θ * z) := by
      unfold m; exact mul_le_mul_of_nonneg_left hSle (by positivity)
    rw [e1] at hmS
    nlinarith [hmS, e2]
  have h3 : U θ * (1 - d k θ) < θ :=
    lt_of_mul_lt_mul_left hkθ (by positivity)
  simp only [U, d] at h3
  by_contra hk
  push Not at hk
  nlinarith [mul_nonneg (sub_nonneg.2 hk) (sq_nonneg (1 - θ)), mul_nonneg (by linarith : (0:ℝ) ≤ 2 / 5 - θ) (by linarith : (0:ℝ) ≤ θ + 2)]


theorem aux_fin {n z θ S P : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hz0 : 0 < z) (hz1 : z < 1)
    (hS : 1 ≤ S) (hP : P = 1 - θ + θ * z)
    (hmain : n * (S - z) * P < z * ((1 - n) * (1 - θ) * (1 + θ * z) - n * θ * z)) : n < z := by
  by_contra h
  push Not at h
  have hP0 : 0 < P := by rw [hP]; nlinarith [mul_pos hθ0 hz0]
  have hC : 0 < (S - z) * P + θ * z ^ 2 + z * (1 - θ) * (1 + θ * z) := by
    have : 0 < (S - z) * P := mul_pos (by linarith) hP0
    have : 0 < z * (1 - θ) * (1 + θ * z) := by
      have : 0 < 1 - θ := by linarith
      positivity
    positivity
  have h1 : n * ((S - z) * P + θ * z ^ 2 + z * (1 - θ) * (1 + θ * z)) < z * (1 - θ) * (1 + θ * z) := by
    nlinarith [hmain]
  have h2 : z * ((S - z) * P + θ * z ^ 2 + z * (1 - θ) * (1 + θ * z)) ≤
      n * ((S - z) * P + θ * z ^ 2 + z * (1 - θ) * (1 + θ * z)) :=
    mul_le_mul_of_nonneg_right h hC.le
  have h3 : (S - z) * P + θ * z ^ 2 + z * (1 - θ) * (1 + θ * z) < (1 - θ) * (1 + θ * z) := by
    have : z * ((S - z) * P + θ * z ^ 2 + z * (1 - θ) * (1 + θ * z)) < z * ((1 - θ) * (1 + θ * z)) := by
      nlinarith [h1, h2]
    exact lt_of_mul_lt_mul_left this hz0.le
  have h4 : 0 < θ * z * ((1 - z) * θ + z) := by
    have : 0 < 1 - z := by linarith
    positivity
  have h5 : (1 - z) * P ≤ (S - z) * P := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ S - 1) hP0.le]
  rw [hP] at h5 h3
  nlinarith [h3, h4, h5]

set_option maxHeartbeats 0 in
/-- A203 `n < z` (from the Wall18 comparison (8)). -/
theorem n_lt_z {k θ z h T v y ζ r : ℝ} (I : TailInputs k θ z h T v y ζ r) : 1 - k < z := by
  have hk0 : 0 < k := lt_trans I.hh I.hhk
  have hz0 := I.hz0
  have hz1 := I.hz1
  have hθ0 := I.hθ0
  have hθ1 := I.hθ1
  have hk1 := I.hk1
  have hTp := I.hT
  have hn0 : 0 < n k := by unfold n; linarith
  have hm : 0 < m k θ := mul_pos hk0 hθ0
  have hP : 0 < P θ z := by unfold P U; nlinarith [mul_pos hθ0 hz0]
  have hPe : P θ z = 1 - θ + θ * z := by unfold P U; ring
  have hl : 0 < l k θ z := by unfold l; exact mul_pos (mul_pos hk0 hθ0) hz0
  have hSdef : S k θ z = 1 + l k θ z := rfl
  have hS1 : 1 < S k θ z := by rw [hSdef]; linarith
  have hD : D k θ z = k * P θ z := rfl
  have hDpos : 0 < D k θ z := by rw [hD]; exact mul_pos hk0 hP
  have hvpos : 0 < v := lt_of_lt_of_le hDpos I.hDv
  have hd0 : 0 < d k θ := by unfold d U; exact mul_pos hk0 (by linarith)
  have hy0 : 0 < y := lt_trans hd0 I.hdy
  have h1d : 0 < 1 - d k θ := by linarith [I.hdy, I.hy1]
  have hη : 0 ≤ ζ - 1 := sub_nonneg.2 I.hζ1
  have hmz : m k θ * ζ + n k = (1 - d k θ) + m k θ * (ζ - 1) := by unfold m n d U; ring
  have hmzpos : 0 < m k θ * ζ + n k := by rw [hmz]; nlinarith
  have hlz : 1 + l k θ z * ζ = S k θ z + l k θ z * (ζ - 1) := by unfold S; ring
  have hkl : 0 < k + l k θ z := by linarith
  have hG := I.c0
  have eG : G k θ z h = m k θ * S k θ z - (1 - d k θ) * H k θ z h := rfl
  -- (a)
  have ha : (k + l k θ z) * θ * (m k θ * ζ + n k) < H k θ z h * (1 - d k θ) := by
    have c1 := I.c1
    rw [div_lt_iff₀ h1d] at c1
    have hθA : θ ≤ A0 k θ y * (v / D k θ z) := by
      rw [← mul_div_assoc, le_div_iff₀ hDpos]; exact I.c1b
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθA hkl.le) hmzpos.le
    nlinarith [this, c1]
  have hGb : G k θ z h < k * θ * S k θ z - (k + l k θ z) * θ * (1 - d k θ) := by
    have e1 : (k + l k θ z) * θ * (1 - d k θ) ≤ (k + l k θ z) * θ * (m k θ * ζ + n k) :=
      mul_le_mul_of_nonneg_left (by rw [hmz]; nlinarith) (by positivity)
    have : m k θ = k * θ := rfl
    rw [eG]; nlinarith [ha, e1]
  -- (c)
  have hX0 : 0 < S k θ z * (1 + l k θ z * ζ) * (m k θ * ζ + n k) := by
    have : 0 < 1 + l k θ z * ζ := by rw [hlz]; nlinarith
    positivity
  have hc3 : T * (S k θ z * (1 + l k θ z * ζ) * (m k θ * ζ + n k)) ≤ z * (1 - d k θ) := by
    have := I.c3c
    rwa [le_div_iff₀ hX0] at this
  -- (d)
  have hθD : 0 < θ * D k θ z := mul_pos hθ0 hDpos
  have hθDlt : θ * D k θ z < S k θ z := by
    rw [hD]; nlinarith [mul_pos hθ0 hk0, mul_pos (mul_pos hθ0 hk0) hP, mul_le_mul_of_nonneg_left (show P θ z ≤ 1 by rw [hPe]; nlinarith) (mul_pos hθ0 hk0).le]
  have hκ := I.c2a
  have hκ' : G k θ z h * (K k θ z h y / v) ≤ G k θ z h * (S k θ z / (θ * D k θ z)) :=
    mul_le_mul_of_nonneg_left hκ hG.le
  have hZe : (S k θ z / (θ * D k θ z) - 1) * (θ * D k θ z) = S k θ z - θ * D k θ z := by
    field_simp
  have hZ1 : 0 < S k θ z / (θ * D k θ z) - 1 := by
    have : 1 < S k θ z / (θ * D k θ z) := by rw [lt_div_iff₀ hθD]; linarith
    linarith
  have c2 := I.c2
  have hnB : n k ≤ (G k θ z h * (K k θ z h y / v - ζ) + n k * (S k θ z + H k θ z h * (ζ - 1))) * T :=
    (div_le_iff₀ hTp).1 c2
  set B := G k θ z h * (K k θ z h y / v - ζ) + n k * (S k θ z + H k θ z h * (ζ - 1)) with hB
  have hB0 : 0 < B := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonneg (neg_nonneg.2 hneg) hTp.le]
  have hstar : n k * (S k θ z * (1 + l k θ z * ζ) * (m k θ * ζ + n k)) ≤ B * (z * (1 - d k θ)) := by
    have := mul_le_mul_of_nonneg_right hnB hX0.le
    have h2 := mul_le_mul_of_nonneg_left hc3 hB0.le
    nlinarith [this, h2]
  have hBle : B ≤ G k θ z h * (S k θ z / (θ * D k θ z) - 1 - (ζ - 1)) + n k * S k θ z
      + n k * H k θ z h * (ζ - 1) := by
    rw [hB]; nlinarith [hκ']
  have hXl : S k θ z * S k θ z * ((1 - d k θ) + m k θ * (ζ - 1)) ≤
      S k θ z * (1 + l k θ z * ζ) * (m k θ * ζ + n k) := by
    rw [hmz, hlz]
    have : 0 ≤ (1 - d k θ) + m k θ * (ζ - 1) := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ S k θ z) (mul_nonneg hl.le hη)) this]
  have hmain : n k * (S k θ z * S k θ z * ((1 - d k θ) + m k θ * (ζ - 1))) ≤
      (G k θ z h * (S k θ z / (θ * D k θ z) - 1 - (ζ - 1)) + n k * S k θ z
      + n k * H k θ z h * (ζ - 1)) * (z * (1 - d k θ)) := by
    have e1 := mul_le_mul_of_nonneg_left hXl hn0.le
    have e2 := mul_le_mul_of_nonneg_right hBle (by positivity : (0:ℝ) ≤ z * (1 - d k θ))
    nlinarith [e1, e2, hstar]
  have hmS : (1 - d k θ) * H k θ z h < m k θ * S k θ z := by rw [eG] at hG; linarith
  have hcoef : 0 ≤ n k * S k θ z ^ 2 * m k θ - z * (1 - d k θ) * (n k * H k θ z h) + z * (1 - d k θ) * G k θ z h := by
    have a1 : z * (1 - d k θ) * H k θ z h ≤ S k θ z ^ 2 * m k θ := by
      have : z * ((1 - d k θ) * H k θ z h) ≤ z * (m k θ * S k θ z) :=
        mul_le_mul_of_nonneg_left hmS.le hz0.le
      nlinarith [mul_nonneg (mul_nonneg hm.le (by linarith : (0:ℝ) ≤ S k θ z)) (by linarith : (0:ℝ) ≤ S k θ z - z)]
    have := mul_le_mul_of_nonneg_left a1 hn0.le
    nlinarith [mul_pos (mul_pos hz0 h1d) hG]
  have hmain2 : n k * S k θ z * (S k θ z - z) * (1 - d k θ) ≤
      z * G k θ z h * (S k θ z / (θ * D k θ z) - 1) * (1 - d k θ) := by
    nlinarith [mul_nonneg hη hcoef, hmain]
  have hmain3 : n k * S k θ z * (S k θ z - z) ≤ z * G k θ z h * (S k θ z / (θ * D k θ z) - 1) :=
    le_of_mul_le_mul_right hmain2 h1d
  have hmain4 : n k * S k θ z * (S k θ z - z) <
      z * (k * θ * S k θ z - (k + l k θ z) * θ * (1 - d k θ)) * (S k θ z / (θ * D k θ z) - 1) := by
    have := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hGb hz0) hZ1
    linarith
  have hmain5 : n k * S k θ z * (S k θ z - z) * (θ * D k θ z) <
      z * (k * θ * S k θ z - (k + l k θ z) * θ * (1 - d k θ)) * (S k θ z - θ * D k θ z) := by
    have := mul_lt_mul_of_pos_right hmain4 hθD
    rw [mul_assoc (z * _) _ (θ * D k θ z), hZe] at this
    exact this
  have hGbe : k * θ * S k θ z - (k + l k θ z) * θ * (1 - d k θ) =
      θ * k * (k * (1 - θ) * (1 + θ * z) - (1 - k) * θ * z) := by
    unfold S l d U; ring
  have hDe : θ * D k θ z = θ * k * P θ z := by rw [hD]; ring
  rw [hGbe, hDe] at hmain5
  have hθk : 0 < θ * k := mul_pos hθ0 hk0
  have h6 : n k * S k θ z * (S k θ z - z) * P θ z <
      z * (k * (1 - θ) * (1 + θ * z) - (1 - k) * θ * z) * (S k θ z - θ * k * P θ z) := by
    have : (n k * S k θ z * (S k θ z - z) * P θ z) * (θ * k) <
        (z * (k * (1 - θ) * (1 + θ * z) - (1 - k) * θ * z) * (S k θ z - θ * k * P θ z)) * (θ * k) := by
      nlinarith [hmain5]
    exact lt_of_mul_lt_mul_right this hθk.le
  have hLpos : 0 < n k * S k θ z * (S k θ z - z) * P θ z := by
    have : 0 < S k θ z - z := by linarith
    positivity
  have hSk : 0 < S k θ z - θ * k * P θ z := by
    have := hθDlt; rw [hDe] at this; linarith
  have hB1 : 0 < k * (1 - θ) * (1 + θ * z) - (1 - k) * θ * z := by
    by_contra hneg
    push Not at hneg
    have e := mul_nonneg (mul_nonneg hz0.le (neg_nonneg.2 hneg)) hSk.le
    linarith [e, h6, hLpos]
  have h7 : n k * S k θ z * (S k θ z - z) * P θ z <
      z * (k * (1 - θ) * (1 + θ * z) - (1 - k) * θ * z) * S k θ z := by
    nlinarith [mul_pos (mul_pos hz0 hB1) (mul_pos hθ0 (mul_pos hk0 hP))]
  have h8 : n k * (S k θ z - z) * P θ z <
      z * (k * (1 - θ) * (1 + θ * z) - (1 - k) * θ * z) := by
    have : (n k * (S k θ z - z) * P θ z) * S k θ z <
        (z * (k * (1 - θ) * (1 + θ * z) - (1 - k) * θ * z)) * S k θ z := by nlinarith [h7]
    exact lt_of_mul_lt_mul_right this (by linarith)
  have hn : n k = 1 - k := rfl
  have := aux_fin (n := n k) hθ0 hθ1 hz0 hz1 hS1.le hPe (by
    have e : (1 - n k) = k := by unfold n; ring
    rw [e]; exact h8)
  unfold n at this
  exact this

set_option maxHeartbeats 1000000 in
theorem low_false {k θ z h T v y ζ r : ℝ} (I : TailInputs k θ z h T v y ζ r) (hθ : θ ≤ 2 / 5) :
    False := by
  have hk := ten I hθ
  have hk0 : 0 < k := lt_trans I.hh I.hhk
  have hz0 := I.hz0
  have hz1 := I.hz1
  have hθ0 := I.hθ0
  have hk1 := I.hk1
  have hP : 0 < P θ z := by unfold P U; nlinarith [mul_pos hθ0 hz0]
  have hl : 0 < l k θ z := by unfold l; exact mul_pos (mul_pos hk0 hθ0) hz0
  have hS1 : 1 < S k θ z := by unfold S; linarith
  have hPle : P θ z ≤ 1 := by unfold P U; nlinarith
  have hd : k * (1 - θ) < y := I.hdy
  have hζ1 := I.hζ1
  have hζθ : θ * ζ < 1 := by
    have := I.hζθ
    rwa [lt_div_iff₀ hθ0, mul_comm] at this
  have hs0 : 0 < θ * ζ := mul_pos hθ0 (by linarith)
  have hQ : (1 + (2 * z - 1) * θ * ζ) = 1 + (2 * z - 1) * (θ * ζ) := by ring
  rcases le_total z (1 / 2) with hz | hz
  · -- z ≤ 1/2, Σ ≤ 1/4
    have hsg : (1 + (2 * z - 1) * θ * ζ) ^ 2 / 4 ≤ 1 / 4 := by
      rw [hQ]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - 2 * z) (by linarith : 0 ≤ 1 - θ * ζ),
        mul_nonneg (by linarith : (0:ℝ) ≤ 1 - 2 * z) hs0.le]
    have h6 := six I (1 / 4) hsg
    have hS : 1 ≤ S k θ z + z := by linarith
    have h2 : k * P θ z * (1 / 4) / (S k θ z + z) ≤ k * P θ z * (1 / 4) := by
      apply div_le_self (by positivity) hS
    have h3 : k * (1 - θ) < θ * (1 - z) + k * P θ z * (1 / 4) := by linarith
    have hnz := n_lt_z I
    have h4 : θ * (1 - z) ≤ k * θ := by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 - z ≤ k) hθ0.le]
    have hP' : P θ z ≤ (1 - θ) + θ / 2 := by unfold P U; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hP' hk0.le]
  · have hsg : (1 + (2 * z - 1) * θ * ζ) ^ 2 / 4 ≤ z ^ 2 := by
      rw [hQ]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 * z - 1) (by linarith : 0 ≤ 1 - θ * ζ),
        mul_nonneg (by linarith : (0:ℝ) ≤ 2 * z - 1) hs0.le]
    have h6 := six I (z ^ 2) hsg
    have hS : 1 + z ≤ S k θ z + z := by linarith
    have h2 : k * P θ z * z ^ 2 / (S k θ z + z) ≤ k * z ^ 2 / (1 + z) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ k * z ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hPle this, mul_le_mul_of_nonneg_left hS this]
    have h3 : k * (1 - θ) < θ * (1 - z) + k * z ^ 2 / (1 + z) := by linarith
    have h5 : k * (1 - θ) * (1 + z) < θ * (1 - z) * (1 + z) + k * z ^ 2 := by
      have e : (θ * (1 - z) + k * z ^ 2 / (1 + z)) * (1 + z) = θ * (1 - z) * (1 + z) + k * z ^ 2 := by
        field_simp
      nlinarith [mul_lt_mul_of_pos_right h3 (by linarith : (0:ℝ) < 1 + z)]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ z - 1 / 2) (by linarith : 0 ≤ 1 - z),
      mul_pos (by linarith : (0:ℝ) < k - 5 / 9) (by linarith : (0:ℝ) < 1 + z),
      mul_nonneg (by linarith : (0:ℝ) ≤ 2 / 5 - θ) (by linarith : 0 ≤ 1 + z),
      mul_nonneg hk0.le (by linarith : (0:ℝ) ≤ 2 / 5 - θ), mul_nonneg (by linarith : (0:ℝ) ≤ 2 / 5 - θ) (by nlinarith : (0:ℝ) ≤ 1 - z ^ 2)]

end

end Minimality.H29.ThetaTails
