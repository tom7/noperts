module

public import MinimalityExtra.BipyramidWithTwoRowsAtAFaceView

/-!
# Shapes which satisfy the hypotheses

For the quadratic test: the numbers `J, c, k, i, d, f, a, b, m = 3/10, 4/5, 3/5, 1/5, 1/2, 9/10, 14/5, 13/5, 3/2`. A second shape, where the quadratic test fails, is below,
and a third one where the inequality of the two rows at a view on two faces is needed.
-/

@[expose] public section

namespace MinimalityExtra.OutlinesAndShortEdge

/-- The quadratic test at the short edge is negative on the whole interval. -/
theorem example_quadratic : ∀ v : ℝ, 0 ≤ v → v ≤ 13 / 5 * (5 / 31 - 5 / 33) →
    (34 / 33 - 13 / 5 * (5 / 33)) * (13 / 5 * (5 / 33) + v) *
        ((1 + 25 / 104 * (13 / 5)) * (3 / 2 - 13 / 5 * (5 / 33) - v) - (14 / 5 - 1) * (34 / 33 + 25 / 104 * (13 / 5 * (5 / 33)))) <
      13 / 5 * (5 / 33) * (3 / 2) * ((14 / 5 - 1) * (34 / 33 - 25 / 104 * v) - (3 / 2 - 13 / 5 * (5 / 33) - v)) := by
  intro v v0 vz
  nlinarith [sq_nonneg v]

/-- The scalar hypotheses of `BipyramidWithANegativeQuadraticAtAShortEdgeIsLocallyRupert`. -/
example : ∃ a b m i d f J c k s1 R H s0 p : ℝ, 0 < c ∧ 0 < d ∧ i < J ∧ J < 1 ∧
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k ∧ (1 - i) * R = f - d * s1 ∧
    J * H + c * s0 + k = 1 ∧ i * H - d * s0 + f = 1 ∧ p * (b * (1 - i)) = d ∧
    0 < s1 ∧ b * s1 < m ∧ b * s1 ≤ R ∧ J * m < k ∧ 1 ≤ J + c ∧ 1 ≤ b * J + c ∧ d * (a - 1) < b * (1 - i) ∧
    b * (J + c + k - 1) < c * (a - 1 + b - m) ∧ (1 - i) * (1 - c - k) < J * (f - d) ∧
    (∀ v : ℝ, 0 ≤ v → v ≤ b * (s0 - s1) →
      (R - b * s1) * (b * s1 + v) * ((1 + p * b) * (m - b * s1 - v) - (a - 1) * (R + p * (b * s1))) <
        b * s1 * m * ((a - 1) * (R - p * v) - (m - b * s1 - v))) := by
  refine ⟨14 / 5, 13 / 5, 3 / 2, 1 / 5, 1 / 2, 9 / 10, 3 / 10, 4 / 5, 3 / 5, 5 / 33, 34 / 33, 28 / 31, 5 / 31, 25 / 104, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, example_quadratic⟩

/-- A shape where the quadratic test fails but the lower bound decides. With all numbers in thousandths,
`J, c, k, i, d, f, a, b, m = 463, 1134, 523, 308, 318, 696, 2299, 2119, 1099`. The scalar hypotheses of
`BipyramidWithANegativeQuadraticBeyondALowerBoundAtAShortEdgeIsLocallyRupert` hold, and no `v` in `[0, b (s₀ - s₁)]` satisfies `t (n - v) ≤ R ell (t + v)`, so
the shape satisfies
its condition and that of `BipyramidWithNoMetricForTwoOutlinesTheShortEdgeAndTwoRowsAtAFaceViewIsLocallyRupert`. On the other hand, the inequality of the
quadratic test is false at `v = 0`, and the
system without the slack `σ`, the fourth inequality and the fifth has a solution (with `v = 0`, `l = 0`, `q = 0.1158`). -/
example : ∃ a b m i d f J c k s1 R H s0 ell I ep lam kap de p : ℝ, 0 < c ∧ 0 < d ∧ i < J ∧ J < 1 ∧
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k ∧ (1 - i) * R = f - d * s1 ∧
    J * H + c * s0 + k = 1 ∧ i * H - d * s0 + f = 1 ∧ ell * (c + k - 1) = (b - m) * J ∧ I * J = 1 - c - k ∧
    ep * b = c * (a - 1 - m) - b * (J + k - 1) ∧ lam * b = J * b + c ∧ kap * b = k * b + m * c ∧ de = b - m - I ∧ p * (b * (1 - i)) = d ∧
    0 < s1 ∧ 0 < b * (1 - i) - d * (a - 1) ∧ 1 < c + k ∧ m ≤ b ∧ R * ell + b * s1 < m ∧
    k * (1 - b) + (1 - J - c) * m < 0 ∧ k * (1 - b) + (1 - J - c) * (b - I) < 0 ∧ b * s0 < H + m ∧ 0 < ep ∧
    b * s1 ≤ R ∧ J * m < k ∧ 1 ≤ J + c ∧ 1 ≤ b * J + c ∧ (1 - i) * (1 - c - k) < J * (f - d) ∧
    (∀ v : ℝ, 0 ≤ v → v ≤ b * (s0 - s1) → ¬ b * s1 * (m - b * s1 - v) ≤ R * ell * (b * s1 + v)) ∧
    ¬ (R - b * s1) * (b * s1 + 0) * ((1 + p * b) * (m - b * s1 - 0) - (a - 1) * (R + p * (b * s1))) <
        b * s1 * m * ((a - 1) * (R - p * 0) - (m - b * s1 - 0)) ∧
    ∃ q l v X W : ℝ, de * kap * W = (a + de) * ep + (1 - lam) * (a * q - de * l) ∧ 0 ≤ q ∧ lam * q ≤ ep ∧ 0 ≤ l ∧ de * l ≤ a * q ∧
      0 ≤ v ∧ v ≤ b * (s0 - s1) ∧ v < m - b * s1 ∧ X * (a - 1 + l) = (1 - l) * (m - b * s1 - v) ∧
      a - 1 + l ≤ (m - b * s1 - v) * (1 + W) ∧ (1 + ell) * (1 - l) * (m - b * s1 - v) ≤ a * ell * (1 + q) ∧
      b * s1 * m * (R - p * v - X) ≤ (R - b * s1) * (b * s1 + v) * ((1 + p * b) * X - (R + p * (b * s1))) := by
  refine ⟨2299 / 1000, 2119 / 1000, 1099 / 1000, 308 / 1000, 318 / 1000, 696 / 1000, 463 / 1000, 1134 / 1000, 523 / 1000, 5918 / 477747, 159263 / 159249,
    82737 / 82751, 3082 / 248253, 7871 / 10950, -657 / 463, 128233 / 1059500, 2115097 / 2119000, 2354503 / 2119000, 56463 / 23150, 79500 / 366587, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num, ?_⟩
  · intro v _ vz h
    norm_num at vz h
    linarith
  · refine ⟨1158 / 10000, 0, 0, 512503711 / 620593353, ((2299 / 1000 + 56463 / 23150) * (128233 / 1059500) +
      (1 - 2115097 / 2119000) * (2299 / 1000 * (1158 / 10000))) / (56463 / 23150 * (2354503 / 2119000)), ?_⟩
    norm_num

/-- A shape for `BipyramidWithNoMetricForTwoOutlinesTheShortEdgeAndTwoRowsAtAFaceViewIsLocallyRupert` where the last inequality is needed. The letters `x, y,
t, p, j, r = b J / c, b (1 - J) / c, b s₁, …` of this shape are
`267/100, 157, 261/10000, 177/50000, 99/20000, 923/100000`, with `m - t = 453/10`, `a - 1 = 242/5` and `b = 177`. The scalar hypotheses hold, the system has no
solution,
and without the last inequality it has one (`v = 109/100`, `q = 4498/10000`, `l = σ = 0`). -/
example : ∃ a b m i d f J c k s1 R H s0 ell I ep lam kap de p : ℝ, 0 < c ∧ 0 < d ∧ i < J ∧ J < 1 ∧
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k ∧ (1 - i) * R = f - d * s1 ∧
    J * H + c * s0 + k = 1 ∧ i * H - d * s0 + f = 1 ∧ ell * (c + k - 1) = (b - m) * J ∧ I * J = 1 - c - k ∧
    ep * b = c * (a - 1 - m) - b * (J + k - 1) ∧ lam * b = J * b + c ∧ kap * b = k * b + m * c ∧ de = b - m - I ∧ p * (b * (1 - i)) = d ∧
    0 < s1 ∧ 0 < b * (1 - i) - d * (a - 1) ∧ 1 < c + k ∧ m ≤ b ∧ R * ell + b * s1 < m ∧
    k * (1 - b) + (1 - J - c) * m < 0 ∧ k * (1 - b) + (1 - J - c) * (b - I) < 0 ∧ b * s0 < H + m ∧ 0 < ep ∧
    b * s1 ≤ R ∧ J * m < k ∧ 1 ≤ J + c ∧ 1 ≤ b * J + c ∧ (1 - i) * (1 - c - k) < J * (f - d) ∧
    (∀ q l sig v X W : ℝ, de * kap * W = (a + de) * ep + (1 - lam) * (a * q - de * l) - a * (ep + kap) * sig →
      0 ≤ q →
      0 ≤ sig →
      sig < 1 →
      0 ≤ l →
      de * l ≤ a * q →
      0 ≤ v →
      v ≤ b * (s0 - s1) →
      v < m - b * s1 →
      X * (a - 1 + l) = (1 - l) * (m - b * s1 - v) →
      lam * q + (ep + kap - 1) * sig ≤ ep →
      a - 1 + l ≤ (m - b * s1 - v) * (1 + W) →
      (1 + ell) * (1 - l) * (m - b * s1 - v) ≤ a * ell * (1 + q - sig) →
      (1 ≤ b → (b * s1 + v) * (m * (a - 1 + l) - (b - 1) * (1 - l) * (m - b * s1 - v)) ≤ a * (q + (a - 1) * sig - (a - 1 - m)) * (m - b * s1 - v)) →
      b * s1 * a * (1 + q - sig) ≤ (1 + ell) * R * (b * s1 + v) * (1 - l) →
      b * s1 * m * (R - p * v - X) ≤ (R - b * s1) * (b * s1 + v) * ((1 + p * b) * X - (R + p * (b * s1))) →
      J * a * (q * (R + (m - b * s1)) + ((a - 1) * R - (m - b * s1)) * sig) ≤ (k - J * m) * (R + (m - b * s1)) * l + ((a - 1) * R - (m - b * s1)) * (J * (a -
          m) + k) → False) ∧
    ∃ q l sig v X W : ℝ, de * kap * W = (a + de) * ep + (1 - lam) * (a * q - de * l) - a * (ep + kap) * sig ∧
      0 ≤ q ∧ 0 ≤ sig ∧ sig < 1 ∧ 0 ≤ l ∧ de * l ≤ a * q ∧ 0 ≤ v ∧ v ≤ b * (s0 - s1) ∧ v < m - b * s1 ∧ X * (a - 1 + l) = (1 - l) * (m - b * s1 - v) ∧
      lam * q + (ep + kap - 1) * sig ≤ ep ∧
      a - 1 + l ≤ (m - b * s1 - v) * (1 + W) ∧
      (1 + ell) * (1 - l) * (m - b * s1 - v) ≤ a * ell * (1 + q - sig) ∧
      (1 ≤ b → (b * s1 + v) * (m * (a - 1 + l) - (b - 1) * (1 - l) * (m - b * s1 - v)) ≤ a * (q + (a - 1) * sig - (a - 1 - m)) * (m - b * s1 - v)) ∧
      b * s1 * a * (1 + q - sig) ≤ (1 + ell) * R * (b * s1 + v) * (1 - l) ∧
      b * s1 * m * (R - p * v - X) ≤ (R - b * s1) * (b * s1 + v) * ((1 + p * b) * X - (R + p * (b * s1))) ∧
      ¬ J * a * (q * (R + (m - b * s1)) + ((a - 1) * R - (m - b * s1)) * sig) ≤
        (k - J * m) * (R + (m - b * s1)) * l + ((a - 1) * R - (m - b * s1)) * (J * (a - m) + k) := by
  refine ⟨247 / 5,
    177,
    453261 / 10000,
    99 / 20099,
    62658 / 100495,
    504661197 / 502475000,
    267 / 15967,
    17700 / 15967,
    15842301 / 15967000,
    87 / 590000,
    100923 / 100000,
    209753 / 72009000,
    18590513 / 2655331875,
    351569313 / 175753010,
    -17575301 / 267000,
    165089 / 15967000,
    367 / 15967,
    20374911 / 15967000,
    527322323 / 2670000,
    177 / 50000,
    ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by
      norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro q l sig v X W hW q0 sg0 sg1 l0 lq v0 vz vn hx h1 h2 h3 h4 h5 h6 h9
    norm_num at hW lq vz h2 h9
    nlinarith [mul_nonneg v0 q0, mul_nonneg v0 l0, mul_nonneg v0 sg0, mul_nonneg v0 (sub_nonneg.2 vz), mul_nonneg l0 (sub_nonneg.2 vz),
      mul_nonneg q0 (sub_nonneg.2 vz), mul_nonneg sg0 (sub_nonneg.2 vz)]
  · refine ⟨2249 / 5000, 0, 0, 109 / 100, 4421 / 4840, 1034342462143747 / 10744145399438253, ?_⟩
    norm_num

end MinimalityExtra.OutlinesAndShortEdge
