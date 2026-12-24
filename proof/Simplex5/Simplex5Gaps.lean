module

public import Simplex5.Simplex5Order

/-!
# The gaps between the heights

The squared height gaps of the edges `AC` and `QH` are below 3/4. Here `H` is `B`
if the lower gap `w` of the second triangle has `w² < 3/4`, and `P` otherwise. The
other pairs between these edges have squared gaps at most 99/49 - 3/4 = 249/196,
except possibly `AP` with the bound 3/4 · 99/49 = 297/196. All steps use squares,
without square roots.
-/

@[expose] public section

namespace Simplex5

/-- The heights of the edges `AC` and `QH`. In the last case the gaps of both
edges are small enough for misses of at most 2/5. -/
structure Separated (h : Fin 6 → ℝ) (A C Q H : Fin 6) : Prop where
  sQH : Same Q H
  ne : Q ≠ H
  AC : (h A - h C) ^ 2 < 3/4
  QH : (h Q - h H) ^ 2 < 3/4
  AQ : (h A - h Q) ^ 2 ≤ 249/196
  CQ : (h C - h Q) ^ 2 ≤ 249/196
  CH : (h C - h H) ^ 2 ≤ 249/196
  AH : (h A - h H) ^ 2 ≤ 249/196 ∨
    ((h A - h H) ^ 2 ≤ 297/196 ∧ (h A - h C) ^ 2 ≤ 18/25 ∧ (h Q - h H) ^ 2 ≤ 18/25)

/-! ## Weighted Cauchy inequalities -/

/-- Cauchy with weights 1, 1/2, 1/7, for an extreme height p and a median q. -/
theorem gaps_cauchy_median {p q f r s : ℝ} (hp : p ^ 2 ≤ r) (hq : 4 * q ^ 2 ≤ s)
    (hu : r + s + f ^ 2 = 1) : (p + q + f / 7) ^ 2 ≤ 249/196 := by
  have e : (p + q + f / 7) ^ 2 + (p / 2 - 2 * q) ^ 2 + (p / 7 - f) ^ 2 + (2 * q / 7 - f / 2) ^ 2 =
      249/196 * (p ^ 2 + 4 * q ^ 2 + f ^ 2) := by ring
  linarith [sq_nonneg (p / 2 - 2 * q), sq_nonneg (p / 7 - f), sq_nonneg (2 * q / 7 - f / 2)]

/-- Cauchy with weights 1, 1, 1/7. -/
theorem gaps_cauchy_extreme (p q f : ℝ) :
    (p + q + f / 7) ^ 2 ≤ 99/49 * (p ^ 2 + q ^ 2 + f ^ 2) := by
  have e : (p + q + f / 7) ^ 2 + (p - q) ^ 2 + (p / 7 - f) ^ 2 + (q / 7 - f) ^ 2 =
      99/49 * (p ^ 2 + q ^ 2 + f ^ 2) := by ring
  linarith [sq_nonneg (p - q), sq_nonneg (p / 7 - f), sq_nonneg (q / 7 - f)]

/-- Cauchy with weights 1, 1/7. -/
theorem gaps_cauchy_two (p f : ℝ) : (p + f / 7) ^ 2 ≤ 50/49 * (p ^ 2 + f ^ 2) := by
  have e : (p + f / 7) ^ 2 + (p / 7 - f) ^ 2 = 50/49 * (p ^ 2 + f ^ 2) := by ring
  linarith [sq_nonneg (p / 7 - f)]

/-! ## Centered heights of one triangle -/

section Triangle
variable {a b r : ℝ}

/-- The lower extreme. The defect is b²/3. -/
theorem gaps_low (h : a ^ 2 + a * b + b ^ 2 = 9/4 * r) :
    ((2 * a + b) / 3) ^ 2 = r - b ^ 2 / 3 := by linear_combination 4/9 * h

/-- The upper extreme. The defect is a²/3. -/
theorem gaps_high (h : a ^ 2 + a * b + b ^ 2 = 9/4 * r) :
    ((a + 2 * b) / 3) ^ 2 = r - a ^ 2 / 3 := by linear_combination 4/9 * h

/-- The median. -/
theorem gaps_mid (h : a ^ 2 + a * b + b ^ 2 = 9/4 * r) (ha : 0 < a) (hb : 0 < b) :
    4 * ((a - b) / 3) ^ 2 ≤ r := by
  have : 0 < a * b := mul_pos ha hb
  linarith [show 4 * ((a - b) / 3) ^ 2 = r - 4/3 * (a * b) by linear_combination 4/9 * h]

end Triangle

/-! ## The scalar inequalities -/

section Scalar
variable {x y w z r s f : ℝ} (S : Shape x y w z r s f)
include S

theorem gaps_r_pos : 0 < r := by
  linarith [S.first, pow_pos S.x0 2, mul_pos S.x0 S.y0, pow_pos S.y0 2]

/-- The edge AC. Otherwise x and z are above 43/50, so y + w is above 1.29 by
the median order, and the sum of the quadratic forms is above 9/4. -/
theorem gaps_x : x ^ 2 < 3/4 := by
  by_contra hx
  push Not at hx
  have hf : f ≤ 1 := by nlinarith [S.unit, S.r0, S.s0, sq_nonneg (f - 1)]
  have x1 : 43/50 ≤ x := by nlinarith [S.x0]
  have z1 : 43/50 ≤ z := x1.trans S.order
  have hyw : 129/100 ≤ y + w := by linarith [S.median]
  have hz : x ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ S.x0.le S.order 2
  have h1 : 43/50 * y ≤ x * y := mul_le_mul_of_nonneg_right x1 S.y0.le
  have h2 : 43/50 * w ≤ w * z := by
    rw [mul_comm w z]; exact mul_le_mul_of_nonneg_right z1 S.w0.le
  linarith [S.first, S.second, S.unit, sq_nonneg f, sq_nonneg y, sq_nonneg w]

/-- One of the gaps of the second triangle is short. -/
theorem gaps_z (hw : 3/4 ≤ w ^ 2) : z ^ 2 < 3/4 := by
  by_contra hz
  push Not at hz
  have hwz : 3/4 ≤ w * z := by
    refine le_of_sq_le_sq ?_ (mul_pos S.w0 S.z0).le
    nlinarith [mul_le_mul hw hz (by norm_num) (sq_nonneg w)]
  linarith [S.second, S.unit, gaps_r_pos S, sq_nonneg f]

/-- The gap from A to Q. -/
theorem gaps_AQ : ((2 * x + y) / 3 + (w - z) / 3 + f / 7) ^ 2 ≤ 249/196 :=
  gaps_cauchy_median (by linarith [gaps_low S.first, sq_nonneg y])
    (gaps_mid S.second S.w0 S.z0) S.unit

/-- The gap from C to P. -/
theorem gaps_CP : ((w + 2 * z) / 3 + (y - x) / 3 + f / 7) ^ 2 ≤ 249/196 :=
  gaps_cauchy_median (r := s) (s := r) (by linarith [gaps_high S.second, sq_nonneg w])
    (by linarith [gaps_mid S.first S.x0 S.y0, show 4 * ((y - x) / 3) ^ 2 =
      4 * ((x - y) / 3) ^ 2 by ring]) (by linarith [S.unit])

/-- The gap from C to B. -/
theorem gaps_CB : (-((2 * w + z) / 3) + (y - x) / 3 + f / 7) ^ 2 ≤ 249/196 :=
  gaps_cauchy_median (r := s) (s := r)
    (by rw [neg_sq]; linarith [gaps_low S.second, sq_nonneg z])
    (by linarith [gaps_mid S.first S.x0 S.y0, show 4 * ((y - x) / 3) ^ 2 =
      4 * ((x - y) / 3) ^ 2 by ring]) (by linarith [S.unit])

/-- The gap from C to Q, between two medians. -/
theorem gaps_CQ : ((y - x) / 3 + (w - z) / 3 + f / 7) ^ 2 ≤ 249/196 :=
  gaps_cauchy_median (by linarith [gaps_mid S.first S.x0 S.y0, sq_nonneg ((x - y) / 3),
      show ((y - x) / 3) ^ 2 = ((x - y) / 3) ^ 2 by ring])
    (gaps_mid S.second S.w0 S.z0) S.unit

/-- The gap from A to B. Both centered heights are negative, so their
difference has square at most r + s. -/
theorem gaps_AB : ((2 * x + y) / 3 - (2 * w + z) / 3 + f / 7) ^ 2 ≤ 249/196 := by
  have hp : 0 < (2 * x + y) / 3 := by linarith [S.x0, S.y0]
  have hq : 0 < (2 * w + z) / 3 := by linarith [S.w0, S.z0]
  have h : ((2 * x + y) / 3 - (2 * w + z) / 3) ^ 2 =
      ((2 * x + y) / 3) ^ 2 + ((2 * w + z) / 3) ^ 2 -
        2 * ((2 * x + y) / 3 * ((2 * w + z) / 3)) := by ring
  linarith [gaps_cauchy_two ((2 * x + y) / 3 - (2 * w + z) / 3) f, mul_pos hp hq,
    gaps_low S.first, gaps_low S.second, S.unit, sq_nonneg y, sq_nonneg z]

/-- The gap from A to P if w is long. The upper height loses w²/3 ≥ 1/4. -/
theorem gaps_AP (hw : 3/4 ≤ w ^ 2) :
    ((2 * x + y) / 3 + (w + 2 * z) / 3 + f / 7) ^ 2 ≤ 297/196 := by
  linarith [gaps_cauchy_extreme ((2 * x + y) / 3) ((w + 2 * z) / 3) f,
    gaps_low S.first, gaps_high S.second, S.unit, sq_nonneg y]

/-- The gap from A to P if also z² > 18/25. Then s ≥ 73/75, and r + f² is at
most 2/75. The square is split with weights 5/4 and 5. -/
theorem gaps_AP_long (hw : 3/4 ≤ w ^ 2) (hz : 18/25 < z ^ 2) :
    ((2 * x + y) / 3 + (w + 2 * z) / 3 + f / 7) ^ 2 ≤ 249/196 := by
  have hzw : z ≤ w := le_of_sq_le_sq (by linarith [gaps_z S hw]) S.w0.le
  have hwz : z ^ 2 ≤ w * z := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hzw S.z0.le
  have e : ((2 * x + y) / 3 + (w + 2 * z) / 3 + f / 7) ^ 2 +
      ((w + 2 * z) / 3 / 2 - 2 * ((2 * x + y) / 3 + f / 7)) ^ 2 =
      5/4 * ((w + 2 * z) / 3) ^ 2 + 5 * ((2 * x + y) / 3 + f / 7) ^ 2 := by ring
  linarith [gaps_cauchy_two ((2 * x + y) / 3) f, S.second, S.unit, gaps_low S.first,
    gaps_high S.second, sq_nonneg y,
    sq_nonneg ((w + 2 * z) / 3 / 2 - 2 * ((2 * x + y) / 3 + f / 7))]

end Scalar

/-! ## Heights -/

theorem sq_gap_le {a b g c : ℝ} (h : g ^ 2 ≤ c) (e : b - a = g) : (a - b) ^ 2 ≤ c := by
  rwa [sub_sq_comm, e]

/-- The choice of the vertex `H`. -/
theorem exists_separated {h : Fin 6 → ℝ} {A C T B Q P : Fin 6} (O : Sorted h A C T B Q P) :
    ∃ H : Fin 6, Separated h A C Q H := by
  obtain ⟨r, s, f, S, hQC⟩ := O.shape
  have hAC : (h A - h C) ^ 2 < 3/4 := by linarith [gaps_x S, sub_sq_comm (h A) (h C)]
  have hAQ := sq_gap_le (a := h A) (b := h Q) (gaps_AQ S) (by linarith)
  have hCQ := sq_gap_le (a := h C) (b := h Q) (gaps_CQ S) (by linarith)
  by_cases hw : (h Q - h B) ^ 2 < 3/4
  · exact ⟨B, O.sBQ.symm, fun e => O.BQ.ne (congrArg h e.symm), hAC, hw, hAQ, hCQ,
      sq_gap_le (gaps_CB S) (by linarith), .inl (sq_gap_le (gaps_AB S) (by linarith))⟩
  · push Not at hw
    have hQP : (h Q - h P) ^ 2 < 3/4 := by linarith [gaps_z S hw, sub_sq_comm (h Q) (h P)]
    refine ⟨P, O.sBQ.symm.trans O.sBP, fun e => O.QP.ne (congrArg h e), hAC, hQP, hAQ, hCQ,
      sq_gap_le (gaps_CP S) (by linarith), ?_⟩
    by_cases hz : (h P - h Q) ^ 2 ≤ 18/25
    · refine .inr ⟨sq_gap_le (gaps_AP S hw) (by linarith), ?_, by rwa [sub_sq_comm]⟩
      rw [sub_sq_comm]
      exact (pow_le_pow_left₀ S.x0.le S.order 2).trans hz
    · exact .inl (sq_gap_le (gaps_AP_long S hw (not_le.mp hz)) (by linarith))

/-! ## Examples

The hypotheses are satisfiable in each of the three cases. -/

/-- `w² < 3/4`, with `H = B`. -/
example : Shape (3/5) (3/5) (3/5) (3/5) (12/25) (12/25) (1/5) := by constructor <;> norm_num

/-- `w² ≥ 3/4` and `z² ≤ 18/25`, with `H = P`. -/
example : Shape (3/8) (3/8) (9/8) (3/8) (3/16) (13/16) 0 := by constructor <;> norm_num

/-- `w² ≥ 3/4` and `z² > 18/25`, with `H = P`. -/
example : Shape (3/113) (3/113) (99/113) (96/113) (12/12769) (12676/12769) (9/113) := by
  constructor <;> norm_num

end Simplex5
