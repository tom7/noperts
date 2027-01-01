module

public import MinimalityExtra
public import MinimalityExtra.RowsOfABipyramidOutline
public import MinimalityExtra.PentagonalBipyramid.Statements3

/-!
# A bipyramid over a pentagon: a second cancellation with one pentagonal view

The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and the apices `P`, `Q`. With `D` as origin, `p = P - D`, `e = E - D`, `g = Q - D`.

- `cancel`: the six scalar rows contradict each other.
- `rows_apdq`, `rows_bpdq`, `row_cdeaq`: the rows from the five views.

Proof of `BipyramidWithSecondPentagonViewLocally`; the rows of an outline are in `MinimalityExtra.RowsOfABipyramidOutline`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace SecondPentagonView

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring outline_of ringFaces)
open SweepThroughAFace (view inner_view small limit view_pos view_neg ne_zero_of_pos)
open SweepThroughAFace (ValuesAnyG)
open BipyramidOutlineRows (form row_lim back faces)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s R G N n : ℝ}

/-- **The cancellation.** The letters are the inner products `M = e·p`, `E = e·g`, `T = p·g`, `Q = |g|²`, `P = |p|²`. -/
theorem cancel {y s s0 R H n M E T Q P : ℝ} (y0 : 0 < y) (s00 : 0 < s) (ss : s < s0) (s01 : s0 < 1) (yR : y * R < s) (R1 : 1 < R) (H1 : H < 1) (P0 : 0 < P)
    (r1 : M ≤ s0 * T) (r2 : s * Q ≤ E) (r3 : y * P + (s - R * y) * T ≤ M) (r4 : E ≤ y * T + (s0 - H * y) * Q) (r5 : 0 ≤ P - M - n * T + n * E)
    (hD : s < H - (s0 - s) / y) (main : R + (s0 - s) / y - s0 < n * (1 - s / (H - (s0 - s) / y))) : False := by
  obtain ⟨D, eD⟩ : ∃ D, D = H - (s0 - s) / y := ⟨_, rfl⟩
  obtain ⟨B, eB⟩ : ∃ B, B = R + (s0 - s) / y := ⟨_, rfl⟩
  rw [← eD] at hD main
  rw [← eB] at main
  have yD : y * D = H * y - (s0 - s) := by rw [eD]; field_simp
  have yB : y * B = R * y + (s0 - s) := by rw [eB]; field_simp
  have D0 : 0 < D := s00.trans hD
  have ys : y < s := (le_mul_of_one_le_right y0.le R1.le).trans_lt yR
  have y1 : y ≤ 1 := by linarith
  have T0 : 0 < T := by
    have h : 0 < (s0 - s + R * y) * T := by
      have := mul_pos y0 P0
      linarith
    exact pos_of_mul_pos_right h (by have := mul_pos (one_pos.trans R1) y0; linarith)
  have h1 : P - M ≤ (B - s0) * T := by
    refine le_of_mul_le_mul_left ?_ y0
    have h := mul_le_mul_of_nonneg_left r1 (sub_nonneg.2 y1)
    have e : y * ((B - s0) * T) = (1 - y) * (s0 * T) - (s - R * y) * T := by linear_combination T * yB
    rw [e]; linarith
  have h2 : D * Q ≤ T := by
    refine le_of_mul_le_mul_left ?_ y0
    have e : y * (D * Q) = (H * y - (s0 - s)) * Q := by linear_combination Q * yD
    rw [e]; linarith
  have sy : 0 ≤ s0 - H * y := by
    have := mul_le_mul_of_nonneg_right H1.le y0.le
    linarith
  have h3 : D * E ≤ s * T := by
    have h := mul_le_mul_of_nonneg_left r4 D0.le
    have h' := mul_le_mul_of_nonneg_left h2 sy
    have e : D * (y * T) + (s0 - H * y) * T = s * T := by linear_combination T * yD
    linarith
  have sD : 0 < 1 - s / D := by
    have := (div_lt_one D0).2 hD
    linarith
  have B0 : 0 < B - s0 := by
    refine pos_of_mul_pos_right (a := y) ?_ y0.le
    have := mul_pos y0 (sub_pos.2 (s01.trans R1))
    linarith
  have n0 : 0 < n := pos_of_mul_pos_left (B0.trans main) sD.le
  have h4 : (1 - s / D) * T ≤ T - E := by
    have : E ≤ s / D * T := by
      rw [div_mul_eq_mul_div, le_div_iff₀ D0]; linarith
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 n0.le
  have h6 := mul_lt_mul_of_pos_right main T0
  linarith

/-- The `n` of the pentagon view is larger than `1`. -/
theorem one_lt_n {y s s0 R H n : ℝ} (y0 : 0 < y) (s00 : 0 < s) (ss : s < s0) (s01 : s0 < 1) (yR : y * R < s) (R1 : 1 < R) (H1 : H < 1)
    (hD : s < H - (s0 - s) / y) (main : R + (s0 - s) / y - s0 < n * (1 - s / (H - (s0 - s) / y))) : 1 < n := by
  obtain ⟨D, eD⟩ : ∃ D, D = H - (s0 - s) / y := ⟨_, rfl⟩
  rw [← eD] at hD main
  have yD : y * D = H * y - (s0 - s) := by rw [eD]; field_simp
  have D0 : 0 < D := s00.trans hD
  have ys : y < s := (le_mul_of_one_le_right y0.le R1.le).trans_lt yR
  have s00' : 0 < s0 := s00.trans ss
  have key : s0 * D ≤ s := by
    refine le_of_mul_le_mul_left ?_ y0
    have e : y * (s0 * D) = s0 * (H * y - (s0 - s)) := by linear_combination s0 * yD
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right H1.le y0.le) s00'.le
    have h2 := mul_le_mul_of_nonneg_right ys.le (sub_pos.2 ss).le
    have h3 := mul_le_mul_of_nonneg_right ss.le (sub_pos.2 ss).le
    nlinarith
  have sD : 0 < 1 - s / D := by
    have := (div_lt_one D0).2 hD
    linarith
  have sD' : 1 - s / D ≤ 1 - s0 := by
    have := (le_div_iff₀ D0).2 key
    linarith
  have B1 : 1 - s0 < R + (s0 - s) / y - s0 := by
    have := div_pos (sub_pos.2 ss) y0
    linarith
  have n0 : 0 < n := by
    refine pos_of_mul_pos_left (lt_trans (lt_trans ?_ B1) main) sD.le
    linarith
  have h := mul_le_mul_of_nonneg_left sD' n0.le
  by_contra hn
  have h' := mul_le_mul_of_nonneg_right (not_lt.1 hn) (sub_pos.2 s01).le
  linarith

/-- The views `e - y p - (s₀ - H y) g` with `y ≥ 0`, with the outline `0 5 3 6`. -/
theorem rows_apdq (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s R H s0 G N)
    (F1 : (1 - J - c) / k < 1) (I1 : (1 - c - k) / J < 1) (R1 : 1 < R) (H0 : 0 < H) (H1 : H < 1) {y z0 z1 z2 : ℝ} (y0 : 0 ≤ y) (yb : y < 1 / b)
    (zr : s0 - H * y < m / b) (z0' : 0 < s0 - H * y) (yz : y + (s0 - H * y) < 1)
    (hz : ∀ j, 0 ≤ form ![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] j z0 z1 z2) :
    0 ≤ ⟪view x (-y) 1 (-(s0 - H * y)), view x z0 z1 z2⟫ := by
  have ss := Vs.ss
  have key := row_lim (r := ![0, 5, 3, 6]) (by decide) hL ![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] (fun j => ?_)
    (u0 := fun ε => -(y + ε)) (u1 := fun _ => 1) (u2 := fun ε => -(s0 - H * y + ε)) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 1
    (by simp [form]) hz
  · simpa using key
  · fin_cases j <;> simp [view, W.hA]
  · have p2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(-(m / b) * 1 - (-(s0 - H * y + ε))) := small (by fun_prop) (by simp; linarith)
    have p4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(y + ε) + 1 + (1 - J - c) / k * (-(s0 - H * y + ε)) := by
      refine small (by fun_prop) ?_
      have := mul_lt_mul_of_pos_right F1 z0'
      simp; linarith
    have p7 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(-(-(y + ε)) - 1 / b) := small (by fun_prop) (by simp; rw [one_div] at yb; linarith)
    have p9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (1 - c - k) / J * -(y + ε) + 1 + (-(s0 - H * y + ε)) := by
      refine small (by fun_prop) ?_
      have := mul_le_mul_of_nonneg_right I1.le y0
      simp; linarith
    filter_upwards [p2, p4, p7, p9, self_mem_nhdsWithin] with ε q2 q4 q7 q9 (ε0 : 0 < ε)
    have u0 : R * -(y + ε) + s * 1 + (-(s0 - H * y + ε)) < 0 := by
      have := mul_le_mul_of_nonneg_right (H1.trans R1).le y0
      have := mul_pos (one_pos.trans R1) ε0
      linarith
    have v0 : H * -(y + ε) + s0 * 1 + (-(s0 - H * y + ε)) < 0 := by
      have := mul_pos H0 ε0
      linarith
    have P3 := view_pos Vs.u3 (vp := -(y + ε)) (ve := 1) (vg := -(s0 - H * y + ε)) (by linarith)
    refine outline_of W (ne_zero_of_pos P3) _ ![4, 3, 8, 9] ![0, 2, 7, 5] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [view_pos Vs.u4 q4, P3, view_pos Vs.v3 (by linarith), view_pos Vs.v4 q9]
    · fin_cases j
      exacts [view_neg Vs.u0 u0, view_neg Vs.u2 (by linarith), view_neg Vs.v2 (by rw [show -(-(y + ε)) - 1 / b = -(-(-(-(y + ε)) - 1 / b)) by ring]; linarith), view_neg Vs.v0 v0]

/-- The views `e - y p - (s - R y) g` with `y ≥ 0`, with the outline `1 5 3 6`. -/
theorem rows_bpdq (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s R H s0 G N)
    (R1 : 1 < R) (H1 : H < 1) {y z0 z1 z2 : ℝ} (y0 : 0 ≤ y) (yb : y < 1 / b) (zr : s - R * y < m / b) (z0' : 0 < s - R * y)
    (hu : (m * G + 1 - a) / b - y < G * (s - R * y)) (hv : (N + m - a) / b - N * y < s - R * y)
    (hz : ∀ j, 0 ≤ form ![![i, -d, f], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] j z0 z1 z2) :
    0 ≤ ⟪view x (-y) 1 (-(s - R * y)), view x z0 z1 z2⟫ := by
  have ss := Vs.ss
  have key := row_lim (r := ![1, 5, 3, 6]) (by decide) hL ![![i, -d, f], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] (fun j => ?_)
    (u0 := fun ε => -(y + ε)) (u1 := fun _ => 1) (u2 := fun ε => -(s - R * y - 2 * R * ε)) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 1
    (by simp [form]) hz
  · simpa using key
  · (fin_cases j <;> simp [view, W.hB, sub_eq_add_neg]); abel
  · have p1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(-(y + ε) + (m * G + 1 - a) / b * 1 + G * (-(s - R * y - 2 * R * ε))) := small (by fun_prop) (by simp; linarith)
    have p2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(-(m / b) * 1 - (-(s - R * y - 2 * R * ε))) := small (by fun_prop) (by simp; linarith)
    have p3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(-(s - R * y - 2 * R * ε)) := small (by fun_prop) (by simpa using z0')
    have p6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(N * -(y + ε) + (N + m - a) / b * 1 + (-(s - R * y - 2 * R * ε))) := small (by fun_prop) (by simp; linarith)
    have p7 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(-(-(y + ε)) - 1 / b) := small (by fun_prop) (by simp; rw [one_div] at yb; linarith)
    filter_upwards [p1, p2, p3, p6, p7, self_mem_nhdsWithin] with ε q1 q2 q3 q6 q7 (ε0 : 0 < ε)
    have Rε := mul_pos (one_pos.trans R1) ε0
    have u0 : 0 < R * -(y + ε) + s * 1 + (-(s - R * y - 2 * R * ε)) := by linarith
    have v0 : 0 < H * -(y + ε) + s0 * 1 + (-(s - R * y - 2 * R * ε)) := by
      have := mul_le_mul_of_nonneg_right (H1.trans R1).le y0
      have := mul_le_mul_of_nonneg_right (H1.trans R1).le ε0.le
      linarith
    have P0 := view_pos Vs.u0 (vp := -(y + ε)) (ve := 1) (vg := -(s - R * y - 2 * R * ε)) u0
    refine outline_of W (ne_zero_of_pos P0) _ ![0, 3, 8, 5] ![1, 2, 7, 6] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [P0, view_pos Vs.u3 q3, view_pos Vs.v3 (by linarith), view_pos Vs.v0 v0]
    · fin_cases j
      exacts [view_neg Vs.u1 (by linarith), view_neg Vs.u2 (by linarith), view_neg Vs.v2 (by rw [show -(-(y + ε)) - 1 / b = -(-(-(-(y + ε)) - 1 / b)) by ring]; linarith), view_neg Vs.v1 (by linarith)]

/-- The view `p - e`, a limit of views with the outline `2 3 4 0 6`, and the direction `p - n g`. -/
theorem row_cdeaq (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s R H s0 G N)
    (F1 : (1 - J - c) / k < 1) (I1 : (1 - c - k) / J < 1) (b1 : 1 < b) (Hs : s0 < H) (Nv : (N + m - a) / b < N)
    (hn : n * (b * J + c) = b * (1 - k) + c * (a - m)) (n0 : 0 ≤ n) (nI : (1 - c - k) / J ≤ n) :
    0 ≤ ⟪view x 1 (-1) 0, view x 1 0 (-n)⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have c0 := W.c0
  have J0 : 0 < J := i0.trans W.iJ
  have key := row_lim (r := ![2, 3, 4, 0, 6]) (by decide) hL ![![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![J, c, k], ![0, 0, 1]] (fun j => ?_)
    (u0 := fun ε => 1 + ε) (u1 := fun _ => -1) (u2 := fun ε => -(ε / 2)) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 1
    (by simp [form]; linarith) (z0 := 1) (z1 := 0) (z2 := -n) (fun j => ?_)
  · simpa using key
  · fin_cases j
    · exact back W
    · simp [view]
    · simp [view]
    · simp [view, W.hA]
    · simp [view]
  · have p5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < H * (1 + ε) + s0 * -1 + (-(ε / 2)) := small (by fun_prop) (by simp; linarith)
    have p6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < N * (1 + ε) + (N + m - a) / b * -1 + (-(ε / 2)) := small (by fun_prop) (by simp; linarith)
    have p9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -((1 - c - k) / J * (1 + ε) + -1 + (-(ε / 2))) := small (by fun_prop) (by simp; linarith)
    filter_upwards [p5, p6, p9, self_mem_nhdsWithin] with ε q5 q6 q9 (ε0 : 0 < ε)
    have u2 : 0 < -(m / b) * -1 - (-(ε / 2)) := by
      have := div_pos m0 b0
      linarith
    have u3 : 0 < -(-(ε / 2)) := by linarith
    have u4 : 0 < 1 + ε + -1 + (1 - J - c) / k * (-(ε / 2)) := by
      have := mul_lt_mul_of_pos_right F1 ε0
      linarith
    have v2 : -(1 + ε) - -1 / b < 0 := by
      have := (div_lt_one b0).2 b1
      rw [neg_div]; linarith
    have v3 : -(1 + ε) < 0 := by linarith
    have P2 := view_pos Vs.u2 (vp := 1 + ε) (ve := -1) (vg := -(ε / 2)) u2
    refine outline_of W (ne_zero_of_pos P2) _ ![2, 3, 4, 5, 6] ![7, 8, 9, 9, 7] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [P2, view_pos Vs.u3 u3, view_pos Vs.u4 u4, view_pos Vs.v0 q5, view_pos Vs.v1 q6]
    · fin_cases j
      exacts [view_neg Vs.v2 v2, view_neg Vs.v3 v3, view_neg Vs.v4 (by linarith), view_neg Vs.v4 (by linarith), view_neg Vs.v2 v2]
  · fin_cases j
    · have e : form ![![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![J, c, k], ![0, 0, 1]] 0 1 0 (-n) = (m + n) / a := by
        simp [form]; field_simp; ring
      exact le_of_le_of_eq (div_nonneg (by linarith) a0.le) e.symm
    · have e : form ![![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![J, c, k], ![0, 0, 1]] 1 1 0 (-n) = k + J * n := by
        simp [form]
      exact le_of_le_of_eq (add_nonneg k0.le (mul_nonneg J0.le n0)) e.symm
    · have e : form ![![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![J, c, k], ![0, 0, 1]] 2 1 0 (-n) = J * (n - (1 - c - k) / J) := by
        simp [form]; field_simp; ring
      exact le_of_le_of_eq (mul_nonneg J0.le (sub_nonneg.2 nI)) e.symm
    · have e : form ![![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![J, c, k], ![0, 0, 1]] 3 1 0 (-n) = 0 := by
        simp [form]; field_simp; linear_combination -hn
      exact e.symm.le
    · have e : form ![![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![J, c, k], ![0, 0, 1]] 4 1 0 (-n) = b / a := by
        simp [form]; ring
      exact le_of_le_of_eq (div_nonneg b0.le a0.le) e.symm

/-- The theorem for one solid, without the linear map. -/
theorem solid (W : Ring x U V a b m i d f J c k) {y : ℝ} (es : s * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (hR : (1 - i) * R = f - d * s)
    (hH : i * H - d * s0 + f = 1) (hA : J * H + c * s0 + k = 1) (hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1))
    (hN : N * (i * b - d) = b * (1 - f) + d * (m - a)) (hn : n * (b * J + c) = b * (1 - k) + c * (a - m))
    (b1 : 1 < b) (rs : s0 * b < m) (y0 : 0 < y) (yR : y * R < s) (yb : y * b < 1)
    (u1 : (m * G + 1 - a) / b < G * s) (u2 : (m * G + 1 - a) / b - y < G * (s - R * y)) (v1 : (N + m - a) / b < s)
    (v2 : (N + m - a) / b - N * y < s - R * y) (Nv : (N + m - a) / b < N)
    (hD : s < H - (s0 - s) / y) (main : R + (s0 - s) / y - s0 < n * (1 - s / (H - (s0 - s) / y))) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have J0 : 0 < J := i0.trans W.iJ
  have i1 : i < 1 := W.iJ.trans J1
  obtain ⟨R1, Vs, F1⟩ := faces W es hR hH hA hG hN
  -- the face `046` seen from the vertex `5`
  have I1 : (1 - c - k) / J < 1 := by
    obtain ⟨t, t0, h⟩ := Vs.v4
    have h1 : 0 < ⟪V 4, x 6 - x 5⟫ := off' W.b4 6 5
    have e : x 6 - x 5 = view x 0 0 1 - view x 1 0 0 := by
      simp only [view, one_smul, zero_smul, add_zero, zero_add, sub_sub_sub_cancel_right]
    rw [e, inner_sub_right, h, h] at h1
    have h2 : t * ((1 - c - k) / J - 1) < 0 := by linear_combination h1
    have h3 := neg_of_mul_neg_right h2 t0.le
    linarith
  -- the face `016` seen from the vertex `5`
  have H1 : H < 1 := by
    obtain ⟨t, t0, h⟩ := Vs.v0
    have h1 : 0 < ⟪V 0, x 6 - x 5⟫ := off' W.b0 6 5
    have e : x 6 - x 5 = view x 0 0 1 - view x 1 0 0 := by
      simp only [view, one_smul, zero_smul, add_zero, zero_add, sub_sub_sub_cancel_right]
    rw [e, inner_sub_right, h, h] at h1
    have h2 : t * (H - 1) < 0 := by linear_combination h1
    have h3 := neg_of_mul_neg_right h2 t0.le
    linarith
  have ss := Vs.ss
  have s01 := Vs.s01
  have s00 : 0 < s := (mul_pos y0 (one_pos.trans R1)).trans yR
  have ys : y < s := (le_mul_of_one_le_right y0.le R1.le).trans_lt yR
  have y1 : y < 1 := by linarith
  have yb' : y < 1 / b := (lt_div_iff₀ b0).2 yb
  have rs' : s0 < m / b := (lt_div_iff₀ b0).2 rs
  have Hs : s0 < H := by
    have h2 : s0 - s ≤ (s0 - s) / y := by
      rw [le_div_iff₀ y0]
      exact mul_le_of_le_one_right (sub_pos.2 ss).le y1.le
    linarith
  have H0 : 0 < H := (s00.trans ss).trans Hs
  have n1 : 1 < n := one_lt_n y0 s00 ss s01 yR R1 H1 hD main
  -- the five rows
  have pdq : ∀ z0 z1 z2 : ℝ, 0 ≤ z0 → 0 ≤ z2 → z1 = 0 → ∀ j, 0 ≤ form ![![i, -d, f], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] j z0 z1 z2 := by
    intro z0 z1 z2 h0 h2 h1 j
    have a0 := mul_nonneg d0.le h0
    have a2 := mul_nonneg d0.le h2
    subst h1
    fin_cases j
    · exact le_of_le_of_eq a2 (by simp [form])
    · exact le_of_eq (by simp [form])
    · exact le_of_le_of_eq a0 (by simp [form])
    · exact le_of_le_of_eq (add_nonneg a0 a2) (by simp [form]; ring)
  have apdq : ∀ z0 z1 z2 : ℝ, z0 ≤ 0 → z2 ≤ 0 → z1 = 0 → ∀ j, 0 ≤ form ![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] j z0 z1 z2 := by
    intro z0 z1 z2 h0 h2 h1 j
    have a0 : 0 ≤ c * -z0 := mul_nonneg c0.le (neg_nonneg.2 h0)
    have a2 : 0 ≤ c * -z2 := mul_nonneg c0.le (neg_nonneg.2 h2)
    subst h1
    fin_cases j
    · exact le_of_le_of_eq a2 (by simp [form])
    · exact le_of_eq (by simp [form])
    · exact le_of_le_of_eq a0 (by simp [form])
    · exact le_of_le_of_eq (add_nonneg a0 a2) (by simp [form]; ring)
  have q1 := rows_apdq W hL Vs F1 I1 R1 H0 H1 (y := 0) (z0 := -1) (z1 := 0) (z2 := 0) le_rfl (one_div_pos.2 b0) (by linarith) (by linarith [s00.trans ss])
    (by linarith) (apdq _ _ _ (by norm_num) le_rfl rfl)
  have zr : s - R * y < m / b := by
    have := mul_pos (one_pos.trans R1) y0
    linarith
  have q2 := rows_bpdq W hL Vs R1 H1 (y := 0) (z0 := 0) (z1 := 0) (z2 := 1) le_rfl (one_div_pos.2 b0) (by linarith) (by linarith)
    (by simpa using u1) (by simpa using v1) (pdq _ _ _ le_rfl zero_le_one rfl)
  have q3 := rows_bpdq W hL Vs R1 H1 (y := y) (z0 := 1) (z1 := 0) (z2 := 0) y0.le yb' zr (by linarith) u2 v2 (pdq _ _ _ zero_le_one le_rfl rfl)
  have Hy : H * y ≤ y := mul_le_of_le_one_left y0.le H1.le
  have Hy0 := mul_pos H0 y0
  have q4 := rows_apdq W hL Vs F1 I1 R1 H0 H1 (y := y) (z0 := 0) (z1 := 0) (z2 := -1) y0.le yb' (by linarith) (by linarith)
    (by
      have := mul_lt_mul_of_pos_left y1 (sub_pos.2 H1)
      linarith) (apdq _ _ _ le_rfl (by norm_num) rfl)
  have q5 := row_cdeaq W hL Vs F1 I1 b1 Hs Nv hn (zero_le_one.trans n1.le) (I1.le.trans n1.le)
  have pn : x 5 - x 3 ≠ 0 := fun h => Δ (by rw [h]; simp [det3])
  simp only [view] at q1 q2 q3 q4 q5
  generalize x 5 - x 3 = p at q1 q2 q3 q4 q5 pn
  generalize x 6 - x 3 = g at q1 q2 q3 q4 q5
  generalize x 4 - x 3 = e at q1 q2 q3 q4 q5
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm p e, real_inner_comm p g,
    real_inner_comm e g] at q1 q2 q3 q4 q5
  refine cancel (M := ⟪p, e⟫) (E := ⟪e, g⟫) (T := ⟪p, g⟫) (Q := ⟪g, g⟫) (P := ⟪p, p⟫) y0 s00 ss s01 yR R1 H1 (real_inner_self_pos.2 pn) ?_ ?_ ?_ ?_ ?_ hD main
  · linear_combination q1
  · linear_combination q2
  · linear_combination q3
  · linear_combination q4
  · linear_combination q5

end SecondPentagonView

open SecondPentagonView StoppedWall in
theorem bipyramidWithSecondPentagonViewLocally : BipyramidWithSecondPentagonViewLocally := by
  intro x U V a b m i d f J c k s R H s0 G N n y U0 U1 U2 U3 U4 V0 V1 V2 V3 V4 hm hA hB c0 d0 iJ J1 es hR hH hJ hG hN hn b1 rs y0 yR yb u1 u2 v1 v2 Nv hD main A
  have W : Ring x U V a b m i d f J c k := ⟨U0, U1, U2, U3, U4, V0, V1, V2, V3, V4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact solid (W.map A) es hR hH hJ hG hN hn b1 rs y0 yR yb u1 u2 v1 v2 Nv hD main

/-- **An example** which satisfies all the inequalities: `a = 2101 / 100`, `b = 100`, `m = 20`, `i = 2 / 5`, `d = 1`, `f = 701 / 1000`, `J = 1 / 2`, `c = 1 / 2`, `k = 9 / 20`, with the tilt `y = 9 / 1000`.
Here `x 3 = 0` and `p`, `e`, `g` are the unit vectors. -/
private theorem bipyramidWithASecondPentagonViewExample :
    let x : Fin 7 → ℝ³ := ![!₂[1 / 2, 1 / 2, 9 / 20], !₂[2 / 5, -1, 701 / 1000], !₂[100 / 2101, -(10000 / 2101), 2000 / 2101], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j)) := by
  intro x
  have face : ∀ (t : Finset (Fin 7)) (n0 n1 n2 v : ℝ),
      (∀ j : Fin 7, (j ∈ t → n0 * x j 0 + n1 * x j 1 + n2 * x j 2 = v) ∧ (j ∉ t → n0 * x j 0 + n1 * x j 1 + n2 * x j 2 < v)) →
      IsOuterNormal x t !₂[n0, n1, n2] := by
    intro t n0 n1 n2 v h
    refine PairOfOutlines.isOuterNormal v fun j => ?_
    have e : ⟪!₂[n0, n1, n2], x j⟫ = n0 * x j 0 + n1 * x j 1 + n2 * x j 2 := by
      simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
    rw [e]; exact h j
  have vec : ∀ (p q : ℝ³), p 0 = q 0 → p 1 = q 1 → p 2 = q 2 → p = q := fun p q h0 h1 h2 => by
    ext j; fin_cases j
    exacts [h0, h1, h2]
  refine bipyramidWithSecondPentagonViewLocally x
    ![!₂[1601 / 1600, 161 / 1600, 1], !₂[1, -(67567 / 1670000), 1333 / 1670], !₂[0, -(1 / 5), -1], !₂[0, 0, -1], !₂[1, 1, 0]]
    ![!₂[1399 / 1400, 141 / 1400, 1], !₂[963 / 1300, -(7 / 2600), 1], !₂[-1, -(1 / 100), 0], !₂[-1, 0, 0], !₂[1 / 10, 1, 1]]
    (2101 / 100) 100 20 (2 / 5) 1 (701 / 1000) (1 / 2) (1 / 2) (9 / 20) (161 / 1600) (1601 / 1600) (1399 / 1400) (141 / 1400) (1333 / 1670) (963 / 1300) (11101 / 10100) (9 / 1000)
    (face _ _ _ _ (1601 / 1600) ?_) (face _ _ _ _ 1 ?_) (face _ _ _ _ 0 ?_) (face _ _ _ _ 0 ?_) (face _ _ _ _ 1 ?_)
    (face _ _ _ _ 1 ?_) (face _ _ _ _ 1 ?_) (face _ _ _ _ 0 ?_) (face _ _ _ _ 0 ?_) (face _ _ _ _ 1 ?_)
    ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  iterate 10
    · intro j; fin_cases j <;> simp [x] <;> norm_num
  iterate 3
    · refine vec _ _ ?_ ?_ ?_ <;> simp [x] <;> norm_num

end MinimalityExtra
