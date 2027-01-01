module

public import MinimalityExtra
public import MinimalityExtra.RowsOfABipyramidOutline
public import MinimalityExtra.PentagonalBipyramid.Statements3

/-!
# A bipyramid over a pentagon: a cancellation with one pentagonal view

The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and the apices `P`, `Q`. With `D` as origin, `p = P - D`, `e = E - D`, `g = Q - D`.

- `cancel`: the five scalar rows contradict each other.
- `rows_apdq`, `rows_bpeq`, `rows_bcdeq`: the rows from the four views.

Proof of `BipyramidWithPentagonViewLocally`; the rows of an outline are in `MinimalityExtra.RowsOfABipyramidOutline`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace PentagonView

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring outline_of ringFaces)
open SweepThroughAFace (view inner_view small limit view_pos view_neg ne_zero_of_pos)
open SweepThroughAFace (ValuesAnyG)
open BipyramidOutlineRows (form row_lim back faces)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 R G N : ℝ}

/-- **The cancellation.** The letters are the inner products `E = |e|²`, `M = e·p`, `N = e·g`, `T = p·g`, `Q = |g|²`. -/
theorem cancel {j d f Y r t B s0 E M N T Q : ℝ} (j0 : 0 < j) (f0 : 0 < f) (r0 : 0 < r) (Y0 : 0 < Y) (s00 : 0 < s0) (ft : f * t = r * B) (E0 : 0 < E) (B0 : 0 < B)
    (dr : d * r ≤ f) (main : s0 * (j + Y * B + max (d - f) 0 * (1 + Y)) < Y * (B - j))
    (hU : M ≤ s0 * T) (hM : E ≤ M) (hN : E ≤ N) (hY : 0 ≤ j * M + d * E + (d * Y - f) * N + j * Y * T - f * Y * Q)
    (hw : 0 ≤ E - N + t * M - t * T - r * N + r * Q) : False := by
  have tilt : r * (d * Y - f) ≤ f * Y * (1 + r) := by
    have h1 := mul_le_mul_of_nonneg_left dr Y0.le
    have h2 := mul_pos r0 f0
    have h3 := mul_pos (mul_pos f0 Y0) r0
    linear_combination h1 + h2.le + h3.le
  have hD : d - f ≤ max (d - f) 0 := le_max_left _ _
  have D0 : 0 ≤ max (d - f) 0 := le_max_right _ _
  generalize max (d - f) 0 = D at hD D0 main
  have T0 : 0 < T := pos_of_mul_pos_right (E0.trans_le (hM.trans hU)) s00.le
  obtain ⟨q, hq⟩ : ∃ q, q * r = f * Y := ⟨f * Y / r, div_mul_cancel₀ _ r0.ne'⟩
  have q0 : 0 ≤ q := nonneg_of_mul_nonneg_left (hq ▸ (mul_pos f0 Y0).le) r0
  have qt : q * t = Y * B := by
    have : r * (q * t) = r * (Y * B) := by linear_combination t * hq + Y * ft
    exact mul_left_cancel₀ r0.ne' this
  have sum := add_nonneg (mul_nonneg q0 hw) hY
  have e : q * (E - N + t * M - t * T - r * N + r * Q) + (j * M + d * E + (d * Y - f) * N + j * Y * T - f * Y * Q) =
      (j + Y * B) * M + (d + q) * E + (d * Y - f - q * (1 + r)) * N + Y * (j - B) * T := by
    linear_combination (M - T) * qt + Q * hq
  rw [e] at sum
  have κ : d * Y - f - q * (1 + r) ≤ 0 := by
    have : r * (d * Y - f - q * (1 + r)) ≤ 0 := by
      have e : r * (d * Y - f - q * (1 + r)) = r * (d * Y - f) - f * Y * (1 + r) := by linear_combination -(1 + r) * hq
      linarith
    exact nonpos_of_mul_nonpos_right this r0
  have h1 := mul_le_mul_of_nonpos_left hN κ
  have h2 : (d + q) * E + (d * Y - f - q * (1 + r)) * E = (d - f) * (1 + Y) * E := by linear_combination (-E) * hq
  have h3 : (d - f) * (1 + Y) * E ≤ D * (1 + Y) * M :=
    mul_le_mul (mul_le_mul_of_nonneg_right hD (by linarith)) hM E0.le (mul_nonneg D0 (by linarith))
  have K0 : 0 ≤ j + Y * B + D * (1 + Y) := by
    have := mul_nonneg Y0.le B0.le
    have := mul_nonneg D0 (by linarith : (0 : ℝ) ≤ 1 + Y)
    linarith
  have h4 := mul_le_mul_of_nonneg_left hU K0
  have h5 := mul_lt_mul_of_pos_right main T0
  linarith

/-- The view `e - s0 g`, with the outline `0 5 3 6`. -/
theorem rows_apdq (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (F1 : (1 - J - c) / k < 1) (s10 : 0 ≤ s1) (rs : s0 < m / b) :
    0 ≤ ⟪view x 0 1 (-s0), view x (-1) 0 0⟫ := by
  obtain ⟨-, b0, -, -, -, -, -, -⟩ := W.pos
  have c0 := W.c0
  have s00 : 0 < s0 := s10.trans_lt Vs.ss
  have s01 := Vs.s01
  have ss := Vs.ss
  have Fs : (1 - J - c) / k * s0 < 1 := by
    have := mul_lt_mul_of_pos_right F1 s00
    linarith
  obtain ⟨h, hh⟩ : ∃ h, h = |H| + 1 := ⟨_, rfl⟩
  have hH : 0 < H + h := by
    have := neg_abs_le H
    linarith
  have key := row_lim (r := ![0, 5, 3, 6]) (by decide) hL ![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] (fun j => ?_)
    (u0 := fun ε => -ε) (u1 := fun _ => 1) (u2 := fun ε => -s0 - h * ε) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 1
    (by simp [form]) (z0 := -1) (z1 := 0) (z2 := 0) (fun j => ?_)
  · simpa using key
  · fin_cases j <;> simp [view, W.hA]
  · have p0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(R * -ε + s1 * 1 + (-s0 - h * ε)) := small (by fun_prop) (by simp; linarith)
    have p2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(-(m / b) * 1 - (-s0 - h * ε)) := small (by fun_prop) (by simp; linarith)
    have p3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(-s0 - h * ε) := small (by fun_prop) (by simpa using s00)
    have p4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -ε + 1 + (1 - J - c) / k * (-s0 - h * ε) := small (by fun_prop) (by simp; linarith)
    have p7 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(-(-ε) - 1 / b) := small (by fun_prop) (by simpa using b0)
    have p9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (1 - c - k) / J * -ε + 1 + (-s0 - h * ε) := small (by fun_prop) (by simp; linarith)
    filter_upwards [p0, p2, p3, p4, p7, p9, self_mem_nhdsWithin] with ε q0 q2 q3 q4 q7 q9 (ε0 : 0 < ε)
    have v5 : H * -ε + s0 * 1 + (-s0 - h * ε) < 0 := by
      have := mul_pos hH ε0
      linarith
    have P3 := view_pos Vs.u3 (vp := -ε) (ve := 1) (vg := -s0 - h * ε) q3
    refine outline_of W (ne_zero_of_pos P3) _ ![4, 3, 8, 9] ![0, 2, 7, 5] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [view_pos Vs.u4 q4, P3, view_pos Vs.v3 (by linarith), view_pos Vs.v4 q9]
    · fin_cases j
      exacts [view_neg Vs.u0 (by linarith), view_neg Vs.u2 (by linarith), view_neg Vs.v2 (by rw [show -(-ε) - 1 / b = -(-(-(-ε) - 1 / b)) by ring]; linarith), view_neg Vs.v0 v5]
  · fin_cases j <;> simp [form] <;> linarith

/-- The views `e` and `e + y g`, with the outline `1 5 4 6`. -/
theorem rows_bpeq (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (s10 : 0 ≤ s1) (R1 : 1 < R) {y z0 z1 z2 : ℝ} {g : ℝ → ℝ} (cg : Continuous g) (g0 : g 0 = y) (gp : ∀ ε, 0 < ε → 0 < g ε)
    (uy : (m * G + 1 - a) / b + G * y < 0) (vy : (N + m - a) / b + y < 0) (Fy : 0 < 1 + (1 - J - c) / k * y) (y0 : 0 ≤ y)
    (hz : ∀ j, 0 ≤ form ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] j z0 z1 z2) : 0 ≤ ⟪view x 0 1 y, view x z0 z1 z2⟫ := by
  have s00 : 0 < s0 := s10.trans_lt Vs.ss
  have key := row_lim (r := ![1, 5, 4, 6]) (by decide) hL ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] (fun j => ?_)
    (u0 := fun ε => ε) (u1 := fun _ => 1) (u2 := g) (by fun_prop) (by fun_prop) cg ?_ 1
    (by simp [form, g0]; linarith) hz
  · simpa [g0] using key
  · fin_cases j <;> simp [view, W.hB, sub_eq_add_neg]; abel
  · have p1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(ε + (m * G + 1 - a) / b * 1 + G * g ε) := small (by fun_prop) (by simp [g0]; linarith)
    have p4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε + 1 + (1 - J - c) / k * g ε := small (by fun_prop) (by simpa [g0] using Fy)
    have p5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < H * ε + s0 * 1 + g ε := small (by fun_prop) (by simp [g0]; linarith)
    have p6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(N * ε + (N + m - a) / b * 1 + g ε) := small (by fun_prop) (by simp [g0]; linarith)
    have p9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (1 - c - k) / J * ε + 1 + g ε := small (by fun_prop) (by simp [g0]; linarith)
    filter_upwards [p1, p4, p5, p6, p9, self_mem_nhdsWithin] with ε q1 q4 q5 q6 q9 (ε0 : 0 < ε)
    have gε := gp ε ε0
    have v0 : 0 < R * ε + s1 * 1 + g ε := by
      have := mul_pos (one_pos.trans R1) ε0
      linarith
    have P0 := view_pos Vs.u0 (vp := ε) (ve := 1) (vg := g ε) v0
    refine outline_of W (ne_zero_of_pos P0) _ ![0, 4, 9, 5] ![1, 3, 8, 6] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [P0, view_pos Vs.u4 q4, view_pos Vs.v4 q9, view_pos Vs.v0 q5]
    · fin_cases j
      exacts [view_neg Vs.u1 (by linarith), view_neg Vs.u3 (by linarith), view_neg Vs.v3 (by linarith), view_neg Vs.v1 (by linarith)]

/-- The view `e + X p - (m / b) g`, a limit of views with the outline `1 2 3 4 6`. -/
theorem rows_bcdeq (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (a1 : 1 < a) (hN : N * (i * b - d) = b * (1 - f) + d * (m - a)) (hu : (m * G + 1 - a) / b = m / b * G - (a - 1) / b) (v1 : (N + m - a) / b < 0) (turn : 0 ≤ i * (b - m) + f - d)
    {X : ℝ} (hX : (a - 1) / b ≤ X) (V0 : m / b < s0 + H * X) (V4 : m / b < 1 + (1 - c - k) / J * X) (V1 : N * X + (N + m - a) / b < m / b) :
    0 ≤ ⟪view x X 1 (-(m / b)), view x 0 1 (-1)⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have d0 := W.d0
  have G1 := Vs.G1
  have X0 : 0 < X := (div_pos (sub_pos.2 a1) b0).trans_le hX
  obtain ⟨r, hr⟩ : ∃ r, r = m / b := ⟨_, rfl⟩
  have r0 : 0 < r := hr ▸ div_pos m0 b0
  rw [← hr] at V0 V4 V1 hu ⊢
  have key := row_lim (r := ![1, 2, 3, 4, 6]) (by decide) hL ![![i, -d, f], ![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![0, 0, 1]] (fun j => ?_)
    (u0 := fun ε => X + ε) (u1 := fun _ => 1) (u2 := fun ε => -r - ε / 2) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 2
    (by simp [form]; linarith) (z0 := 0) (z1 := 1) (z2 := -1) (fun j => ?_)
  · simpa using key
  · fin_cases j
    · simp [view, W.hB, sub_eq_add_neg]; abel
    · exact back W
    · simp [view]
    · simp [view]
    · simp [view]
  · have p5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < H * (X + ε) + s0 * 1 + (-r - ε / 2) := small (by fun_prop) (by simp; linarith)
    have p6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(N * (X + ε) + (N + m - a) / b * 1 + (-r - ε / 2)) := small (by fun_prop) (by simp; linarith)
    have p9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (1 - c - k) / J * (X + ε) + 1 + (-r - ε / 2) := small (by fun_prop) (by simp; linarith)
    filter_upwards [p5, p6, p9, self_mem_nhdsWithin] with ε q5 q6 q9 (ε0 : 0 < ε)
    have v1 : 0 < X + ε + (m * G + 1 - a) / b * 1 + G * (-r - ε / 2) := by
      have e : X + ε + (m * G + 1 - a) / b * 1 + G * (-r - ε / 2) = (X - (a - 1) / b) + ε * (1 - G / 2) := by rw [hu]; ring
      rw [e]; exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hX) (mul_pos ε0 (by linarith))
    have v2 : 0 < -(m / b) * 1 - (-r - ε / 2) := by rw [← hr]; linarith
    have v3 : 0 < -(-r - ε / 2) := by linarith
    have v7 : -(X + ε) - 1 / b < 0 := by
      have := one_div_pos.2 b0
      linarith
    have v8 : -(X + ε) < 0 := by linarith
    have P1 := view_pos Vs.u1 (vp := X + ε) (ve := 1) (vg := -r - ε / 2) v1
    refine outline_of W (ne_zero_of_pos P1) _ ![1, 2, 3, 9, 5] ![6, 7, 8, 8, 6] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [P1, view_pos Vs.u2 v2, view_pos Vs.u3 v3, view_pos Vs.v4 q9, view_pos Vs.v0 q5]
    · fin_cases j
      exacts [view_neg Vs.v1 (by linarith), view_neg Vs.v2 v7, view_neg Vs.v3 v8, view_neg Vs.v3 v8, view_neg Vs.v1 (by linarith)]
  · fin_cases j
    · have e : form ![![i, -d, f], ![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![0, 0, 1]] 0 0 1 (-1) = (i * (b - m) + f - d) / a := by
        simp [form]; field_simp; ring
      exact le_of_le_of_eq (div_nonneg turn a0.le) e.symm
    · have e : form ![![i, -d, f], ![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![0, 0, 1]] 1 0 1 (-1) = 1 / a := by
        simp [form]
      exact le_of_le_of_eq (one_div_pos.2 a0).le e.symm
    · simp [form]
    · simp [form]
    · have v0 : (N + m - a) / b < 1 := by linarith
      have e : form ![![i, -d, f], ![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![0, 0, 1]] 4 0 1 (-1) = (i * b - d) * (1 - (N + m - a) / b) / a := by
        simp [form]; field_simp; linear_combination hN
      exact le_of_le_of_eq (div_nonneg (mul_nonneg (sub_pos.2 di).le (by linarith)) a0.le) e.symm

/-- The theorem for one solid, without the linear map. -/
theorem solid (W : Ring x U V a b m i d f J c k) {X Y : ℝ} (hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1))
    (hN : N * (i * b - d) = b * (1 - f) + d * (m - a)) (hH : i * H - d * s0 + f = 1) (hA : J * H + c * s0 + k = 1)
    (lab : (1 - i) * k ≤ (1 - J) * f) (fd : i + f < 1 + d) (hu : m * (1 - i) < (a - 1) * f) (rs : s0 * b < m) (turn : 0 ≤ i * (b - m) + f - d)
    (hX : (a - 1) / b ≤ X) (V0 : m / b < s0 + H * X) (V4 : m / b < 1 + (1 - c - k) / J * X) (V1 : N * X + (N + m - a) / b < m / b) (Y0 : 0 < Y)
    (uY : (m * G + 1 - a) / b + G * Y < 0) (vY : (N + m - a) / b + Y < 0) (FY : 0 < 1 + (1 - J - c) / k * Y)
    (main : s0 * ((1 - i) + Y * (f * X / (m / b)) + max (d - f) 0 * (1 + Y)) < Y * (f * X / (m / b) - (1 - i))) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have J0 : 0 < J := i0.trans W.iJ
  have j0 : 0 < 1 - i := by linarith [W.iJ]
  have f0 : 0 < f := by
    have h : 0 < b * f := (mul_pos d0 m0).trans (by linarith)
    exact pos_of_mul_pos_right h b0.le
  have a1 : 1 < a := by
    have h : 0 < (a - 1) * f := (mul_pos m0 j0).trans hu
    have := pos_of_mul_pos_left h f0.le
    linarith
  -- the values of the face normals on a view
  have den : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 j0) (mul_pos d0 (sub_pos.2 J1))
  obtain ⟨s1, es⟩ : ∃ s1, s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k := ⟨_, div_mul_cancel₀ _ den.ne'⟩
  have s10 : 0 ≤ s1 := nonneg_of_mul_nonneg_left (es ▸ sub_nonneg.2 lab) den
  obtain ⟨R, hR⟩ : ∃ R, (1 - i) * R = f - d * s1 := ⟨(f - d * s1) / (1 - i), by field_simp⟩
  obtain ⟨R1, Vs, F1⟩ := faces W es hR hH hA hG hN
  have u0 : (m * G + 1 - a) / b < 0 := by
    have e : (b * f - d * m) * (m * G + 1 - a) = b * (m * (1 - i) - (a - 1) * f) := by linear_combination m * hG
    have h := neg_of_mul_neg_right (e ▸ mul_neg_of_pos_of_neg b0 (sub_neg.2 hu)) L0.le
    exact div_neg_of_neg_of_pos h b0
  have v0 : (N + m - a) / b < 0 := by linarith
  -- the five rows
  have r1 := rows_apdq W hL Vs F1 s10 ((lt_div_iff₀ b0).2 rs)
  have side : ∀ z0 z1 z2 : ℝ, 0 ≤ z0 + z1 + z2 → 0 ≤ (1 - f + d) * z0 + i * z1 + i * z2 → 0 ≤ d * z0 + (f - 1 + i) * z1 + d * z2 →
      0 ≤ f * z0 + f * z1 + (1 - i + d) * z2 → ∀ j, 0 ≤ form ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] j z0 z1 z2 := by
    intro z0 z1 z2 h0 h1 h2 h3 j
    fin_cases j
    · exact le_of_le_of_eq h3 (by simp [form]; ring)
    · exact le_of_le_of_eq h0 (by simp [form]; ring)
    · exact le_of_le_of_eq h1 (by simp [form]; ring)
    · exact le_of_le_of_eq h2 (by simp [form]; ring)
  have r2 := rows_bpeq W hL Vs s10 R1 (y := 0) (z0 := 1) (z1 := -1) (z2 := 0) (g := fun ε => ε) continuous_id rfl (fun ε h => h)
    (by linarith) (by linarith) (by simp) le_rfl (side _ _ _ (by linarith) (by linarith) (by linarith) (by linarith))
  have r3 := rows_bpeq W hL Vs s10 R1 (y := 0) (z0 := 0) (z1 := -1) (z2 := 1) (g := fun ε => ε) continuous_id rfl (fun ε h => h)
    (by linarith) (by linarith) (by simp) le_rfl (side _ _ _ (by linarith) (by linarith) (by linarith) (by linarith))
  have r4 := rows_bpeq W hL Vs s10 R1 (y := Y) (z0 := 1 - i) (z1 := d) (z2 := -f) (g := fun _ => Y) continuous_const rfl (fun _ _ => Y0)
    uY vY FY Y0.le (side _ _ _ (by linarith) (le_of_le_of_eq (by linarith : (0 : ℝ) ≤ 1 + d - i - f) (by ring))
      (le_of_eq (by ring)) (le_of_eq (by ring)))
  have r5 := rows_bcdeq W hL Vs a1 hN (by ring) v0 turn hX V0 V4 V1
  have X0 : 0 < X := (div_pos (sub_pos.2 a1) b0).trans_le hX
  have dr : d * (m / b) ≤ f := by
    rw [← mul_div_assoc, div_le_iff₀ b0]
    linarith
  have Δe : x 4 - x 3 ≠ 0 := fun h => Δ (by rw [h]; simp [det3])
  simp only [view] at r1 r2 r3 r4 r5
  generalize x 5 - x 3 = p at r1 r2 r3 r4 r5
  generalize x 6 - x 3 = g at r1 r2 r3 r4 r5
  generalize x 4 - x 3 = e at r1 r2 r3 r4 r5 Δe
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm p e, real_inner_comm p g,
    real_inner_comm e g] at r1 r2 r3 r4 r5
  refine cancel (j := 1 - i) (d := d) (f := f) (Y := Y) (r := m / b) (t := X) (B := f * X / (m / b)) (s0 := s0)
    (E := ⟪e, e⟫) (M := ⟪p, e⟫) (N := ⟪e, g⟫) (T := ⟪p, g⟫) (Q := ⟪g, g⟫) j0 f0 (div_pos m0 b0) Y0
    (s10.trans_lt Vs.ss) (by field_simp) (real_inner_self_pos.2 Δe) (div_pos (mul_pos f0 X0) (div_pos m0 b0)) dr main ?_ ?_ ?_ ?_ ?_
  · linear_combination r1
  · linear_combination r2
  · linear_combination r3
  · linear_combination r4
  · linear_combination r5

end PentagonView

open PentagonView StoppedWall in
theorem bipyramidWithPentagonViewLocally : BipyramidWithPentagonViewLocally := by
  intro x U V a b m i d f J c k G N H s0 X Y U0 U1 U2 U3 U4 V0 V1 V2 V3 V4 hm hA hB c0 d0 iJ J1 hG hN hH hJ lab fd hu rs turn hX tV0 tV4 tV1 Y0 uY vY FY main A
  have W : Ring x U V a b m i d f J c k := ⟨U0, U1, U2, U3, U4, V0, V1, V2, V3, V4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact solid (W.map A) hG hN hH hJ lab fd hu rs turn hX tV0 tV4 tV1 Y0 uY vY FY main

/-- **An example** which satisfies all the inequalities with `X > (a - 1) / b`: `a = 5`, `b = 6`, `m = 9 / 2`, `i = 1 / 2`, `d = 11 / 5`, `f = 2`, `J = 3 / 4`, `c = 1 / 2`, `k = 1 / 2`, with `X = 1` and the tilt `Y = 1`.
Here `x 3 = 0` and `p`, `e`, `g` are the unit vectors. At `X = (a - 1) / b = 2 / 3` the second inequality of the position fails: `s₀ + H X = 14 / 19 < 3 / 4 = m / b`. -/
private theorem bipyramidWithAPentagonViewExample :
    let x : Fin 7 → ℝ³ := ![!₂[3 / 4, 1 / 2, 1 / 2], !₂[1 / 2, -(11 / 5), 2], !₂[1 / 5, -(6 / 5), 9 / 10], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]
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
  refine bipyramidWithPentagonViewLocally x
    ![!₂[21 / 8, 5 / 16, 1], !₂[1, -(115 / 42), -(58 / 21)], !₂[0, -(3 / 4), -1], !₂[0, 0, -1], !₂[1, 1, -(1 / 2)]]
    ![!₂[6 / 19, 10 / 19, 1], !₂[-(71 / 8), -(25 / 16), 1], !₂[-1, -(1 / 6), 0], !₂[-1, 0, 0], !₂[0, 1, 1]]
    5 6 (9 / 2) (1 / 2) (11 / 5) 2 (3 / 4) (1 / 2) (1 / 2) (-(58 / 21)) (-(71 / 8)) (6 / 19) (10 / 19) 1 1
    (face _ _ _ _ (21 / 8) ?_) (face _ _ _ _ 1 ?_) (face _ _ _ _ 0 ?_) (face _ _ _ _ 0 ?_) (face _ _ _ _ 1 ?_)
    (face _ _ _ _ 1 ?_) (face _ _ _ _ 1 ?_) (face _ _ _ _ 0 ?_) (face _ _ _ _ 0 ?_) (face _ _ _ _ 1 ?_)
    ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  iterate 10
    · intro j; fin_cases j <;> simp [x] <;> norm_num
  iterate 3
    · refine vec _ _ ?_ ?_ ?_ <;> simp [x] <;> norm_num

end MinimalityExtra
