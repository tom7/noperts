module

public import MinimalityExtra.BipyramidWithTwoScalarTests

/-!
# A bipyramid over a pentagon: two tests with two or three quadrilateral outlines

The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and the apices `P`, `Q`. With `D` as origin, `p = P - D`, `e = E - D`, `g = Q - D`,
and `a C = p - b e + m g`.

- `rowsAPCQ`: rows of the outline `A P C Q` as a limit of views.
- `rowsAtTheRim`, `rowsAtTheClosedRim`, `rowsPastTheRim`: the places where these rows are used.
- `rowU`: the row of the outline `A E D P`.
- `rowQD`: the row of the outline `A P D Q`.
- `combineFlat`, `combineForces`: the two sums of rows.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace FlatOutlines

open StoppedWall (Ring outline_of)
open SweepThroughAFace (view small view_pos view_neg ne_zero_of_pos ValuesAnyG)
open BipyramidOutlineRows (form row_lim back faces)
open ScalarTests (outlineAPDQ outlineQCPA rowsAEDP rowAPDQ)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 R G N : ℝ}

/-- Rows of the outline `A P C Q` at a limit of views `u₀ p - b e + u₂ g` with this outline: `P` and `Q` are at least as high as `C` and `A`. -/
theorem rowsAPCQ (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x))
    (front : 0 ≤ c * (a - 1 - m) - b * (J + k - 1)) {u0 u2 : ℝ → ℝ} (h0 : Continuous u0) (h2 : Continuous u2)
    (ho : ∀ᶠ ε in 𝓝[>] (0 : ℝ), HasOutline x (view x (u0 ε) (-b) (u2 ε)) ![6, 2, 5, 0])
    (pos : 0 < b * (u2 0 - m + a - 1 + u0 0)) :
    0 ≤ ⟪view x (u0 0) (-b) (u2 0), view x (a - 1) b (-m)⟫ ∧ 0 ≤ ⟪view x (u0 0) (-b) (u2 0), view x (-1) b (a - m)⟫ ∧
      0 ≤ ⟪view x (u0 0) (-b) (u2 0), view x (1 - J) (-c) (-k)⟫ ∧ 0 ≤ ⟪view x (u0 0) (-b) (u2 0), view x (-J) (-c) (1 - k)⟫ := by
  obtain ⟨a0, -, -, -, -, -, -, -⟩ := W.pos
  have P : ∀ j : Fin 4, x (![6, 2, 5, 0] j) - x 3 = view x (![![0, 0, 1], ![1 / a, -b / a, m / a], ![1, 0, 0], ![J, c, k]] j 0)
      (![![0, 0, 1], ![1 / a, -b / a, m / a], ![1, 0, 0], ![J, c, k]] j 1) (![![0, 0, 1], ![1 / a, -b / a, m / a], ![1, 0, 0], ![J, c, k]] j 2) := by
    intro j
    fin_cases j
    · simp [view]
    · exact back W
    · simp [view]
    · simp [view, W.hA]
  have key : ∀ z0 z1 z2 : ℝ, (∀ j, 0 ≤ form ![![0, 0, 1], ![1 / a, -b / a, m / a], ![1, 0, 0], ![J, c, k]] j z0 z1 z2) →
      0 ≤ ⟪view x (u0 0) (-b) (u2 0), view x z0 z1 z2⟫ := by
    intro z0 z1 z2 hz
    refine row_lim (r := ![6, 2, 5, 0]) (by decide) hL _ P (u1 := fun _ => -b) h0 continuous_const h2 ho 0 ?_ hz
    have e : form ![![0, 0, 1], ![1 / a, -b / a, m / a], ![1, 0, 0], ![J, c, k]] 0 (u0 0) (-b) (u2 0) = b * (u2 0 - m + a - 1 + u0 0) / a := by
      simp [form]; field_simp; ring
    rw [e]; exact div_pos pos a0
  have q : 0 ≤ (c * (a - 1 - m) - b * (J + k - 1)) / a := div_nonneg front a0.le
  refine ⟨key _ _ _ (fun j => ?_), key _ _ _ (fun j => ?_), key _ _ _ (fun j => ?_), key _ _ _ (fun j => ?_)⟩
  all_goals fin_cases j <;> simp [form] <;> field_simp <;> ring_nf <;> nlinarith

/-- The rows at `a C + B p`, for `B = 0` and for larger `B` up to where the first face turns. -/
theorem rowsAtTheRim (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (R1 : 1 < R) (ck : 1 < c + k) (n0 : b * s1 < m) (mb : m ≤ b) {B : ℝ} (B0 : 0 ≤ B) (w4 : k * (1 - b) + (1 - J - c) * m < 0)
    (w4B : k * (1 + B - b) + (1 - J - c) * m ≤ 0) (w0 : 0 < H + m - b * s0) (w0B : 0 ≤ H * (1 + B) + m - b * s0) (w6 : 0 ≤ a + B * N)
    (front : 0 ≤ c * (a - 1 - m) - b * (J + k - 1)) :
    0 ≤ ⟪view x (1 + B) (-b) m, view x (a - 1) b (-m)⟫ ∧ 0 ≤ ⟪view x (1 + B) (-b) m, view x (-1) b (a - m)⟫ ∧
      0 ≤ ⟪view x (1 + B) (-b) m, view x (1 - J) (-c) (-k)⟫ ∧ 0 ≤ ⟪view x (1 + B) (-b) m, view x (-J) (-c) (1 - k)⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, -, -, -⟩ := W.pos
  have J0 : 0 < J := i0.trans W.iJ
  have I0 : (1 - c - k) / J < 0 := div_neg_of_neg_of_pos (by linarith) J0
  have bb : b ≠ 0 := b0.ne'
  have eu : (m * G + 1 - a) / b * -b = -(m * G + 1 - a) := by rw [mul_neg, div_mul_cancel₀ _ bb]
  have ev : (N + m - a) / b * -b = -(N + m - a) := by rw [mul_neg, div_mul_cancel₀ _ bb]
  have er : -(m / b) * -b = m := by rw [neg_mul_neg, div_mul_cancel₀ _ bb]
  have eb : -b / b = -1 := by rw [neg_div, div_self bb]
  have F4 : (1 - J - c) / k * m < b - 1 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ k0]; linarith
  have F4B : (1 - J - c) / k * m ≤ b - 1 - B := by
    rw [div_mul_eq_mul_div, div_le_iff₀ k0]; linarith
  have key := rowsAPCQ W hL front (u0 := fun ε => 1 + (1 - ε) * B + ε ^ 2) (u2 := fun ε => m + ε ^ 2) (by fun_prop) (by fun_prop) ?_ ?_
  · simpa using key
  · have q4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(1 - b + (1 - J - c) / k * m) - ε * (1 + (1 - J - c) / k) :=
      small (by fun_prop) (by simp; linarith)
    have q5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < H + m - b * s0 + ε * (H + 1) := small (by fun_prop) (by simpa using w0)
    have q6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a + ε * (N + 1) := small (by fun_prop) (by simpa using a0)
    have q1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a + G * ε ^ 2 := small (by fun_prop) (by simpa using a0)
    have q9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -((1 - c - k) / J) - ε ^ 2 := small (by fun_prop) (by simpa using I0)
    have q7 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 := eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds one_pos)
    filter_upwards [q1, q4, q5, q6, q7, q9, self_mem_nhdsWithin] with ε p1 p4 p5 p6 p7 p9 (ε0 : 0 < ε)
    have ε1 : 0 ≤ 1 - ε := by linarith
    have ε2 : 0 < ε ^ 2 := pow_pos ε0 2
    have t0 : 0 ≤ (1 - ε) * B := mul_nonneg ε1 B0
    have x1 : 1 ≤ 1 + (1 - ε) * B + ε ^ 2 := by linarith
    have h4 : 1 + (1 - ε) * B + ε ^ 2 + -b + (1 - J - c) / k * (m + ε ^ 2) < 0 := by
      refine neg_pos.1 ?_
      have h1 := mul_nonneg ε1 (sub_nonneg.2 F4B)
      have h2 := mul_pos ε0 p4
      linear_combination h1 + h2
    have h5 : 0 < H * (1 + (1 - ε) * B + ε ^ 2) + s0 * -b + (m + ε ^ 2) := by
      have h1 := mul_nonneg ε1 w0B
      have h2 := mul_pos ε0 p5
      linear_combination h1 + h2
    have h6 : 0 < N * (1 + (1 - ε) * B + ε ^ 2) + (N + m - a) / b * -b + (m + ε ^ 2) := by
      have h1 := mul_nonneg ε1 w6
      have h2 := mul_pos ε0 p6
      rw [ev]; linear_combination h1 + h2
    have h9 : (1 - c - k) / J * (1 + (1 - ε) * B + ε ^ 2) ≤ (1 - c - k) / J := by
      have := mul_le_mul_of_nonpos_left x1 I0.le
      simpa using this
    have hR : 0 ≤ R * (1 + (1 - ε) * B + ε ^ 2) := mul_nonneg (by linarith) (by linarith)
    refine outlineQCPA W Vs (by linarith) ?_ (by rw [er]; linarith) h4 h5 h6 (by rw [eb]; linarith) (by linarith)
    rw [eu]; linear_combination t0 + ε2 + p1
  · have : 0 < b * (a + B) := mul_pos b0 (by linarith)
    show 0 < b * (m + (0 : ℝ) ^ 2 - m + a - 1 + (1 + (1 - 0) * B + 0 ^ 2))
    exact this.trans_eq (by ring)

/-- The rows at the view `p - b e + m g` at the rim, also with `b s0 = H + m`. -/
theorem rowsAtTheClosedRim (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (R1 : 1 < R) (ck : 1 < c + k) (n0 : b * s1 < m) (mb : m ≤ b) (w4 : k * (1 - b) + (1 - J - c) * m < 0) (w0 : 0 ≤ H + m - b * s0)
    (front : 0 ≤ c * (a - 1 - m) - b * (J + k - 1)) :
    0 ≤ ⟪view x 1 (-b) m, view x (a - 1) b (-m)⟫ ∧ 0 ≤ ⟪view x 1 (-b) m, view x (-1) b (a - m)⟫ ∧
      0 ≤ ⟪view x 1 (-b) m, view x (1 - J) (-c) (-k)⟫ ∧ 0 ≤ ⟪view x 1 (-b) m, view x (-J) (-c) (1 - k)⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, -, -, -⟩ := W.pos
  have J0 : 0 < J := i0.trans W.iJ
  have I0 : (1 - c - k) / J < 0 := div_neg_of_neg_of_pos (by linarith) J0
  have bb : b ≠ 0 := b0.ne'
  have eu : (m * G + 1 - a) / b * -b = -(m * G + 1 - a) := by rw [mul_neg, div_mul_cancel₀ _ bb]
  have ev : (N + m - a) / b * -b = -(N + m - a) := by rw [mul_neg, div_mul_cancel₀ _ bb]
  have er : -(m / b) * -b = m := by rw [neg_mul_neg, div_mul_cancel₀ _ bb]
  have eb : -b / b = -1 := by rw [neg_div, div_self bb]
  have F4 : 1 - b + (1 - J - c) / k * m < 0 := by
    have e : 1 - b + (1 - J - c) / k * m = (k * (1 - b) + (1 - J - c) * m) / k := by field_simp
    rw [e]; exact div_neg_of_neg_of_pos w4 k0
  obtain ⟨K, hK⟩ : ∃ K, K = |H| + 1 := ⟨_, rfl⟩
  have HK : 0 < H + K := by have := neg_abs_le H; linarith
  have K0 : 0 < K := by have := abs_nonneg H; linarith
  have key := rowsAPCQ W hL front (u0 := fun ε => 1 + ε ^ 2) (u2 := fun ε => m + K * ε ^ 2) (by fun_prop) (by fun_prop) ?_ ?_
  · simpa using key
  · have q4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(1 + ε ^ 2 + -b + (1 - J - c) / k * (m + K * ε ^ 2)) :=
      small (by fun_prop) (by simp; linarith)
    have q6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a + ε ^ 2 * (N + K) := small (by fun_prop) (by simpa using a0)
    have q1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a + ε ^ 2 * (1 + G * K) := small (by fun_prop) (by simpa using a0)
    have q9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -((1 - c - k) / J) - K * ε ^ 2 := small (by fun_prop) (by simpa using I0)
    filter_upwards [q1, q4, q6, q9, self_mem_nhdsWithin] with ε p1 p4 p6 p9 (ε0 : 0 < ε)
    have ε2 : 0 < ε ^ 2 := pow_pos ε0 2
    have x1 : 1 ≤ 1 + ε ^ 2 := by linarith
    have h5 : 0 < H * (1 + ε ^ 2) + s0 * -b + (m + K * ε ^ 2) := by
      have h2 := mul_pos ε2 HK
      linarith
    have h6 : 0 < N * (1 + ε ^ 2) + (N + m - a) / b * -b + (m + K * ε ^ 2) := by
      rw [ev]; linarith
    have h9 : (1 - c - k) / J * (1 + ε ^ 2) ≤ (1 - c - k) / J := by
      have := mul_le_mul_of_nonpos_left x1 I0.le
      simpa using this
    have hR : 0 ≤ R * (1 + ε ^ 2) := mul_nonneg (by linarith) (by linarith)
    have hKe : 0 < K * ε ^ 2 := mul_pos K0 ε2
    refine outlineQCPA W Vs (by linarith) ?_ (by rw [er]; linarith) (neg_pos.1 p4) h5 h6 (by rw [eb]; linarith) (by linarith)
    rw [eu]; linear_combination p1
  · have : 0 < b * a := mul_pos b0 a0
    show 0 < b * (m + K * (0 : ℝ) ^ 2 - m + a - 1 + (1 + (0 : ℝ) ^ 2))
    exact this.trans_eq (by ring)

/-- The rows at the view `p - b e + z g`, past the rim. -/
theorem rowsPastTheRim (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (R1 : 1 < R) (I0 : (1 - c - k) / J < 0) (n0 : b * s1 < m) {z : ℝ} (mz : m < z) (zb : (1 - c - k) / J + z ≤ b) (z4 : 1 - b + (1 - J - c) / k * z < 0)
    (z1 : 0 < a + G * (z - m)) (w0 : b * s0 < H + m) (front : 0 ≤ c * (a - 1 - m) - b * (J + k - 1)) :
    0 ≤ ⟪view x 1 (-b) z, view x (a - 1) b (-m)⟫ := by
  obtain ⟨a0, b0, m0, -, -, -, -, -⟩ := W.pos
  have bb : b ≠ 0 := b0.ne'
  have eu : (m * G + 1 - a) / b * -b = -(m * G + 1 - a) := by rw [mul_neg, div_mul_cancel₀ _ bb]
  have ev : (N + m - a) / b * -b = -(N + m - a) := by rw [mul_neg, div_mul_cancel₀ _ bb]
  have er : -(m / b) * -b = m := by rw [neg_mul_neg, div_mul_cancel₀ _ bb]
  have eb : -b / b = -1 := by rw [neg_div, div_self bb]
  have key := rowsAPCQ W hL front (u0 := fun ε => 1 + ε) (u2 := fun _ => z) (by fun_prop) (by fun_prop) ?_ ?_
  · simpa using key.1
  · have q0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < R * (1 + ε) + s1 * -b + z := small (by fun_prop) (by simp; linarith)
    have q1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 + ε + (m * G + 1 - a) / b * -b + G * z := small (by fun_prop) (by
      rw [add_zero, eu]; linarith)
    have q4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(1 + ε + -b + (1 - J - c) / k * z) := small (by fun_prop) (by simp; linarith)
    have q5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < H * (1 + ε) + s0 * -b + z := small (by fun_prop) (by simp; linarith)
    have q6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < N * (1 + ε) + (N + m - a) / b * -b + z := small (by fun_prop) (by
      rw [add_zero, ev]; linarith)
    filter_upwards [q0, q1, q4, q5, q6, self_mem_nhdsWithin] with ε p0 p1 p4 p5 p6 (ε0 : 0 < ε)
    have Iε := mul_neg_of_neg_of_pos I0 ε0
    exact outlineQCPA W Vs p0 p1 (by rw [er]; linarith) (neg_pos.1 p4) p5 p6 (by rw [eb]; linarith) (by linarith)
  · have : 0 < b * (z - m + a) := mul_pos b0 (by linarith)
    refine this.trans_eq ?_
    simp

/-- In the view `(1 + ell) p - a C` the vertex `P` is at least as high as `D`. -/
theorem rowU (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (ck : 1 < c + k) (mb : m ≤ b) {ell : ℝ} (hl : ell * (c + k - 1) = (b - m) * J) (uR : R * ell + b * s1 < m)
    (u4 : 0 < k * (ell + b) - (1 - J - c) * m) :
    0 ≤ ell ∧ 0 ≤ ⟪view x ell b (-m), x 5 - x 3⟫ := by
  obtain ⟨-, b0, -, k0, i0, -, -, -⟩ := W.pos
  have J0 : 0 < J := i0.trans W.iJ
  have I0 : (1 - c - k) / J < 0 := div_neg_of_neg_of_pos (by linarith) J0
  have l0 : 0 ≤ ell :=
    nonneg_of_mul_nonneg_left (hl ▸ mul_nonneg (sub_nonneg.2 mb) J0.le) (by linarith)
  have Il : (1 - c - k) / J * ell = -(b - m) := by
    rw [div_mul_eq_mul_div, div_eq_iff J0.ne']; linear_combination -hl
  have bb : b ≠ 0 := b0.ne'
  have key := (rowsAEDP W hL Vs (l := ell / b) I0 (div_nonneg l0 b0.le) ?_ ?_ ?_).1
  · have e : view x ell b (-m) = b • view x (ell / b) 1 (-(m / b)) := by
      unfold view; match_scalars <;> field_simp
    refine ⟨l0, ?_⟩
    rw [e, real_inner_smul_left]; exact mul_nonneg b0.le key
  · refine le_of_eq ?_
    rw [← mul_div_assoc, Il]; field_simp; ring
  · rw [← mul_div_assoc, div_add' _ _ _ bb, div_lt_div_iff_of_pos_right b0]; linarith
  · have e : 1 + ell / b - (1 - J - c) / k * (m / b) = (k * (ell + b) - (1 - J - c) * m) / (k * b) := by
      field_simp; ring
    rw [e]; exact div_pos u4 (mul_pos k0 b0)

/-- In the view `s₀ p - H e` of the outline `A P D Q` the vertex `D` is at least as high as `Q`. -/
theorem rowQD (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (R1 : 1 < R) (H1 : H ≤ 1) (ck : 1 < c + k) (s00 : 0 < s0) (H0 : 0 < H) (sb : b * s0 < H) (sH : s0 < H) :
    0 ≤ ⟪view x (-s0) H 0, -(x 6 - x 3)⟫ := by
  obtain ⟨-, b0, m0, k0, i0, -, -, -⟩ := W.pos
  have J0 : 0 < J := i0.trans W.iJ
  have I0 : (1 - c - k) / J < 0 := div_neg_of_neg_of_pos (by linarith) J0
  have ss := Vs.ss
  have sr : s0 < H / b := by rw [lt_div_iff₀' b0]; exact sb
  have r0 : 0 < m / b := div_pos m0 b0
  have hR : s1 * H < R * s0 := by
    have h1 : s1 * H < s0 * H := mul_lt_mul_of_pos_right ss H0
    have h2 : s0 * H ≤ s0 * R := mul_le_mul_of_nonneg_left (by linarith) s00.le
    linarith
  have key : ∀ z0 z1 z2 : ℝ, (∀ j, 0 ≤ form ![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] j z0 z1 z2) →
      0 ≤ ⟪view x (-s0) H 0, view x z0 z1 z2⟫ := by
    intro z0 z1 z2 hz
    have key := row_lim (r := ![0, 5, 3, 6]) (by decide) hL ![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] (fun j => ?_)
      (u0 := fun _ => -s0) (u1 := fun _ => H) (u2 := fun ε => -ε) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 1
      (by simp [form, H0]) hz
    · simpa only [neg_zero] using key
    · fin_cases j
      · simp [view, W.hA]
      · simp [view]
      · simp [view]
      · simp [view]
    · have q2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < m / b * H - ε := small (by fun_prop) (by simpa using mul_pos r0 H0)
      have q4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -s0 + H + (1 - J - c) / k * -ε := small (by fun_prop) (by simpa using sH)
      have q9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (1 - c - k) / J * -s0 + H + -ε := small (by fun_prop) (by
        have := mul_pos_of_neg_of_neg I0 (neg_neg_of_pos s00)
        simp only [neg_zero, add_zero]; linarith)
      filter_upwards [q2, q4, q9, self_mem_nhdsWithin] with ε p2 p4 p9 (ε0 : 0 < ε)
      have c2 : -(-s0) - H / b < 0 := by linarith
      exact outlineAPDQ W Vs (by linarith) (by linarith) (by linarith) p4 (by linarith) c2 (by linarith) p9
  have r := key 0 0 (-1) (fun j => by fin_cases j <;> simp [form] <;> linarith [W.c0, W.J1])
  have e : view x 0 0 (-1) = -(x 6 - x 3) := by simp [view]
  rwa [e] at r

/-- The sum of rows of the first test, with `o = C`, `t = P - C`. -/
theorem combineFlat {o t : ℝ³} (o0 : o ≠ 0) {a L B Δ l : ℝ} (a0 : 0 < a) (L0 : 0 < L) (B0 : 0 ≤ B) (l0 : 0 < l) (Δ0 : 0 ≤ Δ)
    (main : Δ * L * (a + B) < l * B * (a - L))
    (R1 : 0 ≤ ⟪L • (o + t) - a • o, o + t⟫) (R2 : 0 ≤ ⟪a • o + B • (o + t), Δ • o - l • t⟫) (R3 : 0 ≤ ⟪a • o, t⟫) : False := by
  have y0 : 0 ≤ ⟪o, t⟫ := by
    rw [real_inner_smul_left] at R3
    exact nonneg_of_mul_nonneg_right R3 a0
  have q0 : 0 < ⟪o, o⟫ := real_inner_self_pos.2 o0
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm o t] at R1 R2
  have h1 := mul_nonneg (mul_nonneg B0 l0.le) R1
  have h2 := mul_nonneg L0.le R2
  have h3 : 0 < (l * B * (a - L) - Δ * L * (a + B)) * ⟪o, o⟫ := mul_pos (by linarith) q0
  have h4 : Δ * L * B ≤ Δ * L * (a + B) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg Δ0 L0.le)
  have h5 : 0 ≤ (l * a * L + l * B * (a - L) - L * B * Δ) * ⟪o, t⟫ := by
    refine mul_nonneg ?_ y0
    have := mul_nonneg (mul_nonneg l0.le a0.le) L0.le
    linarith
  linarith

/-- The sum of rows of the second test. -/
theorem combineForces {p q g : ℝ³} (Δ : det3 p q g ≠ 0) {a b m s0 H ell B0 be de al : ℝ} (b0 : 0 < b) (be0 : 0 ≤ be) (de0 : 0 ≤ de) (al0 : 0 ≤ al)
    (ga0 : 0 ≤ al + be * (2 - a) + B0 + 2) (E0 : al * ell ≤ 1 + B0 - be * (a - 1))
    {Z : ℝ} (hbe : be * Z = a - m) (hde : de * H = b * (be * (m + Z) + 2 * m - a))
    (hal : al * m = be * (Z * (a - 1) - m) + (al + be * (2 - a) + B0 + 2) * (b * s0) + de * s0 + (1 + B0) * (a - m) - m)
    (R1 : 0 ≤ ⟪ell • p + b • q + (-m) • g, p⟫)
    (R2 : 0 ≤ ⟪(1 : ℝ) • p + (-b) • q + Z • g, (a - 1) • p + b • q + (-m) • g⟫)
    (R3 : 0 ≤ ⟪(0 : ℝ) • p + (1 : ℝ) • q + (-s0) • g, -p⟫)
    (R4 : 0 ≤ ⟪(-s0) • p + H • q + (0 : ℝ) • g, -g⟫)
    (R5 : 0 ≤ ⟪(1 + B0) • p + (-b) • q + m • g, (-1 : ℝ) • p + b • q + (a - m) • g⟫) : False := by
  have q0 : q ≠ 0 := by
    intro h
    exact Δ (by rw [h]; simp [det3])
  have Y0 : 0 < ⟪q, q⟫ := real_inner_self_pos.2 q0
  have T0 : 0 ≤ ⟪p, p⟫ := real_inner_self_nonneg
  have s1 := mul_nonneg al0 R1
  have s2 := mul_nonneg be0 R2
  have s3 := mul_nonneg (mul_nonneg b0.le ga0) R3
  have s4 := mul_nonneg de0 R4
  have s5 := mul_nonneg (sub_nonneg.2 E0) T0
  have s6 : 0 < b ^ 2 * (1 + be) * ⟪q, q⟫ := mul_pos (mul_pos (pow_pos b0 2) (by linarith)) Y0
  have id : al * ⟪ell • p + b • q + (-m) • g, p⟫
      + be * ⟪(1 : ℝ) • p + (-b) • q + Z • g, (a - 1) • p + b • q + (-m) • g⟫
      + b * (al + be * (2 - a) + B0 + 2) * ⟪(0 : ℝ) • p + (1 : ℝ) • q + (-s0) • g, -p⟫
      + de * ⟪(-s0) • p + H • q + (0 : ℝ) • g, -g⟫
      + ⟪(1 + B0) • p + (-b) • q + m • g, (-1 : ℝ) • p + b • q + (a - m) • g⟫
      + (1 + B0 - be * (a - 1) - al * ell) * ⟪p, p⟫ + b ^ 2 * (1 + be) * ⟪q, q⟫ = 0 := by
    simp only [inner_add_left, inner_add_right, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm p q, real_inner_comm p g, real_inner_comm q g]
    linear_combination (-⟪p, g⟫) * hal + (-(m * ⟪g, g⟫)) * hbe + (-⟪q, g⟫) * hde
  linarith

end FlatOutlines

open FlatOutlines StoppedWall in
theorem bipyramidWithTwoQuadrilateralOutlinesAndANearlyFlatVertexIsLocallyRupert :
    BipyramidWithTwoQuadrilateralOutlinesAndANearlyFlatVertexIsLocallyRupert := by
  intro y U V a b m i d f J c k s1 R H s0 N ell B0 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 es hR hHA hH hN hl ck n0 mb uR u4 B00 w4B w0 w0B w6 front
    lpos main A
  have W0 : Ring y U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  have W := W0.map A
  by_contra hL
  obtain ⟨ap, bp, mp, k0, i0, di, L0, Δ⟩ := W.pos
  obtain ⟨G, hG0⟩ : ∃ G, G = (b * (1 - i) - d * (a - 1)) / (b * f - d * m) := ⟨_, rfl⟩
  have hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := by rw [hG0, div_mul_cancel₀ _ L0.ne']
  obtain ⟨R1, Vs, -⟩ := BipyramidOutlineRows.faces W es hR hH hHA hG hN
  have Δ0 := front
  have l1 := (lt_min_iff.1 lpos).1
  have B0pos : 0 < B0 := by
    refine lt_of_le_of_ne B00 fun h => ?_
    subst h
    have l0 : 0 ≤ ell := nonneg_of_mul_nonneg_left (hl ▸ mul_nonneg (sub_nonneg.2 mb) (i0.trans iJ).le) (by linarith)
    have := mul_nonneg (mul_nonneg Δ0 (show (0 : ℝ) ≤ 1 + ell by linarith)) ap.le
    simp only [add_zero, mul_zero, zero_mul] at main
    linarith
  have w4 : k * (1 - b) + (1 - J - c) * m < 0 := by
    have := mul_pos k0 B0pos
    linarith
  obtain ⟨l0, r1⟩ := FlatOutlines.rowU W hL Vs ck mb hl uR u4
  have r3 := (FlatOutlines.rowsAtTheRim W hL Vs R1 ck n0 mb (B := 0) le_rfl w4 (by rw [add_zero]; exact w4.le) w0
    (by rw [add_zero, mul_one]; exact w0.le) (by rw [zero_mul, add_zero]; exact ap.le) front).1
  obtain ⟨e1, e2, e3, e4⟩ := FlatOutlines.rowsAtTheRim W hL Vs R1 ck n0 mb B00 w4 w4B w0 w0B w6 front
  unfold SweepThroughAFace.view at r1 r3 e1 e2 e3 e4
  beta_reduce at Δ r1 r3 e1 e2 e3 e4
  obtain ⟨p, hp⟩ : ∃ p, p = A (y 5) - A (y 3) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = A (y 4) - A (y 3) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = A (y 6) - A (y 3) := ⟨_, rfl⟩
  rw [← hp, ← hq, ← hg] at Δ
  rw [← hp, ← hq, ← hg] at r1 r3 e1 e2 e3 e4
  obtain ⟨o, ho⟩ : ∃ o, o = a⁻¹ • ((1 : ℝ) • p + (-b) • q + m • g) := ⟨_, rfl⟩
  have o0 : o ≠ 0 := by
    intro h
    rw [ho] at h
    have h' := (smul_eq_zero.1 h).resolve_left (inv_ne_zero ap.ne')
    have hp' : p = b • q - m • g := by linear_combination (norm := module) h'
    refine Δ ?_
    rw [hp']
    simp only [det3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have ao : a • o = (1 : ℝ) • p + (-b) • q + m • g := by rw [ho, smul_inv_smul₀ ap.ne']
  have eq' : b • q = p + m • g - a • o := by rw [ao]; module
  have U1 : ell • p + b • q + (-m) • g = (1 + ell) • (o + (p - o)) - a • o := by rw [eq', neg_smul]; module
  have E1 : (1 + B0) • p + (-b) • q + m • g = a • o + B0 • (o + (p - o)) := by rw [ao]; module
  have O1 : (1 + 0 : ℝ) • p + (-b) • q + m • g = a • o := by rw [ao, add_zero]
  have vt : (a - 1) • p + b • q + (-m) • g = a • (p - o) := by rw [eq', smul_sub]; module
  have vh : (-1 : ℝ) • p + b • q + (a - m) • g = a • (g - o) := by rw [eq', smul_sub]; module
  have vPA : b • ((1 - J) • p + (-c) • q + (-k) • g)
      = (c * (a - 1 - m) - b * (J + k - 1)) • o + (b - (J * b + c)) • (p - o) - (k * b + c * m) • (g - o) := by
    have e : b • ((1 - J) • p + (-c) • q + (-k) • g) = (b * (1 - J)) • p - c • (b • q) - (b * k) • g := by module
    rw [e, eq']; module
  have vQA : b • ((-J) • p + (-c) • q + (1 - k) • g)
      = (c * (a - 1 - m) - b * (J + k - 1)) • o - (J * b + c) • (p - o) + (b - (k * b + c * m)) • (g - o) := by
    have e : b • ((-J) • p + (-c) • q + (1 - k) • g) = (-(b * J)) • p - c • (b • q) + (b * (1 - k)) • g := by module
    rw [e, eq']; module
  rw [U1] at r1; rw [show p = o + (p - o) by module] at r1
  simp only [add_sub_cancel] at r1
  rw [show p = o + (p - o) by module] at r1
  rw [O1, vt, real_inner_smul_right] at r3
  rw [E1] at e1 e2 e3 e4
  rw [vt, real_inner_smul_right] at e1
  rw [vh, real_inner_smul_right] at e2
  obtain ⟨w, hw⟩ : ∃ w, w = a • o + B0 • (o + (p - o)) := ⟨_, rfl⟩
  rw [← hw] at e1 e2 e3 e4
  have t1 : 0 ≤ ⟪w, p - o⟫ := nonneg_of_mul_nonneg_right e1 ap
  have h1 : 0 ≤ ⟪w, g - o⟫ := nonneg_of_mul_nonneg_right e2 ap
  have pa := mul_nonneg bp.le e3
  have qa := mul_nonneg bp.le e4
  rw [← real_inner_smul_right, vPA] at pa
  rw [← real_inner_smul_right, vQA] at qa
  simp only [inner_add_right, inner_sub_right (𝕜 := ℝ) w (_ + _), inner_sub_right (𝕜 := ℝ) w (_ • o), real_inner_smul_right] at pa qa
  have R2 : 0 ≤ ⟪w, (c * (a - 1 - m) - b * (J + k - 1)) • o - min (J * b + c) ((J + k - 1) * b + c * (1 + m)) • (p - o)⟫ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    have hk : (J + k - 1) * b + c * (1 + m) = (J * b + c) + (k * b + c * m) - b := by ring
    rw [hk] at lpos ⊢
    rcases le_total b (k * b + c * m) with h | h
    · rw [min_eq_left (by linarith)]
      have := mul_nonneg (sub_nonneg.2 h) h1
      linarith
    · rw [min_eq_right (by linarith)]
      have h2 := mul_nonneg (show 0 ≤ k * b + c * m from add_nonneg (mul_nonneg k0.le bp.le) (mul_nonneg c0.le mp.le)) qa
      have h3 := mul_nonneg (sub_nonneg.2 h) pa
      refine nonneg_of_mul_nonneg_right (a := b) ?_ bp
      linear_combination h2 + h3
  rw [hw] at R2
  have hr1 : 0 ≤ ⟪(1 + ell) • (o + (p - o)) - a • o, o + (p - o)⟫ := by
    have e : o + (p - o) = p := by module
    rw [e]
    have := r1
    simpa only [e] using this
  have main' : (c * (a - 1 - m) - b * (J + k - 1)) * (1 + ell) * (a + B0)
      < min (J * b + c) ((J + k - 1) * b + c * (1 + m)) * B0 * (a - (1 + ell)) := by
    rw [show a - (1 + ell) = a - 1 - ell by ring]; exact main
  exact FlatOutlines.combineFlat o0 ap (by linarith : 0 < 1 + ell) B00 lpos Δ0 main' hr1 R2 (nonneg_of_mul_nonneg_right r3 ap)

open FlatOutlines StoppedWall in
theorem bipyramidWithThreeQuadrilateralOutlinesAndNonnegativeMultipliersIsLocallyRupert :
    BipyramidWithThreeQuadrilateralOutlinesAndNonnegativeMultipliersIsLocallyRupert := by
  intro y U V a b m i d f J c k s1 R H s0 G N ell B0 Z be de al a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 es hR hHA hH hG hN hl hZ ck s00 n0 H0 sb sH
    ma mb uR u4 v4 v1 B00 w4 w4B w6 front hbe hde hal al0 ga0 E0 A
  have W0 : Ring y U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  have W := W0.map A
  by_contra hL
  obtain ⟨ap, bp, mp, k0, i0, di, L0, Δ⟩ := W.pos
  have J0 : 0 < J := i0.trans iJ
  obtain ⟨R1, Vs, F1⟩ := BipyramidOutlineRows.faces W es hR hH hHA hG hN
  have I0 : (1 - c - k) / J < 0 := div_neg_of_neg_of_pos (by linarith) J0
  have ss := Vs.ss
  have n1 : b * s1 < m := (mul_lt_mul_of_pos_left ss bp).trans n0
  have H1 : H ≤ 1 := by
    have h : J * (R - 1) ≤ J * (R - H) := by
      rw [Vs.HR]
      have := mul_nonneg c0.le (sub_pos.2 ss).le
      have := mul_le_mul_of_nonneg_right J1.le (sub_pos.2 R1).le
      linarith
    linarith [le_of_mul_le_mul_left h J0]
  have Zb : Z - b = -((1 - c - k) / J) := by
    rw [eq_comm, neg_eq_iff_eq_neg, div_eq_iff J0.ne']; linear_combination hZ
  have mZ : m < Z := by linarith
  have Z0 : 0 < Z := mp.trans mZ
  have z4 : 1 - b + (1 - J - c) / k * Z < 0 := by
    have e : 1 - b + (1 - J - c) / k * Z = (k * (1 - b) + (1 - J - c) * Z) / k := by field_simp
    rw [e]; exact div_neg_of_neg_of_pos v4 k0
  have j0 : 0 < m - b * s0 := sub_pos.2 n0
  have w0 : 0 < H + m - b * s0 := by linarith
  have w0B : 0 ≤ H * (1 + B0) + m - b * s0 := by
    have := mul_nonneg H0.le (show 0 ≤ 1 + B0 by linarith)
    linarith
  have be0 : 0 ≤ be := nonneg_of_mul_nonneg_left (hbe ▸ sub_nonneg.2 ma) Z0
  have de0 : 0 ≤ de := by
    have h : 0 ≤ de * (Z * H) := by
      rw [← mul_assoc, hde]
      exact mul_nonneg (mul_nonneg bp.le mp.le) (by linarith)
    exact nonneg_of_mul_nonneg_left h (mul_pos Z0 H0)
  have hde' : de * H = b * (be * (m + Z) + 2 * m - a) := by
    refine mul_right_cancel₀ Z0.ne' ?_
    linear_combination hde - (b * m + b * Z) * hbe
  obtain ⟨-, r1⟩ := FlatOutlines.rowU W hL Vs ck mb hl uR u4
  have r2 := FlatOutlines.rowsPastTheRim W hL Vs R1 I0 n1 mZ (by linarith) z4 v1 (by linarith) front
  have r3 := (ScalarTests.rowAPDQ W hL Vs F1 s00.le n0).1
  have r4 := FlatOutlines.rowQD W hL Vs R1 H1 ck s00 H0 sb sH
  have r5 := (FlatOutlines.rowsAtTheRim W hL Vs R1 ck n1 mb B00 w4 w4B w0 w0B w6 front).2.1
  exact FlatOutlines.combineForces Δ bp be0 de0 al0 ga0 E0 hbe hde' (by linear_combination hal) r1 r2 r3 r4 r5

/-! ### Two shapes to which the tests apply -/

local macro "face" : tactic => `(tactic| (
  intro i hi j
  fin_cases hi <;> fin_cases j <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [PiLp.inner_apply, Fin.sum_univ_three] at h ⊢ <;> norm_num))

local macro "vec" : tactic => `(tactic| (
  ext t
  fin_cases t <;> simp <;> norm_num))

/-- A shape with `B` next to `Q`, for the first test. -/
example : ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => A ((![!₂[(821941/2000000), (418/625), (2945143/5000000)], !₂[(351/10000000), (-3/1000000), (199993/200000)], !₂[(1000000/1765217), (-1245000/1765217), (1530435/3530434)], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]] : Fin 7 → ℝ³) j)) :=
  bipyramidWithTwoQuadrilateralOutlinesAndANearlyFlatVertexIsLocallyRupert _ ![!₂[(6687783590858/6687782922085), (47943568/33438914610425), 1], !₂[1, (1693843/4979816517390), (829969336566/829969419565)], !₂[0, (-102029/166000), -1], !₂[0, 0, -1], !₂[1, 1, (-797705/5890286)]]
    ![!₂[(35201306/35296845), (293776/176484225), 1], !₂[(27050001/27133000), (-1999649/813990000), 1], !₂[-1, (-200/249), 0], !₂[-1, 0, 0], !₂[(-2578286/4109705), 1, 1]]
    (1765217/1000000) (249/200) (306087/400000) (351/10000000) (3/1000000) (199993/200000) (821941/2000000) (418/625) (2945143/5000000) (47943568/33438914610425) (6687783590858/6687782922085) (35201306/35296845) (293776/176484225) (27050001/27133000) (157741163133/206262880000) (164283031667/471222880000)
    (by face) (by face) (by face) (by face) (by face) (by face) (by face) (by face) (by face) (by face)
    (by vec) (by vec) (by vec)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- A shape for the second test. -/
example : ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => A ((![!₂[(4/11), (23/35), (3/5)], !₂[(5/48), (-2/19), (10/11)], !₂[(16/31), (-1376/2635), (480/961)], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]] : Fin 7 → ℝ³) j)) :=
  bipyramidWithThreeQuadrilateralOutlinesAndNonnegativeMultipliersIsLocallyRupert _ ![!₂[(231936/230221), (158403/2532431), 1], !₂[1, (1615/90088), (5337673/5405280)], !₂[0, (-1275/1333), -1], !₂[0, 0, -1], !₂[1, 1, (-8/231)]]
    ![!₂[(7152/7495), (1330/16489), 1], !₂[(-133509/1705), (-854981/10912), 1], !₂[-1, (-85/86), 0], !₂[-1, 0, 0], !₂[(-99/140), 1, 1]]
    (31/16) (86/85) (30/31) (5/48) (2/19) (10/11) (4/11) (23/35) (3/5) (158403/2532431) (231936/230221) (7152/7495) (1330/16489) (5337673/5405280) (-133509/1705) (3248/52173) (52855/2136144) (4091/2380) (286195/507284) (255726379515/159333846128) (642370445509605089435/828858933476991994624)
    (by face) (by face) (by face) (by face) (by face) (by face) (by face) (by face) (by face) (by face)
    (by vec) (by vec) (by vec)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MinimalityExtra
