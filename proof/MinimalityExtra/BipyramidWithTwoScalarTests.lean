module

public import MinimalityExtra
public import MinimalityExtra.BipyramidWithASecondPentagonView
public import MinimalityExtra.BipyramidWithATranslatedView

/-!
# A bipyramid over a pentagon: two tests with free multipliers

The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and the apices `P`, `Q`. With `D` as origin, `p = P - D`, `e = E - D`, `g = Q - D`.

- `outlineAEDP`, `outlineAPDQ`, `outlineCPEQ`, `outlineQCPA`: an outline from the signs of the two faces at each of its edges.
- `rowsAEDP`, `rowAPDQ`, `rowsQCPA`, `rowsCPEQ`: the rows.
- `scalarPlane`, `scalarPair`: the multipliers.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace ScalarTests

open StoppedWall (Ring outline_of)
open SweepThroughAFace (view small view_pos view_neg ne_zero_of_pos ValuesAnyG)
open BipyramidOutlineRows (form row_lim back faces)
open SecondPentagonView (rows_bpdq)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 R G N : ℝ}

/-- The outline `5 3 4 0`. -/
theorem outlineAEDP (W : Ring x U V a b m i d f J c k) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N) {vp ve vg : ℝ}
    (u0 : R * vp + s1 * ve + vg < 0) (u2 : -(m / b) * ve - vg < 0) (u3 : 0 < -vg) (u4 : 0 < vp + ve + (1 - J - c) / k * vg)
    (v3 : -vp < 0) (v4 : (1 - c - k) / J * vp + ve + vg < 0) : HasOutline x (view x vp ve vg) ![5, 3, 4, 0] := by
  have P3 := view_pos Vs.u3 (vp := vp) (ve := ve) u3
  refine outline_of W (ne_zero_of_pos P3) _ ![3, 3, 4, 4] ![2, 8, 9, 0] (fun j => ?_) (fun j => ?_) (by unfold StoppedWall.ringFaces; decide)
  · fin_cases j
    exacts [P3, P3, view_pos Vs.u4 u4, view_pos Vs.u4 u4]
  · fin_cases j
    exacts [view_neg Vs.u2 u2, view_neg Vs.v3 v3, view_neg Vs.v4 v4, view_neg Vs.u0 u0]

/-- The outline `0 5 3 6`. -/
theorem outlineAPDQ (W : Ring x U V a b m i d f J c k) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N) {vp ve vg : ℝ}
    (u0 : R * vp + s1 * ve + vg < 0) (u2 : -(m / b) * ve - vg < 0) (u3 : 0 < -vg) (u4 : 0 < vp + ve + (1 - J - c) / k * vg)
    (v0 : H * vp + s0 * ve + vg < 0) (v2 : -vp - ve / b < 0) (v3 : 0 < -vp) (v4 : 0 < (1 - c - k) / J * vp + ve + vg) :
    HasOutline x (view x vp ve vg) ![0, 5, 3, 6] := by
  have P3 := view_pos Vs.u3 (vp := vp) (ve := ve) u3
  refine outline_of W (ne_zero_of_pos P3) _ ![4, 3, 8, 9] ![0, 2, 7, 5] (fun j => ?_) (fun j => ?_) (by unfold StoppedWall.ringFaces; decide)
  · fin_cases j
    exacts [view_pos Vs.u4 u4, P3, view_pos Vs.v3 v3, view_pos Vs.v4 v4]
  · fin_cases j
    exacts [view_neg Vs.u0 u0, view_neg Vs.u2 u2, view_neg Vs.v2 v2, view_neg Vs.v0 v0]

/-- The outline `2 5 4 6`. -/
theorem outlineCPEQ (W : Ring x U V a b m i d f J c k) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N) {vp ve vg : ℝ}
    (u1 : 0 < vp + (m * G + 1 - a) / b * ve + G * vg) (u2 : -(m / b) * ve - vg < 0) (u3 : -vg < 0) (u4 : 0 < vp + ve + (1 - J - c) / k * vg)
    (v1 : 0 < N * vp + (N + m - a) / b * ve + vg) (v2 : -vp - ve / b < 0) (v3 : -vp < 0) (v4 : 0 < (1 - c - k) / J * vp + ve + vg) :
    HasOutline x (view x vp ve vg) ![2, 5, 4, 6] := by
  have P1 := view_pos Vs.u1 u1
  refine outline_of W (ne_zero_of_pos P1) _ ![1, 4, 9, 6] ![2, 3, 8, 7] (fun j => ?_) (fun j => ?_) (by unfold StoppedWall.ringFaces; decide)
  · fin_cases j
    exacts [P1, view_pos Vs.u4 u4, view_pos Vs.v4 v4, view_pos Vs.v1 v1]
  · fin_cases j
    exacts [view_neg Vs.u2 u2, view_neg Vs.u3 u3, view_neg Vs.v3 v3, view_neg Vs.v2 v2]

/-- The outline `6 2 5 0`. -/
theorem outlineQCPA (W : Ring x U V a b m i d f J c k) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N) {vp ve vg : ℝ}
    (u0 : 0 < R * vp + s1 * ve + vg) (u1 : 0 < vp + (m * G + 1 - a) / b * ve + G * vg) (u2 : -(m / b) * ve - vg < 0) (u4 : vp + ve + (1 - J - c) / k * vg < 0)
    (v0 : 0 < H * vp + s0 * ve + vg) (v1 : 0 < N * vp + (N + m - a) / b * ve + vg) (v2 : -vp - ve / b < 0) (v4 : (1 - c - k) / J * vp + ve + vg < 0) :
    HasOutline x (view x vp ve vg) ![6, 2, 5, 0] := by
  have P1 := view_pos Vs.u1 u1
  refine outline_of W (ne_zero_of_pos P1) _ ![6, 1, 0, 5] ![7, 2, 4, 9] (fun j => ?_) (fun j => ?_) (by unfold StoppedWall.ringFaces; decide)
  · fin_cases j
    exacts [view_pos Vs.v1 v1, P1, view_pos Vs.u0 u0, view_pos Vs.v0 v0]
  · fin_cases j
    exacts [view_neg Vs.v2 v2, view_neg Vs.u2 u2, view_neg Vs.u4 u4, view_neg Vs.v4 v4]

/-- At the view `e + l p - (m / b) g` the vertices `5` and `4` are at least as high as `3`. -/
theorem rowsAEDP (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    {l : ℝ} (I0 : (1 - c - k) / J < 0) (l0 : 0 ≤ l) (lI : 1 + (1 - c - k) / J * l ≤ m / b) (lR : R * l + s1 < m / b) (l4 : 0 < 1 + l - (1 - J - c) / k * (m / b)) :
    0 ≤ ⟪view x l 1 (-(m / b)), x 5 - x 3⟫ ∧ 0 ≤ ⟪view x l 1 (-(m / b)), x 4 - x 3⟫ := by
  obtain ⟨-, b0, m0, k0, i0, -, -, -⟩ := W.pos
  have c0 := W.c0
  have J0 : 0 < J := i0.trans W.iJ
  have r0 : 0 < m / b := div_pos m0 b0
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = -2 / ((1 - c - k) / J) := ⟨_, rfl⟩
  have κ0 : 0 < κ := hκ ▸ div_pos_of_neg_of_neg (by norm_num) I0
  have Iκ : (1 - c - k) / J * κ = -2 := by rw [hκ]; exact mul_div_cancel₀ _ I0.ne
  have key : ∀ z0 z1 z2 : ℝ, (∀ j, 0 ≤ form ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![J, c, k]] j z0 z1 z2) →
      0 ≤ ⟪view x l 1 (-(m / b)), view x z0 z1 z2⟫ := by
    intro z0 z1 z2 hz
    have key := row_lim (r := ![5, 3, 4, 0]) (by decide) hL ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![J, c, k]] (fun j => ?_)
      (u0 := fun ε => l + κ * ε) (u1 := fun _ => 1) (u2 := fun ε => -(m / b - ε)) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 0
      (by simp [form]; linarith) hz
    · simpa only [mul_zero, add_zero, sub_zero] using key
    · fin_cases j
      · simp [view]
      · simp [view]
      · simp [view]
      · simp [view, W.hA]
    · have q0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(R * (l + κ * ε) + s1 * 1 + -(m / b - ε)) := small (by fun_prop) (by simp; linarith)
      have q3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < m / b - ε := small (by fun_prop) (by simpa using r0)
      have q4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < l + κ * ε + 1 + (1 - J - c) / k * -(m / b - ε) := small (by fun_prop) (by simp; linarith)
      filter_upwards [q0, q3, q4, self_mem_nhdsWithin] with ε p0 p3 p4 (ε0 : 0 < ε)
      have κε := mul_pos κ0 ε0
      refine outlineAEDP W Vs (by linarith) (by linarith) (by linarith) p4 (by linarith) ?_
      have e : (1 - c - k) / J * (l + κ * ε) = (1 - c - k) / J * l - 2 * ε := by
        rw [mul_add, ← mul_assoc, Iκ]; ring
      rw [e]; linarith
  have r1 := key 1 0 0 (fun j => by fin_cases j <;> simp [form] <;> linarith)
  have r2 := key 0 1 0 (fun j => by fin_cases j <;> simp [form] <;> linarith)
  have e1 : view x 1 0 0 = x 5 - x 3 := by simp [view]
  have e2 : view x 0 1 0 = x 4 - x 3 := by simp [view]
  rw [e1] at r1; rw [e2] at r2
  exact ⟨r1, r2⟩

/-- At the view `e - s₀ g` the vertex `3` is at least as high as `5` and as `6`. -/
theorem rowAPDQ (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (F1 : (1 - J - c) / k < 1) (s00 : 0 ≤ s0) (n0 : b * s0 < m) :
    0 ≤ ⟪view x 0 1 (-s0), -(x 5 - x 3)⟫ ∧ 0 ≤ ⟪view x 0 1 (-s0), -(x 6 - x 3)⟫ := by
  obtain ⟨-, b0, -, k0, -, -, -, -⟩ := W.pos
  have c0 := W.c0
  have J1 := W.J1
  have s01 := Vs.s01
  have ss := Vs.ss
  have sr : s0 < m / b := by rw [lt_div_iff₀' b0]; exact n0
  have binv : 0 < 1 / b := one_div_pos.2 b0
  obtain ⟨h, hh⟩ : ∃ h, h = |H| + 1 := ⟨_, rfl⟩
  have Hh : 0 < H + h := by
    have := neg_abs_le H
    linarith
  have h0 : 0 < h := by rw [hh]; positivity
  have key : ∀ z0 z1 z2 : ℝ, (∀ j, 0 ≤ form ![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] j z0 z1 z2) →
      0 ≤ ⟪view x 0 1 (-s0), view x z0 z1 z2⟫ := by
    intro z0 z1 z2 hz
    have key := row_lim (r := ![0, 5, 3, 6]) (by decide) hL ![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] (fun j => ?_)
      (u0 := fun ε => -ε) (u1 := fun _ => 1) (u2 := fun ε => -(s0 + h * ε)) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 1
      (by simp [form]) hz
    · simpa only [neg_zero, mul_zero, add_zero] using key
    · fin_cases j
      · simp [view, W.hA]
      · simp [view]
      · simp [view]
      · simp [view]
    · have q0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(R * -ε + s1 * 1 + -(s0 + h * ε)) := small (by fun_prop) (by simp; linarith)
      have q2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(-(m / b) * 1 - -(s0 + h * ε)) := small (by fun_prop) (by simp; linarith)
      have q4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -ε + 1 + (1 - J - c) / k * -(s0 + h * ε) := small (by fun_prop) (by
        have := mul_le_mul_of_nonneg_right F1.le s00
        simp; linarith)
      have q7 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(- -ε - 1 / b) := small (by fun_prop) (by simpa using b0)
      have q9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (1 - c - k) / J * -ε + 1 + -(s0 + h * ε) := small (by fun_prop) (by simp; linarith)
      filter_upwards [q0, q2, q4, q7, q9, self_mem_nhdsWithin] with ε p0 p2 p4 p7 p9 (ε0 : 0 < ε)
      have hε := mul_pos h0 ε0
      have Hε := mul_pos Hh ε0
      refine outlineAPDQ W Vs (by linarith) (by linarith) (by linarith) p4 (by linarith) ?_ (by linarith) p9
      rw [show -(-ε) - (1 : ℝ) / b = - -ε - 1 / b from rfl] at p7
      linarith
  have r1 := key (-1) 0 0 (fun j => by fin_cases j <;> simp [form] <;> linarith)
  have r2 := key 0 0 (-1) (fun j => by fin_cases j <;> simp [form] <;> linarith)
  have e1 : view x (-1) 0 0 = -(x 5 - x 3) := by simp [view]
  have e2 : view x 0 0 (-1) = -(x 6 - x 3) := by simp [view]
  rw [e1] at r1; rw [e2] at r2
  exact ⟨r1, r2⟩

/-- The rows of the outline `6 2 5 0` at the views `p - b e + m g` and `p - b e + z g`. -/
theorem rowsQCPA (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (R1 : 1 < R) (I0 : (1 - c - k) / J < 0) (n0 : b * s1 < m) (w4 : 1 - b + (1 - J - c) / k * m < 0) (w0 : b * s0 < H + m)
    {z : ℝ} (mz : m < z) (zb : (1 - c - k) / J + z ≤ b) (z4 : 1 - b + (1 - J - c) / k * z < 0) (z1 : 0 < a + G * (z - m))
    (front : b * (J + k - 1) ≤ c * (a - 1 - m)) :
    0 ≤ ⟪view x 1 (-b) m, view x (-1) b (a - m)⟫ ∧ 0 ≤ ⟪view x 1 (-b) z, view x (1 - J) (-c) (-k)⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, -, -, -⟩ := W.pos
  have c0 := W.c0
  have J1 := W.J1
  have J0 : 0 < J := i0.trans W.iJ
  have z0 : 0 < z := m0.trans mz
  have bb : b ≠ 0 := b0.ne'
  have eu : (m * G + 1 - a) / b * -b = -(m * G + 1 - a) := by rw [mul_neg, div_mul_cancel₀ _ bb]
  have ev : (N + m - a) / b * -b = -(N + m - a) := by rw [mul_neg, div_mul_cancel₀ _ bb]
  have er : -(m / b) * -b = m := by rw [neg_mul_neg, div_mul_cancel₀ _ bb]
  have eb : -b / b = -1 := by rw [neg_div, div_self bb]
  have P : ∀ j : Fin 4, x (![6, 2, 5, 0] j) - x 3 = view x (![![0, 0, 1], ![1 / a, -b / a, m / a], ![1, 0, 0], ![J, c, k]] j 0)
      (![![0, 0, 1], ![1 / a, -b / a, m / a], ![1, 0, 0], ![J, c, k]] j 1) (![![0, 0, 1], ![1 / a, -b / a, m / a], ![1, 0, 0], ![J, c, k]] j 2) := by
    intro j
    fin_cases j
    · simp [view]
    · exact back W
    · simp [view]
    · simp [view, W.hA]
  have s1R : b * s1 < R * 1 + m := by linarith
  refine ⟨?_, ?_⟩
  · have key := row_lim (r := ![6, 2, 5, 0]) (by decide) hL _ P
      (u0 := fun ε => 1 + ε) (u1 := fun _ => -b) (u2 := fun ε => m + ε) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 0
      (z0 := -1) (z1 := b) (z2 := a - m) ?_ ?_
    · simpa only [add_zero] using key
    · have q0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < R * (1 + ε) + s1 * -b + (m + ε) := small (by fun_prop) (by simp; linarith)
      have q1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 + ε + (m * G + 1 - a) / b * -b + G * (m + ε) := small (by fun_prop) (by
        rw [add_zero, add_zero, eu]; linarith)
      have q4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(1 + ε + -b + (1 - J - c) / k * (m + ε)) := small (by fun_prop) (by simp; linarith)
      have q5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < H * (1 + ε) + s0 * -b + (m + ε) := small (by fun_prop) (by simp; linarith)
      have q6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < N * (1 + ε) + (N + m - a) / b * -b + (m + ε) := small (by fun_prop) (by
        rw [add_zero, add_zero, ev]; linarith)
      have q9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -((1 - c - k) / J * (1 + ε) + -b + (m + ε)) := small (by fun_prop) (by simp; linarith)
      filter_upwards [q0, q1, q4, q5, q6, q9, self_mem_nhdsWithin] with ε p0 p1 p4 p5 p6 p9 (ε0 : 0 < ε)
      exact outlineQCPA W Vs p0 p1 (by rw [er]; linarith) (by linarith) p5 p6 (by rw [eb]; linarith) (by linarith)
    · have e : form ![![0, 0, 1], ![1 / a, -b / a, m / a], ![1, 0, 0], ![J, c, k]] 0 (1 + 0) (-b) (m + 0) = b := by
        simp [form]; field_simp; ring
      rw [e]; exact b0
    · have e0 : form ![![0, 0, 1], ![1 / a, -b / a, m / a], ![1, 0, 0], ![J, c, k]] 0 (-1) b (a - m) = 0 := by
        simp [form]; field_simp; ring
      have e1 : form ![![0, 0, 1], ![1 / a, -b / a, m / a], ![1, 0, 0], ![J, c, k]] 1 (-1) b (a - m) = c * (a - 1 - m) - b * (J + k - 1) := by
        simp [form]; field_simp; ring
      have e2 : form ![![0, 0, 1], ![1 / a, -b / a, m / a], ![1, 0, 0], ![J, c, k]] 2 (-1) b (a - m) = c * (a - 1 - m) - b * (J + k - 1) := by
        simp [form]; field_simp; ring
      have e3 : form ![![0, 0, 1], ![1 / a, -b / a, m / a], ![1, 0, 0], ![J, c, k]] 3 (-1) b (a - m) = 0 := by
        simp [form]; field_simp; ring
      intro j
      fin_cases j
      exacts [e0.symm.le, (sub_nonneg.2 front).trans_eq e1.symm, (sub_nonneg.2 front).trans_eq e2.symm, e3.symm.le]
  · have key := row_lim (r := ![6, 2, 5, 0]) (by decide) hL _ P
      (u0 := fun ε => 1 + ε) (u1 := fun _ => -b) (u2 := fun _ => z) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 0
      (z0 := 1 - J) (z1 := -c) (z2 := -k) ?_ ?_
    · simpa only [add_zero] using key
    · have q0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < R * (1 + ε) + s1 * -b + z := small (by fun_prop) (by simp; linarith)
      have q1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 + ε + (m * G + 1 - a) / b * -b + G * z := small (by fun_prop) (by
        rw [add_zero, eu]; linarith)
      have q4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(1 + ε + -b + (1 - J - c) / k * z) := small (by fun_prop) (by simp; linarith)
      have q5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < H * (1 + ε) + s0 * -b + z := small (by fun_prop) (by simp; linarith)
      have q6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < N * (1 + ε) + (N + m - a) / b * -b + z := small (by fun_prop) (by
        rw [add_zero, ev]; linarith)
      filter_upwards [q0, q1, q4, q5, q6, self_mem_nhdsWithin] with ε p0 p1 p4 p5 p6 (ε0 : 0 < ε)
      have Iε := mul_neg_of_neg_of_pos I0 ε0
      exact outlineQCPA W Vs p0 p1 (by rw [er]; linarith) (by linarith) p5 p6 (by rw [eb]; linarith) (by linarith)
    · have e : form ![![0, 0, 1], ![1 / a, -b / a, m / a], ![1, 0, 0], ![J, c, k]] 0 (1 + 0) (-b) z = b * (z - m + a) / a := by
        simp [form]; field_simp; ring
      rw [e]; exact div_pos (mul_pos b0 (by linarith)) a0
    · have T : ∀ j, form ![![0, 0, 1], ![1 / a, -b / a, m / a], ![1, 0, 0], ![J, c, k]] j (1 - J) (-c) (-k) = 0 ∨
          form ![![0, 0, 1], ![1 / a, -b / a, m / a], ![1, 0, 0], ![J, c, k]] j (1 - J) (-c) (-k) = (c * (a - 1 - m) - b * (J + k - 1)) / a := by
        intro j
        fin_cases j
        · right; simp [form]; field_simp; ring
        · left; simp [form]; field_simp; ring
        · left; simp [form]; field_simp; ring
        · right; simp [form]; field_simp; ring
      have q : 0 ≤ (c * (a - 1 - m) - b * (J + k - 1)) / a := div_nonneg (sub_nonneg.2 front) a0.le
      intro j
      rcases T j with h | h
      exacts [h.symm.le, q.trans_eq h.symm]

/-- The rows of the outline `2 5 4 6` at the views `g + δ e` and `p - t e + Z g`. -/
theorem rowsCPEQ (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (I0 : (1 - c - k) / J < 0) {δ t Z : ℝ} (δ0 : 0 ≤ δ) (δF : δ + (1 - J - c) / k = 0) (gu : 0 < G + (m * G + 1 - a) / b * δ) (vv : 0 < 1 + (N + m - a) / b * δ)
    (tb : t < b) (Z0 : 0 < Z) (tZ : m * t < b * Z) (y1 : 0 < 1 - (m * G + 1 - a) / b * t + G * Z) (y4 : 0 < 1 - t + (1 - J - c) / k * Z)
    (y9 : t < (1 - c - k) / J + Z) (y6 : 0 < N - (N + m - a) / b * t + Z) (ab : m ≤ a - 1 + b) :
    0 ≤ ⟪view x 0 δ 1, view x (a - 1) b (-m)⟫ ∧ 0 ≤ ⟪view x 1 (-t) Z, view x (-1) b (a - m)⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, -, -, -⟩ := W.pos
  have J0 : 0 < J := i0.trans W.iJ
  have bb : b ≠ 0 := b0.ne'
  have q : 0 ≤ (a - 1 + b - m) / a := div_nonneg (by linarith) a0.le
  have P : ∀ j : Fin 4, x (![2, 5, 4, 6] j) - x 3 = view x (![![1 / a, -b / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] j 0)
      (![![1 / a, -b / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] j 1) (![![1 / a, -b / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] j 2) := by
    intro j
    fin_cases j
    · exact back W
    · simp [view]
    · simp [view]
    · simp [view]
  have pos : ∀ u0 u1 u2 : ℝ, form ![![1 / a, -b / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 1 u0 u1 u2 = u0 + u1 + u2 := by
    intro u0 u1 u2; simp [form]; ring
  refine ⟨?_, ?_⟩
  · have key := row_lim (r := ![2, 5, 4, 6]) (by decide) hL _ P
      (u0 := fun ε => ε) (u1 := fun _ => δ) (u2 := fun _ => 1) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 1
      (z0 := a - 1) (z1 := b) (z2 := -m) (by rw [pos]; linarith) ?_
    · exact key
    · have p1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε + (m * G + 1 - a) / b * δ + G * 1 := small (by fun_prop) (by simp; linarith)
      have p6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < N * ε + (N + m - a) / b * δ + 1 := small (by fun_prop) (by simp; linarith)
      have p9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (1 - c - k) / J * ε + δ + 1 := small (by fun_prop) (by simp; linarith)
      filter_upwards [p1, p6, p9, self_mem_nhdsWithin] with ε q1 q6 q9 (ε0 : 0 < ε)
      have r0 := mul_nonneg (div_pos m0 b0).le δ0
      have d0 := div_nonneg δ0 b0.le
      exact outlineCPEQ W Vs q1 (by linarith) (by linarith) (by linarith) q6 (by linarith) (by linarith) q9
    · have e0 : form ![![1 / a, -b / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 0 (a - 1) b (-m) = 0 := by
        simp [form]; field_simp; ring
      have e1 : form ![![1 / a, -b / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 1 (a - 1) b (-m) = a - 1 + b - m := by
        rw [pos]; ring
      have e2 : form ![![1 / a, -b / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 2 (a - 1) b (-m) = (a - 1 + b - m) := by
        simp [form]; field_simp; ring
      have e3 : form ![![1 / a, -b / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 3 (a - 1) b (-m) = 0 := by
        simp [form]; field_simp; ring
      intro j
      fin_cases j
      exacts [e0.symm.le, (show (0:ℝ) ≤ a - 1 + b - m by linarith).trans_eq e1.symm, (show (0:ℝ) ≤ a - 1 + b - m by linarith).trans_eq e2.symm, e3.symm.le]
  · have key := row_lim (r := ![2, 5, 4, 6]) (by decide) hL _ P
      (u0 := fun _ => 1) (u1 := fun _ => -t) (u2 := fun _ => Z) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 1
      (z0 := -1) (z1 := b) (z2 := a - m) (by rw [pos]; linarith) ?_
    · exact key
    · refine Eventually.of_forall fun _ => ?_
      have er : -(m / b) * -t < Z := by
        rw [neg_mul_neg, div_mul_eq_mul_div, div_lt_iff₀ b0]; linarith
      have eb : -1 - -t / b < 0 := by
        have h : t / b < 1 := (div_lt_one b0).2 tb
        rw [neg_div]; linarith
      exact outlineCPEQ W Vs (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) eb (by linarith) (by linarith)
    · have e0 : form ![![1 / a, -b / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 0 (-1) b (a - m) = a - 1 + b - m := by
        simp [form]; field_simp; ring
      have e1 : form ![![1 / a, -b / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 1 (-1) b (a - m) = a - 1 + b - m := by
        rw [pos]; ring
      have e2 : form ![![1 / a, -b / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 2 (-1) b (a - m) = 0 := by
        simp [form]; field_simp; ring
      have e3 : form ![![1 / a, -b / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 3 (-1) b (a - m) = 0 := by
        simp [form]; field_simp; ring
      have h : (0:ℝ) ≤ a - 1 + b - m := by linarith
      intro j
      fin_cases j
      exacts [h.trans_eq e0.symm, h.trans_eq e1.symm, e2.symm.le, e3.symm.le]

/-- The multipliers of the first test. `T X M Y S n` are `p·p`, `p·g`, `p·e`, `e·e`, `e·g`, `g·g`. -/
theorem scalarPlane {T X M Y S n a b m c k L l z r s0 s1 α μ lam : ℝ} (n0 : 0 < n) (T0 : 0 ≤ T) (Y0 : 0 ≤ Y)
    (w1 : 0 ≤ l * T + M - r * X) (w2 : 0 ≤ l * M + Y - r * S) (dP : M ≤ s0 * X) (bP : s1 * X ≤ M) (bQ : s1 * n ≤ S) (s10 : 0 < s1) (ss : s1 < s0)
    (rowW : 0 ≤ -T + 2 * b * M - b ^ 2 * Y + (a - 2 * m) * (X - b * S) + m * (a - m) * n)
    (rowz : 0 ≤ L * T - (c + b * L) * M + b * c * Y + (L * z - k) * X + (b * k - c * z) * S - k * z * n)
    (α0 : 0 ≤ α) (μ0 : 0 ≤ μ) (lam0 : 0 ≤ lam) (hT : L + α * l ≤ μ) (hY : b * c + lam ≤ b ^ 2 * μ) (P0 : 0 ≤ α + 2 * b * μ - c - b * L + l * lam)
    (P1 : b * k - c * z - b * μ * (a - 2 * m) - r * lam ≤ 0) (P2 : L * z - k + μ * (a - 2 * m) - α * r + s0 * (α + 2 * b * μ - c - b * L + l * lam) ≤ 0)
    (main : μ * m * (a - m) < k * z) : False := by
  have X0 : 0 ≤ X := by
    have h : 0 ≤ (s0 - s1) * X := by linarith
    exact nonneg_of_mul_nonneg_right h (sub_pos.2 ss)
  have S0 : 0 ≤ S := le_trans (mul_pos s10 n0).le bQ
  have h1 := mul_nonneg μ0 rowW
  have h2 := mul_nonneg α0 w1
  have h3 := mul_nonneg lam0 w2
  have h4 := mul_nonneg (sub_nonneg.2 hT) T0
  have h5 := mul_nonneg (sub_nonneg.2 hY) Y0
  have h6 := mul_le_mul_of_nonneg_left dP P0
  have h7 := mul_nonpos_of_nonpos_of_nonneg P1 S0
  have h8 := mul_nonpos_of_nonpos_of_nonneg P2 X0
  have h9 := mul_lt_mul_of_pos_right main n0
  nlinarith

/-- The multipliers of the second test. -/
theorem scalarPair {T X M Y S n a b m r s0 s1 δ l t Z μ ν lam : ℝ} (n0 : 0 < n) (T0 : 0 ≤ T) (Y0 : 0 ≤ Y)
    (w1 : 0 ≤ l * T + M - r * X) (w2 : 0 ≤ l * M + Y - r * S) (dP : M ≤ s0 * X) (dQ : S ≤ s0 * n) (bP : s1 * X ≤ M) (bQ : s1 * n ≤ S) (s10 : 0 < s1) (ss : s1 < s0)
    (rowh : 0 ≤ δ * (a - 1) * M + δ * b * Y - δ * m * S + (a - 1) * X + b * S - m * n)
    (rowy : 0 ≤ -T + (b + t) * M - b * t * Y + (a - m - Z) * X + (Z * b - t * (a - m)) * S + Z * (a - m) * n)
    (μ0 : 0 ≤ μ) (ν0 : 0 ≤ ν) (lam0 : 0 ≤ lam) (lν : l ≤ ν) (hY : lam + δ * b * μ ≤ b * ν * t)
    (P0 : 0 ≤ 1 + ν * (b + t) + lam * l + μ * δ * (a - 1))
    (PX : ν * (a - m - Z) + μ * (a - 1) - r + s0 * (1 + ν * (b + t) + lam * l + μ * δ * (a - 1)) ≤ 0)
    (main : (ν * (Z * b - t * (a - m)) - r * lam + μ * (b - δ * m)) * s0 + ν * (a - m) * Z < μ * m) (main' : ν * (a - m) * Z < μ * m) : False := by
  have X0 : 0 ≤ X := by
    have h : 0 ≤ (s0 - s1) * X := by linarith
    exact nonneg_of_mul_nonneg_right h (sub_pos.2 ss)
  have S0 : 0 ≤ S := le_trans (mul_pos s10 n0).le bQ
  have h1 := mul_nonneg μ0 rowh
  have h2 := mul_nonneg ν0 rowy
  have h3 := mul_nonneg lam0 w2
  have h4 := mul_nonneg (sub_nonneg.2 lν) T0
  have h5 := mul_nonneg (sub_nonneg.2 hY) Y0
  have h6 := mul_le_mul_of_nonneg_left dP P0
  have h8 := mul_nonpos_of_nonpos_of_nonneg PX X0
  obtain ⟨P1, hP1⟩ : ∃ P, P = ν * (Z * b - t * (a - m)) - r * lam + μ * (b - δ * m) := ⟨_, rfl⟩
  rw [← hP1] at main
  have h7 : P1 * S + ν * (a - m) * Z * n < μ * m * n := by
    rcases le_or_gt 0 P1 with h | h
    · have := mul_le_mul_of_nonneg_left dQ h
      have := mul_lt_mul_of_pos_right main n0
      linarith
    · have := mul_nonpos_of_nonpos_of_nonneg h.le S0
      have := mul_lt_mul_of_pos_right main' n0
      linarith
  rw [hP1] at h7
  nlinarith

/-- What both tests use: the values of the faces, `F < 1`, `H < 1`, and the views next to `e - s₁ g`. -/
theorem common (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (hA : J * H + c * s0 + k = 1) (hH : i * H - d * s0 + f = 1)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (hR : (1 - i) * R = f - d * s1)
    (hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1)) (hN : N * (i * b - d) = b * (1 - f) + d * (m - a))
    (s10 : 0 < s1) (n0 : b * s1 < m) (v1 : 1 - f - i * (a - m) < (i * b - d) * s1) :
    1 < R ∧ ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N ∧ (1 - J - c) / k < 1 ∧
      0 ≤ ⟪view x 0 1 (-s1), x 5 - x 3⟫ ∧ 0 ≤ ⟪view x 0 1 (-s1), x 6 - x 3⟫ := by
  obtain ⟨R1, Vs, F1⟩ := faces W es hR hH hA hG hN
  obtain ⟨a0, b0, m0, -, i0, di, L0, -⟩ := W.pos
  have J0 : 0 < J := i0.trans W.iJ
  have H1 : H < 1 := by
    have h : J * (R - 1) < J * (R - H) := by
      rw [Vs.HR]
      linarith [mul_pos W.c0 (sub_pos.2 Vs.ss), mul_pos (sub_pos.2 W.J1) (sub_pos.2 R1)]
    linarith [lt_of_mul_lt_mul_left h J0.le]
  have binv : 0 < 1 / b := one_div_pos.2 b0
  have sr : s1 < m / b := by rw [lt_div_iff₀' b0]; exact n0
  have hu : (m * G + 1 - a) / b < G * s1 := by
    rw [div_lt_iff₀ b0]
    have un := TranslatedView.under W Vs
    have j0 : 0 < 1 - i := sub_pos.2 (W.iJ.trans W.J1)
    have e : (b * f - d * m) * ((a - 1) - G * (m - b * s1)) = b * ((1 - i) * ((a - 1) * R + b * s1 - m)) := by
      linear_combination -(m - b * s1) * hG - b * (a - 1) * hR
    have h := pos_of_mul_pos_right (e ▸ mul_pos b0 (mul_pos j0 un)) L0.le
    linarith
  have hv : (N + m - a) / b < s1 := by
    have e : (i * b - d) * (N + m - a) = b * (1 - f - i * (a - m)) := by linear_combination hN
    rw [div_lt_iff₀ b0]
    refine lt_of_mul_lt_mul_left ?_ (sub_pos.2 di).le
    rw [e]
    have := mul_lt_mul_of_pos_left v1 b0
    linarith
  have key : ∀ z0 z1 z2 : ℝ, (∀ j, 0 ≤ form ![![i, -d, f], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] j z0 z1 z2) →
      0 ≤ ⟪view x 0 1 (-s1), view x z0 z1 z2⟫ := by
    intro z0 z1 z2 hz
    have h := rows_bpdq W hL Vs R1 H1 (y := 0) le_rfl binv (by simpa using sr) (by simpa using s10) (by simpa using hu) (by simpa using hv) hz
    simpa only [neg_zero, mul_zero, sub_zero] using h
  have i1 : i < 1 := W.iJ.trans W.J1
  have d0 := W.d0
  have r1 := key 1 0 0 (fun j => by fin_cases j <;> simp [form] <;> linarith)
  have r2 := key 0 0 1 (fun j => by fin_cases j <;> simp [form] <;> linarith)
  have e1 : view x 1 0 0 = x 5 - x 3 := by simp [view]
  have e2 : view x 0 0 1 = x 6 - x 3 := by simp [view]
  rw [e1] at r1; rw [e2] at r2
  exact ⟨R1, Vs, F1, r1, r2⟩

/-- The first theorem for one solid. -/
theorem solidPlane (W : Ring x U V a b m i d f J c k) {l z α μ lam : ℝ} (hA : J * H + c * s0 + k = 1) (hH : i * H - d * s0 + f = 1)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (hR : (1 - i) * R = f - d * s1)
    (hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1)) (hN : N * (i * b - d) = b * (1 - f) + d * (m - a))
    (s10 : 0 < s1) (n0 : b * s1 < m) (v1 : 1 - f - i * (a - m) < (i * b - d) * s1) (ck : 1 < c + k)
    (l0 : 0 ≤ l) (lI : 1 + (1 - c - k) / J * l ≤ m / b) (lR : R * l + s1 < m / b) (l4 : 0 < 1 + l - (1 - J - c) / k * (m / b)) (ds : b * s0 < m)
    (w4 : 1 - b + (1 - J - c) / k * m < 0) (w0 : b * s0 < H + m)
    (mz : m < z) (zb : (1 - c - k) / J + z ≤ b) (z4 : 1 - b + (1 - J - c) / k * z < 0) (z1 : 0 < a + G * (z - m)) (front : b * (J + k - 1) ≤ c * (a - 1 - m))
    (α0 : 0 ≤ α) (μ0 : 0 ≤ μ) (lam0 : 0 ≤ lam) (hT : 1 - J + α * l ≤ μ) (hY : b * c + lam ≤ b ^ 2 * μ)
    (P0 : 0 ≤ α + 2 * b * μ - c - b * (1 - J) + l * lam) (P1 : b * k - c * z - b * μ * (a - 2 * m) - m / b * lam ≤ 0)
    (P2 : (1 - J) * z - k + μ * (a - 2 * m) - α * (m / b) + s0 * (α + 2 * b * μ - c - b * (1 - J) + l * lam) ≤ 0)
    (main : μ * m * (a - m) < k * z) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  have i0 := W.pos.2.2.2.2.1
  have J0 : 0 < J := i0.trans W.iJ
  have I0 : (1 - c - k) / J < 0 := div_neg_of_neg_of_pos (by linarith) J0
  obtain ⟨R1, Vs, F1, bP, bQ⟩ := common W hL hA hH es hR hG hN s10 n0 v1
  have s00 : 0 < s0 := s10.trans Vs.ss
  obtain ⟨w1, w2⟩ := rowsAEDP W hL Vs I0 l0 lI lR l4
  have dP := (rowAPDQ W hL Vs F1 s00.le ds).1
  obtain ⟨rW, rz⟩ := rowsQCPA W hL Vs R1 I0 n0 w4 w0 mz zb z4 z1 front
  have Δg : x 6 - x 3 ≠ 0 := fun h => W.pos.2.2.2.2.2.2.2 (by rw [h]; simp [det3])
  have n : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := real_inner_self_pos.2 Δg
  obtain ⟨p, hp⟩ : ∃ p, p = x 5 - x 3 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = x 4 - x 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = x 6 - x 3 := ⟨_, rfl⟩
  simp only [view] at w1 w2 dP bP bQ rW rz
  simp only [← hp, ← he, ← hg] at n w1 w2 dP bP bQ rW rz ⊢
  simp only [inner_add_left, inner_add_right, inner_neg_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm p e, real_inner_comm p g, real_inner_comm e g, one_smul, zero_smul, zero_add] at w1 w2 dP bP bQ rW rz
  exact scalarPlane (T := ⟪p, p⟫) (X := ⟪p, g⟫) (M := ⟪p, e⟫) (Y := ⟪e, e⟫)
    (S := ⟪e, g⟫) (n := ⟪g, g⟫) (a := a) (b := b) (m := m) (c := c) (k := k) (L := 1 - J) (l := l) (z := z) (r := m / b)
    (s0 := s0) (s1 := s1) n real_inner_self_nonneg real_inner_self_nonneg (by linear_combination w1) (by linear_combination w2) (by linear_combination dP)
    (by linear_combination bP) (by linear_combination bQ) s10 Vs.ss (by linear_combination rW) (by linear_combination rz) α0 μ0 lam0 hT hY P0 P1 P2 main

/-- The second theorem for one solid. -/
theorem solidPair (W : Ring x U V a b m i d f J c k) {δ l t Z μ ν lam : ℝ} (hA : J * H + c * s0 + k = 1) (hH : i * H - d * s0 + f = 1)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (hR : (1 - i) * R = f - d * s1)
    (hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1)) (hN : N * (i * b - d) = b * (1 - f) + d * (m - a))
    (s10 : 0 < s1) (n0 : b * s1 < m) (v1 : 1 - f - i * (a - m) < (i * b - d) * s1) (ck : 1 < c + k)
    (l0 : 0 ≤ l) (lI : 1 + (1 - c - k) / J * l ≤ m / b) (lR : R * l + s1 < m / b) (l4 : 0 < 1 + l - (1 - J - c) / k * (m / b)) (ds : b * s0 < m)
    (Jc : 1 ≤ J + c) (hδ : δ * k = J + c - 1) (gu : 0 < G + (m * G + 1 - a) / b * δ) (vv : 0 < 1 + (N + m - a) / b * δ)
    (tb : t < b) (Z0 : 0 < Z) (tZ : m * t < b * Z) (y1 : 0 < 1 - (m * G + 1 - a) / b * t + G * Z) (y4 : 0 < 1 - t + (1 - J - c) / k * Z)
    (y9 : t < (1 - c - k) / J + Z) (y6 : 0 < N - (N + m - a) / b * t + Z) (ab : m ≤ a - 1 + b)
    (μ0 : 0 ≤ μ) (ν0 : 0 ≤ ν) (lam0 : 0 ≤ lam) (lν : l ≤ ν) (hY : lam + δ * b * μ ≤ b * ν * t)
    (P0 : 0 ≤ 1 + ν * (b + t) + lam * l + μ * δ * (a - 1))
    (PX : ν * (a - m - Z) + μ * (a - 1) - m / b + s0 * (1 + ν * (b + t) + lam * l + μ * δ * (a - 1)) ≤ 0)
    (main : (ν * (Z * b - t * (a - m)) - m / b * lam + μ * (b - δ * m)) * s0 + ν * (a - m) * Z < μ * m) (main' : ν * (a - m) * Z < μ * m) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨-, -, -, k0, i0, -, -, -⟩ := W.pos
  have J0 : 0 < J := i0.trans W.iJ
  have I0 : (1 - c - k) / J < 0 := div_neg_of_neg_of_pos (by linarith) J0
  have δ0 : 0 ≤ δ := nonneg_of_mul_nonneg_left (hδ ▸ sub_nonneg.2 Jc) k0
  have δF : δ + (1 - J - c) / k = 0 := by
    have e : δ = (J + c - 1) / k := by rw [eq_div_iff k0.ne']; exact hδ
    rw [e]; ring
  obtain ⟨-, Vs, F1, bP, bQ⟩ := common W hL hA hH es hR hG hN s10 n0 v1
  have s00 : 0 < s0 := s10.trans Vs.ss
  obtain ⟨w1, w2⟩ := rowsAEDP W hL Vs I0 l0 lI lR l4
  obtain ⟨dP, dQ⟩ := rowAPDQ W hL Vs F1 s00.le ds
  obtain ⟨rh, ry⟩ := rowsCPEQ W hL Vs I0 δ0 δF gu vv tb Z0 tZ y1 y4 y9 y6 ab
  have Δg : x 6 - x 3 ≠ 0 := fun h => W.pos.2.2.2.2.2.2.2 (by rw [h]; simp [det3])
  have n : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := real_inner_self_pos.2 Δg
  obtain ⟨p, hp⟩ : ∃ p, p = x 5 - x 3 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = x 4 - x 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = x 6 - x 3 := ⟨_, rfl⟩
  simp only [view] at w1 w2 dP dQ bP bQ rh ry
  simp only [← hp, ← he, ← hg] at n w1 w2 dP dQ bP bQ rh ry ⊢
  simp only [inner_add_left, inner_add_right, inner_neg_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm p e, real_inner_comm p g, real_inner_comm e g, one_smul, zero_smul, zero_add] at w1 w2 dP dQ bP bQ rh ry
  exact scalarPair (T := ⟪p, p⟫) (X := ⟪p, g⟫) (M := ⟪p, e⟫) (Y := ⟪e, e⟫)
    (S := ⟪e, g⟫) (n := ⟪g, g⟫) (a := a) (b := b) (m := m) (r := m / b)
    (s0 := s0) (s1 := s1) (δ := δ) (l := l) (t := t) (Z := Z) n real_inner_self_nonneg real_inner_self_nonneg (by linear_combination w1) (by linear_combination w2) (by linear_combination dP)
    (by linear_combination dQ) (by linear_combination bP) (by linear_combination bQ) s10 Vs.ss (by linear_combination rh) (by linear_combination ry) μ0 ν0 lam0 lν hY P0 PX main main'

end ScalarTests

open ScalarTests StoppedWall in
theorem bipyramidWithTwoViewsInThePlaneOfAFaceIsLocallyRupert : BipyramidWithTwoViewsInThePlaneOfAFaceIsLocallyRupert := by
  intro y U V a b m i d f J c k H s0 s1 R G N l z α μ lam a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 e1 e2 es hR hG hN s10 n0 v1 ck l0 lI lR l4 ds w4 w0 mz zb z4 z1 front α0 μ0 lam0 hT hY P0 P1 P2 main A
  have W : Ring y U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact solidPlane (W.map A) e1 e2 es hR hG hN s10 n0 v1 ck l0 lI lR l4 ds w4 w0 mz zb z4 z1 front α0 μ0 lam0 hT hY P0 P1 P2 main

open ScalarTests StoppedWall in
theorem bipyramidWithTwoViewsOfOneQuadrilateralOutlineIsLocallyRupert : BipyramidWithTwoViewsOfOneQuadrilateralOutlineIsLocallyRupert := by
  intro y U V a b m i d f J c k H s0 s1 R G N δ l t Z μ ν lam a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 e1 e2 es hR hG hN s10 n0 v1 ck l0 lI lR l4 ds Jc hδ gu vv tb Z0 tZ y1 y4 y9 y6 ab μ0 ν0 lam0 lν hY P0 PX main main' A
  have W : Ring y U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact solidPair (W.map A) e1 e2 es hR hG hN s10 n0 v1 ck l0 lI lR l4 ds Jc hδ gu vv tb Z0 tZ y1 y4 y9 y6 ab μ0 ν0 lam0 lν hY P0 PX main main'

end MinimalityExtra
