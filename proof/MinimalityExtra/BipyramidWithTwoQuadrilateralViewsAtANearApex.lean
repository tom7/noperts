module

public import MinimalityExtra.BipyramidWithTwoScalarTests
public import MinimalityExtra.PentagonalBipyramid.Statements4

/-!
# A bipyramid over a pentagon: two quadrilateral views near an apex

The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and the apices `P`, `Q`. With `D` as origin, `p = P - D`, `e = E - D`, `g = Q - D`.

- `rows0536`: rows of the outline `0 5 3 6`.
- `rows2345`: rows of the outline `2 3 4 5`.
- `combine`: the five rows, weighted, are minus a sum of three squares.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace NearApexViews

open StoppedWall (Ring outline_of)
open SweepThroughAFace (view small view_pos view_neg ne_zero_of_pos ValuesAnyG)
open BipyramidOutlineRows (form row_lim back faces)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 R G N τ t : ℝ}

local macro "coords" : tactic => `(tactic| (
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring))

/-- The rows of the outline `0 5 3 6` at the views `b e - m g` and `e - s₀ g`. -/
theorem rows0536 (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (F0 : (1 - J - c) / k ≤ 0) (s00 : 0 ≤ s0) (n0 : b * s0 < m) (mb : m ≤ b) :
    0 ≤ ⟪view x 0 b (-m), view x (J - 1) c k⟫ ∧ 0 ≤ ⟪view x 0 1 (-s0), view x 0 0 (-1)⟫ := by
  obtain ⟨-, b0, m0, k0, -, -, -, -⟩ := W.pos
  have c0 := W.c0
  have s01 := Vs.s01
  have ss := Vs.ss
  have binv : 0 < 1 / b := one_div_pos.2 b0
  have bs1 : b * s1 < m := (mul_lt_mul_of_pos_left ss b0).trans n0
  have P : ∀ j : Fin 4, x (![0, 5, 3, 6] j) - x 3 = view x (![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] j 0)
      (![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] j 1) (![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] j 2) := by
    intro j
    fin_cases j
    · simp [view, W.hA]
    · simp [view]
    · simp [view]
    · simp [view]
  have out : ∀ vp ve vg : ℝ, R * vp + s1 * ve + vg < 0 → -(m / b) * ve - vg < 0 → 0 < -vg → 0 < vp + ve + (1 - J - c) / k * vg →
      H * vp + s0 * ve + vg < 0 → -vp - ve / b < 0 → 0 < -vp → 0 < (1 - c - k) / J * vp + ve + vg → HasOutline x (view x vp ve vg) ![0, 5, 3, 6] := by
    intro vp ve vg u0 u2 u3 u4 v0 v2 v3 v4
    have P3 := view_pos Vs.u3 (vp := vp) (ve := ve) u3
    refine outline_of W (ne_zero_of_pos P3) _ ![4, 3, 8, 9] ![0, 2, 7, 5] (fun j => ?_) (fun j => ?_) (by unfold StoppedWall.ringFaces; decide)
    · fin_cases j
      exacts [view_pos Vs.u4 u4, P3, view_pos Vs.v3 v3, view_pos Vs.v4 v4]
    · fin_cases j
      exacts [view_neg Vs.u0 u0, view_neg Vs.u2 u2, view_neg Vs.v2 v2, view_neg Vs.v0 v0]
  refine ⟨?_, ?_⟩
  · obtain ⟨h, hh⟩ : ∃ h, h = |(1 - c - k) / J| + |H| + 1 := ⟨_, rfl⟩
    have h0 : 0 < h := by rw [hh]; positivity
    have hI : 0 < h + (-((1 - c - k) / J)) := by
      have := le_abs_self ((1 - c - k) / J)
      have := abs_nonneg H
      linarith
    have key := row_lim (r := ![0, 5, 3, 6]) (by decide) hL _ P
      (u0 := fun ε => -ε) (u1 := fun _ => b) (u2 := fun ε => -(m - h * ε)) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 0
      (z0 := J - 1) (z1 := c) (z2 := k) ?_ ?_
    · simpa only [neg_zero, mul_zero, sub_zero] using key
    · have q0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(R * -ε + s1 * b + -(m - h * ε)) := small (by fun_prop) (by simp; linarith)
      have q3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < m - h * ε := small (by fun_prop) (by simpa using m0)
      have q4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -ε + b + (1 - J - c) / k * -(m - h * ε) := small (by fun_prop) (by
        have := mul_nonpos_of_nonpos_of_nonneg F0 m0.le
        simp; linarith)
      have q5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(H * -ε + s0 * b + -(m - h * ε)) := small (by fun_prop) (by simp; linarith)
      have q7 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(- -ε - b / b) := small (by fun_prop) (by simp [b0.ne'])
      filter_upwards [q0, q3, q4, q5, q7, self_mem_nhdsWithin] with ε p0 p3 p4 p5 p7 (ε0 : 0 < ε)
      have hε := mul_pos h0 ε0
      have Iε := mul_pos hI ε0
      have e : -(m / b) * b = -m := by rw [neg_mul, div_mul_cancel₀ _ b0.ne']
      refine out _ _ _ (by linarith) (by rw [e]; linarith) (by linarith) p4 (by linarith) (by linarith) (by linarith) ?_
      linarith
    · have e : form ![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] 0 (-0) b (-(m - h * 0)) = c * m + k * b := by
        simp [form]
      rw [e]; exact add_pos (mul_pos c0 m0) (mul_pos k0 b0)
    · intro j
      fin_cases j <;> simp [form] <;> linarith
  · have F1 : (1 - J - c) / k < 1 := F0.trans_lt one_pos
    have r := (ScalarTests.rowAPDQ W hL Vs F1 s00 n0).2
    have e : view x 0 0 (-1) = -(x 6 - x 3) := by simp [view]
    rwa [e]

/-- The rows of the outline `2 3 4 5` at the views `p - b e - τ g` and `p - b e + t g`. -/
theorem rows2345 (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (F0 : (1 - J - c) / k < 0) (a1 : 1 ≤ a) (G0 : 0 < G) (hτ : G * (τ + m) = a) (τ0 : 0 ≤ τ) (ht : (1 - J - c) / k * t = b - 1) (tt : t + τ < 0) :
    0 ≤ ⟪view x 1 (-b) (-τ), view x (-(1 / a)) (b / a) (-(m / a))⟫ ∧ 0 ≤ ⟪view x 1 (-b) (-τ), view x (1 - 1 / a) (b / a) (-(m / a))⟫ ∧
      0 ≤ ⟪view x 1 (-b) t, view x 1 (-1) 0⟫ := by
  obtain ⟨a0, b0, m0, k0, -, -, -, -⟩ := W.pos
  have bb : b ≠ 0 := b0.ne'
  have ai : 1 / a ≤ 1 := (div_le_one a0).2 a1
  have ai0 : 0 < 1 / a := one_div_pos.2 a0
  have ma : 0 < m / a := div_pos m0 a0
  have ba : 0 < b / a := div_pos b0 a0
  have P : ∀ j : Fin 4, x (![2, 3, 4, 5] j) - x 3 = view x (![![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![1, 0, 0]] j 0)
      (![![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![1, 0, 0]] j 1) (![![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![1, 0, 0]] j 2) := by
    intro j
    fin_cases j
    · exact back W
    · simp [view]
    · simp [view]
    · simp [view]
  have out : ∀ vp ve vg : ℝ, vp + (m * G + 1 - a) / b * ve + G * vg < 0 → 0 < -(m / b) * ve - vg → 0 < -vg → vp + ve + (1 - J - c) / k * vg < 0 →
      -vp - ve / b < 0 → -vp < 0 → HasOutline x (view x vp ve vg) ![2, 3, 4, 5] := by
    intro vp ve vg u1 u2 u3 u4 v2 v3
    have P3 := view_pos Vs.u3 (vp := vp) (ve := ve) u3
    refine outline_of W (ne_zero_of_pos P3) _ ![2, 3, 3, 2] ![7, 8, 4, 1] (fun j => ?_) (fun j => ?_) (by unfold StoppedWall.ringFaces; decide)
    · fin_cases j
      exacts [view_pos Vs.u2 u2, P3, P3, view_pos Vs.u2 u2]
    · fin_cases j
      exacts [view_neg Vs.v2 v2, view_neg Vs.v3 v3, view_neg Vs.u4 u4, view_neg Vs.u1 u1]
  have eu : (m * G + 1 - a) / b * b = m * G + 1 - a := div_mul_cancel₀ _ bb
  have em : m / b * b = m := div_mul_cancel₀ _ bb
  have eb : b / b = 1 := div_self bb
  have pos : ∀ u2 : ℝ, form ![![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![1, 0, 0]] 0 1 (-b) u2 = (m - u2) / a := by
    intro u2; simp [form]; field_simp; ring
  -- the view `p - b e - τ g`, approached from `p - (b - ε) e - (τ + κ ε) g`
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (|(m * G + 1 - a) / b| + 1) / G := ⟨_, rfl⟩
  have κ0 : 0 < κ := hκ ▸ div_pos (by positivity) G0
  have Gκ : G * κ = |(m * G + 1 - a) / b| + 1 := by rw [hκ, mul_div_cancel₀ _ G0.ne']
  have low : ∀ z0 z1 z2 : ℝ, (∀ j, 0 ≤ form ![![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![1, 0, 0]] j z0 z1 z2) →
      0 ≤ ⟪view x 1 (-b) (-τ), view x z0 z1 z2⟫ := by
    intro z0 z1 z2 hz
    have key := row_lim (r := ![2, 3, 4, 5]) (by decide) hL _ P
      (u0 := fun _ => 1) (u1 := fun ε => -(b - ε)) (u2 := fun ε => -(τ + κ * ε)) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 0
      (by simp only [mul_zero, add_zero, sub_zero]; rw [pos]; exact div_pos (by linarith) a0) hz
    · simpa only [mul_zero, add_zero, sub_zero] using key
    · have q2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(m / b) * -(b - ε) - -(τ + κ * ε) := small (by fun_prop) (by
        simp only [mul_zero, add_zero, sub_zero, sub_neg_eq_add, neg_mul_neg]; rw [em]; linarith)
      have q4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(1 + -(b - ε) + (1 - J - c) / k * -(τ + κ * ε)) := small (by fun_prop) (by
        have := mul_pos_of_neg_of_neg F0 tt
        simp only [mul_zero, add_zero, sub_zero]; linarith)
      filter_upwards [q2, q4, self_mem_nhdsWithin] with ε p2 p4 (ε0 : 0 < ε)
      have κε := mul_pos κ0 ε0
      refine out _ _ _ ?_ p2 (by linarith) (by linarith) ?_ (by linarith)
      · have e : 1 + (m * G + 1 - a) / b * -(b - ε) + G * -(τ + κ * ε) = ((m * G + 1 - a) / b - G * κ) * ε := by
          linear_combination -eu - hτ
        rw [e, Gκ]
        exact mul_neg_of_neg_of_pos (by linarith [le_abs_self ((m * G + 1 - a) / b)]) ε0
      · have e : -1 - -(b - ε) / b = -(ε / b) := by field_simp; ring
        rw [e]; exact neg_neg_of_pos (div_pos ε0 b0)
  -- the view `p - b e + t g`, approached from `p - (b - ε) e + (t + κ' ε) g`
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = -2 / ((1 - J - c) / k) := ⟨_, rfl⟩
  have μ0 : 0 < μ := hμ ▸ div_pos_of_neg_of_neg (by norm_num) F0
  have Fμ : (1 - J - c) / k * μ = -2 := by rw [hμ]; exact mul_div_cancel₀ _ F0.ne
  have high : ∀ z0 z1 z2 : ℝ, (∀ j, 0 ≤ form ![![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![1, 0, 0]] j z0 z1 z2) →
      0 ≤ ⟪view x 1 (-b) t, view x z0 z1 z2⟫ := by
    intro z0 z1 z2 hz
    have key := row_lim (r := ![2, 3, 4, 5]) (by decide) hL _ P
      (u0 := fun _ => 1) (u1 := fun ε => -(b - ε)) (u2 := fun ε => t + μ * ε) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 0
      (by simp only [mul_zero, add_zero, sub_zero]; rw [pos]; exact div_pos (by linarith) a0) hz
    · simpa only [mul_zero, add_zero, sub_zero] using key
    · have q1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(1 + (m * G + 1 - a) / b * -(b - ε) + G * (t + μ * ε)) := small (by fun_prop) (by
        have := mul_neg_of_pos_of_neg G0 tt
        simp only [mul_zero, add_zero, sub_zero]; rw [mul_neg, eu]; linarith)
      have q2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(m / b) * -(b - ε) - (t + μ * ε) := small (by fun_prop) (by
        simp only [mul_zero, add_zero, sub_zero, neg_mul_neg]; rw [em]; linarith)
      have q3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(t + μ * ε) := small (by fun_prop) (by simp; linarith)
      filter_upwards [q1, q2, q3, self_mem_nhdsWithin] with ε p1 p2 p3 (ε0 : 0 < ε)
      refine out _ _ _ (by linarith) p2 p3 ?_ ?_ (by linarith)
      · have e : 1 + -(b - ε) + (1 - J - c) / k * (t + μ * ε) = -ε := by
          linear_combination ht + ε * Fμ
        rw [e]; linarith
      · have e : -1 - -(b - ε) / b = -(ε / b) := by field_simp; ring
        rw [e]; exact neg_neg_of_pos (div_pos ε0 b0)
  have h1a : 0 ≤ 1 - 1 / a := sub_nonneg.2 ai
  refine ⟨low _ _ _ (fun j => ?_), low _ _ _ (fun j => ?_), high _ _ _ (fun j => ?_)⟩
  all_goals fin_cases j <;> simp [form] <;> field_simp <;> ring_nf <;> nlinarith

/-- The five rows, with their multipliers, are minus a sum of three squares. -/
theorem combine {p q g : ℝ³} (Δ : det3 p q g ≠ 0) {a b m J c k s0 τ t M al be lam E : ℝ} (a1 : 1 ≤ a) (b1 : 1 ≤ b) (m0 : 0 < m) (τ0 : 0 ≤ τ) (M0 : 0 < M)
    (hM : M = 1 - J - c / b) (lam0 : 0 ≤ lam)
    (hE : E = -(lam * (τ + t) * ((b - 1) * s0 + τ)) - al ^ 2 - M * (m - b * s0) * ((1 - J) * τ - k + s0 * b * M))
    (E0 : 0 ≤ E) (ED : (τ + m) * (be ^ 2 * (τ + m) - 2 * be * (al + M * (m - b * s0)) + lam * (m / b - τ - t)) ≤ E)
    (l2 : 0 ≤ b * M * (M * (m - b * s0) - ((1 - J) * τ - k + s0 * b * M) + 2 * al) + lam * (τ + t) * (b - 1))
    (l4 : 0 ≤ M * (1 - J) - lam * (b - 1) / b - 2 * M * be)
    (R1 : 0 ≤ ⟪(0 : ℝ) • p + b • q + (-m) • g, (J - 1) • p + c • q + k • g⟫)
    (R2 : 0 ≤ ⟪(0 : ℝ) • p + (1 : ℝ) • q + (-s0) • g, (0 : ℝ) • p + (0 : ℝ) • q + (-1 : ℝ) • g⟫)
    (R3 : 0 ≤ ⟪(1 : ℝ) • p + (-b) • q + (-τ) • g, (-(1 / a)) • p + (b / a) • q + (-(m / a)) • g⟫)
    (R4 : 0 ≤ ⟪(1 : ℝ) • p + (-b) • q + (-τ) • g, (1 - 1 / a) • p + (b / a) • q + (-(m / a)) • g⟫)
    (R5 : 0 ≤ ⟪(1 : ℝ) • p + (-b) • q + t • g, (1 : ℝ) • p + (-1 : ℝ) • q + (0 : ℝ) • g⟫) : False := by
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  have T0 : 0 < τ + m := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = (1 : ℝ) • p + (-b) • q + (-τ) • g := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (al - s0 * b * M) • g + (b * M) • q + be • w := ⟨_, rfl⟩
  have v0 : v ≠ 0 := by
    intro h
    have ev : v = be • p + (b * (M - be)) • q + (al - s0 * b * M - be * τ) • g := by rw [hv, hw]; module
    rw [h] at ev
    have h1 : det3 (0 : ℝ³) q g = be * det3 p q g := by rw [ev]; coords
    have h2 : det3 p (0 : ℝ³) g = b * (M - be) * det3 p q g := by rw [ev]; coords
    have z1 : det3 (0 : ℝ³) q g = 0 := by coords
    have z2 : det3 p (0 : ℝ³) g = 0 := by coords
    have be0 : be = 0 := (mul_eq_zero.1 (h1.symm.trans z1)).resolve_right Δ
    have := (mul_eq_zero.1 (h2.symm.trans z2)).resolve_right Δ
    rw [be0, sub_zero] at this
    exact (mul_pos b0 M0).ne' this
  obtain ⟨D, hD⟩ : ∃ D, D = be ^ 2 * (τ + m) - 2 * be * (al + M * (m - b * s0)) + lam * (m / b - τ - t) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = (2 * E - (τ + m) * D) / (τ + m) ^ 2 := ⟨_, rfl⟩
  obtain ⟨n2, hn2⟩ : ∃ n2, n2 = b * M * (M * (m - b * s0) - ((1 - J) * τ - k + s0 * b * M) + 2 * al) + lam * (τ + t) * (b - 1) := ⟨_, rfl⟩
  obtain ⟨n4, hn4⟩ : ∃ n4, n4 = M * (1 - J) - lam * (b - 1) / b - 2 * M * be := ⟨_, rfl⟩
  rw [← hD] at ED
  rw [← hn2] at l2
  rw [← hn4] at l4
  have ED' : 0 ≤ E - (τ + m) * D := sub_nonneg.2 ED
  have F0 : 0 ≤ F := hF ▸ div_nonneg (by linarith) (sq_nonneg _)
  have s1 := mul_nonneg M0.le R1
  have s2 := mul_nonneg l2 R2
  have s3 := mul_nonneg (add_nonneg (div_nonneg (mul_nonneg l4 (sub_nonneg.2 a1)) a0.le) (add_nonneg (add_nonneg lam0 (sq_nonneg be)) F0)) R3
  have s4 := mul_nonneg l4 R4
  have s5 := mul_nonneg lam0 R5
  have q1 : 0 < ⟪v, v⟫ := real_inner_self_pos.2 v0
  have q2 := mul_nonneg E0 (real_inner_self_nonneg (x := g + (τ + m)⁻¹ • w))
  have q3 := mul_nonneg (div_nonneg ED' (sq_nonneg (τ + m))) (real_inner_self_nonneg (x := w))
  have id : M * ⟪(0 : ℝ) • p + b • q + (-m) • g, (J - 1) • p + c • q + k • g⟫
      + n2 * ⟪(0 : ℝ) • p + (1 : ℝ) • q + (-s0) • g, (0 : ℝ) • p + (0 : ℝ) • q + (-1 : ℝ) • g⟫
      + (n4 * (a - 1) / a + (lam + be ^ 2 + F)) * ⟪(1 : ℝ) • p + (-b) • q + (-τ) • g, (-(1 / a)) • p + (b / a) • q + (-(m / a)) • g⟫ * a
      + n4 * ⟪(1 : ℝ) • p + (-b) • q + (-τ) • g, (1 - 1 / a) • p + (b / a) • q + (-(m / a)) • g⟫
      + lam * ⟪(1 : ℝ) • p + (-b) • q + t • g, (1 : ℝ) • p + (-1 : ℝ) • q + (0 : ℝ) • g⟫
      + ⟪v, v⟫ + E * ⟪g + (τ + m)⁻¹ • w, g + (τ + m)⁻¹ • w⟫ + (E - (τ + m) * D) / (τ + m) ^ 2 * ⟪w, w⟫ = 0 := by
    rw [hv, hw, hF, hn2, hn4]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm p q, real_inner_comm p g, real_inner_comm q g]
    have ec : c = b * (1 - J - M) := by rw [hM]; field_simp; ring
    rw [hD, hE, ec]
    field_simp
    ring
  have s3' := mul_nonneg s3 a0.le
  linarith

end NearApexViews

open NearApexViews StoppedWall in
theorem bipyramidTwoQuadViewsAtNearApexLocally : BipyramidTwoQuadViewsAtNearApexLocally := by
  intro y U V a b m i d f J c k s0 τ t M al be lam E a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 es hτ ht hM Jc s00 n0 mb τ0 tt M0 lam0 hE E0 ED l2 l4 A
  have W0 : Ring y U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  have W := W0.map A
  by_contra hL
  obtain ⟨ap, bp, mp, k0, i0, di, L0, Δ⟩ := W.pos
  have J0 : 0 < J := i0.trans iJ
  have i1 : i < 1 := iJ.trans J1
  have D0 : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 (sub_pos.2 i1)) (mul_pos d0 (sub_pos.2 J1))
  obtain ⟨s1, hs1⟩ : ∃ s, s = ((1 - J) * f - (1 - i) * k) / (c * (1 - i) + d * (1 - J)) := ⟨_, rfl⟩
  have es1 : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k := by rw [hs1, div_mul_cancel₀ _ D0.ne']
  obtain ⟨R, hR0⟩ : ∃ R, R = (f - d * s1) / (1 - i) := ⟨_, rfl⟩
  have hR : (1 - i) * R = f - d * s1 := by rw [hR0, mul_div_cancel₀ _ (sub_pos.2 i1).ne']
  obtain ⟨H, hH0⟩ : ∃ H, H = (1 - k - c * s0) / J := ⟨_, rfl⟩
  have hAq : J * H + c * s0 + k = 1 := by rw [hH0, mul_div_cancel₀ _ J0.ne']; ring
  have hH : i * H - d * s0 + f = 1 := by
    have h : J * (i * H - d * s0 + f - 1) = 0 := by linear_combination i * hAq - es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left J0.ne')
  have T0 : 0 < τ + m := by linarith
  obtain ⟨G, hG0⟩ : ∃ G, G = a / (τ + m) := ⟨_, rfl⟩
  have G0 : 0 < G := hG0 ▸ div_pos ap T0
  have Gτ : G * (τ + m) = a := by rw [hG0, div_mul_cancel₀ _ T0.ne']
  have hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := by
    refine mul_left_cancel₀ T0.ne' ?_
    linear_combination (b * f - d * m) * Gτ - hτ
  obtain ⟨N, hN0⟩ : ∃ N, N = (b * (1 - f) + d * (m - a)) / (i * b - d) := ⟨_, rfl⟩
  have hN : N * (i * b - d) = b * (1 - f) + d * (m - a) := by rw [hN0, div_mul_cancel₀ _ (sub_pos.2 di).ne']
  obtain ⟨R1, Vs, -⟩ := BipyramidOutlineRows.faces W es1 hR hH hAq hG hN
  have a1 : 1 ≤ a := by
    obtain ⟨-, h, -⟩ := OneLabel.faces W es1 hR
    have h1 : 0 < m - b * s1 := sub_pos.2 ((mul_lt_mul_of_pos_left Vs.ss bp).trans n0)
    exact (sub_pos.1 (pos_of_mul_pos_left (h1.trans h) (zero_lt_one.trans R1).le)).le
  have F0 : (1 - J - c) / k < 0 := div_neg_of_neg_of_pos (by linarith) k0
  have Ft : (1 - J - c) / k * t = b - 1 := by
    rw [div_mul_eq_mul_div, div_eq_iff k0.ne']; linear_combination -ht
  have b1' : 1 ≤ b := by
    have := mul_pos_of_neg_of_neg F0 (show t < 0 by linarith)
    linarith
  obtain ⟨r1, r2⟩ := NearApexViews.rows0536 W hL Vs F0.le s00 n0 mb
  obtain ⟨r3, r4, r5⟩ := NearApexViews.rows2345 W hL Vs F0 a1 G0 Gτ τ0 Ft tt
  exact NearApexViews.combine Δ a1 b1' mp τ0 M0 hM lam0 hE E0 ED l2 l4 r1 r2 r3 r4 r5

end MinimalityExtra
