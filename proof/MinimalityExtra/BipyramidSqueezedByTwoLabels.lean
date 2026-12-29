module

public import MinimalityExtra
public import MinimalityExtra.BipyramidWithASecondPentagonView

/-!
# A bipyramid over a pentagon: two labels squeeze the metric, and one pentagonal view

The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and the apices `P`, `Q`. With `D` as origin, `p = P - D`, `e = E - D`, `g = Q - D`.

- `metric_bounds`: what the outlines `APDQ` and `BPDQ`, untilted and tilted, say about the metric.
- `row_bcdeq`, `row_aqcde`: the row of a view with a pentagonal outline, in the direction `p - n g`.
- `cancel`: the rows and the metric bounds contradict each other.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace SqueezeByTwoLabels

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring outline_of ringFaces)
open SweepThroughAFace (view view_pos view_neg ne_zero_of_pos)
open SweepThroughAFace (ValuesAnyG)
open BipyramidOutlineRows (form row back faces)
open SecondPentagonView (rows_apdq rows_bpdq)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s R G N n y t Z : ℝ}

/-- **The metric bounds.** With `M = p·e`, `E = e·g`, `T = p·g`, `Q = |g|²`, `P = |p|²`. -/
theorem metric_bounds (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s R H s0 G N)
    (F1 : (1 - J - c) / k < 1) (I1 : (1 - c - k) / J < 1) (R1 : 1 < R) (H1 : H < 1) (rs : s0 * b < m) (y0 : 0 < y) (yR : y * R < s) (yb : y * b < 1)
    (u1 : (m * G + 1 - a) / b < G * s) (u2 : (m * G + 1 - a) / b - y < G * (s - R * y)) (v1 : (N + m - a) / b < s)
    (v2 : (N + m - a) / b - N * y < s - R * y) (hD : 0 < H - (s0 - s) / y) (yz : y + (s0 - H * y) < 1)
    {p e g : ℝ³} (ep : x 5 - x 3 = p) (ee : x 4 - x 3 = e) (eg : x 6 - x 3 = g) :
    0 < ⟪p, g⟫ ∧ s * ⟪p, g⟫ ≤ ⟪p, e⟫ ∧ ⟪p, e⟫ ≤ s0 * ⟪p, g⟫ ∧ s * ⟪g, g⟫ ≤ ⟪e, g⟫ ∧ ⟪e, g⟫ ≤ s0 * ⟪g, g⟫ ∧
      y * ⟪p, p⟫ + (s - R * y) * ⟪p, g⟫ ≤ ⟪p, e⟫ ∧ ⟪p, e⟫ ≤ y * ⟪p, p⟫ + (s0 - H * y) * ⟪p, g⟫ ∧
      y * ⟪p, g⟫ + (s - R * y) * ⟪g, g⟫ ≤ ⟪e, g⟫ ∧ ⟪e, g⟫ ≤ y * ⟪p, g⟫ + (s0 - H * y) * ⟪g, g⟫ ∧
      (H - (s0 - s) / y) * ⟪p, g⟫ ≤ ⟪p, p⟫ ∧ ⟪p, p⟫ ≤ (R + (s0 - s) / y) * ⟪p, g⟫ ∧
      (H - (s0 - s) / y) * ⟪g, g⟫ ≤ ⟪p, g⟫ ∧ ⟪p, g⟫ ≤ (R + (s0 - s) / y) * ⟪g, g⟫ ∧ (H - (s0 - s) / y) * ⟪e, g⟫ ≤ s * ⟪p, g⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have ss := Vs.ss
  have s01 := Vs.s01
  have s00 : 0 < s := (mul_pos y0 (one_pos.trans R1)).trans yR
  have ys : y < s := (le_mul_of_one_le_right y0.le R1.le).trans_lt yR
  have yb' : y < 1 / b := (lt_div_iff₀ b0).2 yb
  have rs' : s0 < m / b := (lt_div_iff₀ b0).2 rs
  obtain ⟨D, eD⟩ : ∃ D, D = H - (s0 - s) / y := ⟨_, rfl⟩
  obtain ⟨B, eB⟩ : ∃ B, B = R + (s0 - s) / y := ⟨_, rfl⟩
  rw [← eD] at hD ⊢
  rw [← eB]
  have yD : y * D = H * y - (s0 - s) := by rw [eD]; field_simp
  have yB : y * B = R * y + (s0 - s) := by rw [eB]; field_simp
  have H0 : 0 < H := by
    have : 0 < (s0 - s) / y := div_pos (sub_pos.2 ss) y0
    linarith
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
  have zr : s - R * y < m / b := by
    have := mul_pos (one_pos.trans R1) y0
    linarith
  have Hy : H * y ≤ y := mul_le_of_le_one_left y0.le H1.le
  have Hy0 := mul_pos H0 y0
  have A0 := fun z0 z2 (h0 : z0 ≤ 0) (h2 : z2 ≤ 0) => rows_apdq W hL Vs F1 I1 R1 H0 H1 (y := 0) (z0 := z0) (z1 := 0) (z2 := z2) le_rfl (one_div_pos.2 b0)
    (by linarith) (by linarith) (by linarith) (apdq _ _ _ h0 h2 rfl)
  have B0 := fun z0 z2 (h0 : 0 ≤ z0) (h2 : 0 ≤ z2) => rows_bpdq W hL Vs R1 H1 (y := 0) (z0 := z0) (z1 := 0) (z2 := z2) le_rfl (one_div_pos.2 b0)
    (by linarith) (by linarith) (by simpa using u1) (by simpa using v1) (pdq _ _ _ h0 h2 rfl)
  have Ay := fun z0 z2 (h0 : z0 ≤ 0) (h2 : z2 ≤ 0) => rows_apdq W hL Vs F1 I1 R1 H0 H1 (y := y) (z0 := z0) (z1 := 0) (z2 := z2) y0.le yb'
    (by linarith) (by linarith) yz (apdq _ _ _ h0 h2 rfl)
  have By := fun z0 z2 (h0 : 0 ≤ z0) (h2 : 0 ≤ z2) => rows_bpdq W hL Vs R1 H1 (y := y) (z0 := z0) (z1 := 0) (z2 := z2) y0.le yb' zr
    (by linarith) u2 v2 (pdq _ _ _ h0 h2 rfl)
  have q1 := A0 (-1) 0 (by norm_num) le_rfl
  have q2 := A0 0 (-1) le_rfl (by norm_num)
  have q3 := B0 1 0 zero_le_one le_rfl
  have q4 := B0 0 1 le_rfl zero_le_one
  have q5 := By 1 0 zero_le_one le_rfl
  have q6 := By 0 1 le_rfl zero_le_one
  have q7 := Ay (-1) 0 (by norm_num) le_rfl
  have q8 := Ay 0 (-1) le_rfl (by norm_num)
  have pn : p ≠ 0 := fun h => Δ (by rw [ep, h]; simp [det3])
  simp only [view, ep, ee, eg] at q1 q2 q3 q4 q5 q6 q7 q8
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm p e, real_inner_comm p g,
    real_inner_comm e g] at q1 q2 q3 q4 q5 q6 q7 q8
  have P0 : 0 < ⟪p, p⟫ := real_inner_self_pos.2 pn
  have r1 : ⟪p, e⟫ ≤ s0 * ⟪p, g⟫ := by linear_combination q1
  have r2 : ⟪e, g⟫ ≤ s0 * ⟪g, g⟫ := by linear_combination q2
  have r3 : s * ⟪p, g⟫ ≤ ⟪p, e⟫ := by linear_combination q3
  have r4 : s * ⟪g, g⟫ ≤ ⟪e, g⟫ := by linear_combination q4
  have r5 : y * ⟪p, p⟫ + (s - R * y) * ⟪p, g⟫ ≤ ⟪p, e⟫ := by linear_combination q5
  have r6 : y * ⟪p, g⟫ + (s - R * y) * ⟪g, g⟫ ≤ ⟪e, g⟫ := by linear_combination q6
  have r7 : ⟪p, e⟫ ≤ y * ⟪p, p⟫ + (s0 - H * y) * ⟪p, g⟫ := by linear_combination q7
  have r8 : ⟪e, g⟫ ≤ y * ⟪p, g⟫ + (s0 - H * y) * ⟪g, g⟫ := by linear_combination q8
  generalize ⟪p, e⟫ = M at r1 r3 r5 r7 ⊢
  generalize ⟪e, g⟫ = E at r2 r4 r6 r8 ⊢
  generalize ⟪p, g⟫ = T at r1 r3 r5 r6 r7 r8 ⊢
  generalize ⟪g, g⟫ = Q at r2 r4 r6 r8 ⊢
  generalize ⟪p, p⟫ = P at P0 r5 r7 ⊢
  have T0 : 0 < T := by
    have h : 0 < (s0 - s + R * y) * T := by
      have := mul_pos y0 P0
      linarith
    exact pos_of_mul_pos_right h (by have := mul_pos (one_pos.trans R1) y0; linarith)
  have DT : D * T ≤ P := by
    refine le_of_mul_le_mul_left ?_ y0
    have e1 : y * (D * T) = (H * y - (s0 - s)) * T := by linear_combination T * yD
    linarith
  have PT : P ≤ B * T := by
    refine le_of_mul_le_mul_left ?_ y0
    have e1 : y * (B * T) = (R * y + (s0 - s)) * T := by linear_combination T * yB
    linarith
  have DQ : D * Q ≤ T := by
    refine le_of_mul_le_mul_left ?_ y0
    have e1 : y * (D * Q) = (H * y - (s0 - s)) * Q := by linear_combination Q * yD
    linarith
  have TQ : T ≤ B * Q := by
    refine le_of_mul_le_mul_left ?_ y0
    have e1 : y * (B * Q) = (R * y + (s0 - s)) * Q := by linear_combination Q * yB
    linarith
  have DE : D * E ≤ s * T := by
    have sy : 0 ≤ s0 - H * y := by linarith
    have h := mul_le_mul_of_nonneg_left r8 hD.le
    have h' := mul_le_mul_of_nonneg_left DQ sy
    have e1 : D * (y * T) + (s0 - H * y) * T = s * T := by linear_combination T * yD
    linarith
  exact ⟨T0, r3, r1, r4, r2, r5, r7, r6, r8, DT, PT, DQ, TQ, DE⟩

/-- **The cancellation.** `D = H - (s₀ - s) / y`; `P, M, T, E, Q` are the inner products. -/
theorem cancel {y s s0 R n t Z D M E T Q P : ℝ} (y0 : 0 < y) (ty : 0 ≤ 1 + t * y) (n0 : 0 ≤ n) (Z0 : 0 ≤ Z) (stZ : s * t ≤ Z) (D0 : 0 < D)
    (T0 : 0 < T) (r1 : M ≤ s0 * T) (r2 : s * Q ≤ E) (r3 : y * P + (s - R * y) * T ≤ M) (DQ : D * Q ≤ T) (DE : D * E ≤ s * T)
    (row : 0 ≤ P + t * M - Z * T - n * T - n * t * E + n * Z * Q) (main : D * (R + (s0 - s) / y + s0 * t - Z) < n * (D + s * t - Z)) : False := by
  obtain ⟨B, eB⟩ : ∃ B, B = R + (s0 - s) / y := ⟨_, rfl⟩
  rw [← eB] at main
  have yB : y * B = R * y + (s0 - s) := by rw [eB]; field_simp
  have h1 : P + t * M ≤ (B + s0 * t) * T := by
    refine le_of_mul_le_mul_left ?_ y0
    have h := mul_le_mul_of_nonneg_left r1 ty
    have e1 : y * ((B + s0 * t) * T) = (1 + t * y) * (s0 * T) - (s - R * y) * T := by linear_combination T * yB
    rw [e1]; linarith
  have h2 : (D + s * t - Z) * T ≤ D * (T + t * E - Z * Q) := by
    have hQ := mul_le_mul_of_nonneg_left DQ Z0
    rcases le_total 0 t with h | h
    · have h3 := mul_le_mul_of_nonneg_left r2 (mul_nonneg D0.le h)
      have h4 := mul_le_mul_of_nonpos_left DQ (sub_nonpos.2 stZ)
      linarith
    · have h3 := mul_le_mul_of_nonpos_left DE h
      linarith
  have h5 := mul_le_mul_of_nonneg_left h2 n0
  have h6 := mul_le_mul_of_nonneg_left (show Z * T + n * (T + t * E - Z * Q) ≤ (B + s0 * t) * T by linarith) D0.le
  have h7 := mul_lt_mul_of_pos_right main T0
  linarith

/-- In the `BCDEQ` case `n` is larger than `1`. -/
theorem one_lt_n {R D X K n : ℝ} (R1 : 1 < R) (n0 : 0 < n) (D0 : 0 < D) (D1 : D < 1) (KD : K ≤ D) (X0 : R - D + K ≤ X) (XX : 0 < X) (main : D * X < n * K) : 1 < n := by
  have K0 : 0 < K := pos_of_mul_pos_right ((mul_pos D0 XX).trans main) n0.le
  have h := mul_le_mul_of_nonneg_left X0 D0.le
  have h' : 0 ≤ (D - K) * (1 - D) := mul_nonneg (sub_nonneg.2 KD) (sub_nonneg.2 D1.le)
  have h'' := mul_le_mul_of_nonneg_left R1.le D0.le
  by_contra hn
  have := mul_le_mul_of_nonneg_right (not_lt.1 hn) K0.le
  nlinarith

/-- The row of the view `p + t e - Z g` with the outline `1 2 3 4 6`, in the direction `p - n g`. -/
theorem row_bcdeq (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s R H s0 G N)
    (hn : n * i = 1 + d - f) (hNe : N * (i * b - d) = b * (1 - f) + d * (m - a)) (n0 : 0 ≤ n) (nN : N ≤ n)
    (U1 : 0 < 1 + (m * G + 1 - a) / b * t - G * Z) (U2 : m / b * t < Z) (U3 : 0 < Z)
    (V0 : 0 < H + s0 * t - Z) (V1 : N + (N + m - a) / b * t - Z < 0) (V2 : -b < t) (V4 : Z < (1 - c - k) / J + t) :
    0 ≤ ⟪view x 1 t (-Z), view x 1 0 (-n)⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have P3 := view_pos Vs.u3 (vp := 1) (ve := t) (vg := -Z) (by linarith)
  have v2 : -(1 : ℝ) - t / b < 0 := by
    have h : -1 < t / b := by rw [lt_div_iff₀ b0]; linarith
    linarith
  have ho : HasOutline x (view x 1 t (-Z)) ![1, 2, 3, 4, 6] := by
    refine outline_of W (ne_zero_of_pos P3) _ ![1, 2, 3, 9, 5] ![6, 7, 8, 8, 6] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [view_pos Vs.u1 (by linarith), view_pos Vs.u2 (by linarith), P3, view_pos Vs.v4 (by linarith), view_pos Vs.v0 (by linarith)]
    · fin_cases j
      exacts [view_neg Vs.v1 (by linarith), view_neg Vs.v2 v2, view_neg Vs.v3 (by linarith), view_neg Vs.v3 (by linarith), view_neg Vs.v1 (by linarith)]
  refine row (r := ![1, 2, 3, 4, 6]) (by decide) hL ![![i, -d, f], ![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![0, 0, 1]] (fun j => ?_) ho 2
    (by simp [form]) (fun j => ?_)
  · fin_cases j
    · (simp [view, W.hB, sub_eq_add_neg]); abel
    · exact back W
    · simp [view]
    · simp [view]
    · simp [view]
  · fin_cases j
    · have e : form ![![i, -d, f], ![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![0, 0, 1]] 0 1 0 (-n) = (b * f - d * m + n * (b * i - d)) / a := by
        simp [form]; field_simp; ring
      exact le_of_le_of_eq (div_nonneg (add_nonneg L0.le (mul_nonneg n0 (by linarith))) a0.le) e.symm
    · have e : form ![![i, -d, f], ![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![0, 0, 1]] 1 1 0 (-n) = (m + n) / a := by
        simp [form]; field_simp; ring
      exact le_of_le_of_eq (div_nonneg (by linarith) a0.le) e.symm
    · have e : form ![![i, -d, f], ![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![0, 0, 1]] 2 1 0 (-n) = 1 := by
        simp [form]
      exact le_of_le_of_eq zero_le_one e.symm
    · have e : form ![![i, -d, f], ![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![0, 0, 1]] 3 1 0 (-n) = 0 := by
        simp [form]; linear_combination -hn
      exact e.symm.le
    · have e : form ![![i, -d, f], ![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![0, 0, 1]] 4 1 0 (-n) = (n - N) * (b * i - d) / a := by
        simp [form]; field_simp; linear_combination hNe
      exact le_of_le_of_eq (div_nonneg (mul_nonneg (sub_nonneg.2 nN) (by linarith)) a0.le) e.symm

/-- The row of the view `p + t e - Z g` with the outline `2 3 4 0 6`, in the direction `p - n g`. -/
theorem row_aqcde (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s R H s0 G N)
    (hn : n * (b * J + c) = b * (1 - k) + c * (a - m)) (n0 : 0 ≤ n) (nI : (1 - c - k) / J ≤ n)
    (U2 : m / b * t < Z) (U3 : 0 < Z) (U4 : 0 < 1 + t - (1 - J - c) / k * Z)
    (V0 : 0 < H + s0 * t - Z) (V1 : 0 < N + (N + m - a) / b * t - Z) (V2 : -b < t) (V4 : (1 - c - k) / J + t < Z) :
    0 ≤ ⟪view x 1 t (-Z), view x 1 0 (-n)⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have c0 := W.c0
  have J0 : 0 < J := i0.trans W.iJ
  have P2 := view_pos Vs.u2 (vp := 1) (ve := t) (vg := -Z) (by linarith)
  have v2 : -(1 : ℝ) - t / b < 0 := by
    have h : -1 < t / b := by rw [lt_div_iff₀ b0]; linarith
    linarith
  have ho : HasOutline x (view x 1 t (-Z)) ![2, 3, 4, 0, 6] := by
    refine outline_of W (ne_zero_of_pos P2) _ ![2, 3, 4, 5, 6] ![7, 8, 9, 9, 7] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [P2, view_pos Vs.u3 (by linarith), view_pos Vs.u4 (by linarith), view_pos Vs.v0 (by linarith), view_pos Vs.v1 (by linarith)]
    · fin_cases j
      exacts [view_neg Vs.v2 v2, view_neg Vs.v3 (by linarith), view_neg Vs.v4 (by linarith), view_neg Vs.v4 (by linarith), view_neg Vs.v2 v2]
  refine row (r := ![2, 3, 4, 0, 6]) (by decide) hL ![![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![J, c, k], ![0, 0, 1]] (fun j => ?_) ho 0
    ?_ (fun j => ?_)
  · fin_cases j
    · exact back W
    · simp [view]
    · simp [view]
    · simp [view, W.hA]
    · simp [view]
  · have e : form ![![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![J, c, k], ![0, 0, 1]] 0 1 t (-Z) = (m + Z) / a := by
      simp [form]; field_simp; ring
    exact lt_of_lt_of_eq (div_pos (by linarith) a0) e.symm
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

/-- A face normal at a vertex of the face, against a vertex off it. -/
theorem face_letters (W : Ring x U V a b m i d f J c k) (Vs : ValuesAnyG x U V a b m i d f J c k s R H s0 G N) :
    H < 1 ∧ (1 - c - k) / J < 1 ∧ N < 1 ∧ H - s0 * b + m < a ∧ (1 - c - k) / J - b + m < a := by
  obtain ⟨a0, b0, m0, -⟩ := W.pos
  have vx : ∀ j k : Fin 7, x j - x k = (x j - x 3) - (x k - x 3) := fun j k => (sub_sub_sub_cancel_right _ _ _).symm
  have e5 : x 5 - x 3 = view x 1 0 0 := by simp [view]
  have e6 : x 6 - x 3 = view x 0 0 1 := by simp [view]
  have e2 := back W
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, t0, h⟩ := Vs.v0
    have h1 : 0 < ⟪V 0, x 6 - x 5⟫ := off' W.b0 6 5
    rw [vx, e6, e5, inner_sub_right, h, h] at h1
    have h2 : t * (H - 1) < 0 := by linear_combination h1
    have h3 := neg_of_mul_neg_right h2 t0.le
    linarith
  · obtain ⟨t, t0, h⟩ := Vs.v4
    have h1 : 0 < ⟪V 4, x 6 - x 5⟫ := off' W.b4 6 5
    rw [vx, e6, e5, inner_sub_right, h, h] at h1
    have h2 : t * ((1 - c - k) / J - 1) < 0 := by linear_combination h1
    have h3 := neg_of_mul_neg_right h2 t0.le
    linarith
  · obtain ⟨t, t0, h⟩ := Vs.v1
    have h1 : 0 < ⟪V 1, x 6 - x 5⟫ := off' W.b1 6 5
    rw [vx, e6, e5, inner_sub_right, h, h] at h1
    have h2 : t * (N - 1) < 0 := by linear_combination h1
    have h3 := neg_of_mul_neg_right h2 t0.le
    linarith
  · obtain ⟨t, t0, h⟩ := Vs.v0
    have h1 : 0 < ⟪V 0, x 6 - x 2⟫ := off' W.b0 6 2
    rw [vx, e6, e2, inner_sub_right, h, h] at h1
    have h2 : 0 < t * ((a - (H - s0 * b + m)) / a) := by
      have e : t * ((a - (H - s0 * b + m)) / a) = t * (H * 0 + s0 * 0 + 1) - t * (H * (1 / a) + s0 * (-b / a) + m / a) := by field_simp; ring
      exact lt_of_lt_of_eq h1 e.symm
    have h3 := pos_of_mul_pos_right h2 t0.le
    have h4 := (div_pos_iff_of_pos_right a0).1 h3
    linarith
  · obtain ⟨t, t0, h⟩ := Vs.v4
    have h1 : 0 < ⟪V 4, x 6 - x 2⟫ := off' W.b4 6 2
    rw [vx, e6, e2, inner_sub_right, h, h] at h1
    have h2 : 0 < t * ((a - ((1 - c - k) / J - b + m)) / a) := by
      have e : t * ((a - ((1 - c - k) / J - b + m)) / a) = t * ((1 - c - k) / J * 0 + 0 + 1) - t * ((1 - c - k) / J * (1 / a) + -b / a + m / a) := by
        field_simp; ring
      exact lt_of_lt_of_eq h1 e.symm
    have h3 := pos_of_mul_pos_right h2 t0.le
    have h4 := (div_pos_iff_of_pos_right a0).1 h3
    linarith

end SqueezeByTwoLabels

open SqueezeByTwoLabels StoppedWall SweepThroughAFace BipyramidOutlineRows in
theorem bipyramidWithTwoLabelsAndTheViewBCDEQIsLocallyRupert : BipyramidWithTwoLabelsAndTheViewBCDEQIsLocallyRupert := by
  intro x U V a b m i d f J c k s R H s0 G N n y t Z U0 U1 U2 U3 U4 V0 V1 V2 V3 V4 hm hA hB c0 d0 iJ J1 es hR hH hJ hG hN hn rs y0 yR yb u1 u2 v1 v2 hD yz
    s1 s2 s3 t0 t1 t2 t4 main A
  have W0 : Ring x U V a b m i d f J c k := ⟨U0, U1, U2, U3, U4, V0, V1, V2, V3, V4, hm, hA, hB, c0, d0, iJ, J1⟩
  have W := W0.map A
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  obtain ⟨R1, Vs, F1⟩ := BipyramidOutlineRows.faces W es hR hH hJ hG hN
  obtain ⟨H1, I1, N1, -, -⟩ := face_letters W Vs
  have ss := Vs.ss
  have s01 := Vs.s01
  have s00 : 0 < s := (mul_pos y0 (one_pos.trans R1)).trans yR
  have rs' : s0 < m / b := (lt_div_iff₀ b0).2 rs
  have ty : 0 ≤ 1 + t * y := by
    have h := mul_le_mul_of_nonneg_right t2.le y0.le
    linarith
  have stZ : s * t ≤ Z := by
    rcases le_total 0 t with h | h
    · exact (mul_le_mul_of_nonneg_right (ss.le.trans rs'.le) h).trans s2.le
    · exact (mul_nonpos_of_nonneg_of_nonpos s00.le h).trans s3.le
  have eps : 0 < (s0 - s) / y := div_pos (sub_pos.2 ss) y0
  have H0 : 0 < H := by linarith
  have n0 : 0 < n := by
    have h : 0 < 1 + d - f := by
      have := mul_pos i0 H0
      have := mul_pos d0 (sub_pos.2 s01)
      linarith
    exact pos_of_mul_pos_left (hn ▸ h) i0.le
  have X0 : R - (H - (s0 - s) / y) + (H - (s0 - s) / y + s * t - Z) ≤ R + (s0 - s) / y + s0 * t - Z := by
    have h := mul_nonneg (sub_pos.2 ss).le ty
    have e : (s0 - s) / y + (s0 - s) * t = (s0 - s) * (1 + t * y) / y := by field_simp
    have := div_nonneg h y0.le
    linarith
  have XX : 0 < R + (s0 - s) / y + s0 * t - Z := by linarith
  have n1 : 1 < n := one_lt_n R1 n0 hD (by linarith) (by linarith) X0 XX main
  have rowv := row_bcdeq W hL Vs hn hN n0.le (N1.le.trans n1.le) s1 s2 s3 t0 t1 t2 t4
  have B := fun p e g => metric_bounds W hL Vs F1 I1 R1 H1 rs y0 yR yb u1 u2 v1 v2 hD yz (p := p) (e := e) (g := g)
  simp only [view] at rowv
  obtain ⟨p, ep⟩ : ∃ p, p = A (x 5) - A (x 3) := ⟨_, rfl⟩
  obtain ⟨e, ee⟩ : ∃ e, e = A (x 4) - A (x 3) := ⟨_, rfl⟩
  obtain ⟨g, eg⟩ : ∃ g, g = A (x 6) - A (x 3) := ⟨_, rfl⟩
  obtain ⟨T0, -, r1, r2, -, r3, -, -, -, -, -, DQ, -, DE⟩ := B p e g ep.symm ee.symm eg.symm
  simp only [← ep, ← ee, ← eg] at rowv
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm p e, real_inner_comm p g,
    real_inner_comm e g] at rowv
  exact cancel y0 ty n0.le s3.le stZ hD T0 r1 r2 r3 DQ DE (by linear_combination rowv) main

open SqueezeByTwoLabels StoppedWall SweepThroughAFace BipyramidOutlineRows in
theorem bipyramidWithTwoLabelsAndTheViewAQCDEIsLocallyRupert : BipyramidWithTwoLabelsAndTheViewAQCDEIsLocallyRupert := by
  intro x U V a b m i d f J c k s R H s0 G N n y t Z U0 U1 U2 U3 U4 V0 V1 V2 V3 V4 hm hA hB c0 d0 iJ J1 es hR hH hJ hG hN hn rs y0 yR yb u1 u2 v1 v2 hD yz
    s2 s3 s4 t0 t1 t2 t4 main A
  have W0 : Ring x U V a b m i d f J c k := ⟨U0, U1, U2, U3, U4, V0, V1, V2, V3, V4, hm, hA, hB, c0, d0, iJ, J1⟩
  have W := W0.map A
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  obtain ⟨R1, Vs, F1⟩ := BipyramidOutlineRows.faces W es hR hH hJ hG hN
  obtain ⟨H1, I1, -, aH, aI⟩ := face_letters W Vs
  have J0 : 0 < J := i0.trans iJ
  have ss := Vs.ss
  have s00 : 0 < s := (mul_pos y0 (one_pos.trans R1)).trans yR
  have rs' : s0 < m / b := (lt_div_iff₀ b0).2 rs
  have ty : 0 ≤ 1 + t * y := by
    have h := mul_le_mul_of_nonneg_right t2.le y0.le
    linarith
  have stZ : s * t ≤ Z := by
    rcases le_total 0 t with h | h
    · exact (mul_le_mul_of_nonneg_right (ss.le.trans rs'.le) h).trans s2.le
    · exact (mul_nonpos_of_nonneg_of_nonpos s00.le h).trans s3.le
  have eps : 0 < (s0 - s) / y := div_pos (sub_pos.2 ss) y0
  have H0 : 0 < H := by linarith
  have den : 0 < b * J + c := add_pos (mul_pos b0 J0) c0
  -- the face `016` and the face `046` seen from the vertex `2`
  have nH : H < n := by
    have h := mul_lt_mul_of_pos_left (show H - s0 * b < a - m by linarith) c0
    have e : H * (b * J + c) = b * (1 - k) + c * (H - s0 * b) := by linear_combination b * hJ
    exact lt_of_mul_lt_mul_right (a := b * J + c) (by linarith) den.le
  have nI : (1 - c - k) / J < n := by
    have h := mul_lt_mul_of_pos_left (show (1 - c - k) / J - b < a - m by linarith) c0
    have e : (1 - c - k) / J * (b * J + c) = b * (1 - c - k) + c * ((1 - c - k) / J) := by field_simp
    exact lt_of_mul_lt_mul_right (a := b * J + c) (by linarith) den.le
  have n0 : 0 < n := H0.trans nH
  have rowv := row_aqcde W hL Vs hn n0.le nI.le s2 s3 s4 t0 t1 t2 t4
  have B := fun p e g => metric_bounds W hL Vs F1 I1 R1 H1 rs y0 yR yb u1 u2 v1 v2 hD yz (p := p) (e := e) (g := g)
  simp only [view] at rowv
  obtain ⟨p, ep⟩ : ∃ p, p = A (x 5) - A (x 3) := ⟨_, rfl⟩
  obtain ⟨e, ee⟩ : ∃ e, e = A (x 4) - A (x 3) := ⟨_, rfl⟩
  obtain ⟨g, eg⟩ : ∃ g, g = A (x 6) - A (x 3) := ⟨_, rfl⟩
  obtain ⟨T0, -, r1, r2, -, r3, -, -, -, -, -, DQ, -, DE⟩ := B p e g ep.symm ee.symm eg.symm
  simp only [← ep, ← ee, ← eg] at rowv
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm p e, real_inner_comm p g,
    real_inner_comm e g] at rowv
  exact cancel y0 ty n0.le s3.le stZ hD T0 r1 r2 r3 DQ DE (by linear_combination rowv) main

/-- **An example** which satisfies all the inequalities: `J = 1/2`, `c = 1/2`, `k = 9/20`, `i = 1/5`, `d = 1`, `f = 91/100`, `a = 9`, `b = 10`, `m = 4`, `y = 1/20`, `t = 1`, `Z = 1`. Here `x 3 = 0` and `p`, `e`, `g` are the unit vectors. -/
private theorem bipyramidWithTwoLabelsAndTheViewBCDEQExample :
    let x : Fin 7 → ℝ³ := ![!₂[1 / 2, 1 / 2, 9 / 20], !₂[1 / 5, -(1), 91 / 100], !₂[1 / 9, -(10 / 9), 4 / 9], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]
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
  refine bipyramidWithTwoLabelsAndTheViewBCDEQIsLocallyRupert x
    ![!₂[181 / 180, 19 / 180, 1], !₂[1, -(4 / 5), 0], !₂[0, -(2 / 5), -(1)], !₂[0, 0, -(1)], !₂[1, 1, 0]]
    ![!₂[119 / 120, 13 / 120, 1], !₂[-(41 / 10), -(91 / 100), 1], !₂[-(1), -(1 / 10), 0], !₂[-(1), 0, 0], !₂[1 / 10, 1, 1]]
    9 10 4 (1 / 5) 1 (91 / 100) (1 / 2) (1 / 2) (9 / 20) (19 / 180) (181 / 180) (119 / 120) (13 / 120) 0 (-(41 / 10)) (109 / 20) (1 / 20) 1 1
    (face _ _ _ _ (181 / 180) ?_) (face _ _ _ _ 1 ?_) (face _ _ _ _ 0 ?_) (face _ _ _ _ 0 ?_) (face _ _ _ _ 1 ?_) (face _ _ _ _ 1 ?_) (face _ _ _ _ 1 ?_) (face _ _ _ _ 0 ?_) (face _ _ _ _ 0 ?_) (face _ _ _ _ 1 ?_)
    ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  iterate 10
    · intro j; fin_cases j <;> simp [x] <;> norm_num
  iterate 3
    · refine vec _ _ ?_ ?_ ?_ <;> simp [x] <;> norm_num

/-- **An example** which satisfies all the inequalities: `J = 1/2`, `c = 1/2`, `k = 9/20`, `i = 2/5`, `d = 1`, `f = 701/1000`, `a = 2101/100`, `b = 100`, `m = 20`, `y = 9/1000`, `t = -999/1000`, `Z = 1/2000`. Here `x 3 = 0` and `p`, `e`, `g` are the unit vectors. -/
private theorem bipyramidWithTwoLabelsAndTheViewAQCDEExample :
    let x : Fin 7 → ℝ³ := ![!₂[1 / 2, 1 / 2, 9 / 20], !₂[2 / 5, -(1), 701 / 1000], !₂[100 / 2101, -(10000 / 2101), 2000 / 2101], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]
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
  refine bipyramidWithTwoLabelsAndTheViewAQCDEIsLocallyRupert x
    ![!₂[1601 / 1600, 161 / 1600, 1], !₂[1, -(67567 / 1670000), 1333 / 1670], !₂[0, -(1 / 5), -(1)], !₂[0, 0, -(1)], !₂[1, 1, 0]]
    ![!₂[1399 / 1400, 141 / 1400, 1], !₂[963 / 1300, -(7 / 2600), 1], !₂[-(1), -(1 / 100), 0], !₂[-(1), 0, 0], !₂[1 / 10, 1, 1]]
    (2101 / 100) 100 20 (2 / 5) 1 (701 / 1000) (1 / 2) (1 / 2) (9 / 20) (161 / 1600) (1601 / 1600) (1399 / 1400) (141 / 1400) (1333 / 1670) (963 / 1300) (11101 / 10100) (9 / 1000) (-(999 / 1000)) (1 / 2000)
    (face _ _ _ _ (1601 / 1600) ?_) (face _ _ _ _ 1 ?_) (face _ _ _ _ 0 ?_) (face _ _ _ _ 0 ?_) (face _ _ _ _ 1 ?_) (face _ _ _ _ 1 ?_) (face _ _ _ _ 1 ?_) (face _ _ _ _ 0 ?_) (face _ _ _ _ 0 ?_) (face _ _ _ _ 1 ?_)
    ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  iterate 10
    · intro j; fin_cases j <;> simp [x] <;> norm_num
  iterate 3
    · refine vec _ _ ?_ ?_ ?_ <;> simp [x] <;> norm_num

end MinimalityExtra
