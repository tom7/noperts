module

public import MinimalityExtra
public import MinimalityExtra.BipyramidWithAPentagonView

/-!
# A bipyramid over a pentagon: a short cancellation with one pentagonal view

The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and the apices `P`, `Q`. With `D` as origin, `p = P - D`, `e = E - D`, `g = Q - D`.

- `cancel`: the five scalar rows contradict each other.
- `rows_apdq_r`: the row from the view `e - (m / b) g`. The other rows are those of `MinimalityExtra.PentagonView`.

Proof of `BipyramidWithAShortPentagonCancellationIsLocallyRupert`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace ShortPentagon

open StoppedWall (Ring outline_of ringFaces)
open SweepThroughAFace (view small view_pos view_neg ne_zero_of_pos)
open SweepThroughAFace (ValuesAnyG)
open BipyramidOutlineRows (form row_lim faces)
open PentagonView (rows_apdq rows_bpeq rows_bcdeq)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 R G N : ℝ}

/-- **The cancellation.** The letters are the inner products `E = |e|²`, `M = e·p`, `N = e·g`, `T = p·g`, `Q = |g|²`. -/
theorem cancel {α c k r X s0 E M N T Q : ℝ} (α0 : 0 ≤ α) (κ : α ≤ c + k) (k0 : 0 ≤ k) (r0 : 0 ≤ r) (r1 : r ≤ 1) (s00 : 0 < s0) (s01 : s0 < 1)
    (main : α * (r - s0) + (c + k) * (1 - r) * s0 < k * X * (1 - s0)) (E0 : 0 < E) (hU : M ≤ s0 * T) (hM : E ≤ M) (hN : E ≤ N)
    (h9 : 0 ≤ E - r * N + X * (M - T) - N + r * Q) (h10 : 0 ≤ α * (r * T - M) + c * (E - r * N) + k * (N - r * Q)) : False := by
  have T0 : 0 < T := pos_of_mul_pos_right (E0.trans_le (hM.trans hU)) s00.le
  have ck : 0 ≤ c + k := α0.trans κ
  have D : E - r * N ≤ (1 - r) * M := by
    have h1 := mul_le_mul_of_nonneg_left hN r0
    have h2 := mul_le_mul_of_nonneg_left hM (sub_nonneg.2 r1)
    linarith
  have sum : k * X * (T - M) ≤ α * (r * T - M) + (c + k) * ((1 - r) * M) := by
    have h1 := mul_nonneg k0 h9
    have h2 := mul_le_mul_of_nonneg_left D ck
    linear_combination h1 + h10 + h2
  have lower : (c + k - α) * (1 - r) * s0 < (k * X - α * r) * (1 - s0) := by linear_combination main
  have rhs : 0 ≤ (c + k - α) * (1 - r) * s0 := mul_nonneg (mul_nonneg (sub_nonneg.2 κ) (sub_nonneg.2 r1)) s00.le
  have pos : 0 < k * X - α * r := pos_of_mul_pos_left (rhs.trans_lt lower) (sub_pos.2 s01).le
  have h3 : (k * X - α * r) * ((1 - s0) * T) ≤ (k * X - α * r) * (T - M) := mul_le_mul_of_nonneg_left (by linarith) pos.le
  have h4 : (c + k - α) * (1 - r) * M ≤ (c + k - α) * (1 - r) * (s0 * T) :=
    mul_le_mul_of_nonneg_left hU (mul_nonneg (sub_nonneg.2 κ) (sub_nonneg.2 r1))
  have h5 := mul_lt_mul_of_pos_right lower T0
  linarith

/-- The view `e - (m / b) g`, with the outline `0 5 3 6`: the direction from `5` to `0` rises. -/
theorem rows_apdq_r (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (F1 : (1 - J - c) / k < 1) (s10 : 0 ≤ s1) (rs : s0 < m / b) (r1 : m / b ≤ 1) :
    0 ≤ ⟪view x 0 1 (-(m / b)), view x (J - 1) c k⟫ := by
  obtain ⟨-, b0, -, k0, -, -, -, -⟩ := W.pos
  have c0 := W.c0
  have J1 := W.J1
  have s01 := Vs.s01
  have ss := Vs.ss
  obtain ⟨r, hr⟩ : ∃ r, r = m / b := ⟨_, rfl⟩
  rw [← hr] at rs r1 ⊢
  have r0 : 0 < r := by linarith
  have Fr : (1 - J - c) / k * r < 1 := by
    have := mul_lt_mul_of_pos_right F1 r0
    linarith
  obtain ⟨t, ht⟩ : ∃ t, t = (|(1 - c - k) / J| + 1)⁻¹ := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have It : (1 - c - k) / J * t < 1 := by
    have h : (|(1 - c - k) / J| + 1) * t = 1 := by rw [ht]; exact mul_inv_cancel₀ (by positivity)
    have := mul_le_mul_of_nonneg_right (le_abs_self ((1 - c - k) / J)) t0.le
    linarith
  have key := row_lim (r := ![0, 5, 3, 6]) (by decide) hL ![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] (fun j => ?_)
    (u0 := fun ε => -(t * ε)) (u1 := fun _ => 1) (u2 := fun ε => -r + ε) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 1
    (by simp [form]) (z0 := J - 1) (z1 := c) (z2 := k) (fun j => ?_)
  · simpa using key
  · fin_cases j <;> simp [view, W.hA]
  · have p0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(R * -(t * ε) + s1 * 1 + (-r + ε)) := small (by fun_prop) (by simp; linarith)
    have p3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(-r + ε) := small (by fun_prop) (by simpa using r0)
    have p4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(t * ε) + 1 + (1 - J - c) / k * (-r + ε) := small (by fun_prop) (by simp; linarith)
    have p5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(H * -(t * ε) + s0 * 1 + (-r + ε)) := small (by fun_prop) (by simp; linarith)
    have p7 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(-(-(t * ε)) - 1 / b) := small (by fun_prop) (by simpa using b0)
    filter_upwards [p0, p3, p4, p5, p7, self_mem_nhdsWithin] with ε q0 q3 q4 q5 q7 (ε0 : 0 < ε)
    have v2 : -(m / b) * 1 - (-r + ε) < 0 := by rw [← hr]; linarith
    have v3 : 0 < -(-(t * ε)) := by
      have := mul_pos t0 ε0
      linarith
    have v4 : 0 < (1 - c - k) / J * -(t * ε) + 1 + (-r + ε) := by
      have := mul_pos ε0 (sub_pos.2 It)
      linear_combination this + r1
    have P3 := view_pos Vs.u3 (vp := -(t * ε)) (ve := 1) (vg := -r + ε) q3
    refine outline_of W (ne_zero_of_pos P3) _ ![4, 3, 8, 9] ![0, 2, 7, 5] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [view_pos Vs.u4 q4, P3, view_pos Vs.v3 v3, view_pos Vs.v4 v4]
    · fin_cases j
      exacts [view_neg Vs.u0 (by linarith), view_neg Vs.u2 v2, view_neg Vs.v2 (by rw [show -(-(t * ε)) - 1 / b = -(-(-(-(t * ε)) - 1 / b)) by ring]; linarith),
        view_neg Vs.v0 (by linarith)]
  · fin_cases j <;> simp [form] <;> linarith

/-- The theorem for one solid, without the linear map. -/
theorem solid (W : Ring x U V a b m i d f J c k) {X : ℝ}
    (hN : N * (i * b - d) = b * (1 - f) + d * (m - a)) (hH : i * H - d * s0 + f = 1) (hA : J * H + c * s0 + k = 1)
    (lab : (1 - i) * k ≤ (1 - J) * f) (fd : i + f < 1 + d) (hu : m * (1 - i) < (a - 1) * f) (rs : s0 * b < m) (mb : m ≤ b)
    (turn : 0 ≤ i * (b - m) + f - d) (v0 : (N + m - a) / b < 0)
    (hX : (a - 1) / b ≤ X) (V0 : m / b < s0 + H * X) (V4 : m / b < 1 + (1 - c - k) / J * X) (V1 : N * X + (N + m - a) / b < m / b)
    (main : (1 - J) * (m / b - s0) + (c + k) * (1 - m / b) * s0 < k * X * (1 - s0)) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have j0 : 0 < 1 - i := by linarith [W.iJ]
  have f0 : 0 < f := by
    have h : 0 < b * f := (mul_pos d0 m0).trans (by linarith)
    exact pos_of_mul_pos_right h b0.le
  have a1 : 1 < a := by
    have h : 0 < (a - 1) * f := (mul_pos m0 j0).trans hu
    have := pos_of_mul_pos_left h f0.le
    linarith
  have den : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 j0) (mul_pos d0 (sub_pos.2 J1))
  obtain ⟨s1, es⟩ : ∃ s1, s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k := ⟨_, div_mul_cancel₀ _ den.ne'⟩
  have s10 : 0 ≤ s1 := nonneg_of_mul_nonneg_left (es ▸ sub_nonneg.2 lab) den
  obtain ⟨R, hR⟩ : ∃ R, (1 - i) * R = f - d * s1 := ⟨(f - d * s1) / (1 - i), by field_simp⟩
  obtain ⟨G, hG⟩ : ∃ G, G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := ⟨_, div_mul_cancel₀ _ L0.ne'⟩
  obtain ⟨R1, Vs, F1⟩ := faces W es hR hH hA hG hN
  have u0 : (m * G + 1 - a) / b < 0 := by
    have e : (b * f - d * m) * (m * G + 1 - a) = b * (m * (1 - i) - (a - 1) * f) := by linear_combination m * hG
    have h := neg_of_mul_neg_right (e ▸ mul_neg_of_pos_of_neg b0 (sub_neg.2 hu)) L0.le
    exact div_neg_of_neg_of_pos h b0
  have r1' : m / b ≤ 1 := (div_le_one b0).2 mb
  have rs' : s0 < m / b := (lt_div_iff₀ b0).2 rs
  -- the five rows
  have r1 := rows_apdq W hL Vs F1 s10 rs'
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
  have r4 := rows_apdq_r W hL Vs F1 s10 rs' r1'
  have r5 := rows_bcdeq W hL Vs a1 hN (by ring) v0 turn hX V0 V4 V1
  have Δe : x 4 - x 3 ≠ 0 := fun h => Δ (by rw [h]; simp [det3])
  have κ : 1 - J ≤ c + k := by
    have := (div_lt_one k0).1 F1
    linarith
  simp only [view] at r1 r2 r3 r4 r5
  generalize x 5 - x 3 = p at r1 r2 r3 r4 r5
  generalize x 6 - x 3 = g at r1 r2 r3 r4 r5
  generalize x 4 - x 3 = e at r1 r2 r3 r4 r5 Δe
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm p e, real_inner_comm p g,
    real_inner_comm e g] at r1 r2 r3 r4 r5
  refine cancel (α := 1 - J) (c := c) (k := k) (r := m / b) (X := X) (s0 := s0)
    (E := ⟪e, e⟫) (M := ⟪p, e⟫) (N := ⟪e, g⟫) (T := ⟪p, g⟫) (Q := ⟪g, g⟫) (sub_pos.2 J1).le κ k0.le (div_pos m0 b0).le r1'
    (s10.trans_lt Vs.ss) Vs.s01 main (real_inner_self_pos.2 Δe) ?_ ?_ ?_ ?_ ?_
  · linear_combination r1
  · linear_combination r2
  · linear_combination r3
  · linear_combination r5
  · linear_combination r4

end ShortPentagon

open ShortPentagon StoppedWall in
theorem bipyramidWithAShortPentagonCancellationIsLocallyRupert : BipyramidWithAShortPentagonCancellationIsLocallyRupert := by
  intro x U V a b m i d f J c k N H s0 X U0 U1 U2 U3 U4 V0 V1 V2 V3 V4 hm hA hB c0 d0 iJ J1 hN hH hJ lab fd hu rs mb turn v0 hX tV0 tV4 tV1 main A
  have W : Ring x U V a b m i d f J c k := ⟨U0, U1, U2, U3, U4, V0, V1, V2, V3, V4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact solid (W.map A) hN hH hJ lab fd hu rs mb turn v0 hX tV0 tV4 tV1 main

/-- **An example** which satisfies all the inequalities: `a = 59 / 10`, `b = 27 / 5`, `m = 39 / 10`, `i = 1 / 10`, `d = 2 / 5`, `f = 6 / 5`, `J = 2 / 5`, `c = 1 / 2`, `k = 3 / 5`, with `X = 11 / 10`.
Here `x 3 = 0` and `p`, `e`, `g` are the unit vectors. The second statement says that the last inequality of `BipyramidWithAPentagonViewIsLocallyRupert` fails here for every tilt `Y` and every position `X` which satisfies `r < 1 + ((1 - c - k) / J) X`. -/
private theorem bipyramidWithAShortPentagonCancellationExample :
    let x : Fin 7 → ℝ³ := ![!₂[2 / 5, 1 / 2, 3 / 5], !₂[1 / 10, -(2 / 5), 6 / 5], !₂[10 / 59, -(54 / 59), 39 / 59], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]
    (∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))) ∧
      ∀ X Y : ℝ, (39 / 10) / (27 / 5) < 1 + (1 - 1 / 2 - 3 / 5) / (2 / 5) * X → 0 < Y →
        ¬ ((4 / 7) * ((1 - 1 / 10) + Y * (6 / 5 * X / ((39 / 10) / (27 / 5))) + max (2 / 5 - 6 / 5) 0 * (1 + Y)) < Y * (6 / 5 * X / ((39 / 10) / (27 / 5)) - (1 - 1 / 10) : ℝ)) := by
  intro x
  refine ⟨?_, fun X Y hX Y0 h => ?_⟩
  swap
  · have hm : max ((2 : ℝ) / 5 - 6 / 5) 0 = 0 := max_eq_right (by norm_num)
    have X1 : X ≤ 10 / 9 := by linarith
    have := mul_le_mul_of_nonneg_left X1 Y0.le
    rw [hm] at h
    ring_nf at h
    linarith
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
  refine bipyramidWithAShortPentagonCancellationIsLocallyRupert x
    ![!₂[28 / 23, 6 / 23, 1], !₂[1, -(79 / 164), 145 / 246], !₂[0, -(13 / 18), -1], !₂[0, 0, -1], !₂[1, 1, 1 / 6]]
    ![!₂[2 / 7, 4 / 7, 1], !₂[-(94 / 7), -(20 / 7), 1], !₂[-1, -(5 / 27), 0], !₂[-1, 0, 0], !₂[-(1 / 4), 1, 1]]
    (59 / 10) (27 / 5) (39 / 10) (1 / 10) (2 / 5) (6 / 5) (2 / 5) (1 / 2) (3 / 5) (-(94 / 7)) (2 / 7) (4 / 7) (11 / 10)
    (face _ _ _ _ (28 / 23) ?_) (face _ _ _ _ 1 ?_) (face _ _ _ _ 0 ?_) (face _ _ _ _ 0 ?_) (face _ _ _ _ 1 ?_)
    (face _ _ _ _ 1 ?_) (face _ _ _ _ 1 ?_) (face _ _ _ _ 0 ?_) (face _ _ _ _ 0 ?_) (face _ _ _ _ 1 ?_)
    ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  iterate 10
    · intro j; fin_cases j <;> simp [x] <;> norm_num
  iterate 3
    · refine vec _ _ ?_ ?_ ?_ <;> norm_num [x]

end MinimalityExtra
