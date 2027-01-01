module

public import MinimalityExtra.PentagonalBipyramid.TwoOutlines
public import MinimalityExtra.PentagonalBipyramid.Statements4

/-!
# A bipyramid over a pentagon: a view next to the direction from `3` to `0`

Proof of `BipyramidWithViewNextToRingVertexLocally`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

open PairsOfRows RingAndQuadrilateral SweepThroughAFace in
theorem bipyramidWithViewNextToRingVertexLocally : BipyramidWithViewNextToRingVertexLocally := by
  intro x a b m i d f J c k R H s0 s1 G N u v F I Lt N0 hk BA X4 Y4 Y4' delta bs1 S0 hX mab
  obtain ⟨U, V, W⟩ := Lt.ring
  obtain ⟨a0', a1', a2', a3', a4', b0', b1', b2', b3', b4', hm, hA, hB, c0, d0, iJ, J1⟩ := W
  obtain ⟨-, -, -, -, -, -, -, -, es, hR, e1, e2, hG, hu, hN, hv, hF, hI⟩ := id Lt
  have W : StoppedWall.Ring x U V a b m i d f J c k := ⟨a0', a1', a2', a3', a4', b0', b1', b2', b3', b4', hm, hA, hB, c0, d0, iJ, J1⟩
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have J0 : 0 < J := i0.trans iJ
  have an := a0.ne'
  have bn := b0.ne'
  have faces := forms W es hR hG hu hF e1 e2 hN hv hI
  obtain ⟨R1, H1, F1, G1, s01, Sa, BCQA⟩ := bounds W a0 faces
  have R0 : 0 < R := one_pos.trans R1
  have k1 : k < 1 := by
    have : 0 < b * (1 - k) := (mul_pos m0 c0).trans hk
    exact sub_pos.1 (pos_of_mul_pos_right this b0.le)
  obtain ⟨n, n0, rfl⟩ : ∃ n, 0 < n ∧ N = -n := ⟨-N, neg_pos.2 N0, (neg_neg N).symm⟩
  obtain ⟨t, ht⟩ : ∃ t, t * n = a := ⟨_, div_mul_cancel₀ _ n0.ne'⟩
  have t0 : 0 < t := pos_of_mul_pos_left (by rw [ht]; exact a0) n0.le
  have tX : 1 - b + m * F + t ≤ 0 := by
    have : n * (1 - b + m * F + t) ≤ 0 := by linear_combination X4 + ht
    exact nonpos_of_mul_nonpos_right this n0
  have tY : I * (1 + t) - b + m ≤ 0 := by
    have : n * (I * (1 + t) - b + m) ≤ 0 := by linear_combination Y4 + I * ht
    exact nonpos_of_mul_nonpos_right this n0
  -- the face `016` is visible at the view of the quadrilateral
  have q0 : 0 ≤ H * (1 + t) - s0 * b + m := by
    have h1 : (i * b - d) * ((H + m - b * s0) * n + H * a) = (d * m - b * (f - 1)) * (a - (H + m - b * s0)) := by
      linear_combination -(H + m - b * s0) * hN + a * b * e2
    have h2 : 0 ≤ (H + m - b * s0) * n + H * a := by
      refine nonneg_of_mul_nonneg_right (h1 ▸ mul_nonneg (sub_nonneg.2 hX) (by linarith)) (sub_pos.2 di)
    refine nonneg_of_mul_nonneg_right (a := n) ?_ n0
    have e : n * (H * (1 + t) - s0 * b + m) = (H + m - b * s0) * n + H * a := by linear_combination H * ht
    rw [e]; exact h2
  -- the small step at the view of the quadrilateral
  obtain ⟨δ, δ0, δF, δI⟩ : ∃ δ : ℝ, 0 < δ ∧ F * δ < 1 ∧ (0 < I → δ < I) := by
    have F0 : 0 < |F| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg F) one_pos
    have h1 : 0 < 1 / (|F| + 1) := div_pos one_pos F0
    have h2 : ∀ δ, 0 < δ → δ ≤ 1 / (|F| + 1) → F * δ < 1 := fun δ δ0 h => by
      rw [le_div_iff₀ F0] at h
      linarith [mul_le_mul_of_nonneg_right (le_abs_self F) δ0.le]
    by_cases h : 0 < I
    · have m0' : 0 < min (1 / (|F| + 1)) (I / 2) := lt_min h1 (half_pos h)
      exact ⟨_, m0', h2 _ m0' (min_le_left _ _), fun _ => (min_le_right _ _).trans_lt (half_lt_self h)⟩
    · exact ⟨_, h1, h2 _ h1 le_rfl, fun h' => absurd h' h⟩
  -- the step at the view next to the vertex
  obtain ⟨ζ, zs, z1, z2⟩ : ∃ ζ, ζ < s0 ∧ 0 < (J + k - 1) + c * ζ ∧ 0 < (k - 1 + a * J - J * m) + (c + J * b) * ζ := by
    have p1 : 0 < (J + k - 1) + c * s0 := by
      have e : (J + k - 1) + c * s0 = J * (1 - H) := by linear_combination e1
      rw [e]; exact mul_pos J0 (sub_pos.2 H1)
    have p2 : 0 < (k - 1 + a * J - J * m) + (c + J * b) * s0 := by
      have e : (k - 1 + a * J - J * m) + (c + J * b) * s0 = J * (a - (H + m - b * s0)) := by linear_combination e1
      rw [e]; exact mul_pos J0 (sub_pos.2 Sa)
    obtain ⟨ε, q1, q2, q3⟩ := ((small _ (-c) p1).and ((small _ (-(c + J * b)) p2).and (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioi (0 : ℝ) from self_mem_nhdsWithin))).exists
    exact ⟨s0 - ε, sub_lt_self _ q3, by linarith, by linarith⟩
  have z1' : 0 < s0 - ζ := sub_pos.2 zs
  have z2' : 0 < 1 - ζ := by linarith
  set v0 : Fin 3 → ℝ := ![J, c, k - 1] with hv0
  set dv : Fin 3 → ℝ := ![0, 1, -ζ] with hdv
  set w0 : Fin 3 → ℝ := ![1 + t, -b, m] with hw0
  set dw : Fin 3 → ℝ := ![-1, 0, δ] with hdw
  have pv : ∀ j : Fin 5, 0 < fv b m R s1 u G F H s0 (-n) v I v0 (![1, 2, 3, 9, 5] j) ∨
      0 ≤ fv b m R s1 u G F H s0 (-n) v I v0 (![1, 2, 3, 9, 5] j) ∧ 0 < fv b m R s1 u G F H s0 (-n) v I dv (![1, 2, 3, 9, 5] j) := by
    intro j; fin_cases j
    · refine .inl ?_
      change 0 < J + u * c + G * (k - 1)
      linarith
    · refine .inl ?_
      change 0 < -(m / b) * c - (k - 1)
      have : m / b * c < 1 - k := by rw [div_mul_eq_mul_div, div_lt_iff₀ b0]; linarith
      linarith
    · refine .inl ?_
      change 0 < -(k - 1)
      linarith
    · refine .inr ⟨le_of_eq ?_, ?_⟩
      · change 0 = I * J + c + (k - 1); linear_combination -hI
      · change 0 < I * 0 + 1 + -ζ; linarith
    · refine .inr ⟨le_of_eq ?_, ?_⟩
      · change 0 = H * J + s0 * c + (k - 1); linear_combination -e1
      · change 0 < H * 0 + s0 * 1 + -ζ; linarith
  have nv : ∀ j : Fin 5, fv b m R s1 u G F H s0 (-n) v I v0 (![6, 7, 8, 8, 6] j) < 0 ∨
      fv b m R s1 u G F H s0 (-n) v I v0 (![6, 7, 8, 8, 6] j) ≤ 0 ∧ fv b m R s1 u G F H s0 (-n) v I dv (![6, 7, 8, 8, 6] j) < 0 := by
    have q : -n * J + v * c + (k - 1) < 0 := by linarith
    have q' : -J - c / b < 0 := by linarith [div_pos c0 b0]
    have q'' : -J < 0 := neg_neg_of_pos J0
    intro j; fin_cases j <;> refine .inl ?_
    exacts [q, q', q'', q'', q]
  have pw : ∀ j : Fin 4, 0 < fv b m R s1 u G F H s0 (-n) v I w0 (![0, 1, 6, 5] j) ∨
      0 ≤ fv b m R s1 u G F H s0 (-n) v I w0 (![0, 1, 6, 5] j) ∧ 0 < fv b m R s1 u G F H s0 (-n) v I dw (![0, 1, 6, 5] j) := by
    intro j; fin_cases j
    · refine .inl ?_
      change 0 < R * (1 + t) + s1 * -b + m
      linarith [mul_pos R0 t0]
    · refine .inl ?_
      change 0 < 1 + t + u * -b + G * m
      have : 1 + t + u * -b + G * m = a + t := by linear_combination -hu
      linarith
    · refine .inr ⟨le_of_eq ?_, ?_⟩
      · change 0 = -n * (1 + t) + v * -b + m; linear_combination ht + hv
      · change 0 < -n * -1 + v * 0 + δ; linarith
    · rcases q0.lt_or_eq with h | h
      · refine .inl ?_
        change 0 < H * (1 + t) + s0 * -b + m
        linarith
      refine .inr ⟨le_of_eq ?_, ?_⟩
      · change 0 = H * (1 + t) + s0 * -b + m
        linarith
      change 0 < H * -1 + s0 * 0 + δ
      have : H ≤ 0 := by
        by_contra hH
        push Not at hH
        have := mul_pos hH t0
        linarith
      linarith
  have nw : ∀ j : Fin 4, fv b m R s1 u G F H s0 (-n) v I w0 (![4, 2, 7, 9] j) < 0 ∨
      fv b m R s1 u G F H s0 (-n) v I w0 (![4, 2, 7, 9] j) ≤ 0 ∧ fv b m R s1 u G F H s0 (-n) v I dw (![4, 2, 7, 9] j) < 0 := by
    intro j; fin_cases j
    · refine .inr ⟨?_, ?_⟩
      · change 1 + t + -b + F * m ≤ 0; linarith
      · change -1 + 0 + F * δ < 0; linarith
    · refine .inr ⟨le_of_eq ?_, ?_⟩
      · change -(m / b) * -b - m = 0; field_simp; ring
      · change -(m / b) * 0 - δ < 0; linarith
    · refine .inl ?_
      change -(1 + t) - -b / b < 0
      rw [neg_div, div_self bn]; linarith
    · rcases tY.lt_or_eq with h | h
      · exact .inl h
      refine .inr ⟨h.le, ?_⟩
      change I * -1 + 0 + δ < 0
      have I0 : 0 < I := by
        by_contra hI'
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hI') t0.le
        linarith
      linarith [δI I0]
  have h1 : (1 : ℝ) * Tn a b m i d f J c k (l := 1) ![0, 5, 2, 6] 1 w0 < 0 := by
    change 1 * turnOf a b m i d f J c k 5 2 6 (1 + t) (-b) m < 0
    have e : 1 * turnOf a b m i d f J c k 5 2 6 (1 + t) (-b) m = -(b * (a + t)) / a := by
      rw [T526 an]; ring
    exact e ▸ div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos b0 (add_pos a0 t0))) a0
  have hv' : ∀ j : Fin 4, 0 < (1 : ℝ) * Tn a b m i d f J c k (l := 1) ![0, 5, 2, 6] j v0 ∨
      0 ≤ 1 * Tn a b m i d f J c k (l := 1) ![0, 5, 2, 6] j v0 ∧ 0 ≤ 1 * Tn a b m i d f J c k (l := 1) ![0, 5, 2, 6] j dv := by
    have D : 0 < (c * (a - 1 - m) - b * (J + k - 1)) / a := div_pos (sub_pos.2 delta) a0
    intro j; fin_cases j
    · refine .inl ?_
      change 0 < 1 * turnOf a b m i d f J c k 0 5 2 J c (k - 1)
      exact lt_of_lt_of_eq D (by rw [T052 an]; ring)
    · refine .inl ?_
      change 0 < 1 * turnOf a b m i d f J c k 5 2 6 J c (k - 1)
      exact lt_of_lt_of_eq D (by rw [T526 an]; ring)
    · refine .inr ⟨le_of_eq ?_, ?_⟩
      · change 0 = 1 * turnOf a b m i d f J c k 2 6 0 J c (k - 1)
        rw [T260 an]; ring
      · change 0 ≤ 1 * turnOf a b m i d f J c k 2 6 0 0 1 (-ζ)
        exact le_of_le_of_eq (div_pos z2 a0).le (by rw [T260 an]; ring)
    · refine .inr ⟨le_of_eq ?_, ?_⟩
      · change 0 = 1 * turnOf a b m i d f J c k 6 0 5 J c (k - 1)
        rw [T605]; ring
      · change 0 ≤ 1 * turnOf a b m i d f J c k 6 0 5 0 1 (-ζ)
        exact le_of_le_of_eq z1.le (by rw [T605]; ring)
  refine two (k' := 2) (l := 1) W faces ![1, 2, 3, 4, 6] ![0, 5, 2, 6] (by decide) (by decide) ![1, 2, 3, 9, 5] ![6, 7, 8, 8, 6] ![0, 1, 6, 5] ![4, 2, 7, 9]
    (by decide) (by decide) v0 dv w0 dw pv nv pw nw 1 1 2 ?_ ?_ hv' 1 h1
  · change 0 < 1 * turnOf a b m i d f J c k 3 4 6 J c (k - 1)
    rw [T346, one_mul]; exact J0
  · intro j; fin_cases j
    · change 0 ≤ 1 * turnOf a b m i d f J c k 1 2 3 (1 + t) (-b) m
      have e : 1 * turnOf a b m i d f J c k 1 2 3 (1 + t) (-b) m = (b * f - d * m) * t / a := by
        rw [T123 an]; ring
      exact e ▸ div_nonneg (mul_nonneg L0.le t0.le) a0.le
    · change 0 ≤ 1 * turnOf a b m i d f J c k 2 3 4 (1 + t) (-b) m
      have e : 1 * turnOf a b m i d f J c k 2 3 4 (1 + t) (-b) m = m * t / a := by
        rw [T234 an]; ring
      exact e ▸ div_nonneg (mul_nonneg m0.le t0.le) a0.le
    · change 0 ≤ 1 * turnOf a b m i d f J c k 3 4 6 (1 + t) (-b) m
      rw [T346, one_mul]; linarith
    · change 0 ≤ 1 * turnOf a b m i d f J c k 4 6 1 (1 + t) (-b) m
      rw [T461, one_mul]
      have e : (i * b - d) * ((n + a) * (1 + d - f) - i * n * (b - m)) = (d * m - b * (f - 1)) * (i * (a + b - m) - (1 + d - f)) := by
        linear_combination (i * (b - m) - (1 + d - f)) * hN
      have p : 0 ≤ i * (a + b - m) - (1 + d - f) := by
        have e' : b * (i * (a + b - m) - (1 + d - f)) = (i * b - d) * (a + b - m + n) := by linear_combination hN
        refine nonneg_of_mul_nonneg_right (a := b) ?_ b0
        rw [e']; exact mul_nonneg (sub_pos.2 di).le (by linarith)
      have q : 0 ≤ (n + a) * (1 + d - f) - i * n * (b - m) :=
        nonneg_of_mul_nonneg_right (e ▸ mul_nonneg (sub_nonneg.2 hX) p) (sub_pos.2 di)
      refine nonneg_of_mul_nonneg_right (a := n) ?_ n0
      have e2' : n * ((1 + d - f) * (1 + t) + i * (-b + m)) = (n + a) * (1 + d - f) - i * n * (b - m) := by
        linear_combination (1 + d - f) * ht
      rw [e2']; exact q
    · change 0 ≤ 1 * turnOf a b m i d f J c k 6 1 2 (1 + t) (-b) m
      refine le_of_eq ?_
      have e : (a * d + b * f - d * m - b) * (1 + t) + (f - i * m - 1 + i * a) * -b - (i * b - d) * m = 0 := by
        linear_combination t * hN + (i * b - d) * ht
      rw [T612 an, e, zero_div, mul_zero]

end MinimalityExtra
