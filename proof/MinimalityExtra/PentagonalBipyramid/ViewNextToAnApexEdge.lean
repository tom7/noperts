module

public import MinimalityExtra.PentagonalBipyramid.TwoOutlines
public import MinimalityExtra.PentagonalBipyramid.Statements4

/-!
# A bipyramid over a pentagon: a view next to the apex edge `35`

Proof of `BipyramidWithViewNextToApexEdgeLocally`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

open PairsOfRows RingAndQuadrilateral SweepThroughAFace in
theorem bipyramidWithViewNextToApexEdgeLocally : BipyramidWithViewNextToApexEdgeLocally := by
  intro x a b m i d f J c k R H s0 s1 G N u v F I Lt N0 ma Rs Hs cs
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
  have mbfd : m / b < f / d := by
    rw [div_lt_div_iff₀ b0 d0]; linarith
  have mbp : 0 < m / b := div_pos m0 b0
  -- the step at the view of the quadrilateral
  obtain ⟨z, z0, zN, zR⟩ : ∃ z, 0 < z ∧ (a = m → N < z) ∧ (b * s1 = R → z < R) := by
    rcases ma.lt_or_eq with h | h
    · exact ⟨R / 2, half_pos R0, fun e => absurd e h.ne', fun _ => half_lt_self R0⟩
    rcases Rs.lt_or_eq with h' | h'
    · exact ⟨N + 1, by linarith, fun _ => lt_add_one N, fun e => absurd e h'.ne'⟩
    have NR : N < R := by
      have vb : v * b = N := by linear_combination hv + h
      have s1b : s1 = R / b := by rw [eq_div_iff bn, mul_comm, h']
      have eR : R * (J + c / b) = R - k := by
        have : R * (J + c / b) = R * J + c * s1 := by rw [s1b]; ring
        rw [this]; linear_combination -hR
      have h1 : N * (J + c / b) < 1 - k := by
        have : N * (c / b) = v * c := by rw [← vb]; field_simp
        linarith
      have h2 : N * (R - k) < R * (1 - k) := by
        have := mul_lt_mul_of_pos_left h1 R0
        have e : N * (R - k) = R * (N * (J + c / b)) := by rw [← eR]; ring
        linarith
      by_contra hn
      push Not at hn
      have Rk : 0 < R - k := by
        rw [← eR]; exact mul_pos R0 (add_pos J0 (div_pos c0 b0))
      have := mul_le_mul_of_nonneg_right hn Rk.le
      have := mul_le_mul_of_nonneg_left (show 1 - k ≤ R - k by linarith) R0.le
      linarith
    exact ⟨(N + R) / 2, by linarith, fun _ => by linarith, fun _ => by linarith⟩
  set v0 : Fin 3 → ℝ := ![1, 0, 0] with hv0
  set w0 : Fin 3 → ℝ := ![1, -b, 0] with hw0
  set dw : Fin 3 → ℝ := ![-1, 0, z] with hdw
  have pw : ∀ j : Fin 4, 0 < fv b m R s1 u G F H s0 N v I w0 (![1, 2, 7, 6] j) ∨
      0 ≤ fv b m R s1 u G F H s0 N v I w0 (![1, 2, 7, 6] j) ∧ 0 < fv b m R s1 u G F H s0 N v I dw (![1, 2, 7, 6] j) := by
    intro j; fin_cases j
    · refine .inl ?_
      change 0 < 1 + u * -b + G * 0
      have e : 1 + u * -b + G * 0 = a - m * G := by linear_combination -hu
      have := mul_lt_mul_of_pos_left G1 m0
      linarith
    · refine .inl ?_
      change 0 < -(m / b) * -b - 0
      have e : -(m / b) * -b - 0 = m := by field_simp; ring
      rw [e]; exact m0
    · refine .inr ⟨le_of_eq ?_, ?_⟩
      · change 0 = -1 - -b / b
        rw [neg_div, div_self bn]; ring
      · change 0 < - -1 - 0 / b
        simp
    · have e : N * 1 + v * -b + 0 = a - m := by linear_combination -hv
      rcases ma.lt_or_eq with h | h
      · refine .inl ?_
        change 0 < N * 1 + v * -b + 0
        linarith
      refine .inr ⟨le_of_eq ?_, ?_⟩
      · change 0 = N * 1 + v * -b + 0
        linarith
      · change 0 < N * -1 + v * 0 + z
        linarith [zN h.symm]
  have nw : ∀ j : Fin 4, fv b m R s1 u G F H s0 N v I w0 (![0, 3, 8, 5] j) < 0 ∨
      fv b m R s1 u G F H s0 N v I w0 (![0, 3, 8, 5] j) ≤ 0 ∧ fv b m R s1 u G F H s0 N v I dw (![0, 3, 8, 5] j) < 0 := by
    intro j; fin_cases j
    · rcases Rs.lt_or_eq with h | h
      · refine .inl ?_
        change R * 1 + s1 * -b + 0 < 0
        linarith
      refine .inr ⟨le_of_eq ?_, ?_⟩
      · change R * 1 + s1 * -b + 0 = 0
        linear_combination h
      · change R * -1 + s1 * 0 + z < 0
        linarith [zR h.symm]
    · refine .inr ⟨le_of_eq ?_, ?_⟩
      · change -(0 : ℝ) = 0
        exact neg_zero
      · change -z < 0
        linarith
    · refine .inl ?_
      change -(1 : ℝ) < 0
      exact neg_one_lt_zero
    · refine .inl ?_
      change H * 1 + s0 * -b + 0 < 0
      linarith
  have h1 : (1 : ℝ) * Tn a b m i d f J c k (l := 1) ![1, 5, 3, 6] 2 w0 < 0 := by
    change 1 * turnOf a b m i d f J c k 3 6 1 1 (-b) 0 < 0
    rw [T361]; linarith
  have turns' : ∀ τ : ℝ, τ < f / d → ∀ j : Fin 4, 0 < (1 : ℝ) * Tn a b m i d f J c k (l := 1) ![1, 5, 3, 6] j v0 ∨
      0 ≤ 1 * Tn a b m i d f J c k (l := 1) ![1, 5, 3, 6] j v0 ∧ 0 ≤ 1 * Tn a b m i d f J c k (l := 1) ![1, 5, 3, 6] j ![0, 1, -τ] := by
    intro τ τf j
    have τd : 0 < f - τ * d := sub_pos.2 ((lt_div_iff₀ d0).1 τf)
    fin_cases j
    · refine .inr ⟨le_of_eq ?_, ?_⟩
      · change 0 = 1 * turnOf a b m i d f J c k 1 5 3 1 0 0
        rw [T153]; ring
      · change 0 ≤ 1 * turnOf a b m i d f J c k 1 5 3 0 1 (-τ)
        rw [T153]; linarith
    · refine .inr ⟨le_of_eq ?_, ?_⟩
      · change 0 = 1 * turnOf a b m i d f J c k 5 3 6 1 0 0
        rw [T536]; ring
      · change 0 ≤ 1 * turnOf a b m i d f J c k 5 3 6 0 1 (-τ)
        rw [T536, one_mul]; exact zero_le_one
    · refine .inl ?_
      change 0 < 1 * turnOf a b m i d f J c k 3 6 1 1 0 0
      rw [T361]; linarith
    · refine .inl ?_
      change 0 < 1 * turnOf a b m i d f J c k 6 1 5 1 0 0
      rw [T615]; linarith
  by_cases side : 0 < I ∨ I = 0 ∧ m < b
  · -- the outline `2 3 4 6`
    obtain ⟨τ, τm, τf, τ1⟩ : ∃ τ, m / b < τ ∧ τ < f / d ∧ (I = 0 → τ < 1) := by
      rcases side with h | ⟨-, h⟩
      · obtain ⟨τ, h1, h2⟩ := exists_between mbfd
        exact ⟨τ, h1, h2, fun e => absurd e h.ne'⟩
      · obtain ⟨τ, h1, h2⟩ := exists_between (lt_min mbfd ((div_lt_one b0).2 h))
        exact ⟨τ, h1, h2.trans_le (min_le_left _ _), fun _ => h2.trans_le (min_le_right _ _)⟩
    have τ0 : 0 < τ := mbp.trans τm
    refine two (k' := 1) (l := 1) W faces ![2, 3, 4, 6] ![1, 5, 3, 6] (by decide) (by decide) ![2, 3, 9, 6] ![7, 8, 8, 7] ![1, 2, 7, 6] ![0, 3, 8, 5]
      (by decide) (by decide) v0 ![0, 1, -τ] w0 dw ?_ ?_ pw nw 1 1 0 ?_ ?_ (turns' τ τf) 2 h1
    · intro j; fin_cases j
      · refine .inr ⟨le_of_eq ?_, ?_⟩
        · change 0 = -(m / b) * 0 - 0; ring
        · change 0 < -(m / b) * 1 - -τ; linarith
      · refine .inr ⟨le_of_eq ?_, ?_⟩
        · change (0 : ℝ) = -0; ring
        · change 0 < - -τ; linarith
      · rcases side with h | ⟨h, -⟩
        · refine .inl ?_
          change 0 < I * 1 + 0 + 0; linarith
        refine .inr ⟨le_of_eq ?_, ?_⟩
        · change 0 = I * 1 + 0 + 0; linarith
        · change 0 < I * 0 + 1 + -τ; linarith [τ1 h]
      · refine .inl ?_
        change 0 < N * 1 + v * 0 + 0; linarith
    · intro j; fin_cases j <;> refine .inl ?_
      · change -(1 : ℝ) - 0 / b < 0; simp
      · change -(1 : ℝ) < 0; exact neg_one_lt_zero
      · change -(1 : ℝ) < 0; exact neg_one_lt_zero
      · change -(1 : ℝ) - 0 / b < 0; simp
    · change 0 < 1 * turnOf a b m i d f J c k 2 3 4 1 0 0
      rw [T234 an, one_mul]; exact div_pos (by linarith) a0
    · intro j; fin_cases j
      · change 0 ≤ 1 * turnOf a b m i d f J c k 2 3 4 1 (-b) 0
        rw [T234 an, one_mul]; exact div_nonneg (by linarith) a0.le
      · change 0 ≤ 1 * turnOf a b m i d f J c k 3 4 6 1 (-b) 0
        rw [T346, one_mul]; exact zero_le_one
      · change 0 ≤ 1 * turnOf a b m i d f J c k 4 6 2 1 (-b) 0
        rw [T462 an, one_mul]; exact div_nonneg (by linarith) a0.le
      · change 0 ≤ 1 * turnOf a b m i d f J c k 6 2 3 1 (-b) 0
        refine le_of_eq ?_
        rw [T623 an]; ring
  · -- the outline `0 4 3 2 6`
    have I0 : I ≤ 0 := not_lt.1 fun h => side (.inl h)
    have Ib : I = 0 → b ≤ m := fun e => not_lt.1 fun h => side (.inr ⟨e, h⟩)
    have Hc : 0 < H ∨ H = 0 ∧ I < 0 ∧ m < b * s0 := by
      rcases cs with h | h | h
      · exact absurd (.inl h) side
      · exact absurd (.inr h) side
      · exact h
    obtain ⟨τ, τm, τf, τs⟩ : ∃ τ, m / b < τ ∧ τ < f / d ∧ (H = 0 → τ < s0) := by
      rcases Hc with h | ⟨-, -, h⟩
      · obtain ⟨τ, h1, h2⟩ := exists_between mbfd
        exact ⟨τ, h1, h2, fun e => absurd e h.ne'⟩
      · have h' : m / b < s0 := by rwa [div_lt_iff₀ b0, mul_comm]
        obtain ⟨τ, h1, h2⟩ := exists_between (lt_min mbfd h')
        exact ⟨τ, h1, h2.trans_le (min_le_left _ _), fun _ => h2.trans_le (min_le_right _ _)⟩
    have τ0 : 0 < τ := mbp.trans τm
    refine two (k' := 2) (l := 1) W faces ![0, 4, 3, 2, 6] ![1, 5, 3, 6] (by decide) (by decide) ![4, 3, 2, 6, 5] ![9, 8, 7, 7, 9] ![1, 2, 7, 6] ![0, 3, 8, 5]
      (by decide) (by decide) v0 ![0, 1, -τ] w0 dw ?_ ?_ pw nw (-1) 1 2 ?_ ?_ (turns' τ τf) 2 h1
    · intro j; fin_cases j
      · refine .inl ?_
        change 0 < 1 + 0 + F * 0; simp
      · refine .inr ⟨le_of_eq ?_, ?_⟩
        · change (0 : ℝ) = -0; ring
        · change 0 < - -τ; linarith
      · refine .inr ⟨le_of_eq ?_, ?_⟩
        · change 0 = -(m / b) * 0 - 0; ring
        · change 0 < -(m / b) * 1 - -τ; linarith
      · refine .inl ?_
        change 0 < N * 1 + v * 0 + 0; linarith
      · rcases Hc with h | ⟨h, -, -⟩
        · refine .inl ?_
          change 0 < H * 1 + s0 * 0 + 0; linarith
        refine .inr ⟨le_of_eq ?_, ?_⟩
        · change 0 = H * 1 + s0 * 0 + 0; linarith
        · change 0 < H * 0 + s0 * 1 + -τ; linarith [τs h]
    · have q : I * 1 + 0 + 0 < 0 ∨ I * 1 + 0 + 0 ≤ 0 ∧ I * 0 + 1 + -τ < 0 := by
        rcases I0.lt_or_eq with h | h
        · exact .inl (by linarith)
        have : 1 ≤ m / b := (one_le_div b0).2 (Ib h)
        exact .inr ⟨by linarith, by linarith⟩
      intro j; fin_cases j
      · exact q
      · refine .inl ?_
        change -(1 : ℝ) < 0; exact neg_one_lt_zero
      · refine .inl ?_
        change -(1 : ℝ) - 0 / b < 0; simp
      · refine .inl ?_
        change -(1 : ℝ) - 0 / b < 0; simp
      · exact q
    · change 0 < -1 * turnOf a b m i d f J c k 3 2 6 1 0 0
      have e : -1 * turnOf a b m i d f J c k 3 2 6 1 0 0 = b / a := by
        rw [T326 an]; ring
      rw [e]; exact div_pos b0 a0
    · intro j; fin_cases j
      · change 0 ≤ -1 * turnOf a b m i d f J c k 0 4 3 1 (-b) 0
        rw [T043]; linarith
      · change 0 ≤ -1 * turnOf a b m i d f J c k 4 3 2 1 (-b) 0
        have e : -1 * turnOf a b m i d f J c k 4 3 2 1 (-b) 0 = m / a := by
          rw [T432 an]; ring
        rw [e]; exact div_nonneg m0.le a0.le
      · change 0 ≤ -1 * turnOf a b m i d f J c k 3 2 6 1 (-b) 0
        refine le_of_eq ?_
        rw [T326 an]; ring
      · change 0 ≤ -1 * turnOf a b m i d f J c k 2 6 0 1 (-b) 0
        have e : -1 * turnOf a b m i d f J c k 2 6 0 1 (-b) 0 = (a - m) * (c + b * J) / a := by
          rw [T260 an]; ring
        rw [e]; exact div_nonneg (mul_nonneg (sub_nonneg.2 ma) (add_nonneg c0.le (mul_nonneg b0.le J0.le))) a0.le
      · change 0 ≤ -1 * turnOf a b m i d f J c k 6 0 4 1 (-b) 0
        have e : -1 * turnOf a b m i d f J c k 6 0 4 1 (-b) 0 = J * (b - I) := by
          rw [T604]; linear_combination hI
        rw [e]; exact mul_nonneg J0.le (by linarith)

end MinimalityExtra
