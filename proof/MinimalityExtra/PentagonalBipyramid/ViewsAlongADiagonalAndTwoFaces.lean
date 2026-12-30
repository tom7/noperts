module

public import MinimalityExtra.PentagonalBipyramid.TwoOutlines

/-!
# A bipyramid over a pentagon: views next to a diagonal of the pentagon and along two faces

Proof of `BipyramidWithViewsAlongARingDiagonalAndTwoFacesAtAnApexIsLocallyRupert`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

/-- The inequalities of the statement hold for the shape `J = 5/8`, `c = 1/2`, `k = 1/4`, `i = 3/8`, `d = 7/4`, `f = 2`, `a = 43/2`, `b = 22`, `m = 16`. -/
example : ∃ R H s0 s1 G N u v F I : ℝ,
    (s1 * (1/2 * (1 - 3/8) + 7/4 * (1 - 5/8)) = (1 - 5/8) * (2) - (1 - 3/8) * (1/4) ∧ R * (1 - 5/8) = 1/2 * s1 + 1/4 ∧
      5/8 * H + 1/2 * s0 + 1/4 = 1 ∧ 3/8 * H - 7/4 * s0 + 2 = 1 ∧ G * (22 * (2) - 7/4 * 16) = 22 * (1 - 3/8) - 7/4 * (43/2 - 1) ∧
      u * 22 = 16 * G + 1 - 43/2 ∧ N * (3/8 * 22 - 7/4) = 22 * (1 - 2) + 7/4 * (16 - 43/2) ∧ v * 22 = N + 16 - 43/2 ∧
      F * (1/4) = 1 - 5/8 - 1/2 ∧ I * (5/8) = 1 - 1/2 - 1/4) ∧
    (u < 0 ∧ 0 ≤ s1 ∧ (22 : ℝ) * s1 < R + (16 : ℝ) ∧ (22 : ℝ) * s0 ≤ H + (16 : ℝ) ∧ H * u < s0 ∧ (7/4 : ℝ) * (1 + (16 : ℝ)) < (22 : ℝ) * ((2 : ℝ) + (3/8 : ℝ) - 1) ∧ (1 + (7/4 : ℝ) - (3/8 : ℝ)) * (16 : ℝ) < (2 : ℝ) * ((22 : ℝ) - 1) ∧ 1 + (16 : ℝ) < (22 : ℝ) ∧ 1 + (7/4 : ℝ) - (2 : ℝ) < (3/8 : ℝ) * ((22 : ℝ) - (16 : ℝ)) ∧ v < u * N ∧ u * I < 1 ∧ (5/8 : ℝ) + (1/4 : ℝ) - 1 + (1/2 : ℝ) * u ≤ 0 ∧ G ≤ 1 ∧ ((43/2 : ℝ) - (16 : ℝ)) * ((5/8 : ℝ) + (1/2 : ℝ) * u) ≤ (1 - (1/4 : ℝ)) * ((43/2 : ℝ) - (16 : ℝ) * G)) := by
  refine ⟨46/31, 26/41, 29/41, 19/31, -177/128, -253/52, -31/16, -49/104, -1/2, 2/5, ?_⟩
  norm_num

open RingAndQuadrilateral OutlinePairsOfABipyramid SweepThroughAFace in
open Minimality.TricappedViews (off) in
theorem bipyramidWithViewsAlongARingDiagonalAndTwoFacesAtAnApexIsLocallyRupert : BipyramidWithViewsAlongARingDiagonalAndTwoFacesAtAnApexIsLocallyRupert := by
  intro x a b m i d f J c k R H s0 s1 G N u v F I Lt u0 s10 bs1 S0 Hu qbp bpe peq eqb vN uI qap G1 cqa A
  obtain ⟨U, V, W⟩ := Lt.ring
  obtain ⟨a0', a1', a2', a3', a4', b0', b1', b2', b3', b4', hm, hA, hB, c0, d0, iJ, J1⟩ := W
  obtain ⟨-, -, -, -, -, -, -, -, es, hR, e1, e2, hG, hu, hN, hv, hF, hI⟩ := id Lt
  have W : StoppedWall.Ring x U V a b m i d f J c k := ⟨a0', a1', a2', a3', a4', b0', b1', b2', b3', b4', hm, hA, hB, c0, d0, iJ, J1⟩
  obtain ⟨a0, b0, m0, k0, i0, di, L0, D0⟩ := W.pos
  have J0 : 0 < J := i0.trans iJ
  have U0 := f0 W es hR
  have U1 := f1 W hG hu
  have U2 := f2 W
  have U3 := f3 W
  have U4 := f4 W hF
  have V0 := g0 W e1 e2
  have V1 := g1 W hN hv
  have V2 := g2 W
  have V3 := g3 W
  have V4 := g4 W hI
  -- what convexity says
  have F1 : F < 1 := by
    have := below W U4 (off W.a4 6 5 (by decide) (by decide))
    simp [cp, ce, cg] at this
    linarith
  have I1 : I < 1 := by
    have := below W V4 (off W.b4 5 6 (by decide) (by decide))
    simp [cp, ce, cg] at this
    linarith
  have R1 : 1 < R := by
    have := below W U0 (off W.a0 6 5 (by decide) (by decide))
    simp [cp, ce, cg] at this
    linarith
  have BA : J + u * c + G * k < 1 := by
    have := below W U1 (off W.a1 0 5 (by decide) (by decide))
    simp [cp, ce, cg] at this
    linarith
  have Fm : F * m ≤ m := by simpa using mul_le_mul_of_nonneg_right F1.le m0.le
  -- the view of `0 5 2 6` next to `x 2 - x 3`
  obtain ⟨t, ⟨⟨⟨⟨⟨⟨g1, g4⟩, y4⟩, q0⟩, q1⟩, q2⟩, q3⟩, t0⟩ :=
    ((((((((near (g := fun t => a + G * t) (by fun_prop) (by simpa using a0)).and
      (nearNeg (g := fun t => 1 - b + F * (m + t)) (by fun_prop) (by simp; linarith))).and
      (nearNeg (g := fun t => I - b + (m + t)) (by fun_prop) (by simp; linarith))).and
      (nearNeg (g := fun t => f * (1 - b) + (1 + d - i) * (m + t)) (by fun_prop) (by simp; linarith))).and
      (nearNeg (g := fun t => 1 - b + (m + t)) (by fun_prop) (by simp; linarith))).and
      (nearNeg (g := fun t => 1 + d - f + i * (-b + (m + t))) (by fun_prop) (by simp; linarith))).and
      (nearNeg (g := fun t => d * (1 + (m + t)) - (f + i - 1) * b) (by fun_prop) (by simp; linarith))).and
      (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioi (0 : ℝ) from self_mem_nhdsWithin)).exists
  replace t0 : 0 < t := t0
  obtain ⟨ε, ⟨⟨⟨⟨⟨⟨⟨⟨h0, h4⟩, k4⟩, w0'⟩, w1'⟩, r0⟩, r1⟩, r23⟩, ε0⟩⟩ :=
    (((((((((near (g := fun ε => R * (1 + ε) - s1 * b + (m + t)) (by fun_prop) (by simp; linarith)).and
      (nearNeg (g := fun ε => 1 + ε - b + F * (m + t)) (by fun_prop) (by simpa using g4))).and
      (nearNeg (g := fun ε => I * (1 + ε) - b + (m + t)) (by fun_prop) (by simpa using y4))).and
      (near (g := fun ε => H * (1 + ε) - s0 * b + (m + t)) (by fun_prop) (by simp; linarith))).and
      (near (g := fun ε => a + t + N * ε) (by fun_prop) (by simp; linarith))).and
      (nearNeg (g := fun ε => f * (1 + ε - b) + (1 + d - i) * (m + t)) (by fun_prop) (by simpa using q0))).and
      (nearNeg (g := fun ε => 1 + ε - b + (m + t)) (by fun_prop) (by simpa using q1))).and
      ((nearNeg (g := fun ε => (1 + d - f) * (1 + ε) + i * (-b + (m + t))) (by fun_prop) (by simpa using q2)).and
      (nearNeg (g := fun ε => d * (1 + ε + (m + t)) - (f + i - 1) * b) (by fun_prop) (by simpa using q3)))).and
      (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioi (0 : ℝ) from self_mem_nhdsWithin)).exists
  replace ε0 : 0 < ε := ε0
  obtain ⟨r2, r3⟩ := r23
  have p0 : 0 < ⟪U 0, view x (1 + ε) (-b) (m + t)⟫ := form_pos U0 (by linarith)
  have p1 : 0 < ⟪U 1, view x (1 + ε) (-b) (m + t)⟫ := form_pos U1 (by
    have : 1 * (1 + ε) + u * -b + G * (m + t) = a + G * t + ε := by linear_combination -hu
    linarith)
  have p2 : ⟪U 2, view x (1 + ε) (-b) (m + t)⟫ < 0 := form_neg U2 (by
    have : 0 * (1 + ε) + -(m / b) * -b + -1 * (m + t) = -t := by field_simp; ring
    linarith)
  have p4 : ⟪U 4, view x (1 + ε) (-b) (m + t)⟫ < 0 := form_neg U4 (by linarith)
  have n0 : 0 < ⟪V 0, view x (1 + ε) (-b) (m + t)⟫ := form_pos V0 (by linarith)
  have n1 : 0 < ⟪V 1, view x (1 + ε) (-b) (m + t)⟫ := form_pos V1 (by
    have : N * (1 + ε) + v * -b + 1 * (m + t) = a + t + N * ε := by linear_combination -hv
    linarith)
  have n2 : ⟪V 2, view x (1 + ε) (-b) (m + t)⟫ < 0 := form_neg V2 (by
    have : -1 * (1 + ε) + -(1 / b) * -b + 0 * (m + t) = -ε := by field_simp; ring
    linarith)
  have n4 : ⟪V 4, view x (1 + ε) (-b) (m + t)⟫ < 0 := form_neg V4 (by linarith)
  have inj : Function.Injective ![(0 : Fin 7), 5, 2, 6] := by decide
  have inj' : Function.Injective ![(1 : Fin 7), 5, 4, 6] := by decide
  have O : HasOutline x (view x (1 + ε) (-b) (m + t)) ![0, 5, 2, 6] := by
    refine ⟨fun h => by rw [h, inner_zero_right] at p0; exact lt_irrefl _ p0, fun j => ?_⟩
    fin_cases j
    · exact side W.a0 W.a4 p0 p4
    · exact side W.a1 W.a2 p1 p2
    · exact side W.b1 W.b2 n1 n2
    · exact side W.b0 W.b4 n0 n4
  have an := a0.ne'
  have vneg : ∀ᶠ e in 𝓝[>] (0 : ℝ), turns a b m i d f J c k ![0, 5, 2, 6] 1 (1 + ε) (-b) (m + t) < 0 := by
    refine .of_forall fun _ => ?_
    have e : turns a b m i d f J c k ![0, 5, 2, 6] 1 (1 + ε) (-b) (m + t) = -(b * (a + t + ε)) / a := by
      simp [turns, turnOf, cp, ce, cg]; field_simp; ring
    rw [e]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos b0 (by linarith))) a0
  have vall : ∀ j, turns a b m i d f J c k ![0, 5, 2, 6] j (1 + ε) (-b) (m + t) < 0 := by
    intro j
    have h1 : 0 < -1 * turns a b m i d f J c k ![0, 5, 2, 6] 1 (1 + ε) (-b) (m + t) := by
      obtain ⟨-, h⟩ := vneg.exists
      linarith
    linarith [turns_sign W inj O 1 h1 j]
  have wneg : ∀ j, turns a b m i d f J c k ![0, 5, 2, 6] j (-u) 1 0 ≤ 0 := by
    intro j
    fin_cases j
    · have e : turns a b m i d f J c k ![0, 5, 2, 6] 0 (-u) 1 0 = m * (J + u * c + G * k - 1) / a := by
        simp [turns, turnOf, cp, ce, cg]; field_simp; linear_combination k * hu
      exact le_of_eq_of_le e (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos m0.le (by linarith)) a0.le)
    · have e : turns a b m i d f J c k ![0, 5, 2, 6] 1 (-u) 1 0 = m * (G - 1) / a := by
        simp [turns, turnOf, cp, ce, cg]; field_simp; linear_combination a * hu
      exact le_of_eq_of_le e (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos m0.le (by linarith)) a0.le)
    · have e : turns a b m i d f J c k ![0, 5, 2, 6] 2 (-u) 1 0 = ((a - m) * (J + c * u) - (1 - k) * (a - m * G)) / a := by
        simp [turns, turnOf, cp, ce, cg]; field_simp; linear_combination (1 - k) * hu
      exact le_of_eq_of_le e (div_nonpos_of_nonpos_of_nonneg (by linarith) a0.le)
    · have e : turns a b m i d f J c k ![0, 5, 2, 6] 3 (-u) 1 0 = J + k - 1 + c * u := by
        simp [turns, turnOf, cp, ce, cg]; ring
      exact le_of_eq_of_le e qap
  -- the turns of `1 5 4 6` next to `x 2 - x 3`
  have vq : ∀ j, turns a b m i d f J c k ![1, 5, 4, 6] j (1 + ε) (-b) (m + t) < 0 := by
    intro j
    fin_cases j
    · have e : turns a b m i d f J c k ![1, 5, 4, 6] 0 (1 + ε) (-b) (m + t) = f * (1 + ε - b) + (1 + d - i) * (m + t) := by
        simp [turns, turnOf, cp, ce, cg]; ring
      exact lt_of_eq_of_lt e r0
    · have e : turns a b m i d f J c k ![1, 5, 4, 6] 1 (1 + ε) (-b) (m + t) = 1 + ε - b + (m + t) := by
        simp [turns, turnOf, cp, ce, cg]; ring
      exact lt_of_eq_of_lt e r1
    · have e : turns a b m i d f J c k ![1, 5, 4, 6] 2 (1 + ε) (-b) (m + t) = (1 + d - f) * (1 + ε) + i * (-b + (m + t)) := by
        simp [turns, turnOf, cp, ce, cg]; ring
      exact lt_of_eq_of_lt e r2
    · have e : turns a b m i d f J c k ![1, 5, 4, 6] 3 (1 + ε) (-b) (m + t) = d * (1 + ε + (m + t)) - (f + i - 1) * b := by
        simp [turns, turnOf, cp, ce, cg]; ring
      exact lt_of_eq_of_lt e r3
  -- views with the outline `1 5 4 6` next to `e - u p`
  have Ru : 0 < R * -u + s1 := by
    have := mul_pos (one_pos.trans R1) (neg_pos.2 u0)
    linarith
  have uI' : 0 < I * -u + 1 := by linarith
  have lim : ∀ᶠ τ in 𝓝[>] (0 : ℝ), HasOutline x (view x (-u + τ * -(G + 1)) (1 + τ * 0) (0 + τ * 1)) ![1, 5, 4, 6] ∧
      ∀ j, turns a b m i d f J c k ![1, 5, 4, 6] j (1 + ε) (-b) (m + t) *
        turns a b m i d f J c k ![1, 5, 4, 6] j (-u + τ * -(G + 1)) (1 + τ * 0) (0 + τ * 1) ≤ 0 := by
    filter_upwards [near (g := fun τ => R * (-u + τ * -(G + 1)) + s1 + τ) (by fun_prop) (by simpa using Ru),
      near (g := fun τ => (-u + τ * -(G + 1)) + 1 + F * τ) (by fun_prop) (by simp; linarith),
      near (g := fun τ => I * (-u + τ * -(G + 1)) + 1 + τ) (by fun_prop) (by simpa using uI'),
      near (g := fun τ => H * (-u + τ * -(G + 1)) + s0 + τ) (by fun_prop) (by simp; linarith),
      nearNeg (g := fun τ => N * (-u + τ * -(G + 1)) + v + τ) (by fun_prop) (by simp; linarith),
      near (g := fun τ => -u + τ * -(G + 1)) (by fun_prop) (by simpa using u0),
      (show ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Set.Ioi (0 : ℝ) from self_mem_nhdsWithin)] with τ x0 x4 y4 y0 y1 xp (τ0 : 0 < τ)
    have s0' : 0 < ⟪U 0, view x (-u + τ * -(G + 1)) (1 + τ * 0) (0 + τ * 1)⟫ := form_pos U0 (by linarith)
    have s1' : ⟪U 1, view x (-u + τ * -(G + 1)) (1 + τ * 0) (0 + τ * 1)⟫ < 0 := form_neg U1 (by
      have : 1 * (-u + τ * -(G + 1)) + u * (1 + τ * 0) + G * (0 + τ * 1) = -τ := by ring
      linarith)
    have s4' : 0 < ⟪U 4, view x (-u + τ * -(G + 1)) (1 + τ * 0) (0 + τ * 1)⟫ := form_pos U4 (by linarith)
    have s3' : ⟪U 3, view x (-u + τ * -(G + 1)) (1 + τ * 0) (0 + τ * 1)⟫ < 0 := form_neg U3 (by linarith)
    have t4 : 0 < ⟪V 4, view x (-u + τ * -(G + 1)) (1 + τ * 0) (0 + τ * 1)⟫ := form_pos V4 (by linarith)
    have t3 : ⟪V 3, view x (-u + τ * -(G + 1)) (1 + τ * 0) (0 + τ * 1)⟫ < 0 := form_neg V3 (by linarith)
    have t0' : 0 < ⟪V 0, view x (-u + τ * -(G + 1)) (1 + τ * 0) (0 + τ * 1)⟫ := form_pos V0 (by linarith)
    have t1 : ⟪V 1, view x (-u + τ * -(G + 1)) (1 + τ * 0) (0 + τ * 1)⟫ < 0 := form_neg V1 (by linarith)
    have O' : HasOutline x (view x (-u + τ * -(G + 1)) (1 + τ * 0) (0 + τ * 1)) ![1, 5, 4, 6] := by
      refine ⟨fun h => by rw [h, inner_zero_right] at s0'; exact lt_irrefl _ s0', fun j => ?_⟩
      fin_cases j
      · exact side W.a0 W.a1 s0' s1'
      · exact side W.a4 W.a3 s4' s3'
      · exact side W.b4 W.b3 t4 t3
      · exact side W.b0 W.b1 t0' t1
    refine ⟨O', fun j => ?_⟩
    have h1 : 0 < 1 * turns a b m i d f J c k ![1, 5, 4, 6] 1 (-u + τ * -(G + 1)) (1 + τ * 0) (0 + τ * 1) := by
      have e : turns a b m i d f J c k ![1, 5, 4, 6] 1 (-u + τ * -(G + 1)) (1 + τ * 0) (0 + τ * 1) = (-u + τ * -(G + 1)) + 1 + τ := by
        simp [turns, turnOf, cp, ce, cg]; ring
      rw [e]; linarith
    have := turns_sign W inj' O' 1 h1 j
    exact mul_nonpos_of_nonpos_of_nonneg (vq j).le (by linarith)
  have w0 : view x (-u) 1 0 ≠ 0 := view_ne U4 (show 1 * -u + 1 * 1 + F * 0 ≠ 0 by
    have : 0 < 1 * -u + 1 * 1 + F * 0 := by linarith
    exact this.ne')
  exact pair W inj inj' O w0 (fun j => mul_nonneg_of_nonpos_of_nonpos (vall j).le (wneg j)) lim A

end MinimalityExtra
