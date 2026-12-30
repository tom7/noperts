module

public import MinimalityExtra.PentagonalBipyramid.TwoOutlines

/-!
# A bipyramid over a pentagon: views next to an apex edge and a diagonal of the pentagon

Proof of `BipyramidWithViewsAlongAnApexEdgeAndARingDiagonalIsLocallyRupert`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

/-- The inequalities of the statement hold for the shape `J = 5/8`, `c = 1`, `k = 1/8`, `i = 1/2`, `d = 2`, `f = 7/4`, `a = 19`, `b = 11`, `m = 7`. -/
example : ∃ R H s0 s1 G N u v F I : ℝ,
    (s1 * (1 * (1 - 1/2) + 2 * (1 - 5/8)) = (1 - 5/8) * (7/4) - (1 - 1/2) * (1/8) ∧ R * (1 - 5/8) = 1 * s1 + 1/8 ∧
      5/8 * H + 1 * s0 + 1/8 = 1 ∧ 1/2 * H - 2 * s0 + 7/4 = 1 ∧ G * (11 * (7/4) - 2 * 7) = 11 * (1 - 1/2) - 2 * (19 - 1) ∧
      u * 11 = 7 * G + 1 - 19 ∧ N * (1/2 * 11 - 2) = 11 * (1 - 7/4) + 2 * (7 - 19) ∧ v * 11 = N + 7 - 19 ∧
      F * (1/8) = 1 - 5/8 - 1 ∧ I * (5/8) = 1 - 1 - 1/8) ∧
    (u < 0 ∧ v < 0 ∧ 0 < s1 ∧ 0 < s0 ∧ (7/4 : ℝ) ≤ (1/2 : ℝ) * (7 : ℝ) ∧ 0 ≤ ((5/8 : ℝ) - (1/2 : ℝ)) * ((19 : ℝ) * (7/4 : ℝ) - (7 : ℝ)) + ((7/4 : ℝ) - (1/8 : ℝ)) * ((1/2 : ℝ) * (19 : ℝ) - 1) ∧ (7 : ℝ) * (1 : ℝ) < (11 : ℝ) * (1 - (1/8 : ℝ)) ∧ G < (5/8 : ℝ) + u * (1 : ℝ) + G * (1/8 : ℝ) ∧ 0 < (2 : ℝ) * ((5/8 : ℝ) + (1/8 : ℝ) - 1) + ((7/4 : ℝ) + (1/2 : ℝ) - 1) * (1 : ℝ) ∧ (1 + (2 : ℝ) - (1/2 : ℝ)) * (1 - (1/8 : ℝ)) < (7/4 : ℝ) * ((5/8 : ℝ) + (1 : ℝ)) ∧ (1/2 : ℝ) * I < 1 + (2 : ℝ) - (7/4 : ℝ)) := by
  refine ⟨8/5, 4/7, 29/56, 19/40, -122/21, -129/14, -16/3, -27/14, -5, -1/5, ?_⟩
  norm_num

open RingAndQuadrilateral OutlinePairsOfABipyramid SweepThroughAFace in
open Minimality.TricappedViews (off) in
theorem bipyramidWithViewsAlongAnApexEdgeAndARingDiagonalIsLocallyRupert : BipyramidWithViewsAlongAnApexEdgeAndARingDiagonalIsLocallyRupert := by
  intro x a b m i d f J c k R H s0 s1 G N u v F I Lt u0 vn s10 s00 fim abc bk bcp qbp bpe eqb A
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
  have A0 : 0 < R * J + s1 * c + (k - 1) := by
    have := below W U0 (off W.a0 6 0 (by decide) (by decide))
    simp [cp, ce, cg] at this
    linarith
  have A4 : 0 < J + c + F * (k - 1) := by
    have := below W U4 (off W.a4 6 0 (by decide) (by decide))
    simp [cp, ce, cg] at this
    linarith
  have B1 : N * J + v * c + (k - 1) < 0 := by
    have := below W V1 (off W.b1 0 6 (by decide) (by decide))
    simp [cp, ce, cg] at this
    linarith
  have k1 : 0 < 1 - k := pos_of_mul_pos_right ((mul_pos m0 c0).trans bk) b0.le
  have mcb : m / b * c < 1 - k := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ b0]; linarith
  have Jck : 0 < J + c + k - 1 := by
    have := mul_pos (sub_pos.2 F1) k0
    linarith
  have fk : k < f := by
    have i1 : 0 < 1 - i := sub_pos.2 (iJ.trans J1)
    have j0 : 0 < 1 - J := sub_pos.2 J1
    have h : 0 < (1 - J) * f - (1 - i) * k := es ▸ mul_pos s10 (add_pos (mul_pos c0 i1) (mul_pos d0 j0))
    have := mul_le_mul_of_nonneg_right (show 1 - J ≤ 1 - i by linarith) k0.le
    have : (1 - J) * k < (1 - J) * f := by linarith
    exact lt_of_mul_lt_mul_left this j0.le
  have eab : i * k ≤ J * f := mul_le_mul iJ.le fk.le k0.le J0.le
  -- the view of the pentagon next to `x 0 - x 6`
  obtain ⟨ε, ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h4⟩, g1⟩, q3⟩, q0⟩, q1⟩, q2⟩, ε0⟩ :=
    (((((((((near (g := fun ε => R * J + s1 * c + (k - 1 - ε)) (by fun_prop) (by simpa using A0)).and
      (near (g := fun ε => J + u * c + G * (k - 1 - ε)) (by fun_prop) (by simp; linarith))).and
      (near (g := fun ε => J + c + F * (k - 1 - ε)) (by fun_prop) (by simpa using A4))).and
      (nearNeg (g := fun ε => N * J + v * c + (k - 1 - ε)) (by fun_prop) (by simpa using B1))).and
      (near (g := fun ε => d * (J + k - 1 - ε) + (f + i - 1) * c) (by fun_prop) (by simpa using qbp))).and
      (near (g := fun ε => f * (J + c) + (1 + d - i) * (k - 1 - ε)) (by fun_prop) (by simp; linarith))).and
      (near (g := fun ε => J + c + k - 1 - ε) (by fun_prop) (by simpa using Jck))).and
      (near (g := fun ε => J * (1 + d - f - i * I) - i * ε) (by fun_prop) (by simp; exact mul_pos J0 (by linarith)))).and
      (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioi (0 : ℝ) from self_mem_nhdsWithin)).exists
  replace ε0 : 0 < ε := ε0
  have p0 : 0 < ⟪U 0, view x J c (k - 1 - ε)⟫ := form_pos U0 (by linarith)
  have p1 : 0 < ⟪U 1, view x J c (k - 1 - ε)⟫ := form_pos U1 (by linarith)
  have p2 : 0 < ⟪U 2, view x J c (k - 1 - ε)⟫ := form_pos U2 (by
    have : 0 * J + -(m / b) * c + -1 * (k - 1 - ε) = 1 - k - m / b * c + ε := by ring
    linarith)
  have p3 : 0 < ⟪U 3, view x J c (k - 1 - ε)⟫ := form_pos U3 (by linarith)
  have p4 : 0 < ⟪U 4, view x J c (k - 1 - ε)⟫ := form_pos U4 (by linarith)
  have n0 : ⟪V 0, view x J c (k - 1 - ε)⟫ < 0 := form_neg V0 (by
    have : H * J + s0 * c + 1 * (k - 1 - ε) = -ε := by linear_combination e1
    linarith)
  have n1 : ⟪V 1, view x J c (k - 1 - ε)⟫ < 0 := form_neg V1 (by linarith)
  have n2 : ⟪V 2, view x J c (k - 1 - ε)⟫ < 0 := form_neg V2 (by
    have : -1 * J + -(1 / b) * c + 0 * (k - 1 - ε) = -(J + c / b) := by ring
    have := add_pos J0 (div_pos c0 b0)
    linarith)
  have n3 : ⟪V 3, view x J c (k - 1 - ε)⟫ < 0 := form_neg V3 (by linarith)
  have n4 : ⟪V 4, view x J c (k - 1 - ε)⟫ < 0 := form_neg V4 (by
    have : I * J + 1 * c + 1 * (k - 1 - ε) = -ε := by linear_combination hI
    linarith)
  have inj : Function.Injective ![(0 : Fin 7), 1, 2, 3, 4] := by decide
  have inj' : Function.Injective ![(1 : Fin 7), 5, 4, 6] := by decide
  have O : HasOutline x (view x J c (k - 1 - ε)) ![0, 1, 2, 3, 4] := by
    refine ⟨fun h => by rw [h, inner_zero_right] at p0; exact lt_irrefl _ p0, fun j => ?_⟩
    fin_cases j
    · exact side W.a0 W.b0 p0 n0
    · exact side W.a1 W.b1 p1 n1
    · exact side W.a2 W.b2 p2 n2
    · exact side W.a3 W.b3 p3 n3
    · exact side W.a4 W.b4 p4 n4
  -- the turns of the pentagon
  have vpos : ∀ j, 0 < turns a b m i d f J c k ![0, 1, 2, 3, 4] j J c (k - 1 - ε) := by
    intro j
    have h1 : 0 < 1 * turns a b m i d f J c k ![0, 1, 2, 3, 4] 2 J c (k - 1 - ε) := by
      have e : turns a b m i d f J c k ![0, 1, 2, 3, 4] 2 J c (k - 1 - ε) = m / a * J + (1 - k + ε) / a := by
        simp [turns, turnOf, cp, ce, cg]; ring
      rw [e, one_mul]
      exact add_pos (mul_pos (div_pos m0 a0) J0) (div_pos (by linarith) a0)
    have := turns_sign W inj O 2 h1 j
    linarith
  have wpos : ∀ j, 0 ≤ turns a b m i d f J c k ![0, 1, 2, 3, 4] j 0 (-1) 0 := by
    intro j
    have an := a0.ne'
    fin_cases j
    · have e : turns a b m i d f J c k ![0, 1, 2, 3, 4] 0 0 (-1) 0 = ((J - i) * (a * f - m) + (f - k) * (i * a - 1)) / a := by
        simp [turns, turnOf, cp, ce, cg]; field_simp; ring
      exact le_of_le_of_eq (div_nonneg abc a0.le) e.symm
    · have e : turns a b m i d f J c k ![0, 1, 2, 3, 4] 1 0 (-1) 0 = (i * m - f) / a := by
        simp [turns, turnOf, cp, ce, cg]; field_simp; ring
      exact le_of_le_of_eq (div_nonneg (sub_nonneg.2 fim) a0.le) e.symm
    · have e : turns a b m i d f J c k ![0, 1, 2, 3, 4] 2 0 (-1) 0 = 0 := by simp [turns, turnOf, cp, ce, cg]
      exact le_of_eq e.symm
    · have e : turns a b m i d f J c k ![0, 1, 2, 3, 4] 3 0 (-1) 0 = 0 := by simp [turns, turnOf, cp, ce, cg]
      exact le_of_eq e.symm
    · have e : turns a b m i d f J c k ![0, 1, 2, 3, 4] 4 0 (-1) 0 = J * f - i * k := by
        simp [turns, turnOf, cp, ce, cg]; ring
      exact le_of_le_of_eq (sub_nonneg.2 eab) e.symm
  -- the turns of `1 5 4 6` next to `x 0 - x 6`
  have vq : ∀ j, 0 < turns a b m i d f J c k ![1, 5, 4, 6] j J c (k - 1 - ε) := by
    intro j
    fin_cases j
    · have e : turns a b m i d f J c k ![1, 5, 4, 6] 0 J c (k - 1 - ε) = f * (J + c) + (1 + d - i) * (k - 1 - ε) := by
        simp [turns, turnOf, cp, ce, cg]; ring
      exact lt_of_lt_of_eq q0 e.symm
    · have e : turns a b m i d f J c k ![1, 5, 4, 6] 1 J c (k - 1 - ε) = J + c + k - 1 - ε := by
        simp [turns, turnOf, cp, ce, cg]; ring
      exact lt_of_lt_of_eq q1 e.symm
    · have e : turns a b m i d f J c k ![1, 5, 4, 6] 2 J c (k - 1 - ε) = J * (1 + d - f - i * I) - i * ε := by
        have h : c = 1 - k - I * J := by linear_combination hI
        simp [turns, turnOf, cp, ce, cg]; rw [h]; ring
      exact lt_of_lt_of_eq q2 e.symm
    · have e : turns a b m i d f J c k ![1, 5, 4, 6] 3 J c (k - 1 - ε) = d * (J + k - 1 - ε) + (f + i - 1) * c := by
        simp [turns, turnOf, cp, ce, cg]; ring
      exact lt_of_lt_of_eq q3 e.symm
  -- views with the outline `1 5 4 6` next to `-e`
  have lim : ∀ᶠ τ in 𝓝[>] (0 : ℝ), HasOutline x (view x (0 + τ * -1) (-1 + τ * 0) (0 + τ * -1)) ![1, 5, 4, 6] ∧
      ∀ j, turns a b m i d f J c k ![1, 5, 4, 6] j J c (k - 1 - ε) *
        turns a b m i d f J c k ![1, 5, 4, 6] j (0 + τ * -1) (-1 + τ * 0) (0 + τ * -1) ≤ 0 := by
    filter_upwards [near (g := fun τ => R * τ + s1 + τ) (by fun_prop) (by simpa using s10),
      nearNeg (g := fun τ => τ + u + G * τ) (by fun_prop) (by simpa using u0),
      near (g := fun τ => τ + 1 + F * τ) (by fun_prop) (by simp),
      near (g := fun τ => I * τ + 1 + τ) (by fun_prop) (by simp),
      near (g := fun τ => H * τ + s0 + τ) (by fun_prop) (by simpa using s00),
      nearNeg (g := fun τ => N * τ + v + τ) (by fun_prop) (by simpa using vn),
      (show ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Set.Ioi (0 : ℝ) from self_mem_nhdsWithin)] with τ x0 x1 x4 y4 y0 y1 (τ0 : 0 < τ)
    have s0' : 0 < ⟪U 0, view x τ 1 τ⟫ := form_pos U0 (by linarith)
    have s1' : ⟪U 1, view x τ 1 τ⟫ < 0 := form_neg U1 (by linarith)
    have s4' : 0 < ⟪U 4, view x τ 1 τ⟫ := form_pos U4 (by linarith)
    have s3' : ⟪U 3, view x τ 1 τ⟫ < 0 := form_neg U3 (by linarith)
    have t4 : 0 < ⟪V 4, view x τ 1 τ⟫ := form_pos V4 (by linarith)
    have t3 : ⟪V 3, view x τ 1 τ⟫ < 0 := form_neg V3 (by linarith)
    have t0 : 0 < ⟪V 0, view x τ 1 τ⟫ := form_pos V0 (by linarith)
    have t1 : ⟪V 1, view x τ 1 τ⟫ < 0 := form_neg V1 (by linarith)
    have O' : HasOutline x (view x τ 1 τ) ![1, 5, 4, 6] := by
      refine ⟨fun h => by rw [h, inner_zero_right] at s0'; exact lt_irrefl _ s0', fun j => ?_⟩
      fin_cases j
      · exact side W.a0 W.a1 s0' s1'
      · exact side W.a4 W.a3 s4' s3'
      · exact side W.b4 W.b3 t4 t3
      · exact side W.b0 W.b1 t0 t1
    have e : (0 + τ * -1) = -τ ∧ (-1 + τ * 0) = (-1 : ℝ) := ⟨by ring, by ring⟩
    rw [e.1, e.2]
    refine ⟨by rw [view_opp]; exact outline_neg O', fun j => ?_⟩
    have h1 : 0 < 1 * turns a b m i d f J c k ![1, 5, 4, 6] 1 τ 1 τ := by
      have e : turns a b m i d f J c k ![1, 5, 4, 6] 1 τ 1 τ = 1 + 2 * τ := by
        simp [turns, turnOf, cp, ce, cg]; ring
      rw [e]; linarith
    have := turns_sign W inj' O' 1 h1 j
    rw [turns_neg]
    exact mul_nonpos_of_nonneg_of_nonpos (vq j).le (by linarith)
  have w0 : view x 0 (-1) 0 ≠ 0 := view_ne U4 (show 1 * 0 + 1 * (-1) + F * 0 ≠ 0 by norm_num)
  exact pair W inj inj' O w0 (fun j => mul_nonneg (vpos j).le (wpos j)) lim A

end MinimalityExtra
