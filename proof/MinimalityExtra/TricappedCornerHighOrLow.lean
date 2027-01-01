module

public import MinimalityExtra.TricappedLevelViewComparisons
public import MinimalityExtra.TricappedLevelViewInequalities
public import MinimalityExtra.TricappedLevelViews
public import MinimalityExtra.TricappedInequalities.Statements1
public import MinimalityExtra.TricappedInequalities.Statements2

@[expose] public section

/-!
# A tetrahedron with three caps: the corner `2` high or low in the view along the edge `03`

Let `l`, `m`, `w` be the vectors from the hub to `1`, `2`, `3`, let `n = l - u m - (1 - u) w` and `y = w - m`. The five letters are `Z = w·w`, `X = w·n`, `P = y·n`, `C = n·n`,
`Y = y·y`, each divided by `w·y > 0`.

* `letters`: for a solid that is not locally Rupert, the signs of `X` and `P`, the order of the caps `5` and `6`, and comparisons of heights.
* `views`: the inequalities of the two views with two level corners.
* `isLocallyRupert_of_corner_high_or_low`: the resulting statement in the numbers of the caps.
-/

open scoped RealInnerProductSpace
open Finset MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront Minimality.TricappedSweep
  Minimality.LevelCornerRows Minimality.NextToAHubEdge

namespace Minimality.LevelCornerViews

/-- The solid of `TricappedWithCapsInOtherOrderLocally`, with the numbers of the caps written in the letters. -/
def Solid7 (x : Fin 7 → ℝ³) (dl dm dw a bb c p q u : ℝ) : Prop :=
  (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) ∧
    IsCapWithNumbers x 1 2 3 5 dl (a * dl) (bb * dl) ∧ IsCapWithNumbers x 2 1 3 6 dm (dm / u) (c * dm) ∧
    IsCapWithNumbers x 3 1 2 4 dw (dw / p) (dw / q)

variable {x : Fin 7 → ℝ³} {dl dm dw a bb c p q u : ℝ}

theorem frame (h : Solid7 x dl dm dw a bb c p q u) :
    ∃ d b E F G, TricappedViews.Solid x ∧ Frame x d b E F G ∧ Caps d b dl dm dw a bb c p q u := by
  obtain ⟨hS, k1, k2, k3⟩ := h
  replace hS : TricappedViews.Solid x := hS
  obtain ⟨d, b, E, F, G, Fr⟩ := exists_frame hS
  obtain ⟨e1, e2, e3⟩ := numbers Fr.T k1
  obtain ⟨e4, e5, e6⟩ := numbers Fr.T.rot.swap k2
  obtain ⟨e7, e8, e9⟩ := numbers Fr.T.rot k3
  exact ⟨d, b, E, F, G, hS, Fr, e1.symm, e2.symm, e3.symm, e4.symm, e5.symm, e6.symm, e7.symm, e8.symm, e9.symm⟩

/-- `w·w > m·w > 0`. -/
theorem ordered (h : Solid7 x dl dm dw a bb c p q u) (R : Range dl dm dw a bb c p q u) (hN : ¬ IsLocallyRupert (univ.image x)) :
    0 < ⟪x 2 - x 0, x 3 - x 0⟫ ∧ ⟪x 2 - x 0, x 3 - x 0⟫ < ⟪x 3 - x 0, x 3 - x 0⟫ := by
  obtain ⟨hS, k1, k2, k3⟩ := h
  obtain ⟨dl0, dm0, -, -, -, a0⟩ := basic R
  have o := tricappedNopertOrderedProducts x _ _ _ _ _ _ _ _ _ hS k1 k2 k3 (by nlinarith [R.a1]) (by nlinarith [R.c1])
    (by
      rcases R.dw1.eq_or_lt with e | e
      · refine Or.inr ⟨e, ?_, R.dm1⟩
        rcases R.tie with t | t
        · nlinarith
        · exact absurd e t.ne
      · exact Or.inl e)
    (Or.inl (by nlinarith [R.b1])) hN
  exact ⟨o.1, o.2.1.trans o.2.2.1⟩

/-- **The facts in the five letters.** For a solid that is not locally Rupert: `X ≥ 0`, `P ≥ 0`, the cap `6` is not higher than the cap `5`,
and two comparisons of heights. Three more hold if `1 - u ≤ p` (the last one is `X ≤ P + (p - (1 - u)) (Z - 1)`), and one more if
`a (1 - c) < 1 - 1 / d₁` and `d₃ (1 - c) / d₁ < c (1 - 1 / d₁)`. -/
theorem letters (h : Solid7 x dl dm dw a bb c p q u) (R : Range dl dm dw a bb c p q u) (hN : ¬ IsLocallyRupert (univ.image x))
    {l m w n y : ℝ³} (hl : l = x 1 - x 0) (hm : m = x 2 - x 0) (hw : w = x 3 - x 0) (hn : n = l - u • m - (1 - u) • w) (hy : y = w - m)
    {Z X P C Y : ℝ} (hZ : Z = ⟪w, w⟫ / ⟪w, y⟫) (hX : X = ⟪w, n⟫ / ⟪w, y⟫) (hP : P = ⟪y, n⟫ / ⟪w, y⟫) (hC : C = ⟪n, n⟫ / ⟪w, y⟫)
    (hY : Y = ⟪y, y⟫ / ⟪w, y⟫) :
    0 < ⟪w, y⟫ ∧ 0 < Z ∧ 0 ≤ X ∧ 0 ≤ P ∧
    dm * (1 + dl * (a + bb - 1)) * (((1 - u) + c * u) * Z + X)
      ≤ dl * (u + dm * ((1 - u) + c * u)) * ((a + bb - 1) * Z - X - (a - u)) ∧
    0 ≤ -(bb + c - bb * c) * Z + ((bb + c - bb * c) * (dm / u) - c) * X + c * (dm / u) * C - (bb + c * u) * (dm / u) * P + (bb + c * u) ∧
    0 ≤ -(1 - c) * (a + bb - 1) * X + (1 - c) * C + ((1 - c) * (a - u) + ((1 - u) + c * u)) * P
      + ((1 - u) + c * u) * (a - u) * Y - ((1 - u) + c * u) * (a + bb - 1) ∧
    (1 - u ≤ p →
      0 ≤ C + (1 - a - p) * (X - u) + ((a - u) - u) * P - u * (a - u) * Y ∧
      0 ≤ (p + q - p * q) * (X + (a - u)) + q * C - (p + q * u - (a - u) * q) * P - (a - u) * (p + q * u) * Y ∧
      X ≤ P + (p - (1 - u)) * (Z - 1)) ∧
    (a * (1 - c) < 1 - 1 / dl → dw * (1 - c) * (1 / dl) < c * (1 - 1 / dl) →
      0 ≤ (1 / dl) * (1 - c) * (Z + X - u) + (1 - c) * (X + C - u * P) + ((1 - 1 / dl) - u * (1 - c)) * (1 + P - u * Y)) := by
  obtain ⟨dl0, dm0, p0, b0, c0', a0⟩ := basic R
  have q0 := R.q0
  have u0 := R.u0
  have dw0 := R.dw0
  obtain ⟨mw, mw'⟩ := ordered h R hN
  obtain ⟨d, b, E, F, G, hS, Fr, K⟩ := frame h
  have wy : ⟪w, y⟫ = ⟪w, w⟫ - ⟪m, w⟫ := by rw [hy, inner_sub_right, real_inner_comm w m]
  rw [← hm, ← hw] at mw mw'
  have W : 0 < ⟪w, y⟫ := by rw [wy]; linarith
  have Z0 : 0 < Z := by rw [hZ]; exact div_pos (mw.trans mw') W
  -- the interval of views in the base plane
  have O := interval (s := u) Fr.T.rot hS.injective hN (by rw [K.d2, K.b21, lt_div_iff₀ u0]; nlinarith [R.u1])
    (by rw [K.d2, K.b21, div_mul_cancel₀ _ u0.ne']) R.u1.le (by rw [K.d1, K.b12]; nlinarith [R.ua])
  have en : view x 3 1 2 (1 - u) u = n := by rw [view, hn, hl, hm, hw]; module
  have X0 : 0 ≤ X := by
    have := O.1
    rw [en, ← hw] at this
    rw [hX]; exact div_nonneg this W.le
  have P0 : 0 ≤ P := by
    have := O.2.2.1
    rw [en, show x 3 - x 2 = y by rw [hy, hw, hm]; abel] at this
    rw [hP]; exact div_nonneg this W.le
  -- denominators
  have FL0 : 0 < FL dl a bb := by
    have e : D d b 1 2 3 = FL dl a bb := by simp only [D, K.d1, K.b12, K.b13, FL]
    exact e ▸ Fr.T.ci.D0
  have FM0 : 0 < FM dm c u := by
    have e : D d b 2 1 3 = FM dm c u := by simp only [D, K.d2, K.b21, K.b23, FM]
    exact e ▸ Fr.T.cj.D0
  have FW0 : 0 < FW dw p q := by
    have e : D d b 3 1 2 = FW dw p q := by simp only [D, K.d3, K.b31, K.b32, FW]
    exact e ▸ Fr.T.ck.D0
  have eFL : FL dl a bb = 1 + dl * (a + bb - 1) := by rw [FL]; ring
  have eFM : u * FM dm c u = u + dm * ((1 - u) + c * u) := by rw [FM]; field_simp; ring
  -- the corners in the basis `w`, `n`, `y`
  have el : l = w + n - u • y := by rw [hn, hy]; module
  have em : m = w - y := by rw [hy]; module
  have vecw : ∀ v : Fin 3 → ℝ, vec x v = v 0 • (w + n - u • y) + v 1 • (w - y) + v 2 • w := fun v => by
    rw [vec, ← hl, ← hm, ← hw, ← el, ← em]
  have x3 : x 3 - x 0 = w := hw.symm
  have x31 : x 3 - x 1 = u • y - n := by
    rw [show x 3 - x 1 = w - l by rw [hw, hl]; abel, el]; module
  have x5 : x 5 - x 0 = (dl / FL dl a bb) • ((a + bb - 1) • w - n - (a - u) • y) := by
    rw [c5 Fr K, vecw]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  have x6 : x 6 - x 0 = (dm / u / FM dm c u) • (n + ((1 - u) + c * u) • w) := by
    rw [c6 Fr K, vecw]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have u' := u0.ne'
    match_scalars <;> field_simp <;> ring
  have x63 : x 6 - x 3 = (1 / FM dm c u) • ((dm / u) • n - w) := by
    rw [show x 6 - x 3 = (x 6 - x 0) - (x 3 - x 0) by abel, x6, x3]
    have u' := u0.ne'
    have F' := FM0.ne'
    match_scalars
    · field_simp
    · field_simp; rw [FM]; field_simp; ring
  have x4 : x 4 - x 0 = (dw / (p * q * FW dw p q)) • ((p + q - p * q) • w + q • n - (p + q * u) • y) := by
    rw [c4 Fr K, vecw]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have p' := p0.ne'
    have q' := q0.ne'
    have F' := FW0.ne'
    match_scalars <;> field_simp <;> ring
  have nw : ⟪n, w⟫ = ⟪w, n⟫ := real_inner_comm _ _
  have yw : ⟪y, w⟫ = ⟪w, y⟫ := real_inner_comm _ _
  have ny : ⟪n, y⟫ = ⟪y, n⟫ := real_inner_comm _ _
  have W' := W.ne'
  have gZ : ⟪w, w⟫ = Z * ⟪w, y⟫ := by rw [hZ]; field_simp
  have gX : ⟪w, n⟫ = X * ⟪w, y⟫ := by rw [hX]; field_simp
  have gP : ⟪y, n⟫ = P * ⟪w, y⟫ := by rw [hP]; field_simp
  have gC : ⟪n, n⟫ = C * ⟪w, y⟫ := by rw [hC]; field_simp
  have gY : ⟪y, y⟫ = Y * ⟪w, y⟫ := by rw [hY]; field_simp
  have pos : ∀ {k t : ℝ}, 0 < k → 0 ≤ k * ⟪w, y⟫ * t → 0 ≤ t := fun k0 h => nonneg_of_mul_nonneg_right h (mul_pos k0 W)
  refine ⟨W, Z0, X0, P0, ?_, ?_, ?_, fun hp => ⟨?_, ?_, ?_⟩, fun h1 h2 => ?_⟩
  · have S := LinearMotion.caps_order hS Fr hN (by rw [K.b12, K.d1]; nlinarith [R.a1]) (K.d3 ▸ R.dw1)
      (by
        rcases R.tie with t | t
        · exact Or.inr (by rw [K.b12, K.d1]; nlinarith)
        · exact Or.inl (K.d3 ▸ t))
    rw [x3, x5, x6] at S
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, gZ, gX] at S
    have S' : dm / u / FM dm c u * (((1 - u) + c * u) * Z + X) ≤ dl / FL dl a bb * ((a + bb - 1) * Z - X - (a - u)) := by
      refine le_of_mul_le_mul_right ?_ W
      linear_combination S
    have F1 := FL0.ne'
    have F2 := FM0.ne'
    have u' := u0.ne'
    have k := mul_le_mul_of_nonneg_left S' (mul_pos (mul_pos u0 FM0) FL0).le
    rw [← eFL, ← eFM]
    have e1 : u * FM dm c u * FL dl a bb * (dm / u / FM dm c u * (((1 - u) + c * u) * Z + X))
        = dm * FL dl a bb * (((1 - u) + c * u) * Z + X) := by field_simp
    have e2 : u * FM dm c u * FL dl a bb * (dl / FL dl a bb * ((a + bb - 1) * Z - X - (a - u)))
        = dl * (u * FM dm c u) * ((a + bb - 1) * Z - X - (a - u)) := by field_simp
    rw [e1, e2] at k
    exact k
  · have r := H13 hS Fr hN K R
    rw [x63, vecw] at r
    refine pos (one_div_pos.2 FM0) (r.trans_eq ?_)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_sub_left, inner_add_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, nw, ny, gZ, gX, gP, gC]
    ring
  · have r := H16 hS Fr hN K R
    rw [show x 0 - x 5 = -(x 5 - x 0) by abel, x5, vecw] at r
    refine pos (div_pos dl0 FL0) (r.trans_eq ?_)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_neg_left, inner_sub_left, inner_add_right,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, nw, yw, ny, gZ, gX, gP, gC, gY]
    ring
  · have r := H24 hS Fr hN K R hp
    rw [x31, vecw] at r
    refine pos one_pos (r.trans_eq ?_)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_sub_left, inner_add_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, nw, yw, ny, gX, gP, gC, gY]
    ring
  · have r := H46 hS Fr hN K R hp
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, x4, vecw] at r
    refine pos (div_pos dw0 (mul_pos (mul_pos p0 q0) FW0)) (r.trans_eq ?_)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_neg_left, inner_add_left, inner_sub_left, inner_add_right,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, nw, yw, ny, gZ, gX, gP, gC, gY]
    ring
  · have r := H25 hS Fr hN K R hp
    rw [← hm, em, vecw] at r
    have k : 0 ≤ P + (p - (1 - u)) * (Z - 1) - X := by
      refine pos one_pos (r.trans_eq ?_)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_sub_left, inner_add_right,
        inner_sub_right, real_inner_smul_right, yw, gZ, gX, gP, gY]
      ring
    linarith
  · have r := H19 hS Fr hN K R h1 h2
    rw [← hl, el, vecw] at r
    refine pos one_pos (r.trans_eq ?_)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, nw, yw, ny, gZ, gX, gP, gC, gY]
    ring

/-- **The two views with two level corners.** For a solid that is not locally Rupert: If `e alpha ≤ u (Z - 1 - c e)`, then the
inequalities of the first view hold. This is so for `Z ≥ 1 + b d`. For `Z ≤ 1 + c e` and `1 - u ≤ p` the inequalities of the second view hold. -/
theorem views (h : Solid7 x dl dm dw a bb c p q u) (R : Range dl dm dw a bb c p q u) (hN : ¬ IsLocallyRupert (univ.image x))
    {l m w n y : ℝ³} (hl : l = x 1 - x 0) (hm : m = x 2 - x 0) (hw : w = x 3 - x 0) (hn : n = l - u • m - (1 - u) • w) (hy : y = w - m)
    {Z X P C Y alpha N U Rr : ℝ} (hZ : Z = ⟪w, w⟫ / ⟪w, y⟫) (hX : X = ⟪w, n⟫ / ⟪w, y⟫) (hP : P = ⟪y, n⟫ / ⟪w, y⟫)
    (hC : C = ⟪n, n⟫ / ⟪w, y⟫) (hY : Y = ⟪y, y⟫ / ⟪w, y⟫) (halpha : alpha = X + (1 - u)) (hR : Rr = C + (1 - u) * P)
    (hNN : N = C + (1 - u) * P + (a - u) * (P + (1 - u) * Y)) (hU : U = P + (a - u) * Y) :
    (dm * alpha ≤ u * (Z - 1 - c * dm) →
      u * alpha < dm * Rr ∧ alpha * (bb - (1 - u)) < Rr ∧ alpha * X < Rr * (Z - 1 - dm * c) ∧ alpha * X < Rr * Z ∧
        alpha * (X - P) < Rr * (Z - 1)) ∧
    (1 + bb * dl ≤ Z → dm * alpha ≤ u * (Z - 1 - c * dm)) ∧
    (1 - u ≤ p → Z ≤ 1 + c * dm →
      alpha < bb ∧ (a + bb - 1) * alpha < N ∧ alpha * ((1 + bb * dl) * U - (alpha - (1 - a))) < (1 + bb * dl - Z) * N) := by
  obtain ⟨-, Z0, X0, P0, S, r13, r16, low, -⟩ := letters h R hN hl hm hw hn hy hZ hX hP hC hY
  obtain ⟨dl0, dm0, p0, b0, c0', a0⟩ := basic R
  subst halpha hR
  have al : 0 < X + (1 - u) := by linarith [R.u1]
  have ue : u ≤ dm := R.u1.le.trans R.dm1
  refine ⟨fun hJ => ?_, fun big => ?_, fun hp small => ?_⟩
  · exact TricappedLevelViewInequalities.first_view R.u0 R.u1 ue dl0 R.a1 b0 R.b1 c0' R.c1.le R.cb al P0 r13 S hJ
  · obtain ⟨d, b, E, F, G, -, Fr, K⟩ := frame h
    have FL0 : 0 < 1 + dl * (a + bb - 1) := by
      have e : D d b 1 2 3 = 1 + dl * (a + bb - 1) := by simp only [D, K.d1, K.b12, K.b13]; ring
      exact e ▸ Fr.T.ci.D0
    have hA : 0 < u + dm * ((1 - u) + c * u) := by
      have := mul_pos dm0 (show 0 < (1 - u) + c * u by have := mul_pos c0' R.u0; linarith [R.u1])
      linarith [R.u0]
    have key : 0 < (u + dm * ((1 - u) + c * u)) * ((X + (1 - u)) * dl - (bb * dl + 1 - Z)) :=
      mul_pos hA (by have := mul_pos al dl0; linarith)
    have : 0 < (1 + dl * (a + bb - 1)) * (u * (Z - 1 - c * dm) - dm * (X + (1 - u))) := by
      have e : (1 + dl * (a + bb - 1)) * (u * (Z - 1 - c * dm) - dm * (X + (1 - u)))
          - dl * (u + dm * ((1 - u) + c * u)) * ((a + bb - 1) * Z - X - (a - u))
          + dm * (1 + dl * (a + bb - 1)) * (((1 - u) + c * u) * Z + X)
          = (u + dm * ((1 - u) + c * u)) * ((X + (1 - u)) * dl - (bb * dl + 1 - Z)) := by ring
      linarith
    have := pos_of_mul_pos_right this FL0.le
    linarith
  · obtain ⟨r24, r46, -⟩ := low hp
    obtain ⟨ab', k1, k2⟩ := TricappedLevelViewInequalities.small_of_range R.u0 R.u1 R.ua.le R.a1 (hp.trans_lt R.pb) R.b1 R.dl1 R.dm1 c0'
      R.c1.le Z0 al S small
    obtain ⟨t1, t2, t3⟩ := TricappedLevelViewInequalities.rows_of_second_view r16 r24 r46 hNN hU rfl
    have ab : 1 < a + bb := by linarith [R.ua, R.pb]
    exact ⟨ab', TricappedLevelViewInequalities.second_view_of_le R.a1 ab R.b1 c0' R.c1.le R.q0 R.qc.le p0 R.pb R.dl1 al ab' t1 t2 t3 k1 k2⟩

/-! ### The statement in the numbers of the caps -/

/-- **The corner `2` high or low in the view along the edge `03`.** Let `hᵢ` be the product of `x 3 - x 0` with `x i - x 0`, the height of the
corner `i` above the hub. Let `b₁₂ ≤ d₁`, `b₁₃ < d₁`, `b₂₃ < d₂`, `d₃ ≤ 1`, not both `b₁₂ = d₁` and `d₃ = 1`, and `1 ≤ d₁`, `1 ≤ d₂`.
The solid is locally Rupert in each of these two cases:
* `b₂₁ (h₁ - h₂) ≤ h₃ - (1 + b₂₃) (h₃ - h₂)`,
* `h₃ ≤ (1 + b₂₃) (h₃ - h₂)` and `(b₂₁ - d₂) b₃₁ ≤ d₃ b₂₁`.

For a solid that is not locally Rupert, `(1 + b₁₃) (h₃ - h₂) ≤ h₃` implies the inequality of the first case.

Why: Suppose that it is not. Look along views in which `1` and `2` have the same height. In the first case the hub is lower than the cap
`6`, and `6` is lower than `1` and `2`. In the second case the cap `5` is higher than `1` and `2`. In both cases a small turn gives an outline
with only one highest part. -/
theorem isLocallyRupert_of_corner_high_or_low (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ)
    (hS : ∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m)
    (k1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃) (k2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃) (k3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂)
    (h12 : b₁₂ ≤ d₁) (h13 : b₁₃ < d₁) (h23 : b₂₃ < d₂) (h3 : d₃ ≤ 1) (tie : b₁₂ < d₁ ∨ d₃ < 1) (one : 1 ≤ d₁) (two : 1 ≤ d₂) :
    let h := fun i => ⟪x 3 - x 0, x i - x 0⟫
    b₂₁ * (h 1 - h 2) ≤ h 3 - (1 + b₂₃) * (h 3 - h 2) ∨ (1 + b₁₃) * (h 3 - h 2) ≤ h 3 ∨
      (h 3 ≤ (1 + b₂₃) * (h 3 - h 2) ∧ (b₂₁ - d₂) * b₃₁ ≤ d₃ * b₂₁) →
    IsLocallyRupert (univ.image x) := by
  intro height cases
  by_contra hN
  replace hS : TricappedViews.Solid x := hS
  obtain ⟨d, b, E, F, G, Fr⟩ := exists_frame hS
  obtain ⟨e1, e2, e3⟩ := numbers Fr.T k1
  obtain ⟨e4, e5, e6⟩ := numbers Fr.T.rot.swap k2
  obtain ⟨e7, e8, e9⟩ := numbers Fr.T.rot k3
  have d10 : 0 < d₁ := e1 ▸ Fr.T.ci.d0
  have d20 : 0 < d₂ := e4 ▸ Fr.T.cj.d0
  have d30 : 0 < d₃ := e7 ▸ Fr.T.ck.d0
  have b210 : 0 < b₂₁ := e5 ▸ Fr.T.cj.b0
  have b230 : 0 < b₂₃ := e6 ▸ Fr.T.cj.b1
  have b310 : 0 < b₃₁ := e8 ▸ Fr.T.ck.b0
  have b320 : 0 < b₃₂ := e9 ▸ Fr.T.ck.b1
  have b130 : 0 < b₁₃ := e3 ▸ Fr.T.ci.b1
  -- the three convex edges at the hub
  have ij : d₁ * d₂ < b₁₂ * b₂₁ := by rw [e1, e2, e4, e5]; exact Fr.T.ij
  have ik : d₁ * d₃ < b₁₃ * b₃₁ := by rw [e1, e3, e7, e8]; exact Fr.T.ik
  have jk : d₂ * d₃ < b₂₃ * b₃₂ := by rw [e4, e6, e7, e9]; exact Fr.T.jk
  -- what follows because the solid is not locally Rupert
  have g12 : b 1 2 ≤ d 1 := by rw [← e1, ← e2]; exact h12
  have g23 : b 2 3 ≤ d 2 := by rw [← e4, ← e6]; exact h23.le
  have g3 : d 3 ≤ 1 := e7 ▸ h3
  have g3' : d 3 < 1 ∨ b 1 2 < d 1 := by rw [← e1, ← e2, ← e7]; exact tie.symm
  have fold : d₂ < b₂₁ := by rw [e4, e5]; exact lt_of_fold Fr g12
  obtain ⟨cb, pm⟩ := ViewsAlongAHubFace.guard hS Fr hN g12 g23 g3 g3'
  rw [← e3, ← e6] at cb
  rw [← e4, ← e7, ← e8] at pm
  -- the letters
  obtain ⟨a, ha⟩ : ∃ a, a = b₁₂ / d₁ := ⟨_, rfl⟩
  obtain ⟨bb, hbb⟩ : ∃ bb, bb = b₁₃ / d₁ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = b₂₃ / d₂ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = d₂ / b₂₁ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = d₃ / b₃₁ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = d₃ / b₃₂ := ⟨_, rfl⟩
  have f1 : a * d₁ = b₁₂ := by rw [ha]; field_simp
  have f2 : bb * d₁ = b₁₃ := by rw [hbb]; field_simp
  have f3 : c * d₂ = b₂₃ := by rw [hc]; field_simp
  have f4 : u * b₂₁ = d₂ := by rw [hu]; field_simp
  have f5 : p * b₃₁ = d₃ := by rw [hp]; field_simp
  have f6 : q * b₃₂ = d₃ := by rw [hq]; field_simp
  have f7 : d₂ / u = b₂₁ := by rw [hu]; field_simp
  have f8 : d₃ / p = b₃₁ := by rw [hp]; field_simp
  have f9 : d₃ / q = b₃₂ := by rw [hq]; field_simp
  have u0 : 0 < u := hu ▸ div_pos d20 b210
  have p0 : 0 < p := hp ▸ div_pos d30 b310
  have q0 : 0 < q := hq ▸ div_pos d30 b320
  have u1 : u < 1 := by rw [hu]; exact (div_lt_one b210).2 fold
  have ua : u < a := by
    rw [hu, ha, div_lt_div_iff₀ b210 d10]; linarith
  have pb : p < bb := by
    rw [hp, hbb, div_lt_div_iff₀ b310 d10]; linarith
  have qc : q < c := by
    rw [hq, hc, div_lt_div_iff₀ b320 d20]; linarith
  have R : Range d₁ d₂ d₃ a bb c p q u := by
    refine ⟨one, two, d30, h3, u0, u1, ua, ?_, p0, pb, ?_, ?_, q0, qc, ?_, ?_, ?_⟩
    · rw [ha]; exact (div_le_one d10).2 h12
    · rw [hbb]; exact (div_lt_one d10).2 h13
    · refine lt_of_mul_lt_mul_left (a := b₃₁) ?_ b310.le
      have e : b₃₁ * (p * d₂) = d₂ * d₃ := by rw [← f5]; ring
      linarith
    · rw [hc]; exact (div_lt_one d20).2 h23
    · rw [f3, f2]; exact cb
    · rcases tie with t | t
      · exact Or.inl (by rw [ha]; exact (div_lt_one d10).2 t)
      · exact Or.inr t
  have H : Solid7 x d₁ d₂ d₃ a bb c p q u := ⟨hS, by rw [f1, f2]; exact k1, by rw [f7, f3]; exact k2, by rw [f8, f9]; exact k3⟩
  have c1' : IsCapWithNumbers x 1 2 3 5 d₁ (a * d₁) (bb * d₁) := by rw [f1, f2]; exact k1
  have c2' : IsCapWithNumbers x 2 1 3 6 d₂ (d₂ / u) (c * d₂) := by rw [f7, f3]; exact k2
  obtain ⟨l, hl⟩ : ∃ l, l = x 1 - x 0 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = x 2 - x 0 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = x 3 - x 0 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = l - u • m - (1 - u) • w := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = w - m := ⟨_, rfl⟩
  have e3h : height 3 = ⟪w, w⟫ := by simp only [height, hw]
  have eW : height 3 - height 2 = ⟪w, y⟫ := by simp only [height, hy, hm, hw, inner_sub_right]
  have e12 : height 1 - height 2 = ⟪w, l - m⟫ := by simp only [height, hl, hm, hw, inner_sub_right]
  obtain ⟨mw, mw'⟩ := ordered H R hN
  have W : 0 < ⟪w, y⟫ := by
    rw [hy, inner_sub_right, hw, hm, real_inner_comm (x 2 - x 0)]; linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ⟪w, w⟫ / ⟪w, y⟫ := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ⟪w, n⟫ / ⟪w, y⟫ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ⟪y, n⟫ / ⟪w, y⟫ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ⟪n, n⟫ / ⟪w, y⟫ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ⟪y, y⟫ / ⟪w, y⟫ := ⟨_, rfl⟩
  have gZ : ⟪w, w⟫ = Z * ⟪w, y⟫ := by rw [hZ]; field_simp
  have gX : ⟪w, n⟫ = X * ⟪w, y⟫ := by rw [hX]; field_simp
  have gP : ⟪y, n⟫ = P * ⟪w, y⟫ := by rw [hP]; field_simp
  have gC : ⟪n, n⟫ = C * ⟪w, y⟫ := by rw [hC]; field_simp
  have gY : ⟪y, y⟫ = Y * ⟪w, y⟫ := by rw [hY]; field_simp
  have g12' : ⟪w, l - m⟫ = (X + (1 - u)) * ⟪w, y⟫ := by
    rw [show l - m = n + (1 - u) • y by rw [hn, hy]; module, inner_add_right, real_inner_smul_right, gX]; ring
  have facts := letters H R hN hl hm hw hn hy hZ hX hP hC hY
  have X0 : 0 ≤ X := facts.2.2.1
  have P0 : 0 ≤ P := facts.2.2.2.1
  have al : 0 < X + (1 - u) := by linarith
  obtain ⟨V1, V2, V3⟩ := views H R hN hl hm hw hn hy hZ hX hP hC hY rfl rfl rfl rfl
  have first (hJ : d₂ * (X + (1 - u)) ≤ u * (Z - 1 - c * d₂)) : False :=
    hN (isLocallyRupert_of_first_level_view_of_stronger hS c1' c2' k3 u1 ua h3 hl hm hw hy hn W rfl gZ gX gP gC al P0 (V1 hJ))
  have ebd : 1 + bb * d₁ = 1 + b₁₃ := by rw [f2]
  have ece : 1 + c * d₂ = 1 + b₂₃ := by rw [f3]
  rw [eW, e12, e3h, g12', gZ, ← ebd, ← ece] at cases
  rcases cases with h | h | ⟨h, hp'⟩
  · apply first
    have h' : b₂₁ * (X + (1 - u)) ≤ Z - (1 + c * d₂) := le_of_mul_le_mul_right (by linarith) W
    have k := mul_le_mul_of_nonneg_left h' u0.le
    rw [show u * (b₂₁ * (X + (1 - u))) = d₂ * (X + (1 - u)) by rw [← f4]; ring] at k
    linarith
  · exact first (V2 (le_of_mul_le_mul_right h W))
  · have small : Z ≤ 1 + c * d₂ := le_of_mul_le_mul_right h W
    have hpu : 1 - u ≤ p := by
      refine le_of_mul_le_mul_right (a := b₃₁) ?_ b310
      have e : (1 - u) * b₃₁ * b₂₁ = (b₂₁ - d₂) * b₃₁ := by rw [← f4]; ring
      refine le_of_mul_le_mul_right ?_ b210
      rw [e, f5]; exact hp'
    obtain ⟨-, mu, row⟩ := V3 hpu small
    have ab : 1 ≤ a + bb := by linarith
    have af : a < 1 ∨ d₃ < 1 := R.tie
    exact hN (isLocallyRupert_of_second_level_view_of_products hS c1' c2' k3 ua R.a1 ab h3 af hl hm hw hy hn W rfl gZ gX gP gC gY al mu row)

/-! ### Examples

The statement in the numbers of the caps, with `d₁, b₁₂, b₁₃ = 1, 9/10, 3/5`, and `d₂, b₂₁, b₂₃ = 1, 5/4, 1/2`, and `d₃, b₃₁, b₃₂ = 1, 10/3, 5`. -/

theorem exSolid_faces {l m w E F G : ℝ³} (El : ⟪E, l⟫ = 1) (Em : ⟪E, m⟫ = 0) (Ew : ⟪E, w⟫ = 0) (Fl : ⟪F, l⟫ = 0)
    (Fm : ⟪F, m⟫ = 1) (Fw : ⟪F, w⟫ = 0) (Gl : ⟪G, l⟫ = 0) (Gm : ⟪G, m⟫ = 0) (Gw : ⟪G, w⟫ = 1) :
    IsCapWithNumbers (exSolid l m w) 1 2 3 5 1 (9 / 10) (3 / 5) ∧ IsCapWithNumbers (exSolid l m w) 2 1 3 6 1 (5 / 4) (1 / 2) ∧
      IsCapWithNumbers (exSolid l m w) 3 1 2 4 1 (10 / 3) 5 ∧ TricappedViews.Solid (exSolid l m w) := by
  obtain ⟨c1, c2, c3⟩ := exSolid_caps l m w
  norm_num at c1 c2 c3
  exact ⟨c1, c2, c3, exSolid_solid El Em Ew Fl Fm Fw Gl Gm Gw⟩

/-- The corner `2` high: `h₃ = 20361 / 10000`, `h₃ - h₂ = 1`, so `(1 + b₁₃) (h₃ - h₂) = 8/5 ≤ h₃`. -/
example : IsLocallyRupert (univ.image (exSolid !₂[1 / 5, 81 / 100, 1] !₂[0, -19 / 100, 1] !₂[1, -19 / 100, 1])) := by
  obtain ⟨c1, c2, c3, hS⟩ := exSolid_faces (l := !₂[1 / 5, 81 / 100, 1]) (m := !₂[0, -19 / 100, 1]) (w := !₂[1, -19 / 100, 1])
    (E := !₂[0, 1, 19 / 100]) (F := !₂[-1, -4 / 5, 106 / 125]) (G := !₂[1, -1 / 5, -19 / 500])
    (by norm_num [PiLp.inner_apply, Fin.sum_univ_three]) (by norm_num [PiLp.inner_apply, Fin.sum_univ_three])
    (by norm_num [PiLp.inner_apply, Fin.sum_univ_three]) (by norm_num [PiLp.inner_apply, Fin.sum_univ_three])
    (by norm_num [PiLp.inner_apply, Fin.sum_univ_three]) (by norm_num [PiLp.inner_apply, Fin.sum_univ_three])
    (by norm_num [PiLp.inner_apply, Fin.sum_univ_three]) (by norm_num [PiLp.inner_apply, Fin.sum_univ_three])
    (by norm_num [PiLp.inner_apply, Fin.sum_univ_three])
  refine isLocallyRupert_of_corner_high_or_low _ 1 (9 / 10) (3 / 5) 1 (5 / 4) (1 / 2) 1 (10 / 3) 5 hS c1 c2 c3 (by norm_num) (by norm_num)
    (by norm_num) le_rfl (Or.inl (by norm_num)) le_rfl le_rfl (Or.inr (Or.inl ?_))
  simp [exSolid, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three]
  norm_num

/-- The corner `2` low: `h₃ = 5/4`, `h₃ - h₂ = 1`, so `h₃ ≤ (1 + b₂₃) (h₃ - h₂) = 3/2`, and `(b₂₁ - d₂) b₃₁ = 5/6 ≤ d₃ b₂₁ = 5/4`. -/
example : IsLocallyRupert (univ.image (exSolid !₂[1 / 5, 1, 1 / 2] !₂[0, 0, 1 / 2] !₂[1, 0, 1 / 2])) := by
  obtain ⟨c1, c2, c3, hS⟩ := exSolid_faces (l := !₂[1 / 5, 1, 1 / 2]) (m := !₂[0, 0, 1 / 2]) (w := !₂[1, 0, 1 / 2])
    (E := !₂[0, 1, 0]) (F := !₂[-1, -4 / 5, 2]) (G := !₂[1, -1 / 5, 0])
    (by norm_num [PiLp.inner_apply, Fin.sum_univ_three]) (by norm_num [PiLp.inner_apply, Fin.sum_univ_three])
    (by norm_num [PiLp.inner_apply, Fin.sum_univ_three]) (by norm_num [PiLp.inner_apply, Fin.sum_univ_three])
    (by norm_num [PiLp.inner_apply, Fin.sum_univ_three]) (by norm_num [PiLp.inner_apply, Fin.sum_univ_three])
    (by norm_num [PiLp.inner_apply, Fin.sum_univ_three]) (by norm_num [PiLp.inner_apply, Fin.sum_univ_three])
    (by norm_num [PiLp.inner_apply, Fin.sum_univ_three])
  refine isLocallyRupert_of_corner_high_or_low _ 1 (9 / 10) (3 / 5) 1 (5 / 4) (1 / 2) 1 (10 / 3) 5 hS c1 c2 c3 (by norm_num) (by norm_num)
    (by norm_num) le_rfl (Or.inl (by norm_num)) le_rfl le_rfl (Or.inr (Or.inr ⟨?_, by norm_num⟩))
  simp [exSolid, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three]
  norm_num

end Minimality.LevelCornerViews

theorem _root_.MinimalityExtra.tricappedMiddleCornerHighOrLowLocally : MinimalityExtra.TricappedMiddleCornerHighOrLowLocally :=
  fun x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS k1 k2 k3 h12 h13 h23 h3 tie one two cases =>
  Minimality.LevelCornerViews.isLocallyRupert_of_corner_high_or_low x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS k1 k2 k3 h12 h13 h23 h3 tie one two
    (Or.inr cases)
