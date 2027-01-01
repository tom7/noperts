module

public import MinimalityExtra.TricappedMiddleRange.LowFirstView
public import MinimalityExtra.TricappedMiddleRange.Numbers
public import MinimalityExtra.TricappedCornerHighOrLow
public import MinimalityExtra.TricappedInequalities.Statements1

/-!
# The middle range of the tricapped tetrahedron

For a solid with `1 - u ≤ p` and `1 + c d₂ < Z` that is not locally Rupert, the system `Sys` of
`TricappedMiddleRangeNumbers` has a solution. So the statement `NoSolution` implies that every such solid is locally Rupert.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront Minimality.TricappedSweep
  Minimality.LevelCornerRows Minimality.NextToAHubEdge

namespace MinimalityExtra.TricappedMiddleRange

open Minimality.LevelCornerViews

variable {x : Fin 7 → ℝ³} {dl dm dw a bb c p q u : ℝ}

/-- **A solid in the middle range that is not locally Rupert gives a solution of the system.**

Why: Suppose that the inequalities of the first view hold: then the solid is locally Rupert, and the same holds for the
second view. So both fail, and `reduce` applies to the comparisons of heights. -/
theorem exists_solution (h : Solid7 x dl dm dw a bb c p q u) (R : Range dl dm dw a bb c p q u) (hN : ¬ IsLocallyRupert (univ.image x))
    (hp : 1 - u ≤ p) {l m w n y : ℝ³} (hl : l = x 1 - x 0) (hm : m = x 2 - x 0) (hw : w = x 3 - x 0)
    (hn : n = l - u • m - (1 - u) • w) (hy : y = w - m) {Z X P C : ℝ} (hZ : Z = ⟪w, w⟫ / ⟪w, y⟫) (hX : X = ⟪w, n⟫ / ⟪w, y⟫)
    (hP : P = ⟪y, n⟫ / ⟪w, y⟫) (hC : C = ⟪n, n⟫ / ⟪w, y⟫) (middle : 1 + c * dm < Z) :
    let t := u / dm
    let alpha := X + (1 - u)
    let M := t * (Z - 1 - c * dm)
    Box bb c (1 - u) t alpha M ∧ ∃ W Rr L, Sys bb c (1 - u) t alpha M W Rr L := by
  intro t alpha M
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ⟪y, y⟫ / ⟪w, y⟫ := ⟨_, rfl⟩
  obtain ⟨W0, -, X0, P0, S, r13, r16, low, r19⟩ := letters h R hN hl hm hw hn hy hZ hX hP hC hY
  obtain ⟨-, r46, r25⟩ := low hp
  obtain ⟨dl0, dm0, p0, b0, c0, a0⟩ := basic R
  have u0 := R.u0
  have u1 := R.u1
  have al : 0 < alpha := by simp only [alpha]; linarith
  have et : t * dm = u := by simp only [t]; field_simp
  have t0 : 0 < t := div_pos u0 dm0
  obtain ⟨T, hT⟩ : ∃ T, T = Z - 1 := ⟨_, rfl⟩
  have pe : p * (1 - (1 - u)) < t := by
    rw [sub_sub_cancel, show t = u / dm from rfl, lt_div_iff₀ dm0]
    have := mul_lt_mul_of_pos_left R.pm u0
    linarith
  -- the second view
  have c1' : IsCapWithNumbers x 1 2 3 5 dl (a * dl) (bb * dl) := h.2.1
  have c2' : IsCapWithNumbers x 2 1 3 6 dm (dm / u) (c * dm) := h.2.2.1
  have c3' : IsCapWithNumbers x 3 1 2 4 dw (dw / p) (dw / q) := h.2.2.2
  have W' := W0.ne'
  have gZ : ⟪w, w⟫ = Z * ⟪w, y⟫ := by rw [hZ]; field_simp
  have gX : ⟪w, n⟫ = X * ⟪w, y⟫ := by rw [hX]; field_simp
  have gP : ⟪y, n⟫ = P * ⟪w, y⟫ := by rw [hP]; field_simp
  have gC : ⟪n, n⟫ = C * ⟪w, y⟫ := by rw [hC]; field_simp
  have gY : ⟪y, y⟫ = Y * ⟪w, y⟫ := by rw [hY]; field_simp
  have key := reduce (b := bb) (c := c) (h := 1 - u) (t := t) (alpha := alpha) (M := M) (i := 1 - a) (v := 1 / dl) (p := p) (q := q)
    (T := T) (W := X - P) (R := C + (1 - u) * P) (U := P + (a - u) * Y) c0 R.c1 (by linarith) (hp.trans_lt R.pb) R.b1
    (by linarith [R.a1]) (by linarith [R.ua])
  refine key ?_ ?_ (one_div_pos.2 dl0) ((div_le_one dl0).2 R.dl1) ?_ ?_ al ?_ ?_ ?_ ?_ ?_ hp R.pb pe R.q0 R.qc ?_ ?_ ?_ ?_
  · rw [sub_sub_cancel]
    refine (lt_div_iff₀ dm0).2 ?_
    have h1 : (1 - u) * dm < 1 := (mul_le_mul_of_nonneg_right hp dm0.le).trans_lt R.pm
    have := mul_lt_mul_of_pos_right h1 u0
    linarith
  · rw [sub_sub_cancel]; exact div_le_self u0.le R.dm1
  · exact mul_pos t0 (by linarith)
  · rw [hT, sub_sub_cancel, ← et]; simp only [M]; ring
  · have e : ((t + ((1 - u) + c * (1 - (1 - u)))) * (bb - alpha - 1 / dl * T) - (bb - (1 - a) + 1 / dl) * (alpha - M)) * (dm * dl)
        = dl * (u + dm * ((1 - u) + c * u)) * ((a + bb - 1) * Z - X - (a - u))
          - dm * (1 + dl * (a + bb - 1)) * (((1 - u) + c * u) * Z + X) := by
      have d1 := dl0.ne'
      have d2 := dm0.ne'
      simp only [t, alpha, M, hT]; field_simp; ring
    refine sub_nonneg.1 (nonneg_of_mul_nonneg_left ?_ (mul_pos dm0 dl0))
    rw [e]; linarith
  · have e : c * (C + (1 - u) * P - t * alpha) - ((bb + c - bb * c) * (t * T - (X - P)) - c * t * bb + bb * c * (alpha - (1 - u) - (X - P)))
        = t * (-(bb + c - bb * c) * Z + ((bb + c - bb * c) * (dm / u) - c) * X + c * (dm / u) * C - (bb + c * u) * (dm / u) * P
          + (bb + c * u)) := by
      have d2 := dm0.ne'
      have u' := u0.ne'
      simp only [t, alpha, hT]; field_simp; ring
    refine sub_nonneg.1 ?_
    rw [e]; exact mul_nonneg t0.le r13
  · simp only [alpha]; linarith
  · simp only [alpha]; linear_combination r16
  · simp only [alpha]; linear_combination r46
  · rw [hT]; linarith
  · intro vc
    have h1 : a * (1 - c) < 1 - 1 / dl := by
      have := mul_le_mul_of_nonneg_right R.a1 (show 0 ≤ 1 - c by linarith [R.c1])
      linarith
    have h2 : dw * (1 - c) * (1 / dl) < c * (1 - 1 / dl) := by
      have := mul_le_mul_of_nonneg_right R.dw1 (mul_nonneg (show 0 ≤ 1 - c by linarith [R.c1]) (one_div_pos.2 dl0).le)
      linarith
    have k := mul_nonneg (show 0 ≤ a - u by linarith [R.ua]) (r19 h1 h2)
    simp only [alpha, hT]; linear_combination k
  · rintro ⟨f1, f2, f3, f4⟩
    have eP : alpha - (1 - u) - (X - P) = P := by simp only [alpha]; ring
    have eX : alpha - (1 - u) = X := by simp only [alpha]; ring
    have ec : c * (1 - (1 - u)) / t = c * dm := by
      rw [sub_sub_cancel, ← et]; field_simp
    rw [eP, eX, ec, hT] at f4
    rw [eX, hT] at f2
    rw [hT] at f3
    rw [sub_add_cancel] at f2
    refine hN (isLocallyRupert_of_first_level_view_of_four h.1 c1' c2' c3' u1 R.ua R.dw1 (div_pos R.dw0 p0) ?_ hl hm hw hy hn W0 rfl
      gZ gX gP gC al ?_ f2 f3 ?_)
    · have h1 : p < 1 - u + u / dm := by
        have k1 : p < 1 / dm := (lt_div_iff₀ dm0).2 R.pm
        have k2 : 1 / dm ≤ 1 - u + u / dm := by
          rw [div_le_iff₀ dm0, add_mul, div_mul_cancel₀ _ dm0.ne']
          have := mul_le_mul_of_nonneg_left R.dm1 (show 0 ≤ 1 - u by linarith)
          linarith
        exact k1.trans_le k2
      have := mul_lt_mul_of_pos_left h1 (div_pos R.dw0 p0)
      rwa [div_mul_cancel₀ _ p0.ne'] at this
    · have := mul_lt_mul_of_pos_left f1 dm0
      rw [← mul_assoc, mul_comm dm t, et] at this
      exact this
    · refine f4.trans_eq' ?_
      ring
  · rintro ⟨mu, row⟩
    have eN : C + (1 - u) * P + (1 - u) * (P + (a - u) * Y) - (1 - a) * (alpha - (1 - u) - (X - P))
        = C + (1 - u) * P + (a - u) * (P + (1 - u) * Y) := by simp only [alpha]; ring
    rw [eN] at mu row
    refine hN (isLocallyRupert_of_second_level_view_of_products h.1 c1' c2' c3' R.ua R.a1 (by linarith [R.ua, R.pb]) R.dw1 R.tie
      hl hm hw hy hn W0 rfl gZ gX gP gC gY al ?_ ?_)
    · change (a + bb - 1) * alpha < _
      linarith
    · change alpha * ((1 + bb * dl) * (P + (a - u) * Y) - (alpha - (1 - a))) < _
      have k := mul_lt_mul_of_pos_left row dl0
      have d1 := dl0.ne'
      have e1 : dl * (alpha * ((bb + 1 / dl) * (P + (a - u) * Y) - 1 / dl * (alpha - (1 - a))))
          = alpha * ((1 + bb * dl) * (P + (a - u) * Y) - (alpha - (1 - a))) := by field_simp; ring
      have e2 : ∀ N : ℝ, dl * ((bb - 1 / dl * T) * N) = (1 + bb * dl - Z) * N := fun N => by rw [hT]; field_simp; ring
      rw [e1, e2] at k
      exact k

/-- **The statement about the six numbers implies the middle range.** -/
theorem isLocallyRupert_of_noSolution (no : NoSolution) (h : Solid7 x dl dm dw a bb c p q u) (R : Range dl dm dw a bb c p q u)
    (hp : 1 - u ≤ p)
    (middle : (1 + c * dm) * ⟪x 3 - x 0, (x 3 - x 0) - (x 2 - x 0)⟫ < ⟪x 3 - x 0, x 3 - x 0⟫) :
    IsLocallyRupert (univ.image x) := by
  by_contra hN
  obtain ⟨mw, mw'⟩ := ordered h R hN
  have W : 0 < ⟪x 3 - x 0, (x 3 - x 0) - (x 2 - x 0)⟫ := by
    rw [inner_sub_right, real_inner_comm (x 2 - x 0)]; linarith
  obtain ⟨b, s⟩ := exists_solution h R hN hp rfl rfl rfl rfl rfl rfl rfl rfl rfl ((lt_div_iff₀ W).2 middle)
  obtain ⟨W', R', L, s⟩ := s
  exact no _ _ _ _ _ _ b _ _ _ s


end MinimalityExtra.TricappedMiddleRange
