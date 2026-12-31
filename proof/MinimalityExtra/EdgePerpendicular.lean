module

public import MinimalityExtra.TieInAPair

/-!
# Two quadrilateral outlines at an edge

A view along the edge from `v1` to `v2` of a solid. The views next to it on one side have the outline `A`, `v1`, `C`, `B`, and those on the other side have the
outline `A`, `v2`, `C`, `B`. Along the edge the two ends fall on one point of the screen, and the diagonal from `A` to `C` crosses the other diagonal there.

- `diagonal_in_front`: an outline of four corners, at a view or a limit of views with this outline. The corners of the diagonal that is in front are not lower
  than the other two.
- `edge_perpendicular`: if the diagonals cross in the two outlines in the two orders, and the solid is not locally Rupert, then `A`, `B`, `C` have the same height
  in the direction of the edge.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.EdgePerpendicular

open MinimalityExtra.LeverPentagon (locallyRupert_of_outline)

variable {n : ℕ} {x : Fin n → ℝ³} {w : ℝ³} {a b c d : Fin n}

/-- At a view with an outline of four corners, the two ends of one diagonal are not lower than the two ends of the other. -/
theorem two_diagonals (hL : ¬ IsLocallyRupert (univ.image x)) (inj : Function.Injective ![a, b, c, d]) (h : HasOutline x w ![a, b, c, d]) :
    (⟪x b, w⟫ ≤ ⟪x a, w⟫ ∧ ⟪x d, w⟫ ≤ ⟪x a, w⟫ ∧ ⟪x b, w⟫ ≤ ⟪x c, w⟫ ∧ ⟪x d, w⟫ ≤ ⟪x c, w⟫) ∨
      (⟪x a, w⟫ ≤ ⟪x b, w⟫ ∧ ⟪x c, w⟫ ≤ ⟪x b, w⟫ ∧ ⟪x a, w⟫ ≤ ⟪x d, w⟫ ∧ ⟪x c, w⟫ ≤ ⟪x d, w⟫) := by
  have T : ∀ s : Fin 4, ∃ i, i ≠ s ∧ i ≠ s + 1 ∧
      ⟪x (![a, b, c, d] (i - 1)), w⟫ ≤ ⟪x (![a, b, c, d] i), w⟫ ∧ ⟪x (![a, b, c, d] (i + 1)), w⟫ ≤ ⟪x (![a, b, c, d] i), w⟫ := by
    intro s
    by_contra! k
    refine hL (locallyRupert_of_outline (by norm_num) inj h s fun i i1 i2 => ?_)
    by_contra! h'
    exact absurd h'.2 (not_le.2 (k i i1 i2 h'.1))
  have key : ∀ s i : Fin 4, i ≠ s → i ≠ s + 1 → i = s + 2 ∨ i = s + 3 := by decide
  have T' : ∀ s : Fin 4, (⟪x (![a, b, c, d] (s + 2 - 1)), w⟫ ≤ ⟪x (![a, b, c, d] (s + 2)), w⟫ ∧ ⟪x (![a, b, c, d] (s + 2 + 1)), w⟫ ≤ ⟪x (![a, b, c, d] (s + 2)), w⟫) ∨
      (⟪x (![a, b, c, d] (s + 3 - 1)), w⟫ ≤ ⟪x (![a, b, c, d] (s + 3)), w⟫ ∧ ⟪x (![a, b, c, d] (s + 3 + 1)), w⟫ ≤ ⟪x (![a, b, c, d] (s + 3)), w⟫) := fun s => by
    obtain ⟨i, i1, i2, i3⟩ := T s
    rcases key s i i1 i2 with rfl | rfl
    exacts [.inl i3, .inr i3]
  have t0 : (⟪x b, w⟫ ≤ ⟪x c, w⟫ ∧ ⟪x d, w⟫ ≤ ⟪x c, w⟫) ∨ (⟪x c, w⟫ ≤ ⟪x d, w⟫ ∧ ⟪x a, w⟫ ≤ ⟪x d, w⟫) := T' 0
  have t1 : (⟪x c, w⟫ ≤ ⟪x d, w⟫ ∧ ⟪x a, w⟫ ≤ ⟪x d, w⟫) ∨ (⟪x d, w⟫ ≤ ⟪x a, w⟫ ∧ ⟪x b, w⟫ ≤ ⟪x a, w⟫) := T' 1
  have t2 : (⟪x d, w⟫ ≤ ⟪x a, w⟫ ∧ ⟪x b, w⟫ ≤ ⟪x a, w⟫) ∨ (⟪x a, w⟫ ≤ ⟪x b, w⟫ ∧ ⟪x c, w⟫ ≤ ⟪x b, w⟫) := T' 2
  have t3 : (⟪x a, w⟫ ≤ ⟪x b, w⟫ ∧ ⟪x c, w⟫ ≤ ⟪x b, w⟫) ∨ (⟪x b, w⟫ ≤ ⟪x c, w⟫ ∧ ⟪x d, w⟫ ≤ ⟪x c, w⟫) := T' 3
  tauto

/-- **The diagonal in front.** `w` is a view with the outline `a`, `b`, `c`, `d`, or a limit of such views. A point of the diagonal `a c` differs from a point of
the diagonal `b d` by `μ • w`. If `0 < μ`, then `a` and `c` are not lower than `b` and `d`, and if `μ < 0` it is the other way round. -/
theorem diagonal_in_front (hL : ¬ IsLocallyRupert (univ.image x)) (inj : Function.Injective ![a, b, c, d]) (hw : w ∈ closure {u | HasOutline x u ![a, b, c, d]})
    {s t μ : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) (h : (1 - s) • x a + s • x c - ((1 - t) • x b + t • x d) = μ • w) :
    (0 < μ → ⟪x b, w⟫ ≤ ⟪x a, w⟫ ∧ ⟪x d, w⟫ ≤ ⟪x a, w⟫ ∧ ⟪x b, w⟫ ≤ ⟪x c, w⟫ ∧ ⟪x d, w⟫ ≤ ⟪x c, w⟫) ∧
      (μ < 0 → ⟪x a, w⟫ ≤ ⟪x b, w⟫ ∧ ⟪x c, w⟫ ≤ ⟪x b, w⟫ ∧ ⟪x a, w⟫ ≤ ⟪x d, w⟫ ∧ ⟪x c, w⟫ ≤ ⟪x d, w⟫) := by
  have C : IsClosed {u : ℝ³ | (⟪x b, u⟫ ≤ ⟪x a, u⟫ ∧ ⟪x d, u⟫ ≤ ⟪x a, u⟫ ∧ ⟪x b, u⟫ ≤ ⟪x c, u⟫ ∧ ⟪x d, u⟫ ≤ ⟪x c, u⟫) ∨
      (⟪x a, u⟫ ≤ ⟪x b, u⟫ ∧ ⟪x c, u⟫ ≤ ⟪x b, u⟫ ∧ ⟪x a, u⟫ ≤ ⟪x d, u⟫ ∧ ⟪x c, u⟫ ≤ ⟪x d, u⟫)} := by
    have le : ∀ p q : ℝ³, IsClosed {u : ℝ³ | ⟪p, u⟫ ≤ ⟪q, u⟫} := fun p q => isClosed_le (by fun_prop) (by fun_prop)
    exact ((le _ _).inter ((le _ _).inter ((le _ _).inter (le _ _)))).union ((le _ _).inter ((le _ _).inter ((le _ _).inter (le _ _))))
  have D := closure_minimal (t := {u : ℝ³ | _ ∨ _}) (fun u hu => two_diagonals hL inj hu) C hw
  have e := congrArg (fun z => ⟪z, w⟫) h
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at e
  have ww : 0 ≤ ⟪w, w⟫ := real_inner_self_nonneg
  have zero : ⟪w, w⟫ = 0 → ∀ p : ℝ³, ⟪p, w⟫ = 0 := fun k p => by rw [inner_self_eq_zero.1 k, inner_zero_right]
  have s' := sub_nonneg.2 s1
  have t' := sub_nonneg.2 t1
  constructor
  · intro m
    rcases D with D | ⟨h1, h2, h3, h4⟩
    · exact D
    have k : ⟪w, w⟫ = 0 := by
      refine le_antisymm (le_of_not_gt fun k => ?_) ww
      have := mul_pos m k
      have y1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg s' t')
      have y2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg s0 t')
      have y3 := mul_le_mul_of_nonneg_left h3 (mul_nonneg s' t0)
      have y4 := mul_le_mul_of_nonneg_left h4 (mul_nonneg s0 t0)
      linarith
    simp [zero k]
  · intro m
    rcases D with ⟨h1, h2, h3, h4⟩ | D
    swap
    · exact D
    have k : ⟪w, w⟫ = 0 := by
      refine le_antisymm (le_of_not_gt fun k => ?_) ww
      have := mul_neg_of_neg_of_pos m k
      have y1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg s' t')
      have y2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg s' t0)
      have y3 := mul_le_mul_of_nonneg_left h3 (mul_nonneg s0 t')
      have y4 := mul_le_mul_of_nonneg_left h4 (mul_nonneg s0 t0)
      linarith
    simp [zero k]

/-- **The edge is perpendicular to the plane of `A`, `B`, `C`.** Let `m` be the edge from `v1` to `v2`. Suppose that `m` is a view with the outline `A`, `v1`,
`C`, `B`, or a limit of such views, and the same for `A`, `v2`, `C`, `B`. Suppose that a point of the diagonal `A C` minus a point of the diagonal `B v1` is
`l • m` with `0 < l < t`, where `t` is the weight of `v1` in the second point. So minus the same point of `B v2` is `(l - t) • m`, and the diagonals cross in the
two orders. If the solid is not locally Rupert, then `A`, `B`, `C` have the same height in the direction `m`. -/
theorem edge_perpendicular (hL : ¬ IsLocallyRupert (univ.image x)) {A B C v1 v2 : Fin n} (i1 : Function.Injective ![A, v1, C, B])
    (i2 : Function.Injective ![A, v2, C, B]) (h1 : x v2 - x v1 ∈ closure {u | HasOutline x u ![A, v1, C, B]})
    (h2 : x v2 - x v1 ∈ closure {u | HasOutline x u ![A, v2, C, B]}) {s t l : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (t1 : t ≤ 1) (l0 : 0 < l) (lt : l < t)
    (h : (1 - s) • x A + s • x C - ((1 - t) • x B + t • x v1) = l • (x v2 - x v1)) :
    ⟪x A, x v2 - x v1⟫ = ⟪x B, x v2 - x v1⟫ ∧ ⟪x C, x v2 - x v1⟫ = ⟪x B, x v2 - x v1⟫ := by
  have t0 : 0 ≤ t := (l0.trans lt).le
  have F := (diagonal_in_front hL i1 h1 (s := s) (t := 1 - t) (μ := l) s0 s1 (sub_nonneg.2 t1) (by linarith) (by rw [sub_sub_cancel]; linear_combination (norm := module) h)).1 l0
  have G := (diagonal_in_front hL i2 h2 (s := s) (t := 1 - t) (μ := l - t) s0 s1 (sub_nonneg.2 t1) (by linarith)
    (by rw [sub_sub_cancel]; linear_combination (norm := module) h)).2 (sub_neg.2 lt)
  exact ⟨le_antisymm G.2.2.1 F.2.1, le_antisymm G.2.2.2 F.2.2.2⟩

end MinimalityExtra.EdgePerpendicular
