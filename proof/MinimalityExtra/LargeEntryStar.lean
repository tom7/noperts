module

public import MinimalityExtra.EdgePerpendicular
public import MinimalityExtra.PairOfOutlines

/-!
# Six vertices with a tip: large entries `e01`, `e02`, and the edge from `X` to `Z`

The notation is that of `MinimalityExtra/TieInAPair.lean`. The origin is the common point of the three planes; `I, J, K = P 0, P 1, P 2`, `X = a J + u K`,
`Y = b I + v K`, `Z = p I + q J`, and the tip is `T = c 0 • I + c 1 • J + c 2 • K`. In the numbers of the solid, `a = b 0`, `u = g 0`, `b = g 1`, `v = b 1`,
`p = b 2`, `q = g 2`. Here `1 ≤ a`, `1 ≤ u`, `b ≤ 1`, `p ≤ 1`, `q < 1`, and `v` is arbitrary.

The two outlines next to the edge from `X` to `Z` show that `I`, `J`, `Y`, `K` satisfy: `J`, `Y`, `K` have the same height `k` in the direction `Z - X`.
This leaves one linear function, and it has a sign on the views of the cell with the outline `I`, `K`, `X`, `Z`.

- `star_of_view`: any view, or limit of views, of that cell on which the function has the wrong sign.
- `star_of_side`: the same, with the view given by the signs of determinants.
- `large_entries_star`: the view `Z - J`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.LargeEntryStar

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.LargeEntry MinimalityExtra.SixVertices MinimalityExtra.ThreeLargeEntries
open MinimalityExtra.TiePair MinimalityExtra.EdgePerpendicular
open MinimalityExtra.LeverPentagon (S)

variable {N : Nums} {P : Fin 3 → ℝ³} {r d : Fin 3 → ℝ}

/-- An outline for all small tilts of `r` shows the view `r` to be a limit of views with this outline. -/
theorem side_closure (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (hr : ∃ i, r i ≠ 0) {k : ℕ} {c : Fin (k + 1) → Fin 7} (h : ∀ i, Side N r d (c i) (c (i + 1))) :
    vec P r ∈ closure {u | HasOutline (pt N P) u c} :=
  mem_closure_of_tendsto (tends _ (vec P d)) (outline_ev hD hr h)

/-- The determinant of a side, as a polynomial. -/
local macro "sidecalc" : tactic => `(tactic| (simp only [cdet, Nums.e, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring))

/-- The inequalities on the numbers. `face` and `Nums.Good.low` are two of the three faces through two of `X`, `Y`, `Z`. -/
structure Region (N : Nums) : Prop extends N.Good where
  a1 : 1 ≤ N.a
  u1 : 1 ≤ N.u
  b1 : N.b ≤ 1
  p1 : N.p ≤ 1
  q1 : N.q < 1
  bv : 1 < N.b + N.v
  face : N.a * N.v * (1 - N.p) + N.u * N.q * (1 - N.b) < N.v * N.q
  disc : 0 < N.p * (N.v - 1) + N.b * (1 - N.q)
  tip : (1 - (N.c₁ + N.c₂ + N.c₃)) * N.p < N.c₁ * (N.a + N.u - N.p - N.q)

/-- The positive numbers that the sides use. -/
theorem numbers (R : Region N) : 0 < N.u * (N.p + N.q - 1) ∧ 0 < N.p * (N.a + N.u - 1) ∧ 0 < N.v * N.p * (N.a - 1) + N.u * (N.p - N.b * (1 - N.q)) ∧
    0 < N.v * (N.a - N.q) + N.u * N.q ∧ 0 < N.a * N.b + N.u * N.b - N.b * N.q - N.p * (1 - N.v) ∧ 0 < N.a + N.u - N.p - N.q := by
  have G := R.toGood
  have a1 := R.a1
  have u1 := R.u1
  have b1 := R.b1
  have p1 := R.p1
  have q1 := R.q1
  have bv := R.bv
  have pq := sub_pos.2 G.pq
  have pb : 0 < N.p - N.b * (1 - N.q) := by
    have := mul_le_mul_of_nonneg_right b1 (sub_pos.2 q1).le
    linarith [G.pq]
  have au : 0 < N.a + N.u - 1 := by linarith
  refine ⟨mul_pos G.u pq, mul_pos G.p au, ?_, ?_, ?_, by linarith⟩
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_pos G.v G.p).le (sub_nonneg.2 a1)) (mul_pos G.u pb)
  · exact add_pos (mul_pos G.v (by linarith)) (mul_pos G.u G.q)
  · have x1 : N.b ≤ N.b * (N.a + N.u - N.q) := le_mul_of_one_le_right G.b.le (by linarith)
    rcases le_or_gt 1 N.v with v | v
    · linarith [mul_nonneg G.p.le (sub_nonneg.2 v), mul_pos G.b (show 0 < N.a + N.u - N.q by linarith)]
    · have := mul_le_mul_of_nonneg_right p1 (sub_pos.2 v).le
      linarith

/-! ## The sides of the outlines `J X Y K` and `J Z Y K` -/

theorem side_YK (R : Region N) : Side N ![N.p, N.q - N.a, -N.u] d 4 2 := by
  obtain ⟨-, -, -, -, F, -⟩ := numbers R
  have G := R.toGood
  have aq : 0 < N.a - N.q := by linarith [R.a1, R.q1]
  have low : 0 < N.a * N.b - N.p * (1 - N.v) * N.a - N.q * (1 - N.u) * N.b := by linarith [G.low]
  have I := mul_pos aq (sub_pos.2 R.bv)
  have T : 0 < (1 - (N.c₁ + N.c₂ + N.c₃)) * (N.b * (N.a - N.q)) + N.c₁ * ((N.a - N.q) * (N.b + N.v - 1))
      + N.c₂ * (N.a * N.b + N.u * N.b - N.b * N.q - N.p * (1 - N.v)) :=
    add_pos (add_pos (mul_pos (sub_pos.2 G.sum) (mul_pos G.b aq)) (mul_pos G.c₁ I)) (mul_pos G.c₂ F)
  intro j j1 j2
  left
  fin_cases j
  · refine lt_of_lt_of_eq I ?_; sidecalc
  · refine lt_of_lt_of_eq F ?_; sidecalc
  · exact absurd rfl j2
  · refine lt_of_lt_of_eq low ?_; sidecalc
  · exact absurd rfl j1
  · refine lt_of_lt_of_eq low ?_; sidecalc
  · refine lt_of_lt_of_eq T ?_; sidecalc

theorem side_KJ (R : Region N) : Side N ![N.p, N.q - N.a, -N.u] d 2 1 := by
  obtain ⟨-, E, -, -, F, H⟩ := numbers R
  have T := sub_pos.2 R.tip
  intro j j1 j2
  left
  fin_cases j
  · refine lt_of_lt_of_eq H ?_; sidecalc
  · exact absurd rfl j2
  · exact absurd rfl j1
  · refine lt_of_lt_of_eq E ?_; sidecalc
  · refine lt_of_lt_of_eq F ?_; sidecalc
  · refine lt_of_lt_of_eq E ?_; sidecalc
  · refine lt_of_lt_of_eq T ?_; sidecalc

/-- The tip and the side from `J`, along the edge. -/
theorem tip_J (R : Region N) : 0 < (1 - (N.c₁ + N.c₂ + N.c₃)) * (N.u * N.p) + N.c₁ * (N.u * (N.p + N.q - 1)) + N.c₃ * (N.p * (N.a + N.u - 1)) := by
  obtain ⟨E1, E2, -⟩ := numbers R
  have G := R.toGood
  exact add_pos (add_pos (mul_pos (sub_pos.2 G.sum) (mul_pos G.u G.p)) (mul_pos G.c₁ E1)) (mul_pos G.c₃ E2)

/-- The tip and the side to `Y`, along the edge. -/
theorem tip_Y (R : Region N) : 0 < (1 - (N.c₁ + N.c₂ + N.c₃)) * (N.a * N.v * N.p + N.u * N.b * N.q)
    + N.c₁ * (N.v * N.q - N.a * N.v * (1 - N.p) - N.u * N.q * (1 - N.b))
    + N.c₂ * (N.v * N.p * (N.a - 1) + N.u * (N.p - N.b * (1 - N.q)))
    + N.c₃ * (N.a * N.b - N.p * (1 - N.v) * N.a - N.q * (1 - N.u) * N.b) := by
  obtain ⟨-, -, E3, -⟩ := numbers R
  have G := R.toGood
  have face : 0 < N.v * N.q - N.a * N.v * (1 - N.p) - N.u * N.q * (1 - N.b) := by linarith [R.face]
  have low : 0 < N.a * N.b - N.p * (1 - N.v) * N.a - N.q * (1 - N.u) * N.b := by linarith [G.low]
  exact add_pos (add_pos (add_pos (mul_pos (sub_pos.2 G.sum) (add_pos (mul_pos (mul_pos G.a G.v) G.p) (mul_pos (mul_pos G.u G.b) G.q)))
    (mul_pos G.c₁ face)) (mul_pos G.c₂ E3)) (mul_pos G.c₃ low)

theorem sides_X (R : Region N) : ∀ i : Fin 4, Side N ![N.p, N.q - N.a, -N.u] ![1, 0, 0] (![1, 3, 4, 2] i) (![1, 3, 4, 2] (i + 1)) := by
  obtain ⟨E1, E2, E3, E4, -⟩ := numbers R
  have G := R.toGood
  have face : 0 < N.v * N.q - N.a * N.v * (1 - N.p) - N.u * N.q * (1 - N.b) := by linarith [R.face]
  have low : 0 < N.a * N.b - N.p * (1 - N.v) * N.a - N.q * (1 - N.u) * N.b := by linarith [G.low]
  have uq := mul_pos G.u (sub_pos.2 R.q1)
  have s13 : Side N ![N.p, N.q - N.a, -N.u] ![1, 0, 0] 1 3 := by
    intro j j1 j2
    fin_cases j
    · left; refine lt_of_lt_of_eq E1 ?_; sidecalc
    · exact absurd rfl j1
    · left; refine lt_of_lt_of_eq E2 ?_; sidecalc
    · exact absurd rfl j2
    · left; refine lt_of_lt_of_eq E3 ?_; sidecalc
    · right; constructor
      · sidecalc
      · refine lt_of_lt_of_eq uq ?_; sidecalc
    · left; refine lt_of_lt_of_eq (tip_J R) ?_; sidecalc
  have s34 : Side N ![N.p, N.q - N.a, -N.u] ![1, 0, 0] 3 4 := by
    intro j j1 j2
    fin_cases j
    · left; refine lt_of_lt_of_eq face ?_; sidecalc
    · left; refine lt_of_lt_of_eq E3 ?_; sidecalc
    · left; refine lt_of_lt_of_eq low ?_; sidecalc
    · exact absurd rfl j1
    · exact absurd rfl j2
    · right; constructor
      · sidecalc
      · refine lt_of_lt_of_eq E4 ?_; sidecalc
    · left; refine lt_of_lt_of_eq (tip_Y R) ?_; sidecalc
  intro i
  fin_cases i
  exacts [s13, s34, side_YK R, side_KJ R]

theorem sides_Z (R : Region N) : ∀ i : Fin 4, Side N ![N.p, N.q - N.a, -N.u] ![-1, 0, 0] (![1, 5, 4, 2] i) (![1, 5, 4, 2] (i + 1)) := by
  obtain ⟨E1, E2, E3, E4, -⟩ := numbers R
  have G := R.toGood
  have face : 0 < N.v * N.q - N.a * N.v * (1 - N.p) - N.u * N.q * (1 - N.b) := by linarith [R.face]
  have low : 0 < N.a * N.b - N.p * (1 - N.v) * N.a - N.q * (1 - N.u) * N.b := by linarith [G.low]
  have uq := mul_pos G.u (sub_pos.2 R.q1)
  have s15 : Side N ![N.p, N.q - N.a, -N.u] ![-1, 0, 0] 1 5 := by
    intro j j1 j2
    fin_cases j
    · left; refine lt_of_lt_of_eq E1 ?_; sidecalc
    · exact absurd rfl j1
    · left; refine lt_of_lt_of_eq E2 ?_; sidecalc
    · right; constructor
      · sidecalc
      · refine lt_of_lt_of_eq uq ?_; sidecalc
    · left; refine lt_of_lt_of_eq E3 ?_; sidecalc
    · exact absurd rfl j2
    · left; refine lt_of_lt_of_eq (tip_J R) ?_; sidecalc
  have s54 : Side N ![N.p, N.q - N.a, -N.u] ![-1, 0, 0] 5 4 := by
    intro j j1 j2
    fin_cases j
    · left; refine lt_of_lt_of_eq face ?_; sidecalc
    · left; refine lt_of_lt_of_eq E3 ?_; sidecalc
    · left; refine lt_of_lt_of_eq low ?_; sidecalc
    · right; constructor
      · sidecalc
      · refine lt_of_lt_of_eq E4 ?_; sidecalc
    · exact absurd rfl j2
    · exact absurd rfl j1
    · left; refine lt_of_lt_of_eq (tip_Y R) ?_; sidecalc
  intro i
  fin_cases i
  exacts [s15, s54, side_YK R, side_KJ R]

/-! ## The view along the edge -/

/-- **The two outlines at the edge from `X` to `Z`.** `J`, `Y`, `K` have the same height in the direction `Z - X`. -/
theorem same_height (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (R : Region N) (hL : ¬ IsLocallyRupert (univ.image (pt N P))) :
    ⟪pt N P 1, vec P ![N.p, N.q - N.a, -N.u]⟫ = ⟪pt N P 2, vec P ![N.p, N.q - N.a, -N.u]⟫ ∧
      ⟪pt N P 4, vec P ![N.p, N.q - N.a, -N.u]⟫ = ⟪pt N P 2, vec P ![N.p, N.q - N.a, -N.u]⟫ := by
  obtain ⟨-, E2, -⟩ := numbers R
  have G := R.toGood
  have a1 := R.a1
  have u1 := R.u1
  have m : pt N P 5 - pt N P 3 = vec P ![N.p, N.q - N.a, -N.u] := by
    simp [pt, vec, Nums.e]; module
  have ne : ∃ i, (![N.p, N.q - N.a, -N.u] : Fin 3 → ℝ) i ≠ 0 := ⟨0, by simpa using G.p.ne'⟩
  have au : 0 < N.a + N.u - 1 := by linarith
  have au' : 0 < N.a + N.u - N.q := by linarith [R.q1]
  -- the denominator of the crossing
  obtain ⟨D, hD'⟩ : ∃ D, D = N.a * N.p * N.v + N.a * N.b + N.b * N.q * (N.u - 1) + N.p * (N.u - 1) := ⟨_, rfl⟩
  have D0 : 0 < D := by
    rw [hD']
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos (mul_pos (mul_pos G.a G.p) G.v) (mul_pos G.a G.b))
      (mul_nonneg (mul_pos G.b G.q).le (sub_nonneg.2 u1))) (mul_nonneg G.p.le (sub_nonneg.2 u1))
  have s1 : N.p * (N.a + N.u - 1) ≤ D := by
    have x : 0 ≤ N.p * N.v + N.b - N.p := by
      rcases le_or_gt 1 N.v with v | v
      · linarith [mul_nonneg G.p.le (sub_nonneg.2 v), G.b]
      · have := mul_le_mul_of_nonneg_right R.p1 (sub_pos.2 v).le
        linarith [R.bv]
    have y1 := mul_nonneg G.a.le x
    have y2 := mul_nonneg (mul_pos G.b G.q).le (sub_nonneg.2 u1)
    rw [hD']; linarith
  have t1 : N.p * (N.v - 1) + N.b * (N.a + N.u - N.q) ≤ D := by
    have pb : 0 ≤ N.p - N.b * (1 - N.q) := by
      have := mul_le_mul_of_nonneg_right R.b1 (sub_pos.2 R.q1).le
      linarith [G.pq]
    have y1 := mul_nonneg (mul_pos G.p G.v).le (sub_nonneg.2 a1)
    have y2 := mul_nonneg G.u.le pb
    rw [hD']; linarith
  have t0 : 0 ≤ N.p * (N.v - 1) + N.b * (N.a + N.u - N.q) := by
    have := mul_nonneg G.b.le (show 0 ≤ N.a + N.u - 1 by linarith)
    linarith [R.disc]
  have F := edge_perpendicular (x := pt N P) hL (A := 1) (B := 2) (C := 4) (v1 := 3) (v2 := 5) (by decide) (by decide)
    (m ▸ side_closure hD ne (sides_X R)) (m ▸ side_closure hD ne (sides_Z R))
    (s := N.p * (N.a + N.u - 1) / D) (t := (N.p * (N.v - 1) + N.b * (N.a + N.u - N.q)) / D) (l := N.b * (N.a + N.u - 1) / D)
    (div_nonneg E2.le D0.le) ((div_le_one D0).2 s1) ((div_le_one D0).2 t1) (div_pos (mul_pos G.b au) D0)
    (div_lt_div_of_pos_right (by linarith [R.disc]) D0) (by
      have D1 := D0.ne'
      ext i
      simp [pt, vec, Nums.e]
      field_simp
      rw [hD']
      ring)
  rwa [m] at F

/-! ## The cell with the outline `I K X Z` -/

/-- **One view of the closed cell `I K X Z`.** `vec P r` is a view with the outline `Z`, `X`, `K`, `I` whose turns have the signs of the turns at the
direction `X - Z`, or a limit of such views. If the linear function `(v - 1) r₀ - b (r₁ + r₂)` is positive, the solid is locally Rupert. -/
theorem star_of_view (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (R : Region N)
    (hw : vec P r ∈ closure {u | HasOutline (pt N P) u ![5, 3, 2, 0] ∧ ∀ i : Fin 4,
      0 ≤ det3 (pt N P (![5, 3, 2, 0] (i + 1)) - pt N P (![5, 3, 2, 0] i)) (pt N P (![5, 3, 2, 0] (i + 2)) - pt N P (![5, 3, 2, 0] (i + 1))) u *
        det3 (pt N P (![5, 3, 2, 0] (i + 1)) - pt N P (![5, 3, 2, 0] i)) (pt N P (![5, 3, 2, 0] (i + 2)) - pt N P (![5, 3, 2, 0] (i + 1))) (pt N P 3 - pt N P 5)})
    (g : 0 < r 0 * (N.v - 1) - N.b * (r 1 + r 2)) (hL : ¬ IsLocallyRupert (univ.image (pt N P))) : False := by
  have G := R.toGood
  have row := (consecutiveCornersOfAnOutline 7 1 (pt N P) ![5, 3, 2, 0] (by decide) hL (pt N P 3 - pt N P 5)).2 _ hw
  obtain ⟨h1, h4⟩ := same_height hD R hL
  have ne : ∃ i, (![N.p, N.q - N.a, -N.u] : Fin 3 → ℝ) i ≠ 0 := ⟨0, by simpa using G.p.ne'⟩
  have m : pt N P 3 - pt N P 5 = -vec P ![N.p, N.q - N.a, -N.u] := by
    simp [pt, vec, Nums.e]; module
  have W := real_inner_self_pos.2 (vec_ne hD ne)
  rw [m, inner_neg_right, inner_vec] at row
  rw [inner_vec] at W
  rw [pt1, pt2] at h1
  rw [pt4, pt2] at h4
  generalize vec P ![N.p, N.q - N.a, -N.u] = V at row W h1 h4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at W
  rw [h1] at row W
  -- the common height of `J`, `Y`, `K`
  have k : ⟪P 2, V⟫ < 0 := by
    by_contra! k
    have au : 0 ≤ N.a + N.u - 1 := by linarith [R.a1, R.u1]
    have x1 := mul_nonneg (add_nonneg R.disc.le (mul_nonneg G.b.le au)) k
    have x2 := mul_pos G.b W
    have e : N.b * (N.p * ⟪P 0, V⟫ + (N.q - N.a) * ⟪P 2, V⟫ + -N.u * ⟪P 2, V⟫)
        = -((N.p * (N.v - 1) + N.b * (1 - N.q) + N.b * (N.a + N.u - 1)) * ⟪P 2, V⟫) := by
      linear_combination N.p * h4
    linarith
  have x := mul_neg_of_pos_of_neg g k
  have y := mul_nonpos_of_nonneg_of_nonpos G.b.le (neg_nonneg.1 row)
  have e : N.b * (r 0 * ⟪P 0, V⟫ + r 1 * ⟪P 2, V⟫ + r 2 * ⟪P 2, V⟫) = -((r 0 * (N.v - 1) - N.b * (r 1 + r 2)) * ⟪P 2, V⟫) := by
    linear_combination r 0 * h4
  linarith

/-- **A view of the cell from the signs.** As `star_of_view`, if all tilts of `r` by a small multiple of `d` have the outline `Z`, `X`, `K`, `I`. -/
theorem star_of_side (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (R : Region N) (h : ∀ i : Fin 4, Side N r d (![5, 3, 2, 0] i) (![5, 3, 2, 0] (i + 1)))
    (g : 0 < r 0 * (N.v - 1) - N.b * (r 1 + r 2)) (hL : ¬ IsLocallyRupert (univ.image (pt N P))) : False := by
  have G := R.toGood
  have ne : ∃ i, r i ≠ 0 := by
    by_contra! z
    simp [z] at g
  -- the turns at the direction `X - Z`
  have z : ∀ i : Fin 4, 0 ≤ cdet (N.e (![5, 3, 2, 0] i)) (N.e (![5, 3, 2, 0] (i + 1))) (N.e (![5, 3, 2, 0] (i + 2))) (N.e 3 - N.e 5) := by
    have V : 0 ≤ N.a * (1 - N.p) + N.q * (N.u - 1) :=
      add_nonneg (mul_nonneg G.a.le (sub_nonneg.2 R.p1)) (mul_nonneg G.q.le (sub_nonneg.2 R.u1))
    intro i
    fin_cases i
    · refine le_of_eq ?_; symm; simp [cdet, Nums.e]; ring
    · refine le_of_le_of_eq V ?_; simp [cdet, Nums.e]; ring
    · refine le_of_le_of_eq V ?_; simp [cdet, Nums.e]; ring
    · refine le_of_eq ?_; symm; simp [cdet, Nums.e]; ring
  have m : pt N P 3 - pt N P 5 = vec P (N.e 3 - N.e 5) := by
    simp [pt, vec, Pi.sub_apply]; module
  have turn : ∀ (i j k : Fin 7) (s : Fin 3 → ℝ) (τ : ℝ), det3 (pt N P j - pt N P i) (pt N P k - pt N P j) (vec P r + τ • vec P s)
      = det3 (P 0) (P 1) (P 2) * (cdet (N.e i) (N.e j) (N.e k) r + τ * cdet (N.e i) (N.e j) (N.e k) s) := by
    intro i j k s τ
    simp only [pt, vec, det3, cdet, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have turn0 : ∀ (i j k : Fin 7) (s : Fin 3 → ℝ), det3 (pt N P j - pt N P i) (pt N P k - pt N P j) (vec P s)
      = det3 (P 0) (P 1) (P 2) * cdet (N.e i) (N.e j) (N.e k) s := by
    intro i j k s
    simp only [pt, vec, det3, cdet, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have next : ∀ i : Fin 4, (![5, 3, 2, 0] : Fin 4 → Fin 7) (i + 2) ≠ ![5, 3, 2, 0] i ∧ (![5, 3, 2, 0] : Fin 4 → Fin 7) (i + 2) ≠ ![5, 3, 2, 0] (i + 1) := by decide
  have pos := eventually_all.2 fun i => (h i _ (next i).1 (next i).2).ev
  refine star_of_view hD R (mem_closure_of_tendsto (tends _ (vec P d)) ?_) g hL
  filter_upwards [outline_ev hD ne h, pos] with τ o p
  refine ⟨o, fun i => ?_⟩
  rw [turn, m, turn0]
  have := mul_nonneg (mul_nonneg (mul_self_nonneg (det3 (P 0) (P 1) (P 2))) (p i).le) (z i)
  linear_combination this

/-! ## The view `Z - J` -/

/-- The outline `Z`, `X`, `K`, `I` next to the view `Z - J`. -/
theorem sides_cell (R : Region N) (q21 : (1 - (N.c₁ + N.c₂ + N.c₃)) * (1 - N.q) < N.c₂ * (N.p + N.q - 1))
    (n2 : N.a * N.p * (N.v - 1) < N.b * (N.u - 1) * (1 - N.q)) :
    ∀ i : Fin 4, Side N ![N.p, N.q - 1, 0] ![-1, 0, 1] (![5, 3, 2, 0] i) (![5, 3, 2, 0] (i + 1)) := by
  obtain ⟨E1, E2, E3, -⟩ := numbers R
  have G := R.toGood
  have pq := sub_pos.2 G.pq
  have q' := sub_pos.2 R.q1
  have a' := sub_nonneg.2 R.a1
  have u' := sub_nonneg.2 R.u1
  have J : 0 < N.u * (1 - N.q) + N.p * (N.a - 1) := add_pos_of_pos_of_nonneg (mul_pos G.u q') (mul_nonneg G.p.le a')
  have XI : 0 < N.a * N.p + (N.u - 1) * (1 - N.q) := add_pos_of_pos_of_nonneg (mul_pos G.a G.p) (mul_nonneg u' q'.le)
  have XY : 0 < N.b * (N.u - 1) * (1 - N.q) - N.a * N.p * (N.v - 1) := sub_pos.2 n2
  have KY := mul_pos (sub_pos.2 R.bv) q'
  have TX : 0 < (1 - (N.c₁ + N.c₂ + N.c₃)) * (N.a * N.p) + N.c₁ * (N.a * N.p + (N.u - 1) * (1 - N.q)) + N.c₂ * (N.p * (N.a + N.u - 1)) :=
    add_pos (add_pos (mul_pos (sub_pos.2 G.sum) (mul_pos G.a G.p)) (mul_pos G.c₁ XI)) (mul_pos G.c₂ E2)
  have TI := sub_pos.2 q21
  have s53 : Side N ![N.p, N.q - 1, 0] ![-1, 0, 1] 5 3 := by
    intro j j1 j2
    fin_cases j
    · left; refine lt_of_lt_of_eq E1 ?_; sidecalc
    · right; constructor
      · sidecalc
      · refine lt_of_lt_of_eq J ?_; sidecalc
    · left; refine lt_of_lt_of_eq E2 ?_; sidecalc
    · exact absurd rfl j2
    · left; refine lt_of_lt_of_eq E3 ?_; sidecalc
    · exact absurd rfl j1
    · left; refine lt_of_lt_of_eq (tip_J R) ?_; sidecalc
  have s32 : Side N ![N.p, N.q - 1, 0] ![-1, 0, 1] 3 2 := by
    intro j j1 j2
    fin_cases j
    · left; refine lt_of_lt_of_eq XI ?_; sidecalc
    · left; refine lt_of_lt_of_eq E2 ?_; sidecalc
    · exact absurd rfl j2
    · exact absurd rfl j1
    · left; refine lt_of_lt_of_eq XY ?_; sidecalc
    · left; refine lt_of_lt_of_eq E2 ?_; sidecalc
    · left; refine lt_of_lt_of_eq TX ?_; sidecalc
  have s20 : Side N ![N.p, N.q - 1, 0] ![-1, 0, 1] 2 0 := by
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j2
    · left; refine lt_of_lt_of_eq pq ?_; sidecalc
    · exact absurd rfl j1
    · left; refine lt_of_lt_of_eq XI ?_; sidecalc
    · left; refine lt_of_lt_of_eq KY ?_; sidecalc
    · left; refine lt_of_lt_of_eq pq ?_; sidecalc
    · left; refine lt_of_lt_of_eq TI ?_; sidecalc
  have s05 : Side N ![N.p, N.q - 1, 0] ![-1, 0, 1] 0 5 := by
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j1
    · right; constructor
      · sidecalc
      · refine lt_of_lt_of_eq pq ?_; sidecalc
    · left; refine lt_of_lt_of_eq pq ?_; sidecalc
    · left; refine lt_of_lt_of_eq E1 ?_; sidecalc
    · left; refine lt_of_lt_of_eq (mul_pos G.v pq) ?_; sidecalc
    · exact absurd rfl j2
    · left; refine lt_of_lt_of_eq (mul_pos G.c₃ pq) ?_; sidecalc
  intro i
  fin_cases i
  exacts [s53, s32, s20, s05]

/-- **The star at the edge from `X` to `Z`, in the coordinates.** -/
theorem star_core (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (R : Region N) (q21 : (1 - (N.c₁ + N.c₂ + N.c₃)) * (1 - N.q) < N.c₂ * (N.p + N.q - 1))
    (n2 : N.a * N.p * (N.v - 1) < N.b * (N.u - 1) * (1 - N.q)) (hL : ¬ IsLocallyRupert (univ.image (pt N P))) : False := by
  refine star_of_side hD R (sides_cell R q21 n2) ?_ hL
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination R.disc

/-! ## The statement for six points and a tip -/

/-- **Large entries `e01`, `e02`.** The solid has the points `P l`, the points `b l • P (l + 1) + g l • P (l + 2)` and the tip `∑ l, c l • P l`, with the
inequalities of the faces `hcl`. In the letters `a = b 0`, `u = g 0`, `b = g 1`, `v = b 1`, `p = b 2`, `q = g 2`: suppose that `1 ≤ a`, `1 ≤ u`, `b ≤ 1`,
`p ≤ 1`, `q < 1`, that `p (v - 1) + b (1 - q) > 0`, and that the three inequalities `h2`, `h3`, `h4` hold. Then the solid is locally Rupert. -/
theorem large_entries_star (P : Fin 3 → ℝ³) (b g c : Fin 3 → ℝ) (hP : LinearIndependent ℝ P) (h0 : ∀ l, 0 < b l ∧ 0 < g l)
    (hcl : ∀ l, b l * b (l + 1) * (1 - b (l + 2)) + g l * g (l + 2) * (1 - g (l + 1)) < b (l + 1) * g (l + 2))
    (hc : ∀ l, 0 < c l) (hs : ∑ l, c l < 1) (a1 : 1 ≤ b 0) (u1 : 1 ≤ g 0) (b1 : g 1 ≤ 1) (p1 : b 2 ≤ 1) (q1 : g 2 < 1)
    (h1 : 0 < b 2 * (b 1 - 1) + g 1 * (1 - g 2)) (h2 : (1 - ∑ l, c l) * b 2 < c 0 * (b 0 + g 0 - b 2 - g 2))
    (h3 : (1 - ∑ l, c l) * (1 - g 2) < c 1 * (b 2 + g 2 - 1)) (h4 : b 0 * b 2 * (b 1 - 1) < g 1 * (g 0 - 1) * (1 - g 2)) :
    IsLocallyRupert (univ.image P ∪ univ.image (fun l => b l • P (l + 1) + g l • P (l + 2)) ∪ {∑ l, c l • P l}) := by
  by_contra hL
  let N : Nums := ⟨b 0, g 1, g 0, b 1, b 2, g 2, c 0, c 1, c 2⟩
  obtain ⟨⟨r01, r02⟩, ⟨r12, r10⟩, r20, r21⟩ := sixPoints_coef (b := b) (g := g) hs.ne
  have Sh := shape_of (faces (fun l => (h0 l).1) (fun l => (h0 l).2) hcl hc hs)
  have hp := independent hP hs.ne
  have d01 : (0 : Fin 3) ≠ 1 := by decide
  have d12 : (1 : Fin 3) ≠ 2 := by decide
  have d02 : (0 : Fin 3) ≠ 2 := by decide
  have en : nums (tipRows b g c) c 0 1 2 = N := by simp only [nums, r01, r02, r12, r10, r20, r21, N]
  have eP : three (fun l => P l - ∑ m, c m • P m) c 0 1 2 = P := by
    funext l
    fin_cases l <;> exact sixPoints_from hs.ne _
  have G := good Sh hs d01 d12 d02
  have G' := (good Sh hs d02 d12.symm d01).pq
  have D := three_det hp Sh.c_pos hs d01 d12 d02
  rw [en] at G
  rw [eP] at D
  change 1 < coef (tipRows b g c) c 1 0 + coef (tipRows b g c) c 1 2 at G'
  rw [r10, r12] at G'
  have s3 : ∑ l, c l = c 0 + c 1 + c 2 := Fin.sum_univ_three c
  rw [s3] at h2 h3
  have f0 := hcl 0
  simp only [zero_add] at f0
  have R : Region N := ⟨G, a1, u1, b1, p1, q1, G', f0, h1, h2⟩
  refine star_core D R h3 h4 fun h => hL (EdgeShadowRules.of_tip hs.ne ?_)
  refine back Sh hs d01 d12 d02 ?_
  rwa [en, eP]

/-- An example: `a = 6 / 5`, `u = 2`, `v = 101 / 100`, `b = p = q = 4 / 5`, tip `(2 / 5, 2 / 5, 1 / 10)`. -/
theorem large_entries_star_example {P : Fin 3 → ℝ³} (hP : LinearIndependent ℝ P) :
    IsLocallyRupert (univ.image P ∪ univ.image (fun l => (![6 / 5, 101 / 100, 4 / 5] : Fin 3 → ℝ) l • P (l + 1) + (![2, 4 / 5, 4 / 5] : Fin 3 → ℝ) l • P (l + 2))
      ∪ {∑ l, (![2 / 5, 2 / 5, 1 / 10] : Fin 3 → ℝ) l • P l}) :=
  large_entries_star P _ _ _ hP (fun l => by fin_cases l <;> norm_num)
    (fun l => by fin_cases l <;> norm_num [Matrix.vecHead, Matrix.vecTail]) (fun l => by fin_cases l <;> norm_num)
    (by norm_num [Fin.sum_univ_three]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Fin.sum_univ_three]) (by norm_num [Fin.sum_univ_three]) (by norm_num)

end MinimalityExtra.LargeEntryStar
