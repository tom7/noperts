module

public import MinimalityExtra.TricappedHubEdgeTwoProducts
public import MinimalityExtra.TricappedSweepViews
public import MinimalityExtra.TricappedSideTurn
public import MinimalityExtra.PathInTheBasePlane

/-!
# Forced signs along an edge at the hub, for a tetrahedron with three caps

Let `l`, `m`, `w` be the vectors from the hub to `1`, `2`, `3`, and `L`, `M`, `W` the vectors from the hub to the caps `5`, `6`, `4`. Suppose `1 ≤
d₂`, `1 ≤ d₃`, `b₁₂ < d₁`, `b₁₃ < d₁`, `b₂₃ < d₂` (the last theorem also `1 < d₁`), and that the solid is not locally Rupert. Let `'` be the
projection perpendicular to `w`, and let `C = w - L` and `a = (C·v) C - (C·C) v` with `v = W - L`.

* `edge_row`: `w·(w - l) ≥ 0`, from a pentagon view next to the direction `w - l` of a base edge.
* `past_rows`: `m·v ≥ 0` and `w·v ≥ 0` for `v = -l + s m + t w`, where `s = d₂ / b₂₁` and `t = d₃ / b₃₁`.
* `signs_along_the_third_hub_edge`: `L'·M' < 0` and `L'·W' ≤ 0`.
* `inner_altitude_pos`: `w·a > 0`.
* `inner_altitude_neg`: if `1 < d₁`, then `(l - s m + (s - e₁) w)·a < 0`, where `e₁ = 1 - 1 / d₁`.
* `tricappedNotLocallyRupertForcesTwoSignsAlongTheThirdHubEdge`: the statement of `MinimalityExtra.lean` for the two signs.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront
  Minimality.TricappedSweep Minimality.NextToAHubEdge

namespace MinimalityExtra.TricappedSignsAlongAHubEdge

/-! ### Turns in coordinates -/

/-- The vector with the coordinates `a` in `l`, `m`, `w`. -/
noncomputable def vec (l m w : ℝ³) (a : ℝ × ℝ × ℝ) : ℝ³ := a.1 • l + a.2.1 • m + a.2.2 • w

def det3c (a b c : ℝ × ℝ × ℝ) : ℝ :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1) * c.1 + (a.2.2 * b.1 - a.1 * b.2.2) * c.2.1 + (a.1 * b.2.1 - a.2.1 * b.1) * c.2.2

def dotc (a b : ℝ × ℝ × ℝ) : ℝ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

theorem det3_vec (l m w : ℝ³) (a b c : ℝ × ℝ × ℝ) : det3 (vec l m w a) (vec l m w b) (vec l m w c) = det3c a b c * det3 l m w := by
  simp only [vec, det3c, det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- A turn has the same sign in the views `u` and `z`, if it is a multiple of a linear form that is nonnegative on both. -/
theorem same_turn {l m w o a b c u z : ℝ³} {A B C U Z : ℝ × ℝ × ℝ} (F : ℝ × ℝ × ℝ) (k : ℝ) (ha : a - o = vec l m w A) (hb : b - o = vec l m w B)
    (hc : c - o = vec l m w C) (hu : u = vec l m w U) (hz : z = vec l m w Z) (e : ∀ ξ, det3c (B - A) (C - B) ξ = k * dotc F ξ)
    (h1 : 0 ≤ dotc F U) (h2 : 0 ≤ dotc F Z) : 0 ≤ det3 (b - a) (c - b) u * det3 (b - a) (c - b) z := by
  have d : ∀ {p q : ℝ³} {P Q : ℝ × ℝ × ℝ}, p - o = vec l m w P → q - o = vec l m w Q → q - p = vec l m w (Q - P) := by
    intro p q P Q hp hq
    rw [show q - p = (q - o) - (p - o) by abel, hp, hq]
    simp only [vec, Prod.fst_sub, Prod.snd_sub]; module
  rw [d ha hb, d hb hc, hu, hz, det3_vec, det3_vec, e, e]
  have := mul_nonneg (mul_self_nonneg (k * det3 l m w)) (mul_nonneg h1 h2)
  linear_combination this

/-- The row of an outline: If no turn has opposite signs in the views `u` and `z`, then `u·z` is not negative. -/
theorem outline_row {x : Fin 7 → ℝ³} {u z : ℝ³} (hN : ¬ IsLocallyRupert (univ.image x)) {k : ℕ} (r : Fin (k + 3) → Fin 7)
    (hr : Function.Injective r) (hO : HasOutline x u r)
    (ht : ∀ i, 0 ≤ det3 (x (r (i + 1)) - x (r i)) (x (r (i + 2)) - x (r (i + 1))) u *
      det3 (x (r (i + 1)) - x (r i)) (x (r (i + 2)) - x (r (i + 1))) z) : 0 ≤ ⟪u, z⟫ :=
  (consecutiveCornersOfAnOutline 7 k x r hr hN z).2 u (subset_closure ⟨hO, ht⟩)

/-! ### The corners in coordinates -/

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g : ℝ³}

/-- The ratios of the numbers of the caps. -/
structure Ratios (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (p q s r t T P D R : ℝ) : Prop where
  s0 : 0 < s
  t0 : 0 < t
  r0 : 0 < r
  r1 : r < 1
  sp : s < p
  tq : t < q
  tT : t < r * T
  P0 : 0 < P
  D0 : 0 < D
  R0 : 0 < R
  eP : P = p + q - (1 - 1 / d 1)
  eD : D = 1 - s + s * r + s * (1 - (1 - 1 / d 2))
  eR : R = 1 + T - t + t * (1 - (1 - 1 / d 3))
  b12 : b 1 2 = p * d 1
  b13 : b 1 3 = q * d 1
  b21 : d 2 = s * b 2 1
  b31 : d 3 = t * b 3 1

theorem exists_ratios (F : Frame x d b e f g) (h23 : b 2 3 < d 2) : ∃ p q s r t T P D R, Ratios d b p q s r t T P D R ∧
    x 0 - x 0 = vec (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) (0, 0, 0) ∧
    x 1 - x 0 = vec (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) (1, 0, 0) ∧
    x 2 - x 0 = vec (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) (0, 1, 0) ∧
    x 3 - x 0 = vec (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) (0, 0, 1) ∧
    x 4 - x 0 = vec (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) (1 / R, T / R, -t / R) ∧
    x 5 - x 0 = vec (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) (-1 / P, p / P, q / P) ∧
    x 6 - x 0 = vec (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) (1 / D, -s / D, s * r / D) := by
  have H := F.T
  have d1 := H.ci.d0
  have d2 := H.cj.d0
  have d3 := H.ck.d0
  have b21 := H.cj.b0
  have b31 := H.ck.b0
  have b23 := H.cj.b1
  have D1 : 0 < 1 - d 1 + b 1 2 + b 1 3 := H.ci.D0
  have D2 : 0 < 1 - d 2 + b 2 1 + b 2 3 := H.cj.D0
  have D3 : 0 < 1 - d 3 + b 3 1 + b 3 2 := H.ck.D0
  have n1 := d1.ne'
  have n2 := d2.ne'
  have n3 := d3.ne'
  have m2 := b21.ne'
  have m3 := b31.ne'
  refine ⟨b 1 2 / d 1, b 1 3 / d 1, d 2 / b 2 1, b 2 3 / d 2, d 3 / b 3 1, b 3 2 / b 3 1, (1 - d 1 + b 1 2 + b 1 3) / d 1,
    (1 - d 2 + b 2 1 + b 2 3) / b 2 1, (1 - d 3 + b 3 1 + b 3 2) / b 3 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨div_pos d2 b21, div_pos d3 b31, div_pos b23 d2, (div_lt_one d2).2 h23, ?_, ?_, ?_, div_pos D1 d1, div_pos D2 b21,
      div_pos D3 b31, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [div_lt_div_iff₀ b21 d1]; linarith [H.ij]
    · rw [div_lt_div_iff₀ b31 d1]; linarith [H.ik]
    · rw [div_mul_div_comm, div_lt_div_iff₀ b31 (mul_pos d2 b31)]
      have := mul_lt_mul_of_pos_right H.jk b31
      linear_combination this
    all_goals field_simp
    all_goals ring
  · simp [vec]
  · simp [vec]
  · simp [vec]
  · simp [vec]
  · have h : x 4 - x 0 = (1 - d 3 + b 3 1 + b 3 2)⁻¹ • (-(d 3) • (x 3 - x 0) + b 3 1 • (x 1 - x 0) + b 3 2 • (x 2 - x 0)) :=
      (eq_inv_smul_iff₀ D3.ne').2 H.ck.eq
    have n := D3.ne'
    rw [h]; simp only [vec]; match_scalars <;> field_simp; ring
  · have h : x 5 - x 0 = (1 - d 1 + b 1 2 + b 1 3)⁻¹ • (-(d 1) • (x 1 - x 0) + b 1 2 • (x 2 - x 0) + b 1 3 • (x 3 - x 0)) :=
      (eq_inv_smul_iff₀ D1.ne').2 H.ci.eq
    have n := D1.ne'
    rw [h]; simp only [vec]; match_scalars <;> field_simp
  · have h : x 6 - x 0 = (1 - d 2 + b 2 1 + b 2 3)⁻¹ • (-(d 2) • (x 2 - x 0) + b 2 1 • (x 1 - x 0) + b 2 3 • (x 3 - x 0)) :=
      (eq_inv_smul_iff₀ D2.ne').2 H.cj.eq
    have n := D2.ne'
    rw [h]; simp only [vec]; match_scalars <;> field_simp; ring

theorem coords_vec (F : Frame x d b e f g) (a : ℝ × ℝ × ℝ) :
    ⟪e, vec (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) a⟫ = a.1 ∧ ⟪f, vec (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) a⟫ = a.2.1 ∧
      ⟪g, vec (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) a⟫ = a.2.2 := by
  simp only [vec, inner_add_right, real_inner_smul_right, F.e1, F.e2, F.e3, F.f1, F.f2, F.f3, F.g1, F.g2, F.g3]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The folds: `s < 1` and `h < 1`. -/
theorem larger (H : Tent x d b 1 2 3 5 6 4) (e12 : b 1 2 < d 1) (e23 : b 2 3 < d 2) : d 2 < b 2 1 ∧ d 3 < b 3 2 := by
  constructor
  · exact lt_of_mul_lt_mul_left (H.ij.trans_le (mul_le_mul_of_nonneg_right e12.le H.cj.b0.le)) H.ci.d0.le
  · exact lt_of_mul_lt_mul_left (H.jk.trans_le (mul_le_mul_of_nonneg_right e23.le H.ck.b1.le)) H.cj.d0.le

/-! ### The pentagon next to a base edge -/

/-- **The angle at the edge.** `w·(w - l)` is not negative. -/
theorem edge_row (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (c2 : 1 ≤ d 2)
    (h13 : b 1 3 < d 1) (h23 : b 2 3 < d 2) : 0 ≤ ⟪x 3 - x 0, (x 3 - x 0) - (x 1 - x 0)⟫ := by
  obtain ⟨p, q, s, r, t, T, P, D, R, K, v0, v1, v2, v3, v4, v5, v6⟩ := exists_ratios F h23
  have d1 := F.T.ci.d0
  have d3 := F.T.ck.d0
  have s0 := K.s0
  have r0 := K.r0
  have q1 : q < 1 := by
    have := K.b13 ▸ h13
    exact lt_of_mul_lt_mul_right (by rwa [one_mul]) d1.le
  have q0 : 0 < q := K.t0.trans K.tq
  have t1 : t < 1 := K.tq.trans q1
  have d31 : d 3 < b 3 1 := by
    have := mul_lt_mul_of_pos_right t1 F.T.ck.b0
    rw [one_mul, ← K.b31] at this; exact this
  have e1 : 0 < 1 - (1 - 1 / d 1) := by rw [sub_sub_cancel]; exact one_div_pos.2 d1
  have e2 : 0 < 1 - (1 - 1 / d 2) := by rw [sub_sub_cancel]; exact one_div_pos.2 (by linarith)
  set l := x 1 - x 0 with hl
  set m := x 2 - x 0 with hm
  set w := x 3 - x 0 with hw
  set u := fun ε : ℝ => vec l m w (-1, ε, 1 + ε) with hu
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ⟪u ε, w⟫ := by
    filter_upwards [self_mem_nhdsWithin, ev0 (f := fun ε => b 1 2 - d 1 * ε) (by fun_prop) (by simpa using F.T.ci.b0),
      ev0 (f := fun ε => d 2 - b 2 1 * ε) (by fun_prop) (by simpa using F.T.cj.d0),
      ev0 (f := fun ε => 1 + ε - 2 * d 3 * ε) (by fun_prop) (by simp),
      ev0 (f := fun ε => s * (q + r * p) + p - s + ε * (p - s - q - s * r)) (by fun_prop)
        (by have := mul_pos s0 (add_pos q0 (mul_pos r0 (s0.trans K.sp))); simp; linarith [K.sp])] with ε ε0 a1 a2 a3 a4
    replace ε0 : 0 < ε := ε0
    have c := coords_vec F (-1, ε, 1 + ε)
    have Fc := faces_at (u := u ε) (y1 := 1) (y2 := -ε) (y3 := -(1 + ε)) hS F c.1 (by rw [neg_neg]; exact c.2.1)
      (by rw [neg_neg]; exact c.2.2)
    have F036 : Front x {0, 3, 6} (u ε) := by
      obtain ⟨-, -, -, s4, -⟩ := F.signs
      refine front_of (hS {0, 3, 6} (by decide)) (q := d 2 * 1 + b 2 1 * -ε) (fun n hn => ?_) (by linarith)
      obtain ⟨k, k0, hk⟩ := s4 n hn
      exact ⟨k, k0, by rw [hk (u ε), c.1, c.2.1]; ring⟩
    have F035 : Front x {0, 3, 5} (u ε) := Fc.p035 (by linarith)
    have B025 : Back x {0, 2, 5} (u ε) := Fc.n025 (by linarith [mul_pos d1 ε0])
    have B016 : Back x {0, 1, 6} (u ε) := Fc.n016 (by
      linarith [mul_pos F.T.cj.d0 (show 0 < 1 + ε by linarith), mul_pos F.T.cj.b1 ε0])
    have F123 : Front x {1, 2, 3} (u ε) := Fc.f123 (by linarith)
    have F235 : Front x {2, 3, 5} (u ε) := Fc.p235 (by linarith [mul_pos d1 ε0])
    have F136 : Front x {1, 3, 6} (u ε) := Fc.p136 (by linarith [mul_nonneg (show 0 ≤ d 2 - 1 by linarith) ε0.le])
    have B124 : Back x {1, 2, 4} (u ε) := Fc.n124 (by linarith)
    have U0 : u ε ≠ 0 := fun h => by
      have := c.1
      rw [show vec l m w (-1, ε, 1 + ε) = u ε from rfl, h, inner_zero_right] at this
      norm_num at this
    refine outline_row hN (k := 2) ![0, 5, 2, 1, 6] (by decide) ⟨U0, fun i => ?_⟩ (fun i => ?_)
    · have S1 : Side x (u ε) 0 5 := edge F035 B025 0 5
      have S2 : Side x (u ε) 5 2 := edge F235 B025 5 2
      have S3 : Side x (u ε) 2 1 := edge F123 B124 2 1
      have S4 : Side x (u ε) 1 6 := edge F136 B016 1 6
      have S5 : Side x (u ε) 6 0 := edge F036 B016 6 0
      fin_cases i
      exacts [S1, S2, S3, S4, S5]
    · have P0 := K.P0.ne'
      have D0 := K.D0.ne'
      have hw' : w = vec l m w (0, 0, 1) := v3
      have hD := K.eD
      have hP := K.eP
      have ps : 0 < p - s := sub_pos.2 K.sp
      have t1' : 0 ≤ dotc (q, 0, 1) (-1, ε, 1 + ε) := by simp only [dotc]; linarith
      have T1 : 0 ≤ det3 (x 5 - x 0) (x 2 - x 5) (u ε) * det3 (x 5 - x 0) (x 2 - x 5) w :=
        same_turn (q, 0, 1) (-1 / P) v0 v5 v2 rfl hw' (fun ξ => by
          simp only [det3c, dotc, Prod.fst_sub, Prod.snd_sub]; generalize 1 - 1 / d 1 = i at hP ⊢; subst hP; field_simp; ring) t1' (by simp [dotc])
      have T2 : 0 ≤ det3 (x 2 - x 5) (x 1 - x 2) (u ε) * det3 (x 2 - x 5) (x 1 - x 2) w := by
        have a : 0 ≤ 1 + q - (1 - 1 / d 1) := by linarith
        refine same_turn (q, q, 1 + q - (1 - 1 / d 1)) (-1 / P) v5 v2 v1 rfl hw' (fun ξ => ?_) ?_ (by simpa [dotc] using a)
        · simp only [det3c, dotc, Prod.fst_sub, Prod.snd_sub]; generalize 1 - 1 / d 1 = i at hP ⊢; subst hP; field_simp; ring
        · simp only [dotc]
          linarith [mul_nonneg q0.le ε0.le, mul_nonneg a ε0.le]
      have T3 : 0 ≤ det3 (x 1 - x 2) (x 6 - x 1) (u ε) * det3 (x 1 - x 2) (x 6 - x 1) w := by
        have a : 0 ≤ r + (1 - (1 - 1 / d 2)) := by linarith
        refine same_turn (r, r, r + (1 - (1 - 1 / d 2))) (-s / D) v2 v1 v6 rfl hw' (fun ξ => ?_) ?_ (by simpa [dotc] using a)
        · simp only [det3c, dotc, Prod.fst_sub, Prod.snd_sub]; generalize 1 - 1 / d 2 = i at hD ⊢; subst hD; field_simp; ring
        · simp only [dotc]
          linarith [mul_nonneg r0.le ε0.le, mul_nonneg a ε0.le]
      have T4 : 0 ≤ det3 (x 6 - x 1) (x 0 - x 6) (u ε) * det3 (x 6 - x 1) (x 0 - x 6) w :=
        same_turn (0, r, 1) (-s / D) v1 v6 v0 rfl hw' (fun ξ => by
          simp only [det3c, dotc, Prod.fst_sub, Prod.snd_sub]; field_simp; ring)
          (by simp only [dotc]; linarith [mul_nonneg r0.le ε0.le]) (by simp [dotc])
      have T5 : 0 ≤ det3 (x 0 - x 6) (x 5 - x 0) (u ε) * det3 (x 0 - x 6) (x 5 - x 0) w :=
        same_turn (-(s * (q + r * p)), -(q + s * r), p - s) (-1 / (D * P)) v6 v0 v5 rfl hw' (fun ξ => by
          simp only [det3c, dotc, Prod.fst_sub, Prod.snd_sub]; field_simp; ring)
          (by simp only [dotc]; linear_combination a4.le) (by simpa [dotc] using ps.le)
      fin_cases i
      exacts [T1, T2, T3, T4, T5]
  have c : Continuous fun ε => ⟪u ε, w⟫ := by simp only [hu, vec]; fun_prop
  have k := lim0 c key
  have e0 : u 0 = w - l := by simp only [hu, vec]; module
  rwa [e0, real_inner_comm] at k

/-! ### The views past the base plane -/

/-- **The two rows past the base plane.** In the view `-l + s m + t w`, where `s = d₂ / b₂₁` and `t = d₃ / b₃₁`, the corners `2` and `3`
are not below the hub. -/
theorem past_rows (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (c2 : 1 ≤ d 2) (c3 : 1 ≤ d 3)
    (h23 : b 2 3 < d 2) (fold : 1 ≤ d 2 / b 2 1 + d 3 / b 3 1) (z : ℝ³) (hz : z = x 2 - x 0 ∨ z = x 3 - x 0) :
    0 ≤ ⟪-(x 1 - x 0) + (d 2 / b 2 1) • (x 2 - x 0) + (d 3 / b 3 1) • (x 3 - x 0), z⟫ := by
  obtain ⟨p, q, s, r, t, T, P, D, R, K, v0, v1, v2, v3, v4, -, v6⟩ := exists_ratios F h23
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have d3 := F.T.ck.d0
  have es : d 2 / b 2 1 = s := by rw [K.b21, mul_div_assoc, div_self F.T.cj.b0.ne', mul_one]
  have et : d 3 / b 3 1 = t := by rw [K.b31, mul_div_assoc, div_self F.T.ck.b0.ne', mul_one]
  rw [es, et] at fold ⊢
  have s0 := K.s0
  have t0 := K.t0
  have r0 := K.r0
  have e2 : 0 ≤ 1 - 1 / d 2 := sub_nonneg.2 ((div_le_one d2).2 c2)
  have e3 : 0 ≤ 1 - 1 / d 3 := sub_nonneg.2 ((div_le_one d3).2 c3)
  have e2' : 0 < 1 - (1 - 1 / d 2) := by rw [sub_sub_cancel]; exact one_div_pos.2 d2
  have e3' : 0 < 1 - (1 - 1 / d 3) := by rw [sub_sub_cancel]; exact one_div_pos.2 d3
  set l := x 1 - x 0 with hl
  set m := x 2 - x 0 with hm
  set w := x 3 - x 0 with hw
  obtain ⟨Z, hZ, z1, z2, z3⟩ : ∃ Z, z = vec l m w Z ∧ Z.1 = 0 ∧ 0 ≤ Z.2.1 ∧ 0 ≤ Z.2.2 := by
    rcases hz with h | h
    · exact ⟨(0, 1, 0), h.trans v2, rfl, zero_le_one, le_rfl⟩
    · exact ⟨(0, 0, 1), h.trans v3, rfl, le_rfl, zero_le_one⟩
  have good : ∀ F1 F2 F3 : ℝ, 0 ≤ F2 → 0 ≤ F3 → 0 ≤ dotc (F1, F2, F3) Z := fun F1 F2 F3 h2 h3 => by
    simp only [dotc, z1, mul_zero, zero_add]
    exact add_nonneg (mul_nonneg h2 z2) (mul_nonneg h3 z3)
  set u := fun ε : ℝ => vec l m w (-1, s + ε, t + ε) with hu
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ⟪u ε, z⟫ := by
    have sp : s * d 1 < b 1 2 := by rw [K.b12]; exact mul_lt_mul_of_pos_right K.sp d1
    have tq : t * d 1 < b 1 3 := by rw [K.b13]; exact mul_lt_mul_of_pos_right K.tq d1
    filter_upwards [self_mem_nhdsWithin, ev0 (f := fun ε => b 1 2 - d 1 * (s + ε)) (by fun_prop) (by simp; linarith),
      ev0 (f := fun ε => b 1 3 - d 1 * (t + ε)) (by fun_prop) (by simp; linarith),
      SideWall.eventually_ne (A := -s + d 2 * (s + t - 1)) (B := 2 * d 2 - 1) (Or.inr (by linarith)),
      SideWall.eventually_ne (A := -t + d 3 * (s + t - 1)) (B := 2 * d 3 - 1) (Or.inr (by linarith))] with ε ε0 a1 a2 a3 a4
    replace ε0 : 0 < ε := ε0
    have c := coords_vec F (-1, s + ε, t + ε)
    have Fc := faces_at (u := u ε) (y1 := 1) (y2 := -(s + ε)) (y3 := -(t + ε)) hS F c.1 (by rw [neg_neg]; exact c.2.1)
      (by rw [neg_neg]; exact c.2.2)
    have F035 : Front x {0, 3, 5} (u ε) := Fc.p035 (by linarith)
    have F025 : Front x {0, 2, 5} (u ε) := Fc.p025 (by linarith)
    have B036 : Back x {0, 3, 6} (u ε) := Fc.n036 (by
      have : d 2 = s * b 2 1 := K.b21
      linarith [mul_pos F.T.cj.b0 ε0])
    have B016 : Back x {0, 1, 6} (u ε) := Fc.n016 (by
      linarith [mul_pos d2 (show 0 < t + ε by linarith), mul_pos F.T.cj.b1 (show 0 < s + ε by linarith)])
    have B024 : Back x {0, 2, 4} (u ε) := Fc.n024 (by
      have : d 3 = t * b 3 1 := K.b31
      linarith [mul_pos F.T.ck.b0 ε0])
    have B014 : Back x {0, 1, 4} (u ε) := Fc.n014 (by
      linarith [mul_pos d3 (show 0 < s + ε by linarith), mul_pos F.T.ck.b1 (show 0 < t + ε by linarith)])
    have F123 : Front x {1, 2, 3} (u ε) := Fc.f123 (by linarith)
    have U0 : u ε ≠ 0 := fun h => by
      have := c.1
      rw [show vec l m w (-1, s + ε, t + ε) = u ε from rfl, h, inner_zero_right] at this
      norm_num at this
    have D0 := K.D0.ne'
    have R0 := K.R0.ne'
    have hD := K.eD
    have hR := K.eR
    have hz' := hZ
    have T203 : 0 ≤ det3 (x 0 - x 2) (x 3 - x 0) (u ε) * det3 (x 0 - x 2) (x 3 - x 0) z :=
      same_turn (-1, 0, 0) 1 v2 v0 v3 rfl hz' (fun ξ => by simp only [det3c, dotc, Prod.fst_sub, Prod.snd_sub]; ring)
        (by simp [dotc]) (good (-1) 0 0 le_rfl le_rfl)
    have T036 : 0 < -1 + (1 - 1 / d 2) * (s + ε) + (t + ε) → 0 ≤ det3 (x 3 - x 0) (x 6 - x 3) (u ε) * det3 (x 3 - x 0) (x 6 - x 3) z :=
      fun _ => same_turn (s, 1, 0) (1 / D) v0 v3 v6 rfl hz' (fun ξ => by
        simp only [det3c, dotc, Prod.fst_sub, Prod.snd_sub]; field_simp; ring)
        (by simp only [dotc]; linarith) (good _ _ _ zero_le_one le_rfl)
    have T036' : 0 ≤ det3 (x 3 - x 0) (x 6 - x 3) (u ε) * det3 (x 3 - x 0) (x 6 - x 3) z :=
      same_turn (s, 1, 0) (1 / D) v0 v3 v6 rfl hz' (fun ξ => by
        simp only [det3c, dotc, Prod.fst_sub, Prod.snd_sub]; field_simp; ring)
        (by simp only [dotc]; linarith) (good _ _ _ zero_le_one le_rfl)
    have T031 : 0 ≤ det3 (x 3 - x 0) (x 1 - x 3) (u ε) * det3 (x 3 - x 0) (x 1 - x 3) z :=
      same_turn (0, 1, 0) 1 v0 v3 v1 rfl hz' (fun ξ => by simp only [det3c, dotc, Prod.fst_sub, Prod.snd_sub]; ring)
        (by simp only [dotc]; linarith) (good _ _ _ zero_le_one le_rfl)
    have T361 : 0 < -1 + (1 - 1 / d 2) * (s + ε) + (t + ε) → 0 ≤ det3 (x 6 - x 3) (x 1 - x 6) (u ε) * det3 (x 6 - x 3) (x 1 - x 6) z :=
      fun h => same_turn (1, 1 - 1 / d 2, 1) (s / D) v3 v6 v1 rfl hz' (fun ξ => by
        simp only [det3c, dotc, Prod.fst_sub, Prod.snd_sub]; generalize 1 - 1 / d 2 = i at hD ⊢; subst hD; field_simp; ring)
        (by simp only [dotc]; linarith) (good _ _ _ e2 zero_le_one)
    have low : ∀ n1 n2 n3 : ℝ, 0 ≤ n1 → n1 ≤ n2 → n1 ≤ n3 → 0 ≤ dotc (n1, n2, n3) (-1, s + ε, t + ε) := fun n1 n2 n3 h1 h2 h3 => by
      simp only [dotc]
      linarith [mul_nonneg h1 (show 0 ≤ s + t + 2 * ε - 1 by linarith), mul_nonneg (sub_nonneg.2 h2) (show 0 ≤ s + ε by linarith),
        mul_nonneg (sub_nonneg.2 h3) (show 0 ≤ t + ε by linarith)]
    have rT : 0 ≤ r * T - t := by linarith [K.tT]
    have T0 : 0 < T := pos_of_mul_pos_right (t0.trans K.tT) r0.le
    have T614 : 0 ≤ det3 (x 1 - x 6) (x 4 - x 1) (u ε) * det3 (x 1 - x 6) (x 4 - x 1) z := by
      set n2 := r * (T - t * (1 - 1 / d 3)) + t * (r - (1 - 1 / d 2)) with hn2
      set n3 := (r - (1 - 1 / d 2)) * T + (T - t * (1 - 1 / d 3)) with hn3
      have a2 : r * T - t ≤ n2 := by
        have : 0 ≤ t * (r * (1 - (1 - 1 / d 3)) + (1 - (1 - 1 / d 2))) :=
          mul_nonneg t0.le (add_nonneg (mul_nonneg r0.le e3'.le) e2'.le)
        rw [hn2]; linear_combination this
      have a3 : r * T - t ≤ n3 := by
        have : 0 ≤ (1 - (1 - 1 / d 2)) * T + t * (1 - (1 - 1 / d 3)) :=
          add_nonneg (mul_nonneg e2'.le T0.le) (mul_nonneg t0.le e3'.le)
        rw [hn3]; linear_combination this
      exact same_turn (r * T - t, n2, n3) (s / (D * R)) v6 v1 v4 rfl hz' (fun ξ => by
        simp only [det3c, dotc, Prod.fst_sub, Prod.snd_sub, hn2, hn3]; generalize 1 - 1 / d 2 = i at hD ⊢
        generalize 1 - 1 / d 3 = j at hR ⊢; subst hD hR
        field_simp; ring)
        (low _ _ _ rT a2 a3) (good _ _ _ (rT.trans a2) (rT.trans a3))
    have T612 : 0 ≤ det3 (x 1 - x 6) (x 2 - x 1) (u ε) * det3 (x 1 - x 6) (x 2 - x 1) z := by
      have a : r ≤ 1 + r - (1 - 1 / d 2) := by linarith
      exact same_turn (r, r, 1 + r - (1 - 1 / d 2)) (s / D) v6 v1 v2 rfl hz' (fun ξ => by
        simp only [det3c, dotc, Prod.fst_sub, Prod.snd_sub]; generalize 1 - 1 / d 2 = i at hD ⊢; subst hD; field_simp; ring)
        (low _ _ _ r0.le le_rfl a) (good _ _ _ r0.le (r0.le.trans a))
    have T314 : 0 ≤ det3 (x 1 - x 3) (x 4 - x 1) (u ε) * det3 (x 1 - x 3) (x 4 - x 1) z := by
      have a : T ≤ T + t * (1 - (1 - 1 / d 3)) := le_add_of_nonneg_right (mul_nonneg t0.le e3'.le)
      exact same_turn (T, T + t * (1 - (1 - 1 / d 3)), T) (1 / R) v3 v1 v4 rfl hz' (fun ξ => by
        simp only [det3c, dotc, Prod.fst_sub, Prod.snd_sub]; generalize 1 - 1 / d 3 = j at hR ⊢; subst hR; field_simp; ring)
        (low _ _ _ T0.le a le_rfl) (good _ _ _ (T0.le.trans a) T0.le)
    have T312 : 0 ≤ det3 (x 1 - x 3) (x 2 - x 1) (u ε) * det3 (x 1 - x 3) (x 2 - x 1) z :=
      same_turn (1, 1, 1) 1 v3 v1 v2 rfl hz' (fun ξ => by simp only [det3c, dotc, Prod.fst_sub, Prod.snd_sub]; ring)
        (low _ _ _ zero_le_one le_rfl le_rfl) (good _ _ _ zero_le_one zero_le_one)
    have T142 : 0 < -1 + (s + ε) + (1 - 1 / d 3) * (t + ε) →
        0 ≤ det3 (x 4 - x 1) (x 2 - x 4) (u ε) * det3 (x 4 - x 1) (x 2 - x 4) z :=
      fun h => same_turn (1, 1, 1 - 1 / d 3) (t / R) v1 v4 v2 rfl hz' (fun ξ => by
        simp only [det3c, dotc, Prod.fst_sub, Prod.snd_sub]; generalize 1 - 1 / d 3 = j at hR ⊢; subst hR; field_simp; ring)
        (by simp only [dotc]; linarith) (good _ _ _ zero_le_one e3)
    have T420 : 0 ≤ det3 (x 2 - x 4) (x 0 - x 2) (u ε) * det3 (x 2 - x 4) (x 0 - x 2) z :=
      same_turn (t, 0, 1) (1 / R) v4 v2 v0 rfl hz' (fun ξ => by
        simp only [det3c, dotc, Prod.fst_sub, Prod.snd_sub]; field_simp; ring)
        (by simp only [dotc]; linarith) (good _ _ _ le_rfl zero_le_one)
    have T120 : 0 ≤ det3 (x 2 - x 1) (x 0 - x 2) (u ε) * det3 (x 2 - x 1) (x 0 - x 2) z :=
      same_turn (0, 0, 1) 1 v1 v2 v0 rfl hz' (fun ξ => by simp only [det3c, dotc, Prod.fst_sub, Prod.snd_sub]; ring)
        (by simp only [dotc]; linarith) (good _ _ _ le_rfl zero_le_one)
    -- the four outlines
    have S03 : Side x (u ε) 0 3 := edge F035 B036 0 3
    have S20 : Side x (u ε) 2 0 := edge F025 B024 2 0
    have six : 0 < -1 + (1 - 1 / d 2) * (s + ε) + (t + ε) → Side x (u ε) 3 6 ∧ Side x (u ε) 6 1 := fun h => by
      have F136 : Front x {1, 3, 6} (u ε) := Fc.p136 (by
        have := mul_pos d2 h
        have k : d 2 * (1 - 1 / d 2) = d 2 - 1 := by rw [mul_sub, mul_one, mul_one_div_cancel d2.ne']
        linear_combination this + (s + ε) * k)
      exact ⟨edge F136 B036 3 6, edge F136 B016 6 1⟩
    have nosix : ¬ 0 < -1 + (1 - 1 / d 2) * (s + ε) + (t + ε) → Side x (u ε) 3 1 := fun h => by
      have k : d 2 * (1 - 1 / d 2) = d 2 - 1 := by rw [mul_sub, mul_one, mul_one_div_cancel d2.ne']
      have le : -(s + ε) - d 2 * (1 + -(s + ε) + -(t + ε)) ≤ 0 := by
        have := mul_nonpos_of_nonneg_of_nonpos d2.le (not_lt.1 h)
        linear_combination this - (s + ε) * k
      have B136 : Back x {1, 3, 6} (u ε) := Fc.n136 (lt_of_le_of_ne le fun h => a3 (by linear_combination h))
      exact edge F123 B136 3 1
    have four : 0 < -1 + (s + ε) + (1 - 1 / d 3) * (t + ε) → Side x (u ε) 1 4 ∧ Side x (u ε) 4 2 := fun h => by
      have F124 : Front x {1, 2, 4} (u ε) := Fc.p124 (by
        have := mul_pos d3 h
        have k : d 3 * (1 - 1 / d 3) = d 3 - 1 := by rw [mul_sub, mul_one, mul_one_div_cancel d3.ne']
        linear_combination this + (t + ε) * k)
      exact ⟨edge F124 B014 1 4, edge F124 B024 4 2⟩
    have nofour : ¬ 0 < -1 + (s + ε) + (1 - 1 / d 3) * (t + ε) → Side x (u ε) 1 2 := fun h => by
      have k : d 3 * (1 - 1 / d 3) = d 3 - 1 := by rw [mul_sub, mul_one, mul_one_div_cancel d3.ne']
      have le : -(t + ε) - d 3 * (1 + -(s + ε) + -(t + ε)) ≤ 0 := by
        have := mul_nonpos_of_nonneg_of_nonpos d3.le (not_lt.1 h)
        linear_combination this - (t + ε) * k
      have B124 : Back x {1, 2, 4} (u ε) := Fc.n124 (lt_of_le_of_ne le fun h => a4 (by linear_combination h))
      exact edge F123 B124 1 2
    by_cases h6 : 0 < -1 + (1 - 1 / d 2) * (s + ε) + (t + ε) <;>
      by_cases h4 : 0 < -1 + (s + ε) + (1 - 1 / d 3) * (t + ε)
    · obtain ⟨S36, S61⟩ := six h6
      obtain ⟨S14, S42⟩ := four h4
      refine outline_row hN (k := 3) ![0, 3, 6, 1, 4, 2] (by decide) ⟨U0, fun i => ?_⟩ (fun i => ?_)
      · fin_cases i
        exacts [S03, S36, S61, S14, S42, S20]
      · fin_cases i
        exacts [T036', T361 h6, T614, T142 h4, T420, T203]
    · obtain ⟨S36, S61⟩ := six h6
      have S12 := nofour h4
      refine outline_row hN (k := 2) ![0, 3, 6, 1, 2] (by decide) ⟨U0, fun i => ?_⟩ (fun i => ?_)
      · fin_cases i
        exacts [S03, S36, S61, S12, S20]
      · fin_cases i
        exacts [T036', T361 h6, T612, T120, T203]
    · have S31 := nosix h6
      obtain ⟨S14, S42⟩ := four h4
      refine outline_row hN (k := 2) ![0, 3, 1, 4, 2] (by decide) ⟨U0, fun i => ?_⟩ (fun i => ?_)
      · fin_cases i
        exacts [S03, S31, S14, S42, S20]
      · fin_cases i
        exacts [T031, T314, T142 h4, T420, T203]
    · have S31 := nosix h6
      have S12 := nofour h4
      refine outline_row hN (k := 1) ![0, 3, 1, 2] (by decide) ⟨U0, fun i => ?_⟩ (fun i => ?_)
      · fin_cases i
        exacts [S03, S31, S12, S20]
      · fin_cases i
        exacts [T031, T312, T120, T203]
  have c : Continuous fun ε => ⟪u ε, z⟫ := by simp only [hu, vec]; fun_prop
  have k := lim0 c key
  have e0 : u 0 = -l + s • m + t • w := by simp only [hu, vec]; module
  rwa [e0] at k

/-! ### The edge `l` split into its parts along and across the plane of `m`, `w` -/

theorem prod_basis {m w N : ℝ³} (Nm : ⟪N, m⟫ = 0) (Nw : ⟪N, w⟫ = 0) (a c e a' c' e' : ℝ) :
    ⟪a • m + c • w + e • N, a' • m + c' • w + e' • N⟫ =
      a * a' * ⟪m, m⟫ + (a * c' + c * a') * ⟪m, w⟫ + c * c' * ⟪w, w⟫ + e * e' * ⟪N, N⟫ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm N m, real_inner_comm N w,
    Nm, Nw, real_inner_comm m w]
  ring

theorem vec_ne (F : Frame x d b e f g) (a : ℝ × ℝ × ℝ) (ha : a ≠ 0) : vec (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) a ≠ 0 := by
  intro h
  have c := coords_vec F a
  simp only [h, inner_zero_right] at c
  exact ha (Prod.ext c.1.symm (Prod.ext c.2.1.symm c.2.2.symm))

/-- `l = α m + β w + N` with `N` across `m` and `w`. -/
theorem split (F : Frame x d b e f g) : ∃ (α β : ℝ) (N : ℝ³), N = (x 1 - x 0) - α • (x 2 - x 0) - β • (x 3 - x 0) ∧
    ⟪N, x 2 - x 0⟫ = 0 ∧ ⟪N, x 3 - x 0⟫ = 0 ∧ 0 < ⟪N, N⟫ ∧ 0 < ⟪x 3 - x 0, x 3 - x 0⟫ ∧ 0 < ⟪x 2 - x 0, x 2 - x 0⟫ ∧
    0 < ⟪x 2 - x 0, x 2 - x 0⟫ * ⟪x 3 - x 0, x 3 - x 0⟫ - ⟪x 2 - x 0, x 3 - x 0⟫ ^ 2 ∧
    ⟪x 1 - x 0, x 2 - x 0⟫ = α * ⟪x 2 - x 0, x 2 - x 0⟫ + β * ⟪x 2 - x 0, x 3 - x 0⟫ ∧
    ⟪x 1 - x 0, x 3 - x 0⟫ = α * ⟪x 2 - x 0, x 3 - x 0⟫ + β * ⟪x 3 - x 0, x 3 - x 0⟫ := by
  have vne := vec_ne F
  have indep : ∀ α β γ : ℝ, γ ≠ 0 → γ • (x 1 - x 0) + α • (x 2 - x 0) + β • (x 3 - x 0) ≠ 0 := fun α β γ h =>
    vne (γ, α, β) fun k => h (congrArg Prod.fst k)
  have S := vne (0, 1, 0) (by simp)
  have S' := vne (0, 0, 1) (by simp)
  simp only [vec, zero_smul, one_smul, zero_add, add_zero] at S S'
  have fm : ⟪f, x 2 - x 0⟫ = 1 := F.f2
  have fw : ⟪f, x 3 - x 0⟫ = 0 := F.f3
  set l := x 1 - x 0 with hl
  set m := x 2 - x 0 with hm
  set w := x 3 - x 0 with hw
  set y := ⟪m, m⟫ with hy
  set z := ⟪m, w⟫ with hz
  set gw := ⟪w, w⟫ with hg
  have g0 : 0 < gw := real_inner_self_pos.2 S'
  have y0 : 0 < y := real_inner_self_pos.2 S
  have Δ0 : 0 < y * gw - z ^ 2 := by
    have k : 0 < ⟪gw • m - z • w, gw • m - z • w⟫ := by
      refine real_inner_self_pos.2 fun h => ?_
      have c := congrArg (fun v => ⟪f, v⟫) h
      simp only [inner_sub_right, real_inner_smul_right, fm, fw, inner_zero_right] at c
      linarith
    have e : ⟪gw • m - z • w, gw • m - z • w⟫ = gw * (y * gw - z ^ 2) := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm m w, ← hy, ← hz, ← hg]
      ring
    exact pos_of_mul_pos_right (e ▸ k) g0.le
  obtain ⟨α, β, lm, lw⟩ : ∃ α β : ℝ, ⟪l, m⟫ = α * y + β * z ∧ ⟪l, w⟫ = α * z + β * gw := by
    refine ⟨(⟪l, m⟫ * gw - ⟪l, w⟫ * z) / (y * gw - z ^ 2), (⟪l, w⟫ * y - ⟪l, m⟫ * z) / (y * gw - z ^ 2), ?_, ?_⟩
    all_goals
      have : gw * y - z ^ 2 ≠ 0 := by rw [mul_comm]; exact Δ0.ne'
      have := Δ0.ne'
      field_simp
      ring
  refine ⟨α, β, l - α • m - β • w, rfl, ?_, ?_, ?_, g0, y0, Δ0, lm, lw⟩
  · simp only [inner_sub_left, real_inner_smul_left, real_inner_comm m w, ← hy, ← hz, lm]; ring
  · simp only [inner_sub_left, real_inner_smul_left, ← hz, ← hg, lw]; ring
  · refine real_inner_self_pos.2 fun h => indep (-α) (-β) 1 one_ne_zero ?_
    rw [← h]; module

/-! ### The two signs along `w` -/

/-- **The algebra of the first sign.** Write `l = α m + β w + N` with `N` perpendicular to `m` and `w`, and let `K = N·N`, `g = w·w`,
`y = m·m`, `z = m·w`, `Δ = y g - z²`. If `L'·M' ≥ 0` in the projection along `w`, then `L'·M' > 0 > L'·W'` in the projection along `m`.
(The two conclusions are these inequalities.) -/
theorem first_sign {p q s r t α β K g y z : ℝ} (K0 : 0 < K) (s0 : 0 < s) (r0 : 0 ≤ r) (sp : s < p) (p1 : p < 1) (tq : t < q)
    (g0 : 0 < g) (y0 : 0 < y) (Δ0 : 0 < y * g - z ^ 2) (F0 : 0 < g - z) (J0 : 0 < y - z)
    (B : 0 ≤ -(α - s) * (y - z) + (β + s - 1) * (g - z)) (O1 : (α - s) * y ≤ (t - β) * z) (O2 : (α - s) * z ≤ (t - β) * g)
    (c : g * K ≤ (p - α) * (α - s) * (y * g - z ^ 2)) :
    K * y < (q - β) * (β + s * r) * (y * g - z ^ 2) ∧ (q - β) * (β - t) * (y * g - z ^ 2) < K * y := by
  have pos : 0 < (p - α) * (α - s) := pos_of_mul_pos_left ((mul_pos g0 K0).trans_le c) Δ0.le
  have as : s < α := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p - α by linarith [not_lt.1 h]) (show α - s ≤ 0 by linarith [not_lt.1 h])
    linarith
  have ap : α < p := by
    have := pos_of_mul_pos_left pos (sub_pos.2 as).le
    linarith
  have A0 : 0 < p - α := sub_pos.2 ap
  have S0 : 0 < α - s := sub_pos.2 as
  have b1 : 0 ≤ β + s - 1 := by
    have := mul_pos S0 J0
    exact nonneg_of_mul_nonneg_left (by linarith) F0
  have b0 : 0 < β := by linarith
  have z0 : 0 < z := by
    by_contra h
    have h : z ≤ 0 := not_lt.1 h
    have tz : (t - β) * z > 0 := (mul_pos S0 y0).trans_le O1
    have zn : z < 0 := lt_of_le_of_ne h fun e => by rw [e, mul_zero] at tz; exact lt_irrefl _ tz
    have k1 := mul_le_mul_of_nonpos_right O2 zn.le
    have k2 := mul_le_mul_of_nonneg_right O1 g0.le
    have : (α - s) * (y * g - z ^ 2) ≤ 0 := by linear_combination k1 + k2
    exact absurd this (not_le.2 (mul_pos S0 Δ0))
  have bt : β < t := by
    have := pos_of_mul_pos_left ((mul_pos S0 y0).trans_le O1) z0.le
    linarith
  have zg : z ≤ g := by linarith
  have k1 : K * y * g ≤ (p - α) * (t - β) * (y * g - z ^ 2) * g := by
    have h1 := mul_le_mul_of_nonneg_right c y0.le
    have h2 := O1.trans (mul_le_mul_of_nonneg_left zg (sub_pos.2 bt).le)
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg A0.le Δ0.le)
    linear_combination h1 + h3
  have k2 : K * y ≤ (p - α) * (t - β) * (y * g - z ^ 2) := le_of_mul_le_mul_right k1 g0
  have k3 : (p - α) * (t - β) < (q - β) * (β + s * r) := by
    have h1 : (p - α) * (t - β) < β * (q - β) := mul_lt_mul'' (by linarith) (by linarith) A0.le (sub_pos.2 bt).le
    have h2 := mul_nonneg (show 0 ≤ q - β by linarith) (mul_nonneg s0.le r0)
    linarith
  refine ⟨k2.trans_lt (mul_lt_mul_of_pos_right k3 Δ0), ?_⟩
  have := mul_neg_of_pos_of_neg (show 0 < q - β by linarith) (show β - t < 0 by linarith)
  exact (mul_neg_of_neg_of_pos this Δ0).trans (mul_pos K0 y0)

example : (0:ℝ) < 1/2 ∧ (1/4:ℝ) < 1/2 ∧ (1/2:ℝ) < 1 := by norm_num

variable {d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ}

/-- **The two signs along the third edge at the hub.** Let `l`, `w` be the edges to `1`, `3`, let `L`, `M`, `W` be the vectors from the hub
to the caps `5`, `6`, `4`, and `'` the projection perpendicular to `w`. Then `L'·M' < 0` and `L'·W' ≤ 0`. (Both are multiplied by `w·w`.) -/
theorem signs_along_the_third_hub_edge (hS : Solid x) (n1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃)
    (n2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃) (n3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂) (c2 : 1 ≤ d₂) (c3 : 1 ≤ d₃)
    (h12 : b₁₂ < d₁) (h13 : b₁₃ < d₁) (h23 : b₂₃ < d₂) (hN : ¬ IsLocallyRupert (univ.image x)) :
    ⟪x 5 - x 0, x 6 - x 0⟫ * ⟪x 3 - x 0, x 3 - x 0⟫ < ⟪x 5 - x 0, x 3 - x 0⟫ * ⟪x 6 - x 0, x 3 - x 0⟫ ∧
      ⟪x 5 - x 0, x 4 - x 0⟫ * ⟪x 3 - x 0, x 3 - x 0⟫ ≤ ⟪x 5 - x 0, x 3 - x 0⟫ * ⟪x 4 - x 0, x 3 - x 0⟫ := by
  suffices first : ⟪x 5 - x 0, x 6 - x 0⟫ * ⟪x 3 - x 0, x 3 - x 0⟫ < ⟪x 5 - x 0, x 3 - x 0⟫ * ⟪x 6 - x 0, x 3 - x 0⟫ by
    refine ⟨first, not_lt.1 fun pos => hN ?_⟩
    exact tricappedWithTwoProductsOfOppositeSignAlongTheThirdHubEdgeIsLocallyRupert x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS
      n1 n2 n3 c2 c3 h12 h13 h23 pos first
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  have H := F.T
  obtain ⟨a1, a2, a3⟩ := numbers H n1
  obtain ⟨a4, a5, a6⟩ := numbers H.rot.swap n2
  obtain ⟨a7, a8, a9⟩ := numbers H.rot n3
  have e12 : b 1 2 < d 1 := by rwa [← a1, ← a2]
  have e13 : b 1 3 < d 1 := by rwa [← a1, ← a3]
  have e23 : b 2 3 < d 2 := by rwa [← a4, ← a6]
  have d10 := H.ci.d0
  have d20 := H.cj.d0
  have h21 : d 2 < b 2 1 := by
    have := H.ij.trans_le (mul_le_mul_of_nonneg_right e12.le H.cj.b0.le)
    exact lt_of_mul_lt_mul_left this d10.le
  have h32 : d 3 < b 3 2 := by
    have := H.jk.trans_le (mul_le_mul_of_nonneg_right e23.le H.ck.b1.le)
    exact lt_of_mul_lt_mul_left this d20.le
  have fold : 1 ≤ d 2 / b 2 1 + d 3 / b 3 1 := by
    have k := folds H.rot hS.injective hN
    linarith
  have F0 := PathInTheBasePlane.acute_base H hS.injective hN h21 h32
  have J0 := (PathInTheBasePlane.order H hS.injective hN e12.le e13.le e23.le).1.2
  have B := (interval H.rot hS.injective hN h21 (s := d 2 / b 2 1) (by rw [mul_div_cancel₀ _ H.cj.b0.ne'])
    ((div_le_one H.cj.b0).2 h21.le) (by
      rw [mul_div_assoc', div_le_iff₀ H.cj.b0]; linarith [H.ij])).2.2.1
  have O1 := past_rows hS F hN (a4 ▸ c2) (a7 ▸ c3) e23 fold _ (Or.inl rfl)
  have O2 := past_rows hS F hN (a4 ▸ c2) (a7 ▸ c3) e23 fold _ (Or.inr rfl)
  obtain ⟨p, q, s, r, t, T, P, D, R, K, -, -, -, -, v4, v5, v6⟩ := exists_ratios F e23
  have es : d 2 / b 2 1 = s := by rw [K.b21, mul_div_assoc, div_self H.cj.b0.ne', mul_one]
  have et : d 3 / b 3 1 = t := by rw [K.b31, mul_div_assoc, div_self H.ck.b0.ne', mul_one]
  rw [es] at B
  rw [es, et] at O1 O2
  have p1 : p < 1 := by
    have := K.b12 ▸ e12
    exact lt_of_mul_lt_mul_right (by rwa [one_mul]) d10.le
  obtain ⟨α, β, N, hN', Nm, Nw, K0, g0, y0, Δ0, lm, lw⟩ := split F
  set l := x 1 - x 0 with hl
  set m := x 2 - x 0 with hm
  set w := x 3 - x 0 with hw
  set y := ⟪m, m⟫ with hy
  set z := ⟪m, w⟫ with hz
  set gw := ⟪w, w⟫ with hg
  set k := ⟪N, N⟫ with hk
  have prod := prod_basis Nm Nw
  simp only [← hy, ← hz, ← hg, ← hk] at prod
  have em : m = (1 : ℝ) • m + (0 : ℝ) • w + (0 : ℝ) • N := by module
  have ew : w = (0 : ℝ) • m + (1 : ℝ) • w + (0 : ℝ) • N := by module
  have eL : x 5 - x 0 = (1 / P) • ((p - α) • m + (q - β) • w + (-1 : ℝ) • N) := by
    rw [v5]; simp only [vec, hN']; module
  have eM : x 6 - x 0 = (1 / D) • ((α - s) • m + (β + s * r) • w + (1 : ℝ) • N) := by
    rw [v6]; simp only [vec, hN']; module
  have eW : x 4 - x 0 = (1 / R) • ((α + T) • m + (β - t) • w + (1 : ℝ) • N) := by
    rw [v4]; simp only [vec, hN']; module
  have R0 := K.R0
  have P0 := K.P0
  have D0 := K.D0
  have qm : ∀ a c e : ℝ, ⟪a • m + c • w + e • N, m⟫ = a * y + c * z := fun a c e => by
    conv_lhs => arg 3; rw [em]
    rw [prod]; ring
  have qw : ∀ a c e : ℝ, ⟪a • m + c • w + e • N, w⟫ = a * z + c * gw := fun a c e => by
    conv_lhs => arg 3; rw [ew]
    rw [prod]; ring
  by_contra hc
  have c1 : gw * k ≤ (p - α) * (α - s) * (y * gw - z ^ 2) := by
    have h := not_lt.1 hc
    rw [eL, eM] at h
    simp only [real_inner_smul_left, real_inner_smul_right, prod, qw] at h
    have h' := mul_le_mul_of_nonneg_left h (mul_pos P0 D0).le
    field_simp at h'
    linear_combination h'
  have Bs : 0 ≤ -(α - s) * (y - z) + (β + s - 1) * (gw - z) := by
    have e : view x 3 1 2 (1 - s) s = (α - s) • m + (β + s - 1) • w + (1 : ℝ) • N := by
      simp only [view, hN', ← hl, ← hm, ← hw]; module
    have e' : x 3 - x 2 = w - m := by rw [hw, hm]; abel
    rw [e, e', real_inner_comm, inner_sub_right, qw, qm] at B
    linear_combination B
  have o1 : (α - s) * y ≤ (t - β) * z := by
    have e : -l + s • m + t • w = (s - α) • m + (t - β) • w + (-1 : ℝ) • N := by rw [hN']; module
    rw [e, qm] at O1
    linear_combination O1
  have o2 : (α - s) * z ≤ (t - β) * gw := by
    have e : -l + s • m + t • w = (s - α) • m + (t - β) • w + (-1 : ℝ) • N := by rw [hN']; module
    rw [e, qw] at O2
    linear_combination O2
  have F0' : 0 < gw - z := by
    linarith only [F0]
  have J0' : 0 < y - z := by
    linarith only [J0]
  obtain ⟨g1, g2⟩ := first_sign K0 K.s0 K.r0.le K.sp p1 K.tq g0 y0 Δ0 F0' J0' Bs o1 o2 c1
  have eW : x 4 - x 0 = (1 / R) • ((α + T) • m + (β - t) • w + (1 : ℝ) • N) := by
    rw [v4]; simp only [vec, hN']; module
  have R0 := K.R0
  refine hN (tricappedWithTwoProductsOfOppositeSignAlongTheSecondHubEdgeIsLocallyRupert x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS
    n1 n2 n3 c2 c3 h12 h13 h23 ?_ ?_)
  · rw [← hm, eL, eM]
    simp only [real_inner_smul_left, real_inner_smul_right, prod, qm]
    have := mul_pos (one_div_pos.2 P0) (one_div_pos.2 D0)
    have h := mul_pos this (sub_pos.2 g1)
    linear_combination h
  · rw [← hm, eL, eW]
    simp only [real_inner_smul_left, real_inner_smul_right, prod, qm]
    have := mul_pos (one_div_pos.2 P0) (one_div_pos.2 R0)
    have h := mul_pos this (sub_pos.2 g2)
    linear_combination h

/-! ### The altitude of the cap `4` -/

/-- **The sign at the end `w`.** Let `C = w - L` and let `a = (C·v) C - (C·C) v` with `v = W - L`. Then `w·a > 0`. -/
theorem inner_altitude_pos (hS : Solid x) (n1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃)
    (n2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃) (n3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂) (c2 : 1 ≤ d₂) (c3 : 1 ≤ d₃)
    (h12 : b₁₂ < d₁) (h13 : b₁₃ < d₁) (h23 : b₂₃ < d₂) (hN : ¬ IsLocallyRupert (univ.image x)) :
    0 < ⟪x 3 - x 0, ⟪x 3 - x 5, x 4 - x 5⟫ • (x 3 - x 5) - ⟪x 3 - x 5, x 3 - x 5⟫ • (x 4 - x 5)⟫ := by
  have sign := (signs_along_the_third_hub_edge hS n1 n2 n3 c2 c3 h12 h13 h23 hN).2
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  have H := F.T
  obtain ⟨a1, a2, a3⟩ := numbers H n1
  obtain ⟨a4, a5, a6⟩ := numbers H.rot.swap n2
  obtain ⟨a7, a8, a9⟩ := numbers H.rot n3
  have e12 : b 1 2 < d 1 := by rwa [← a1, ← a2]
  have e13 : b 1 3 < d 1 := by rwa [← a1, ← a3]
  have e23 : b 2 3 < d 2 := by rwa [← a4, ← a6]
  have I0 := edge_row hS F hN (a4 ▸ c2) e13 e23
  obtain ⟨h21, h32⟩ := larger H e12 e23
  have F0 := PathInTheBasePlane.acute_base H hS.injective hN h21 h32
  have A := (interval H.rot hS.injective hN h21 (s := d 2 / b 2 1) (by rw [mul_div_cancel₀ _ H.cj.b0.ne'])
    ((div_le_one H.cj.b0).2 h21.le) (by
      rw [mul_div_assoc', div_le_iff₀ H.cj.b0]; linarith [H.ij])).1
  obtain ⟨p, q, s, r, t, T, P, D, R, K, -, -, -, -, v4, v5, -⟩ := exists_ratios F e23
  have es : d 2 / b 2 1 = s := by rw [K.b21, mul_div_assoc, div_self H.cj.b0.ne', mul_one]
  rw [es] at A
  have S' := vec_ne F (0, 0, 1) (by simp)
  have indep : ⟪x 3 - x 0, x 3 - x 0⟫ • (x 5 - x 0) - ⟪x 3 - x 0, x 5 - x 0⟫ • (x 3 - x 0) ≠ 0 := by
    intro h
    have c := congrArg (fun v => ⟪e, v⟫) h
    have e1 : ⟪e, x 5 - x 0⟫ = -1 / P := by rw [v5]; exact (coords_vec F _).1
    simp only [inner_sub_right, real_inner_smul_right, e1, F.e3, inner_zero_right, mul_zero, sub_zero] at c
    simp only [vec, zero_smul, one_smul, zero_add] at S'
    have g0 : ⟪x 3 - x 0, x 3⟫ - ⟪x 3 - x 0, x 0⟫ ≠ 0 := by
      rw [← inner_sub_right]; exact (real_inner_self_pos.2 S').ne'
    exact mul_ne_zero g0 (div_ne_zero (by norm_num) K.P0.ne') c
  simp only [vec, zero_smul, one_smul, zero_add] at S'
  set l := x 1 - x 0 with hl
  set m := x 2 - x 0 with hm
  set w := x 3 - x 0 with hw
  set L := x 5 - x 0 with hL
  set W := x 4 - x 0 with hW
  have eC : x 3 - x 5 = w - L := by rw [hw, hL]; abel
  have ev : x 4 - x 5 = W - L := by rw [hW, hL]; abel
  rw [eC, ev]
  have g0 : 0 < ⟪w, w⟫ := real_inner_self_pos.2 S'
  have gram : 0 < ⟪w, w⟫ * ⟪L, L⟫ - ⟪w, L⟫ ^ 2 := by
    have k := real_inner_self_pos.2 indep
    have e : ⟪⟪w, w⟫ • L - ⟪w, L⟫ • w, ⟪w, w⟫ • L - ⟪w, L⟫ • w⟫ = ⟪w, w⟫ * (⟪w, w⟫ * ⟪L, L⟫ - ⟪w, L⟫ ^ 2) := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm w L]
      ring
    exact pos_of_mul_pos_right (e ▸ k) g0.le
  have F0' : 0 < ⟪w, w⟫ - ⟪m, w⟫ := by linarith only [F0]
  have I0' : 0 ≤ ⟪w, w⟫ - ⟪w, l⟫ := by rw [inner_sub_right] at I0; exact I0
  have A' : ⟪w, w⟫ - ⟪w, l⟫ ≤ s * (⟪w, w⟫ - ⟪m, w⟫) := by
    have e : view x 3 1 2 (1 - s) s = l - (1 - s) • w - s • m := by simp only [view, ← hl, ← hm, ← hw]
    rw [e] at A
    simp only [inner_sub_right, real_inner_smul_right, real_inner_comm m w] at A
    linear_combination A
  have P0 := K.P0
  have R0 := K.R0
  have t0 := K.t0
  have d1 := H.ci.d0
  have gb : 0 < ⟪w, w⟫ - ⟪w, L⟫ := by
    have e : P * (⟪w, w⟫ - ⟪w, L⟫) =
        P * ⟪w, w⟫ - (-⟪w, l⟫ + p * ⟪m, w⟫ + q * ⟪w, w⟫) := by
      rw [v5]; simp only [vec, inner_add_right, real_inner_smul_right, real_inner_comm m w]; field_simp
    refine pos_of_mul_pos_right (?_ : 0 < P * (⟪w, w⟫ - ⟪w, L⟫)) P0.le
    rw [e, K.eP]
    have := mul_pos (one_div_pos.2 d1) g0
    have := mul_pos (sub_pos.2 K.sp) F0'
    linear_combination this + A' + (by assumption : 0 < 1 / d 1 * ⟪w, w⟫)
  have gc : 0 < ⟪w, w⟫ - ⟪w, W⟫ := by
    have e : R * (⟪w, w⟫ - ⟪w, W⟫) =
        R * ⟪w, w⟫ - (⟪w, l⟫ + T * ⟪m, w⟫ - t * ⟪w, w⟫) := by
      rw [v4]; simp only [vec, inner_add_right, real_inner_smul_right, real_inner_comm m w]; field_simp; ring
    refine pos_of_mul_pos_right (?_ : 0 < R * (⟪w, w⟫ - ⟪w, W⟫)) R0.le
    rw [e, K.eR]
    have j0 : 0 < 1 - (1 - 1 / d 3) := by rw [sub_sub_cancel]; exact one_div_pos.2 H.ck.d0
    have T0 : 0 < T := pos_of_mul_pos_right (t0.trans K.tT) K.r0.le
    have := mul_pos (mul_pos t0 j0) g0
    have := mul_pos T0 F0'
    linarith
  have s2 : ⟪w, w⟫ * ⟪L, W⟫ - ⟪w, L⟫ * ⟪w, W⟫ ≤ 0 := by
    rw [real_inner_comm L w, real_inner_comm W w]; linarith only [sign]
  have id : ⟪w, w⟫ * ⟪w, ⟪w - L, W - L⟫ • (w - L) - ⟪w - L, w - L⟫ • (W - L)⟫ =
      (⟪w, w⟫ * ⟪L, L⟫ - ⟪w, L⟫ ^ 2) * (⟪w, w⟫ - ⟪w, W⟫) -
        (⟪w, w⟫ - ⟪w, L⟫) * (⟪w, w⟫ * ⟪L, W⟫ - ⟪w, L⟫ * ⟪w, W⟫) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_right, real_inner_comm L w, real_inner_comm W w, real_inner_comm W L]
    ring
  refine pos_of_mul_pos_right (?_ : 0 < ⟪w, w⟫ * _) g0.le
  rw [id]
  have := mul_pos gram gc
  have := mul_nonpos_of_nonneg_of_nonpos gb.le s2
  linarith

/-- **The algebra of the second sign**, with `w·w = 1`. -/
theorem second_form {p q s t T D j α β κ z y : ℝ} (D0 : 0 < D) (D1 : D ≤ 1) (s0 : 0 < s) (sp : s < p) (p1 : p ≤ 1) (q1 : q < 1)
    (st : 1 ≤ s + t) (tT : t < T) (TD : T < D) (j0 : 0 < j) (jT : j < T) (F0 : 0 < 1 - z) (J0 : 0 ≤ y - z) (b0 : 0 < y - z ^ 2)
    (κ0 : 0 < κ) (row1 : 1 - (α * z + β) ≤ s * (1 - z)) (row2 : 0 ≤ α * (y - z) - β * (1 - z))
    (rowC : (p - α) * (y - z) ≤ (q - β) * (1 - z)) (k : (p - α) * (α + T) ≤ κ) :
    0 < κ * ((y - z ^ 2) + (1 - z) * ((1 - z) + (D + j) / (p + T))) +
      ((α * z + β) + p * (1 - z) - (1 - D) - (p - α) * (1 - z)) *
        ((α * z + β) + p * (1 - z) - (1 - D) - (p - α) * ((1 - z) + (D + j) / (p + T))) := by
  have p0 : 0 < p := s0.trans sp
  have T0 : 0 < T := j0.trans jT
  have U0 : 0 < p + T := add_pos p0 T0
  set g := (D + j) / (p + T) with hg
  set F := 1 - z with hF
  set Z := (α * z + β) + p * F - (1 - D) with hZ
  have g0 : 0 < g := div_pos (add_pos D0 j0) U0
  have ZD : D ≤ Z := by
    have := mul_pos (sub_pos.2 sp) F0
    linear_combination this.le + row1
  have pos1 : 0 < κ * ((y - z ^ 2) + F * (F + g)) := mul_pos κ0 (add_pos b0 (mul_pos F0 (add_pos F0 g0)))
  rcases le_or_gt (p - α) 0 with A0 | A0
  · have h1 : 0 < Z - (p - α) * F := by
      have := mul_nonpos_of_nonpos_of_nonneg A0 F0.le
      linarith
    have h2 : 0 < Z - (p - α) * (F + g) := by
      have := mul_nonpos_of_nonpos_of_nonneg A0 (add_pos F0 g0).le
      linarith
    exact add_pos pos1 (mul_pos h1 h2)
  by_contra hc
  set A := p - α with hA
  set δ := (Z - A * F) / A with hδ
  have eZ : Z = A * (δ + F) := by
    rw [hδ]; have := A0.ne'; field_simp; ring
  have h1 : Z - A * F = A * δ := by rw [eZ]; ring
  have h2 : Z - A * (F + g) = A * (δ - g) := by rw [eZ]; ring
  rw [h1, h2] at hc
  have neg : A * δ * (A * (δ - g)) < 0 := by linarith
  have δg : δ * (δ - g) < 0 := by
    have e : A * δ * (A * (δ - g)) = A ^ 2 * (δ * (δ - g)) := by ring
    rw [e] at neg
    exact neg_of_mul_neg_right neg (sq_nonneg A)
  have δ0 : 0 < δ := by
    by_contra h
    have := mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h) (show δ - g ≤ 0 by linarith [not_lt.1 h])
    linarith
  have δg' : δ < g := sub_neg.1 (neg_of_mul_neg_right δg δ0.le)
  have eδ : A * δ = α + β - (1 - D) := by
    rw [← h1, hZ, hF, hA]; ring
  have α0 : 0 < α := by
    by_contra h
    have h : α ≤ 0 := not_lt.1 h
    have k1 := mul_nonpos_of_nonpos_of_nonneg h J0
    have : β ≤ 0 := by
      by_contra hb
      have := mul_pos (not_le.1 hb) F0
      linarith
    have := mul_pos A0 δ0
    linarith
  have pβ : p * β ≤ α := by
    have k1 := mul_le_mul_of_nonneg_left rowC α0.le
    have k2 : 0 ≤ A * (α * (y - z) - β * F) := mul_nonneg A0.le (by linarith)
    have k3 : A * β * F ≤ α * (q - β) * F := by linear_combination k1 + k2
    have k4 := le_of_mul_le_mul_right k3 F0
    have k5 := mul_le_mul_of_nonneg_left q1.le α0.le
    rw [hA] at k4
    linear_combination k4 + k5
  have V0 : 0 < α + T := add_pos α0 T0
  set v := (α + T) / A with hv
  have ev : A * v = α + T := by rw [hv]; have := A0.ne'; field_simp
  have v0 : 0 < v := div_pos V0 A0
  have bF : F * (1 + g) ≤ (y - z ^ 2) + F * (F + g) := by
    have e : (y - z ^ 2) + F * (F + g) = F * (1 + g) + (y - z) := by rw [hF]; ring
    linarith
  have h13 : v * F * (1 + g) ≤ δ * (g - δ) := by
    have k1 := mul_le_mul_of_nonneg_left bF (mul_nonneg A0.le V0.le)
    have k2 := mul_le_mul_of_nonneg_right k (show 0 ≤ (y - z ^ 2) + F * (F + g) by
      linarith [mul_nonneg F0.le (add_pos F0 g0).le])
    have k3 : A * (α + T) * (F * (1 + g)) ≤ A * δ * (A * (g - δ)) := by linear_combination k1 + k2 + not_lt.1 hc
    rw [← ev] at k3
    have e1 : A * (A * v) * (F * (1 + g)) = A ^ 2 * (v * F * (1 + g)) := by ring
    have e2 : A * δ * (A * (g - δ)) = A ^ 2 * (δ * (g - δ)) := by ring
    rw [e1, e2] at k3
    exact le_of_mul_le_mul_left k3 (pow_pos A0 2)
  have δv : v * F < δ := by
    by_contra h
    have k1 := mul_le_mul_of_nonneg_right (not_lt.1 h) (sub_pos.2 δg').le
    have k2 := mul_lt_mul_of_pos_left (show g - δ < 1 + g by linarith) (mul_pos v0 F0)
    linarith
  set G := (D + T) / (p + T) with hG
  have gG : g < G := div_lt_div_of_pos_right (by linarith) U0
  have h13' : v * F * (1 + G) ≤ δ * (G - δ) := by
    have := mul_nonneg (sub_pos.2 δv).le (sub_pos.2 gG).le
    linear_combination this + h13
  have DA : D ≤ A * (δ + F) := eZ ▸ ZD
  have h14 : (A * v * (1 + G) - A * δ) * F ≤ δ * (G * A - D) := by
    have k1 := mul_le_mul_of_nonneg_left h13' A0.le
    have k2 := mul_le_mul_of_nonneg_left DA δ0.le
    linear_combination k1 + k2
  have eG : G * (p + T) = D + T := by rw [hG]; have := U0.ne'; field_simp
  have G0 : 0 < G := g0.trans gG
  have low : (1 - D) * A / p + T ≤ A * v * (1 + G) - A * δ := by
    have αU : α < p + T := by linarith
    have tp : 1 - p ≤ T := by linarith
    have k1 : p * (1 - D) * α ≤ (1 - D) * α * (p + T) := by
      have := mul_nonneg (mul_nonneg (sub_nonneg.2 D1) α0.le) T0.le
      linear_combination this
    have k2 : α * (1 - p) ≤ p * (D + T) := by
      have h1 := mul_le_mul_of_nonneg_right (show α ≤ p by linarith) (sub_nonneg.2 p1)
      have h2 := mul_le_mul_of_nonneg_left (show 1 - p ≤ D + T by linarith) p0.le
      exact h1.trans h2
    have pβ' := pβ
    have main : ((1 - D) * A + T * p) * (p + T) ≤ p * (p + T) * ((α + T) * (1 + G) - (α + β - (1 - D))) := by
      have e : p * (p + T) * ((α + T) * (1 + G) - (α + β - (1 - D))) - ((1 - D) * A + T * p) * (p + T) =
          T * (p * (D + T) - α * (1 - p)) + (p + T) * (α - p * β) + (1 - D) * α * T := by
        rw [hA]; linear_combination (p * (α + T)) * eG
      have h1 := mul_nonneg T0.le (sub_nonneg.2 k2)
      have h2 := mul_nonneg U0.le (sub_nonneg.2 pβ')
      have h3 := mul_nonneg (mul_nonneg (sub_nonneg.2 D1) α0.le) T0.le
      linarith
    rw [ev, eδ, div_add' _ _ _ p0.ne', div_le_iff₀ p0]
    refine le_of_mul_le_mul_right ?_ U0
    linear_combination main
  have h15 : T * F ≤ δ * (G * A - D) := by
    refine le_trans (mul_le_mul_of_nonneg_right (le_trans ?_ low) F0.le) h14
    have := div_nonneg (mul_nonneg (sub_nonneg.2 D1) A0.le) p0.le
    linarith
  have eGA : (p + T) * (G * A - D) = (p - D) * T - α * (D + T) := by rw [hA]; linear_combination (p - α) * eG
  have pos2 : 0 < (p - D) * T - α * (D + T) := by
    have := pos_of_mul_pos_right ((mul_pos T0 F0).trans_le h15) δ0.le
    rw [← eGA]; exact mul_pos U0 this
  have Dp : D < p := by
    have := mul_pos α0 (add_pos D0 T0)
    have := pos_of_mul_pos_left (show 0 < (p - D) * T by linarith) T0.le
    linarith
  have αD : α < (p - D) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left TD.le (sub_pos.2 Dp).le
    have h2 : (p - D) * T * 2 ≤ (p - D) * (D + T) := by linear_combination h1
    have h3 : α * 2 * (D + T) < (p - D) * (D + T) := by linarith
    have := lt_of_mul_lt_mul_right h3 (add_pos D0 T0).le
    linarith
  have F17 : F * (p + T) ^ 2 < (p - D) * (D + T) := by
    have δG : δ < G := δg'.trans gG
    have GA : 0 < G * A - D := pos_of_mul_pos_right ((mul_pos T0 F0).trans_le h15) δ0.le
    have h1 : T * F < G * (G * A - D) := h15.trans_lt (mul_lt_mul_of_pos_right δG GA)
    have h2 : (p + T) * (G * A - D) ≤ (p - D) * T := by
      rw [eGA]; linarith [mul_nonneg α0.le (add_pos D0 T0).le]
    have h3 := mul_lt_mul_of_pos_right h1 (pow_pos U0 2)
    have h4 := mul_le_mul_of_nonneg_left h2 (mul_pos G0 U0).le
    have h5 : T * (F * (p + T) ^ 2) < T * ((p - D) * (D + T)) := by
      have e : G * (p + T) * ((p - D) * T) = T * ((p - D) * (D + T)) := by rw [eG]; ring
      rw [e] at h4
      refine lt_of_lt_of_le ?_ h4
      linear_combination h3
    exact lt_of_mul_lt_mul_left h5 T0.le
  have F1 : F < 1 := by
    have h1 : (p - D) * (D + T) < (p + T) * (p + T) :=
      mul_lt_mul'' (by linarith) (by linarith) (sub_pos.2 Dp).le (add_pos D0 T0).le
    have h2 : F * (p + T) ^ 2 < 1 * (p + T) ^ 2 := by linear_combination F17 + h1
    exact lt_of_mul_lt_mul_right h2 (sq_nonneg _)
  have z0 : 0 < z := by rw [hF] at F1; linarith
  have low2 : 1 - p * F < (p - D) / 2 * (z + 1 / p) := by
    have h1 : 1 - s * F ≤ α * z + β := by linarith
    have h2 := mul_le_mul_of_nonneg_right sp.le F0.le
    have h3 : β ≤ α / p := by rw [le_div_iff₀ p0]; linarith
    have h4 : α * z + α / p = α * (z + 1 / p) := by ring
    have h5 := mul_lt_mul_of_pos_right αD (add_pos z0 (one_div_pos.2 p0))
    linarith
  have F2 : 2 * D < F * (p + D) := by
    have h1 := mul_lt_mul_of_pos_left low2 (mul_pos two_pos p0)
    have e : 2 * p * ((p - D) / 2 * (z + 1 / p)) = (p - D) * (p * z + 1) := by have := p0.ne'; field_simp
    rw [e, show z = 1 - F by rw [hF]; ring] at h1
    have h2 := mul_nonneg (sub_nonneg.2 p1) (add_pos p0 D0).le
    have h3 : p * (2 * D) < p * (F * (p + D)) := by linear_combination h1 + h2
    exact lt_of_mul_lt_mul_left h3 p0.le
  have h1 := mul_lt_mul_of_pos_right F2 (pow_pos U0 2)
  have h2 := mul_lt_mul_of_pos_right F17 (add_pos p0 D0)
  have h3 : (p - D) * (p + D) * (D + T) ≤ p ^ 2 * (2 * D) := by
    refine mul_le_mul ?_ (by linarith) (add_pos D0 T0).le (sq_nonneg p)
    linear_combination (sq_nonneg D)
  have h4 : p ^ 2 * (2 * D) < (p + T) ^ 2 * (2 * D) :=
    mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (by linarith) p0.le two_ne_zero) (mul_pos two_pos D0)
  linarith

/-- **The sign at the end `C₀`.** Let `C₀ = l - s m + (s - e₁) w`, where `s = d₂ / b₂₁` and `e₁ = 1 - 1 / d₁`, let `C = w - L` and let
`a = (C·v) C - (C·C) v` with `v = W - L`. If `1 < d₁`, then `C₀·a < 0`. -/
theorem inner_altitude_neg (hS : Solid x) (n1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃)
    (n2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃) (n3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂) (c1 : 1 < d₁) (c2 : 1 ≤ d₂)
    (c3 : 1 ≤ d₃) (h12 : b₁₂ < d₁) (h13 : b₁₃ < d₁) (h23 : b₂₃ < d₂) (hN : ¬ IsLocallyRupert (univ.image x)) :
    ⟪(x 1 - x 0) - (d₂ / b₂₁) • (x 2 - x 0) + (d₂ / b₂₁ - (1 - 1 / d₁)) • (x 3 - x 0),
      ⟪x 3 - x 5, x 4 - x 5⟫ • (x 3 - x 5) - ⟪x 3 - x 5, x 3 - x 5⟫ • (x 4 - x 5)⟫ < 0 := by
  have sign := (signs_along_the_third_hub_edge hS n1 n2 n3 c2 c3 h12 h13 h23 hN).2
  have steep : (d₁ - b₁₃) * b₃₁ + d₁ * b₃₂ ≤ b₃₁ := not_lt.1 fun h =>
    hN (tricappedWithSteepCapIsLocallyRupert x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 h12 h13 h23 c1 c2 c3 h)
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  have H := F.T
  obtain ⟨a1, a2, a3⟩ := numbers H n1
  obtain ⟨a4, a5, a6⟩ := numbers H.rot.swap n2
  obtain ⟨a7, a8, a9⟩ := numbers H.rot n3
  subst a1 a2 a3 a4 a5 a6 a7 a8 a9
  have I0 := edge_row hS F hN c2 h13 h23
  obtain ⟨h21, h32⟩ := larger H h12 h23
  have F0 := PathInTheBasePlane.acute_base H hS.injective hN h21 h32
  have O := PathInTheBasePlane.order H hS.injective hN h12.le h13.le h23.le
  have J0 := O.1.2
  have lm := O.2.1.1
  have fold : 1 ≤ d 2 / b 2 1 + d 3 / b 3 1 := by
    have k := folds H.rot hS.injective hN
    linarith
  have A := (interval H.rot hS.injective hN h21 (s := d 2 / b 2 1) (by rw [mul_div_cancel₀ _ H.cj.b0.ne'])
    ((div_le_one H.cj.b0).2 h21.le) (by
      rw [mul_div_assoc', div_le_iff₀ H.cj.b0]; linarith [H.ij])).1
  have C := inner_cap_nonneg H.swap.rot hS.injective hN (show d 3 ≤ b 3 2 by
    have := H.jk.trans_le (mul_le_mul_of_nonneg_right h23.le H.ck.b1.le)
    exact (lt_of_mul_lt_mul_left this H.cj.d0.le).le)
  obtain ⟨p, q, s, r, t, T, P, D, R, K, -, -, -, -, v4, v5, -⟩ := exists_ratios F h23
  have es : d 2 / b 2 1 = s := by rw [K.b21, mul_div_assoc, div_self H.cj.b0.ne', mul_one]
  have et : d 3 / b 3 1 = t := by rw [K.b31, mul_div_assoc, div_self H.ck.b0.ne', mul_one]
  rw [es] at A
  rw [es, et] at fold
  rw [es]
  obtain ⟨α, β, N, hN', Nm, Nw, K0, g0, y0, Δ0, elm, elw⟩ := split F
  set l := x 1 - x 0 with hl
  set m := x 2 - x 0 with hm
  set w := x 3 - x 0 with hw
  set y := ⟪m, m⟫ with hy
  set z := ⟪m, w⟫ with hz
  set gw := ⟪w, w⟫ with hg
  set k := ⟪N, N⟫ with hk
  have prod := prod_basis Nm Nw
  simp only [← hy, ← hz, ← hg, ← hk] at prod
  have d1 := H.ci.d0
  have d3 := H.ck.d0
  have P0 := K.P0
  have R0 := K.R0
  have t0 := K.t0
  have s0 := K.s0
  have p1 : p < 1 := by
    have := K.b12 ▸ h12
    exact lt_of_mul_lt_mul_right (by rwa [one_mul]) d1.le
  have q1 : q < 1 := by
    have := K.b13 ▸ h13
    exact lt_of_mul_lt_mul_right (by rwa [one_mul]) d1.le
  set D1' := 1 / d 1 with hD1
  set j := t * (1 / d 3) with hj
  have D0 : 0 < D1' := one_div_pos.2 d1
  have D1 : D1' < 1 := (div_lt_one d1).2 c1
  have j0 : 0 < j := mul_pos t0 (one_div_pos.2 d3)
  have jt : j ≤ t := mul_le_of_le_one_right t0.le ((div_le_one d3).2 c3)
  have tT : t < T := by
    have T0 : 0 < T := pos_of_mul_pos_right (t0.trans K.tT) K.r0.le
    exact K.tT.trans_le (mul_le_of_le_one_left T0.le K.r1.le)
  have eP : P = p + q - 1 + D1' := by rw [K.eP]; ring
  have eR : R = 1 + T - t + j := by rw [K.eR, hj]; ring
  have TD : T < D1' := by
    have b31 := H.ck.b0
    have eT : b 3 2 = T * b 3 1 := by
      have c := congrArg (fun v => ⟪f, v⟫) v4
      have c' := congrArg (fun v => ⟪f, v⟫) H.ck.eq
      simp only [← hl, ← hm, ← hw] at c c'
      have fl : ⟪f, l⟫ = 0 := F.f1
      have fm : ⟪f, m⟫ = 1 := F.f2
      have fw : ⟪f, w⟫ = 0 := F.f3
      simp only [vec, inner_add_right, real_inner_smul_right, fl, fm, fw, mul_zero, zero_add, add_zero, mul_one] at c c'
      have el : ⟪e, x 4 - x 0⟫ = 1 / R := by rw [v4]; exact (coords_vec F _).1
      have el' := congrArg (fun v => ⟪e, v⟫) H.ck.eq
      have el1 : ⟪e, l⟫ = 1 := F.e1
      have em : ⟪e, m⟫ = 0 := F.e2
      have ew : ⟪e, w⟫ = 0 := F.e3
      simp only [← hl, ← hm, ← hw, inner_add_right, real_inner_smul_right, el, el1, em, ew, mul_zero, zero_add, add_zero, mul_one] at el'
      rw [c] at c'
      have : TricappedInterval.D d b 3 1 2 * (T / R) = T * (TricappedInterval.D d b 3 1 2 * (1 / R)) := by ring
      rw [this, el'] at c'
      exact c'.symm
    have key : (1 - q + T) * (d 1 * b 3 1) ≤ D1' * (d 1 * b 3 1) := by
      have e : D1' * (d 1 * b 3 1) = b 3 1 := by rw [hD1]; field_simp
      rw [e]
      rw [K.b13, eT] at steep
      linear_combination steep
    have := le_of_mul_le_mul_right key (mul_pos d1 b31)
    linarith
  set Δ := y * gw - z ^ 2 with hΔ
  have F0' : 0 < gw - z := by linarith only [F0]
  have J0' : 0 < y - z := by linarith only [J0]
  have eL : x 5 - x 0 = (1 / P) • ((p - α) • m + (q - β) • w + (-1 : ℝ) • N) := by
    rw [v5]; simp only [vec, hN']; module
  have eW : x 4 - x 0 = (1 / R) • ((α + T) • m + (β - t) • w + (1 : ℝ) • N) := by
    rw [v4]; simp only [vec, hN']; module
  have ew : w = (0 : ℝ) • m + (1 : ℝ) • w + (0 : ℝ) • N := by module
  have qw : ∀ a c e : ℝ, ⟪a • m + c • w + e • N, w⟫ = a * z + c * gw := fun a c e => by
    conv_lhs => arg 3; rw [ew]
    rw [prod]; ring
  have row1 : gw - (α * z + β * gw) ≤ s * (gw - z) := by
    have e : view x 3 1 2 (1 - s) s = l - (1 - s) • w - s • m := by simp only [view, ← hl, ← hm, ← hw]
    rw [e] at A
    simp only [inner_sub_right, real_inner_smul_right, real_inner_comm m w, real_inner_comm l w, ← hz, ← hg, elw] at A
    linear_combination A
  have row2 : 0 ≤ α * (y - z) - β * (gw - z) := by
    have := lm
    rw [elm, elw] at this
    linear_combination this.le
  have rowC : (p - α) * (y - z) ≤ (q - β) * (gw - z) := by
    have e : x 3 - x 2 = w - m := by rw [hw, hm]; abel
    rw [e, eL, real_inner_smul_left, inner_sub_right, qw] at C
    have em : m = (1 : ℝ) • m + (0 : ℝ) • w + (0 : ℝ) • N := by module
    have qm : ⟪(p - α) • m + (q - β) • w + (-1 : ℝ) • N, m⟫ = (p - α) * y + (q - β) * z := by
      conv_lhs => arg 3; rw [em]
      rw [prod]; ring
    rw [qm] at C
    have := nonneg_of_mul_nonneg_right C (one_div_pos.2 P0)
    linear_combination this
  have second : (p - α) * (α + T) * Δ ≤ gw * k := by
    rw [eL, eW] at sign
    simp only [real_inner_smul_left, real_inner_smul_right, prod, qw] at sign
    have h' := mul_le_mul_of_nonneg_left sign (mul_pos P0 R0).le
    field_simp at h'
    linear_combination h'
  -- the normalization `w·w = 1`
  have g0' := g0.ne'
  have key := second_form (p := p) (q := q) (s := s) (t := t) (T := T) (D := D1') (j := j) (α := α) (β := β)
    (κ := gw * k / Δ) (z := z / gw) (y := y / gw) D0 D1.le s0 K.sp p1.le q1 fold tT TD j0 (jt.trans_lt tT)
    (by rw [sub_pos, div_lt_one g0]; linarith) (by rw [← sub_div]; exact div_nonneg J0'.le g0.le)
    (by
      have e : y / gw - (z / gw) ^ 2 = Δ / gw ^ 2 := by rw [hΔ]; field_simp
      rw [e]; exact div_pos Δ0 (pow_pos g0 2))
    (div_pos (mul_pos g0 K0) Δ0)
    (by
      refine le_of_mul_le_mul_right ?_ g0
      field_simp
      linear_combination row1)
    (by
      have e : α * (y / gw - z / gw) - β * (1 - z / gw) = (α * (y - z) - β * (gw - z)) / gw := by field_simp
      rw [e]; exact div_nonneg row2 g0.le)
    (by
      refine le_of_mul_le_mul_right ?_ g0
      field_simp
      linear_combination rowC)
    (by rw [le_div_iff₀ Δ0]; exact second)
  set g' := (D1' + j) / (p + T) with hg'
  set Q : ℝ³ := (-(p - α)) • m + (β + p - 1 + D1') • w + (1 : ℝ) • N with hQ
  set b0 : ℝ³ := (1 : ℝ) • m + (-1 : ℝ) • w + (0 : ℝ) • N with hb0
  set b1 : ℝ³ := (1 : ℝ) • m + (-1 - g') • w + (0 : ℝ) • N with hb1
  have U0 : 0 < p + T := add_pos (s0.trans K.sp) (j0.trans (jt.trans_lt tT))
  have bracket : 0 < ⟪Q, Q⟫ * ⟪b0, b1⟫ - ⟪b0, Q⟫ * ⟪Q, b1⟫ := by
    have e : ⟪Q, Q⟫ * ⟪b0, b1⟫ - ⟪b0, Q⟫ * ⟪Q, b1⟫ = Δ * (gw * k / Δ * ((y / gw - (z / gw) ^ 2) +
        (1 - z / gw) * ((1 - z / gw) + g')) +
        ((α * (z / gw) + β) + p * (1 - z / gw) - (1 - D1') - (p - α) * (1 - z / gw)) *
          ((α * (z / gw) + β) + p * (1 - z / gw) - (1 - D1') - (p - α) * ((1 - z / gw) + g'))) := by
      have := Δ0.ne'
      simp only [hQ, hb0, hb1, prod]
      field_simp
      rw [hΔ]; ring
    rw [e]; exact mul_pos Δ0 key
  have eC : x 3 - x 5 = (1 / P) • Q := by
    have e : x 3 - x 5 = w - (x 5 - x 0) := by rw [hw]; abel
    have n := P0.ne'
    have eq' : q = P - p + 1 - D1' := by rw [eP]; ring
    rw [e, eL, hQ, eq']
    match_scalars <;> field_simp <;> ring
  have ev : x 4 - x 5 = (1 / R) • (Q + (p + T) • b1) + (1 / P) • Q := by
    have e : x 4 - x 5 = ((x 4 - x 0) - w) + (x 3 - x 5) := by rw [hw]; abel
    have eg : (p + T) * g' = D1' + j := by rw [hg']; have := U0.ne'; field_simp
    have ewg : (x 4 - x 0) - w = (1 / R) • (Q + (p + T) • b1) := by
      have n := R0.ne'
      have e3 : Q + (p + T) • b1 = (α + T) • m + (β - t - R) • w + (1 : ℝ) • N := by
        rw [hQ, hb1]
        match_scalars <;> first | ring1 | linear_combination (-1 : ℝ) * eg + eR | linear_combination eg - eR
      rw [eW, e3]
      match_scalars <;> field_simp; ring
    rw [e, ewg, eC]
  have eC0 : l - s • m + (s - (1 - D1')) • w = Q + (p - s) • b0 := by
    rw [hQ, hb0, hN']; module
  rw [eC0, eC, ev]
  have id : ⟪Q + (p - s) • b0, ⟪(1 / P) • Q, (1 / R) • (Q + (p + T) • b1) + (1 / P) • Q⟫ • ((1 / P) • Q) -
        ⟪(1 / P) • Q, (1 / P) • Q⟫ • ((1 / R) • (Q + (p + T) • b1) + (1 / P) • Q)⟫ =
      -((1 / P) ^ 2 * (1 / R) * (p - s) * (p + T) * (⟪Q, Q⟫ * ⟪b0, b1⟫ - ⟪b0, Q⟫ * ⟪Q, b1⟫)) := by
    simp only [inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm Q b0]
    ring
  rw [id, neg_lt_zero]
  exact mul_pos (mul_pos (mul_pos (mul_pos (pow_pos (one_div_pos.2 P0) 2) (one_div_pos.2 R0)) (sub_pos.2 K.sp)) U0) bracket

/-! ### An example for the numbers -/

/-- A solid whose numbers satisfy the numerical hypotheses of the three theorems: `d = 2`, `b₁₂ = b₁₃ = b₂₃ = 3/2` and
`b₂₁ = b₃₁ = b₃₂ = 3`. -/
private noncomputable def sample : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[3 / 5, 3 / 5, -2 / 5], !₂[-1, 3 / 4, 3 / 4], !₂[6 / 7, -4 / 7, 3 / 7]]

example : ∃ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ), Solid x ∧ IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ ∧
    IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ ∧ IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ ∧ 1 < d₁ ∧ 1 ≤ d₂ ∧ 1 ≤ d₃ ∧ b₁₂ < d₁ ∧
    b₁₃ < d₁ ∧ b₂₃ < d₂ := by
  refine ⟨sample, 2, 3 / 2, 3 / 2, 2, 3, 3 / 2, 2, 3, 3, ?_, ?_, ?_, ?_, ?_⟩
  · have key : ∀ (f : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ f, ∀ j,
        (j ∈ f → ⟪!₂[a, c, e], sample j⟫ = ⟪!₂[a, c, e], sample i⟫) ∧
          (j ∉ f → ⟪!₂[a, c, e], sample j⟫ < ⟪!₂[a, c, e], sample i⟫)) →
        ∃ m, IsOuterNormal sample f m := fun f a c e h => ⟨_, h⟩
    intro f hf
    simp only [faces, mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    on_goal 1 => refine key _ 0 (-2) (-3) ?_
    on_goal 2 => refine key _ 0 (-3) (-4) ?_
    on_goal 3 => refine key _ (-2) 0 (-3) ?_
    on_goal 4 => refine key _ (-3) 0 (-4) ?_
    on_goal 5 => refine key _ (-3) (-4) 0 ?_
    on_goal 6 => refine key _ (-2) (-3) 0 ?_
    on_goal 7 => refine key _ 1 1 1 ?_
    on_goal 8 => refine key _ 2 2 1 ?_
    on_goal 9 => refine key _ 2 1 2 ?_
    on_goal 10 => refine key _ 1 2 2 ?_
    all_goals
      intro i hi j
      fin_cases hi <;> fin_cases j <;> simp [sample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · unfold IsCapWithNumbers
    ext k
    fin_cases k <;> simp [sample] <;> norm_num
  · unfold IsCapWithNumbers
    ext k
    fin_cases k <;> simp [sample] <;> norm_num
  · unfold IsCapWithNumbers
    ext k
    fin_cases k <;> simp [sample] <;> norm_num
  · norm_num

end MinimalityExtra.TricappedSignsAlongAHubEdge

namespace MinimalityExtra

theorem tricappedNotLocallyRupertForcesTwoSignsAlongTheThirdHubEdge : TricappedNotLocallyRupertForcesTwoSignsAlongTheThirdHubEdge :=
  fun _ _ _ _ _ _ _ _ _ _ hS n1 n2 n3 c2 c3 h12 h13 h23 hN =>
    TricappedSignsAlongAHubEdge.signs_along_the_third_hub_edge hS n1 n2 n3 c2 c3 h12 h13 h23 hN

end MinimalityExtra
