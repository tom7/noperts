module

public import MinimalityExtra.TricappedRowOfAPentagonOutline

@[expose] public section

open scoped Topology
open Filter

/-!
# The views in which two corners of the base are at the same level

`l`, `m`, `w` are the edges from the hub to the corners `1`, `2`, `3`. We split all vectors along `e = m - w`:
`w = n - β e`, `m = n + (1 - β) e`, `l = a + n + (b - β) e` with `a`, `n` perpendicular to `e`. Then `Q = e·e`, and `A`, `P`, `T` are `a·a`, `a·n`, `n·n`
divided by `Q`. A view in which `m` and `w` have the same height is `a + v n` for a number `v`, up to a factor. There
`Y = P + v T` is the height of `m` and `w`, and `X = A + v P` is the height of `l` over `m`.
-/

namespace Minimality.TricappedRows

open Minimality.HubW Minimality.TricappedViews

/-- The inner products in the coordinates `Q`, `A`, `P`, `T`, `b`, `β`. -/
structure Flat (L : Letters) (Q A P T b β : ℝ) : Prop where
  Q0 : 0 < Q
  A0 : 0 < A
  g11 : L.g11 = Q * (A + b ^ 2 + 2 * (P - b * β) + T + β ^ 2)
  g22 : L.g22 = Q * (T + (1 - β) ^ 2)
  g33 : L.g33 = Q * (T + β ^ 2)
  g12 : L.g12 = Q * (P - b * β + T + β ^ 2 + b - β)
  g13 : L.g13 = Q * (P - b * β + T + β ^ 2)
  g23 : L.g23 = Q * (T + β ^ 2 - β)

/-- What the views in the plane of the base, the view along the edge `23` and one view through the hub say in these coordinates. -/
structure FlatRows (L : Letters) (A P T b β : ℝ) : Prop where
  tb : 1 - L.t ≤ b
  bs : b ≤ L.s
  β0 : 0 < β
  βb : β < b
  j0 : 0 ≤ L.E * β - (L.p - b)
  W : (L.p - b) * (b + L.k - L.K * β) ≤ A + L.K * P
  A1 : L.E * P ≤ A
  hub : L.d1 * A + P + (L.E * β - (L.p - b)) * (L.d1 * b + L.d2 - β) ≤ L.E * (L.d1 * P + T)

variable {L : Letters} {Q A P T b β : ℝ}

theorem exists_flat (G : Gram L) : ∃ Q A P T b β, Flat L Q A P T b β := by
  have Q0 : 0 < L.g22 - 2 * L.g23 + L.g33 := by
    have := G 0 1 (-1) (by simp)
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = L.g22 - 2 * L.g23 + L.g33 := ⟨_, rfl⟩
  rw [← hQ] at Q0
  have Qn := Q0.ne'
  obtain ⟨b, hb⟩ : ∃ b, b * Q = L.g12 - L.g13 - L.g23 + L.g33 := ⟨_, div_mul_cancel₀ _ Qn⟩
  obtain ⟨β, hβ⟩ : ∃ β, β * Q = L.g33 - L.g23 := ⟨_, div_mul_cancel₀ _ Qn⟩
  obtain ⟨T', hT⟩ : ∃ T', T' * Q = L.g33 := ⟨_, div_mul_cancel₀ _ Qn⟩
  obtain ⟨P', hP⟩ : ∃ P', P' * Q = L.g13 - L.g33 := ⟨_, div_mul_cancel₀ _ Qn⟩
  obtain ⟨A', hA⟩ : ∃ A', A' * Q = L.g11 - 2 * L.g13 + L.g33 := ⟨_, div_mul_cancel₀ _ Qn⟩
  refine ⟨Q, A' - b ^ 2, P' + b * β, T' - β ^ 2, b, β, Q0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := G 1 (-b) (b - 1) (by simp)
    refine pos_of_mul_pos_right (a := Q) ?_ Q0.le
    refine lt_of_lt_of_eq this ?_
    linear_combination -hA + 2 * b * hb - b ^ 2 * hQ
  · linear_combination -hA - 2 * hP - hT
  · linear_combination -hT + 2 * hβ - hQ
  · linear_combination -hT
  · linear_combination -hP - hT - hb + hβ
  · linear_combination -hP - hT
  · linear_combination -hT + hβ

/-- The quadrilateral view of the numbering `2 1 3` at its end `l - (1 - t) m - t w`: the corner `2` is not lower than the corner `3`. -/
theorem quadM (S : Shape L) (R : Rows30 L) : 0 ≤ L.dot (0, 1, -1) (1, -(1 - L.t), -L.t) := by
  have P := S.pos
  have T := S.ratios
  have t1 : L.t < 1 := T.tq.trans T.q1
  obtain ⟨ε, e0, e1⟩ := exists_between (show (0 : ℝ) < min (L.q - L.t) (min ((1 - L.t) / 2) (1 / L.d1)) from
    lt_min (sub_pos.2 T.tq) (lt_min (by linarith) (one_div_pos.2 P.d1)))
  obtain ⟨e1, e2⟩ := lt_min_iff.1 e1
  obtain ⟨e2, e3⟩ := lt_min_iff.1 e2
  rw [lt_div_iff₀ P.d1] at e3
  refine lim0 (b := L.dot (0, 1, -1) (0, 2 * ε, -ε)) fun θ θ0 θ1 => ?_
  have p0 : 0 < θ * ε := mul_pos θ0 e0
  have p1 : θ * ε ≤ ε := mul_le_of_le_one_left e0.le θ1
  have p2 := mul_le_mul_of_nonneg_left p1 P.d1.le
  have a0 : 0 < 1 - L.t - 2 * (θ * ε) := by linarith
  have c1 : L.d1 * (1 - (1 - L.t - 2 * (θ * ε)) - (L.t + θ * ε)) < 1 := by linarith
  have c2 : L.b21 * (1 - L.t - 2 * (θ * ε)) < L.d2 := by
    have := (lt_div_iff₀ P.b21).1 (show 1 - L.t - 2 * (θ * ε) < L.s by linarith [T.st])
    linarith
  have c3 : L.d3 < L.b31 * (L.t + θ * ε) := by
    have := (div_lt_iff₀ P.b31).1 (show L.t < L.t + θ * ε by linarith)
    linarith
  have c4 : L.d1 * (1 - L.t - 2 * (θ * ε)) < L.b12 := by
    have := (lt_div_iff₀ P.d1).1 (show 1 - L.t - 2 * (θ * ε) < L.p by linarith [T.st, T.sp])
    linarith
  have c5 : L.d1 * (L.t + θ * ε) < L.b13 := by
    have := (lt_div_iff₀ P.d1).1 (show L.t + θ * ε < L.q by linarith)
    linarith
  have k := (R.p213.quad _ _ a0 (by linarith [T.t0]) (by linarith) c1 c2 c3 c4 c5).2.2.1
  simp only [h_swap, h_rot] at k
  rw [show perm231 (perm132 3) = 3 by decide, show perm231 (perm132 1) = 2 by decide, h_three, h_two] at k
  simp only [Letters.dot, vw] at k ⊢
  linear_combination k

theorem exists_flatRows (S : Shape L) (G : Gram L) (R : Rows30 L) : ∃ Q A P T b β, Flat L Q A P T b β ∧ FlatRows L A P T b β := by
  obtain ⟨Q, A, P, T, b, β, F⟩ := exists_flat G
  refine ⟨Q, A, P, T, b, β, F, ?_⟩
  have T' := S.ratios
  have M := metric S G R
  have N0 := N_pos T' M
  have A0 := A_pos T' M
  have div : ∀ {Y X : ℝ}, 0 ≤ Y → Y = Q * X → 0 ≤ X := fun h e => nonneg_of_mul_nonneg_right (by rw [← e]; exact h) F.Q0
  have div' : ∀ {Y X : ℝ}, 0 < Y → Y = Q * X → 0 < X := fun h e => pos_of_mul_pos_right (by rw [← e]; exact h) F.Q0.le
  have qp := (quadW S R T'.sp.le le_rfl).2.1
  have ql := (quadL S R).2
  have hu := (hubEnds S R).2.1
  have r1 : 0 ≤ b - (1 - L.t) := div (quadM S R) (by simp only [Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring)
  have r2 : 0 ≤ L.s - b := div M.P0 (by simp only [Letters.P, Letters.vn, vy, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring)
  have r3 : 0 < β := div' N0 (by simp only [Letters.N, F.g33, F.g23]; ring)
  have r4 : 0 < b - β := div' A0 (by simp only [Letters.N, Letters.P, Letters.Y, Letters.vn, vy, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring)
  have r5 : 0 ≤ L.E * β - (L.p - b) := div M.D0 (by simp only [Letters.D, Letters.E, Letters.uL, vy, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring)
  have r6 : 0 ≤ A + L.K * P - (L.p - b) * (b + L.k - L.K * β) :=
    div qp (by simp only [Letters.K, Letters.uW, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring)
  have r7 : 0 ≤ (1 - L.η) * (A - L.E * P) - (L.E * β - (L.p - b)) * (1 - (1 - L.η) * b) :=
    div ql (by simp only [Letters.E, Letters.uL, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring)
  have r8 : 0 ≤ L.E * (L.d1 * P + T) - (L.d1 * A + P) - (L.E * β - (L.p - b)) * (L.d1 * b + L.d2 - β) :=
    div hu (by simp only [Letters.E, Letters.uL, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring)
  have η1 : 0 < 1 - L.η := sub_pos.2 (T'.hr.trans T'.r1)
  have b1 : b < 1 := by linarith [T'.sp, T'.p1]
  have k1 : 0 ≤ 1 - (1 - L.η) * b := by
    have := mul_le_mul_of_nonneg_left b1.le η1.le
    linarith [T'.h0]
  refine ⟨by linarith, by linarith, r3, by linarith, r5, by linarith, ?_, by linarith⟩
  have := nonneg_of_mul_nonneg_right (show 0 ≤ (1 - L.η) * (A - L.E * P) by linarith [mul_nonneg r5 k1]) η1
  linarith

theorem mu_eq' (P : Pos L) : L.mu = L.c + 1 / L.b21 := by
  rw [mu_eq P]; unfold Letters.s
  have := P.d2.ne'
  have := P.b21.ne'
  field_simp

theorem om_eq' (P : Pos L) : L.om = L.K + 1 / L.b31 := by
  rw [om_eq P]; unfold Letters.t
  have := P.d3.ne'
  have := P.b31.ne'
  field_simp

/-- **Two corners at the same level.** In the view `a + v n` the corners `2`, `3` have the height `Y = P + v T`, and `1` is higher by `X = A + v P`. The two
inequalities say that the cap `6` is lower, and the cap `4` higher than the corners `2`, `3`. If the corner `1` is on the outline, the level line of `3` gives a
motion. If the cap `4` hides the edge `01`, the view is unimodal after a small turn that lifts `2` over `3`. -/
theorem no_level (S : Shape L) (R : Rows30 L) (hA : RowA L) (F : Flat L Q A P T b β) (H : FlatRows L A P T b β) {v : ℝ} (v0 : 0 < v) (v1 : L.d1 * v < 1)
    (vc : v < L.c) (X0 : 0 < A + v * P) (g1 : L.b21 * (A + v * P) < P + v * T) (g2 : P + v * T < L.b31 * (A + v * P)) : False := by
  have P' := S.pos
  have T' := S.ratios
  have s1 : L.s < 1 := T'.sp.trans T'.p1
  have v2 : v < 1 := by
    have := mul_le_mul_of_nonneg_right S.d1 v0.le
    linarith
  have βv := mul_pos H.β0 v0
  have βv1 := mul_lt_mul_of_pos_left v2 H.β0
  obtain ⟨z, hz⟩ : ∃ z, z = b - β * v := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = z + v - 1 := ⟨_, rfl⟩
  have z0 : 0 < z := by linarith [H.βb]
  have zs : z < L.s := by linarith [H.bs]
  have yt : 0 < y + L.t := by
    have := mul_pos v0 (show 0 < 1 - β by linarith [H.βb, H.bs])
    linarith [H.tb]
  have Y0 : 0 < P + v * T := (mul_pos P'.b21 X0).trans g1
  have Q0 := F.Q0
  -- the heights of the vertices
  have hm : ∀ θ : ℝ, L.dot (0, 1, 0) (1, -(z - θ), y - θ) = Q * (P + v * T + θ * (1 - β)) := fun θ => by
    simp only [hy, hz, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  have hw : ∀ θ : ℝ, L.dot vw (1, -(z - θ), y - θ) = Q * (P + v * T - θ * β) := fun θ => by
    simp only [hy, hz, vw, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  have hM : ∀ θ : ℝ, L.dot L.uM (1, -(z - θ), y - θ) = L.c * (Q * (P + v * T - θ * β)) + Q * (A + v * P - θ * (L.s - b)) := fun θ => by
    simp only [hy, hz, Letters.uM, Letters.c, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  have hW : ∀ θ : ℝ, L.dot L.uW (1, -(z - θ), y - θ) = L.K * (Q * (P + v * T + θ * (1 - β))) + Q * (A + v * P + θ * (b - 1 + L.t)) := fun θ => by
    simp only [hy, hz, Letters.uW, Letters.K, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  have hl : L.dot (1, 0, 0) (1, -(z - 0), y - 0) = Q * (P + v * T + (A + v * P)) := by
    simp only [hy, hz, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  have compM : ∀ θ : ℝ, L.b21 * (A + v * P - θ * (L.s - b)) < P + v * T - θ * β →
      L.dot L.uM (1, -(z - θ), y - θ) / L.mu < L.dot vw (1, -(z - θ), y - θ) := fun θ h => by
    rw [div_lt_iff₀ P'.mu, hM, hw, mu_eq' P']
    have := mul_lt_mul_of_pos_left ((lt_div_iff₀' P'.b21).2 h) Q0
    linear_combination this
  have compW : ∀ θ : ℝ, P + v * T + θ * (1 - β) < L.b31 * (A + v * P + θ * (b - 1 + L.t)) →
      L.dot (0, 1, 0) (1, -(z - θ), y - θ) < L.dot L.uW (1, -(z - θ), y - θ) / L.om := fun θ h => by
    rw [lt_div_iff₀ P'.om, hW, hm, om_eq' P']
    have := mul_lt_mul_of_pos_left ((div_lt_iff₀' P'.b31).2 h) Q0
    linear_combination this
  have eη : L.b32 * L.η = L.d3 := mul_div_cancel₀ _ P'.b32.ne'
  have es : L.b21 * L.s = L.d2 := mul_div_cancel₀ _ P'.b21.ne'
  have et : L.b31 * L.t = L.d3 := mul_div_cancel₀ _ P'.b31.ne'
  have er : L.d2 * L.r = L.b23 := mul_div_cancel₀ _ P'.d2.ne'
  have dv : v ≤ L.d3 * v := le_mul_of_one_le_left v0.le S.d3.le
  rcases le_or_gt y (L.η * z) with c | c
  · -- the cap 4 hides the edge 01
    have small := (eventually_pos (-1) z0).and ((eventually_pos (-1) yt).and
      ((eventually_pos (L.b21 * (L.s - b) - β) (sub_pos.2 g1)).and (eventually_pos (L.b31 * (b - 1 + L.t) - (1 - β)) (sub_pos.2 g2))))
    obtain ⟨θ, ⟨k1, k2, k3, k4⟩, θ0⟩ := (small.and self_mem_nhdsWithin).exists
    replace θ0 : 0 < θ := θ0
    have neg : ∀ w : ℝ × ℝ × ℝ, L.dot w (-1, z - θ, -(y - θ)) = -L.dot w (1, -(z - θ), y - θ) := fun w => by simp only [Letters.dot]; ring
    have hη : 0 < θ * (1 - L.η) := mul_pos θ0 (sub_pos.2 (T'.hr.trans T'.r1))
    refine hA (z - θ) (-(y - θ)) (by linarith) (by linarith) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have e : 1 - (z - θ) - -(y - θ) = v := by rw [hy]; ring
      rw [e]; exact v1
    · have e : z - θ + -(y - θ) - 1 = -v := by rw [hy]; ring
      rw [e]; linarith
    · rw [← es]; exact mul_lt_mul_of_pos_left (by linarith) P'.b21
    · rw [← et]; exact mul_lt_mul_of_pos_left (by linarith) P'.b31
    · have := mul_pos P'.b32 (show 0 < L.η * (z - θ) - (y - θ) by linarith)
      rw [← eη]; linarith
    · rw [h_three, h_six P', neg, neg, neg_div]
      exact neg_lt_neg (compM θ (by linarith))
    · rw [h_two, h_three, neg, neg, hm, hw]
      have := mul_pos Q0 θ0
      linarith
    · rw [h_four P', h_two, neg, neg, neg_div]
      exact neg_lt_neg (compW θ (by linarith))
  · -- the corner 1 is on the outline
    have y0 : 0 < y := (mul_pos T'.h0 z0).trans c
    have yz : y < z := by linarith
    have yr : y < L.r * z := by
      have := mul_lt_mul_of_pos_left zs (sub_pos.2 T'.r1)
      unfold Letters.c at vc
      linarith
    have q0 : 0 < y / z := div_pos y0 z0
    have e1 : 1 / z + y / z - 1 = v / z := by rw [hy]; field_simp; ring
    have sc : ∀ w : ℝ × ℝ × ℝ, L.dot w (1 / z, -1, y / z) = L.dot w (1, -(z - 0), y - 0) / z := fun w => by
      simp only [Letters.dot]; field_simp; ring
    have M0 := compM 0 (by linarith)
    have W0 := compW 0 (by linarith)
    refine R.p213.levelOfACorner (1 / z) (y / z) ?_ ?_ ?_ ?_ ?_ ?_ ((div_lt_one z0).2 yz) ?_ ?_ ?_ ?_ ?_
    · change L.d3 < L.b32 * (y / z)
      rw [← eη]; exact mul_lt_mul_of_pos_left ((lt_div_iff₀ z0).2 c) P'.b32
    · change L.d2 * (1 - y / z) < 1 + L.b21
      linarith [mul_pos P'.d2 q0, S.h21]
    · change L.b21 < L.d2 * (1 / z)
      rw [mul_one_div, lt_div_iff₀ z0, ← es]; exact mul_lt_mul_of_pos_left zs P'.b21
    · change y / z < L.d3 * (1 / z + y / z - 1)
      rw [e1, ← mul_div_assoc]; exact div_lt_div_of_pos_right (by linarith) z0
    · change L.d1 * (1 / z + y / z - 1) < 1 / z
      rw [e1, ← mul_div_assoc]; exact div_lt_div_of_pos_right v1 z0
    · change L.d2 * (y / z) < L.b23
      rw [← er]; exact mul_lt_mul_of_pos_left ((div_lt_iff₀ z0).2 yr) P'.d2
    all_goals simp only [h_swap, h_rot]
    · rw [show perm231 (perm132 3) = 3 by decide, show perm231 (perm132 1) = 2 by decide, h_three, h_two, sc, sc, hm, hw]
      simp
    · rw [show perm231 (perm132 3) = 3 by decide, show perm231 (perm132 2) = 1 by decide, h_three, h_one, sc, sc, hl, hw]
      refine div_le_div_of_nonneg_right ?_ z0.le
      have := mul_pos Q0 X0
      linarith
    · rw [show perm231 (perm132 3) = 3 by decide, show perm231 (perm132 4) = 4 by decide, h_three, h_four P', sc, sc, div_right_comm]
      refine div_le_div_of_nonneg_right ?_ z0.le
      refine le_trans (le_of_eq ?_) W0.le
      rw [hm, hw]; ring
    · rw [show perm231 (perm132 3) = 3 by decide, h_three, sc, hw]
      exact (div_pos (mul_pos Q0 (by linarith)) z0).le
    · rw [show perm231 (perm132 3) = 3 by decide, show perm231 (perm132 5) = 6 by decide, h_three, h_six P', sc, sc, div_right_comm]
      exact div_le_div_of_nonneg_right M0.le z0.le

/-! ### The sweep -/

/-- On the way from `v = 0` to `v = α / d₁` there is a view with `b₂₁ X < Y < b₃₁ X`. -/
theorem exists_level {A P T E K d1 b21 b31 α : ℝ} (A0 : 0 < A) (F0 : 0 < A + K * P) (E0 : 0 < E) (d0 : 0 < d1) (dK : 1 < d1 * K) (b0 : 0 < b21) (α0 : 0 < α)
    (α1 : α ≤ 1) (hE : 1 < b31 * E) (A1 : E * P ≤ A) (hub : d1 * A + P ≤ E * (d1 * P + T))
    (c : (1 - α) * (b21 + d1) * E < (α - b21 * E) * (d1 * K - 1)) :
    ∃ v, 0 < v ∧ d1 * v < α ∧ 0 < A + v * P ∧ b21 * (A + v * P) < P + v * T ∧ P + v * T < b31 * (A + v * P) := by
  have M0 : 0 < d1 * K - 1 := sub_pos.2 dK
  have n0 : 0 ≤ (1 - α) * (b21 + d1) := mul_nonneg (by linarith) (by linarith)
  have b31p : 0 < b31 := pos_of_mul_pos_left (zero_lt_one.trans hE) E0.le
  have bE : b21 * E < α := by
    have := pos_of_mul_pos_left ((mul_nonneg n0 E0.le).trans_lt c) M0.le
    linarith
  have bb : b21 < b31 := lt_of_mul_lt_mul_right (show b21 * E < b31 * E by linarith) E0.le
  have Xp : ∀ v, 0 ≤ v → d1 * v ≤ 1 → 0 < A + v * P := fun v v0 v1 => by
    rcases le_or_gt 0 P with p | p
    · linarith [mul_nonneg v0 p]
    · have : v ≤ K := le_of_mul_le_mul_left (by linarith) d0
      linarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 this) p.le]
  have X1 : 0 < d1 * A + P := by
    have h := mul_pos d0 (Xp (1 / d1) (by positivity) (by rw [mul_one_div_cancel d0.ne']))
    have e : d1 * (A + 1 / d1 * P) = d1 * A + P := by field_simp
    rwa [e] at h
  have Y1 : 0 < d1 * P + T := pos_of_mul_pos_right (X1.trans_le hub) E0.le
  have key : b21 * (d1 * A + α * P) - (d1 * P + α * T) < 0 := by
    have t1 := mul_nonneg (mul_pos M0 b0).le (sub_nonneg.2 hub)
    have t2 := mul_nonneg n0 (mul_pos d0 F0).le
    have t3 := mul_nonneg n0 (sub_nonneg.2 hub)
    have t4 := mul_pos Y1 (sub_pos.2 c)
    by_contra h
    have := mul_nonneg M0.le (not_lt.1 h)
    linarith
  obtain ⟨u, hu⟩ : ∃ u, d1 * u = α := ⟨α / d1, mul_div_cancel₀ _ d0.ne'⟩
  have u0 : 0 < u := pos_of_mul_pos_right (by rw [hu]; exact α0) d0.le
  have f1 : 0 < P + u * T - b21 * (A + u * P) := by
    refine pos_of_mul_pos_right (a := d1) ?_ d0.le
    rw [← hu] at key; linarith
  have p0 : 0 < b31 * A - P := by
    rcases le_or_gt P 0 with p | p
    · linarith [mul_pos b31p A0]
    · linarith [mul_le_mul_of_nonneg_left A1 b31p.le, mul_pos (sub_pos.2 hE) p]
  obtain ⟨v, v0, v1, k1, k2⟩ : ∃ v, 0 ≤ v ∧ v < u ∧ 0 ≤ P + v * T - b21 * (A + v * P) ∧ 0 < b31 * (A + v * P) - (P + v * T) := by
    rcases le_or_gt 0 (P - b21 * A) with q | q
    · exact ⟨0, le_rfl, u0, by linarith, by linarith⟩
    · obtain ⟨r, hr⟩ : ∃ r, r = (b21 * A - P) / ((P + u * T - b21 * (A + u * P)) + (b21 * A - P)) := ⟨_, rfl⟩
      have D0 : 0 < (P + u * T - b21 * (A + u * P)) + (b21 * A - P) := by linarith
      have r0 : 0 < r := by rw [hr]; exact div_pos (by linarith) D0
      have r1 : r < 1 := by rw [hr, div_lt_one D0]; linarith
      have e : r * ((P + u * T - b21 * (A + u * P)) + (b21 * A - P)) = b21 * A - P := by rw [hr, div_mul_cancel₀ _ D0.ne']
      have z : P + r * u * T - b21 * (A + r * u * P) = 0 := by linear_combination e
      have ru : r * u < u := mul_lt_of_lt_one_left u0 r1
      have := mul_pos (sub_pos.2 bb) (Xp (r * u) (mul_pos r0 u0).le (by linarith [mul_lt_mul_of_pos_left ru d0]))
      exact ⟨r * u, (mul_pos r0 u0).le, ru, z.symm.le, by linarith⟩
  obtain ⟨ε, ⟨h1, h2⟩, ε0⟩ := (((eventually_pos (-1) one_pos).and (eventually_pos ((u - v) * (b31 * P - T)) k2)).and self_mem_nhdsWithin).exists
  replace ε0 : 0 < ε := ε0
  have ev := mul_pos ε0 (sub_pos.2 v1)
  have ev' := mul_pos (show 0 < 1 - ε by linarith) (sub_pos.2 v1)
  have lt : v + ε * (u - v) < u := by linarith
  have dl := mul_lt_mul_of_pos_left lt d0
  refine ⟨v + ε * (u - v), by linarith, by linarith, Xp _ (by linarith) (by linarith), ?_, by linarith⟩
  have := mul_nonneg (show 0 ≤ 1 - ε by linarith) k1
  have := mul_pos ε0 f1
  linarith

/-- The hypotheses of `exists_level` can be satisfied. -/
example : ∃ v : ℝ, 0 < v ∧ 1 * v < 1 ∧ 0 < 1 + v * 0 ∧ 1 / 2 * (1 + v * 0) < 0 + v * 3 ∧ 0 + v * 3 < 3 * (1 + v * 0) :=
  exists_level (E := 1 / 2) (K := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- **The sweep over the views in which `2` and `3` are at the same level.** -/
theorem levelPlane_closed (S : Shape L) (G : Gram L) (R : Rows30 L) (hA : RowA L) (c1 : 1 < L.b31 * L.E)
    (c2 : (1 - min 1 (L.d1 * L.c)) * (L.b21 + L.d1) * L.E < (min 1 (L.d1 * L.c) - L.b21 * L.E) * (L.d1 * L.K - 1)) : False := by
  obtain ⟨Q, A, P, T, b, β, F, H⟩ := exists_flatRows S G R
  have P' := S.pos
  have T' := S.ratios
  have E0 : 0 < L.E := T'.EU.1.trans T'.EU.2.1
  have K1 : 1 < L.K := by unfold Letters.K; linarith [T'.tk]
  have dK : 1 < L.d1 * L.K := by linarith [mul_le_mul_of_nonneg_right S.d1 (zero_lt_one.trans K1).le]
  have β1 : β < 1 := by linarith [H.βb, H.bs, T'.sp, T'.p1]
  have U0 : 0 < b + L.k - L.K * β := by
    have h1 := mul_pos (sub_pos.2 T'.tk) (sub_pos.2 β1)
    unfold Letters.K; linarith [H.βb, T'.t0]
  have F0 : 0 < A + L.K * P := (mul_pos (show 0 < L.p - b by linarith [H.bs, T'.sp]) U0).trans_le H.W
  have Z0 : 0 ≤ L.d1 * b + L.d2 - β := by linarith [mul_pos P'.d1 (H.β0.trans H.βb), S.d2]
  obtain ⟨v, v0, v1, X0, g1, g2⟩ := exists_level (T := T) (α := min 1 (L.d1 * L.c)) F.A0 F0 E0 P'.d1 dK P'.b21 (lt_min one_pos (mul_pos P'.d1 T'.c_bounds.1))
    (min_le_left _ _) c1 H.A1 (by linarith [H.hub, mul_nonneg H.j0 Z0]) c2
  exact no_level S R hA F H v0 (v1.trans_le (min_le_left _ _)) (lt_of_mul_lt_mul_left (v1.trans_le (min_le_right _ _)) P'.d1.le) X0 g1 g2

end Minimality.TricappedRows
