module

public import MinimalityExtra.WallsInTheOtherOrder
public import MinimalityExtra.PentagonalBipyramid.Statements1

/-!
# A bipyramid with three walls

Proof of `BipyramidWithThreeWallsLocally`. The views are `TwoWalls.view x r`, as in `TwoWalls.lean`.

- `no_room`, `no_room_vectors`: The inequality at the end of the first step, for numbers and for vectors.
- `Walls3`: The hypotheses, without the inequality for `p`, `q` and `l`. `Walls3.map`: They do not change under a linear bijection.
- `Walls3.old`: The hypotheses of `BipyTwoWallsInOtherOrderHasLargeAngle` are satisfied, so the angle at `15` is at least 90 degrees.
- `Walls3.closer`, `Walls3.l_le_q`: From the walls it follows that `l ≤ q`.
- `Walls3.row_c`, `Walls3.row_01`: One comparison of heights at the wall `c`, and one in the view along the side `01`.
- `not_both`: The edge `26` passes in front of the diagonal `13`.
- `Walls3.unimodal`: In the view along the edge `15` the view is unimodal if `0` is higher than `6`.
- `Walls3.finish`: The theorem with the exact inequality `Room`. `room_of_lt`: The simple inequality is enough.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.ThreeWalls

open Minimality.TricappedViews (on off off')
open Minimality.SideWall (Edge Low cycle4 cycle5)
open Minimality (det3_expand)
open PlaneThroughTwoEdges (Bip left outer_of)
open TwoWalls (view inner_view near rows outline4 outline_a edge_53 edge_36 orient coordinates neg_side neg_side' same)
open EdgeViewOfABipyramid (adjoint_inner)
open AnglesOfABipyramid (bip_of cross_inner)
open WallsInTheOtherOrder (Walls)

variable {x : Fin 7 → ℝ³} {s : ℝ} {U V : Fin 5 → ℝ³} {v w : ℝ³} {a b c p q l m t : ℝ}

/-! ### The inequality -/

/-- `X` is a product along the edge, `W` is a height in the view perpendicular to the edge. The row `h3` says that `W` is large, and the ball `h4` says that it is small. So `size` is impossible. The other hypotheses are possible: `G = p = q = 1`, `V = W = 1 / 4`, `X = l = τ = 1 / 2`, `n = 0`. -/
theorem no_room {G V W X τ n : ℝ} (hG : 0 < G) (hV : 0 < V) (p0 : 0 < p) (q0 : 0 < q) (l0 : 0 < l) (lq : l ≤ q) (τ0 : 0 < τ) (h1 : q * V ≤ p * W) (hN : 0 ≤ n * G - (p - 1) * X)
    (h3 : l * (V + τ ^ 2 * G) + τ * (n * G - (p - 1) * X) ≤ q * V - (p - 1) * W) (h4 : X ^ 2 * V + W ^ 2 * G ≤ X * (G * V))
    (size : ∀ z, 0 < z → z < 1 → 0 ≤ n - (p - 1) * z → p * (q - l * p) * (z * (1 - z)) < q ^ 2 * (l * τ ^ 2 + τ * (n - (p - 1) * z))) : False := by
  have W0 : 0 < W := pos_of_mul_pos_right ((mul_pos q0 hV).trans_le h1) p0.le
  have GV := mul_pos hG hV
  have X0 : 0 < X := by
    refine pos_of_mul_pos_left (b := G * V) (lt_of_lt_of_le ?_ h4) GV.le
    positivity
  have XG : X < G := by
    have : 0 < (X * V) * (G - X) := by linarith [mul_pos (pow_pos W0 2) hG]
    linarith [pos_of_mul_pos_right this (mul_pos X0 hV).le]
  -- `W` is small
  have small : q * W * G ≤ p * (X * (G - X)) := by
    have e1 : q * (W ^ 2 * G) ≤ X * (G - X) * (p * W) := by
      have := mul_le_mul_of_nonneg_left h1 (mul_pos X0 (sub_pos.2 XG)).le
      have := mul_le_mul_of_nonneg_left h4 q0.le
      linarith
    refine le_of_mul_le_mul_right ?_ W0
    linarith
  -- `W` is large
  have K0 : 0 < l * τ ^ 2 * G + τ * (n * G - (p - 1) * X) := add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg τ0.le hN)
  have large : q * (l * τ ^ 2 * G + τ * (n * G - (p - 1) * X)) ≤ W * (q - l * p) := by
    have i2 := mul_le_mul_of_nonneg_left h3 q0.le
    have i3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 lq)
    linarith
  have M0 : 0 < q - l * p := pos_of_mul_pos_right ((mul_pos q0 K0).trans_le large) W0.le
  have i := size (X / G) (div_pos X0 hG) ((div_lt_one hG).2 XG) (by
    have : n - (p - 1) * (X / G) = (n * G - (p - 1) * X) / G := by field_simp
    rw [this]; exact div_nonneg hN hG.le)
  have i' := mul_lt_mul_of_pos_right i (mul_pos hG hG)
  have e1 : p * (q - l * p) * (X / G * (1 - X / G)) * (G * G) = (q - l * p) * (p * (X * (G - X))) := by field_simp
  have e2 : q ^ 2 * (l * τ ^ 2 + τ * (n - (p - 1) * (X / G))) * (G * G) = q * G * (q * (l * τ ^ 2 * G + τ * (n * G - (p - 1) * X))) := by field_simp
  rw [e1, e2] at i'
  have j1 := mul_le_mul_of_nonneg_left large (mul_pos q0 hG).le
  have j2 := mul_le_mul_of_nonneg_left small M0.le
  linarith

/-- `no_room` for vectors. `d` is the view perpendicular to the edge `T`, and `C` is in the ball with the diameter `-T`. -/
theorem no_room_vectors {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {T C P d : F} {τ n : ℝ} (T0 : T ≠ 0) (d0 : d ≠ 0) (dT : ⟪d, T⟫ = 0) (hP : P = p • C - q • d + n • T)
    (p0 : 0 < p) (q0 : 0 < q) (l0 : 0 < l) (lq : l ≤ q) (τ0 : 0 < τ) (angle : 0 ≤ ⟪d, P⟫) (low : 0 ≤ ⟪T, P - C⟫) (row : ⟪d + τ • T, (P - C) + l • (d + τ • T)⟫ ≤ 0) (ball : 0 ≤ ⟪C, -T - C⟫)
    (size : ∀ z, 0 < z → z < 1 → 0 ≤ n - (p - 1) * z → p * (q - l * p) * (z * (1 - z)) < q ^ 2 * (l * τ ^ 2 + τ * (n - (p - 1) * z))) : False := by
  have hG := real_inner_self_pos.2 T0
  have hV := real_inner_self_pos.2 d0
  have Td : ⟪T, d⟫ = 0 := by rw [real_inner_comm]; exact dT
  have CT := real_inner_comm C T
  have Cd := real_inner_comm C d
  have bessel := real_inner_self_nonneg (x := (⟪T, T⟫ * ⟪d, d⟫) • C - (⟪C, T⟫ * ⟪d, d⟫) • T - (⟪C, d⟫ * ⟪T, T⟫) • d)
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, dT, Td, CT, Cd] at bessel
  subst hP
  simp only [inner_add_left, inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_left, real_inner_smul_right, dT, Td, CT, Cd] at angle low row ball
  have h4 : ⟪C, T⟫ ^ 2 * ⟪d, d⟫ + ⟪C, d⟫ ^ 2 * ⟪T, T⟫ ≤ ⟪C, C⟫ * (⟪T, T⟫ * ⟪d, d⟫) := by
    refine le_of_mul_le_mul_right ?_ (mul_pos hG hV)
    linarith
  refine no_room (X := -⟪C, T⟫) (W := ⟪C, d⟫) (n := n) hG hV p0 q0 l0 lq τ0 (by linarith) (by linarith) (by linarith) ?_ size
  have := mul_le_mul_of_nonneg_right (show ⟪C, C⟫ ≤ -⟪C, T⟫ by linarith) (mul_pos hG hV).le
  linarith

/-- The exact inequality. `x 6 - x 1 = p • (x 0 - x 1) + q • (x 2 - x 1) + m • (x 1 - x 5)`, and `t` is the view perpendicular to `15`. -/
def Room (a b c p q l m : ℝ) : Prop := ∀ t z, a ≤ t → t ≤ b → 0 < z → z < 1 → 0 ≤ m - q * (1 - t) - (p - 1) * z →
  p * (q - l * p) * (z * (1 - z)) < q ^ 2 * (l * (c - t) ^ 2 + (c - t) * (m - q * (1 - t) - (p - 1) * z))

theorem room_of_lt (hbc : b < c) (l0 : 0 < l) (h : p * (q - l * p) < 4 * l * (q * (c - b)) ^ 2) : Room a b c p q l m := by
  intro t z _ tb z0 z1 hN
  have u := sub_pos.2 hbc
  have k1 : (c - b) ^ 2 ≤ (c - t) ^ 2 := pow_le_pow_left₀ u.le (by linarith) 2
  have k2 := mul_nonneg (sq_nonneg q) (mul_nonneg (show 0 ≤ c - t by linarith) hN)
  have k3 := mul_le_mul_of_nonneg_left k1 (mul_nonneg (sq_nonneg q) l0.le)
  have zz := mul_pos z0 (sub_pos.2 z1)
  have k4 := mul_lt_mul_of_pos_right h zz
  have k5 := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg q) l0.le) (sq_nonneg (c - b))) (sq_nonneg (2 * z - 1))
  linarith

/-! ### The hypotheses -/

/-- A bipyramid with walls at `a < b < c`. The numbers `p`, `q`, `l` are ratios. -/
structure Walls3 (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b c p q l : ℝ) : Prop where
  a0 : IsOuterNormal x {0, 1, 5} (U 0)
  a1 : IsOuterNormal x {1, 2, 5} (U 1)
  a2 : IsOuterNormal x {2, 3, 5} (U 2)
  a3 : IsOuterNormal x {3, 4, 5} (U 3)
  a4 : IsOuterNormal x {0, 4, 5} (U 4)
  b0 : IsOuterNormal x {0, 1, 6} (V 0)
  b1 : IsOuterNormal x {1, 2, 6} (V 1)
  b2 : IsOuterNormal x {2, 3, 6} (V 2)
  b3 : IsOuterNormal x {3, 4, 6} (V 3)
  b4 : IsOuterNormal x {0, 4, 6} (V 4)
  hab : a < b
  hbc : b < c
  hc : c < 1
  u3a : ⟪U 3, view x a⟫ = 0
  v0a : 0 < ⟪V 0, view x a⟫
  v3b : ⟪V 3, view x b⟫ = 0
  v3c : ⟪V 3, view x c⟫ < 0
  v4c : ⟪V 4, view x c⟫ = 0
  u4c : 0 < ⟪U 4, view x c⟫
  u2 : ⟪U 2, x 0 - x 1⟫ < 0
  v2 : ⟪V 2, x 0 - x 1⟫ < 0
  u3 : 0 ≤ ⟪U 3, x 0 - x 1⟫
  h4 : det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) < 0
  h0 : 0 < det3 (x 1 - x 0) (x 5 - x 0) (x 6 - x 0) * det3 (x 3 - x 0) (x 5 - x 0) (x 6 - x 0)
  hp : p * ⟪U 1, x 0 - x 1⟫ = ⟪U 1, x 6 - x 1⟫
  hq : q * ⟪U 0, x 2 - x 1⟫ = ⟪U 0, x 6 - x 1⟫
  hl : l * ⟪V 3, view x c⟫ = ⟪V 3, x 0 - x 6⟫

theorem Walls3.map (W : Walls3 x U V a b c p q l) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Walls3 (fun i => A (x i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) a b c p q l := by
  have n : ∀ {t m}, IsOuterNormal x t m → IsOuterNormal (fun i => A (x i)) t (LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) m) := fun h i hi j => by
    simpa only [adjoint_inner] using h i hi j
  have hv : ∀ r, view (fun i => A (x i)) r = A (view x r) := fun r => by simp only [view, map_sub, map_smul]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ p q r, det3 (A p) (A q) (A r) = c * det3 p q r := ⟨_, PairOfOutlines.det3_map (A : ℝ³ →ₗ[ℝ] ℝ³)⟩
  have c0 : c ≠ 0 := by
    rintro rfl
    have := hc (A.symm !₂[1, 0, 0]) (A.symm !₂[0, 1, 0]) (A.symm !₂[0, 0, 1])
    simp [det3] at this
  have cc := mul_self_pos.2 c0
  have e : ∀ p q r p' q' r', det3 (A p) (A q) (A r) * det3 (A p') (A q') (A r') = c * c * (det3 p q r * det3 p' q' r') := fun p q r p' q' r' => by rw [hc, hc]; ring
  exact { a0 := n W.a0, a1 := n W.a1, a2 := n W.a2, a3 := n W.a3, a4 := n W.a4, b0 := n W.b0, b1 := n W.b1, b2 := n W.b2, b3 := n W.b3, b4 := n W.b4
          hab := W.hab, hbc := W.hbc, hc := W.hc
          u3a := by rw [hv, adjoint_inner]; exact W.u3a
          v0a := by rw [hv, adjoint_inner]; exact W.v0a
          v3b := by rw [hv, adjoint_inner]; exact W.v3b
          v3c := by rw [hv, adjoint_inner]; exact W.v3c
          v4c := by rw [hv, adjoint_inner]; exact W.v4c
          u4c := by rw [hv, adjoint_inner]; exact W.u4c
          u2 := by rw [← map_sub, adjoint_inner]; exact W.u2
          v2 := by rw [← map_sub, adjoint_inner]; exact W.v2
          u3 := by rw [← map_sub, adjoint_inner]; exact W.u3
          h4 := by simp only [← map_sub, e]; exact mul_neg_of_pos_of_neg cc W.h4
          h0 := by simp only [← map_sub, e]; exact mul_pos cc W.h0
          hp := by simp only [← map_sub, adjoint_inner]; exact W.hp
          hq := by simp only [← map_sub, adjoint_inner]; exact W.hq
          hl := by rw [hv, ← map_sub, adjoint_inner, adjoint_inner]; exact W.hl }

theorem Walls3.bip (W : Walls3 x U V a b c p q l) : ∃ s, Bip x s 5 6 U V := bip_of W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4

theorem Walls3.p_pos (W : Walls3 x U V a b c p q l) : 0 < p :=
  pos_of_mul_neg_left (b := ⟪U 1, x 0 - x 1⟫) (by rw [W.hp]; exact off W.a1 6 1) (off W.a1 0 1).le

theorem Walls3.q_pos (W : Walls3 x U V a b c p q l) : 0 < q :=
  pos_of_mul_neg_left (b := ⟪U 0, x 2 - x 1⟫) (by rw [W.hq]; exact off W.a0 6 1) (off W.a0 2 1).le

theorem Walls3.l_pos (W : Walls3 x U V a b c p q l) : 0 < l :=
  pos_of_mul_neg_left (b := ⟪V 3, view x c⟫) (by rw [W.hl]; exact off W.b3 0 6) W.v3c.le

/-! ### The first two walls -/

/-- The sides of the pentagon turn around the line `56`, always in the same direction. -/
theorem turns (H : Bip x s 5 6 U V) : 0 < s * det3 (x 1 - x 5) (x 0 - x 5) (x 6 - x 5) ∧ 0 < s * det3 (x 3 - x 5) (x 2 - x 5) (x 6 - x 5) ∧
    0 < s * det3 (x 4 - x 5) (x 3 - x 5) (x 6 - x 5) ∧ 0 < s * det3 (x 0 - x 5) (x 4 - x 5) (x 6 - x 5) := by
  refine ⟨lt_of_lt_of_eq (H.s0p 6 (by decide)) ?_, lt_of_lt_of_eq (H.s2p 6 (by decide)) ?_, lt_of_lt_of_eq (H.s3p 6 (by decide)) ?_, lt_of_lt_of_eq (H.s4p 6 (by decide)) ?_⟩ <;>
  · simp only [det3_expand, det3, PiLp.sub_apply]; ring

/-- The plane of `0`, `5`, `6`. -/
theorem Walls3.turn_30 (W : Walls3 x U V a b c p q l) (H : Bip x s 5 6 U V) : 0 < s * det3 (x 3 - x 5) (x 0 - x 5) (x 6 - x 5) := by
  have h := W.h0
  have e : ∀ i, det3 (x i - x 0) (x 5 - x 0) (x 6 - x 0) = -det3 (x i - x 5) (x 0 - x 5) (x 6 - x 5) := fun i => by simp only [det3, PiLp.sub_apply]; ring
  rw [e, e, neg_mul_neg] at h
  have h1 := (turns H).1
  have : 0 < (s * det3 (x 1 - x 5) (x 0 - x 5) (x 6 - x 5)) * (s * det3 (x 3 - x 5) (x 0 - x 5) (x 6 - x 5)) := by
    linarith [mul_pos (mul_self_pos.2 H.s0) h]
  exact pos_of_mul_pos_right this h1.le

/-- The plane of `1`, `5`, `6` has `2` and `3` on the same side. -/
theorem Walls3.h3 (W : Walls3 x U V a b c p q l) (H : Bip x s 5 6 U V) : 0 < det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) := by
  obtain ⟨t0, t2, t3, t4⟩ := turns H
  have t1 := orient H
  have t30 := W.turn_30 H
  have t41 : s * det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) < 0 := by
    have : (s * det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5)) * (s * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)) < 0 := by
      linarith [mul_neg_of_pos_of_neg (mul_self_pos.2 H.s0) W.h4]
    exact neg_of_mul_neg_left this t1.le
  have t31 : 0 < s * det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5) := by
    have e : (s * det3 (x 0 - x 5) (x 4 - x 5) (x 6 - x 5)) * (s * det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5)) =
        (s * det3 (x 1 - x 5) (x 0 - x 5) (x 6 - x 5)) * (s * det3 (x 4 - x 5) (x 3 - x 5) (x 6 - x 5)) - (s * det3 (x 3 - x 5) (x 0 - x 5) (x 6 - x 5)) * (s * det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5)) := by
      simp only [det3, PiLp.sub_apply]; ring
    refine pos_of_mul_pos_right (a := s * det3 (x 0 - x 5) (x 4 - x 5) (x 6 - x 5)) ?_ t4.le
    rw [e]
    linarith [mul_pos t0 t3, mul_neg_of_pos_of_neg t30 t41]
  refine pos_of_mul_pos_right (a := s * s) ?_ (mul_self_nonneg s)
  linarith [mul_pos t31 t1]

theorem Walls3.v3 (W : Walls3 x U V a b c p q l) : ⟪V 3, x 1 - x 5⟫ < 0 := by
  have h1 := W.v3b
  have h2 := W.v3c
  rw [inner_view] at h1 h2
  exact neg_of_mul_neg_right (a := c - b) (by linarith) (sub_pos.2 W.hbc).le

theorem Walls3.old (W : Walls3 x U V a b c p q l) (H : Bip x s 5 6 U V) : Walls x U V a b where
  a0 := W.a0
  a1 := W.a1
  a2 := W.a2
  a3 := W.a3
  a4 := W.a4
  b0 := W.b0
  b1 := W.b1
  b2 := W.b2
  b3 := W.b3
  b4 := W.b4
  hab := W.hab
  hb := W.hbc.trans W.hc
  u3a := W.u3a
  v3a := by
    have h1 := W.v3b
    rw [inner_view] at h1 ⊢
    linarith [mul_pos_of_neg_of_neg (sub_neg.2 W.hab) W.v3]
  v0a := W.v0a
  v3b := W.v3b
  u4b := by
    have h1 := W.u4c
    rw [inner_view] at h1 ⊢
    linarith [mul_neg_of_pos_of_neg (sub_pos.2 W.hbc) (off W.a4 1 5)]
  h4 := W.h4
  h3 := W.h3 H

theorem Walls3.v4 (W : Walls3 x U V a b c p q l) (H : Bip x s 5 6 U V) : ⟪V 4, x 1 - x 5⟫ < 0 := by
  have h1 := (W.old H).v4 H
  have h2 := W.v4c
  rw [inner_view] at h1 h2
  exact neg_of_mul_neg_right (a := c - b) (by linarith) (sub_pos.2 W.hbc).le

/-! ### The row at the third wall -/

/-- At the third wall, `4` is at least as high as `6`. -/
theorem Walls3.row_c (W : Walls3 x U V a b c p q l) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) : 0 ≤ ⟪view x c, x 4 - x 6⟫ := by
  have O := W.old H
  have c0 : 0 < c := O.a_pos.trans (W.hab.trans W.hbc)
  have u0 : 0 < ⟪U 0, view x c⟫ := by rw [inner_view, on W.a0 1 5]; linarith [off W.a0 2 5]
  have u1 : ⟪U 1, view x c⟫ = 0 := by rw [inner_view, on W.a1 1 5, on W.a1 2 5]; ring
  have u3 : ⟪U 3, view x c⟫ < 0 := by rw [O.u3]; exact mul_neg_of_pos_of_neg (sub_pos.2 (W.hab.trans W.hbc)) (off W.a3 1 5)
  have v0 : 0 < ⟪V 0, view x c⟫ := by
    have h := W.v0a
    rw [inner_view] at h ⊢
    linarith [mul_pos (sub_pos.2 (W.hab.trans W.hbc)) (off' W.b0 1 5)]
  have v1 : ⟪V 1, view x c⟫ < 0 := by
    have e : ⟪V 1, x 2 - x 5⟫ = ⟪V 1, x 1 - x 5⟫ := by
      have := on W.b1 1 2
      rw [inner_sub_right] at this ⊢; rw [inner_sub_right]; linarith
    rw [inner_view, e]
    linarith [mul_pos (sub_pos.2 W.hc) (off' W.b1 1 5)]
  have k : view x c ∈ closure {w | HasOutline x w ![1, 5, 4, 6] ∧ 0 ≤ det3 (x 5 - x 1) (x 4 - x 1) w * det3 (x 4 - x 1) (x 5 - x 1) (x 6 - x 1)} := by
    refine near ![U 0, -U 1, -U 3, U 4, V 0, -V 1, -V 3, V 4] _ (x 6 - x 2) ?_ fun w hw =>
      outline_a H W.h4 (hw 0) (neg_side' (hw 1)) (neg_side' (hw 2)) (hw 3) (hw 4) (neg_side' (hw 5)) (neg_side' (hw 6)) (hw 7)
    intro i
    fin_cases i
    exacts [.inl u0, neg_side (.inr ⟨u1, off W.a1 6 2⟩), neg_side (.inl u3), .inl W.u4c, .inl v0, neg_side (.inl v1), neg_side (.inl W.v3c), .inr ⟨W.v4c, off' W.b4 6 2⟩]
  exact rows (r := ![1, 5, 4, 6]) hL (by decide) k 2 (by decide) 3 (by decide) 4 6 rfl rfl

/-- `x 0 - l • view x c` is on the line `46`. -/
theorem Walls3.line (W : Walls3 x U V a b c p q l) (H : Bip x s 5 6 U V) : ∃ β : ℝ, β ≤ 0 ∧ (x 6 - x 0) + l • view x c = β • (x 4 - x 6) := by
  have o : det3 (x 0 - x 6) (x 4 - x 6) (x 3 - x 6) ≠ 0 := by
    intro e
    have h := H.s4q 3 (by decide)
    have e' : s * -Minimality.det3 (x 4 - x 0) (x 6 - x 0) (x 3 - x 0) = -(s * det3 (x 0 - x 6) (x 4 - x 6) (x 3 - x 6)) := by
      simp only [det3_expand, det3, PiLp.sub_apply]; ring
    rw [e, mul_zero, neg_zero] at e'
    exact h.ne' e'
  have hy := coordinates o ((x 6 - x 0) + l • view x c)
  set α := det3 ((x 6 - x 0) + l • view x c) (x 4 - x 6) (x 3 - x 6) / det3 (x 0 - x 6) (x 4 - x 6) (x 3 - x 6)
  set β := det3 (x 0 - x 6) ((x 6 - x 0) + l • view x c) (x 3 - x 6) / det3 (x 0 - x 6) (x 4 - x 6) (x 3 - x 6)
  set γ := det3 (x 0 - x 6) (x 4 - x 6) ((x 6 - x 0) + l • view x c) / det3 (x 0 - x 6) (x 4 - x 6) (x 3 - x 6)
  have ex : ∀ n : ℝ³, ⟪n, x 6 - x 0⟫ + l * ⟪n, view x c⟫ = α * ⟪n, x 0 - x 6⟫ + β * ⟪n, x 4 - x 6⟫ + γ * ⟪n, x 3 - x 6⟫ := fun n => by
    have := congrArg (fun y => ⟪n, y⟫) hy
    simpa only [inner_add_right, real_inner_smul_right] using this
  have h4 := ex (V 4)
  have h3 := ex (V 3)
  have h0 := ex (V 0)
  rw [on W.b4 6 0, W.v4c, on W.b4 0 6, on W.b4 4 6] at h4
  have g : γ = 0 := by
    have : γ * ⟪V 4, x 3 - x 6⟫ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (off W.b4 3 6).ne
  rw [W.hl, on W.b3 4 6, on W.b3 3 6, ← neg_sub (x 0), inner_neg_right] at h3
  have f : α = 0 := by
    have : α * ⟪V 3, x 0 - x 6⟫ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (off W.b3 0 6).ne
  rw [f, g, on W.b0 6 0] at h0
  rw [f, g, zero_smul, zero_smul, zero_add, add_zero] at hy
  refine ⟨β, ?_, hy⟩
  have v0 : 0 < ⟪V 0, view x c⟫ := by
    have h := W.v0a
    rw [inner_view] at h ⊢
    linarith [mul_pos (sub_pos.2 (W.hab.trans W.hbc)) (off' W.b0 1 5)]
  by_contra! hβ
  linarith [mul_neg_of_pos_of_neg hβ (off W.b0 4 6), mul_pos W.l_pos v0]

/-- `4` is closer to the plane of the face `015` than `6`. This follows from the walls `a` and `c`. -/
theorem Walls3.closer (W : Walls3 x U V a b c p q l) (H : Bip x s 5 6 U V) : 0 < ⟪U 0, x 4 - x 6⟫ := by
  have o1 := orient H
  have o0 : det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) ≠ 0 := by
    intro e; rw [e, mul_zero] at o1; exact lt_irrefl _ o1
  have hα : det3 (x 4 - x 6) (x 1 - x 5) (x 6 - x 5) / det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) < 0 := by
    have e1 : det3 (x 4 - x 6) (x 1 - x 5) (x 6 - x 5) = det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) := by simp only [det3, PiLp.sub_apply]; ring
    rw [e1, ← mul_div_mul_right _ _ o0]
    exact div_neg_of_neg_of_pos W.h4 (mul_self_pos.2 o0)
  obtain ⟨α, β, γ, α0, hy⟩ : ∃ α β γ : ℝ, α < 0 ∧ x 4 - x 6 = α • (x 2 - x 5) + β • (x 1 - x 5) + γ • (x 6 - x 5) := ⟨_, _, _, hα, coordinates o0 _⟩
  have ex : ∀ n : ℝ³, ⟪n, x 4 - x 6⟫ = α * ⟪n, x 2 - x 5⟫ + β * ⟪n, x 1 - x 5⟫ + γ * ⟪n, x 6 - x 5⟫ := fun n => by
    rw [hy]; simp only [inner_add_right, real_inner_smul_right]
  have γ0 : γ ≤ 0 := by
    by_contra! γ0
    have h4 := ex (V 4)
    have h0 := ex (V 0)
    have wc := W.v4c
    have wa := W.v0a
    rw [inner_view] at wc wa
    rw [on W.b4 4 6] at h4
    have k1 : 0 < α * c + β := by
      refine pos_of_mul_neg_left (b := ⟪V 4, x 1 - x 5⟫) ?_ (W.v4 H).le
      have : (α * c + β) * ⟪V 4, x 1 - x 5⟫ = -(γ * ⟪V 4, x 6 - x 5⟫) := by linear_combination α * wc - h4
      rw [this]
      linarith [mul_pos γ0 (off' W.b4 6 5)]
    have e : ⟪V 0, x 6 - x 5⟫ = ⟪V 0, x 1 - x 5⟫ := by
      have := on W.b0 6 1
      rw [inner_sub_right] at this ⊢; rw [inner_sub_right]; linarith
    rw [e] at h0
    have k2 : 0 < α * a + β + γ := by linarith [mul_pos_of_neg_of_neg α0 (sub_neg.2 (W.hab.trans W.hbc))]
    linarith [mul_pos k2 (off' W.b0 1 5), mul_neg_of_neg_of_pos α0 wa, off W.b0 4 6]
  rw [ex, on W.a0 1 5]
  linarith [mul_pos_of_neg_of_neg α0 (off W.a0 2 5), mul_nonneg_of_nonpos_of_nonpos γ0 (off W.a0 6 5).le]

theorem Walls3.l_le_q (W : Walls3 x U V a b c p q l) (H : Bip x s 5 6 U V) : l ≤ q := by
  obtain ⟨β, β0, e⟩ := W.line H
  have h := congrArg (fun y => ⟪U 0, y⟫) e
  have h1 := W.hq
  have h2 := off W.a0 2 5
  have k1 := on W.a0 0 1
  have k2 := on W.a0 1 5
  simp only [inner_add_right, real_inner_smul_right, inner_view] at h
  have k := mul_nonpos_of_nonpos_of_nonneg β0 (W.closer H).le
  have e1 : ⟪U 0, x 2 - x 1⟫ = ⟪U 0, x 2 - x 5⟫ := by simp only [inner_sub_right] at k2 ⊢; linarith
  have e2 : ⟪U 0, x 6 - x 0⟫ = ⟪U 0, x 6 - x 1⟫ := by simp only [inner_sub_right] at k1 ⊢; linarith
  rw [e2, ← h1, e1, k2] at h
  refine sub_nonneg.1 (nonneg_of_mul_nonpos_left (b := ⟪U 0, x 2 - x 5⟫) ?_ h2)
  linarith

/-! ### The row in the view along the side `01` -/

/-- The face `346` is visible in the view along the side `01`. -/
theorem Walls3.v3_01 (W : Walls3 x U V a b c p q l) (H : Bip x s 5 6 U V) : 0 < ⟪V 3, x 0 - x 1⟫ := by
  have o1 := orient H
  have o0 : det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) ≠ 0 := by
    intro e; rw [e, mul_zero] at o1; exact lt_irrefl _ o1
  obtain ⟨p', q', c', p0, c0, e⟩ := (W.old H).direction_34 H
  have hz := coordinates o0 (x 0 - x 1)
  have hα : det3 (x 0 - x 1) (x 1 - x 5) (x 6 - x 5) / det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) < 0 := by
    have e1 : det3 (x 0 - x 1) (x 1 - x 5) (x 6 - x 5) = -det3 (x 1 - x 5) (x 0 - x 5) (x 6 - x 5) := by simp only [det3, PiLp.sub_apply]; ring
    rw [e1, ← mul_div_mul_left _ _ H.s0]
    exact div_neg_of_neg_of_pos (by linarith [(turns H).1]) o1
  set α := det3 (x 0 - x 1) (x 1 - x 5) (x 6 - x 5) / det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)
  set β := det3 (x 2 - x 5) (x 0 - x 1) (x 6 - x 5) / det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)
  set γ := det3 (x 2 - x 5) (x 1 - x 5) (x 0 - x 1) / det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)
  have ex : ∀ n : ℝ³, ⟪n, x 0 - x 1⟫ = α * ⟪n, x 2 - x 5⟫ + β * ⟪n, x 1 - x 5⟫ + γ * ⟪n, x 6 - x 5⟫ := fun n => by
    have := congrArg (fun y => ⟪n, y⟫) hz
    simpa only [inner_add_right, real_inner_smul_right] using this
  have ed : ∀ n : ℝ³, ⟪n, x 3 - x 4⟫ = p' * ⟪n, x 2 - x 5⟫ + q' * ⟪n, x 1 - x 5⟫ + c' * ⟪n, x 6 - x 5⟫ := fun n => by
    rw [e]; simp only [inner_add_right, real_inner_smul_right]
  have g0 : 0 < γ := by
    have h := ex (U 1)
    rw [on W.a1 2 5, on W.a1 1 5] at h
    exact pos_of_mul_neg_left (b := ⟪U 1, x 6 - x 5⟫) (by linarith [off W.a1 0 1]) (off W.a1 6 5).le
  have B0 : 0 < p' * γ - α * c' := by linarith [mul_pos p0 g0, mul_neg_of_neg_of_pos hα c0]
  have k : ∀ n : ℝ³, ⟪n, x 3 - x 4⟫ = 0 → p' * ⟪n, x 0 - x 1⟫ = (p' * β - α * q') * ⟪n, x 1 - x 5⟫ + (p' * γ - α * c') * ⟪n, x 6 - x 5⟫ := fun n hn => by
    rw [ed] at hn; rw [ex]; linear_combination α * hn
  have k1 := k _ (on W.a3 3 4)
  have k2 := k _ (on W.b3 3 4)
  have A0 : p' * β - α * q' < 0 := by
    refine neg_of_mul_pos_left (b := ⟪U 3, x 1 - x 5⟫) ?_ (off W.a3 1 5).le
    linarith [mul_nonneg p0.le W.u3, mul_neg_of_pos_of_neg B0 (off W.a3 6 5)]
  refine pos_of_mul_pos_right (a := p') ?_ p0.le
  rw [k2]
  linarith [mul_pos_of_neg_of_neg A0 W.v3, mul_pos B0 (off' W.b3 6 5)]

/-- The views with the outline `5 3 6 0`, and the diagonal `56` is in front. -/
theorem Walls3.outline_01 (W : Walls3 x U V a b c p q l) (H : Bip x s 5 6 U V) (w0 : ⟪U 0, w⟫ < 0) (w2 : ⟪U 2, w⟫ < 0) (w3 : 0 < ⟪U 3, w⟫) (w4 : 0 < ⟪U 4, w⟫)
    (z0 : ⟪V 0, w⟫ < 0) (z2 : ⟪V 2, w⟫ < 0) (z3 : 0 < ⟪V 3, w⟫) (z4 : 0 < ⟪V 4, w⟫) :
    HasOutline x w ![5, 3, 6, 0] ∧ 0 ≤ det3 (x 3 - x 5) (x 6 - x 5) w * det3 (x 6 - x 5) (x 3 - x 5) (x 0 - x 5) := by
  have e53 := edge_53 H w3 w2
  refine ⟨outline4 H.hx (by rintro rfl; simp at w0) (by decide) e53 (edge_36 H z3 z2) (H.s4q.rot.rot.edge H.hx 1 H.b4 H.b0 z4 z0) (H.s4p.rot.edge H.hx 1 H.a4 H.a0 w4 w0), ?_⟩
  have k := left H.hx (by decide) e53 6 (by decide) (by decide)
  have e : Minimality.det3 (x 3 - x 5) (x 6 - x 5) w = det3 (x 3 - x 5) (x 6 - x 5) w := by simp only [det3_expand, det3]
  rw [e] at k
  refine same k (lt_of_lt_of_eq (W.turn_30 H) ?_)
  simp only [det3, PiLp.sub_apply]; ring

/-- In the view along the side `01`, `5` is at least as high as `0`. -/
theorem Walls3.row_01 (W : Walls3 x U V a b c p q l) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) : 0 ≤ ⟪x 0 - x 1, x 5 - x 0⟫ := by
  have k : x 0 - x 1 ∈ closure {w | HasOutline x w ![5, 3, 6, 0] ∧ 0 ≤ det3 (x 3 - x 5) (x 6 - x 5) w * det3 (x 6 - x 5) (x 3 - x 5) (x 0 - x 5)} := by
    refine near ![-U 0, -U 2, U 3, U 4, -V 0, -V 2, V 3, V 4] _ (x 3 - x 0) ?_ fun w hw =>
      W.outline_01 H (neg_side' (hw 0)) (neg_side' (hw 1)) (hw 2) (hw 3) (neg_side' (hw 4)) (neg_side' (hw 5)) (hw 6) (hw 7)
    intro i
    fin_cases i
    exacts [neg_side (.inr ⟨on W.a0 0 1, off W.a0 3 0⟩), neg_side (.inl W.u2), W.u3.lt_or_eq.imp id fun e => ⟨e.symm, off' W.a3 3 0⟩, .inl (off' W.a4 0 1),
      neg_side (.inr ⟨on W.b0 0 1, off W.b0 3 0⟩), neg_side (.inl W.v2), .inl (W.v3_01 H), .inl (off' W.b4 0 1)]
  exact rows (r := ![5, 3, 6, 0]) hL (by decide) k 0 (by decide) 3 (by decide) 5 0 rfl rfl

/-! ### The view along the edge `15` -/

/-- If the edge `26` is visible, then it passes in front of the diagonal `13`. So `1` and `3` are not both at least as high as `2` and `6`. -/
theorem not_both (H : Bip x s 5 6 U V) (v1 : 0 < ⟪V 1, w⟫) (v2 : 0 < ⟪V 2, w⟫) (u2 : ⟪U 2, w⟫ < 0) (v3 : ⟪V 3, w⟫ < 0) (h12 : ⟪x 2, w⟫ < ⟪x 1, w⟫) (h16 : ⟪x 6, w⟫ < ⟪x 1, w⟫) (h32 : ⟪x 2, w⟫ < ⟪x 3, w⟫) (h36 : ⟪x 6, w⟫ < ⟪x 3, w⟫) : False := by
  have o : det3 (x 6 - x 2) (x 1 - x 2) (x 3 - x 2) ≠ 0 := by
    intro e
    have h := H.s1q 3 (by decide)
    have e' : s * -Minimality.det3 (x 1 - x 2) (x 6 - x 2) (x 3 - x 2) = s * det3 (x 6 - x 2) (x 1 - x 2) (x 3 - x 2) := by
      simp only [det3_expand, det3, PiLp.sub_apply]; ring
    rw [e, mul_zero] at e'
    exact h.ne' e'
  have hw := coordinates o w
  set α := det3 w (x 1 - x 2) (x 3 - x 2) / det3 (x 6 - x 2) (x 1 - x 2) (x 3 - x 2)
  set β := det3 (x 6 - x 2) w (x 3 - x 2) / det3 (x 6 - x 2) (x 1 - x 2) (x 3 - x 2)
  set γ := det3 (x 6 - x 2) (x 1 - x 2) w / det3 (x 6 - x 2) (x 1 - x 2) (x 3 - x 2)
  have ex : ∀ n : ℝ³, ⟪n, w⟫ = α * ⟪n, x 6 - x 2⟫ + β * ⟪n, x 1 - x 2⟫ + γ * ⟪n, x 3 - x 2⟫ := fun n => by
    have := congrArg (fun y => ⟪n, y⟫) hw
    simpa only [inner_add_right, real_inner_smul_right] using this
  have g : γ < 0 := by
    have h := ex (V 1)
    rw [on H.b1 6 2, on H.b1 1 2] at h
    exact neg_of_mul_pos_left (b := ⟪V 1, x 3 - x 2⟫) (by linarith) (off H.b1 3 2).le
  have f : β < 0 := by
    have h := ex (V 2)
    rw [on H.b2 6 2, on H.b2 3 2] at h
    exact neg_of_mul_pos_left (b := ⟪V 2, x 1 - x 2⟫) (by linarith) (off H.b2 1 2).le
  have d : 0 < α := by
    have h := ex (U 2)
    rw [on H.a2 3 2] at h
    exact pos_of_mul_neg_left (b := ⟪U 2, x 6 - x 2⟫) (by linarith [mul_pos_of_neg_of_neg f (off H.a2 1 2)]) (off H.a2 6 2).le
  have d' : 0 < -(α + β + γ) := by
    have h := ex (V 3)
    have k1 := off H.b3 2 6
    have k2 := off H.b3 1 6
    have k3 := on H.b3 3 6
    refine pos_of_mul_neg_left (b := ⟪V 3, x 2 - x 6⟫) ?_ k1.le
    have k4 := mul_pos_of_neg_of_neg f k2
    have e : ⟪V 3, w⟫ = -(α + β + γ) * ⟪V 3, x 2 - x 6⟫ + β * ⟪V 3, x 1 - x 6⟫ + γ * ⟪V 3, x 3 - x 6⟫ := by
      rw [h]; simp only [inner_sub_right]; ring
    rw [k3] at e
    linarith
  have n := ex w
  have ww : 0 ≤ ⟪w, w⟫ := real_inner_self_nonneg
  simp only [inner_sub_right, real_inner_comm w] at n
  simp only [real_inner_comm w] at h12 h16 h32 h36
  rcases le_total ⟪w, x 1⟫ ⟪w, x 3⟫ with h | h
  · linarith [mul_pos d (sub_pos.2 h16), mul_pos d' (sub_pos.2 h12), mul_nonneg (neg_pos.2 g).le (sub_nonneg.2 h)]
  · linarith [mul_pos d (sub_pos.2 h36), mul_pos d' (sub_pos.2 h32), mul_nonneg (neg_pos.2 f).le (sub_nonneg.2 h)]

/-- If `0` is higher than `6` in the view along the edge `15`, then the view is unimodal next to it. -/
theorem Walls3.unimodal (W : Walls3 x U V a b c p q l) (H : Bip x s 5 6 U V) (h12 : 0 < ⟪x 1 - x 2, x 1 - x 5⟫) (h10 : 0 < ⟪x 1 - x 0, x 1 - x 5⟫) (h06 : 0 < ⟪x 0 - x 6, x 1 - x 5⟫) : IsLocallyRupert (univ.image x) := by
  obtain ⟨w, T⟩ := H.tilt (x 1 - x 5) (x 6 - x 5)
  have u0 := T.An 0 (.inr ⟨on W.a0 1 5, off W.a0 6 5⟩)
  have u1 := T.An 1 (.inr ⟨on W.a1 1 5, off W.a1 6 5⟩)
  have u2 := T.An 2 (.inl (off W.a2 1 5))
  have v0 := T.Bp 0 (.inl (off' W.b0 1 5))
  have v1 := T.Bp 1 (.inl (off' W.b1 1 5))
  have v3 := T.Bn 3 (.inl W.v3)
  have v4 := T.Bn 4 (.inl (W.v4 H))
  have k12 := T.xp 1 2 (.inl h12)
  have k10 := T.xp 1 0 (.inl h10)
  have k06 := T.xp 0 6 (.inl h06)
  have w0 : w ≠ 0 := by rintro rfl; simp at v0
  have e10 : Edge x s w 1 0 := H.s0q.edge H.hx 5 H.b0 H.a0 v0 u0
  have e06 := H.edge_0q v0 v4
  have e21 := H.edge_ring.1 v1 u1
  rcases lt_or_gt_of_ne (T.B0 2) with v2 | v2
  · exact cycle4 H.hx H.s0 w0 e10 e06 (H.edge_q.2.1 v1 v2) e21 (.inl k10) (.inl k06) (.inr k12)
  · refine cycle5 H.hx H.s0 w0 e10 e06 (H.edge_q.2.2.1 v2 v3) (H.edge_ring.2.1 v2 u2) e21 (.inl k10) (.inl k06) ?_ (.inr k12)
    rcases lt_or_gt_of_ne (T.x0 3 6 (by decide)) with h | h
    · exact .inl h
    · rcases lt_or_gt_of_ne (T.x0 3 2 (by decide)) with h' | h'
      · exact .inr h'
      · exact (not_both H v1 v2 u2 v3 k12 (k06.trans k10) h' h).elim

/-! ### The theorem -/

/-- The position of `6`. -/
theorem Walls3.position (W : Walls3 x U V a b c p q l) (H : Bip x s 5 6 U V) : ∃ m : ℝ, x 6 - x 1 = p • (x 0 - x 1) + q • (x 2 - x 1) + m • (x 1 - x 5) := by
  have o : det3 (x 0 - x 1) (x 2 - x 1) (x 1 - x 5) ≠ 0 := by
    intro e
    have h := H.s1p 0 (by decide)
    have e' : s * -Minimality.det3 (x 2 - x 1) (x 5 - x 1) (x 0 - x 1) = s * det3 (x 0 - x 1) (x 2 - x 1) (x 1 - x 5) := by
      simp only [det3_expand, det3, PiLp.sub_apply]; ring
    rw [e, mul_zero] at e'
    exact h.ne' e'
  obtain ⟨α, β, γ, hy⟩ : ∃ α β γ : ℝ, x 6 - x 1 = α • (x 0 - x 1) + β • (x 2 - x 1) + γ • (x 1 - x 5) := ⟨_, _, _, coordinates o _⟩
  have h1 := congrArg (fun y => ⟪U 1, y⟫) hy
  have h0 := congrArg (fun y => ⟪U 0, y⟫) hy
  simp only [inner_add_right, real_inner_smul_right] at h1 h0
  rw [on W.a1 2 1, on W.a1 1 5, ← W.hp] at h1
  rw [on W.a0 0 1, on W.a0 1 5, ← W.hq] at h0
  have ep : p = α := mul_right_cancel₀ (off W.a1 0 1).ne (by linarith)
  have eq : q = β := mul_right_cancel₀ (off W.a0 2 1).ne (by linarith)
  exact ⟨γ, by rw [ep, eq]; exact hy⟩

/-- The theorem for one solid, with the exact inequality. -/
theorem Walls3.finish (W : Walls3 x U V a b c p q l) (hm : x 6 - x 1 = p • (x 0 - x 1) + q • (x 2 - x 1) + m • (x 1 - x 5)) (R : Room a b c p q l m) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨s, H⟩ := W.bip
  have O := W.old H
  have T0 : x 1 - x 5 ≠ 0 := sub_ne_zero.2 (H.hx.ne (by decide))
  have TT := real_inner_self_pos.2 T0
  obtain ⟨t, ht⟩ : ∃ t, ⟪view x t, x 1 - x 5⟫ = 0 := ⟨⟪x 2 - x 5, x 1 - x 5⟫ / ⟪x 1 - x 5, x 1 - x 5⟫, by
    rw [view, inner_sub_left (_ • _), real_inner_smul_left, div_mul_cancel₀ _ TT.ne', sub_self]⟩
  obtain ⟨at', tb⟩ := O.between H hL ht
  have d0 : view x t ≠ 0 := by
    intro e; have := (O.signs H at' tb).u0; rw [e, inner_zero_right] at this; exact lt_irrefl _ this
  -- the angle
  have angle : 0 ≤ ⟪view x t, x 6 - x 1⟫ := by
    have h := O.large.resolve_left hL
    have ht' := ht
    have e : x 6 - x 1 = (x 6 - x 5) - (x 1 - x 5) := by abel
    rw [e, inner_sub_right, ht, sub_zero]
    rw [view, inner_sub_left (_ • _), real_inner_smul_left] at ht' ⊢
    rw [cross_inner, real_inner_comm (x 1 - x 5) (x 6 - x 5)] at h
    refine nonneg_of_mul_nonneg_left (b := ⟪x 1 - x 5, x 1 - x 5⟫) (le_of_le_of_eq (neg_nonneg.2 h) ?_) TT
    linear_combination -⟪x 1 - x 5, x 6 - x 5⟫ * ht'
  have ball := W.row_01 H hL
  -- the heights along the edge
  have h12 : 0 < ⟪x 1 - x 2, x 1 - x 5⟫ := by
    have e : x 1 - x 2 = view x t + (1 - t) • (x 1 - x 5) := by rw [view]; module
    rw [e, inner_add_left, ht, zero_add, real_inner_smul_left]
    exact mul_pos (by linarith [W.hbc, W.hc]) TT
  have eC : x 5 - x 0 = -(x 1 - x 5) - (x 0 - x 1) := by abel
  have h10 : 0 < ⟪x 1 - x 0, x 1 - x 5⟫ := by
    have CC := real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide : (0 : Fin 7) ≠ 1)))
    have h := ball
    rw [eC, inner_sub_right, inner_neg_right] at h
    rw [← neg_sub (x 0), inner_neg_left]; linarith
  refine hL (W.unimodal H h12 h10 ?_)
  by_contra! low
  obtain ⟨β, β0, line⟩ := W.line H
  have vc : view x c = view x t + (c - t) • (x 1 - x 5) := by simp only [view]; module
  refine no_room_vectors (T := x 1 - x 5) (C := x 0 - x 1) (P := x 6 - x 1) (d := view x t) (τ := c - t) (n := m - q * (1 - t)) T0 d0 ht ?_ W.p_pos W.q_pos W.l_pos (W.l_le_q H) (by linarith [W.hbc]) angle ?_ ?_ (by rw [← eC]; exact ball)
    fun z z0 z1 h => R t z at' tb z0 z1 h
  · rw [hm, view]; module
  · have e : x 6 - x 1 - (x 0 - x 1) = -(x 0 - x 6) := by abel
    rw [e, inner_neg_right, real_inner_comm]; linarith
  · have e : x 6 - x 1 - (x 0 - x 1) = x 6 - x 0 := by abel
    rw [← vc, e, line, real_inner_smul_right]
    exact mul_nonpos_of_nonpos_of_nonneg β0 (W.row_c H hL)

/-- The hypotheses of the statement. The inequality also says that `346` is hidden at the third wall. -/
theorem walls3_of (a0 : IsOuterNormal x {0, 1, 5} (U 0)) (a1 : IsOuterNormal x {1, 2, 5} (U 1)) (a2 : IsOuterNormal x {2, 3, 5} (U 2)) (a3 : IsOuterNormal x {3, 4, 5} (U 3)) (a4 : IsOuterNormal x {0, 4, 5} (U 4))
    (b0 : IsOuterNormal x {0, 1, 6} (V 0)) (b1 : IsOuterNormal x {1, 2, 6} (V 1)) (b2 : IsOuterNormal x {2, 3, 6} (V 2)) (b3 : IsOuterNormal x {3, 4, 6} (V 3)) (b4 : IsOuterNormal x {0, 4, 6} (V 4))
    (hab : a < b) (hbc : b < c) (hc : c < 1) (u3a : ⟪U 3, view x a⟫ = 0) (v0a : 0 < ⟪V 0, view x a⟫) (v3b : ⟪V 3, view x b⟫ = 0) (v4c : ⟪V 4, view x c⟫ = 0) (u4c : 0 < ⟪U 4, view x c⟫)
    (u2 : ⟪U 2, x 0 - x 1⟫ < 0) (v2 : ⟪V 2, x 0 - x 1⟫ < 0) (u3 : 0 ≤ ⟪U 3, x 0 - x 1⟫)
    (h4 : det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) < 0) (h0 : 0 < det3 (x 1 - x 0) (x 5 - x 0) (x 6 - x 0) * det3 (x 3 - x 0) (x 5 - x 0) (x 6 - x 0))
    (hp : p = ⟪U 1, x 6 - x 1⟫ / ⟪U 1, x 0 - x 1⟫) (hq : q = ⟪U 0, x 6 - x 1⟫ / ⟪U 0, x 2 - x 1⟫) (hl : l = ⟪V 3, x 0 - x 6⟫ / ⟪V 3, view x c⟫)
    (h : p * (q - l * p) < 4 * l * (q * (c - b)) ^ 2) : Walls3 x U V a b c p q l := by
  have p0 : 0 < p := by rw [hp]; exact div_pos_of_neg_of_neg (off a1 6 1) (off a1 0 1)
  have q0 : 0 < q := by rw [hq]; exact div_pos_of_neg_of_neg (off a0 6 1) (off a0 2 1)
  have v3c : ⟪V 3, view x c⟫ < 0 := by
    by_contra! h'
    have l0 : l ≤ 0 := by rw [hl]; exact div_nonpos_of_nonpos_of_nonneg (off b3 0 6).le h'
    have k1 := mul_nonneg (neg_nonneg.2 l0) (sq_nonneg (q * (c - b)))
    have k2 : 0 < p * (q - l * p) := mul_pos p0 (by linarith [mul_nonneg (neg_nonneg.2 l0) p0.le])
    linarith
  exact ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hab, hbc, hc, u3a, v0a, v3b, v3c, v4c, u4c, u2, v2, u3, h4, h0,
    by rw [hp, div_mul_cancel₀ _ (off a1 0 1).ne], by rw [hq, div_mul_cancel₀ _ (off a0 2 1).ne], by rw [hl, div_mul_cancel₀ _ v3c.ne]⟩

theorem _root_.MinimalityExtra.bipyramidWithThreeWallsLocally : BipyramidWithThreeWallsLocally := by
  intro x U V a b c a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 w hab hbc hc u3a v0a v3b v4c u4c u2 v2 u3 h4 h0 p q l h A
  have W := walls3_of a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hab hbc hc u3a v0a v3b v4c u4c u2 v2 u3 h4 h0 (p := p) (q := q) (l := l) rfl rfl rfl h
  have W' := W.map A
  obtain ⟨s, H⟩ := W'.bip
  obtain ⟨m, hm⟩ := W'.position H
  exact W'.finish hm (room_of_lt W.hbc W.l_pos h)

/-! ### An example -/

/-- A bipyramid with three walls. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[0, 2, 0], !₂[-1, 0, 3], !₂[0, -2, 1], !₂[1, -1, -1], !₂[-1, 1, -2], !₂[-2, 1, -2], !₂[3, 0, 0]]

/-- The outer normals of `ex` at the apex `5`. -/
noncomputable def exU : Fin 5 → ℝ³ := ![!₂[-7, 8, 3], !₂[-12, -7, 1], !₂[-3, -7, -5], !₂[0, -1, -2], !₂[0, 2, -1]]

/-- The outer normals of `ex` at the apex `6`. -/
noncomputable def exV : Fin 5 → ℝ³ := ![!₂[6, 9, 8], !₂[6, -5, 8], !₂[3, -5, -1], !₂[1, 0, -2], !₂[4, 6, -5]]

local macro "face" : tactic => `(tactic| (intro j; fin_cases j <;> simp [ex, exU, exV, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num))

theorem ex_walls : Walls3 ex exU exV (1 / 3) (4 / 9) (25 / 27) (51 / 29) (37 / 29) (9 / 13) := by
  refine ⟨outer_of 16 ?_, outer_of 15 ?_, outer_of 9 ?_, outer_of 3 ?_, outer_of 4 ?_, outer_of 18 ?_, outer_of 18 ?_, outer_of 9 ?_, outer_of 3 ?_, outer_of 12 ?_, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 10 face
  all_goals simp [ex, exU, exV, view, det3, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

/-- The example is locally Rupert for every choice of the lengths and angles. -/
theorem ex_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (ex i)) := by
  have W := ex_walls.map A
  obtain ⟨s, H⟩ := W.bip
  obtain ⟨m, hm⟩ := W.position H
  exact W.finish hm (room_of_lt ex_walls.hbc ex_walls.l_pos (by norm_num))

end MinimalityExtra.ThreeWalls
