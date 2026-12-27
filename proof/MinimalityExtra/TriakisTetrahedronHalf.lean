module

public import MinimalityExtra.LimitMotionAt
public import MinimalityExtra.TriakisTetrahedronRigid
import MinimalityExtra.PassageSymmetry
import Mathlib.Tactic

/-!
# The triakis tetrahedron with `a = 1/2` is not locally Rupert

The main theorem is `not_isLocallyRupert_half`. For `a = 1/2` the views `(5,3,1)` and `(1,1,1)` are not rigid to first order: there are infinitesimal motions that are weakly inward. Still no passages
converge to them.

* Along `(5,3,1)` the vertices `0` and `6` lie on sides of the shadow. All weakly inward motions of the other vertices are multiples of one motion, and it moves
  `0` and `6` outward. So they are behind their sides, at distances proportional to the motion. This makes the sum of forces that are in balance at
  `(5,3,1)` positive, and the gain exceeds the loss of second order (`balance_S`, `no_limitMotion_S`).
* Along `(1,1,1)` the shadow is a triangle, and the tops `5`, `6`, `7` lie on the middle points of its sides. If a top moved over its side, the altitude of the
  triangle on this side would be too long for the outer shadow (`altitude`, `top_row`). But then no top can move at all, since the sum of their three
  velocities is zero (`no_limitMotion_O`).

All other views, up to the symmetries and except the normal of a mirror, are rigid. This is read from the seven triangles of `TriakisTetrahedronRigid.lean`
(`rigidAt_at3_half`). At `a = 1/2` some coefficients of the cubic forms vanish: on one side of the triangle `M S R`, which is covered by `E S R`, and at
the corner `R` of `M R Q`, which is covered by `E R Q`. The point `S` is the view `(5,3,1)`.
-/

@[expose] public section

open Finset Filter Topology
open scoped RealInnerProductSpace Matrix

namespace TriakisTetrahedron

open MinimalityExtra Robust

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

/-- The components of an inner product with a velocity. -/
theorem inner_vel (n x s : ℝ³) (E : M₃) : ⟪n, E.toEuclideanLin x + s⟫ =
    n 0 * (E 0 0 * x 0 + E 0 1 * x 1 + E 0 2 * x 2 + s 0) + n 1 * (E 1 0 * x 0 + E 1 1 * x 1 + E 1 2 * x 2 + s 1) +
      n 2 * (E 2 0 * x 0 + E 2 1 * x 1 + E 2 2 * x 2 + s 2) := by
  rw [inner3]; simp only [PiLp.add_apply, tel_apply]

/-- The velocity of the point `p` in the direction `n`, for the motion `x ↦ b x + t`. -/
def vel (b : Fin 3 → Fin 3 → ℝ) (t : Fin 3 → ℝ) (n0 n1 n2 p0 p1 p2 : ℝ) : ℝ :=
  n0 * (b 0 0 * p0 + b 0 1 * p1 + b 0 2 * p2 + t 0) + n1 * (b 1 0 * p0 + b 1 1 * p1 + b 1 2 * p2 + t 1) +
    n2 * (b 2 0 * p0 + b 2 1 * p1 + b 2 2 * p2 + t 2)

/-! ### The view `(5, 3, 1)` for `a = 1/2` -/

/-- The second-order balance at a view `(x,y,z)` next to `(5,3,1)`. The first two hypotheses in the last block say that vertices `0` and `6` stay behind
their sides, at the distances `y + 2 z - x` and `x + z - 2 y`. -/
theorem balance_S {e00 e01 e02 e10 e11 e12 e20 e21 e22 s0 s1 s2 x y z h : ℝ} (hh : 0 < h)
    (a00 : e00 + e00 = -(h * (e00 * e00 + e01 * e01 + e02 * e02))) (a11 : e11 + e11 = -(h * (e10 * e10 + e11 * e11 + e12 * e12)))
    (a22 : e22 + e22 = -(h * (e20 * e20 + e21 * e21 + e22 * e22))) (a01 : e01 + e10 = -(h * (e00 * e10 + e01 * e11 + e02 * e12)))
    (a02 : e02 + e20 = -(h * (e00 * e20 + e01 * e21 + e02 * e22))) (a12 : e12 + e21 = -(h * (e10 * e20 + e11 * e21 + e12 * e22)))
    (V : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hV : ∀ n0 n1 n2 p0 p1 p2, V n0 n1 n2 p0 p1 p2 = n0 * (e00 * p0 + e01 * p1 + e02 * p2 + s0) + n1 * (e10 * p0 + e11 * p1 + e12 * p2 + s1) +
      n2 * (e20 * p0 + e21 * p1 + e22 * p2 + s2))
    (r1 : V (2 * z) (2 * z) (-2 * y - 2 * x) 1 (-1) (-1) < 0) (r2 : V (2 * z) (2 * z) (-2 * y - 2 * x) (-1) 1 (-1) < 0)
    (r3 : V (-3 / 2 * z - 1 / 2 * y) (1 / 2 * x + 1 / 2 * z) (-1 / 2 * y + 3 / 2 * x) (-1 / 2) (1 / 2) (1 / 2) < 0)
    (r4 : V (2 * y) (-2 * x - 2 * z) (2 * y) (-1) (-1) 1 < 0) (r5 : V (2 * y) (-2 * x - 2 * z) (2 * y) 1 (-1) (-1) < 0)
    (h0 : h * V (-3 / 2 * z - 1 / 2 * y) (1 / 2 * x + 1 / 2 * z) (-1 / 2 * y + 3 / 2 * x) 1 1 1 < y + 2 * z - x)
    (h2 : h * V (2 * y) (-2 * x - 2 * z) (2 * y) (1 / 2) (-1 / 2) (1 / 2) < x + z - 2 * y)
    {l m W : ℝ} (hl : l = -10 * e01 - 22 * e02 + 10 * e10 + 22 * e20 - 8 * s0 + 16 * s1 - 8 * s2)
    (hm : m = 6 * e01 + 2 * e02 - 6 * e10 - 8 * e12 - 2 * e20 + 8 * e21 - 8 * s0 + 8 * s1 + 16 * s2)
    (hW : W = 2 * ((16 * y + 24 * z) * (e00 * e00 + e01 * e01 + e02 * e02) + (22 * x + 16 * z) * (e10 * e10 + e11 * e11 + e12 * e12) +
      (42 * x + 8 * y) * (e20 * e20 + e21 * e21 + e22 * e22) + (-16 * x - 22 * y - 34 * z) * (e00 * e10 + e01 * e11 + e02 * e12) +
      (-24 * x - 6 * y - 42 * z) * (e00 * e20 + e01 * e21 + e02 * e22) + (40 * x - 16 * y - 8 * z) * (e10 * e20 + e11 * e21 + e12 * e22)))
    (l0 : 0 < l) (m0 : 0 < m)
    (hp : 0 < l * V (-3 / 2 * z - 1 / 2 * y) (1 / 2 * x + 1 / 2 * z) (-1 / 2 * y + 3 / 2 * x) 1 1 1 +
      m * V (2 * y) (-2 * x - 2 * z) (2 * y) (1 / 2) (-1 / 2) (1 / 2) - W / 2) : False := by
  have g0 := mul_lt_mul_of_pos_left h0 l0
  have g2 := mul_lt_mul_of_pos_left h2 m0
  have g := mul_pos hh hp
  have id : 15 * V (2 * z) (2 * z) (-2 * y - 2 * x) 1 (-1) (-1) + 9 * V (2 * z) (2 * z) (-2 * y - 2 * x) (-1) 1 (-1) +
      48 * V (-3 / 2 * z - 1 / 2 * y) (1 / 2 * x + 1 / 2 * z) (-1 / 2 * y + 3 / 2 * x) (-1 / 2) (1 / 2) (1 / 2) +
      3 * V (2 * y) (-2 * x - 2 * z) (2 * y) (-1) (-1) 1 + 13 * V (2 * y) (-2 * x - 2 * z) (2 * y) 1 (-1) (-1) =
      l * (y + 2 * z - x) + m * (x + z - 2 * y) - h * (W / 2) := by
    rw [hl, hm, hW]; simp only [hV]
    linear_combination (16 * y + 24 * z) * a00 + (22 * x + 16 * z) * a11 + (42 * x + 8 * y) * a22 + (-16 * x - 22 * y - 34 * z) * a01 +
      (-24 * x - 6 * y - 42 * z) * a02 + (40 * x - 16 * y - 8 * z) * a12
  linarith only [r1, r2, r3, r4, r5, g0, g2, g, id]

/-- At the view `(5,3,1)` the motions with weakly inward vertices `1`, `2`, `5`, `3` are the multiples of one motion. -/
theorem ray_S {b : Fin 3 → Fin 3 → ℝ} {t : Fin 3 → ℝ} (h : ∀ i j, b i j + b j i = 0) (ht : 5 * t 0 + 3 * t 1 + t 2 = 0)
    (R1 : vel b t 2 2 (-16) 1 (-1) (-1) ≤ 0) (R2 : vel b t 2 2 (-16) (-1) 1 (-1) ≤ 0) (R3 : vel b t (-5) 7 4 (-1) 1 (-1) ≤ 0)
    (R5 : vel b t (-3) 3 6 (-1 / 2) (1 / 2) (1 / 2) ≤ 0) (R6 : vel b t (-3) 3 6 (-1) (-1) 1 ≤ 0)
    (R7 : vel b t 6 (-12) 6 (-1) (-1) 1 ≤ 0) (R8 : vel b t 6 (-12) 6 1 (-1) (-1) ≤ 0) :
    ∃ T, 0 ≤ T ∧ b 0 0 = 0 ∧ b 1 1 = 0 ∧ b 2 2 = 0 ∧ b 0 1 = 0 ∧ b 1 0 = 0 ∧ b 0 2 = -T ∧ b 1 2 = -T ∧ b 2 0 = T ∧ b 2 1 = T ∧ t 0 = T / 7 ∧
      t 1 = -(11 * T / 35) ∧ t 2 = 8 * T / 35 := by
  have b00 := h 0 0; have b11 := h 1 1; have b22 := h 2 2
  have b01 := h 0 1; have b02 := h 0 2; have b12 := h 1 2
  clear h
  unfold vel at R1 R2 R3 R5 R6 R7 R8
  refine ⟨b 2 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩ <;> linarith

set_option maxHeartbeats 1000000 in
/-- For `a = 1/2` there are no passages next to the view `(5,3,1)`. -/
theorem no_limitMotion_S (M : LimitMotion (solid (1 / 2)) !₂[5, 3, 1]) : False := by
  -- the limit rows of the four vertices of the shadow
  have R1 := M.limit_row' (i := 1) (d := !₂[-2, 2, 0]) (e := !₂[0, 2, -2])
    (by intro j; fin_cases j <;> simp only [inner3] <;> simp [solid, cross] <;> norm_num)
    (by intro j hj; fin_cases j <;> first | exact absurd rfl hj | (simp only [inner3]; simp [solid, cross]; norm_num))
  have R2 := M.limit_row' (i := 2) (d := !₂[-2, 2, 0]) (e := !₂[-3 / 2, 3 / 2, 3 / 2])
    (by intro j; fin_cases j <;> simp only [inner3] <;> simp [solid, cross] <;> norm_num)
    (by intro j hj; fin_cases j <;> first | exact absurd rfl hj | (simp only [inner3]; simp [solid, cross]; norm_num))
  have R3 := M.limit_row' (i := 2) (d := !₂[1 / 2, -1 / 2, 3 / 2]) (e := !₂[-3 / 2, 3 / 2, 3 / 2])
    (by intro j; fin_cases j <;> simp only [inner3] <;> simp [solid, cross] <;> norm_num)
    (by intro j hj; fin_cases j <;> first | exact absurd rfl hj | (simp only [inner3]; simp [solid, cross]; norm_num))
  have R5 := M.limit_row' (i := 5) (d := !₂[-1 / 2, -3 / 2, 1 / 2]) (e := !₂[0, -2, 2])
    (by intro j; fin_cases j <;> simp only [inner3] <;> simp [solid, cross] <;> norm_num)
    (by intro j hj; fin_cases j <;> first | exact absurd rfl hj | (simp only [inner3]; simp [solid, cross]; norm_num))
  have R6 := M.limit_row' (i := 3) (d := !₂[-1 / 2, -3 / 2, 1 / 2]) (e := !₂[3 / 2, -3 / 2, -3 / 2])
    (by intro j; fin_cases j <;> simp only [inner3] <;> simp [solid, cross] <;> norm_num)
    (by intro j hj; fin_cases j <;> first | exact absurd rfl hj | (simp only [inner3]; simp [solid, cross]; norm_num))
  have R7 := M.limit_row' (i := 3) (d := !₂[2, 0, -2]) (e := !₂[3 / 2, -3 / 2, -3 / 2])
    (by intro j; fin_cases j <;> simp only [inner3] <;> simp [solid, cross] <;> norm_num)
    (by intro j hj; fin_cases j <;> first | exact absurd rfl hj | (simp only [inner3]; simp [solid, cross]; norm_num))
  have R8 := M.limit_row' (i := 1) (d := !₂[2, 0, -2]) (e := !₂[0, 2, -2])
    (by intro j; fin_cases j <;> simp only [inner3] <;> simp [solid, cross] <;> norm_num)
    (by intro j hj; fin_cases j <;> first | exact absurd rfl hj | (simp only [inner3]; simp [solid, cross]; norm_num))
  have conv : ∀ {X Y : ℝ}, Y ≤ 0 → X = Y → X ≤ 0 := fun h e => e.trans_le h
  obtain ⟨T, T0, c00, c11, c22, c01, c10, c02, c12, c20, c21, t0, t1, t2⟩ : ∃ T, 0 ≤ T ∧ M.B 0 0 = 0 ∧ M.B 1 1 = 0 ∧ M.B 2 2 = 0 ∧ M.B 0 1 = 0 ∧
      M.B 1 0 = 0 ∧ M.B 0 2 = -T ∧ M.B 1 2 = -T ∧ M.B 2 0 = T ∧ M.B 2 1 = T ∧ M.τ 0 = T / 7 ∧ M.τ 1 = -(11 * T / 35) ∧ M.τ 2 = 8 * T / 35 := by
    refine ray_S (b := fun i j => M.B i j) (t := fun i => M.τ i) (fun i j => by simpa using congrFun (congrFun M.hB i) j) ?_
      (conv R1 ?_) (conv R2 ?_) (conv R3 ?_) (conv R5 ?_) (conv R6 ?_) (conv R7 ?_) (conv R8 ?_)
    · have t := M.hτ
      rw [inner3] at t; simp at t; linarith only [t]
    all_goals rw [inner_vel]; simp only [vel]; simp [solid, cross]; ring
  clear R1 R2 R3 R5 R6 R7 R8
  have T1 : 0 < T := by
    refine T0.lt_of_ne fun h => ?_
    rcases M.hne with h' | h' <;> apply h'
    · ext i j; fin_cases i <;> fin_cases j <;> simp [c00, c11, c22, c01, c10, c02, c12, c20, c21, ← h]
    · ext i; fin_cases i <;> simp [t0, t1, t2, ← h]
  -- vertices 0 and 6 are behind their sides
  have ev : ∀ d x y : ℝ³, ⟪cross d !₂[5, 3, 1], x⟫ < ⟪cross d !₂[5, 3, 1], y⟫ → ∀ᶠ k in atTop, ⟪cross d (M.u k), x⟫ < ⟪cross d (M.u k), y⟫ := M.eventually_lt
  have tie : ∀ (d x y u : ℝ³), y - x = d → ⟪cross d u, x⟫ = ⟪cross d u, y⟫ := by
    rintro _ x y u rfl; simp only [inner3]; simp [cross]; ring
  have A1 : ∀ j, j ≠ 3 → j ≠ 5 → j ≠ 0 → ∀ᶠ k in atTop, ⟪cross !₂[-1 / 2, -3 / 2, 1 / 2] (M.u k), solid (1 / 2) j⟫ <
      ⟪cross !₂[-1 / 2, -3 / 2, 1 / 2] (M.u k), solid (1 / 2) 5⟫ := by
    intro j h1 h2 h3
    refine ev _ _ _ ?_
    fin_cases j <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | (simp only [inner3]; simp [solid, cross]; norm_num)
  have A2 : ∀ j, j ≠ 1 → j ≠ 3 → j ≠ 6 → ∀ᶠ k in atTop, ⟪cross !₂[2, 0, -2] (M.u k), solid (1 / 2) j⟫ <
      ⟪cross !₂[2, 0, -2] (M.u k), solid (1 / 2) 1⟫ := by
    intro j h1 h2 h3
    refine ev _ _ _ ?_
    fin_cases j <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | (simp only [inner3]; simp [solid, cross]; norm_num)
  have A3 : ∀ j, j ≠ 1 → j ≠ 2 → ∀ᶠ k in atTop, ⟪cross !₂[-2, 2, 0] (M.u k), solid (1 / 2) j⟫ <
      ⟪cross !₂[-2, 2, 0] (M.u k), solid (1 / 2) 1⟫ := by
    intro j h1 h2
    refine ev _ _ _ ?_
    fin_cases j <;> first | exact absurd rfl h1 | exact absurd rfl h2 | (simp only [inner3]; simp [solid, cross]; norm_num)
  have T53 : ∀ u, ⟪cross !₂[-1 / 2, -3 / 2, 1 / 2] u, solid (1 / 2) 3⟫ = ⟪cross !₂[-1 / 2, -3 / 2, 1 / 2] u, solid (1 / 2) 5⟫ :=
    fun u => (tie _ _ _ u (by ext k; fin_cases k <;> simp [solid] <;> norm_num)).symm
  have T31 : ∀ u, ⟪cross !₂[2, 0, -2] u, solid (1 / 2) 3⟫ = ⟪cross !₂[2, 0, -2] u, solid (1 / 2) 1⟫ :=
    fun u => tie _ _ _ u (by ext k; fin_cases k <;> simp [solid] <;> norm_num)
  have T12 : ∀ u, ⟪cross !₂[-2, 2, 0] u, solid (1 / 2) 2⟫ = ⟪cross !₂[-2, 2, 0] u, solid (1 / 2) 1⟫ :=
    fun u => (tie _ _ _ u (by ext k; fin_cases k <;> simp [solid] <;> norm_num)).symm
  have H0 : ∀ᶠ k in atTop, ⟪cross !₂[-1 / 2, -3 / 2, 1 / 2] (M.u k), solid (1 / 2) 0⟫ ≤ ⟪cross !₂[-1 / 2, -3 / 2, 1 / 2] (M.u k), solid (1 / 2) 5⟫ := by
    by_contra hc
    have := M.limit_row_freq (i := 0) (M.tendsto_cross !₂[-1 / 2, -3 / 2, 1 / 2]) (((not_eventually.1 hc).and_eventually
      ((A1 1 (by decide) (by decide) (by decide)).and ((A1 2 (by decide) (by decide) (by decide)).and ((A1 4 (by decide) (by decide) (by decide)).and
        ((A1 6 (by decide) (by decide) (by decide)).and (A1 7 (by decide) (by decide) (by decide))))))).mono
      fun k ⟨h, h1, h2, h4, h6, h7⟩ => ⟨LimitMotion.inner_cross_self _ _, fun j => ?_, 1, h1.trans (not_le.1 h)⟩)
    · rw [inner_vel] at this
      simp [solid, cross, c00, c11, c22, c01, c10, c02, c12, c20, c21, t0, t1, t2] at this
      linarith only [this, T1]
    · have h' := (not_le.1 h).le
      have h3 := T53 (M.u k)
      fin_cases j
      exacts [le_rfl, h1.le.trans h', h2.le.trans h', h3.le.trans h', h4.le.trans h', h', h6.le.trans h', h7.le.trans h']
  have H2 : ∀ᶠ k in atTop, ⟪cross !₂[2, 0, -2] (M.u k), solid (1 / 2) 6⟫ ≤ ⟪cross !₂[2, 0, -2] (M.u k), solid (1 / 2) 1⟫ := by
    by_contra hc
    have := M.limit_row_freq (i := 6) (M.tendsto_cross !₂[2, 0, -2]) (((not_eventually.1 hc).and_eventually
      ((A2 0 (by decide) (by decide) (by decide)).and ((A2 2 (by decide) (by decide) (by decide)).and ((A2 4 (by decide) (by decide) (by decide)).and
        ((A2 5 (by decide) (by decide) (by decide)).and (A2 7 (by decide) (by decide) (by decide))))))).mono
      fun k ⟨h, h1, h2, h4, h6, h7⟩ => ⟨LimitMotion.inner_cross_self _ _, fun j => ?_, 0, h1.trans (not_le.1 h)⟩)
    · rw [inner_vel] at this
      simp [solid, cross, c00, c11, c22, c01, c10, c02, c12, c20, c21, t0, t1, t2] at this
      linarith only [this, T1]
    · have h' := (not_le.1 h).le
      have h3 := T31 (M.u k)
      fin_cases j
      exacts [h1.le.trans h', h', h2.le.trans h', h3.le.trans h', h4.le.trans h', h6.le.trans h', le_rfl, h7.le.trans h']
  -- the limits of the coefficients
  have lE : ∀ i j, Tendsto (fun k => M.E k i j) atTop (𝓝 (M.B i j)) := fun i j => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 M.lE i) j
  have cp : ∀ i : Fin 3, Continuous fun x : ℝ³ => x i := fun i => by fun_prop
  have ls : ∀ i, Tendsto (fun k => M.s k i) atTop (𝓝 (M.τ i)) := fun i => ((cp i).tendsto _).comp M.ls
  have lu : ∀ i, Tendsto (fun k => M.u k i) atTop (𝓝 ((!₂[5, 3, 1] : ℝ³) i)) := fun i => ((cp i).tendsto _).comp M.lu
  have u0 := lu 0; have u1 := lu 1; have u2 := lu 2
  simp at u0 u1 u2
  have P1 : ∀ᶠ k in atTop, 0 < -10 * M.E k 0 1 - 22 * M.E k 0 2 + 10 * M.E k 1 0 + 22 * M.E k 2 0 - 8 * M.s k 0 + 16 * M.s k 1 - 8 * M.s k 2 := by
    refine (((((((lE 0 1).const_mul (-10)).sub ((lE 0 2).const_mul 22)).add ((lE 1 0).const_mul 10)).add ((lE 2 0).const_mul 22)).sub
      ((ls 0).const_mul 8)).add ((ls 1).const_mul 16)).sub ((ls 2).const_mul 8) |>.eventually (lt_mem_nhds ?_)
    rw [c01, c02, c10, c20, t0, t1, t2]; linarith only [T1]
  have P2 : ∀ᶠ k in atTop, 0 < 6 * M.E k 0 1 + 2 * M.E k 0 2 - 6 * M.E k 1 0 - 8 * M.E k 1 2 - 2 * M.E k 2 0 + 8 * M.E k 2 1 - 8 * M.s k 0 +
      8 * M.s k 1 + 16 * M.s k 2 := by
    refine (((((((((lE 0 1).const_mul 6).add ((lE 0 2).const_mul 2)).sub ((lE 1 0).const_mul 6)).sub ((lE 1 2).const_mul 8)).sub
      ((lE 2 0).const_mul 2)).add ((lE 2 1).const_mul 8)).sub ((ls 0).const_mul 8)).add ((ls 1).const_mul 8)).add ((ls 2).const_mul 16) |>.eventually
        (lt_mem_nhds ?_)
    rw [c01, c02, c10, c12, c20, c21, t0, t1, t2]; linarith only [T1]
  -- the expression that is left at second order, as a continuous function of all coordinates
  let Φ : ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)) × (Fin 3 → ℝ) → ℝ := fun q =>
    (-10 * q.1.1 0 1 - 22 * q.1.1 0 2 + 10 * q.1.1 1 0 + 22 * q.1.1 2 0 - 8 * q.1.2 0 + 16 * q.1.2 1 - 8 * q.1.2 2) *
      ((-3 / 2 * q.2 2 - 1 / 2 * q.2 1) * (q.1.1 0 0 * 1 + q.1.1 0 1 * 1 + q.1.1 0 2 * 1 + q.1.2 0) +
        (1 / 2 * q.2 0 + 1 / 2 * q.2 2) * (q.1.1 1 0 * 1 + q.1.1 1 1 * 1 + q.1.1 1 2 * 1 + q.1.2 1) +
        (-1 / 2 * q.2 1 + 3 / 2 * q.2 0) * (q.1.1 2 0 * 1 + q.1.1 2 1 * 1 + q.1.1 2 2 * 1 + q.1.2 2)) +
    (6 * q.1.1 0 1 + 2 * q.1.1 0 2 - 6 * q.1.1 1 0 - 8 * q.1.1 1 2 - 2 * q.1.1 2 0 + 8 * q.1.1 2 1 - 8 * q.1.2 0 + 8 * q.1.2 1 + 16 * q.1.2 2) *
      ((2 * q.2 1) * (q.1.1 0 0 * (1 / 2) + q.1.1 0 1 * (-1 / 2) + q.1.1 0 2 * (1 / 2) + q.1.2 0) +
        (-2 * q.2 0 - 2 * q.2 2) * (q.1.1 1 0 * (1 / 2) + q.1.1 1 1 * (-1 / 2) + q.1.1 1 2 * (1 / 2) + q.1.2 1) +
        (2 * q.2 1) * (q.1.1 2 0 * (1 / 2) + q.1.1 2 1 * (-1 / 2) + q.1.1 2 2 * (1 / 2) + q.1.2 2)) -
    2 * ((16 * q.2 1 + 24 * q.2 2) * (q.1.1 0 0 * q.1.1 0 0 + q.1.1 0 1 * q.1.1 0 1 + q.1.1 0 2 * q.1.1 0 2) +
      (22 * q.2 0 + 16 * q.2 2) * (q.1.1 1 0 * q.1.1 1 0 + q.1.1 1 1 * q.1.1 1 1 + q.1.1 1 2 * q.1.1 1 2) +
      (42 * q.2 0 + 8 * q.2 1) * (q.1.1 2 0 * q.1.1 2 0 + q.1.1 2 1 * q.1.1 2 1 + q.1.1 2 2 * q.1.1 2 2) +
      (-16 * q.2 0 - 22 * q.2 1 - 34 * q.2 2) * (q.1.1 0 0 * q.1.1 1 0 + q.1.1 0 1 * q.1.1 1 1 + q.1.1 0 2 * q.1.1 1 2) +
      (-24 * q.2 0 - 6 * q.2 1 - 42 * q.2 2) * (q.1.1 0 0 * q.1.1 2 0 + q.1.1 0 1 * q.1.1 2 1 + q.1.1 0 2 * q.1.1 2 2) +
      (40 * q.2 0 - 16 * q.2 1 - 8 * q.2 2) * (q.1.1 1 0 * q.1.1 2 0 + q.1.1 1 1 * q.1.1 2 1 + q.1.1 1 2 * q.1.1 2 2)) / 2
  have cΦ : Continuous Φ := by
    have h1 : ∀ i j, Continuous fun q : ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)) × (Fin 3 → ℝ) => q.1.1 i j := fun i j => by fun_prop
    have h2 : ∀ i, Continuous fun q : ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)) × (Fin 3 → ℝ) => q.1.2 i := fun i => by fun_prop
    have h3 : ∀ i, Continuous fun q : ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)) × (Fin 3 → ℝ) => q.2 i := fun i => by fun_prop
    fun_prop
  have P3 : ∀ᶠ k in atTop, 0 < Φ ((fun i j => M.E k i j, fun i => M.s k i), fun i => M.u k i) := by
    have l1 : Tendsto (fun k => (((fun i j => M.E k i j, fun i => M.s k i), fun i => M.u k i) :
        ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)) × (Fin 3 → ℝ))) atTop (𝓝 ((fun i j => M.B i j, fun i => M.τ i), ![5, 3, 1])) := by
      refine ((tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => lE i j).prodMk_nhds (tendsto_pi_nhds.2 ls)).prodMk_nhds (tendsto_pi_nhds.2 fun i => ?_)
      fin_cases i <;> simpa
    refine ((cΦ.tendsto _).comp l1).eventually (lt_mem_nhds ?_)
    simp only [Φ, c00, c11, c22, c01, c10, c02, c12, c20, c21, t0, t1, t2]
    simp
    have := mul_pos T1 T1
    ring_nf at this ⊢; linarith only [this]
  obtain ⟨k, hP1, hP2, hP3, h0, h2, a10, a13, a14, a15, a16, a17, b11', b12', b14, b16, b17, d10, d12, d14, d15, d17⟩ :=
    (P1.and (P2.and (P3.and (H0.and (H2.and ((A3 0 (by decide) (by decide)).and ((A3 3 (by decide) (by decide)).and ((A3 4 (by decide) (by decide)).and
      ((A3 5 (by decide) (by decide)).and ((A3 6 (by decide) (by decide)).and ((A3 7 (by decide) (by decide)).and
      ((A1 1 (by decide) (by decide) (by decide)).and ((A1 2 (by decide) (by decide) (by decide)).and ((A1 4 (by decide) (by decide) (by decide)).and
      ((A1 6 (by decide) (by decide) (by decide)).and ((A1 7 (by decide) (by decide) (by decide)).and
      ((A2 0 (by decide) (by decide) (by decide)).and ((A2 2 (by decide) (by decide) (by decide)).and ((A2 4 (by decide) (by decide) (by decide)).and
      ((A2 5 (by decide) (by decide) (by decide)).and (A2 7 (by decide) (by decide) (by decide)))))))))))))))))))))).exists
  have K1 := M.row k (LimitMotion.inner_cross_self !₂[-2, 2, 0] _) (i₀ := 1) (by
    intro j; fin_cases j; exacts [a10.le, le_rfl, (T12 _).le, a13.le, a14.le, a15.le, a16.le, a17.le]) ⟨0, a10⟩
  have K2 := M.row k (LimitMotion.inner_cross_self !₂[-1 / 2, -3 / 2, 1 / 2] _) (i₀ := 5) (by
    intro j; fin_cases j; exacts [h0, b11'.le, b12'.le, (T53 _).le, b14.le, le_rfl, b16.le, b17.le]) ⟨1, b11'⟩
  have K3 := M.row k (LimitMotion.inner_cross_self !₂[2, 0, -2] _) (i₀ := 1) (by
    intro j; fin_cases j; exacts [d10.le, le_rfl, d12.le, (T31 _).le, d14.le, d15.le, h2, d17.le]) ⟨0, d10⟩
  have hη := M.hη k
  have hEt := fun i j => congrFun (congrFun (M.hE k) i) j
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, smul_eq_mul] at hEt
  have neg : ∀ {X Y Z : ℝ}, X + M.η k * Z < Y → X = Y → Z < 0 := by
    intro X Y Z h1 h2
    by_contra hc
    push Not at hc
    linarith only [h1, h2, mul_nonneg hη.le hc]
  have r1 := neg (K1 1) rfl
  have r2 := neg (K1 2) (T12 _)
  have r3 := neg (K2 5) rfl
  have r4 := neg (K3 3) (T31 _)
  have r5 := neg (K3 1) rfl
  have g0 := K2 0
  have g2 := K3 6
  clear K1 K2 K3 neg a10 a13 a14 a15 a16 a17 b11' b12' b14 b16 b17 d10 d12 d14 d15 d17
  have lt : ∀ {X Y : ℝ}, Y < 0 → X = Y → X < 0 := fun h e => e.trans_lt h
  have lt' : ∀ {X Y Z X' D : ℝ}, Y + M.η k * X < Z → X' = X → D = Z - Y → M.η k * X' < D := by
    rintro X Y Z _ _ h rfl rfl; linarith only [h]
  refine balance_S hη (hEt 0 0) (hEt 1 1) (hEt 2 2) (hEt 0 1) (hEt 0 2) (hEt 1 2) (s0 := M.s k 0) (s1 := M.s k 1) (s2 := M.s k 2)
    (x := M.u k 0) (y := M.u k 1) (z := M.u k 2) _ (fun _ _ _ _ _ _ => rfl) (lt r1 ?_) (lt r2 ?_) (lt r3 ?_) (lt r4 ?_) (lt r5 ?_)
    (lt' g0 ?_ ?_) (lt' g2 ?_ ?_) rfl rfl rfl hP1 hP2 hP3
  all_goals first
    | (rw [inner_vel]; simp [solid, cross]; ring)
    | (rw [inner_vel]; simp [solid, cross])
    | (rw [inner3, inner3]; simp [solid, cross]; ring)

end TriakisTetrahedron

namespace TriakisTetrahedron

open MinimalityExtra Robust

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

/-! ### The view `(1, 1, 1)` for `a = 1/2` -/

/-- The altitude `A`, the side `L` and the depth `c` are orthogonal. The unprimed numbers are the components of a vector `n` orthogonal to the side, and
`gA`, `gL`, `gc` are those of the turned vector. -/
theorem altitude {nA gA gL gc nc : ℝ} (h1 : gA + gL / 2 < nA) (h1' : gA - gL / 2 < nA) (h2 : gA + gc < nA) (hg : nc < gc)
    (hn : gA ^ 2 / 6 + gL ^ 2 / 8 + 4 * gc ^ 2 / 3 = nA ^ 2 / 6 + 4 * nc ^ 2 / 3) (s1 : gL < nA / 4) (s2 : -(nA / 4) < gL) (s3 : gc < nA / 16)
    (s4 : nA / 2 < gA) : False := by
  obtain ⟨d, hd⟩ : ∃ d, d = nA - gA := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; linarith only [h1, h1']
  have n0 : 0 < nA := by linarith only [h1, h1', s4]
  have k1 : gL ^ 2 ≤ d * nA / 2 := by
    rcases le_total 0 gL with h | h <;> nlinarith
  have k2 : d * (nA + gA) = 3 / 4 * gL ^ 2 + 8 * (gc ^ 2 - nc ^ 2) := by rw [hd]; linear_combination (-6) * hn
  have k3 : 0 < d * nA := mul_pos d0 n0
  have k4 : d * nA < 8 * (gc ^ 2 - nc ^ 2) := by nlinarith only [h1, h1', hn, s1, s2, s4, hd, k2]
  rcases le_total gc 0 with h | h
  · nlinarith only [h1, h1', hg, d0, k2, k4, h]
  · nlinarith only [h1, h1', h2, hn, s3, hd, k2, k4, mul_nonneg h (show 0 ≤ d - gc by linarith only [h2, hd])]

/-- The top `q` of a pyramid does not move over its side `a b` of the triangle, although it need not be extreme. `P` is the opposite vertex. -/
theorem top_row (M : LimitMotion (solid (1 / 2)) !₂[1, 1, 1]) {a b P q : Fin 8} {L A c : ℝ³} (hL : solid (1 / 2) b = solid (1 / 2) a + L)
    (hA : solid (1 / 2) a = solid (1 / 2) P + A - (1 / 2 : ℝ) • L) (hq : solid (1 / 2) q = solid (1 / 2) a + (1 / 2 : ℝ) • L + c)
    (hn : ∀ g : ℝ³, ⟪g, g⟫ = ⟪g, A⟫ ^ 2 / 6 + ⟪g, L⟫ ^ 2 / 8 + 4 * ⟪g, c⟫ ^ 2 / 3) (hc : ⟪cross L !₂[1, 1, 1], c⟫ = 0)
    (hs : ∀ j, j ≠ a → j ≠ b → j ≠ q → ⟪cross L !₂[1, 1, 1], solid (1 / 2) j⟫ < ⟪cross L !₂[1, 1, 1], solid (1 / 2) a⟫) (hPa : P ≠ a) (hPb : P ≠ b)
    (hPq : P ≠ q) (hP : ∀ j, j ≠ P → ⟪cross L !₂[1, 1, 1], solid (1 / 2) P⟫ < ⟪cross L !₂[1, 1, 1], solid (1 / 2) j⟫)
    (ha : ⟪cross L !₂[1, 1, 1], M.B.toEuclideanLin (solid (1 / 2) a) + M.τ⟫ = 0) (hb : ⟪cross L !₂[1, 1, 1], M.B.toEuclideanLin (solid (1 / 2) b) + M.τ⟫ = 0) :
    ⟪cross L !₂[1, 1, 1], M.B.toEuclideanLin (solid (1 / 2) q) + M.τ⟫ ≤ 0 := by
  have nL : ∀ u, ⟪cross L u, L⟫ = 0 := by intro u; simp only [inner3]; simp [cross]; ring
  have vb : ∀ u, ⟪cross L u, solid (1 / 2) b⟫ = ⟪cross L u, solid (1 / 2) a⟫ := by intro u; rw [hL, inner_add_right, nL, add_zero]
  have vq : ∀ u, ⟪cross L u, solid (1 / 2) q⟫ = ⟪cross L u, solid (1 / 2) a⟫ + ⟪cross L u, c⟫ := by
    intro u; rw [hq, inner_add_right, inner_add_right, real_inner_smul_right, nL, mul_zero, add_zero]
  have Hs : ∀ᶠ k in atTop, ∀ j, j ≠ a → j ≠ b → j ≠ q → ⟪cross L (M.u k), solid (1 / 2) j⟫ < ⟪cross L (M.u k), solid (1 / 2) a⟫ := by
    rw [eventually_all]
    intro j
    by_cases h : j ≠ a ∧ j ≠ b ∧ j ≠ q
    · exact (M.eventually_lt L _ _ (hs j h.1 h.2.1 h.2.2)).mono fun _ h _ _ _ => h
    · exact Eventually.of_forall fun _ h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  have HP : ∀ᶠ k in atTop, ∀ j, j ≠ P → ⟪cross L (M.u k), solid (1 / 2) P⟫ < ⟪cross L (M.u k), solid (1 / 2) j⟫ := by
    rw [eventually_all]
    intro j
    by_cases h : j = P
    · exact Eventually.of_forall fun _ h1 => absurd h h1
    · exact (M.eventually_lt L _ _ (hP j h)).mono fun _ h _ => h
  by_contra hD
  push Not at hD
  -- the top is behind its side
  have Hc : ∀ᶠ k in atTop, ⟪cross L (M.u k), c⟫ ≤ 0 := by
    by_contra hcon
    refine absurd (M.limit_row_freq (i := q) (M.tendsto_cross L) (((not_eventually.1 hcon).and_eventually Hs).mono fun k ⟨h, h1⟩ =>
      ⟨LimitMotion.inner_cross_self _ _, fun j => ?_, a, ?_⟩)) (not_le.2 hD)
    · rw [vq]
      by_cases ja : j = a
      · rw [ja]; linarith
      by_cases jb : j = b
      · rw [jb, vb]; linarith
      by_cases jq : j = q
      · rw [jq, vq]
      · linarith [h1 j ja jb jq]
    · rw [vq]; linarith
  -- the additive parts of the velocities
  have small : ∀ x : ℝ³, Tendsto (fun k => M.η k * ⟪cross L (M.u k), (M.E k).toEuclideanLin x⟫) atTop (𝓝 0) := by
    intro x
    have h1 := M.tendsto_vel (M.tendsto_cross L) x
    have l1 : ∀ i, Tendsto (fun k => (M.η k • M.E k) i 0 * x 0 + (M.η k • M.E k) i 1 * x 1 + (M.η k • M.E k) i 2 * x 2) atTop (𝓝 0) := by
      intro i
      have h := fun j => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 M.lG i) j
      simpa using (((h 0).mul_const (x 0)).add ((h 1).mul_const (x 1))).add ((h 2).mul_const (x 2))
    have l2 : ∀ i : Fin 3, Tendsto (fun k => cross L (M.u k) i) atTop (𝓝 (cross L !₂[1, 1, 1] i)) := fun i =>
      ((show Continuous fun y : ℝ³ => y i by fun_prop).tendsto _).comp (M.tendsto_cross L)
    have l3 := (((l2 0).mul (l1 0)).add ((l2 1).mul (l1 1))).add ((l2 2).mul (l1 2))
    simp only [mul_zero, add_zero] at l3
    refine l3.congr fun k => ?_
    rw [inner3]; simp only [tel_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have lin : ∀ (n x s : ℝ³) (E : M₃), ⟪n, E.toEuclideanLin x + s⟫ = ⟪n, E.toEuclideanLin x⟫ + ⟪n, s⟫ := fun n x s E => inner_add_right ..
  have Eb : ∀ (n : ℝ³) (E : M₃), ⟪n, E.toEuclideanLin (solid (1 / 2) b)⟫ = ⟪n, E.toEuclideanLin (solid (1 / 2) a)⟫ + ⟪n, E.toEuclideanLin L⟫ := by
    intro n E; rw [hL, map_add, inner_add_right]
  have Eq : ∀ (n : ℝ³) (E : M₃), ⟪n, E.toEuclideanLin (solid (1 / 2) q)⟫ =
      ⟪n, E.toEuclideanLin (solid (1 / 2) a)⟫ + 1 / 2 * ⟪n, E.toEuclideanLin L⟫ + ⟪n, E.toEuclideanLin c⟫ := by
    intro n E; rw [hq, map_add, map_add, map_smul, inner_add_right, inner_add_right, real_inner_smul_right]
  have EA : ∀ (n : ℝ³) (E : M₃), ⟪n, E.toEuclideanLin (solid (1 / 2) a)⟫ =
      ⟪n, E.toEuclideanLin (solid (1 / 2) P)⟫ + ⟪n, E.toEuclideanLin A⟫ - 1 / 2 * ⟪n, E.toEuclideanLin L⟫ := by
    intro n E; rw [hA, map_sub, map_add, map_smul, inner_sub_right, inner_add_right, real_inner_smul_right]
  have hc' : 0 < ⟪cross L !₂[1, 1, 1], M.B.toEuclideanLin c⟫ := by
    rw [lin] at ha hb hD
    rw [Eb] at hb; rw [Eq] at hD
    linarith
  have Hg : ∀ᶠ k in atTop, 0 < ⟪cross L (M.u k), (M.E k).toEuclideanLin c⟫ := by
    have l1 := (M.tendsto_vel (M.tendsto_cross L) c).sub (M.tendsto_vel (M.tendsto_cross L) 0)
    refine (l1.eventually (lt_mem_nhds (a := 0) ?_)).mono fun k h => ?_
    · rw [lin, lin, map_zero, inner_zero_right]; linarith only [hc']
    · rw [lin, lin, map_zero, inner_zero_right] at h; linarith only [h]
  have nA0 : 0 < ⟪cross L !₂[1, 1, 1], A⟫ := by
    have h1 := hP a hPa.symm
    rw [hA, inner_sub_right, inner_add_right, real_inner_smul_right, nL] at h1
    linarith only [h1]
  have lA : Tendsto (fun k => ⟪cross L (M.u k), A⟫) atTop (𝓝 ⟪cross L !₂[1, 1, 1], A⟫) := (M.tendsto_cross L).inner tendsto_const_nhds
  have lc : Tendsto (fun k => ⟪cross L (M.u k), c⟫) atTop (𝓝 0) := by
    have := (M.tendsto_cross L).inner (𝕜 := ℝ) (tendsto_const_nhds (x := c))
    rwa [hc] at this
  have S1 := (small L).eventually_lt (lA.div_const 4) (by linarith only [nA0])
  have S2 := (lA.div_const 4).neg.eventually_lt (small L) (by linarith only [nA0])
  have S3 := (lc.add (small c)).eventually_lt (lA.div_const 16) (by linarith only [nA0])
  have S4 := (lA.div_const 2).eventually_lt (lA.add (small A)) (by linarith only [nA0])
  obtain ⟨k, k1, k2, k3, k4, k5, k6, k7, k8⟩ := (Hs.and (HP.and (Hc.and (Hg.and (S1.and (S2.and (S3.and S4))))))).exists
  have hη := M.hη k
  have top : ∀ j, ⟪cross L (M.u k), solid (1 / 2) j⟫ ≤ ⟪cross L (M.u k), solid (1 / 2) a⟫ := by
    intro j
    by_cases ja : j = a
    · rw [ja]
    by_cases jb : j = b
    · rw [jb, vb]
    by_cases jq : j = q
    · rw [jq, vq]; linarith only [k3]
    · exact (k1 j ja jb jq).le
  have row := M.row k (LimitMotion.inner_cross_self L _) top ⟨P, k1 P hPa hPb hPq⟩
  have ra := row a
  have rb := row b
  have rq := row q
  have rP := M.row k (n := -cross L (M.u k)) (by rw [inner_neg_left, LimitMotion.inner_cross_self, neg_zero]) (i₀ := P) (fun j => by
    rw [inner_neg_left, inner_neg_left, neg_le_neg_iff]
    by_cases h : j = P
    · rw [h]
    · exact (k2 j h).le) ⟨a, by rw [inner_neg_left, inner_neg_left, neg_lt_neg_iff]; exact k2 a hPa.symm⟩ P
  rw [vb] at rb
  rw [vq] at rq
  rw [inner_neg_left, inner_neg_left] at rP
  rw [lin] at ra rb rq rP
  rw [Eb] at rb
  rw [Eq] at rq
  rw [EA] at ra rb rq
  -- the turned vector
  have hG : (1 + M.η k • M.E k) * (1 + M.η k • M.E k)ᵀ = 1 := by
    have h1 := M.hE k
    ext i j
    have h2 := congrFun (congrFun h1 i) j
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.mul_smul, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at h2 ⊢
    linear_combination M.η k * h2
  have gx : ∀ x, ⟪(1 + M.η k • M.E k)ᵀ.toEuclideanLin (cross L (M.u k)), x⟫ = ⟪cross L (M.u k), x⟫ + M.η k * ⟪cross L (M.u k), (M.E k).toEuclideanLin x⟫ := by
    intro x
    rw [real_inner_comm, inner_transpose, tel_one_add, real_inner_comm, inner_add_right, real_inner_smul_right]
  have gg : ⟪(1 + M.η k • M.E k)ᵀ.toEuclideanLin (cross L (M.u k)), (1 + M.η k • M.E k)ᵀ.toEuclideanLin (cross L (M.u k))⟫ =
      ⟪cross L (M.u k), cross L (M.u k)⟫ := by
    rw [inner_transpose, ← MinimalityExtra.tel_mul, hG]; simp
  rw [hn, hn (cross L (M.u k)), gx, gx, gx, nL, zero_add] at gg
  exact altitude (nA := ⟪cross L (M.u k), A⟫) (nc := ⟪cross L (M.u k), c⟫) (by linarith only [rb, rP]) (by linarith only [ra, rP])
    (by linarith only [rq, rP])
    (by linarith only [mul_pos hη k4]) (by rw [gg]; ring) k5 k6 k7 k8

/-- At the view `(1,1,1)` only the zero motion is weakly inward at the triangle and at the tops `5`, `6`, `7`. -/
theorem ray_O {b : Fin 3 → Fin 3 → ℝ} {t : Fin 3 → ℝ} (h : ∀ i j, b i j + b j i = 0) (ht : t 0 + t 1 + t 2 = 0)
    (R1 : vel b t 2 2 (-4) 1 (-1) (-1) ≤ 0) (R2 : vel b t 2 2 (-4) (-1) 1 (-1) ≤ 0) (R3 : vel b t (-4) 2 2 (-1) 1 (-1) ≤ 0)
    (R4 : vel b t (-4) 2 2 (-1) (-1) 1 ≤ 0) (R5 : vel b t 2 (-4) 2 (-1) (-1) 1 ≤ 0) (R6 : vel b t 2 (-4) 2 1 (-1) (-1) ≤ 0)
    (D3 : vel b t 2 2 (-4) (1 / 2) (1 / 2) (-1 / 2) ≤ 0) (D1 : vel b t (-4) 2 2 (-1 / 2) (1 / 2) (1 / 2) ≤ 0)
    (D2 : vel b t 2 (-4) 2 (1 / 2) (-1 / 2) (1 / 2) ≤ 0) :
    b 0 0 = 0 ∧ b 1 1 = 0 ∧ b 2 2 = 0 ∧ b 0 1 = 0 ∧ b 1 0 = 0 ∧ b 0 2 = 0 ∧ b 1 2 = 0 ∧ b 2 0 = 0 ∧ b 2 1 = 0 ∧ t 0 = 0 ∧ t 1 = 0 ∧ t 2 = 0 := by
  have b00 := h 0 0; have b11 := h 1 1; have b22 := h 2 2
  have b01 := h 0 1; have b02 := h 0 2; have b12 := h 1 2
  clear h
  unfold vel at R1 R2 R3 R4 R5 R6 D1 D2 D3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

set_option maxHeartbeats 1000000 in
/-- For `a = 1/2` there are no passages next to the view `(1,1,1)`. -/
theorem no_limitMotion_O (M : LimitMotion (solid (1 / 2)) !₂[1, 1, 1]) : False := by
  have R1 := M.limit_row' (i := 1) (d := !₂[-2, 2, 0]) (e := !₂[0, 2, -2])
    (by intro j; fin_cases j <;> simp only [inner3] <;> simp [solid, cross] <;> norm_num)
    (by intro j hj; fin_cases j <;> first | exact absurd rfl hj | (simp only [inner3]; simp [solid, cross]; norm_num))
  have R2 := M.limit_row' (i := 2) (d := !₂[-2, 2, 0]) (e := !₂[-2, 0, 2])
    (by intro j; fin_cases j <;> simp only [inner3] <;> simp [solid, cross] <;> norm_num)
    (by intro j hj; fin_cases j <;> first | exact absurd rfl hj | (simp only [inner3]; simp [solid, cross]; norm_num))
  have R3 := M.limit_row' (i := 2) (d := !₂[0, -2, 2]) (e := !₂[-2, 0, 2])
    (by intro j; fin_cases j <;> simp only [inner3] <;> simp [solid, cross] <;> norm_num)
    (by intro j hj; fin_cases j <;> first | exact absurd rfl hj | (simp only [inner3]; simp [solid, cross]; norm_num))
  have R4 := M.limit_row' (i := 3) (d := !₂[0, -2, 2]) (e := !₂[2, -2, 0])
    (by intro j; fin_cases j <;> simp only [inner3] <;> simp [solid, cross] <;> norm_num)
    (by intro j hj; fin_cases j <;> first | exact absurd rfl hj | (simp only [inner3]; norm_num [solid, cross]))
  have R5 := M.limit_row' (i := 3) (d := !₂[2, 0, -2]) (e := !₂[2, -2, 0])
    (by intro j; fin_cases j <;> simp only [inner3] <;> simp [solid, cross] <;> norm_num)
    (by intro j hj; fin_cases j <;> first | exact absurd rfl hj | (simp only [inner3]; norm_num [solid, cross]))
  have R6 := M.limit_row' (i := 1) (d := !₂[2, 0, -2]) (e := !₂[0, 2, -2])
    (by intro j; fin_cases j <;> simp only [inner3] <;> simp [solid, cross] <;> norm_num)
    (by intro j hj; fin_cases j <;> first | exact absurd rfl hj | (simp only [inner3]; simp [solid, cross]; norm_num))
  have hBt : ∀ i j, M.B i j + M.B j i = 0 := fun i j => by simpa using congrFun (congrFun M.hB i) j
  -- the six rows of the triangle are zero
  have bal : ⟪cross !₂[-2, 2, 0] !₂[1, 1, 1], M.B.toEuclideanLin (solid (1 / 2) 1) + M.τ⟫ + ⟪cross !₂[-2, 2, 0] !₂[1, 1, 1], M.B.toEuclideanLin (solid (1 / 2) 2) + M.τ⟫ +
      ⟪cross !₂[0, -2, 2] !₂[1, 1, 1], M.B.toEuclideanLin (solid (1 / 2) 2) + M.τ⟫ + ⟪cross !₂[0, -2, 2] !₂[1, 1, 1], M.B.toEuclideanLin (solid (1 / 2) 3) + M.τ⟫ +
      ⟪cross !₂[2, 0, -2] !₂[1, 1, 1], M.B.toEuclideanLin (solid (1 / 2) 3) + M.τ⟫ + ⟪cross !₂[2, 0, -2] !₂[1, 1, 1], M.B.toEuclideanLin (solid (1 / 2) 1) + M.τ⟫ = 0 := by
    simp only [inner_vel]; simp [solid, cross]
    linear_combination 4 * hBt 0 0 + 4 * hBt 1 1 + 4 * hBt 2 2 - 4 * hBt 0 1 - 4 * hBt 0 2 - 4 * hBt 1 2
  have D3 := top_row M (a := 1) (b := 2) (P := 3) (q := 7) (L := !₂[-2, 2, 0]) (A := !₂[1, 1, -2]) (c := !₂[1 / 2, 1 / 2, 1 / 2])
    (by ext k; fin_cases k <;> simp [solid] <;> norm_num) (by ext k; fin_cases k <;> simp [solid]; norm_num)
    (by ext k; fin_cases k <;> simp [solid]; norm_num) (by intro g; simp only [inner3]; simp; ring)
    (by simp only [inner3]; simp [cross]; norm_num)
    (by intro j h1 h2 h3; fin_cases j <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | (simp only [inner3]; norm_num [solid, cross]))
    (by decide) (by decide) (by decide)
    (by intro j hj; fin_cases j <;> first | exact absurd rfl hj | (simp only [inner3]; simp [solid, cross]; norm_num)) (by linarith only [R1, R2, R3, R4, R5, R6, bal]) (by linarith only [R1, R2, R3, R4, R5, R6, bal])
  have D1 := top_row M (a := 2) (b := 3) (P := 1) (q := 5) (L := !₂[0, -2, 2]) (A := !₂[-2, 1, 1]) (c := !₂[1 / 2, 1 / 2, 1 / 2])
    (by ext k; fin_cases k <;> simp [solid] <;> norm_num) (by ext k; fin_cases k <;> simp [solid]; norm_num)
    (by ext k; fin_cases k <;> simp [solid]; norm_num) (by intro g; simp only [inner3]; simp; ring)
    (by simp only [inner3]; simp [cross]; norm_num)
    (by intro j h1 h2 h3; fin_cases j <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | (simp only [inner3]; norm_num [solid, cross]))
    (by decide) (by decide) (by decide)
    (by intro j hj; fin_cases j <;> first | exact absurd rfl hj | (simp only [inner3]; simp [solid, cross]; norm_num)) (by linarith only [R1, R2, R3, R4, R5, R6, bal]) (by linarith only [R1, R2, R3, R4, R5, R6, bal])
  have D2 := top_row M (a := 3) (b := 1) (P := 2) (q := 6) (L := !₂[2, 0, -2]) (A := !₂[1, -2, 1]) (c := !₂[1 / 2, 1 / 2, 1 / 2])
    (by ext k; fin_cases k <;> simp [solid] <;> norm_num) (by ext k; fin_cases k <;> simp [solid]; norm_num)
    (by ext k; fin_cases k <;> simp [solid]; norm_num) (by intro g; simp only [inner3]; simp; ring)
    (by simp only [inner3]; simp [cross]; norm_num)
    (by intro j h1 h2 h3; fin_cases j <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | (simp only [inner3]; norm_num [solid, cross]))
    (by decide) (by decide) (by decide)
    (by intro j hj; fin_cases j <;> first | exact absurd rfl hj | (simp only [inner3]; simp [solid, cross]; norm_num)) (by linarith only [R1, R2, R3, R4, R5, R6, bal]) (by linarith only [R1, R2, R3, R4, R5, R6, bal])
  have conv : ∀ {X Y : ℝ}, Y ≤ 0 → X = Y → X ≤ 0 := fun h e => e.trans_le h
  obtain ⟨c00, c11, c22, c01, c10, c02, c12, c20, c21, t0, t1, t2⟩ : M.B 0 0 = 0 ∧ M.B 1 1 = 0 ∧ M.B 2 2 = 0 ∧ M.B 0 1 = 0 ∧ M.B 1 0 = 0 ∧ M.B 0 2 = 0 ∧
      M.B 1 2 = 0 ∧ M.B 2 0 = 0 ∧ M.B 2 1 = 0 ∧ M.τ 0 = 0 ∧ M.τ 1 = 0 ∧ M.τ 2 = 0 := by
    refine ray_O (b := fun i j => M.B i j) (t := fun i => M.τ i) hBt ?_
      (conv R1 ?_) (conv R2 ?_) (conv R3 ?_) (conv R4 ?_) (conv R5 ?_) (conv R6 ?_) (conv D3 ?_) (conv D1 ?_) (conv D2 ?_)
    · have t := M.hτ
      rw [inner3] at t; simp at t; linarith only [t]
    all_goals rw [inner_vel]; simp only [vel]; simp [solid, cross]; ring
  rcases M.hne with h' | h' <;> apply h'
  · ext i j; fin_cases i <;> fin_cases j <;> simp [c00, c11, c22, c01, c10, c02, c12, c21, c20]
  · ext i; fin_cases i <;> simp [t0, t1, t2]

end TriakisTetrahedron

namespace TriakisTetrahedron

open MinimalityExtra Robust

/-! ### The other views for `a = 1/2` -/

/-- The value at `1/2` is the first number divided by the second, which is a power of 2. -/
def half2 : List ℤ → ℤ × ℤ
  | [] => (0, 1)
  | c :: p => (2 * c * (half2 p).2 + (half2 p).1, 2 * (half2 p).2)

theorem ev_half2 (p : List ℤ) : (0 : ℝ) < (half2 p).2 ∧ ((half2 p).1 : ℝ) = (half2 p).2 * ev (1 / 2) p := by
  induction p with
  | nil => simp [half2, ev]
  | cons c p ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [half2, ev]
    push_cast
    exact ⟨by linarith, by rw [h2]; ring⟩

/-- The signs of the values at `1/2`. -/
def atHalf : SignTest := ⟨fun p => decide (0 ≤ (half2 p).1), fun p => decide (0 < (half2 p).1)⟩

theorem atHalf_sound : atHalf.Sound (1 / 2) := by
  refine ⟨fun p h => ?_, fun p h => ?_⟩ <;> obtain ⟨h1, h2⟩ := ev_half2 p
  · have h3 : (0 : ℝ) ≤ (half2 p).1 := by exact_mod_cast of_decide_eq_true h
    rw [h2] at h3
    exact nonneg_of_mul_nonneg_right h3 h1
  · have h3 : (0 : ℝ) < (half2 p).1 := by exact_mod_cast of_decide_eq_true h
    rw [h2] at h3
    exact pos_of_mul_pos_right h3 h1.le

/-- The triangle `M S R` without the side `S R`. -/
def halfMSR : Cell := { cellMSR with s12 := true }
/-- The triangle `E S R` without `E` and `S`. -/
def halfESR : Cell := { cellESR with s1 := true }
/-- The triangle `M R Q` without `M` and `R`. -/
def halfMRQ : Cell := { cellMRQ with s1 := true }

theorem halfMSR_check : halfMSR.Check atHalf := by decide +kernel
theorem halfESR_check : halfESR.Check atHalf := by decide +kernel
theorem halfERQ_check : cellERQ.Check atHalf := by decide +kernel
theorem halfEQO_check : cellEQO.Check atHalf := by decide +kernel
theorem halfQNO_check : cellQNO.Check atHalf := by decide +kernel
theorem halfMRQ_check : halfMRQ.Check atHalf := by decide +kernel
theorem halfMQN_check : cellMQN.Check atHalf := by decide +kernel

/-- For `a = 1/2` the views in the triangle `M E O` are rigid, except `M`, `O`, and `(5,3,1)`, which is `2 (M + E)`. -/
theorem rigidAt_at3_half {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hM : ¬ (y = 0 ∧ z = 0)) (hO : ¬ (x = 0 ∧ y = 0))
    (hS : ¬ (x = y ∧ z = 0)) : Robust.RigidAt (solid (1 / 2)) (at3 (1 / 2) x y z) := by
  have hT := atHalf_sound
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have no : ∀ {P : Prop}, false = true → P := fun h => absurd h Bool.false_ne_true
  by_cases hE : x = 0 ∧ z = 0
  · obtain ⟨rfl, rfl⟩ := hE
    have : at3 (1 / 2) 0 y 0 = !₂[y * (1 + 1 / 2), y * (1 - 1 / 2), y * (1 - 1 / 2)] := by ext k; fin_cases k <;> simp [at3] <;> ring
    rw [this]; exact rigidAt_E le_rfl (by norm_num) (hy.lt_of_ne' fun h => hM ⟨h, rfl⟩)
  obtain ⟨t, t0, x0, y0, z0, h⟩ := fan hx hy hz (show (0 : ℝ) < 9 by norm_num) (show (0 : ℝ) < 4 by norm_num) (show (0 : ℝ) < 27 by norm_num)
  obtain ⟨x', ex⟩ : ∃ x', x' = x - t * 9 := ⟨_, rfl⟩
  obtain ⟨y', ey⟩ : ∃ y', y' = y - t * 4 := ⟨_, rfl⟩
  obtain ⟨z', ez⟩ : ∃ z', z' = z - t * 27 := ⟨_, rfl⟩
  rw [← ex] at x0 h; rw [← ey] at y0 h; rw [← ez] at z0 h
  obtain rfl : x = x' + t * 9 := by linarith
  obtain rfl : y = y' + t * 4 := by linarith
  obtain rfl : z = z' + t * 27 := by linarith
  rcases h with h | h | h
  · -- E, Q, O
    subst h
    refine cellEQO.rigidAt3 halfEQO_check hT ha y0 t0 z0 ?_ no ?_ no ?_ hO
    · rintro - ⟨rfl, rfl⟩; exact hE (by simp)
    · rintro - ⟨rfl, rfl⟩; exact hO (by simp)
    · ext k; fin_cases k <;> simp [at3, cellEQO, comb, vE, vQ, vO, vM, PVec.ev, ev, ev_padd, ev_pmul] <;> ring
  · subst h
    rcases le_total z' (3 * x') with g | g
    · -- M, Q, m
      refine cellMQN.rigidAt3 halfMQN_check hT ha (l := x' - z' / 3) (m := t) (n := z' / 3) (by linarith) t0 (by linarith) ?_ no no no ?_ hO
      · rintro - ⟨rfl, g'⟩; exact hM ⟨by simp, by linarith only [z0, g']⟩
      · ext k; fin_cases k <;> simp [at3, cellMQN, comb, vE, vQ, vO, vM, vm, PVec.ev, ev, ev_padd, ev_pmul] <;> ring
    · -- Q, m, O
      refine cellQNO.rigidAt3 halfQNO_check hT ha (l := t) (m := x') (n := z' - 3 * x') t0 x0 (by linarith) no no ?_ no ?_ hO
      · rintro - ⟨rfl, rfl⟩; exact hO (by simp)
      · ext k; fin_cases k <;> simp [at3, cellQNO, comb, vE, vQ, vO, vM, vm, PVec.ev, ev, ev_padd, ev_pmul] <;> ring
  · subst h
    -- `R` is `(5/3, 95/27, 10/27)` with respect to `M`, `E`, `Q`
    obtain ⟨s, s0, x1, y1, t1, h⟩ := fan x0 y0 t0 (show (0 : ℝ) < 5 / 3 by norm_num) (show (0 : ℝ) < 95 / 27 by norm_num) (show (0 : ℝ) < 10 / 27 by norm_num)
    obtain ⟨X, eX⟩ : ∃ X, X = x' - s * (5 / 3) := ⟨_, rfl⟩
    obtain ⟨Y, eY⟩ : ∃ Y, Y = y' - s * (95 / 27) := ⟨_, rfl⟩
    obtain ⟨Z, eZ⟩ : ∃ Z, Z = t - s * (10 / 27) := ⟨_, rfl⟩
    rw [← eX] at x1 h; rw [← eY] at y1 h; rw [← eZ] at t1 h
    obtain rfl : x' = X + s * (5 / 3) := by linarith only [eX]
    obtain rfl : y' = Y + s * (95 / 27) := by linarith only [eY]
    obtain rfl : t = Z + s * (10 / 27) := by linarith only [eZ]
    by_cases hX : X = 0
    · -- E, R, Q
      subst hX
      refine cellERQ.rigidAt3 halfERQ_check hT ha (m := s) y1 s0 t1 ?_ no no no ?_ hO
      · rintro - ⟨rfl, rfl⟩; exact hE (by simp)
      · ext k; fin_cases k <;> simp [at3, cellERQ, comb, vE, vQ, vO, vM, vR, PVec.ev, ev, ev_padd, ev_pmul] <;> ring
    rcases h with h | h | h
    · exact absurd h hX
    · -- M, R, Q
      subst h
      refine halfMRQ.rigidAt3 halfMRQ_check hT ha (m := s) x1 s0 t1 ?_ (fun _ h => hX h.1) no no ?_ hO
      · rintro - ⟨rfl, rfl⟩; exact hM (by simp)
      · ext k; fin_cases k <;> simp [at3, halfMRQ, cellMRQ, comb, vE, vQ, vO, vM, vR, PVec.ev, ev, ev_padd, ev_pmul] <;> ring
    · subst h
      rcases le_or_gt X Y with g | g
      · -- E, S, R
        refine halfESR.rigidAt3 halfESR_check hT ha (l := Y - X) (m := X / 5) (n := s) (by linarith only [g])
          (by linarith only [x1]) s0 ?_ ?_ no no ?_ hO
        · rintro - ⟨g1, rfl⟩; exact hX (by linarith only [x1, g1])
        · rintro - ⟨g1, rfl⟩; exact hS ⟨by linarith only [g, g1], by simp⟩
        · ext k; fin_cases k <;> simp [at3, halfESR, cellESR, comb, vE, vO, vM, vR, vS, PVec.ev, ev, ev_padd, ev_pmul] <;> ring
      · -- M, S, R
        refine halfMSR.rigidAt3 halfMSR_check hT ha (l := X - Y) (m := Y / 5) (n := s) (by linarith only [g])
          (by linarith only [y1]) s0 ?_ no no (fun _ => by linarith only [g]) ?_ hO
        · rintro - ⟨g1, rfl⟩; exact hM ⟨by linarith only [y1, g1], by simp⟩
        · ext k; fin_cases k <;> simp [at3, halfMSR, cellMSR, comb, vE, vO, vM, vR, vS, PVec.ev, ev, ev_padd, ev_pmul] <;> ring

/-- **For `a = 1/2` the solid is not locally Rupert.** -/
theorem not_isLocallyRupert_half : ¬ IsLocallyRupert (univ.image (solid (1 / 2))) := by
  refine Wall.not_isLocallyRupert_of_views_or (W := {!₂[5, 3, 1], !₂[1, 1, 1]}) le_rfl (by norm_num) ?_ fun x y z hz hy hx _ h hM => ?_
  · rintro w (rfl | rfl)
    exacts [⟨no_limitMotion_S⟩, ⟨no_limitMotion_O⟩]
  by_cases hO : x = y ∧ y = z
  · obtain ⟨rfl, rfl⟩ := hO
    refine Or.inr ⟨_, Or.inr rfl, x, ?_⟩
    ext k; fin_cases k <;> simp
  by_cases hS : x = 5 * z ∧ y = 3 * z
  · obtain ⟨rfl, rfl⟩ := hS
    refine Or.inr ⟨_, Or.inl rfl, z, ?_⟩
    ext k; fin_cases k <;> simp <;> ring
  have e : !₂[x, y, z] = at3 (1 / 2) (y - z) (x - y) (z - (x - y) / 2) := by
    ext k; fin_cases k <;> simp [at3] <;> ring
  rw [e]
  refine Or.inl (rigidAt_at3_half (by linarith only [hy]) (by linarith) (by linarith) ?_ ?_ ?_)
  · rintro ⟨g1, g2⟩; exact hM ⟨by linarith only [hx, g1], by linarith only [hz, g1, g2]⟩
  · rintro ⟨g1, g2⟩; exact hO ⟨by linarith only [hx, g2], by linarith only [hy, g1]⟩
  · rintro ⟨g1, g2⟩; exact hS ⟨by linarith, by linarith⟩

end TriakisTetrahedron
