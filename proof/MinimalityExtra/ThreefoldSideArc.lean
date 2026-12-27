module

public import MinimalityExtra.ThreefoldRightAngles
import Mathlib.Tactic

/-!
# The arc beyond `z / x`, for `x - z ≥ 1 / 2`

`arc_loaded_le` is `arc_loaded` with the condition `1 / 2 ≤ x - z` in place of `1 / 2 < x - z`. The forces are the same (`arcForce`), and so are the estimates.
-/

@[expose] public section

open Finset

namespace ThreefoldRigid

variable {x z : ℝ}

/-- The bounds used on the arc, with `x - z = 1 / 2` allowed. -/
structure ArcBoxLe (x z t : ℝ) : Prop where
  x0 : 77 / 100 < x
  x1 : x < 81 / 100
  z0 : 1 / 4 < z
  z1 : z < 29 / 100
  h : 1 / 2 ≤ x - z
  s : 21 / 20 < x + z
  t0 : 0 < t * x - z
  t1 : t < 1

section arc
variable {t : ℝ}

theorem ArcBoxLe.pos (h : ArcBoxLe x z t) : 0 < t ∧ 0 < 1 - t ∧ 0 < x * (1 + t) - 1 := by
  obtain ⟨x0, x1, z0, z1, h, s, t0, t1⟩ := h
  exact ⟨by nlinarith only [x0, z0, t0], by linarith only [t1], by linarith only [z0, h, t0]⟩

theorem ArcBoxLe.P (h : ArcBoxLe x z t) : 0 < arcP x z t := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  exact mul_pos (mul_pos (by linarith [h.x0]) p2) (by linarith [h.z0])

theorem ArcBoxLe.Q (h : ArcBoxLe x z t) : 0 < arcQ x z t := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  have := mul_pos (by linarith [h.z0] : 0 < z) h.t0
  exact mul_pos (mul_pos (by linarith only [p1, p2, h.x0]) p2) (by linarith)

theorem ArcBoxLe.Q1 (h : ArcBoxLe x z t) : arcQ x z t < 2 := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  have a1 : x * (1 - t) < 1 := by linarith only [p1, p2, p3, h.x1]
  have a0 : 0 < x * (1 - t) := mul_pos (by linarith only [p1, p2, h.x0]) p2
  have b1 : z * (t * x - z) < 1 := by nlinarith only [p3, a0, h.x0, h.x1, h.z0, h.z1]
  have b2 : x * (1 + t) - 1 < 1 := by linarith only [p1, p2, a0, h.x1]
  have b0 := mul_pos (by linarith [h.z0] : 0 < z) h.t0
  unfold arcQ; nlinarith only [p1, p2, p3, a1, b1, b2, b0]

theorem ArcBoxLe.F (h : ArcBoxLe x z t) : 0 < arcF x z t := mul_pos h.P (by linarith [h.pos.1])

theorem ArcBoxLe.M (h : ArcBoxLe x z t) : 0 < arcM x z t := mul_pos (by linarith [h.z0]) (by linarith [h.pos.1, h.t0])

theorem ArcBoxLe.N (h : ArcBoxLe x z t) : -2 < arcN x z t := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  have b1 : z * (t * x - z) < 1 := by nlinarith only [p1, p2, p3, h.x1, h.z0, h.z1]
  have b2 : x * (1 + t) - 1 < 1 := by nlinarith [h.x0, h.x1]
  have b0 := mul_pos (by linarith [h.z0] : 0 < z) h.t0
  have b3 := mul_pos b0 (by linarith : 0 < 3 * t + 1 / 100)
  unfold arcN; nlinarith only [p1, p2, b2, b0, b3]

theorem ArcBoxLe.MN (h : ArcBoxLe x z t) : arcN x z t < t * arcM x z t := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  have b0 := mul_pos (by linarith [h.z0] : 0 < z) h.t0
  have e : t * arcM x z t - arcN x z t = z * (t * t - (t * x - z) * (1 - t) / 100) + t * (x * (1 + t) - 1) := by unfold arcM arcN; ring
  have : 0 < t * t - (t * x - z) * (1 - t) / 100 := by
    have : t * x - z < t := by nlinarith only [p1, p2, h.x1, h.z0]
    have : 1 / 4 < t := by nlinarith only [p1, h.x1, h.z0, h.t0]
    nlinarith [h.t0]
  have := mul_pos (by linarith only [p1, p2, h.z0] : 0 < z) this
  have := mul_pos p1 p3
  linarith

theorem ArcBoxLe.MN2 (h : ArcBoxLe x z t) : 0 < arcM x z t * (x * (1 + t) - 1) + arcN x z t * z := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  have z0 : 0 < z := by linarith [h.z0]
  have e : arcM x z t * (x * (1 + t) - 1) + arcN x z t * z = 3 * (z * (t * x - z) * (x * (1 + t) - 1)) + z * z * (t * x - z) * (3 * t + (1 - t) / 100) := by
    unfold arcM arcN; ring
  have := mul_pos (mul_pos z0 h.t0) p3
  have := mul_pos (mul_pos (mul_pos z0 z0) h.t0) (by linarith only [p1, p2] : 0 < 3 * t + (1 - t) / 100)
  linarith

theorem ArcBoxLe.c2 (h : ArcBoxLe x z t) : 0 < x * (1 + t ^ 2) - 3 * z * x * t * (1 + t) + 3 * z ^ 2 := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  have a : 3 * z * (t * (1 + t)) ≤ 87 / 100 * (t * (1 + t)) := mul_le_mul_of_nonneg_right (by linarith [h.z1]) (by positivity)
  have b : 0 < 1 + t ^ 2 - 3 * z * (t * (1 + t)) := by linarith only [p1, p2, a, sq_nonneg t]
  have := mul_pos (by linarith only [p1, p2, h.x0] : 0 < x) b
  linarith only [this, sq_nonneg z]

theorem ArcBoxLe.small (h : ArcBoxLe x z t) : z * (1 - t) * (x * (x + t * z) + x * (t * x - z) * t) ≤ 1 := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  obtain ⟨x0, x1, z0, z1, h, s, t0, t1⟩ := h
  have zp : 0 < z := by linarith only [z0, z1]
  have xp : 0 < x := by linarith only [z0, z1, h]
  have a1 : z * (1 - t) ≤ 1 / 3 * 1 := mul_le_mul (by linarith only [z1]) (by linarith only [p1]) p2.le (by norm_num)
  have a2 : t * z ≤ 1 * z := mul_le_mul_of_nonneg_right t1.le zp.le
  have a3 : x * (x + t * z) ≤ 1 * (11 / 10) := mul_le_mul (by linarith only [x1, z0, z1]) (by linarith only [x1, z1, a2]) (by positivity)
    (by norm_num)
  have a4 : t * x ≤ 1 * x := mul_le_mul_of_nonneg_right t1.le xp.le
  have a5 : x * (t * x - z) ≤ 1 * 1 := mul_le_mul (by linarith only [x1]) (by linarith only [x1, z0, z1, a4]) t0.le (by norm_num)
  have a6 : x * (t * x - z) * t ≤ 1 * 1 := mul_le_mul (by linarith only [a5]) t1.le p1.le (by norm_num)
  have a7 := mul_pos (mul_pos xp t0) p1
  have a8 : 0 ≤ x * (x + t * z) := by positivity
  calc _ ≤ 1 / 3 * 1 * (3 : ℝ) := mul_le_mul a1 (by linarith only [z0, z1, a3, a6]) (by linarith only [a7, a8]) (by norm_num)
    _ = 1 := by norm_num

theorem ArcBoxLe.T (h : ArcBoxLe x z t) : arcT x z t < 0 := by
  have c2 := mul_pos h.t0 h.c2
  have c9 := h.small
  obtain ⟨p1, p2, p3⟩ := h.pos
  have c1 := cube_bd p1
  obtain ⟨x0, x1, z0, z1, h, s, t0, t1⟩ := h
  have zp : 0 < z := by linarith only [z0]
  have xp : 0 < x := by linarith only [z0, z1, h]
  have c3 : 77 / 100 * (1 / 20) < x * (x + z - 1) := mul_lt_mul'' x0 (by linarith only [s]) (by norm_num) (by norm_num)
  have z2 : z ^ 2 < 841 / 10000 := by nlinarith only [z0, z1]
  have z3 : 1 / 16 < z ^ 2 := by nlinarith only [z0]
  have c4 : z ^ 2 * x < 841 / 10000 * (81 / 100) := mul_lt_mul'' z2 x1 (by positivity) xp.le
  have c5 : z ^ 2 * x * ((1 - t) * t ^ 2) ≤ 841 / 10000 * (81 / 100) * (4 / 27) := mul_le_mul c4.le c1 (by positivity) (by norm_num)
  have c6 : 0 ≤ x * (x + z - 1) * t ^ 2 := mul_nonneg (by linarith only [z0, z1, c3]) (sq_nonneg t)
  have c7 : 3 / 10 < t := by nlinarith only [p1, p3, x1, z0, t0]
  have c8 : 3 / 10 * (1 / 16) < t * z ^ 2 := mul_lt_mul'' c7 z3 (by norm_num) (by norm_num)
  have d1 : 0 ≤ 3 * z * x ^ 2 * (1 - t) ^ 2 := by positivity
  rw [arcT_eq rfl]; linarith only [c2, c9, z0, z1, c3, c5, c6, c8, d1]

/-- The lower bound for `ArcBoxLe.A`, as a polynomial in `t`. -/
theorem ArcBoxLe.low (h : ArcBoxLe x z t) : 0 < (2 * (z * x) + 3 * z * (x - z) - x * (x + z - 1) - 3 * z * x ^ 2 + 3 * z ^ 3) +
    (z - z * x - z ^ 2 + 6 * z * x ^ 2 - 6 * z ^ 2 * x - x ^ 2) * t + (-(x * (x + z - 1)) + z * x - 3 * z ^ 2 * x) * t ^ 2 + (-x ^ 2 + 3 * z * x ^ 2) * t ^ 3 := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  obtain ⟨x0, x1, z0, z1, h, s, t0, t1⟩ := h
  have zp : 0 < z := by linarith only [z0]
  have xp : 0 < x := by linarith only [z0, z1, h]
  have x2 : x ^ 2 < 6561 / 10000 := by nlinarith only [p1, p3, x1]
  have z2 : z ^ 2 < 841 / 10000 := by nlinarith only [z0, z1]
  have zx : 77 / 100 * (1 / 4) < x * z := mul_lt_mul'' x0 z0 (by norm_num) (by norm_num)
  have zh : 1 / 4 * (1 / 2) < z * (x - z) := mul_lt_mul z0 h (by norm_num) zp.le
  have k0 : 3 / 10 < 2 * (z * x) + 3 * z * (x - z) - x * (x + z - 1) - 3 * z * x ^ 2 + 3 * z ^ 3 := by
    have a1 : z * x ^ 2 ≤ z * (6561 / 10000) := mul_le_mul_of_nonneg_left x2.le zp.le
    have a2 : z * (1 / 16) ≤ z * z ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith only [p1, p2, z0]) zp.le
    linarith only [h, zh, a1, a2, mul_pos (sub_pos.2 x0) (sub_pos.2 z0), mul_pos (sub_pos.2 x1) (sub_pos.2 z1),
      mul_pos (sub_pos.2 x0) (sub_pos.2 x1), mul_pos (sub_pos.2 z0) (sub_pos.2 z1)]
  have k1 : -(7 / 100) < z - z * x - z ^ 2 + 6 * z * x ^ 2 - 6 * z ^ 2 * x - x ^ 2 := by
    have : z * x * (1 / 2) ≤ z * x * (x - z) := mul_le_mul_of_nonneg_left h (by positivity)
    linarith only [x1, z0, zx, zh, this, mul_pos (sub_pos.2 z0) (by linarith only [z0, z1, h] : 0 < 3 / 4 + 2 * x - z),
      mul_pos (sub_pos.2 x1)
      (by linarith only [z0, z1, h] : 0 < x + 31 / 100)]
  have k2 : -(6 / 100) < -(x * (x + z - 1)) + z * x - 3 * z ^ 2 * x := by
    have : x * (-(7 / 100)) < x * (1 - x - 3 * z ^ 2) := mul_lt_mul_of_pos_left (by linarith only [x1, z0, z1, z2]) xp
    linarith only [x1, z0, z1, this]
  have k3 : -(17 / 100) < -x ^ 2 + 3 * z * x ^ 2 := by linarith only [z0, z1, x2, mul_pos (mul_pos xp xp) (sub_pos.2 z0)]
  have t2 : t ^ 2 ≤ 1 := pow_le_one₀ p1.le t1.le
  have t3 : t ^ 3 ≤ 1 := pow_le_one₀ p1.le t1.le
  have l : ∀ c a b : ℝ, -c < a → 0 ≤ c → 0 < b → b ≤ 1 → -c ≤ a * b := fun c a b h1 h2 h3 h4 => by
    have := mul_pos (by linarith only [h1] : 0 < a + c) h3
    have := mul_le_mul_of_nonneg_left h4 h2
    linarith
  linarith [l _ _ _ k1 (by norm_num) p1 t1.le, l _ _ _ k2 (by norm_num) (pow_pos p1 2) t2, l _ _ _ k3 (by norm_num) (pow_pos p1 3) t3]

theorem ArcBoxLe.A (h : ArcBoxLe x z t) : 0 < 4 * arcP x z t + arcM x z t + arcT x z t := by
  have hl := h.low
  obtain ⟨p1, p2, p3⟩ := h.pos
  obtain ⟨x0, x1, z0, z1, h, s, t0, t1⟩ := h
  have zp : 0 < z := by linarith only [z0]
  have xp : 0 < x := by linarith only [z0, z1, h]
  have e : 4 * arcP x z t + arcM x z t + arcT x z t = ((2 * (z * x) + 3 * z * (x - z) - x * (x + z - 1) - 3 * z * x ^ 2 + 3 * z ^ 3) +
      (z - z * x - z ^ 2 + 6 * z * x ^ 2 - 6 * z ^ 2 * x - x ^ 2) * t + (-(x * (x + z - 1)) + z * x - 3 * z ^ 2 * x) * t ^ 2 + (-x ^ 2 + 3 * z * x ^ 2) * t ^ 3) +
      3 * z ^ 2 * x * ((1 - t) * t ^ 2) + z * (1 - t) * (x * (x + t * z) + x * (t * x - z) * t) / 100 := by
    rw [arcT_eq rfl]; unfold arcP arcM; ring
  have d1 : 0 ≤ z * (1 - t) * (x * (x + t * z) + x * (t * x - z) * t) := by positivity
  have d2 : 0 ≤ 3 * z ^ 2 * x * ((1 - t) * t ^ 2) := by positivity
  rw [e]; linarith only [hl, d1, d2]

theorem ArcBoxLe.D (h : ArcBoxLe x z t) : arcD x z t < 0 := by
  have := mul_pos (by linarith only [h.x0] : 0 < 3 * x) h.P
  have := mul_pos (by linarith only [h.z0] : 0 < z) h.M
  have := mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ 3 * x * arcP x z t + z * arcM x z t)
  exact div_neg_of_neg_of_pos (by linarith only [this, h.T]) (by positivity)

theorem ArcBoxLe.A' (h : ArcBoxLe x z t) : 0 < 4 * arcP x z t + arcM x z t + arcD x z t := by
  have hP := h.P
  have hM := h.M
  have a1 := mul_pos (by linarith only [h.x1] : 0 < 4 - 3 * x) hP
  have a2 := mul_pos (by linarith [h.z1] : 0 < 1 - z) hM
  have a3 := mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ (4 - 3 * x) * arcP x z t + (1 - z) * arcM x z t)
  have e : 4 * arcP x z t + arcM x z t + arcD x z t = (4 * arcP x z t + arcM x z t + arcT x z t + t ^ 2 * ((4 - 3 * x) * arcP x z t + (1 - z) * arcM x z t)) / (1 + t ^ 2) := by
    unfold arcD; field_simp; ring
  rw [e]
  exact div_pos (by linarith only [a3, h.A]) (by positivity)

theorem arc_strict_le1 (h : ArcBoxLe x z t) : ∀ j, j ≠ 1 → dt (arcForce x z t 1) (vt x z j) < dt (arcForce x z t 1) (vt x z 1) := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  have hT := neg_pos.2 h.D
  obtain ⟨x0, x1, z0, z1, h, s, t0, t1⟩ := h
  have zp : 0 < z := by linarith only [z0]
  have q1 := mul_pos hT p1
  have q2 := mul_pos hT (by nlinarith only [p1, z0, z1, h] : 0 < t * z + x)
  have q3 := mul_pos hT (by linarith only [z0, z1, h, t0] : 0 < t * x + x)
  have q4 := mul_pos hT (by linarith only [z0, z1, t0] : 0 < t * x + z)
  intro j hj
  fin_cases j <;> first | exact absurd rfl hj | (simp [arcForce, dt_scr, vt]; done) | (simp [arcForce, dt_scr, vt]; nlinarith)

theorem arc_strict_le2 (h : ArcBoxLe x z t) : ∀ j, j ≠ 2 → dt (arcForce x z t 2) (vt x z j) < dt (arcForce x z t 2) (vt x z 2) := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  have hP := h.P
  have hQ := h.Q
  obtain ⟨x0, x1, z0, z1, h, s, t0, t1⟩ := h
  have zp : 0 < z := by linarith only [z0]
  have xp : 0 < x := by linarith only [z0, z1, h]
  have k0 : 0 < x * (1 - t) := mul_pos xp p2
  have q1 := mul_pos hP p2
  have q2 : 0 < arcQ x z t * z - arcP x z t * (x * (1 + t) - 1) := by
    have : arcQ x z t * z - arcP x z t * (x * (1 + t) - 1) = x * (1 - t) * (z * z * (t * x - z) / 100) := by unfold arcQ arcP; ring
    rw [this]; exact mul_pos k0 (by have := mul_pos (mul_pos zp zp) t0; linarith only [this])
  have q3 : 0 < arcQ x z t * x - arcP x z t * (x * (1 + t) - 1) := by
    linarith only [q2, mul_pos hQ (by linarith only [z0, z1, h] : 0 < x - z)]
  have q4 : arcP x z t * (t * z + x) < arcP x z t * (x * (1 + t)) := mul_lt_mul_of_pos_left (by nlinarith only [p1, x0, z0, z1, t0]) hP
  have q5 : arcP x z t * (t * x + z) < arcP x z t * (x * (1 + t)) := mul_lt_mul_of_pos_left (by linarith only [z0, z1, h]) hP
  intro j hj
  fin_cases j <;> first | exact absurd rfl hj | (simp [arcForce, dt_scr, vt]; linarith only [q1, hP, hQ, q3, q4, q2, q5])

theorem arc_strict_le3 (h : ArcBoxLe x z t) : ∀ j, j ≠ 3 → dt (arcForce x z t 3) (vt x z j) < dt (arcForce x z t 3) (vt x z 3) := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  have hP := h.P
  obtain ⟨x0, x1, z0, z1, h, s, t0, t1⟩ := h
  have zp : 0 < z := by linarith only [z0]
  have xp : 0 < x := by linarith only [z0, z1, h]
  have e : arcF x z t = arcP x z t * (3 * t + 1 / 100) := rfl
  have tz := mul_pos p1 zp
  have tx := mul_pos p1 xp
  have c : ∀ X Y : ℝ, 0 < 3 * (t * z + x - X) + (3 * t + 1 / 100) * (x - Y) → 3 * arcP x z t * X + arcF x z t * Y < 3 * arcP x z t * (t * z + x) + arcF x z t * x := by
    intro X Y hXY
    have := mul_pos hP hXY
    rw [e]; linarith only [this]
  intro j hj
  fin_cases j <;> first | exact absurd rfl hj | (rw [show arcForce x z t 3 = scr t (3 * arcP x z t) (arcF x z t) from rfl, dt_scr, dt_scr]; refine c _ _ ?_; simp [vt]; nlinarith [mul_pos p2 (by linarith : 0 < x - z)])

theorem arc_strict_le4 (h : ArcBoxLe x z t) : ∀ j, j ≠ 4 → dt (arcForce x z t 4) (vt x z j) < dt (arcForce x z t 4) (vt x z 4) := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  have hM := h.M
  have hN := h.MN
  have hN2 := h.MN2
  obtain ⟨x0, x1, z0, z1, h, s, t0, t1⟩ := h
  have zp : 0 < z := by linarith only [z0]
  have xp : 0 < x := by linarith only [z0, z1, h]
  have q0 := mul_pos (sub_pos.2 hN) (by linarith only [z0, z1, h] : 0 < x - z)
  have q1 := mul_pos (sub_pos.2 hN) (by linarith only [z0, z1] : 0 < 1 - z)
  have q2 := mul_pos hM p2
  have q3 := mul_pos q2 (by linarith only [z0, z1, h] : 0 < x - z)
  have q4 := mul_pos hM (by nlinarith only [p1, x0, z0, z1, h, t0] : 0 < x * (1 + t) - t * (1 - z))
  intro j hj
  fin_cases j <;> first | exact absurd rfl hj | (simp [arcForce, dt_scr, vt]; linarith only [hN2, q2, hN, q0, q3, hM])

theorem arc_strict_le6 (h : ArcBoxLe x z t) : ∀ j, j ≠ 6 → dt (arcForce x z t 6) (vt x z j) < dt (arcForce x z t 6) (vt x z 6) := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  have hA := h.A'
  have hB : 0 < 10 - arcQ x z t + arcF x z t + arcN x z t := by linarith only [p1, p2, h.Q1, h.N, h.F]
  obtain ⟨x0, x1, z0, z1, h, s, t0, t1⟩ := h
  have zp : 0 < z := by linarith only [z0]
  have xp : 0 < x := by linarith only [z0, z1, h]
  have c : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → 0 < X + Y → -(4 * arcP x z t + arcM x z t + arcD x z t) * X + -(10 - arcQ x z t + arcF x z t + arcN x z t) * Y < 0 := by
    intro X Y hX hY hXY
    rcases hX.eq_or_lt with rfl | hX
    · linarith only [mul_pos hB (by linarith only [hXY] : 0 < Y)]
    · linarith only [mul_pos hA hX, mul_nonneg hB.le hY]
  intro j hj
  have h6 : dt (arcForce x z t 6) (vt x z 6) = 0 := by simp [dt, vt]
  rw [h6]
  fin_cases j <;> first | exact absurd rfl hj | (rw [show arcForce x z t 6 = scr t (-(4 * arcP x z t + arcM x z t + arcD x z t)) (-(10 - arcQ x z t + arcF x z t + arcN x z t)) from rfl, dt_scr]; refine c _ _ ?_ ?_ ?_ <;> simp [vt] <;> positivity)

/-- **Forces on the arc beyond `z / x`.** -/
theorem arc_loaded_le (h : ArcBoxLe x z t) : Loaded x z 0 ![1, 0, -t] := by
  refine ⟨{1, 2, 3, 4, 6}, arcForce x z t, fun i _ => ?_, fun i hi => ?_, arc_sum, arc_torque, 1, by simp, 2, by simp, 3, by simp, 6, by simp, ?_⟩
  · fin_cases i <;> simp [arcForce, scr, dt] <;> ring
  · simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    exacts [arc_strict_le1 h, arc_strict_le2 h, arc_strict_le3 h, arc_strict_le4 h, arc_strict_le6 h]
  · simp [dt, cr, vt]; linarith only [h.z0]

end arc

end ThreefoldRigid
