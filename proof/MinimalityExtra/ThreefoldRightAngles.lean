module

public import MinimalityExtra.ThreefoldForcesWide
public import MinimalityExtra.ThreefoldNotLocallyRupert
import Mathlib.Tactic

/-!
# Solids with right angles at the apex that are not locally Rupert

`cap x z p` for an orthonormal system `p`, with `(x, z)` in the open triangle with the corners `(.7768, .2768)`, `(.7883, .2883)`, `(.8035, .2591)` (`InR`). This is the
face `g = 0` of the tetrahedron `InT1`. None of these solids is locally Rupert (`not_isLocallyRupert_right`). A view is of one of these kinds, up to the symmetries:

* It has forces from the matrices of `ThreefoldForcesWide` (`systemsR`).
* It is `p i - t p j` with `z / x < t < 1`. The shadow is a pentagon, and there are forces at its corners (`arc_loaded`).
* It is `p i - t p j` with `0 ≤ t ≤ z / x`. These views are not rigid to first order, and `arc_no_limit` applies.
* It is the normal `p i - p j` of a mirror, and `mirror_cap` applies.
-/

@[expose] public section

open Filter Topology Finset
open scoped RealInnerProductSpace Matrix

namespace ThreefoldRigid

open MinimalityExtra Robust ThreefoldNear MirrorCap

variable {x z : ℝ} {p : Fin 3 → ℝ³}

/-- The interior of the triangle with the corners `(7768, 2768)`, `(7883, 2883)`, `(8035, 2591)`, divided by `10000`. -/
def InR (x z : ℝ) : Prop :=
  ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧ 10000 * x = 7768 * a + 7883 * b + 8035 * c ∧ 10000 * z = 2768 * a + 2883 * b + 2591 * c

/-! ### The arc beyond `z / x` -/

/-- The force `(a, b)` in the screen of the view `(1, 0, -t)`, where the vertex with the coefficients `(c₀, c₁, c₂)` is at `(t c₀ + c₂, c₁)`. -/
noncomputable def scr (t a b : ℝ) : Fin 3 → ℝ := ![t * a, b, a]

/-- The bounds used on the arc. -/
structure ArcBox (x z t : ℝ) : Prop where
  x0 : 77 / 100 < x
  x1 : x < 81 / 100
  z0 : 1 / 4 < z
  z1 : z < 29 / 100
  h : 1 / 2 < x - z
  s : 21 / 20 < x + z
  t0 : 0 < t * x - z
  t1 : t < 1

section arc
variable {t : ℝ}

/-- Forces at `p 2`, at the vertex opposite to `p 0`, and at the one opposite to `p 1`: `(P, -Q)`, `(3P, F)`, `(M, N)`. -/
noncomputable def arcP (x z t : ℝ) : ℝ := x * (1 - t) * z
noncomputable def arcQ (x z t : ℝ) : ℝ := x * (1 - t) * (x * (1 + t) - 1 + z * (t * x - z) / 100)
noncomputable def arcF (x z t : ℝ) : ℝ := x * (1 - t) * z * (3 * t + 1 / 100)
noncomputable def arcM (x z t : ℝ) : ℝ := z * (t + 3 * (t * x - z))
noncomputable def arcN (x z t : ℝ) : ℝ := z * (t * x - z) * (3 * t + 1 / 100) - t * (x * (1 + t) - 1 + z * (t * x - z) / 100)
/-- A part of their torque about the apex. -/
noncomputable def arcT (x z t : ℝ) : ℝ := -arcQ x z t + ((x + t * z) * arcF x z t - x * (3 * arcP x z t)) + (x * (1 + t) * arcN x z t - z * arcM x z t)

theorem ArcBox.pos (h : ArcBox x z t) : 0 < t ∧ 0 < 1 - t ∧ 0 < x * (1 + t) - 1 := by
  obtain ⟨x0, x1, z0, z1, h, s, t0, t1⟩ := h
  exact ⟨by nlinarith, by linarith only [t1], by linarith only [x0, z0, t0]⟩

theorem ArcBox.P (h : ArcBox x z t) : 0 < arcP x z t := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  exact mul_pos (mul_pos (by linarith [h.x0]) p2) (by linarith [h.z0])

theorem ArcBox.Q (h : ArcBox x z t) : 0 < arcQ x z t := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  have := mul_pos (by linarith [h.z0] : 0 < z) h.t0
  exact mul_pos (mul_pos (by linarith [h.x0]) p2) (by linarith)

theorem ArcBox.Q1 (h : ArcBox x z t) : arcQ x z t < 2 := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  have a1 : x * (1 - t) < 1 := by linarith only [p1, p2, p3, h.x1]
  have a0 : 0 < x * (1 - t) := mul_pos (by linarith [h.x0]) p2
  have b1 : z * (t * x - z) < 1 := by nlinarith only [p3, a0, h.x1, h.z0, h.z1]
  have b2 : x * (1 + t) - 1 < 1 := by linarith only [p1, p2, a0, h.x1]
  have b0 := mul_pos (by linarith [h.z0] : 0 < z) h.t0
  unfold arcQ; nlinarith only [p1, p2, p3, a1, b1, b2, b0]

theorem ArcBox.F (h : ArcBox x z t) : 0 < arcF x z t := mul_pos h.P (by linarith [h.pos.1])

theorem ArcBox.M (h : ArcBox x z t) : 0 < arcM x z t := mul_pos (by linarith [h.z0]) (by linarith [h.pos.1, h.t0])

theorem ArcBox.N (h : ArcBox x z t) : -2 < arcN x z t := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  have b1 : z * (t * x - z) < 1 := by nlinarith [h.x0, h.x1, h.z0, h.z1, h.t0, h.t1]
  have b2 : x * (1 + t) - 1 < 1 := by nlinarith only [p1, p2, h.x1]
  have b0 := mul_pos (by linarith [h.z0] : 0 < z) h.t0
  have b3 := mul_pos b0 (by linarith : 0 < 3 * t + 1 / 100)
  unfold arcN; nlinarith [h.t1]

theorem ArcBox.MN (h : ArcBox x z t) : arcN x z t < t * arcM x z t := by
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

theorem ArcBox.MN2 (h : ArcBox x z t) : 0 < arcM x z t * (x * (1 + t) - 1) + arcN x z t * z := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  have z0 : 0 < z := by linarith [h.z0]
  have e : arcM x z t * (x * (1 + t) - 1) + arcN x z t * z = 3 * (z * (t * x - z) * (x * (1 + t) - 1)) + z * z * (t * x - z) * (3 * t + (1 - t) / 100) := by
    unfold arcM arcN; ring
  have := mul_pos (mul_pos z0 h.t0) p3
  have := mul_pos (mul_pos (mul_pos z0 z0) h.t0) (by linarith only [p1, p2] : 0 < 3 * t + (1 - t) / 100)
  linarith

theorem arcT_eq {m : ℝ} (hm : m = t * x - z) : arcT x z t = -(x * (x + z - 1) * (1 + t ^ 2) + t * z ^ 2 + 3 * z * x ^ 2 * (1 - t) ^ 2 -
    3 * z ^ 2 * x * ((1 - t) * t ^ 2)) - m * (x * (1 + t ^ 2) - 3 * z * x * t * (1 + t) + 3 * z ^ 2) + z * (1 - t) * (x * (x + t * z) + x * m * t) / 100 := by
  unfold arcT arcQ arcF arcP arcM arcN; rw [hm]; ring

theorem cube_bd (h0 : 0 < t) : (1 - t) * t ^ 2 ≤ 4 / 27 := by
  have := mul_nonneg (by linarith : 0 ≤ t + 1 / 3) (sq_nonneg (t - 2 / 3))
  linarith only [this]

theorem ArcBox.c2 (h : ArcBox x z t) : 0 < x * (1 + t ^ 2) - 3 * z * x * t * (1 + t) + 3 * z ^ 2 := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  have a : 3 * z * (t * (1 + t)) ≤ 87 / 100 * (t * (1 + t)) := mul_le_mul_of_nonneg_right (by linarith [h.z1]) (by positivity)
  have b : 0 < 1 + t ^ 2 - 3 * z * (t * (1 + t)) := by linarith only [p1, p2, a, sq_nonneg t]
  have := mul_pos (by linarith only [p1, p2, h.x0] : 0 < x) b
  linarith only [this, sq_nonneg z]

theorem ArcBox.small (h : ArcBox x z t) : z * (1 - t) * (x * (x + t * z) + x * (t * x - z) * t) ≤ 1 := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  obtain ⟨x0, x1, z0, z1, h, s, t0, t1⟩ := h
  have zp : 0 < z := by linarith
  have xp : 0 < x := by linarith only [p1, p2, x0]
  have a1 : z * (1 - t) ≤ 1 / 3 * 1 := mul_le_mul (by linarith only [x1, h]) (by linarith only [p1]) p2.le (by norm_num)
  have a2 : t * z ≤ 1 * z := mul_le_mul_of_nonneg_right t1.le zp.le
  have a3 : x * (x + t * z) ≤ 1 * (11 / 10) := mul_le_mul (by linarith only [x1]) (by linarith only [x1, z1, a2]) (by positivity)
    (by norm_num)
  have a4 : t * x ≤ 1 * x := mul_le_mul_of_nonneg_right t1.le xp.le
  have a5 : x * (t * x - z) ≤ 1 * 1 := mul_le_mul (by linarith only [x1]) (by linarith only [x1, z0, h, a4]) t0.le (by norm_num)
  have a6 : x * (t * x - z) * t ≤ 1 * 1 := mul_le_mul (by linarith only [a5]) t1.le p1.le (by norm_num)
  have a7 := mul_pos (mul_pos xp t0) p1
  have a8 : 0 ≤ x * (x + t * z) := by positivity
  calc _ ≤ 1 / 3 * 1 * (3 : ℝ) := mul_le_mul a1 (by linarith only [a3, a6]) (by linarith only [a7, a8]) (by norm_num)
    _ = 1 := by norm_num

theorem ArcBox.T (h : ArcBox x z t) : arcT x z t < 0 := by
  have c2 := mul_pos h.t0 h.c2
  have c9 := h.small
  obtain ⟨p1, p2, p3⟩ := h.pos
  have c1 := cube_bd p1
  obtain ⟨x0, x1, z0, z1, h, s, t0, t1⟩ := h
  have zp : 0 < z := by linarith
  have xp : 0 < x := by linarith only [p1, p2, x0]
  have c3 : 77 / 100 * (1 / 20) < x * (x + z - 1) := mul_lt_mul'' x0 (by linarith only [s]) (by norm_num) (by norm_num)
  have z2 : z ^ 2 < 841 / 10000 := by nlinarith only [z0, z1]
  have z3 : 1 / 16 < z ^ 2 := by nlinarith only [z0]
  have c4 : z ^ 2 * x < 841 / 10000 * (81 / 100) := mul_lt_mul'' z2 x1 (by positivity) xp.le
  have c5 : z ^ 2 * x * ((1 - t) * t ^ 2) ≤ 841 / 10000 * (81 / 100) * (4 / 27) := mul_le_mul c4.le c1 (by positivity) (by norm_num)
  have c6 : 0 ≤ x * (x + z - 1) * t ^ 2 := mul_nonneg (by linarith only [c3]) (sq_nonneg t)
  have c7 : 3 / 10 < t := by nlinarith only [p1, x1, z0, h, t0]
  have c8 : 3 / 10 * (1 / 16) < t * z ^ 2 := mul_lt_mul'' c7 z3 (by norm_num) (by norm_num)
  have d1 : 0 ≤ 3 * z * x ^ 2 * (1 - t) ^ 2 := by positivity
  rw [arcT_eq rfl]; linarith only [c2, c9, c3, c5, c6, c8, d1]

/-- The lower bound for `ArcBox.A`, as a polynomial in `t`. -/
theorem ArcBox.low (h : ArcBox x z t) : 0 < (2 * (z * x) + 3 * z * (x - z) - x * (x + z - 1) - 3 * z * x ^ 2 + 3 * z ^ 3) +
    (z - z * x - z ^ 2 + 6 * z * x ^ 2 - 6 * z ^ 2 * x - x ^ 2) * t + (-(x * (x + z - 1)) + z * x - 3 * z ^ 2 * x) * t ^ 2 + (-x ^ 2 + 3 * z * x ^ 2) * t ^ 3 := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  obtain ⟨x0, x1, z0, z1, h, s, t0, t1⟩ := h
  have zp : 0 < z := by linarith only [p1, p2, z0]
  have xp : 0 < x := by linarith only [p1, p2, x0]
  have x2 : x ^ 2 < 6561 / 10000 := by nlinarith only [p1, p3, x1]
  have z2 : z ^ 2 < 841 / 10000 := by nlinarith only [z0, z1]
  have zx : 77 / 100 * (1 / 4) < x * z := mul_lt_mul'' x0 z0 (by norm_num) (by norm_num)
  have zh : 1 / 4 * (1 / 2) < z * (x - z) := mul_lt_mul'' z0 h (by norm_num) (by norm_num)
  have k0 : 3 / 10 < 2 * (z * x) + 3 * z * (x - z) - x * (x + z - 1) - 3 * z * x ^ 2 + 3 * z ^ 3 := by
    have a1 : z * x ^ 2 ≤ z * (6561 / 10000) := mul_le_mul_of_nonneg_left x2.le zp.le
    have a2 : z * (1 / 16) ≤ z * z ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith only [z0]) zp.le
    nlinarith [mul_pos (sub_pos.2 x0) (sub_pos.2 z0), mul_pos (sub_pos.2 x1) (sub_pos.2 z0), mul_pos (sub_pos.2 x0) (sub_pos.2 z1), mul_pos (sub_pos.2 x1) (sub_pos.2 z1)]
  have k1 : -(7 / 100) < z - z * x - z ^ 2 + 6 * z * x ^ 2 - 6 * z ^ 2 * x - x ^ 2 := by
    have : z * x * (1 / 2) < z * x * (x - z) := mul_lt_mul_of_pos_left h (by positivity)
    linarith [mul_pos (sub_pos.2 z0) (by linarith : 0 < 3 / 4 + 2 * x - z), mul_pos (sub_pos.2 x1) (by linarith : 0 < x + 31 / 100)]
  have k2 : -(6 / 100) < -(x * (x + z - 1)) + z * x - 3 * z ^ 2 * x := by
    have : x * (-(7 / 100)) < x * (1 - x - 3 * z ^ 2) := mul_lt_mul_of_pos_left (by nlinarith) xp
    linarith [show x * (1 - x - 3 * z ^ 2) = -(x * (x + z - 1)) + z * x - 3 * z ^ 2 * x by ring]
  have k3 : -(17 / 100) < -x ^ 2 + 3 * z * x ^ 2 := by nlinarith [mul_pos (mul_pos xp xp) (sub_pos.2 z0)]
  have t2 : t ^ 2 ≤ 1 := pow_le_one₀ p1.le t1.le
  have t3 : t ^ 3 ≤ 1 := pow_le_one₀ p1.le t1.le
  have l : ∀ c a b : ℝ, -c < a → 0 ≤ c → 0 < b → b ≤ 1 → -c ≤ a * b := fun c a b h1 h2 h3 h4 => by
    have := mul_pos (by linarith : 0 < a + c) h3
    have := mul_le_mul_of_nonneg_left h4 h2
    linarith
  linarith [l _ _ _ k1 (by norm_num) p1 t1.le, l _ _ _ k2 (by norm_num) (pow_pos p1 2) t2, l _ _ _ k3 (by norm_num) (pow_pos p1 3) t3]

theorem ArcBox.A (h : ArcBox x z t) : 0 < 4 * arcP x z t + arcM x z t + arcT x z t := by
  have hl := h.low
  obtain ⟨p1, p2, p3⟩ := h.pos
  obtain ⟨x0, x1, z0, z1, h, s, t0, t1⟩ := h
  have zp : 0 < z := by linarith only [p1, p2, z0]
  have xp : 0 < x := by linarith only [p1, p2, x0]
  have e : 4 * arcP x z t + arcM x z t + arcT x z t = ((2 * (z * x) + 3 * z * (x - z) - x * (x + z - 1) - 3 * z * x ^ 2 + 3 * z ^ 3) +
      (z - z * x - z ^ 2 + 6 * z * x ^ 2 - 6 * z ^ 2 * x - x ^ 2) * t + (-(x * (x + z - 1)) + z * x - 3 * z ^ 2 * x) * t ^ 2 + (-x ^ 2 + 3 * z * x ^ 2) * t ^ 3) +
      3 * z ^ 2 * x * ((1 - t) * t ^ 2) + z * (1 - t) * (x * (x + t * z) + x * (t * x - z) * t) / 100 := by
    rw [arcT_eq rfl]; unfold arcP arcM; ring
  have d1 : 0 ≤ z * (1 - t) * (x * (x + t * z) + x * (t * x - z) * t) := by positivity
  have d2 : 0 ≤ 3 * z ^ 2 * x * ((1 - t) * t ^ 2) := by positivity
  rw [e]; linarith only [hl, d1, d2]

/-- The first coordinate of the force at `p 1`. A step `1` of the first coordinate has the length `√(1 + t²)` in the screen. -/
noncomputable def arcD (x z t : ℝ) : ℝ := (arcT x z t - t ^ 2 * (3 * x * arcP x z t + z * arcM x z t)) / (1 + t ^ 2)

theorem ArcBox.D (h : ArcBox x z t) : arcD x z t < 0 := by
  have := mul_pos (by linarith only [h.x0] : 0 < 3 * x) h.P
  have := mul_pos (by linarith only [h.z0] : 0 < z) h.M
  have := mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ 3 * x * arcP x z t + z * arcM x z t)
  exact div_neg_of_neg_of_pos (by linarith [h.T]) (by positivity)

theorem ArcBox.A' (h : ArcBox x z t) : 0 < 4 * arcP x z t + arcM x z t + arcD x z t := by
  have hP := h.P
  have hM := h.M
  have a1 := mul_pos (by linarith [h.x1] : 0 < 4 - 3 * x) hP
  have a2 := mul_pos (by linarith only [h.z1] : 0 < 1 - z) hM
  have a3 := mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ (4 - 3 * x) * arcP x z t + (1 - z) * arcM x z t)
  have e : 4 * arcP x z t + arcM x z t + arcD x z t = (4 * arcP x z t + arcM x z t + arcT x z t + t ^ 2 * ((4 - 3 * x) * arcP x z t + (1 - z) * arcM x z t)) / (1 + t ^ 2) := by
    unfold arcD; field_simp; ring
  rw [e]
  exact div_pos (by linarith only [a3, h.A]) (by positivity)

/-- The five forces, at the vertices `p 1`, `p 2`, the ones opposite to `p 0` and `p 1`, and the apex. -/
noncomputable def arcForce (x z t : ℝ) : Fin 7 → Fin 3 → ℝ :=
  ![0, scr t (arcD x z t) 10, scr t (arcP x z t) (-arcQ x z t), scr t (3 * arcP x z t) (arcF x z t), scr t (arcM x z t) (arcN x z t), 0,
    scr t (-(4 * arcP x z t + arcM x z t + arcD x z t)) (-(10 - arcQ x z t + arcF x z t + arcN x z t))]

theorem dt_scr (t a b : ℝ) (c : Fin 3 → ℝ) : dt (scr t a b) c = a * (t * c 0 + c 2) + b * c 1 := by simp [dt, scr]; ring

theorem arc_sum : ∑ i ∈ ({1, 2, 3, 4, 6} : Finset (Fin 7)), arcForce x z t i = 0 := by
  ext l; fin_cases l <;> simp [arcForce, scr] <;> ring

theorem arc_torque : ∑ i ∈ ({1, 2, 3, 4, 6} : Finset (Fin 7)), cr (vt x z i) (cog 0 (arcForce x z t i)) = 0 := by
  have h0 : 1 + t ^ 2 ≠ 0 := by positivity
  have h1 : arcD x z t * (1 + t ^ 2) = arcT x z t - t ^ 2 * (3 * x * arcP x z t + z * arcM x z t) := div_mul_cancel₀ _ h0
  unfold arcT at h1
  have h2 : t * arcP x z t + 3 * (t * x - z) * arcP x z t = x * (1 - t) * arcM x z t := by unfold arcP arcM; ring
  have h3 : t * arcQ x z t - (t * x - z) * arcF x z t + x * (1 - t) * arcN x z t = 0 := by unfold arcQ arcF arcN; ring
  ext l; fin_cases l <;> simp [arcForce, scr, cr, cog, vt]
  · refine mul_left_cancel₀ h0 ?_
    linear_combination h1 + t * h3
  · linear_combination h2
  · refine mul_left_cancel₀ h0 ?_
    linear_combination h3 - t * h1

theorem arc_strict1 (h : ArcBox x z t) : ∀ j, j ≠ 1 → dt (arcForce x z t 1) (vt x z j) < dt (arcForce x z t 1) (vt x z 1) := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  have hT := neg_pos.2 h.D
  obtain ⟨x0, x1, z0, z1, h, s, t0, t1⟩ := h
  have zp : 0 < z := by linarith only [p1, p2, z0]
  have q1 := mul_pos hT p1
  have q2 := mul_pos hT (by nlinarith only [p1, p2, x0, z0] : 0 < t * z + x)
  have q3 := mul_pos hT (by linarith only [p1, p2, p3] : 0 < t * x + x)
  have q4 := mul_pos hT (by linarith only [p1, p2, p3, x1, z0] : 0 < t * x + z)
  intro j hj
  fin_cases j <;> first | exact absurd rfl hj | (simp [arcForce, dt_scr, vt]; done) | (simp [arcForce, dt_scr, vt]; nlinarith)

theorem arc_strict2 (h : ArcBox x z t) : ∀ j, j ≠ 2 → dt (arcForce x z t 2) (vt x z j) < dt (arcForce x z t 2) (vt x z 2) := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  have hP := h.P
  have hQ := h.Q
  obtain ⟨x0, x1, z0, z1, h, s, t0, t1⟩ := h
  have zp : 0 < z := by linarith only [p1, p2, z0]
  have xp : 0 < x := by linarith only [p1, p2, x0]
  have k0 : 0 < x * (1 - t) := mul_pos xp p2
  have q1 := mul_pos hP p2
  have q2 : 0 < arcQ x z t * z - arcP x z t * (x * (1 + t) - 1) := by
    have : arcQ x z t * z - arcP x z t * (x * (1 + t) - 1) = x * (1 - t) * (z * z * (t * x - z) / 100) := by unfold arcQ arcP; ring
    rw [this]; exact mul_pos k0 (by have := mul_pos (mul_pos zp zp) t0; linarith only [this])
  have q3 : 0 < arcQ x z t * x - arcP x z t * (x * (1 + t) - 1) := by linarith only [q2, mul_pos hQ (by linarith only [h] : 0 < x - z)]
  have q4 : arcP x z t * (t * z + x) < arcP x z t * (x * (1 + t)) := mul_lt_mul_of_pos_left (by nlinarith only [p1, x0, z1]) hP
  have q5 : arcP x z t * (t * x + z) < arcP x z t * (x * (1 + t)) := mul_lt_mul_of_pos_left (by linarith only [h]) hP
  intro j hj
  fin_cases j <;> first | exact absurd rfl hj | (simp [arcForce, dt_scr, vt]; linarith only [q1, hP, hQ, q3, q4, q2, q5])

theorem arc_strict3 (h : ArcBox x z t) : ∀ j, j ≠ 3 → dt (arcForce x z t 3) (vt x z j) < dt (arcForce x z t 3) (vt x z 3) := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  have hP := h.P
  obtain ⟨x0, x1, z0, z1, h, s, t0, t1⟩ := h
  have zp : 0 < z := by linarith only [p1, p2, z0]
  have xp : 0 < x := by linarith only [p1, p2, x0]
  have e : arcF x z t = arcP x z t * (3 * t + 1 / 100) := rfl
  have tz := mul_pos p1 zp
  have tx := mul_pos p1 xp
  have c : ∀ X Y : ℝ, 0 < 3 * (t * z + x - X) + (3 * t + 1 / 100) * (x - Y) → 3 * arcP x z t * X + arcF x z t * Y < 3 * arcP x z t * (t * z + x) + arcF x z t * x := by
    intro X Y hXY
    have := mul_pos hP hXY
    rw [e]; linarith only [this]
  intro j hj
  fin_cases j <;> first | exact absurd rfl hj | (rw [show arcForce x z t 3 = scr t (3 * arcP x z t) (arcF x z t) from rfl, dt_scr, dt_scr]; refine c _ _ ?_; simp [vt]; nlinarith [mul_pos p2 (by linarith : 0 < x - z)])

theorem arc_strict4 (h : ArcBox x z t) : ∀ j, j ≠ 4 → dt (arcForce x z t 4) (vt x z j) < dt (arcForce x z t 4) (vt x z 4) := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  have hM := h.M
  have hN := h.MN
  have hN2 := h.MN2
  obtain ⟨x0, x1, z0, z1, h, s, t0, t1⟩ := h
  have zp : 0 < z := by linarith only [p1, p2, z0]
  have xp : 0 < x := by linarith only [p1, p2, x0]
  have q0 := mul_pos (sub_pos.2 hN) (by linarith only [h] : 0 < x - z)
  have q1 := mul_pos (sub_pos.2 hN) (by linarith only [x1, h] : 0 < 1 - z)
  have q2 := mul_pos hM p2
  have q3 := mul_pos q2 (by linarith only [h] : 0 < x - z)
  have q4 := mul_pos hM (by nlinarith only [p1, p2, p3, z0] : 0 < x * (1 + t) - t * (1 - z))
  intro j hj
  fin_cases j <;> first | exact absurd rfl hj | (simp [arcForce, dt_scr, vt]; linarith only [hN2, q2, hN, q0, q3, hM])

theorem arc_strict6 (h : ArcBox x z t) : ∀ j, j ≠ 6 → dt (arcForce x z t 6) (vt x z j) < dt (arcForce x z t 6) (vt x z 6) := by
  obtain ⟨p1, p2, p3⟩ := h.pos
  have hA := h.A'
  have hB : 0 < 10 - arcQ x z t + arcF x z t + arcN x z t := by linarith only [p1, p2, h.Q1, h.N, h.F]
  obtain ⟨x0, x1, z0, z1, h, s, t0, t1⟩ := h
  have zp : 0 < z := by linarith only [p1, p2, z0]
  have xp : 0 < x := by linarith only [p1, p2, x0]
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
theorem arc_loaded (h : ArcBox x z t) : Loaded x z 0 ![1, 0, -t] := by
  refine ⟨{1, 2, 3, 4, 6}, arcForce x z t, fun i _ => ?_, fun i hi => ?_, arc_sum, arc_torque, 1, by simp, 2, by simp, 3, by simp, 6, by simp, ?_⟩
  · fin_cases i <;> simp [arcForce, scr, dt] <;> ring
  · simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    exacts [arc_strict1 h, arc_strict2 h, arc_strict3 h, arc_strict4 h, arc_strict6 h]
  · simp [dt, cr, vt]; linarith [h.z0]

end arc

/-! ### The other views -/

/-- The triangle `InR` as a tetrahedron with a double corner. -/
def wall1 : Simplex := ⟨10000, ⟨7768, 7883, 8035, 8035⟩, ⟨2768, 2883, 2591, 2591⟩, ⟨0, 0, 0, 0⟩⟩

/-- The matrices of the third corner are used at the double corner too. -/
def wallCell (C : Cell) (F : List (Bool × Bool × Bool)) : Cell :=
  { C with tets := C.tets.flatMap (fun t => if t.k = 3 then [] else if t.k = 2 then [t, { t with k := 3 }] else [t]), faces := F }

/-- The triangle `A, P, B` without the side `A B`. -/
def wallAPB : Cell := wallCell wideAPB [(false, true, false), (true, true, false), (false, true, true), (true, true, true)]
/-- The triangle `P, N, B` without the side `N B`. -/
def wallPNB : Cell := wallCell widePNB [(true, true, false), (true, true, true)]
/-- The triangle `B, N, C`. -/
def wallBNC : Cell := wallCell wideBNC wideBNC.faces
/-- The triangle `H, Z, W`. -/
def wallHZW : Cell := wallCell wideHZW wideHZW.faces

theorem wallABC_ok : (wideABC).ok wall1 = true := by decide +kernel
theorem wallACZ_ok : (wideACZ).ok wall1 = true := by decide +kernel
theorem wallAHZ_ok : (wideAHZ).ok wall1 = true := by decide +kernel
theorem wallAPB_ok : wallAPB.ok wall1 = true := by decide +kernel
theorem wallBNC_ok : wallBNC.ok wall1 = true := by decide +kernel
theorem wallH_ok : (wideH).ok wall1 = true := by decide +kernel
theorem wallHWU_ok : (wideHWU).ok wall1 = true := by decide +kernel
theorem wallHZW_ok : wallHZW.ok wall1 = true := by decide +kernel
theorem wallMKZ_ok : (wideMKZ).ok wall1 = true := by decide +kernel
theorem wallMZC_ok : (wideMZC).ok wall1 = true := by decide +kernel
theorem wallC_ok : (wideC).ok wall1 = true := by decide +kernel
theorem wallNMC_ok : (wideNMC).ok wall1 = true := by decide +kernel
theorem wallNRM_ok : (wideNRM).ok wall1 = true := by decide +kernel
theorem wallOHU_ok : (wideOHU).ok wall1 = true := by decide +kernel
theorem wallPNB_ok : wallPNB.ok wall1 = true := by decide +kernel
theorem wallQ_ok : (wideQ).ok wall1 = true := by decide +kernel
theorem wallPQN_ok : (widePQN).ok wall1 = true := by decide +kernel
theorem wallPQN2_ok : (widePQN2).ok wall1 = true := by decide +kernel
theorem wallWKU_ok : (wideWKU).ok wall1 = true := by decide +kernel

theorem InR.good (h : InR x z) : wall1.Good x z 0 := by
  obtain ⟨a, b, c, ha, hb, hc, hs, hx, hz⟩ := h
  refine ⟨⟨a, b, c / 2, c / 2, ?_, ha, hb, half_pos hc, half_pos hc, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> (try simp only [wall1]) <;>
    (try push_cast) <;> linarith

theorem InR.tight (h : InR x z) : 14 * z < 9 * (2 * x - 1) := by
  obtain ⟨a, b, c, ha, hb, hc, hs, hx, hz⟩ := h
  linarith

theorem InR.box (h : InR x z) {t : ℝ} (h0 : z / x < t) (h1 : t < 1) : ArcBox x z t := by
  obtain ⟨a, b, c, ha, hb, hc, hs, hx, hz⟩ := h
  have : z < t * x := (div_lt_iff₀ (by linarith)).1 h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h1⟩ <;> linarith

/-- The three sides of the triangle. -/
theorem inR_iff : InR x z ↔ 206590000 * x + 107540000 * z < 193858679 ∧ 24927489 < 20871250 * x + 31483750 * z ∧ 1 / 2 < x - z := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hs, hx, hz⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(193858679 - 206590000 * x - 107540000 * z) / 3612495, 2 * (20871250 * x + 31483750 * z - 24927489) / 1204165, 1250 * (2 * x - 2 * z - 1) / 111, ?_, ?_, ?_,
      ?_, ?_, ?_⟩ <;> linarith

/-- The views `p 0 - t (p 2)`, `0 ≤ t ≤ 1`. -/
def OnArc (u : Fin 3 → ℝ) : Prop := ∃ k t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u = k • ![1, 0, -t]

theorem onArc_of {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (h : c ≤ a) : OnArc ![a, 0, -c] := by
  refine ⟨a, c / a, div_nonneg hc ha.le, (div_le_one ha).2 h, ?_⟩
  ext i; fin_cases i <;> simp; field_simp

/-- **Every view has forces, or it lies on the arc.** -/
theorem systemsR (h : InR x z) : SystemsAt (fun u => OnArc u ∨ Loaded x z 0 u) x z := by
  have hW := h.tight
  replace h := h.good
  obtain ⟨x0, x1, z0, z1, -, -⟩ := h.2.1
  have arcB : On1 (fun u => OnArc u ∨ Loaded x z 0 u) ![x + z, 0, x - 1] := by
    intro l hl
    have := onArc_of (a := l * (x + z)) (c := l * (1 - x)) (by nlinarith only [x0, z0, hl]) (by nlinarith only [x1, hl])
      (by nlinarith only [x0, z0, hl])
    refine Or.inl ?_
    convert this using 1; ext i; fin_cases i <;> simp; ring
  have arcAB : On2 (fun u => OnArc u ∨ Loaded x z 0 u) ![1, 0, 0] ![x + z, 0, x - 1] := by
    intro l m hl hm
    have := onArc_of (a := l + m * (x + z)) (c := m * (1 - x)) (by nlinarith only [x0, z0, hl, hm]) (by nlinarith only [x1, hm])
      (by nlinarith only [x0, z0, hl, hm])
    refine Or.inl ?_
    convert this using 1; ext i; fin_cases i <;> simp; ring
  have arcNB : On2 (fun u => OnArc u ∨ Loaded x z 0 u) ![1, 0, -1] ![x + z, 0, x - 1] := by
    intro l m hl hm
    have := onArc_of (a := l + m * (x + z)) (c := l + m * (1 - x)) (by nlinarith only [x0, z0, hl, hm]) (by nlinarith only [x1, hl, hm])
      (by nlinarith only [x0, z0, hm])
    refine Or.inl ?_
    convert this using 1; ext i; fin_cases i <;> simp; ring
  rw [atB x z] at arcB
  rw [atA x z, atB x z] at arcAB
  rw [atN x z, atB x z] at arcNB
  obtain ⟨ZU, HZU, ZWU⟩ := flip_diagonal (G := fun u => OnArc u ∨ Loaded x z 0 u)
    (by linarith only [z0]) h.2.2 hW (atH x z).symm (atZ x z).symm (atW x z).symm (atU x z).symm
    (On1.mono (fun _ => Or.inr) (on0c (C := wideH) wallH_ok (by decide) h)) (On1.mono (fun _ => Or.inr) (on2c (C := wideAHZ) wallAHZ_ok (by decide) h)) (On1.mono (fun _ => Or.inr) (on0c (C := wideWKU) wallWKU_ok (by decide) h)) (On1.mono (fun _ => Or.inr) (on2c (C := wideHWU) wallHWU_ok (by decide) h))
    (On2.mono (fun _ => Or.inr) (on12 (C := wideAHZ) wallAHZ_ok (by decide) h)) (On2.mono (fun _ => Or.inr) (on12 (C := wallHZW) wallHZW_ok (by decide) h)) (On2.mono (fun _ => Or.inr) (on02 (C := wallHZW) wallHZW_ok (by decide) h))
    (On3.mono (fun _ => Or.inr) (on3 (C := wallHZW) wallHZW_ok (by decide) h)) (On2.mono (fun _ => Or.inr) (on12 (C := wideHWU) wallHWU_ok (by decide) h)) (On2.mono (fun _ => Or.inr) (on02 (C := wideHWU) wallHWU_ok (by decide) h)) (On3.mono (fun _ => Or.inr) (on3 (C := wideHWU) wallHWU_ok (by decide) h))
  rw [SystemsAt, atO x z, atA x z, atK x z, atN x z, atQ x z, atR x z, atW x z, atZ x z, atH x z, atU x z, atC x z, atB x z, atM x z, atP x z]
  exact {
    ABC := ⟨(On2.mono (fun _ => Or.inr) (on02 (C := wideABC) wallABC_ok (by decide) h)), (On2.mono (fun _ => Or.inr) (on12 (C := wideABC) wallABC_ok (by decide) h)), (On3.mono (fun _ => Or.inr) (on3 (C := wideABC) wallABC_ok (by decide) h))⟩
    ACZ := ⟨(On2.mono (fun _ => Or.inr) (on12 (C := wideACZ) wallACZ_ok (by decide) h)), (On3.mono (fun _ => Or.inr) (on3 (C := wideACZ) wallACZ_ok (by decide) h))⟩
    AHZ := ⟨(On1.mono (fun _ => Or.inr) (on0c (C := wideH) wallH_ok (by decide) h)), (On1.mono (fun _ => Or.inr) (on2c (C := wideAHZ) wallAHZ_ok (by decide) h)), (On2.mono (fun _ => Or.inr) (on01 (C := wideAHZ) wallAHZ_ok (by decide) h)), (On2.mono (fun _ => Or.inr) (on02 (C := wideAHZ) wallAHZ_ok (by decide) h)), (On2.mono (fun _ => Or.inr) (on12 (C := wideAHZ) wallAHZ_ok (by decide) h)), (On3.mono (fun _ => Or.inr) (on3 (C := wideAHZ) wallAHZ_ok (by decide) h))⟩
    APB := ⟨(On1.mono (fun _ => Or.inr) (on1c (C := wallAPB) wallAPB_ok (by decide) h)), arcB, (On2.mono (fun _ => Or.inr) (on01 (C := wallAPB) wallAPB_ok (by decide) h)), arcAB, (On2.mono (fun _ => Or.inr) (on12 (C := wallAPB) wallAPB_ok (by decide) h)), (On3.mono (fun _ => Or.inr) (on3 (C := wallAPB) wallAPB_ok (by decide) h))⟩
    BNC := (On3.mono (fun _ => Or.inr) (on3 (C := wallBNC) wallBNC_ok (by decide) h))
    HZU := ⟨(On1.mono (fun _ => Or.inr) (on2c (C := wideHWU) wallHWU_ok (by decide) h)), (On2.mono (fun _ => Or.inr) (on02 (C := wideHWU) wallHWU_ok (by decide) h)), ZU, HZU⟩
    MKZ := ⟨(On2.mono (fun _ => Or.inr) (on01 (C := wideMKZ) wallMKZ_ok (by decide) h)), (On2.mono (fun _ => Or.inr) (on02 (C := wideMKZ) wallMKZ_ok (by decide) h)), (On3.mono (fun _ => Or.inr) (on3 (C := wideMKZ) wallMKZ_ok (by decide) h))⟩
    MZC := (On3.mono (fun _ => Or.inr) (on3 (C := wideMZC) wallMZC_ok (by decide) h))
    NMC := ⟨(On1.mono (fun _ => Or.inr) (on1c (C := wideNMC) wallNMC_ok (by decide) h)), (On1.mono (fun _ => Or.inr) (on0c (C := wideC) wallC_ok (by decide) h)), (On2.mono (fun _ => Or.inr) (on01 (C := wideNMC) wallNMC_ok (by decide) h)), (On2.mono (fun _ => Or.inr) (on02 (C := wideNMC) wallNMC_ok (by decide) h)), (On2.mono (fun _ => Or.inr) (on12 (C := wideNMC) wallNMC_ok (by decide) h)), (On3.mono (fun _ => Or.inr) (on3 (C := wideNMC) wallNMC_ok (by decide) h))⟩
    NRM := ⟨(On1.mono (fun _ => Or.inr) (on1c (C := wideNRM) wallNRM_ok (by decide) h)), (On2.mono (fun _ => Or.inr) (on01 (C := wideNRM) wallNRM_ok (by decide) h)), (On2.mono (fun _ => Or.inr) (on12 (C := wideNRM) wallNRM_ok (by decide) h)), (On3.mono (fun _ => Or.inr) (on3 (C := wideNRM) wallNRM_ok (by decide) h))⟩
    OHU := ⟨(On1.mono (fun _ => Or.inr) (on0c (C := wideOHU) wallOHU_ok (by decide) h)), (On2.mono (fun _ => Or.inr) (on01 (C := wideOHU) wallOHU_ok (by decide) h)), (On2.mono (fun _ => Or.inr) (on02 (C := wideOHU) wallOHU_ok (by decide) h)), (On3.mono (fun _ => Or.inr) (on3 (C := wideOHU) wallOHU_ok (by decide) h))⟩
    PNB := ⟨(On2.mono (fun _ => Or.inr) (on01 (C := wallPNB) wallPNB_ok (by decide) h)), arcNB, (On3.mono (fun _ => Or.inr) (on3 (C := wallPNB) wallPNB_ok (by decide) h))⟩
    PQN := ⟨(On1.mono (fun _ => Or.inr) (on0c (C := wideQ) wallQ_ok (by decide) h)), (On2.mono (fun _ => Or.inr) (on01 (C := widePQN) wallPQN_ok (by decide) h)), (On3.mono (fun _ => Or.inr) (on3 (C := widePQN) wallPQN_ok (by decide) h))⟩
    QN := (On2.mono (fun _ => Or.inr) (on12 (C := widePQN2) wallPQN2_ok (by decide) h))
    WKU := ⟨(On1.mono (fun _ => Or.inr) (on0c (C := wideWKU) wallWKU_ok (by decide) h)), (On1.mono (fun _ => Or.inr) (on1c (C := wideWKU) wallWKU_ok (by decide) h)), (On2.mono (fun _ => Or.inr) (on01 (C := wideWKU) wallWKU_ok (by decide) h)), (On2.mono (fun _ => Or.inr) (on12 (C := wideWKU) wallWKU_ok (by decide) h)), (On3.mono (fun _ => Or.inr) (on3 (C := wideWKU) wallWKU_ok (by decide) h))⟩
    ZWU := ⟨(On2.mono (fun _ => Or.inr) (on12 (C := wallHZW) wallHZW_ok (by decide) h)), (On2.mono (fun _ => Or.inr) (on12 (C := wideHWU) wallHWU_ok (by decide) h)), ZWU⟩ }

/-- **Every view is rigid to first order, or the normal of a mirror, or on an arc `p j - t p i` with `0 ≤ t ≤ z / x`.** -/
theorem rigidAt_or_degenerate (hp : Sym 0 p) (h : InR x z) {u : ℝ³} (hu : u ≠ 0) : RigidAt (cap x z p) u ∨ Degenerate (z / x) p u := by
  have g0 : -(1 / 2) < (0 : ℝ) := by norm_num
  have g1 : (0 : ℝ) < 1 := one_pos
  obtain ⟨x0, x1, z0, z1, -, -⟩ := h.good.2.1
  have key : ∀ c : Fin 3 → ℝ, comb p c ≠ 0 → 0 ≤ c 0 + c 1 + c 2 → RigidAt (cap x z p) (comb p c) ∨ Degenerate (z / x) p (comb p c) := by
    intro c hc hsum
    obtain ⟨π, s1, s2⟩ := exists_sorted c
    have hq := hp.perm π
    have T := tri_of_systems (G := fun u => u = 0 ∨ OnArc u ∨ Loaded x z 0 u) (by linarith only [z0])
      (by linarith only [x1]) h.good.2.2 h.tight
      (Systems.mono (fun u hu => Or.inr hu) (systemsR h)) (Or.inl rfl)
      (fun l _ => Or.inr (Or.inl ⟨l, 0, le_rfl, zero_le_one, by simp⟩)) (fun l _ => Or.inr (Or.inl ⟨l, 1, zero_le_one, le_rfl, rfl⟩))
    have hs : c (π 0) + c (π 1) + c (π 2) = c 0 + c 1 + c 2 := by
      rw [← Fin.sum_univ_three fun i => c (π i), Equiv.sum_comp π c, Fin.sum_univ_three]
    have e : c ∘ π = ((c 0 + c 1 + c 2) / 3) • ![1, 1, 1] + ((c (π 0) - c (π 1)) / 3) • ![2, -1, -1] + ((c (π 1) - c (π 2)) / 3) • ![1, 1, -2] := by
      rw [← hs]; ext i; fin_cases i <;> simp <;> ring
    have T' := T _ _ _ (by linarith only [hsum] : 0 ≤ (c 0 + c 1 + c 2) / 3) (by linarith only [s1] : 0 ≤ (c (π 0) - c (π 1)) / 3)
      (by linarith only [s2] : 0 ≤ (c (π 1) - c (π 2)) / 3)
    rw [← e] at T'
    rw [← comb_perm p c π] at hc ⊢
    have h02 : π 2 ≠ π 0 := fun h4 => by simpa using π.injective h4
    rcases T' with h3 | ⟨k, t, t0, t1, h3⟩ | h3
    · exact absurd (by rw [h3]; simp [comb]) hc
    · have e2 : comb (p ∘ π) (c ∘ π) = k • (p (π 0) - t • p (π 2)) := by rw [h3, comb_smul, comb_eq]; simp [sub_eq_add_neg]
      rcases le_or_gt t (z / x) with h4 | h4
      · exact Or.inr ⟨π 2, π 0, h02, k, Or.inr ⟨t, t0, h4, e2⟩⟩
      · rcases t1.eq_or_lt with rfl | t1
        · exact Or.inr ⟨π 0, π 2, h02.symm, k, Or.inl (by rw [e2, one_smul])⟩
        · left
          have hne : comb (p ∘ π) ![1, 0, -t] ≠ 0 := fun h5 => hc (by rw [h3, comb_smul, h5, smul_zero])
          rw [h3, comb_smul]
          exact rigidAt_perm π (rigidAt_cap ((rigidAt_of_loaded hq g0 g1 hne (arc_loaded (h.box h4 t1))).smul k))
    · exact Or.inl (rigidAt_perm π (rigidAt_cap (rigidAt_of_loaded hq g0 g1 hc h3)))
  obtain ⟨c, rfl⟩ := exists_comb hp g0 g1 u
  rcases le_total 0 (c 0 + c 1 + c 2) with hs | hs
  · exact key c hu hs
  · have e : comb p c = (-1 : ℝ) • comb p ((-1 : ℝ) • c) := by rw [comb_smul, smul_smul]; simp
    rcases key ((-1 : ℝ) • c) (fun h3 => hu (by rw [e, h3, smul_zero]))
      (by simp only [Pi.smul_apply, smul_eq_mul]; linarith only [hs]) with h3 | ⟨i, j, hij, k, h3⟩
    · left; rw [e]; exact h3.smul _
    · right
      refine ⟨i, j, hij, -k, ?_⟩
      rcases h3 with h3 | ⟨t, t0, t1, h3⟩
      · left; rw [e, h3]; module
      · right; exact ⟨t, t0, t1, by rw [e, h3]; module⟩

/-- **Solids with right angles at the apex and parameters in the triangle are not locally Rupert.** They may be scaled and shifted. -/
theorem not_isLocallyRupert_right (h : InR x z) (hp : Sym 0 p) {s : ℝ} (hs : 0 < s) (a : ℝ³) :
    ¬ IsLocallyRupert (Finset.univ.image fun i => a + s • cap x z p i) := by
  obtain ⟨x0, x1, z0, z1, -, -⟩ := h.good.2.1
  have hxz := h.good.2.2
  have hb : 77 / 100 < x ∧ x < 81 / 100 ∧ 1 / 4 < z ∧ z < 29 / 100 := by
    obtain ⟨a, b, c, ha, hb, hc, hs, hx, hz⟩ := h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hxz, ha, hb, hs, hx, hz]
  obtain ⟨b1, b2, b3, b4⟩ := hb
  refine not_isLocallyRupert_of_limits (by linarith only [hxz, b2, b3]) (by linarith only [hxz, b2, b3]) (by linarith only [hxz, b2, b3])
    (by linarith only [hxz, b2, b3]) (by norm_num) (Or.inl rfl) hp
    (fun R hR hM Ri Ro o hRi hRo lRi lRo hP => ?_) hs a
  rcases rigidAt_or_degenerate hp h (view_ne hR) with h1 | ⟨i, j, hij, k, h1 | ⟨t, t0, t1, h1⟩⟩
  · exact h1.no_limit hR lRo (fun _ => tendsto_const_nhds) hRi hRo (by simpa using lRi.sub lRo) hP
  · exact hM ⟨i, j, hij, k, h1⟩
  · exact arc_no_limit (by linarith only [hxz, b2, b3]) (by linarith only [hxz, b2, b3]) (by linarith only [hxz, b2, b3])
      (by nlinarith only [x0, hxz, b2, b3]) (by nlinarith only [x0, z0, hxz, b3])
      (by nlinarith only [x0, x1, z0, z1, hxz, b2, b3, b4]) hp hR hij t0 t1 h1
      tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds (fun _ => tendsto_const_nhds) (fun _ => hp) (fun _ => le_rfl) hRi hRo lRi lRo hP

/-- The same in rational coordinates: the edges at the apex are `(-1, 0, 0), (0, -1, 0), (0, 0, -1)`. -/
theorem not_isLocallyRupert_solidC_zero (h : InR x z) : ¬ IsLocallyRupert (Finset.univ.image (solidC x z 0)) := by
  rw [solidC_eq]
  exact not_isLocallyRupert_right h (by simpa using sym_edgesC 0) (Real.sqrt_pos.2 (by norm_num)) 0

/-- The triangle contains the parameters of the SeptopertM18. -/
theorem inR_m18 : InR (64 / 81) (22 / 81) := by rw [inR_iff]; norm_num

end ThreefoldRigid
