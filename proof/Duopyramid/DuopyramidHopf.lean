module

public import Duopyramid.DuopyramidWeighted

/-!
# Explicit exclusion radii in the Hopf coordinates of the viewing line

The nine squared chord lengths have only three values. Together with
the tilt they depend on just the Hopf image of the unit outer axis.
-/

@[expose] public section

namespace TriangularDuopyramid

open scoped RealInnerProductSpace Matrix Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Rot" => Matrix (Fin 4) (Fin 4) ℝ

noncomputable def hopf (u : E4) : E3 :=
  WithLp.toLp 2 ![tiltA u - tiltB u, 2*(u 0*u 2 + u 1*u 3), 2*(u 0*u 3 - u 1*u 2)]

noncomputable def pole : Fin 3 → E3 :=
  ![WithLp.toLp 2 ![0, 1, 0],
    WithLp.toLp 2 ![0, -1/2, Real.sqrt 3 / 2],
    WithLp.toLp 2 ![0, -1/2, -Real.sqrt 3 / 2]]

def phaseIndex (i j : Fin 6) : Fin 3 := ⟨(j.val + 6 - i.val) % 3, by omega⟩

theorem chord_eq (u : E4) (i j : Fin 6) (hi : i.val < 3) (hj : 3 ≤ j.val) :
    chord u i j = 4 * (tiltA u + tiltB u + ⟪pole (phaseIndex i j), hopf u⟫) := by
  fin_cases i <;> norm_num at hi <;> fin_cases j <;> norm_num at hj <;>
    norm_num [chord, first, second, vertex, hopf, pole, phaseIndex, tiltA, tiltB,
      PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_three] <;>
    ring_nf <;> rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] <;> ring

noncomputable def quarterMargin (q : E3) (k : Fin 3) :=
  1 + ⟪pole k, q⟫ - 3 * |q 0|

theorem belt_of_margins {u : E4} (hu : tiltA u + tiltB u = 1)
    (hm : ∀ k, 0 ≤ quarterMargin (hopf u) k) : Belt u := by
  have sum : pole 0 + pole 1 + pole 2 = 0 := by
    ext i; fin_cases i <;> norm_num [pole]; ring
  have e : ⟪pole 0, hopf u⟫ + ⟪pole 1, hopf u⟫ + ⟪pole 2, hopf u⟫ = 0 := by
    rw [← inner_add_left, ← inner_add_left, sum, inner_zero_left]
  have h (k : Fin 3) : 0 ≤ 1 + ⟪pole k, hopf u⟫ - 3 * |tiltA u - tiltB u| := hm k
  constructor
  · linarith [h 0, h 1, h 2]
  · intro i j hi hj
    rw [chord_eq u i j hi hj, hu]
    linarith [h (phaseIndex i j)]

theorem hopf_distance (u w : E4) (hu : tiltA u + tiltB u = 1)
    (hw : tiltA w + tiltB w = 1) : dist (hopf u) (hopf w) ≤ 2 * dist u w := by
  let b := u 0*w 1 - u 1*w 0 + u 2*w 3 - u 3*w 2
  have e : dist (hopf u) (hopf w)^2 + 4*b^2 + dist u w ^ 4 =
      (tiltA u + tiltB u + tiltA w + tiltB w) * (2 * dist u w ^ 2) := by
    rw [dist_eq_norm, dist_eq_norm, show ‖u - w‖^4 = (‖u - w‖^2)^2 by ring,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, PiLp.inner_apply]
    simp [hopf, tiltA, tiltB, b, Fin.sum_univ_four, Fin.sum_univ_three]
    ring
  rw [add_assoc (tiltA u + tiltB u),hu,hw] at e
  nlinarith [dist_nonneg (x := u) (y := w), sq_nonneg b, sq_nonneg (dist u w ^ 2)]

theorem slope (k : Fin 3) (p q : E3) :
    quarterMargin q k - quarterMargin p k ≤ Real.sqrt 10 * dist q p := by
  let e : E3 := WithLp.toLp 2 ![1,0,0]
  obtain ⟨s,hs,ha⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * p 0 = |p 0| := by
    rcases le_total 0 (p 0) with h|h
    · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, abs_of_nonpos h]⟩
  have hq : s*q 0 ≤ |q 0| := by
    rcases hs with h|h
    · rw [h, one_mul]; exact le_abs_self _
    · rw [h, neg_one_mul]; exact neg_le_abs _
  let n := pole k - (3*s) • e
  have hn : ‖n‖ = Real.sqrt 10 := by
    rw [norm_eq_sqrt_real_inner, PiLp.inner_apply]
    rcases hs with h|h <;> fin_cases k <;>
      norm_num [n, h, e, pole, Fin.sum_univ_three] <;> congr 1 <;>
      ring_nf <;> rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] <;> norm_num
  have unit (v : E3) : ⟪e,v⟫ = v 0 := by simp [e, PiLp.inner_apply, Fin.sum_univ_three]
  have h := (le_abs_self _).trans (abs_real_inner_le_norm n (q-p))
  rw [hn, ← dist_eq_norm] at h
  unfold n at h
  rw [inner_sub_right,inner_sub_left,inner_sub_left,real_inner_smul_left,
    real_inner_smul_left,unit,unit] at h
  unfold quarterMargin
  linarith

/-- A Hopf-space ball test. The center need not even be on the unit sphere. -/
theorem bound_of_hopf_ball {R : Rot} (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    {q : E3} {r : ℝ} (hm : ∀ k, Real.sqrt 10 * r ≤ quarterMargin q k)
    (hd : dist q (hopf (axis R)) ≤ r)
    {s : ℝ} {t : E3} {p : Fin 6 → E3} (hc : Configuration R s t p) : s ≤ 1 := by
  refine bound_of_belt hr (belt_of_margins (tilt_sum hr) ?_) hc
  intro k
  linarith [hm k, slope k (hopf (axis R)) q,
    mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg 10)]

/-- One test of three signed margins excludes a closed ball of unit outer
axes, with Euclidean chordal radius r. -/
theorem bound_of_axis_ball {R : Rot} (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    {u : E4} (hu : tiltA u + tiltB u = 1) {r : ℝ}
    (hm : ∀ k, 2 * Real.sqrt 10 * r ≤ quarterMargin (hopf u) k)
    (hd : dist u (axis R) ≤ r)
    {s : ℝ} {t : E3} {p : Fin 6 → E3} (hc : Configuration R s t p) : s ≤ 1 := by
  refine bound_of_hopf_ball hr (q := hopf u) (r := 2*r) ?_ ?_ hc
  · intro k; linarith [hm k]
  · exact (hopf_distance _ _ hu (tilt_sum hr)).trans (by linarith)

/-- A concrete tube about the circle of axes (a,b,a,b) on the unit sphere. -/
theorem bound_of_diagonal_tube {R : Rot} (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hd : dist (pole 0) (hopf (axis R)) ≤ 1 / (2 * Real.sqrt 10))
    {s : ℝ} {t : E3} {p : Fin 6 → E3} (hc : Configuration R s t p) : s ≤ 1 := by
  refine bound_of_hopf_ball hr ?_ hd hc
  intro k
  have e : Real.sqrt 10 * (1 / (2 * Real.sqrt 10)) = 1/2 := by
    have h : Real.sqrt 10 ≠ 0 := by positivity
    field_simp
  rw [e]
  fin_cases k <;> norm_num [quarterMargin, pole, PiLp.inner_apply, Fin.sum_univ_three]
  linarith [sq_nonneg ‖(WithLp.toLp 2 ![0,1,0] : E3)‖]

/-- A rational arithmetic version in the four coordinates of the viewing line. -/
theorem bound_of_diagonal {R : Rot} (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hd : (R 3 0 - R 3 2)^2 + (R 3 1 - R 3 3)^2 ≤ 1/80)
    {s : ℝ} {t : E3} {p : Fin 6 → E3} (hc : Configuration R s t p) : s ≤ 1 := by
  apply bound_of_diagonal_tube hr _ hc
  let u := axis R
  have hu : tiltA u + tiltB u = 1 := tilt_sum hr
  have e : dist (pole 0) (hopf u)^2 =
      2*((u 0 - u 2)^2 + (u 1 - u 3)^2) + (tiltA u + tiltB u - 1)^2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [pole, hopf, tiltA, tiltB, Fin.sum_univ_three]
    ring
  rw [hu, sub_self] at e
  change (u 0 - u 2)^2 + (u 1 - u 3)^2 ≤ 1/80 at hd
  have sq : (1 / (2 * Real.sqrt 10))^2 = 1/40 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  change dist (pole 0) (hopf u) ≤ _
  nlinarith [show (0:ℝ) ≤ 1 / (2 * Real.sqrt 10) by positivity]

/-- A square-root-free sufficient test on a Hopf ball. For a rational center
and radius all operations here are rational. -/
def RationalBall (q : E3) (r : ℝ) : Prop :=
  let a := 1 + q 1 - 3 * |q 0|
  let b := 2 - q 1 - 6 * |q 0|
  let c := b^2 - 3*(q 2)^2 - 40*r^2
  0 ≤ r ∧ 0 ≤ a ∧ 10*r^2 ≤ a^2 ∧ 0 ≤ b ∧ 0 ≤ c ∧ 480*(q 2)^2*r^2 ≤ c^2

theorem rational_margins {q : E3} {r : ℝ} (h : RationalBall q r) :
    ∀ k, Real.sqrt 10 * r ≤ quarterMargin q k := by
  let b := 2 - q 1 - 6 * |q 0|
  let c := b^2 - 3*(q 2)^2 - 40*r^2
  obtain ⟨hr,ha,ha',hb,hc,hc'⟩ := h
  change 0 ≤ b at hb
  change 0 ≤ c at hc
  change _ ≤ c^2 at hc'
  have e : (Real.sqrt 10 * r)^2 = 10*r^2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have a : Real.sqrt 10 * r ≤ 1 + q 1 - 3 * |q 0| := by nlinarith
  have f : (Real.sqrt 3 * |q 2|)^2 = 3*(q 2)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
  have g : (4*(Real.sqrt 10 * r)*(Real.sqrt 3 * |q 2|))^2 = 480*(q 2)^2*r^2 := by
    rw [mul_pow, mul_pow, e, f]; ring
  have le : 4*(Real.sqrt 10 * r)*(Real.sqrt 3 * |q 2|) ≤ c := by nlinarith only [hc,hc',g]
  have z : 2*(Real.sqrt 10 * r) + Real.sqrt 3 * |q 2| ≤ b := by
    unfold c at le
    nlinarith only [hb, le, e, f]
  unfold b at z
  have p := mul_le_mul_of_nonneg_left (le_abs_self (q 2)) (Real.sqrt_nonneg 3)
  have n := mul_le_mul_of_nonneg_left (neg_le_abs (q 2)) (Real.sqrt_nonneg 3)
  intro k
  fin_cases k <;> norm_num [quarterMargin, pole, PiLp.inner_apply, Fin.sum_univ_three] <;>
    linarith

end TriangularDuopyramid
