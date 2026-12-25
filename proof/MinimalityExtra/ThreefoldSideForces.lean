module

public import MinimalityExtra.ThreefoldRigidViews
public import MinimalityExtra.SideRow
import MinimalityExtra.TriakisTetrahedronRigid
import Mathlib.Tactic

/-!
# Forces with a vertex on a side of the shadow

In `cap x z p` with `x - z = 1 / 2` the vertex opposite to `p 1` stays on the side `p 0 p 2` of the shadow at all views `l (p 0 + p 1 + p 2) + m (2 p 0 + p 1)`,
`l ≥ 0`, `m ≥ 0`. No force at this vertex can be strict. Still, `RigidWithSides` has a row for it, and this row is a force orthogonal to the side.

* `rigidWithSides_segment`: for `m > 0` the shadow is the quadrangle of `p 0`, `p 1`, the vertex opposite to `p 0`, and `p 2`. There are strict forces at these four
  corners that are in balance with a force at the vertex on the side. They are polynomials in the parameters (`segForce`).
* `rigidWithSides_axis`: for `m = 0` the shadow is a triangle with the three other vertices in the middles of its sides. Equal forces at the three corners are in
  balance, and so are equal forces at the three middles.
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace ThreefoldRigid

open MinimalityExtra Robust ThreefoldNear

variable {x z g : ℝ} {p : Fin 3 → ℝ³}

/-! ### The rows of the sides in coordinates -/

/-- The coefficients of `sideNormal`. -/
def sd : Fin 3 → Fin 3 → ℝ := ![![-2, 1, 1], ![1, -2, 1], ![1, 1, -2]]

/-- The number of the vertex opposite to `p k`. -/
def opp : Fin 3 → Fin 7 := ![3, 4, 5]

theorem sideNormal_eq (p : Fin 3 → ℝ³) (k : Fin 3) : sideNormal p k = comb p (sd k) := by
  rw [sideNormal, Fin.sum_univ_three, comb_eq]; fin_cases k <;> simp [sd] <;> module

theorem sideVertex_eq (x z : ℝ) (p : Fin 3 → ℝ³) (k : Fin 3) : sideVertex x z p k = pts x z p (opp k) := by
  rw [sideVertex, Fin.sum_univ_three, pts, comb_eq]; fin_cases k <;> simp [opp, vt] <;> module

theorem cog_sd (g : ℝ) (k : Fin 3) : cog g (sd k) = (1 + 2 * g) • sd k := by
  ext l; fin_cases k <;> fin_cases l <;> simp [cog, sd] <;> ring_nf <;> simp

/-- What it means that a motion does not satisfy the condition in `RigidWithSides`. -/
theorem rows_of_not {u ω τ : ℝ³} (hcon : ¬ ((∃ m : ℝ³, ⟪m, u⟫ = 0 ∧ ∀ i, (∀ j, ⟪m, cap x z p j⟫ ≤ ⟪m, cap x z p i⟫) → 0 < ⟪m, cross ω (cap x z p i) + τ⟫) ∨
    ∃ k, ⟪sideNormal p k, u⟫ = 0 ∧ 0 < ⟪sideNormal p k, cross ω (sideVertex x z p k) + τ⟫)) :
    (∀ m : ℝ³, ⟪m, u⟫ = 0 → ∃ i, (∀ j, ⟪m, pts x z p j⟫ ≤ ⟪m, pts x z p i⟫) ∧ ⟪m, cross ω (pts x z p i) + τ⟫ ≤ 0) ∧
      ∀ k, ⟪comb p (sd k), u⟫ = 0 → ⟪comb p (sd k), cross ω (pts x z p (opp k)) + τ⟫ ≤ 0 := by
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  refine ⟨fun m hm => ?_, fun k hk => ?_⟩
  · obtain ⟨i, hi, hi'⟩ := h1 m hm
    rw [cap_eq] at hi'
    refine ⟨_, fun j => ?_, hi'⟩
    have := hi (![1, 2, 3, 4, 5, 6, 0] j)
    rw [cap_eq, cap_eq x z p i] at this
    convert this using 3
    fin_cases j <;> rfl
  · have := h2 k (by rwa [sideNormal_eq])
    rwa [sideNormal_eq, sideVertex_eq] at this

/-! ### From forces to rigidity -/

/-- **Forces with one vertex on a side.** The forces at the vertices `0`, `1`, `2`, `3` are strict. The force at the vertex `4`, which is opposite to `p 1`, is orthogonal
to the side `p 0 p 2` and does not point inward. -/
theorem rigidWithSides_of_forces (h : Sym g p) (h0 : -(1 / 2) < g) (h1 : g < 1) {u : Fin 3 → ℝ} (hu : u 0 ≠ u 1) {f : Fin 7 → Fin 3 → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (f1 : ∀ i ∈ ({0, 1, 2, 3} : Finset (Fin 7)), dt (f i) u = 0)
    (f2 : ∀ i ∈ ({0, 1, 2, 3} : Finset (Fin 7)), ∀ j, j ≠ i → dt (f i) (vt x z j) < dt (f i) (vt x z i)) (f4 : f 4 = β • sd 1) (f5 : dt (sd 1) u = 0)
    (f3 : ∑ i ∈ ({0, 1, 2, 3, 4} : Finset (Fin 7)), f i = 0) (f6 : ∑ i ∈ ({0, 1, 2, 3, 4} : Finset (Fin 7)), cr (vt x z i) (cog g (f i)) = 0) :
    RigidWithSides x z p (comb p u) := by
  intro ω τ hω
  by_contra hcon
  obtain ⟨c1, c2⟩ := rows_of_not hcon
  have κ : 0 < (1 - g) * (1 + 2 * g) := mul_pos (by linarith) (by linarith)
  have st := fun i (hi : i ∈ ({0, 1, 2, 3} : Finset (Fin 7))) => TriakisTetrahedron.still_of_extreme c1 (F := comb p (cog g (f i))) (i := i)
    (by rw [inner_cog h, f1 i hi, mul_zero]) fun j hj => by
      rw [pts, pts, inner_cog h, inner_cog h]
      exact mul_lt_mul_of_pos_left (f2 i hi j hj) κ
  have w := work_zero (v := pts x z p) (F := fun i => comb p (cog g (f i))) (I := {0, 1, 2, 3, 4}) (ω := ω) (τ := τ)
    (by rw [comb_sum, cog_sum, f3]; simp [comb, cog]) (by simp only [pts, cross_comb]; rw [dual_sum, f6]; simp [dual])
    (fun i hi => by
      by_cases h4 : i = 4
      · subst h4
        have e : cog g (f 4) = (β * (1 + 2 * g)) • sd 1 := by
          rw [f4, mul_smul, ← cog_sd]; ext l; simp only [cog, Pi.smul_apply, smul_eq_mul]; ring
        have o : ⟪comb p (sd 1), comb p u⟫ = 0 := by
          have := inner_cog h (sd 1) u
          rw [cog_sd, comb_smul, real_inner_smul_left, f5, mul_zero] at this
          exact (mul_eq_zero.1 this).resolve_left (by linarith)
        change ⟪comb p (cog g (f 4)), _⟫ ≤ 0
        rw [e, comb_smul, real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hβ (by linarith)) (c2 1 o)
      · refine (st i ?_).1
        simp only [mem_insert, mem_singleton] at hi ⊢
        tauto)
  have still := fun i (hi : i ∈ ({0, 1, 2, 3} : Finset (Fin 7))) => (st i hi).2 (w i (by simp only [mem_insert, mem_singleton] at hi ⊢; tauto))
  refine hω (TriakisTetrahedron.eq_zero_of_still (still 0 (by simp)) (still 1 (by simp)) (still 2 (by simp)) ?_ fun e => ?_)
  · rw [pts, pts, ← comb_sub, inner_comb h]
    have : (1 - g) * dt (vt x z 1 - vt x z 0) u + g * (((vt x z 1 - vt x z 0) 0 + (vt x z 1 - vt x z 0) 1 + (vt x z 1 - vt x z 0) 2) * (u 0 + u 1 + u 2)) =
        (1 - g) * (u 1 - u 0) := by simp only [dt, vt]; simp [-mul_eq_mul_left_iff]; ring
    rw [this]
    exact mul_ne_zero (by linarith) (sub_ne_zero.2 hu.symm)
  · have h2 := inner_dual p (cr (vt x z 1 - vt x z 0) (vt x z 2 - vt x z 0)) ![1, 0, 0]
    rw [← cross_comb, comb_sub, comb_sub] at h2
    change ⟪cross (pts x z p 1 - pts x z p 0) (pts x z p 2 - pts x z p 0), _⟫ = _ at h2
    rw [e, inner_zero_left] at h2
    refine mul_ne_zero (dtm_ne h h0 h1) ?_ h2.symm
    simp [dt, cr, vt]

/-! ### The forces on the segment -/

/-- A force at the view `(l + 2 m, l + m, l)`: a combination of the normal `(1, -2, 1)` of the side `p 0 p 2` and of `(l, 0, -(l + 2 m))`. -/
def scr2 (l m a b : ℝ) : Fin 3 → ℝ := ![a + b * l, -2 * a, a - b * (l + 2 * m)]

section segment
variable {l m a b : ℝ}

theorem dt_scr2 (l m a b : ℝ) (c : Fin 3 → ℝ) : dt (scr2 l m a b) c = a * (c 0 - 2 * c 1 + c 2) + b * (l * c 0 - (l + 2 * m) * c 2) := by simp [dt, scr2]; ring

/-- Products of the sizes that occur below. -/
theorem prods (hl : 0 ≤ l) (hm : 0 < m) (hz : 0 < z) (hz1 : z < 1 / 2) (hb : 0 < b) :
    0 ≤ b * l ∧ 0 < b * m ∧ 0 ≤ b * l * z ∧ 0 < b * m * z ∧ 0 ≤ b * l * (1 / 2 - z) ∧ 0 < b * m * (1 / 2 - z) := by
  have : 0 < 1 / 2 - z := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity

/-- The force at `p 0`. -/
theorem seg_strict0 (hl : 0 ≤ l) (hm : 0 < m) (hz : 0 < z) (hz1 : z < 1 / 2) (ha : 0 < a) (hb : 0 < b) :
    ∀ j, j ≠ 0 → dt (scr2 l m a b) (vt (z + 1 / 2) z j) < dt (scr2 l m a b) (vt (z + 1 / 2) z 0) := by
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := prods hl hm hz hz1 hb
  intro j hj
  fin_cases j <;> first | exact absurd rfl hj | (simp only [dt_scr2]; simp [vt]; linarith)

/-- The force at `p 2`. -/
theorem seg_strict2 (hl : 0 ≤ l) (hm : 0 < m) (hz : 0 < z) (hz1 : z < 1 / 2) (ha : 0 < a) (hb : 0 < b) :
    ∀ j, j ≠ 2 → dt (scr2 l m a (-b)) (vt (z + 1 / 2) z j) < dt (scr2 l m a (-b)) (vt (z + 1 / 2) z 2) := by
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := prods hl hm hz hz1 hb
  intro j hj
  fin_cases j <;> first | exact absurd rfl hj | (simp only [dt_scr2]; simp [vt]; linarith)

/-- The force at `p 1`. -/
theorem seg_strict1 (hl : 0 ≤ l) (hm : 0 < m) (hz : 0 < z) (hz1 : z < 1 / 2) (hb : 0 < b) (ha : b * l < a) :
    ∀ j, j ≠ 1 → dt (scr2 l m (-a) (3 * b)) (vt (z + 1 / 2) z j) < dt (scr2 l m (-a) (3 * b)) (vt (z + 1 / 2) z 1) := by
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := prods hl hm hz hz1 hb
  intro j hj
  fin_cases j <;> first | exact absurd rfl hj | (simp only [dt_scr2]; simp [vt]; linarith)

/-- The force at the vertex opposite to `p 0`. -/
theorem seg_strict3 (hl : 0 ≤ l) (hm : 0 < m) (hz : 0 < z) (hz1 : z < 1 / 2) (hb : 0 < b) :
    ∀ j, j ≠ 3 → dt (scr2 l m (-(b * (l + 2 * m))) (-(3 * b))) (vt (z + 1 / 2) z j) < dt (scr2 l m (-(b * (l + 2 * m))) (-(3 * b))) (vt (z + 1 / 2) z 3) := by
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := prods hl hm hz hz1 hb
  intro j hj
  fin_cases j <;> first | exact absurd rfl hj | (simp only [dt_scr2]; simp [vt]; linarith)

/-- The sizes of the forces. The condition for the forces is `segK > 0`. -/
noncomputable def segK (z g l m : ℝ) : ℝ := 18 * z * (l + m) * (1 + 2 * g) - 3 * m * (1 - g)
noncomputable def segC (z g m : ℝ) : ℝ := 2 * m * (1 - g) * (3 * z * (1 + 2 * g))
noncomputable def segB (z g l m : ℝ) : ℝ := segK z g l m * (3 * z * (1 + 2 * g)) / 2
noncomputable def segβ (z g l m : ℝ) : ℝ := (segK z g l m / 6 + 2 * m * (1 - g)) * (2 * m * (1 - g))
noncomputable def segD (z g l m : ℝ) : ℝ := 3 * z * (1 + 2 * g) * (4 * m * (1 - g) * (l + m) - m * segK z g l m / 3)

/-- The forces at `p 0`, `p 1`, `p 2`, at the vertex opposite to `p 0`, and at the vertex on the side. The number `N` is a multiple of the forces `n`, `-2 n`, `n` at
`p 0`, `p 1`, `p 2`, which are in balance; `n` is the normal of the side. -/
noncomputable def segForce (z g l m N : ℝ) : Fin 7 → Fin 3 → ℝ :=
  ![scr2 l m N (segB z g l m), scr2 l m (-(2 * N + segD z g l m + segβ z g l m - segC z g m * (l + 2 * m))) (3 * segC z g m),
    scr2 l m (N + segD z g l m) (-segB z g l m), scr2 l m (-(segC z g m * (l + 2 * m))) (-(3 * segC z g m)), segβ z g l m • sd 1, 0, 0]

theorem seg_sum (z g l m N : ℝ) : ∑ i ∈ ({0, 1, 2, 3, 4} : Finset (Fin 7)), segForce z g l m N i = 0 := by
  ext k; fin_cases k <;> simp [segForce, scr2, sd] <;> ring

theorem seg_torque (z g l m N : ℝ) : ∑ i ∈ ({0, 1, 2, 3, 4} : Finset (Fin 7)), cr (vt (z + 1 / 2) z i) (cog g (segForce z g l m N i)) = 0 := by
  ext k; fin_cases k <;> simp [segForce, scr2, sd, cr, cog, vt, segB, segC, segD, segβ, segK] <;> ring

/-- **The views on the segment.** At the view `l (1,1,1) + m (2,1,0)`, `m > 0`, the solid with `x = z + 1 / 2` is rigid to first order with the rows of the sides. -/
theorem rigidWithSides_segment (h : Sym g p) (h0 : -(1 / 2) < g) (h1 : g < 1) (hz : 0 < z) (hz1 : z < 1 / 2) (hl : 0 ≤ l) (hm : 0 < m) (hK : 0 < segK z g l m) :
    RigidWithSides (z + 1 / 2) z p (comb p ![l + 2 * m, l + m, l]) := by
  have g1 : 0 < 1 - g := by linarith
  have g2 : 0 < 1 + 2 * g := by linarith
  have hC : 0 < segC z g m := by unfold segC; positivity
  have hB : 0 < segB z g l m := by unfold segB; positivity
  have hβ : 0 < segβ z g l m := by unfold segβ; positivity
  obtain ⟨N, hN⟩ : ∃ N, N = 1 + |segD z g l m| + segC z g m * (l + 2 * m) + segC z g m * l := ⟨_, rfl⟩
  have c1 : 0 ≤ segC z g m * (l + 2 * m) := by positivity
  have c2 : 0 ≤ segC z g m * l := by positivity
  have d1 := neg_abs_le (segD z g l m)
  have d2 := abs_nonneg (segD z g l m)
  refine rigidWithSides_of_forces h h0 h1 (by simp; linarith) (f := segForce z g l m N) hβ.le (fun i hi => ?_) (fun i hi => ?_) rfl (by simp [dt, sd]; ring)
    (seg_sum z g l m N) (seg_torque z g l m N) <;> simp only [mem_insert, mem_singleton] at hi <;> rcases hi with rfl | rfl | rfl | rfl
  · simp [segForce, dt_scr2]; ring
  · simp [segForce, dt_scr2]; ring
  · simp [segForce, dt_scr2]; ring
  · simp [segForce, dt_scr2]; ring
  · exact seg_strict0 hl hm hz hz1 (by linarith) hB
  · exact seg_strict1 hl hm hz hz1 hC (by linarith)
  · exact seg_strict2 hl hm hz hz1 (by linarith) hB
  · exact seg_strict3 hl hm hz hz1 hC

end segment

/-! ### The view along the axis -/

/-- The forces at the axis view. -/
def axisForce : Fin 7 → Fin 3 → ℝ := ![-sd 0, -sd 1, -sd 2, sd 0, sd 1, sd 2, 0]

theorem axis_sum : ∑ i ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 7)), axisForce i = 0 := by
  ext k; fin_cases k <;> simp [axisForce, sd] <;> norm_num

theorem axis_torque (x z g : ℝ) : ∑ i ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 7)), cr (vt x z i) (cog g (axisForce i)) = 0 := by
  ext k; fin_cases k <;> simp [axisForce, sd, cr, cog, vt] <;> ring

theorem axis_strict (hz : 0 < z) (hzx : z < x) (hx1 : x < 1) :
    ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), ∀ j, j ≠ i → dt (axisForce i) (vt x z j) < dt (axisForce i) (vt x z i) := by
  intro i hi j hj
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> fin_cases j <;> first
    | exact absurd rfl hj
    | (simp [dt, axisForce, sd, vt]; done)
    | (simp [dt, axisForce, sd, vt]; linarith)

/-- **The view along the axis.** The solid is rigid to first order with the rows of the sides. Here `x - z = 1 / 2` is not needed. -/
theorem rigidWithSides_axis (h : Sym g p) (h0 : -(1 / 2) < g) (h1 : g < 1) (hz : 0 < z) (hzx : z < x) (hx1 : x < 1) (hxz : 1 < 2 * x + z) :
    RigidWithSides x z p (comb p ![1, 1, 1]) := by
  intro ω τ hω
  by_contra hcon
  obtain ⟨c1, c2⟩ := rows_of_not hcon
  have g2 : 0 < 1 + 2 * g := by linarith
  have κ : 0 < (1 - g) * (1 + 2 * g) := mul_pos (by linarith) g2
  have orth : ∀ i, ⟪comb p (cog g (axisForce i)), comb p ![1, 1, 1]⟫ = 0 := by
    intro i
    rw [inner_cog h]
    have : dt (axisForce i) ![1, 1, 1] = 0 := by fin_cases i <;> simp [axisForce, sd, dt] <;> norm_num
    rw [this, mul_zero]
  have st := fun i (hi : i ∈ ({0, 1, 2} : Finset (Fin 7))) => TriakisTetrahedron.still_of_extreme c1 (orth i) (i := i) fun j hj => by
    rw [pts, pts, inner_cog h, inner_cog h]
    exact mul_lt_mul_of_pos_left (axis_strict hz hzx hx1 i hi j hj) κ
  have side : ∀ k : Fin 3, ⟪comb p (cog g (sd k)), cross ω (pts x z p (opp k)) + τ⟫ ≤ 0 := by
    intro k
    have o : ⟪comb p (sd k), comb p ![1, 1, 1]⟫ = 0 := by
      rw [inner_comb h]; fin_cases k <;> simp [sd, dt] <;> norm_num
    rw [cog_sd, comb_smul, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos g2.le (c2 k o)
  have w := work_zero (v := pts x z p) (F := fun i => comb p (cog g (axisForce i))) (I := {0, 1, 2, 3, 4, 5}) (ω := ω) (τ := τ)
    (by rw [comb_sum, cog_sum, axis_sum]; simp [comb, cog]) (by simp only [pts, cross_comb]; rw [dual_sum, axis_torque]; simp [dual])
    (fun i hi => by
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(st 0 (by simp)).1, (st 1 (by simp)).1, (st 2 (by simp)).1, side 0, side 1, side 2])
  have still := fun i (hi : i ∈ ({0, 1, 2} : Finset (Fin 7))) => (st i hi).2 (w i (by simp only [mem_insert, mem_singleton] at hi ⊢; tauto))
  obtain ⟨c, rfl⟩ := exists_comb h h0 h1 ω
  have hd := dtm_ne h h0 h1
  -- the equation from two vertices that do not move in the direction `sd k`
  have eq : ∀ (k : Fin 3) (i j : Fin 7), ⟪comb p (cog g (sd k)), cross (comb p c) (pts x z p i) + τ⟫ = 0 →
      ⟪comb p (cog g (sd k)), cross (comb p c) (pts x z p j) + τ⟫ = 0 → dt (cr c (vt x z i)) (sd k) = dt (cr c (vt x z j)) (sd k) := by
    intro k i j hi hj
    have e : ∀ i, ⟪comb p (cog g (sd k)), cross (comb p c) (pts x z p i)⟫ = dtm p * (1 + 2 * g) * dt (cr c (vt x z i)) (sd k) := by
      intro i
      rw [pts, cross_comb, real_inner_comm, inner_dual, cog_sd]; simp only [dt, Pi.smul_apply, smul_eq_mul]; ring
    rw [inner_add_right, e] at hi hj
    exact mul_left_cancel₀ (mul_ne_zero hd g2.ne') (by linarith)
  have ov : ∀ k : Fin 3, ⟪comb p (cog g (sd k)), comb p ![1, 1, 1]⟫ = 0 := by
    intro k; rw [inner_cog h]; fin_cases k <;> simp [sd, dt] <;> norm_num
  have s0 := eq 0 0 1 (still 0 (by simp) _ (ov 0)) (still 1 (by simp) _ (ov 0))
  have r0 := eq 0 3 0 (w 3 (by simp)) (still 0 (by simp) _ (ov 0))
  have r1 := eq 1 4 1 (w 4 (by simp)) (still 1 (by simp) _ (ov 1))
  have r2 := eq 2 5 2 (w 5 (by simp)) (still 2 (by simp) _ (ov 2))
  have hs : 2 * x + z - 1 ≠ 0 := by linarith
  simp [dt, cr, vt, sd] at s0 r0 r1 r2
  have t1 : c 0 = c 2 := mul_left_cancel₀ hs (by linarith)
  have t2 : c 0 = c 1 := mul_left_cancel₀ hs (by linarith)
  have z0 : c 0 = 0 := by linarith
  refine hω ?_
  rw [comb_eq, ← t1, ← t2, z0]; simp

end ThreefoldRigid
