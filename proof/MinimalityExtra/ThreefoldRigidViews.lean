module

public import MinimalityExtra.ThreefoldLoads
public import MinimalityExtra.ThreefoldNear
public import MinimalityExtra.ThreefoldViewCover
import MinimalityExtra.TriakisTetrahedronRigid
import MinimalityExtra.RigidCover
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# From forces to rigid views, for solids with a three-fold axis

`cap x z p` is the solid with the apex `0`, the edges `p 0, p 1, p 2` and the vertices `z pᵢ + x pⱼ + x pₖ`, where the `p i` are unit vectors and any two have the
product `g`. A view with forces (`Loaded`) is rigid to first order (`rigidAt_of_loaded`). At the view `p 0` the vertices `p 0` and `0` have the same shadow, and there
are two systems of forces (`rigidAt_edge`). If the 55 cones of `Systems` are loaded, then all views are rigid to first order, except the normals `p i - p j` of the
mirrors (`rigidAt_of_systems`).
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace ThreefoldRigid

open MinimalityExtra Robust ThreefoldNear

/-! ### Coordinates in the basis `p` -/

/-- The vector with the coefficients `c`. -/
noncomputable def comb (p : Fin 3 → ℝ³) (c : Fin 3 → ℝ) : ℝ³ := ∑ i, c i • p i

/-- The vector with the coefficients `c` in the basis of the cross products of the edges. -/
noncomputable def dual (p : Fin 3 → ℝ³) (c : Fin 3 → ℝ) : ℝ³ := c 0 • cross (p 1) (p 2) + c 1 • cross (p 2) (p 0) + c 2 • cross (p 0) (p 1)

theorem comb_eq (p : Fin 3 → ℝ³) (c : Fin 3 → ℝ) : comb p c = c 0 • p 0 + c 1 • p 1 + c 2 • p 2 := Fin.sum_univ_three _

theorem comb_sub (p : Fin 3 → ℝ³) (c d : Fin 3 → ℝ) : comb p (c - d) = comb p c - comb p d := by simp only [comb_eq, Pi.sub_apply]; module

theorem comb_smul (p : Fin 3 → ℝ³) (k : ℝ) (c : Fin 3 → ℝ) : comb p (k • c) = k • comb p c := by simp only [comb_eq, Pi.smul_apply, smul_eq_mul]; module

theorem comb_sum {ι : Type*} (p : Fin 3 → ℝ³) (I : Finset ι) (f : ι → Fin 3 → ℝ) : ∑ i ∈ I, comb p (f i) = comb p (∑ i ∈ I, f i) := by
  simp only [comb_eq, sum_add_distrib, Finset.sum_apply, sum_smul]

theorem dual_sum {ι : Type*} (p : Fin 3 → ℝ³) (I : Finset ι) (f : ι → Fin 3 → ℝ) : ∑ i ∈ I, dual p (f i) = dual p (∑ i ∈ I, f i) := by
  simp only [dual, sum_add_distrib, Finset.sum_apply, sum_smul]

theorem cog_sum {ι : Type*} (g : ℝ) (I : Finset ι) (f : ι → Fin 3 → ℝ) : ∑ i ∈ I, cog g (f i) = cog g (∑ i ∈ I, f i) := by
  ext k; simp only [cog, Finset.sum_apply, sum_sub_distrib, ← mul_sum, sum_add_distrib]

theorem cross_comb (p : Fin 3 → ℝ³) (a b : Fin 3 → ℝ) : cross (comb p a) (comb p b) = dual p (cr a b) := by
  simp only [comb_eq, dual, cr]
  ext k; fin_cases k <;> simp [cross] <;> ring

/-- The determinant of the edges. -/
noncomputable def dtm (p : Fin 3 → ℝ³) : ℝ := ⟪cross (p 1) (p 2), p 0⟫

theorem inner_dual (p : Fin 3 → ℝ³) (a b : Fin 3 → ℝ) : ⟪dual p a, comb p b⟫ = dtm p * dt a b := by
  simp only [comb_eq, dual, dtm, dt, inner3]; simp [cross]; ring

theorem dtm_smul (p : Fin 3 → ℝ³) (u : ℝ³) : dtm p • u = comb p ![⟪cross (p 1) (p 2), u⟫, ⟪cross (p 2) (p 0), u⟫, ⟪cross (p 0) (p 1), u⟫] := by
  simp only [comb_eq, dtm, inner3]
  ext k; fin_cases k <;> simp [cross] <;> ring

variable {g : ℝ} {p : Fin 3 → ℝ³}

theorem dtm_sq (h : Sym g p) : dtm p ^ 2 = (1 - g) ^ 2 * (1 + 2 * g) := by
  have e := h.edges
  have key : dtm p ^ 2 = ⟪p 0, p 0⟫ * ⟪p 1, p 1⟫ * ⟪p 2, p 2⟫ + 2 * ⟪p 0, p 1⟫ * ⟪p 0, p 2⟫ * ⟪p 1, p 2⟫ - ⟪p 0, p 0⟫ * ⟪p 1, p 2⟫ ^ 2 -
      ⟪p 1, p 1⟫ * ⟪p 0, p 2⟫ ^ 2 - ⟪p 2, p 2⟫ * ⟪p 0, p 1⟫ ^ 2 := by
    simp only [dtm, inner3]; simp [cross]; ring
  rw [key, e.h0, e.h1, e.h2, e.h01, e.h02, e.h12]; ring

theorem dtm_ne (h : Sym g p) (h0 : -(1 / 2) < g) (h1 : g < 1) : dtm p ≠ 0 := by
  intro h2
  have := dtm_sq h
  rw [h2] at this
  have : 0 < (1 - g) ^ 2 * (1 + 2 * g) := mul_pos (pow_pos (by linarith only [h1]) 2) (by linarith only [h0])
  linarith

theorem exists_comb (h : Sym g p) (h0 : -(1 / 2) < g) (h1 : g < 1) (u : ℝ³) : ∃ c, u = comb p c := by
  refine ⟨(dtm p)⁻¹ • ![⟪cross (p 1) (p 2), u⟫, ⟪cross (p 2) (p 0), u⟫, ⟪cross (p 0) (p 1), u⟫], ?_⟩
  rw [comb_smul, ← dtm_smul, inv_smul_smul₀ (dtm_ne h h0 h1)]

theorem inner_comb (h : Sym g p) (a b : Fin 3 → ℝ) : ⟪comb p a, comb p b⟫ = (1 - g) * dt a b + g * ((a 0 + a 1 + a 2) * (b 0 + b 1 + b 2)) := by
  have e := h.edges
  simp only [comb_eq, dt, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (p 0) (p 1), real_inner_comm (p 0) (p 2), real_inner_comm (p 1) (p 2), e.h0, e.h1, e.h2, e.h01, e.h02, e.h12]; ring

/-- A force in coordinates. -/
theorem inner_cog (h : Sym g p) (f d : Fin 3 → ℝ) : ⟪comb p (cog g f), comb p d⟫ = (1 - g) * (1 + 2 * g) * dt f d := by
  rw [inner_comb h]; simp only [cog, dt]; ring

/-! ### Loaded views -/

/-- The vertices. -/
noncomputable def pts (x z : ℝ) (p : Fin 3 → ℝ³) (i : Fin 7) : ℝ³ := comb p (vt x z i)

/-- A view is rigid for one numbering of the vertices if it is so for another. -/
theorem _root_.Robust.RigidAt.range {ι κ : Type*} {v : ι → ℝ³} {w : κ → ℝ³} {u : ℝ³} (h : RigidAt v u) (h1 : ∀ i, ∃ j, w i = v j) (h2 : ∀ j, ∃ i, v j = w i) :
    RigidAt w u := by
  intro ω τ h0
  obtain ⟨m, hm, H⟩ := h ω τ h0
  refine ⟨m, hm, fun i hi => ?_⟩
  obtain ⟨j, hj⟩ := h1 i
  rw [hj]
  refine H j fun k => ?_
  obtain ⟨l, hl⟩ := h2 k
  rw [hl, ← hj]; exact hi l

theorem _root_.Robust.RigidAt.smul {ι : Type*} {v : ι → ℝ³} {u : ℝ³} (h : RigidAt v u) (c : ℝ) : RigidAt v (c • u) := by
  intro ω τ h0
  obtain ⟨m, hm, H⟩ := h ω τ h0
  exact ⟨m, by rw [real_inner_smul_right, hm, mul_zero], H⟩

theorem cap_eq (x z : ℝ) (p : Fin 3 → ℝ³) (i : Fin 7) : cap x z p i = pts x z p (![6, 0, 1, 2, 3, 4, 5] i) := by
  fin_cases i <;> simp [cap, ArcCap.capSolid, pts, comb_eq, vt]

theorem rigidAt_cap {x z : ℝ} {u : ℝ³} (h : RigidAt (pts x z p) u) : RigidAt (cap x z p) u := by
  refine h.range (fun i => ⟨_, cap_eq x z p i⟩) fun j => ⟨![1, 2, 3, 4, 5, 6, 0] j, ?_⟩
  rw [cap_eq]; congr 1; fin_cases j <;> rfl

/-- Of three independent vectors, one is not orthogonal to `y`. -/
theorem exists_height {b c d y : Fin 3 → ℝ} (h : dt (cr b c) d ≠ 0) (hy : y ≠ 0) : dt y b ≠ 0 ∨ dt y c ≠ 0 ∨ dt y d ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  refine hy (funext fun k => (mul_eq_zero.1 (?_ : y k * dt (cr b c) d = 0)).resolve_right h)
  have e : ∀ k, y k * dt (cr b c) d = dt y b * cr c d k + dt y c * cr d b k + dt y d * cr b c k := by
    intro k; fin_cases k <;> simp [dt, cr] <;> ring
  rw [e, h1, h2, h3]; ring

/-- **A view with forces is rigid to first order.** -/
theorem rigidAt_of_loaded (h : Sym g p) (h0 : -(1 / 2) < g) (h1 : g < 1) {x z : ℝ} {u : Fin 3 → ℝ} (hu : comb p u ≠ 0) (H : Loaded x z g u) :
    RigidAt (pts x z p) (comb p u) := by
  obtain ⟨I, f, f1, f2, f3, f4, a, ha, b, hb, c, hc, d, hd, hv⟩ := H
  have κ : 0 < (1 - g) * (1 + 2 * g) := mul_pos (by linarith only [h1]) (by linarith only [h0])
  refine TriakisTetrahedron.rigidAt_of_forces I (fun i => comb p (cog g (f i))) (fun i hi => ?_) (fun i hi j hj => ?_) ?_ ?_ ?_
  · rw [inner_cog h, f1 i hi, mul_zero]
  · rw [pts, pts, inner_cog h, inner_cog h]; exact mul_lt_mul_of_pos_left (f2 i hi j hj) κ
  · rw [comb_sum, cog_sum, f3]; simp [comb, cog]
  · simp only [pts, cross_comb]; rw [dual_sum, f4]; simp [dual]
  · -- three vertices at different heights, not on a line
    have hy : (fun k => ⟪p k, comb p u⟫) ≠ 0 := by
      intro e
      refine hu (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
      nth_rewrite 1 [comb]
      rw [sum_inner]
      exact sum_eq_zero fun k _ => by rw [real_inner_smul_left, congrFun e k]; simp
    have ht : ∀ i, ⟪pts x z p i - pts x z p a, comb p u⟫ = dt (fun k => ⟪p k, comb p u⟫) (vt x z i - vt x z a) := by
      intro i
      rw [pts, pts, ← comb_sub, comb_eq p (vt x z i - vt x z a)]
      simp only [inner_add_left, real_inner_smul_left, dt]; ring
    have hcr : ∀ i j k, dt (cr (vt x z i - vt x z a) (vt x z j - vt x z a)) (vt x z k - vt x z a) ≠ 0 → cross (pts x z p i - pts x z p a) (pts x z p j - pts x z p a) ≠ 0 := by
      intro i j k hk e
      have := inner_dual p (cr (vt x z i - vt x z a) (vt x z j - vt x z a)) (vt x z k - vt x z a)
      rw [← cross_comb, comb_sub, comb_sub] at this
      change ⟪cross (pts x z p i - pts x z p a) (pts x z p j - pts x z p a), _⟫ = _ at this
      rw [e, inner_zero_left] at this
      exact mul_ne_zero (dtm_ne h h0 h1) hk this.symm
    rcases exists_height hv hy with e | e | e
    · exact ⟨a, ha, b, hb, c, hc, by rwa [ht], hcr b c d hv⟩
    · exact ⟨a, ha, c, hc, d, hd, by rwa [ht], hcr c d b (by convert hv using 1; simp only [dt, cr, Matrix.cons_val]; ring)⟩
    · exact ⟨a, ha, d, hd, b, hb, by rwa [ht], hcr d b c (by convert hv using 1; simp only [dt, cr, Matrix.cons_val]; ring)⟩

/-! ### The view along an edge at the apex -/

/-- Forces in balance that do no positive work do no work. -/
theorem work_zero {ι : Type*} {v F : ι → ℝ³} {I : Finset ι} {ω τ : ℝ³} (h0 : ∑ i ∈ I, F i = 0) (h1 : ∑ i ∈ I, cross (v i) (F i) = 0)
    (le : ∀ i ∈ I, ⟪F i, cross ω (v i) + τ⟫ ≤ 0) : ∀ i ∈ I, ⟪F i, cross ω (v i) + τ⟫ = 0 := by
  refine (sum_eq_zero_iff_of_nonpos le).1 ?_
  have e : ∀ i, ⟪F i, cross ω (v i) + τ⟫ = ⟪ω, cross (v i) (F i)⟫ + ⟪F i, τ⟫ := by
    intro i; simp only [inner3]; simp [cross]; ring
  simp only [e]
  rw [sum_add_distrib, ← inner_sum, ← sum_inner, h0, h1]; simp

/-- The forces at the view `p 0`: at `p 1`, `p 2`, at the vertex opposite to `p 0`, and at one of the two vertices `p 0`, `0` with the same shadow. -/
def edgeForce (s r : ℝ) : Fin 7 → Fin 3 → ℝ := ![![0, r, r], ![0, 4, -4 - r - s], ![0, -4 - r - s, 4], ![0, s, s], 0, 0, ![0, r, r]]

variable {x z : ℝ}

theorem Rough.r_bd (R : Rough x z g) : -(2 / 5) < -(z + 2 * x * g - g) ∧ -(z + 2 * x * g - g) < -(1 / 10) := by
  obtain ⟨a, b, c, d, e, f⟩ := R
  have h1 : 0 < (2 * x - 1) * (g + 1 / 20) := mul_pos (by linarith only [a, c, d]) (by linarith only [e])
  have h2 : 0 ≤ (2 * x - 1) * -g := mul_nonneg (by linarith only [a, c, d]) (by linarith only [f])
  constructor <;> linarith

/-- The forces at `p 1`, `p 2` and the vertex opposite to `p 0` are strict. -/
theorem edge_strict (R : Rough x z g) {s r : ℝ} (s0 : 0 < s) (r0 : -(2 / 5) < r) (r1 : r < 0) :
    ∀ i ∈ ({1, 2, 3} : Finset (Fin 7)), ∀ j, j ≠ i → dt (edgeForce s r i) (vt x z j) < dt (edgeForce s r i) (vt x z i) := by
  obtain ⟨a, b, c, d, -, -⟩ := R
  have a1 : 0 < (2 * x - 1) * s := mul_pos (by linarith only [r0, r1, a]) s0
  have a2 : 0 < (x - z) * s := mul_pos (by linarith only [r0, r1, a, d]) s0
  have a3 : 0 < x * s := mul_pos (by linarith only [r0, r1, a]) s0
  have a4 : 0 < x * (r + 2 / 5) := mul_pos (by linarith) (by linarith)
  have a5 : 0 < z * s := mul_pos (by linarith only [r0, r1, c]) s0
  have a6 : 0 < z * (r + 2 / 5) := mul_pos (by linarith only [r0, r1, c]) (by linarith only [r0])
  intro i hi j hj
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> fin_cases j <;> first
    | exact absurd rfl hj
    | (simp [dt, edgeForce, vt]; done)
    | (simp [dt, edgeForce, vt]; linarith)

/-- The force at the double point. -/
theorem edge_double (R : Rough x z g) {s r : ℝ} (r1 : r < 0) (j : Fin 7) (h0 : j ≠ 0) (h6 : j ≠ 6) : dt (edgeForce s r 0) (vt x z j) < 0 := by
  obtain ⟨a, b, c, d, -, -⟩ := R
  have a1 : 0 < x * -r := mul_pos (by linarith only [a, c, d]) (by linarith only [r1])
  have a2 : 0 < z * -r := mul_pos (by linarith only [c, d]) (by linarith only [r1])
  fin_cases j <;> first
    | exact absurd rfl h0
    | exact absurd rfl h6
    | (simp [dt, edgeForce, vt]; linarith)

theorem edge_sum (s r : ℝ) {k : Fin 7} (hk : k = 0 ∨ k = 6) : ∑ i ∈ ({k, 1, 2, 3} : Finset (Fin 7)), edgeForce s r i = 0 := by
  rcases hk with rfl | rfl <;> (ext l; fin_cases l <;> simp [edgeForce] <;> ring)

theorem edge_torque {g s r : ℝ} {k : Fin 7} (hk : k = 0 ∧ s = 1 - g ∨ k = 6 ∧ s = -g) (hr : r = -(z + 2 * x * g - g)) :
    ∑ i ∈ ({k, 1, 2, 3} : Finset (Fin 7)), cr (vt x z i) (cog g (edgeForce s r i)) = 0 := by
  subst hr
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (ext l; fin_cases l <;> simp [edgeForce, cr, cog, vt] <;> ring)

/-- **The view along the edge `p 0` is rigid to first order.** One of the two vertices `p 0`, `0` with the same shadow does not move outward, and for each of
them there is a system of forces. -/
theorem rigidAt_edge (h : Sym g p) (R : Rough x z g) (hg : g < 0) : RigidAt (pts x z p) (comb p ![1, 0, 0]) := by
  intro ω τ hω
  by_contra hcon
  push Not at hcon
  have R' := R
  obtain ⟨a, b, c, d, e, f⟩ := R'
  obtain ⟨r0, r1⟩ := R.r_bd
  have κ : 0 < (1 - g) * (1 + 2 * g) := mul_pos (by linarith only [hg, e]) (by linarith only [hg, e])
  obtain ⟨r, hr⟩ : ∃ r, r = -(z + 2 * x * g - g) := ⟨_, rfl⟩
  rw [← hr] at r0 r1
  have orth : ∀ s i, ⟪comb p (cog g (edgeForce s r i)), comb p ![1, 0, 0]⟫ = 0 := by
    intro s i
    rw [inner_cog h]
    have : dt (edgeForce s r i) ![1, 0, 0] = 0 := by fin_cases i <;> simp [edgeForce, dt]
    rw [this, mul_zero]
  -- a system of forces in balance
  have key : ∀ s : ℝ, ∀ k : Fin 7, (k = 0 ∧ s = 1 - g ∨ k = 6 ∧ s = -g) → ⟪comb p (cog g (edgeForce s r k)), cross ω (pts x z p k) + τ⟫ ≤ 0 → False := by
    intro s k hk hle
    have s0 : 0 < s := by rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> linarith
    have st := fun i (hi : i ∈ ({1, 2, 3} : Finset (Fin 7))) => TriakisTetrahedron.still_of_extreme hcon (orth s i) (i := i) fun j hj => by
      rw [pts, pts, inner_cog h, inner_cog h]
      exact mul_lt_mul_of_pos_left (edge_strict R s0 r0 (by linarith only [hg, e, r1]) i hi j hj) κ
    have w := work_zero (v := pts x z p) (F := fun i => comb p (cog g (edgeForce s r i))) (I := {k, 1, 2, 3}) (ω := ω) (τ := τ)
      (by rw [comb_sum, cog_sum, edge_sum s r (hk.imp And.left And.left)]; simp [comb, cog])
      (by simp only [pts, cross_comb]; rw [dual_sum, edge_torque hk hr]; simp [dual])
      (fun i hi => by
        rcases mem_insert.1 hi with rfl | hi
        · exact hle
        · exact (st i hi).1)
    have still := fun i (hi : i ∈ ({1, 2, 3} : Finset (Fin 7))) => (st i hi).2 (w i (mem_insert_of_mem hi))
    refine hω (TriakisTetrahedron.eq_zero_of_still (still 1 (by simp)) (still 3 (by simp)) (still 2 (by simp)) ?_ fun h0 => ?_)
    · rw [pts, pts, ← comb_sub, inner_comb h]
      have : (1 - g) * dt (vt x z 3 - vt x z 1) ![1, 0, 0] + g * (((vt x z 3 - vt x z 1) 0 + (vt x z 3 - vt x z 1) 1 + (vt x z 3 - vt x z 1) 2) *
          ((![1, 0, 0] : Fin 3 → ℝ) 0 + (![1, 0, 0] : Fin 3 → ℝ) 1 + (![1, 0, 0] : Fin 3 → ℝ) 2)) = -r := by
        rw [hr]; simp [dt, vt]; ring
      rw [this]; linarith only [hg, e, r1]
    · have h1 := inner_dual p (cr (vt x z 3 - vt x z 1) (vt x z 2 - vt x z 1)) ![0, -1, 0]
      rw [← cross_comb, comb_sub, comb_sub] at h1
      change ⟪cross (pts x z p 3 - pts x z p 1) (pts x z p 2 - pts x z p 1), _⟫ = _ at h1
      rw [h0, inner_zero_left] at h1
      refine mul_ne_zero (dtm_ne h (by linarith only [hg, e]) (by linarith only [hg, e])) ?_ h1.symm
      simp [dt, cr, vt]; linarith only [hg, c, e]
  -- one of the two vertices does not move outward
  obtain ⟨k, k1, k2⟩ := hcon _ (orth 0 0)
  have hk : k = 0 ∨ k = 6 := by
    by_contra h06
    push Not at h06
    have h1 := k1 6
    rw [pts, pts, inner_cog h, inner_cog h] at h1
    have h2 := mul_neg_of_pos_of_neg κ (edge_double (s := 0) R (by linarith only [hg, e, r1] : r < 0) k h06.1 h06.2)
    have h3 : dt (edgeForce 0 r 0) (vt x z 6) = 0 := by simp [dt, vt]
    rw [h3] at h1
    linarith only [h1, h2]
  rcases hk with rfl | rfl
  · exact key (1 - g) 0 (Or.inl ⟨rfl, rfl⟩) k2
  · exact key (-g) 6 (Or.inr ⟨rfl, rfl⟩) k2

/-! ### All views -/

variable {G G' : (Fin 3 → ℝ) → Prop} {X Y Z D : Fin 3 → ℝ}

theorem On1.mono (f : ∀ u, G u → G' u) (h : On1 G X) : On1 G' X := fun l hl => f _ (h l hl)
theorem On2.mono (f : ∀ u, G u → G' u) (h : On2 G X Y) : On2 G' X Y := fun l m hl hm => f _ (h l m hl hm)
theorem On3.mono (f : ∀ u, G u → G' u) (h : On3 G X Y Z) : On3 G' X Y Z := fun l m n hl hm hn => f _ (h l m n hl hm hn)

theorem Systems.mono {O A K N Q R W Z H U C B M P : Fin 3 → ℝ} (f : ∀ u, G u → G' u) (h : Systems G O A K N Q R W Z H U C B M P) :
    Systems G' O A K N Q R W Z H U C B M P :=
  ⟨(And.imp (On2.mono f) (And.imp (On2.mono f) (On3.mono f))) h.ABC,
   (And.imp (On2.mono f) (On3.mono f)) h.ACZ,
   (And.imp (On1.mono f) (And.imp (On1.mono f) (And.imp (On2.mono f) (And.imp (On2.mono f) (And.imp (On2.mono f) (On3.mono f)))))) h.AHZ,
   (And.imp (On1.mono f) (And.imp (On1.mono f) (And.imp (On2.mono f) (And.imp (On2.mono f) (And.imp (On2.mono f) (On3.mono f)))))) h.APB,
   (On3.mono f) h.BNC,
   (And.imp (On1.mono f) (And.imp (On2.mono f) (And.imp (On2.mono f) (On3.mono f)))) h.HZU,
   (And.imp (On2.mono f) (And.imp (On2.mono f) (On3.mono f))) h.MKZ,
   (On3.mono f) h.MZC,
   (And.imp (On1.mono f) (And.imp (On1.mono f) (And.imp (On2.mono f) (And.imp (On2.mono f) (And.imp (On2.mono f) (On3.mono f)))))) h.NMC,
   (And.imp (On1.mono f) (And.imp (On2.mono f) (And.imp (On2.mono f) (On3.mono f)))) h.NRM,
   (And.imp (On1.mono f) (And.imp (On2.mono f) (And.imp (On2.mono f) (On3.mono f)))) h.OHU,
   (And.imp (On2.mono f) (And.imp (On2.mono f) (On3.mono f))) h.PNB,
   (And.imp (On1.mono f) (And.imp (On2.mono f) (On3.mono f))) h.PQN,
   (On2.mono f) h.QN,
   (And.imp (On1.mono f) (And.imp (On1.mono f) (And.imp (On2.mono f) (And.imp (On2.mono f) (On3.mono f))))) h.WKU,
   (And.imp (On2.mono f) (And.imp (On2.mono f) (On3.mono f))) h.ZWU⟩

theorem On2.swap (h : On2 G X Y) : On2 G Y X := fun l m hl hm => by rw [add_comm]; exact h m l hm hl

/-- An open plane angle, cut by a ray. -/
theorem On2.join {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (e : s • D = a • X + b • Y) (h0 : On1 G D) (h1 : On2 G X D) (h2 : On2 G D Y) : On2 G X Y := by
  intro l m hl hm
  have eD : D = (a / s) • X + (b / s) • Y := by
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← e, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  rcases lt_trichotomy (m * a) (l * b) with h | h | h
  · convert h1 (l - m * a / b) (m * s / b) (by rw [sub_pos, div_lt_iff₀ hb]; exact h) (by positivity) using 1
    rw [eD]; ext i; simp; field_simp; ring
  · convert h0 (m * s / b) (by positivity) using 1
    have : l = m * a / b := by rw [eq_div_iff hb.ne', h]
    rw [eD, this]; ext i; simp; field_simp
  · convert h2 (l * s / a) (m - l * b / a) (by positivity) (by rw [sub_pos, div_lt_iff₀ ha]; exact h) using 1
    rw [eD]; ext i; simp; field_simp; ring

/-- A closed cone is made of its open faces. -/
theorem tri_of_on (h0 : G 0) (hX : On1 G X) (hY : On1 G Y) (hZ : On1 G Z) (hXY : On2 G X Y) (hYZ : On2 G Y Z) (hXZ : On2 G X Z) (h : On3 G X Y Z) :
    Tri G X Y Z := by
  intro l m n hl hm hn
  rcases hl.eq_or_lt with rfl | hl <;> rcases hm.eq_or_lt with rfl | hm <;> rcases hn.eq_or_lt with rfl | hn <;>
    try simp only [zero_smul, zero_add, add_zero]
  exacts [h0, hZ n hn, hY m hm, hYZ m n hm hn, hX l hl, hXZ l n hl hn, hXY l m hl hm, h l m n hl hm hn]

/-- The property `G` holds on the whole cone, if it holds on the 55 open cones and at `(1,0,0)` and `(1,0,-1)`. -/
theorem tri_of_systems (hz : 0 < z) (hx : x < 1) (h : 1 / 2 < x - z) (hW : 14 * z < 9 * (2 * x - 1)) (S : SystemsAt G x z) (h0 : G 0)
    (hA : On1 G ![1, 0, 0]) (hN : On1 G ![1, 0, -1]) : Tri G ![1, 1, 1] ![2, -1, -1] ![1, 1, -2] := by
  obtain ⟨⟨AC, BC, ABC⟩, ⟨CZ, ACZ⟩, ⟨H, Z, AH, AZ, HZ, AHZ⟩, ⟨P, B, AP, AB, PB, APB⟩, BNC, ⟨U, HU, ZU, HZU⟩, ⟨MK, MZ, MKZ⟩, MZC, ⟨M, C, NM, NC, MC, NMC⟩,
    ⟨R, NR, RM, NRM⟩, ⟨O, OH, OU, OHU⟩, ⟨PN, NB, PNB⟩, ⟨Q, PQ, PQN⟩, QN, ⟨W, K, WK, KU, WKU⟩, ⟨ZW, WU, ZWU⟩⟩ := S
  have KZ : On2 G ![1, 1, 0] ![2 * x - 1, z, 0] := by
    refine On2.join (D := ![14, 9, 0]) (s := 2 * x - 1 - z) (a := 9 * (2 * x - 1) - 14 * z) (b := 5) (by linarith) (by linarith) (by norm_num) ?_ W WK.swap ZW.swap
    ext i; fin_cases i <;> simp <;> ring
  exact cover hz hx h hW rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (tri_of_on h0 hA H Z AH HZ AZ AHZ) (tri_of_on h0 H Z U HZ ZU HU HZU) (tri_of_on h0 Z W U ZW WU ZU ZWU) (tri_of_on h0 W K U WK KU WU WKU)
    (tri_of_on h0 O H U OH HU OU OHU) (tri_of_on h0 B hN C NB.swap NC BC BNC) (tri_of_on h0 hA B C AB BC AC ABC) (tri_of_on h0 hA C Z AC CZ AZ ACZ)
    (tri_of_on h0 hN R M NR RM NM NRM) (tri_of_on h0 hN M C NM MC NC NMC) (tri_of_on h0 M K Z MK KZ MZ MKZ) (tri_of_on h0 M Z C MZ CZ.swap MC MZC)
    (tri_of_on h0 P Q hN PQ QN PN PQN) (tri_of_on h0 P hN B PN NB PB PNB) (tri_of_on h0 hA P B AP PB AB APB)

/-- Up to the order, the coefficients are decreasing. -/
theorem exists_sorted (c : Fin 3 → ℝ) : ∃ π : Equiv.Perm (Fin 3), c (π 1) ≤ c (π 0) ∧ c (π 2) ≤ c (π 1) := by
  refine ⟨Fin.revPerm.trans (Tuple.sort c), ?_, ?_⟩
  · exact Tuple.monotone_sort c (by decide : Fin.rev (1 : Fin 3) ≤ Fin.rev 0)
  · exact Tuple.monotone_sort c (by decide : Fin.rev (2 : Fin 3) ≤ Fin.rev 1)

theorem comb_perm (p : Fin 3 → ℝ³) (c : Fin 3 → ℝ) (π : Equiv.Perm (Fin 3)) : comb (p ∘ π) (c ∘ π) = comb p c := Equiv.sum_comp π fun i => c i • p i

theorem rigidAt_perm {u : ℝ³} (π : Equiv.Perm (Fin 3)) (h : RigidAt (cap x z (p ∘ π)) u) : RigidAt (cap x z p) u :=
  h.range (cap_perm' x z p π) (cap_perm x z p π)

/-- **If the 55 cones are loaded, then all views except the normals of the mirrors are rigid to first order.** -/
theorem rigidAt_of_systems (h : Sym g p) (R : Rough x z g) (hg : g < 0) (h2 : 1 / 2 < x - z) (hW : 14 * z < 9 * (2 * x - 1)) (S : SystemsAt (Loaded x z g) x z) {u : ℝ³}
    (hu : u ≠ 0) (hM : ¬ MirrorNormal p u) : RigidAt (cap x z p) u := by
  have g0 : -(1 / 2) < g := by linarith [R.g0]
  have g1 : g < 1 := by linarith only [hg, g0]
  -- for coefficients in decreasing order with a sum `≥ 0`
  have key : ∀ c : Fin 3 → ℝ, comb p c ≠ 0 → ¬ MirrorNormal p (comb p c) → 0 ≤ c 0 + c 1 + c 2 → RigidAt (cap x z p) (comb p c) := by
    intro c hc hcM hsum
    obtain ⟨π, s1, s2⟩ := exists_sorted c
    refine rigidAt_perm π ?_
    have hq := h.perm π
    rw [← comb_perm p c π] at hc ⊢
    have T := tri_of_systems (G := fun u => u = 0 ∨ (∃ k : ℝ, u = k • ![1, 0, 0]) ∨ (∃ k : ℝ, u = k • ![1, 0, -1]) ∨ Loaded x z g u) (by linarith [R.z0])
      (by linarith [R.x1]) h2 hW (Systems.mono (fun u hu => Or.inr (Or.inr (Or.inr hu))) S) (Or.inl rfl) (fun l _ => Or.inr (Or.inl ⟨l, rfl⟩))
      (fun l _ => Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))
    have hs : c (π 0) + c (π 1) + c (π 2) = c 0 + c 1 + c 2 := by
      rw [← Fin.sum_univ_three fun i => c (π i), Equiv.sum_comp π c, Fin.sum_univ_three]
    have e : c ∘ π = ((c 0 + c 1 + c 2) / 3) • ![1, 1, 1] + ((c (π 0) - c (π 1)) / 3) • ![2, -1, -1] + ((c (π 1) - c (π 2)) / 3) • ![1, 1, -2] := by
      rw [← hs]; ext i; fin_cases i <;> simp <;> ring
    have T' := T _ _ _ (by linarith only [hsum] : 0 ≤ (c 0 + c 1 + c 2) / 3) (by linarith only [s1] : 0 ≤ (c (π 0) - c (π 1)) / 3)
      (by linarith only [s2] : 0 ≤ (c (π 1) - c (π 2)) / 3)
    rw [← e] at T'
    rcases T' with h3 | ⟨k, h3⟩ | ⟨k, h3⟩ | h3
    · exact absurd (by rw [h3]; simp [comb]) hc
    · rw [h3, comb_smul]
      exact rigidAt_cap ((rigidAt_edge hq R hg).smul k)
    · refine absurd ⟨π 0, π 2, fun h4 => by simpa using π.injective h4, k, ?_⟩ hcM
      rw [← comb_perm p c π, h3, comb_smul, comb_eq]; simp [sub_eq_add_neg]
    · exact rigidAt_cap (rigidAt_of_loaded hq g0 g1 hc h3)
  obtain ⟨c, rfl⟩ := exists_comb h g0 g1 u
  rcases le_total 0 (c 0 + c 1 + c 2) with hs | hs
  · exact key c hu hM hs
  · have e : comb p c = (-1 : ℝ) • comb p ((-1 : ℝ) • c) := by rw [comb_smul, smul_smul]; simp
    rw [e]
    refine (key _ (fun h3 => hu (by rw [e, h3, smul_zero])) (fun ⟨i, j, hij, k, hk⟩ => hM ⟨i, j, hij, -k, ?_⟩) ?_).smul _
    · simp only [Pi.smul_apply, smul_eq_mul]; linarith
    · rw [e, hk]; module

end ThreefoldRigid
