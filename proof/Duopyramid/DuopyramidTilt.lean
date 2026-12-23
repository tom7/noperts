module

public import Duopyramid.DuopyramidMatrix

/-!
# Inclination of the outer viewing line

Two explicit orthonormal screen directions send the two triangles to
concentric circles. Equal radii preclude strict containment. In general
the difference of squared radii controls the cost of an enlargement.
-/

@[expose] public section

namespace TriangularDuopyramid

open scoped RealInnerProductSpace Matrix Topology
open NopertND

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Rot" => Matrix (Fin 4) (Fin 4) ℝ

noncomputable def axis (R : Rot) : E4 := WithLp.toLp 2 (R 3)

noncomputable def tiltA (u : E4) : ℝ := u 0 ^ 2 + u 1 ^ 2
noncomputable def tiltB (u : E4) : ℝ := u 2 ^ 2 + u 3 ^ 2

def EqualTilt (R : Rot) : Prop := tiltA (axis R) = tiltB (axis R)

noncomputable def first (u : E4) : E4 :=
  WithLp.toLp 2 ![-u 2, u 3, u 0, -u 1]

noncomputable def second (u : E4) : E4 :=
  WithLp.toLp 2 ![-u 3, -u 2, u 1, u 0]

theorem tilt_sum {R : Rot} (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    tiltA (axis R) + tiltB (axis R) = 1 := by
  have h : R * Rᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hr).1
  have h3 := congrArg (fun M : Rot => M 3 3) h
  simp [Matrix.mul_apply, Fin.sum_univ_four] at h3
  simp [tiltA, tiltB, axis, sq, ← add_assoc, h3]

theorem screen_inner {R : Rot} (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    {x : E4} (hx : ⟪axis R, x⟫ = 0) (z : E4) :
    ⟪view R x, view R z⟫ = ⟪x, z⟫ := by
  have h : Rᵀ * R = 1 := mul_eq_one_comm.mp
    ((Matrix.mem_orthogonalGroup_iff _ _).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hr).1)
  have last : R.toEuclideanLin x 3 = 0 := by
    simpa [axis, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]
      using hx
  have dot (a b : E4) : ⟪a, b⟫ = a.ofLp ⬝ᵥ b.ofLp := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have iso : ⟪R.toEuclideanLin x, R.toEuclideanLin z⟫ = ⟪x, z⟫ := by
    rw [dot, dot, Matrix.toLpLin_apply, Matrix.toLpLin_apply]
    change (R *ᵥ x.ofLp) ⬝ᵥ (R *ᵥ z.ofLp) = _
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h,
      Matrix.one_mulVec]
  rw [← iso]
  simp only [view, LinearMap.comp_apply, PiLp.inner_apply,
    Fin.sum_univ_four, last, inner_zero_left, add_zero]
  exact Fin.sum_univ_three _

theorem perpendicular (u : E4) :
    ⟪u, first u⟫ = 0 ∧ ⟪u, second u⟫ = 0 ∧ ⟪first u, second u⟫ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, first, second]
  constructor
  · ring
  · constructor <;> ring

theorem unit_pair {R : Rot} (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    let x := view R (first (axis R))
    let y := view R (second (axis R))
    ⟪x, x⟫ = 1 ∧ ⟪y, y⟫ = 1 ∧ ⟪x, y⟫ = 0 := by
  obtain ⟨hx, hy, hxy⟩ := perpendicular (axis R)
  dsimp only
  rw [screen_inner hr hx, screen_inner hr hy, screen_inner hr hx, hxy]
  have ht := tilt_sum hr
  unfold tiltA tiltB at ht
  simp only [PiLp.inner_apply, Fin.sum_univ_four, first, second, RCLike.inner_apply,
    conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> norm_num <;> linarith

theorem circles {R : Rot} (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (j : Fin 6) :
    scoresOf R (view R (first (axis R))) j ^ 2 +
    scoresOf R (view R (second (axis R))) j ^ 2 =
      if j.val < 3 then 4 * tiltB (axis R) else 4 * tiltA (axis R) := by
  obtain ⟨hx, hy, _⟩ := perpendicular (axis R)
  change ⟪view R _, view R (vertex j)⟫ ^ 2 + ⟪view R _, view R (vertex j)⟫ ^ 2 = _
  rw [screen_inner hr hx, screen_inner hr hy]
  generalize axis R = u
  fin_cases j <;>
    simp [vertex, first, second, tiltA, tiltB, PiLp.inner_apply, Fin.sum_univ_four] <;>
    ring_nf <;> rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] <;> ring

/-- Total weight put on the first triple by the six convex combinations. -/
noncomputable def massA (P : Weights) : ℝ :=
  ∑ j : Fin 6, if j.val < 3 then ∑ i, P i j else 0

noncomputable def mixing (P : Weights) (v : Scores) : ℝ :=
  ∑ i, ∑ j, P i j * (v j - (P *ᵥ v) i)^2

theorem mixing_nonneg {P : Weights} (hp : Stochastic P) (v : Scores) :
    0 ≤ mixing P v :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hp.1 i j) (sq_nonneg _)

private theorem account {P : Weights} {R : Rot} {s : ℝ} {t : E3}
    (hp : Stochastic P) (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (he : Expands P (scoresOf R).range (s ^ 2))
    (hb : ∀ x : E3, Balanced (shift (P *ᵥ scoresOf R x) ⟪x, t⟫))
    (x : E3) (hx : ⟪x, x⟫ = 1) :
    ∑ j, ((∑ i, P i j) - 1) * (scoresOf R x j)^2 =
      6 * (s^2 - 1) + 6 * ⟪x, t⟫^2 + mixing P (scoresOf R x) := by
  obtain ⟨_, b, h, eq⟩ := he _ (LinearMap.mem_range_self _ x)
  have e : b = ⟪x, t⟫ := by
    have h₁ := h.1
    have h₂ := (hb x).1
    unfold shift at h₁ h₂
    linarith
  subst b
  have en : energy (scoresOf R x) = 6 * ⟪x, x⟫ := shadow_frame R hr x
  rw [column_identity hp _ _ (hb x), eq, en, hx]
  unfold mixing
  ring

/-- Exact accounting. The left side pays for scale, translation and mixing. -/
theorem tilt_identity {P : Weights} {R : Rot} {s : ℝ} {t : E3}
    (hp : Stochastic P) (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (he : Expands P (scoresOf R).range (s ^ 2))
    (hb : ∀ x : E3, Balanced (shift (P *ᵥ scoresOf R x) ⟪x, t⟫)) :
    let x := view R (first (axis R))
    let y := view R (second (axis R))
    4 * (tiltB (axis R) - tiltA (axis R)) * (massA P - 3) =
      12 * (s^2 - 1) + 6 * (⟪x, t⟫^2 + ⟪y, t⟫^2) +
        mixing P (scoresOf R x) + mixing P (scoresOf R y) := by
  intro x y
  obtain ⟨hx, hy, _⟩ := unit_pair hr
  have ax := account hp hr he hb x hx
  have ay := account hp hr he hb y hy
  have e := congrArg₂ (· + ·) ax ay
  rw [← Finset.sum_add_distrib] at e
  simp only [← mul_add, x, y, circles hr] at e
  have total : ∑ j, ∑ i, P i j = 6 := by
    rw [Finset.sum_comm]
    simp [hp.2]
  unfold massA
  simp only [Fin.sum_univ_six] at total e ⊢
  norm_num at e ⊢
  unfold x y
  linarith only [e, congrArg (fun a => tiltA (axis R) * a) total]

theorem tilt_budget {P : Weights} {R : Rot} {s : ℝ} {t : E3}
    (hp : Stochastic P) (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (he : Expands P (scoresOf R).range (s ^ 2))
    (hb : ∀ x : E3, Balanced (shift (P *ᵥ scoresOf R x) ⟪x, t⟫)) :
    let x := view R (first (axis R))
    let y := view R (second (axis R))
    12 * (s^2 - 1) + 6 * (⟪x, t⟫^2 + ⟪y, t⟫^2) ≤
      4 * (tiltB (axis R) - tiltA (axis R)) * (massA P - 3) := by
  intro x y
  rw [tilt_identity hp hr he hb]
  exact le_trans (le_add_of_nonneg_right (mixing_nonneg hp _))
    (le_add_of_nonneg_right (mixing_nonneg hp _))

theorem mass_direction {P : Weights} {R : Rot} {s : ℝ} {t : E3}
    (hp : Stochastic P) (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (he : Expands P (scoresOf R).range (s ^ 2))
    (hb : ∀ x : E3, Balanced (shift (P *ᵥ scoresOf R x) ⟪x, t⟫))
    (hs : 1 < s) :
    0 < (tiltB (axis R) - tiltA (axis R)) * (massA P - 3) := by
  have h := tilt_budget hp hr he hb
  dsimp only at h
  nlinarith [sq_nonneg ⟪view R (first (axis R)), t⟫,
    sq_nonneg ⟪view R (second (axis R)), t⟫]

theorem bound_of_equal_tilt {R : Rot} (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (ht : EqualTilt R) {s : ℝ} {t : E3} {p : Fin 6 → E3}
    (hc : Configuration R s t p) : s ≤ 1 := by
  obtain ⟨P, hp, he, hb⟩ := matrix_of_configuration hr hc
  by_contra! hs
  have h := mass_direction hp hr he hb hs
  unfold EqualTilt at ht
  rw [ht, sub_self, zero_mul] at h
  exact lt_irrefl _ h

theorem no_equal_tilt_passage {I R : Rot}
    (hi : I ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (ht : EqualTilt R) (t : E3)
    (h : ∀ i, t + view I (vertex i) ∈ interior (shadow R)) : False := by
  have near : ∀ᶠ s : ℝ in 𝓝[>] 1, ∀ i, t + s • view I (vertex i) ∈ shadow R := by
    refine Filter.eventually_all.mpr fun i => ?_
    have hc : Continuous (fun s : ℝ => t + s • view I (vertex i)) := by fun_prop
    exact (hc.continuousAt.mono_left nhdsWithin_le_nhds)
      (mem_interior_iff_mem_nhds.mp (by simpa using h i))
  obtain ⟨s, hs, hin⟩ :=
    (near.and (Filter.eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  apply (show 1 < s from hin).not_ge
  apply bound_of_equal_tilt hr ht (t := t) (p := fun i => s • view I (vertex i))
  refine ⟨hs, ?_, ?_, ?_⟩
  · rw [← smul_add, ← smul_add, ← map_add, ← map_add, centers.1, map_zero, smul_zero]
  · rw [← smul_add, ← smul_add, ← map_add, ← map_add, centers.2, map_zero, smul_zero]
  · intro z
    simp only [real_inner_smul_right, mul_pow, ← Finset.mul_sum, shadow_frame I hi]
    ring
end TriangularDuopyramid
