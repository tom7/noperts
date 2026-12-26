module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
public import Compact.Solid

@[expose] public section

/-!
# Poses, passages and fits

A pose is a view `n` (the direction of the projection) and a relative rotation, given by a quaternion `q₀ + u` of any length. Everything here is about vectors in
`Fin 3 → ℝ`; no shadows and no topology. The vertices `V j` are real; `Solid.vert` are those of a solid with integer vertices.

In terms of support functions, the inner shadow is inside the outer one if some translation `τ` has this property: in each direction `d ≠ 0` perpendicular to the view, each
inner vertex is below some outer vertex. If it is strictly below, the pose is a passage (`Passage`); if not, it is a fit, perhaps with contact (`Fits`). Only one direction of
this is needed: see `Shadow.lean`.
-/

namespace Compact

open scoped Matrix

/-- An integer point, as a real vector. -/
def vec (v : Pt) : Fin 3 → ℝ := ![v.1, v.2.1, v.2.2]

theorem vec_apply (v : Pt) (i : Fin 3) : vec v i = (coord i v : ℝ) := by fin_cases i <;> rfl

/-- The vertices of a solid. -/
def Solid.vert (P : Solid) (j : Fin P.pts.length) : Fin 3 → ℝ := vec P.pts[j]

theorem Solid.mem_vert {P : Solid} {v : Pt} (h : v ∈ P.pts) : ∃ j, P.vert j = vec v := by
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp h
  exact ⟨j, congrArg vec hj⟩

instance (P : Solid) : Nonempty (Fin P.pts.length) := ⟨⟨0, List.length_pos_iff.mpr P.pts_ne⟩⟩

/-- The squared length of the quaternion. -/
def qsq (q₀ : ℝ) (u : Fin 3 → ℝ) : ℝ := q₀ ^ 2 + u ⬝ᵥ u

/-- The rotation with the quaternion `q₀ + u`, times `qsq q₀ u`. -/
def turn (q₀ : ℝ) (u x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (q₀ ^ 2 - u ⬝ᵥ u) • x + (2 * (u ⬝ᵥ x)) • u + (2 * q₀) • (u ⨯₃ x)

section
variable {J : Type*}

/-- Some translation puts the inner shadow inside the outer shadow (seen along `n`), where `r` compares the heights: `<` or `≤`. -/
def Inside (r : ℝ → ℝ → Prop) (V : J → Fin 3 → ℝ) (n : Fin 3 → ℝ) (q₀ : ℝ) (u : Fin 3 → ℝ) : Prop :=
  ∃ τ : Fin 3 → ℝ, ∀ d : Fin 3 → ℝ, d ⬝ᵥ n = 0 → d ≠ 0 → ∀ i, ∃ j, r (d ⬝ᵥ turn q₀ u (V i) + d ⬝ᵥ τ) (qsq q₀ u * (d ⬝ᵥ V j))

/-- The inner shadow fits strictly inside the outer shadow. -/
abbrev Passage (V : J → Fin 3 → ℝ) := Inside (· < ·) V

/-- The inner shadow fits into the outer shadow; the outlines may touch. -/
abbrev Fits (V : J → Fin 3 → ℝ) := Inside (· ≤ ·) V

variable {V : J → Fin 3 → ℝ} {n : Fin 3 → ℝ} {q₀ : ℝ} {u : Fin 3 → ℝ}

theorem Passage.fits (h : Passage V n q₀ u) : Fits V n q₀ u :=
  h.imp fun _ h d hd hd0 i => (h d hd hd0 i).imp fun _ => le_of_lt

/-- The pose is not a passage. -/
def Good (V : J → Fin 3 → ℝ) (n : Fin 3 → ℝ) (q₀ : ℝ) (u : Fin 3 → ℝ) : Prop := ¬ Passage V n q₀ u

/-- View and quaternion can be multiplied by numbers. -/
theorem good_of_scale {c k : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) (h : Good V (c • n) (k * q₀) (k • u)) : Good V n q₀ u := by
  rintro ⟨τ, hτ⟩
  refine h ⟨(k ^ 2) • τ, fun d hd hd0 i => ?_⟩
  have hd' : d ⬝ᵥ n = 0 := by
    rw [dotProduct_smul, smul_eq_mul] at hd; exact (mul_eq_zero.mp hd).resolve_left hc
  obtain ⟨j, hj⟩ := hτ d hd' hd0 i
  refine ⟨j, ?_⟩
  have e1 : turn (k * q₀) (k • u) (V i) = (k ^ 2) • turn q₀ u (V i) := by
    funext j
    simp only [turn, smul_dotProduct, dotProduct_smul, map_smul, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : qsq (k * q₀) (k • u) = k ^ 2 * qsq q₀ u := by
    unfold qsq; simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  simp only [e1, e2, dotProduct_smul, smul_eq_mul, ← mul_add, mul_assoc]
  exact mul_lt_mul_of_pos_left hj (by positivity)

end

/-! ### The cell, for solids with all permutations of the coordinates as symmetries -/

/-- The normals of the three mirrors. -/
def mir : Fin 3 → Fin 3 → ℝ := ![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]]

/-- The cell of relative rotations at the view `n`: no other representative of the pose has a larger trace. -/
structure Cell (n : Fin 3 → ℝ) (q₀ : ℝ) (u : Fin 3 → ℝ) : Prop where
  sum : |u 0 + u 1 + u 2| ≤ |q₀|
  mirror : ∀ i, (q₀ * (n ⬝ᵥ mir i) + u ⬝ᵥ (mir i ⨯₃ n)) ^ 2 ≤ 2 * q₀ ^ 2 * (n ⬝ᵥ n)

theorem Cell.scale {n : Fin 3 → ℝ} {q₀ : ℝ} {u : Fin 3 → ℝ} (h : Cell n q₀ u) {c k : ℝ} (hk : 0 ≤ k) : Cell (c • n) (k * q₀) (k • u) := by
  refine ⟨?_, fun i => ?_⟩
  · have := mul_le_mul_of_nonneg_left h.sum hk
    rw [abs_mul, abs_of_nonneg hk]
    refine le_of_eq_of_le ?_ this
    rw [← abs_of_nonneg hk, ← abs_mul, abs_of_nonneg hk]; simp only [Pi.smul_apply, smul_eq_mul]; congr 1; ring
  · have := mul_le_mul_of_nonneg_left (h.mirror i) (sq_nonneg (c * k))
    simp only [smul_dotProduct, dotProduct_smul, map_smul, smul_eq_mul]
    refine le_of_eq_of_le ?_ (this.trans_eq ?_) <;> ring

/-- The poses that a cover treats. The view is `(1, p, q)` with `p` and `q` in `[-1, 1]`. If the symmetries are used (`sym`), then also `q ≤ p`, and the rotation is in the cell. -/
def InDomain (sym : Bool) (p q q₀ : ℝ) (u : Fin 3 → ℝ) : Prop := sym = true → q ≤ p ∧ Cell ![1, p, q] q₀ u

/-! ### The charts for the quaternion

One coordinate of `(t, u)` is the large one, `e`: in chart 0 it is `t`, in chart `i + 1` it is `u i`. The others are `x`, `y`, `z`; in chart `i + 1` the one at the place `i` is `t`. -/

section
variable {α : Type*}

/-- The scalar part in chart `c`. -/
def tq (c : ℕ) (e x y z : α) : α := match c with | 0 => e | 1 => x | 2 => y | _ => z
/-- The coordinates of the vector part in chart `c`. -/
def uq (c : ℕ) (e x y z : α) (i : ℕ) : α := match i with | 0 => if c = 1 then e else x | 1 => if c = 2 then e else y | _ => if c = 3 then e else z
/-- The vector part in chart `c`. -/
def uv (c : ℕ) (e x y z : α) : Fin 3 → α := fun i => uq c e x y z i
end

end Compact

end
