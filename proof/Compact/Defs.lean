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
this is needed: see `Shadow.lean`. A pose is good (`Good`) if it is no fit, or the identity.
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

/-- The solid with the vertices `V` is between the lists of `P`: its vertices are the same combination of the vertices in the lists, with weights that aren't negative and not
all 0. Their sum can be any number, because the size of a solid doesn't matter. -/
def Solid.Between (P : Solid) (V : Fin P.pts.length → Fin 3 → ℝ) : Prop :=
  ∃ w : Fin P.lists.length → ℝ, (∀ k, 0 ≤ w k) ∧ 0 < ∑ k, w k ∧ ∀ j, V j = ∑ k, w k • vec (pick P.lists[k] j)

theorem Solid.vert_eq (P : Solid) (j : Fin P.pts.length) : P.vert j = vec (pick P.pts j) := by
  have e : min (j : ℕ) (P.pts.length - 1) = j := by have := j.2; omega
  rw [pick_eq _ P.pts_ne]
  simp only [e]
  rfl

/-- The solid itself. -/
theorem Solid.between_vert (P : Solid) : P.Between P.vert := by
  have h : 0 < P.lists.length := Nat.succ_pos _
  refine ⟨fun k => if k = ⟨0, h⟩ then 1 else 0, fun k => by dsimp only; split <;> norm_num, by simp, fun j => ?_⟩
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact P.vert_eq j

instance (P : Solid) : Nonempty (Fin P.pts.length) := ⟨⟨0, List.length_pos_iff.mpr P.pts_ne⟩⟩

/-- The squared length of the quaternion. -/
def qsq (q₀ : ℝ) (u : Fin 3 → ℝ) : ℝ := q₀ ^ 2 + u ⬝ᵥ u

theorem qsq_nonneg (q₀ : ℝ) (u : Fin 3 → ℝ) : 0 ≤ qsq q₀ u := by
  unfold qsq
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg q₀, mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2)]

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

theorem Inside.fits {r : ℝ → ℝ → Prop} (hr : ∀ {a b}, r a b → a ≤ b) (h : Inside r V n q₀ u) : Fits V n q₀ u :=
  h.imp fun _ h d hd hd0 i => (h d hd hd0 i).imp fun _ => hr

/-- The pose is not a fit, not even with contact, unless the rotation is the identity. So it isn't a passage (`Good.not_passage`). -/
def Good (V : J → Fin 3 → ℝ) (n : Fin 3 → ℝ) (q₀ : ℝ) (u : Fin 3 → ℝ) : Prop := Fits V n q₀ u → u = 0

/-- The identity isn't a passage: a vertex that is extreme in the direction `d` doesn't move, for `d` and for `-d`. -/
theorem not_passage_identity [Finite J] [Nonempty J] (n : Fin 3 → ℝ) (q₀ : ℝ) : ¬ Passage V n q₀ 0 := by
  rintro ⟨τ, h⟩
  have key : ∀ d : Fin 3 → ℝ, d ⬝ᵥ n = 0 → d ≠ 0 → d ⬝ᵥ τ < 0 := by
    intro d hn hd
    obtain ⟨i, hi⟩ := Finite.exists_max fun j => d ⬝ᵥ V j
    obtain ⟨j, hj⟩ := h d hn hd i
    have := mul_le_mul_of_nonneg_left (hi j) (sq_nonneg q₀)
    simp only [turn, qsq, zero_dotProduct, dotProduct_zero, map_zero, LinearMap.zero_apply, mul_zero, sub_zero, add_zero, smul_zero, dotProduct_smul, smul_eq_mul] at hj this
    linarith
  obtain ⟨d, hn, hd⟩ : ∃ d : Fin 3 → ℝ, d ⬝ᵥ n = 0 ∧ d ≠ 0 := by
    by_cases h0 : n 0 = 0
    · exact ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three, h0], fun h => by simpa using congrFun h 0⟩
    · exact ⟨![-n 1, n 0, 0], by simp [dotProduct, Fin.sum_univ_three]; ring, fun h => h0 (by simpa using congrFun h 1)⟩
  have h1 := key d hn hd
  have h2 := key (-d) (by rw [neg_dotProduct, hn, neg_zero]) (neg_ne_zero.mpr hd)
  rw [neg_dotProduct] at h2
  linarith

theorem good_identity (n : Fin 3 → ℝ) (q₀ : ℝ) : Good V n q₀ 0 := fun _ => rfl

theorem Good.not_passage [Finite J] [Nonempty J] (h : Good V n q₀ u) : ¬ Passage V n q₀ u := by
  intro hp
  rw [h (hp.fits le_of_lt)] at hp
  exact not_passage_identity n q₀ hp

/-- View and quaternion can be multiplied by numbers. -/
theorem good_of_scale {c k : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) (h : Good V (c • n) (k * q₀) (k • u)) : Good V n q₀ u := by
  rintro ⟨τ, hτ⟩
  refine (smul_eq_zero.mp (h ⟨(k ^ 2) • τ, fun d hd hd0 i => ?_⟩)).resolve_left hk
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
  exact mul_le_mul_of_nonneg_left hj (by positivity)

end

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
