module

public import Compact.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

/-!
# Symmetries as data

Many poses of a solid with symmetries are equivalent. A `Symmetry` says which of them a cover treats: a finite group of integer matrices, the views of the domain, and the
inequalities (`Wall`) for the relative rotation. Together the inequalities are the `Cell`: no equivalent pose has a larger trace. A leaf can use multiples of them.

There are three cases: `none`; `s3`, all permutations of the coordinates; and `td`, all symmetries of the tetrahedron. `Symmetric.lean` proves the reductions.
-/

namespace Compact

open scoped Matrix

/-- The matrix of `turn q₀ u`. -/
def turnMat {α : Type*} [CommRing α] (q₀ : α) (u : Fin 3 → α) : Matrix (Fin 3) (Fin 3) α :=
  !![q₀ ^ 2 + u 0 ^ 2 - u 1 ^ 2 - u 2 ^ 2, 2 * (u 0 * u 1 - q₀ * u 2), 2 * (u 0 * u 2 + q₀ * u 1);
     2 * (u 0 * u 1 + q₀ * u 2), q₀ ^ 2 - u 0 ^ 2 + u 1 ^ 2 - u 2 ^ 2, 2 * (u 1 * u 2 - q₀ * u 0);
     2 * (u 0 * u 2 - q₀ * u 1), 2 * (u 1 * u 2 + q₀ * u 0), q₀ ^ 2 - u 0 ^ 2 - u 1 ^ 2 + u 2 ^ 2]

/-! ### The cell -/

/-- An inequality for the relative rotation at the view `n`: the trace doesn't become larger by a certain symmetry. -/
inductive Wall
  /-- For the rotation with the quaternion `(1 + a) / 2`, of order 3, and its inverse: `|a · u| ≤ |q₀|`. -/
  | turn (a : Pt)
  /-- For `-G`, where `G` is the rotation with the quaternion `(m₀ + m) / √2`: `|q₀ (n · m) + u · (m₀ n + m × n)| ≤ √2 |n| |q₀|`. If `m₀ = 0`, this is the mirror with the
  normal `m`. -/
  | flip (m₀ : Int) (m : Pt)

/-- The inequality holds. -/
def Wall.Holds (n : Fin 3 → ℝ) (q₀ : ℝ) (u : Fin 3 → ℝ) : Wall → Prop
  | .turn a => |vec a ⬝ᵥ u| ≤ |q₀|
  | .flip m₀ m => (q₀ * (n ⬝ᵥ vec m) + u ⬝ᵥ ((m₀ : ℝ) • n + vec m ⨯₃ n)) ^ 2 ≤ 2 * q₀ ^ 2 * (n ⬝ᵥ n)

/-- The cell of relative rotations at the view `n`. -/
def Cell (W : List Wall) (n : Fin 3 → ℝ) (q₀ : ℝ) (u : Fin 3 → ℝ) : Prop := ∀ w ∈ W, w.Holds n q₀ u

theorem Wall.Holds.scale {w : Wall} {n : Fin 3 → ℝ} {q₀ : ℝ} {u : Fin 3 → ℝ} (h : w.Holds n q₀ u) (c k : ℝ) : w.Holds (c • n) (k * q₀) (k • u) := by
  cases w with
  | turn a =>
    simp only [Holds, dotProduct_smul, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg k)
  | flip m₀ m =>
    have := mul_le_mul_of_nonneg_left h (sq_nonneg (c * k))
    simp only [Holds, smul_dotProduct, dotProduct_smul, dotProduct_add, map_smul, smul_eq_mul] at this ⊢
    refine le_of_eq_of_le ?_ (this.trans_eq ?_) <;> ring

theorem Cell.scale {W : List Wall} {n : Fin 3 → ℝ} {q₀ : ℝ} {u : Fin 3 → ℝ} (h : Cell W n q₀ u) (c k : ℝ) : Cell W (c • n) (k * q₀) (k • u) :=
  fun w hw => (h w hw).scale c k

/-- The symmetry for the inequality is in the list. -/
def Wall.In (S : List (Matrix (Fin 3) (Fin 3) ℤ)) : Wall → Prop
  | .turn a => (∃ g ∈ S, 4 • g = turnMat 1 ![a.1, a.2.1, a.2.2]) ∧ ∃ g ∈ S, 4 • g = turnMat (-1) ![a.1, a.2.1, a.2.2]
  | .flip m₀ m => ∃ g ∈ S, 2 • g = -turnMat m₀ ![m.1, m.2.1, m.2.2]

/-- The coefficients are 0, 1 or -1. -/
def Wall.Small : Wall → Prop
  | .turn a => a.1.natAbs ≤ 1 ∧ a.2.1.natAbs ≤ 1 ∧ a.2.2.natAbs ≤ 1
  | .flip m₀ m => m₀.natAbs ≤ 1 ∧ m.1.natAbs ≤ 1 ∧ m.2.1.natAbs ≤ 1 ∧ m.2.2.natAbs ≤ 1

instance (S : List (Matrix (Fin 3) (Fin 3) ℤ)) : DecidablePred (Wall.In S) := fun w => by cases w <;> unfold Wall.In <;> infer_instance
instance : DecidablePred Wall.Small := fun w => by cases w <;> unfold Wall.Small <;> infer_instance

/-! ### The groups -/

/-- A finite group of symmetries, and what a cover uses of it. -/
structure Symmetry where
  /-- The symmetries. -/
  mats : List (Matrix (Fin 3) (Fin 3) ℤ)
  one : 1 ∈ mats
  orth : ∀ g ∈ mats, g * gᵀ = 1
  mul : ∀ g ∈ mats, ∀ h ∈ mats, g * h ∈ mats
  inv : ∀ g ∈ mats, gᵀ ∈ mats
  /-- The inequalities for the relative rotation. -/
  walls : List Wall
  walls_in : ∀ w ∈ walls, w.In mats
  small : walls.length ≤ 16 ∧ ∀ w ∈ walls, w.Small
  /-- The views `(1, p, q)` of the domain have `q ≤ p`. -/
  sorted : Bool
  /-- The views of the domain have `low ≤ q`. -/
  low : Int
  /-- The number of charts for the quaternion: 4, or 1 if the scalar part is the largest coordinate of all quaternions in the cell. -/
  charts : Nat

namespace Symmetry

/-- No symmetries. -/
def none : Symmetry where
  mats := [1]
  one := by decide
  orth := by decide
  mul := by decide
  inv := by decide
  walls := []
  walls_in := by decide
  small := by decide
  sorted := false
  low := -1
  charts := 4

/-- The permutations of the coordinates. -/
def perms : List (Matrix (Fin 3) (Fin 3) ℤ) :=
  [!![1, 0, 0; 0, 1, 0; 0, 0, 1], !![0, 1, 0; 0, 0, 1; 1, 0, 0], !![0, 0, 1; 1, 0, 0; 0, 1, 0],
   !![1, 0, 0; 0, 0, 1; 0, 1, 0], !![0, 0, 1; 0, 1, 0; 1, 0, 0], !![0, 1, 0; 1, 0, 0; 0, 0, 1]]

theorem perms_nonneg : ∀ g ∈ perms, ∀ k : Fin 3 × Fin 3, 0 ≤ g k.1 k.2 := by decide +kernel

/-- All permutations of the coordinates. -/
def s3 : Symmetry where
  mats := perms
  one := by decide
  orth := by decide +kernel
  mul := by decide +kernel
  inv := by decide +kernel
  walls := [.turn (1, 1, 1), .flip 0 (0, 1, -1), .flip 0 (-1, 0, 1), .flip 0 (1, -1, 0)]
  walls_in := by decide +kernel
  small := by decide
  sorted := true
  low := -1
  charts := 4

/-- The changes of an even number of signs. -/
def signs : List (Matrix (Fin 3) (Fin 3) ℤ) :=
  [!![1, 0, 0; 0, 1, 0; 0, 0, 1], !![1, 0, 0; 0, -1, 0; 0, 0, -1], !![-1, 0, 0; 0, 1, 0; 0, 0, -1], !![-1, 0, 0; 0, -1, 0; 0, 0, 1]]

theorem signs_diag : ∀ d ∈ signs, d = Matrix.diagonal d.diag := by decide +kernel

/-- The permutations of the coordinates, with an even number of changes of the sign. -/
def tetra : List (Matrix (Fin 3) (Fin 3) ℤ) := signs.flatMap fun d => perms.map (· * d)

/-- All symmetries of the tetrahedron. -/
def td : Symmetry where
  mats := tetra
  one := by decide +kernel
  orth := by decide +kernel
  mul := by decide +kernel
  inv := by decide +kernel
  walls := [.turn (1, 1, 1), .turn (-1, 1, 1), .turn (1, -1, 1), .turn (1, 1, -1),
    .flip 0 (0, 1, -1), .flip 0 (-1, 0, 1), .flip 0 (1, -1, 0), .flip 0 (0, 1, 1), .flip 0 (1, 0, 1), .flip 0 (1, 1, 0),
    .flip 1 (1, 0, 0), .flip 1 (0, 1, 0), .flip 1 (0, 0, 1), .flip 1 (-1, 0, 0), .flip 1 (0, -1, 0), .flip 1 (0, 0, -1)]
  walls_in := by decide +kernel
  small := by decide
  sorted := true
  low := 0
  charts := 1

end Symmetry

/-- The view `(1, p, q)` is in the domain. -/
structure Symmetry.View (S : Symmetry) (p q : ℝ) : Prop where
  low_p : S.low ≤ p
  low_q : S.low ≤ q
  p_le : p ≤ 1
  q_le : q ≤ 1
  sorted : S.sorted = true → q ≤ p

/-- The image of an integer point. -/
def apply (g : Matrix (Fin 3) (Fin 3) ℤ) (v : Pt) : Pt :=
  (g 0 0 * v.1 + g 0 1 * v.2.1 + g 0 2 * v.2.2, g 1 0 * v.1 + g 1 1 * v.2.1 + g 1 2 * v.2.2, g 2 0 * v.1 + g 2 1 * v.2.1 + g 2 2 * v.2.2)

/-- The solid has the symmetries. -/
def Solid.HasSymmetry (P : Solid) (L : List (Matrix (Fin 3) (Fin 3) ℤ)) : Prop := ∀ g ∈ L, ∀ v ∈ P.pts, apply g v ∈ P.pts

instance (P : Solid) (L : List (Matrix (Fin 3) (Fin 3) ℤ)) : Decidable (P.HasSymmetry L) := by unfold Solid.HasSymmetry; infer_instance

/-- All permutations of the coordinates are symmetries. -/
abbrev Solid.Symmetric (P : Solid) : Prop := P.HasSymmetry Symmetry.perms

/-- The poses that a cover treats. The view is `(1, p, q)` with `p` and `q` in `[-1, 1]`. If the solid has symmetries, then also `q ≤ p`, and the rotation is in the cell. -/
def InDomain (S : Symmetry) (p q q₀ : ℝ) (u : Fin 3 → ℝ) : Prop := (S.sorted = true → q ≤ p) ∧ Cell S.walls ![1, p, q] q₀ u

end Compact

end
