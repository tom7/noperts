module

public import Compact.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

/-!
# Symmetries as data

Many poses of a solid with symmetries are equivalent. A `Symmetry` says which of them a cover treats: the views of the domain, and inequalities (`Wall`) for the relative
rotation. Together the inequalities are the `Cell`; they follow from the fact that no equivalent pose has a larger trace. A leaf can use multiples of them.

The cases are: `none`; `s3`, all permutations of the coordinates; `td`, all symmetries of the tetrahedron; `icosa`, the rotations of the icosahedron; `icosaFull`, all its symmetries;
`cube`, the rotations of the cube; and `c5`, the rotations around one axis by multiples of a fifth of a turn. All numbers here are integers, but not those in the matrices for
`icosa`, `icosaFull` and `c5`. `Group.lean` has the groups, and `Reduction.lean` proves that a pose can be moved to the domain, for all permutations of the coordinates and for
the symmetries of the tetrahedron. `ViewCharts.lean` does this for solids without symmetries. The library has no such theorem for the other cases yet.
-/

namespace Compact

open scoped Matrix

/-- The matrix of `turn q₀ u`. -/
def turnMat {α : Type*} [CommRing α] (q₀ : α) (u : Fin 3 → α) : Matrix (Fin 3) (Fin 3) α :=
  !![q₀ ^ 2 + u 0 ^ 2 - u 1 ^ 2 - u 2 ^ 2, 2 * (u 0 * u 1 - q₀ * u 2), 2 * (u 0 * u 2 + q₀ * u 1);
     2 * (u 0 * u 1 + q₀ * u 2), q₀ ^ 2 - u 0 ^ 2 + u 1 ^ 2 - u 2 ^ 2, 2 * (u 1 * u 2 - q₀ * u 0);
     2 * (u 0 * u 2 - q₀ * u 1), 2 * (u 1 * u 2 + q₀ * u 0), q₀ ^ 2 - u 0 ^ 2 - u 1 ^ 2 + u 2 ^ 2]

/-! ### The cell -/

/-- An inequality for the relative rotation at the view `n`: the trace doesn't become larger by a certain symmetry, or a consequence of this. -/
inductive Wall
  /-- `|a · u| ≤ k |q₀|`. With `k = 1`, this is the inequality for the rotation with the quaternion `(1 + a) / 2`, of order 3, and its inverse. -/
  | turn (a : Pt) (k : Nat := 1)
  /-- For `-G`, where `G` is a rotation whose quaternion is parallel to `m₀ + m`: `|q₀ (n · m) + u · (m₀ n + m × n)| ≤ k √d |n| |q₀|`. The number `d` is the same for all
  inequalities of a cell. This is the inequality for `-G` if `k √d` is the length of `m₀ + m`, and a consequence if it is larger. If `m₀ = 0`, `-G` is the mirror with the
  normal `m`. -/
  | flip (m₀ : Int) (m : Pt) (k : Nat := 1)

/-- The inequality holds; `d` is the number under the square root. -/
def Wall.Holds (d : ℕ) (n : Fin 3 → ℝ) (q₀ : ℝ) (u : Fin 3 → ℝ) : Wall → Prop
  | .turn a k => |vec a ⬝ᵥ u| ≤ k * |q₀|
  | .flip m₀ m k => (q₀ * (n ⬝ᵥ vec m) + u ⬝ᵥ ((m₀ : ℝ) • n + vec m ⨯₃ n)) ^ 2 ≤ d * k ^ 2 * q₀ ^ 2 * (n ⬝ᵥ n)

/-- The cell of relative rotations at the view `n`. -/
def Cell (d : ℕ) (W : List Wall) (n : Fin 3 → ℝ) (q₀ : ℝ) (u : Fin 3 → ℝ) : Prop := ∀ w ∈ W, w.Holds d n q₀ u

theorem Wall.Holds.scale {d : ℕ} {w : Wall} {n : Fin 3 → ℝ} {q₀ : ℝ} {u : Fin 3 → ℝ} (h : w.Holds d n q₀ u) (c k : ℝ) : w.Holds d (c • n) (k * q₀) (k • u) := by
  cases w with
  | turn a m =>
    simp only [Holds, dotProduct_smul, smul_eq_mul, abs_mul, mul_left_comm (m : ℝ)]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg k)
  | flip m₀ m _ =>
    have := mul_le_mul_of_nonneg_left h (sq_nonneg (c * k))
    simp only [Holds, smul_dotProduct, dotProduct_smul, dotProduct_add, map_smul, smul_eq_mul] at this ⊢
    refine le_of_eq_of_le ?_ (this.trans_eq ?_) <;> ring

theorem Cell.scale {d : ℕ} {W : List Wall} {n : Fin 3 → ℝ} {q₀ : ℝ} {u : Fin 3 → ℝ} (h : Cell d W n q₀ u) (c k : ℝ) : Cell d W (c • n) (k * q₀) (k • u) :=
  fun w hw => (h w hw).scale c k

/-- The symmetry for the inequality is in the list, and the inequality with `d = 2` belongs to it. -/
def Wall.In (S : List (Matrix (Fin 3) (Fin 3) ℤ)) : Wall → Prop
  | .turn a k => k = 1 ∧ (∃ g ∈ S, 4 • g = turnMat 1 ![a.1, a.2.1, a.2.2]) ∧ ∃ g ∈ S, 4 • g = turnMat (-1) ![a.1, a.2.1, a.2.2]
  | .flip m₀ m k => k = 1 ∧ ∃ g ∈ S, 2 • g = -turnMat m₀ ![m.1, m.2.1, m.2.2]

/-- The coefficients are at most 128. -/
def Wall.Small : Wall → Prop
  | .turn a k => a.1.natAbs ≤ 128 ∧ a.2.1.natAbs ≤ 128 ∧ a.2.2.natAbs ≤ 128 ∧ k ≤ 128
  | .flip m₀ m k => m₀.natAbs ≤ 128 ∧ m.1.natAbs ≤ 128 ∧ m.2.1.natAbs ≤ 128 ∧ m.2.2.natAbs ≤ 128 ∧ k ≤ 128

instance (S : List (Matrix (Fin 3) (Fin 3) ℤ)) : DecidablePred (Wall.In S) := fun w => by cases w <;> unfold Wall.In <;> infer_instance
instance : DecidablePred Wall.Small := fun w => by cases w <;> unfold Wall.Small <;> infer_instance

/-! ### The domains -/

/-- What a cover uses of a group of symmetries. -/
structure Symmetry where
  /-- The inequalities for the relative rotation. -/
  walls : List Wall
  small : walls.length ≤ 16 ∧ ∀ w ∈ walls, w.Small
  /-- The number under the square root in the inequalities `Wall.flip`. The mirror with the normal `(0, 1, -1)` needs 2, and the one with the normal `(1, 0, 0)` needs 1. -/
  rad : Nat := 2
  rad_le : rad ≤ 2 := by decide
  /-- The views `(1, p, q)` of the domain have `q ≤ p`. -/
  sorted : Bool
  /-- The views of the domain have `low ≤ p` and `low ≤ q`. -/
  low : Int
  /-- The views of the domain have `0 ≤ A + B p + C q` for these numbers `A`, `B` and `C`. -/
  rows : List Pt := []
  /-- The number of charts for the quaternion: 4, or 1 if the scalar part is the largest coordinate of all quaternions in the cell. -/
  charts : Nat

namespace Symmetry

/-- No symmetries. -/
def none : Symmetry where
  walls := []
  small := by decide
  sorted := false
  low := -1
  charts := 4

/-- All permutations of the coordinates. -/
def s3 : Symmetry where
  walls := [.turn (1, 1, 1), .flip 0 (0, 1, -1), .flip 0 (-1, 0, 1), .flip 0 (1, -1, 0)]
  small := by decide
  sorted := true
  low := -1
  charts := 4

/-- All symmetries of the tetrahedron. -/
def td : Symmetry where
  walls := [.turn (1, 1, 1), .turn (-1, 1, 1), .turn (1, -1, 1), .turn (1, 1, -1),
    .flip 0 (0, 1, -1), .flip 0 (-1, 0, 1), .flip 0 (1, -1, 0), .flip 0 (0, 1, 1), .flip 0 (1, 0, 1), .flip 0 (1, 1, 0),
    .flip 1 (1, 0, 0), .flip 1 (0, 1, 0), .flip 1 (0, 0, 1), .flip 1 (-1, 0, 0), .flip 1 (0, -1, 0), .flip 1 (0, 0, -1)]
  small := by decide
  sorted := true
  low := 0
  charts := 1

/-- The rotations of the icosahedron with the fivefold axes `(0, 1, ±φ)`, `(±φ, 0, 1)` and `(1, ±φ, 0)`. The numbers are Fibonacci numbers: the true inequalities have the golden
ratio `φ` in them, and these are a little weaker. -/
def icosa : Symmetry where
  walls := [.turn (0, 55, 89) 34, .turn (0, 55, -89) 34, .turn (89, 0, 55) 34, .turn (-89, 0, 55) 34, .turn (55, 89, 0) 34, .turn (55, -89, 0) 34]
  small := by decide
  sorted := false
  low := 0
  rows := [(34, -89, -55)]
  charts := 1

/-- All symmetries of the icosahedron. A view has no sign, so the domain of the views is the same as for the rotations. The first of the new inequalities is exact; the others are a
little weaker than the true ones. -/
def icosaFull : Symmetry where
  walls := icosa.walls ++ [.flip 0 (34, 0, 0) 34, .flip 0 (55, 34, 21) 69, .flip 21 (-55, 0, -34) 69, .flip 21 (55, 0, 34) 69, .flip 0 (55, 34, -21) 69,
    .flip 34 (-55, -21, 0) 69, .flip 34 (55, 21, 0) 69, .flip 0 (55, -34, 21) 69, .flip 0 (34, 21, 55) 69, .flip 0 (34, -21, 55) 69]
  small := by decide
  rad := 1
  sorted := false
  low := 0
  rows := icosa.rows
  charts := 1

/-- The rotations of the cube. The fourfold axes have 29 / 70 instead of `√2 - 1`, which is a little weaker. -/
def cube : Symmetry where
  walls := [.turn (1, 1, 1), .turn (-1, 1, 1), .turn (1, -1, 1), .turn (1, 1, -1), .turn (70, 0, 0) 29, .turn (0, 70, 0) 29, .turn (0, 0, 70) 29]
  small := by decide
  sorted := true
  low := 0
  charts := 1

/-- The rotations around the `z`-axis by multiples of a fifth of a turn. There are three view charts, like without symmetries, and this is the domain in chart `i`: the coordinates are
shifted `i` times. In the coordinates of the solid, the inequality is `|40 u_z| ≤ 13 |q₀|`, and the views have `0 ≤ z` and `11 |y| ≤ 8 x`. No view of chart 1 is in the domain. -/
def c5 (i : Nat) : Symmetry where
  walls := match i with
    | 0 => [.turn (0, 0, 40) 13]
    | 1 => [.turn (0, 40, 0) 13]
    | _ => [.turn (40, 0, 0) 13]
  small := by split <;> decide
  sorted := false
  low := -1
  rows := match i with
    | 0 => [(0, 0, 1), (8, -11, 0), (8, 11, 0)]
    | 1 => [(0, 1, 0), (-11, 0, 8), (11, 0, 8)]
    | _ => [(1, 0, 0), (0, 8, -11), (0, 8, 11)]
  charts := 4

end Symmetry

/-- The view `(1, p, q)` is in the domain. -/
structure Symmetry.View (S : Symmetry) (p q : ℝ) : Prop where
  low_p : S.low ≤ p
  low_q : S.low ≤ q
  p_le : p ≤ 1
  q_le : q ≤ 1
  sorted : S.sorted = true → q ≤ p
  rows : ∀ r ∈ S.rows, (0 : ℝ) ≤ r.1 + r.2.1 * p + r.2.2 * q

/-- The poses that a cover treats: the view is in the domain, and the rotation is in the cell. -/
def InDomain (S : Symmetry) (p q q₀ : ℝ) (u : Fin 3 → ℝ) : Prop := S.View p q ∧ Cell S.rad S.walls ![1, p, q] q₀ u

end Compact

end
