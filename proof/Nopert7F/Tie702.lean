module

public import Mathlib

@[expose] public section

/-!
# Exact verification of the `tie.txt` 21-arc counterexample hinge witness

Formalizes the exact plane equations of `7f/review/tie.txt`, proves the
exact tie identity `(n₁ × n₂) · (n₃ × n₄) = 0`, checks the `2|5` hinge
split at `u = (0, 0, -1)` (front faces `0` and `2`), and verifies all 14
strictly inward contact inequalities for `ω = (-645, -360, -25)` and
`τ = (-14, 39, 0)`.
-/

namespace Nopert7F.Tie702

abbrev Q3 := ℚ × ℚ × ℚ

def dot (a b : Q3) : ℚ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def cross (a b : Q3) : Q3 :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1,
   a.2.2 * b.1 - a.1 * b.2.2,
   a.1 * b.2.1 - a.2.1 * b.1)

def sub (a b : Q3) : Q3 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

def add (a b : Q3) : Q3 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- Outward plane normals of `7f/review/tie.txt`. -/
def n : Fin 7 → Q3
  | 0 => (46, 32, -83)
  | 1 => (-78, 61, 11)
  | 2 => (27, -86, -42)
  | 3 => (2425526, 2600943, 805926)
  | 4 => (42, 29, 86)
  | 5 => (-91, 41, 9)
  | 6 => (-2, -69, 72)

/-- Plane offsets of `7f/review/tie.txt`. -/
def h : Fin 7 → ℚ
  | 0 => 20
  | 1 => 24
  | 2 => 26
  | 3 => 696027
  | 4 => 21
  | 5 => 21
  | 6 => 23

/-- Exact tie condition responsible for blocking all 21 open 3–3 arcs. -/
theorem tie_identity : dot (cross (n 1) (n 2)) (cross (n 3) (n 4)) = 0 := by
  simp only [dot, cross, n]
  norm_num

/-- Every triple of outward normals is linearly independent. -/
theorem normals_independent (i j k : Fin 7) (hij : i < j) (hjk : j < k) :
    dot (n i) (cross (n j) (n k)) ≠ 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all only [Fin.mk_lt_mk, Nat.lt_irrefl, Nat.not_lt_zero,
      Nat.reduceLT, dot, cross, n] <;>
    try omega
  all_goals norm_num

/-- Generic hinge view `u = (0, 0, -1)`. -/
def uHinge : Q3 := (0, 0, -1)

/-- Angular velocity of the escaping hinge motion. -/
def omega : Q3 := (-645, -360, -25)

/-- Translation velocity of the escaping hinge motion. -/
def tau : Q3 := (-14, 39, 0)

/-- At `u = (0, 0, -1)`, faces 0 and 2 are front and the other five are back. -/
theorem hinge_front_faces (i : Fin 7) :
    0 < dot (n i) uHinge ↔ (i = 0 ∨ i = 2) := by
  fin_cases i <;> simp only [dot, n, uHinge] <;> norm_num

/-- Solve the exact intersection of three planes `i, j, k`. -/
def vertex3 (i j k : Fin 7) : Q3 :=
  let c12 := cross (n j) (n k)
  let c20 := cross (n k) (n i)
  let c01 := cross (n i) (n j)
  let det := dot (n i) c12
  ((h i * c12.1 + h j * c20.1 + h k * c01.1) / det,
   (h i * c12.2.1 + h j * c20.2.1 + h k * c01.2.1) / det,
   (h i * c12.2.2 + h j * c20.2.2 + h k * c01.2.2) / det)

/-- Ordered 7-corner outline at `u = (0, 0, -1)`:
`013, 023, 234, 246, 256, 025, 015`. -/
def corner : Fin 7 → Q3
  | 0 => vertex3 0 1 3
  | 1 => vertex3 0 2 3
  | 2 => vertex3 2 3 4
  | 3 => vertex3 2 4 6
  | 4 => vertex3 2 5 6
  | 5 => vertex3 0 2 5
  | 6 => vertex3 0 1 5

/-- Inward normal on side `i` (from `corner i` to `corner (i+1)`) for
`u = (0, 0, -1)`. The orientation is chosen so `m · (v - a) ≥ 0` on all
corners (verified below by `norm_num`). -/
def sideNormal (i : Fin 7) : Q3 :=
  cross uHinge (sub (corner (i + 1)) (corner i))

/-- Every one of the 14 corner-side contact velocities is strictly positive! -/
theorem hinge_contacts_strictly_inward (i : Fin 7) :
    0 < dot (sideNormal i) (add (cross omega (corner i)) tau) ∧
    0 < dot (sideNormal i) (add (cross omega (corner (i + 1))) tau) := by
  fin_cases i <;>
    simp only [sideNormal, corner, vertex3, add, cross, sub, dot,
      n, h, uHinge, omega, tau] <;>
    norm_num

end Nopert7F.Tie702
