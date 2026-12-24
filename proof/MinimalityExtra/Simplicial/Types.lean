module

public import Minimality.Planes
public import EuclideanSpaceNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The five simplicial types of 7-vertex solids

A convex polyhedron with 7 vertices and only triangular faces has 10 faces and one of five
combinatorial types, told apart by the degrees of the vertices. The numbering continues that of
the 29 non-simplicial types (`Minimality/SevenTypes.lean`):

* type 30, degrees 3335556: a tetrahedron with caps on three of its faces;
* type 31, degrees 3344466: two vertices joined to each other and to a path of five vertices;
* type 32, degrees 3344556: four tetrahedra in a row, each glued to the one before it;
* type 33, degrees 4444455: a bipyramid over a pentagon;
* type 34, degrees 3444555: an octahedron with a cap on one face. This is the Septopert's type.

`faces k` lists the ten faces of type `30 + k`, coherently oriented, in a fixed labelling
`0, …, 6`. `OrientedFaces k x` is the *normal form*: at each listed face `(a, b, c)` the
determinant `det4 (x a) (x b) (x c) (x l)` is positive for the four other labels `l`. So the four
other points lie strictly on one side of the plane of the face, always the same side in the
orientation of the list. `HasType k x` allows the mirror image as well. This matters for type 32
only: Each of the other four types has a relabelling that reverses the orientation.
-/

namespace Simplicial

open Minimality

/-- The ten faces of the simplicial type `30 + k`, coherently oriented. -/
def faces : Fin 5 → List (Fin 7 × Fin 7 × Fin 7) :=
  ![
    -- type 30: tetrahedron 0123, caps 4 on 012, 5 on 023, 6 on 013
    [(0, 1, 4), (0, 6, 1), (0, 4, 2), (0, 2, 5), (0, 5, 3), (0, 3, 6), (1, 3, 2), (1, 2, 4),
      (1, 6, 3), (2, 3, 5)],
    -- type 31: the edge 01, joined to the path 2-3-4-5-6
    [(0, 1, 2), (0, 6, 1), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 6), (1, 3, 2), (1, 4, 3),
      (1, 5, 4), (1, 6, 5)],
    -- type 32: the tetrahedra 0123, 1234, 2345, 3456
    [(0, 1, 2), (0, 3, 1), (0, 2, 3), (1, 4, 2), (1, 3, 4), (2, 5, 3), (2, 4, 5), (3, 6, 4),
      (3, 5, 6), (4, 6, 5)],
    -- type 33: the pentagon 01234, apexes 5 and 6
    [(0, 1, 5), (1, 2, 5), (2, 3, 5), (3, 4, 5), (0, 5, 4), (0, 6, 1), (1, 6, 2), (2, 6, 3),
      (3, 6, 4), (0, 4, 6)],
    -- type 34: the octahedron with opposite pairs 03, 14, 25, and the cap 6 on 012
    [(0, 6, 1), (1, 6, 2), (0, 2, 6), (0, 1, 5), (1, 2, 3), (0, 4, 2), (0, 5, 4), (1, 3, 5),
      (2, 4, 3), (3, 4, 5)]]

/-- The normal form of the simplicial type `30 + k`: every listed face has the other four points
strictly on its positive side. -/
def OrientedFaces (k : Fin 5) (x : Fin 7 → ℝ³) : Prop :=
  ∀ f ∈ faces k, ∀ l, l ≠ f.1 → l ≠ f.2.1 → l ≠ f.2.2 →
    0 < det4 (x f.1) (x f.2.1) (x f.2.2) (x l)

/-- The labelled points `x`, or their mirror images `-x`, are in the normal form of type
`30 + k`. -/
def HasType (k : Fin 5) (x : Fin 7 → ℝ³) : Prop :=
  OrientedFaces k x ∨ OrientedFaces k (fun i => -x i)

/-- The degree of the vertex `v` in type `30 + k`: the number of faces at `v`. -/
def degree (k : Fin 5) (v : Fin 7) : ℕ :=
  ((faces k).filter fun f => v == f.1 || v == f.2.1 || v == f.2.2).length

/-- The degree sequences, which tell the five types apart. -/
theorem degree_eq : (fun k => List.ofFn (degree k)) =
    ![[6, 5, 5, 5, 3, 3, 3], [6, 6, 3, 4, 4, 4, 3], [3, 4, 5, 6, 5, 4, 3],
      [4, 4, 4, 4, 4, 5, 5], [5, 5, 5, 4, 4, 4, 3]] := by
  decide

/-- The lists are coherent: each edge of a face is traversed once in each direction. -/
theorem faces_coherent : ∀ k : Fin 5, ∀ a b : Fin 7,
    ((faces k).filter fun f => (a, b) == (f.1, f.2.1) || (a, b) == (f.2.1, f.2.2) ||
      (a, b) == (f.2.2, f.1)).length =
    ((faces k).filter fun f => (b, a) == (f.1, f.2.1) || (b, a) == (f.2.1, f.2.2) ||
      (b, a) == (f.2.2, f.1)).length := by
  decide

/-! ### Each normal form is realized by integer points -/

/-- Integer points as a labelling. -/
noncomputable def ofInt (p : Fin 7 → Fin 3 → ℤ) (i : Fin 7) : ℝ³ := !₂[(p i 0 : ℝ), p i 1, p i 2]

/-- Integer points of each type; those of type 34 are the vertices of the Septopert. -/
def sample : Fin 5 → Fin 7 → Fin 3 → ℤ :=
  ![![![1, 3, -3], ![1, -3, -1], ![4, 0, -1], ![1, 2, 4], ![2, -2, -2], ![2, 2, -2], ![0, 2, 4]],
    ![![2, 4, 2], ![2, -1, -3], ![3, 1, 2], ![3, 1, 3], ![-2, -4, 1], ![-3, 4, -2], ![0, 3, -2]],
    ![![-1, 1, 3], ![1, -1, 1], ![-2, 1, 3], ![2, 3, 4], ![-4, -2, -1], ![-4, 3, 3], ![-4, 2, 2]],
    ![![2, -1, 3], ![2, -3, -4], ![-1, -1, -1], ![-2, 0, 1], ![4, 4, 4], ![-4, -2, 1],
      ![4, 1, -2]],
    ![![-7, 7, 7], ![7, -7, 7], ![7, 7, -7], ![3, -4, -4], ![-4, 3, -4], ![-4, -4, 3],
      ![7, 7, 7]]]

/-- `det4` over the integers. -/
def det4Z (a b c d : Fin 3 → ℤ) : ℤ :=
  (b 0 - a 0) * ((c 1 - a 1) * (d 2 - a 2) - (c 2 - a 2) * (d 1 - a 1)) -
    (b 1 - a 1) * ((c 0 - a 0) * (d 2 - a 2) - (c 2 - a 2) * (d 0 - a 0)) +
    (b 2 - a 2) * ((c 0 - a 0) * (d 1 - a 1) - (c 1 - a 1) * (d 0 - a 0))

theorem det4_ofInt (p : Fin 7 → Fin 3 → ℤ) (a b c d : Fin 7) :
    det4 (ofInt p a) (ofInt p b) (ofInt p c) (ofInt p d) = det4Z (p a) (p b) (p c) (p d) := by
  simp only [det4, cross, ofInt, det4Z, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial]
  simp
  ring

/-- **Every type occurs**: the normal forms are satisfiable. -/
theorem orientedFaces_sample (k : Fin 5) : OrientedFaces k (ofInt (sample k)) := by
  have h : ∀ k : Fin 5, ∀ f ∈ faces k, ∀ l, l ≠ f.1 → l ≠ f.2.1 → l ≠ f.2.2 →
      0 < det4Z (sample k f.1) (sample k f.2.1) (sample k f.2.2) (sample k l) := by decide +kernel
  intro f hf l h1 h2 h3
  rw [det4_ofInt]
  exact_mod_cast h k f hf l h1 h2 h3

end Simplicial

end
