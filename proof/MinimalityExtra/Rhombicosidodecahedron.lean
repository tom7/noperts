module

public import MinimalityExtra.OddMove
public import DeltoidalHexecontahedron.Deformation

/-!
# Noperts near the rhombicosidodecahedron

The rhombicosidodecahedron `C` is the Minkowski sum of a regular dodecahedron and a regular icosahedron. Move the
planes of the twelve faces of the dodecahedron so that opposite faces move in the same direction. If the moves are
small, the new dodecahedron `D'` has the same kind of faces, and `D' - D'` is twice the old one. So the sum of `D'` and
the icosahedron is a solid whose difference body is `2 C`. The rate of the face with the normal `n` is the third
coordinate of the algebraic conjugate of `n` (`√5` goes to `-√5`), times a constant. This is not the rate of a
translation.

In coordinates: the three vertices of each triangle move together, by one vector, and opposite vertices move by the same
vector. So this is an odd move (`IsOddMove`). To check that highest vertices stay highest, take the four edges at the
vertex `i`. If `i` is a highest vertex, no edge at `i` goes up. All moved vertices, seen from the moved vertex `i`, are
in the cone of these four edges, so none of them is higher. The checks are integer computations in `ℤ[√5]`.
-/

@[expose] public section

namespace MinimalityExtra.Rhombicosidodecahedron

open scoped RealInnerProductSpace
open DeltoidalHexecontahedron.Deformation DeltoidalHexecontahedron.Deformation.Z5 Set

/-- Twice the vertices. -/
def verts : Fin 60 → ZV := ![
  ![⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 2⟩], ![⟨2, 0⟩, ⟨4, 2⟩, ⟨2, 0⟩], ![⟨4, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩],
  ![⟨-2, 0⟩, ⟨2, 0⟩, ⟨4, 2⟩], ![⟨2, 0⟩, ⟨4, 2⟩, ⟨-2, 0⟩], ![⟨4, 2⟩, ⟨-2, 0⟩, ⟨2, 0⟩],
  ![⟨2, 0⟩, ⟨-2, 0⟩, ⟨4, 2⟩], ![⟨-2, 0⟩, ⟨4, 2⟩, ⟨2, 0⟩], ![⟨4, 2⟩, ⟨2, 0⟩, ⟨-2, 0⟩],
  ![⟨-2, 0⟩, ⟨-2, 0⟩, ⟨4, 2⟩], ![⟨-2, 0⟩, ⟨4, 2⟩, ⟨-2, 0⟩], ![⟨4, 2⟩, ⟨-2, 0⟩, ⟨-2, 0⟩],
  ![⟨2, 0⟩, ⟨2, 0⟩, ⟨-4, -2⟩], ![⟨2, 0⟩, ⟨-4, -2⟩, ⟨2, 0⟩], ![⟨-4, -2⟩, ⟨2, 0⟩, ⟨2, 0⟩],
  ![⟨-2, 0⟩, ⟨2, 0⟩, ⟨-4, -2⟩], ![⟨2, 0⟩, ⟨-4, -2⟩, ⟨-2, 0⟩], ![⟨-4, -2⟩, ⟨-2, 0⟩, ⟨2, 0⟩],
  ![⟨2, 0⟩, ⟨-2, 0⟩, ⟨-4, -2⟩], ![⟨-2, 0⟩, ⟨-4, -2⟩, ⟨2, 0⟩], ![⟨-4, -2⟩, ⟨2, 0⟩, ⟨-2, 0⟩],
  ![⟨-2, 0⟩, ⟨-2, 0⟩, ⟨-4, -2⟩], ![⟨-2, 0⟩, ⟨-4, -2⟩, ⟨-2, 0⟩], ![⟨-4, -2⟩, ⟨-2, 0⟩, ⟨-2, 0⟩],
  ![⟨3, 1⟩, ⟨1, 1⟩, ⟨2, 2⟩], ![⟨1, 1⟩, ⟨2, 2⟩, ⟨3, 1⟩], ![⟨2, 2⟩, ⟨3, 1⟩, ⟨1, 1⟩],
  ![⟨-3, -1⟩, ⟨1, 1⟩, ⟨2, 2⟩], ![⟨1, 1⟩, ⟨2, 2⟩, ⟨-3, -1⟩], ![⟨2, 2⟩, ⟨-3, -1⟩, ⟨1, 1⟩],
  ![⟨3, 1⟩, ⟨-1, -1⟩, ⟨2, 2⟩], ![⟨-1, -1⟩, ⟨2, 2⟩, ⟨3, 1⟩], ![⟨2, 2⟩, ⟨3, 1⟩, ⟨-1, -1⟩],
  ![⟨-3, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩], ![⟨-1, -1⟩, ⟨2, 2⟩, ⟨-3, -1⟩], ![⟨2, 2⟩, ⟨-3, -1⟩, ⟨-1, -1⟩],
  ![⟨3, 1⟩, ⟨1, 1⟩, ⟨-2, -2⟩], ![⟨1, 1⟩, ⟨-2, -2⟩, ⟨3, 1⟩], ![⟨-2, -2⟩, ⟨3, 1⟩, ⟨1, 1⟩],
  ![⟨-3, -1⟩, ⟨1, 1⟩, ⟨-2, -2⟩], ![⟨1, 1⟩, ⟨-2, -2⟩, ⟨-3, -1⟩], ![⟨-2, -2⟩, ⟨-3, -1⟩, ⟨1, 1⟩],
  ![⟨3, 1⟩, ⟨-1, -1⟩, ⟨-2, -2⟩], ![⟨-1, -1⟩, ⟨-2, -2⟩, ⟨3, 1⟩], ![⟨-2, -2⟩, ⟨3, 1⟩, ⟨-1, -1⟩],
  ![⟨-3, -1⟩, ⟨-1, -1⟩, ⟨-2, -2⟩], ![⟨-1, -1⟩, ⟨-2, -2⟩, ⟨-3, -1⟩], ![⟨-2, -2⟩, ⟨-3, -1⟩, ⟨-1, -1⟩],
  ![⟨5, 1⟩, ⟨0, 0⟩, ⟨3, 1⟩], ![⟨0, 0⟩, ⟨3, 1⟩, ⟨5, 1⟩], ![⟨3, 1⟩, ⟨5, 1⟩, ⟨0, 0⟩],
  ![⟨-5, -1⟩, ⟨0, 0⟩, ⟨3, 1⟩], ![⟨0, 0⟩, ⟨3, 1⟩, ⟨-5, -1⟩], ![⟨3, 1⟩, ⟨-5, -1⟩, ⟨0, 0⟩],
  ![⟨5, 1⟩, ⟨0, 0⟩, ⟨-3, -1⟩], ![⟨0, 0⟩, ⟨-3, -1⟩, ⟨5, 1⟩], ![⟨-3, -1⟩, ⟨5, 1⟩, ⟨0, 0⟩],
  ![⟨-5, -1⟩, ⟨0, 0⟩, ⟨-3, -1⟩], ![⟨0, 0⟩, ⟨-3, -1⟩, ⟨-5, -1⟩], ![⟨-3, -1⟩, ⟨-5, -1⟩, ⟨0, 0⟩]]

/-- Four times the moves of the vertices. -/
def moves : Fin 60 → ZV := ![
  ![⟨0, 0⟩, ⟨-10, 6⟩, ⟨-6, 2⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨-6, 2⟩],
  ![⟨0, 0⟩, ⟨-10, 6⟩, ⟨-6, 2⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨-6, 2⟩],
  ![⟨0, 0⟩, ⟨10, -6⟩, ⟨-6, 2⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨-6, 2⟩],
  ![⟨0, 0⟩, ⟨10, -6⟩, ⟨-6, 2⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨-6, 2⟩],
  ![⟨0, 0⟩, ⟨10, -6⟩, ⟨-6, 2⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨-6, 2⟩],
  ![⟨0, 0⟩, ⟨10, -6⟩, ⟨-6, 2⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨-6, 2⟩],
  ![⟨0, 0⟩, ⟨-10, 6⟩, ⟨-6, 2⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨-6, 2⟩],
  ![⟨0, 0⟩, ⟨-10, 6⟩, ⟨-6, 2⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨-6, 2⟩],
  ![⟨5, -3⟩, ⟨5, -1⟩, ⟨4, -2⟩], ![⟨5, -3⟩, ⟨5, -1⟩, ⟨4, -2⟩], ![⟨5, -3⟩, ⟨5, -1⟩, ⟨4, -2⟩],
  ![⟨-5, 3⟩, ⟨5, -1⟩, ⟨4, -2⟩], ![⟨-5, 3⟩, ⟨-5, 1⟩, ⟨4, -2⟩], ![⟨5, -3⟩, ⟨-5, 1⟩, ⟨4, -2⟩],
  ![⟨5, -3⟩, ⟨-5, 1⟩, ⟨4, -2⟩], ![⟨-5, 3⟩, ⟨5, -1⟩, ⟨4, -2⟩], ![⟨-5, 3⟩, ⟨-5, 1⟩, ⟨4, -2⟩],
  ![⟨-5, 3⟩, ⟨-5, 1⟩, ⟨4, -2⟩], ![⟨5, -3⟩, ⟨-5, 1⟩, ⟨4, -2⟩], ![⟨-5, 3⟩, ⟨5, -1⟩, ⟨4, -2⟩],
  ![⟨-5, 3⟩, ⟨-5, 1⟩, ⟨4, -2⟩], ![⟨5, -3⟩, ⟨-5, 1⟩, ⟨4, -2⟩], ![⟨-5, 3⟩, ⟨5, -1⟩, ⟨4, -2⟩],
  ![⟨5, -3⟩, ⟨-5, 1⟩, ⟨4, -2⟩], ![⟨-5, 3⟩, ⟨5, -1⟩, ⟨4, -2⟩], ![⟨-5, 3⟩, ⟨-5, 1⟩, ⟨4, -2⟩],
  ![⟨-5, 3⟩, ⟨5, -1⟩, ⟨4, -2⟩], ![⟨-5, 3⟩, ⟨-5, 1⟩, ⟨4, -2⟩], ![⟨5, -3⟩, ⟨-5, 1⟩, ⟨4, -2⟩],
  ![⟨5, -3⟩, ⟨5, -1⟩, ⟨4, -2⟩], ![⟨5, -3⟩, ⟨5, -1⟩, ⟨4, -2⟩], ![⟨5, -3⟩, ⟨5, -1⟩, ⟨4, -2⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨-6, 2⟩], ![⟨0, 0⟩, ⟨-10, 6⟩, ⟨-6, 2⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨-6, 2⟩], ![⟨0, 0⟩, ⟨10, -6⟩, ⟨-6, 2⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨-6, 2⟩], ![⟨0, 0⟩, ⟨10, -6⟩, ⟨-6, 2⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨-6, 2⟩], ![⟨0, 0⟩, ⟨-10, 6⟩, ⟨-6, 2⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩]]

/-- The four neighbors of each vertex, in cyclic order. -/
def nbrs : Fin 60 → List (Fin 60) := ![
  [3, 49, 24, 6], [4, 50, 25, 7], [5, 48, 26, 8], [0, 9, 27, 49], [1, 10, 28, 50], [2, 11, 29, 48],
  [0, 30, 55, 9], [1, 31, 56, 10], [2, 32, 54, 11], [3, 6, 55, 33], [4, 7, 56, 34], [5, 8, 54, 35],
  [15, 18, 36, 52], [16, 19, 37, 53], [17, 20, 38, 51], [12, 52, 39, 21], [13, 53, 40, 22], [14, 51, 41, 23],
  [12, 21, 58, 42], [13, 22, 59, 43], [14, 23, 57, 44], [15, 45, 58, 18], [16, 46, 59, 19], [17, 47, 57, 20],
  [0, 25, 26, 48], [1, 26, 24, 49], [2, 24, 25, 50], [3, 51, 38, 31], [4, 52, 36, 32], [5, 53, 37, 30],
  [6, 48, 29, 37], [7, 49, 27, 38], [8, 50, 28, 36], [9, 43, 41, 51], [10, 44, 39, 52], [11, 42, 40, 53],
  [12, 54, 32, 28], [13, 55, 30, 29], [14, 56, 31, 27], [15, 34, 44, 57], [16, 35, 42, 58], [17, 33, 43, 59],
  [18, 40, 35, 54], [19, 41, 33, 55], [20, 39, 34, 56], [21, 57, 47, 46], [22, 58, 45, 47], [23, 59, 46, 45],
  [2, 5, 30, 24], [0, 3, 31, 25], [1, 4, 32, 26], [14, 27, 33, 17], [12, 28, 34, 15], [13, 29, 35, 16],
  [8, 36, 42, 11], [6, 37, 43, 9], [7, 38, 44, 10], [20, 23, 45, 39], [18, 21, 46, 40], [19, 22, 47, 41]]

/-- Four times the moved vertex. -/
def movedZ (i : Fin 60) : ZV := fun k => ⟨2 * (verts i k).re + (moves i k).re, 2 * (verts i k).im + (moves i k).im⟩
def subZ (a b : ZV) : ZV := fun k => sub (a k) (b k)
def nonneg (a : Z5) : Bool := decide (a = ⟨0, 0⟩) || pos a
/-- `x` is in the cone of `a`, `b`, `c`. -/
def inCone (a b c x : ZV) : Bool :=
  pos (dotZ (crossZ a b) c) && nonneg (dotZ (crossZ x b) c) && nonneg (dotZ (crossZ a x) c) &&
    nonneg (dotZ (crossZ a b) x)
def edgeZ (i : Fin 60) (m : ℕ) : ZV := subZ (verts ((nbrs i).getD m 0)) (verts i)
def coneOK (i j : Fin 60) : Bool :=
  inCone (edgeZ i 0) (edgeZ i 1) (edgeZ i 2) (subZ (movedZ j) (movedZ i)) ||
    inCone (edgeZ i 0) (edgeZ i 2) (edgeZ i 3) (subZ (movedZ j) (movedZ i))

theorem cones_ok : ((List.finRange 60).all fun i => (List.finRange 60).all fun j => coneOK i j) = true := by
  decide +kernel
theorem opposite_ok : ((List.finRange 60).all fun i => (List.finRange 60).any fun j =>
    veq (verts j) (fun k => neg (verts i k)) && veq (moves j) (moves i)) = true := by decide +kernel
theorem sharp_ok : ((List.finRange 60).all fun i => (List.finRange 60).all fun j => decide (j = i) ||
    pos (sub (dotZ (verts i) (verts i)) (dotZ (verts i) (verts j)))) = true := by decide +kernel

/-- Twice the generating points. -/
def genZ : Fin 3 → ZV :=
  ![![⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 2⟩], ![⟨3, 1⟩, ⟨1, 1⟩, ⟨2, 2⟩], ![⟨5, 1⟩, ⟨0, 0⟩, ⟨3, 1⟩]]
def pointZ (p : Fin 3 × (Fin 3 → Bool) × Fin 3) : ZV := fun i => flip (p.2.1 (i + p.2.2)) (genZ p.1 (i + p.2.2))

theorem points_ok : ∀ p, ∃ i, veq (verts i) (pointZ p) = true := by decide +kernel
theorem verts_ok : ∀ i, ∃ p, veq (pointZ p) (verts i) = true := by decide +kernel

theorem val_nonneg {a : Z5} (h : nonneg a = true) : 0 ≤ a.val := by
  simp only [nonneg, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | h
  · simp [val]
  · exact (val_pos h).le

theorem inner_eq (n x : ℝ³) : ⟪n, x⟫ = dotR n x := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, dotR, mul_comm]

/-- A direction that goes up along none of three edges goes up nowhere in their cone. -/
theorem le_of_cone {a b c x : ZV} (h : inCone a b c x = true) {n : ℝ³} (ha : dotR n (rv a) ≤ 0)
    (hb : dotR n (rv b) ≤ 0) (hc : dotR n (rv c) ≤ 0) : dotR n (rv x) ≤ 0 := by
  simp only [inCone, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := val_pos h1
  have h2 := val_nonneg h2
  have h3 := val_nonneg h3
  have h4 := val_nonneg h4
  rw [val_dotZ, rv_crossZ] at h1 h2 h3 h4
  have key : dotR (crossR (rv a) (rv b)) (rv c) * dotR n (rv x) =
      dotR (crossR (rv x) (rv b)) (rv c) * dotR n (rv a) + dotR (crossR (rv a) (rv x)) (rv c) * dotR n (rv b) +
        dotR (crossR (rv a) (rv b)) (rv x) * dotR n (rv c) := by
    simp only [dotR, crossR, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  by_contra hx
  push Not at hx
  have := mul_pos h1 hx
  linarith [mul_nonpos_of_nonneg_of_nonpos h2 ha, mul_nonpos_of_nonneg_of_nonpos h3 hb,
    mul_nonpos_of_nonneg_of_nonpos h4 hc]

/-- The vertices. -/
noncomputable def vert (i : Fin 60) : ℝ³ := (1 / 2 : ℝ) • rv (verts i)
/-- The moves of the vertices. -/
noncomputable def move (i : Fin 60) : ℝ³ := (1 / 4 : ℝ) • rv (moves i)

theorem image_vert : Finset.univ.image vert = rhombicosidodecahedron := by
  have h1 : ∀ p : Fin 3 × (Fin 3 → Bool) × Fin 3, ∀ i, (pointZ p i).val =
      2 * ((if p.2.1 (i + p.2.2) then -1 else 1) * (![![1, 1, ((1 + √5) / 2) ^ 3],
        ![((1 + √5) / 2) ^ 2, (1 + √5) / 2, 2 * ((1 + √5) / 2)], ![2 + (1 + √5) / 2, 0, ((1 + √5) / 2) ^ 2]] :
          Fin 3 → Fin 3 → ℝ) p.1 (i + p.2.2)) := by
    have h2 : ∀ g i, (genZ g i).val = 2 * (![![1, 1, ((1 + √5) / 2) ^ 3],
        ![((1 + √5) / 2) ^ 2, (1 + √5) / 2, 2 * ((1 + √5) / 2)], ![2 + (1 + √5) / 2, 0, ((1 + √5) / 2) ^ 2]] :
          Fin 3 → Fin 3 → ℝ) g i := by
      have h3 := h55
      intro g i
      fin_cases g <;> fin_cases i <;> simp [genZ, val] <;> first
        | ring1
        | linear_combination (-1 / 2 : ℝ) * h3
        | linear_combination (-(3 + √5) / 4 : ℝ) * h3
    intro p i
    rw [pointZ, val_flip, h2]
    ring
  ext x
  simp only [rhombicosidodecahedron, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨p, hp⟩ := verts_ok i
    refine ⟨p, ?_⟩
    ext k
    simp only [vert, ← eq_of_veq hp, rv, PiLp.smul_apply, smul_eq_mul, h1]
    ring
  · rintro ⟨p, rfl⟩
    obtain ⟨i, hi⟩ := points_ok p
    refine ⟨i, ?_⟩
    ext k
    simp only [vert, eq_of_veq hi, rv, PiLp.smul_apply, smul_eq_mul, h1]
    ring

theorem convexIndependent_vert : ConvexIndependent ℝ vert := by
  refine OddMove.convexIndependent_of_expose fun i => ⟨rv (verts i), fun j hj => ?_⟩
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp sharp_ok i (List.mem_finRange i)) j (List.mem_finRange j)
  simp only [Bool.or_eq_true, decide_eq_true_eq, hj, false_or] at h1
  have h2 := val_pos h1
  rw [val_sub, val_dotZ, val_dotZ] at h2
  simp only [inner_eq, vert, dotR_smul]
  linarith

theorem isOddMove : IsOddMove vert move := by
  refine ⟨fun i => ?_, fun i n hn j => ?_, 0, 1, fun h => ?_⟩
  · obtain ⟨j, -, h1⟩ := List.any_eq_true.mp (List.all_eq_true.mp opposite_ok i (List.mem_finRange i))
    simp only [Bool.and_eq_true] at h1
    refine ⟨j, ?_, by rw [move, eq_of_veq h1.2, move]⟩
    ext k
    simp [vert, eq_of_veq h1.1, rv, val_neg]
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp cones_ok i (List.mem_finRange i)) j (List.mem_finRange j)
    have h2 : ∀ m, dotR n (rv (edgeZ i m)) ≤ 0 := fun m => by
      have h3 := hn ((nbrs i).getD m 0)
      simp only [inner_eq, vert, dotR_smul] at h3
      have h4 : rv (edgeZ i m) = rv (verts ((nbrs i).getD m 0)) - rv (verts i) := by
        ext k; simp [rv, edgeZ, subZ, val_sub]
      rw [h4, dotR_sub]
      linarith
    have h5 : dotR n (rv (subZ (movedZ j) (movedZ i))) ≤ 0 := by
      simp only [coneOK, Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      exacts [le_of_cone h1 (h2 _) (h2 _) (h2 _), le_of_cone h1 (h2 _) (h2 _) (h2 _)]
    have h6 : rv (subZ (movedZ j) (movedZ i)) = (4 : ℝ) • ((vert j + move j) - (vert i + move i)) := by
      ext k
      simp only [rv, subZ, val_sub, vert, move, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
      simp only [movedZ, val]
      push_cast
      ring
    rw [h6, dotR_smul, dotR_sub] at h5
    rw [inner_eq, inner_eq]
    linarith
  · have h1 := congrArg (fun x : ℝ³ => x 2) h
    have h2 := h55
    simp [move, moves, rv, val] at h1
    nlinarith

theorem _root_.MinimalityExtra.rhombicosidodecahedronIsNotIsolated : RhombicosidodecahedronIsNotIsolated :=
  ⟨vert, image_vert, fun h => nopertWithOddMoveIsNotIsolated _ _ _ convexIndependent_vert (image_vert ▸ h) isOddMove⟩

end MinimalityExtra.Rhombicosidodecahedron

end
