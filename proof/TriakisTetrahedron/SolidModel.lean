module

public import Pipeline.AsymmetricModel
public import SeptopertM18.SymmetryReduce
public import SeptopertClassic.ViewCover

@[expose] public section

/-!
# A triakis tetrahedron as a solid model, with its 24 symmetries

The solid has the vertices `p = (1,1,1)/2, (1,-1,-1)/2, (-1,1,-1)/2, (-1,-1,1)/2` of a regular tetrahedron and the points `-(11/20) p`, the tops of flat
pyramids on its faces. Its symmetries are the ones of the tetrahedron (`tetrahedral`): 12 rotations, and 12 improper maps `-Q`. Together with `u ↦ -u` they
reduce each view to the cone `u 0 ≥ u 2 ≥ u 1 ≥ 0`, which is 1/48 of the sphere (`chamber`). The planes of the faces divide this cone into the seven
triangles `codes`.
-/

namespace TriakisTetrahedron.Model
open Noperts Noperts.Pipeline Noperts.Pipeline.GroupFar

/-- The vertices. -/
def vertices : Fin 8 → Fin 3 → ℚ := ![![1 / 2, 1 / 2, 1 / 2], ![1 / 2, -1 / 2, -1 / 2], ![-1 / 2, 1 / 2, -1 / 2], ![-1 / 2, -1 / 2, 1 / 2],
  ![-11 / 40, -11 / 40, -11 / 40], ![-11 / 40, 11 / 40, 11 / 40], ![11 / 40, -11 / 40, 11 / 40], ![11 / 40, 11 / 40, -11 / 40]]

theorem vertices_sq_norm_bounds : ∀ i, (1 / 100 : ℚ) ≤ vertices i 0 ^ 2 + vertices i 1 ^ 2 + vertices i 2 ^ 2 ∧
    vertices i 0 ^ 2 + vertices i 1 ^ 2 + vertices i 2 ^ 2 ≤ (1 - 1 / 10 ^ 12) ^ 2 := by
  decide +kernel

/-- The coordinates, computed once. -/
def verticesTable : Array (Array ℚ) := Array.ofFn fun i : Fin 8 => Array.ofFn fun c : Fin 3 => vertices i c

def verticesImpl (i : Fin 8) (c : Fin 3) : ℚ := (verticesTable[i.val]'(by simp [verticesTable]))[c.val]'(by simp [verticesTable])

/-- Compiled code reads the coordinates from the table. This changes the speed only. -/
@[csimp] theorem vertices_eq_impl : @vertices = @verticesImpl := by
  funext i c
  simp [verticesImpl, verticesTable]

scoped instance solidModel : SolidModel := SolidModel.ofVertices 8 vertices vertices_sq_norm_bounds

/-- The vertices as points of the space. -/
abbrev points : Set ℝ³ := Set.range fun i => toR3 (vertices i)

/-! ### The symmetries -/

/-- The 12 rotations of the tetrahedron, and then the rotations `Q` for its 12 improper symmetries `-Q`. -/
def matsZ : Array (Fin 3 → Fin 3 → ℤ) := #[
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
  ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]],
  ![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]],
  ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]],
  ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]],
  ![![0, 1, 0], ![0, 0, -1], ![-1, 0, 0]],
  ![![0, -1, 0], ![0, 0, 1], ![-1, 0, 0]],
  ![![0, -1, 0], ![0, 0, -1], ![1, 0, 0]],
  ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]],
  ![![0, 0, 1], ![-1, 0, 0], ![0, -1, 0]],
  ![![0, 0, -1], ![1, 0, 0], ![0, -1, 0]],
  ![![0, 0, -1], ![-1, 0, 0], ![0, 1, 0]],
  ![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]],
  ![![-1, 0, 0], ![0, 0, 1], ![0, 1, 0]],
  ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]],
  ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]],
  ![![0, -1, 0], ![-1, 0, 0], ![0, 0, -1]],
  ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]],
  ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]],
  ![![0, 1, 0], ![1, 0, 0], ![0, 0, -1]],
  ![![0, 0, -1], ![0, -1, 0], ![-1, 0, 0]],
  ![![0, 0, -1], ![0, 1, 0], ![1, 0, 0]],
  ![![0, 0, 1], ![0, -1, 0], ![1, 0, 0]],
  ![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0]]]

/-- An entry of a matrix in the list. -/
def matZ (a : Fin 24) (i j : Fin 3) : ℤ := (matsZ.getD a.val fun _ _ => 0) i j

theorem matZ_orth : ∀ a i j, matZ a i 0 * matZ a j 0 + matZ a i 1 * matZ a j 1 + matZ a i 2 * matZ a j 2 = if i = j then 1 else 0 := by decide +kernel

theorem matZ_mul : ∀ a b, ∃ c : Fin 24, decide (12 ≤ c.val) = (decide (12 ≤ a.val) ^^ decide (12 ≤ b.val)) ∧
    ∀ i j, matZ c i j = matZ a i 0 * matZ b 0 j + matZ a i 1 * matZ b 1 j + matZ a i 2 * matZ b 2 j := by decide +kernel

theorem matZ_det : ∀ a, matZ a 0 0 * (matZ a 1 1 * matZ a 2 2 - matZ a 1 2 * matZ a 2 1) - matZ a 0 1 * (matZ a 1 0 * matZ a 2 2 - matZ a 1 2 * matZ a 2 0) +
    matZ a 0 2 * (matZ a 1 0 * matZ a 2 1 - matZ a 1 1 * matZ a 2 0) = 1 := by decide +kernel

theorem matZ_inv : ∀ a, ∃ b : Fin 24, decide (12 ≤ b.val) = decide (12 ≤ a.val) ∧ ∀ i j, matZ b i j = matZ a j i := by decide +kernel

/-- The 24 symmetries of the tetrahedron. -/
def tetrahedral : Symmetries where
  n := 24
  pos := by decide
  mat a i j := (matZ a i j : ℚ)
  flip a := decide (12 ≤ a.val)
  orth a i j := by
    rw [Fin.sum_univ_three]
    exact_mod_cast matZ_orth a i j
  det a := by exact_mod_cast matZ_det a
  mul a b := by
    obtain ⟨c, h1, h2⟩ := matZ_mul a b
    refine ⟨c, h1, fun i j => ?_⟩
    rw [Fin.sum_univ_three]
    exact_mod_cast h2 i j
  inv a := by
    obtain ⟨b, h1, h2⟩ := matZ_inv a
    exact ⟨b, h1, fun i j => by exact_mod_cast h2 i j⟩

/-- A signed entry of a symmetry. -/
def symZ (a : Fin 24) (i j : Fin 3) : ℤ := if 12 ≤ a.val then -matZ a i j else matZ a i j

/-- The vertices, times 40. -/
def verticesZ : Fin 8 → Fin 3 → ℤ := ![![20, 20, 20], ![20, -20, -20], ![-20, 20, -20], ![-20, -20, 20],
  ![-11, -11, -11], ![-11, 11, 11], ![11, -11, 11], ![11, 11, -11]]

theorem vertices_eq : ∀ i k, vertices i k = verticesZ i k / 40 := by decide +kernel

theorem symZ_vertices : ∀ a : Fin 24, ∀ i : Fin 8, ∃ j : Fin 8, ∀ k : Fin 3,
    verticesZ j k = symZ a k 0 * verticesZ i 0 + symZ a k 1 * verticesZ i 1 + symZ a k 2 * verticesZ i 2 := by decide +kernel

theorem sym_apply (a : Fin 24) (k l : Fin 3) : tetrahedral.sym a k l = symZ a k l := by
  have hf : tetrahedral.flip a = decide (12 ≤ a.val) := rfl
  have hr : tetrahedral.rot a k l = (matZ a k l : ℝ) := by
    show (((matZ a k l : ℤ) : ℚ) : ℝ) = _
    push_cast
    rfl
  unfold Symmetries.sym symZ
  rw [hf]
  by_cases h : 12 ≤ a.val <;> simp [h, hr]

/-- Each symmetry permutes the vertices. -/
theorem permutes : Permutes tetrahedral points := by
  intro a
  constructor
  · refine (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).2 ?_
    have h := tetrahedral.rot_mul_transpose a
    unfold Symmetries.sym
    split_ifs
    · simpa [Matrix.star_eq_conjTranspose] using h
    · exact h
  · rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := symZ_vertices a i
    refine ⟨j, ?_⟩
    ext k
    have h := congrArg (fun q : ℤ => (q : ℝ)) (hj k)
    push_cast at h
    simp only [toR3, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, vertices_eq]
    have e := sym_apply a k
    push_cast
    rw [h, e, e, e]
    ring

/-- The views `u 0 ≥ u 2 ≥ u 1 ≥ 0`. -/
def chamber : Chamber tetrahedral where
  Mem u := u 2 ≤ u 0 ∧ u 1 ≤ u 2 ∧ 0 ≤ u 1
  wedge u h := ⟨h.2.1.trans h.1, h.2.2⟩
  cover u := by
    obtain ⟨s, a, h⟩ := exists_max_view tetrahedral ![3, 1, 2] u
    refine ⟨s, a, ?_⟩
    generalize candView tetrahedral u s a = v at h
    -- the reflections in the three sides of the cone, up to the sign `-1`
    have e : ∀ (a : Fin 24) (m l : Fin 3), tetrahedral.rot a m l = (matZ a m l : ℝ) := by
      intro a m l
      show (((matZ a m l : ℤ) : ℚ) : ℝ) = _
      push_cast
      rfl
    have h1 := h true (20 : Fin 24)
    have h2 := h true (12 : Fin 24)
    have h3 := h true (2 : Fin 24)
    simp only [candView, e, Fin.sum_univ_three] at h1 h2 h3
    simp [matZ, matsZ] at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩

/-! ### The triangles of views -/

/-- The seven triangles of the cone, all in the octant 0 of positive coordinates. -/
def codes : Array (Fin 8 × WedgeCover.Tri) := #[
  (0, ![![13/31, 9/31, 9/31], ![1/3, 1/3, 1/3], ![11/31, 9/31, 11/31]]),
  (0, ![![22/31, 0, 9/31], ![565/961, 117/961, 9/31], ![1/2, 0, 1/2]]),
  (0, ![![1/2, 0, 1/2], ![565/961, 117/961, 9/31], ![13/31, 9/31, 9/31]]),
  (0, ![![1/2, 0, 1/2], ![13/31, 9/31, 9/31], ![11/31, 9/31, 11/31]]),
  (0, ![![31/49, 9/49, 9/49], ![22/31, 0, 9/31], ![1, 0, 0]]),
  (0, ![![565/961, 117/961, 9/31], ![22/31, 0, 9/31], ![31/49, 9/49, 9/49]]),
  (0, ![![565/961, 117/961, 9/31], ![31/49, 9/49, 9/49], ![13/31, 9/31, 9/31]])]

/-- The cone, cut by the plane where the sum of the coordinates is 1. -/
def base : WedgeCover.Tri := ![![1, 0, 0], ![1 / 3, 1 / 3, 1 / 3], ![1 / 2, 0, 1 / 2]]

open SeptopertClassic.ViewCover in
/-- A proof that the triangles cover the cone, as a tree of half planes. -/
def coverTree : Node :=
  .split ![-18/961, 44/961, -18/961]
    (.leaf 0 [([4/31, 0, 0, 0], 0), ([0, 0, 0, 1], 0), ([0, 0, 4/31, 0], 0)])
    (.split ![117/1922, -143/961, -117/1922]
    (.split ![-1053/29791, -1053/29791, 2574/29791]
    (.leaf 1 [([0, 0, 0, 0, 1, 0], 0), ([0, 13/31, 0, 0, 0, 0], 0), ([0, 0, 0, 0, 0, 1], 0)])
    (.split ![81/1519, -81/1519, -198/1519]
    (.leaf 4 [([0, 18/31, 0, 0, 0, 0, 0], 0), ([0, 0, 27/49, 0, 0, 0, 0], 0), ([0, 0, 0, 0, 0, 0, 1], 0)])
    (.leaf 5 [([0, 0, 0, 0, 0, 0, 1], 0), ([0, 0, 0, 0, 324/637, 0, 0], 0), ([0, 0, 0, 0, 0, 1, 0], 0)])))
    (.split ![-1458/29791, -1458/29791, 3564/29791]
    (.split ![9/62, -2/31, -9/62]
    (.leaf 2 [([0, 0, 0, 0, 0, 1, 0], 0), ([0, 0, 0, 0, 0, 0, 1], 0), ([0, 0, 0, 0, 1, 0, 0], 0)])
    (.leaf 3 [([0, 0, 0, 1, 0, 0, 0], 0), ([27/31, 0, 0, 0, 0, 0, 0], 0), ([0, 0, 0, 0, 0, 0, 1], 0)]))
    (.leaf 6 [([0, 0, 486/1519, 0, 0, 0], 0), ([0, 0, 0, 0, 0, 1], 0), ([0, 0, 0, 0, 324/637, 0], 0)])))

open SeptopertClassic.ViewCover in
theorem coverTree_valid : coverTree.check codes 0 (baseConstraints base) = true := by decide +kernel

open Noperts.Atlas.ProjectiveView in
/-- The normalized view of a pose with a view in the chamber lies in the triangle `base`. -/
theorem mem_base (p : AtlasPose ℝ) (h : chamber.Mem (fun k => rotRM_mat p.θ p.φ 0 2 k)) :
    1 ≤ AtlasProjectiveView.viewScale 0 p ∧ InTriangle (toReal base) (AtlasProjectiveView.normalizedView 0 p) := by
  set v := AtlasEdgeCertificate.viewVector p
  obtain ⟨h02, h21, h1⟩ : v 2 ≤ v 0 ∧ v 1 ≤ v 2 ∧ 0 ≤ v 1 := by
    obtain ⟨a, b, c⟩ := h
    simp only [v, SeptopertClassic.ViewCover.viewVector_eq]
    exact ⟨a, b, c⟩
  have hsign : ∀ c, 0 ≤ (AtlasProjectiveView.rootSign 0 c : ℝ) * v c := by
    intro c
    fin_cases c <;> simp [AtlasProjectiveView.rootSign] <;> linarith
  have hscale := AtlasProjectiveView.one_le_viewScale_of_sign hsign
  have hs0 : 0 < AtlasProjectiveView.viewScale 0 p := by linarith
  have hscaleEq : AtlasProjectiveView.viewScale 0 p = v 0 + v 1 + v 2 := by
    simp [AtlasProjectiveView.viewScale, AtlasProjectiveView.rootSign, Fin.sum_univ_three, v]
  refine ⟨hscale, ?_⟩
  set u := AtlasProjectiveView.normalizedView 0 p
  have hu : ∀ c, u c = v c / AtlasProjectiveView.viewScale 0 p := fun c => rfl
  have hu02 : u 2 ≤ u 0 := by rw [hu, hu]; exact div_le_div_of_nonneg_right h02 hs0.le
  have hu21 : u 1 ≤ u 2 := by rw [hu, hu]; exact div_le_div_of_nonneg_right h21 hs0.le
  have hu1 : 0 ≤ u 1 := by rw [hu]; exact div_nonneg h1 hs0.le
  have husum : u 0 + u 1 + u 2 = 1 := by
    rw [hu, hu, hu, ← add_div, ← add_div, ← hscaleEq, div_self hs0.ne']
  refine ⟨![u 0 - u 2, 3 * u 1, 2 * (u 2 - u 1)], ?_, ?_, ?_⟩
  · intro c
    fin_cases c <;> simp <;> linarith
  · simp [Fin.sum_univ_three]
    linarith
  · funext c
    fin_cases c <;> simp [affinePoint, toReal, base, Fin.sum_univ_three] <;> ring

end TriakisTetrahedron.Model
