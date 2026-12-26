module

public import MinimalityExtra
public import MinimalityExtra.PlaneSolid
public import MinimalityExtra.FarFits
public import MinimalityExtra.IntegerSolid
public import MinimalityExtra.EightFaceNopertRigidViews
public import MinimalityExtra.EightFaceNopertNearViews
public import EightFaceNopert.SolidModel

/-!
# A Nopert with eight faces, given its far tables

The solid `{x | ⟪n, x⟫ ≤ 1000 for the eight normals n}` has 12 vertices (`vert`) and no symmetry. Its vertices are rational, and `pts` are
the vertices times their common denominator `den`. Each vertex lies on exactly three planes.

* `rigid_vert`: it is rigid to first order at every view.
* `near`: if a shadow fits into a shadow, even with contact, and the relative rotation has an angle `θ` with `tan (θ / 2) ≤ 1 / 768`
  (up to 0.149 degrees), then the two copies have the same orientation.
* `fitsOnlyWithin_of_farTables`: if the far tables are valid, a shadow fits into a shadow only for such small relative rotations.

So the solid is a robust Nopert, and so are all solids with nearly the same eight planes, given the far tables. This hypothesis is tested by
the program `checkEightFaceNopertFar`, which is compiled code; the kernel does not check it.
-/

@[expose] public section

namespace MinimalityExtra
open Matrix Noperts
open scoped RealInnerProductSpace

namespace EightFaceNopert
open ViewCover (V3)
open WideCover

/-- The normals of the planes. -/
def nrm : Fin 8 → V3 := ![(1059, 1200, 795), (-1234, 1826, -1082), (-1323, -555, -1746), (409, -1547, -585), (-1675, -298, 610),
  (1425, -528, 542), (-534, -262, 1606), (1047, 1438, -931)]
/-- The three planes through each vertex. -/
def tri : Fin 12 → Fin 8 × Fin 8 × Fin 8 := ![(0, 1, 6), (0, 1, 7), (0, 5, 6), (0, 5, 7), (1, 2, 4), (1, 2, 7), (1, 4, 6), (2, 3, 4),
  (2, 3, 7), (3, 4, 6), (3, 5, 6), (3, 5, 7)]
/-- Three vertices in each plane. -/
def fac : Fin 8 → Fin 12 × Fin 12 × Fin 12 := ![(0, 1, 2), (0, 1, 4), (4, 5, 7), (7, 8, 9), (4, 6, 7), (2, 3, 10), (0, 2, 6), (1, 3, 5)]
/-- The vertex number `i`, times `den`. -/
def ptz (i : Fin 12) : V3 := pts.getD i (0, 0, 0)

/-- The vertices. -/
noncomputable def vert (i : Fin 12) : ℝ³ := (den : ℝ)⁻¹ • toR (ptz i)

theorem den_pos : 0 < den := by decide +kernel

theorem toR_eq (i : Fin 12) : toR (ptz i) = (den : ℝ) • vert i := by
  have : (den : ℝ) ≠ 0 := by exact_mod_cast den_pos.ne'
  rw [vert, smul_inv_smul₀ this]

theorem planes : PlanesOk nrm 1000 den ptz tri := by unfold PlanesOk; decide +kernel
theorem below : PlaneSolid.Below nrm tri := by unfold PlaneSolid.Below; decide +kernel
theorem meet : PlaneSolid.Meet nrm tri := by unfold PlaneSolid.Meet; decide +kernel
theorem incident : PlaneSolid.Incident nrm 1000 den ptz tri fac := by unfold PlaneSolid.Incident; decide +kernel
theorem nrm_injective : Function.Injective nrm := by unfold Function.Injective; decide +kernel

theorem nrm_eq : eightFaceNopertNormals = fun f => toR (nrm f) := by
  funext f
  fin_cases f <;> simp [eightFaceNopertNormals, toR, nrm]

theorem bounds (x : ℝ³) (h : ∀ f, ⟪toR (nrm f), x⟫ ≤ ((1000 : ℤ) : ℝ)) (k : Fin 3) : |x k| ≤ 2 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  simp only [ViewCover.inner3, toR, nrm, Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7
  push_cast at h0 h1 h2 h3 h4 h5 h6 h7
  rw [abs_le]
  fin_cases k <;> constructor <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

theorem coords (i : Fin 12) : ((pts.getD i (0, 0, 0)).1 : ℝ) = den * vert i 0 ∧ ((pts.getD i (0, 0, 0)).2.1 : ℝ) = den * vert i 1 ∧
    ((pts.getD i (0, 0, 0)).2.2 : ℝ) = den * vert i 2 := by
  have e := toR_eq i
  rw [ptz] at e
  generalize pts.getD i (0, 0, 0) = p at e
  refine ⟨?_, ?_, ?_⟩
  · simpa [toR] using congrFun (congrArg (fun p : ℝ³ => p.ofLp) e) 0
  · simpa [toR] using congrFun (congrArg (fun p : ℝ³ => p.ofLp) e) 1
  · simpa [toR] using congrFun (congrArg (fun p : ℝ³ => p.ofLp) e) 2

/-- The points `vert` span the polytope with the eight given planes. -/
theorem hull_vert : convexHull ℝ (Set.range vert) = {x : ℝ³ | ∀ f, ⟪eightFaceNopertNormals f, x⟫ ≤ 1000} := by
  rw [hull_of_planes den_pos planes toR_eq (isBounded_of_coords bounds), nrm_eq]
  push_cast
  rfl

theorem pad (i : ℕ) (hi : 12 ≤ i) : pts.getD i (0, 0, 0) = (0, 0, 0) := by
  by_cases h : i < 14
  · interval_cases i <;> rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show pts.length ≤ i from not_lt.mp h)]
    rfl

/-- **The solid is rigid to first order at every view.** -/
theorem rigid_vert : RigidToFirstOrder vert := by
  refine rigid_of_covers (P := pts) ⟨⟨by decide +kernel, by norm_num, den_pos⟩, coords, pad⟩ ?_ root00 root01 root10 root11 root20 root21
  rw [hull_vert]
  intro f
  simp

theorem scaled : NearCover.Scaled vert den EightFaceNopertNear.pts := by
  have e : ∀ i : Fin 12, EightFaceNopertNear.pts.getD i (0, 0, 0) = pts.getD i (0, 0, 0) := by decide +kernel
  exact ⟨den_pos, rfl, fun i => by rw [e]; exact coords i⟩

/-- **No fit near the trivial poses, with an explicit radius.** The trace of `Roᵀ Ri` is `1 + 2 cos θ` for the angle `θ` of the relative
rotation, and the bound belongs to `tan (θ / 2) = 1 / 768`. -/
theorem near : ∀ Ri ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ o,
    (3 * ((768 : ℕ) : ℝ) ^ 2 - 1) / (((768 : ℕ) : ℝ) ^ 2 + 1) ≤ (Roᵀ * Ri).trace → ShadowFits vert Ri o Ro → Ri = Ro :=
  fun _ hRi _ hRo _ ht hf => NearCover.eq_of_shadowFits scaled EightFaceNopertNear.rows_ok EightFaceNopertNear.good (by decide) hRi hRo ht hf

/-- The points of the model are the vertices. -/
theorem den_mul_vertices : ∀ i : Fin 12,
    (den : ℚ) * _root_.EightFaceNopert.vertices i 0 = (pts.getD i (0, 0, 0)).1 ∧
    (den : ℚ) * _root_.EightFaceNopert.vertices i 1 = (pts.getD i (0, 0, 0)).2.1 ∧
    (den : ℚ) * _root_.EightFaceNopert.vertices i 2 = (pts.getD i (0, 0, 0)).2.2 := by
  decide +kernel

theorem toR3_vertices (i : Fin 12) : toR3 (_root_.EightFaceNopert.vertices i) = vert i := by
  have hd : (den : ℝ) ≠ 0 := by exact_mod_cast den_pos.ne'
  obtain ⟨h0, h1, h2⟩ := den_mul_vertices i
  obtain ⟨c0, c1, c2⟩ := coords i
  have h0' : (den : ℝ) * (_root_.EightFaceNopert.vertices i 0 : ℝ) = (pts.getD i (0, 0, 0)).1 := by exact_mod_cast h0
  have h1' : (den : ℝ) * (_root_.EightFaceNopert.vertices i 1 : ℝ) = (pts.getD i (0, 0, 0)).2.1 := by exact_mod_cast h1
  have h2' : (den : ℝ) * (_root_.EightFaceNopert.vertices i 2 : ℝ) = (pts.getD i (0, 0, 0)).2.2 := by exact_mod_cast h2
  ext j
  fin_cases j
  · simpa [toR3] using mul_left_cancel₀ hd (h0'.trans c0)
  · simpa [toR3] using mul_left_cancel₀ hd (h1'.trans c1)
  · simpa [toR3] using mul_left_cancel₀ hd (h2'.trans c2)

/-- **Fits of the solid have nearly the same orientation**, given valid far tables. -/
theorem fitsOnlyWithin_of_farTables (h : _root_.EightFaceNopert.FarTablesValid) : FitsOnlyWithin vert 768 := by
  rw [← funext toR3_vertices]
  refine MinimalityExtra.fitsOnlyWithin_of_farTables _root_.EightFaceNopert.vertices_sq_norm_bounds ?_
  rw [show (1 / ((768 : ℕ) : ℚ) ^ 2) = 1 / 768 ^ 2 by norm_num]
  exact h

/-- The solid is a robust Nopert, if shadows of the solid fit into shadows only for relative rotations with `tan (θ / 2) ≤ 1 / 768`. -/
theorem eightFacesIsRobustNopert_of_far (far : FitsOnlyWithin vert 768) : EightFacesIsRobustNopert :=
  ⟨vert, hull_vert, robust_of_far_near rigid_vert far near⟩

/-- The solid is a robust Nopert, given valid far tables. -/
theorem eightFacesIsRobustNopert_of_farTables (h : _root_.EightFaceNopert.FarTablesValid) : EightFacesIsRobustNopert :=
  eightFacesIsRobustNopert_of_far (fitsOnlyWithin_of_farTables h)

/-- All solids whose eight planes are close to those of the solid have eight faces and are not Rupert, if shadows of the solid fit into shadows
only for relative rotations with `tan (θ / 2) ≤ 1 / 768`. -/
theorem nopertsWithEightFaces_of_far (far : FitsOnlyWithin vert 768) : NopertsWithEightFaces := by
  have k := PlaneSolid.nopertsWithFaces (c := 1000) (by norm_num) den_pos ⟨below, meet, incident, nrm_injective⟩ toR_eq
    (isBounded_of_coords fun x hx => bounds x (by exact_mod_cast hx))
    (robust_of_far_near rigid_vert far near).2
  rw [NopertsWithEightFaces, nrm_eq]
  exact_mod_cast k

/-- All solids whose eight planes are close to those of the solid have eight faces and are not Rupert, given valid far tables. -/
theorem nopertsWithEightFaces_of_farTables (h : _root_.EightFaceNopert.FarTablesValid) : NopertsWithEightFaces :=
  nopertsWithEightFaces_of_far (fitsOnlyWithin_of_farTables h)

end EightFaceNopert

end MinimalityExtra
