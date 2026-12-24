module

public import MinimalityExtra.WideRigid
public import MinimalityExtra.EightFacesRigidViews
public import MinimalityExtra.OnlyGlobal

/-!
# A solid with eight faces that is not locally Rupert

The solid is given by eight planes with integer normals. Its 12 vertices are rational, and `EightFaces.pts` are the vertices times their
common denominator. The covers of the views are in `MinimalityExtra.EightFacesRigidViews`.
-/

@[expose] public section

namespace MinimalityExtra
open scoped RealInnerProductSpace

namespace EightFaces
open ViewCover (V3)
open WideCover

/-- The normals of the planes. -/
def nrm : Fin 8 → V3 := ![(32, -10, 26), (-7, -39, 15), (-26, -25, 30), (45, 6, -5), (-9, 10, 41), (-17, -26, -27), (-20, 31, 3), (-1, 14, -32)]
/-- The three planes through each vertex. -/
def tri : Fin 12 → Fin 8 × Fin 8 × Fin 8 := ![(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 3, 4), (1, 2, 5), (1, 3, 5), (2, 4, 6), (2, 5, 6), (3, 4, 6), (3, 5, 7), (3, 6, 7), (5, 6, 7)]
/-- Three vertices in each plane. -/
def fac : Fin 8 → Fin 12 × Fin 12 × Fin 12 := ![(0, 1, 2), (0, 1, 4), (0, 2, 4), (1, 3, 5), (2, 3, 6), (4, 5, 7), (6, 7, 8), (9, 10, 11)]

theorem planes : PlanesOk nrm 20 den (fun i : Fin 12 => pts.getD i (0, 0, 0)) tri := by unfold PlanesOk; decide +kernel

theorem faces : ∀ f, dz (nrm f) (pts.getD (fac f).1 (0, 0, 0)) = 20 * den ∧ dz (nrm f) (pts.getD (fac f).2.1 (0, 0, 0)) = 20 * den ∧
    dz (nrm f) (pts.getD (fac f).2.2 (0, 0, 0)) = 20 * den ∧
    dtz (pts.getD (fac f).1 (0, 0, 0)) (pts.getD (fac f).2.1 (0, 0, 0)) (pts.getD (fac f).2.2 (0, 0, 0)) ≠ 0 := by decide +kernel

theorem nrm_eq (f : Fin 8) : eightFaceNormals f = toR (nrm f) := by
  fin_cases f <;> simp [eightFaceNormals, toR, nrm]

theorem bounds (x : ℝ³) (h : ∀ f, ⟪toR (nrm f), x⟫ ≤ ((20 : ℤ) : ℝ)) (k : Fin 3) : |x k| ≤ 2 := by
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

theorem pad (i : ℕ) (hi : 12 ≤ i) : pts.getD i (0, 0, 0) = (0, 0, 0) := by
  by_cases h : i < 14
  · interval_cases i <;> rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show pts.length ≤ i from not_lt.mp h)]
    rfl

end EightFaces

open EightFaces in
theorem eightFacesNotLocallyRupert : EightFacesNotLocallyRupert := by
  obtain ⟨v, h1, h2, h3, h4⟩ := WideCover.solid (by decide +kernel) pad (by norm_num) planes fac faces bounds root00 root01 root10 root11 root20 root21
  refine ⟨v, ?_, h2, fun f => ?_, h4, rigidIsNotLocallyRupert 12 v (by norm_num) h4⟩
  · rw [h1]
    ext x
    simp only [nrm_eq]
    exact Iff.of_eq (by push_cast; rfl)
  · obtain ⟨i, j, k, hi, a, b, c⟩ := h3 f
    refine ⟨i, j, k, hi, ?_⟩
    simp only [nrm_eq]
    rintro l (rfl | rfl | rfl)
    · rw [a]; norm_num
    · rw [b]; norm_num
    · rw [c]; norm_num

end MinimalityExtra
