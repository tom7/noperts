module

public import MinimalityExtra.WideRigid
public import MinimalityExtra.NineFacesRigidViews
public import MinimalityExtra.OnlyGlobal

/-!
# A solid with nine faces that is not locally Rupert

The solid is given by nine planes with integer normals. Its 14 vertices are rational, and `NineFaces.pts` are the vertices times their
common denominator. The covers of the views are in `MinimalityExtra.NineFacesRigidViews`.
-/

@[expose] public section

namespace MinimalityExtra
open scoped RealInnerProductSpace

namespace NineFaces
open ViewCover (V3)
open WideCover

/-- The normals of the planes. -/
def nrm : Fin 9 → V3 := ![(124, 2009, 908), (1943, 106, -6), (-844, 879, 2019), (1022, 1015, -1591), (-704, 1031, -1119), (1575, -1412, 109), (-1479, -273, -1440), (-15, -1543, 1175), (-1397, -1431, 275)]
/-- The three planes through each vertex. -/
def tri : Fin 14 → Fin 9 × Fin 9 × Fin 9 := ![(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 3, 4), (1, 2, 5), (1, 3, 5), (2, 4, 6), (2, 5, 7), (2, 6, 8), (2, 7, 8), (3, 4, 6), (3, 5, 6), (5, 6, 8), (5, 7, 8)]
/-- Three vertices in each plane. -/
def fac : Fin 9 → Fin 14 × Fin 14 × Fin 14 := ![(0, 1, 2), (0, 1, 4), (0, 2, 4), (1, 3, 5), (2, 3, 6), (4, 5, 7), (6, 8, 10), (7, 9, 13), (8, 9, 12)]

theorem planes : PlanesOk nrm 1000 den (fun i : Fin 14 => pts.getD i (0, 0, 0)) tri := by unfold PlanesOk; decide +kernel

theorem faces : ∀ f, dz (nrm f) (pts.getD (fac f).1 (0, 0, 0)) = 1000 * den ∧ dz (nrm f) (pts.getD (fac f).2.1 (0, 0, 0)) = 1000 * den ∧
    dz (nrm f) (pts.getD (fac f).2.2 (0, 0, 0)) = 1000 * den ∧
    dtz (pts.getD (fac f).1 (0, 0, 0)) (pts.getD (fac f).2.1 (0, 0, 0)) (pts.getD (fac f).2.2 (0, 0, 0)) ≠ 0 := by decide +kernel

theorem nrm_eq (f : Fin 9) : nineFaceNormals f = toR (nrm f) := by
  fin_cases f <;> simp [nineFaceNormals, toR, nrm]

theorem bounds (x : ℝ³) (h : ∀ f, ⟪toR (nrm f), x⟫ ≤ ((1000 : ℤ) : ℝ)) (k : Fin 3) : |x k| ≤ 2 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  simp only [ViewCover.inner3, toR, nrm, Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  push_cast at h0 h1 h2 h3 h4 h5 h6 h7 h8
  rw [abs_le]
  fin_cases k <;> constructor <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

theorem pad (i : ℕ) (hi : 14 ≤ i) : pts.getD i (0, 0, 0) = (0, 0, 0) := by
  by_cases h : i < 14
  · omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show pts.length ≤ i from not_lt.mp h)]
    rfl

end NineFaces

open NineFaces in
theorem nineFacesNotLocallyRupert : NineFacesNotLocallyRupert := by
  obtain ⟨v, h1, h2, h3, h4⟩ := WideCover.solid (by decide +kernel) pad (by norm_num) planes fac faces bounds root00 root01 root10 root11 root20 root21
  refine ⟨v, ?_, h2, fun f => ?_, h4, rigidIsNotLocallyRupert 14 v (by norm_num) h4⟩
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
