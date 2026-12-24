module

public import MinimalityExtra.Simplicial.Types
public import SeptopertFamily.Basic
public import Mathlib.Analysis.Normed.Affine.Isometry

@[expose] public section

/-!
# The Septopert family with real parameters

`SeptopertFamily.familyVerts` (`SeptopertFamily/Basic.lean`) is the family of 7-point solids with
the symmetry of a cube corner (the group C₃ᵥ), with integer parameters. `c3vVerts` is the same
family with real parameters. `InFamily V` says that `V` is similar to a member. A scaling of the
points is a scaling of the parameters, so a congruence is enough in the definition.

Not every member is a nopert: many are Rupert, and some are not solids.
-/

namespace Simplicial

/-- The labelled points of the family member with parameters `t`. -/
noncomputable def c3vPoint (t : Fin 5 → ℝ) : Fin 7 → ℝ³ :=
  ![!₂[t 0, t 1, t 1], !₂[t 1, t 0, t 1], !₂[t 1, t 1, t 0],
    !₂[t 2, t 3, t 3], !₂[t 3, t 2, t 3], !₂[t 3, t 3, t 2], !₂[t 4, t 4, t 4]]

/-- The points of the family member with parameters `t`. -/
noncomputable def c3vVerts (t : Fin 5 → ℝ) : Finset ℝ³ := Finset.univ.image (c3vPoint t)

/-- `V` is similar to a member of the Septopert family. -/
def InFamily (V : Finset ℝ³) : Prop :=
  ∃ (t : Fin 5 → ℝ) (g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³), V = (c3vVerts t).image g

/-- The integer family is the real family at integer parameters. -/
theorem familyVerts_eq_c3vVerts (x : Fin 5 → ℤ) :
    SeptopertFamily.familyVerts x = c3vVerts (fun i => (x i : ℝ)) := by
  ext p
  simp only [SeptopertFamily.familyVerts, c3vVerts, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, c3vPoint]
  simp [eq_comm]

/-- The family contains its scaled members. -/
theorem c3vVerts_smul (s : ℝ) (t : Fin 5 → ℝ) :
    c3vVerts (fun i => s * t i) = (c3vVerts t).image (s • ·) := by
  rw [c3vVerts, c3vVerts, Finset.image_image]
  congr 1
  funext i
  ext j
  fin_cases i <;> fin_cases j <;> simp [c3vPoint]

/-- The mirror image of a member is similar to a member. -/
theorem InFamily.neg {V : Finset ℝ³} (h : InFamily V) : InFamily (V.image Neg.neg) := by
  obtain ⟨t, g, rfl⟩ := h
  refine ⟨t, g.trans (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv, ?_⟩
  rw [Finset.image_image]
  rfl

/-- The Septopert, labelled as in type 34, is the member with parameters `(-7, 7, 3, -4, 7)`. -/
theorem ofInt_sample_four : ofInt (sample 4) = c3vPoint ![-7, 7, 3, -4, 7] := by
  funext i
  ext j
  fin_cases i <;> fin_cases j <;> simp [ofInt, sample, c3vPoint]

end Simplicial

end
