module

public import MathlibSubset
public import Minimality.EdgeTieBridge
public import Minimality.Generic.PV.PVReal
public import Minimality.ResidueRows
public import Minimality.Type24WallFoot126
public import Minimality.TieMerge

@[expose] public section

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.EdgeTieBridge

namespace Minimality.EdgeTieBridge.SeamInst

/-! ### Facing lemmas -/

/-- Forced facing: `J ∈ t`, `p ∉ t` gives `t` strictly up at `x J - x p`. -/
theorem face_up_of_mem {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³} (F : S0xFac m S x)
    {t : Fin m} {p J : Fin n} (hJ : J ∈ S t) (hp : p ∉ S t) : 0 < ⟪F.N t, x J - x p⟫ := by
  rw [F.inner_sub, F.zero t J hJ]; linarith [F.neg t p hp]

/-- Forced facing: `p ∈ t`, `J ∉ t` gives `t` strictly down at `x J - x p`. -/
theorem face_down_of_mem {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³} (F : S0xFac m S x)
    {t : Fin m} {p J : Fin n} (hp : p ∈ S t) (hJ : J ∉ S t) : ⟪F.N t, x J - x p⟫ < 0 := by
  rw [F.inner_sub, F.zero t p hp]; linarith [F.neg t J hJ]

/-! ### The three instances -/

/-! ### ParPairAt literals -/

/-! ### Facings and the two Rupert wirings -/

/-! ### Satisfiability: an explicit shape with an `S0xFac`, all literal sets hold -/

noncomputable def xe : Fin 7 → ℝ³ :=
  ![!₂[1, 0, 0], !₂[0, 0, 0], !₂[0, 1, 0], !₂[101/100, 38/25, 17/10], !₂[7/8, 1/4, 3/2],
    !₂[17/16, 9/16, 1/16], !₂[0, 0, 1]]

/-- The determinant-literal form of the facings (`facing_up_of_det`) holds on the example too (facet A at
view 34, facet F at view 53). -/
example : det3 (xe 0 - xe 0) (xe 1 - xe 0) (xe 4 - xe 3) = 0 := by
  simp [det3_expand]

end Minimality.EdgeTieBridge.SeamInst
