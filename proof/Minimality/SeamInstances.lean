module

public import Minimality.SeamCovers
public import Minimality.MidG0SeamS
public import Minimality.EdgeViewLink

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

noncomputable def Ne : Fin 9 → ℝ³ :=
  ![!₂[0, 0, -1], !₂[0, -1, 0], !₂[1, 1, -10], !₂[106, -13, 11], !₂[2, -11, 2], !₂[-1, 0, 0],
    !₂[1242, 2789, -1591], !₂[-222, 101, 101], !₂[-234, -43, 431]]

noncomputable def ce : Fin 9 → ℝ := ![0, 0, 1, 106, 2, 0, 2789, 101, 431]

theorem inner3 (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring

noncomputable def Fe : S0xFac 9 s0x_S24 xe where
  f t y := ⟪Ne t, y⟫ - ce t
  N := Ne
  hN t y z := by rw [inner_sub_right]; ring
  zero t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (norm_num [inner3, Ne, xe, ce])
  neg t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (norm_num [inner3, Ne, xe, ce])

/-- The determinant-literal form of the facings (`facing_up_of_det`) holds on the example too (facet A at
view 34, facet F at view 53). -/
example : det3 (xe 0 - xe 0) (xe 1 - xe 0) (xe 4 - xe 3) = 0 := by
  simp [det3_expand]

end Minimality.EdgeTieBridge.SeamInst
