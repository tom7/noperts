module

public import MinimalityExtra.ClosedFitBelow

/-!
# Rupert solids in the region of the symmetric Noperts

Proofs of `SolidsBelowAClosedFitAreRupert` and `SeptopertRegionContainsRupertSolids`. The solid `symmetricSeptopert (x, z, m)` is `cap x z p` for unit vectors
`p`, up to the scale `√(m² + 2)` and the order of the points. So both follow from `ClosedFitBelow.lean`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace ClosedFitBelow

open Robust ArcCap ThreefoldNear MinimalityExtra

/-- The unit vectors along the three edges at the apex. -/
noncomputable def edgesM (m : ℝ) : Fin 3 → ℝ³ :=
  ![(√(m ^ 2 + 2))⁻¹ • !₂[-m, 1, 1], (√(m ^ 2 + 2))⁻¹ • !₂[1, -m, 1], (√(m ^ 2 + 2))⁻¹ • !₂[1, 1, -m]]

theorem sym_edgesM (m : ℝ) : Sym (septopertCos m) (edgesM m) := by
  have hD : 0 < m ^ 2 + 2 := by positivity
  have hi : (√(m ^ 2 + 2))⁻¹ * (√(m ^ 2 + 2))⁻¹ = (m ^ 2 + 2)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hD.le]
  have key : ∀ a b : ℝ³, ⟪(√(m ^ 2 + 2))⁻¹ • a, (√(m ^ 2 + 2))⁻¹ • b⟫ = (m ^ 2 + 2)⁻¹ * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) := fun a b => by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hi, Robust.inner3]
  intro i j
  fin_cases i <;> fin_cases j <;> refine (key _ _).trans ?_ <;> simp [septopertCos] <;> field_simp <;> ring

theorem symmetricSeptopert_eq (x z m : ℝ) (i : Fin 7) :
    symmetricSeptopert (x, z, m) i = √(m ^ 2 + 2) • cap x z (edgesM m) (![1, 2, 3, 4, 5, 6, 0] i) := by
  have hr : √(m ^ 2 + 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  generalize hs : √(m ^ 2 + 2) = s at hr
  ext k
  fin_cases i <;> fin_cases k <;> simp [symmetricSeptopert, cap, capSolid, edgesM, hs] <;> field_simp <;> ring

/-- The two forms of the solid. -/
theorem isRupert_symmetricSeptopert {x z m : ℝ} [DecidableEq ℝ³] (h : IsRupert (Finset.univ.image (cap x z (edgesM m)))) :
    IsRupert (Finset.univ.image (symmetricSeptopert (x, z, m))) := by
  have hr : √(m ^ 2 + 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h1 := CompactFamily.isRupert_image_smul hr h
  convert h1 using 1
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, (symmetricSeptopert_eq x z m i).symm⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j : Fin 7, (![1, 2, 3, 4, 5, 6, 0] : Fin 7 → Fin 7) j = i := by revert i; decide
    exact ⟨j, symmetricSeptopert_eq x z m j⟩

theorem _root_.MinimalityExtra.solidsBelowAClosedFitAreRupert : SolidsBelowAClosedFitAreRupert := by
  intro x z z' m g t f r L U X Y hg x0 x1 g0 g1 z1 t0 t1 f0 f1 hr hr2 hL hL2 hU hX hY hrx hrs j m' n hz' hzz
  refine isRupert_symmetricSeptopert (isRupert_below_num (hg ▸ sym_edgesM m) x0 x1 g0 g1 z1 t0 t1 f0 f1 hr hr2 hL hL2 hU hX hY hrx hrs ?_ m' n hz' hzz)
  unfold side1
  linarith only [j]

theorem cos_bounds {m : ℝ} (h0 : 1 / 2 ≤ m) (h1 : m ≤ 10001 / 20000) : -1 / 20000 ≤ septopertCos m ∧ septopertCos m ≤ 0 := by
  have hD : 0 < m ^ 2 + 2 := by positivity
  rw [septopertCos]
  exact ⟨by rw [le_div_iff₀ hD]; linarith [sq_nonneg m], div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le⟩

theorem _root_.MinimalityExtra.septopertRegionContainsRupertSolids : SeptopertRegionContainsRupertSolids := by
  refine ⟨fun x z m x0 x1 z0 z1 m0 m1 => ?_, ?_⟩
  · obtain ⟨g0, g1⟩ := cos_bounds m0 m1
    exact isRupert_symmetricSeptopert (isRupert_box (sym_edgesM m) x0 x1 z0 z1 g0 g1)
  · obtain ⟨g0, g1⟩ := cos_bounds (m := 10001 / 20000) (by norm_num) le_rfl
    refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, ?_⟩
    change SeptopertWalls (161 / 200) (51 / 200) (septopertCos (10001 / 20000))
    have gg : septopertCos (10001 / 20000) ^ 2 ≤ 1 / 20000 := by nlinarith
    have gg0 := sq_nonneg (septopertCos (10001 / 20000))
    generalize septopertCos (10001 / 20000) = g at g0 g1 gg gg0
    refine ⟨by norm_num, by linarith, fun ρ _ => ?_⟩
    -- the three coefficients
    obtain ⟨A, hA⟩ : ∃ A, A = g ^ 2 * (2 * (161 / 200 : ℝ) ^ 2 - 3 * (161 / 200) + 51 / 200 + 1) +
      g * (4 * (161 / 200) ^ 2 + 6 * (161 / 200) * (51 / 200) - 2 * (161 / 200) + (51 / 200) ^ 2 - 5 * (51 / 200)) +
        (2 * (161 / 200) ^ 2 + 2 * (161 / 200) * (51 / 200) - 3 * (161 / 200) + (51 / 200) ^ 2 + 1) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = g ^ 2 * (14 * (161 / 200 : ℝ) ^ 2 + 12 * (161 / 200) * (51 / 200) - 13 * (161 / 200) + 2 * (51 / 200) ^ 2 - 7 * (51 / 200) + 2) +
      g * (4 * (161 / 200) ^ 2 + 4 * (161 / 200) * (51 / 200) - 6 * (161 / 200) + 2 * (51 / 200) ^ 2 + 4) +
        (-2 * (161 / 200) ^ 2 + 3 * (161 / 200) - 51 / 200 - 2) := ⟨_, rfl⟩
    obtain ⟨C, hC⟩ : ∃ C, C = g ^ 2 * (2 * (161 / 200 : ℝ) ^ 2 - 2 * (161 / 200) + 1) +
      g * (4 * (161 / 200) ^ 2 + 6 * (161 / 200) * (51 / 200) - 4 * (161 / 200) + (51 / 200) ^ 2 - 3 * (51 / 200)) +
        (2 * (161 / 200) ^ 2 + 2 * (161 / 200) * (51 / 200) - 2 * (161 / 200) + (51 / 200) ^ 2 - 51 / 200 + 1) := ⟨_, rfl⟩
    rw [← hA, ← hB, ← hC]
    have A0 : 3565 / 10000 ≤ A := by rw [hA]; linarith only [g0, gg0]
    have B0 : -11363 / 10000 ≤ B := by rw [hB]; linarith only [g0, gg0]
    have C0 : 9066 / 10000 ≤ C := by rw [hC]; linarith only [g1, gg0]
    have B1 : B ≤ 0 := by rw [hB]; linarith only [g1, gg]
    clear hA hB hC
    rcases le_total 0 ρ with h | h
    · linarith only [A0, mul_nonneg h (sub_nonneg.2 B0), mul_nonneg (sq_nonneg ρ) (sub_nonneg.2 C0), sq_nonneg (ρ - 11363 / 18132)]
    · linarith only [A0, mul_nonneg_of_nonpos_of_nonpos B1 h, mul_nonneg (sq_nonneg ρ) (show 0 ≤ C by linarith only [C0])]

end ClosedFitBelow
