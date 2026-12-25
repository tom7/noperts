module

public import MinimalityExtra.SeptopertRegion
public import MinimalityExtra.BelowFifthPlane

/-!
# The island of Septopert Classic

Proof of `OutsideSeptopertIslandIsRupert`: the region `septopertRegion` (`SeptopertRegion.lean`) together with the plane of
`BelowFifthPlane.lean`.
-/

@[expose] public section

namespace SeptopertRegion

open MinimalityExtra

/-- The solids of the region outside the island are Rupert. -/
theorem isRupert_of_below : ∀ c ∈ septopertRegion, c ∉ {c : ℝ × ℝ × ℝ | 4.2146 ≤ 3 * c.1 + 7 * c.2.1 + 8 * septopertCos c.2.2} →
    IsRupert (Finset.univ.image (symmetricSeptopert c)) := by
  rintro ⟨x, z, m⟩ hc h
  refine solidsBelowAPlaneAreRupert.1 x z m hc ?_
  have h' : ¬ (4.2146 : ℝ) ≤ 3 * x + 7 * z + 8 * septopertCos m := h
  have h2 := not_le.1 h'
  norm_num at h2 ⊢
  exact h2

theorem isClosed_above : IsClosed {c : ℝ × ℝ × ℝ | 4.2146 ≤ 3 * c.1 + 7 * c.2.1 + 8 * septopertCos c.2.2} := by
  refine isClosed_le continuous_const ?_
  have h : Continuous fun c : ℝ × ℝ × ℝ => septopertCos c.2.2 := by
    unfold septopertCos
    exact (by fun_prop : Continuous fun c : ℝ × ℝ × ℝ => 1 - 2 * c.2.2).div (by fun_prop) fun c => by positivity
  fun_prop

theorem _root_.MinimalityExtra.outsideSeptopertIslandIsRupert : OutsideSeptopertIslandIsRupert := by
  refine ⟨⟨septopertClassicIsInRegion.1, ?_⟩, fun x z m h1 h2 h3 h4 h5 h => isRupert_of_notMem isRupert_of_below ⟨h1, h2, h3, h4, h5⟩ h,
    fun a p q H h => exists_mem_of_not_isRupert isRupert_of_below H h, fun γ hγ h0 h1 => exists_isRupert_of_path isRupert_of_below isClosed_above hγ h0 h1⟩
  norm_num [septopertClassicNumbers, septopertCos]

end SeptopertRegion
