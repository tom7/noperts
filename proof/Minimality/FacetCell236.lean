module

public import MathlibSubset
public import Minimality.K02General

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Minimality.FacetCell236

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Z0
  Minimality.T24.ResidueRows Minimality.T24.TailCerts Minimality.Frame Minimality.RimCell
  Minimality.TailFlipFacet

/-- affine dependence of every facet function on the frame coordinates (origin `x 1`). -/
theorem affine_f {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (k : Fin 9) (i : Fin 7) :
    F.f k (x i) = F.f k (x 1) + frameY x 1 0 2 6 i 0 * (F.f k (x 0) - F.f k (x 1))
      + frameY x 1 0 2 6 i 1 * (F.f k (x 2) - F.f k (x 1))
      + frameY x 1 0 2 6 i 2 * (F.f k (x 6) - F.f k (x 1)) := by
  obtain ⟨Y, hY_eq⟩ : ∃ Y, Y = frameY x 1 0 2 6 := ⟨_, rfl⟩
  have H : Facts Y s t := hY_eq ▸ facts_of_fac F hs ht hx3
  rw [← hY_eq]
  let c : Fin 7 → ℝ := fun j => (if j = i then 1 else 0) - (if j = 0 then Y i 0 else 0)
    - (if j = 2 then Y i 1 else 0) - (if j = 6 then Y i 2 else 0)
  have hc : ∑ j, c j • frameY x 1 0 2 6 j = 0 := by
    rw [← hY_eq]
    fin_cases i <;> (ext l; fin_cases l <;>
      simp [Fin.sum_univ_seven, c, H.hY0, H.hY1, H.hY2, H.hY6])
  have h := rel_f F c hc k
  fin_cases i <;> (simp [Fin.sum_univ_seven, c] at h ⊢) <;>
    linear_combination h

end Minimality.FacetCell236
