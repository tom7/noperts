module

public import Minimality.K02General
public import Minimality.TailLam2Neg

@[expose] public section

set_option autoImplicit false

namespace Minimality.NotFacetBundle

open scoped Matrix
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Z0 Minimality.T24.Sym Minimality.Frame
  Minimality.TailFlipFacet Minimality.TailLam2Neg Minimality.K02General

/-- Mirror of `TailFlipFacet.facetCellF_of_q_lt_b` under `pi24 = (2 6)(4 5)`:
if `r < f` in `x`'s frame (`frameY x 1 0 2 6 3 2 < frameY x 1 0 2 6 5 2`),
then `FacetCellF F` holds (at facet `025`). -/
theorem facetCellF_of_r_lt_f {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hrf : frameY x 1 0 2 6 3 2 < frameY x 1 0 2 6 5 2) : FacetCellF F := by
  have hdet : (frameE x 1 0 2 6).det ≠ 0 := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have h3 : frameY (x ∘ pi24) 1 0 2 6 3 1 = frameY x 1 0 2 6 3 2 := by
    rw [frameY_pi24 hdet 3]; rfl
  have h4 : frameY (x ∘ pi24) 1 0 2 6 4 1 = frameY x 1 0 2 6 5 2 := by
    rw [frameY_pi24 hdet 4]; rfl
  have hqb : frameY (x ∘ pi24) 1 0 2 6 3 1 < frameY (x ∘ pi24) 1 0 2 6 4 1 := by
    rw [h3, h4]; exact hrf
  exact facetCellF_sym F (facetCellF_of_q_lt_b (sym24 F) ht hs
    (by simpa [pi24, add_comm] using hx3) hqb)

/-- Bundle of all four shape inequalities implied by `¬ FacetCellF F`:
`q ≥ b`, `r ≥ f`, `d4 ≤ d0`, and `d5 ≤ d0` in `x`'s frame. -/
theorem notFacet_bundle {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hno : ¬ FacetCellF F) :
    frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
    frameY x 1 0 2 6 5 2 ≤ frameY x 1 0 2 6 3 2 ∧
    dD (frameY x 1 0 2 6) 4 ≤ dD (frameY x 1 0 2 6) 0 ∧
    dD (frameY x 1 0 2 6) 5 ≤ dD (frameY x 1 0 2 6) 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hlt; push Not at hlt
    exact hno (facetCellF_of_q_lt_b F hs ht hx3 hlt)
  · by_contra hlt; push Not at hlt
    exact hno (facetCellF_of_r_lt_f F hs ht hx3 hlt)
  · by_contra hlt; push Not at hlt
    exact hno (facetCellF_of_d0_lt_d4 F hs ht hx3 hlt)
  · by_contra hlt; push Not at hlt
    exact hno (facetCellF_of_d0_lt_d5 F hs ht hx3 hlt)

/-- `pi24` transport of `dD`: `dD (fun j => Y (pi24 j) ∘ sg) i = dD Y (pi24 i)`,
so `d4 ≤ d0` and `d5 ≤ d0` map to each other under `pi24`. -/
theorem dD_pi24 (Y : Fin 7 → Fin 3 → ℝ) (i : Fin 7) :
    dD (fun j => Y (pi24 j) ∘ sg) i = dD Y (pi24 i) := by
  have e : ∀ j, (Y (pi24 j) ∘ sg) = ![Y (pi24 j) 0, Y (pi24 j) 2, Y (pi24 j) 1] := by
    intro j; funext c; fin_cases c <;> simp [sg, Equiv.swap_apply_def]
  simp only [dD, e]
  have h3 : pi24 3 = 3 := rfl
  have h6 : pi24 6 = 2 := rfl
  have h2 : pi24 2 = 6 := rfl
  rw [h3, h6, h2]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
  ring

end Minimality.NotFacetBundle
