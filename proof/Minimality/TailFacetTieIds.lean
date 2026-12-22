module

public import Minimality.TailFacetTieE04
public import Minimality.Type24TailCerts

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace
open Finset

namespace Minimality.TailFacetTieIds

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24 Minimality.Frame

variable {x : Fin 7 → ℝ³}

/-- frame coordinate relations of `x3 = x0 + s (x4 - x0) + t (x5 - x0)`. -/
theorem frameCoords (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    frameY x 1 0 2 6 3 0 = 1 + s * (frameY x 1 0 2 6 4 0 - 1) + t * (frameY x 1 0 2 6 5 0 - 1) ∧
    frameY x 1 0 2 6 3 1 = s * frameY x 1 0 2 6 4 1 + t * frameY x 1 0 2 6 5 1 ∧
    frameY x 1 0 2 6 3 2 = s * frameY x 1 0 2 6 4 2 + t * frameY x 1 0 2 6 5 2 := by
  have H := Minimality.T24.ResidueRows.facts_of_fac F hs ht hq
  have e3 := H.hx3
  have h0 := H.hY0
  have c0 := congrFun e3 0
  have c1 := congrFun e3 1
  have c2 := congrFun e3 2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0] at c0 c1 c2
  simp at c0 c1 c2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- `r = 1` from `⟪N0, x3 - x6⟫ = 0`. -/
theorem r_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h0 : ⟪F.N 0, x 3 - x 6⟫ = 0) :
    frameY x 1 0 2 6 3 2 = 1 := by
  have a03 := Minimality.FacetCell236.affine_f F hs ht hq 0 3
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at a03
  have e36 := F.inner_sub 0 3 6
  rw [h0] at e36
  have f6 := F.neg 0 6 (by decide)
  have : (frameY x 1 0 2 6 3 2 - 1) * F.f 0 (x 6) = 0 := by linear_combination -a03 - e36
  have := (mul_eq_zero.1 this).resolve_right f6.ne
  linarith

/-! ### I2 -/

/-! ### I3 -/

/-! ### I4 -/

/-! ### I1 -/

end Minimality.TailFacetTieIds
