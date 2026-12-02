module

public import Minimality.Type24OffOB1B1TVStar
public import Minimality.Type24OffOB1B1TX2w

/-!
# Type24OffOB1B1TVStarC

ResC1T closed by the pi24 mirror of V* (vstar_main applied to sym24 F, transported by lexAny_sym).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym
namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

theorem c1t_main (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t)
    (h4 : 1 ≤ oblX0 x 4) (hR : ResC1T x t) : Gen.LexAny F := by
  have hR' := resB1T_of_resC1T hR
  have hd' : (x ∘ pi24) 3 - (x ∘ pi24) 0 =
      t • ((x ∘ pi24) 4 - (x ∘ pi24) 0) + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
    simp only [Function.comp_apply, pi24_0, pi24_3, pi24_4, pi24_5, hd]; abel
  have h5 : 1 ≤ oblX0 (x ∘ pi24) 5 := by
    rw [oblX0_comp_pi24]; simpa [pi24_5] using h4
  exact lexAny_sym F (vstar_main (sym24 F) hd' ht hs h5 hR')

end Minimality.T24.OSpec
