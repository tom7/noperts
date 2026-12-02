module

public import Minimality.Type24OffOB1K0Close

/-!
# Type24OffOB1K0Close2

K0RemC4 is empty in the hole (k0RemC4_false, k0RemC4_sym_false: the B1 frame sign of resid24_frame_signs, mirror by resid24_comp_pi24 / ob1_comp_pi24); resK0K_close_v2 = resK0K_close_v1 without the K0RemC4 disjuncts.  Proof by a Haiku agent.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- The remainder C4 is empty in the hole (Regime I, unmirrored). -/
theorem k0RemC4_false {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) :
    ¬ K0RemC4 F := by
  intro hK
  have h1 := (resid24_frame_signs h.2.2.1 hO).1
  linarith [hK.2.2.2.2]

/-- The mirror remainder C4 is empty in the hole. -/
theorem k0RemC4_sym_false {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) :
    ¬ K0RemC4 (Sym.sym24 F) := by
  intro hK
  have hR : Resid24 (x ∘ Sym.pi24) := resid24_comp_pi24 h.2.2.1
  have hO' : ¬ H24K.SAT.OB1 (x ∘ Sym.pi24) := fun e => hO ((Minimality.T24.A19.ob1_comp_pi24 x).1 e)
  have h1 := (resid24_frame_signs hR hO').1
  linarith [hK.2.2.2.2]

/-- **`resK0K_close_v2`**: the closer of `resK0K_close_v1` with the two C4 remainders removed. -/
theorem resK0K_close_v2 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hR : Q45ResWAll28 F) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hK : ResK0K F s t) :
    Gen.LexAny F ∨ K0OpenRA x ∨
      K0RemTieW F t ∨ K0RemTieW (Sym.sym24 F) s ∨ K0RemTieE F t ∨ K0RemTieE (Sym.sym24 F) s := by
  rcases resK0K_close_v1 h hO hR hs ht hst hdec hK with r | r | r | r | r | r | r | r
  · exact Or.inl r
  · exact Or.inr (Or.inl r)
  · exact absurd r (k0RemC4_false h hO)
  · exact absurd r (k0RemC4_sym_false h hO)
  · exact Or.inr (Or.inr (Or.inl r))
  · exact Or.inr (Or.inr (Or.inr (Or.inl r)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl r))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr r))))

end Minimality.T24.OSpec

#print axioms Minimality.T24.OSpec.resK0K_close_v2
