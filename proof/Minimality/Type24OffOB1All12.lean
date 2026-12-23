module

public import MathlibSubset
public import Minimality.Type24OffOB1All10
public import Minimality.Type24OffOB1R25z

/-!
# Type 24 off-`OB1`: the `R25z` cut as a conjunct of the residue (job OFFR25Z2)

nopert229 notes/RESMAP-OFFOB1.md sections OFFR25Z and OFFR25Z2.  `J64RightG10` adds `R25zCut` on both sides to
`J64RightG9`; on the hole the cut holds (`r25zCut_of_hole`), so the off-`OB1` Prop at `Q45ResWAll12` is equivalent
to the one at `Q45ResWAll11`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- **`J64RightG9` with the `R25z` cut on both sides** (`F` and, through `π24`, `sym24 F`). -/
def J64RightG10 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  J64RightG9 F ∧ R25zCut F ∧ R25zCut (Sym.sym24 F)

/-- [PROVED] On the hole, `J64RightG9 ⊆ J64RightG10`. -/
private theorem all12_rightG10_of {F : S0xFac 9 s0x_S24 x} (h : J64RightG9 F) (hF : HoleFull x F) : J64RightG10 F :=
  ⟨h, (r25zCut_of_hole hF).1, (r25zCut_of_hole hF).2⟩

/-- [OPEN residue] **`Q45ResWAll11` with `J64RightG10` for `J64RightG9`**. -/
def Q45ResWAll12 (F : S0xFac 9 s0x_S24 x) : Prop :=
  NoWall45 x ∧ NoK0S3 F ∧ Q45ResWR33 F ∧ Q45ResWR34 F ∧ Q45ResWR24 F ∧
    (Q45ResWR31 F ∧ J64RightG10 F ∧ J64JL3 F ∧ J64JL3 (Sym.sym24 F)) ∧
    (Q45ResWR9 F ∧ K0S3TieRes F ∧ K0V61Res F ∧ K0E12GRes F)

/-- [PROVED] On the hole, `Q45ResWAll11 ⊆ Q45ResWAll12`. -/
theorem all12_q45_of_all11 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll11 F) (hF : HoleFull x F) :
    Q45ResWAll12 F := by
  obtain ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, hG, hJ, hJs⟩, hK⟩ := h
  exact ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, all12_rightG10_of hG hF, hJ, hJs⟩, hK⟩

end Minimality.T24.OSpec
