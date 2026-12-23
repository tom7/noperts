module

public import Minimality.Type24OffOB1All22
public import Minimality.Type24OffOB1B1TA115

/-!
# Type 24 off-`OB1`: the A115 face-chord view `1F` as a residue cut (job B1TX2-A115, Carbon A115 (2026-12-01))

nopert229 notes/B1TX2-SPEC.md section 16 (grade LEAN).  `b1tx2a115_faceChordView_1F` (Type24OffOB1B1TA115) needs only
facet signs, `h1 : <N1, (x6 - x0) x (x2 - x0)> /= 0` and `f7 x1 <= f7 x0`, so on the hole one of the two fails:

* `A115Cut F`: `<N1, (x6 - x0) x (x2 - x0)> = 0 ∨ f7 x0 < f7 x1`; holds on the hole, on both sides
  (`a115Cut_of_hole`, via `¬ AnyFaceChord`);;
* `Q45ResWAll23 F := Q45ResWAll22 F ∧ A115Cut F ∧ A115Cut (sym24 F)`; `OpenSpecialAll23 ↔ OpenSpecialAll22`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- **A115 cut**: the view `1F` is unavailable, i.e. `h1` fails or `f7 x0 < f7 x1`. Vacuous on `CbarIn` by `f7_x0_lt_x1_of_cbarIn` (Carbon A119). -/
def A115Cut {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 1, cross (x 6 - x 0) (x 2 - x 0)⟫ = 0 ∨ F.f 7 (x 0) < F.f 7 (x 1)

private theorem a115Cut_of_anyFaceChord {F : S0xFac 9 s0x_S24 x} (hA : ¬ Gen.AnyFaceChord F) : A115Cut F := by
  by_contra h
  rw [A115Cut, not_or, not_lt] at h
  exact hA ⟨1, b1tx2a115_faceChordView_1F F h.1 h.2⟩

/-- [PROVED] **On the hole, `A115Cut` holds on both sides.** -/
private theorem a115Cut_of_hole {F : S0xFac 9 s0x_S24 x} (hF : HoleFull x F) : A115Cut F ∧ A115Cut (sym24 F) := by
  have hA : ¬ Gen.AnyFaceChord F := hF.1.2.2.1
  refine ⟨a115Cut_of_anyFaceChord hA, a115Cut_of_anyFaceChord fun h => hA ?_⟩
  exact anyFaceChord_of_sym F h

/-- The residue with the A115 cut on both sides. -/
def Q45ResWAll23 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWAll22 F ∧ A115Cut F ∧ A115Cut (sym24 F)

theorem all23_q45_of_all22 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll22 F) (hF : HoleFull x F) :
    Q45ResWAll23 F :=
  ⟨h, (a115Cut_of_hole hF).1, (a115Cut_of_hole hF).2⟩

theorem all23_q45_to_all22 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll23 F) : Q45ResWAll22 F := h.1

end Minimality.T24.OSpec
