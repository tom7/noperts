module

public import Minimality.Type24OffOB1All23
public import Minimality.Type24OffOB1SpineA1T

/-!
# Type 24 off-`OB1`: the A116 closer of the spine locus A1 `T` as a residue cut (job A1T-LEAN, Carbon A116 (2026-12-01))

nopert229 notes/RISK-OFFOB1-1201.md (A116 CHECK; grade LEAN).  `a1t_lexAny` (Type24OffOB1SpineA1T): off `OB1`, the
locus `A1TBase x s t` (`a5 = 1`, `a4 > 1`, `s <= 1`, `s + t > 1`, brackets `B1`, `B3`, `B4`) with the tie
`<x2 - x6, x5 - x0> = 0` is a lex cell (`LexAny`), so on the hole it is empty:

* `A1TCut x`: no `s t` with `¬ OB1 x`, `A1TBase x s t` and the tie (it holds on the hole, `a1tCut_of_hole`, via
  `¬ LexAny`); the mirror (`a4 = 1` with the `C1` tie, `W4_T`) is `A1TCut (x ∘ pi24)` (via `lexAny_sym`);
* `Q45ResWAll24 F := Q45ResWAll23 F ∧ A1TCut x ∧ A1TCut (x ∘ pi24)`; `OpenSpecialAll24 ↔ OpenSpecialAll23`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- **A116 cut**: off `OB1`, the locus `A1 T` (`A1TBase`) with the tie `<x2 - x6, x5 - x0> = 0` is empty. -/
def A1TCut (x : Fin 7 → ℝ³) : Prop :=
  ∀ s t : ℝ, ¬ H24K.SAT.OB1 x → A1TBase x s t → ⟪x 2 - x 6, x 5 - x 0⟫ = 0 → False

theorem a1tCut_of_lexAny {F : S0xFac 9 s0x_S24 x} (hA : ¬ Gen.LexAny F) : A1TCut x :=
  fun _ _ hO L tie => hA (a1t_lexAny F L hO tie)

/-- [PROVED] **On the hole, `A1TCut` holds on both sides.** -/
theorem a1tCut_of_hole {F : S0xFac 9 s0x_S24 x} (hF : HoleFull x F) : A1TCut x ∧ A1TCut (x ∘ pi24) :=
  ⟨a1tCut_of_lexAny hF.1.2.2.2.1, a1tCut_of_lexAny (F := sym24 F) fun h => hF.1.2.2.2.1 (lexAny_sym F h)⟩

/-- The residue with the A116 cut on both sides. -/
def Q45ResWAll24 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWAll23 F ∧ A1TCut x ∧ A1TCut (x ∘ pi24)

theorem all24_q45_of_all23 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll23 F) (hF : HoleFull x F) :
    Q45ResWAll24 F :=
  ⟨h, (a1tCut_of_hole hF).1, (a1tCut_of_hole hF).2⟩

theorem all24_q45_to_all23 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll24 F) : Q45ResWAll23 F := h.1

def OpenSpecialAll24 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWAll24 F → HoleFull x F → IsRupert (univ.image x)

theorem openSpecialAll24_iff_All23 : OpenSpecialAll24 ↔ OpenSpecialAll23 := by
  constructor
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    exact h x F hO h4 h5 b1 b2 b3 b4 (all24_q45_of_all23 hr hF) hF
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    exact h x F hO h4 h5 b1 b2 b3 b4 (all24_q45_to_all23 hr) hF

theorem openSpecialAll24_iff_R2U : OpenSpecialAll24 ↔ OpenSpecialR2U :=
  openSpecialAll24_iff_All23.trans openSpecialAll23_iff_R2U

theorem openSpecialQU_of_All24 (h : OpenSpecialAll24) : OpenSpecialQU :=
  openSpecialQU_of_All23 (openSpecialAll24_iff_All23.1 h)

theorem open24Rupert_of_split_All24 (h1 : OpenOB1) (h2 : OpenSpecialAll24) : Open24Rupert :=
  open24Rupert_of_split_All23 h1 (openSpecialAll24_iff_All23.1 h2)

end Minimality.T24.OSpec
