module

public import Minimality.Type24OffOB1All25
public import Minimality.Type24OffOB1SpineWall

/-!
# Type 24 off-`OB1`: the A118 wall closer as a residue cut (job WALL-LEAN, Carbon A118 (2026-12-01))

nopert229 notes/RISK-OFFOB1-1201.md (A118 CHECK; grade LEAN).  `a1w_lexAny` (Type24OffOB1SpineWall): off `OB1`, on the
wall `a5 = 1 < a4` (`A1WBase x s t`: decomposition, `s, t > 0`, `s + t > 1`, brackets `B1`, `B3`, `B4`) the view `W2` or
`W6` is a lex cell, with no tie hypothesis.  On the hole this is empty:

* `WallCut x`: no `s t` with `¬ OB1 x` and `A1WBase x s t` (`wallCut_of_hole`, both sides: the mirror wall
  `a4 = 1 < a5` is `WallCut (x ∘ pi24)`, `wallCut_mirror`);
* `resWallZ_false_of_cut`: every `a5 = 1` or `a4 = 1` disjunct of `ResWallZ` (the double wall excluded) is empty under the
  two cuts;
* `Q45ResWAll26 F := Q45ResWAll25 F ∧ WallCut x ∧ WallCut (x ∘ pi24)`; `OpenSpecialAll26 ↔ OpenSpecialAll25`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- **A118 cut**: off `OB1`, the wall `a5 = 1 < a4` (`A1WBase`) is empty. -/
def WallCut (x : Fin 7 → ℝ³) : Prop :=
  ∀ s t : ℝ, ¬ H24K.SAT.OB1 x → A1WBase x s t → False

theorem wallCut_of_lexAny {F : S0xFac 9 s0x_S24 x} (hA : ¬ Gen.LexAny F) : WallCut x :=
  fun _ _ hO L => hA (a1w_lexAny F L hO)

/-- [PROVED] **On the hole, `WallCut` holds on both sides.** -/
theorem wallCut_of_hole {F : S0xFac 9 s0x_S24 x} (hF : HoleFull x F) : WallCut x ∧ WallCut (x ∘ pi24) :=
  ⟨wallCut_of_lexAny hF.1.2.2.2.1, wallCut_of_lexAny (F := sym24 F) fun h => hF.1.2.2.2.1 (lexAny_sym F h)⟩

/-- The mirror wall `a4 = 1 < a5` is empty under `WallCut (x ∘ pi24)`. -/
theorem wallCut_mirror (hC : WallCut (x ∘ pi24)) {s t : ℝ} (hO : ¬ H24K.SAT.OB1 x) (L : A1WBaseM x s t) :
    False :=
  hC t s (fun h => hO ((ob1_comp_pi24 x).1 h)) L.toSym

/-- Under the two cuts, every `a5 = 1` or `a4 = 1` disjunct of `ResWallZ` (not the double wall) is empty. -/
theorem resWallZ_false_of_cut (hC : WallCut x) (hC' : WallCut (x ∘ pi24)) {s t : ℝ}
    {F : S0xFac 9 s0x_S24 x} (hO : ¬ H24K.SAT.OB1 x)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hnd : ¬ (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1))
    (hs0 : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (h : ResWallZ F s t) : False := by
  have hw : oblX0 x 5 = 1 ∨ oblX0 x 4 = 1 := by
    obtain ⟨hU, -, -⟩ := h
    rcases hU with ⟨-, -, hw, -⟩ | ⟨-, -, hw, -⟩ | ⟨-, hw | hw⟩ | ⟨hw, -⟩
    · exact Or.inl hw
    · exact Or.inr hw
    · exact Or.inr hw
    · exact Or.inl hw
    · exact Or.inr hw
  rcases hw with hw | hw
  · exact hC s t hO ⟨hdec, hs0, ht0, hst, hw, lt_of_le_of_ne h4 (fun e => hnd ⟨e.symm, hw⟩), b1, b3, b4⟩
  · exact wallCut_mirror hC' hO ⟨hdec, hs0, ht0, hst, hw, lt_of_le_of_ne h5 (fun e => hnd ⟨hw, e.symm⟩), b2, b3, b4⟩

/-- The residue with the A118 wall cut on both sides. -/
def Q45ResWAll26 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWAll25 F ∧ WallCut x ∧ WallCut (x ∘ pi24)

theorem all26_q45_of_all25 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll25 F) (hF : HoleFull x F) :
    Q45ResWAll26 F :=
  ⟨h, (wallCut_of_hole hF).1, (wallCut_of_hole hF).2⟩

theorem all26_q45_to_all25 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll26 F) : Q45ResWAll25 F := h.1

def OpenSpecialAll26 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWAll26 F → HoleFull x F → IsRupert (univ.image x)

theorem openSpecialAll26_iff_All25 : OpenSpecialAll26 ↔ OpenSpecialAll25 := by
  constructor
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    exact h x F hO h4 h5 b1 b2 b3 b4 (all26_q45_of_all25 hr hF) hF
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    exact h x F hO h4 h5 b1 b2 b3 b4 (all26_q45_to_all25 hr) hF

theorem openSpecialAll26_iff_R2U : OpenSpecialAll26 ↔ OpenSpecialR2U :=
  openSpecialAll26_iff_All25.trans openSpecialAll25_iff_R2U

theorem openSpecialQU_of_All26 (h : OpenSpecialAll26) : OpenSpecialQU :=
  openSpecialQU_of_All25 (openSpecialAll26_iff_All25.1 h)

theorem open24Rupert_of_split_All26 (h1 : OpenOB1) (h2 : OpenSpecialAll26) : Open24Rupert :=
  open24Rupert_of_split_All25 h1 (openSpecialAll26_iff_All25.1 h2)

end Minimality.T24.OSpec
