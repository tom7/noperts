module

public import Minimality.Type24OffOB1All15
public import Minimality.Type24OffOB1R25bbB57
public import Minimality.Type24OffOB1R25bbK23
public import Minimality.Type24OffOB1R25bbM
public import Minimality.Type24OffOB1R25bbArc
public import Minimality.Type24OffOB1BBM
public import Minimality.Type24OffOB1Off03R
public import Minimality.Type24OffOB1Off03S
public import Minimality.Type24OffOB1Off03Tie
public import Minimality.Type24OffOB1R25bbQ0

/-!
# Type 24 off-`OB1`: the R25bb views and the new Off03 rims wired into the residue (job ALL16-R25BB)

nopert229 notes/OFFOB1-STATE-1130.md.  `Q45ResWAll16` = `Q45ResWAll15` and
* `R25bbCut`: on the R25bb corner none of the proved view letter sets holds (B5 / B7 anchors, K23, M025 via L20, BBMLet,
  u8, B5 on its arc), from `¬ AnyFaceChord` on the hole;
* `Off03Cut2` on both sides: the Off03 variants `Off03Let'`, `''`, `Off03LetTie`, `'`, `''` fail;
* `R25bbQ0Cut`: the R25bb corner has `Q ≠ 0` (the `Q = 0` stratum is Rupert by ParBox, `r25bb_q0_box`, so
  `OpenSpecialAll16 ↔ OpenSpecialAll15` splits on it).
-/

@[expose] public section


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- **`R25bbCut`**: on the double right-angle double tie `R25bb` (six literals) the letter sets of the proved
R25bb views fail: B5 (`Q > 0`), B7 (`Q < 0`), K23 (`Q < 0`), `M025Let3` from `L20 < 0` (`Q > 0`), `BBMLet`, the
u8 view, and the B5 arc view. -/
def R25bbCut {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 → ⟪x 0 - x 4, x 3 - x 4⟫ = 0 →
  ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫ → ⟪x 2 - x 5, x 4 - x 0⟫ = 0 → ⟪x 0 - x 5, x 3 - x 5⟫ = 0 →
  (0 < ⟪x 3 - x 4, x 3 - x 5⟫ →
    ¬ (0 < ⟪x 1 - x 3, x 2 - x 0⟫ ∧ 0 < ⟪x 6 - x 3, x 2 - x 0⟫ ∧
      ⟪x 1, x 2 - x 0⟫ ≠ ⟪x 2, x 2 - x 0⟫ ∧ ⟪x 1, x 2 - x 0⟫ ≠ ⟪x 6, x 2 - x 0⟫ ∧
      ⟪x 2, x 2 - x 0⟫ ≠ ⟪x 6, x 2 - x 0⟫ ∧
      (¬(⟪x 1, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫ ∧ ⟪x 1, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫) ∨
        ∃ a c : ZMod 5, DepthSepAt (fun i => x (rimB5 i)) (x 2 - x 0) a c) ∧
      r25bbl_hoff F 0 1 2 3)) ∧
  (⟪x 3 - x 4, x 3 - x 5⟫ < 0 →
    ¬ (⟪x 2, r25bbl_w7 F⟫ < ⟪x 4, r25bbl_w7 F⟫ ∧
      (⟪x 2, r25bbl_w7 F⟫ < ⟪x 0, r25bbl_w7 F⟫ ∨ ⟪x 2, r25bbl_w7 F⟫ < ⟪x 6, r25bbl_w7 F⟫) ∧
      ⟪x 0, r25bbl_w7 F⟫ ≠ ⟪x 2, r25bbl_w7 F⟫ ∧ ⟪x 0, r25bbl_w7 F⟫ ≠ ⟪x 6, r25bbl_w7 F⟫ ∧
      ⟪x 2, r25bbl_w7 F⟫ ≠ ⟪x 6, r25bbl_w7 F⟫ ∧ r25bbl_hoff F 7 2 6 0)) ∧
  (⟪x 3 - x 4, x 3 - x 5⟫ < 0 →
    ¬ (⟪x 5 - x 4, x 5 - x 3⟫ < ⟪x 6 - x 4, x 2 - x 5⟫ ∧
      ⟪x 6 - x 4, x 2 - x 5⟫ - ⟪x 2 - x 5, x 2 - x 5⟫ ≠ ⟪x 5 - x 4, x 5 - x 3⟫ ∧
      0 ≤ ⟪F.N 1, x 2 - x 3⟫ ∧ r25bbl_hoff F 7 6 2 0)) ∧
  (0 < ⟪x 3 - x 4, x 3 - x 5⟫ → ¬ r25bbl_L20 F < 0) ∧
  ¬ BBMLet F ∧
  ¬ (R25bbLetAt_u8 F (r25bbl_u8 F) ∨ R25bbLetAt_u8 F (-r25bbl_u8 F)) ∧
  (∀ v1 v2 : ℝ³, R25bbOrdNe x v1 v2 →
    (∀ tau : ℝ, (∀ k, 0 < ⟪r25bbB5W F v1 v2 k, r25bbl_uB5 x tau⟫) →
      UniOrSep (fun i : ZMod 5 => x (rimB5 i)) (r25bbl_uB5 x tau)) →
    F.f 0 (x 3) < F.f 0 (x 5) → F.f 0 (x 3) < F.f 0 (x 6) → r25bbl_hoff F 0 1 2 3 →
    (∀ k, ⟪r25bbB5W F v1 v2 k, x 1 - x 0⟫ = 0 → 0 < ⟪r25bbB5W F v1 v2 k, x 2 - x 0⟫) →
    (∀ k l, 0 < ⟪r25bbB5W F v1 v2 k, x 1 - x 0⟫ → ⟪r25bbB5W F v1 v2 l, x 1 - x 0⟫ < 0 →
      -⟪r25bbB5W F v1 v2 k, x 2 - x 0⟫ / ⟪r25bbB5W F v1 v2 k, x 1 - x 0⟫ <
        -⟪r25bbB5W F v1 v2 l, x 2 - x 0⟫ / ⟪r25bbB5W F v1 v2 l, x 1 - x 0⟫) → False)

theorem r25bbCut_of_hole {F : S0xFac 9 s0x_S24 x} (hF : HoleFull x F) : R25bbCut F := by
  have hA : ¬ Gen.AnyFaceChord F := hF.1.2.2.1
  intro h4 h5 hra hb he hr5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hQ ⟨L31, L36, d12, d16, d26, hU, hoff⟩
    obtain ⟨ε, -, hnu, hL⟩ := r25bbl_B5_anchor F h4 h5 hra hb he hr5 hQ L31 L36 d12 d16 d26 hU hoff
    exact hA ⟨_, r25bbl_fcv_B5_at F _ hnu hL⟩
  · intro hQ ⟨L24, L20, d02, d06, d26, hoff⟩
    obtain ⟨ε, -, hnu, hL⟩ := r25bbl_B7_anchor F h4 h5 hra hb he hr5 hQ L24 L20 d02 d06 d26 hoff
    exact hA ⟨_, r25bbl_fcv_B7_at F _ hnu hL⟩
  · intro hQ ⟨hK, hinj, hN1, hoff⟩
    exact hA ⟨_, r25bbl_K23_fcv F h4 h5 hra hb he hr5 hQ hK hinj hN1 hoff⟩
  · intro hQ hL
    exact hA (m025_anyFaceChord3 F (r25bbl_M025Let3_of_L20 F h4 h5 hra hb he hr5 hQ hL))
  · exact fun hL => hA (bbm_anyFaceChord F hL)
  · exact fun hL => hA ⟨_, r25bbl_u8_fcv F hL⟩
  · intro v1 v2 hord hU hf5 hf6 hoff hconst hpair
    exact hA ⟨_, r25bbl_B5_arc_fcv F v1 v2 hord hU hf5 hf6 hoff hconst hpair⟩

/-- The chord-`03` slide letters of the later variants (`Off03Let''`, `Off03LetTie''`, `Off03LetTie`) fail on the
`J64` `5`-valley (same four premises as `Off03Cut`). -/
def Off03Cut2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 → ⟪x 0 - x 4, x 3 - x 4⟫ = 0 →
    ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫ →
    ¬ Off03Let' F ∧ ¬ Off03Let'' F ∧ ¬ Off03LetTie F ∧ ¬ Off03LetTie' F ∧ ¬ Off03LetTie'' F

theorem off03Cut2_of_hole {F : S0xFac 9 s0x_S24 x} (hF : HoleFull x F) :
    Off03Cut2 F ∧ Off03Cut2 (Sym.sym24 F) := by
  have hA : ¬ Gen.AnyFaceChord F := hF.1.2.2.1
  refine ⟨fun h4 h5 hra hv3 => ⟨fun hL => hA ⟨3, off03_faceChordView' F h4 h5 hra hv3 hL⟩,
    fun hL => hA ⟨3, off03_faceChordView'' F h4 h5 hra hv3 hL⟩,
    fun hL => hA ⟨3, off03_faceChordView_tie F h4 h5 hra hv3 hL⟩,
    fun hL => hA ⟨3, off03_faceChordView_tie' F h4 h5 hra hv3 hL⟩,
    fun hL => hA ⟨3, off03_faceChordView_tie'' F h4 h5 hra hv3 hL⟩⟩, ?_⟩
  intro h4 h5 hra hv3
  exact ⟨fun hL => hA ⟨_, faceChordView_sym F (off03_faceChordView' (Sym.sym24 F) h4 h5 hra hv3 hL)⟩,
    fun hL => hA ⟨_, faceChordView_sym F (off03_faceChordView'' (Sym.sym24 F) h4 h5 hra hv3 hL)⟩,
    fun hL => hA ⟨_, faceChordView_sym F (off03_faceChordView_tie (Sym.sym24 F) h4 h5 hra hv3 hL)⟩,
    fun hL => hA ⟨_, faceChordView_sym F (off03_faceChordView_tie' (Sym.sym24 F) h4 h5 hra hv3 hL)⟩,
    fun hL => hA ⟨_, faceChordView_sym F (off03_faceChordView_tie'' (Sym.sym24 F) h4 h5 hra hv3 hL)⟩⟩

/-- On the R25bb literals, `Q ≠ 0` (the `Q = 0` rectangle is Rupert, `r25bb_q0_box`). -/
def R25bbQ0Cut {x : Fin 7 → ℝ³} (_F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 → ⟪x 0 - x 4, x 3 - x 4⟫ = 0 →
  ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫ → ⟪x 2 - x 5, x 4 - x 0⟫ = 0 → ⟪x 0 - x 5, x 3 - x 5⟫ = 0 →
  ⟪x 3 - x 4, x 3 - x 5⟫ ≠ 0

def Q45ResWAll16 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWAll15 F ∧ R25bbCut F ∧ Off03Cut2 F ∧ Off03Cut2 (Sym.sym24 F) ∧ R25bbQ0Cut F

/-- Off the `Q = 0` rectangle stratum, All15 gives All16 on the hole. -/
theorem all16_q45_of_all15 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll15 F) (hF : HoleFull x F)
    (hq : R25bbQ0Cut F) : Q45ResWAll16 F :=
  ⟨h, r25bbCut_of_hole hF, (off03Cut2_of_hole hF).1, (off03Cut2_of_hole hF).2, hq⟩

theorem all16_q45_to_all15 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll16 F) : Q45ResWAll15 F := h.1

def OpenSpecialAll16 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWAll16 F → HoleFull x F → IsRupert (univ.image x)

theorem openSpecialAll16_iff_All15 : OpenSpecialAll16 ↔ OpenSpecialAll15 := by
  constructor
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    by_cases hq : R25bbQ0Cut F
    · exact h x F hO h4 h5 b1 b2 b3 b4 (all16_q45_of_all15 hr hF hq) hF
    · unfold R25bbQ0Cut at hq
      push_neg at hq
      obtain ⟨a, b, c, d, e, f, g⟩ := hq
      exact r25bb_q0_box F a b c d e f g
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    exact h x F hO h4 h5 b1 b2 b3 b4 (all16_q45_to_all15 hr) hF

theorem openSpecialAll16_iff_R2U : OpenSpecialAll16 ↔ OpenSpecialR2U :=
  openSpecialAll16_iff_All15.trans openSpecialAll15_iff_R2U

theorem openSpecialQU_of_All16 (h : OpenSpecialAll16) : OpenSpecialQU :=
  openSpecialQU_of_All15 (openSpecialAll16_iff_All15.1 h)

theorem open24Rupert_of_split_All16 (h1 : OpenOB1) (h2 : OpenSpecialAll16) : Open24Rupert :=
  open24Rupert_of_split_All15 h1 (openSpecialAll16_iff_All15.1 h2)

end Minimality.T24.OSpec
