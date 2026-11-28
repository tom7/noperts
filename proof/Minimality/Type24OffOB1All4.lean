module

public import Minimality.Type24OffOB1All3

/-!
# Type 24 off-`OB1`: the `R25b` corner of `J64GL2` is forced onto the double right-angle tie (job OFFFIN)

nopert229 notes/RESMAP-OFFOB1.md section OFFFIN.

`Q45ResWAll4` (`Type24OffOB1All3.lean`) keeps, in `J64GL2`, the codimension-2 corner `R25b` of the slice `2 ~ 5` along
`u0 = x 0 - x 3`: `2 ~ 5` along `e5` as well (`β = 0`).  With `x 3 - x 0 = s e4 + t e5`, `s > 0`, the two ties give
`x 2 - x 5 ⊥ e4` too (`ofin_52_of_b`): the point is on the `52` tie.  The conjunct `J64Right` (inside `Q45ResWR31`,
`Type24OffOB1IJ64C.lean`) then forces the right angle `0 5 3` (`⟪x 0 - x 5, x 3 - x 5⟫ = 0`).  So in the conjunction
`R25b` is the double right-angle double tie `R25bb` (`64` and `52` ties, right angles at `4` and `5`): one more
equation, no view.  The same on the mirror side (`π24`, where `J64Right`'s first clause is the right angle `0 4 3`).

`J64GL3` is `J64GL2` with that narrowing; `Q45ResWAll5` is `Q45ResWAll4` with `J64RightG3` for `J64RightG2`, and the
inclusions both ways need no hole hypotheses (`q45ResWAll5_of_all4`, `q45ResWAll4_of_all5`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-! ## `R25b` lies on the `52` tie -/

/-- **`R25b` is on the `52` tie**: `2 ~ 5` along `u0 = x 0 - x 3` and along `e5`, with `x 3 - x 0 = s e4 + t e5`,
`s > 0`, give `x 2 - x 5 ⊥ e4`. -/
theorem ofin_52_of_b {y : Fin 7 → ℝ³} {s t : ℝ} (hs : 0 < s)
    (hdec : y 3 - y 0 = s • (y 4 - y 0) + t • (y 5 - y 0))
    (h25 : ⟪y 2, y 0 - y 3⟫ = ⟪y 5, y 0 - y 3⟫) (hb : ⟪y 2, y 5 - y 0⟫ = ⟪y 5, y 5 - y 0⟫) :
    ⟪y 2 - y 5, y 4 - y 0⟫ = 0 := by
  have h1 : ⟪y 2 - y 5, y 0 - y 3⟫ = 0 := by rw [inner_sub_left]; linarith
  have h2 : ⟪y 2 - y 5, y 5 - y 0⟫ = 0 := by rw [inner_sub_left]; linarith
  have e : y 0 - y 3 = -(s • (y 4 - y 0) + t • (y 5 - y 0)) := by rw [← hdec]; abel
  rw [e, inner_neg_right, inner_add_right, inner_smul_right, inner_smul_right, h2] at h1
  have h3 : s * ⟪y 2 - y 5, y 4 - y 0⟫ = 0 := by linarith
  exact (mul_eq_zero.mp h3).resolve_left hs.ne'

/-- `β = 0` as an inner product of `x 2 - x 5`. -/
theorem ofin_b0 {y : Fin 7 → ℝ³} (hb : ⟪y 2, y 5 - y 0⟫ = ⟪y 5, y 5 - y 0⟫) : ⟪y 2 - y 5, y 5 - y 0⟫ = 0 := by
  rw [inner_sub_left]; linarith

/-! ## `J64GL3`: the `R25b` corner with the right angle `0 5 3` -/

/-- **`J64GL2` with the `R25b` corner narrowed** (premises as `J64GL`): on `2 ~ 5` along `u0` either `R25bb`
(`β = 0`, `x 2 - x 5 ⊥ e4`, right angle `0 5 3`) or `R25z` (`2 ~ 6` along `u0`); the `w25` / `w24` disjuncts as in
`J64GL2`. -/
def J64GL3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 → ⟪x 0 - x 4, x 3 - x 4⟫ = 0 →
    1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 → (1 < oblX0 x 4 ∨ 1 < oblX0 x 5) →
    ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ → ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫ →
    (⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫ ∧
      ((⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫ ∧ ⟪x 2 - x 5, x 4 - x 0⟫ = 0 ∧ ⟪x 0 - x 5, x 3 - x 5⟫ = 0) ∨
        ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫)) ∨
    (⟪x 5, x 0 - x 3⟫ < ⟪x 2, x 0 - x 3⟫ ∧ ⟪x 6, x 0 - x 3⟫ ≤ ⟪x 2, x 0 - x 3⟫ ∧
      (⟪x 5 - x 4, w25 x⟫ = 0 ∨ (0 < ⟪x 5 - x 4, w25 x⟫ ∧ ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫) ∨
        (⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 ∧
          (0 ≤ ⟪F.N 7, w25 x⟫ ∨ (0 < ⟪x 5 - x 4, w25 x⟫ ∧ 0 ≤ ⟪F.N 8, w25 x⟫))))) ∨
    (⟪x 2, x 0 - x 3⟫ < ⟪x 5, x 0 - x 3⟫ ∧ ⟪x 2, x 0 - x 3⟫ < ⟪x 6, x 0 - x 3⟫ ∧ ⟪F.N 6, w24 x⟫ ≤ 0 ∧
      (⟪x 5 - x 4, w24 x⟫ = 0 ∨ (⟪F.N 6, w24 x⟫ = 0 ∧ 0 < ⟪x 5 - x 4, w24 x⟫)))

/-- [PROVED] **`J64GL2 ⊆ J64GL3` given the `52`-side right-angle clause of `J64Right`** and a decomposition
`x 3 - x 0 = s e4 + t e5` with `s > 0` (no lex-cell hypothesis: `R25b` is on the `52` tie, `ofin_52_of_b`). -/
theorem ofin_GL3_of {y : Fin 7 → ℝ³} {G : S0xFac 9 s0x_S24 y} {s t : ℝ} (hs : 0 < s)
    (hdec : y 3 - y 0 = s • (y 4 - y 0) + t • (y 5 - y 0))
    (hR : ⟪y 2 - y 5, y 5 - y 0⟫ = 0 → ⟪y 2 - y 5, y 4 - y 0⟫ = 0 → ⟪y 0 - y 5, y 3 - y 5⟫ = 0)
    (h : J64GL2 G) : J64GL3 G := by
  intro h4 h5 hra ha4 ha5 hw hv2 hv3
  rcases h h4 h5 hra ha4 ha5 hw hv2 hv3 with ⟨h25, hb | hz⟩ | h2 | h3
  · have e4 := ofin_52_of_b hs hdec h25 hb
    exact Or.inl ⟨h25, Or.inl ⟨hb, e4, hR (ofin_b0 hb) e4⟩⟩
  · exact Or.inl ⟨h25, Or.inr hz⟩
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

/-- [PROVED] `J64GL3 ⊆ J64GL2` (no hypotheses). -/
theorem ofin_GL2_of3 {y : Fin 7 → ℝ³} {G : S0xFac 9 s0x_S24 y} (h : J64GL3 G) : J64GL2 G := by
  intro h4 h5 hra ha4 ha5 hw hv2 hv3
  rcases h h4 h5 hra ha4 ha5 hw hv2 hv3 with ⟨h25, ⟨hb, -, -⟩ | hz⟩ | h2 | h3
  · exact Or.inl ⟨h25, Or.inl hb⟩
  · exact Or.inl ⟨h25, Or.inr hz⟩
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

/-- `J64GL3` on both sides (the `64` tie and, through `π24`, the `52` tie). -/
def J64RightG3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  J64GL3 F ∧ J64GL3 (Sym.sym24 F)

/-- [PROVED] **`J64RightG2 ⊆ J64RightG3` given `J64Right` and the decomposition** (`s, t > 0`; both clauses of
`J64Right`: the `52` clause for `F`, the `64` clause for `π24 F`). -/
theorem ofin_rightG3_of {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hR : J64Right F) (h : J64RightG2 F) :
    J64RightG3 F := by
  refine ⟨ofin_GL3_of hs hdec hR.2 h.1, ofin_GL3_of (s := t) (t := s) ht ?_ ?_ h.2⟩
  · simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
    rw [hdec]; abel
  · simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_2, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
    intro a b
    exact hR.1 a b

/-- [PROVED] `J64RightG3 ⊆ J64RightG2`. -/
theorem ofin_rightG2_of3 {F : S0xFac 9 s0x_S24 x} (h : J64RightG3 F) : J64RightG2 F :=
  ⟨ofin_GL2_of3 h.1, ofin_GL2_of3 h.2⟩

/-! ## The combined residue `Q45ResWAll5` -/

/-- [OPEN residue] **`Q45ResWAll4` with the `R25b` corner on the double right-angle tie** (`J64RightG3` for
`J64RightG2`; nopert229 notes/RESMAP-OFFOB1.md OFFFIN).  Sampled: the corner pieces `R25bb` (449 of 1500 exact
corner points) and `R25z` (28 of 851) are NON-EMPTY in the eval4 residue, every such point with a lex cell. -/
def Q45ResWAll5 (F : S0xFac 9 s0x_S24 x) : Prop :=
  NoWall45 x ∧ NoK0S3 F ∧ Q45ResWR33 F ∧ Q45ResWR34 F ∧ Q45ResWR24 F ∧
    (Q45ResWR31 F ∧ J64RightG3 F ∧ J64JL3 F ∧ J64JL3 (Sym.sym24 F)) ∧
    (Q45ResWR9 F ∧ K0S3TieRes F ∧ K0V61Res F ∧ K0E12GRes F)

/-- [PROVED] `Q45ResWAll4 ⊆ Q45ResWAll5` (no hypotheses: `J64Right` is inside `Q45ResWR31`, the decomposition
inside `Q45ResWR33`). -/
theorem q45ResWAll5_of_all4 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll4 F) : Q45ResWAll5 F := by
  obtain ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, hG, hJ, hJs⟩, hK⟩ := h
  obtain ⟨s, t, hs, ht, -, hd, -⟩ := hR33.2
  exact ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, ofin_rightG3_of hs ht hd hR31.1.1.2 hG, hJ, hJs⟩, hK⟩

/-- [PROVED] `Q45ResWAll5 ⊆ Q45ResWAll4` (no hypotheses). -/
theorem q45ResWAll4_of_all5 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll5 F) : Q45ResWAll4 F := by
  obtain ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, hG, hJ, hJs⟩, hK⟩ := h
  exact ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, ofin_rightG2_of3 hG, hJ, hJs⟩, hK⟩

/-- [PROVED] `Q45ResWAll4 ↔ Q45ResWAll5`. -/
theorem q45ResWAll4_iff_all5 {F : S0xFac 9 s0x_S24 x} : Q45ResWAll4 F ↔ Q45ResWAll5 F :=
  ⟨q45ResWAll5_of_all4, q45ResWAll4_of_all5⟩

/-- [PROVED] Under the frame signs, `¬ OB1 x` and `HoleFull x F`, every `Q45ResWR2U` point lies in `Q45ResWAll5`. -/
theorem q45ResWAll5_of_R2U {F : S0xFac 9 s0x_S24 x} (hO : ¬ H24K.SAT.OB1 x)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hr : Q45ResWR2U F) (hF : HoleFull x F) : Q45ResWAll5 F :=
  q45ResWAll5_of_all4 (q45ResWAll4_of_R2U hO h4 h5 b1 b2 b3 b4 hr hF)

/-- [OPEN] **The combined off-`OB1` Prop at `Q45ResWAll5`** (equivalent: `openSpecialAll5_iff_All4`). -/
def OpenSpecialAll5 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWAll5 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialAll5 ↔ OpenSpecialAll4`. -/
theorem openSpecialAll5_iff_All4 : OpenSpecialAll5 ↔ OpenSpecialAll4 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWAll5_of_all4 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWAll4_of_all5 hr) hF⟩

/-- [PROVED] `OpenSpecialAll5 ↔ OpenSpecialR2U`. -/
theorem openSpecialAll5_iff_R2U : OpenSpecialAll5 ↔ OpenSpecialR2U :=
  openSpecialAll5_iff_All4.trans openSpecialAll4_iff_R2U

/-- [PROVED] `OpenSpecialAll5 → OpenSpecialQU`. -/
theorem openSpecialQU_of_All5 (h : OpenSpecialAll5) : OpenSpecialQU :=
  openSpecialQU_of_All4 (openSpecialAll5_iff_All4.1 h)

/-- [PROVED] Generic + combined special (`OpenSpecialAll5`) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_All5 (h1 : OpenOB1) (h2 : OpenSpecialAll5) : Open24Rupert :=
  open24Rupert_of_split_All4 h1 (openSpecialAll5_iff_All4.1 h2)

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialAll5`. -/
theorem open24Rupert_of_cellCoverEmpty28_All5 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialAll5) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_All4 hN (OSpec.openSpecialAll5_iff_All4.1 hS)

/-- [PROVED] `OB1HoleCore` + `OSpec.OpenSpecialAll5` assemble to `Open24Rupert`. -/
theorem open24Rupert_of_ob1HoleCore_All5 (h1 : OB1HoleCore) (h2 : OSpec.OpenSpecialAll5) : Open24Rupert :=
  open24Rupert_of_ob1HoleCore_All4 h1 (OSpec.openSpecialAll5_iff_All4.1 h2)

/-- [PROVED] `OB1OpenEmpty` + `OSpec.OpenSpecialAll5` assemble to `Open24Rupert`. -/
theorem open24Rupert_of_ob1OpenEmpty_All5 (h1 : OB1OpenEmpty) (h2 : OSpec.OpenSpecialAll5) : Open24Rupert :=
  open24Rupert_of_ob1OpenEmpty_All4 h1 (OSpec.openSpecialAll5_iff_All4.1 h2)

end Minimality.T24.Cell
