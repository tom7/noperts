module

public import Minimality.Type24OffOB1All2

/-!
# Type 24 off-`OB1`: the `J64GL` tie slices along `u0` (job J64GL)

nopert229 notes/RESMAP-OFFOB1.md section J64GL.

The whole sampled residue of `Q45ResWAll3` (`Type24OffOB1All2.lean`; 40 OSADV5 points) lies on the first two
disjuncts of `J64GL` (`Type24OffOB1IJ64G.lean`): the ties `2 ~ 5` along `u0 = x 0 - x 3` (JGL25) and `2 < 5`,
`2 ~ 6` along `u0` (JGL26).  On the `64` tie with the right angle `0 4 3` the vector `x 6 - x 4` is normal to the
quadrilateral `0345`, so every level in the plane of `0345` keeps `4 ~ 6` and leaves `0345` edge-on; a third level
`∓N3` then puts `0345` down (`6` above `4`) or up (`6` below `4`).  Edge views with membership letters:
* **`JGLC`** (JGL26): `(u0, x 0 - x 4, -N3)`, rim `0 5 2 6 4`: `6 < 2` along the edge `x 0 - x 4` is
  `p = ⟪x 2 - x 4, x 0 - x 4⟫ > 0` (`j64g_p`, cube corner).  The slice is closed with no exception.
* **`JGLA`** (JGL25, `6 < 2` along `u0`): `(u0, x 0 - x 5, -N3)`, rim `0 5 2 6 4`: `2 < 5` along the edge `x 0 - x 5`
  is `β = ⟪x 2 - x 5, e5⟫ > 0`.
* **`JGLB`** (JGL25, `2 < 6` along `u0`): `(u0, x 5 - x 0, N3)`, rim `3 4 6 2 5`, the same letter `β > 0`.
What JGL25 leaves is codimension 2: `β = 0` (`x 2 - x 5` normal to `0345`) or `2 ~ 6` along `u0` as well (`J64GL2`).
`Q45ResWAll4` is `Q45ResWAll3` with `J64RightG` replaced by `J64RightG2`; `openSpecialAll4_iff_All3`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section JGL
open Minimality.LexCell Minimality.GenRev Minimality.T24.ViewGen

/-- `4 ~ 6` along `u0` on the `64` tie. -/
theorem jgl_46u (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) :
    ⟪x 4, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫ :=
  j64g_46 (j64g_63 F h4 h5)

/-- `6 < 2` along the edge `x 0 - x 4` (`j64g_p` and `4 ~ 6` along it). -/
theorem jgl_62 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) : ⟪x 6, x 0 - x 4⟫ < ⟪x 2, x 0 - x 4⟫ := by
  have p := j64g_p F h4 hra
  have h40 : ⟪x 6 - x 4, x 0 - x 4⟫ = 0 := by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_right, h4, neg_zero]
  have e := j64g_46 h40
  rw [inner_sub_left] at p; linarith

set_option maxHeartbeats 1000000 in
/-- **`JGLC`: `2 < 5` and `2 ~ 6` along `u0`**: the edge view `(x 0 - x 3, x 0 - x 4, -N3)` is a lex cell (rim
`0 5 2 6 4`; `2 ~ 6` broken by `p > 0` at level 2, `4 ~ 6` by `-N3` at level 3). -/
theorem lexAny_of_jglC (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (ha4 : 1 ≤ oblX0 x 4)
    (ha5 : 1 ≤ oblX0 x 5) (hw : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5) (hv3 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (h25 : ⟪x 2, x 0 - x 3⟫ < ⟪x 5, x 0 - x 3⟫) : Gen.LexAny F := by
  have h40 : ⟪x 6 - x 4, x 0 - x 4⟫ = 0 := by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_right, h4, neg_zero]
  exact lexAny_of_view F ![.pair 0 3, .pair 0 4, .nrm 3 false] 0 rimG1J UG1J DnG1J
    [(5, 0, .pos)] (j64g_f5 F ha4 ha5 hw)
    [[(4, 6, 0, .zero)], [(4, 6, 1, .zero)], [(6, 2, 0, .zero)], [(6, 2, 1, .neg)], [(2, 5, 0, .neg)],
      [(5, 0, 0, .neg)]]
    ⟨jgl_46u F h4 h5, j64g_46 h40, h26.symm, jgl_62 F h4 hra, h25, (j64g_350 F hv3).2⟩ [] trivial [] trivial
    (by decide)

set_option maxHeartbeats 1000000 in
/-- **`JGLA`: `2 ~ 5` along `u0`, `6 < 2` along `u0`, `5` strictly below `2` along `e5`**: the edge view
`(x 0 - x 3, x 0 - x 5, -N3)` is a lex cell (rim `0 5 2 6 4`). -/
theorem lexAny_of_jglA (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (ha4 : 1 ≤ oblX0 x 4) (ha5 : 1 ≤ oblX0 x 5)
    (hw : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5) (hv3 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫)
    (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫) (hb : ⟪x 5, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫)
    (h62 : ⟪x 6, x 0 - x 3⟫ < ⟪x 2, x 0 - x 3⟫) : Gen.LexAny F := by
  have h50 : ⟪x 6 - x 4, x 0 - x 5⟫ = 0 := by
    rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_right, h5, neg_zero]
  have hb' : ⟪x 2, x 0 - x 5⟫ < ⟪x 5, x 0 - x 5⟫ := by
    rw [inner_sub_right, inner_sub_right] at hb ⊢; linarith
  exact lexAny_of_view F ![.pair 0 3, .pair 0 5, .nrm 3 false] 0 rimG1J UG1J DnG1J
    [(5, 0, .pos)] (j64g_f5 F ha4 ha5 hw)
    [[(4, 6, 0, .zero)], [(4, 6, 1, .zero)], [(6, 2, 0, .neg)], [(2, 5, 0, .zero)], [(2, 5, 1, .neg)],
      [(5, 0, 0, .neg)]]
    ⟨jgl_46u F h4 h5, j64g_46 h50, h62, h25, hb', (j64g_350 F hv3).2⟩ [] trivial [] trivial (by decide)

set_option maxHeartbeats 1000000 in
/-- **`JGLB`: `2 ~ 5` along `u0`, `2 < 6` along `u0`, `5` strictly below `2` along `e5`**: the edge view
`(x 0 - x 3, x 5 - x 0, N3)` is a lex cell (rim `3 4 6 2 5`). -/
theorem lexAny_of_jglB (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (ha4 : 1 ≤ oblX0 x 4) (ha5 : 1 ≤ oblX0 x 5)
    (hw : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5) (hv3 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫)
    (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫) (hb : ⟪x 5, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ < ⟪x 6, x 0 - x 3⟫) : Gen.LexAny F := by
  exact lexAny_of_view F ![.pair 0 3, .pair 5 0, .nrm 3 true] 0 rimG2J UG2J DnG2J
    [(5, 0, .pos)] (j64g_f5 F ha4 ha5 hw)
    [[(4, 6, 0, .zero)], [(4, 6, 1, .zero)], [(3, 5, 0, .neg)], [(5, 2, 0, .zero)], [(5, 2, 1, .neg)],
      [(2, 6, 0, .neg)]]
    ⟨jgl_46u F h4 h5, j64g_46 h5, (j64g_350 F hv3).1, h25.symm, hb, h26⟩ [] trivial [] trivial (by decide)

/-- **What the `u0` edge views leave of `J64GL`** (premises as `J64GL`): the codimension-2 corner of the slice
`2 ~ 5` along `u0` (`2 ~ 5` along `e5` too, or `2 ~ 6` along `u0` too), or the `w25` / `w24` disjuncts of `J64GL`
unchanged.  The slice `2 < 5`, `2 ~ 6` along `u0` is gone. -/
def J64GL2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 → ⟪x 0 - x 4, x 3 - x 4⟫ = 0 →
    1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 → (1 < oblX0 x 4 ∨ 1 < oblX0 x 5) →
    ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ → ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫ →
    (⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫ ∧
      (⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫ ∨ ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫)) ∨
    (⟪x 5, x 0 - x 3⟫ < ⟪x 2, x 0 - x 3⟫ ∧ ⟪x 6, x 0 - x 3⟫ ≤ ⟪x 2, x 0 - x 3⟫ ∧
      (⟪x 5 - x 4, w25 x⟫ = 0 ∨ (0 < ⟪x 5 - x 4, w25 x⟫ ∧ ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫) ∨
        (⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 ∧
          (0 ≤ ⟪F.N 7, w25 x⟫ ∨ (0 < ⟪x 5 - x 4, w25 x⟫ ∧ 0 ≤ ⟪F.N 8, w25 x⟫))))) ∨
    (⟪x 2, x 0 - x 3⟫ < ⟪x 5, x 0 - x 3⟫ ∧ ⟪x 2, x 0 - x 3⟫ < ⟪x 6, x 0 - x 3⟫ ∧ ⟪F.N 6, w24 x⟫ ≤ 0 ∧
      (⟪x 5 - x 4, w24 x⟫ = 0 ∨ (⟪F.N 6, w24 x⟫ = 0 ∧ 0 < ⟪x 5 - x 4, w24 x⟫)))

/-- **Without a lex cell, `J64GL ⊆ J64GL2`** (`JGLA`, `JGLB`, `JGLC`). -/
theorem jgl_GL2_of {F : S0xFac 9 s0x_S24 x} (hL : ¬ Gen.LexAny F) (h : J64GL F) : J64GL2 F := by
  intro h4 h5 hra ha4 ha5 hw hv2 hv3
  rcases h h4 h5 hra ha4 ha5 hw hv2 hv3 with h1 | ⟨h25, h26⟩ | h3 | h4'
  · rcases hv2.lt_or_eq with b | b
    · rcases lt_trichotomy ⟪x 6, x 0 - x 3⟫ ⟪x 2, x 0 - x 3⟫ with c | c | c
      · exact absurd (lexAny_of_jglA F h4 h5 ha4 ha5 hw hv3 h1 b c) hL
      · exact Or.inl ⟨h1, Or.inr c.symm⟩
      · exact absurd (lexAny_of_jglB F h4 h5 ha4 ha5 hw hv3 h1 b c) hL
    · exact Or.inl ⟨h1, Or.inl b.symm⟩
  · exact absurd (lexAny_of_jglC F h4 h5 hra ha4 ha5 hw hv3 h26 h25) hL
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr h4')

/-- `J64GL2 ⊆ J64GL` (no hypotheses). -/
theorem jgl_GL_of2 {F : S0xFac 9 s0x_S24 x} (h : J64GL2 F) : J64GL F := by
  intro h4 h5 hra ha4 ha5 hw hv2 hv3
  rcases h h4 h5 hra ha4 ha5 hw hv2 hv3 with ⟨h1, -⟩ | h3 | h4'
  · exact Or.inl h1
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr h4'))

/-- `J64GL2` on both sides (the `64` tie and, through `π24`, the `52` tie). -/
def J64RightG2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  J64GL2 F ∧ J64GL2 (Sym.sym24 F)

/-- **Without a lex cell, `J64RightG ⊆ J64RightG2`**. -/
theorem jgl_rightG2_of {F : S0xFac 9 s0x_S24 x} (hL : ¬ Gen.LexAny F) (h : J64RightG F) : J64RightG2 F :=
  ⟨jgl_GL2_of hL h.1, jgl_GL2_of (fun h' => hL (Sym.lexAny_sym F h')) h.2⟩

/-- `J64RightG2 ⊆ J64RightG`. -/
theorem jgl_rightG_of2 {F : S0xFac 9 s0x_S24 x} (h : J64RightG2 F) : J64RightG F :=
  ⟨jgl_GL_of2 h.1, jgl_GL_of2 h.2⟩

end JGL

/-! ## The combined residue `Q45ResWAll4` -/

/-- [OPEN residue] **`Q45ResWAll3` with the `J64GL` tie slices along `u0` removed** (`J64RightG2` for `J64RightG`;
nopert229 notes/RESMAP-OFFOB1.md J64GL).  The 40 OSADV5 residue points of `Q45ResWAll3` all fail `J64RightG2`. -/
def Q45ResWAll4 (F : S0xFac 9 s0x_S24 x) : Prop :=
  NoWall45 x ∧ NoK0S3 F ∧ Q45ResWR33 F ∧ Q45ResWR34 F ∧ Q45ResWR24 F ∧
    (Q45ResWR31 F ∧ J64RightG2 F ∧ J64JL3 F ∧ J64JL3 (Sym.sym24 F)) ∧
    (Q45ResWR9 F ∧ K0S3TieRes F ∧ K0V61Res F ∧ K0E12GRes F)

/-- [PROVED] On the hole, `Q45ResWAll3 ⊆ Q45ResWAll4`. -/
theorem q45ResWAll4_of_all3 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll3 F) (hF : HoleFull x F) :
    Q45ResWAll4 F := by
  obtain ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, hG, hJ, hJs⟩, hK⟩ := h
  exact ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, jgl_rightG2_of hF.1.2.2.2.1 hG, hJ, hJs⟩, hK⟩

/-- [PROVED] `Q45ResWAll4 ⊆ Q45ResWAll3` (no hypotheses). -/
theorem q45ResWAll3_of_all4 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll4 F) : Q45ResWAll3 F := by
  obtain ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, hG, hJ, hJs⟩, hK⟩ := h
  exact ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, jgl_rightG_of2 hG, hJ, hJs⟩, hK⟩

/-- [PROVED] Under the frame signs, `¬ OB1 x` and `HoleFull x F`, every `Q45ResWR2U` point lies in `Q45ResWAll4`. -/
theorem q45ResWAll4_of_R2U {F : S0xFac 9 s0x_S24 x} (hO : ¬ H24K.SAT.OB1 x)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hr : Q45ResWR2U F) (hF : HoleFull x F) : Q45ResWAll4 F :=
  q45ResWAll4_of_all3 (q45ResWAll3_of_R2U hO h4 h5 b1 b2 b3 b4 hr hF) hF

/-- [OPEN] **The combined off-`OB1` Prop at `Q45ResWAll4`** (equivalent: `openSpecialAll4_iff_All3`). -/
def OpenSpecialAll4 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWAll4 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialAll4 ↔ OpenSpecialAll3`. -/
theorem openSpecialAll4_iff_All3 : OpenSpecialAll4 ↔ OpenSpecialAll3 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWAll4_of_all3 hr hF) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWAll3_of_all4 hr) hF⟩

/-- [PROVED] `OpenSpecialAll4 ↔ OpenSpecialR2U`. -/
theorem openSpecialAll4_iff_R2U : OpenSpecialAll4 ↔ OpenSpecialR2U :=
  openSpecialAll4_iff_All3.trans openSpecialAll3_iff_R2U

/-- [PROVED] `OpenSpecialAll4 → OpenSpecialQU`. -/
theorem openSpecialQU_of_All4 (h : OpenSpecialAll4) : OpenSpecialQU :=
  openSpecialQU_of_All3 (openSpecialAll4_iff_All3.1 h)

/-- [PROVED] Generic + combined special (`OpenSpecialAll4`) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_All4 (h1 : OpenOB1) (h2 : OpenSpecialAll4) : Open24Rupert :=
  open24Rupert_of_split_All3 h1 (openSpecialAll4_iff_All3.1 h2)

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialAll4`. -/
theorem open24Rupert_of_cellCoverEmpty28_All4 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialAll4) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_All3 hN (OSpec.openSpecialAll4_iff_All3.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialAll4`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_All4 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialAll4) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_All3 hN (OSpec.openSpecialAll4_iff_All3.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialAll4`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_All4 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialAll4) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_All3 hN (OSpec.openSpecialAll4_iff_All3.1 hS)

/-- [PROVED] `OB1HoleCore` + `OSpec.OpenSpecialAll4` assemble to `Open24Rupert`. -/
theorem open24Rupert_of_ob1HoleCore_All4 (h1 : OB1HoleCore) (h2 : OSpec.OpenSpecialAll4) : Open24Rupert :=
  open24Rupert_of_ob1HoleCore_All3 h1 (OSpec.openSpecialAll4_iff_All3.1 h2)

/-- [PROVED] `OB1ResidueEmpty` + `OSpec.OpenSpecialAll4` assemble to `Open24Rupert`. -/
theorem open24Rupert_of_ob1ResidueEmpty_All4 (h1 : OB1ResidueEmpty) (h2 : OSpec.OpenSpecialAll4) : Open24Rupert :=
  open24Rupert_of_ob1ResidueEmpty_All3 h1 (OSpec.openSpecialAll4_iff_All3.1 h2)

/-- [PROVED] `OB1Close` + `OSpec.OpenSpecialAll4` assemble to `Open24Rupert`. -/
theorem open24Rupert_of_ob1Close_All4 (h1 : OB1Close) (h2 : OSpec.OpenSpecialAll4) : Open24Rupert :=
  open24Rupert_of_ob1Close_All3 h1 (OSpec.openSpecialAll4_iff_All3.1 h2)

/-- [PROVED] `OB1OpenEmpty` + `OSpec.OpenSpecialAll4` assemble to `Open24Rupert`. -/
theorem open24Rupert_of_ob1OpenEmpty_All4 (h1 : OB1OpenEmpty) (h2 : OSpec.OpenSpecialAll4) : Open24Rupert :=
  open24Rupert_of_ob1OpenEmpty_All3 h1 (OSpec.openSpecialAll4_iff_All3.1 h2)

end Minimality.T24.Cell
