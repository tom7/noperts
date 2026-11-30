module

public import Minimality.Type24OffOB1SpineA5v
public import Minimality.Type24OffOB1GLc
public import Minimality.Type24OffOB1T26R
public import Minimality.Type24OffOB1All13

/-!
# Type 24 off-`OB1`: the J0 branches, `GLc` and `T26R` wired into the residue (job ALL14)

nopert229 notes/OFFOB1-STATE-1130.md.  `Q45ResWAll14` is `Q45ResWAll13` with
* `J64JL3` replaced by `J64JL4` (its third alternative, the `2 ~ 6` tie along `e5`, removed by `t26r_false`);
* `GLcCut` on both sides (the `GLc` disjunct of `J64GL` is empty given `J64RL`: `glc_false`);
* `J0RACut`: every J0 piece (`ResJ0aF` .. `ResJ0dF`) at a decomposition `(s, t)` lies on the right-angle antecedents
  `J64RA64w ∨ J64RA52` of `J64IL` (`s2adj_J0`, `s2adj_J0bd`).
On the hole all cuts hold, so `OpenSpecialAll14 ↔ OpenSpecialAll13`.
-/

@[expose] public section


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- `J64JL3` without its third alternative (`T26R`: `t26r_false`). -/
def J64JL4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 → ⟪x 0 - x 4, x 3 - x 4⟫ = 0 →
    1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
    oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
    0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
    (1 < oblX0 x 4 ∨ 1 < oblX0 x 5) ∧
      ((⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) ∨
       (¬ (⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) ∧
         ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 ∧
         (⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∨ ⟪F.N 7, x 5 - x 0⟫ = 0 ∨
           (⟪x 2, x 5 - x 0⟫ = ⟪x 3, x 5 - x 0⟫ ∧ ⟪x 0, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧
             ⟪x 3, x 5 - x 0⟫ ≤ ⟪x 5, x 5 - x 0⟫))))

/-- [PROVED] `J64JL3 ⊆ J64JL4` (no hole hypothesis). -/
theorem jl4_of_jl3 {F : S0xFac 9 s0x_S24 x} (h : J64JL3 F) : J64JL4 F := by
  intro h4 h5 hra a4 a5 b1 b2
  obtain ⟨hoff, hA | hB | ⟨hn, hc, h62, -, hT⟩⟩ := h h4 h5 hra a4 a5 b1 b2
  · exact ⟨hoff, Or.inl hA⟩
  · exact ⟨hoff, Or.inr hB⟩
  · exact (t26r_false F h4 h5 hra h62 hT).elim

/-- [PROVED] `J64JL4 ⊆ J64JL3`. -/
theorem jl3_of_jl4 {F : S0xFac 9 s0x_S24 x} (h : J64JL4 F) : J64JL3 F := by
  intro h4 h5 hra a4 a5 b1 b2
  obtain ⟨hoff, hA | hB⟩ := h h4 h5 hra a4 a5 b1 b2
  · exact ⟨hoff, Or.inl hA⟩
  · exact ⟨hoff, Or.inr (Or.inl hB)⟩

/-- The `GLc` disjunct of `J64GL` fails (given `J64RL`, `glc_false`). -/
def GLcCut {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 → ⟪x 0 - x 4, x 3 - x 4⟫ = 0 →
    (1 < oblX0 x 4 ∨ 1 < oblX0 x 5) →
    ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ → ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫ →
    ⟪x 5, x 0 - x 3⟫ < ⟪x 2, x 0 - x 3⟫ → ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 →
    ¬ (0 ≤ ⟪F.N 7, w25 x⟫ ∨ (0 < ⟪x 5 - x 4, w25 x⟫ ∧ 0 ≤ ⟪F.N 8, w25 x⟫))

theorem glcCut_of_RL {F : S0xFac 9 s0x_S24 x} (hR : J64RL F) : GLcCut F :=
  fun h4 h5 hra hw hv2 hv3 h25 hc hG => glc_false F h4 h5 hra hw hv2 hv3 h25 hc hG hR

/-- The J0 residue pieces lie on a right-angle tie (`s2adj_J0`, `s2adj_J0bd`), in the region. -/
def J0RACut {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∀ s t : ℝ, 0 < s → 0 < t → 1 < s + t → x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) →
    1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
    oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
    0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
    0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
    0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
    (ResJ0aF F s ∨ ResJ0bF F s ∨ ResJ0cF F t ∨ ResJ0dF F t) → J64RA64w x ∨ J64RA52 x

theorem j0RACut_of_hole {F : S0xFac 9 s0x_S24 x} (hF : HoleFull x F) : J0RACut F := by
  intro s t hs ht hst hd a4 a5 b1 b2 b3 b4 h
  have hL : ¬ Gen.LexAny F := hF.1.2.2.2.1
  have hω : 0 < omega3 x := hF.1.1.1
  rcases h with h | h | h | h
  · rcases s2adj_J0 (Or.inl ⟨h, ht⟩) hd hst a4 a5 hω b1 b2 b3 b4 with h | h | h
    exacts [(hL h).elim, Or.inl h, Or.inr h]
  · rcases s2adj_J0bd (Or.inl ⟨h, ht⟩) hd a4 a5 hω b1 b2 b3 b4 with h | h | h
    exacts [(hL h).elim, Or.inl h, Or.inr h]
  · rcases s2adj_J0 (Or.inr ⟨h, hs⟩) hd hst a4 a5 hω b1 b2 b3 b4 with h | h | h
    exacts [(hL h).elim, Or.inl h, Or.inr h]
  · rcases s2adj_J0bd (Or.inr ⟨h, hs⟩) hd a4 a5 hω b1 b2 b3 b4 with h | h | h
    exacts [(hL h).elim, Or.inl h, Or.inr h]

/-- [OPEN residue] `Q45ResWAll13` with `J64JL3` replaced by `J64JL4` (T26R), the `GLc` disjunct of `J64GL` cut
on both sides, and the J0 pieces tied to the right-angle ties. -/
def Q45ResWAll14 (F : S0xFac 9 s0x_S24 x) : Prop :=
  (NoWall45 x ∧ NoK0S3 F ∧ Q45ResWR33 F ∧ Q45ResWR34 F ∧ Q45ResWR24 F ∧
    (Q45ResWR31 F ∧ J64RightG10 F ∧ J64JL4 F ∧ J64JL4 (Sym.sym24 F)) ∧
    (Q45ResWR9 F ∧ K0S3TieRes F ∧ K0V61Res F ∧ K0E12GRes F)) ∧
  Off03Cut F ∧ Off03Cut (Sym.sym24 F) ∧ GLcCut F ∧ GLcCut (Sym.sym24 F) ∧ J0RACut F

/-- [PROVED] On the hole, `Q45ResWAll13 ⊆ Q45ResWAll14`. -/
theorem all14_q45_of_all13 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll13 F) (hF : HoleFull x F) :
    Q45ResWAll14 F := by
  obtain ⟨⟨hw, hk, hR33, hR34, hR24, ⟨hR31, hG, hJ, hJs⟩, hK⟩, o1, o2⟩ := h
  have hRL : J64RightL F := hR31.1.2
  exact ⟨⟨hw, hk, hR33, hR34, hR24, ⟨hR31, hG, jl4_of_jl3 hJ, jl4_of_jl3 hJs⟩, hK⟩, o1, o2,
    glcCut_of_RL hRL.1, glcCut_of_RL hRL.2, j0RACut_of_hole hF⟩

/-- [PROVED] `Q45ResWAll14 ⊆ Q45ResWAll13` (no hypotheses). -/
theorem all14_q45_to_all13 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll14 F) : Q45ResWAll13 F := by
  obtain ⟨⟨hw, hk, hR33, hR34, hR24, ⟨hR31, hG, hJ, hJs⟩, hK⟩, o1, o2, -⟩ := h
  exact ⟨⟨hw, hk, hR33, hR34, hR24, ⟨hR31, hG, jl3_of_jl4 hJ, jl3_of_jl4 hJs⟩, hK⟩, o1, o2⟩

/-- [OPEN] The combined off-`OB1` Prop at `Q45ResWAll14`. -/
def OpenSpecialAll14 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWAll14 F → HoleFull x F → IsRupert (univ.image x)

theorem openSpecialAll14_iff_All13 : OpenSpecialAll14 ↔ OpenSpecialAll13 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (all14_q45_of_all13 hr hF) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (all14_q45_to_all13 hr) hF⟩

theorem openSpecialAll14_iff_R2U : OpenSpecialAll14 ↔ OpenSpecialR2U :=
  openSpecialAll14_iff_All13.trans openSpecialAll13_iff_R2U

theorem openSpecialQU_of_All14 (h : OpenSpecialAll14) : OpenSpecialQU :=
  openSpecialQU_of_All13 (openSpecialAll14_iff_All13.1 h)

theorem open24Rupert_of_split_All14 (h1 : OpenOB1) (h2 : OpenSpecialAll14) : Open24Rupert :=
  open24Rupert_of_split_All13 h1 (openSpecialAll14_iff_All13.1 h2)

end Minimality.T24.OSpec
