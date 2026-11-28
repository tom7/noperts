module

public import Minimality.Type24OffOB1DW4

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the tie stratum of the double-wall slice `τ = 0` (job OSPEC26)

nopert229 notes/OPENSPECIAL-STRATEGY.md section 2n (numerics: tools/genleaves/runs/ospec26).  `dw5_tau0` (OSPEC24) leaves, on the double wall with `DwSpec` and
`τ = 0`, the tie stratum `σ = ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0`, `R3 = ⟪x 2 - x 5, x 1 - x 6⟫ = 0`,
`R3' = ⟪x 6 - x 4, x 1 - x 2⟫ = 0`.  With `g v = x v - x 1`, `φ2 = ⟪x 2 - x 5, g2⟫`, `φ1 = ⟪x 6 - x 4, g6⟫`:

- `DwSpec` and the ties give `φ1, φ2 ≤ 0`; both `< 0` is `DwHorizOK` at `m = e4 + e5` (`dw6_phi`, `dw6_horiz`).
- `φ1 = 0` with `R3' = 0` says `x 6 - x 4 ⊥` the bottom plane (`x 4` above `x 6`, `DwV46`); then `σ ≠ 0`
  (`dw6_sig_v46`: with `σ = 0` also `x 0` is above `x 1`, `x 6 - x 4 + (x 0 - x 1) = 0`, and the facet `016` gives
  `f1(x 4) = 0`), mirror `dw6_sig_v52`.  So `σ = 0` never survives (in `dw6_tie`).
- **View V1 `(x 3 - x 5, x 3 - x 6, x 3 - x 0)`**, rim `0 1 6 2 5`, every facet sign one line (`dw6_viewV1`): a lex cell
  when `σ < 0` and `5` is below `2` along `x 3 - x 5` (strictly, or tied there with `5` above `2` at level 2 and `5`
  below `0`).  `φ2 < 0` gives the strict case (`⟪x 2 - x 5, x 3 - x 5⟫ = (b3 - b5) φ2`).  Mirror `dw6_viewV1_sym`.
- Both vertical (`x 4` above `x 6`, `x 5` above `x 2`, then `x 5 - x 2 = x 4 - x 6`): V1 when the top angle at `5`
  is acute; **view W `(x 4 - x 6, x 3 - x 5, x 0 - x 3)`** (vertical, the vertical-edge view; rim `6 0 5 3`) when it
  is obtuse (`dw6_viewW`); mirrors by the angle at `4`.
- Left (`dw6_tie`): both vertical and right top angles at `4` and `5` (`DwRA45`).

Residue: `Q45ResWQV` (`Q45ResWQU` with the double-wall piece inside `DwRA45`), **`OpenSpecialQV`**
(`openSpecialQV_iff_QU`), with OSPEC25: **`OpenSpecialR2V`** (`openSpecialR2V_iff_R2U`); chains `..._QV`, `..._R2V`.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section DwTie
open Minimality.LexCell

/-! ### Two 5-cycle lemmas and the rims -/

/-- **A 5-cycle with maximum at `2`, increasing `0 → 1 → 2`, decreasing `2 → 3 → 4`** is `RobUniLex` (no
comparison of `z4` and `z0` is needed). -/
theorem robUniLex_five_v1A (z : ZMod 5 → ℝ × ℝ × ℝ) (h01 : LexLt3 (z 0) (z 1)) (h12 : LexLt3 (z 1) (z 2))
    (h32 : LexLt3 (z 3) (z 2)) (h43 : LexLt3 (z 4) (z 3)) (h02 : LexLt3 (z 0) (z 2)) (h42 : LexLt3 (z 4) (z 2)) :
    RobUniLex z := by
  intro B b c d hb hbc hcd hd
  have hB : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by revert B; decide
  have hbcd : (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 1 ∧ c = 2 ∧ d = 4) ∨
      (b = 1 ∧ c = 3 ∧ d = 4) ∨ (b = 2 ∧ c = 3 ∧ d = 4) := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl <;>
    rcases hbcd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [Nat.cast_one, Nat.cast_ofNat,
      show (0 : ZMod 5) + 1 = 1 from rfl, show (0 : ZMod 5) + 2 = 2 from rfl,
      show (0 : ZMod 5) + 3 = 3 from rfl, show (0 : ZMod 5) + 4 = 4 from rfl,
      show (1 : ZMod 5) + 1 = 2 from rfl, show (1 : ZMod 5) + 2 = 3 from rfl,
      show (1 : ZMod 5) + 3 = 4 from rfl, show (1 : ZMod 5) + 4 = 0 from rfl,
      show (2 : ZMod 5) + 1 = 3 from rfl, show (2 : ZMod 5) + 2 = 4 from rfl,
      show (2 : ZMod 5) + 3 = 0 from rfl, show (2 : ZMod 5) + 4 = 1 from rfl,
      show (3 : ZMod 5) + 1 = 4 from rfl, show (3 : ZMod 5) + 2 = 0 from rfl,
      show (3 : ZMod 5) + 3 = 1 from rfl, show (3 : ZMod 5) + 4 = 2 from rfl,
      show (4 : ZMod 5) + 1 = 0 from rfl, show (4 : ZMod 5) + 2 = 1 from rfl,
      show (4 : ZMod 5) + 3 = 2 from rfl, show (4 : ZMod 5) + 4 = 3 from rfl]
  all_goals first
    | exact Or.inl ‹_›
    | exact Or.inr (Or.inl ‹_›)
    | exact Or.inr (Or.inr (Or.inl ‹_›))
    | exact Or.inr (Or.inr (Or.inr ‹_›))

/-- **A 5-cycle with maximum at `2` and minimum at `3`** (`3 < 4 < 0 < 1 < 2`; `z3 < z2` and the other
transitive comparisons are not needed) is `RobUniLex`. -/
theorem robUniLex_five_v1B (z : ZMod 5 → ℝ × ℝ × ℝ) (h01 : LexLt3 (z 0) (z 1)) (h12 : LexLt3 (z 1) (z 2))
    (h34 : LexLt3 (z 3) (z 4)) (h40 : LexLt3 (z 4) (z 0)) (h02 : LexLt3 (z 0) (z 2)) (h30 : LexLt3 (z 3) (z 0))
    (h41 : LexLt3 (z 4) (z 1)) :
    RobUniLex z := by
  intro B b c d hb hbc hcd hd
  have hB : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by revert B; decide
  have hbcd : (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 1 ∧ c = 2 ∧ d = 4) ∨
      (b = 1 ∧ c = 3 ∧ d = 4) ∨ (b = 2 ∧ c = 3 ∧ d = 4) := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl <;>
    rcases hbcd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [Nat.cast_one, Nat.cast_ofNat,
      show (0 : ZMod 5) + 1 = 1 from rfl, show (0 : ZMod 5) + 2 = 2 from rfl,
      show (0 : ZMod 5) + 3 = 3 from rfl, show (0 : ZMod 5) + 4 = 4 from rfl,
      show (1 : ZMod 5) + 1 = 2 from rfl, show (1 : ZMod 5) + 2 = 3 from rfl,
      show (1 : ZMod 5) + 3 = 4 from rfl, show (1 : ZMod 5) + 4 = 0 from rfl,
      show (2 : ZMod 5) + 1 = 3 from rfl, show (2 : ZMod 5) + 2 = 4 from rfl,
      show (2 : ZMod 5) + 3 = 0 from rfl, show (2 : ZMod 5) + 4 = 1 from rfl,
      show (3 : ZMod 5) + 1 = 4 from rfl, show (3 : ZMod 5) + 2 = 0 from rfl,
      show (3 : ZMod 5) + 3 = 1 from rfl, show (3 : ZMod 5) + 4 = 2 from rfl,
      show (4 : ZMod 5) + 1 = 0 from rfl, show (4 : ZMod 5) + 2 = 1 from rfl,
      show (4 : ZMod 5) + 3 = 2 from rfl, show (4 : ZMod 5) + 4 = 3 from rfl]
  all_goals first
    | exact Or.inl ‹_›
    | exact Or.inr (Or.inr (Or.inr ‹_›))

def rimV1 : ZMod 5 → Fin 7 := ![0, 1, 6, 2, 5]
def UV1 : Finset (Fin 9) := {1, 3, 4, 6, 7, 8}
def DnV1 : Finset (Fin 9) := {0, 2, 5}
theorem rimV1_cyc : S0xCycUD s0x_S24 rimV1 UV1 DnV1 := by decide
theorem rimV1_inj : Function.Injective rimV1 := by decide

def rimW : ZMod 4 → Fin 7 := ![6, 0, 5, 3]
def UW : Finset (Fin 9) := {3, 4, 8}
def DnW : Finset (Fin 9) := {0, 1, 2, 5, 6, 7}
theorem rimW_cyc : S0xCycUD s0x_S24 rimW UW DnW := by decide
theorem rimW_inj : Function.Injective rimW := by decide

/-! ### View V1 `(x 3 - x 5, x 3 - x 6, x 3 - x 0)` -/

/-- `f0(x v) = c_v f0(x 6)` (the facet `012`). -/
theorem dw6_f0 (F : S0xFac 9 s0x_S24 x) (v : Fin 7) : F.f 0 (x v) = oblX6 x v * F.f 0 (x 6) := by
  have e := M4.fac_eval F 0 v
  rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e
  linarith

/-- `f1(x v) = b_v f1(x 2)` (the facet `016`). -/
theorem dw6_f1 (F : S0xFac 9 s0x_S24 x) (v : Fin 7) : F.f 1 (x v) = oblX2 x v * F.f 1 (x 2) := by
  have e := M4.fac_eval F 1 v
  rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e
  linarith

/-- The facet `235` on the double wall: `b5 - b3 < c3 - c5` (as in `dw5_viewB`). -/
theorem dw6_qb (F : S0xFac 9 s0x_S24 x) (hw3 : oblX0 x 3 = 1) (hw5 : oblX0 x 5 = 1)
    (hc53 : oblX6 x 5 < oblX6 x 3) : oblX2 x 5 - oblX2 x 3 < oblX6 x 3 - oblX6 x 5 := by
  have e3 := M4.fac_eval F 6 3
  have e5 := M4.fac_eval F 6 5
  rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide), hw3] at e3
  rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide), hw5] at e5
  have f61 := F.neg 6 1 (by decide)
  have f66 := F.neg 6 6 (by decide)
  have kk : (oblX6 x 3 - oblX6 x 5) * (F.f 6 (x 6) - F.f 6 (x 1)) =
      (oblX2 x 5 - oblX2 x 3) * (-F.f 6 (x 1)) := by linear_combination e5 - e3
  by_contra hc; push Not at hc
  nlinarith [mul_le_mul_of_nonneg_right hc (neg_pos.2 f61).le,
    mul_pos (sub_pos.2 hc53) (by linarith : (0:ℝ) < -F.f 6 (x 6))]

/-- `x 3 - x 5` in the bottom frame. -/
theorem dw6_u (F : S0xFac 9 s0x_S24 x) (hw3 : oblX0 x 3 = 1) (hw5 : oblX0 x 5 = 1) :
    x 3 - x 5 = (oblX2 x 3 - oblX2 x 5) • (x 2 - x 1) + (oblX6 x 3 - oblX6 x 5) • (x 6 - x 1) := by
  rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, dw3_e F hw3, dw3_e F hw5]; module

/-- **View V1 `(x 3 - x 5, x 3 - x 6, x 3 - x 0)` is a lex cell** (rim `0 1 6 2 5`; `0345`, `126`, `235` edge-on at
level 1 and decided by `x 3 - x 6`; the other six facet signs are one-line facet evaluations) on `τ = 0` with
`σ < 0`, when `5` is below `2` along `x 3 - x 5`, or tied with `2` there, above `2` at level 2 and below `0`. -/
theorem dw6_viewV1 (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1) {s t : ℝ}
    (ht1 : t < 1) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb35 : oblX2 x 3 < oblX2 x 5) (hc53 : oblX6 x 5 < oblX6 x 3)
    (ha6 : 0 < ⟪x 1 - x 6, x 2 - x 6⟫) (ha2 : 0 < ⟪x 1 - x 2, x 6 - x 2⟫) (hG : 0 < ⟪x 2 - x 1, x 6 - x 1⟫)
    (hτ : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (hσ : ⟪x 0 - x 1, x 6 - x 1⟫ < 0)
    (hV : 0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∨
      (⟪x 2 - x 5, x 3 - x 5⟫ = 0 ∧ ⟪x 2 - x 5, x 3 - x 6⟫ < 0 ∧ 0 < ⟪x 0 - x 5, x 3 - x 5⟫)) :
    Gen.LexAny F := by
  have hw3 : oblX0 x 3 = 1 := by rw [obl3_a F hd, hw4, hw5]; ring
  have hqb := dw6_qb F hw3 hw5 hc53
  have hu := dw6_u F hw3 hw5
  have e02 : ⟪x 0 - x 1, x 2 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := by
    have : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
    rw [this, inner_sub_right] at hτ; linarith
  have g66 : ⟪x 1 - x 6, x 2 - x 6⟫ = ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ := by
    rw [show x 1 - x 6 = -(x 6 - x 1) by abel, show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, inner_neg_left,
      inner_sub_right, real_inner_comm (x 2 - x 1) (x 6 - x 1)]; ring
  have g22 : ⟪x 1 - x 2, x 6 - x 2⟫ = ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ := by
    rw [show x 1 - x 2 = -(x 2 - x 1) by abel, show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel, inner_neg_left,
      inner_sub_right]; ring
  set β := oblX2 x 5 - oblX2 x 3 with hβ
  set γ := oblX6 x 3 - oblX6 x 5 with hγ
  have hu' : x 3 - x 5 = (-β) • (x 2 - x 1) + γ • (x 6 - x 1) := by rw [hu, hβ, hγ]; congr 1; congr 1; ring
  have I : ∀ y : ℝ³, ⟪y, x 3 - x 5⟫ = -β * ⟪y, x 2 - x 1⟫ + γ * ⟪y, x 6 - x 1⟫ := by
    intro y; rw [hu', inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hβ0 : 0 < β := by rw [hβ]; linarith
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  -- level-1 comparisons along `u = x 3 - x 5`
  have l01 : ⟪x 0, x 3 - x 5⟫ < ⟪x 1, x 3 - x 5⟫ := by
    have h := I (x 0 - x 1)
    rw [e02, inner_sub_left] at h
    nlinarith [mul_pos (neg_pos.2 hσ) (by linarith : (0:ℝ) < γ - β)]
  have l16 : ⟪x 1, x 3 - x 5⟫ < ⟪x 6, x 3 - x 5⟫ := by
    have h := I (x 6 - x 1)
    rw [real_inner_comm (x 2 - x 1) (x 6 - x 1), inner_sub_left] at h
    nlinarith [mul_pos hγ0 (by linarith : (0:ℝ) < ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫),
      mul_pos (by linarith : (0:ℝ) < γ - β) hG]
  have l26 : ⟪x 2, x 3 - x 5⟫ < ⟪x 6, x 3 - x 5⟫ := by
    have h6 := I (x 6 - x 1)
    have h2 := I (x 2 - x 1)
    rw [real_inner_comm (x 2 - x 1) (x 6 - x 1), inner_sub_left] at h6
    rw [inner_sub_left] at h2
    nlinarith [mul_pos hγ0 (by linarith : (0:ℝ) < ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫),
      mul_pos hβ0 (by linarith : (0:ℝ) < ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫)]
  refine ⟨5, inferInstance, rimV1, UV1, DnV1, x 3 - x 5, x 3 - x 6, x 3 - x 0, by norm_num, rimV1_inj,
    rimV1_cyc, ?_, ?_, ?_⟩
  · intro u hu
    simp only [UV1, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · left; rw [F.inner_sub 1 3 5, dw6_f1 F 3, dw6_f1 F 5]
      nlinarith [mul_pos hβ0 (neg_pos.2 (F.neg 1 2 (by decide)))]
    · right
      exact ⟨by rw [F.inner_sub 3 3 5, F.zero 3 3 (by decide), F.zero 3 5 (by decide)]; ring,
        Or.inl (by rw [F.inner_sub 3 3 6, F.zero 3 3 (by decide)]; linarith [F.neg 3 6 (by decide)])⟩
    · left
      have a := dw_aff F hd 4
      rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide)] at a
      rw [F.inner_sub 4 3 5]
      nlinarith [mul_pos (sub_pos.2 ht1) (neg_pos.2 (F.neg 4 5 (by decide)))]
    · right
      exact ⟨by rw [F.inner_sub 6 3 5, F.zero 6 3 (by decide), F.zero 6 5 (by decide)]; ring,
        Or.inl (by rw [F.inner_sub 6 3 6, F.zero 6 3 (by decide)]; linarith [F.neg 6 6 (by decide)])⟩
    · left; rw [F.inner_sub 7 3 5, F.zero 7 3 (by decide)]; linarith [F.neg 7 5 (by decide)]
    · left; rw [F.inner_sub 8 3 5, F.zero 8 3 (by decide)]; linarith [F.neg 8 5 (by decide)]
  · intro u hu
    simp only [DnV1, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · left; rw [F.inner_sub 0 3 5, dw6_f0 F 3, dw6_f0 F 5]
      nlinarith [mul_pos hγ0 (neg_pos.2 (F.neg 0 6 (by decide)))]
    · left; rw [F.inner_sub 2 3 5, F.zero 2 5 (by decide)]; linarith [F.neg 2 3 (by decide)]
    · right
      refine ⟨by rw [F.inner_sub 5 3 5, bs_f5_obl F 3, bs_f5_obl F 5, hw3, hw5]; ring, Or.inl ?_⟩
      rw [F.inner_sub 5 3 6, F.zero 5 6 (by decide)]; linarith [F.neg 5 3 (by decide)]
  · rcases hV with hV | ⟨h0, h2, h5⟩
    · have l52 : ⟪x 5, x 3 - x 5⟫ < ⟪x 2, x 3 - x 5⟫ := by rw [inner_sub_left] at hV; linarith
      exact robUniLex_five_v1A _ (lexLt3_of_fst l01) (lexLt3_of_fst l16) (lexLt3_of_fst l26) (lexLt3_of_fst l52)
        (lexLt3_of_fst (by show ⟪x 0, x 3 - x 5⟫ < ⟪x 6, x 3 - x 5⟫; linarith))
        (lexLt3_of_fst (by show ⟪x 5, x 3 - x 5⟫ < ⟪x 6, x 3 - x 5⟫; linarith))
    · rw [inner_sub_left] at h0 h2 h5
      have l50 : ⟪x 5, x 3 - x 5⟫ < ⟪x 0, x 3 - x 5⟫ := by linarith
      exact robUniLex_five_v1B _ (lexLt3_of_fst l01) (lexLt3_of_fst l16)
        (dw5_lt_snd (by show ⟪x 2, x 3 - x 5⟫ = ⟪x 5, x 3 - x 5⟫; linarith)
          (by show ⟪x 2, x 3 - x 6⟫ < ⟪x 5, x 3 - x 6⟫; linarith))
        (lexLt3_of_fst l50) (lexLt3_of_fst (by show ⟪x 0, x 3 - x 5⟫ < ⟪x 6, x 3 - x 5⟫; linarith))
        (lexLt3_of_fst (by show ⟪x 2, x 3 - x 5⟫ < ⟪x 0, x 3 - x 5⟫; linarith))
        (lexLt3_of_fst (by show ⟪x 5, x 3 - x 5⟫ < ⟪x 1, x 3 - x 5⟫; linarith))

/-! ### Both vertical: view W `(x 4 - x 6, x 3 - x 5, x 0 - x 3)` -/

/-- `x 4` directly above `x 6`: `x 6 - x 4 ⊥ g2, g6`. -/
def DwV46 (x : Fin 7 → ℝ³) : Prop := ⟪x 6 - x 4, x 2 - x 1⟫ = 0 ∧ ⟪x 6 - x 4, x 6 - x 1⟫ = 0
/-- `x 5` directly above `x 2`: `x 2 - x 5 ⊥ g2, g6`. -/
def DwV52 (x : Fin 7 → ℝ³) : Prop := ⟪x 2 - x 5, x 2 - x 1⟫ = 0 ∧ ⟪x 2 - x 5, x 6 - x 1⟫ = 0

/-- A vector `α g2 + β g6` orthogonal to `g2` and `g6` is zero. -/
theorem dw6_zero_of_perp {a b : ℝ} {D : ℝ³} (hD : D = a • (x 2 - x 1) + b • (x 6 - x 1))
    (h2 : ⟪D, x 2 - x 1⟫ = 0) (h6 : ⟪D, x 6 - x 1⟫ = 0) : D = 0 := by
  have : ⟪D, D⟫ = 0 := by
    conv_lhs => rw [hD]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ← hD, h2, h6]; ring
  exact inner_self_eq_zero.1 this

/-- **Both vertical: `x 5 - x 2 = x 4 - x 6`** (the rectangle `2 5 4 6`). -/
theorem dw6_rect (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1) (h46 : DwV46 x)
    (h52 : DwV52 x) : x 5 - x 2 = x 4 - x 6 := by
  have hD : (x 5 - x 2) - (x 4 - x 6) = (oblX2 x 5 - oblX2 x 4 - 1) • (x 2 - x 1) +
      (oblX6 x 5 - oblX6 x 4 + 1) • (x 6 - x 1) := by
    rw [show (x 5 - x 2) - (x 4 - x 6) = (x 5 - x 0) - (x 4 - x 0) - ((x 2 - x 1) - (x 6 - x 1)) by abel,
      dw3_e F hw5, dw3_e F hw4]; module
  have P : ∀ y : ℝ³, ⟪(x 5 - x 2) - (x 4 - x 6), y⟫ = -⟪x 2 - x 5, y⟫ + ⟪x 6 - x 4, y⟫ := by
    intro y
    rw [inner_sub_left, show x 5 - x 2 = -(x 2 - x 5) by abel, show x 4 - x 6 = -(x 6 - x 4) by abel,
      inner_neg_left, inner_neg_left]; ring
  have := dw6_zero_of_perp hD (by rw [P, h52.1, h46.1]; ring) (by rw [P, h52.2, h46.2]; ring)
  exact sub_eq_zero.1 this

/-- A top vertex is level with `x 0` along a vertical `x 4 - x 6`. -/
theorem dw6_level (F : S0xFac 9 s0x_S24 x) {v : Fin 7} (hv : oblX0 x v = 1) (h46 : DwV46 x) :
    ⟪x v - x 0, x 4 - x 6⟫ = 0 := by
  rw [dw3_e F hv, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    show x 4 - x 6 = -(x 6 - x 4) by abel, inner_neg_right, inner_neg_right, real_inner_comm (x 6 - x 4) (x 2 - x 1),
    real_inner_comm (x 6 - x 4) (x 6 - x 1), h46.1, h46.2]; ring

/-- **View W `(x 4 - x 6, x 3 - x 5, x 0 - x 3)` is a lex cell** when both bottom vertices of the rectangle are below
the top ones (`DwV46`, `DwV52`) and the top angle at `5` is obtuse: rim `6 0 5 3`; the four walls `025 235 046 346`
are vertical (edge-on at level 1), `235` edge-on to level 2. -/
theorem dw6_viewW (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1) {s t : ℝ}
    (ht1 : t < 1) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h46 : DwV46 x) (h52 : DwV52 x)
    (hA : 0 < ⟪x 5 - x 0, x 3 - x 5⟫) : Gen.LexAny F := by
  have hE := dw6_rect F hw4 hw5 h46 h52
  have o5 := dw6_level F hw5 h46
  have o4 := dw6_level F hw4 h46
  have hne : x 4 - x 6 ≠ 0 := by
    intro h
    have e := F.inner_sub 3 4 6
    rw [h, inner_zero_right, F.zero 3 4 (by decide)] at e
    linarith [F.neg 3 6 (by decide)]
  have hn : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 hne
  refine ⟨4, inferInstance, rimW, UW, DnW, x 4 - x 6, x 3 - x 5, x 0 - x 3, le_rfl, rimW_inj, rimW_cyc,
    ?_, ?_, ?_⟩
  · intro u hu
    simp only [UW, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · left; rw [F.inner_sub 3 4 6, F.zero 3 4 (by decide)]; linarith [F.neg 3 6 (by decide)]
    · right
      refine ⟨by rw [F.inner_sub 4 4 6, F.zero 4 4 (by decide), F.zero 4 6 (by decide)]; ring, Or.inl ?_⟩
      have a := dw_aff F hd 4
      rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide)] at a
      rw [F.inner_sub 4 3 5]
      nlinarith [mul_pos (sub_pos.2 ht1) (neg_pos.2 (F.neg 4 5 (by decide)))]
    · right
      exact ⟨by rw [F.inner_sub 8 4 6, F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring,
        Or.inl (by rw [F.inner_sub 8 3 5, F.zero 8 3 (by decide)]; linarith [F.neg 8 5 (by decide)])⟩
  · intro u hu
    simp only [DnW, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · left; rw [← hE, F.inner_sub 0 5 2, F.zero 0 2 (by decide)]; linarith [F.neg 0 5 (by decide)]
    · left; rw [F.inner_sub 1 4 6, F.zero 1 6 (by decide)]; linarith [F.neg 1 4 (by decide)]
    · right
      refine ⟨by rw [← hE, F.inner_sub 2 5 2, F.zero 2 5 (by decide), F.zero 2 2 (by decide)]; ring, Or.inl ?_⟩
      rw [F.inner_sub 2 3 5, F.zero 2 5 (by decide)]; linarith [F.neg 2 3 (by decide)]
    · left; rw [F.inner_sub 5 4 6, F.zero 5 6 (by decide)]; linarith [F.neg 5 4 (by decide)]
    · right
      refine ⟨by rw [← hE, F.inner_sub 6 5 2, F.zero 6 5 (by decide), F.zero 6 2 (by decide)]; ring,
        Or.inr ⟨by rw [F.inner_sub 6 3 5, F.zero 6 3 (by decide), F.zero 6 5 (by decide)]; ring, ?_⟩⟩
      rw [F.inner_sub 6 0 3, F.zero 6 3 (by decide)]; linarith [F.neg 6 0 (by decide)]
    · left; rw [F.inner_sub 7 4 6, F.zero 7 6 (by decide)]; linarith [F.neg 7 4 (by decide)]
  · rw [inner_sub_left] at o5 o4 hA
    have l60 : ⟪x 6, x 4 - x 6⟫ < ⟪x 0, x 4 - x 6⟫ := by
      have : ⟪x 4 - x 6, x 4 - x 6⟫ = ⟪x 4, x 4 - x 6⟫ - ⟪x 6, x 4 - x 6⟫ := inner_sub_left _ _ _
      linarith
    exact robUniLex_four_of_mixed ⟨(0, 1), by decide, lexLt3_of_fst (by show ⟪x 6, x 4 - x 6⟫ < ⟪x 0, x 4 - x 6⟫; exact l60)⟩
      ⟨(2, 1), by decide, dw5_lt_snd (by show ⟪x 0, x 4 - x 6⟫ = ⟪x 5, x 4 - x 6⟫; linarith)
        (by show ⟪x 0, x 3 - x 5⟫ < ⟪x 5, x 3 - x 5⟫; rw [inner_sub_right, inner_sub_right] at hA ⊢; linarith)⟩

/-! ### Mirrors (`π24 = (2 6)(4 5)`) -/

/-- **Mirror of V1: the view `(x 3 - x 4, x 3 - x 2, x 3 - x 0)`** (`dw6_viewV1` for `π24 x`). -/
theorem dw6_viewV1_sym (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1) {s t : ℝ}
    (hs1 : s < 1) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (ha6 : 0 < ⟪x 1 - x 6, x 2 - x 6⟫) (ha2 : 0 < ⟪x 1 - x 2, x 6 - x 2⟫) (hG : 0 < ⟪x 2 - x 1, x 6 - x 1⟫)
    (hτ : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (hσ : ⟪x 0 - x 1, x 6 - x 1⟫ < 0)
    (hV : 0 < ⟪x 6 - x 4, x 3 - x 4⟫ ∨
      (⟪x 6 - x 4, x 3 - x 4⟫ = 0 ∧ ⟪x 6 - x 4, x 3 - x 2⟫ < 0 ∧ 0 < ⟪x 0 - x 4, x 3 - x 4⟫)) :
    Gen.LexAny F := by
  have e02 : ⟪x 0 - x 1, x 2 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := by
    have : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
    rw [this, inner_sub_right] at hτ; linarith
  have o4 : oblX0 (x ∘ Sym.pi24) 4 = oblX0 x 5 := by rw [Sym.oblX0_comp_pi24]; simp
  have o5 : oblX0 (x ∘ Sym.pi24) 5 = oblX0 x 4 := by rw [Sym.oblX0_comp_pi24]; simp
  have p3 : oblX2 (x ∘ Sym.pi24) 3 = oblX6 x 3 := by rw [Sym.oblX2_comp_pi24]; simp
  have p5 : oblX2 (x ∘ Sym.pi24) 5 = oblX6 x 4 := by rw [Sym.oblX2_comp_pi24]; simp
  have q3 : oblX6 (x ∘ Sym.pi24) 3 = oblX2 x 3 := by rw [Sym.oblX6_comp_pi24]; simp
  have q5 : oblX6 (x ∘ Sym.pi24) 5 = oblX2 x 4 := by rw [Sym.oblX6_comp_pi24]; simp
  refine Sym.lexAny_sym F (dw6_viewV1 (Sym.sym24 F) (by rw [o4, hw5]) (by rw [o5, hw4]) (s := t) (t := s) hs1
    ?_ (by rw [p3, p5]; exact hc34) (by rw [q3, q5]; exact hb43) ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
    rw [hd]; abel
  · simpa only [Function.comp_apply, Sym.pi24_1, Sym.pi24_2, Sym.pi24_6] using ha2
  · simpa only [Function.comp_apply, Sym.pi24_1, Sym.pi24_2, Sym.pi24_6] using ha6
  · simp only [Function.comp_apply, Sym.pi24_1, Sym.pi24_2, Sym.pi24_6]
    rw [real_inner_comm]; exact hG
  · simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_1, Sym.pi24_2, Sym.pi24_6]
    rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_right, hτ, neg_zero]
  · simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_1, Sym.pi24_6]
    rw [e02]; exact hσ
  · simpa only [Function.comp_apply, Sym.pi24_0, Sym.pi24_2, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5, Sym.pi24_6]
      using hV

/-- **Mirror of W: the view `(x 5 - x 2, x 3 - x 4, x 0 - x 3)`**, top angle at `4` obtuse. -/
theorem dw6_viewW_sym (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1) {s t : ℝ}
    (hs1 : s < 1) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h46 : DwV46 x) (h52 : DwV52 x)
    (hA : 0 < ⟪x 4 - x 0, x 3 - x 4⟫) : Gen.LexAny F := by
  have o4 : oblX0 (x ∘ Sym.pi24) 4 = oblX0 x 5 := by rw [Sym.oblX0_comp_pi24]; simp
  have o5 : oblX0 (x ∘ Sym.pi24) 5 = oblX0 x 4 := by rw [Sym.oblX0_comp_pi24]; simp
  refine Sym.lexAny_sym F (dw6_viewW (Sym.sym24 F) (by rw [o4, hw5]) (by rw [o5, hw4]) (s := t) (t := s) hs1
    ?_ ?_ ?_ ?_)
  · simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
    rw [hd]; abel
  · simp only [DwV46, Function.comp_apply, Sym.pi24_1, Sym.pi24_2, Sym.pi24_6]
    exact ⟨h52.2, h52.1⟩
  · simp only [DwV52, Function.comp_apply, Sym.pi24_1, Sym.pi24_2, Sym.pi24_6]
    exact ⟨h46.2, h46.1⟩
  · simpa only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_5] using hA

/-! ### `σ = 0` is impossible with a vertical pair -/

/-- `⟪y, x v - x 0⟫` for a top vertex in the bottom frame. -/
theorem dw6_inr (F : S0xFac 9 s0x_S24 x) {v : Fin 7} (hv : oblX0 x v = 1) (y : ℝ³) :
    ⟪y, x v - x 0⟫ = oblX2 x v * ⟪y, x 2 - x 1⟫ + oblX6 x v * ⟪y, x 6 - x 1⟫ := by
  rw [dw3_e F hv, inner_add_right, real_inner_smul_right, real_inner_smul_right]

/-- **`x 4` above `x 6` and `x 0` above `x 1` contradict the facet `016`** (`x 6 - x 4 + (x 0 - x 1) = 0`). -/
theorem dw6_sig_v46 (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (h46 : DwV46 x)
    (hτ : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (hσ : ⟪x 0 - x 1, x 6 - x 1⟫ = 0) : False := by
  have e02 : ⟪x 0 - x 1, x 2 - x 1⟫ = 0 := by
    have : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
    rw [this, inner_sub_right] at hτ; linarith
  have hD : (x 6 - x 4) + (x 0 - x 1) = (-oblX2 x 4) • (x 2 - x 1) + (1 - oblX6 x 4) • (x 6 - x 1) := by
    rw [show (x 6 - x 4) + (x 0 - x 1) = (x 6 - x 1) - (x 4 - x 0) by abel, dw3_e F hw4]; module
  have h0 := dw6_zero_of_perp hD (by rw [inner_add_left, h46.1, e02]; ring) (by rw [inner_add_left, h46.2, hσ]; ring)
  have e := congrArg (fun v => ⟪F.N 1, v⟫) h0
  simp only [inner_add_right, inner_zero_right] at e
  rw [F.inner_sub 1 6 4, F.inner_sub 1 0 1, F.zero 1 6 (by decide), F.zero 1 0 (by decide),
    F.zero 1 1 (by decide)] at e
  linarith [F.neg 1 4 (by decide)]

/-- **`x 5` above `x 2` and `x 0` above `x 1` contradict the facet `012`**. -/
theorem dw6_sig_v52 (F : S0xFac 9 s0x_S24 x) (hw5 : oblX0 x 5 = 1) (h52 : DwV52 x)
    (hτ : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (hσ : ⟪x 0 - x 1, x 6 - x 1⟫ = 0) : False := by
  have e02 : ⟪x 0 - x 1, x 2 - x 1⟫ = 0 := by
    have : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
    rw [this, inner_sub_right] at hτ; linarith
  have hD : (x 2 - x 5) + (x 0 - x 1) = (1 - oblX2 x 5) • (x 2 - x 1) + (-oblX6 x 5) • (x 6 - x 1) := by
    rw [show (x 2 - x 5) + (x 0 - x 1) = (x 2 - x 1) - (x 5 - x 0) by abel, dw3_e F hw5]; module
  have h0 := dw6_zero_of_perp hD (by rw [inner_add_left, h52.1, e02]; ring) (by rw [inner_add_left, h52.2, hσ]; ring)
  have e := congrArg (fun v => ⟪F.N 0, v⟫) h0
  simp only [inner_add_right, inner_zero_right] at e
  rw [F.inner_sub 0 2 5, F.inner_sub 0 0 1, F.zero 0 2 (by decide), F.zero 0 0 (by decide),
    F.zero 0 1 (by decide)] at e
  linarith [F.neg 0 5 (by decide)]

/-! ### The tie stratum -/

/-- Both vertical and right top angles at `4` and `5`: the piece the views V1, W and mirrors leave. -/
def DwRA45 (x : Fin 7 → ℝ³) : Prop :=
  DwV46 x ∧ DwV52 x ∧ ⟪x 0 - x 5, x 3 - x 5⟫ = 0 ∧ ⟪x 0 - x 4, x 3 - x 4⟫ = 0

set_option maxHeartbeats 1000000 in
/-- **The tie stratum of `dw5_tau0`**: on `DwSpec` with `τ = 0`, `σ ≤ 0`, `R3 = R3' = 0`, off `OB1` and without
`DwHorizOK`, a lex cell (V1, W or a mirror), or both vertical with right top angles at `4` and `5`. -/
theorem dw6_tie (F : S0xFac 9 s0x_S24 x) (hO : ¬ H24K.SAT.OB1 x) (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : 1 < s + t) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hS : DwSpec x)
    (hτ : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (hH : ¬ DwHorizOK x) (hσ : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0)
    (hR : ⟪x 2 - x 5, x 1 - x 6⟫ = 0) (hR' : ⟪x 6 - x 4, x 1 - x 2⟫ = 0) :
    Gen.LexAny F ∨ DwRA45 x := by
  have T := M4.type24OfFac F
  have hw3 : oblX0 x 3 = 1 := by rw [obl3_a F hd, hw4, hw5]; ring
  have ht1 := dw_t_lt_one F hs hd hw4 hw5 b2
  have hs1 := dw_s_lt_one F ht hd hw4 hw5 b1
  have hb35 : oblX2 x 3 < oblX2 x 5 := by rw [hw3, hw5] at b2; linarith
  have hc34 : oblX6 x 3 < oblX6 x 4 := by rw [hw3, hw4] at b1; linarith
  have hb45 : oblX2 x 4 < oblX2 x 5 := by rw [hw4, hw5] at b3; linarith
  have hc54 : oblX6 x 5 < oblX6 x 4 := by rw [hw4, hw5] at b4; linarith
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have hc53 : oblX6 x 5 < oblX6 x 3 := by
    rw [dw5_c3 F hd]; nlinarith [mul_pos hs (sub_pos.2 hc54), mul_pos (sub_pos.2 hst) hc5]
  have hb43 : oblX2 x 4 < oblX2 x 3 := by
    rw [dw5_b3 F hd]; nlinarith [mul_pos ht (sub_pos.2 hb45), mul_pos (sub_pos.2 hst) hb4]
  have e02 : ⟪x 0 - x 1, x 2 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := by
    have : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
    rw [this, inner_sub_right] at hτ; linarith
  obtain ⟨a6, a2⟩ := dw4_angles F hw4 hw5 hS
  have hG : 0 < ⟪x 2 - x 1, x 6 - x 1⟫ := by
    by_contra hg; push Not at hg
    exact hO ⟨by linarith, hσ, hg⟩
  -- the two ties in the bottom frame
  have r6 : ⟪x 2 - x 5, x 6 - x 1⟫ = 0 := by
    rw [show x 1 - x 6 = -(x 6 - x 1) by abel, inner_neg_right] at hR; linarith
  have r2 : ⟪x 6 - x 4, x 2 - x 1⟫ = 0 := by
    rw [show x 1 - x 2 = -(x 2 - x 1) by abel, inner_neg_right] at hR'; linarith
  obtain ⟨-, -, -, hq1, hp2⟩ := hS
  rw [dw6_inr F hw4, r6] at hq1
  rw [dw6_inr F hw5, r2] at hp2
  have hφ2 : ⟪x 2 - x 5, x 2 - x 1⟫ ≤ 0 := by
    by_contra h; push Not at h; nlinarith [mul_pos hb4 h]
  have hφ1 : ⟪x 6 - x 4, x 6 - x 1⟫ ≤ 0 := by
    by_contra h; push Not at h; nlinarith [mul_pos hc5 h]
  -- `x 3 - x 5`, `x 3 - x 4` against the junction vectors
  have j5 : ⟪x 2 - x 5, x 3 - x 5⟫ = (oblX2 x 3 - oblX2 x 5) * ⟪x 2 - x 5, x 2 - x 1⟫ := by
    rw [dw6_u F hw3 hw5, inner_add_right, real_inner_smul_right, real_inner_smul_right, r6]; ring
  have j4 : ⟪x 6 - x 4, x 3 - x 4⟫ = (oblX6 x 3 - oblX6 x 4) * ⟪x 6 - x 4, x 6 - x 1⟫ := by
    rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, inner_sub_right, dw6_inr F hw3, dw6_inr F hw4, r2]
    ring
  -- `σ = 0` only with both letters strict, which is `DwHorizOK`
  have hσ' : ⟪x 0 - x 1, x 6 - x 1⟫ < 0 := by
    rcases hσ.lt_or_eq with h | h
    · exact h
    rcases hφ1.lt_or_eq with h1 | h1
    · rcases hφ2.lt_or_eq with h2 | h2
      · refine (hH ⟨1, 1, one_pos, one_pos, Or.inr ⟨?_, ?_⟩⟩).elim
        · rw [dwM, one_smul, one_smul, inner_add_right, dw6_inr F hw4, dw6_inr F hw5, r2]
          nlinarith [mul_pos (T.X6_pos (v := 4) (by decide)) (neg_pos.2 h1), mul_pos hc5 (neg_pos.2 h1)]
        · rw [dwM, one_smul, one_smul, inner_add_right, dw6_inr F hw4, dw6_inr F hw5, r6]
          nlinarith [mul_pos hb4 (neg_pos.2 h2), mul_pos (T.X2_pos (v := 5) (by decide)) (neg_pos.2 h2)]
      · exact (dw6_sig_v52 F hw5 ⟨h2, r6⟩ hτ h).elim
    · exact (dw6_sig_v46 F hw4 ⟨r2, h1⟩ hτ h).elim
  rcases hφ2.lt_or_eq with h2 | h2
  · exact Or.inl (dw6_viewV1 F hw4 hw5 ht1 hd hb35 hc53 a6 a2 hG hτ hσ'
      (Or.inl (by rw [j5]; nlinarith [mul_pos (sub_pos.2 hb35) (neg_pos.2 h2)])))
  rcases hφ1.lt_or_eq with h1 | h1
  · exact Or.inl (dw6_viewV1_sym F hw4 hw5 hs1 hd hc34 hb43 a6 a2 hG hτ hσ'
      (Or.inl (by rw [j4]; nlinarith [mul_pos (sub_pos.2 hc34) (neg_pos.2 h1)])))
  -- both vertical
  have h46 : DwV46 x := ⟨r2, h1⟩
  have h52 : DwV52 x := ⟨h2, r6⟩
  -- `5` above `2` and `4` above `6` at the second level of the V1 views
  have k5 : ⟪x 2 - x 5, x 3 - x 6⟫ < 0 := by
    have hne : x 2 - x 5 ≠ 0 := by
      intro h
      have e := F.inner_sub 3 2 5
      rw [h, inner_zero_right, F.zero 3 5 (by decide)] at e
      linarith [F.neg 3 2 (by decide)]
    have hn := real_inner_self_pos.2 hne
    have e1 : ⟪x 2 - x 5, x 3 - x 6⟫ = ⟪x 2 - x 5, x 3 - x 0⟫ + ⟪x 2 - x 5, x 0 - x 1⟫ - ⟪x 2 - x 5, x 6 - x 1⟫ := by
      rw [show x 3 - x 6 = (x 3 - x 0) + (x 0 - x 1) - (x 6 - x 1) by abel, inner_sub_right, inner_add_right]
    have e2 : ⟪x 2 - x 5, x 2 - x 5⟫ = ⟪x 2 - x 5, x 2 - x 1⟫ - ⟪x 2 - x 5, x 0 - x 1⟫ - ⟪x 2 - x 5, x 5 - x 0⟫ := by
      rw [show x 2 - x 5 = (x 2 - x 1) - (x 0 - x 1) - (x 5 - x 0) by abel, inner_sub_right, inner_sub_right]
    rw [dw6_inr F hw3, h2, r6] at e1
    rw [dw6_inr F hw5, h2, r6] at e2
    linarith
  have k4 : ⟪x 6 - x 4, x 3 - x 2⟫ < 0 := by
    have hne : x 6 - x 4 ≠ 0 := by
      intro h
      have e := F.inner_sub 3 6 4
      rw [h, inner_zero_right, F.zero 3 4 (by decide)] at e
      linarith [F.neg 3 6 (by decide)]
    have hn := real_inner_self_pos.2 hne
    have e1 : ⟪x 6 - x 4, x 3 - x 2⟫ = ⟪x 6 - x 4, x 3 - x 0⟫ + ⟪x 6 - x 4, x 0 - x 1⟫ - ⟪x 6 - x 4, x 2 - x 1⟫ := by
      rw [show x 3 - x 2 = (x 3 - x 0) + (x 0 - x 1) - (x 2 - x 1) by abel, inner_sub_right, inner_add_right]
    have e2 : ⟪x 6 - x 4, x 6 - x 4⟫ = ⟪x 6 - x 4, x 6 - x 1⟫ - ⟪x 6 - x 4, x 0 - x 1⟫ - ⟪x 6 - x 4, x 4 - x 0⟫ := by
      rw [show x 6 - x 4 = (x 6 - x 1) - (x 0 - x 1) - (x 4 - x 0) by abel, inner_sub_right, inner_sub_right]
    rw [dw6_inr F hw3, h1, r2] at e1
    rw [dw6_inr F hw4, h1, r2] at e2
    linarith
  have z5 : ⟪x 2 - x 5, x 3 - x 5⟫ = 0 := by rw [j5, h2]; ring
  have z4 : ⟪x 6 - x 4, x 3 - x 4⟫ = 0 := by rw [j4, h1]; ring
  rcases lt_trichotomy ⟪x 0 - x 5, x 3 - x 5⟫ 0 with A5 | A5 | A5
  · refine Or.inl (dw6_viewW F hw4 hw5 ht1 hd h46 h52 ?_)
    rw [show x 5 - x 0 = -(x 0 - x 5) by abel, inner_neg_left]; linarith
  · rcases lt_trichotomy ⟪x 0 - x 4, x 3 - x 4⟫ 0 with A4 | A4 | A4
    · refine Or.inl (dw6_viewW_sym F hw4 hw5 hs1 hd h46 h52 ?_)
      rw [show x 4 - x 0 = -(x 0 - x 4) by abel, inner_neg_left]; linarith
    · exact Or.inr ⟨h46, h52, A5, A4⟩
    · exact Or.inl (dw6_viewV1_sym F hw4 hw5 hs1 hd hc34 hb43 a6 a2 hG hτ hσ' (Or.inr ⟨z4, k4, A4⟩))
  · exact Or.inl (dw6_viewV1 F hw4 hw5 ht1 hd hb35 hc53 a6 a2 hG hτ hσ' (Or.inr ⟨z5, k5, A5⟩))

/-! ### The residue after the tie stratum -/

/-- `Q45ResWQU` with its double-wall piece inside `DwRA45` (both vertical, right top angles at `4` and `5`). -/
def Q45ResWQV (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWQU F ∧ (oblX0 x 4 = 1 → oblX0 x 5 = 1 → DwRA45 x)

/-- [OPEN] **The special piece with the double wall reduced to `DwRA45`, Rupert form**: `OpenSpecialQU` with
`Q45ResWQV` in place of `Q45ResWQU` (equivalent: `openSpecialQV_iff_QU`). -/
def OpenSpecialQV : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWQV F → HoleFull x F → IsRupert (univ.image x)

/-- The double-wall piece of `Q45ResWQU` on the hole lies in `DwRA45` (`dw6_tie`). -/
theorem dwRA45_of_resQU {F : S0xFac 9 s0x_S24 x} (hO : ¬ H24K.SAT.OB1 x)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) (hr : Q45ResWQU F) (hF : HoleFull x F)
    (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1) : DwRA45 x := by
  obtain ⟨⟨⟨hP, hQ⟩, hT⟩, hU⟩ := hr
  obtain ⟨hS, hH⟩ := hQ hw4 hw5
  obtain ⟨hσ, hR, hR'⟩ := hU hw4 hw5
  obtain ⟨s, t, hs, ht, hst, hd, -⟩ := hP
  rcases dw6_tie F hO hw4 hw5 b1 b2 b3 b4 hs ht hst hd hS (hT hw4 hw5) hH hσ hR hR' with hL | h
  · exact (hF.1.2.2.2.1 hL).elim
  · exact h

/-- **On the hole, `Q45ResWQU ⊆ Q45ResWQV`**. -/
theorem q45ResWQV_of_QU {F : S0xFac 9 s0x_S24 x} (hO : ¬ H24K.SAT.OB1 x)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) (hr : Q45ResWQU F) (hF : HoleFull x F) :
    Q45ResWQV F :=
  ⟨hr, dwRA45_of_resQU hO b1 b2 b3 b4 hr hF⟩

/-- [PROVED] `OpenSpecialQV ↔ OpenSpecialQU` (`q45ResWQV_of_QU`). -/
theorem openSpecialQV_iff_QU : OpenSpecialQV ↔ OpenSpecialQU :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWQV_of_QU hO b1 b2 b3 b4 hr hF) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] Generic + special (double wall reduced to `DwRA45`) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_QV (h1 : OpenOB1) (h2 : OpenSpecialQV) : Open24Rupert :=
  open24Rupert_of_split_QU h1 (openSpecialQV_iff_QU.1 h2)

/-- [PROVED] `OpenSpecialQV → OpenSpecialQ` (for chains that take `OpenSpecialQ`). -/
theorem openSpecialQ_of_QV (h : OpenSpecialQV) : OpenSpecialQ :=
  openSpecialQ_of_QU (openSpecialQV_iff_QU.1 h)

/-- [PROVED] `OpenSpecialQV → OpenSpecialO`. -/
theorem openSpecialO_of_QV (h : OpenSpecialQV) : OpenSpecialO :=
  openSpecialO_of_QU (openSpecialQV_iff_QU.1 h)

/-- `Q45ResWR2U` (OSPEC24 + OSPEC25) with the double-wall piece inside `DwRA45`. -/
def Q45ResWR2V (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR2U F ∧ (oblX0 x 4 = 1 → oblX0 x 5 = 1 → DwRA45 x)

/-- [OPEN] **The off-`OB1` Prop after OSPEC24, OSPEC25 and OSPEC26**: `OpenSpecialR2U` with `Q45ResWR2V` in place of
`Q45ResWR2U` (equivalent: `openSpecialR2V_iff_R2U`). -/
def OpenSpecialR2V : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR2V F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR2V ↔ OpenSpecialR2U` (`dwRA45_of_resQU` on the `Q45ResWQU` part). -/
theorem openSpecialR2V_iff_R2U : OpenSpecialR2V ↔ OpenSpecialR2U :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 ⟨hr, dwRA45_of_resQU hO b1 b2 b3 b4 ⟨hr.1.1, hr.2⟩ hF⟩ hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR2V → OpenSpecialQV`. -/
theorem openSpecialQV_of_R2V (h : OpenSpecialR2V) : OpenSpecialQV :=
  openSpecialQV_iff_QU.2 (openSpecialQU_of_R2U (openSpecialR2V_iff_R2U.1 h))

end DwTie

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] `CellCoverEmpty L` and `OSpec.OpenSpecialQV` give `Stmt.Open24Rupert` (OSPEC26). -/
theorem open24Rupert_of_cellCoverEmpty_QV {L : List Cell24} (hN : CellCoverEmpty L) (hS : OSpec.OpenSpecialQV) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty_QU hN (OSpec.openSpecialQV_iff_QU.1 hS)

/-- [PROVED] Headline chain with `cells28` after OSPEC26. -/
theorem open24Rupert_of_cellCoverEmpty28_QV (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialQV) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty_QV hN hS

/-- [PROVED] The `E` cell chain with `OSpec.OpenSpecialQV`. -/
theorem open24Rupert_of_cellCoverEmptyE28_QV (hN : CellCoverEmptyE cells28) (hS : OSpec.OpenSpecialQV) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE28_QU hN (OSpec.openSpecialQV_iff_QU.1 hS)

/-- [PROVED] The `EP` cell chain with `OSpec.OpenSpecialQV`. -/
theorem open24Rupert_of_cellCoverEmptyEP28_QV (hN : CellCoverEmptyEP cells28) (hS : OSpec.OpenSpecialQV) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyEP28_QU hN (OSpec.openSpecialQV_iff_QU.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialQV`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_QV (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialQV) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_QU hN (OSpec.openSpecialQV_iff_QU.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialQV`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_QV (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialQV) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_QU hN (OSpec.openSpecialQV_iff_QU.1 hS)

/-- [PROVED] Headline chain with the combined off-`OB1` Prop (OSPEC24 + OSPEC25 + OSPEC26). -/
theorem open24Rupert_of_cellCoverEmpty28_R2V (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR2V) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R2U hN (OSpec.openSpecialR2V_iff_R2U.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR2V`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R2V (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR2V) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R2U hN (OSpec.openSpecialR2V_iff_R2U.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR2V`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R2V (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR2V) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R2U hN (OSpec.openSpecialR2V_iff_R2U.1 hS)

end Minimality.T24.Cell
