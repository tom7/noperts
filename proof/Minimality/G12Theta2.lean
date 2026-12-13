module

public import Minimality.FrameMotionRows
public import Minimality.Type24CoverOB1
public import Minimality.SplitRows
public import Minimality.GenericFree
public import Minimality.FootView012f

/-!
# G12Theta2 — `theta(1/2)` Sign / Height Bridge to `Gen.FreeAny` and `IsRupert` (`HT248`)

Proves:
1. `thetaHalfView`, `thetaHalfFacings` (`[-1, -1, -1, 1, -1, -1, 1, 1, 1]`),
   `r04625 := ![0, 4, 6, 2, 5]`, `cyc_r04625`, `thetaHalfH`, `thetaHalfHeights`,
   `thetaHalf_heights_unimodal`.
2. `thetaHalf_strictRim`: derives `Split.StrictRimN` (up to global orientation `σ ∈ {1, -1}`)
   directly from `thetaHalfFacings x F` and `cyc_r04625`.
3. `thetaHalf_freeAny` / `isRupert_of_thetaHalf_signs`: derives `Gen.FreeAny x` and
   `IsRupert (univ.image x)` from `thetaHalfFacings`, `Split.HiddenInTriangles`, and `Split.SplitRows`.
4. `isRupert_of_thetaHalf`: `FrameMotionRows.isRupert_of_frameLexTilt_fac24` specialization.
-/

@[expose] public section

namespace Minimality.G12Theta2

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT
open Minimality.Frame Minimality.FrameMotionRows Minimality.CoverOB1 Minimality.RimCell
open Minimality.Split Minimality.Gen

/-- `theta(1/2)` frame-coordinate view `G⁻¹ *ᵥ ![0, 1, 1 / 2]` in the `x 1` frame `(1, 0, 2, 6)`. -/
noncomputable def thetaHalfView (x : Fin 7 → ℝ³) : Fin 3 → ℝ :=
  (Matrix.of (frameGram x 1 0 2 6))⁻¹ *ᵥ ![0, 1, 1 / 2]

/-- Exact 9-facet sign pattern `[-1, -1, -1, 1, -1, -1, 1, 1, 1]` for `theta(1/2)` on `G12`:
`U = {3, 6, 7, 8}` (`0345, 235, 236, 346`), `Dn = {0, 1, 2, 4, 5}` (`012, 016, 025, 046, 126`). -/
def thetaHalfFacings (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  let u := emb (frameE x 1 0 2 6) (thetaHalfView x)
  ⟪F.N 0, u⟫ < 0 ∧ ⟪F.N 1, u⟫ < 0 ∧ ⟪F.N 2, u⟫ < 0 ∧
  0 < ⟪F.N 3, u⟫ ∧ ⟪F.N 4, u⟫ < 0 ∧ ⟪F.N 5, u⟫ < 0 ∧
  0 < ⟪F.N 6, u⟫ ∧ 0 < ⟪F.N 7, u⟫ ∧ 0 < ⟪F.N 8, u⟫

def r04625 : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]

theorem inj_r04625 : Function.Injective r04625 := by decide

theorem cyc_r04625 : S0xCycUD s0x_S24 r04625 {3, 6, 7, 8} {0, 1, 2, 4, 5} := by decide

/-- Height `y₂ + (1/2) y₆` in the `x 1` frame `(1, 0, 2, 6)`. -/
noncomputable def thetaHalfH (x : Fin 7 → ℝ³) (i : Fin 7) : ℝ :=
  frameY x 1 0 2 6 i 1 + (1 / 2) * frameY x 1 0 2 6 i 2

/-- Strict unimodal height order on `0-4-6-2-5`: `h 0 < h 4 < h 6 < h 2` and `h 0 < h 5 < h 2`. -/
def thetaHalfHeights (x : Fin 7 → ℝ³) : Prop :=
  thetaHalfH x 0 < thetaHalfH x 4 ∧
  thetaHalfH x 4 < thetaHalfH x 6 ∧
  thetaHalfH x 6 < thetaHalfH x 2 ∧
  thetaHalfH x 5 < thetaHalfH x 2 ∧
  thetaHalfH x 0 < thetaHalfH x 5 ∧
  thetaHalfH x 4 ≠ thetaHalfH x 5 ∧
  thetaHalfH x 6 ≠ thetaHalfH x 5

theorem thetaHalf_heights_unimodal {x : Fin 7 → ℝ³} (hh : thetaHalfHeights x) :
    IsCyclicUnimodal (fun i : ZMod 5 => thetaHalfH x (r04625 i)) := by
  rcases hh with ⟨h04, h46, h62, h52, h05, h45, h65⟩
  have h06 : thetaHalfH x 0 < thetaHalfH x 6 := lt_trans h04 h46
  have h02 : thetaHalfH x 0 < thetaHalfH x 2 := lt_trans h06 h62
  have h42 : thetaHalfH x 4 < thetaHalfH x 2 := lt_trans h46 h62
  refine ⟨fun i j hij => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp only [r04625] at hij
    all_goals first
      | rfl
      | exact absurd hij h04.ne | exact absurd hij.symm h04.ne
      | exact absurd hij h06.ne | exact absurd hij.symm h06.ne
      | exact absurd hij h02.ne | exact absurd hij.symm h02.ne
      | exact absurd hij h05.ne | exact absurd hij.symm h05.ne
      | exact absurd hij h46.ne | exact absurd hij.symm h46.ne
      | exact absurd hij h42.ne | exact absurd hij.symm h42.ne
      | exact absurd hij h45 | exact absurd hij.symm h45
      | exact absurd hij h62.ne | exact absurd hij.symm h62.ne
      | exact absurd hij h65 | exact absurd hij.symm h65
      | exact absurd hij h52.ne | exact absurd hij.symm h52.ne
  · refine Finset.card_eq_one.mpr ⟨3, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun j hj => ?_⟩⟩
    · have hz : (3 : ZMod 5) - 1 = 2 ∧ (3 : ZMod 5) + 1 = 4 := by decide
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hz.1, hz.2]
      exact ⟨h62, h52⟩
    · rw [Finset.mem_filter] at hj
      rcases hj with ⟨_, hj1, hj2⟩
      have hz : (0 : ZMod 5) - 1 = 4 ∧ (0 : ZMod 5) + 1 = 1 ∧
                (1 : ZMod 5) - 1 = 0 ∧ (1 : ZMod 5) + 1 = 2 ∧
                (2 : ZMod 5) - 1 = 1 ∧ (2 : ZMod 5) + 1 = 3 ∧
                (4 : ZMod 5) - 1 = 3 ∧ (4 : ZMod 5) + 1 = 0 := by decide
      have hj0 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
        fin_cases j
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      have hev : r04625 0 = 0 ∧ r04625 1 = 4 ∧ r04625 2 = 6 ∧ r04625 3 = 2 ∧ r04625 4 = 5 := by decide
      rcases hj0 with rfl | rfl | rfl | rfl | rfl
      · rw [hz.1] at hj1; rw [hz.2.1] at hj2; dsimp only at hj1 hj2; rw [hev.2.2.2.2, hev.1] at hj1; rw [hev.2.1, hev.1] at hj2; linarith
      · rw [hz.2.2.1] at hj1; rw [hz.2.2.2.1] at hj2; dsimp only at hj1 hj2; rw [hev.1, hev.2.1] at hj1; rw [hev.2.2.1, hev.2.1] at hj2; linarith
      · rw [hz.2.2.2.2.1] at hj1; rw [hz.2.2.2.2.2.1] at hj2; dsimp only at hj1 hj2; rw [hev.2.1, hev.2.2.1] at hj1; rw [hev.2.2.2.1, hev.2.2.1] at hj2; linarith
      · rfl
      · rw [hz.2.2.2.2.2.2.1] at hj1; rw [hz.2.2.2.2.2.2.2] at hj2; dsimp only at hj1 hj2; rw [hev.2.2.2.1, hev.2.2.2.2] at hj1; rw [hev.1, hev.2.2.2.2] at hj2; linarith

private theorem det3_perp_id (e nU nD v1 v2 : ℝ³)
    (hU : ⟪nU, e⟫ = 0) (hD : ⟪nD, e⟫ = 0) :
    ⟪e, e⟫ * (⟪nU, v1⟫ * ⟪nD, v2⟫ - ⟪nD, v1⟫ * ⟪nU, v2⟫) =
      Minimality.Split.det3 e nU nD * Minimality.Split.det3 e v1 v2 := by
  simp only [Minimality.Split.det3, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_three] at hU hD ⊢
  linear_combination
    ((e.ofLp 0 * v2.ofLp 0 + e.ofLp 1 * v2.ofLp 1 + e.ofLp 2 * v2.ofLp 2) *
      (nU.ofLp 0 * v1.ofLp 0 + nU.ofLp 1 * v1.ofLp 1 + nU.ofLp 2 * v1.ofLp 2) -
     (e.ofLp 0 * v1.ofLp 0 + e.ofLp 1 * v1.ofLp 1 + e.ofLp 2 * v1.ofLp 2) *
      (nU.ofLp 0 * v2.ofLp 0 + nU.ofLp 1 * v2.ofLp 1 + nU.ofLp 2 * v2.ofLp 2)) * hD -
    ((e.ofLp 0 * v2.ofLp 0 + e.ofLp 1 * v2.ofLp 1 + e.ofLp 2 * v2.ofLp 2) *
      (nD.ofLp 0 * v1.ofLp 0 + nD.ofLp 1 * v1.ofLp 1 + nD.ofLp 2 * v1.ofLp 2) -
     (e.ofLp 0 * v1.ofLp 0 + e.ofLp 1 * v1.ofLp 1 + e.ofLp 2 * v1.ofLp 2) *
      (nD.ofLp 0 * v2.ofLp 0 + nD.ofLp 1 * v2.ofLp 1 + nD.ofLp 2 * v2.ofLp 2)) * hU

/-- `thetaHalfFacings` + `cyc_r04625` yields `Split.StrictRimN` for `r04625` at `w` or `-w`,
where `w = emb (frameE x 1 0 2 6) (thetaHalfView x)`. -/
theorem thetaHalf_strictRim {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hfac : thetaHalfFacings x F) :
    let w := emb (frameE x 1 0 2 6) (thetaHalfView x)
    w ≠ 0 ∧
    (Minimality.Split.StrictRimN x w r04625 ∨ Minimality.Split.StrictRimN x (-w) r04625) := by
  intro w
  have hw0 : w ≠ 0 := by
    intro h0
    have h := hfac.1
    rw [show emb (frameE x 1 0 2 6) (thetaHalfView x) = w from rfl, h0, inner_zero_right] at h
    exact lt_irrefl 0 h
  refine ⟨hw0, ?_⟩
  have hedge : ∀ i : ZMod 5, ∀ q1 q2 : Fin 7,
      q1 ≠ r04625 i → q1 ≠ r04625 (i + 1) → q2 ≠ r04625 i → q2 ≠ r04625 (i + 1) →
      0 < Minimality.Split.det3 (x (r04625 (i + 1)) - x (r04625 i)) (x q1 - x (r04625 i)) w *
          Minimality.Split.det3 (x (r04625 (i + 1)) - x (r04625 i)) (x q2 - x (r04625 i)) w := by
    intro i q1 q2 hq1a hq1b hq2a hq2b
    obtain ⟨tU, htU, tD, htD, hUe1, hDe1, hUe2, hDe2, hsep⟩ := cyc_r04625 i
    have htU_pos : 0 < ⟪F.N tU, w⟫ := by
      fin_cases tU <;> simp at htU <;>
        first | exact hfac.2.2.2.1 | exact hfac.2.2.2.2.2.2.1 | exact hfac.2.2.2.2.2.2.2.1 | exact hfac.2.2.2.2.2.2.2.2
    have htD_neg : ⟪F.N tD, w⟫ < 0 := by
      fin_cases tD <;> simp at htD <;>
        first | exact hfac.1 | exact hfac.2.1 | exact hfac.2.2.1 | exact hfac.2.2.2.2.1 | exact hfac.2.2.2.2.2.1
    have h10 : (1 : ZMod 5) ≠ 0 := by decide
    have hne : r04625 (i + 1) ≠ r04625 i := fun h => h10 (by have := inj_r04625 h; linear_combination this)
    have he : x (r04625 (i + 1)) - x (r04625 i) ≠ 0 :=
      sub_ne_zero.mpr (fun h => hne (Minimality.H24.SAT.inj_of_fac F h))
    have hUe' : ⟪F.N tU, x (r04625 (i + 1)) - x (r04625 i)⟫ = 0 := by
      rw [F.inner_sub, F.zero tU _ hUe2, F.zero tU _ hUe1, sub_self]
    have hDe' : ⟪F.N tD, x (r04625 (i + 1)) - x (r04625 i)⟫ = 0 := by
      rw [F.inner_sub, F.zero tD _ hDe2, F.zero tD _ hDe1, sub_self]
    have hq_le : ∀ q : Fin 7, ⟪F.N tU, x q - x (r04625 i)⟫ ≤ 0 ∧ ⟪F.N tD, x q - x (r04625 i)⟫ ≤ 0 := by
      intro q; constructor
      · rw [F.inner_sub, F.zero tU _ hUe1, sub_zero]
        by_cases h : q ∈ s0x_S24 tU
        · rw [F.zero tU q h]
        · exact (F.neg tU q h).le
      · rw [F.inner_sub, F.zero tD _ hDe1, sub_zero]
        by_cases h : q ∈ s0x_S24 tD
        · rw [F.zero tD q h]
        · exact (F.neg tD q h).le
    have hq_lt : ∀ q : Fin 7, q ≠ r04625 i → q ≠ r04625 (i + 1) →
        ⟪F.N tU, x q - x (r04625 i)⟫ < 0 ∨ ⟪F.N tD, x q - x (r04625 i)⟫ < 0 := fun q hqa hqb => by
      rcases hsep q hqa hqb with h | h
      · exact Or.inl (by rw [F.inner_sub, F.zero tU _ hUe1, sub_zero]; exact F.neg tU q h)
      · exact Or.inr (by rw [F.inner_sub, F.zero tD _ hDe1, sub_zero]; exact F.neg tD q h)
    have h1 := det3_perp_id (x (r04625 (i + 1)) - x (r04625 i)) (F.N tU) (F.N tD)
      (x q1 - x (r04625 i)) w hUe' hDe'
    have h2 := det3_perp_id (x (r04625 (i + 1)) - x (r04625 i)) (F.N tU) (F.N tD)
      (x q2 - x (r04625 i)) w hUe' hDe'
    have hprod1 : 0 < Minimality.Split.det3 (x (r04625 (i + 1)) - x (r04625 i)) (F.N tU) (F.N tD) *
        Minimality.Split.det3 (x (r04625 (i + 1)) - x (r04625 i)) (x q1 - x (r04625 i)) w := by
      rw [← h1]
      have hA : 0 < ⟪x (r04625 (i + 1)) - x (r04625 i), x (r04625 (i + 1)) - x (r04625 i)⟫ :=
        real_inner_self_pos.mpr he
      have hB : 0 < ⟪F.N tU, x q1 - x (r04625 i)⟫ * ⟪F.N tD, w⟫ -
          ⟪F.N tD, x q1 - x (r04625 i)⟫ * ⟪F.N tU, w⟫ := by
        rcases hq_lt q1 hq1a hq1b with hU1 | hD1
        · have ha := mul_pos_of_neg_of_neg hU1 htD_neg
          have hb := mul_nonpos_of_nonpos_of_nonneg (hq_le q1).2 htU_pos.le
          linarith
        · have ha := mul_nonneg_of_nonpos_of_nonpos (hq_le q1).1 htD_neg.le
          have hb := mul_neg_of_neg_of_pos hD1 htU_pos
          linarith
      exact mul_pos hA hB
    have hprod2 : 0 < Minimality.Split.det3 (x (r04625 (i + 1)) - x (r04625 i)) (F.N tU) (F.N tD) *
        Minimality.Split.det3 (x (r04625 (i + 1)) - x (r04625 i)) (x q2 - x (r04625 i)) w := by
      rw [← h2]
      have hA : 0 < ⟪x (r04625 (i + 1)) - x (r04625 i), x (r04625 (i + 1)) - x (r04625 i)⟫ :=
        real_inner_self_pos.mpr he
      have hB : 0 < ⟪F.N tU, x q2 - x (r04625 i)⟫ * ⟪F.N tD, w⟫ -
          ⟪F.N tD, x q2 - x (r04625 i)⟫ * ⟪F.N tU, w⟫ := by
        rcases hq_lt q2 hq2a hq2b with hU2 | hD2
        · have ha := mul_pos_of_neg_of_neg hU2 htD_neg
          have hb := mul_nonpos_of_nonpos_of_nonneg (hq_le q2).2 htU_pos.le
          linarith
        · have ha := mul_nonneg_of_nonpos_of_nonpos (hq_le q2).1 htD_neg.le
          have hb := mul_neg_of_neg_of_pos hD2 htU_pos
          linarith
      exact mul_pos hA hB
    have hsq : (Minimality.Split.det3 (x (r04625 (i + 1)) - x (r04625 i)) (F.N tU) (F.N tD)) ^ 2 *
        (Minimality.Split.det3 (x (r04625 (i + 1)) - x (r04625 i)) (x q1 - x (r04625 i)) w *
         Minimality.Split.det3 (x (r04625 (i + 1)) - x (r04625 i)) (x q2 - x (r04625 i)) w) > 0 := by
      nlinarith [mul_pos hprod1 hprod2]
    exact pos_of_mul_pos_right hsq (sq_nonneg _)
  -- Compare every edge against i = 0, q1 = r04625 4
  have hbase_ne : Minimality.Split.det3 (x (r04625 1) - x (r04625 0)) (x (r04625 4) - x (r04625 0)) w ≠ 0 := by
    intro h0
    have hpos := hedge 0 (r04625 4) (r04625 4) (by decide) (by decide) (by decide) (by decide)
    simp only [zero_add] at hpos; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have hchain : ∀ i : ZMod 5, ∀ q : Fin 7, q ≠ r04625 i → q ≠ r04625 (i + 1) →
      0 < Minimality.Split.det3 (x (r04625 1) - x (r04625 0)) (x (r04625 4) - x (r04625 0)) w *
          Minimality.Split.det3 (x (r04625 (i + 1)) - x (r04625 i)) (x q - x (r04625 i)) w := by
    have h01 : 0 < Minimality.Split.det3 (x (r04625 1) - x (r04625 0)) (x (r04625 4) - x (r04625 0)) w *
        Minimality.Split.det3 (x (r04625 2) - x (r04625 1)) (x (r04625 0) - x (r04625 1)) w := by
      have h0 := hedge 0 (r04625 4) (r04625 2) (by decide) (by decide) (by decide) (by decide)
      have heq : Minimality.Split.det3 (x (r04625 1) - x (r04625 0)) (x (r04625 2) - x (r04625 0)) w =
          Minimality.Split.det3 (x (r04625 2) - x (r04625 1)) (x (r04625 0) - x (r04625 1)) w := by
        simp only [Minimality.Split.det3, PiLp.sub_apply]; ring
      rw [← heq]; exact h0
    have hstep : ∀ i : ZMod 5,
        0 < Minimality.Split.det3 (x (r04625 1) - x (r04625 0)) (x (r04625 4) - x (r04625 0)) w *
            Minimality.Split.det3 (x (r04625 (i + 1)) - x (r04625 i)) (x (r04625 (i - 1)) - x (r04625 i)) w →
        0 < Minimality.Split.det3 (x (r04625 1) - x (r04625 0)) (x (r04625 4) - x (r04625 0)) w *
            Minimality.Split.det3 (x (r04625 (i + 2)) - x (r04625 (i + 1))) (x (r04625 i) - x (r04625 (i + 1))) w := by
      intro i hi
      have hsame := hedge i (r04625 (i - 1)) (r04625 (i + 2))
        (fun h => by have := inj_r04625 h; exact (by decide : (1 : ZMod 5) ≠ 0) (by linear_combination -this))
        (fun h => by have := inj_r04625 h; exact (by decide : (2 : ZMod 5) ≠ 0) (by linear_combination -this))
        (fun h => by have := inj_r04625 h; exact (by decide : (2 : ZMod 5) ≠ 0) (by linear_combination this))
        (fun h => by have := inj_r04625 h; exact (by decide : (1 : ZMod 5) ≠ 0) (by linear_combination this))
      have heq : Minimality.Split.det3 (x (r04625 (i + 1)) - x (r04625 i)) (x (r04625 (i + 2)) - x (r04625 i)) w =
          Minimality.Split.det3 (x (r04625 (i + 2)) - x (r04625 (i + 1))) (x (r04625 i) - x (r04625 (i + 1))) w := by
        simp only [Minimality.Split.det3, PiLp.sub_apply]; ring
      rw [← heq]
      have hne0 : Minimality.Split.det3 (x (r04625 (i + 1)) - x (r04625 i)) (x (r04625 (i - 1)) - x (r04625 i)) w ≠ 0 := by
        intro hz; rw [hz, mul_zero] at hi; exact lt_irrefl 0 hi
      exact pos_of_mul_pos_right (a := (Minimality.Split.det3 (x (r04625 (i + 1)) - x (r04625 i))
        (x (r04625 (i - 1)) - x (r04625 i)) w) ^ 2) (by nlinarith [mul_pos hi hsame]) (sq_nonneg _)
    have h1 : (0 : ℝ) < _ := h01
    have h2 : 0 < Minimality.Split.det3 (x (r04625 1) - x (r04625 0)) (x (r04625 4) - x (r04625 0)) w *
        Minimality.Split.det3 (x (r04625 3) - x (r04625 2)) (x (r04625 1) - x (r04625 2)) w := by
      have hs := hstep 1 (by
        simpa only [show (1 + 1 : ZMod 5) = 2 by decide, show (1 - 1 : ZMod 5) = 0 by decide] using h1)
      simpa only [show (1 + 2 : ZMod 5) = 3 by decide, show (1 + 1 : ZMod 5) = 2 by decide] using hs
    have h3 : 0 < Minimality.Split.det3 (x (r04625 1) - x (r04625 0)) (x (r04625 4) - x (r04625 0)) w *
        Minimality.Split.det3 (x (r04625 4) - x (r04625 3)) (x (r04625 2) - x (r04625 3)) w := by
      have hs := hstep 2 (by
        simpa only [show (2 + 1 : ZMod 5) = 3 by decide, show (2 - 1 : ZMod 5) = 1 by decide] using h2)
      simpa only [show (2 + 2 : ZMod 5) = 4 by decide, show (2 + 1 : ZMod 5) = 3 by decide] using hs
    have h4 : 0 < Minimality.Split.det3 (x (r04625 1) - x (r04625 0)) (x (r04625 4) - x (r04625 0)) w *
        Minimality.Split.det3 (x (r04625 0) - x (r04625 4)) (x (r04625 3) - x (r04625 4)) w := by
      have hs := hstep 3 (by
        simpa only [show (3 + 1 : ZMod 5) = 4 by decide, show (3 - 1 : ZMod 5) = 2 by decide] using h3)
      simpa only [show (3 + 2 : ZMod 5) = 0 by decide, show (3 + 1 : ZMod 5) = 4 by decide] using hs
    intro i q hqa hqb
    have hi_eq : ∀ j : ZMod 5, q ≠ r04625 j → q ≠ r04625 (j + 1) →
        0 < Minimality.Split.det3 (x (r04625 1) - x (r04625 0)) (x (r04625 4) - x (r04625 0)) w *
            Minimality.Split.det3 (x (r04625 (j + 1)) - x (r04625 j)) (x (r04625 (j - 1)) - x (r04625 j)) w →
        0 < Minimality.Split.det3 (x (r04625 1) - x (r04625 0)) (x (r04625 4) - x (r04625 0)) w *
            Minimality.Split.det3 (x (r04625 (j + 1)) - x (r04625 j)) (x q - x (r04625 j)) w := by
      intro j hqja hqjb hj
      have hsame := hedge j (r04625 (j - 1)) q
        (fun h => by have := inj_r04625 h; exact (by decide : (1 : ZMod 5) ≠ 0) (by linear_combination -this))
        (fun h => by have := inj_r04625 h; exact (by decide : (2 : ZMod 5) ≠ 0) (by linear_combination -this))
        hqja hqjb
      have hne0 : Minimality.Split.det3 (x (r04625 (j + 1)) - x (r04625 j)) (x (r04625 (j - 1)) - x (r04625 j)) w ≠ 0 := by
        intro hz; rw [hz, mul_zero] at hj; exact lt_irrefl 0 hj
      exact pos_of_mul_pos_right (a := (Minimality.Split.det3 (x (r04625 (j + 1)) - x (r04625 j))
        (x (r04625 (j - 1)) - x (r04625 j)) w) ^ 2) (by nlinarith [mul_pos hj hsame]) (sq_nonneg _)
    have hi0 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    rcases hi0 with rfl | rfl | rfl | rfl | rfl
    · exact hi_eq 0 hqa hqb (by
        simpa only [show (0 + 1 : ZMod 5) = 1 by decide, show (0 - 1 : ZMod 5) = 4 by decide] using
          mul_self_pos.mpr hbase_ne)
    · exact hi_eq 1 hqa hqb (by
        simpa only [show (1 + 1 : ZMod 5) = 2 by decide, show (1 - 1 : ZMod 5) = 0 by decide] using h1)
    · exact hi_eq 2 hqa hqb (by
        simpa only [show (2 + 1 : ZMod 5) = 3 by decide, show (2 - 1 : ZMod 5) = 1 by decide] using h2)
    · exact hi_eq 3 hqa hqb (by
        simpa only [show (3 + 1 : ZMod 5) = 4 by decide, show (3 - 1 : ZMod 5) = 2 by decide] using h3)
    · exact hi_eq 4 hqa hqb (by
        simpa only [show (4 + 1 : ZMod 5) = 0 by decide, show (4 - 1 : ZMod 5) = 3 by decide] using h4)
  rcases lt_or_gt_of_ne hbase_ne with hneg | hpos
  · right
    intro m i hma hmb
    have hch := hchain i m hma hmb
    have hneg_det : Minimality.Split.det3 (x (r04625 (i + 1)) - x (r04625 i)) (x m - x (r04625 i)) w < 0 := by
      nlinarith
    have hdet_neg : Minimality.Split.det3 (x (r04625 (i + 1)) - x (r04625 i)) (x m - x (r04625 i)) (-w) =
        -Minimality.Split.det3 (x (r04625 (i + 1)) - x (r04625 i)) (x m - x (r04625 i)) w := by
      simp only [Minimality.Split.det3, PiLp.neg_apply]; ring
    rw [hdet_neg]; linarith
  · left
    intro m i hma hmb
    have hch := hchain i m hma hmb
    exact pos_of_mul_pos_right hch hpos.le

/-- **`theta(1/2)` `Gen.FreeAny` & `IsRupert` bridge:** from `thetaHalfFacings`,
`Split.HiddenInTriangles`, and `Split.SplitRows`, derives `Gen.FreeAny x` and `IsRupert (univ.image x)`. -/
theorem thetaHalf_freeAny {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hfac : thetaHalfFacings x F)
    {w' : ℝ³} (hw' : w' = emb (frameE x 1 0 2 6) (thetaHalfView x) ∨ w' = -emb (frameE x 1 0 2 6) (thetaHalfView x))
    (hrim : Minimality.Split.StrictRimN x w' r04625)
    (hhid : Minimality.Split.HiddenInTriangles x w' r04625)
    (a c : ZMod 5) (σ : ℝ)
    (hrows : Minimality.Split.SplitRows (fun i => x (r04625 i)) w' a c σ)
    (hD : ⟪x (r04625 (a + 1)) - x (r04625 a), w'⟫ ≠ 0)
    (hnd : ⟪Minimality.Split.levelPoint (fun i => x (r04625 i)) w' a c - x (r04625 c),
      x (r04625 (a + 1)) - x (r04625 a)⟫ ≠ 0) :
    Gen.FreeAny x ∧ IsRupert (univ.image x) := by
  have hw0 : w' ≠ 0 := by
    have h0 := (thetaHalf_strictRim F hfac).1
    rcases hw' with rfl | rfl
    · exact h0
    · exact neg_ne_zero.mpr h0
  have hfree := Minimality.Split.freeAt_of_splitRows (by decide : 3 ≤ 5) x w' r04625 inj_r04625
    hrim hhid a c σ hrows hD hnd
  exact ⟨⟨w', hw0, hfree⟩, Minimality.Split.FreeAt.isRupert hw0 hfree⟩

/-- **`theta(1/2)` `IsRupert` bridge via `FrameMotionRows.isRupert_of_frameLexTilt_fac24`.** -/
theorem isRupert_of_thetaHalf {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (v₁ v₂ σ τ : Fin 3 → ℝ)
    (h : ∀ i : Fin 7, FrameLexTiltCert (frameY x 1 0 2 6) (frameGram x 1 0 2 6)
      (thetaHalfView x) v₁ v₂ σ τ (frameY x 1 0 2 6 i)) :
    IsRupert (univ.image x) :=
  isRupert_of_frameLexTilt_fac24 F (thetaHalfView x) v₁ v₂ σ τ h

end Minimality.G12Theta2
