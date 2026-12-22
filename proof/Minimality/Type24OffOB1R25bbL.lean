module

public import Minimality.Type24OffOB1BBM
public import Minimality.Type24OffOB1All11
public import Minimality.CSLCorner

/-!
# Type 24 off-`OB1`: the R25bb leftover corner letter set `R25bbLet` (job R25BBL)

nopert229 notes/R25BBL-SPEC.md, sections 4-5.  On the sector `u = N_T × ((x4 - x3) - mu (x5 - x0))`, `mu > 0`:
* `r25bbl_signs(_u)`, `r25bbl_alg`: the R25bb equations force facet 046 / 235 down, 346 with the sign of `Q`, 025 with the
  sign of `-Q`, depths `4 < 3` and `5 < 0`, and `Q ≠ 0` (the rectangle `0 4 3 5` has no same-sign sector);
* `R25bbLet_A5` (facet 126, rim 2 6 4 3) and `R25bbLet_A7` (facet 236, rim 0 6 2 5), cells `r25bbl_fcv_A5` / `r25bbl_fcv_A7`
  via `faceChordView_of_rimCert`; `r25bbl_A5_of_R25bb` / `r25bbl_A7_of_R25bb` reduce them to the letters still only
  sampled (spec section 0).
-/

@[expose] public section

/-!
# R25bbL: the corner letter set of R25bb and its two face-chord cells (job R25BBL-LEAN)
nopert229 notes/R25BBL-SPEC.md sections 4 and 5.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Topology
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Sym
open Minimality.RimFromSigns Minimality.T24.Q45

namespace Minimality.T24.OSpec

open Minimality.T24.Mer

variable {x : Fin 7 → ℝ³}

theorem r25bbl_su4 {z : ZMod 4 → ℝ} (hinj : Function.Injective z)
    (hp : ∃ p : ZMod 4, z (p - 1) < z p ∧ z (p + 1) < z p ∧
      (z (p + 2) < z (p + 1) ∨ z (p + 2) < z (p + 3))) :
    StrictUnimodal z := by
  refine ⟨fun i => fun heq => ?_, ?_⟩
  · have := hinj heq
    have h1 : (1 : ZMod 4) ≠ 0 := by decide
    exact h1 (by linear_combination -this)
  · obtain ⟨p, hp1, hp2, hp3⟩ := hp
    have hfilt : (univ.filter fun i : ZMod 4 => z (i - 1) < z i ∧ z (i + 1) < z i) = {p} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hi1, hi2⟩
        have hdiff : i - p = 0 ∨ i - p = 1 ∨ i - p = 2 ∨ i - p = 3 := by
          generalize i - p = d
          fin_cases d
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        rcases hdiff with hd | hd | hd | hd
        · exact sub_eq_zero.mp hd
        · exfalso
          have hip : i = p + 1 := eq_add_of_sub_eq' hd
          rw [hip, add_sub_cancel_right] at hi1
          linarith
        · exfalso
          have hip : i = p + 2 := eq_add_of_sub_eq' hd
          rw [hip] at hi1 hi2
          rw [add_sub_assoc, show (2 - 1 : ZMod 4) = 1 by decide] at hi1
          rw [add_assoc, show (2 + 1 : ZMod 4) = 3 by decide] at hi2
          rcases hp3 with hlt | hlt <;> linarith
        · exfalso
          have hip : i = p + 3 := eq_add_of_sub_eq' hd
          rw [hip, add_assoc, show (3 + 1 : ZMod 4) = 0 by decide, add_zero] at hi2
          rw [sub_eq_add_neg, show (-1 : ZMod 4) = 3 by decide] at hp1
          linarith
      · rintro rfl
        exact ⟨hp1, hp2⟩
    rw [hfilt, card_singleton]

/-- `hoff A B W`: the far vertex `W` is off the line `A B` (Lemma H, three-way form). -/
def r25bbl_hoff (F : S0xFac 9 s0x_S24 x) (T : Fin 9) (A B W : Fin 7) : Prop :=
  ⟪F.N T, cross (x B - x A) (x W - x A)⟫ ≠ 0 ∨ ⟪x W - x A, x B - x A⟫ < 0 ∨
    ⟪x W - x B, x A - x B⟫ < 0

/-- A7 letters at a view `u` (T = 236). -/
def R25bbLetAt_A7 (F : S0xFac 9 s0x_S24 x) (u : ℝ³) : Prop :=
  ⟪F.N 4, u⟫ < 0 ∧ ⟪F.N 6, u⟫ < 0 ∧ ⟪F.N 8, u⟫ < 0 ∧ 0 < ⟪F.N 2, u⟫ ∧ ⟪F.N 3, u⟫ < 0 ∧
  0 < ⟪F.N 1, u⟫ ∧ ⟪F.N 5, u⟫ ≠ 0 ∧
  ⟪x 5, u⟫ < ⟪x 0, u⟫ ∧ ⟪x 0, u⟫ < ⟪x 2, u⟫ ∧ ⟪x 0, u⟫ < ⟪x 6, u⟫ ∧ ⟪x 2, u⟫ ≠ ⟪x 6, u⟫ ∧
  F.f 7 (x 0) < F.f 7 (x 5) ∧ r25bbl_hoff F 7 6 2 0

/-! ### Cell A5: facet 126, rim 2 6 4 3, chord 2 6 -/

def rimA7 : ZMod 4 → Fin 7 := ![0, 6, 2, 5]
def tnA7 : ZMod 4 → Fin 9 := ![4, 5, 6, 3]
def tpA7 : ZMod 4 → Fin 9 := ![1, 5, 2, 2]
def spA7 : ZMod 4 → Fin 9 := ![0, 1, 0, 6]

set_option synthInstance.maxSize 1024 in
theorem cert_A7 : Minimality.T24.Mer.RimCert 7 rimA7 1 tnA7 tpA7 spA7 := by decide

theorem r25bbl_fcv_A7_at (F : S0xFac 9 s0x_S24 x) (u : ℝ³) (hnu : ⟪F.N 7, u⟫ = 0)
    (hL : R25bbLetAt_A7 F u) : FaceChordView F 7 := by
  obtain ⟨h4, h6, h8, h2, h3, h1, h5, d50, d02, d06, d26, hf, hoff⟩ := hL
  have dp : 0 < ⟪F.N 8, u⟫ * ⟪F.N 6, u⟫ := mul_pos_of_neg_of_neg h8 h6
  have hmid := (chord_middle_iff_facet_signs F u 7 8 6 6 2 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hnu).2 dp
  have e0 : rimA7 0 = 0 := rfl
  have e1 : rimA7 1 = 6 := rfl
  have e2 : rimA7 2 = 2 := rfl
  have e3 : rimA7 3 = 5 := rfl
  have hinj : Function.Injective fun i : ZMod 4 => ⟪x (rimA7 i), u⟫ := by
    intro i j hij
    simp only at hij
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; simp only [e0, e1, e2, e3] at hij; first | linarith | exact d26 hij | exact d26 hij.symm)
  refine faceChordView_of_rimCert (k := 4) (by norm_num) F 7 u rimA7 1 tnA7 tpA7 spA7 cert_A7 hnu ?_
    h5 ?_ hinj (Or.inl ?_) ?_
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact ⟨h4, h1⟩
    · exact absurd rfl hi
    · exact ⟨h6, h2⟩
    · exact ⟨h3, h2⟩
  · intro q hq hqr
    have hq1 : q = 3 := by
      fin_cases q <;> first | rfl | exact absurd hq (by decide)  | exact (hqr 1 rfl).elim | exact (hqr 2 rfl).elim
    subst hq1
    exact hmid
  · by_cases hlt : ⟪x 2, u⟫ < ⟪x 6, u⟫
    · refine r25bbl_su4 hinj ⟨1, ?_, ?_, Or.inr ?_⟩
      · show ⟪x 0, u⟫ < ⟪x 6, u⟫
        exact d06
      · show ⟪x 2, u⟫ < ⟪x 6, u⟫
        exact hlt
      · show ⟪x 5, u⟫ < ⟪x 0, u⟫
        exact d50
    · have hlt' : ⟪x 6, u⟫ < ⟪x 2, u⟫ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm d26)
      refine r25bbl_su4 hinj ⟨2, ?_, ?_, Or.inr ?_⟩
      · show ⟪x 6, u⟫ < ⟪x 2, u⟫
        exact hlt'
      · show ⟪x 5, u⟫ < ⟪x 2, u⟫
        linarith
      · show ⟪x 0, u⟫ < ⟪x 6, u⟫
        exact d06
  · refine ⟨0, by decide, fun m hm hmr => ?_, hoff⟩
    fin_cases m <;> first | exact absurd rfl hm | exact absurd hmr (by decide) | exact hf

/-! ### Derived sub-lemmas (section 4): the Q split of the facet signs -/

theorem r25bbl_inner_comb2 (a b : ℝ³) (a1 b1 a2 b2 : ℝ) :
    ⟪a1 • a + b1 • b, a2 • a + b2 • b⟫ =
      a1 * a2 * ⟪a, a⟫ + (a1 * b2 + b1 * a2) * ⟪a, b⟫ + b1 * b2 * ⟪b, b⟫ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm a b]; ring

/-- Facet normal parallel to an edge: from the product form `par_id`. -/
theorem r25bbl_par_pos {d N : ℝ³} (hn : ⟪d, N⟫ < 0) (hd : 0 < ⟪d, d⟫)
    (h : ∀ y : ℝ³, ⟪y, d⟫ * ⟪d, N⟫ = ⟪d, d⟫ * ⟪y, N⟫) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ³, ⟪N, y⟫ = -c * ⟪y, d⟫ := by
  refine ⟨-⟪d, N⟫ / ⟪d, d⟫, div_pos (by linarith) hd, fun y => ?_⟩
  have := h y
  rw [real_inner_comm y N]
  field_simp
  linarith

end Minimality.T24.OSpec
