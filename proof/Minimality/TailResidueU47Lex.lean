module

public import Minimality.TailResidueU47
public import Minimality.OffBandDepths
public import Minimality.TailLamPos

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
# S690: the `u47` letter, sharpened (L684a, L684b, L684c)

* L684a `u47_facings_of_tail`: on the tail part of the core-rest domain the facets `012, 025, 235` face away from
  `u47` (identity `phi_id`: `f₄(x₂) f₅(x₃) ⟪N_k, u47⟫ = ⟪N₅, u47⟫ (f_k(x₆) (f₄ x₃ - f₄ x₂) + f_k(x₃) f₄(x₂))` for every
  facet `k ∋ x₂`; `126` faces away by `u47_wall_facts`).
* L684b `u47_rows`: not Rupert + `LamD ≥ 0` give `zu₆ ≤ zu₀` (row `R4`) and `zu₆ ≤ zu₃` (row `R6`), since
  `p • u47 = -f₇(x₁) • ρ₄` in frame coordinates (`u47_frame`, `zu_pr`).
* L684c `alt4_lex`, `u47_lex`: with lex depths `(zu, ⟪x, x₀ - x₆⟫)` the rim `0.6.3.5` is lex-alternating at `u47`
  (from `C0536E` via `segLet_near`, zero-form branch), the `B` alternation dies at the pair `0, 6` by `R4`, so
  `z₆, z₅ <lex z₀, z₃` or one of the double ties `63, 35, 50`.
-/

namespace Minimality.TailResidueU47Lex

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.T24 Minimality.Frame
  Minimality.T24.ResidueRows Minimality.TailFlipFacet
  Minimality.TailWire Minimality.CoverOB1
  Minimality.TailSplit Minimality.TailK2Wire Minimality.TailK2Close Minimality.TailAssembly
open Filter Minimality.T24.Cell Minimality.TailLam2Split Minimality.TailR0Cells Minimality.TailResidueU47
  Minimality.T24.Corner Minimality.T24.TailCerts

variable {x : Fin 7 → ℝ³}

/-! ## L684a: the facings of `012, 025, 235` at `u47` -/

/-- **Identity (I_k)** for a facet `k` through `x₂` (multipliers of `lc684.py`). -/
theorem phi_id (F : S0xFac 9 s0x_S24 x) (k : Fin 9) (hk : F.f k (x 2) = 0) :
    F.f 4 (x 2) * F.f 5 (x 3) * ⟪F.N k, u47 x F⟫ =
      ⟪F.N 5, u47 x F⟫ * (F.f k (x 6) * (F.f 4 (x 3) - F.f 4 (x 2)) + F.f k (x 3) * F.f 4 (x 2)) := by
  rw [facet_u47 F k, facet_u47 F 5]
  have v : ∀ (t : Fin 9) (i : Fin 7), F.f t (x i) = (Yf x i 0 * (F.f t (x 0) - F.f t (x 1)) +
      Yf x i 1 * (F.f t (x 2) - F.f t (x 1)) + Yf x i 2 * (F.f t (x 6) - F.f t (x 1))) + F.f t (x 1) :=
    fun t i => sub_eq_iff_eq_add.1 (fac_eval_Yf F t i)
  have E4 := fac_eval_Yf F 4 4
  have E7 := fac_eval_Yf F 7 3
  have z40 := F.zero 4 0 (by decide)
  have z44 := F.zero 4 4 (by decide)
  have z46 := F.zero 4 6 (by decide)
  have z51 := F.zero 5 1 (by decide)
  have z52 := F.zero 5 2 (by decide)
  have z56 := F.zero 5 6 (by decide)
  have z72 := F.zero 7 2 (by decide)
  have z73 := F.zero 7 3 (by decide)
  have z76 := F.zero 7 6 (by decide)
  rw [z44, z40, z46] at E4
  rw [z73, z72, z76] at E7
  rw [v 4 3, v 5 3, v k 3, v 5 4, v 7 4, v k 4]
  simp only [z40, z46, z51, z52, z56, z72, z76, hk]
  linear_combination
    (-(F.f 5 (x 0) * F.f 7 (x 1) * F.f k (x 6) * (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1))) * E4 +
    (-(F.f 4 (x 2) * F.f 5 (x 0) * (F.f k (x 1) * (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1) -
      F.f k (x 6) * (Yf x 4 0 + Yf x 4 2 - 1)))) * E7

/-- **L684a:** on the tail part of the core-rest domain, `012`, `025` and `235` face away from `u47`. -/
theorem u47_facings_of_tail {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hdom : CoreRestDomain x F s t)
    (hT : Tail x) :
    ⟪F.N 0, u47 x F⟫ < 0 ∧ ⟪F.N 2, u47 x F⟫ < 0 ∧ ⟪F.N 6, u47 x F⟫ < 0 := by
  have C := tailCtx_of hdom hT
  obtain ⟨-, h5⟩ := u47_wall_facts hdom hT
  have hE := C.hE
  rw [F.inner_sub] at hE
  have n42 := F.neg 4 2 (by decide)
  have n53 := F.neg 5 3 (by decide)
  have hpos : 0 < F.f 4 (x 2) * F.f 5 (x 3) := mul_pos_of_neg_of_neg n42 n53
  have key : ∀ k : Fin 9, F.f k (x 2) = 0 →
      0 < F.f k (x 6) * (F.f 4 (x 3) - F.f 4 (x 2)) + F.f k (x 3) * F.f 4 (x 2) →
      ⟪F.N k, u47 x F⟫ < 0 := by
    intro k hk hX
    have hid := phi_id F k hk
    by_contra hc
    push Not at hc
    have h1 : 0 ≤ F.f 4 (x 2) * F.f 5 (x 3) * ⟪F.N k, u47 x F⟫ := mul_nonneg hpos.le hc
    have h2 := mul_neg_of_neg_of_pos h5 hX
    linarith
  refine ⟨key 0 (F.zero 0 2 (by decide)) ?_, key 2 (F.zero 2 2 (by decide)) ?_,
    key 6 (F.zero 6 2 (by decide)) ?_⟩
  · exact add_pos (mul_pos_of_neg_of_neg (F.neg 0 6 (by decide)) (by linarith))
      (mul_pos_of_neg_of_neg (F.neg 0 3 (by decide)) n42)
  · exact add_pos (mul_pos_of_neg_of_neg (F.neg 2 6 (by decide)) (by linarith))
      (mul_pos_of_neg_of_neg (F.neg 2 3 (by decide)) n42)
  · rw [F.zero 6 3 (by decide), zero_mul, add_zero]
    exact mul_pos_of_neg_of_neg (F.neg 6 6 (by decide)) (by linarith)

/-! ## L684b: the rows `R4`, `R6` at `u47` -/

/-- Frame form of the inner product of two point differences. -/
theorem inner_pr (hE : (frameE x 1 0 2 6).det ≠ 0) (i j k l : Fin 7) :
    ⟪x j - x i, x k - x l⟫ = OffBandDepths.pr (Gm x) (frameY x 1 0 2 6 k - frameY x 1 0 2 6 l)
      (frameY x 1 0 2 6 j - frameY x 1 0 2 6 i) := by
  rw [inner_frameGram x 1 0 2 6 hE j i k l]
  simp only [pairG, outerM, OffBandDepths.pr, Gm, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  ring

theorem pr_comm (u v : Fin 3 → ℝ) : OffBandDepths.pr (Gm x) u v = OffBandDepths.pr (Gm x) v u := by
  simp only [OffBandDepths.pr, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [OffBandDepths.Gm_s x 1 0, OffBandDepths.Gm_s x 2 0, OffBandDepths.Gm_s x 2 1]
  ring

/-- `p • u47 = -f₇(x₁) • ρ₄` in frame coordinates. -/
theorem u47_frame (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (H : Facts (frameY x 1 0 2 6) s t) :
    frameY x 1 0 2 6 3 0 • ((F.f 7 (x 6) - F.f 7 (x 4)) • (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0) +
      (F.f 7 (x 4) - F.f 7 (x 0)) • (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 6)) =
      (-F.f 7 (x 1)) • OffBandDepths.rho4 (frameY x 1 0 2 6) := by
  have e3 := fac_eval_Yf F 7 3
  have e4 := fac_eval_Yf F 7 4
  have z72 := F.zero 7 2 (by decide)
  have z73 := F.zero 7 3 (by decide)
  have z76 := F.zero 7 6 (by decide)
  rw [z73, z72, z76] at e3
  rw [z72, z76] at e4
  rw [z76]
  funext m
  fin_cases m
  · simp only [OffBandDepths.rho4, H.hY0, H.hY6, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
      Matrix.cons_val_zero, Fin.isValue, Fin.zero_eta]
    linear_combination Yf x 3 0 * e4
  · simp only [OffBandDepths.rho4, H.hY0, H.hY6, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.mk_one]
    linear_combination Yf x 4 1 * e3
  · simp only [OffBandDepths.rho4, H.hY0, H.hY6, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
      Matrix.cons_val, Fin.isValue, Fin.reduceFinMk]
    linear_combination (-Yf x 3 0) * e4 + (Yf x 4 0 + Yf x 4 2 - 1) * e3

/-- Depth differences at `u47` as `ρ₄` pairings. -/
theorem zu_pr (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (H : Facts (frameY x 1 0 2 6) s t) (i j : Fin 7) :
    frameY x 1 0 2 6 3 0 * (zu x F j - zu x F i) =
      -F.f 7 (x 1) * OffBandDepths.pr (Gm x) (OffBandDepths.rho4 (frameY x 1 0 2 6))
        (frameY x 1 0 2 6 j - frameY x 1 0 2 6 i) := by
  have hE := frameE_det_ne_of_fac F
  have e1 : zu x F j - zu x F i =
      (F.f 7 (x 6) - F.f 7 (x 4)) * OffBandDepths.pr (Gm x) (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0)
        (frameY x 1 0 2 6 j - frameY x 1 0 2 6 i) +
      (F.f 7 (x 4) - F.f 7 (x 0)) * OffBandDepths.pr (Gm x) (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 6)
        (frameY x 1 0 2 6 j - frameY x 1 0 2 6 i) := by
    simp only [zu, u47]
    rw [← inner_sub_left, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_pr hE,
      inner_pr hE]
  have e2 := congrArg (fun w => OffBandDepths.pr (Gm x) w (frameY x 1 0 2 6 j - frameY x 1 0 2 6 i))
    (u47_frame F H)
  rw [e1]
  simp only [OffBandDepths.pr, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul] at e2 ⊢
  linear_combination e2

/-- **L684b:** not Rupert and `0 ≤ LamD` give `zu₆ ≤ zu₀` (`R4`) and `zu₆ ≤ zu₃` (`R6`). -/
theorem u47_rows {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hdom : CoreRestDomain x F s t) (hT : Tail x)
    (hLD : 0 ≤ LamD (Yf x)) (hR : ¬ IsRupert (univ.image x)) :
    zu x F 6 ≤ zu x F 0 ∧ zu x F 6 ≤ zu x F 3 := by
  have C := tailCtx_of hdom hT
  have H : Facts (frameY x 1 0 2 6) s t := C.facts
  have hE := frameE_det_ne_of_fac F
  obtain ⟨E, hEp, hG, hnotE⟩ := OffBandDepths.gram_of_not_rupert hE hR
  obtain ⟨hw, -, -, -, hQ⟩ := OffBandDepths.guards H C.hq1 hLD
  have hR6 := OffBandDepths.r6_of_not_rupert_of_Q H hw C.hg hQ E hEp hnotE
  have hR4 := TailLamPos.r4_of_not_rupert_of_Q H hw C.hg hQ E hEp hnotE
  rw [hG] at hR6 hR4
  have hR4' : 0 ≤ OffBandDepths.pr (Gm x) (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 6)
      (OffBandDepths.rho4 (frameY x 1 0 2 6)) := hR4
  have hC1 : 0 < -F.f 7 (x 1) := neg_pos.2 (F.neg 7 1 (by decide))
  have k0 := zu_pr F H 6 0
  have k3 := zu_pr F H 6 3
  rw [pr_comm] at k0 k3
  have hp := H.p30
  constructor
  · have h : 0 ≤ frameY x 1 0 2 6 3 0 * (zu x F 0 - zu x F 6) := by
      rw [k0]; exact mul_nonneg hC1.le hR4'
    nlinarith
  · have h : 0 ≤ frameY x 1 0 2 6 3 0 * (zu x F 3 - zu x F 6) := by
      rw [k3]; exact mul_nonneg hC1.le hR6
    nlinarith

/-! ## L684c: the lex letter -/

/-- Tie-break depth `⟪x i, x₀ - x₆⟫` (the direction along the `046` wall away from its `236` end). -/
noncomputable def w06 (x : Fin 7 → ℝ³) (i : Fin 7) : ℝ := ⟪x i, x 0 - x 6⟫

/-- Lex order of the depths `(zu, w06)`. -/
def LexLt (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (i j : Fin 7) : Prop :=
  zu x F i < zu x F j ∨ (zu x F i = zu x F j ∧ w06 x i < w06 x j)

/-- Double tie of `i, j`: equal `zu` and equal `w06`. -/
def DTie (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (i j : Fin 7) : Prop :=
  zu x F i = zu x F j ∧ w06 x i = w06 x j

theorem lexTri (F : S0xFac 9 s0x_S24 x) (i j : Fin 7) (hd : ¬ DTie x F i j) :
    LexLt x F i j ∨ LexLt x F j i := by
  unfold LexLt
  unfold DTie at hd
  rcases lt_trichotomy (zu x F i) (zu x F j) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy (w06 x i) (w06 x j) with g | g | g
    · exact Or.inl (Or.inr ⟨h, g⟩)
    · exact absurd ⟨h, g⟩ hd
    · exact Or.inr (Or.inr ⟨h.symm, g⟩)
  · exact Or.inr (Or.inl h)

theorem lexLt_trans (F : S0xFac 9 s0x_S24 x) {i j k : Fin 7} (h1 : LexLt x F i j)
    (h2 : LexLt x F j k) : LexLt x F i k := by
  unfold LexLt at *
  rcases h1 with h1 | ⟨h1, g1⟩ <;> rcases h2 with h2 | ⟨h2, g2⟩
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, by linarith⟩

theorem lexLt_irrefl (F : S0xFac 9 s0x_S24 x) (i : Fin 7) : ¬ LexLt x F i i := by
  unfold LexLt
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

theorem lexLt_cyc (F : S0xFac 9 s0x_S24 x) {a b c d : Fin 7} :
    ¬ (LexLt x F a b ∧ LexLt x F b c ∧ LexLt x F c d ∧ LexLt x F d a) := by
  rintro ⟨h1, h2, h3, h4⟩
  exact lexLt_irrefl F a (lexLt_trans F (lexLt_trans F (lexLt_trans F h1 h2) h3) h4)

/-- The rim `0.6.3.5` of `cell0536` on `ZMod 4`. -/
def r0536 : ZMod 4 → Fin 7 := cell0536.r

theorem w06_lt (F : S0xFac 9 s0x_S24 x) : w06 x 6 < w06 x 0 := by
  have hne : x 0 - x 6 ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    have h1 := F.zero 2 0 (by decide)
    have h2 := F.neg 2 6 (by decide)
    rw [h] at h1
    linarith
  have h := real_inner_self_pos.2 hne
  rw [inner_sub_left] at h
  unfold w06
  linarith

/-- A lex-positive depth difference satisfies the `segLet_near` alternative on the `046` wall end. -/
theorem lexPos {a b u y0 y4 y6 : ℝ³}
    (h : ⟪a, u⟫ < ⟪b, u⟫ ∨ (⟪a, u⟫ = ⟪b, u⟫ ∧ ⟪a, y0 - y6⟫ < ⟪b, y0 - y6⟫)) :
    0 < ⟪b, u⟫ - ⟪a, u⟫ ∨
      (⟪b, u⟫ - ⟪a, u⟫ = 0 ∧ ⟪b, y4 - y0⟫ - ⟪a, y4 - y0⟫ < ⟪b, y4 - y6⟫ - ⟪a, y4 - y6⟫) := by
  rcases h with h | ⟨h1, h2⟩
  · left; linarith
  · right
    refine ⟨by linarith, ?_⟩
    simp only [inner_sub_right] at h2 ⊢
    linarith

macro "sysL_tac" : tactic =>
  `(tactic| (intro j; rcases zmod4_cases' j with hj | hj | hj | hj <;> subst hj <;>
    (try simp only [s680_z01, s680_z12, s680_z23, s680_z30]) <;>
    refine ⟨fun hh => ?_, fun hh => ?_⟩ <;>
    first | exact absurd hh (by decide) | assumption))

/-- **Lex `alt4`:** a 4-rim with no sign system for a relation `lt` (comparable on consecutive corners)
alternates. -/
theorem alt4_lex (lt : ZMod 4 → ZMod 4 → Prop)
    (h : ∀ (i0 : ZMod 4) (L : ℕ), ¬ ∀ j : ZMod 4,
      ((j - i0).val < L → lt j (j + 1)) ∧ (¬ (j - i0).val < L → lt (j + 1) j))
    (hc : ¬ (lt 0 1 ∧ lt 1 2 ∧ lt 2 3 ∧ lt 3 0)) (hc' : ¬ (lt 0 3 ∧ lt 3 2 ∧ lt 2 1 ∧ lt 1 0))
    (h01 : lt 0 1 ∨ lt 1 0) (h12 : lt 1 2 ∨ lt 2 1) (h23 : lt 2 3 ∨ lt 3 2) (h30 : lt 3 0 ∨ lt 0 3) :
    (lt 1 0 ∧ lt 1 2 ∧ lt 3 0 ∧ lt 3 2) ∨ (lt 0 1 ∧ lt 2 1 ∧ lt 0 3 ∧ lt 2 3) := by
  rcases h01 with a | a <;> rcases h12 with b | b <;> rcases h23 with c | c <;>
    rcases h30 with d | d <;>
    first
    | (left; exact ⟨by assumption, by assumption, by assumption, by assumption⟩)
    | (right; exact ⟨by assumption, by assumption, by assumption, by assumption⟩)
    | (exfalso; exact hc ⟨by assumption, by assumption, by assumption, by assumption⟩)
    | (exfalso; exact hc' ⟨by assumption, by assumption, by assumption, by assumption⟩)
    | (exfalso; apply h 0 1; sysL_tac)
    | (exfalso; apply h 0 2; sysL_tac)
    | (exfalso; apply h 0 3; sysL_tac)
    | (exfalso; apply h 1 1; sysL_tac)
    | (exfalso; apply h 1 2; sysL_tac)
    | (exfalso; apply h 1 3; sysL_tac)
    | (exfalso; apply h 2 1; sysL_tac)
    | (exfalso; apply h 2 2; sysL_tac)
    | (exfalso; apply h 2 3; sysL_tac)
    | (exfalso; apply h 3 1; sysL_tac)
    | (exfalso; apply h 3 2; sysL_tac)
    | (exfalso; apply h 3 3; sysL_tac)

/-- **The sharpened `u47` letter:** `z₆, z₅ <lex z₀, z₃` (lex = `(zu, w06)`), or a double tie on `63`, `35`
or `50`. -/
def U47Open' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  (LexLt x F 6 0 ∧ LexLt x F 6 3 ∧ LexLt x F 5 0 ∧ LexLt x F 5 3) ∨
  DTie x F 6 3 ∨ DTie x F 3 5 ∨ DTie x F 5 0

/-- **L684c:** on the tail part of the core-rest domain with `0 ≤ LamD`, not Rupert gives `U47Open'`. -/
theorem u47_lex {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hdom : CoreRestDomain x F s t) (hT : Tail x)
    (hLD : 0 ≤ LamD (Yf x)) (hR : ¬ IsRupert (univ.image x)) : U47Open' x F := by
  have hE : C0536E x F := holeLeaf_c0536E hdom.2.1.1
  obtain ⟨hB, h5⟩ := u47_wall_facts hdom hT
  obtain ⟨h0, h2, h6⟩ := u47_facings_of_tail hdom hT
  obtain ⟨r60, -⟩ := u47_rows hdom hT hLD hR
  have hw := w06_lt F
  unfold U47Open'
  by_cases d1 : DTie x F 6 3
  · exact Or.inr (Or.inl d1)
  by_cases d2 : DTie x F 3 5
  · exact Or.inr (Or.inr (Or.inl d2))
  by_cases d3 : DTie x F 5 0
  · exact Or.inr (Or.inr (Or.inr d3))
  have hA : 0 < F.f 7 (x 6) - F.f 7 (x 4) := by
    rw [F.zero 7 6 (by decide)]; linarith [F.neg 7 4 (by decide)]
  have h7 : ⟪F.N 7, u47 x F⟫ = 0 := by rw [facet_u47]; ring
  have h7s : ⟪-F.N 7, x 4 - x 0⟫ < ⟪-F.N 7, x 4 - x 6⟫ := by
    rw [inner_neg_left, inner_neg_left, F.inner_sub, F.inner_sub, F.zero 7 6 (by decide)]
    linarith [F.neg 7 0 (by decide)]
  have hsys : ∀ (i0 : ZMod 4) (L : ℕ), ¬ ∀ j : ZMod 4,
      ((j - i0).val < L → LexLt x F (r0536 j) (r0536 (j + 1))) ∧
      (¬ (j - i0).val < L → LexLt x F (r0536 (j + 1)) (r0536 j)) := by
    intro i0 L hpos
    apply hE.1 i0 L
    apply segLet_near _ _ _ hA (sub_nonneg.2 hB)
    rintro (k | j)
    · fin_cases k
      · left; show 0 < ⟪-F.N 0, u47 x F⟫; rw [inner_neg_left]; linarith
      · left; show 0 < ⟪-F.N 2, u47 x F⟫; rw [inner_neg_left]; linarith
      · left; show 0 < ⟪-F.N 5, u47 x F⟫; rw [inner_neg_left]; linarith
      · left; show 0 < ⟪-F.N 6, u47 x F⟫; rw [inner_neg_left]; linarith
      · right
        show ⟪-F.N 7, u47 x F⟫ = 0 ∧ ⟪-F.N 7, x 4 - x 0⟫ < ⟪-F.N 7, x 4 - x 6⟫
        rw [inner_neg_left, h7, neg_zero]
        exact ⟨rfl, h7s⟩
    · show 0 < ⟪rForm (fun i => x (cell0536.r i)) i0 L j, u47 x F⟫ ∨
        (⟪rForm (fun i => x (cell0536.r i)) i0 L j, u47 x F⟫ = 0 ∧
          ⟪rForm (fun i => x (cell0536.r i)) i0 L j, x 4 - x 0⟫ <
            ⟪rForm (fun i => x (cell0536.r i)) i0 L j, x 4 - x 6⟫)
      unfold rForm
      split_ifs with hh
      · simp only [inner_sub_left]
        exact lexPos ((hpos j).1 hh)
      · simp only [inner_sub_left]
        exact lexPos ((hpos j).2 hh)
  rcases alt4_lex (fun a b => LexLt x F (r0536 a) (r0536 b)) hsys (lexLt_cyc F) (lexLt_cyc F)
      (lexTri F 0 6 (fun hd => by unfold DTie at hd; linarith [hd.2]))
      (lexTri F 6 3 d1) (lexTri F 3 5 d2) (lexTri F 5 0 d3) with hA' | hB'
  · exact Or.inl ⟨hA'.1, hA'.2.1, hA'.2.2.1, hA'.2.2.2⟩
  · exfalso
    have h06 : LexLt x F 0 6 := hB'.1
    rcases h06 with h | ⟨-, h⟩ <;> linarith

/-! ## The narrowed residue Prop -/

/-- `TailResidueRCoreOpen` with the extra hypothesis `U47Open' x F`. -/
def TailResidueRU47' : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ClassC x F → ¬ Q45HalfPred F → ¬ CellK2 x →
      0 ≤ LamD (Yf x) → Yf x 3 0 < Yf x 4 0 → Yf x 4 2 ≤ Yf x 3 2 → 0 ≤ Lam2 x →
      U47Open' x F → IsRupert (univ.image x)

theorem residueRU47_of' (h : TailResidueRU47') : TailResidueRCoreOpen := by
  intro x F s t hdom hT hc hq hK hL hp hc2 hL2
  by_contra hR
  exact hR (h x F s t hdom hT hc hq hK hL hp hc2 hL2 (u47_lex hdom hT hL hR))

end Minimality.TailResidueU47Lex
