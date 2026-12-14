module

public import Minimality.ChainTails12
public import Minimality.G10Core3
public import Minimality.G10DUWire

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G11bCells: formalization of Carbon A382 sec. 1 (hand): cells T1 / T2 of `ChainTailG11b_rem7`.

Scratch file (module).  View P at `t4` is the lex view `(w7 t4, eps (E1 - E2), -(E1 + E2))`, rim `0-5-3-6`.
CORRECTION to A382 sec. 1: the rim `0-6-3-5` needs `t4 <= t6` and `N3 . w7(t4) > 0`; for `t6 < t4` the rim of
view P is `0-6-2-5` (sampled: `f6x = +` rows of g11g12 all have `U74x:0526`), where `not S1` does not decide
unimodality; and level-0 ties `z0 = z5`, `z3 = z5` are not closed by the fixed lex tilt.
-/

namespace Minimality.G11bCells

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.W7Line Minimality.W6Circle
  Minimality.W6Views Minimality.G10DUWire Minimality.G10Core1 Minimality.G10Core2
  Minimality.G10Core3
open Minimality.T24.Kenobi Minimality.T24.Z0 Minimality.T24.ChamberAssembly
open Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain
open Minimality.ChainTails Minimality.ChainTails2 Minimality.ChainTails3 Minimality.ChainTails4
open Minimality.ChainTails5 Minimality.ChainTails6 Minimality.ChainTails7 Minimality.ChainTails8
open Minimality.ChainTails10 Minimality.ChainTails12
open Minimality.MuReciprocal Minimality.ChainTails9
open Minimality.RimBridge24

variable {x : Fin 7 → ℝ³}

/-- `S1G11b x` (A382): at `u0 = w7(t4) ~ N7 x N4`, vertex 5 is strictly below both 0 and 3 (level 0). -/
def S1G11b (x : Fin 7 → ℝ³) : Prop :=
  zt x (t4 x) 5 < zt x (t4 x) 0 ∧ zt x (t4 x) 5 < zt x (t4 x) 3

/-- The sub-cell of `not S1G11b x` that the rim `0-5-3-6` at `w7(t4)` closes: `t4 <= t6`, `N3 . w7(t4) > 0`, and a
strict level-0 inequality `z0 < z5` or `z3 < z5`. -/
def Acov (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  t4 x ≤ t6 x ∧ 0 < ⟪F.N 3, w7 x (t4 x)⟫ ∧
    (zt x (t4 x) 0 < zt x (t4 x) 5 ∨ zt x (t4 x) 3 < zt x (t4 x) 5)

private theorem det3_revG (p q : ℝ³) (u v : ℝ³) :
    Minimality.det3 (p - q) u v = -Minimality.det3 (q - p) u v := by
  rw [← neg_sub q p, det3_neg_left]

macro "edgeTacG " E:term : tactic => `(tactic|
  first
  | linarith [$E]
  | (rw [det3_perm23]; linarith [$E])
  | (rw [det3_revG]; linarith [$E])
  | (rw [det3_revG, det3_perm23]; linarith [$E]))

private theorem r0536_inj'' : Function.Injective (![0, 5, 3, 6] : ZMod 4 → Fin 7) := by decide

/-- Rim bridge `0-5-3-6` at `(w7 t, eps (E1 - E2), -(E1 + E2))`, `eps < 0`, `0 < t <= min (t4, t6)`, `N3 > 0`:
Rupert as soon as `z6 < z0` and (`z0 < z5` or `z3 < z5`) at level 0. -/
theorem isRupert_rim0536_P (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε t : ℝ} (hε : ε < 0)
    (ht0 : 0 < t) (ht4 : t ≤ t4 x) (ht6 : t ≤ t6 x) (hN3 : 0 < ⟪F.N 3, w7 x t⟫)
    (hz6 : zt x t 6 < zt x t 0) (hS : zt x t 0 < zt x t 5 ∨ zt x t 3 < zt x t 5) :
    IsRupert (univ.image x) := by
  have ht2 : t ≤ t2 x := le_trans ht4 (t4_le_t2 hC)
  have ht8 : t < t8 x := lt_of_le_of_lt ht6 (t6_lt_t8 F)
  have hN8 : 0 < ⟪F.N 8, w7 x t⟫ := w7_f8_pos F ht8
  have hN1 : ⟪F.N 1, w7 x t⟫ < 0 := w7_f1_neg F ht0
  have hN2 : LexPos3 (-⟪F.N 2, w7 x t⟫) (-⟪F.N 2, w7v1 x ε⟫) (-⟪F.N 2, -(w7v2 x)⟫) := by
    rcases lt_or_eq_of_le ht2 with h | h
    · exact lexdn_gen F _ _ _ (w7_f2_neg F hC h)
    · apply lexdn_le; right
      refine ⟨by rw [h]; exact w7_f2_t2 F hC, ?_⟩
      rw [v1_inner, F.zero 2 2 (by decide)]
      have := F.neg 2 6 (by decide)
      nlinarith
  have hN6 : LexPos3 (-⟪F.N 6, w7 x t⟫) (-⟪F.N 6, w7v1 x ε⟫) (-⟪F.N 6, -(w7v2 x)⟫) := by
    rcases lt_or_eq_of_le ht6 with h | h
    · exact lexdn_gen F _ _ _ (w7_f6_neg F h)
    · apply lexdn_le; right
      refine ⟨by rw [w7_f6, h]; ring, ?_⟩
      rw [v1_inner, F.zero 6 2 (by decide)]
      have := F.neg 6 6 (by decide)
      nlinarith
  have hN4 : LexPos3 ⟪F.N 4, w7 x t⟫ ⟪F.N 4, w7v1 x ε⟫ ⟪F.N 4, -(w7v2 x)⟫ := by
    rcases lt_or_eq_of_le ht4 with h | h
    · exact lexup_gen F _ _ _ (w7_f4_pos F hC h)
    · apply lexup_le; right
      refine ⟨by rw [h]; exact w7_f4_t4 F hC, ?_⟩
      rw [v1_inner, F.zero 4 6 (by decide)]
      have := F.neg 4 2 (by decide)
      nlinarith
  refine rimAny F (w7 x t) (w7v1 x ε) (-(w7v2 x)) (w7_ne_zero F hN3) (by decide : 3 ≤ 4)
    ![0, 5, 3, 6] r0536_inj'' ![2, 6, 7, 1] ![3, 3, 8, 4]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
    (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · show (orientSign x) * Minimality.det3 (x 5 - x 0) (F.N 2) (F.N 3) < 0
      edgeTacG (edge05_23 F)
    · show (orientSign x) * Minimality.det3 (x 3 - x 5) (F.N 6) (F.N 3) < 0
      edgeTacG (edge35_36 F)
    · show (orientSign x) * Minimality.det3 (x 6 - x 3) (F.N 7) (F.N 8) < 0
      edgeTacG (edge36_78 F)
    · show (orientSign x) * Minimality.det3 (x 0 - x 6) (F.N 1) (F.N 4) < 0
      edgeTacG (edge06_14 F)
  · intro i; fin_cases i
    · exact hN2
    · exact hN6
    · exact lexdn_n7n F ε t
    · exact lexdn_gen F _ _ _ hN1
  · intro i; fin_cases i
    · exact lexup_gen F _ _ _ hN3
    · exact lexup_gen F _ _ _ hN3
    · exact lexup_gen F _ _ _ hN8
    · exact hN4
  · set f : ZMod 4 → Lex (ℝ × Lex (ℝ × ℝ)) :=
      fun i => zlw2 x ε t ((![0, 5, 3, 6] : ZMod 4 → Fin 7) i) with hf
    have hinj : Function.Injective f := fun i j hij => by
      by_contra hne
      exact zlw2_ne F hε.ne t (fun h => hne (r0536_inj'' h)) hij
    have hn : NoTwoMaxC f := by
      apply noTwoMaxC4
      rintro (⟨a1, a2, a3, a4⟩ | ⟨b1, b2, b3, b4⟩)
      · have a2' : zlw2 x ε t 5 < zlw2 x ε t 0 := a2
        have a4' : zlw2 x ε t 5 < zlw2 x ε t 3 := a4
        have e1 := zt_le_of_zlw2_lt a2'
        have e2 := zt_le_of_zlw2_lt a4'
        rcases hS with h | h <;> linarith
      · have b3' : zlw2 x ε t 0 < zlw2 x ε t 6 := b3
        have e := zt_le_of_zlw2_lt b3'
        linarith
    obtain ⟨p, hp⟩ := uni_of_noTwoMax (by decide) f hinj hn
    refine ⟨p, fun i hi => ?_⟩
    rcases hp i hi with h | h
    · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h)
    · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h)

/-- **View P cell (A382 sec. 1, corrected).**  On `BoxL2 /\ BoxR2` (so `z6 < z0` at `t4`, `[ID-W7-06]`), the rim
`0-5-3-6` at `w7(t4)` closes `Acov x F`. -/
theorem cellViewP (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x) (hL2 : BoxL2 x F)
    (hR2 : BoxR2 x F) (hA : Acov x F) : IsRupert (univ.image x) :=
  isRupert_rim0536_P F hC (ε := -1) (by norm_num) (t4_pos hC) le_rfl hA.1 hA.2.1
    (w7_z06_pos F hL2 hR2 hO hC (t4_pos hC).le (le_trans (t4_le_t2 hC) (t2_lt_o3 hC).le)) hA.2.2

/-- `BoxL2 x F` gives `BoxR2` at the mirror point. -/
theorem boxR2_mirror (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x) (hL2 : BoxL2 x F) :
    BoxR2 (x ∘ pi24) (sym24 F) := by
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hC' : CbarIn (x ∘ pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).2 hC
  refine (boxR2_iff_omega3 (sym24 F) hO' hC').2 ?_
  have h := (boxL2_iff_omega3 F hO hC).1 hL2
  rw [omega3_comp_pi24]
  exact h

/-! ### The three statements (verbatim piece hypotheses) -/

/-- T3 cell: piece hypotheses, `S1G11b x`, `S1G11b (mirror)`: Rupert. -/
def G11bT3 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    BoxL2 x F → BoxR2 x F →
    (LC012Tie x F ∨ LC012BoxL2Fail x F) →
    (LC012Tie (x ∘ pi24) (sym24 F) ∨ LC012BoxL2Fail (x ∘ pi24) (sym24 F)) →
    (LC126Fail x F ∨ LC126Tie x F) →
    (⟪F.N 7, V025 x⟫ < 0 ∨ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0) →
    Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) →
    (0 < ⟪F.N 5, V025 x⟫ ∨ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫) →
    ((0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧ ⟪F.N 7, V025 x⟫ < 0 ∧
      (LC025Tie x F ∨ (0 < ⟪F.N 4, V025 x⟫ ∧ ⟪F.N 6, V025 x⟫ < 0 ∧ LC025Down7Fail x F)) ∧
      ((c1_025 x < 0 ∧ 0 < S5_num x ∧ (LC012Tie x F ∨ LC012BoxL2Fail_noM12 x F)) ∨
       (c2_025 x < 0 ∧ 0 < S4'_num x ∧
         (LC012Tie (x ∘ pi24) (sym24 F) ∨ LC012BoxL2Fail_noM12 (x ∘ pi24) (sym24 F))) ∨
       LC025Tie x F)) ∨
     (0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧
      ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
      (LC025Tie (x ∘ pi24) (sym24 F) ∨
        (0 < ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ ∧ ⟪(sym24 F).N 6, V025 (x ∘ pi24)⟫ < 0 ∧
         LC025Down7Fail (x ∘ pi24) (sym24 F))) ∧
      ((c1_025 (x ∘ pi24) < 0 ∧ 0 < S4'_num x ∧
         (LC012Tie (x ∘ pi24) (sym24 F) ∨ LC012BoxL2Fail_noM12 (x ∘ pi24) (sym24 F))) ∨
       (c2_025 (x ∘ pi24) < 0 ∧ 0 < S5_num x ∧ (LC012Tie x F ∨ LC012BoxL2Fail_noM12 x F)) ∨
       LC025Tie (x ∘ pi24) (sym24 F)))) →
    S1G11b x → S1G11b (x ∘ pi24) → IsRupert (univ.image x)

/-- ISOLATED residue at `x`: `not S1G11b x` outside `Acov x F` (i.e. `t6 < t4`, or `N3 . w7(t4) <= 0`, or a
level-0 tie `z0 = z5` / `z3 = z5`). -/
def G11bResX : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    BoxL2 x F → BoxR2 x F →
    (LC012Tie x F ∨ LC012BoxL2Fail x F) →
    (LC012Tie (x ∘ pi24) (sym24 F) ∨ LC012BoxL2Fail (x ∘ pi24) (sym24 F)) →
    (LC126Fail x F ∨ LC126Tie x F) →
    (⟪F.N 7, V025 x⟫ < 0 ∨ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0) →
    Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) →
    (0 < ⟪F.N 5, V025 x⟫ ∨ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫) →
    ((0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧ ⟪F.N 7, V025 x⟫ < 0 ∧
      (LC025Tie x F ∨ (0 < ⟪F.N 4, V025 x⟫ ∧ ⟪F.N 6, V025 x⟫ < 0 ∧ LC025Down7Fail x F)) ∧
      ((c1_025 x < 0 ∧ 0 < S5_num x ∧ (LC012Tie x F ∨ LC012BoxL2Fail_noM12 x F)) ∨
       (c2_025 x < 0 ∧ 0 < S4'_num x ∧
         (LC012Tie (x ∘ pi24) (sym24 F) ∨ LC012BoxL2Fail_noM12 (x ∘ pi24) (sym24 F))) ∨
       LC025Tie x F)) ∨
     (0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧
      ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
      (LC025Tie (x ∘ pi24) (sym24 F) ∨
        (0 < ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ ∧ ⟪(sym24 F).N 6, V025 (x ∘ pi24)⟫ < 0 ∧
         LC025Down7Fail (x ∘ pi24) (sym24 F))) ∧
      ((c1_025 (x ∘ pi24) < 0 ∧ 0 < S4'_num x ∧
         (LC012Tie (x ∘ pi24) (sym24 F) ∨ LC012BoxL2Fail_noM12 (x ∘ pi24) (sym24 F))) ∨
       (c2_025 (x ∘ pi24) < 0 ∧ 0 < S5_num x ∧ (LC012Tie x F ∨ LC012BoxL2Fail_noM12 x F)) ∨
       LC025Tie (x ∘ pi24) (sym24 F)))) →
    ¬ S1G11b x → ¬ Acov x F → IsRupert (univ.image x)

/-- ISOLATED residue at the mirror: `not S1G11b (mirror)` outside `Acov (mirror)`. -/
def G11bResM : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    BoxL2 x F → BoxR2 x F →
    (LC012Tie x F ∨ LC012BoxL2Fail x F) →
    (LC012Tie (x ∘ pi24) (sym24 F) ∨ LC012BoxL2Fail (x ∘ pi24) (sym24 F)) →
    (LC126Fail x F ∨ LC126Tie x F) →
    (⟪F.N 7, V025 x⟫ < 0 ∨ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0) →
    Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) →
    (0 < ⟪F.N 5, V025 x⟫ ∨ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫) →
    ((0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧ ⟪F.N 7, V025 x⟫ < 0 ∧
      (LC025Tie x F ∨ (0 < ⟪F.N 4, V025 x⟫ ∧ ⟪F.N 6, V025 x⟫ < 0 ∧ LC025Down7Fail x F)) ∧
      ((c1_025 x < 0 ∧ 0 < S5_num x ∧ (LC012Tie x F ∨ LC012BoxL2Fail_noM12 x F)) ∨
       (c2_025 x < 0 ∧ 0 < S4'_num x ∧
         (LC012Tie (x ∘ pi24) (sym24 F) ∨ LC012BoxL2Fail_noM12 (x ∘ pi24) (sym24 F))) ∨
       LC025Tie x F)) ∨
     (0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧
      ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
      (LC025Tie (x ∘ pi24) (sym24 F) ∨
        (0 < ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ ∧ ⟪(sym24 F).N 6, V025 (x ∘ pi24)⟫ < 0 ∧
         LC025Down7Fail (x ∘ pi24) (sym24 F))) ∧
      ((c1_025 (x ∘ pi24) < 0 ∧ 0 < S4'_num x ∧
         (LC012Tie (x ∘ pi24) (sym24 F) ∨ LC012BoxL2Fail_noM12 (x ∘ pi24) (sym24 F))) ∨
       (c2_025 (x ∘ pi24) < 0 ∧ 0 < S5_num x ∧ (LC012Tie x F ∨ LC012BoxL2Fail_noM12 x F)) ∨
       LC025Tie (x ∘ pi24) (sym24 F)))) →
    ¬ S1G11b (x ∘ pi24) → ¬ Acov (x ∘ pi24) (sym24 F) → IsRupert (univ.image x)

/-- `ChainTailG11b_rem7` from the T3 cell and the two isolated residues. -/
theorem chainTailG11b_rem7_of_T3 (h3 : G11bT3) (hX : G11bResX) (hM : G11bResM) :
    ChainTailG11b_rem7 := by
  intro x F s t hCR hFC' hL2 hR2 h012 h012' h126 hDown hCb h5pos hdisj
  have hR := notRupert_of_coreRest hCR
  have hO : OB1 x := hCR.1
  have hC : CbarIn x := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hC' : CbarIn (x ∘ pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).2 hC
  apply hR
  by_cases h1 : S1G11b x
  · by_cases h2 : S1G11b (x ∘ pi24)
    · exact h3 x F s t hCR hFC' hL2 hR2 h012 h012' h126 hDown hCb h5pos hdisj h1 h2
    · by_cases hA : Acov (x ∘ pi24) (sym24 F)
      · exact isRupert_of_comp_pi24
          (cellViewP (sym24 F) hO' hC' hR2 (boxR2_mirror F hO hC hL2) hA)
      · exact hM x F s t hCR hFC' hL2 hR2 h012 h012' h126 hDown hCb h5pos hdisj h2 hA
  · by_cases hA : Acov x F
    · exact cellViewP F hO hC hL2 hR2 hA
    · exact hX x F s t hCR hFC' hL2 hR2 h012 h012' h126 hDown hCb h5pos hdisj h1 hA

end Minimality.G11bCells
