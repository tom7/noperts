module

public import Minimality.TailFacetTieN17

@[expose] public section

/-!
# TailFacetTieN17b: A297 §2 Theorem 2 (two-rim N1/N7 closure on `r = 1, c ≤ 1`)

Sharpens `TailFacetTieN17.n17_rim` to both signs of `f3 = ⟪F.N 3, wN x o3⟫`:
* when `0 < f3`, uses the `0-5-3-6` rim (`c0536`) unless `F1a ∨ F1b`;
* when `f3 < 0`, uses the `0-4-3-6` rim (`c0436`) together with `hz4 : ⟪x 0, wN x o3⟫ < ⟪x 4, wN x o3⟫`
  unless `F2`.
* `f3 = 0` is included in `N17Exc`: when `⟪F.N 3, wN x o3⟫ = 0`, `F.N 1`, `F.N 7`, `F.N 3` are
  positively dependent whenever `F.f 3 (x 2) / F.f 3 (x 1) < (o3 + 1) / o3`, so `0345` cannot
  in general be tilted down simultaneously with `016` and `236`.

Note: `hz4` (`0 < ⟪x 4 - x 0, wN x o3⟫`) is false on `(YCham, r = 1, 1 < q, c ≤ 1)` alone without
the `h04 : ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫` / `z4_gt_z0` cone hypothesis (e.g. `o3 = 1/2`,
`o4 = 3`, `B = 1/10`, `c = 1`, `a = 3/10`, `G = I` gives `⟪x 4 - x 0, wN x o3⟫ = -1/5 < 0`), so
`hz4` is taken as an explicit hypothesis in `n17_rim2`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.TailFacetTieN17b

open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24
  Minimality.TailFacetTieWeak Minimality.TailFacetTieZ Minimality.TailFacetTieRes
  Minimality.Frame Minimality.TailFacetTieTau Minimality.TailFacetTieCS
  Minimality.TailFacetTieN17 Minimality.TailK2Close Minimality.ResidueRWindow Minimality.LexCell

variable {x : Fin 7 → ℝ³} {s t o3 o4 o5 : ℝ}

def F1a (x : Fin 7 → ℝ³) (o3 : ℝ) : Prop :=
  ⟪x 0, wN x o3⟫ ≤ ⟪x 5, wN x o3⟫ ∧ ⟪x 0, wN x o3⟫ ≤ ⟪x 6, wN x o3⟫ ∧
    ⟪x 3, wN x o3⟫ ≤ ⟪x 5, wN x o3⟫ ∧ ⟪x 3, wN x o3⟫ ≤ ⟪x 6, wN x o3⟫

def F1b (x : Fin 7 → ℝ³) (o3 : ℝ) : Prop :=
  ⟪x 5, wN x o3⟫ ≤ ⟪x 0, wN x o3⟫ ∧ ⟪x 5, wN x o3⟫ ≤ ⟪x 3, wN x o3⟫ ∧
    ⟪x 6, wN x o3⟫ ≤ ⟪x 0, wN x o3⟫ ∧ ⟪x 6, wN x o3⟫ ≤ ⟪x 3, wN x o3⟫

def F2 (x : Fin 7 → ℝ³) (o3 : ℝ) : Prop :=
  ⟪x 0, wN x o3⟫ ≤ ⟪x 4, wN x o3⟫ ∧ ⟪x 0, wN x o3⟫ ≤ ⟪x 6, wN x o3⟫ ∧
    ⟪x 3, wN x o3⟫ ≤ ⟪x 4, wN x o3⟫ ∧ ⟪x 3, wN x o3⟫ ≤ ⟪x 6, wN x o3⟫

def N17Exc (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (o3 : ℝ) : Prop :=
  (0 < ⟪F.N 3, wN x o3⟫ ∧ (F1a x o3 ∨ F1b x o3)) ∨
    ⟪F.N 3, wN x o3⟫ = 0 ∨
    (⟪F.N 3, wN x o3⟫ < 0 ∧ F2 x o3)

def c0436 : ZMod 4 → Fin 7 := ![0, 4, 3, 6]

theorem c0436_inj : Function.Injective c0436 := by decide

theorem cyc0436 : S0xCycUD s0x_S24 c0436 {4, 8} {0, 1, 2, 3, 5, 6, 7} := by decide

private theorem lexClause_of_not_le4 {a b c d : ℝ³} {w d1 d2 : ℝ³}
    (hnot : ¬ (⟪a, w⟫ ≤ ⟪c, w⟫ ∧ ⟪a, w⟫ ≤ ⟪d, w⟫ ∧ ⟪b, w⟫ ≤ ⟪c, w⟫ ∧ ⟪b, w⟫ ≤ ⟪d, w⟫)) :
    Minimality.GenQuad.LexClause a b c d w d1 d2 := by
  by_cases hac : ⟪c, w⟫ < ⟪a, w⟫
  · exact Or.inl (Or.inl (sub_pos.2 hac))
  by_cases had : ⟪d, w⟫ < ⟪a, w⟫
  · exact Or.inr (Or.inl (Or.inl (sub_pos.2 had)))
  by_cases hbc : ⟪c, w⟫ < ⟪b, w⟫
  · exact Or.inr (Or.inr (Or.inl (Or.inl (sub_pos.2 hbc))))
  by_cases hbd : ⟪d, w⟫ < ⟪b, w⟫
  · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_pos.2 hbd))))
  exfalso
  exact hnot ⟨not_lt.1 hac, not_lt.1 had, not_lt.1 hbc, not_lt.1 hbd⟩

/-- **A297 §2 Theorem 2 (`n17_rim2`):** complete two-rim N1/N7 closure on `r = 1, c ≤ 1`. -/
theorem n17_rim2 (F : S0xFac 9 s0x_S24 x) (h : YCham x s t o3 o4 o5) (hr : Yf x 3 2 = 1)
    (hq1 : 1 < Yf x 3 1) (hc : Yf x 4 2 ≤ 1)
    (hz4 : ⟪x 0, wN x o3⟫ < ⟪x 4, wN x o3⟫) (hne : ¬ N17Exc x F o3) :
    Gen.LexAny F := by
  have f0 := w_f0 F h.po3
  have f1 := w_f1 (o3 := o3) F
  have f2 := w_f2 F h
  have f4 := w_f4 F h.po3
  have f5 := w_f5 (o3 := o3) F
  have f6 := w_f6 F h hr hq1
  have f7 := w_f7 F h hr
  have f8 := w_f8 F h hr hc
  have dn1 : LexPos3 (-⟪F.N 1, wN x o3⟫) (-⟪F.N 1, x 4 - x 6⟫) (-⟪F.N 1, x 1 - x 6⟫) := by
    right
    refine ⟨by rw [f1, neg_zero], Or.inl ?_⟩
    rw [F.inner_sub, F.zero 1 6 (by decide)]
    linarith [F.neg 1 4 (by decide)]
  have dn7 : LexPos3 (-⟪F.N 7, wN x o3⟫) (-⟪F.N 7, x 4 - x 6⟫) (-⟪F.N 7, x 1 - x 6⟫) := by
    right
    refine ⟨by rw [f7, neg_zero], Or.inl ?_⟩
    rw [F.inner_sub, F.zero 7 6 (by decide)]
    linarith [F.neg 7 4 (by decide)]
  by_cases hf3 : 0 < ⟪F.N 3, wN x o3⟫
  · have hnotA : ¬ F1a x o3 := fun ha => hne (Or.inl ⟨hf3, Or.inl ha⟩)
    have hnotB : ¬ F1b x o3 := fun hb => hne (Or.inl ⟨hf3, Or.inr hb⟩)
    exact closeW_k4 F c0536_inj cyc0536 (wN x o3) (x 4 - x 6) (x 1 - x 6)
      (fun k hk => by
        fin_cases k <;> simp at hk
        · exact Or.inl hf3
        · exact Or.inl f4
        · exact Or.inl f8)
      (fun k hk => by
        fin_cases k <;> simp at hk
        · exact Or.inl (neg_pos.2 f0)
        · exact dn1
        · exact Or.inl (neg_pos.2 f2)
        · exact Or.inl (neg_pos.2 f5)
        · exact Or.inl (neg_pos.2 f6)
        · exact dn7)
      (lexClause_of_not_le4 hnotB)
      (lexClause_of_not_le4 hnotA)
  · have hf3le : ⟪F.N 3, wN x o3⟫ ≤ 0 := not_lt.1 hf3
    have hf3ne : ⟪F.N 3, wN x o3⟫ ≠ 0 := fun h0 => hne (Or.inr (Or.inl h0))
    have hf3lt : ⟪F.N 3, wN x o3⟫ < 0 := lt_of_le_of_ne hf3le hf3ne
    have hnot2 : ¬ F2 x o3 := fun h2 => hne (Or.inr (Or.inr ⟨hf3lt, h2⟩))
    have hA4 : Minimality.GenQuad.LexClause (x 4) (x 6) (x 0) (x 3) (wN x o3) (x 4 - x 6) (x 1 - x 6) :=
      Or.inl (Or.inl (sub_pos.2 hz4))
    exact closeW_k4 F c0436_inj cyc0436 (wN x o3) (x 4 - x 6) (x 1 - x 6)
      (fun k hk => by
        fin_cases k <;> simp at hk
        · exact Or.inl f4
        · exact Or.inl f8)
      (fun k hk => by
        fin_cases k <;> simp at hk
        · exact Or.inl (neg_pos.2 f0)
        · exact dn1
        · exact Or.inl (neg_pos.2 f2)
        · exact Or.inl (neg_pos.2 hf3lt)
        · exact Or.inl (neg_pos.2 f5)
        · exact Or.inl (neg_pos.2 f6)
        · exact dn7)
      hA4
      (lexClause_of_not_le4 hnot2)

end Minimality.TailFacetTieN17b
