module

public import Minimality.A581
public import Minimality.A8

/-!
# R13Kill: on `CoreRestDomain`, `R13` reduces to `LC025Tie` given four `V025` facts

`A8.leafAnte_left` gives `LC025Fail ∨ LC025Tie` at `V025` whenever `⟪N2, V126⟫ ≤ 0` (true on `R13`).
`not_fail`: three facts at `V025` (`N4` down; if `N6` or `N8` is up: `h4 < h6`, `h3 < h4 ∨ h3 < 0`) kill all nine
`LC025Fail` disjuncts (with `h025 5 = 0`, `h025 2 = 1`).  The facts hold on every exact `R13` census point
(w727/r13kill/sig_m0.txt, 13,848 points: `N3, N4 < 0`, `N7 > 0` at `V025`; the three facts; the unconditional
`h4 < h6` resp. `h3 < h4 ∨ h3 < 0` fail on one point each, both with `N6, N8 < 0`), but are NOT proved here.
Control (np_sub, the R14 orientation of the same 601 points): `N4` down fails on 520, `h4 < h6` on 105, so the
first two facts need `R13`'s signs; `h3 < h4 ∨ h3 < 0` held on all 601.
-/

@[expose] public section

namespace Minimality.R13Kill

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.FootView126
  Minimality.FootView025 Minimality.LC126Red Minimality.G10Core5 Minimality.T24.Corner
  Minimality.T24.ResidueRows Minimality.TailK2Close Minimality.T24.Sym

variable {x : Fin 7 → ℝ³}

/-- The three `V025` facts that kill `LC025Fail`. -/
def V025Facts (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 4, V025 x⟫ ≤ 0 ∧ (0 < ⟪F.N 6, V025 x⟫ ∨ 0 < ⟪F.N 8, V025 x⟫ →
    h025 x 4 < h025 x 6 ∧ (h025 x 3 < h025 x 4 ∨ h025 x 3 < 0))

/-- **Pure kill.**  `V025Facts` (with `h025 5 = 0`, `h025 2 = 1`) contradict `LC025Fail`. -/
theorem not_fail (F : S0xFac 9 s0x_S24 x) (hD : Den025 x ≠ 0) (hV : V025Facts x F) :
    ¬ LC025Fail x F := by
  obtain ⟨h5, -, h2⟩ := h025_502 F hD
  obtain ⟨n4, hV2⟩ := hV
  intro hF
  unfold LC025Fail AltQuad025 at hF
  simp only at hF
  rw [h5, h2] at hF
  by_cases hc : 0 < ⟪F.N 6, V025 x⟫ ∨ 0 < ⟪F.N 8, V025 x⟫
  · obtain ⟨h46, h34⟩ := hV2 hc
    rcases hF with ⟨a3, a4, a6, a7, a8, A⟩ | ⟨a3, a4, a6, a7, a8, A⟩ | ⟨a3, a4, a6, a7, a8, A⟩ |
      ⟨a3, a4, a6, a7, a8, A⟩ | ⟨a3, a4, a6, a7, a8, A⟩ | ⟨a3, a4, a6, a7, a8, A⟩ |
      ⟨a3, a4, a6, a7, a8, A⟩ | ⟨a3, a4, a6, a7, a8, A⟩ | ⟨a3, a4, a6, a7, a8, A⟩
    all_goals
      repeat' (rcases A with A | A)
    all_goals
      obtain ⟨q1, q2, q3, q4⟩ := A
    all_goals first
      | linarith
      | (rcases h34 with h | h <;> linarith)
  · push Not at hc
    obtain ⟨c6, c8⟩ := hc
    rcases hF with ⟨a3, a4, a6, a7, a8, -⟩ | ⟨a3, a4, a6, a7, a8, -⟩ | ⟨a3, a4, a6, a7, a8, -⟩ |
      ⟨a3, a4, a6, a7, a8, -⟩ | ⟨a3, a4, a6, a7, a8, -⟩ | ⟨a3, a4, a6, a7, a8, -⟩ |
      ⟨a3, a4, a6, a7, a8, -⟩ | ⟨a3, a4, a6, a7, a8, -⟩ | ⟨a3, a4, a6, a7, a8, -⟩ <;> linarith

/-- **R13 on `CoreRestDomain` is a `V025` tie** (given the three facts).  Only `⟪N2, V126⟫ ≤ 0` of `R13` is used. -/
theorem tie_of_facts {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (h2 : ⟪F.N 2, V126 x⟫ ≤ 0) (hV : V025Facts x F) : LC025Tie x F := by
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  have hD := (v025_fixed_02 F hCR.1 H).2.2
  rcases (A8.leafAnte_left hCR h2).2.1 with h | h
  · exact absurd h (not_fail F hD.ne' hV)
  · exact h

/-- `R13` form. -/
theorem r13_tie {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : R13 ⟪F.N 2, V126 x⟫ ⟪F.N 3, V126 x⟫ ⟪F.N 4, V126 x⟫ ⟪F.N 6, V126 x⟫ ⟪F.N 8, V126 x⟫ (h126 x 5))
    (hV : V025Facts x F) : LC025Tie x F :=
  tie_of_facts hCR hR.1.le hV

/-- `R13` with the three facts and no `V025` tie is empty on `CoreRestDomain`. -/
theorem r13_false_strict {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : R13 ⟪F.N 2, V126 x⟫ ⟪F.N 3, V126 x⟫ ⟪F.N 4, V126 x⟫ ⟪F.N 6, V126 x⟫ ⟪F.N 8, V126 x⟫ (h126 x 5))
    (hV : V025Facts x F) (hT : ¬ LC025Tie x F) : False :=
  hT (r13_tie hCR hR hV)

/-- **Wiring.**  `lc126_red` on `CoreRestDomain` (with the `V025` facts at `x` and at the mirror):
`R13` / `R14` survive only as `V025` ties. -/
theorem lc126_red_core {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hR : HoleRows x) (hF : LC126Fail x F)
    (hV : V025Facts x F) (hV' : V025Facts (x ∘ pi24) (sym24 F)) :
    let n2 := ⟪F.N 2, V126 x⟫; let n3 := ⟪F.N 3, V126 x⟫; let n4 := ⟪F.N 4, V126 x⟫
    let n6 := ⟪F.N 6, V126 x⟫; let n8 := ⟪F.N 8, V126 x⟫
    (1 < h126 x 4 ∧ 1 < h126 x 5) ∨ (R13 n2 n3 n4 n6 n8 (h126 x 5) ∧ LC025Tie x F) ∨
      (R14 n2 n3 n4 n6 n8 (h126 x 4) ∧ LC025Tie (x ∘ pi24) (sym24 F)) ∨
      R15 n2 n3 n4 n6 n8 (h126 x 4) ∨ R16 n2 n3 n4 n6 n8 (h126 x 5) := by
  intro n2 n3 n4 n6 n8
  rcases lc126_red hCR.1 hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
      (Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR) ha hd hR hF with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h, tie_of_facts hCR h.1.le hV⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨h, ?_⟩))
    have hCR' := Minimality.G13Assembly2.coreRest_mirror hCR (Minimality.G10DUWire.notRupert_of_coreRest hCR)
    have h2' : ⟪(sym24 F).N 2, V126 (x ∘ pi24)⟫ ≤ 0 := by
      rw [Minimality.MirrorSym.lc126_atoms]; exact h.2.2.1.le
    exact tie_of_facts hCR' h2' hV'
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

end Minimality.R13Kill
