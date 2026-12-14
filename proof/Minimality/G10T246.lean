module

public import Minimality.G10Core5
public import Minimality.TriView246

@[expose] public section

/-!
# G10T246: the T246 lex view on the leftover `L` of `G10DUOpenSym` (conditional split)

PROVED here: the T246 view closes every sign pattern with `0, 1` above plane 246, `3` below, `5` on either side,
facets `0, 1, 2, 4, 5` facing and `7, 8` not (`t246_of_signs`), and the split of `G10DUOpenSym` into the cells
`R1`, `F7B`, `L` (`g10DUOpenSym_of_cells`).  The three cell statements are kept as named Props
(`R1CellOpen`, `F7BCellOpen`, `LCellOpen`), stated verbatim; they are NOT proved here.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.G10T246

open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.ChainAssembly Minimality.W7Circle Minimality.W7Mid Minimality.W6Circle Minimality.G10Core2
  Minimality.G10DUWire Minimality.G10Core5 Minimality.TriView246 Minimality.G13Assembly2
  Minimality.RimBridge24 Minimality.TailK2Close Minimality.T24.ViewGen

variable {x : Fin 7 → ℝ³}

/-! ## 1. The T246 patterns: `5` above or below plane 246 -/

/-- Heights with `0, 1, 5` above plane 246 and `3` below. -/
def etaU : Fin 7 → Bool := ![true, true, false, false, false, true, false]

def sg9 (s3 s6 : Bool) : Fin 9 → Bool := ![true, true, true, s3, true, true, s6, false, false]

theorem ok_U (s3 s6 : Bool) : t246OK etaU (sg9 s3 s6) = true := by
  cases s3 <;> cases s6 <;> decide

theorem ok_R0 (s3 s6 : Bool) : t246OK etaR0 (sg9 s3 s6) = true := by
  cases s3 <;> cases s6 <;> decide

/-- **T246 on the leftover signs**: `b ⟂ x 4 - x 2, x 6 - x 2`, `0, 1` above, `3` below, `5` off the plane (either
side), facets `0, 1, 2, 4, 5` facing, `7, 8` not, `0345`, `236`-side facet `6`... (`N3`, `N6`) not edge-on. -/
theorem t246_of_signs (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (hb4 : ⟪x 4 - x 2, b⟫ = 0)
    (hb6 : ⟪x 6 - x 2, b⟫ = 0) (h0 : 0 < ⟪x 0 - x 2, b⟫) (h1 : 0 < ⟪x 1 - x 2, b⟫)
    (h3 : ⟪x 3 - x 2, b⟫ < 0) (h5 : ⟪x 5 - x 2, b⟫ ≠ 0)
    (f0 : 0 < ⟪F.N 0, b⟫) (f1 : 0 < ⟪F.N 1, b⟫) (f2 : 0 < ⟪F.N 2, b⟫) (f4 : 0 < ⟪F.N 4, b⟫)
    (f5 : 0 < ⟪F.N 5, b⟫) (f7 : ⟪F.N 7, b⟫ < 0) (f8 : ⟪F.N 8, b⟫ < 0)
    (g3 : ⟪F.N 3, b⟫ ≠ 0) (g6 : ⟪F.N 6, b⟫ ≠ 0) : Gen.LexAny F := by
  obtain ⟨s3, f3⟩ := sgn246_of_ne g3
  obtain ⟨s6, f6⟩ := sgn246_of_ne g6
  have hσ : ∀ t, SgnRel (sg246 (sg9 s3 s6 t)) ⟪F.N t, b⟫ := by
    intro t; fin_cases t
    exacts [f0, f1, f2, f3, f4, f5, f6, f7, f8]
  rcases h5.lt_or_gt with h5 | h5
  · have hη : ∀ v ∈ offs, SgnRel (sg246 (etaR0 v)) ⟪x v - x 2, b⟫ := by
      intro v hv
      simp only [offs, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      exacts [h0, h1, h3, h5]
    exact lexAny_of_t246 F b hb4 hb6 etaR0 hη (sg9 s3 s6) hσ (ok_R0 s3 s6)
  · have hη : ∀ v ∈ offs, SgnRel (sg246 (etaU v)) ⟪x v - x 2, b⟫ := by
      intro v hv
      simp only [offs, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      exacts [h0, h1, h3, h5]
    exact lexAny_of_t246 F b hb4 hb6 etaU hη (sg9 s3 s6) hσ (ok_U s3 s6)

/-- The sign data of the T246 view (the OPEN key step on the leftover). -/
def T246Signs (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ b : ℝ³, ⟪x 4 - x 2, b⟫ = 0 ∧ ⟪x 6 - x 2, b⟫ = 0 ∧ 0 < ⟪x 0 - x 2, b⟫ ∧ 0 < ⟪x 1 - x 2, b⟫ ∧
    ⟪x 3 - x 2, b⟫ < 0 ∧ ⟪x 5 - x 2, b⟫ ≠ 0 ∧ 0 < ⟪F.N 0, b⟫ ∧ 0 < ⟪F.N 1, b⟫ ∧ 0 < ⟪F.N 2, b⟫ ∧
    0 < ⟪F.N 4, b⟫ ∧ 0 < ⟪F.N 5, b⟫ ∧ ⟪F.N 7, b⟫ < 0 ∧ ⟪F.N 8, b⟫ < 0 ∧ ⟪F.N 3, b⟫ ≠ 0 ∧ ⟪F.N 6, b⟫ ≠ 0

theorem isRupert_of_T246Signs (F : S0xFac 9 s0x_S24 x) (h : T246Signs x F) : IsRupert (univ.image x) := by
  obtain ⟨b, h4, h6, h0, h1, h3, h5, f0, f1, f2, f4, f5, f7, f8, g3, g6⟩ := h
  exact Minimality.T24.RCell.lexAny_isRupert F (t246_of_signs F b h4 h6 h0 h1 h3 h5 f0 f1 f2 f4 f5 f7 f8 g3 g6)

/-! ## 2. The split of `G10DUOpenSym` -/

/-- The leftover `L` (weak form, ties `z5 = z0` included): `q <= 1`, `r <= 1`, `z5 <= z0` at `w6 x 0 = x 3 - x 2`. -/
def Lleft (x : Fin 7 → ℝ³) : Prop :=
  Yf x 3 1 ≤ 1 ∧ Yf x 3 2 ≤ 1 ∧ zt6 x 0 5 ≤ zt6 x 0 0

/-- **R1 cell** (OPEN as stated; sampled: `hpos` holds always, `hz` on the sampled points). -/
def R1CellOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    1 < Yf x 3 1 → 1 < Yf x 5 0 →
    omega3 x * (Yf x 5 0 - 1) ≤ Yf x 5 1 + Yf x 5 2 ∧ zt x (tstar x) 0 < zt x (tstar x) 5

/-- **F7B cell** (OPEN as stated: closer `isRupert_F7_rimB` of `W6Views` not yet fed). -/
def F7BCellOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    Yf x 3 1 ≤ 1 → zt6 x 0 0 < zt6 x 0 5 → IsRupert (univ.image x)

/-- **L cell** (OPEN, the key step): on the leftover at `x` and at the mirror, the T246 sign data hold at `x`
or at the mirror (sampled: at `x` itself, 1635 / 1635). -/
def LCellOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    Lleft x → Lleft (x ∘ pi24) → T246Signs x F ∨ T246Signs (x ∘ pi24) (sym24 F)

theorem g10DUOpenSym_of_cells (hR1 : R1CellOpen) (hF7 : F7BCellOpen) (hL : LCellOpen) :
    G10DUOpenSym := by
  intro x F s t hCR _ _ _ _ _ hd1 hd2
  have hnot := notRupert_of_coreRest hCR
  have hCR' := coreRest_mirror hCR hnot
  have hq' : Yf (x ∘ pi24) 3 1 = Yf x 3 2 := (Minimality.G13Q.yf_pi24_swapQ F 3 3 rfl).2.1
  have hr' : Yf (x ∘ pi24) 3 2 = Yf x 3 1 := (Minimality.G13Q.yf_pi24_swapQ F 3 3 rfl).2.2
  have hd' : Yf (x ∘ pi24) 5 0 = Yf x 4 0 := (Minimality.G13Q.yf_pi24_swapQ F 5 4 rfl).1
  by_contra hcon
  by_cases c1 : 1 < Yf x 3 1
  · obtain ⟨hp, hz⟩ := hR1 x F s t hCR c1 (hd1.resolve_left (not_le.2 c1))
    exact hcon (cell_dgt1_rupert F hCR c1 hp hz)
  by_cases c2 : 1 < Yf x 3 2
  · obtain ⟨hp, hz⟩ := hR1 (x ∘ pi24) (sym24 F) t s hCR' (by rw [hq']; exact c2)
      (by rw [hd']; exact hd2.resolve_left (not_le.2 c2))
    exact hcon (isRupert_of_comp_pi24 (cell_dgt1_rupert (sym24 F) hCR' (by rw [hq']; exact c2) hp hz))
  push Not at c1 c2
  by_cases z1 : zt6 x 0 0 < zt6 x 0 5
  · exact hcon (hF7 x F s t hCR c1 z1)
  by_cases z2 : zt6 (x ∘ pi24) 0 0 < zt6 (x ∘ pi24) 0 5
  · exact hcon (isRupert_of_comp_pi24 (hF7 (x ∘ pi24) (sym24 F) t s hCR' (by rw [hq']; exact c2) z2))
  push Not at z1 z2
  rcases hL x F s t hCR ⟨c1, c2, z1⟩ ⟨by rw [hq']; exact c2, by rw [hr']; exact c1, z2⟩ with h | h
  · exact hcon (isRupert_of_T246Signs F h)
  · exact hcon (isRupert_of_comp_pi24 (isRupert_of_T246Signs (sym24 F) h))

end Minimality.G10T246
