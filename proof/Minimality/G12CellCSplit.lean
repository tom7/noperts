module

public import Minimality.LongestEdge
public import Minimality.Chamber24
public import Minimality.HEnd

@[expose] public section

/-!
# G12CellCSplit: G12 cell C as a split by one angle sign

Letters `C1 = f7(3,6,2)` (view `m1 = footVec (x 3) (x 6) (x 2)`, foot of apex 2 on chord 3-6) and
`C2 = f8(3,4,6)` (view `m2 = footVec (x 3) (x 4) (x 6)`).  Sign convention of the tree: `m = footVec`, so
`<N_t, m1>` has the OPPOSITE sign of Hydrogen's `m = apex - foot` (HT302/HT303) and of Carbon A403.

* `quad_identity` (any inner product space, any view): `d - a = s (b - a) + t (c - a)` gives
  `t (z_c - z_d) + (s + t - 1)(z_d - z_a) = s (z_d - z_b)`  (A403 `[ID-QUAD3-UNIMODAL]`, `a = x0, b = x4, c = x5, d = x3`).
* `resC1_of_facts`: `0 < lam1 < 1`, `N1 m1 < 0`, `0 < N3 m1`, `N4 m1 != 0`, `z5 < z3 < z0` (and `z4 != z0` when
  `N4 m1 < 0`) give `ResC1 F`.  The signs of `N0 N2 N5 N6 N7 N8` are automatic (`lcRows_of_caseRes`), `z3 = z6` is the tie.
* `resC2_of_facts`: `0 < lam2 < 1`, `0 < N0 m2, N2 m2, N6 m2`, `z1 < z2 < z4 < z0` give `ResC2 F`.
* `G12CellC_split`: `lam1 < 1`, `0 < lam1 -> C1Facts`, `lam1 <= 0 -> C2Facts` (`lam1 <= 0` is the obtuse angle at 3 in 2-3-6).
  `g12CellC_of_split`.
-/

namespace Minimality.G12CellCSplit

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.W7Line Minimality.W6Circle
  Minimality.W6Views Minimality.G10DUWire Minimality.G10Core1 Minimality.G10Core2
  Minimality.G10Core3 Minimality.G11bCells Minimality.G11bCells2 Minimality.G13Letter635 Minimality.G11bT3Letter
  Minimality.G12Letter Minimality.G12Dichotomy Minimality.MirrorSym Minimality.ChainTails13
  Minimality.G13Assembly2 Minimality.G13Corner7Proof Minimality.G12CellLetters Minimality.LongestEdge Minimality.TailR0Cells
open Minimality.T24.Kenobi Minimality.T24.Z0 Minimality.T24.ChamberAssembly
open Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain
open Minimality.ChainTails Minimality.ChainTails2 Minimality.ChainTails3 Minimality.ChainTails4
open Minimality.ChainTails5 Minimality.ChainTails6 Minimality.ChainTails7 Minimality.ChainTails8
open Minimality.ChainTails10 Minimality.ChainTails12
open Minimality.MuReciprocal Minimality.ChainTails9
open Minimality.RimBridge24

/-- **Quad-3 identity** (A403 `[ID-QUAD3-UNIMODAL]`), valid for every view `v`. -/
theorem quad_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a b c d : E} {s t : ℝ}
    (h : d - a = s • (b - a) + t • (c - a)) (v : E) :
    t * (⟪c, v⟫ - ⟪d, v⟫) + (s + t - 1) * (⟪d, v⟫ - ⟪a, v⟫) = s * (⟪d, v⟫ - ⟪b, v⟫) := by
  have := congrArg (fun w => (inner ℝ w v : ℝ)) h
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at this
  linear_combination (-1 : ℝ) * this

/-! ### Small unimodality helpers -/

/-- Three heights as a `ZMod 3` cycle. -/
def cv3 (a b c : ℝ) : ZMod 3 → ℝ := ![a, b, c]
/-- Four heights as a `ZMod 4` cycle. -/
def cv4 (a b c d : ℝ) : ZMod 4 → ℝ := ![a, b, c, d]


theorem cinj3 {z : ZMod 3 → ℝ} (h01 : z 0 ≠ z 1) (h02 : z 0 ≠ z 2) (h12 : z 1 ≠ z 2) :
    Function.Injective z := by
  intro i j h
  have hc : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases hc i with rfl | rfl | rfl <;> rcases hc j with rfl | rfl | rfl <;>
    first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›

theorem cinj4 {z : ZMod 4 → ℝ} (h01 : z 0 ≠ z 1) (h02 : z 0 ≠ z 2) (h03 : z 0 ≠ z 3) (h12 : z 1 ≠ z 2)
    (h13 : z 1 ≠ z 3) (h23 : z 2 ≠ z 3) : Function.Injective z := by
  intro i j h
  have hc : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases hc i with rfl | rfl | rfl | rfl <;> rcases hc j with rfl | rfl | rfl | rfl <;>
    first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›

/-- Three heights `a, b, c` around a triangle with top `b`. -/
theorem cuni3 {a b c : ℝ} (hab : a < b) (hcb : c < b) (hac : a ≠ c) :
    IsCyclicUnimodal (cv3 a b c) := by
  refine isCyclicUnimodal_of_top (by norm_num) (cinj3 (z := cv3 a b c) hab.ne hac hcb.ne') 1 ?_
  intro i hi
  have hc : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases hc i with rfl | rfl | rfl
  · exact Or.inr hab
  · exact absurd rfl hi
  · exact Or.inl hcb

/-- Four heights with top `b` (index 1). -/
theorem cuni4_top1 {a b c d : ℝ} (hab : a < b) (hcb : c < b) (hd : d < c ∨ d < a) (hac : a ≠ c) (had : a ≠ d)
    (hbd : b ≠ d) (hcd : c ≠ d) : IsCyclicUnimodal (cv4 a b c d) := by
  refine isCyclicUnimodal_of_top (by norm_num)
    (cinj4 (z := cv4 a b c d) hab.ne hac had hcb.ne' hbd hcd) 1 ?_
  intro i hi
  have hc : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases hc i with rfl | rfl | rfl | rfl
  · exact Or.inr hab
  · exact absurd rfl hi
  · exact Or.inl hcb
  · exact hd

/-- Four heights with top `c` (index 2). -/
theorem cuni4_top2 {a b c d : ℝ} (hab : a < b ∨ a < d) (hbc : b < c) (hdc : d < c) (hac : a ≠ c) (had : a ≠ d)
    (hbd : b ≠ d) (hab' : a ≠ b) : IsCyclicUnimodal (cv4 a b c d) := by
  refine isCyclicUnimodal_of_top (by norm_num)
    (cinj4 (z := cv4 a b c d) hab' hac had hbc.ne hbd hdc.ne') 2 ?_
  intro i hi
  have hc : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases hc i with rfl | rfl | rfl | rfl
  · rcases hab with h | h
    · exact Or.inr h
    · exact Or.inl h
  · exact Or.inr hbc
  · exact absurd rfl hi
  · exact Or.inl hdc

/-! ### Letter C1 -/

theorem resC1_of_facts {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (hst : 1 < s + t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h0 : 0 < footLam (x 3) (x 6) (x 2)) (h1 : footLam (x 3) (x 6) (x 2) < 1)
    (n1 : ⟪F.N 1, footVec (x 3) (x 6) (x 2)⟫ < 0) (n3 : 0 < ⟪F.N 3, footVec (x 3) (x 6) (x 2)⟫)
    (n4 : ⟪F.N 4, footVec (x 3) (x 6) (x 2)⟫ ≠ 0)
    (z53 : ⟪x 5, footVec (x 3) (x 6) (x 2)⟫ < ⟪x 3, footVec (x 3) (x 6) (x 2)⟫)
    (z30 : ⟪x 3, footVec (x 3) (x 6) (x 2)⟫ < ⟪x 0, footVec (x 3) (x 6) (x 2)⟫)
    (z40 : ⟪F.N 4, footVec (x 3) (x 6) (x 2)⟫ < 0 →
      ⟪x 4, footVec (x 3) (x 6) (x 2)⟫ ≠ ⟪x 0, footVec (x 3) (x 6) (x 2)⟫) :
    ResC1 F := by
  have hinj := inj_of_fac24 F
  have tie : ⟪x 3, footVec (x 3) (x 6) (x 2)⟫ = ⟪x 6, footVec (x 3) (x 6) (x 2)⟫ :=
    footVec_tie (hinj.ne (by decide))
  have qi := quad_identity hx3 (footVec (x 3) (x 6) (x 2))
  unfold ResC1 CaseRes
  generalize footVec (x 3) (x 6) (x 2) = m at *
  refine ⟨h0, h1, ?_⟩
  have z34 : ⟪x 3, m⟫ < ⟪x 4, m⟫ := by
    nlinarith [mul_nonneg ht (sub_nonneg.2 z53.le), mul_pos (sub_pos.2 hst) (sub_pos.2 z30)]
  rcases lt_or_gt_of_ne n4 with h4 | h4
  · -- N4 < 0 : 5-rim 3 6 4 0 5
    right
    refine ⟨{3}, by decide, by decide, ?_, ?_, ?_⟩
    · intro t' ht'
      simp only [Finset.mem_singleton] at ht'
      subst ht'; exact n3
    · intro t' ht' hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht' hn
      rcases ht' with rfl | rfl | rfl
      · exact n1
      · exact absurd rfl hn
      · exact h4
    · have hz : skipAt (fun i => ⟪x (rimC1_2 i), m⟫) 0 = cv4 ⟪x 6, m⟫ ⟪x 4, m⟫ ⟪x 0, m⟫ ⟪x 5, m⟫ := by
        funext j; fin_cases j <;> rfl
      rw [hz]
      have z40' := z40 h4
      rcases lt_or_gt_of_ne z40' with h | h
      · exact cuni4_top2 (Or.inl (by linarith)) h (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith)
      · exact cuni4_top1 (by linarith) h (Or.inl (by linarith)) (by linarith) (by linarith) (by linarith)
          (by linarith)
  · -- N4 > 0 : 4-rim 3 6 0 5
    left
    refine ⟨{3, 4}, by decide, by decide, ?_, ?_, ?_⟩
    · intro t' ht'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl
      · exact n3
      · exact h4
    · intro t' ht' hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht' hn
      rcases ht' with rfl | rfl | rfl
      · exact n1
      · exact absurd rfl hn.1
      · exact absurd rfl hn.2
    · have hz : skipAt (fun i => ⟪x (rimC1_1 i), m⟫) 0 = cv3 ⟪x 6, m⟫ ⟪x 0, m⟫ ⟪x 5, m⟫ := by
        funext j; fin_cases j <;> rfl
      rw [hz]
      exact cuni3 (by linarith) (by linarith) (by linarith)

/-! ### Letter C2 -/

theorem resC2_of_facts {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (h0 : 0 < footLam (x 3) (x 4) (x 6)) (h1 : footLam (x 3) (x 4) (x 6) < 1)
    (n0 : 0 < ⟪F.N 0, footVec (x 3) (x 4) (x 6)⟫) (n2 : 0 < ⟪F.N 2, footVec (x 3) (x 4) (x 6)⟫)
    (n6 : 0 < ⟪F.N 6, footVec (x 3) (x 4) (x 6)⟫)
    (z12 : ⟪x 1, footVec (x 3) (x 4) (x 6)⟫ < ⟪x 2, footVec (x 3) (x 4) (x 6)⟫)
    (z24 : ⟪x 2, footVec (x 3) (x 4) (x 6)⟫ < ⟪x 4, footVec (x 3) (x 4) (x 6)⟫)
    (z40 : ⟪x 4, footVec (x 3) (x 4) (x 6)⟫ < ⟪x 0, footVec (x 3) (x 4) (x 6)⟫) :
    ResC2 F := by
  unfold ResC2 CaseRes
  generalize footVec (x 3) (x 4) (x 6) = m at *
  refine ⟨h0, h1, {0, 2, 6}, by decide, by decide, ?_, ?_, ?_⟩
  · intro t' ht'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl
    · exact n0
    · exact n2
    · exact n6
  · intro t' ht' hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht' hn
    rcases ht' with rfl | rfl | rfl
    · exact absurd rfl hn.1
    · exact absurd rfl hn.2.1
    · exact absurd rfl hn.2.2
  · have hz : skipAt (fun i => ⟪x (rimC2_1 i), m⟫) 0 = cv4 ⟪x 4, m⟫ ⟪x 0, m⟫ ⟪x 1, m⟫ ⟪x 2, m⟫ := by
      funext j; fin_cases j <;> rfl
    rw [hz]
    exact cuni4_top1 z40 (by linarith) (Or.inr (by linarith)) (by linarith) (by linarith) (by linarith)
      (by linarith)

/-! ### The split -/

/-- The residual facts of letter C1 (tree sign convention, view `m1`). -/
def C1Facts (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 1, footVec (x 3) (x 6) (x 2)⟫ < 0 ∧ 0 < ⟪F.N 3, footVec (x 3) (x 6) (x 2)⟫ ∧
  ⟪F.N 4, footVec (x 3) (x 6) (x 2)⟫ ≠ 0 ∧
  ⟪x 5, footVec (x 3) (x 6) (x 2)⟫ < ⟪x 3, footVec (x 3) (x 6) (x 2)⟫ ∧
  ⟪x 3, footVec (x 3) (x 6) (x 2)⟫ < ⟪x 0, footVec (x 3) (x 6) (x 2)⟫ ∧
  (⟪F.N 4, footVec (x 3) (x 6) (x 2)⟫ < 0 →
    ⟪x 4, footVec (x 3) (x 6) (x 2)⟫ ≠ ⟪x 0, footVec (x 3) (x 6) (x 2)⟫)

/-- The residual facts of letter C2 (view `m2`), for the obtuse branch. -/
def C2Facts (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < footLam (x 3) (x 4) (x 6) ∧ footLam (x 3) (x 4) (x 6) < 1 ∧
  0 < ⟪F.N 0, footVec (x 3) (x 4) (x 6)⟫ ∧ 0 < ⟪F.N 2, footVec (x 3) (x 4) (x 6)⟫ ∧
  0 < ⟪F.N 6, footVec (x 3) (x 4) (x 6)⟫ ∧
  ⟪x 1, footVec (x 3) (x 4) (x 6)⟫ < ⟪x 2, footVec (x 3) (x 4) (x 6)⟫ ∧
  ⟪x 2, footVec (x 3) (x 4) (x 6)⟫ < ⟪x 4, footVec (x 3) (x 4) (x 6)⟫ ∧
  ⟪x 4, footVec (x 3) (x 4) (x 6)⟫ < ⟪x 0, footVec (x 3) (x 4) (x 6)⟫

/-- Fallback residue of the acute branch when `N1 m1 >= 0` (tree sign; Hydrogen `N1 <= 0`, HT304: 3 exact points,
all in `LCTriAny`).  Left as the plain Rupert conclusion, to be replaced by a letter residue. -/
def C1Fallback (x : Fin 7 → ℝ³) (_F : S0xFac 9 s0x_S24 x) : Prop := IsRupert (univ.image x)

/-- **Open residue Prop, cell C split by the sign of `lam1`** (`lam1 <= 0`: obtuse angle at 3 in triangle 2-3-6).
Acute case: `C1Facts` or (`0 <= N1 m1` and the fallback). -/
def G12CellC_split : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ →
    ¬ LetterOK x F → ¬ LetterOK (x ∘ pi24) (sym24 F) → omega3 x ≤ 1 → H3_num (x ∘ pi24) ≤ 0 →
    footLam (x 3) (x 6) (x 2) < 1 ∧
    (0 < footLam (x 3) (x 6) (x 2) →
      C1Facts x F ∨ (0 ≤ ⟪F.N 1, footVec (x 3) (x 6) (x 2)⟫ ∧ C1Fallback x F)) ∧
    (footLam (x 3) (x 6) (x 2) ≤ 0 → C2Facts x F)

theorem g12CellC_of_split (h : G12CellC_split) : G12RemCellC := by
  intro x F s τ hG h1 h2 ho hH
  obtain ⟨hlt, hC1, hC2⟩ := h x F s τ hG h1 h2 ho hH
  obtain ⟨_, _, _, _, hs, ht, hx3, _⟩ := hG.1
  by_cases hl : 0 < footLam (x 3) (x 6) (x 2)
  · rcases hC1 hl with ⟨n1, n3, n4, z53, z30, z40⟩ | ⟨_, hf⟩
    · exact rupert_of_resC1
        (resC1_of_facts hs ht.le (chamber24_of_hole hG.1).hst hx3 hl hlt n1 n3 n4 z53 z30 z40)
    · exact hf
  · obtain ⟨l0, l1, n0, n2, n6, z12, z24, z40⟩ := hC2 (not_lt.1 hl)
    exact rupert_of_resC2 (resC2_of_facts l0 l1 n0 n2 n6 z12 z24 z40)

end Minimality.G12CellCSplit
