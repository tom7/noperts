module

public import Minimality.G12CellCSmall
public import Minimality.G11bT3Small

@[expose] public section

/-!
# G12CellASplit: G12 cell A as a split into fact lists (`G12CellA_res` shrunk)

Letters (view `m = footVec`, tree sign convention; Hydrogen/Carbon use `-m`, so every sign below is flipped
relative to HT302 / A403):
* `A1 = f8(4,6,3)`: `m1 = footVec (x 4) (x 6) (x 3)`.  Exact `pi24` mirror of the T3 letter `f6(2,5,3)` of
  `G11bT3Small` (2<->6, 4<->5, N0<->N1, N2<->N4, N6<->N8, s<->t).  For `0 < lam < 1`: `N3, N6, N7 < 0`, `N4 > 0`,
  `N8 = 0`, `z4 = z6`, `z3 = z6 - |m|^2` are automatic (inside `lcRows_of_caseRes`, `footVec_tie`), `N1 > 0` is derived
  here from `not FacetCellF` (`a1d1_pos`, mirror of `dd0_pos`), and `z5 < z0` is derived whenever
  `(1 - s)(z4 - z0) <= 0` (`a1_z5_lt_z0`, mirror of `z4_lt_z0`).  `A1Facts` keeps the signs of `N0, N2, N5` (the free
  facets), the convexity exclusion `not (N0 > 0 and N2 > 0 and N5 < 0)` and a few height inequalities.
* `A2 = f2(2,5,0)` (`A2Facts`), `A3 = f4(0,4,6)` (`A3Facts`): obtuse-at-4 remainder (`lam1 < 0`), facts verbatim.
Everything is checked exactly on the 71 cell-A points (`chkA.cc`, BigRat).
-/

namespace Minimality.G12CellASplit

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
open Minimality.G11bT3Small Minimality.G12CellCSplit

/-! ### Letter A1 -/

/-- Depth of `x i` along the A1 view. -/
noncomputable def a1z (x : Fin 7 → ℝ³) (i : Fin 7) : ℝ := ⟪x i, footVec (x 4) (x 6) (x 3)⟫

/-- `<N_t, m>` for the A1 view. -/
noncomputable def a1d {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) : ℝ :=
  ⟪F.N t, footVec (x 4) (x 6) (x 3)⟫

theorem a1d4_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < a1d F 4 :=
  inner_foot_pos F (a := 4) (b := 6) (c := 3) (by decide) (by decide) (by decide)

theorem a1d8_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : a1d F 8 = 0 :=
  footVec_perp (kfacet_perp F (p := 4) (q := 3) (by decide) (by decide))
    (kfacet_perp F (p := 6) (q := 3) (by decide) (by decide))

/-- Mirror of `dd0_pos`: `N1 . m > 0` from `0 < lam < 1` and `not FacetCellF F`. -/
theorem a1d1_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h0 : 0 < footLam (x 4) (x 6) (x 3)) (h1 : footLam (x 4) (x 6) (x 3) < 1) : 0 < a1d F 1 := by
  by_contra hn
  push Not at hn
  refine facetCell_pert' F hFC 4 (footVec (x 4) (x 6) (x 3)) (x 2 - x 6) (Or.inl (a1d4_pos F)) ?_
  intro s hs
  have hs' : s = 3 ∨ s = 8 ∨ s = 1 := by
    have : s ∈ ({3, 8, 1} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simpa using this
  rcases hs' with rfl | rfl | rfl
  · left
    exact inner_foot_neg F h0 h1 (by decide) (by decide)
  · right
    refine ⟨(a1d8_zero F).le, ?_⟩
    rw [F.inner_sub, F.zero 8 6 (by decide)]
    have := F.neg 8 2 (by decide)
    linarith
  · right
    refine ⟨hn, ?_⟩
    rw [F.inner_sub, F.zero 1 6 (by decide)]
    have := F.neg 1 2 (by decide)
    linarith

theorem a1_z46 {x : Fin 7 → ℝ³} (hinj : Function.Injective x) : a1z x 4 = a1z x 6 :=
  footVec_tie (hinj.ne (by decide))

theorem a1_z3 {x : Fin 7 → ℝ³} (hinj : Function.Injective x) :
    a1z x 3 = a1z x 6 - ⟪footVec (x 4) (x 6) (x 3), footVec (x 4) (x 6) (x 3)⟫ := by
  have e : x 3 - x 6 = -(footVec (x 4) (x 6) (x 3)) + (1 - footLam (x 4) (x 6) (x 3)) • (x 4 - x 6) := by
    rw [footVec_eq]; module
  have h46 := a1_z46 hinj
  have := congrArg (fun v => ⟪v, footVec (x 4) (x 6) (x 3)⟫) e
  simp only [inner_sub_left, inner_add_left, inner_neg_left, real_inner_smul_left] at this
  unfold a1z at h46 ⊢
  have h0 : ⟪x 4, footVec (x 4) (x 6) (x 3)⟫ - ⟪x 6, footVec (x 4) (x 6) (x 3)⟫ = 0 := sub_eq_zero.2 h46
  rw [h0, mul_zero, add_zero] at this
  linarith

/-- Mirror of `[ID-Z4-Z0-M625]`: `t (z5 - z0) = -|m|^2 + (1 - s)(z4 - z0)`. -/
theorem a1_id {x : Fin 7 → ℝ³} {s t : ℝ} (hinj : Function.Injective x)
    (hx : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    t * (a1z x 5 - a1z x 0) =
      -⟪footVec (x 4) (x 6) (x 3), footVec (x 4) (x 6) (x 3)⟫ + (1 - s) * (a1z x 4 - a1z x 0) := by
  have h3 := a1_z3 hinj
  have h46 := a1_z46 hinj
  have := congrArg (fun v => ⟪v, footVec (x 4) (x 6) (x 3)⟫) hx
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at this
  unfold a1z at h3 h46 ⊢
  nlinarith [this]

theorem a1_z5_lt_z0 {x : Fin 7 → ℝ³} {s t : ℝ} (hinj : Function.Injective x) (ht : 0 < t)
    (hnm : 0 < ⟪footVec (x 4) (x 6) (x 3), footVec (x 4) (x 6) (x 3)⟫)
    (hx : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hA : (1 - s) * (a1z x 4 - a1z x 0) ≤ 0) : a1z x 5 < a1z x 0 := by
  have h := a1_id hinj hx
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg ht.le (sub_nonneg.2 hc)]

/-- Literal bookkeeping for one rim case of `ResA1`. -/
theorem case_mkA1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {N : ℕ} [NeZero N] {r : ZMod (N + 1) → Fin 7}
    (W : Finset (Fin 9)) (hW : W ⊆ {0, 1, 2, 5})
    (hcyc : S0xCycUD s0x_S24 r ({4} ∪ W) (Finset.univ \ ({4} ∪ W)))
    (hpos : ∀ t ∈ W, 0 < a1d F t) (hneg : ∀ t ∈ ({0, 1, 2, 5} : Finset (Fin 9)), t ∉ W → a1d F t < 0)
    (hu : IsCyclicUnimodal (skipAt (fun i => a1z x (r i)) 0)) :
    CaseRes F 4 6 3 {4} {0, 1, 2, 5} (N := N) r :=
  ⟨W, hW, hcyc, hpos, hneg, hu⟩

/-- Residual facts of letter A1 (tree sign, view `m1`), given `0 < lam < 1`.  `s` is the `s` of `CoreRestDomain`. -/
def A1Facts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s : ℝ) : Prop :=
  a1d F 0 ≠ 0 ∧ a1d F 2 ≠ 0 ∧ a1d F 5 ≠ 0 ∧
  (0 < a1d F 0 → 0 < a1d F 2 → 0 < a1d F 5) ∧
  a1z x 2 < a1z x 6 ∧ a1z x 2 < a1z x 1 ∧ a1z x 1 < a1z x 0 ∧ a1z x 6 ≠ a1z x 1 ∧ a1z x 6 ≠ a1z x 0 ∧
  (0 < a1d F 0 → a1d F 2 < 0 → a1d F 5 < 0 → a1z x 0 < a1z x 6 ∨ a1z x 1 < a1z x 6) ∧
  (0 < a1d F 0 → 0 < a1d F 2 → 0 < a1d F 5 →
    a1z x 5 ≠ a1z x 2 ∧ a1z x 5 ≠ a1z x 6 ∧ (0 < (1 - s) * (a1z x 4 - a1z x 0) → a1z x 5 < a1z x 0))

theorem resA1_of_facts {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (h0 : 0 < footLam (x 4) (x 6) (x 3)) (h1 : footLam (x 4) (x 6) (x 3) < 1) (hf : A1Facts F s) :
    ResA1 F := by
  obtain ⟨n0, n2, n5, ex, D1, D2, D3, D4, D5, P3, P8⟩ := hf
  have hFC : ¬ FacetCellF F := Minimality.G13CornerProof.noFC hCR
  have hinj := inj_of_fac24 F
  have d1 := a1d1_pos F hFC h0 h1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hnm : 0 < ⟪footVec (x 4) (x 6) (x 3), footVec (x 4) (x 6) (x 3)⟫ := by
    have := a1d4_pos F
    unfold a1d at this
    exact real_inner_self_pos.2 (fun hz => by rw [hz, inner_zero_right] at this; exact lt_irrefl _ this)
  have D23 : a1z x 2 ≠ a1z x 0 := (D2.trans D3).ne
  rcases lt_or_gt_of_ne n0 with d0 | d0 <;> rcases lt_or_gt_of_ne n2 with d2 | d2 <;>
    rcases lt_or_gt_of_ne n5 with d5 | d5
  · -- (-,-,-): rim 4-6-1-0
    exact ⟨h0, h1, Or.inl (case_mkA1 F (N := 3) {1} (by decide) (by decide) (by simp [*]) (by simp [*])
      (uni3 _ D4 D5 D3.ne))⟩
  · -- (-,-,+): rim 4-6-2-1-0
    refine ⟨h0, h1, Or.inr (Or.inr (Or.inr (Or.inl (case_mkA1 F (N := 4) {1, 5} (by decide) (by decide)
      (by simp [*]) (by simp [*]) ?_))))⟩
    exact uni4 _ D1.ne' D4 D5 D2.ne D23 D3.ne (Or.inr (Or.inr (Or.inr D3)))
      (Or.inl D1)
  · -- (-,+,-): rim 4-6-1-0
    exact ⟨h0, h1, Or.inl (case_mkA1 F (N := 3) {1, 2} (by decide) (by decide) (by simp [*]) (by simp [*])
      (uni3 _ D4 D5 D3.ne))⟩
  · -- (-,+,+): rim 4-6-2-1-0
    refine ⟨h0, h1, Or.inr (Or.inr (Or.inr (Or.inl (case_mkA1 F (N := 4) {1, 2, 5} (by decide) (by decide)
      (by simp [*]) (by simp [*]) ?_))))⟩
    exact uni4 _ D1.ne' D4 D5 D2.ne D23 D3.ne (Or.inr (Or.inr (Or.inr D3)))
      (Or.inl D1)
  · -- (+,-,-): rim 4-6-1-2-0
    refine ⟨h0, h1, Or.inr (Or.inr (Or.inl (case_mkA1 F (N := 4) {0, 1} (by decide) (by decide)
      (by simp [*]) (by simp [*]) ?_)))⟩
    refine uni4 _ D4 D1.ne' D5 D2.ne' D3.ne D23 (Or.inr (Or.inr (Or.inl D2))) ?_
    rcases P3 d0 d2 d5 with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  · -- (+,-,+): rim 4-6-2-0
    exact ⟨h0, h1, Or.inr (Or.inl (case_mkA1 F (N := 3) {0, 1, 5} (by decide) (by decide) (by simp [*])
      (by simp [*]) (uni3 _ D1.ne' D5 D23)))⟩
  · -- (+,+,-): excluded
    exact absurd (ex d0 d2) (not_lt.2 d5.le)
  · -- (+,+,+): rim 4-6-2-5-0
    obtain ⟨e25, e56, hz⟩ := P8 d0 d2 d5
    have z50 : a1z x 5 < a1z x 0 := by
      by_cases hA : 0 < (1 - s) * (a1z x 4 - a1z x 0)
      · exact hz hA
      · exact a1_z5_lt_z0 hinj ht hnm hx (not_lt.1 hA)
    refine ⟨h0, h1, Or.inr (Or.inr (Or.inr (Or.inr (case_mkA1 F (N := 4) {0, 1, 2, 5} (by decide)
      (by decide) (by simp [*]) (by simp [*]) ?_))))⟩
    exact uni4 _ D1.ne' e56.symm D5 e25.symm D23 z50.ne (Or.inr (Or.inr (Or.inr z50))) (Or.inl D1)

/-! ### Letter A2 -/

noncomputable def a2z (x : Fin 7 → ℝ³) (i : Fin 7) : ℝ := ⟪x i, footVec (x 2) (x 5) (x 0)⟫
noncomputable def a2d {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) : ℝ :=
  ⟪F.N t, footVec (x 2) (x 5) (x 0)⟫

theorem case_mkA2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {N : ℕ} [NeZero N] {r : ZMod (N + 1) → Fin 7}
    (W : Finset (Fin 9)) (hW : W ⊆ {5, 7, 8})
    (hcyc : S0xCycUD s0x_S24 r ({6} ∪ W) (Finset.univ \ ({6} ∪ W)))
    (hpos : ∀ t ∈ W, 0 < a2d F t) (hneg : ∀ t ∈ ({5, 7, 8} : Finset (Fin 9)), t ∉ W → a2d F t < 0)
    (hu : IsCyclicUnimodal (skipAt (fun i => a2z x (r i)) 0)) :
    CaseRes F 2 5 0 {6} {5, 7, 8} (N := N) r :=
  ⟨W, hW, hcyc, hpos, hneg, hu⟩

/-- Residual facts of letter A2 (view `m2 = footVec (x 2) (x 5) (x 0)`). -/
def A2Facts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < footLam (x 2) (x 5) (x 0) ∧ footLam (x 2) (x 5) (x 0) < 1 ∧
  0 < a2d F 7 ∧ a2d F 8 < 0 ∧ a2d F 5 ≠ 0 ∧
  a2z x 6 < a2z x 5 ∧ a2z x 6 < a2z x 3 ∧ a2z x 3 ≠ a2z x 5 ∧
  (0 < a2d F 5 → a2z x 1 < a2z x 5 ∧ a2z x 1 ≠ a2z x 3 ∧ a2z x 1 ≠ a2z x 6)

theorem resA2_of_facts {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (hf : A2Facts F) : ResA2 F := by
  obtain ⟨h0, h1, n7, n8, n5, z65, z63, z35, hP⟩ := hf
  refine ⟨h0, h1, ?_⟩
  rcases lt_or_gt_of_ne n5 with d5 | d5
  · -- N5 < 0 : rim 2-5-3-6
    exact Or.inl (case_mkA2 F (N := 3) {7} (by decide) (by decide) (by simp [*]) (by simp [*])
      (uni3 _ z35.symm z65.ne' z63.ne'))
  · -- N5 > 0 : rim 2-5-3-6-1
    obtain ⟨z15, z13, z16⟩ := hP d5
    refine Or.inr (case_mkA2 F (N := 4) {5, 7} (by decide) (by decide) (by simp [*]) (by simp [*]) ?_)
    exact uni4 _ z35.symm z65.ne' z15.ne' z63.ne' z13.symm z16.symm (Or.inr (Or.inr (Or.inl z63)))
      (Or.inr (Or.inl z15))

/-! ### Letter A3 -/

noncomputable def a3z (x : Fin 7 → ℝ³) (i : Fin 7) : ℝ := ⟪x i, footVec (x 0) (x 4) (x 6)⟫
noncomputable def a3d {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) : ℝ :=
  ⟪F.N t, footVec (x 0) (x 4) (x 6)⟫

theorem case_mkA3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {N : ℕ} [NeZero N] {r : ZMod (N + 1) → Fin 7}
    (W : Finset (Fin 9)) (hW : W ⊆ {0, 2, 6})
    (hcyc : S0xCycUD s0x_S24 r ({3} ∪ W) (Finset.univ \ ({3} ∪ W)))
    (hpos : ∀ t ∈ W, 0 < a3d F t) (hneg : ∀ t ∈ ({0, 2, 6} : Finset (Fin 9)), t ∉ W → a3d F t < 0)
    (hu : IsCyclicUnimodal (skipAt (fun i => a3z x (r i)) 0)) :
    CaseRes F 0 4 6 {3} {0, 2, 6} (N := N) r :=
  ⟨W, hW, hcyc, hpos, hneg, hu⟩

/-- Residual facts of letter A3 (view `m3 = footVec (x 0) (x 4) (x 6)`). -/
def A3Facts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < footLam (x 0) (x 4) (x 6) ∧ footLam (x 0) (x 4) (x 6) < 1 ∧
  0 < a3d F 0 ∧ 0 < a3d F 2 ∧ 0 < a3d F 6 ∧
  a3z x 2 < a3z x 3 ∧ a3z x 1 < a3z x 4 ∧ a3z x 4 ≠ a3z x 3 ∧ a3z x 4 ≠ a3z x 2 ∧
  a3z x 3 ≠ a3z x 1 ∧ a3z x 2 ≠ a3z x 1

theorem resA3_of_facts {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (hf : A3Facts F) : ResA3 F := by
  obtain ⟨h0, h1, n0, n2, n6, z23, z14, e43, e42, e31, e21⟩ := hf
  refine ⟨h0, h1, Or.inl (case_mkA3 F (N := 4) {0, 2, 6} (by decide) (by decide) (by simp [*]) (by simp [*]) ?_)⟩
  exact uni4 _ e43 e42 z14.ne' z23.ne' e31 e21 (Or.inr (Or.inr (Or.inl z23))) (Or.inr (Or.inl z14))

/-! ### The split -/

/-- **Cell A, split form.**  Either `A1 = f8(4,6,3)` applies (foot of apex 3 inside chord 4-6, plus `A1Facts`), or
`A2 = f2(2,5,0)` (`A2Facts`) or `A3 = f4(0,4,6)` (`A3Facts`).  SAMPLED (exact, 71 cell-A points of `g12Rpt.txt`):
first disjunct on 57, second on the 12 further points with `lam1 < 0` and `lam2 in (0,1)`, third on the last 2. -/
def G12CellA_split : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ →
    ¬ LetterOK x F → ¬ LetterOK (x ∘ pi24) (sym24 F) → 1 < omega3 x →
    (0 < footLam (x 4) (x 6) (x 3) ∧ footLam (x 4) (x 6) (x 3) < 1 ∧ A1Facts F s) ∨ A2Facts F ∨ A3Facts F

theorem g12CellA_of_split (h : G12CellA_split) : G12RemCellA := by
  intro x F s τ hG h1 h2 ho
  rcases h x F s τ hG h1 h2 ho with ⟨l0, l1, hf⟩ | hf | hf
  · exact rupert_of_resA1 (resA1_of_facts hG.1 l0 l1 hf)
  · exact rupert_of_resA2 (resA2_of_facts hf)
  · exact rupert_of_resA3 (resA3_of_facts hf)

end Minimality.G12CellASplit
