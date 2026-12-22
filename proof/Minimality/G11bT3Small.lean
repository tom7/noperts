module

public import Minimality.G11bT3Letter

@[expose] public section

/-!
# G11bT3Small: a smaller residue for letter 1 (`f6 a2 b5 c3`) of `G11bT3Letter`

File convention: `m = footVec (x 2) (x 5) (x 3)` (apex to chord), `z i = <x i, m>`, `l1d F t = <N_t, m>`.
(Carbon A401 uses `-m`; every sign below is flipped relative to A401.)
Derived (no residue): `l1d 0 > 0` (via `¬FacetCellF F`, perturbation), `l1d 8 < 0`, `l1d 2 > 0`, `l1d 3, l1d 7 < 0`
(already automatic in `lcRows_of_caseRes`), `z 2 = z 5`, `z 3 = z 5 - |m|^2`, and
`s (z4 - z0) = -|m|^2 + (1 - t)(z5 - z0)`, hence `z4 < z0` under `AutoCond`.
Residue `ResL1Small`: `0 < lam < 1`, nonvanishing of `l1d 4, l1d 1, l1d 5`, the convexity exclusion
`0 < l1d 4 -> 0 < l1d 1`, and per sign pattern only distinctness / one depth disjunction.
-/

namespace Minimality.G11bT3Small

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.W7Line Minimality.W6Circle
  Minimality.W6Views Minimality.G10DUWire Minimality.G10Core1 Minimality.G10Core2
  Minimality.G10Core3 Minimality.G11bCells Minimality.G11bCells2 Minimality.G13Letter635
open Minimality.T24.Kenobi Minimality.T24.Z0 Minimality.T24.ChamberAssembly
open Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain
open Minimality.ChainTails Minimality.ChainTails2 Minimality.ChainTails3 Minimality.ChainTails4
open Minimality.ChainTails5 Minimality.ChainTails6 Minimality.ChainTails7 Minimality.ChainTails8
open Minimality.ChainTails10 Minimality.ChainTails12
open Minimality.MuReciprocal Minimality.ChainTails9
open Minimality.RimBridge24
open Minimality.G11bT3Letter

/-- Copy of the (private) perturbation lemma of `ChainAssembly`. -/
theorem facetCell_pert' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hFC : ¬ FacetCellF F) (t : Fin 9) (u w : ℝ³)
    (ht : 0 < ⟪F.N t, u⟫ ∨ (⟪F.N t, u⟫ = 0 ∧ 0 < ⟪F.N t, w⟫))
    (hnb : ∀ s ∈ Minimality.T24.Z0.nb t,
      ⟪F.N s, u⟫ < 0 ∨ (⟪F.N s, u⟫ ≤ 0 ∧ ⟪F.N s, w⟫ < 0)) : False := by
  let g : Fin 9 → ℝ := fun i =>
    if ⟪F.N i, u⟫ = 0 then 1 else |⟪F.N i, u⟫| / (|⟪F.N i, w⟫| + 1)
  have hg_pos : ∀ i : Fin 9, 0 < g i := fun i => by
    dsimp only [g]
    split_ifs with h
    · norm_num
    · exact div_pos (abs_pos.mpr h) (by positivity)
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty g
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hg_pos i
  let ε : ℝ := m / 2
  have hε_pos : 0 < ε := half_pos hm_pos
  have hε_le : ∀ i : Fin 9, ⟪F.N i, u⟫ ≠ 0 → ε * |⟪F.N i, w⟫| < |⟪F.N i, u⟫| := fun i hi => by
    have hm_le : m ≤ g i := Finset.inf'_le g (Finset.mem_univ i)
    have hgi : g i = |⟪F.N i, u⟫| / (|⟪F.N i, w⟫| + 1) := by simp [g, hi]
    have hεm : ε ≤ m := half_le_self hm_pos.le
    have h1 : ε * (|⟪F.N i, w⟫| + 1) ≤ |⟪F.N i, u⟫| := by
      have hden : 0 < |⟪F.N i, w⟫| + 1 := by positivity
      exact (le_div_iff₀ hden).mp (by linarith)
    nlinarith
  refine hFC ⟨t, u + ε • w, ?_, ?_⟩
  · rw [inner_add_right, real_inner_smul_right]
    rcases ht with ht_pos | ⟨ht_zero, htw_pos⟩
    · have hbd := hε_le t ht_pos.ne'
      rw [abs_of_pos ht_pos] at hbd
      nlinarith [neg_le_abs ⟪F.N t, w⟫]
    · rw [ht_zero, zero_add]
      exact mul_pos hε_pos htw_pos
  · intro s hs
    rw [inner_add_right, real_inner_smul_right]
    rcases hnb s hs with hs_neg | ⟨hs_le, hsw_neg⟩
    · have hbd := hε_le s hs_neg.ne
      rw [abs_of_neg hs_neg] at hbd
      nlinarith [le_abs_self ⟪F.N s, w⟫]
    · nlinarith [mul_neg_of_pos_of_neg hε_pos hsw_neg]

/-! ### Automatic facts -/

/-! ### Cycle helpers -/

theorem cl3 : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
theorem cl4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

theorem sk3 (z : ZMod 4 → ℝ) :
    skipAt z 0 0 = z 1 ∧ skipAt z 0 1 = z 2 ∧ skipAt z 0 2 = z 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold skipAt; congr 1)

theorem sk4 (z : ZMod 5 → ℝ) :
    skipAt z 0 0 = z 1 ∧ skipAt z 0 1 = z 2 ∧ skipAt z 0 2 = z 3 ∧ skipAt z 0 3 = z 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold skipAt; congr 1)

theorem uni3 (z : ZMod 4 → ℝ) (h12 : z 1 ≠ z 2) (h13 : z 1 ≠ z 3) (h23 : z 2 ≠ z 3) :
    IsCyclicUnimodal (skipAt z 0) := by
  obtain ⟨e0, e1, e2⟩ := sk3 z
  refine isCyclicUnimodal_three _ ?_
  intro i j h
  rcases cl3 i with rfl | rfl | rfl <;> rcases cl3 j with rfl | rfl | rfl <;>
    simp only [e0, e1, e2] at h <;>
    first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›

theorem uni4 (z : ZMod 5 → ℝ) (h12 : z 1 ≠ z 2) (h13 : z 1 ≠ z 3) (h14 : z 1 ≠ z 4)
    (h23 : z 2 ≠ z 3) (h24 : z 2 ≠ z 4) (h34 : z 3 ≠ z 4)
    (hn : z 1 < z 2 ∨ z 1 < z 4 ∨ z 3 < z 2 ∨ z 3 < z 4)
    (hp : z 2 < z 1 ∨ z 4 < z 1 ∨ z 2 < z 3 ∨ z 4 < z 3) :
    IsCyclicUnimodal (skipAt z 0) := by
  obtain ⟨e0, e1, e2, e3⟩ := sk4 z
  refine Minimality.RimCell.isCyclicUnimodal_four _ ?_ ?_ ?_
  · intro i j h
    rcases cl4 i with rfl | rfl | rfl | rfl <;> rcases cl4 j with rfl | rfl | rfl | rfl <;>
      simp only [e0, e1, e2, e3] at h <;>
      first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
  · simpa only [e0, e1, e2, e3] using hn
  · simpa only [e0, e1, e2, e3] using hp

/-! ### The extra (sixth) rim `2-5-0-1` and the extended residue -/

/-! ### The small residue -/

/-! ### The reduction of `G11bT3'` -/

end Minimality.G11bT3Small
