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

/-- Depth of `x i` along the letter-1 view. -/
noncomputable def l1z (x : Fin 7 → ℝ³) (i : Fin 7) : ℝ := ⟪x i, footVec (x 2) (x 5) (x 3)⟫

/-- `<N_t, m>` for the letter-1 view. -/
noncomputable def l1d {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) : ℝ :=
  ⟪F.N t, footVec (x 2) (x 5) (x 3)⟫

/-! ### Automatic facts -/

theorem dd2_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < l1d F 2 :=
  inner_foot_pos F (a := 2) (b := 5) (c := 3) (by decide) (by decide) (by decide)

theorem dd6_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : l1d F 6 = 0 :=
  footVec_perp (kfacet_perp F (p := 2) (q := 3) (by decide) (by decide))
    (kfacet_perp F (p := 5) (q := 3) (by decide) (by decide))

/-- Claim (1) of A401: `N0 . m > 0` (file sign) from `0 < lam < 1` and `¬FacetCellF F`. -/
theorem dd0_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h0 : 0 < footLam (x 2) (x 5) (x 3)) (h1 : footLam (x 2) (x 5) (x 3) < 1) : 0 < l1d F 0 := by
  by_contra hn
  push Not at hn
  refine facetCell_pert' F hFC 2 (footVec (x 2) (x 5) (x 3)) (x 6 - x 2) (Or.inl (dd2_pos F)) ?_
  intro s hs
  have hs' : s = 0 ∨ s = 6 ∨ s = 3 := by
    have : s ∈ ({0, 6, 3} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simpa using this
  rcases hs' with rfl | rfl | rfl
  · right
    refine ⟨hn, ?_⟩
    rw [F.inner_sub, F.zero 0 2 (by decide)]
    have := F.neg 0 6 (by decide)
    linarith
  · right
    refine ⟨(dd6_zero F).le, ?_⟩
    rw [F.inner_sub, F.zero 6 2 (by decide)]
    have := F.neg 6 6 (by decide)
    linarith
  · left
    exact inner_foot_neg F h0 h1 (by decide) (by decide)

theorem foot_ne {x : Fin 7 → ℝ³} (h0 : 0 < footLam (x 2) (x 5) (x 3)) : x 2 ≠ x 5 := by
  intro h
  rw [h] at h0
  simp [footLam] at h0

theorem zf_25 {x : Fin 7 → ℝ³} (h0 : 0 < footLam (x 2) (x 5) (x 3)) : l1z x 2 = l1z x 5 :=
  footVec_tie (foot_ne h0)

theorem zf_3 {x : Fin 7 → ℝ³} (h0 : 0 < footLam (x 2) (x 5) (x 3)) :
    l1z x 3 = l1z x 5 - ⟪footVec (x 2) (x 5) (x 3), footVec (x 2) (x 5) (x 3)⟫ := by
  have e : x 3 - x 5 = -(footVec (x 2) (x 5) (x 3)) + (1 - footLam (x 2) (x 5) (x 3)) • (x 2 - x 5) := by
    rw [footVec_eq]; module
  have h25 := zf_25 h0
  have := congrArg (fun v => ⟪v, footVec (x 2) (x 5) (x 3)⟫) e
  simp only [inner_sub_left, inner_add_left, inner_neg_left, real_inner_smul_left] at this
  unfold l1z at h25 ⊢
  nlinarith [this]

/-- `[ID-Z4-Z0-M625]` in file sign: `s (z4 - z0) = -|m|^2 + (1 - t)(z5 - z0)`. -/
theorem id_z4_z0 {x : Fin 7 → ℝ³} {s t : ℝ} (h0 : 0 < footLam (x 2) (x 5) (x 3))
    (hx : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    s * (l1z x 4 - l1z x 0) =
      -⟪footVec (x 2) (x 5) (x 3), footVec (x 2) (x 5) (x 3)⟫ + (1 - t) * (l1z x 5 - l1z x 0) := by
  have h3 := zf_3 h0
  have := congrArg (fun v => ⟪v, footVec (x 2) (x 5) (x 3)⟫) hx
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at this
  unfold l1z at h3 ⊢
  nlinarith [this]

/-- `[ID-Z4-Z5-M625]` in file sign. -/
theorem id_z4_z5 {x : Fin 7 → ℝ³} {s t : ℝ} (h0 : 0 < footLam (x 2) (x 5) (x 3))
    (hx : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    s * (l1z x 4 - l1z x 5) =
      -⟪footVec (x 2) (x 5) (x 3), footVec (x 2) (x 5) (x 3)⟫ + (s + t - 1) * (l1z x 0 - l1z x 5) := by
  have h1 := id_z4_z0 h0 hx
  nlinarith [h1]

/-- Condition under which `z4 < z0` is automatic. -/
def AutoCond (x : Fin 7 → ℝ³) (t : ℝ) : Prop :=
  (t ≤ 1 ∧ l1z x 3 ≤ l1z x 0) ∨ (1 ≤ t ∧ l1z x 0 ≤ l1z x 5)

theorem z4_lt_z0 {x : Fin 7 → ℝ³} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hnm : 0 < ⟪footVec (x 2) (x 5) (x 3), footVec (x 2) (x 5) (x 3)⟫)
    (h0 : 0 < footLam (x 2) (x 5) (x 3))
    (hx : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hA : AutoCond x t) : l1z x 4 < l1z x 0 := by
  have h1 := id_z4_z0 h0 hx
  have h3 := zf_3 h0
  have key : s * (l1z x 4 - l1z x 0) < 0 := by
    rcases hA with ⟨htt, hz⟩ | ⟨htt, hz⟩
    · nlinarith [mul_nonneg (sub_nonneg.2 htt) (sub_nonneg.2 hz), mul_pos ht hnm]
    · nlinarith [mul_nonneg (sub_nonneg.2 htt) (sub_nonneg.2 hz)]
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg hs.le (sub_nonneg.2 hc)]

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

def rim1_6 : ZMod 4 → Fin 7 := ![2, 5, 0, 1]

/-- `ResL1` plus the sixth rim of A401 (`2-5-0-1`, all of `N4, N1, N5` on the hidden side). -/
def ResL1Plus {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ResL1 F ∨ (0 < footLam (x 2) (x 5) (x 3) ∧ footLam (x 2) (x 5) (x 3) < 1 ∧
    CaseRes F 2 5 3 {2} {0, 1, 4, 5} (N := 3) rim1_6)

theorem inj1_6 : Function.Injective rim1_6 := by decide

theorem lcRows_of_resL1Plus {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : ResL1Plus F) :
    LCRows F 6 2 5 3 := by
  rcases h with h | ⟨h0, h1, h⟩
  · exact lcRows_of_resL1 h
  · exact lcRows_of_caseRes F (f := 6) (g := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
      (AP := {2}) (AN := {3, 7, 8}) (Fr := {0, 1, 4, 5}) (by decide) (by decide) (by decide) h0 h1 (N := 3)
      (by norm_num) inj1_6 (by decide) (by decide) (by decide) h

/-! ### The small residue -/

/-- The small residue of letter 1 (file sign; `t` is the `t` of `CoreRestDomain`). -/
def ResL1Small {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  0 < footLam (x 2) (x 5) (x 3) ∧ footLam (x 2) (x 5) (x 3) < 1 ∧
  l1d F 4 ≠ 0 ∧ l1d F 1 ≠ 0 ∧ l1d F 5 ≠ 0 ∧
  (0 < l1d F 4 → 0 < l1d F 1) ∧
  -- (+,+,+): rim 2-5-0-4-6
  (0 < l1d F 4 → 0 < l1d F 1 → 0 < l1d F 5 →
    l1z x 5 ≠ l1z x 0 ∧ l1z x 5 ≠ l1z x 4 ∧ l1z x 5 ≠ l1z x 6 ∧ l1z x 0 ≠ l1z x 6 ∧ l1z x 4 ≠ l1z x 6 ∧
    (¬ AutoCond x t → l1z x 4 < l1z x 0) ∧ (l1z x 0 < l1z x 5 ∨ l1z x 6 < l1z x 5 ∨ l1z x 6 < l1z x 4)) ∧
  -- (-,+,+): rim 2-5-0-6
  (l1d F 4 < 0 → 0 < l1d F 1 → 0 < l1d F 5 →
    l1z x 5 ≠ l1z x 0 ∧ l1z x 0 ≠ l1z x 6 ∧ l1z x 5 ≠ l1z x 6) ∧
  -- (-,-,+): rim 2-5-0-1-6
  (l1d F 4 < 0 → l1d F 1 < 0 → 0 < l1d F 5 →
    IsCyclicUnimodal (skipAt (fun i => l1z x (rim1_2 i)) 0)) ∧
  -- (-,+,-): rim 2-5-0-6-1
  (l1d F 4 < 0 → 0 < l1d F 1 → l1d F 5 < 0 →
    IsCyclicUnimodal (skipAt (fun i => l1z x (rim1_4 i)) 0)) ∧
  -- (+,+,-): rim 2-5-0-4-6-1
  (0 < l1d F 4 → 0 < l1d F 1 → l1d F 5 < 0 →
    IsCyclicUnimodal (skipAt (fun i => l1z x (rim1_5 i)) 0)) ∧
  -- (-,-,-): rim 2-5-0-1
  (l1d F 4 < 0 → l1d F 1 < 0 → l1d F 5 < 0 →
    l1z x 5 ≠ l1z x 0 ∧ l1z x 0 ≠ l1z x 1 ∧ l1z x 5 ≠ l1z x 1)

/-- literal bookkeeping for the cases. -/
theorem case_mk {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {N : ℕ} [NeZero N] {r : ZMod (N + 1) → Fin 7}
    (W : Finset (Fin 9)) (hW : W ⊆ {0, 1, 4, 5})
    (hcyc : S0xCycUD s0x_S24 r ({2} ∪ W) (Finset.univ \ ({2} ∪ W)))
    (hpos : ∀ t ∈ W, 0 < l1d F t) (hneg : ∀ t ∈ ({0, 1, 4, 5} : Finset (Fin 9)), t ∉ W → l1d F t < 0)
    (hu : IsCyclicUnimodal (skipAt (fun i => l1z x (r i)) 0)) :
    CaseRes F 2 5 3 {2} {0, 1, 4, 5} (N := N) r :=
  ⟨W, hW, hcyc, hpos, hneg, hu⟩

theorem resL1Plus_of_small {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (h : ResL1Small F t) : ResL1Plus F := by
  obtain ⟨h0, h1, n4, n1, n5, c41, hM1, hM2, hM3, hM4, hM5, hM6⟩ := h
  have hFC : ¬ FacetCellF F := Minimality.G13CornerProof.noFC hCR
  have d0 := dd0_pos F hFC h0 h1
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hnm : 0 < ⟪footVec (x 2) (x 5) (x 3), footVec (x 2) (x 5) (x 3)⟫ := by
    have := dd2_pos F
    unfold l1d at this
    exact real_inner_self_pos.2 (fun hz => by rw [hz, inner_zero_right] at this; exact lt_irrefl _ this)
  have hpos : ∀ (W : Finset (Fin 9)), True := fun _ => trivial
  clear hpos
  have h40 : (0 < l1d F 4 → 0 < l1d F 1 → 0 < l1d F 5 → l1z x 4 < l1z x 0) → True := fun _ => trivial
  clear h40
  rcases lt_or_gt_of_ne n4 with d4 | d4 <;> rcases lt_or_gt_of_ne n1 with d1 | d1 <;>
    rcases lt_or_gt_of_ne n5 with d5 | d5
  · -- (-,-,-)
    right
    refine ⟨h0, h1, case_mk F (N := 3) {0} (by decide) (by decide) (by simp [*]) (by simp [*]) ?_⟩
    obtain ⟨a, b, c⟩ := hM6 d4 d1 d5
    exact uni3 _ a c b
  · -- (-,-,+)
    refine Or.inl ⟨h0, h1, Or.inr (Or.inl (case_mk F (N := 4) {0, 5} (by decide) (by decide) (by simp [*]) (by simp [*])
      (hM3 d4 d1 d5)))⟩
  · -- (-,+,-)
    refine Or.inl ⟨h0, h1, Or.inr (Or.inr (Or.inr (Or.inl (case_mk F (N := 4) {0, 1} (by decide) (by decide)
      (by simp [*]) (by simp [*]) (hM4 d4 d1 d5)))))⟩
  · -- (-,+,+)
    obtain ⟨a, b, c⟩ := hM2 d4 d1 d5
    exact Or.inl ⟨h0, h1, Or.inl (case_mk F (N := 3) {0, 1, 5} (by decide) (by decide) (by simp [*]) (by simp [*])
      (uni3 _ a c b))⟩
  · exact absurd (c41 d4) (not_lt.2 d1.le)
  · exact absurd (c41 d4) (not_lt.2 d1.le)
  · -- (+,+,-)
    refine Or.inl ⟨h0, h1, Or.inr (Or.inr (Or.inr (Or.inr (case_mk F (N := 5) {0, 1, 4} (by decide)
      (by decide) (by simp [*]) (by simp [*]) (hM5 d4 d1 d5)))))⟩
  · -- (+,+,+)
    obtain ⟨a, b, c, d, e, f, g⟩ := hM1 d4 d1 d5
    have h40 : l1z x 4 < l1z x 0 := by
      by_cases hA : AutoCond x t
      · exact z4_lt_z0 hs ht hnm h0 hx hA
      · exact f hA
    refine Or.inl ⟨h0, h1, Or.inr (Or.inr (Or.inl (case_mk F (N := 4) {0, 1, 4, 5} (by decide) (by decide)
      (by simp [*]) (by simp [*]) ?_)))⟩
    refine uni4 _ a b c (ne_of_gt h40) d e (Or.inr (Or.inr (Or.inl h40))) ?_
    rcases g with g | g | g
    · exact Or.inl g
    · exact Or.inr (Or.inl g)
    · exact Or.inr (Or.inr (Or.inr g))

/-! ### The reduction of `G11bT3'` -/

/-- `G11bT3'_res` with `ResL1` replaced by `ResL1Small F t`. -/
def G11bT3'_resSmall : Prop :=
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
    ¬ Bcov x F → ¬ Bcov (x ∘ pi24) (sym24 F) →
    S1G11b x → S1G11b (x ∘ pi24) → ResL1Small F t ∨ ResL2 F ∨ ResL3 F


theorem g11bT3'_of_resSmall (h : G11bT3'_resSmall) : G11bT3' := by
  intro x F s t hCR hFC' hL2 hR2 h012 h012' h126 hDown hCb h5pos hdisj hb hb' h1 h2
  rcases h x F s t hCR hFC' hL2 hR2 h012 h012' h126 hDown hCb h5pos hdisj hb hb' h1 h2 with h | h | h
  · exact isRupert_of_LCRows F (by decide) (by decide) (by decide)
      (lcRows_of_resL1Plus (resL1Plus_of_small hCR h))
  · exact isRupert_of_LCRows F (by decide) (by decide) (by decide) (lcRows_of_resL2 h)
  · exact isRupert_of_LCRows F (by decide) (by decide) (by decide) (lcRows_of_resL3 h)

end Minimality.G11bT3Small
