module

public import Minimality.G13TieC

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G13Corner: formalization of Carbon A370 (flipped view `v1'(t) = (x0 - x2) - t N0`, facet cells, narrowed corner)
-/

namespace Minimality.G13CornerProof

open scoped RealInnerProductSpace
open Filter Topology
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.T24.Z0 Minimality.T24.ChamberAssembly
  Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain Minimality.MuReciprocal
  Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
  Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails6 Minimality.ChainTails13
  Minimality.ViewA Minimality.G13ViewA Minimality.G13ViewA2 Minimality.G13Carbon Minimality.W7Circle
  Minimality.G13Generic Minimality.G13Kill Minimality.G13Assembly2 Minimality.G13Tie Minimality.G13Q
  Minimality.RimCell Minimality.Circle012Lex Minimality.RimBridge24 Minimality.RimBridge Minimality.ViewP
  Minimality.EdgeOrient24 Minimality.G13TieProof Minimality.G13TieCProof

variable {x : Fin 7 → ℝ³}

/-! ### 0. Small helpers -/

theorem nonpos_of_lexneg {a b c : ℝ} (h : LexPos3 (-a) (-b) (-c)) : a ≤ 0 := by
  rcases h with h | ⟨h, _⟩ <;> linarith

theorem nonneg_of_lexpos {a b c : ℝ} (h : LexPos3 a b c) : 0 ≤ a := by
  rcases h with h | ⟨h, _⟩ <;> linarith

theorem lneg_of_LPv {F : S0xFac 9 s0x_S24 x} {u v1 v2 : ℝ³} {k : Fin 9} (h : LPv u v1 v2 (-F.N k)) :
    LexPos3 (-⟪F.N k, u⟫) (-⟪F.N k, v1⟫) (-⟪F.N k, v2⟫) := by
  have h' := h
  unfold LPv at h'
  simpa only [inner_neg_left] using h'

theorem ev_small_neg {a b : ℝ} (ha : a < 0) : ∀ᶠ τ : ℝ in nhdsWithin 0 (Set.Ioi 0), a + τ * b < 0 := by
  have hg : Tendsto (fun τ : ℝ => a + τ * b) (nhds 0) (nhds (a + 0 * b)) :=
    (Continuous.tendsto (by fun_prop) 0)
  have h0 : a + 0 * b < 0 := by simpa using ha
  have := Filter.Tendsto.eventually_lt_const h0 hg
  exact Filter.Eventually.filter_mono nhdsWithin_le_nhds this

theorem ev_small_pos {a b : ℝ} (ha : 0 < a) : ∀ᶠ τ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < a + τ * b := by
  have hg : Tendsto (fun τ : ℝ => a + τ * b) (nhds 0) (nhds (a + 0 * b)) :=
    (Continuous.tendsto (by fun_prop) 0)
  have h0 : 0 < a + 0 * b := by simpa using ha
  have := Filter.Tendsto.eventually_const_lt h0 hg
  exact Filter.Eventually.filter_mono nhdsWithin_le_nhds this

/-! ### 1. Lexicographic facet-cell lemma -/

theorem lex3_ev_pos {a b c : ℝ} (h : LexPos3 a b c) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < a + ε * b + ε ^ 2 * c := by
  have hpos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  rcases h with ha | ⟨ha, hb | ⟨hb, hc⟩⟩
  · have hg : Tendsto (fun ε : ℝ => a + ε * b + ε ^ 2 * c) (nhds 0) (nhds (a + 0 * b + 0 ^ 2 * c)) :=
      (Continuous.tendsto (by fun_prop) 0)
    have h0 : 0 < a + 0 * b + 0 ^ 2 * c := by simpa using ha
    have := Filter.Tendsto.eventually_const_lt h0 hg
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds this
  · have hg : Tendsto (fun ε : ℝ => b + ε * c) (nhds 0) (nhds (b + 0 * c)) :=
      (Continuous.tendsto (by fun_prop) 0)
    have hb0 : 0 < b + 0 * c := by simpa using hb
    have h1 := Filter.Eventually.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      (Filter.Tendsto.eventually_const_lt hb0 hg)
    filter_upwards [hpos, h1] with ε he hb'
    have e : a + ε * b + ε ^ 2 * c = ε * (b + ε * c) := by rw [ha]; ring
    rw [e]; exact mul_pos he hb'
  · filter_upwards [hpos] with ε he
    rw [ha, hb]; simp only [zero_add, mul_zero, add_zero]; positivity

theorem lex3_ev_neg {a b c : ℝ} (h : LexPos3 (-a) (-b) (-c)) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), a + ε * b + ε ^ 2 * c < 0 := by
  filter_upwards [lex3_ev_pos h] with ε h'
  linarith

/-- **Lex facet cell.**  If facet `t` is lex-facing at the view `(u, v1, v2)` and all its neighbours are lex-away,
`FacetCellF F` holds (perturb `u` to `u + ε v1 + ε² v2`). -/
theorem facetCell_of_lex3 {F : S0xFac 9 s0x_S24 x} (hFC : ¬ FacetCellF F) (t : Fin 9) (u v1 v2 : ℝ³)
    (ht : LexPos3 ⟪F.N t, u⟫ ⟪F.N t, v1⟫ ⟪F.N t, v2⟫)
    (hnb : ∀ s ∈ Minimality.T24.Z0.nb t,
      LexPos3 (-⟪F.N s, u⟫) (-⟪F.N s, v1⟫) (-⟪F.N s, v2⟫)) : False := by
  have e1 := lex3_ev_pos ht
  have e2 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ s ∈ Minimality.T24.Z0.nb t,
      ⟪F.N s, u⟫ + ε * ⟪F.N s, v1⟫ + ε ^ 2 * ⟪F.N s, v2⟫ < 0 :=
    (Filter.eventually_all_finset _).2 (fun s hs => lex3_ev_neg (hnb s hs))
  obtain ⟨ε, h1, h2⟩ := (e1.and e2).exists
  refine hFC ⟨t, u + ε • v1 + ε ^ 2 • v2, ?_, fun s hs => ?_⟩
  · simpa [inner_add_right, real_inner_smul_right] using h1
  · simpa [inner_add_right, real_inner_smul_right] using h2 s hs

/-- The same with the view negated (facet `t` lex-away, all neighbours lex-facing). -/
theorem facetCell_of_lex3_neg {F : S0xFac 9 s0x_S24 x} (hFC : ¬ FacetCellF F) (t : Fin 9) (u v1 v2 : ℝ³)
    (ht : LexPos3 (-⟪F.N t, u⟫) (-⟪F.N t, v1⟫) (-⟪F.N t, v2⟫))
    (hnb : ∀ s ∈ Minimality.T24.Z0.nb t, LexPos3 ⟪F.N s, u⟫ ⟪F.N s, v1⟫ ⟪F.N s, v2⟫) : False :=
  facetCell_of_lex3 hFC t (-u) (-v1) (-v2) (by simpa [inner_neg_right] using ht)
    (fun s hs => by simpa [inner_neg_right] using hnb s hs)

/-- **Fact F-N8 (A370).**  The edge-neighbours of facet 8 are `{3, 4, 7}`: if `N3, N4, N7` are lex-negative at a view,
`N8` cannot be lex-positive. -/
theorem fN8_lex {F : S0xFac 9 s0x_S24 x} (hFC : ¬ FacetCellF F) (u v1 v2 : ℝ³)
    (h3 : LexPos3 (-⟪F.N 3, u⟫) (-⟪F.N 3, v1⟫) (-⟪F.N 3, v2⟫))
    (h4 : LexPos3 (-⟪F.N 4, u⟫) (-⟪F.N 4, v1⟫) (-⟪F.N 4, v2⟫))
    (h7 : LexPos3 (-⟪F.N 7, u⟫) (-⟪F.N 7, v1⟫) (-⟪F.N 7, v2⟫)) :
    ¬ LPv u v1 v2 (F.N 8) := by
  intro h8
  refine facetCell_of_lex3 hFC 8 u v1 v2 h8 ?_
  intro s hs
  have e : Minimality.T24.Z0.nb 8 = {3, 4, 7} := by decide
  rw [e] at hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl <;> assumption

/-- Consequently `N8` is lex-negative (or invisible, impossible for a frame). -/
theorem fN8_neg {F : S0xFac 9 s0x_S24 x} (hFC : ¬ FacetCellF F) (u v1 v2 : ℝ³)
    (h3 : LexPos3 (-⟪F.N 3, u⟫) (-⟪F.N 3, v1⟫) (-⟪F.N 3, v2⟫))
    (h4 : LexPos3 (-⟪F.N 4, u⟫) (-⟪F.N 4, v1⟫) (-⟪F.N 4, v2⟫))
    (h7 : LexPos3 (-⟪F.N 7, u⟫) (-⟪F.N 7, v1⟫) (-⟪F.N 7, v2⟫)) :
    LexPos3 (-⟪F.N 8, u⟫) (-⟪F.N 8, v1⟫) (-⟪F.N 8, v2⟫) ∨ ZvA u v1 v2 (F.N 8) := by
  rcases LPv_trich u v1 v2 (F.N 8) with h | h | h
  · exact absurd h (fN8_lex hFC u v1 v2 h3 h4 h7)
  · exact Or.inl (lneg_of_LPv h)
  · exact Or.inr h

theorem noFC {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) : ¬ FacetCellF F :=
  hCR.2.1.1.2.1

/-! ### 2. The flipped view `v1'(τ) = (x0 - x2) - τ N0`, `v2' = V012 × v1'` -/

noncomputable def v1p (F : S0xFac 9 s0x_S24 x) (τ : ℝ) : ℝ³ := (x 0 - x 2) + τ • (-F.N 0)

noncomputable def v2p (F : S0xFac 9 s0x_S24 x) (τ : ℝ) : ℝ³ := Minimality.cross (V012 x) (v1p F τ)

theorem inner_v1p (F : S0xFac 9 s0x_S24 x) (τ : ℝ) (w : ℝ³) :
    ⟪w, v1p F τ⟫ = -⟪w, x 2 - x 0⟫ + τ * ⟪w, -F.N 0⟫ := by
  rw [v1p, inner_add_right, real_inner_smul_right, show x 0 - x 2 = -(x 2 - x 0) by abel, inner_neg_right]

theorem inner_v1t_gen (F : S0xFac 9 s0x_S24 x) (τ : ℝ) (w : ℝ³) :
    ⟪w, v1t F τ⟫ = ⟪w, x 2 - x 0⟫ + τ * ⟪w, -F.N 0⟫ := by
  rw [v1t, inner_add_right, real_inner_smul_right]

theorem v1p_N0 (F : S0xFac 9 s0x_S24 x) (B : TCBase F) (τ : ℝ) :
    ⟪F.N 0, v1p F τ⟫ = -(τ * ⟪F.N 0, F.N 0⟫) := by
  rw [inner_v1p, B.hP0, inner_neg_right]; ring

theorem v1p_P (F : S0xFac 9 s0x_S24 x) (B : TCBase F) (τ : ℝ) :
    ⟪x 2 - x 0, v1p F τ⟫ = -⟪x 2 - x 0, x 2 - x 0⟫ := by
  have h : ⟪x 2 - x 0, F.N 0⟫ = 0 := by rw [real_inner_comm]; exact B.hP0
  rw [inner_v1p, inner_neg_right, h]; ring

theorem det_gen (F : S0xFac 9 s0x_S24 x) (B : TCBase F) {v1 : ℝ³} (hv : ⟪F.N 0, v1⟫ < 0) :
    Minimality.det3 (V012 x) v1 (Minimality.cross (V012 x) v1) ≠ 0 := by
  have hcr : Minimality.cross (V012 x) v1 ≠ 0 := by
    intro hz
    have h1 := inner_cross_cross' (V012 x) v1 (V012 x) (F.N 0)
    have hVN : ⟪V012 x, F.N 0⟫ = 0 := by rw [real_inner_comm]; exact B.hf0
    have hvN : ⟪v1, F.N 0⟫ < 0 := by rw [real_inner_comm]; exact hv
    rw [hz, inner_zero_left, hVN] at h1
    have := real_inner_self_pos.mpr B.hVne
    nlinarith [mul_neg_of_pos_of_neg this hvN]
  have : Minimality.det3 (V012 x) v1 (Minimality.cross (V012 x) v1) =
      ⟪Minimality.cross (V012 x) v1, Minimality.cross (V012 x) v1⟫ := rfl
  rw [this]; exact (real_inner_self_pos.mpr hcr).ne'

theorem kit_det_p (F : S0xFac 9 s0x_S24 x) (B : TCBase F) {τ : ℝ} (hτ : 0 < τ) :
    Minimality.det3 (V012 x) (v1p F τ) (v2p F τ) ≠ 0 :=
  det_gen F B (by rw [v1p_N0 F B]; nlinarith [mul_pos hτ B.hN0sq])

theorem kit_N0_p (F : S0xFac 9 s0x_S24 x) (B : TCBase F) {τ : ℝ} (hτ : 0 < τ) :
    LexPos3 (-⟪F.N 0, V012 x⟫) (-⟪F.N 0, v1p F τ⟫) (-⟪F.N 0, v2p F τ⟫) :=
  Or.inr ⟨by rw [B.hf0]; simp, Or.inl (by rw [v1p_N0 F B τ]; nlinarith [mul_pos hτ B.hN0sq])⟩

/-- `z2 < z0` at level 1 (the flip). -/
theorem kit_o20p (F : S0xFac 9 s0x_S24 x) (B : TCBase F) (τ : ℝ) :
    zl (V012 x) (v1p F τ) (v2p F τ) (x 2) < zl (V012 x) (v1p F τ) (v2p F τ) (x 0) := by
  rw [← LPv_iff_lt]
  refine Or.inr ⟨?_, Or.inl ?_⟩
  · rw [inner_diff_h B.hMpos.ne', B.hh0, B.hh2]; ring
  · show 0 < ⟪x 0 - x 2, v1p F τ⟫
    rw [show x 0 - x 2 = -(x 2 - x 0) by abel, inner_neg_left, v1p_P F B]
    have := B.hPpos; linarith

/-! ### 3. Level-1 pairings with `P = x2 - x0` -/

theorem np3 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 2 - x 0⟫ < 0 := by
  rw [F.inner_sub, F.zero 3 0 (by decide)]
  have := F.neg 3 2 (by decide); linarith

theorem np6 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 6, x 2 - x 0⟫ := by
  rw [F.inner_sub, F.zero 6 2 (by decide)]
  have := F.neg 6 0 (by decide); linarith

theorem np7 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 7, x 2 - x 0⟫ := by
  rw [F.inner_sub, F.zero 7 2 (by decide)]
  have := F.neg 7 0 (by decide); linarith

theorem det_VPN (F : S0xFac 9 s0x_S24 x) (B : TCBase F) :
    Minimality.det3 (V012 x) (x 2 - x 0) (-F.N 0) ≠ 0 := by
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hN0ne : F.N 0 ≠ 0 := fun h0 => by
    have := B.hN0sq; rw [h0] at this; simp at this
  refine det3_ne_of_orth _ _ _ B.hVne (sub_ne_zero.mpr (hinj.ne (by decide)))
    (neg_ne_zero.mpr hN0ne) ?_ ?_ ?_
  · rw [real_inner_comm, inner_diff_h B.hMpos.ne', B.hh2, B.hh0]; ring
  · rw [inner_neg_right, real_inner_comm, B.hf0, neg_zero]
  · rw [inner_neg_right, real_inner_comm, B.hP0, neg_zero]

/-- `N3` and `N6` cannot both be orthogonal to `V012` and `N0` (they would be parallel, but they share the edge 35). -/
theorem n3_n6_not_par (F : S0xFac 9 s0x_S24 x) (B : TCBase F)
    (h3V : ⟪F.N 3, V012 x⟫ = 0) (h3b : ⟪F.N 3, -F.N 0⟫ = 0)
    (h6V : ⟪F.N 6, V012 x⟫ = 0) (h6b : ⟪F.N 6, -F.N 0⟫ = 0) : False := by
  have hw : (⟪F.N 6, x 2 - x 0⟫ • F.N 3 - ⟪F.N 3, x 2 - x 0⟫ • F.N 6) = 0 := by
    refine zv_zero (det_VPN F B) ?_ ?_ ?_
    · simp only [inner_sub_left, real_inner_smul_left, h3V, h6V]; ring
    · simp only [inner_sub_left, real_inner_smul_left]; ring
    · simp only [inner_sub_left, real_inner_smul_left, h3b, h6b]; ring
  have h1 : ⟪(⟪F.N 6, x 2 - x 0⟫ • F.N 3 - ⟪F.N 3, x 2 - x 0⟫ • F.N 6), x 2 - x 5⟫ = 0 := by
    rw [hw, inner_zero_left]
  simp only [inner_sub_left, real_inner_smul_left, F.inner_sub] at h1
  rw [F.zero 6 2 (by decide), F.zero 6 5 (by decide), F.zero 3 5 (by decide)] at h1
  have h2 := np6 F
  have h3 := F.neg 3 2 (by decide)
  have h4 := F.neg 6 0 (by decide)
  nlinarith [mul_pos (neg_pos.2 h4) (neg_pos.2 h3)]

/-! ### 4. Pure unimodality lemmas -/

theorem uniC4_of {α : Type*} [LinearOrder α] (f : ZMod 4 → α) (p : ZMod 4)
    (h0 : p ≠ 0 → f 0 < f 3 ∨ f 0 < f 1) (h1 : p ≠ 1 → f 1 < f 0 ∨ f 1 < f 2)
    (h2 : p ≠ 2 → f 2 < f 1 ∨ f 2 < f 3) (h3 : p ≠ 3 → f 3 < f 2 ∨ f 3 < f 0) : UniC f := by
  refine ⟨p, fun i hi => ?_⟩
  have t : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have e0 : (0 : ZMod 4) - 1 = 3 := by decide
  have e1 : (1 : ZMod 4) - 1 = 0 := by decide
  have e2 : (2 : ZMod 4) - 1 = 1 := by decide
  have e3 : (3 : ZMod 4) - 1 = 2 := by decide
  have f0 : (0 : ZMod 4) + 1 = 1 := by decide
  have f1 : (1 : ZMod 4) + 1 = 2 := by decide
  have f2 : (2 : ZMod 4) + 1 = 3 := by decide
  have f3 : (3 : ZMod 4) + 1 = 0 := by decide
  rcases t i with rfl | rfl | rfl | rfl <;> simp only [e0, e1, e2, e3, f0, f1, f2, f3]
  · exact h0 hi.symm
  · exact h1 hi.symm
  · exact h2 hi.symm
  · exact h3 hi.symm

/-- Rim `0-2-3-5` at the flipped view (`f = z0, z2, z3, z5`): `z2 < z0` and `0` or `3` below `5`. -/
theorem uni2350 {α : Type*} [LinearOrder α] (f : ZMod 4 → α) (h10 : f 1 < f 0)
    (hL : f 0 < f 3 ∨ f 2 < f 3) (n23 : f 2 ≠ f 3) (n03 : f 0 ≠ f 3) : UniC f := by
  by_cases h : f 0 < f 3
  · rcases lt_or_gt_of_ne n23 with h' | h'
    · exact uniC4_of f 3 (by cl) (by cl) (by cl) (by cl)
    · exact uniC4_of f 2 (by cl) (by cl) (by cl) (by cl)
  · have h2 : f 2 < f 3 := hL.resolve_left h
    have h' : f 3 < f 0 := lt_of_le_of_ne (not_lt.1 h) n03.symm
    exact uniC4_of f 0 (by cl) (by cl) (by cl) (by cl)

/-- Rim `0-2-3-5` at the unflipped view: `z0 < z2 < z3`. -/
theorem uni2350b {α : Type*} [LinearOrder α] (f : ZMod 4 → α) (h01 : f 0 < f 1) (h12 : f 1 < f 2)
    (n23 : f 2 ≠ f 3) : UniC f := by
  rcases lt_or_gt_of_ne n23 with h' | h'
  · exact uniC4_of f 3 (by cl) (by cl) (by cl) (by cl)
  · exact uniC4_of f 2 (by cl) (by cl) (by cl) (by cl)

theorem uniP21 {α : Type*} [LinearOrder α] (f : ZMod 5 → α) (h10 : f 1 < f 0) (h21 : f 2 < f 1)
    (h41 : f 4 < f 1) (hm : f 3 < f 2 ∨ f 3 < f 4) : UniC f :=
  uniC5_of f 0 (by cl) (by cl) (by cl) (by cl) (by cl)

theorem uniP34 {α : Type*} [LinearOrder α] (f : ZMod 4 → α) (h10 : f 1 < f 0) (h21 : f 2 < f 1)
    (h31 : f 3 < f 1) : UniC f :=
  uniC4_of f 0 (by cl) (by cl) (by cl) (by cl)

theorem uniP534 {α : Type*} [LinearOrder α] (f : ZMod 5 → α) (h10 : f 1 < f 0) (h21 : f 2 < f 1)
    (h32 : f 3 < f 2) (h41 : f 4 < f 1) : UniC f :=
  uniC5_of f 0 (by cl) (by cl) (by cl) (by cl) (by cl)

/-- Rim `0-2-6-4`: `z0 < z2`, `z6 < z2`, `z4 < z0`. -/
theorem uni0264 {α : Type*} [LinearOrder α] (f : ZMod 4 → α) (h01 : f 0 < f 1) (h21 : f 2 < f 1)
    (h30 : f 3 < f 0) : UniC f :=
  uniC4_of f 1 (by cl) (by cl) (by cl) (by cl)

/-! ### 5. New rim bridges -/

theorem v012_rim2350 (F : S0xFac 9 s0x_S24 x) (u v1 v2 : ℝ³) (hu : u ≠ 0)
    (hN0 : LexPos3 (-⟪F.N 0, u⟫) (-⟪F.N 0, v1⟫) (-⟪F.N 0, v2⟫))
    (hN7 : LexPos3 (-⟪F.N 7, u⟫) (-⟪F.N 7, v1⟫) (-⟪F.N 7, v2⟫))
    (hN3 : LexPos3 (-⟪F.N 3, u⟫) (-⟪F.N 3, v1⟫) (-⟪F.N 3, v2⟫))
    (hN2 : LexPos3 ⟪F.N 2, u⟫ ⟪F.N 2, v1⟫ ⟪F.N 2, v2⟫)
    (hN6 : LexPos3 ⟪F.N 6, u⟫ ⟪F.N 6, v1⟫ ⟪F.N 6, v2⟫)
    (huni : UniC (fun i : ZMod 4 => zl u v1 v2 (x ((![0, 2, 3, 5] : ZMod 4 → Fin 7) i)))) :
    IsRupert (univ.image x) := by
  refine rimAny F u v1 v2 hu (by decide : 3 ≤ 4) ![0, 2, 3, 5]
    (by decide : Function.Injective (![0, 2, 3, 5] : ZMod 4 → Fin 7)) ![0, 7, 3, 3]
    ![2, 6, 6, 2] ?_ ?_ (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ (uniC_lpv u v1 v2 _ huni)
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i
    fin_cases i
    · exact edge02_02 F
    · show orientSign x * Minimality.det3 (x 3 - x 2) (F.N 7) (F.N 6) < 0
      rw [det3_perm23]; linarith [edge23_67 F]
    · exact edge35_36 F
    · show orientSign x * Minimality.det3 (x 0 - x 5) (F.N 3) (F.N 2) < 0
      rw [show x 0 - x 5 = -(x 5 - x 0) by abel, det3_neg_left, det3_perm23]
      linarith [edge05_23 F]
  · intro i; fin_cases i
    · exact hN0
    · exact hN7
    · exact hN3
    · exact hN3
  · intro i; fin_cases i
    · exact hN2
    · exact hN6
    · exact hN6
    · exact hN2

theorem v012_rim0264 (F : S0xFac 9 s0x_S24 x) (u v1 v2 : ℝ³) (hu : u ≠ 0)
    (hN0 : LexPos3 (-⟪F.N 0, u⟫) (-⟪F.N 0, v1⟫) (-⟪F.N 0, v2⟫))
    (hN5 : LexPos3 (-⟪F.N 5, u⟫) (-⟪F.N 5, v1⟫) (-⟪F.N 5, v2⟫))
    (hN4 : LexPos3 (-⟪F.N 4, u⟫) (-⟪F.N 4, v1⟫) (-⟪F.N 4, v2⟫))
    (hN2 : LexPos3 ⟪F.N 2, u⟫ ⟪F.N 2, v1⟫ ⟪F.N 2, v2⟫)
    (hN7 : LexPos3 ⟪F.N 7, u⟫ ⟪F.N 7, v1⟫ ⟪F.N 7, v2⟫)
    (hN8 : LexPos3 ⟪F.N 8, u⟫ ⟪F.N 8, v1⟫ ⟪F.N 8, v2⟫)
    (hN3 : LexPos3 ⟪F.N 3, u⟫ ⟪F.N 3, v1⟫ ⟪F.N 3, v2⟫)
    (huni : UniC (fun i : ZMod 4 => zl u v1 v2 (x ((![0, 2, 6, 4] : ZMod 4 → Fin 7) i)))) :
    IsRupert (univ.image x) := by
  refine rimAny F u v1 v2 hu (by decide : 3 ≤ 4) ![0, 2, 6, 4]
    (by decide : Function.Injective (![0, 2, 6, 4] : ZMod 4 → Fin 7)) ![0, 5, 4, 4]
    ![2, 7, 8, 3] ?_ ?_ (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ (uniC_lpv u v1 v2 _ huni)
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i
    fin_cases i
    · exact edge02_02 F
    · exact edge26_57 F
    · show orientSign x * Minimality.det3 (x 4 - x 6) (F.N 4) (F.N 8) < 0
      rw [show x 4 - x 6 = -(x 6 - x 4) by abel, det3_neg_left]; linarith [edge46_48 F]
    · show orientSign x * Minimality.det3 (x 0 - x 4) (F.N 4) (F.N 3) < 0
      rw [show x 0 - x 4 = -(x 4 - x 0) by abel, det3_neg_left, det3_perm23]
      linarith [edge04_34 F]
  · intro i; fin_cases i
    · exact hN0
    · exact hN5
    · exact hN4
    · exact hN4
  · intro i; fin_cases i
    · exact hN2
    · exact hN7
    · exact hN8
    · exact hN3

/-! ### 6. Closing lemmas at the flipped view -/

/-- **F-0235 / Case 1A (A370).**  At the flipped view `(V012, v1'(τ), v2'(τ))`, `N7` and `N3` lex-negative give `IsRupert`
(rim `0-2-3-5` is strictly unimodal by `z2 < z0` and the strict `L2`; if `N6` is lex-negative, facet 2 is a facet cell). -/
theorem flip_close (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) {τ : ℝ} (hτ : 0 < τ)
    (hN7 : LexPos3 (-⟪F.N 7, V012 x⟫) (-⟪F.N 7, v1p F τ⟫) (-⟪F.N 7, v2p F τ⟫))
    (hN3 : LexPos3 (-⟪F.N 3, V012 x⟫) (-⟪F.N 3, v1p F τ⟫) (-⟪F.N 3, v2p F τ⟫)) :
    IsRupert (univ.image x) := by
  have hch := chamber24_of_hole hCR
  have hFC := noFC hCR
  obtain ⟨hO, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hMne := B.hMpos.ne'
  have hfr := fr_of_chamber hch
  have hL2 := l2_strict F hMne hch hfr
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hd := kit_det_p F B hτ
  set zz : Fin 7 → Lex (ℝ × Lex (ℝ × ℝ)) := fun i => zl (V012 x) (v1p F τ) (v2p F τ) (x i) with hzz
  have hzinj : ∀ i j : Fin 7, zz i = zz j → i = j := fun i j h => hinj (zl_inj' hd h)
  have o20 : zz 2 < zz 0 := kit_o20p F B τ
  have fN0 := kit_N0_p F B hτ
  have fN2 : LexPos3 ⟪F.N 2, V012 x⟫ ⟪F.N 2, v1p F τ⟫ ⟪F.N 2, v2p F τ⟫ := Or.inl B.hf2
  rcases LPv_trich (V012 x) (v1p F τ) (v2p F τ) (F.N 6) with h6 | h6 | h6
  · refine v012_rim2350 F _ _ _ B.hVne fN0 hN7 hN3 fN2 h6 ?_
    have hL : zz 0 < zz 5 ∨ zz 3 < zz 5 := by
      rcases hL2 with h | h
      · rw [B.hh2] at h
        exact Or.inl (zl_lt_of_h B.hMpos _ _ (by rw [B.hh0]; exact h))
      · exact Or.inr (zl_lt_of_h B.hMpos _ _ h)
    exact uni2350 (fun i : ZMod 4 => zz ((![0, 2, 3, 5] : ZMod 4 → Fin 7) i)) o20 hL
      (fun e => absurd (hzinj _ _ e) (by decide)) (fun e => absurd (hzinj _ _ e) (by decide))
  · exfalso
    refine facetCell_of_lex3 hFC 2 _ _ _ fN2 ?_
    intro s hs
    have e : Minimality.T24.Z0.nb 2 = {0, 6, 3} := by decide
    rw [e] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact fN0
    · exact lneg_of_LPv h6
    · exact hN3
  · exact absurd (zv_zero hd h6.1 h6.2.1 h6.2.2) (n6_ne F)

/-- The same at the unflipped view `v1t τ` when `z2 < z3` (level 1): rim `0-2-3-5` has `z0 < z2 < z3`. -/
theorem v1t_close (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) {τ : ℝ} (hτ : 0 < τ)
    (hN7 : LexPos3 (-⟪F.N 7, V012 x⟫) (-⟪F.N 7, v1t F τ⟫) (-⟪F.N 7, v2t F τ⟫))
    (hN3 : LexPos3 (-⟪F.N 3, V012 x⟫) (-⟪F.N 3, v1t F τ⟫) (-⟪F.N 3, v2t F τ⟫))
    (o23 : zl (V012 x) (v1t F τ) (v2t F τ) (x 2) < zl (V012 x) (v1t F τ) (v2t F τ) (x 3)) :
    IsRupert (univ.image x) := by
  have hFC := noFC hCR
  obtain ⟨hO, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hd := kit_det F B hτ
  set zz : Fin 7 → Lex (ℝ × Lex (ℝ × ℝ)) := fun i => zl (V012 x) (v1t F τ) (v2t F τ) (x i) with hzz
  have hzinj : ∀ i j : Fin 7, zz i = zz j → i = j := fun i j h => hinj (zl_inj' hd h)
  have o02 : zz 0 < zz 2 := kit_o20 F B τ
  have fN0 := kit_N0 F B hτ
  have fN2 : LexPos3 ⟪F.N 2, V012 x⟫ ⟪F.N 2, v1t F τ⟫ ⟪F.N 2, v2t F τ⟫ := Or.inl B.hf2
  rcases LPv_trich (V012 x) (v1t F τ) (v2t F τ) (F.N 6) with h6 | h6 | h6
  · refine v012_rim2350 F _ _ _ B.hVne fN0 hN7 hN3 fN2 h6 ?_
    exact uni2350b (fun i : ZMod 4 => zz ((![0, 2, 3, 5] : ZMod 4 → Fin 7) i)) o02 o23
      (fun e => absurd (hzinj _ _ e) (by decide))
  · exfalso
    refine facetCell_of_lex3 hFC 2 _ _ _ fN2 ?_
    intro s hs
    have e : Minimality.T24.Z0.nb 2 = {0, 6, 3} := by decide
    rw [e] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact fN0
    · exact lneg_of_LPv h6
    · exact hN3
  · exact absurd (zv_zero hd h6.1 h6.2.1 h6.2.2) (n6_ne F)

/-- At the flipped view with `N3`, `N6` lex-positive and `h3, h4 < 1`: rims `0-2-3-6-4` / `0-2-3-4`, `0` the unique max. -/
theorem flip_pos_close (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) {τ : ℝ} (hτ : 0 < τ)
    (hN4 : LexPos3 (-⟪F.N 4, V012 x⟫) (-⟪F.N 4, v1p F τ⟫) (-⟪F.N 4, v2p F τ⟫))
    (hN7 : LexPos3 (-⟪F.N 7, V012 x⟫) (-⟪F.N 7, v1p F τ⟫) (-⟪F.N 7, v2p F τ⟫))
    (hN3 : LexPos3 ⟪F.N 3, V012 x⟫ ⟪F.N 3, v1p F τ⟫ ⟪F.N 3, v2p F τ⟫)
    (hN6 : LexPos3 ⟪F.N 6, V012 x⟫ ⟪F.N 6, v1p F τ⟫ ⟪F.N 6, v2p F τ⟫)
    (hh3 : h012 x 3 < 1) (hh4 : h012 x 4 < 1) : IsRupert (univ.image x) := by
  have hCR' := hCR
  obtain ⟨hO, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hd := kit_det_p F B hτ
  have hL1 : BoxL1 x F := ⟨nonpos_of_lexneg hN4, nonpos_of_lexneg hN7⟩
  set zz : Fin 7 → Lex (ℝ × Lex (ℝ × ℝ)) := fun i => zl (V012 x) (v1p F τ) (v2p F τ) (x i) with hzz
  have o20 : zz 2 < zz 0 := kit_o20p F B τ
  have o32 : zz 3 < zz 2 := zl_lt_of_h B.hMpos _ _ (by rw [B.hh2]; exact hh3)
  have o42 : zz 4 < zz 2 := zl_lt_of_h B.hMpos _ _ (by rw [B.hh2]; exact hh4)
  have fN0 := kit_N0_p F B hτ
  have fN2 : LexPos3 ⟪F.N 2, V012 x⟫ ⟪F.N 2, v1p F τ⟫ ⟪F.N 2, v2p F τ⟫ := Or.inl B.hf2
  rcases LPv_trich (V012 x) (v1p F τ) (v2p F τ) (F.N 8) with h8 | h8 | h8
  · have hm : zz 6 < zz 3 ∨ zz 6 < zz 4 := by
      rcases six_not_max F hCR' hL1 (nonneg_of_lexpos h8) with h | h
      · exact Or.inl (zl_lt_of_h B.hMpos _ _ h)
      · exact Or.inr (zl_lt_of_h B.hMpos _ _ h)
    refine v012_rim21 F _ _ _ B.hVne fN0 hN7 hN4 fN2 hN6 h8 hN3 ?_
    exact uniP21 (fun i : ZMod 5 => zz ((![0, 2, 3, 6, 4] : ZMod 5 → Fin 7) i)) o20 o32 o42 hm
  · refine v012_rim34 F _ _ _ B.hVne fN0 hN7 (lneg_of_LPv h8) hN4 fN2 hN6 hN3 ?_
    exact uniP34 (fun i : ZMod 4 => zz ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i)) o20 o32 o42
  · exact absurd (zv_zero hd h8.1 h8.2.1 h8.2.2) (n8_ne F)

/-! ### 7. `stepA` with lex-negative `N7` and lex-positive `N3` -/

/-- `stepA_rupert` of `G13TieC` with `N7` lex-negative (`N7.V ≤ 0`) and `N3` lex-positive at the view. -/
theorem stepA_lex (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    {τ : ℝ} (hτ : 0 < τ)
    (hN4 : LexPos3 (-⟪F.N 4, V012 x⟫) (-⟪F.N 4, v1t F τ⟫) (-⟪F.N 4, v2t F τ⟫))
    (hN7 : LexPos3 (-⟪F.N 7, V012 x⟫) (-⟪F.N 7, v1t F τ⟫) (-⟪F.N 7, v2t F τ⟫))
    (hN3 : LexPos3 ⟪F.N 3, V012 x⟫ ⟪F.N 3, v1t F τ⟫ ⟪F.N 3, v2t F τ⟫) (hh4 : h012 x 4 < 1) :
    IsRupert (univ.image x) := by
  have hch := chamber24_of_hole hCR
  have hCR' := hCR
  obtain ⟨hO, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hMne := B.hMpos.ne'
  have hfr := fr_of_chamber hch
  have hL2 := l2_strict F hMne hch hfr
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hd := kit_det F B hτ
  have hL1 : BoxL1 x F := ⟨nonpos_of_lexneg hN4, nonpos_of_lexneg hN7⟩
  set zz : Fin 7 → Lex (ℝ × Lex (ℝ × ℝ)) := fun i => zl (V012 x) (v1t F τ) (v2t F τ) (x i) with hzz
  have hzinj : ∀ i j : Fin 7, zz i = zz j → i = j := fun i j h => hinj (zl_inj' hd h)
  have o02 : zz 0 < zz 2 := kit_o20 F B τ
  have o40 : zz 4 < zz 0 := zl_lt_of_h B.hMpos _ _ (by rw [B.hh0]; exact hh4)
  have fN0 := kit_N0 F B hτ
  have fN1 : LexPos3 (-⟪F.N 1, V012 x⟫) (-⟪F.N 1, v1t F τ⟫) (-⟪F.N 1, v2t F τ⟫) := Or.inl (by linarith [B.hf1])
  have fN2 : LexPos3 ⟪F.N 2, V012 x⟫ ⟪F.N 2, v1t F τ⟫ ⟪F.N 2, v2t F τ⟫ := Or.inl B.hf2
  rcases LPv_trich (V012 x) (v1t F τ) (v2t F τ) (F.N 8) with h8 | h8 | h8
  · have hm : zz 6 < zz 3 ∨ zz 6 < zz 4 := by
      rcases six_not_max F hCR' hL1 (nonneg_of_lexpos h8) with h | h
      · exact Or.inl (zl_lt_of_h B.hMpos _ _ h)
      · exact Or.inr (zl_lt_of_h B.hMpos _ _ h)
    rcases LPv_trich (V012 x) (v1t F τ) (v2t F τ) (F.N 6) with h6 | h6 | h6
    · refine v012_rim21 F _ _ _ B.hVne fN0 hN7 hN4 fN2 h6 h8 hN3 ?_
      exact uniR21 (fun i : ZMod 5 => zz ((![0, 2, 3, 6, 4] : ZMod 5 → Fin 7) i)) o40 o02 hm
        (fun e => absurd (hzinj _ _ e) (by decide))
    · have hL : zz 2 < zz 5 ∨ zz 3 < zz 5 := by
        rcases hL2 with h | h
        · exact Or.inl (zl_lt_of_h B.hMpos _ _ h)
        · exact Or.inr (zl_lt_of_h B.hMpos _ _ h)
      refine v012_rim17 F _ _ _ B.hVne fN0 (lneg_of_LPv h6) hN7 hN4 fN2 hN3 h8 ?_
      exact uniR17 (fun i : ZMod 6 => zz ((![0, 2, 5, 3, 6, 4] : ZMod 6 → Fin 7) i)) o40 o02 hL hm
        (fun e => absurd (hzinj _ _ e) (by decide)) (fun e => absurd (hzinj _ _ e) (by decide))
        (fun e => absurd (hzinj _ _ e) (by decide))
    · exact absurd (zv_zero hd h6.1 h6.2.1 h6.2.2) (n6_ne F)
  · rcases LPv_trich (V012 x) (v1t F τ) (v2t F τ) (F.N 6) with h6 | h6 | h6
    · refine v012_rim34 F _ _ _ B.hVne fN0 hN7 (lneg_of_LPv h8) hN4 fN2 h6 hN3 ?_
      exact uni4_pure (fun i : ZMod 4 => zz ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i)) o40 o02
        (fun e => absurd (hzinj _ _ e) (by decide))
    · have hL : zz 2 < zz 5 ∨ zz 3 < zz 5 := by
        rcases hL2 with h | h
        · exact Or.inl (zl_lt_of_h B.hMpos _ _ h)
        · exact Or.inr (zl_lt_of_h B.hMpos _ _ h)
      refine v012_rim534 F _ _ _ B.hVne fN0 (lneg_of_LPv h6) (lneg_of_LPv h8) hN4 fN2 hN3 ?_
      exact uni5_pure (fun i : ZMod 5 => zz ((![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) i)) o40 o02
        (fun e => absurd (hzinj _ _ e) (by decide)) (fun e => absurd (hzinj _ _ e) (by decide)) hL
    · exact absurd (zv_zero hd h6.1 h6.2.1 h6.2.2) (n6_ne F)
  · exact absurd (zv_zero hd h8.1 h8.2.1 h8.2.2) (n8_ne F)

/-! ### 8. The `K7` closure: `N4.V < 0`, `h4 < 1`, `N7` lex-negative at large `τ` -/

/-- `N7.V < 0`, or `N7.V = 0` with `⟨N7, -N0⟩ < 0` (so `N7` is lex-negative at both `v1t τ` and `v1p τ` for large `τ`). -/
def K7 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 7, V012 x⟫ < 0 ∨ (⟪F.N 7, V012 x⟫ = 0 ∧ ⟪F.N 7, -F.N 0⟫ < 0)

theorem k7_ev (F : S0xFac 9 s0x_S24 x) (hK : K7 x F) :
    (∀ᶠ τ : ℝ in atTop, LexPos3 (-⟪F.N 7, V012 x⟫) (-⟪F.N 7, v1t F τ⟫) (-⟪F.N 7, v2t F τ⟫)) ∧
    (∀ᶠ τ : ℝ in atTop, LexPos3 (-⟪F.N 7, V012 x⟫) (-⟪F.N 7, v1p F τ⟫) (-⟪F.N 7, v2p F τ⟫)) := by
  rcases hK with h | ⟨h0, hβ⟩
  · exact ⟨Filter.Eventually.of_forall fun _ => Or.inl (neg_pos.2 h),
      Filter.Eventually.of_forall fun _ => Or.inl (neg_pos.2 h)⟩
  · have e1 := aff_neg (a := ⟪F.N 7, x 2 - x 0⟫) (b := ⟪F.N 7, -F.N 0⟫) (Or.inl hβ)
    have e2 := aff_neg (a := -⟪F.N 7, x 2 - x 0⟫) (b := ⟪F.N 7, -F.N 0⟫) (Or.inl hβ)
    refine ⟨e1.mono fun τ h => Or.inr ⟨by rw [h0]; simp, Or.inl ?_⟩,
      e2.mono fun τ h => Or.inr ⟨by rw [h0]; simp, Or.inl ?_⟩⟩
    · rw [inner_v1t_gen]; linarith
    · rw [inner_v1p]; linarith

theorem ev_z23 (F : S0xFac 9 s0x_S24 x) (B : TCBase F) (hr : 0 < Yf x 3 2) :
    ∀ᶠ τ : ℝ in atTop, 0 < ⟪x 3 - x 2, v1t F τ⟫ := by
  have := aff_pos (a := ⟪x 3 - x 2, x 2 - x 0⟫) (b := (Yf x 3 2 - Yf x 2 2) * (-F.f 0 (x 6)))
    (Or.inl (mul_pos (by rw [B.hY22]; linarith) B.hK0))
  filter_upwards [this] with τ hτ
  rw [inner_v1t F τ 2 3]; exact hτ

/-- Facet 2 `{0,2,5}` is a facet cell when `N2` is lex-positive and `N0, N6, N3` lex-negative. -/
theorem facet2_false {F : S0xFac 9 s0x_S24 x} (hFC : ¬ FacetCellF F) {u v1 v2 : ℝ³}
    (hN2 : LexPos3 ⟪F.N 2, u⟫ ⟪F.N 2, v1⟫ ⟪F.N 2, v2⟫)
    (hN0 : LexPos3 (-⟪F.N 0, u⟫) (-⟪F.N 0, v1⟫) (-⟪F.N 0, v2⟫))
    (hN6 : LexPos3 (-⟪F.N 6, u⟫) (-⟪F.N 6, v1⟫) (-⟪F.N 6, v2⟫))
    (hN3 : LexPos3 (-⟪F.N 3, u⟫) (-⟪F.N 3, v1⟫) (-⟪F.N 3, v2⟫)) : False := by
  refine facetCell_of_lex3 hFC 2 _ _ _ hN2 ?_
  intro s hs
  have e : Minimality.T24.Z0.nb 2 = {0, 6, 3} := by decide
  rw [e] at hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl <;> assumption

/-- `N3.V = 0` and `⟨N3, -N0⟩ = 0` (A370 Case 1B, third subcase). -/
theorem n3zero_b0 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hN4 : ⟪F.N 4, V012 x⟫ < 0) (hh4 : h012 x 4 < 1) (hK : K7 x F)
    (h3 : ⟪F.N 3, V012 x⟫ = 0) (hb : ⟪F.N 3, -F.N 0⟫ = 0) : IsRupert (univ.image x) := by
  have hCR' := hCR
  have hFC := noFC hCR
  obtain ⟨hO, _⟩ := hCR
  have B := base_of_ob1 F hO
  obtain ⟨ev7t, ev7p⟩ := k7_ev F hK
  have hr : 0 < Yf x 3 2 := x6_pos' F 3 (by simp)
  have hα := np3 F
  have fN4 : ∀ v1 v2 : ℝ³, LexPos3 (-⟪F.N 4, V012 x⟫) (-⟪F.N 4, v1⟫) (-⟪F.N 4, v2⟫) :=
    fun _ _ => Or.inl (neg_pos.2 hN4)
  have gt0 := Filter.eventually_gt_atTop (0 : ℝ)
  have hlt : ∀ τ : ℝ, LexPos3 (-⟪F.N 3, V012 x⟫) (-⟪F.N 3, v1t F τ⟫) (-⟪F.N 3, v2t F τ⟫) :=
    fun τ => Or.inr ⟨by rw [h3]; simp, Or.inl (by rw [inner_v1t_gen, hb]; linarith)⟩
  have hpp : ∀ τ : ℝ, LexPos3 ⟪F.N 3, V012 x⟫ ⟪F.N 3, v1p F τ⟫ ⟪F.N 3, v2p F τ⟫ :=
    fun τ => Or.inr ⟨h3, Or.inl (by rw [inner_v1p, hb]; linarith)⟩
  by_cases h31 : 1 ≤ h012 x 3
  · obtain ⟨τ, h7, hz, hτ⟩ := (ev7t.and ((ev_z23 F B hr).and gt0)).exists
    have o23 : zl (V012 x) (v1t F τ) (v2t F τ) (x 2) < zl (V012 x) (v1t F τ) (v2t F τ) (x 3) := by
      rcases h31.lt_or_eq with h | h
      · exact zl_lt_of_h B.hMpos _ _ (by rw [B.hh2]; exact h)
      · exact zl_lt_of_tie B.hMpos _ _ (by rw [B.hh2, ← h]) hz
    exact v1t_close F hCR' hτ h7 (hlt τ) o23
  · have hh3 : h012 x 3 < 1 := not_le.1 h31
    have fN2 : ∀ v1 v2 : ℝ³, LexPos3 ⟪F.N 2, V012 x⟫ ⟪F.N 2, v1⟫ ⟪F.N 2, v2⟫ := fun _ _ => Or.inl B.hf2
    rcases lt_trichotomy ⟪F.N 6, V012 x⟫ 0 with h6 | h6 | h6
    · exact (facet2_false hFC (fN2 _ _) (kit_N0 F B one_pos) (Or.inl (neg_pos.2 h6)) (hlt 1)).elim
    · rcases lt_trichotomy ⟪F.N 6, -F.N 0⟫ 0 with hb6 | hb6 | hb6
      · have e := aff_neg (a := ⟪F.N 6, x 2 - x 0⟫) (b := ⟪F.N 6, -F.N 0⟫) (Or.inl hb6)
        obtain ⟨τ, he, hτ⟩ := (e.and gt0).exists
        exact (facet2_false hFC (fN2 _ _) (kit_N0 F B hτ)
          (Or.inr ⟨by rw [h6]; simp, Or.inl (by rw [inner_v1t_gen]; linarith)⟩) (hlt τ)).elim
      · exact (n3_n6_not_par F B h3 hb h6 hb6).elim
      · have e := aff_pos (a := -⟪F.N 6, x 2 - x 0⟫) (b := ⟪F.N 6, -F.N 0⟫) (Or.inl hb6)
        obtain ⟨τ, h7, he, hτ⟩ := (ev7p.and (e.and gt0)).exists
        exact flip_pos_close F hCR' hτ (fN4 _ _) h7 (hpp τ)
          (Or.inr ⟨h6, Or.inl (by rw [inner_v1p]; exact he)⟩) hh3 hh4
    · obtain ⟨τ, h7, hτ⟩ := (ev7p.and gt0).exists
      exact flip_pos_close F hCR' hτ (fN4 _ _) h7 (hpp τ) (Or.inl h6) hh3 hh4

/-- `N3.V = 0` sub-corner of the `K7` closure (A370 Case 1B). -/
theorem n3zero_closed (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hN4 : ⟪F.N 4, V012 x⟫ < 0) (hh4 : h012 x 4 < 1) (hK : K7 x F)
    (h3 : ⟪F.N 3, V012 x⟫ = 0) : IsRupert (univ.image x) := by
  have hCR' := hCR
  obtain ⟨hO, _⟩ := hCR
  have B := base_of_ob1 F hO
  obtain ⟨ev7t, ev7p⟩ := k7_ev F hK
  have hα := np3 F
  have fN4 : ∀ v1 v2 : ℝ³, LexPos3 (-⟪F.N 4, V012 x⟫) (-⟪F.N 4, v1⟫) (-⟪F.N 4, v2⟫) :=
    fun _ _ => Or.inl (neg_pos.2 hN4)
  have gt0 := Filter.eventually_gt_atTop (0 : ℝ)
  rcases lt_trichotomy ⟪F.N 3, -F.N 0⟫ 0 with hb | hb | hb
  · have e := aff_neg (a := -⟪F.N 3, x 2 - x 0⟫) (b := ⟪F.N 3, -F.N 0⟫) (Or.inl hb)
    obtain ⟨τ, h7, he, hτ⟩ := (ev7p.and (e.and gt0)).exists
    exact flip_close F hCR' hτ h7 (Or.inr ⟨by rw [h3]; simp, Or.inl (by rw [inner_v1p]; linarith)⟩)
  · exact n3zero_b0 F hCR' hN4 hh4 hK h3 hb
  · have e := aff_pos (a := ⟪F.N 3, x 2 - x 0⟫) (b := ⟪F.N 3, -F.N 0⟫) (Or.inl hb)
    obtain ⟨τ, h7, he, hτ⟩ := (ev7t.and (e.and gt0)).exists
    exact stepA_lex F hCR' hτ (fN4 _ _) h7 (Or.inr ⟨h3, Or.inl (by rw [inner_v1t_gen]; exact he)⟩) hh4

/-- **Closed corner (A370 Sec. 1 + Case (a) of Sec. 2).**  `N4.V < 0`, `h4 < 1` and `K7`
(`N7.V < 0`, or `N7.V = 0` with `⟨N7, -N0⟩ < 0`): `IsRupert`, for every sign of `N3.V`. -/
theorem corner_k7_closed (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hN4 : ⟪F.N 4, V012 x⟫ < 0) (hh4 : h012 x 4 < 1) (hK : K7 x F) : IsRupert (univ.image x) := by
  have hCR' := hCR
  obtain ⟨hO, _⟩ := hCR
  obtain ⟨ev7t, ev7p⟩ := k7_ev F hK
  have fN4 : ∀ v1 v2 : ℝ³, LexPos3 (-⟪F.N 4, V012 x⟫) (-⟪F.N 4, v1⟫) (-⟪F.N 4, v2⟫) :=
    fun _ _ => Or.inl (neg_pos.2 hN4)
  have gt0 := Filter.eventually_gt_atTop (0 : ℝ)
  rcases lt_trichotomy ⟪F.N 3, V012 x⟫ 0 with h3 | h3 | h3
  · obtain ⟨τ, h7, hτ⟩ := (ev7p.and gt0).exists
    exact flip_close F hCR' hτ h7 (Or.inl (neg_pos.2 h3))
  · exact n3zero_closed F hCR' hN4 hh4 hK h3
  · obtain ⟨τ, h7, hτ⟩ := (ev7t.and gt0).exists
    exact stepA_lex F hCR' hτ (fN4 _ _) h7 (Or.inl h3) hh4

/-! ### 9. The `N7.V = 0` corner (A370 Sec. 2), `⟨N7, -N0⟩ ≥ 0` -/

theorem small_pos : ∀ᶠ τ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < τ := self_mem_nhdsWithin

theorem n5_neg (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) : ⟪F.N 5, V012 x⟫ < 0 := by
  obtain ⟨hA, hB, _⟩ := v012_pos_of_ob1 F hO
  exact (v012_facings' F hA hB).2.2.2

/-- `N7` is lex-negative at `v1p τ` for small `τ` when `N7.V = 0` (level 1: `-⟨N7,P⟩ = f7(x0) < 0`). -/
theorem ev7p_small (F : S0xFac 9 s0x_S24 x) (h7 : ⟪F.N 7, V012 x⟫ = 0) :
    ∀ᶠ τ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      LexPos3 (-⟪F.N 7, V012 x⟫) (-⟪F.N 7, v1p F τ⟫) (-⟪F.N 7, v2p F τ⟫) := by
  have := ev_small_neg (a := -⟪F.N 7, x 2 - x 0⟫) (b := ⟪F.N 7, -F.N 0⟫) (by linarith [np7 F])
  filter_upwards [this] with τ h
  exact Or.inr ⟨by rw [h7]; simp, Or.inl (by rw [inner_v1p]; linarith)⟩

/-- **(b)** `N7.V = 0`, `N3.V < 0`: flipped view, small `τ`. -/
theorem b_close (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (h7 : ⟪F.N 7, V012 x⟫ = 0) (h3 : ⟪F.N 3, V012 x⟫ < 0) : IsRupert (univ.image x) := by
  obtain ⟨τ, h7', hτ⟩ := ((ev7p_small F h7).and small_pos).exists
  exact flip_close F hCR hτ h7' (Or.inl (neg_pos.2 h3))

/-- **(c)** `N7.V = 0`, `⟨N7,-N0⟩ ≥ 0`, `N3.V > 0`, `N8.V > 0`: `N7` lex-positive at `v1t 1`, rim `0-2-6-4`. -/
theorem c_close (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hN4 : ⟪F.N 4, V012 x⟫ < 0) (hh4 : h012 x 4 < 1)
    (h7 : ⟪F.N 7, V012 x⟫ = 0) (hb7 : 0 ≤ ⟪F.N 7, -F.N 0⟫)
    (h3 : 0 < ⟪F.N 3, V012 x⟫) (h8 : 0 < ⟪F.N 8, V012 x⟫) : IsRupert (univ.image x) := by
  obtain ⟨hO, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hd := kit_det F B one_pos
  set zz : Fin 7 → Lex (ℝ × Lex (ℝ × ℝ)) := fun i => zl (V012 x) (v1t F 1) (v2t F 1) (x i) with hzz
  have o02 : zz 0 < zz 2 := kit_o20 F B 1
  have o60 : zz 6 < zz 0 := kit_o60 F B _ _
  have o40 : zz 4 < zz 0 := zl_lt_of_h B.hMpos _ _ (by rw [B.hh0]; exact hh4)
  have hN7 : LexPos3 ⟪F.N 7, V012 x⟫ ⟪F.N 7, v1t F 1⟫ ⟪F.N 7, v2t F 1⟫ :=
    Or.inr ⟨h7, Or.inl (by rw [inner_v1t_gen]; linarith [np7 F])⟩
  have hN5 : LexPos3 (-⟪F.N 5, V012 x⟫) (-⟪F.N 5, v1t F 1⟫) (-⟪F.N 5, v2t F 1⟫) :=
    Or.inl (neg_pos.2 (n5_neg F hO))
  refine v012_rim0264 F _ _ _ B.hVne (kit_N0 F B one_pos) hN5 (Or.inl (neg_pos.2 hN4))
    (Or.inl B.hf2) hN7 (Or.inl h8) (Or.inl h3) ?_
  exact uni0264 (fun i : ZMod 4 => zz ((![0, 2, 6, 4] : ZMod 4 → Fin 7) i)) o02 (lt_trans o60 o02) o40

/-- **(d)** `N7.V = 0`, `⟨N7,-N0⟩ ≥ 0`, `N6.V < 0`, `N8.V < 0`: facet 7 is a facet cell at `v1t 1`. -/
theorem d_close (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (h7 : ⟪F.N 7, V012 x⟫ = 0) (hb7 : 0 ≤ ⟪F.N 7, -F.N 0⟫)
    (h6 : ⟪F.N 6, V012 x⟫ < 0) (h8 : ⟪F.N 8, V012 x⟫ < 0) : IsRupert (univ.image x) := by
  have hFC := noFC hCR
  obtain ⟨hO, _⟩ := hCR
  exfalso
  refine facetCell_of_lex3 hFC 7 (V012 x) (v1t F 1) (v2t F 1)
    (Or.inr ⟨h7, Or.inl (by rw [inner_v1t_gen]; linarith [np7 F])⟩) ?_
  intro s hs
  have e : Minimality.T24.Z0.nb 7 = {6, 8, 5} := by decide
  rw [e] at hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · exact Or.inl (neg_pos.2 h6)
  · exact Or.inl (neg_pos.2 h8)
  · exact Or.inl (neg_pos.2 (n5_neg F hO))

/-- **(e)** `N7.V = 0`, `N3.V > 0`, `N6.V > 0`, `h3 < 1`: flipped view, small `τ`. -/
theorem e_close (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hN4 : ⟪F.N 4, V012 x⟫ < 0) (hh4 : h012 x 4 < 1) (h7 : ⟪F.N 7, V012 x⟫ = 0)
    (h3 : 0 < ⟪F.N 3, V012 x⟫) (h6 : 0 < ⟪F.N 6, V012 x⟫) (hh3 : h012 x 3 < 1) :
    IsRupert (univ.image x) := by
  obtain ⟨τ, h7', hτ⟩ := ((ev7p_small F h7).and small_pos).exists
  exact flip_pos_close F hCR hτ (Or.inl (neg_pos.2 hN4)) h7' (Or.inl h3) (Or.inl h6) hh3 hh4

/-- Rim `0-2-5-3-4` at the flipped view: `N6` lex-negative, `N8` lex-negative, `N3` lex-positive, `h5 < 1`. -/
theorem f_close (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) {τ : ℝ} (hτ : 0 < τ)
    (hN4 : LexPos3 (-⟪F.N 4, V012 x⟫) (-⟪F.N 4, v1p F τ⟫) (-⟪F.N 4, v2p F τ⟫))
    (hN6 : LexPos3 (-⟪F.N 6, V012 x⟫) (-⟪F.N 6, v1p F τ⟫) (-⟪F.N 6, v2p F τ⟫))
    (hN8 : LexPos3 (-⟪F.N 8, V012 x⟫) (-⟪F.N 8, v1p F τ⟫) (-⟪F.N 8, v2p F τ⟫))
    (hN3 : LexPos3 ⟪F.N 3, V012 x⟫ ⟪F.N 3, v1p F τ⟫ ⟪F.N 3, v2p F τ⟫)
    (hh4 : h012 x 4 < 1) (hh5 : h012 x 5 < 1) : IsRupert (univ.image x) := by
  have hch := chamber24_of_hole hCR
  obtain ⟨hO, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hMne := B.hMpos.ne'
  have hfr := fr_of_chamber hch
  have hL2 := l2_strict F hMne hch hfr
  have hd := kit_det_p F B hτ
  set zz : Fin 7 → Lex (ℝ × Lex (ℝ × ℝ)) := fun i => zl (V012 x) (v1p F τ) (v2p F τ) (x i) with hzz
  have o20 : zz 2 < zz 0 := kit_o20p F B τ
  have o52 : zz 5 < zz 2 := zl_lt_of_h B.hMpos _ _ (by rw [B.hh2]; exact hh5)
  have o42 : zz 4 < zz 2 := zl_lt_of_h B.hMpos _ _ (by rw [B.hh2]; exact hh4)
  have o35 : zz 3 < zz 5 := by
    rcases hL2 with h | h
    · rw [B.hh2] at h; linarith
    · exact zl_lt_of_h B.hMpos _ _ h
  exact v012_rim534 F _ _ _ B.hVne (kit_N0_p F B hτ) hN6 hN8 hN4 (Or.inl B.hf2) hN3
    (uniP534 (fun i : ZMod 5 => zz ((![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) i)) o20 o52 o35 o42)

/-- **(f)** `N7`-free: `N3.V > 0`, `N8.V < 0`, `N6.V = 0`, `h5 < 1`: flipped view, small `τ`. -/
theorem f_close_small (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hN4 : ⟪F.N 4, V012 x⟫ < 0) (hh4 : h012 x 4 < 1) (h3 : 0 < ⟪F.N 3, V012 x⟫)
    (h8 : ⟪F.N 8, V012 x⟫ < 0) (h6 : ⟪F.N 6, V012 x⟫ = 0) (hh5 : h012 x 5 < 1) :
    IsRupert (univ.image x) := by
  have e := ev_small_neg (a := -⟪F.N 6, x 2 - x 0⟫) (b := ⟪F.N 6, -F.N 0⟫) (by linarith [np6 F])
  obtain ⟨τ, he, hτ⟩ := (e.and small_pos).exists
  exact f_close F hCR hτ (Or.inl (neg_pos.2 hN4))
    (Or.inr ⟨by rw [h6]; simp, Or.inl (by rw [inner_v1p]; linarith)⟩) (Or.inl (neg_pos.2 h8))
    (Or.inl h3) hh4 hh5

/-! ### 10. The narrowed corner -/

/-- **`B1LCorner2`: what A370 and this file leave open** in `BoxL1b`.
(i) `h4 = 1`; or (ii) `N4.V < 0`, `N7.V = 0`, `⟨N7,-N0⟩ ≥ 0`, `N3.V ≥ 0`, and either `N3.V = 0`, `N8.V = 0`,
or `N8.V < 0` with (`N6.V > 0`, `h3 ≥ 1`) or (`N6.V = 0`, `h5 ≥ 1`). -/
def B1LCorner2 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  h012 x 4 = 1 ∨
    (⟪F.N 4, V012 x⟫ < 0 ∧ ⟪F.N 7, V012 x⟫ = 0 ∧ 0 ≤ ⟪F.N 7, -F.N 0⟫ ∧ 0 ≤ ⟪F.N 3, V012 x⟫ ∧
      (⟪F.N 3, V012 x⟫ = 0 ∨ ⟪F.N 8, V012 x⟫ = 0 ∨
        (⟪F.N 8, V012 x⟫ < 0 ∧
          ((0 < ⟪F.N 6, V012 x⟫ ∧ 1 ≤ h012 x 3) ∨ (⟪F.N 6, V012 x⟫ = 0 ∧ 1 ≤ h012 x 5)))))

theorem b1l_closed2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hL1b : BoxL1b x F) (hc : ¬ B1LCorner2 x F) : IsRupert (univ.image x) := by
  obtain ⟨⟨hN4le, hN7le⟩, hnot⟩ := hL1b
  have h4le := h4_le_one F hCR hnot
  have hh4 : h012 x 4 < 1 := lt_of_le_of_ne h4le (fun h => hc (Or.inl h))
  rcases hN4le.lt_or_eq with hN4 | hN4
  · rcases hN7le.lt_or_eq with hN7 | hN7
    · exact corner_k7_closed F hCR hN4 hh4 (Or.inl hN7)
    · rcases lt_or_ge ⟪F.N 7, -F.N 0⟫ 0 with hb7 | hb7
      · exact corner_k7_closed F hCR hN4 hh4 (Or.inr ⟨hN7, hb7⟩)
      · have hres : (⟪F.N 3, V012 x⟫ = 0 ∨ ⟪F.N 8, V012 x⟫ = 0 ∨
            (⟪F.N 8, V012 x⟫ < 0 ∧
              ((0 < ⟪F.N 6, V012 x⟫ ∧ 1 ≤ h012 x 3) ∨ (⟪F.N 6, V012 x⟫ = 0 ∧ 1 ≤ h012 x 5)))) →
            0 ≤ ⟪F.N 3, V012 x⟫ → False := fun hr h3 => hc (Or.inr ⟨hN4, hN7, hb7, h3, hr⟩)
        rcases lt_trichotomy ⟪F.N 3, V012 x⟫ 0 with h3 | h3 | h3
        · exact b_close F hCR hN7 h3
        · exact (hres (Or.inl h3) h3.ge).elim
        · rcases lt_trichotomy ⟪F.N 8, V012 x⟫ 0 with h8 | h8 | h8
          · rcases lt_trichotomy ⟪F.N 6, V012 x⟫ 0 with h6 | h6 | h6
            · exact d_close F hCR hN7 hb7 h6 h8
            · by_cases h5 : h012 x 5 < 1
              · exact f_close_small F hCR hN4 hh4 h3 h8 h6 h5
              · exact (hres (Or.inr (Or.inr ⟨h8, Or.inr ⟨h6, not_lt.1 h5⟩⟩)) h3.le).elim
            · by_cases h31 : h012 x 3 < 1
              · exact e_close F hCR hN4 hh4 hN7 h3 h6 h31
              · exact (hres (Or.inr (Or.inr ⟨h8, Or.inl ⟨h6, not_lt.1 h31⟩⟩)) h3.le).elim
          · exact (hres (Or.inr (Or.inl h8)) h3.le).elim
          · exact c_close F hCR hN4 hh4 hN7 hb7 h3 h8
  · exact case2C F hCR hN4 hN7le hh4

/-- **Open corner (left), narrowed.** -/
def G13TieB1L_open2 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxL1b x F → (H3_num x ≤ 0 ∨ H4_num x ≤ 0) → LC012Tie x F → B1LCorner2 x F →
    G13b1 (x ∘ pi24) (sym24 F)

/-- **Open corner (right, mirror), narrowed.** -/
def G13TieB1R_open2 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxR1b x F → (H3_num (x ∘ pi24) ≤ 0 ∨ H4_num (x ∘ pi24) ≤ 0) →
    LC012Tie (x ∘ pi24) (sym24 F) → B1LCorner2 (x ∘ pi24) (sym24 F) → G13b1 x F

theorem g13TieB1L_of_open2 (h : G13TieB1L_open2) : Minimality.G13Tie.G13TieB1L := by
  intro x F s t hh hbox hH ht
  by_cases hc : B1LCorner2 x F
  · exact h x F s t hh hbox hH ht hc
  · exact (hh.1.2.2.2.2.2.2.2 (Or.inl (b1l_closed2 F hh.1 hbox hc))).elim

theorem g13TieB1R_of_open2 (h : G13TieB1R_open2) : Minimality.G13Tie.G13TieB1R := by
  intro x F s t hh hbox hH ht
  by_cases hc : B1LCorner2 (x ∘ pi24) (sym24 F)
  · exact h x F s t hh hbox hH ht hc
  · have hR : ¬ IsRupert (univ.image x) := fun h => hh.1.2.2.2.2.2.2.2 (Or.inl h)
    exact (hR (isRupert_of_comp_pi24 (b1l_closed2 (sym24 F) (coreRest_mirror hh.1 hR) hbox hc))).elim

/-- **Assembly 4.**  `ChainTailG13_leaf2` from `hP`, `hP'` and the two narrowed `B1` corner Props. -/
theorem chainTailG13_leaf2_of_props4
    (hP : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
      G13b1 x F → (LC012Fail x F ∨ LC012Tie x F) → G13Props x F)
    (hP' : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
      G13b1 (x ∘ pi24) (sym24 F) → (LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F)) →
      G13Props (x ∘ pi24) (sym24 F))
    (hL : G13TieB1L_open2) (hR : G13TieB1R_open2) : ChainTailG13_leaf2 :=
  chainTailG13_leaf2_of_props2 hP hP' g13TieC_proof g13TieC'_proof (g13TieB1L_of_open2 hL)
    (g13TieB1R_of_open2 hR)

end Minimality.G13CornerProof
