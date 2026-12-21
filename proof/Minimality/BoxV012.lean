module

public import Minimality.G13Corner
public import Minimality.G13Final

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# BoxV012: formalization of Carbon A374 secs. 1-2 (V012-lex consequences of `¬ IsRupert` on `BoxL2`, `BoxL1a`)
-/

namespace Minimality.BoxV012Proof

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
  Minimality.EdgeOrient24 Minimality.G13TieProof Minimality.G13TieCProof Minimality.G13NoAlt
  Minimality.G13CornerProof Minimality.G13FinalProof Minimality.HeadAltitude Minimality.T24.ResidueRows

variable {x : Fin 7 → ℝ³}

/-! ### 0. Small helpers -/

theorem n3_ne (F : S0xFac 9 s0x_S24 x) : F.N 3 ≠ 0 :=
  n_ne_zero F 3 0 2 (by rw [F.zero 3 0 (by decide)]; exact (F.neg 3 2 (by decide)).ne')

theorem inner_v1p' (F : S0xFac 9 s0x_S24 x) (τ : ℝ) (i j : Fin 7) :
    ⟪x j - x i, v1p F τ⟫ =
      -⟪x j - x i, x 2 - x 0⟫ + τ * ((Yf x j 2 - Yf x i 2) * (-F.f 0 (x 6))) := by
  have h : ⟪x j - x i, F.N 0⟫ = (Yf x j 2 - Yf x i 2) * F.f 0 (x 6) := by
    rw [real_inner_comm]; exact inner_N0_diff F i j
  rw [inner_v1p, inner_neg_right, h]; ring

theorem ev_x40 (F : S0xFac 9 s0x_S24 x) (B : TCBase F) :
    ∀ᶠ τ : ℝ in atTop, 0 < ⟪x 4 - x 0, v1p F τ⟫ := by
  have hc := x6_pos' F 4 (by simp)
  have := aff_pos (a := -⟪x 4 - x 0, x 2 - x 0⟫) (b := (Yf x 4 2 - Yf x 0 2) * (-F.f 0 (x 6)))
    (Or.inl (mul_pos (by rw [B.hY02]; linarith) B.hK0))
  filter_upwards [this] with τ h
  rw [inner_v1p' F τ 0 4]; exact h

theorem ev_x34 (F : S0xFac 9 s0x_S24 x) (B : TCBase F) (h : Yf x 4 2 < Yf x 3 2) :
    ∀ᶠ τ : ℝ in atTop, 0 < ⟪x 3 - x 4, v1p F τ⟫ := by
  have := aff_pos (a := -⟪x 3 - x 4, x 2 - x 0⟫) (b := (Yf x 3 2 - Yf x 4 2) * (-F.f 0 (x 6)))
    (Or.inl (mul_pos (by linarith) B.hK0))
  filter_upwards [this] with τ h'
  rw [inner_v1p' F τ 4 3]; exact h'

theorem inj_rim {k : ℕ} {α : Type*} {r : ZMod k → Fin 7} (hr : Function.Injective r)
    (zz : Fin 7 → α) (hz : ∀ i j, zz i = zz j → i = j) : Function.Injective (fun i => zz (r i)) :=
  fun _ _ e => hr (hz _ _ e)

theorem lexpos_of_lt {a b c : ℝ} (h : 0 < a) : LexPos3 a b c := Or.inl h

/-! ### 1. Pure unimodality lemmas -/

-- These tactics are also used by downstream rim proofs.
macro "unitry4" f:term : tactic => `(tactic| first
  | (refine uniC4_of $f 0 ?_ ?_ ?_ ?_ <;> cl)
  | (refine uniC4_of $f 1 ?_ ?_ ?_ ?_ <;> cl)
  | (refine uniC4_of $f 2 ?_ ?_ ?_ ?_ <;> cl)
  | (refine uniC4_of $f 3 ?_ ?_ ?_ ?_ <;> cl))

macro "unitry5" f:term : tactic => `(tactic| first
  | (refine uniC5_of $f 0 ?_ ?_ ?_ ?_ ?_ <;> cl)
  | (refine uniC5_of $f 1 ?_ ?_ ?_ ?_ ?_ <;> cl)
  | (refine uniC5_of $f 2 ?_ ?_ ?_ ?_ ?_ <;> cl)
  | (refine uniC5_of $f 3 ?_ ?_ ?_ ?_ ?_ <;> cl)
  | (refine uniC5_of $f 4 ?_ ?_ ?_ ?_ ?_ <;> cl))

macro "unitry6" f:term : tactic => `(tactic| first
  | (refine uniC6_of $f 0 ?_ ?_ ?_ ?_ ?_ ?_ <;> cl)
  | (refine uniC6_of $f 1 ?_ ?_ ?_ ?_ ?_ ?_ <;> cl)
  | (refine uniC6_of $f 2 ?_ ?_ ?_ ?_ ?_ ?_ <;> cl)
  | (refine uniC6_of $f 3 ?_ ?_ ?_ ?_ ?_ ?_ <;> cl)
  | (refine uniC6_of $f 4 ?_ ?_ ?_ ?_ ?_ ?_ <;> cl)
  | (refine uniC6_of $f 5 ?_ ?_ ?_ ?_ ?_ ?_ <;> cl))

-- Record the direction of each edge. A peak is where an ascending edge is
-- followed by a descending one, so the finite checks need only Boolean data.
private def edgeUp {k : ℕ} {α : Type*} [LinearOrder α] (f : ZMod k → α) (i : ZMod k) : Bool :=
  decide (f i < f (i + 1))

private theorem edge_rises {k : ℕ} {α : Type*} [LinearOrder α]
    (f : ZMod k → α) (i : ZMod k) : edgeUp f i = true ↔ f i < f (i + 1) := by
  simp [edgeUp]

private theorem edge_falls {k : ℕ} {α : Type*} [LinearOrder α]
    (f : ZMod k → α) (hf : Function.Injective f) (h1 : (1 : ZMod k) ≠ 0) (i : ZMod k) :
    edgeUp f i = false ↔ f (i + 1) < f i := by
  have hne : f (i + 1) ≠ f i := hf.ne (by
    intro h
    exact h1 (add_left_cancel (h.trans (add_zero i).symm)))
  simp only [edgeUp, decide_eq_false_iff_not, not_lt]
  exact ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩

private abbrev OnePeak {k : ℕ} (up : ZMod k → Bool) : Prop :=
  ∃ p, ∀ i, i ≠ p → up (i - 1) = false ∨ up i = true

private theorem uniC_of_edgeUp {k : ℕ} {α : Type*} [LinearOrder α]
    (f : ZMod k → α) (hf : Function.Injective f) (h1 : (1 : ZMod k) ≠ 0) (h : OnePeak (edgeUp f)) : UniC f := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, fun i hi => ?_⟩
  rcases hp i hi with h | h
  · exact Or.inl (by simpa only [sub_add_cancel] using (edge_falls f hf h1 (i - 1)).1 h)
  · exact Or.inr ((edge_rises f i).1 h)

/-- Rim `0-2-6-4` at the flipped view: `z2 < z0`, `z6 < z2`. -/
theorem uniP1 {α : Type*} [LinearOrder α] (f : ZMod 4 → α) (hf : Function.Injective f)
    (h10 : f 1 < f 0) (h21 : f 2 < f 1) : UniC f := by
  have check : ∀ up : ZMod 4 → Bool, up 0 = false → up 1 = false →
      OnePeak up := by decide
  refine uniC_of_edgeUp f hf (by decide) (check _ ?_ ?_)
  · norm_num only [edge_falls f hf (by decide), edge_rises]
    exact h10
  · norm_num only [edge_falls f hf (by decide), edge_rises]
    exact h21

/-- Rim `0-2-6-3-5` at the flipped view. -/
theorem uniP2 {α : Type*} [LinearOrder α] (f : ZMod 5 → α) (hf : Function.Injective f)
    (h10 : f 1 < f 0) (h21 : f 2 < f 1) (hL : f 0 < f 4 ∨ f 3 < f 4) : UniC f := by
  have check : ∀ up : ZMod 5 → Bool, up 0 = false → up 1 = false →
      (up 4 = false ∨ up 3 = true) → OnePeak up := by decide
  refine uniC_of_edgeUp f hf (by decide) (check _ ?_ ?_ ?_)
  · norm_num only [edge_falls f hf (by decide), edge_rises]
    exact h10
  · norm_num only [edge_falls f hf (by decide), edge_rises]
    exact h21
  · norm_num only [edge_falls f hf (by decide), edge_rises]
    exact hL

/-- Rim `0-2-6-3-4` at the flipped view: two maxima force `z4 < z0`, `z4 < z3`, `z6 < z3`. -/
theorem uniP3 {α : Type*} [LinearOrder α] (f : ZMod 5 → α) (hf : Function.Injective f)
    (h10 : f 1 < f 0) (h21 : f 2 < f 1) (hnot : ¬ (f 4 < f 0 ∧ f 4 < f 3 ∧ f 2 < f 3)) : UniC f := by
  have check : ∀ up : ZMod 5 → Bool, up 0 = false → up 1 = false →
      ¬ (up 4 = true ∧ up 3 = false ∧ up 2 = true) → OnePeak up := by decide
  refine uniC_of_edgeUp f hf (by decide) (check _ ?_ ?_ ?_)
  · norm_num only [edge_falls f hf (by decide), edge_rises]
    exact h10
  · norm_num only [edge_falls f hf (by decide), edge_rises]
    exact h21
  · norm_num only [edge_falls f hf (by decide), edge_rises]
    exact hnot

/-- Rim `0-2-6-4-3-5` at the flipped view: two maxima force `z3 < z4`, `z6 < z4`, `z3 < z5`. -/
theorem uniP4 {α : Type*} [LinearOrder α] (f : ZMod 6 → α) (hf : Function.Injective f)
    (h10 : f 1 < f 0) (h21 : f 2 < f 1) (hL : f 0 < f 5 ∨ f 4 < f 5)
    (hnot : ¬ (f 4 < f 3 ∧ f 2 < f 3 ∧ f 4 < f 5)) : UniC f := by
  have check : ∀ up : ZMod 6 → Bool, up 0 = false → up 1 = false →
      (up 5 = false ∨ up 4 = true) → ¬ (up 3 = false ∧ up 2 = true ∧ up 4 = true) → OnePeak up := by decide
  refine uniC_of_edgeUp f hf (by decide) (check _ ?_ ?_ ?_ ?_)
  · norm_num only [edge_falls f hf (by decide), edge_rises]
    exact h10
  · norm_num only [edge_falls f hf (by decide), edge_rises]
    exact h21
  · norm_num only [edge_falls f hf (by decide), edge_rises]
    exact hL
  · norm_num only [edge_falls f hf (by decide), edge_rises]
    exact hnot

/-- Rim `0-2-5-3-4` at the unflipped view: `z0 < z2 < z5`, `3` not a valley. -/
theorem uniP6 {α : Type*} [LinearOrder α] (f : ZMod 5 → α) (hf : Function.Injective f)
    (h01 : f 0 < f 1) (h12 : f 1 < f 2) (hm : f 2 < f 3 ∨ f 4 < f 3) : UniC f := by
  have check : ∀ up : ZMod 5 → Bool, up 0 = true → up 1 = true →
      (up 2 = true ∨ up 3 = false) → OnePeak up := by decide
  refine uniC_of_edgeUp f hf (by decide) (check _ ?_ ?_ ?_)
  · norm_num only [edge_falls f hf (by decide), edge_rises]
    exact h01
  · norm_num only [edge_falls f hf (by decide), edge_rises]
    exact h12
  · norm_num only [edge_falls f hf (by decide), edge_rises]
    exact hm

/-- Rim `0-2-3-4` at the flipped view: `z2 < z0 < z4`. -/
theorem uniP7 {α : Type*} [LinearOrder α] (f : ZMod 4 → α) (hf : Function.Injective f)
    (h10 : f 1 < f 0) (h03 : f 0 < f 3) : UniC f := by
  have check : ∀ up : ZMod 4 → Bool, up 0 = false → up 3 = false →
      OnePeak up := by decide
  refine uniC_of_edgeUp f hf (by decide) (check _ ?_ ?_)
  · norm_num only [edge_falls f hf (by decide), edge_rises]
    exact h10
  · norm_num only [edge_falls f hf (by decide), edge_rises]
    exact h03

/-- Rim `0-2-5-3-4` at the flipped view: `z2 < z0 < z4`, `3` not a valley. -/
theorem uniP8 {α : Type*} [LinearOrder α] (f : ZMod 5 → α) (hf : Function.Injective f)
    (h10 : f 1 < f 0) (h04 : f 0 < f 4) (hm : f 2 < f 3 ∨ f 4 < f 3) : UniC f := by
  have check : ∀ up : ZMod 5 → Bool, up 0 = false → up 4 = false →
      (up 2 = true ∨ up 3 = false) → OnePeak up := by decide
  refine uniC_of_edgeUp f hf (by decide) (check _ ?_ ?_ ?_)
  · norm_num only [edge_falls f hf (by decide), edge_rises]
    exact h10
  · norm_num only [edge_falls f hf (by decide), edge_rises]
    exact h04
  · norm_num only [edge_falls f hf (by decide), edge_rises]
    exact hm

/-- A pure real fact: no valley for `h3 > 1` in the chamber relation. -/
theorem no_valley_h {s t h3 h4 h5 : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (h31 : 1 < h3)
    (hrel : h3 - 1 = s * (h4 - 1) + t * (h5 - 1)) (a : h3 ≤ h4) (b : h3 ≤ h5) : False := by
  nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_right a 1) hs.le,
    mul_le_mul_of_nonneg_left (sub_le_sub_right b 1) ht.le, mul_pos (show 0 < s + t - 1 by linarith) (sub_pos.2 h31)]

/-! ### 2. New rim bridges -/

theorem v012_rim02635 (F : S0xFac 9 s0x_S24 x) (u v1 v2 : ℝ³) (hu : u ≠ 0)
    (hN0 : LexPos3 (-⟪F.N 0, u⟫) (-⟪F.N 0, v1⟫) (-⟪F.N 0, v2⟫))
    (hN5 : LexPos3 (-⟪F.N 5, u⟫) (-⟪F.N 5, v1⟫) (-⟪F.N 5, v2⟫))
    (hN8 : LexPos3 (-⟪F.N 8, u⟫) (-⟪F.N 8, v1⟫) (-⟪F.N 8, v2⟫))
    (hN3 : LexPos3 (-⟪F.N 3, u⟫) (-⟪F.N 3, v1⟫) (-⟪F.N 3, v2⟫))
    (hN2 : LexPos3 ⟪F.N 2, u⟫ ⟪F.N 2, v1⟫ ⟪F.N 2, v2⟫)
    (hN7 : LexPos3 ⟪F.N 7, u⟫ ⟪F.N 7, v1⟫ ⟪F.N 7, v2⟫)
    (hN6 : LexPos3 ⟪F.N 6, u⟫ ⟪F.N 6, v1⟫ ⟪F.N 6, v2⟫)
    (huni : UniC (fun i : ZMod 5 => zl u v1 v2 (x ((![0, 2, 6, 3, 5] : ZMod 5 → Fin 7) i)))) :
    IsRupert (univ.image x) := by
  refine rimAny F u v1 v2 hu (by decide : 3 ≤ 5) ![0, 2, 6, 3, 5]
    (by decide : Function.Injective (![0, 2, 6, 3, 5] : ZMod 5 → Fin 7)) ![0, 5, 8, 3, 3]
    ![2, 7, 7, 6, 2] ?_ ?_ (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ (uniC_lpv u v1 v2 _ huni)
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i
    fin_cases i
    · exact edge02_02 F
    · exact edge26_57 F
    · show orientSign x * Minimality.det3 (x 3 - x 6) (F.N 8) (F.N 7) < 0
      rw [show x 3 - x 6 = -(x 6 - x 3) by abel, det3_neg_left, det3_perm23]
      linarith [edge36_78 F]
    · exact edge35_36 F
    · show orientSign x * Minimality.det3 (x 0 - x 5) (F.N 3) (F.N 2) < 0
      rw [show x 0 - x 5 = -(x 5 - x 0) by abel, det3_neg_left, det3_perm23]
      linarith [edge05_23 F]
  · intro i; fin_cases i
    · exact hN0
    · exact hN5
    · exact hN8
    · exact hN3
    · exact hN3
  · intro i; fin_cases i
    · exact hN2
    · exact hN7
    · exact hN7
    · exact hN6
    · exact hN2

theorem v012_rim02634 (F : S0xFac 9 s0x_S24 x) (u v1 v2 : ℝ³) (hu : u ≠ 0)
    (hN0 : LexPos3 (-⟪F.N 0, u⟫) (-⟪F.N 0, v1⟫) (-⟪F.N 0, v2⟫))
    (hN5 : LexPos3 (-⟪F.N 5, u⟫) (-⟪F.N 5, v1⟫) (-⟪F.N 5, v2⟫))
    (hN8 : LexPos3 (-⟪F.N 8, u⟫) (-⟪F.N 8, v1⟫) (-⟪F.N 8, v2⟫))
    (hN4 : LexPos3 (-⟪F.N 4, u⟫) (-⟪F.N 4, v1⟫) (-⟪F.N 4, v2⟫))
    (hN2 : LexPos3 ⟪F.N 2, u⟫ ⟪F.N 2, v1⟫ ⟪F.N 2, v2⟫)
    (hN7 : LexPos3 ⟪F.N 7, u⟫ ⟪F.N 7, v1⟫ ⟪F.N 7, v2⟫)
    (hN3 : LexPos3 ⟪F.N 3, u⟫ ⟪F.N 3, v1⟫ ⟪F.N 3, v2⟫)
    (huni : UniC (fun i : ZMod 5 => zl u v1 v2 (x ((![0, 2, 6, 3, 4] : ZMod 5 → Fin 7) i)))) :
    IsRupert (univ.image x) := by
  refine rimAny F u v1 v2 hu (by decide : 3 ≤ 5) ![0, 2, 6, 3, 4]
    (by decide : Function.Injective (![0, 2, 6, 3, 4] : ZMod 5 → Fin 7)) ![0, 5, 8, 8, 4]
    ![2, 7, 7, 3, 3] ?_ ?_ (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ (uniC_lpv u v1 v2 _ huni)
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i
    fin_cases i
    · exact edge02_02 F
    · exact edge26_57 F
    · show orientSign x * Minimality.det3 (x 3 - x 6) (F.N 8) (F.N 7) < 0
      rw [show x 3 - x 6 = -(x 6 - x 3) by abel, det3_neg_left, det3_perm23]
      linarith [edge36_78 F]
    · show orientSign x * Minimality.det3 (x 4 - x 3) (F.N 8) (F.N 3) < 0
      rw [det3_perm23]; linarith [edge34_38 F]
    · show orientSign x * Minimality.det3 (x 0 - x 4) (F.N 4) (F.N 3) < 0
      rw [show x 0 - x 4 = -(x 4 - x 0) by abel, det3_neg_left, det3_perm23]
      linarith [edge04_34 F]
  · intro i; fin_cases i
    · exact hN0
    · exact hN5
    · exact hN8
    · exact hN8
    · exact hN4
  · intro i; fin_cases i
    · exact hN2
    · exact hN7
    · exact hN7
    · exact hN3
    · exact hN3

theorem v012_rim026435 (F : S0xFac 9 s0x_S24 x) (u v1 v2 : ℝ³) (hu : u ≠ 0)
    (hN0 : LexPos3 (-⟪F.N 0, u⟫) (-⟪F.N 0, v1⟫) (-⟪F.N 0, v2⟫))
    (hN5 : LexPos3 (-⟪F.N 5, u⟫) (-⟪F.N 5, v1⟫) (-⟪F.N 5, v2⟫))
    (hN4 : LexPos3 (-⟪F.N 4, u⟫) (-⟪F.N 4, v1⟫) (-⟪F.N 4, v2⟫))
    (hN3 : LexPos3 (-⟪F.N 3, u⟫) (-⟪F.N 3, v1⟫) (-⟪F.N 3, v2⟫))
    (hN2 : LexPos3 ⟪F.N 2, u⟫ ⟪F.N 2, v1⟫ ⟪F.N 2, v2⟫)
    (hN7 : LexPos3 ⟪F.N 7, u⟫ ⟪F.N 7, v1⟫ ⟪F.N 7, v2⟫)
    (hN8 : LexPos3 ⟪F.N 8, u⟫ ⟪F.N 8, v1⟫ ⟪F.N 8, v2⟫)
    (hN6 : LexPos3 ⟪F.N 6, u⟫ ⟪F.N 6, v1⟫ ⟪F.N 6, v2⟫)
    (huni : UniC (fun i : ZMod 6 => zl u v1 v2 (x ((![0, 2, 6, 4, 3, 5] : ZMod 6 → Fin 7) i)))) :
    IsRupert (univ.image x) := by
  refine rimAny F u v1 v2 hu (by decide : 3 ≤ 6) ![0, 2, 6, 4, 3, 5]
    (by decide : Function.Injective (![0, 2, 6, 4, 3, 5] : ZMod 6 → Fin 7)) ![0, 5, 4, 3, 3, 3]
    ![2, 7, 8, 8, 6, 2] ?_ ?_ (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ (uniC_lpv u v1 v2 _ huni)
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i
    fin_cases i
    · exact edge02_02 F
    · exact edge26_57 F
    · show orientSign x * Minimality.det3 (x 4 - x 6) (F.N 4) (F.N 8) < 0
      rw [show x 4 - x 6 = -(x 6 - x 4) by abel, det3_neg_left]; linarith [edge46_48 F]
    · show orientSign x * Minimality.det3 (x 3 - x 4) (F.N 3) (F.N 8) < 0
      rw [show x 3 - x 4 = -(x 4 - x 3) by abel, det3_neg_left]; linarith [edge34_38 F]
    · exact edge35_36 F
    · show orientSign x * Minimality.det3 (x 0 - x 5) (F.N 3) (F.N 2) < 0
      rw [show x 0 - x 5 = -(x 5 - x 0) by abel, det3_neg_left, det3_perm23]
      linarith [edge05_23 F]
  · intro i; fin_cases i
    · exact hN0
    · exact hN5
    · exact hN4
    · exact hN3
    · exact hN3
    · exact hN3
  · intro i; fin_cases i
    · exact hN2
    · exact hN7
    · exact hN8
    · exact hN8
    · exact hN6
    · exact hN2

/-! ### 3. `BoxL2`: `N4 < 0` and `N6 > 0` -/

theorem boxL2_n4_neg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hb : BoxL2 x F) : ⟪F.N 4, V012 x⟫ < 0 := by
  have hch := chamber24_of_hole hCR
  obtain ⟨hO, _⟩ := hCR
  rcases hb.1.lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨hA, hB, _, _⟩ := v012_pos_of_ob1 F hO
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have hk7 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  have h7 := hb.2
  rw [n7_v012 F hch] at h7
  rw [n4_v012_eq' F] at h
  have e4 : (Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1) = 0 :=
    (mul_eq_zero.mp h).resolve_left hk4.ne'
  have e7 : 0 < (Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1) :=
    (mul_pos_iff_of_pos_left hk7).mp h7
  have hp34 := hch.cham.p34
  nlinarith [mul_pos hB (sub_pos.2 hp34)]

theorem boxL2_n6_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hb : BoxL2 x F) : 0 < ⟪F.N 6, V012 x⟫ := by
  by_contra h6; push Not at h6
  have hFC := noFC hCR
  obtain ⟨hO, _⟩ := hCR
  have B := base_of_ob1 F hO
  have e := ev_small_neg (a := -⟪F.N 6, x 2 - x 0⟫) (b := ⟪F.N 6, -F.N 0⟫) (by linarith [np6 F])
  obtain ⟨τ, he, hτ⟩ := (e.and small_pos).exists
  have hN6 : LexPos3 (-⟪F.N 6, V012 x⟫) (-⟪F.N 6, v1p F τ⟫) (-⟪F.N 6, v2p F τ⟫) := by
    rcases h6.lt_or_eq with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by rw [h]; simp, Or.inl (by rw [inner_v1p]; linarith)⟩
  have hd := kit_det_p F B hτ
  have fN0 := kit_N0_p F B hτ
  have fN2 : LexPos3 ⟪F.N 2, V012 x⟫ ⟪F.N 2, v1p F τ⟫ ⟪F.N 2, v2p F τ⟫ := Or.inl B.hf2
  have fN7 : LexPos3 ⟪F.N 7, V012 x⟫ ⟪F.N 7, v1p F τ⟫ ⟪F.N 7, v2p F τ⟫ := Or.inl hb.2
  have fN5 : LexPos3 (-⟪F.N 5, V012 x⟫) (-⟪F.N 5, v1p F τ⟫) (-⟪F.N 5, v2p F τ⟫) :=
    Or.inl (neg_pos.2 (n5_neg F hO))
  rcases LPv_trich (V012 x) (v1p F τ) (v2p F τ) (F.N 8) with h8 | h8 | h8
  · rcases LPv_trich (V012 x) (v1p F τ) (v2p F τ) (F.N 3) with h3 | h3 | h3
    · refine facetCell_of_lex3_neg hFC 6 _ _ _ hN6 ?_
      intro s hs
      have e : Minimality.T24.Z0.nb 6 = {2, 3, 7} := by decide
      rw [e] at hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact fN2
      · exact h3
      · exact fN7
    · exact facet2_false hFC fN2 fN0 hN6 (lneg_of_LPv h3)
    · exact n3_ne F (zv_zero hd h3.1 h3.2.1 h3.2.2)
  · refine facetCell_of_lex3 hFC 7 _ _ _ fN7 ?_
    intro s hs
    have e : Minimality.T24.Z0.nb 7 = {6, 8, 5} := by decide
    rw [e] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact hN6
    · exact lneg_of_LPv h8
    · exact fN5
  · exact n8_ne F (zv_zero hd h8.1 h8.2.1 h8.2.2)

/-! ### 4. `BoxL2`: the four sign patterns at the flipped view -/

/-- Common data at the flipped view `(V012, v1p τ, v2p τ)` for `τ > 0`. -/
theorem boxL2_pp (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hb : BoxL2 x F) {τ : ℝ} (hτ : 0 < τ)
    (h3 : LPv (V012 x) (v1p F τ) (v2p F τ) (F.N 3)) (h8 : LPv (V012 x) (v1p F τ) (v2p F τ) (F.N 8)) :
    IsRupert (univ.image x) := by
  have hN4 := boxL2_n4_neg F hCR hb
  obtain ⟨hO, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hd := kit_det_p F B hτ
  set zz : Fin 7 → Lex (ℝ × Lex (ℝ × ℝ)) := fun i => zl (V012 x) (v1p F τ) (v2p F τ) (x i) with hzz
  have hzinj : ∀ i j : Fin 7, zz i = zz j → i = j := fun i j h => hinj (zl_inj' hd h)
  have o20 : zz 2 < zz 0 := kit_o20p F B τ
  have o62 : zz 6 < zz 2 := zl_lt_of_h B.hMpos _ _ (by rw [B.hh6, B.hh2]; linarith [B.hmu])
  refine v012_rim0264 F _ _ _ B.hVne (kit_N0_p F B hτ) (Or.inl (neg_pos.2 (n5_neg F hO)))
    (Or.inl (neg_pos.2 hN4)) (Or.inl B.hf2) (Or.inl hb.2) h8 h3 ?_
  exact uniP1 (fun i : ZMod 4 => zz ((![0, 2, 6, 4] : ZMod 4 → Fin 7) i))
    (inj_rim (by decide : Function.Injective (![0, 2, 6, 4] : ZMod 4 → Fin 7)) zz hzinj) o20 o62

theorem boxL2_nn (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hb : BoxL2 x F) {τ : ℝ} (hτ : 0 < τ)
    (h3 : LPv (V012 x) (v1p F τ) (v2p F τ) (-F.N 3)) (h8 : LPv (V012 x) (v1p F τ) (v2p F τ) (-F.N 8)) :
    IsRupert (univ.image x) := by
  have hN6 := boxL2_n6_pos F hCR hb
  have hch := chamber24_of_hole hCR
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
  have o62 : zz 6 < zz 2 := zl_lt_of_h B.hMpos _ _ (by rw [B.hh6, B.hh2]; linarith [B.hmu])
  have hL : zz 0 < zz 5 ∨ zz 3 < zz 5 := by
    rcases hL2 with h | h
    · rw [B.hh2] at h
      exact Or.inl (zl_lt_of_h B.hMpos _ _ (by rw [B.hh0]; exact h))
    · exact Or.inr (zl_lt_of_h B.hMpos _ _ h)
  refine v012_rim02635 F _ _ _ B.hVne (kit_N0_p F B hτ) (Or.inl (neg_pos.2 (n5_neg F hO)))
    (lneg_of_LPv h8) (lneg_of_LPv h3) (Or.inl B.hf2) (Or.inl hb.2) (Or.inl hN6) ?_
  exact uniP2 (fun i : ZMod 5 => zz ((![0, 2, 6, 3, 5] : ZMod 5 → Fin 7) i))
    (inj_rim (by decide : Function.Injective (![0, 2, 6, 3, 5] : ZMod 5 → Fin 7)) zz hzinj) o20 o62 hL

theorem boxL2_pn (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hb : BoxL2 x F) {τ : ℝ} (hτ : 0 < τ)
    (hτ0 : 0 < ⟪x 4 - x 0, v1p F τ⟫)
    (h3 : LPv (V012 x) (v1p F τ) (v2p F τ) (F.N 3)) (h8 : LPv (V012 x) (v1p F τ) (v2p F τ) (-F.N 8)) :
    h012 x 4 < 1 ∧ h012 x 4 ≤ h012 x 3 ∧ h012 x 6 ≤ h012 x 3 := by
  have hN4 := boxL2_n4_neg F hCR hb
  obtain ⟨hO, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hd := kit_det_p F B hτ
  set zz : Fin 7 → Lex (ℝ × Lex (ℝ × ℝ)) := fun i => zl (V012 x) (v1p F τ) (v2p F τ) (x i) with hzz
  have hzinj : ∀ i j : Fin 7, zz i = zz j → i = j := fun i j h => hinj (zl_inj' hd h)
  have o20 : zz 2 < zz 0 := kit_o20p F B τ
  have o62 : zz 6 < zz 2 := zl_lt_of_h B.hMpos _ _ (by rw [B.hh6, B.hh2]; linarith [B.hmu])
  have hk : zz 4 < zz 0 ∧ zz 4 < zz 3 ∧ zz 6 < zz 3 := by
    by_contra hnot
    exact hR (v012_rim02634 F _ _ _ B.hVne (kit_N0_p F B hτ) (Or.inl (neg_pos.2 (n5_neg F hO)))
      (lneg_of_LPv h8) (Or.inl (neg_pos.2 hN4)) (Or.inl B.hf2) (Or.inl hb.2) h3
      (uniP3 (fun i : ZMod 5 => zz ((![0, 2, 6, 3, 4] : ZMod 5 → Fin 7) i))
        (inj_rim (by decide : Function.Injective (![0, 2, 6, 3, 4] : ZMod 5 → Fin 7)) zz hzinj) o20 o62 hnot))
  have h43 := h_le_of_zl B.hMpos _ _ hk.2.1
  have h63 := h_le_of_zl B.hMpos _ _ hk.2.2
  have h40 := h_le_of_zl B.hMpos _ _ hk.1
  rw [B.hh0] at h40
  refine ⟨lt_of_le_of_ne h40 fun e => ?_, h43, h63⟩
  have := zl_lt_of_tie B.hMpos (v1p F τ) (v2p F τ) (i := 0) (j := 4) (by rw [B.hh0, e]) hτ0
  exact lt_asymm this hk.1

theorem boxL2_np (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hb : BoxL2 x F) {τ : ℝ} (hτ : 0 < τ)
    (hτc : Yf x 4 2 < Yf x 3 2 → 0 < ⟪x 3 - x 4, v1p F τ⟫)
    (h3 : LPv (V012 x) (v1p F τ) (v2p F τ) (-F.N 3)) (h8 : LPv (V012 x) (v1p F τ) (v2p F τ) (F.N 8)) :
    h012 x 3 < 1 ∧ h012 x 3 < h012 x 4 ∧ h012 x 4 < 1 ∧ h012 x 6 ≤ h012 x 4 ∧ Yf x 4 2 < Yf x 3 2 := by
  have hN4 := boxL2_n4_neg F hCR hb
  have hN6 := boxL2_n6_pos F hCR hb
  have hch := chamber24_of_hole hCR
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hMne := B.hMpos.ne'
  have hfr := fr_of_chamber hch
  have hL2 := l2_strict F hMne hch hfr
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hd := kit_det_p F B hτ
  set zz : Fin 7 → Lex (ℝ × Lex (ℝ × ℝ)) := fun i => zl (V012 x) (v1p F τ) (v2p F τ) (x i) with hzz
  have hzinj : ∀ i j : Fin 7, zz i = zz j → i = j := fun i j h => hinj (zl_inj' hd h)
  have o20 : zz 2 < zz 0 := kit_o20p F B τ
  have o62 : zz 6 < zz 2 := zl_lt_of_h B.hMpos _ _ (by rw [B.hh6, B.hh2]; linarith [B.hmu])
  have hL : zz 0 < zz 5 ∨ zz 3 < zz 5 := by
    rcases hL2 with h | h
    · rw [B.hh2] at h
      exact Or.inl (zl_lt_of_h B.hMpos _ _ (by rw [B.hh0]; exact h))
    · exact Or.inr (zl_lt_of_h B.hMpos _ _ h)
  have hk : zz 3 < zz 4 ∧ zz 6 < zz 4 ∧ zz 3 < zz 5 := by
    by_contra hnot
    exact hR (v012_rim026435 F _ _ _ B.hVne (kit_N0_p F B hτ) (Or.inl (neg_pos.2 (n5_neg F hO)))
      (Or.inl (neg_pos.2 hN4)) (lneg_of_LPv h3) (Or.inl B.hf2) (Or.inl hb.2) h8 (Or.inl hN6)
      (uniP4 (fun i : ZMod 6 => zz ((![0, 2, 6, 4, 3, 5] : ZMod 6 → Fin 7) i))
        (inj_rim (by decide : Function.Injective (![0, 2, 6, 4, 3, 5] : ZMod 6 → Fin 7)) zz hzinj) o20 o62 hL hnot))
  have h34 := h_le_of_zl B.hMpos _ _ hk.1
  have h64 := h_le_of_zl B.hMpos _ _ hk.2.1
  have h35 := h_le_of_zl B.hMpos _ _ hk.2.2
  have hid := h34_pos F B ht hx3
  have hrel := h_rel F B hx3
  have hc := x6_pos' F 4 (by simp)
  have hr := x6_pos' F 3 (by simp)
  have h31 : h012 x 3 < 1 := by
    by_contra h; push Not at h
    rcases h.lt_or_eq with h | h
    · exact no_valley_h hs ht hch.hst h hrel h34 h35
    · have h41 : 1 ≤ h012 x 4 := by linarith
      rw [← h] at hid
      nlinarith [mul_nonneg hr.le (sub_nonneg.2 h41)]
  have h34s : h012 x 3 < h012 x 4 := by
    refine lt_of_le_of_ne h34 fun e => ?_
    have hrc : Yf x 4 2 < Yf x 3 2 := by
      by_contra hh; push Not at hh
      rw [← e] at hid
      nlinarith [mul_nonneg (sub_nonneg.2 hh) (sub_nonneg.2 h31.le)]
    have := zl_lt_of_tie B.hMpos (v1p F τ) (v2p F τ) (i := 4) (j := 3) e.symm (hτc hrc)
    exact lt_asymm this hk.1
  obtain ⟨h4lt, hcr⟩ := r_gt_c_pure hc hr h31 h34s hid
  exact ⟨h31, h34s, h4lt, h64, hcr⟩

theorem lpv_pos_of {u v1 v2 w : ℝ³} (h : 0 < ⟪w, u⟫) : LPv u v1 v2 w := Or.inl h

theorem lpv_neg_of {u v1 v2 w : ℝ³} (h : ⟪w, u⟫ < 0) : LPv u v1 v2 (-w) :=
  Or.inl (by rw [inner_neg_left]; linarith)

/-- **A374 Sec. 1 (conclusion), `BoxL2`.** -/
def BoxL2V012 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 4, V012 x⟫ < 0 ∧ 0 < ⟪F.N 6, V012 x⟫ ∧
  ¬ (0 < ⟪F.N 3, V012 x⟫ ∧ 0 < ⟪F.N 8, V012 x⟫) ∧
  ¬ (⟪F.N 3, V012 x⟫ < 0 ∧ ⟪F.N 8, V012 x⟫ < 0) ∧ h012 x 4 < 1 ∧
  (0 < ⟪F.N 3, V012 x⟫ → ⟪F.N 8, V012 x⟫ < 0 → h012 x 4 ≤ h012 x 3 ∧ h012 x 6 ≤ h012 x 3) ∧
  (⟪F.N 3, V012 x⟫ < 0 → 0 < ⟪F.N 8, V012 x⟫ →
    h012 x 3 < 1 ∧ h012 x 3 < h012 x 4 ∧ h012 x 6 ≤ h012 x 4 ∧ Yf x 4 2 < Yf x 3 2)

theorem boxL2_v012 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hb : BoxL2 x F) : BoxL2V012 x F := by
  have hn4 := boxL2_n4_neg F hCR hb
  have hn6 := boxL2_n6_pos F hCR hb
  have hCR' := hCR
  obtain ⟨hO, _⟩ := hCR
  have B := base_of_ob1 F hO
  have evc : ∀ᶠ τ : ℝ in atTop, (Yf x 4 2 < Yf x 3 2 → 0 < ⟪x 3 - x 4, v1p F τ⟫) := by
    by_cases h : Yf x 4 2 < Yf x 3 2
    · filter_upwards [ev_x34 F B h] with τ hτ _
      exact hτ
    · exact Filter.Eventually.of_forall fun τ h' => absurd h' h
  obtain ⟨τ, hτ0, hτc, hτ⟩ := ((ev_x40 F B).and (evc.and (Filter.eventually_gt_atTop (0 : ℝ)))).exists
  have h4lt : h012 x 4 < 1 := by
    rcases LPv_trich (V012 x) (v1p F τ) (v2p F τ) (F.N 3) with h3 | h3 | h3
    · rcases LPv_trich (V012 x) (v1p F τ) (v2p F τ) (F.N 8) with h8 | h8 | h8
      · exact (hR (boxL2_pp F hCR' hb hτ h3 h8)).elim
      · exact (boxL2_pn F hCR' hR hb hτ hτ0 h3 h8).1
      · exact (n8_ne F (zv_zero (kit_det_p F B hτ) h8.1 h8.2.1 h8.2.2)).elim
    · rcases LPv_trich (V012 x) (v1p F τ) (v2p F τ) (F.N 8) with h8 | h8 | h8
      · exact (boxL2_np F hCR' hR hb hτ hτc h3 h8).2.2.1
      · exact (hR (boxL2_nn F hCR' hb hτ h3 h8)).elim
      · exact (n8_ne F (zv_zero (kit_det_p F B hτ) h8.1 h8.2.1 h8.2.2)).elim
    · exact (n3_ne F (zv_zero (kit_det_p F B hτ) h3.1 h3.2.1 h3.2.2)).elim
  refine ⟨hn4, hn6, ?_, ?_, h4lt, ?_, ?_⟩
  · rintro ⟨a, b⟩
    exact hR (boxL2_pp F hCR' hb one_pos (lpv_pos_of a) (lpv_pos_of b))
  · rintro ⟨a, b⟩
    exact hR (boxL2_nn F hCR' hb one_pos (lpv_neg_of a) (lpv_neg_of b))
  · intro a b
    have := boxL2_pn F hCR' hR hb hτ hτ0 (lpv_pos_of a) (lpv_neg_of b)
    exact ⟨this.2.1, this.2.2⟩
  · intro a b
    have := boxL2_np F hCR' hR hb hτ hτc (lpv_neg_of a) (lpv_pos_of b)
    exact ⟨this.1, this.2.1, this.2.2.2.1, this.2.2.2.2⟩

/-- Mirror (`BoxR2`) form by `pi24` transport. -/
theorem boxR2_v012 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hb : BoxR2 x F) : BoxL2V012 (x ∘ pi24) (sym24 F) :=
  boxL2_v012 (sym24 F) (coreRest_mirror hCR hR) (fun h => hR (isRupert_of_comp_pi24 h)) hb

/-! ### 5. `BoxL1` (A374 Sec. 2) -/

theorem h4_ge_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hN4 : ⟪F.N 4, V012 x⟫ ≤ 0) (hK : K7 x F) :
    1 ≤ h012 x 4 := by
  by_contra h; push Not at h
  rcases hN4.lt_or_eq with h4 | h4
  · exact hR (corner_k7_closed F hCR h4 h hK)
  · have hN7 : ⟪F.N 7, V012 x⟫ ≤ 0 := by
      rcases hK with h' | ⟨h', _⟩
      · exact h'.le
      · exact h'.le
    exact hR (case2C F hCR h4 hN7 h)

theorem h3_gt_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (h4ge : 1 ≤ h012 x 4) : 1 < h012 x 3 := by
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hid := h34_pos F B ht hx3
  have hc := x6_pos' F 4 (by simp)
  have hr := x6_pos' F 3 (by simp)
  by_contra h; push Not at h
  nlinarith [mul_nonneg hr.le (sub_nonneg.2 h4ge), mul_nonneg hc.le (sub_nonneg.2 h)]

theorem h3num_eq (F : S0xFac 9 s0x_S24 x) (hMne : M22_012 x ≠ 0) :
    H3_num x = M22_012 x * (h012 x 3 - 1) := by
  rw [h012_eq F hMne 3, mu012_eq, ← M22_012_eq x]
  unfold H3_num
  field_simp
  ring

theorem h4num_eq (F : S0xFac 9 s0x_S24 x) (hMne : M22_012 x ≠ 0) :
    H4_num x = M22_012 x * (h012 x 4 - 1) := by
  rw [h012_eq F hMne 4, mu012_eq, ← M22_012_eq x]
  unfold H4_num
  field_simp
  ring

/-- **A374 Sec. 2, item 3.**  On `BoxL1` with `K7` and `h4 ≠ 1` (the isolated dependency `B1LCorner2 (i)`),
`H3_num > 0` and `H4_num > 0`: the first disjunct of `ChainTailG10DU_leaf2` is contradictory. -/
theorem h34num_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hN4 : ⟪F.N 4, V012 x⟫ ≤ 0) (hK : K7 x F)
    (hne : h012 x 4 ≠ 1) : 0 < H3_num x ∧ 0 < H4_num x := by
  have h4ge := h4_ge_one F hCR hR hN4 hK
  have h4gt : 1 < h012 x 4 := lt_of_le_of_ne h4ge (Ne.symm hne)
  have h3gt := h3_gt_one F hCR h4ge
  obtain ⟨hO, _⟩ := hCR
  have hMpos := (base_of_ob1 F hO).hMpos
  rw [h3num_eq F hMpos.ne', h4num_eq F hMpos.ne']
  exact ⟨mul_pos hMpos (sub_pos.2 h3gt), mul_pos hMpos (sub_pos.2 h4gt)⟩

theorem leaf2_first_disjunct_false (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hb : BoxL1a x F) (hK : K7 x F)
    (hne : h012 x 4 ≠ 1) : ¬ (H3_num x ≤ 0 ∨ H4_num x ≤ 0) := by
  have := h34num_pos F hCR hR hb.1.1 hK hne
  rintro (h | h) <;> linarith [this.1, this.2]

/-- Mirror form (for the `BoxR1a` disjunct of `ChainTailG10DU_leaf2`). -/
theorem leaf2_first_disjunct_false_mirror (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hR : ¬ IsRupert (univ.image x)) (hb : BoxR1a x F)
    (hK : K7 (x ∘ pi24) (sym24 F)) (hne : h012 (x ∘ pi24) 4 ≠ 1) :
    ¬ (H3_num (x ∘ pi24) ≤ 0 ∨ H4_num (x ∘ pi24) ≤ 0) :=
  leaf2_first_disjunct_false (sym24 F) (coreRest_mirror hCR hR)
    (fun h => hR (isRupert_of_comp_pi24 h)) hb hK hne

/-- Flipped closing lemma of Sec. 2: `N8` lex-negative at `v1p τ`, `N3` lex-positive, `h3, h4 > 1`. -/
theorem s2_close_flipped (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    {τ : ℝ} (hτ : 0 < τ)
    (hN4 : LexPos3 (-⟪F.N 4, V012 x⟫) (-⟪F.N 4, v1p F τ⟫) (-⟪F.N 4, v2p F τ⟫))
    (hN7 : LexPos3 (-⟪F.N 7, V012 x⟫) (-⟪F.N 7, v1p F τ⟫) (-⟪F.N 7, v2p F τ⟫))
    (hN8 : LexPos3 (-⟪F.N 8, V012 x⟫) (-⟪F.N 8, v1p F τ⟫) (-⟪F.N 8, v2p F τ⟫))
    (hN3 : LexPos3 ⟪F.N 3, V012 x⟫ ⟪F.N 3, v1p F τ⟫ ⟪F.N 3, v2p F τ⟫)
    (h3 : 1 < h012 x 3) (h4 : 1 < h012 x 4) : IsRupert (univ.image x) := by
  have hch := chamber24_of_hole hCR
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hd := kit_det_p F B hτ
  have hrel := h_rel F B hx3
  set zz : Fin 7 → Lex (ℝ × Lex (ℝ × ℝ)) := fun i => zl (V012 x) (v1p F τ) (v2p F τ) (x i) with hzz
  have hzinj : ∀ i j : Fin 7, zz i = zz j → i = j := fun i j h => hinj (zl_inj' hd h)
  have o20 : zz 2 < zz 0 := kit_o20p F B τ
  have o04 : zz 0 < zz 4 := zl_lt_of_h B.hMpos _ _ (by rw [B.hh0]; exact h4)
  have fN0 := kit_N0_p F B hτ
  have fN2 : LexPos3 ⟪F.N 2, V012 x⟫ ⟪F.N 2, v1p F τ⟫ ⟪F.N 2, v2p F τ⟫ := Or.inl B.hf2
  rcases LPv_trich (V012 x) (v1p F τ) (v2p F τ) (F.N 6) with h6 | h6 | h6
  · refine v012_rim34 F _ _ _ B.hVne fN0 hN7 hN8 hN4 fN2 h6 hN3 ?_
    exact uniP7 (fun i : ZMod 4 => zz ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i))
      (inj_rim (by decide : Function.Injective (![0, 2, 3, 4] : ZMod 4 → Fin 7)) zz hzinj) o20 o04
  · have hm : zz 5 < zz 3 ∨ zz 4 < zz 3 := by
      by_contra hnot; push Not at hnot
      have a : zz 3 < zz 5 := lt_of_le_of_ne hnot.1 (fun e => absurd (hzinj _ _ e) (by decide))
      have b : zz 3 < zz 4 := lt_of_le_of_ne hnot.2 (fun e => absurd (hzinj _ _ e) (by decide))
      exact no_valley_h hs ht hch.hst h3 hrel (h_le_of_zl B.hMpos _ _ b) (h_le_of_zl B.hMpos _ _ a)
    refine v012_rim534 F _ _ _ B.hVne fN0 (lneg_of_LPv h6) hN8 hN4 fN2 hN3 ?_
    exact uniP8 (fun i : ZMod 5 => zz ((![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) i))
      (inj_rim (by decide : Function.Injective (![0, 2, 5, 3, 4] : ZMod 5 → Fin 7)) zz hzinj) o20 o04 hm
  · exact absurd (zv_zero hd h6.1 h6.2.1 h6.2.2) (n6_ne F)

/-- Unflipped closing lemma of Sec. 2: `N8` lex-negative at `v1t τ`, `N3` lex-positive, `h3 > 1`. -/
theorem s2_close_unflipped (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    {τ : ℝ} (hτ : 0 < τ)
    (hN4 : LexPos3 (-⟪F.N 4, V012 x⟫) (-⟪F.N 4, v1t F τ⟫) (-⟪F.N 4, v2t F τ⟫))
    (hN7 : LexPos3 (-⟪F.N 7, V012 x⟫) (-⟪F.N 7, v1t F τ⟫) (-⟪F.N 7, v2t F τ⟫))
    (hN8 : LexPos3 (-⟪F.N 8, V012 x⟫) (-⟪F.N 8, v1t F τ⟫) (-⟪F.N 8, v2t F τ⟫))
    (hN3 : LexPos3 ⟪F.N 3, V012 x⟫ ⟪F.N 3, v1t F τ⟫ ⟪F.N 3, v2t F τ⟫)
    (h3 : 1 < h012 x 3) : IsRupert (univ.image x) := by
  have hch := chamber24_of_hole hCR
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hMne := B.hMpos.ne'
  have hfr := fr_of_chamber hch
  have hL2 := l2_strict F hMne hch hfr
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hd := kit_det F B hτ
  have hrel := h_rel F B hx3
  set zz : Fin 7 → Lex (ℝ × Lex (ℝ × ℝ)) := fun i => zl (V012 x) (v1t F τ) (v2t F τ) (x i) with hzz
  have hzinj : ∀ i j : Fin 7, zz i = zz j → i = j := fun i j h => hinj (zl_inj' hd h)
  have o02 : zz 0 < zz 2 := kit_o20 F B τ
  have o23 : zz 2 < zz 3 := zl_lt_of_h B.hMpos _ _ (by rw [B.hh2]; exact h3)
  have fN0 := kit_N0 F B hτ
  have fN2 : LexPos3 ⟪F.N 2, V012 x⟫ ⟪F.N 2, v1t F τ⟫ ⟪F.N 2, v2t F τ⟫ := Or.inl B.hf2
  rcases LPv_trich (V012 x) (v1t F τ) (v2t F τ) (F.N 6) with h6 | h6 | h6
  · refine v012_rim34 F _ _ _ B.hVne fN0 hN7 hN8 hN4 fN2 h6 hN3 ?_
    exact uni2350b (fun i : ZMod 4 => zz ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i)) o02 o23
      (fun e => absurd (hzinj _ _ e) (by decide))
  · have h5 : 1 < h012 x 5 := by
      rcases hL2 with h | h
      · rw [B.hh2] at h; exact h
      · linarith
    have o25 : zz 2 < zz 5 := zl_lt_of_h B.hMpos _ _ (by rw [B.hh2]; exact h5)
    have hm : zz 5 < zz 3 ∨ zz 4 < zz 3 := by
      by_contra hnot; push Not at hnot
      have a : zz 3 < zz 5 := lt_of_le_of_ne hnot.1 (fun e => absurd (hzinj _ _ e) (by decide))
      have b : zz 3 < zz 4 := lt_of_le_of_ne hnot.2 (fun e => absurd (hzinj _ _ e) (by decide))
      exact no_valley_h hs ht hch.hst h3 hrel (h_le_of_zl B.hMpos _ _ b) (h_le_of_zl B.hMpos _ _ a)
    refine v012_rim534 F _ _ _ B.hVne fN0 (lneg_of_LPv h6) hN8 hN4 fN2 hN3 ?_
    exact uniP6 (fun i : ZMod 5 => zz ((![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) i))
      (inj_rim (by decide : Function.Injective (![0, 2, 5, 3, 4] : ZMod 5 → Fin 7)) zz hzinj) o02 o25 hm
  · exact absurd (zv_zero hd h6.1 h6.2.1 h6.2.2) (n6_ne F)

/-- **A374 Sec. 2, `BoxL1a`-type conclusion** (`N4.V < 0`, `N7.V < 0`, `h4 ≠ 1`):
`1 < h3`, `1 < h4`, `0 < N3.V`, `0 ≤ N8.V`, and `N8.V = 0` forces the tie `⟨N8, x2 - x0⟩ = 0`, `⟨N8, -N0⟩ > 0`. -/
theorem boxL1_v012 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hN4 : ⟪F.N 4, V012 x⟫ < 0) (hN7 : ⟪F.N 7, V012 x⟫ < 0)
    (hne : h012 x 4 ≠ 1) :
    1 < h012 x 3 ∧ 1 < h012 x 4 ∧ 0 < ⟪F.N 3, V012 x⟫ ∧ 0 ≤ ⟪F.N 8, V012 x⟫ ∧
      (⟪F.N 8, V012 x⟫ = 0 → ⟪F.N 8, x 2 - x 0⟫ = 0 ∧ 0 < ⟪F.N 8, -F.N 0⟫) := by
  have hK : K7 x F := Or.inl hN7
  have h4ge := h4_ge_one F hCR hR hN4.le hK
  have h4gt : 1 < h012 x 4 := lt_of_le_of_ne h4ge (Ne.symm hne)
  have h3gt := h3_gt_one F hCR h4ge
  have hCR' := hCR
  obtain ⟨hO, _⟩ := hCR
  have B := base_of_ob1 F hO
  have fN4 : ∀ v1 v2 : ℝ³, LexPos3 (-⟪F.N 4, V012 x⟫) (-⟪F.N 4, v1⟫) (-⟪F.N 4, v2⟫) :=
    fun _ _ => Or.inl (neg_pos.2 hN4)
  have fN7 : ∀ v1 v2 : ℝ³, LexPos3 (-⟪F.N 7, V012 x⟫) (-⟪F.N 7, v1⟫) (-⟪F.N 7, v2⟫) :=
    fun _ _ => Or.inl (neg_pos.2 hN7)
  have hN3 : 0 < ⟪F.N 3, V012 x⟫ := by
    by_contra h; push Not at h
    rcases h.lt_or_eq with h3 | h3
    · exact hR (flip_close F hCR' one_pos (fN7 _ _) (Or.inl (neg_pos.2 h3)))
    · obtain ⟨τ, hτ, hlt⟩ := exists_small_neg (a := ⟪F.N 3, x 2 - x 0⟫) (b := ⟪F.N 3, -F.N 0⟫) (np3 F)
      refine hR (v1t_close F hCR' hτ (fN7 _ _)
        (Or.inr ⟨by rw [h3]; simp, Or.inl (by rw [inner_v1t_gen]; linarith)⟩) ?_)
      exact zl_lt_of_h B.hMpos _ _ (by rw [B.hh2]; exact h3gt)
  have hN3p : ∀ v1 v2 : ℝ³, LexPos3 ⟪F.N 3, V012 x⟫ ⟪F.N 3, v1⟫ ⟪F.N 3, v2⟫ := fun _ _ => Or.inl hN3
  have hN8 : 0 ≤ ⟪F.N 8, V012 x⟫ := by
    by_contra h; push Not at h
    exact hR (s2_close_unflipped F hCR' one_pos (fN4 _ _) (fN7 _ _) (Or.inl (neg_pos.2 h)) (hN3p _ _) h3gt)
  refine ⟨h3gt, h4gt, hN3, hN8, fun h8 => ?_⟩
  have closeT : ∀ τ : ℝ, 0 < τ → ⟪F.N 8, v1t F τ⟫ < 0 → False := fun τ hτ hneg =>
    hR (s2_close_unflipped F hCR' hτ (fN4 _ _) (fN7 _ _)
      (Or.inr ⟨by rw [h8]; simp, Or.inl (by linarith)⟩) (hN3p _ _) h3gt)
  have closeP : ∀ τ : ℝ, 0 < τ → ⟪F.N 8, v1p F τ⟫ < 0 → False := fun τ hτ hneg =>
    hR (s2_close_flipped F hCR' hτ (fN4 _ _) (fN7 _ _)
      (Or.inr ⟨by rw [h8]; simp, Or.inl (by linarith)⟩) (hN3p _ _) h3gt h4gt)
  rcases lt_trichotomy ⟪F.N 8, x 2 - x 0⟫ 0 with ha | ha | ha
  · exfalso
    obtain ⟨τ, hτ, hlt⟩ := exists_small_neg (a := ⟪F.N 8, x 2 - x 0⟫) (b := ⟪F.N 8, -F.N 0⟫) ha
    exact closeT τ hτ (by rw [n8_v1t]; exact hlt)
  · rcases lt_trichotomy ⟪F.N 8, -F.N 0⟫ 0 with hb | hb | hb
    · exfalso
      exact closeT 1 one_pos (by rw [n8_v1t, ha]; linarith)
    · exfalso
      refine n8_ne F (zv_zero (det_VPN F B) h8 ha hb)
    · exact ⟨ha, hb⟩
  · exfalso
    obtain ⟨τ, hτ, hlt⟩ := exists_small_neg (a := -⟪F.N 8, x 2 - x 0⟫) (b := ⟪F.N 8, -F.N 0⟫)
      (by linarith)
    exact closeP τ hτ (by rw [inner_v1p]; exact hlt)

end Minimality.BoxV012Proof
