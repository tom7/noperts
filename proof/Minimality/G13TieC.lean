module

public import Minimality.G13TieProof

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G13TieC: formalization of Carbon A369 (view `V012`, `v1(t) = (x2 - x0) - t N0`, `v2 = V012 x v1`)
-/

namespace Minimality.G13TieCProof

open scoped RealInnerProductSpace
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
  Minimality.EdgeOrient24 Minimality.G13TieProof

variable {x : Fin 7 → ℝ³}

/-! ### 1. Eventually positive affine functions (choice of the parameter `t`) -/

theorem aff_pos {a b : ℝ} (h : 0 < b ∨ (b = 0 ∧ 0 < a)) :
    ∀ᶠ t : ℝ in Filter.atTop, 0 < a + t * b := by
  rcases h with hb | ⟨hb, ha⟩
  · refine Filter.eventually_atTop.2 ⟨(|a| + 1) / b, fun t ht => ?_⟩
    have h1 := (div_le_iff₀ hb).1 ht
    have h2 := neg_abs_le a
    nlinarith
  · exact Filter.Eventually.of_forall (fun t => by rw [hb]; linarith)

theorem aff_neg {a b : ℝ} (h : b < 0 ∨ (b = 0 ∧ a < 0)) :
    ∀ᶠ t : ℝ in Filter.atTop, a + t * b < 0 := by
  have h' : 0 < -b ∨ (-b = 0 ∧ 0 < -a) := by
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, by linarith⟩
  have := aff_pos h'
  filter_upwards [this] with t ht
  linarith

theorem det3_ne_of_orth (a b c : ℝ³) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : ⟪a, b⟫ = 0)
    (hac : ⟪a, c⟫ = 0) (hbc : ⟪b, c⟫ = 0) : Minimality.det3 a b c ≠ 0 := by
  intro h
  have hid : Minimality.det3 a b c ^ 2 =
      ⟪a, a⟫ * (⟪b, b⟫ * ⟪c, c⟫ - ⟪b, c⟫ ^ 2) - ⟪a, b⟫ * (⟪a, b⟫ * ⟪c, c⟫ - ⟪b, c⟫ * ⟪a, c⟫) +
        ⟪a, c⟫ * (⟪a, b⟫ * ⟪b, c⟫ - ⟪b, b⟫ * ⟪a, c⟫) := by
    simp only [Minimality.det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
      conj_trivial]
    ring
  rw [h, hab, hac, hbc] at hid
  have := real_inner_self_pos.mpr ha
  have := real_inner_self_pos.mpr hb
  have := real_inner_self_pos.mpr hc
  nlinarith [mul_pos (mul_pos ‹0 < ⟪a, a⟫› ‹0 < ⟪b, b⟫›) ‹0 < ⟪c, c⟫›]

/-! ### 2. Base facts -/

structure TCBase (F : S0xFac 9 s0x_S24 x) : Prop where
  hMpos : 0 < M22_012 x
  hmu : 0 ≤ mu012 x
  hf0 : ⟪F.N 0, V012 x⟫ = 0
  hf1 : ⟪F.N 1, V012 x⟫ < 0
  hf2 : 0 < ⟪F.N 2, V012 x⟫
  hVne : V012 x ≠ 0
  hN0sq : 0 < ⟪F.N 0, F.N 0⟫
  hP0 : ⟪F.N 0, x 2 - x 0⟫ = 0
  hPpos : 0 < ⟪x 2 - x 0, x 2 - x 0⟫
  hh0 : h012 x 0 = 1
  hh2 : h012 x 2 = 1
  hh6 : h012 x 6 = - mu012 x
  hK0 : 0 < - F.f 0 (x 6)
  hY22 : Yf x 2 2 = 0
  hY02 : Yf x 0 2 = 0

theorem base_of_ob1 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) : TCBase F := by
  obtain ⟨hA, hB, hM22, hmu⟩ := v012_pos_of_ob1 F hO
  have hMpos : 0 < M22_012 x := by rw [M22_012_eq]; exact hM22
  have hMne : M22_012 x ≠ 0 := hMpos.ne'
  have hmu_nn : 0 ≤ mu012 x := by rw [mu012_eq]; exact hmu
  obtain ⟨hf0, hf1, hf2, hf5⟩ := v012_facings' F hA hB
  obtain ⟨h0, h2, h6⟩ := h012_026 F hMne
  have hVne : V012 x ≠ 0 := by
    intro h; rw [h, inner_zero_right] at hf2; exact lt_irrefl _ hf2
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hN0sq : 0 < ⟪F.N 0, F.N 0⟫ := by
    apply real_inner_self_pos.mpr
    intro h0'
    have h1 := F.inner_sub 0 3 0
    rw [h0', inner_zero_left, F.zero 0 0 (by decide)] at h1
    have := F.neg 0 3 (by decide)
    linarith
  have hP0 : ⟪F.N 0, x 2 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 0 (by decide), sub_self]
  have hPpos : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr (hinj.ne (by decide)))
  have hE := frameE_det_ne_of_fac F
  have hY2 : Yf x 2 = ![0, 1, 0] := frameY_2 hE
  have hY0 : Yf x 0 = ![1, 0, 0] := frameY_0 hE
  exact ⟨hMpos, hmu_nn, hf0, hf1, hf2, hVne, hN0sq, hP0, hPpos, h0, h2, h6,
    neg_pos.mpr (F.neg 0 6 (by decide)), by rw [hY2]; rfl, by rw [hY0]; rfl⟩

theorem inner_N0_diff (F : S0xFac 9 s0x_S24 x) (i j : Fin 7) :
    ⟪F.N 0, x j - x i⟫ = (Yf x j 2 - Yf x i 2) * F.f 0 (x 6) := by
  have ej := f_expand'' F 0 j
  have ei := f_expand'' F 0 i
  have z0 := F.zero 0 0 (by decide)
  have z1 := F.zero 0 1 (by decide)
  have z2 := F.zero 0 2 (by decide)
  rw [z0, z1, z2] at ej ei
  rw [F.inner_sub]
  linear_combination ej - ei

/-- The tilt vector `v1 = (x2 - x0) - τ N0`. -/
noncomputable def v1t (F : S0xFac 9 s0x_S24 x) (τ : ℝ) : ℝ³ := (x 2 - x 0) + τ • (-F.N 0)

/-- `v2 = V012 x v1`. -/
noncomputable def v2t (F : S0xFac 9 s0x_S24 x) (τ : ℝ) : ℝ³ := Minimality.cross (V012 x) (v1t F τ)

theorem inner_v1t (F : S0xFac 9 s0x_S24 x) (τ : ℝ) (i j : Fin 7) :
    ⟪x j - x i, v1t F τ⟫ = ⟪x j - x i, x 2 - x 0⟫ + τ * ((Yf x j 2 - Yf x i 2) * (-F.f 0 (x 6))) := by
  have h : ⟪x j - x i, F.N 0⟫ = (Yf x j 2 - Yf x i 2) * F.f 0 (x 6) := by
    rw [real_inner_comm]; exact inner_N0_diff F i j
  rw [v1t, inner_add_right, real_inner_smul_right, inner_neg_right, h]
  ring

theorem v1t_N0 (F : S0xFac 9 s0x_S24 x) (B : TCBase F) (τ : ℝ) :
    ⟪F.N 0, v1t F τ⟫ = -(τ * ⟪F.N 0, F.N 0⟫) := by
  rw [v1t, inner_add_right, real_inner_smul_right, inner_neg_right, B.hP0]; ring

theorem v1t_P (F : S0xFac 9 s0x_S24 x) (B : TCBase F) (τ : ℝ) :
    ⟪x 2 - x 0, v1t F τ⟫ = ⟪x 2 - x 0, x 2 - x 0⟫ := by
  have h : ⟪x 2 - x 0, F.N 0⟫ = 0 := by rw [real_inner_comm]; exact B.hP0
  rw [v1t, inner_add_right, real_inner_smul_right, inner_neg_right, h]; ring

theorem kit_det (F : S0xFac 9 s0x_S24 x) (B : TCBase F) {τ : ℝ} (hτ : 0 < τ) :
    Minimality.det3 (V012 x) (v1t F τ) (v2t F τ) ≠ 0 := by
  have hcr : v2t F τ ≠ 0 := by
    intro hz
    have h1 := inner_cross_cross' (V012 x) (v1t F τ) (V012 x) (F.N 0)
    have hVN : ⟪V012 x, F.N 0⟫ = 0 := by rw [real_inner_comm]; exact B.hf0
    have hvN : ⟪v1t F τ, F.N 0⟫ = -(τ * ⟪F.N 0, F.N 0⟫) := by
      rw [real_inner_comm]; exact v1t_N0 F B τ
    rw [← v2t, hz, inner_zero_left, hVN, hvN] at h1
    have := real_inner_self_pos.mpr B.hVne
    nlinarith [mul_pos (mul_pos this hτ) B.hN0sq]
  have : Minimality.det3 (V012 x) (v1t F τ) (v2t F τ) = ⟪v2t F τ, v2t F τ⟫ := rfl
  rw [this]; exact (real_inner_self_pos.mpr hcr).ne'

theorem kit_N0 (F : S0xFac 9 s0x_S24 x) (B : TCBase F) {τ : ℝ} (hτ : 0 < τ) :
    LexPos3 (-⟪F.N 0, V012 x⟫) (-⟪F.N 0, v1t F τ⟫) (-⟪F.N 0, v2t F τ⟫) :=
  Or.inr ⟨by rw [B.hf0]; simp, Or.inl (by rw [v1t_N0 F B τ]; nlinarith [mul_pos hτ B.hN0sq])⟩

theorem zl_lt_of_h (hMpos : 0 < M22_012 x) (v1 v2 : ℝ³) {i j : Fin 7} (h : h012 x i < h012 x j) :
    zl (V012 x) v1 v2 (x i) < zl (V012 x) v1 v2 (x j) := by
  rw [← LPv_iff_lt]; refine Or.inl ?_
  show 0 < ⟪x j - x i, V012 x⟫
  rw [inner_diff_h hMpos.ne']; exact mul_pos hMpos (sub_pos.2 h)

theorem zl_lt_of_tie (hMpos : 0 < M22_012 x) (v1 v2 : ℝ³) {i j : Fin 7} (h : h012 x i = h012 x j)
    (hv : 0 < ⟪x j - x i, v1⟫) : zl (V012 x) v1 v2 (x i) < zl (V012 x) v1 v2 (x j) := by
  rw [← LPv_iff_lt]; refine Or.inr ⟨?_, Or.inl hv⟩
  show ⟪x j - x i, V012 x⟫ = 0
  rw [inner_diff_h hMpos.ne', h]; ring

theorem h_le_of_zl (hMpos : 0 < M22_012 x) (v1 v2 : ℝ³) {i j : Fin 7}
    (h : zl (V012 x) v1 v2 (x i) < zl (V012 x) v1 v2 (x j)) : h012 x i ≤ h012 x j := by
  rw [← LPv_iff_lt] at h
  have h0 : 0 ≤ ⟪x j - x i, V012 x⟫ := by
    rcases h with h | ⟨h, _⟩
    · exact h.le
    · exact h.ge
  rw [inner_diff_h hMpos.ne'] at h0
  have := nonneg_of_mul_nonneg_right h0 hMpos
  linarith

theorem kit_o20 (F : S0xFac 9 s0x_S24 x) (B : TCBase F) (τ : ℝ) :
    zl (V012 x) (v1t F τ) (v2t F τ) (x 0) < zl (V012 x) (v1t F τ) (v2t F τ) (x 2) := by
  rw [← LPv_iff_lt]
  refine Or.inr ⟨?_, Or.inl ?_⟩
  · rw [inner_diff_h B.hMpos.ne', B.hh0, B.hh2]; ring
  · show 0 < ⟪x 2 - x 0, v1t F τ⟫
    rw [v1t_P F B]; exact B.hPpos

theorem kit_o60 (F : S0xFac 9 s0x_S24 x) (B : TCBase F) (v1 v2 : ℝ³) :
    zl (V012 x) v1 v2 (x 6) < zl (V012 x) v1 v2 (x 0) := by
  apply zl_lt_of_h B.hMpos
  rw [B.hh0, B.hh6]; linarith [B.hmu]

/-! ### 3. Cyclic unimodality: pure lemmas -/

def UniC {k : ℕ} {α : Type*} [LinearOrder α] (f : ZMod k → α) : Prop :=
  ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p → f i < f (i - 1) ∨ f i < f (i + 1)

theorem uniC5_of {α : Type*} [LinearOrder α] (f : ZMod 5 → α) (p : ZMod 5)
    (h0 : p ≠ 0 → f 0 < f 4 ∨ f 0 < f 1) (h1 : p ≠ 1 → f 1 < f 0 ∨ f 1 < f 2)
    (h2 : p ≠ 2 → f 2 < f 1 ∨ f 2 < f 3) (h3 : p ≠ 3 → f 3 < f 2 ∨ f 3 < f 4)
    (h4 : p ≠ 4 → f 4 < f 3 ∨ f 4 < f 0) : UniC f := by
  refine ⟨p, fun i hi => ?_⟩
  have t : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  have e0 : (0 : ZMod 5) - 1 = 4 := by decide
  have e1 : (1 : ZMod 5) - 1 = 0 := by decide
  have e2 : (2 : ZMod 5) - 1 = 1 := by decide
  have e3 : (3 : ZMod 5) - 1 = 2 := by decide
  have e4 : (4 : ZMod 5) - 1 = 3 := by decide
  have f0 : (0 : ZMod 5) + 1 = 1 := by decide
  have f1 : (1 : ZMod 5) + 1 = 2 := by decide
  have f2 : (2 : ZMod 5) + 1 = 3 := by decide
  have f3 : (3 : ZMod 5) + 1 = 4 := by decide
  have f4 : (4 : ZMod 5) + 1 = 0 := by decide
  rcases t i with rfl | rfl | rfl | rfl | rfl <;>
    simp only [e0, e1, e2, e3, e4, f0, f1, f2, f3, f4]
  · exact h0 hi.symm
  · exact h1 hi.symm
  · exact h2 hi.symm
  · exact h3 hi.symm
  · exact h4 hi.symm

theorem uniC6_of {α : Type*} [LinearOrder α] (f : ZMod 6 → α) (p : ZMod 6)
    (h0 : p ≠ 0 → f 0 < f 5 ∨ f 0 < f 1) (h1 : p ≠ 1 → f 1 < f 0 ∨ f 1 < f 2)
    (h2 : p ≠ 2 → f 2 < f 1 ∨ f 2 < f 3) (h3 : p ≠ 3 → f 3 < f 2 ∨ f 3 < f 4)
    (h4 : p ≠ 4 → f 4 < f 3 ∨ f 4 < f 5) (h5 : p ≠ 5 → f 5 < f 4 ∨ f 5 < f 0) : UniC f := by
  refine ⟨p, fun i hi => ?_⟩
  have t : ∀ i : ZMod 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  have e0 : (0 : ZMod 6) - 1 = 5 := by decide
  have e1 : (1 : ZMod 6) - 1 = 0 := by decide
  have e2 : (2 : ZMod 6) - 1 = 1 := by decide
  have e3 : (3 : ZMod 6) - 1 = 2 := by decide
  have e4 : (4 : ZMod 6) - 1 = 3 := by decide
  have e5 : (5 : ZMod 6) - 1 = 4 := by decide
  have f0 : (0 : ZMod 6) + 1 = 1 := by decide
  have f1 : (1 : ZMod 6) + 1 = 2 := by decide
  have f2 : (2 : ZMod 6) + 1 = 3 := by decide
  have f3 : (3 : ZMod 6) + 1 = 4 := by decide
  have f4 : (4 : ZMod 6) + 1 = 5 := by decide
  have f5 : (5 : ZMod 6) + 1 = 0 := by decide
  rcases t i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [e0, e1, e2, e3, e4, e5, f0, f1, f2, f3, f4, f5]
  · exact h0 hi.symm
  · exact h1 hi.symm
  · exact h2 hi.symm
  · exact h3 hi.symm
  · exact h4 hi.symm
  · exact h5 hi.symm

macro "cl" : tactic => `(tactic| first
  | (intro hp; exact absurd rfl hp)
  | (intro _; first | assumption | (left; order) | (right; order)))

/-- Rim `0-2-3-4-6` (values `f 0 = z0, f 1 = z2, f 2 = z3, f 3 = z4, f 4 = z6`). -/
theorem uni7_pure {α : Type*} [LinearOrder α] (f : ZMod 5 → α) (h60 : f 4 < f 0) (h02 : f 0 < f 1)
    (hcase : f 1 < f 2 ∨ (f 2 < f 1 ∧ f 3 < f 2)) (hne : f 2 ≠ f 3) : UniC f := by
  rcases hcase with h | ⟨h, h'⟩
  · rcases lt_or_gt_of_ne hne with h' | h'
    · exact uniC5_of f 3 (by cl) (by cl) (by cl) (by cl) (by cl)
    · exact uniC5_of f 2 (by cl) (by cl) (by cl) (by cl) (by cl)
  · exact uniC5_of f 1 (by cl) (by cl) (by cl) (by cl) (by cl)

/-- Rim `0-2-5-3-4-6` (`f 0 = z0, f 1 = z2, f 2 = z5, f 3 = z3, f 4 = z4, f 5 = z6`), type A: `z2 < z5`, `z2 < z3`
and `z3` not a valley. -/
theorem uni6_A {α : Type*} [LinearOrder α] (f : ZMod 6 → α) (h50 : f 5 < f 0) (h01 : f 0 < f 1)
    (h12 : f 1 < f 2) (hv : ¬ (f 3 < f 2 ∧ f 3 < f 4)) (hne23 : f 2 ≠ f 3)
    (hne34 : f 3 ≠ f 4) : UniC f := by
  rcases lt_or_gt_of_ne hne23 with h | h
  · rcases lt_or_gt_of_ne hne34 with h' | h'
    · exact uniC6_of f 4 (by cl) (by cl) (by cl) (by cl) (by cl) (by cl)
    · exact uniC6_of f 3 (by cl) (by cl) (by cl) (by cl) (by cl) (by cl)
  · have h' : f 4 < f 3 := by
      rcases lt_or_gt_of_ne hne34 with h' | h'
      · exact absurd ⟨h, h'⟩ hv
      · exact h'
    exact uniC6_of f 2 (by cl) (by cl) (by cl) (by cl) (by cl) (by cl)

theorem uni6_B {α : Type*} [LinearOrder α] (f : ZMod 6 → α) (h50 : f 5 < f 0) (h01 : f 0 < f 1)
    (h12 : f 1 < f 2) (h43 : f 4 < f 3) (h32 : f 3 < f 2) : UniC f :=
  uniC6_of f 2 (by cl) (by cl) (by cl) (by cl) (by cl) (by cl)

theorem uni6_C {α : Type*} [LinearOrder α] (f : ZMod 6 → α) (h50 : f 5 < f 0) (h01 : f 0 < f 1)
    (h43 : f 4 < f 3) (h32 : f 3 < f 2) (h21 : f 2 < f 1) : UniC f :=
  uniC6_of f 1 (by cl) (by cl) (by cl) (by cl) (by cl) (by cl)

/-! ### 4. Rim bridges -/

theorem uniC_lpv {k : ℕ} [NeZero k] (u v1 v2 : ℝ³) (r : ZMod k → Fin 7)
    (h : UniC (fun i : ZMod k => zl u v1 v2 (x (r i)))) :
    ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p →
      LPv u v1 v2 (x (r (i - 1)) - x (r i)) ∨ LPv u v1 v2 (x (r (i + 1)) - x (r i)) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, fun i hi => ?_⟩
  rcases hp i hi with h' | h'
  · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h')
  · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h')

theorem v012_rim7 (F : S0xFac 9 s0x_S24 x) (u v1 v2 : ℝ³) (hu : u ≠ 0)
    (hN0 : LexPos3 (-⟪F.N 0, u⟫) (-⟪F.N 0, v1⟫) (-⟪F.N 0, v2⟫))
    (hN7 : LexPos3 (-⟪F.N 7, u⟫) (-⟪F.N 7, v1⟫) (-⟪F.N 7, v2⟫))
    (hN8 : LexPos3 (-⟪F.N 8, u⟫) (-⟪F.N 8, v1⟫) (-⟪F.N 8, v2⟫))
    (hN1 : LexPos3 (-⟪F.N 1, u⟫) (-⟪F.N 1, v1⟫) (-⟪F.N 1, v2⟫))
    (hN2 : LexPos3 ⟪F.N 2, u⟫ ⟪F.N 2, v1⟫ ⟪F.N 2, v2⟫)
    (hN6 : LexPos3 ⟪F.N 6, u⟫ ⟪F.N 6, v1⟫ ⟪F.N 6, v2⟫)
    (hN3 : LexPos3 ⟪F.N 3, u⟫ ⟪F.N 3, v1⟫ ⟪F.N 3, v2⟫)
    (hN4 : LexPos3 ⟪F.N 4, u⟫ ⟪F.N 4, v1⟫ ⟪F.N 4, v2⟫)
    (huni : UniC (fun i : ZMod 5 => zl u v1 v2 (x ((![0, 2, 3, 4, 6] : ZMod 5 → Fin 7) i)))) :
    IsRupert (univ.image x) := by
  refine rimAny F u v1 v2 hu (by decide : 3 ≤ 5) ![0, 2, 3, 4, 6]
    (by decide : Function.Injective (![0, 2, 3, 4, 6] : ZMod 5 → Fin 7)) ![0, 7, 8, 8, 1]
    ![2, 6, 3, 4, 4] ?_ ?_ (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ (uniC_lpv u v1 v2 _ huni)
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i
    fin_cases i
    · exact edge02_02 F
    · show orientSign x * Minimality.det3 (x 3 - x 2) (F.N 7) (F.N 6) < 0
      rw [det3_perm23]; linarith [edge23_67 F]
    · show orientSign x * Minimality.det3 (x 4 - x 3) (F.N 8) (F.N 3) < 0
      rw [det3_perm23]; linarith [edge34_38 F]
    · show orientSign x * Minimality.det3 (x 6 - x 4) (F.N 8) (F.N 4) < 0
      rw [det3_perm23]; linarith [edge46_48 F]
    · show orientSign x * Minimality.det3 (x 0 - x 6) (F.N 1) (F.N 4) < 0
      rw [show x 0 - x 6 = -(x 6 - x 0) by abel, det3_neg_left]; linarith [edge06_14 F]
  · intro i; fin_cases i
    · exact hN0
    · exact hN7
    · exact hN8
    · exact hN8
    · exact hN1
  · intro i; fin_cases i
    · exact hN2
    · exact hN6
    · exact hN3
    · exact hN4
    · exact hN4

theorem v012_rim6 (F : S0xFac 9 s0x_S24 x) (u v1 v2 : ℝ³) (hu : u ≠ 0)
    (hN0 : LexPos3 (-⟪F.N 0, u⟫) (-⟪F.N 0, v1⟫) (-⟪F.N 0, v2⟫))
    (hN6 : LexPos3 (-⟪F.N 6, u⟫) (-⟪F.N 6, v1⟫) (-⟪F.N 6, v2⟫))
    (hN8 : LexPos3 (-⟪F.N 8, u⟫) (-⟪F.N 8, v1⟫) (-⟪F.N 8, v2⟫))
    (hN1 : LexPos3 (-⟪F.N 1, u⟫) (-⟪F.N 1, v1⟫) (-⟪F.N 1, v2⟫))
    (hN2 : LexPos3 ⟪F.N 2, u⟫ ⟪F.N 2, v1⟫ ⟪F.N 2, v2⟫)
    (hN3 : LexPos3 ⟪F.N 3, u⟫ ⟪F.N 3, v1⟫ ⟪F.N 3, v2⟫)
    (hN4 : LexPos3 ⟪F.N 4, u⟫ ⟪F.N 4, v1⟫ ⟪F.N 4, v2⟫)
    (huni : UniC (fun i : ZMod 6 => zl u v1 v2 (x ((![0, 2, 5, 3, 4, 6] : ZMod 6 → Fin 7) i)))) :
    IsRupert (univ.image x) := by
  refine rimAny F u v1 v2 hu (by decide : 3 ≤ 6) ![0, 2, 5, 3, 4, 6]
    (by decide : Function.Injective (![0, 2, 5, 3, 4, 6] : ZMod 6 → Fin 7)) ![0, 6, 6, 8, 8, 1]
    ![2, 2, 3, 3, 4, 4] ?_ ?_ (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ (uniC_lpv u v1 v2 _ huni)
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i
    fin_cases i
    · exact edge02_02 F
    · show orientSign x * Minimality.det3 (x 5 - x 2) (F.N 6) (F.N 2) < 0
      rw [det3_perm23]; linarith [edge25_26 F]
    · show orientSign x * Minimality.det3 (x 3 - x 5) (F.N 6) (F.N 3) < 0
      rw [show x 3 - x 5 = -(x 5 - x 3) by abel, det3_neg_left, det3_perm23]
      linarith [edge35_36 F]
    · show orientSign x * Minimality.det3 (x 4 - x 3) (F.N 8) (F.N 3) < 0
      rw [det3_perm23]; linarith [edge34_38 F]
    · show orientSign x * Minimality.det3 (x 6 - x 4) (F.N 8) (F.N 4) < 0
      rw [det3_perm23]; linarith [edge46_48 F]
    · show orientSign x * Minimality.det3 (x 0 - x 6) (F.N 1) (F.N 4) < 0
      rw [show x 0 - x 6 = -(x 6 - x 0) by abel, det3_neg_left]; linarith [edge06_14 F]
  · intro i; fin_cases i
    · exact hN0
    · exact hN6
    · exact hN6
    · exact hN8
    · exact hN8
    · exact hN1
  · intro i; fin_cases i
    · exact hN2
    · exact hN2
    · exact hN3
    · exact hN3
    · exact hN4
    · exact hN4

/-! ### 5a. `a341_g1_c_gt_one` with weak `N8.V ≤ 0` -/

/-- `[A341 G1]` with `⟪N8, V012⟫ ≤ 0` (the proof of `a341_g1_c_gt_one` goes through with the weak hypothesis). -/
theorem a341_g1_c_gt_one_w {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbq : Yf x 4 1 ≤ Yf x 3 1) (hO : OB1 x)
    (hf4 : 0 < ⟪F.N 4, V012 x⟫) (hf8 : ⟪F.N 8, V012 x⟫ ≤ 0)
    (hh32 : h012 x 3 < 1) (hh34 : h012 x 3 < h012 x 4) :
    1 < Yf x 4 2 := by
  by_contra hc_le
  push Not at hc_le
  obtain ⟨_hA, hB, hM22, hmu⟩ := v012_pos_of_ob1 F hO
  have hMpos : 0 < M22_012 x := by rw [M22_012_eq]; exact hM22
  have hMne : M22_012 x ≠ 0 := hMpos.ne'
  have hmu_nn : 0 ≤ mu012 x := by rw [mu012_eq]; exact hmu
  have hb_pos : 0 < Yf x 4 1 := ViewA.b4_pos F
  have hr_pos : 0 < Yf x 3 2 := by
    have hE := frameE_det_ne_of_fac F
    have hob := frameY_eq_obl hE 3
    rw [show Yf x 3 2 = oblX6 x 3 by simp [Yf, hob]]
    exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 3) (by decide)
  -- Step 1: `b * (1 - r) > q * (1 - c)` from `hf4`, `hf8`, `c <= 1`, and `F.f 4 (x 3) < 0`
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have hAB_pos : 0 < (Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1) := by
    rw [n4_v012_eq' F] at hf4
    exact pos_of_mul_pos_right hf4 hk4.le
  have hV_decomp : V012 x = (Gm x 0 0 - Gm x 0 1) • ViewA.uViewA x +
      ((Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1)) • (x 0 - x 1) := by
    rw [V012_eq, ViewA.uViewA]
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h80 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have h83 : F.f 8 (x 3) = 0 := F.zero 8 3 (by decide)
  have h84 : F.f 8 (x 4) = 0 := F.zero 8 4 (by decide)
  have h86 : F.f 8 (x 6) = 0 := F.zero 8 6 (by decide)
  have he83 := f_expand'' F 8 3
  have he84 := f_expand'' F 8 4
  rw [h83, h86] at he83
  rw [h84, h86] at he84
  have hN8_uA : Yf x 4 1 * ⟪F.N 8, ViewA.uViewA x⟫ = (Yf x 4 2 - 1) * F.f 8 (x 0) := by
    rw [ViewA.uA_inner F 8]
    have ho4 : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := ViewA.omega4_mul_b F
    linear_combination (F.f 8 (x 0) - F.f 8 (x 1)) * ho4 - he84
  have hu0_neg : F.f 8 (x 0) - F.f 8 (x 1) ≤ 0 := by
    have hmul : Yf x 4 1 * ⟪F.N 8, V012 x⟫ =
        (Gm x 0 0 - Gm x 0 1) * ((Yf x 4 2 - 1) * F.f 8 (x 0)) +
        ((Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1)) *
          (Yf x 4 1 * (F.f 8 (x 0) - F.f 8 (x 1))) := by
      rw [hV_decomp, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub 8 0 1]
      linear_combination (Gm x 0 0 - Gm x 0 1) * hN8_uA
    have hneg : Yf x 4 1 * ⟪F.N 8, V012 x⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb_pos.le hf8
    have hnn : 0 ≤ (Gm x 0 0 - Gm x 0 1) * ((Yf x 4 2 - 1) * F.f 8 (x 0)) :=
      mul_nonneg hB.le (mul_nonneg_of_nonpos_of_nonpos (by linarith) h80.le)
    have hterm : ((Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1)) *
        (Yf x 4 1 * (F.f 8 (x 0) - F.f 8 (x 1))) ≤ 0 := by linarith
    have hprod : Yf x 4 1 * (F.f 8 (x 0) - F.f 8 (x 1)) ≤ 0 := by
      by_contra hh; push Not at hh; nlinarith [mul_pos hAB_pos hh]
    by_contra hh; push Not at hh; nlinarith [mul_pos hb_pos hh]
  have h43_neg : Yf x 4 1 * Yf x 3 0 - Yf x 4 0 * Yf x 3 1 <
      Yf x 3 1 * (Yf x 4 2 - 1) - Yf x 4 1 * (Yf x 3 2 - 1) := by
    have h43 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
    have he43 := f_expand'' F 4 3
    have h40 : F.f 4 (x 0) = 0 := F.zero 4 0 (by decide)
    have h46 : F.f 4 (x 6) = 0 := F.zero 4 6 (by decide)
    rw [h40, h46] at he43
    have h42 : F.f 4 (x 2) - F.f 4 (x 1) = -omega4 x * (-F.f 4 (x 1)) := by
      have he44 := f_expand'' F 4 4
      rw [F.zero 4 4 (by decide), h40, h46] at he44
      have ho4 : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := ViewA.omega4_mul_b F
      apply mul_left_cancel₀ hb_pos.ne'
      linear_combination -he44 + (-F.f 4 (x 1)) * ho4
    rw [h42] at he43
    have ho4 : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := ViewA.omega4_mul_b F
    have hmul : Yf x 4 1 * F.f 4 (x 3) =
        (-F.f 4 (x 1)) * (Yf x 4 1 * (Yf x 3 0 + Yf x 3 2 - 1) -
          Yf x 3 1 * (Yf x 4 0 + Yf x 4 2 - 1)) := by
      linear_combination Yf x 4 1 * he43 - Yf x 3 1 * (-F.f 4 (x 1)) * ho4
    have hneg : Yf x 4 1 * (Yf x 3 0 + Yf x 3 2 - 1) - Yf x 3 1 * (Yf x 4 0 + Yf x 4 2 - 1) < 0 := by
      have hprod : (-F.f 4 (x 1)) * (Yf x 4 1 * (Yf x 3 0 + Yf x 3 2 - 1) -
          Yf x 3 1 * (Yf x 4 0 + Yf x 4 2 - 1)) < 0 := by
        rw [← hmul]; exact mul_neg_of_pos_of_neg hb_pos h43
      exact (mul_neg_iff.mp hprod).resolve_right (fun ⟨h, _⟩ => by linarith) |>.2
    linarith
  have hrel : (Yf x 4 1 * Yf x 3 0 - Yf x 4 0 * Yf x 3 1) * (F.f 8 (x 0) - F.f 8 (x 1)) =
      (Yf x 3 1 * (Yf x 4 2 - 1) - Yf x 4 1 * (Yf x 3 2 - 1)) * (-F.f 8 (x 1)) := by
    linear_combination -Yf x 4 1 * he83 + Yf x 3 1 * he84
  have hk8 : 0 < -F.f 8 (x 1) := neg_pos.mpr (F.neg 8 1 (by decide))
  have hstep1 : 0 ≤ Yf x 3 1 * (Yf x 4 2 - 1) - Yf x 4 1 * (Yf x 3 2 - 1) := by
    by_contra hle
    push Not at hle
    have h1 : (Yf x 3 1 * (Yf x 4 2 - 1) - Yf x 4 1 * (Yf x 3 2 - 1)) * (-F.f 8 (x 1)) < 0 :=
      mul_neg_of_neg_of_pos hle hk8
    rw [← hrel] at h1
    have h2 : Yf x 4 1 * Yf x 3 0 - Yf x 4 0 * Yf x 3 1 < 0 := by linarith
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h2.le hu0_neg]
  -- Step 2: `c - r > 0`
  have hcr : 0 ≤ Yf x 4 2 - Yf x 3 2 := by
    have h1 : Yf x 4 1 * (1 - Yf x 3 2) ≥ Yf x 3 1 * (1 - Yf x 4 2) := by linarith
    have h2 : Yf x 3 1 * (1 - Yf x 4 2) ≥ Yf x 4 1 * (1 - Yf x 4 2) :=
      mul_le_mul_of_nonneg_right hbq (by linarith)
    have hbc : 0 ≤ Yf x 4 1 * (Yf x 4 2 - Yf x 3 2) := by linarith
    exact nonneg_of_mul_nonneg_right hbc hb_pos
  -- Step 3: eliminate `mu012 x >= 0` between `h3 < 1` and `h3 < h4`
  have hh3 := h012_eq F hMne 3
  have hh4 := h012_eq F hMne 4
  have hp1 : Yf x 3 0 + Yf x 3 1 - 1 < mu012 x * Yf x 3 2 := by rw [hh3] at hh32; linarith
  have hp2 : mu012 x * (Yf x 4 2 - Yf x 3 2) < (Yf x 4 0 + Yf x 4 1) - (Yf x 3 0 + Yf x 3 1) := by
    rw [hh3, hh4] at hh34; linarith
  have hstep3 : Yf x 4 2 * (Yf x 3 0 + Yf x 3 1 - 1) < Yf x 3 2 * (Yf x 4 0 + Yf x 4 1 - 1) := by
    have m1 : (Yf x 4 2 - Yf x 3 2) * (Yf x 3 0 + Yf x 3 1 - 1) ≤
        (Yf x 4 2 - Yf x 3 2) * (mu012 x * Yf x 3 2) :=
      mul_le_mul_of_nonneg_left hp1.le hcr
    have m2 : Yf x 3 2 * (mu012 x * (Yf x 4 2 - Yf x 3 2)) <
        Yf x 3 2 * ((Yf x 4 0 + Yf x 4 1) - (Yf x 3 0 + Yf x 3 1)) :=
      mul_lt_mul_of_pos_left hp2 hr_pos
    linarith
  -- Step 4 & 5: contradict `a341_id_h34`
  have h34_pos := (a341_id_h34 F ht hx3).2
  linarith

/-! ### 5. Chamber relations -/

theorem h_rel (F : S0xFac 9 s0x_S24 x) (B : TCBase F) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    h012 x 3 - 1 = s * (h012 x 4 - 1) + t * (h012 x 5 - 1) := by
  have hMne := B.hMpos.ne'
  have hh : ⟪x 3 - x 0, V012 x⟫ = ⟪s • (x 4 - x 0) + t • (x 5 - x 0), V012 x⟫ := by rw [hx3]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_diff_h hMne 0 3,
    inner_diff_h hMne 0 4, inner_diff_h hMne 0 5, B.hh0] at hh
  apply mul_left_cancel₀ hMne
  linear_combination hh

theorem h34_pos (F : S0xFac 9 s0x_S24 x) (B : TCBase F) {s t : ℝ} (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < Yf x 4 2 * (h012 x 3 - 1) - Yf x 3 2 * (h012 x 4 - 1) := by
  have h := (a341_id_h34 F ht hx3).2
  rw [h012_eq F B.hMpos.ne' 3, h012_eq F B.hMpos.ne' 4]
  nlinarith [h]

theorem n_ne_zero (F : S0xFac 9 s0x_S24 x) (k : Fin 9) (a b : Fin 7) (h : F.f k (x a) ≠ F.f k (x b)) :
    F.N k ≠ 0 := by
  intro h0
  apply h
  have := F.inner_sub k a b
  rw [h0, inner_zero_left] at this
  linarith

theorem n6_ne (F : S0xFac 9 s0x_S24 x) : F.N 6 ≠ 0 :=
  n_ne_zero F 6 1 2 (by rw [F.zero 6 2 (by decide)]; exact (F.neg 6 1 (by decide)).ne)

theorem n8_ne (F : S0xFac 9 s0x_S24 x) : F.N 8 ≠ 0 :=
  n_ne_zero F 8 0 3 (by rw [F.zero 8 3 (by decide)]; exact (F.neg 8 0 (by decide)).ne)

theorem fr_of_chamber {s t : ℝ} (hch : Chamber24 x s t) : Yf x 5 2 ≤ Yf x 3 2 := by
  have := hch.noCell.1.2.2.2.2.1
  have hq := hch.cham.qc
  simp only [Minimality.NoCell24.cfgY, Minimality.NoCell24.Cfg.r] at this
  simp only [Yf]; linarith

/-! ### 6. The two rims at `N8` lex-positive / lex-negative -/

/-- **Case 1, general `τ`.** `N8` lex-positive at `(V012, v1t τ, v2t τ)` gives `IsRupert`. -/
theorem case1_gen (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hb : G13b1 x F) {τ : ℝ} (hτ : 0 < τ)
    (h8 : LexPos3 ⟪F.N 8, V012 x⟫ ⟪F.N 8, v1t F τ⟫ ⟪F.N 8, v2t F τ⟫) : IsRupert (univ.image x) := by
  have hch := chamber24_of_hole hCR
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hMne := B.hMpos.ne'
  have hfr := fr_of_chamber hch
  have hN3 := l1_n3_pos F hO hb.1.le
  obtain ⟨h0, h2, h6⟩ := h012_026 F hMne
  have hL2 := l2_strict F hMne hch hfr
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hd := kit_det F B hτ
  have hzinj : ∀ i j : Fin 7, zl (V012 x) (v1t F τ) (v2t F τ) (x i) = zl (V012 x) (v1t F τ) (v2t F τ) (x j) → i = j :=
    fun i j h => hinj (zl_inj' hd h)
  have fN0 := kit_N0 F B hτ
  have fN7 : LexPos3 (-⟪F.N 7, V012 x⟫) (-⟪F.N 7, v1t F τ⟫) (-⟪F.N 7, v2t F τ⟫) := Or.inl (by linarith [hb.2])
  have fN1 : LexPos3 (-⟪F.N 1, V012 x⟫) (-⟪F.N 1, v1t F τ⟫) (-⟪F.N 1, v2t F τ⟫) := Or.inl (by linarith [B.hf1])
  have fN2 : LexPos3 ⟪F.N 2, V012 x⟫ ⟪F.N 2, v1t F τ⟫ ⟪F.N 2, v2t F τ⟫ := Or.inl B.hf2
  have fN3 : LexPos3 ⟪F.N 3, V012 x⟫ ⟪F.N 3, v1t F τ⟫ ⟪F.N 3, v2t F τ⟫ := Or.inl hN3
  have fN4 : LexPos3 ⟪F.N 4, V012 x⟫ ⟪F.N 4, v1t F τ⟫ ⟪F.N 4, v2t F τ⟫ := Or.inl hb.1
  have o20 := kit_o20 F B τ
  have o06 := kit_o60 F B (v1t F τ) (v2t F τ)
  rcases LPv_trich (V012 x) (v1t F τ) (v2t F τ) (F.N 6) with h | h | h
  · refine v012_rim4 F _ _ _ B.hVne fN0 fN7 fN1 fN2 h h8 fN4 ?_
    obtain ⟨p, hp⟩ := uni4_pure
      (fun i : ZMod 4 => zl (V012 x) (v1t F τ) (v2t F τ) (x ((![0, 2, 3, 6] : ZMod 4 → Fin 7) i)))
      o06 o20 (fun e => absurd (hzinj _ _ e) (by decide))
    refine ⟨p, fun i hi => ?_⟩
    rcases hp i hi with h' | h'
    · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h')
    · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h')
  · have hN6 : LexPos3 (-⟪F.N 6, V012 x⟫) (-⟪F.N 6, v1t F τ⟫) (-⟪F.N 6, v2t F τ⟫) := by
      have h' := h
      unfold LPv at h'
      simpa only [inner_neg_left] using h'
    refine v012_rim5 F _ _ _ B.hVne fN0 hN6 fN7 fN1 fN2 fN3 h8 fN4 ?_
    have hLz : zl (V012 x) (v1t F τ) (v2t F τ) (x 2) < zl (V012 x) (v1t F τ) (v2t F τ) (x 5) ∨
        zl (V012 x) (v1t F τ) (v2t F τ) (x 3) < zl (V012 x) (v1t F τ) (v2t F τ) (x 5) := by
      rcases hL2 with h' | h'
      · exact Or.inl (zl_lt_of_h B.hMpos _ _ h')
      · exact Or.inr (zl_lt_of_h B.hMpos _ _ h')
    obtain ⟨p, hp⟩ := uni5_pure
      (fun i : ZMod 5 => zl (V012 x) (v1t F τ) (v2t F τ) (x ((![0, 2, 5, 3, 6] : ZMod 5 → Fin 7) i)))
      o06 o20 (fun e => absurd (hzinj _ _ e) (by decide)) (fun e => absurd (hzinj _ _ e) (by decide))
      hLz
    refine ⟨p, fun i hi => ?_⟩
    rcases hp i hi with h' | h'
    · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h')
    · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h')
  · exact absurd (zv_zero hd h.1 h.2.1 h.2.2) (n6_ne F)

/-- **Step B bridge.** With `N8` lex-negative, unimodality of the two rims `0-2-3-4-6` / `0-2-5-3-4-6`
gives `IsRupert`. -/
theorem stepB_rupert (F : S0xFac 9 s0x_S24 x) (B : TCBase F) (hb : G13b1 x F)
    (hN3 : 0 < ⟪F.N 3, V012 x⟫) {τ : ℝ} (hτ : 0 < τ)
    (hN8 : LexPos3 (-⟪F.N 8, V012 x⟫) (-⟪F.N 8, v1t F τ⟫) (-⟪F.N 8, v2t F τ⟫))
    (hu7 : UniC (fun i : ZMod 5 => zl (V012 x) (v1t F τ) (v2t F τ)
      (x ((![0, 2, 3, 4, 6] : ZMod 5 → Fin 7) i))))
    (hu6 : UniC (fun i : ZMod 6 => zl (V012 x) (v1t F τ) (v2t F τ)
      (x ((![0, 2, 5, 3, 4, 6] : ZMod 6 → Fin 7) i)))) : IsRupert (univ.image x) := by
  have hd := kit_det F B hτ
  have fN0 := kit_N0 F B hτ
  have fN7 : LexPos3 (-⟪F.N 7, V012 x⟫) (-⟪F.N 7, v1t F τ⟫) (-⟪F.N 7, v2t F τ⟫) := Or.inl (by linarith [hb.2])
  have fN1 : LexPos3 (-⟪F.N 1, V012 x⟫) (-⟪F.N 1, v1t F τ⟫) (-⟪F.N 1, v2t F τ⟫) := Or.inl (by linarith [B.hf1])
  have fN2 : LexPos3 ⟪F.N 2, V012 x⟫ ⟪F.N 2, v1t F τ⟫ ⟪F.N 2, v2t F τ⟫ := Or.inl B.hf2
  have fN3 : LexPos3 ⟪F.N 3, V012 x⟫ ⟪F.N 3, v1t F τ⟫ ⟪F.N 3, v2t F τ⟫ := Or.inl hN3
  have fN4 : LexPos3 ⟪F.N 4, V012 x⟫ ⟪F.N 4, v1t F τ⟫ ⟪F.N 4, v2t F τ⟫ := Or.inl hb.1
  rcases LPv_trich (V012 x) (v1t F τ) (v2t F τ) (F.N 6) with h | h | h
  · exact v012_rim7 F _ _ _ B.hVne fN0 fN7 hN8 fN1 fN2 h fN3 fN4 hu7
  · have hN6 : LexPos3 (-⟪F.N 6, V012 x⟫) (-⟪F.N 6, v1t F τ⟫) (-⟪F.N 6, v2t F τ⟫) := by
      have h' := h
      unfold LPv at h'
      simpa only [inner_neg_left] using h'
    exact v012_rim6 F _ _ _ B.hVne fN0 hN6 hN8 fN1 fN2 fN3 fN4 hu6
  · exact absurd (zv_zero hd h.1 h.2.1 h.2.2) (n6_ne F)

/-- **Step B (A369).** With `N8` lex-negative at `(V012, v1t τ, v2t τ)` and the level-1 conditions
`hc1, hc2, hc3`, either `IsRupert` or `h3 < 1 ∧ h3 < h4`. -/
theorem stepB_claims (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hb : G13b1 x F) {τ : ℝ} (hτ : 0 < τ)
    (hN8 : LexPos3 (-⟪F.N 8, V012 x⟫) (-⟪F.N 8, v1t F τ⟫) (-⟪F.N 8, v2t F τ⟫))
    (hc1 : 0 < ⟪x 3 - x 2, v1t F τ⟫) (hc2 : 0 < ⟪x 5 - x 2, v1t F τ⟫)
    (hc3 : Yf x 4 2 < Yf x 3 2 → 0 < ⟪x 3 - x 4, v1t F τ⟫) :
    IsRupert (univ.image x) ∨ (h012 x 3 < 1 ∧ h012 x 3 < h012 x 4) := by
  have hch := chamber24_of_hole hCR
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hMne := B.hMpos.ne'
  have hfr := fr_of_chamber hch
  have hN3 := l1_n3_pos F hO hb.1.le
  have hL2 := l2_strict F hMne hch hfr
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hd := kit_det F B hτ
  set zz : Fin 7 → Lex (ℝ × Lex (ℝ × ℝ)) := fun i => zl (V012 x) (v1t F τ) (v2t F τ) (x i) with hzz
  have hzinj : ∀ i j : Fin 7, zz i = zz j → i = j := fun i j h => hinj (zl_inj' hd h)
  have o60 : zz 6 < zz 0 := kit_o60 F B _ _
  have o02 : zz 0 < zz 2 := kit_o20 F B τ
  have hrel := h_rel F B hx3
  have hid := h34_pos F B ht hx3
  have hr : 0 < Yf x 3 2 := x6_pos' F 3 (by simp)
  have hZ : ∀ {i j : Fin 7}, h012 x i < h012 x j → zz i < zz j :=
    fun h => zl_lt_of_h B.hMpos _ _ h
  have hT : ∀ {i j : Fin 7}, h012 x i = h012 x j → 0 < ⟪x j - x i, v1t F τ⟫ → zz i < zz j :=
    fun h hv => zl_lt_of_tie B.hMpos _ _ h hv
  have hH : ∀ {i j : Fin 7}, zz i < zz j → h012 x i ≤ h012 x j :=
    fun h => h_le_of_zl B.hMpos _ _ h
  by_cases hA : h012 x 3 < 1
  · by_cases hB : h012 x 3 < h012 x 4
    · exact Or.inr ⟨hA, hB⟩
    · left
      push Not at hB
      have o43 : zz 4 < zz 3 := by
        rcases hB.lt_or_eq with h | h
        · exact hZ h
        · have hcr : Yf x 4 2 < Yf x 3 2 := by
            by_contra hh; push Not at hh
            rw [h] at hid
            nlinarith [mul_nonneg (sub_nonneg.2 hh) (sub_nonneg.2 hA.le)]
          exact hT h (hc3 hcr)
      have o30 : zz 3 < zz 0 := hZ (by rw [B.hh0]; exact hA)
      have o32 : zz 3 < zz 2 := lt_trans o30 o02
      have hu7 : UniC (fun i : ZMod 5 => zz ((![0, 2, 3, 4, 6] : ZMod 5 → Fin 7) i)) :=
        uni7_pure _ o60 o02 (Or.inr ⟨o32, o43⟩) o43.ne'
      have hu6 : UniC (fun i : ZMod 6 => zz ((![0, 2, 5, 3, 4, 6] : ZMod 6 → Fin 7) i)) := by
        rcases lt_trichotomy (h012 x 5) 1 with h5 | h5 | h5
        · have h35 : zz 3 < zz 5 := by
            rcases hL2 with h | h
            · rw [B.hh2] at h; linarith
            · exact hZ h
          have h50 : zz 5 < zz 0 := hZ (by rw [B.hh0]; exact h5)
          exact uni6_C _ o60 o02 o43 h35 (lt_trans h50 o02)
        · have o25 : zz 2 < zz 5 := hT (by rw [B.hh2, h5]) hc2
          exact uni6_B _ o60 o02 o25 o43 (lt_trans o32 o25)
        · have o25 : zz 2 < zz 5 := hZ (by rw [B.hh2]; exact h5)
          exact uni6_B _ o60 o02 o25 o43 (lt_trans o32 o25)
      exact stepB_rupert F B hb hN3 hτ hN8 hu7 hu6
  · left
    push Not at hA
    have h5gt : 1 < h012 x 5 := by
      rcases hL2 with h | h
      · rw [B.hh2] at h; exact h
      · linarith
    have o25 : zz 2 < zz 5 := hZ (by rw [B.hh2]; exact h5gt)
    rcases hA.lt_or_eq with h3 | h3
    · have o23 : zz 2 < zz 3 := hZ (by rw [B.hh2]; exact h3)
      have hu7 : UniC (fun i : ZMod 5 => zz ((![0, 2, 3, 4, 6] : ZMod 5 → Fin 7) i)) :=
        uni7_pure _ o60 o02 (Or.inl o23) (fun e => absurd (hzinj _ _ e) (by decide))
      have hu6 : UniC (fun i : ZMod 6 => zz ((![0, 2, 5, 3, 4, 6] : ZMod 6 → Fin 7) i)) := by
        refine uni6_A _ o60 o02 o25 ?_ (fun e => absurd (hzinj _ _ e) (by decide))
          (fun e => absurd (hzinj _ _ e) (by decide))
        rintro ⟨h35, h34⟩
        have a1 : h012 x 3 ≤ h012 x 5 := hH h35
        have a2 : h012 x 3 ≤ h012 x 4 := hH h34
        nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_right a2 1) hs.le,
          mul_le_mul_of_nonneg_left (sub_le_sub_right a1 1) ht.le,
          mul_pos (show 0 < s + t - 1 by linarith [hch.hst]) (sub_pos.2 h3)]
      exact stepB_rupert F B hb hN3 hτ hN8 hu7 hu6
    · have h4lt : h012 x 4 < 1 := by
        rw [← h3] at hid
        by_contra hh; push Not at hh
        nlinarith [mul_nonneg hr.le (sub_nonneg.2 hh)]
      have o23 : zz 2 < zz 3 := hT (by rw [B.hh2, ← h3]) hc1
      have o43 : zz 4 < zz 3 := hZ (by rw [← h3]; exact h4lt)
      have o35 : zz 3 < zz 5 := hZ (by rw [← h3]; exact h5gt)
      have hu7 : UniC (fun i : ZMod 5 => zz ((![0, 2, 3, 4, 6] : ZMod 5 → Fin 7) i)) :=
        uni7_pure _ o60 o02 (Or.inl o23) o43.ne'
      have hu6 : UniC (fun i : ZMod 6 => zz ((![0, 2, 5, 3, 4, 6] : ZMod 6 → Fin 7) i)) :=
        uni6_B _ o60 o02 o25 o43 o35
      exact stepB_rupert F B hb hN3 hτ hN8 hu7 hu6



/-! ### 7. `G13TieC` -/

theorem n8_v1t (F : S0xFac 9 s0x_S24 x) (τ : ℝ) :
    ⟪F.N 8, v1t F τ⟫ = ⟪F.N 8, x 2 - x 0⟫ + τ * ⟪F.N 8, -F.N 0⟫ := by
  rw [v1t, inner_add_right, real_inner_smul_right]

/-- **`G13TieC`, core form.**  Needs only `CoreRestDomain`, `¬ IsRupert` and `b1`
(no `LC012Tie`, no `LC012Fail`). -/
theorem g13TieC_core (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hb : G13b1 x F) : 1 < Yf x 4 2 := by
  have hch := chamber24_of_hole hCR
  have hCR' := hCR
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hMne := B.hMpos.ne'
  have hbq : Yf x 4 1 ≤ Yf x 3 1 := by
    have := hch.noCell.1.2.2.2.1
    have hq := hch.cham.qb
    simp only [Minimality.NoCell24.cfgY, Minimality.NoCell24.Cfg.q] at this
    simp only [Yf]; linarith
  have hN8le : ⟪F.N 8, V012 x⟫ ≤ 0 := by
    by_contra h; push Not at h
    exact hR (case1_gen F hCR' hb one_pos (Or.inl h))
  have hr : 0 < Yf x 3 2 := x6_pos' F 3 (by simp)
  have hf5 : 0 < Yf x 5 2 := x6_pos' F 5 (by simp)
  have ev1 : ∀ᶠ τ : ℝ in Filter.atTop, 0 < ⟪x 3 - x 2, v1t F τ⟫ := by
    have := aff_pos (a := ⟪x 3 - x 2, x 2 - x 0⟫) (b := (Yf x 3 2 - Yf x 2 2) * (-F.f 0 (x 6)))
      (Or.inl (mul_pos (by rw [B.hY22]; linarith) B.hK0))
    filter_upwards [this] with τ hτ
    rw [inner_v1t F τ 2 3]; exact hτ
  have ev2 : ∀ᶠ τ : ℝ in Filter.atTop, 0 < ⟪x 5 - x 2, v1t F τ⟫ := by
    have := aff_pos (a := ⟪x 5 - x 2, x 2 - x 0⟫) (b := (Yf x 5 2 - Yf x 2 2) * (-F.f 0 (x 6)))
      (Or.inl (mul_pos (by rw [B.hY22]; linarith) B.hK0))
    filter_upwards [this] with τ hτ
    rw [inner_v1t F τ 2 5]; exact hτ
  have ev3 : ∀ᶠ τ : ℝ in Filter.atTop, Yf x 4 2 < Yf x 3 2 → 0 < ⟪x 3 - x 4, v1t F τ⟫ := by
    by_cases hcr : Yf x 4 2 < Yf x 3 2
    · have := aff_pos (a := ⟪x 3 - x 4, x 2 - x 0⟫) (b := (Yf x 3 2 - Yf x 4 2) * (-F.f 0 (x 6)))
        (Or.inl (mul_pos (by linarith) B.hK0))
      filter_upwards [this] with τ hτ _
      rw [inner_v1t F τ 4 3]; exact hτ
    · exact Filter.Eventually.of_forall (fun τ h => absurd h hcr)
  have key : ∀ τ : ℝ, 0 < τ →
      LexPos3 (-⟪F.N 8, V012 x⟫) (-⟪F.N 8, v1t F τ⟫) (-⟪F.N 8, v2t F τ⟫) →
      0 < ⟪x 3 - x 2, v1t F τ⟫ → 0 < ⟪x 5 - x 2, v1t F τ⟫ →
      (Yf x 4 2 < Yf x 3 2 → 0 < ⟪x 3 - x 4, v1t F τ⟫) → 1 < Yf x 4 2 := by
    intro τ hτ hN8 h1 h2 h3
    rcases stepB_claims F hCR' hb hτ hN8 h1 h2 h3 with h | ⟨hh32, hh34⟩
    · exact absurd h hR
    · exact a341_g1_c_gt_one_w F ht hx3 hbq hO hb.1 hN8le hh32 hh34
  rcases hN8le.lt_or_eq with h | h
  · obtain ⟨τ, ⟨h1, h2, h3⟩, hτ⟩ :=
      ((ev1.and (ev2.and ev3)).and (Filter.eventually_gt_atTop 0)).exists
    exact key τ hτ (Or.inl (neg_pos.2 h)) h1 h2 h3
  · -- `N8.V012 = 0`: decided at level 1
    by_cases hp : 0 < ⟪F.N 8, -F.N 0⟫ ∨ (⟪F.N 8, -F.N 0⟫ = 0 ∧ 0 < ⟪F.N 8, x 2 - x 0⟫)
    · exfalso
      obtain ⟨τ, hτ1, hτ⟩ := ((aff_pos (a := ⟪F.N 8, x 2 - x 0⟫) (b := ⟪F.N 8, -F.N 0⟫) hp).and
        (Filter.eventually_gt_atTop 0)).exists
      exact hR (case1_gen F hCR' hb hτ (Or.inr ⟨h, Or.inl (by rw [n8_v1t]; exact hτ1)⟩))
    by_cases hn : ⟪F.N 8, -F.N 0⟫ < 0 ∨ (⟪F.N 8, -F.N 0⟫ = 0 ∧ ⟪F.N 8, x 2 - x 0⟫ < 0)
    · obtain ⟨τ, ⟨h0, h1, h2, h3⟩, hτ⟩ :=
        (((aff_neg (a := ⟪F.N 8, x 2 - x 0⟫) (b := ⟪F.N 8, -F.N 0⟫) hn).and
          (ev1.and (ev2.and ev3))).and (Filter.eventually_gt_atTop 0)).exists
      exact key τ hτ (Or.inr ⟨by rw [h]; simp, Or.inl (by rw [n8_v1t]; linarith)⟩) h1 h2 h3
    · exfalso
      have hz : ⟪F.N 8, -F.N 0⟫ = 0 ∧ ⟪F.N 8, x 2 - x 0⟫ = 0 := by
        rcases lt_trichotomy ⟪F.N 8, -F.N 0⟫ 0 with hβ | hβ | hβ
        · exact absurd (Or.inl hβ) hn
        · rcases lt_trichotomy ⟪F.N 8, x 2 - x 0⟫ 0 with hα | hα | hα
          · exact absurd (Or.inr ⟨hβ, hα⟩) hn
          · exact ⟨hβ, hα⟩
          · exact absurd (Or.inr ⟨hβ, hα⟩) hp
        · exact absurd (Or.inl hβ) hp
      have hinj := Minimality.H24.SAT.inj_of_fac F
      have hN0ne : F.N 0 ≠ 0 := fun h0 => by
        have := B.hN0sq; rw [h0] at this; simp at this
      have hdet : Minimality.det3 (V012 x) (x 2 - x 0) (-F.N 0) ≠ 0 := by
        refine det3_ne_of_orth _ _ _ B.hVne (sub_ne_zero.mpr (hinj.ne (by decide)))
          (neg_ne_zero.mpr hN0ne) ?_ ?_ ?_
        · rw [real_inner_comm, inner_diff_h hMne, B.hh2, B.hh0]; ring
        · rw [inner_neg_right, real_inner_comm, B.hf0, neg_zero]
        · rw [inner_neg_right, real_inner_comm, B.hP0, neg_zero]
      exact n8_ne F (zv_zero hdet h hz.2 hz.1)

theorem g13TieC_proof : Minimality.G13Tie.G13TieC := by
  intro x F s t hh hb _
  exact g13TieC_core F hh.1 (fun h => hh.1.2.2.2.2.2.2.2 (Or.inl h)) hb

theorem g13TieC'_proof : Minimality.G13Tie.G13TieC' := by
  intro x F s t hh hb _
  have hR : ¬ IsRupert (univ.image x) := fun h => hh.1.2.2.2.2.2.2.2 (Or.inl h)
  have hCRm := coreRest_mirror hh.1 hR
  exact g13TieC_core (sym24 F) hCRm (fun h => hR (isRupert_of_comp_pi24 h)) hb


/-! ### 8. Rims for `N4 < 0` (case 2A / 2C of A369) -/

theorem v012_rim21 (F : S0xFac 9 s0x_S24 x) (u v1 v2 : ℝ³) (hu : u ≠ 0)
    (hN0 : LexPos3 (-⟪F.N 0, u⟫) (-⟪F.N 0, v1⟫) (-⟪F.N 0, v2⟫))
    (hN7 : LexPos3 (-⟪F.N 7, u⟫) (-⟪F.N 7, v1⟫) (-⟪F.N 7, v2⟫))
    (hN4 : LexPos3 (-⟪F.N 4, u⟫) (-⟪F.N 4, v1⟫) (-⟪F.N 4, v2⟫))
    (hN2 : LexPos3 ⟪F.N 2, u⟫ ⟪F.N 2, v1⟫ ⟪F.N 2, v2⟫)
    (hN6 : LexPos3 ⟪F.N 6, u⟫ ⟪F.N 6, v1⟫ ⟪F.N 6, v2⟫)
    (hN8 : LexPos3 ⟪F.N 8, u⟫ ⟪F.N 8, v1⟫ ⟪F.N 8, v2⟫)
    (hN3 : LexPos3 ⟪F.N 3, u⟫ ⟪F.N 3, v1⟫ ⟪F.N 3, v2⟫)
    (huni : UniC (fun i : ZMod 5 => zl u v1 v2 (x ((![0, 2, 3, 6, 4] : ZMod 5 → Fin 7) i)))) :
    IsRupert (univ.image x) := by
  refine rimAny F u v1 v2 hu (by decide : 3 ≤ 5) ![0, 2, 3, 6, 4]
    (by decide : Function.Injective (![0, 2, 3, 6, 4] : ZMod 5 → Fin 7)) ![0, 7, 7, 4, 4]
    ![2, 6, 8, 8, 3] ?_ ?_ (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ (uniC_lpv u v1 v2 _ huni)
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i
    fin_cases i
    · exact edge02_02 F
    · show orientSign x * Minimality.det3 (x 3 - x 2) (F.N 7) (F.N 6) < 0
      rw [det3_perm23]; linarith [edge23_67 F]
    · exact edge36_78 F
    · show orientSign x * Minimality.det3 (x 4 - x 6) (F.N 4) (F.N 8) < 0
      rw [show x 4 - x 6 = -(x 6 - x 4) by abel, det3_neg_left]; linarith [edge46_48 F]
    · show orientSign x * Minimality.det3 (x 0 - x 4) (F.N 4) (F.N 3) < 0
      rw [show x 0 - x 4 = -(x 4 - x 0) by abel, det3_neg_left, det3_perm23]
      linarith [edge04_34 F]
  · intro i; fin_cases i
    · exact hN0
    · exact hN7
    · exact hN7
    · exact hN4
    · exact hN4
  · intro i; fin_cases i
    · exact hN2
    · exact hN6
    · exact hN8
    · exact hN8
    · exact hN3

theorem v012_rim17 (F : S0xFac 9 s0x_S24 x) (u v1 v2 : ℝ³) (hu : u ≠ 0)
    (hN0 : LexPos3 (-⟪F.N 0, u⟫) (-⟪F.N 0, v1⟫) (-⟪F.N 0, v2⟫))
    (hN6 : LexPos3 (-⟪F.N 6, u⟫) (-⟪F.N 6, v1⟫) (-⟪F.N 6, v2⟫))
    (hN7 : LexPos3 (-⟪F.N 7, u⟫) (-⟪F.N 7, v1⟫) (-⟪F.N 7, v2⟫))
    (hN4 : LexPos3 (-⟪F.N 4, u⟫) (-⟪F.N 4, v1⟫) (-⟪F.N 4, v2⟫))
    (hN2 : LexPos3 ⟪F.N 2, u⟫ ⟪F.N 2, v1⟫ ⟪F.N 2, v2⟫)
    (hN3 : LexPos3 ⟪F.N 3, u⟫ ⟪F.N 3, v1⟫ ⟪F.N 3, v2⟫)
    (hN8 : LexPos3 ⟪F.N 8, u⟫ ⟪F.N 8, v1⟫ ⟪F.N 8, v2⟫)
    (huni : UniC (fun i : ZMod 6 => zl u v1 v2 (x ((![0, 2, 5, 3, 6, 4] : ZMod 6 → Fin 7) i)))) :
    IsRupert (univ.image x) := by
  refine rimAny F u v1 v2 hu (by decide : 3 ≤ 6) ![0, 2, 5, 3, 6, 4]
    (by decide : Function.Injective (![0, 2, 5, 3, 6, 4] : ZMod 6 → Fin 7)) ![0, 6, 6, 7, 4, 4]
    ![2, 2, 3, 8, 8, 3] ?_ ?_ (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ (uniC_lpv u v1 v2 _ huni)
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i
    fin_cases i
    · exact edge02_02 F
    · show orientSign x * Minimality.det3 (x 5 - x 2) (F.N 6) (F.N 2) < 0
      rw [det3_perm23]; linarith [edge25_26 F]
    · show orientSign x * Minimality.det3 (x 3 - x 5) (F.N 6) (F.N 3) < 0
      rw [show x 3 - x 5 = -(x 5 - x 3) by abel, det3_neg_left, det3_perm23]
      linarith [edge35_36 F]
    · exact edge36_78 F
    · show orientSign x * Minimality.det3 (x 4 - x 6) (F.N 4) (F.N 8) < 0
      rw [show x 4 - x 6 = -(x 6 - x 4) by abel, det3_neg_left]; linarith [edge46_48 F]
    · show orientSign x * Minimality.det3 (x 0 - x 4) (F.N 4) (F.N 3) < 0
      rw [show x 0 - x 4 = -(x 4 - x 0) by abel, det3_neg_left, det3_perm23]
      linarith [edge04_34 F]
  · intro i; fin_cases i
    · exact hN0
    · exact hN6
    · exact hN6
    · exact hN7
    · exact hN4
    · exact hN4
  · intro i; fin_cases i
    · exact hN2
    · exact hN2
    · exact hN3
    · exact hN8
    · exact hN8
    · exact hN3

theorem v012_rim34 (F : S0xFac 9 s0x_S24 x) (u v1 v2 : ℝ³) (hu : u ≠ 0)
    (hN0 : LexPos3 (-⟪F.N 0, u⟫) (-⟪F.N 0, v1⟫) (-⟪F.N 0, v2⟫))
    (hN7 : LexPos3 (-⟪F.N 7, u⟫) (-⟪F.N 7, v1⟫) (-⟪F.N 7, v2⟫))
    (hN8 : LexPos3 (-⟪F.N 8, u⟫) (-⟪F.N 8, v1⟫) (-⟪F.N 8, v2⟫))
    (hN4 : LexPos3 (-⟪F.N 4, u⟫) (-⟪F.N 4, v1⟫) (-⟪F.N 4, v2⟫))
    (hN2 : LexPos3 ⟪F.N 2, u⟫ ⟪F.N 2, v1⟫ ⟪F.N 2, v2⟫)
    (hN6 : LexPos3 ⟪F.N 6, u⟫ ⟪F.N 6, v1⟫ ⟪F.N 6, v2⟫)
    (hN3 : LexPos3 ⟪F.N 3, u⟫ ⟪F.N 3, v1⟫ ⟪F.N 3, v2⟫)
    (huni : UniC (fun i : ZMod 4 => zl u v1 v2 (x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i)))) :
    IsRupert (univ.image x) := by
  refine rimAny F u v1 v2 hu (by decide : 3 ≤ 4) ![0, 2, 3, 4]
    (by decide : Function.Injective (![0, 2, 3, 4] : ZMod 4 → Fin 7)) ![0, 7, 8, 4]
    ![2, 6, 3, 3] ?_ ?_ (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ (uniC_lpv u v1 v2 _ huni)
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i
    fin_cases i
    · exact edge02_02 F
    · show orientSign x * Minimality.det3 (x 3 - x 2) (F.N 7) (F.N 6) < 0
      rw [det3_perm23]; linarith [edge23_67 F]
    · show orientSign x * Minimality.det3 (x 4 - x 3) (F.N 8) (F.N 3) < 0
      rw [det3_perm23]; linarith [edge34_38 F]
    · show orientSign x * Minimality.det3 (x 0 - x 4) (F.N 4) (F.N 3) < 0
      rw [show x 0 - x 4 = -(x 4 - x 0) by abel, det3_neg_left, det3_perm23]
      linarith [edge04_34 F]
  · intro i; fin_cases i
    · exact hN0
    · exact hN7
    · exact hN8
    · exact hN4
  · intro i; fin_cases i
    · exact hN2
    · exact hN6
    · exact hN3
    · exact hN3

theorem v012_rim534 (F : S0xFac 9 s0x_S24 x) (u v1 v2 : ℝ³) (hu : u ≠ 0)
    (hN0 : LexPos3 (-⟪F.N 0, u⟫) (-⟪F.N 0, v1⟫) (-⟪F.N 0, v2⟫))
    (hN6 : LexPos3 (-⟪F.N 6, u⟫) (-⟪F.N 6, v1⟫) (-⟪F.N 6, v2⟫))
    (hN8 : LexPos3 (-⟪F.N 8, u⟫) (-⟪F.N 8, v1⟫) (-⟪F.N 8, v2⟫))
    (hN4 : LexPos3 (-⟪F.N 4, u⟫) (-⟪F.N 4, v1⟫) (-⟪F.N 4, v2⟫))
    (hN2 : LexPos3 ⟪F.N 2, u⟫ ⟪F.N 2, v1⟫ ⟪F.N 2, v2⟫)
    (hN3 : LexPos3 ⟪F.N 3, u⟫ ⟪F.N 3, v1⟫ ⟪F.N 3, v2⟫)
    (huni : UniC (fun i : ZMod 5 => zl u v1 v2 (x ((![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) i)))) :
    IsRupert (univ.image x) := by
  refine rimAny F u v1 v2 hu (by decide : 3 ≤ 5) ![0, 2, 5, 3, 4]
    (by decide : Function.Injective (![0, 2, 5, 3, 4] : ZMod 5 → Fin 7)) ![0, 6, 6, 8, 4]
    ![2, 2, 3, 3, 3] ?_ ?_ (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ (uniC_lpv u v1 v2 _ huni)
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i
    fin_cases i
    · exact edge02_02 F
    · show orientSign x * Minimality.det3 (x 5 - x 2) (F.N 6) (F.N 2) < 0
      rw [det3_perm23]; linarith [edge25_26 F]
    · show orientSign x * Minimality.det3 (x 3 - x 5) (F.N 6) (F.N 3) < 0
      rw [show x 3 - x 5 = -(x 5 - x 3) by abel, det3_neg_left, det3_perm23]
      linarith [edge35_36 F]
    · show orientSign x * Minimality.det3 (x 4 - x 3) (F.N 8) (F.N 3) < 0
      rw [det3_perm23]; linarith [edge34_38 F]
    · show orientSign x * Minimality.det3 (x 0 - x 4) (F.N 4) (F.N 3) < 0
      rw [show x 0 - x 4 = -(x 4 - x 0) by abel, det3_neg_left, det3_perm23]
      linarith [edge04_34 F]
  · intro i; fin_cases i
    · exact hN0
    · exact hN6
    · exact hN6
    · exact hN8
    · exact hN4
  · intro i; fin_cases i
    · exact hN2
    · exact hN2
    · exact hN3
    · exact hN3
    · exact hN3

/-! ### 9. Pure unimodality for the `N4 < 0` rims -/

/-- Rim `0-2-3-6-4` (`f = z0, z2, z3, z6, z4`): `z4 < z0 < z2`, `6` not a local maximum. -/
theorem uniR21 {α : Type*} [LinearOrder α] (f : ZMod 5 → α) (h40 : f 4 < f 0) (h01 : f 0 < f 1)
    (hm : f 3 < f 2 ∨ f 3 < f 4) (hne : f 1 ≠ f 2) : UniC f := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact uniC5_of f 2 (by cl) (by cl) (by cl) (by cl) (by cl)
  · exact uniC5_of f 1 (by cl) (by cl) (by cl) (by cl) (by cl)

set_option maxHeartbeats 1600000 in
/-- Rim `0-2-5-3-6-4` (`f = z0, z2, z5, z3, z6, z4`): `z4 < z0 < z2`, `5` not a valley, `6` not a local max. -/
theorem uniR17 {α : Type*} [LinearOrder α] (f : ZMod 6 → α) (h50 : f 5 < f 0) (h01 : f 0 < f 1)
    (hL : f 1 < f 2 ∨ f 3 < f 2) (hm : f 4 < f 3 ∨ f 4 < f 5) (n12 : f 1 ≠ f 2) (n23 : f 2 ≠ f 3)
    (n34 : f 3 ≠ f 4) : UniC f := by
  rcases hL with L | L <;> rcases hm with m | m <;> rcases lt_or_gt_of_ne n12 with a | a <;>
    rcases lt_or_gt_of_ne n23 with b | b <;> rcases lt_or_gt_of_ne n34 with c | c <;>
    first
    | (refine uniC6_of f 0 ?_ ?_ ?_ ?_ ?_ ?_ <;> cl)
    | (refine uniC6_of f 1 ?_ ?_ ?_ ?_ ?_ ?_ <;> cl)
    | (refine uniC6_of f 2 ?_ ?_ ?_ ?_ ?_ ?_ <;> cl)
    | (refine uniC6_of f 3 ?_ ?_ ?_ ?_ ?_ ?_ <;> cl)

/-! ### 10. Auxiliary facts for `BoxL1b` -/

theorem exists_small_neg {a b : ℝ} (ha : a < 0) : ∃ τ : ℝ, 0 < τ ∧ a + τ * b < 0 := by
  have hd : 0 < 2 * (|b| + 1) := by positivity
  refine ⟨-a / (2 * (|b| + 1)), div_pos (neg_pos.2 ha) hd, ?_⟩
  have h1 : (-a / (2 * (|b| + 1))) * (2 * (|b| + 1)) = -a := by field_simp
  have hτ : 0 < -a / (2 * (|b| + 1)) := div_pos (neg_pos.2 ha) hd
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self b) hτ.le]

theorem weak_hr (F : S0xFac 9 s0x_S24 x) (B : TCBase F) (hpq : 0 < Yf x 3 0 + Yf x 3 1)
    (h : h012 x 3 ≤ h012 x 6) : 1 < Yf x 3 2 := by
  rw [h012_eq F B.hMpos.ne' 3, B.hh6] at h
  by_contra hr; push Not at hr
  nlinarith [mul_nonneg B.hmu (sub_nonneg.2 hr)]

theorem weak_hc (F : S0xFac 9 s0x_S24 x) (B : TCBase F) (hab : 0 < Yf x 4 0 + Yf x 4 1)
    (h : h012 x 4 ≤ h012 x 6) : 1 < Yf x 4 2 := by
  rw [h012_eq F B.hMpos.ne' 4, B.hh6] at h
  by_contra hr; push Not at hr
  nlinarith [mul_nonneg B.hmu (sub_nonneg.2 hr)]

/-- On `BoxL1`, `N8.V012 ≥ 0` forces `h6 < h3 ∨ h6 < h4` (strict; the weak `a348_n8_neg` hypotheses suffice). -/
theorem six_not_max (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hL1 : BoxL1 x F) (h8 : 0 ≤ ⟪F.N 8, V012 x⟫) : h012 x 6 < h012 x 3 ∨ h012 x 6 < h012 x 4 := by
  have hC := cbarIn_of_coreRestDomain hCR
  have hch := chamber24_of_hole hCR
  obtain ⟨hO, _⟩ := hCR
  have B := base_of_ob1 F hO
  by_contra hh
  push Not at hh
  have hr := weak_hr F B (add_pos hch.cham.pa3 hch.cham.pb3) hh.1
  have hc := weak_hc F B (add_pos hch.cham.pa4 hch.cham.pb4) hh.2
  have := a348_n8_neg F hO hC hL1 hr hc
  linarith

/-- On `BoxL1b`, `h4 ≤ 1`. -/
theorem h4_le_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hnot : ¬ (1 < Yf x 4 0 + Yf x 4 1 ∧ 1 < Yf x 3 0 + Yf x 3 1)) : h012 x 4 ≤ 1 := by
  have hch := chamber24_of_hole hCR
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hc := x6_pos' F 4 (by simp)
  have hr := x6_pos' F 3 (by simp)
  have hid := h34_pos F B ht hx3
  by_cases hab : Yf x 4 0 + Yf x 4 1 ≤ 1
  · rw [h012_eq F B.hMpos.ne' 4]; nlinarith [mul_nonneg B.hmu hc.le]
  · have hpq : Yf x 3 0 + Yf x 3 1 ≤ 1 := by
      by_contra hh; exact hnot ⟨by linarith, by linarith⟩
    have h3 : h012 x 3 ≤ 1 := by
      rw [h012_eq F B.hMpos.ne' 3]; nlinarith [mul_nonneg B.hmu hr.le]
    by_contra hge; push Not at hge
    nlinarith [mul_nonneg hr.le (sub_nonneg.2 hge.le), mul_nonneg hc.le (sub_nonneg.2 h3)]

theorem n7_v012 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) :
    ⟪F.N 7, V012 x⟫ =
      (-F.f 7 (x 1)) * ((Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1)) := by
  have he := f_expand'' F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at he
  have e3 := hch.cham.e3
  have hp := hch.cham.pa3
  have h0 : F.f 7 (x 0) - F.f 7 (x 1) = -omega3 x * (-F.f 7 (x 1)) := by
    apply mul_left_cancel₀ hp.ne'
    linear_combination -he + (F.f 7 (x 1)) * e3
  rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub 7 0 1, F.inner_sub 7 2 1, h0, F.zero 7 2 (by decide)]
  ring

/-- `N4.V012 = 0` forces `N7.V012 ≠ 0` (since `o3 o4 > 1`). -/
theorem n7_ne_of_n4 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) (hO : OB1 x)
    (h4 : ⟪F.N 4, V012 x⟫ = 0) : ⟪F.N 7, V012 x⟫ ≠ 0 := by
  intro h7
  obtain ⟨hA, hB, _, _⟩ := v012_pos_of_ob1 F hO
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have hk7 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  rw [n4_v012_eq' F] at h4
  rw [n7_v012 F hch] at h7
  have e4 : (Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1) = 0 :=
    (mul_eq_zero.mp h4).resolve_left hk4.ne'
  have e7 : (Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1) = 0 :=
    (mul_eq_zero.mp h7).resolve_left hk7.ne'
  have hp34 := hch.cham.p34
  nlinarith [mul_pos hA hB, mul_pos hA hA]

/-! ### 11. Cases 2A and 2C -/

theorem stepA_rupert (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    {τ : ℝ} (hτ : 0 < τ)
    (hN4 : LexPos3 (-⟪F.N 4, V012 x⟫) (-⟪F.N 4, v1t F τ⟫) (-⟪F.N 4, v2t F τ⟫))
    (hN7 : ⟪F.N 7, V012 x⟫ < 0) (hN3 : 0 < ⟪F.N 3, V012 x⟫) (hh4 : h012 x 4 < 1) :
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
  have hN4V : ⟪F.N 4, V012 x⟫ ≤ 0 := by
    rcases hN4 with h | ⟨h, _⟩
    · linarith
    · linarith
  have hL1 : BoxL1 x F := ⟨hN4V, hN7.le⟩
  set zz : Fin 7 → Lex (ℝ × Lex (ℝ × ℝ)) := fun i => zl (V012 x) (v1t F τ) (v2t F τ) (x i) with hzz
  have hzinj : ∀ i j : Fin 7, zz i = zz j → i = j := fun i j h => hinj (zl_inj' hd h)
  have o02 : zz 0 < zz 2 := kit_o20 F B τ
  have o40 : zz 4 < zz 0 := zl_lt_of_h B.hMpos _ _ (by rw [B.hh0]; exact hh4)
  have fN0 := kit_N0 F B hτ
  have fN7 : LexPos3 (-⟪F.N 7, V012 x⟫) (-⟪F.N 7, v1t F τ⟫) (-⟪F.N 7, v2t F τ⟫) := Or.inl (by linarith)
  have fN1 : LexPos3 (-⟪F.N 1, V012 x⟫) (-⟪F.N 1, v1t F τ⟫) (-⟪F.N 1, v2t F τ⟫) := Or.inl (by linarith [B.hf1])
  have fN2 : LexPos3 ⟪F.N 2, V012 x⟫ ⟪F.N 2, v1t F τ⟫ ⟪F.N 2, v2t F τ⟫ := Or.inl B.hf2
  have fN3 : LexPos3 ⟪F.N 3, V012 x⟫ ⟪F.N 3, v1t F τ⟫ ⟪F.N 3, v2t F τ⟫ := Or.inl hN3
  have lneg : ∀ {k : Fin 9}, LPv (V012 x) (v1t F τ) (v2t F τ) (-F.N k) →
      LexPos3 (-⟪F.N k, V012 x⟫) (-⟪F.N k, v1t F τ⟫) (-⟪F.N k, v2t F τ⟫) := by
    intro k h
    have h' := h
    unfold LPv at h'
    simpa only [inner_neg_left] using h'
  rcases LPv_trich (V012 x) (v1t F τ) (v2t F τ) (F.N 8) with h8 | h8 | h8
  · -- N8 lex-positive: rims 0-2-3-6-4 / 0-2-5-3-6-4
    have h8V : 0 ≤ ⟪F.N 8, V012 x⟫ := by
      rcases h8 with h | ⟨h, _⟩
      · exact h.le
      · exact h.ge
    have hm : zz 6 < zz 3 ∨ zz 6 < zz 4 := by
      rcases six_not_max F hCR' hL1 h8V with h | h
      · exact Or.inl (zl_lt_of_h B.hMpos _ _ h)
      · exact Or.inr (zl_lt_of_h B.hMpos _ _ h)
    rcases LPv_trich (V012 x) (v1t F τ) (v2t F τ) (F.N 6) with h6 | h6 | h6
    · refine v012_rim21 F _ _ _ B.hVne fN0 fN7 hN4 fN2 h6 h8 fN3 ?_
      exact uniR21 (fun i : ZMod 5 => zz ((![0, 2, 3, 6, 4] : ZMod 5 → Fin 7) i)) o40 o02 hm
        (fun e => absurd (hzinj _ _ e) (by decide))
    · have hL : zz 2 < zz 5 ∨ zz 3 < zz 5 := by
        rcases hL2 with h | h
        · exact Or.inl (zl_lt_of_h B.hMpos _ _ h)
        · exact Or.inr (zl_lt_of_h B.hMpos _ _ h)
      refine v012_rim17 F _ _ _ B.hVne fN0 (lneg h6) fN7 hN4 fN2 fN3 h8 ?_
      exact uniR17 (fun i : ZMod 6 => zz ((![0, 2, 5, 3, 6, 4] : ZMod 6 → Fin 7) i)) o40 o02 hL hm
        (fun e => absurd (hzinj _ _ e) (by decide)) (fun e => absurd (hzinj _ _ e) (by decide))
        (fun e => absurd (hzinj _ _ e) (by decide))
    · exact absurd (zv_zero hd h6.1 h6.2.1 h6.2.2) (n6_ne F)
  · -- N8 lex-negative: rims 0-2-3-4 / 0-2-5-3-4
    rcases LPv_trich (V012 x) (v1t F τ) (v2t F τ) (F.N 6) with h6 | h6 | h6
    · refine v012_rim34 F _ _ _ B.hVne fN0 fN7 (lneg h8) hN4 fN2 h6 fN3 ?_
      exact uni4_pure (fun i : ZMod 4 => zz ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i)) o40 o02
        (fun e => absurd (hzinj _ _ e) (by decide))
    · have hL : zz 2 < zz 5 ∨ zz 3 < zz 5 := by
        rcases hL2 with h | h
        · exact Or.inl (zl_lt_of_h B.hMpos _ _ h)
        · exact Or.inr (zl_lt_of_h B.hMpos _ _ h)
      refine v012_rim534 F _ _ _ B.hVne fN0 (lneg h6) (lneg h8) hN4 fN2 fN3 ?_
      exact uni5_pure (fun i : ZMod 5 => zz ((![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) i)) o40 o02
        (fun e => absurd (hzinj _ _ e) (by decide)) (fun e => absurd (hzinj _ _ e) (by decide)) hL
    · exact absurd (zv_zero hd h6.1 h6.2.1 h6.2.2) (n6_ne F)
  · exact absurd (zv_zero hd h8.1 h8.2.1 h8.2.2) (n8_ne F)

/-- **Case 2A (A369, with `N3.V012 > 0`).** -/
theorem case2A (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hN4 : ⟪F.N 4, V012 x⟫ < 0) (hN7 : ⟪F.N 7, V012 x⟫ < 0) (hN3 : 0 < ⟪F.N 3, V012 x⟫)
    (hh4 : h012 x 4 < 1) : IsRupert (univ.image x) :=
  stepA_rupert F hCR one_pos (Or.inl (neg_pos.2 hN4)) hN7 hN3 hh4

/-- **Case 2C (A369, HT294's R1 tie).** `N4.V012 = 0`, `N7.V012 ≤ 0`, `h4 < 1`: `IsRupert`
(view with SMALL `τ`; `N3.V012 > 0` by `l1_n3_pos`, `N7.V012 < 0` from `p34`). -/
theorem case2C (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hN4 : ⟪F.N 4, V012 x⟫ = 0) (hN7 : ⟪F.N 7, V012 x⟫ ≤ 0) (hh4 : h012 x 4 < 1) :
    IsRupert (univ.image x) := by
  have hch := chamber24_of_hole hCR
  have hCR' := hCR
  obtain ⟨hO, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hN7' : ⟪F.N 7, V012 x⟫ < 0 := lt_of_le_of_ne hN7 (n7_ne_of_n4 F hch hO hN4)
  have hN3 := l1_n3_pos F hO hN4.symm.le
  have ha : ⟪F.N 4, x 2 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide)]
    simpa using F.neg 4 2 (by decide)
  obtain ⟨τ, hτ, hlt⟩ := exists_small_neg (a := ⟪F.N 4, x 2 - x 0⟫) (b := ⟪F.N 4, -F.N 0⟫) ha
  refine stepA_rupert F hCR' hτ (Or.inr ⟨by rw [hN4]; simp, Or.inl ?_⟩) hN7' hN3 hh4
  rw [v1t, inner_add_right, real_inner_smul_right]; linarith

/-! ### 12. The corner Props and the assembly -/

/-- The part of `BoxL1b` that A369's V012-lex view does NOT close (see the report):
`h4 = 1`; or `N4.V < 0` with `N7.V = 0` (case 2B); or `N4.V < 0`, `N7.V < 0`, `N3.V ≤ 0`. -/
def B1LCorner (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  h012 x 4 = 1 ∨ (⟪F.N 4, V012 x⟫ < 0 ∧ ⟪F.N 7, V012 x⟫ = 0) ∨
    (⟪F.N 4, V012 x⟫ < 0 ∧ ⟪F.N 7, V012 x⟫ < 0 ∧ ⟪F.N 3, V012 x⟫ ≤ 0)

/-- **Open corner (left).** -/
def G13TieB1L_open : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxL1b x F → (H3_num x ≤ 0 ∨ H4_num x ≤ 0) → LC012Tie x F → B1LCorner x F →
    G13b1 (x ∘ pi24) (sym24 F)

/-- **Open corner (right, mirror).** -/
def G13TieB1R_open : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxR1b x F → (H3_num (x ∘ pi24) ≤ 0 ∨ H4_num (x ∘ pi24) ≤ 0) →
    LC012Tie (x ∘ pi24) (sym24 F) → B1LCorner (x ∘ pi24) (sym24 F) → G13b1 x F

theorem b1l_closed (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hL1b : BoxL1b x F) (hc : ¬ B1LCorner x F) : False := by
  obtain ⟨⟨hN4le, hN7le⟩, hnot⟩ := hL1b
  have h4le := h4_le_one F hCR hnot
  have hh4 : h012 x 4 < 1 := lt_of_le_of_ne h4le (fun h => hc (Or.inl h))
  rcases hN4le.lt_or_eq with hN4 | hN4
  · rcases hN7le.lt_or_eq with hN7 | hN7
    · by_cases hN3 : 0 < ⟪F.N 3, V012 x⟫
      · exact hR (case2A F hCR hN4 hN7 hN3 hh4)
      · exact hc (Or.inr (Or.inr ⟨hN4, hN7, not_lt.mp hN3⟩))
    · exact hc (Or.inr (Or.inl ⟨hN4, hN7⟩))
  · exact hR (case2C F hCR hN4 hN7le hh4)

theorem g13TieB1L_of_open (h : G13TieB1L_open) : Minimality.G13Tie.G13TieB1L := by
  intro x F s t hh hbox hH ht
  by_cases hc : B1LCorner x F
  · exact h x F s t hh hbox hH ht hc
  · exact (b1l_closed F hh.1 (fun h => hh.1.2.2.2.2.2.2.2 (Or.inl h)) hbox hc).elim

theorem g13TieB1R_of_open (h : G13TieB1R_open) : Minimality.G13Tie.G13TieB1R := by
  intro x F s t hh hbox hH ht
  by_cases hc : B1LCorner (x ∘ pi24) (sym24 F)
  · exact h x F s t hh hbox hH ht hc
  · have hR : ¬ IsRupert (univ.image x) := fun h => hh.1.2.2.2.2.2.2.2 (Or.inl h)
    exact (b1l_closed (sym24 F) (coreRest_mirror hh.1 hR)
      (fun h => hR (isRupert_of_comp_pi24 h)) hbox hc).elim

/-- **Assembly 3.**  `ChainTailG13_leaf2` from the restricted weak NoAlt / NoTwoMax5 inputs (`hP`, `hP'`)
and the two open `B1` corner Props only; `G13TieC` / `G13TieC'` are proved. -/
theorem chainTailG13_leaf2_of_props3
    (hP : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
      G13b1 x F → (LC012Fail x F ∨ LC012Tie x F) → G13Props x F)
    (hP' : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
      G13b1 (x ∘ pi24) (sym24 F) → (LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F)) →
      G13Props (x ∘ pi24) (sym24 F))
    (hL : G13TieB1L_open) (hR : G13TieB1R_open) : ChainTailG13_leaf2 :=
  chainTailG13_leaf2_of_props2 hP hP' g13TieC_proof g13TieC'_proof (g13TieB1L_of_open hL)
    (g13TieB1R_of_open hR)

end Minimality.G13TieCProof
