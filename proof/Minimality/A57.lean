module

public import Minimality.A54
public import Minimality.G13Assembly2
public import Minimality.A20OrbitMirror

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.T24.Kenobi Minimality.B17 Minimality.LCCell Minimality.TailK2Close Minimality.T24.Corner
open Minimality.H24K.SAT (OB1)
open Minimality.WallEdges Minimality.A47 Minimality.A54

namespace Minimality.A57

/-! # Astra A57 sec. 1: the V > U endpoint split on the N2 wall (base 16, corner 5)

The tangent line `T_τ = r0(τ) W - A2 + τ E` (A57 (4)), `r0(τ) = (n3(A2) - τ n3(E)) / n3(W)`,
has `n3(T_τ) = 0`.  `enSplit`: at a parameter `0 < τ < 1` with the listed scalar facts the lex view
`(T_τ, -N3)` gives the split with rim `1-6-4-3-5-2`, base `16`, corner `5`. -/

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}

/-- `r0(τ) = (n3(A2) - τ n3(E)) / n3(W)` -/
noncomputable def enR0 (F : S0xFac 9 s0x_S24 x) (τ : ℝ) : ℝ :=
  (⟪F.N 3, x 0 - x 2⟫ - τ * ⟪F.N 3, x 6 - x 2⟫) / ⟪F.N 3, WallEdges.Wv x⟫
/-- the tangent view `T_τ = r0(τ) W - A2 + τ E` -/
noncomputable def enT (F : S0xFac 9 s0x_S24 x) (τ : ℝ) : ℝ³ :=
  enR0 F τ • WallEdges.Wv x - (x 0 - x 2) + τ • (x 6 - x 2)
/-- the base-16 height (a nonzero multiple of `det3 (·) (x6 - x1) T`) -/
noncomputable def enH (F : S0xFac 9 s0x_S24 x) (T e : ℝ³) : ℝ :=
  ⟪e, F.N 5⟫ * ⟪T, F.N 1⟫ - ⟪e, F.N 1⟫ * ⟪T, F.N 5⟫

theorem enT_inner (n : ℝ³) (τ : ℝ) : ⟪n, enT F τ⟫ =
    enR0 F τ * ⟪n, WallEdges.Wv x⟫ - ⟪n, x 0 - x 2⟫ + τ * ⟪n, x 6 - x 2⟫ := by
  unfold enT; rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]

theorem en_a3 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, x 0 - x 2⟫ := by
  rw [F.inner_sub 3 0 2, F.zero 3 0 (by decide)]; linarith [F.neg 3 2 (by decide)]
theorem en_a3e (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 6 - x 2⟫ < ⟪F.N 3, x 0 - x 2⟫ := by
  rw [F.inner_sub 3 0 2, F.inner_sub 3 6 2, F.zero 3 0 (by decide)]; linarith [F.neg 3 6 (by decide)]

theorem enT_n3 (W : WD x F) (τ : ℝ) : ⟪F.N 3, enT F τ⟫ = 0 := by
  rw [enT_inner]; unfold enR0
  have := (nW3 F W.H.hS).ne'
  field_simp; ring

theorem enR0_pos (W : WD x F) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : 0 < enR0 F τ := by
  unfold enR0
  have a := en_a3 F
  have b := en_a3e F
  refine div_pos ?_ (nW3 F W.H.hS)
  nlinarith [mul_nonneg h0 (sub_pos.2 b).le, mul_nonneg (sub_nonneg.2 h1) a.le]

/-- facet values along the tangent line -/
theorem en_n1W (F : S0xFac 9 s0x_S24 x) : ⟪F.N 1, WallEdges.Wv x⟫ = mm x * F.f 1 (x 2) := by
  rw [Wv_rep F]
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub, F.zero 1 0 (by decide),
    F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
  ring

theorem en_n5W (F : S0xFac 9 s0x_S24 x) : ⟪F.N 5, WallEdges.Wv x⟫ = pp x * F.f 5 (x 0) := by
  have := A54.f5 F 0; rw [tv0] at this; rw [this]; ring

theorem enT_f1 (τ : ℝ) : ⟪F.N 1, enT F τ⟫ = -(-F.f 1 (x 2)) * (mm x * enR0 F τ + 1 - τ) := by
  rw [enT_inner, en_n1W, F.inner_sub 1 0 2, F.inner_sub 1 6 2, F.zero 1 0 (by decide),
    F.zero 1 6 (by decide)]
  ring

theorem enT_f5 (τ : ℝ) : ⟪F.N 5, enT F τ⟫ = (1 - pp x * enR0 F τ) * (-F.f 5 (x 0)) := by
  rw [enT_inner, en_n5W, F.inner_sub 5 0 2, nE5 F, F.zero 5 2 (by decide)]; ring

theorem enT_f7 (τ : ℝ) : 0 < ⟪F.N 7, enT F τ⟫ := by
  rw [enT_inner, nW7 F, Tie236.n7_E F, F.inner_sub 7 0 2, F.zero 7 2 (by decide)]
  linarith [F.neg 7 0 (by decide)]

theorem enT_f2 (W : WD x F) {τ : ℝ} (h0 : 0 < τ) : ⟪F.N 2, enT F τ⟫ < 0 := by
  rw [enT_inner, nW2 F W.H.h2, n2_a2 F]
  nlinarith [mul_pos h0 (neg_pos.2 (Tie236.n2_E F))]

section facets
variable (W : WD x F) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1)
include W h0 h1

theorem enT_f0 : ⟪F.N 0, enT F τ⟫ < 0 := by
  rw [enT_inner, F.inner_sub 0 0 2, F.zero 0 0 (by decide), F.zero 0 2 (by decide)]
  have := nW0 F W.H.hS
  nlinarith [mul_pos (enR0_pos W h0.le h1.le) (neg_pos.2 this), mul_pos h0 (neg_pos.2 (nE0 F))]

theorem enT_f1n : ⟪F.N 1, enT F τ⟫ < 0 := by
  rw [enT_f1]
  have := mm_pos F W.H.hO W.H.hR
  have := F.neg 1 2 (by decide)
  have := enR0_pos W h0.le h1.le
  have : 0 < mm x * enR0 F τ + 1 - τ := by nlinarith [mul_pos (mm_pos F W.H.hO W.H.hR) (enR0_pos W h0.le h1.le)]
  nlinarith

theorem enT_f4 : ⟪F.N 4, enT F τ⟫ < 0 := by
  rw [enT_inner, F.inner_sub 4 0 2, F.inner_sub 4 6 2, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]
  have := nW4_le F W.H.h4
  have := F.neg 4 2 (by decide)
  nlinarith [mul_nonneg (enR0_pos W h0.le h1.le).le (neg_nonneg.2 (nW4_le F W.H.h4)),
    mul_pos (sub_pos.2 h1) (neg_pos.2 (F.neg 4 2 (by decide)))]

end facets

/-- the A57 decomposition `T = a M + b N` (`M = x4 - x0`, `N = x5 - x0`), `a, b > 0` -/
theorem enT_dec (W : WD x F) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ enT F τ = a • (x 4 - x 0) + b • (x 5 - x 0) := by
  have hF5 := F5_pos F W.H.hhp
  have hF4 := F4_pos F W.H.hO W.H.hR W.H.hC
  have hB := B4K4_pos F W.H.hO W.H.hR W.H.h2
  set a := τ / (1 - L4 x + K4 x) with ha
  set b := (enR0 F τ - a * F4 x) / F5 x with hb
  have eN : x 5 - x 0 = F5 x • WallEdges.Wv x + (L5 x - 1) • (x 0 - x 2) := by
    have := id3 F W.H.hhp W.H.hwall
    rw [show x 5 - x 0 = (x 5 - x 2) - (x 0 - x 2) by abel, this]; module
  have eM : x 4 - x 0 = F4 x • WallEdges.Wv x + (L4 x - 1) • (x 0 - x 2) + (1 - L4 x + K4 x) • (x 6 - x 2) := by
    have := id4 F W.H.hO W.H.hR
    rw [show x 4 - x 0 = (x 4 - x 6) + (x 6 - x 2) - (x 0 - x 2) by abel, this,
      show x 0 - x 6 = (x 0 - x 2) - (x 6 - x 2) by abel]; module
  have k1 : a * (1 - L4 x + K4 x) = τ := by rw [ha]; field_simp
  have k2 : b * F5 x = enR0 F τ - a * F4 x := by rw [hb]; field_simp
  set c := -1 - a * (L4 x - 1) - b * (L5 x - 1) with hc
  have key : enT F τ = a • (x 4 - x 0) + b • (x 5 - x 0) + c • (x 0 - x 2) := by
    rw [eM, eN]; unfold enT
    have e1 : enR0 F τ = a * F4 x + b * F5 x := by linarith
    rw [e1, ← k1]; module
  have hc0 : c = 0 := by
    have h := congrArg (fun v => ⟪F.N 3, v⟫) key
    simp only [inner_add_right, real_inner_smul_right] at h
    rw [enT_n3 W, F.inner_sub 3 4 0, F.inner_sub 3 5 0, F.zero 3 4 (by decide), F.zero 3 5 (by decide),
      F.zero 3 0 (by decide)] at h
    have := en_a3 F
    rcases mul_eq_zero.1 (show c * ⟪F.N 3, x 0 - x 2⟫ = 0 by linarith) with h' | h'
    · exact h'
    · linarith
  rw [hc0, zero_smul, add_zero] at key
  refine ⟨a, b, by positivity, ?_, key⟩
  have h4 := enT_f4 W h0 h1
  rw [key, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub 4 4 0,
    F.inner_sub 4 5 0, F.zero 4 4 (by decide), F.zero 4 0 (by decide)] at h4
  have := F.neg 4 5 (by decide)
  nlinarith

/-! ## the split certificate -/

def enC : ZMod 6 → Fin 7 := ![1, 6, 4, 3, 5, 2]
def patE : Fin 9 → Bool := fun t => decide (t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8)
theorem enC_inj : Function.Injective enC := by decide
theorem enC_ok : S0xCycOK s0x_S24 enC patE := by unfold S0xCycOK; decide

theorem rowsE6 : ∀ i j : Fin 6, i ≠ 0 → (j = i ∨ j = i + 1) → j ≠ 4 →
    (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨
      (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 5) ∨ (i = 5 ∧ j = 0) := by decide
theorem rowsEZ : ∀ i j : ZMod 6, i ≠ 0 → (j = i ∨ j = i + 1) → j ≠ 4 →
    (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨
      (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 5) ∨ (i = 5 ∧ j = 0) := rowsE6

/-- one split row over base `16` (Binet-Cauchy with the frame `N1, N5, x6 - x1`) -/
theorem enRow (F : S0xFac 9 s0x_S24 x) (T e dep d1 d2 : ℝ³) (s : ℝ) (h1 : 0 < s * ⟪dep, T⟫)
    (h2 : 0 < s * (⟪x 6 - x 1, x 6 - x 1⟫ * enH F T e)) :
    ∃ s' : ℝ, LexPos3 (s' * ⟪dep, T⟫) (s' * ⟪dep, d1⟫) (s' * ⟪dep, d2⟫) ∧
      LexPos3 (Minimality.det3 (F.N 1) (F.N 5) (x 6 - x 1) * s' * Minimality.det3 e (x 6 - x 1) T)
        (Minimality.det3 (F.N 1) (F.N 5) (x 6 - x 1) * s' * Minimality.det3 e (x 6 - x 1) d1)
        (Minimality.det3 (F.N 1) (F.N 5) (x 6 - x 1) * s' * Minimality.det3 e (x 6 - x 1) d2) := by
  refine ⟨s, Or.inl h1, Or.inl ?_⟩
  have k := Gen.det3_mul_det3_ortho e (x 6 - x 1) T (F.N 1) (F.N 5) (x 6 - x 1)
  have c1 : ⟪x 6 - x 1, F.N 1⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub 1 6 1, F.zero 1 6 (by decide), F.zero 1 1 (by decide)]; ring
  have c5 : ⟪x 6 - x 1, F.N 5⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub 5 6 1, F.zero 5 6 (by decide), F.zero 5 1 (by decide)]; ring
  rw [c1, c5] at k
  unfold enH at h2
  have : Minimality.det3 (F.N 1) (F.N 5) (x 6 - x 1) * s * Minimality.det3 e (x 6 - x 1) T =
      s * (⟪x 6 - x 1, x 6 - x 1⟫ * (⟪e, F.N 5⟫ * ⟪T, F.N 1⟫ - ⟪e, F.N 1⟫ * ⟪T, F.N 5⟫)) := by
    linear_combination s * k
  rw [this]; exact h2

theorem fi (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (a b : Fin 7) :
    ⟪x a - x b, F.N t⟫ = F.f t (x a) - F.f t (x b) := by
  rw [real_inner_comm]; exact F.inner_sub t a b

/-- **A57 sec. 1d (the split)**: at a tangent-line parameter `0 < τ < 1` with `p r0 < 1`
(`n5 > 0`), `τ < (p + m) r0` (`TA + TB > 0`), `n6, n8 > 0` and the depth rows `6, 4 > 5 > 2, 1, 0`,
the view `(T_τ, -N3)` gives `SplitAny` (rim `1-6-4-3-5-2`, base `16`, corner `5`), when `n3(E) > 0`. -/
theorem enSplit (W : WD x F) (hV : 0 < ⟪F.N 3, x 6 - x 2⟫) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1)
    (hp : pp x * enR0 F τ < 1) (hAB : τ < (pp x + mm x) * enR0 F τ)
    (h6 : 0 < ⟪F.N 6, enT F τ⟫) (h8 : 0 < ⟪F.N 8, enT F τ⟫)
    (z25 : ⟪x 2, enT F τ⟫ < ⟪x 5, enT F τ⟫) (z15 : ⟪x 1, enT F τ⟫ < ⟪x 5, enT F τ⟫)
    (z05 : ⟪x 0, enT F τ⟫ < ⟪x 5, enT F τ⟫) (z54 : ⟪x 5, enT F τ⟫ < ⟪x 4, enT F τ⟫)
    (z56 : ⟪x 5, enT F τ⟫ < ⟪x 6, enT F τ⟫) : Gen.SplitAny F := by
  have hr := enR0_pos W h0.le h1.le
  have f0 := enT_f0 W h0 h1
  have f1 := enT_f1n W h0 h1
  have f2 := enT_f2 W h0
  have f4 := enT_f4 W h0 h1
  have f5 : 0 < ⟪F.N 5, enT F τ⟫ := by
    rw [enT_f5]; exact mul_pos (by linarith) (neg_pos.2 (F.neg 5 0 (by decide)))
  have f7 := enT_f7 (F := F) τ
  have f3 := enT_n3 W τ
  have f1e := enT_f1 (F := F) τ
  have f5e := enT_f5 (F := F) τ
  set T := enT F τ with hT
  have h33 : 0 < ⟪F.N 3, F.N 3⟫ := real_inner_self_pos.2 (fun h => by
    have := en_a3 F; rw [h, inner_zero_left] at this; exact lt_irrefl _ this)
  -- z3 > z5 by the quad identity
  obtain ⟨s, t, hs, ht, hx3⟩ := W.hst
  have hst := Minimality.T24.TailHinge.s_add_t_gt_one F hx3
  have z35 : ⟪x 5, T⟫ < ⟪x 3, T⟫ := by
    have e : ⟪x 3, T⟫ - ⟪x 0, T⟫ = s * (⟪x 4, T⟫ - ⟪x 0, T⟫) + t * (⟪x 5, T⟫ - ⟪x 0, T⟫) := by
      rw [← inner_sub_left, hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left,
        inner_sub_left]
    nlinarith only [e, mul_pos hs (sub_pos.2 z54), mul_pos hst (sub_pos.2 z05)]
  -- heights
  obtain ⟨a, b, ha, hb, hdec⟩ := enT_dec W h0 h1
  have hlin : ∀ (u v : ℝ³) (c d : ℝ), enH F T (c • u + d • v) = c * enH F T u + d * enH F T v := by
    intro u v c d; unfold enH; simp only [inner_add_left, real_inner_smul_left]; ring
  have hsub : ∀ u v : ℝ³, enH F T (u - v) = enH F T u - enH F T v := by
    intro u v; unfold enH; simp only [inner_sub_left]; ring
  have hTT : enH F T T = 0 := by unfold enH; ring
  have hMN : a * enH F T (x 4 - x 0) + b * enH F T (x 5 - x 0) = 0 := by
    rw [← hlin, ← hdec, hTT]
  have g1 : 0 < -F.f 1 (x 2) := neg_pos.2 (F.neg 1 2 (by decide))
  have g5 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have t1 : ⟪T, F.N 1⟫ < 0 := by rw [real_inner_comm]; exact f1
  have t5 : 0 < ⟪T, F.N 5⟫ := by rw [real_inner_comm]; exact f5
  have hA2 : enH F T (x 0 - x 2) = F.f 5 (x 0) * ⟪T, F.N 1⟫ - (-F.f 1 (x 2)) * ⟪T, F.N 5⟫ := by
    unfold enH; rw [fi, fi, F.zero 5 2 (by decide), F.zero 1 0 (by decide)]; ring
  have hE : enH F T (x 6 - x 2) = -((-F.f 1 (x 2)) * ⟪T, F.N 5⟫) := by
    unfold enH; rw [fi, fi, F.zero 5 6 (by decide), F.zero 5 2 (by decide), F.zero 1 6 (by decide)]; ring
  -- the height of N is positive
  have hNp : 0 < enH F T (x 5 - x 0) := by
    have hF5 := F5_pos F W.H.hhp
    have eN : x 5 - x 0 = F5 x • WallEdges.Wv x + (L5 x - 1) • (x 0 - x 2) := by
      have := id3 F W.H.hhp W.H.hwall
      rw [show x 5 - x 0 = (x 5 - x 2) - (x 0 - x 2) by abel, this]; module
    have n3N : F5 x * ⟪F.N 3, WallEdges.Wv x⟫ + (L5 x - 1) * ⟪F.N 3, x 0 - x 2⟫ = 0 := by
      have h := congrArg (fun v => ⟪F.N 3, v⟫) eN
      simp only [inner_add_right, real_inner_smul_right] at h
      rw [F.inner_sub 3 5 0, F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at h; linarith
    have e1 : enR0 F τ * enH F T (WallEdges.Wv x) - enH F T (x 0 - x 2) + τ * enH F T (x 6 - x 2) = 0 := by
      have : enH F T T = enH F T (enR0 F τ • WallEdges.Wv x - (x 0 - x 2) + τ • (x 6 - x 2)) := by
        rw [hT]; rfl
      rw [hTT] at this; rw [this]; unfold enH
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left]; ring
    have e2 : enH F T (x 5 - x 0) = F5 x * enH F T (WallEdges.Wv x) + (L5 x - 1) * enH F T (x 0 - x 2) := by
      rw [eN, hlin]
    have e4 : enR0 F τ * ⟪F.N 3, WallEdges.Wv x⟫ = ⟪F.N 3, x 0 - x 2⟫ - τ * ⟪F.N 3, x 6 - x 2⟫ := by
      unfold enR0; field_simp [(nW3 F W.H.hS).ne']
    have hα := en_a3 F
    have hαε := en_a3e F
    have key : ⟪F.N 3, x 0 - x 2⟫ * enR0 F τ * enH F T (x 5 - x 0) =
        F5 x * τ * (⟪F.N 3, x 6 - x 2⟫ * enH F T (x 0 - x 2) - ⟪F.N 3, x 0 - x 2⟫ * enH F T (x 6 - x 2)) := by
      linear_combination (⟪F.N 3, x 0 - x 2⟫ * enR0 F τ) * e2 + (⟪F.N 3, x 0 - x 2⟫ * F5 x) * e1
        + (enR0 F τ * enH F T (x 0 - x 2)) * n3N - (F5 x * enH F T (x 0 - x 2)) * e4
    have : 0 < ⟪F.N 3, x 6 - x 2⟫ * enH F T (x 0 - x 2) - ⟪F.N 3, x 0 - x 2⟫ * enH F T (x 6 - x 2) := by
      rw [hA2, hE]
      nlinarith only [mul_pos hV (mul_pos (neg_pos.2 g5) (neg_pos.2 t1)), mul_pos (sub_pos.2 hαε) (mul_pos g1 t5)]
    have h' : 0 < ⟪F.N 3, x 0 - x 2⟫ * enR0 F τ * enH F T (x 5 - x 0) := by
      rw [key]; exact mul_pos (mul_pos hF5 h0) this
    exact pos_of_mul_pos_right h' (mul_pos hα hr).le
  -- path heights
  have h46 : 0 < enH F T (x 4 - x 6) := by
    have e : enH F T (x 4 - x 6) = (-F.f 5 (x 4)) * (-⟪T, F.N 1⟫) + (-F.f 1 (x 4)) * ⟪T, F.N 5⟫ := by
      unfold enH; rw [fi, fi, F.zero 5 6 (by decide), F.zero 1 6 (by decide)]; ring
    rw [e]
    exact add_pos (mul_pos (neg_pos.2 (F.neg 5 4 (by decide))) (neg_pos.2 t1))
      (mul_pos (neg_pos.2 (F.neg 1 4 (by decide))) t5)
  have hx3' : ∀ u : ℝ³, ⟪u, x 3 - x 0⟫ = s * ⟪u, x 4 - x 0⟫ + t * ⟪u, x 5 - x 0⟫ := by
    intro u; rw [hx3, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hT' : ∀ u : ℝ³, ⟪u, T⟫ = a * ⟪u, x 4 - x 0⟫ + b * ⟪u, x 5 - x 0⟫ := by
    intro u; rw [hT, hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h34 : 0 < enH F T (x 3 - x 4) := by
    have e : enH F T (x 3 - x 4) = (s - 1) * enH F T (x 4 - x 0) + t * enH F T (x 5 - x 0) := by
      rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, hsub, hx3, hlin]; ring
    have n8a : ⟪F.N 8, x 3 - x 0⟫ = ⟪F.N 8, x 4 - x 0⟫ := by
      rw [F.inner_sub 8 3 0, F.inner_sub 8 4 0, F.zero 8 3 (by decide), F.zero 8 4 (by decide)]
    rw [hx3'] at n8a
    have n8T := hT' (F.N 8)
    have n8M : 0 < ⟪F.N 8, x 4 - x 0⟫ := by
      rw [F.inner_sub 8 4 0, F.zero 8 4 (by decide)]; linarith [F.neg 8 0 (by decide)]
    have K : 0 < a * t + b * (1 - s) := by
      have : t * ⟪F.N 8, T⟫ = ⟪F.N 8, x 4 - x 0⟫ * (a * t + b * (1 - s)) := by
        rw [n8T]; linear_combination b * n8a
      exact pos_of_mul_pos_right (this ▸ mul_pos ht h8) n8M.le
    have : a * enH F T (x 3 - x 4) = enH F T (x 5 - x 0) * (a * t + b * (1 - s)) := by
      rw [e]; linear_combination (s - 1) * hMN
    exact pos_of_mul_pos_right (this.symm ▸ mul_pos hNp K) ha.le
  have h53 : 0 < enH F T (x 5 - x 3) := by
    have e : enH F T (x 5 - x 3) = (1 - t) * enH F T (x 5 - x 0) - s * enH F T (x 4 - x 0) := by
      rw [show x 5 - x 3 = (x 5 - x 0) - (x 3 - x 0) by abel, hsub, hx3, hlin]; ring
    have n6a : ⟪F.N 6, x 3 - x 0⟫ = ⟪F.N 6, x 5 - x 0⟫ := by
      rw [F.inner_sub 6 3 0, F.inner_sub 6 5 0, F.zero 6 3 (by decide), F.zero 6 5 (by decide)]
    rw [hx3'] at n6a
    have n6T := hT' (F.N 6)
    have n6N : 0 < ⟪F.N 6, x 5 - x 0⟫ := by
      rw [F.inner_sub 6 5 0, F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)]
    have K : 0 < a * (1 - t) + b * s := by
      have : s * ⟪F.N 6, T⟫ = ⟪F.N 6, x 5 - x 0⟫ * (a * (1 - t) + b * s) := by
        rw [n6T]; linear_combination a * n6a
      exact pos_of_mul_pos_right (this ▸ mul_pos hs h6) n6N.le
    have : a * enH F T (x 5 - x 3) = enH F T (x 5 - x 0) * (a * (1 - t) + b * s) := by
      rw [e]; linear_combination (-s) * hMN
    exact pos_of_mul_pos_right (this.symm ▸ mul_pos hNp K) ha.le
  have hA2p : 0 < enH F T (x 0 - x 2) := by
    rw [hA2, real_inner_comm (F.N 1) T, real_inner_comm (F.N 5) T, f1e, f5e]
    have := mul_pos (neg_pos.2 g5) g1
    nlinarith only [mul_pos this (sub_pos.2 hAB)]
  have h25 : enH F T (x 2 - x 5) < 0 := by
    have : enH F T (x 2 - x 5) = -(enH F T (x 5 - x 0) + enH F T (x 0 - x 2)) := by
      rw [show x 2 - x 5 = -((x 5 - x 0) + (x 0 - x 2)) by abel]; unfold enH
      simp only [inner_neg_left, inner_add_left]; ring
    rw [this]; exact neg_neg_of_pos (add_pos hNp hA2p)
  have h12 : enH F T (x 1 - x 2) < 0 := by
    unfold enH; rw [fi, fi, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 1 1 (by decide)]
    nlinarith only [mul_pos g1 t5]
  have hCC : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (fun h => by
    have := F.neg 1 2 (by decide); have h2 := fi F 0 6 1
    rw [h, inner_zero_left, F.zero 0 1 (by decide)] at h2; linarith [F.neg 0 6 (by decide)])
  have l3 : LexPos3 (-⟪F.N 3, T⟫) (-⟪F.N 3, -F.N 3⟫) (-⟪F.N 3, (0:ℝ³)⟫) :=
    Or.inr ⟨by rw [f3]; ring, Or.inl (by rw [inner_neg_right, neg_neg]; exact h33)⟩
  have d (u v : Fin 7) : ⟪x u - x v, T⟫ = ⟪x u, T⟫ - ⟪x v, T⟫ := inner_sub_left _ _ _
  refine Gen.splitAny_of_lex3 F (by norm_num) enC enC_inj patE enC_ok T (-F.N 3) 0 ?_ 0 4 (by decide)
    (by decide) (Minimality.det3 (F.N 1) (F.N 5) (x 6 - x 1)) ?_
  · intro q
    fin_cases q
    · exact Or.inl (by simp [patE]; linarith)
    · exact Or.inl (by simp [patE]; linarith)
    · exact Or.inl (by simp [patE]; linarith)
    · exact l3
    · exact Or.inl (by simp [patE]; linarith)
    · exact Or.inl (by simp [patE]; linarith)
    · exact Or.inl (by simp [patE]; linarith)
    · exact Or.inl (by simp [patE]; linarith)
    · exact Or.inl (by simp [patE]; linarith)
  · intro i hi j hj hjc
    rcases rowsEZ i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact enRow F T (x 4 - x 6) (x 6 - x 5) _ _ 1 (by rw [d]; linarith) (by simpa only [one_mul] using mul_pos hCC h46)
    · exact enRow F T (x 4 - x 6) (x 4 - x 5) _ _ 1 (by rw [d]; linarith) (by simpa only [one_mul] using mul_pos hCC h46)
    · exact enRow F T (x 3 - x 4) (x 4 - x 5) _ _ 1 (by rw [d]; linarith) (by simpa only [one_mul] using mul_pos hCC h34)
    · exact enRow F T (x 3 - x 4) (x 3 - x 5) _ _ 1 (by rw [d]; linarith) (by simpa only [one_mul] using mul_pos hCC h34)
    · exact enRow F T (x 5 - x 3) (x 3 - x 5) _ _ 1 (by rw [d]; linarith) (by simpa only [one_mul] using mul_pos hCC h53)
    · exact enRow F T (x 2 - x 5) (x 2 - x 5) _ _ (-1) (by rw [d]; linarith)
        (by simpa only [neg_one_mul, mul_neg] using mul_pos hCC (neg_pos.2 h25))
    · exact enRow F T (x 1 - x 2) (x 2 - x 5) _ _ (-1) (by rw [d]; linarith)
        (by simpa only [neg_one_mul, mul_neg] using mul_pos hCC (neg_pos.2 h12))
    · exact enRow F T (x 1 - x 2) (x 1 - x 5) _ _ (-1) (by rw [d]; linarith)
        (by simpa only [neg_one_mul, mul_neg] using mul_pos hCC (neg_pos.2 h12))

/-! ## A57 sec. 1b-1c: the endpoint, reduced to the metric package `EnMetric` -/

/-- `u = 1/F5 - D5` -/
noncomputable def enU (x : Fin 7 → ℝ³) : ℝ := (1 - L5 x) / F5 x
/-- `v4 = 1/F4 - D4` -/
noncomputable def enV4 (x : Fin 7 → ℝ³) : ℝ := (1 - L4 x) / F4 x
/-- `κ = K4/F4` -/
noncomputable def enKa (x : Fin 7 → ℝ³) : ℝ := K4 x / F4 x
/-- `R = v4 + κ` -/
noncomputable def enRR (x : Fin 7 → ℝ³) : ℝ := enV4 x + enKa x
/-- `d0 = (Q + p δ) / (δ + p P)` -/
noncomputable def enD0 (x : Fin 7 → ℝ³) : ℝ := (QQ x + pp x * dlt x) / (dlt x + pp x * PP x)
/-- the zero of facet 6 on the tangent line, `x6 = λ + u λ / D5` -/
noncomputable def enX6 (x : Fin 7 → ℝ³) : ℝ := lam x + enU x * lam x / D5 x
/-- `Xend = min (1, x6)` -/
noncomputable def enXe (x : Fin 7 → ℝ³) : ℝ := min 1 (enX6 x)
/-- `F(d, τ) = r0(τ) (Q - d δ) + δ - d P + d θ b0`, `b0 = D (τ - θ)` (A57 (11)) -/
noncomputable def enFF (F : S0xFac 9 s0x_S24 x) (d τ : ℝ) : ℝ :=
  enR0 F τ * (QQ x - d * dlt x) + dlt x - d * PP x + d * th x * (DD x * (τ - th x))

/-- the strict tangent residue (A57 (5)) in the orientation `V > U` with the A55 cuts `i >= j`,
`λ > θ` -/
structure StrictTan (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop where
  hp : pp x < ys F
  c5 : 0 < C5 x (ys F)
  c4 : 0 < C4 x (ys F)
  g5 : G5 x (ys F) < 0
  g4 : G4 x (ys F) < 0
  hV : 0 < ⟪F.N 3, x 6 - x 2⟫
  hij : 0 ≤ ⟪x 0 - x 1, x 6 - x 2⟫
  hlt : th x < lam x

/-- **the metric package** (A57 (7), (10), (13) and `z2 >= z1` at `τ = 1`) -/
def EnMetric (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < enFF F (enD0 x) (enXe x) ∧ th x * enD0 x ≤ hh x ∧ enD0 x ≤ 1 ∧
    1 ≤ (pp x + mm x) * enR0 F 1 ∧ 0 ≤ ⟪x 2 - x 1, enT F 1⟫

theorem en_AA (F : S0xFac 9 s0x_S24 x) : ⟪x 0 - x 2, x 0 - x 2⟫ = PP x + th x * chi x := by
  have h := (gram F).A_J
  unfold PP Jv; rw [← h]; unfold sJ
  rw [inner_sub_right (x 0 - x 2) (x 0 - x 2) (th x • (x 6 - x 2)), real_inner_smul_right, (gram F).hAE]; ring

theorem en_zW (F : S0xFac 9 s0x_S24 x) (τ : ℝ) : ⟪WallEdges.Wv x, enT F τ⟫ = enR0 F τ * QQ x + dlt x := by
  rw [enT_inner, real_inner_comm (x 0 - x 2), haW x, hWE F]; unfold QQ; ring
theorem en_zA (F : S0xFac 9 s0x_S24 x) (τ : ℝ) :
    ⟪x 0 - x 2, enT F τ⟫ = -(enR0 F τ * dlt x) - (PP x + th x * chi x) + τ * chi x := by
  rw [enT_inner, haW x, en_AA F, (gram F).hAE]; ring
theorem en_zE (F : S0xFac 9 s0x_S24 x) (τ : ℝ) : ⟪x 6 - x 2, enT F τ⟫ = DD x * (τ - th x) := by
  rw [enT_inner, hWE' F, haE x, ← (gram F).hθ]; unfold DD; ring

theorem en_z52 (W : WD x F) (τ : ℝ) : ⟪x 5 - x 2, enT F τ⟫ = F5 x * enFF F (D5 x) τ := by
  have hF := (F5_pos F W.H.hhp).ne'
  rw [id3 F W.H.hhp W.H.hwall, inner_add_left, real_inner_smul_left, real_inner_smul_left, en_zW, en_zA,
    ← (gram F).hθ]
  unfold enFF D5; field_simp; ring

theorem en_z42 (W : WD x F) (τ : ℝ) :
    ⟪x 4 - x 2, enT F τ⟫ = F4 x * (enFF F (D4 x) τ + enRR x * (DD x * (τ - th x))) := by
  have hF := (F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  rw [show x 4 - x 2 = (x 4 - x 6) + (x 6 - x 2) by abel, id4 F W.H.hO W.H.hR,
    show x 0 - x 6 = (x 0 - x 2) - (x 6 - x 2) by abel]
  rw [inner_add_left, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, inner_sub_left (x 0 - x 2) (x 6 - x 2), en_zW, en_zA, en_zE, ← (gram F).hθ]
  unfold enFF D4 enRR enV4 enKa; field_simp; ring

theorem en_n6 (W : WD x F) (τ : ℝ) :
    ⟪F.N 6, enT F τ⟫ = (-⟪F.N 6, x 6 - x 2⟫) * (enR0 F τ * lam x + lam x / D5 x - τ) := by
  have hL := (L5_pos F W.H.hhp W.H.hwall).ne'
  have hF := (F5_pos F W.H.hhp).ne'
  have hW : ⟪F.N 6, WallEdges.Wv x⟫ = -(lam x * ⟪F.N 6, x 6 - x 2⟫) := by rw [nW_eq F 6, nU6 F]; ring
  have h5 : F5 x * ⟪F.N 6, WallEdges.Wv x⟫ + L5 x * ⟪F.N 6, x 0 - x 2⟫ = 0 := by
    have := congrArg (fun v => ⟪F.N 6, v⟫) (id3 F W.H.hhp W.H.hwall)
    simp only [inner_add_right, real_inner_smul_right] at this
    rw [F.inner_sub 6 5 2, F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at this; linarith
  have hA : ⟪F.N 6, x 0 - x 2⟫ = lam x * ⟪F.N 6, x 6 - x 2⟫ / D5 x := by
    unfold D5; field_simp; rw [hW] at h5; linarith
  rw [enT_inner, hW, hA]; ring

theorem en_n8 (W : WD x F) (τ : ℝ) :
    ⟪F.N 8, enT F τ⟫ = ⟪F.N 8, x 6 - x 2⟫ *
      (enR0 F τ * (1 - lam x) - 1 + τ + ((1 - lam x) + enKa x) / D4 x) := by
  have hL := (L4_pos F W.H.hO W.H.hR).ne'
  have hF := (F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  have hW : ⟪F.N 8, WallEdges.Wv x⟫ = (1 - lam x) * ⟪F.N 8, x 6 - x 2⟫ := by
    rw [nW_eq F 8, F.inner_sub 8 3 2, F.inner_sub 8 6 2, F.zero 8 3 (by decide), F.zero 8 6 (by decide)]; ring
  have h4 : F4 x * ⟪F.N 8, WallEdges.Wv x⟫ + K4 x * ⟪F.N 8, x 6 - x 2⟫ +
      L4 x * (⟪F.N 8, x 0 - x 2⟫ - ⟪F.N 8, x 6 - x 2⟫) = 0 := by
    have := congrArg (fun v => ⟪F.N 8, v⟫) (id4 F W.H.hO W.H.hR)
    simp only [inner_add_right, real_inner_smul_right] at this
    rw [show x 0 - x 6 = (x 0 - x 2) - (x 6 - x 2) by abel, inner_sub_right (F.N 8) (x 0 - x 2) (x 6 - x 2),
      F.inner_sub 8 4 6,
      F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at this; linarith
  have hA : ⟪F.N 8, x 0 - x 2⟫ = ⟪F.N 8, x 6 - x 2⟫ * (1 - ((1 - lam x) + enKa x) / D4 x) := by
    unfold D4 enKa; field_simp; rw [hW] at h4; linear_combination h4
  rw [enT_inner, hW, hA]; ring

theorem en_r0θ (W : WD x F) : enR0 F (th x) * ys F = 1 := by
  have h3 := (s3_pos W).ne'
  have hw := (nW3 F W.H.hS).ne'
  unfold enR0 ys s3 Jv sJ at *
  rw [inner_sub_right (F.N 3) (x 0 - x 2) (th x • (x 6 - x 2)), real_inner_smul_right] at *; field_simp

theorem en_r0_anti (hV : 0 < ⟪F.N 3, x 6 - x 2⟫) (W : WD x F) {τ τ' : ℝ} (h : τ ≤ τ') :
    enR0 F τ' ≤ enR0 F τ := by
  unfold enR0
  exact div_le_div_of_nonneg_right (by nlinarith) (nW3 F W.H.hS).le

/-- `T_θ = Tv(y*) / y*` -/
theorem en_Tθ (W : WD x F) : ys F • enT F (th x) = Tv x (ys F) := by
  have e := en_r0θ W
  unfold enT Tv sT sJ
  rw [smul_add, smul_sub, smul_smul, mul_comm (ys F), e, one_smul]
  module

/-- `z2 > z1` on `[θ, 1)` given `z2 >= z1` at `τ = 1` (interpolation). -/
theorem en_z12 (W : WD x F) (h1 : 0 ≤ ⟪x 2 - x 1, enT F 1⟫) {τ : ℝ} (hθ : th x ≤ τ) (hτ : τ < 1) :
    0 < ⟪x 2 - x 1, enT F τ⟫ := by
  have hys := ys_pos W
  have h0 : 0 < ⟪x 2 - x 1, enT F (th x)⟫ := by
    have := lt12 W hys.le
    rw [← en_Tθ W, real_inner_smul_right, real_inner_smul_right] at this
    rw [inner_sub_left]; nlinarith
  have aff : ∀ σ : ℝ, ⟪x 2 - x 1, enT F σ⟫ = enR0 F σ * ⟪x 2 - x 1, WallEdges.Wv x⟫ - ⟪x 2 - x 1, x 0 - x 2⟫
      + σ * ⟪x 2 - x 1, x 6 - x 2⟫ := fun σ => enT_inner _ σ
  have hr : ∀ σ : ℝ, enR0 F σ = (⟪F.N 3, x 0 - x 2⟫ - σ * ⟪F.N 3, x 6 - x 2⟫) / ⟪F.N 3, WallEdges.Wv x⟫ :=
    fun _ => rfl
  have hθ1 := th_lt W
  -- affine interpolation between `θ` and `1`
  have key : (1 - th x) * ⟪x 2 - x 1, enT F τ⟫ =
      (1 - τ) * ⟪x 2 - x 1, enT F (th x)⟫ + (τ - th x) * ⟪x 2 - x 1, enT F 1⟫ := by
    rw [aff, aff, aff, hr, hr, hr]; field_simp; ring
  have : 0 < (1 - th x) * ⟪x 2 - x 1, enT F τ⟫ := by
    rw [key]; nlinarith [mul_pos (sub_pos.2 hτ) h0, mul_nonneg (sub_nonneg.2 hθ) h1]
  exact pos_of_mul_pos_right this (sub_pos.2 hθ1).le

/-- the `n3` incidence scalars: `n3(W) = n3(A2) - λ n3(E)`, `u n3(A2) = n3(W)`,
`R (n3(A2) - n3(E)) = n3(W) + κ n3(A2)` -/
theorem en_om (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 3, WallEdges.Wv x⟫ = ⟪F.N 3, x 0 - x 2⟫ - lam x * ⟪F.N 3, x 6 - x 2⟫ := by
  rw [nW_eq F 3, F.inner_sub 3 3 2, F.inner_sub 3 0 2, F.zero 3 3 (by decide), F.zero 3 0 (by decide)]

theorem en_ua (W : WD x F) : enU x * ⟪F.N 3, x 0 - x 2⟫ = ⟪F.N 3, WallEdges.Wv x⟫ := by
  have hF := (F5_pos F W.H.hhp).ne'
  have h := congrArg (fun v => ⟪F.N 3, v⟫) (id3 F W.H.hhp W.H.hwall)
  simp only [inner_add_right, real_inner_smul_right] at h
  rw [F.inner_sub 3 5 2, F.zero 3 5 (by decide), F.inner_sub 3 0 2, F.zero 3 0 (by decide)] at h
  rw [F.inner_sub 3 0 2, F.zero 3 0 (by decide)]
  unfold enU; field_simp; linarith

theorem en_Ra (W : WD x F) : enRR x * (⟪F.N 3, x 0 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫) =
    ⟪F.N 3, WallEdges.Wv x⟫ + enKa x * ⟪F.N 3, x 0 - x 2⟫ := by
  have hF := (F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  have h := congrArg (fun v => ⟪F.N 3, v⟫) (id4 F W.H.hO W.H.hR)
  simp only [inner_add_right, real_inner_smul_right] at h
  rw [show x 0 - x 6 = (x 0 - x 2) - (x 6 - x 2) by abel, inner_sub_right (F.N 3) (x 0 - x 2) (x 6 - x 2),
    F.inner_sub 3 4 6, F.zero 3 4 (by decide)] at h
  have e : ⟪F.N 3, x 0 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫ = -F.f 3 (x 6) := by
    rw [F.inner_sub 3 0 2, F.inner_sub 3 6 2, F.zero 3 0 (by decide)]; ring
  rw [e] at h
  have h1 : F4 x * enRR x = 1 - L4 x + K4 x := by unfold enRR enV4 enKa; field_simp
  have h2 : F4 x * enKa x = K4 x := by unfold enKa; field_simp
  have : F4 x * (enRR x * (⟪F.N 3, x 0 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫) -
      (⟪F.N 3, WallEdges.Wv x⟫ + enKa x * ⟪F.N 3, x 0 - x 2⟫)) = 0 := by
    linear_combination (⟪F.N 3, x 0 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫) * h1 - ⟪F.N 3, x 0 - x 2⟫ * h2 + h +
      (1 - L4 x) * e
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd h' hF
  · linarith

/-- coordinates of the tangent view in the basis `A = x0 - x1, B = x2 - x1, C = x6 - x1` -/
theorem en_coord (F : S0xFac 9 s0x_S24 x) (τ : ℝ) : enT F τ =
    (pp x * enR0 F τ - 1) • (x 0 - x 1) + (mm x * enR0 F τ + 1 - τ) • (x 2 - x 1) +
      (hh x * enR0 F τ + τ) • (x 6 - x 1) := by
  unfold enT; rw [Wv_rep F]; unfold pp; module

/-- **A57 sec. 1c-1d at one parameter**: `θ < τ < min(1, x6)` with `F(d0, τ) > 0` gives the split. -/
theorem enEnd_at (W : WD x F) (hST : StrictTan x F) (hD5d : D5 x ≤ enD0 x) (hD4d : D4 x ≤ enD0 x)
    (hθd : th x * enD0 x ≤ hh x) (hd1 : enD0 x ≤ 1) (hcap : 1 ≤ (pp x + mm x) * enR0 F 1)
    (hz1 : 0 ≤ ⟪x 2 - x 1, enT F 1⟫) {τ : ℝ} (hτθ : th x < τ) (hτ1 : τ < 1) (hτ6 : τ < enX6 x)
    (hFd : 0 < enFF F (enD0 x) τ) : Gen.SplitAny F := by
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hys := ys_pos W
  have hθ0 := th_pos W
  have hθ1 := th_lt W
  have hF5 := F5_pos F W.H.hhp
  have hF4 := F4_pos F W.H.hO W.H.hR W.H.hC
  have hL5 := L5_pos F W.H.hhp W.H.hwall
  have hL4 := L4_pos F W.H.hO W.H.hR
  have hB5 := B5_pos F W.H.hS W.H.hhp W.H.hwall
  have hK := K4_nonneg F W.H.hO W.H.hR W.H.hC W.H.h4
  have hD5 : 0 < D5 x := div_pos hL5 hF5
  have hD4 : 0 < D4 x := div_pos hL4 hF4
  have hu : 0 < enU x := div_pos hB5 hF5
  have hKa : 0 ≤ enKa x := div_nonneg hK hF4.le
  have hP := PP_nonneg (x := x)
  have hδ := W.hδ
  have hQ : 0 < QQ x := W.H.Qp
  have hD := D_pos F
  have hlam := W.H.lamp
  have hlam1 := W.H.lam1
  have hτ0 : 0 < τ := lt_trans hθ0 hτθ
  have hr := enR0_pos W hτ0.le hτ1.le
  have hrθ := en_r0_anti hST.hV W hτθ.le
  have hr1 := en_r0_anti hST.hV W hτ1.le
  have hr0ys := en_r0θ W
  have hα := en_a3 F
  have hαε := en_a3e F
  have hV := hST.hV
  have hω := en_om F
  have hua := en_ua W
  have hRa := en_Ra W
  have hω0 := nW3 F W.H.hS
  have hrω : enR0 F τ * ⟪F.N 3, WallEdges.Wv x⟫ = ⟪F.N 3, x 0 - x 2⟫ - τ * ⟪F.N 3, x 6 - x 2⟫ := by
    unfold enR0; field_simp
  -- n5 and TA + TB
  have hp : pp x * enR0 F τ < 1 := by
    have a1 := mul_le_mul_of_nonneg_left hrθ hp0.le
    have a2 := mul_lt_mul_of_pos_right hST.hp (enR0_pos W hθ0.le hθ1.le)
    calc
      pp x * enR0 F τ ≤ pp x * enR0 F (th x) := a1
      _ < ys F * enR0 F (th x) := a2
      _ = 1 := by rw [mul_comm, hr0ys]
  have hm := mm_pos F W.H.hO W.H.hR
  have hAB : τ < (pp x + mm x) * enR0 F τ := by
    exact hτ1.trans_le (hcap.trans (mul_le_mul_of_nonneg_left hr1 (add_pos hp0 hm).le))
  -- `F(d, τ) > 0` for `0 <= d <= d0`
  have hd0 : 0 < enD0 x := lt_of_lt_of_le hD5 hD5d
  have hFF : ∀ d : ℝ, 0 ≤ d → d ≤ enD0 x → 0 < enFF F d τ := by
    intro d h0 h1
    have e : enD0 x * enFF F d τ = (enD0 x - d) * (enR0 F τ * QQ x + dlt x) + d * enFF F (enD0 x) τ := by
      unfold enFF; ring
    have : 0 < enD0 x * enFF F d τ := by
      rw [e]
      have hF0 := add_pos_of_pos_of_nonneg (mul_pos hr hQ) hδ
      rcases h0.lt_or_eq with h0 | h0
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h1) hF0.le) (mul_pos h0 hFd)
      · subst d
        simpa only [sub_zero, zero_mul, add_zero] using mul_pos hd0 hF0
    exact pos_of_mul_pos_right this hd0.le
  have F5p := hFF (D5 x) hD5.le hD5d
  have F4p := hFF (D4 x) hD4.le hD4d
  -- depth differences
  have hb0p : 0 < DD x * (τ - th x) := mul_pos hD (sub_pos.2 hτθ)
  have z52 := en_z52 W τ
  have z42 := en_z42 W τ
  have z62 := en_zE F τ
  -- `z5 - z2 < (DD x * (τ - th x)) / 2`
  have hFlt : enFF F (D5 x) τ < D5 x * th x * (DD x * (τ - th x)) := by
    have hq5 := q5_pos W
    have g := hST.g5
    unfold G5 at g
    have h1 : enR0 F (th x) * (QQ x - D5 x * dlt x) + dlt x - D5 x * PP x < 0 := by
      have : ys F * (enR0 F (th x) * (QQ x - D5 x * dlt x) + dlt x - D5 x * PP x) =
          (QQ x - D5 x * dlt x) - ys F * (D5 x * PP x - dlt x) := by linear_combination (QQ x - D5 x * dlt x) * hr0ys
      exact neg_of_mul_neg_right (by rw [this]; exact g) hys.le
    unfold enFF
    linarith only [h1, mul_le_mul_of_nonneg_right hrθ hq5.le]
  have h1L : 1 - lam x < enU x := by
    have : (enU x - (1 - lam x)) * ⟪F.N 3, x 0 - x 2⟫ = lam x * (⟪F.N 3, x 0 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫) := by
      linear_combination hua + hω
    exact sub_pos.1 (pos_of_mul_pos_left (this.symm ▸ mul_pos hlam (sub_pos.2 hαε)) hα.le)
  have hhη : hh x ≤ 1 - lam x := by have := W.H.hr; unfold hh; linarith
  have hF5u : F5 x * (enU x + D5 x) = 1 := by unfold enU D5; field_simp; ring
  have z5lt : ⟪x 5 - x 2, enT F τ⟫ < (DD x * (τ - th x)) / 2 := by
    rw [z52]
    have h2 : 2 * (th x * D5 x) < enU x + D5 x := by
      linarith only [hθd, hhη, h1L, mul_le_mul_of_nonneg_left hD5d hθ0.le,
        mul_lt_mul_of_pos_right hθ1 hD5]
    nlinarith only [mul_lt_mul_of_pos_left hFlt hF5, mul_lt_mul_of_pos_left h2 (mul_pos hF5 hb0p),
      congrArg (· * (DD x * (τ - th x))) hF5u]
  -- `z4 - z2 > (DD x * (τ - th x)) / 2`
  have hR1 : 1 < enRR x := by
    have : (enRR x - 1) * (⟪F.N 3, x 0 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫) =
        (1 - lam x) * ⟪F.N 3, x 6 - x 2⟫ + enKa x * ⟪F.N 3, x 0 - x 2⟫ := by
      linear_combination hRa + hω
    have : 0 < (enRR x - 1) * (⟪F.N 3, x 0 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫) := by
      rw [this]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hlam1) hV) (mul_nonneg hKa hα.le)
    exact sub_pos.1 (pos_of_mul_pos_left this (sub_pos.2 hαε).le)
  have hF4v : F4 x * (enV4 x + D4 x) = 1 := by unfold enV4 D4; field_simp; ring
  have z4gt : (DD x * (τ - th x)) / 2 < ⟪x 4 - x 2, enT F τ⟫ := by
    rw [z42]
    have hRR : enRR x = enV4 x + enKa x := rfl
    have hD4' : D4 x ≤ enRR x + enKa x := by linarith only [hD4d, hd1, hR1, hKa]
    have hscale : 1 ≤ 2 * F4 x * enRR x := by
      nlinarith only [mul_le_mul_of_nonneg_left hD4' hF4.le, hF4v, congrArg (F4 x * ·) hRR]
    nlinarith only [mul_pos hF4 F4p, mul_le_mul_of_nonneg_right hscale hb0p.le]
  have z25 : ⟪x 2, enT F τ⟫ < ⟪x 5, enT F τ⟫ := by
    have := mul_pos hF5 F5p; rw [← z52, inner_sub_left] at this; exact sub_pos.1 this
  have z54 : ⟪x 5, enT F τ⟫ < ⟪x 4, enT F τ⟫ := by
    rw [inner_sub_left] at z5lt z4gt; linarith only [z5lt, z4gt]
  have z56 : ⟪x 5, enT F τ⟫ < ⟪x 6, enT F τ⟫ := by
    rw [inner_sub_left] at z5lt z62; linarith only [z5lt, z62, hb0p]
  have z12 := en_z12 W hz1 hτθ.le hτ1
  have z15 : ⟪x 1, enT F τ⟫ < ⟪x 5, enT F τ⟫ := by rw [inner_sub_left] at z12; exact (sub_pos.1 z12).trans z25
  -- `z0 < z1`
  have z05 : ⟪x 0, enT F τ⟫ < ⟪x 5, enT F τ⟫ := by
    have hO := W.H.hO
    have hh0 := W.H.hhp
    have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (fun h0 => by
      have := fi F 5 0 1; rw [h0, inner_zero_left, F.zero 5 1 (by decide)] at this
      linarith only [this, F.neg 5 0 (by decide)])
    have e : ⟪x 0 - x 1, enT F τ⟫ = (pp x * enR0 F τ - 1) * ⟪x 0 - x 1, x 0 - x 1⟫ +
        (mm x * enR0 F τ + 1 - τ) * ⟪x 0 - x 1, x 2 - x 1⟫ + (hh x * enR0 F τ + τ) * ⟪x 0 - x 1, x 6 - x 1⟫ := by
      rw [en_coord F τ]; simp only [inner_add_right, real_inner_smul_right]
    have : ⟪x 0 - x 1, enT F τ⟫ < 0 := by
      rw [e]
      have hM : 0 ≤ mm x * enR0 F τ + 1 - τ := by linarith only [mul_pos hm hr, hτ1]
      have hH : 0 ≤ hh x * enR0 F τ + τ := (add_pos (mul_pos hh0 hr) hτ0).le
      nlinarith only [mul_pos (sub_pos.2 hp) hg, mul_nonneg hM (neg_nonneg.2 hO.1),
        mul_nonneg hH (neg_nonneg.2 hO.2.1)]
    rw [inner_sub_left] at this; exact (sub_neg.1 this).trans z15
  -- facets 6, 8
  have h6 : 0 < ⟪F.N 6, enT F τ⟫ := by
    rw [en_n6 W]
    refine mul_pos (neg_pos.2 (nE6 F)) ?_
    have key : enU x * ⟪F.N 3, x 0 - x 2⟫ * (enR0 F τ * lam x + lam x / D5 x - τ) =
        ⟪F.N 3, x 0 - x 2⟫ * (enX6 x - τ) := by
      unfold enX6
      linear_combination (enR0 F τ * lam x - τ) * hua + lam x * hrω - τ * hω
    have : 0 < enU x * ⟪F.N 3, x 0 - x 2⟫ * (enR0 F τ * lam x + lam x / D5 x - τ) := by
      rw [key]; exact mul_pos hα (sub_pos.2 hτ6)
    exact pos_of_mul_pos_right this (mul_pos hu hα).le
  have h8 : 0 < ⟪F.N 8, enT F τ⟫ := by
    rw [en_n8 W]
    refine mul_pos (nE8 F) ?_
    have hC4 := hST.c4
    unfold C4 e4 at hC4
    have g0 : 0 < enR0 F (th x) * (1 - lam x) - 1 + th x + ((1 - lam x) + enKa x) / D4 x := by
      have : ys F * (enR0 F (th x) * (1 - lam x) - 1 + th x + ((1 - lam x) + enKa x) / D4 x) =
          (1 - lam x) - ys F * ((1 - th x) - ((1 - lam x) + K4 x / F4 x) / D4 x) := by
        unfold enKa; linear_combination (1 - lam x) * hr0ys
      exact pos_of_mul_pos_right (this.symm ▸ hC4) hys.le
    have hrθ' : enR0 F (th x) * ⟪F.N 3, WallEdges.Wv x⟫ = ⟪F.N 3, x 0 - x 2⟫ - th x * ⟪F.N 3, x 6 - x 2⟫ := by
      unfold enR0; field_simp
    have sl : ⟪F.N 3, WallEdges.Wv x⟫ * ((enR0 F τ * (1 - lam x) - 1 + τ) - (enR0 F (th x) * (1 - lam x) - 1 + th x)) =
        (τ - th x) * (⟪F.N 3, x 0 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫) := by
      linear_combination (1 - lam x) * hrω - (1 - lam x) * hrθ' + (τ - th x) * hω
    have hd : 0 ≤ (enR0 F τ * (1 - lam x) - 1 + τ) - (enR0 F (th x) * (1 - lam x) - 1 + th x) := by
      have h0 : 0 ≤ ⟪F.N 3, WallEdges.Wv x⟫ * ((enR0 F τ * (1 - lam x) - 1 + τ) -
          (enR0 F (th x) * (1 - lam x) - 1 + th x)) := by
        rw [sl]; exact mul_nonneg (sub_nonneg.2 hτθ.le) (sub_nonneg.2 hαε.le)
      exact nonneg_of_mul_nonneg_right h0 hω0
    linarith only [hd, g0]
  exact enSplit W hV hτ0 hτ1 hp hAB h6 h8 z25 z15 z05 z54 z56

open Filter Topology in
/-- **A57 sec. 1 (endpoint theorem)**: the strict tangent residue with `G4(p), G5(p) >= 0` and the
metric package gives `SplitAny`. -/
theorem enEnd (W : WD x F) (hST : StrictTan x F) (h5p : 0 ≤ G5 x (pp x)) (h4p : 0 ≤ G4 x (pp x))
    (hM : EnMetric x F) : Gen.SplitAny F := by
  obtain ⟨hF0, hθd, hd1, hcap, hz1⟩ := hM
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hδ := W.hδ
  have hP := PP_nonneg (x := x)
  have hQ : 0 < QQ x := W.H.Qp
  have hden : 0 < dlt x + pp x * PP x := by
    rcases (add_nonneg hδ (mul_nonneg hp0.le hP)).lt_or_eq with h | h
    · exact h
    · exfalso
      have hd : dlt x = 0 := by linarith [mul_nonneg hp0.le hP]
      have hpP : pp x * PP x = 0 := by linarith
      have hP0 : PP x = 0 := (mul_eq_zero.1 hpP).resolve_left hp0.ne'
      have g := hST.g5
      unfold G5 at g; rw [hd, hP0] at g; linarith
  have hD5d : D5 x ≤ enD0 x := by
    unfold enD0; rw [le_div_iff₀ hden]; unfold G5 at h5p; linarith
  have hD4d : D4 x ≤ enD0 x := by
    unfold enD0; rw [le_div_iff₀ hden]; unfold G4 at h4p; linarith
  have hXθ : th x < enXe x := by
    have hu : 0 < enU x := div_pos (B5_pos F W.H.hS W.H.hhp W.H.hwall) (F5_pos F W.H.hhp)
    have hD5 : 0 < D5 x := div_pos (L5_pos F W.H.hhp W.H.hwall) (F5_pos F W.H.hhp)
    have : lam x < enX6 x := by
      unfold enX6; have := div_pos (mul_pos hu W.H.lamp) hD5; linarith
    exact lt_min (th_lt W) (by linarith [hST.hlt])
  have hc : Continuous (fun τ => enFF F (enD0 x) τ) := by unfold enFF enR0; fun_prop
  have e1 : ∀ᶠ τ in 𝓝[<] (enXe x), 0 < enFF F (enD0 x) τ :=
    nhdsWithin_le_nhds ((hc.tendsto _).eventually (lt_mem_nhds hF0))
  have e2 : ∀ᶠ τ in 𝓝[<] (enXe x), th x < τ := nhdsWithin_le_nhds (lt_mem_nhds hXθ)
  have e3 : ∀ᶠ τ in 𝓝[<] (enXe x), τ < enXe x := eventually_nhdsWithin_of_forall (fun _ h => h)
  obtain ⟨τ, a1, a2, a3⟩ := (e1.and (e2.and e3)).exists
  exact enEnd_at W hST hD5d hD4d hθd hd1 hcap hz1 a2 (lt_of_lt_of_le a3 (min_le_left _ _))
    (lt_of_lt_of_le a3 (min_le_right _ _)) a1

/-- the endpoint theorem under the `WallN2Edges` domain: contradiction. -/
theorem en_false {s t : ℝ} (h : N2Hyp x F s t) (hC : Cover11 (B5 x) (B4 x) (pp x) (ys F))
    (hST : StrictTan x F) (hM : EnMetric x F) : False := by
  have W := wd_of psiPos h
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have g5 := good_side (c := lam x) (e := e5 x) (Q' := QQ x - D5 x * dlt x) (S := D5 x * PP x - dlt x)
    (q5_pos W) W.H.lamp hp0 hST.hp.le (by have := hST.c5; unfold C5 at this; linarith)
    (fun y hy hyp => (hC.avoid y hy hyp (hyp.trans hST.hp)).1)
  have g4 := good_side (c := 1 - lam x) (e := e4 x) (Q' := QQ x - D4 x * dlt x) (S := D4 x * PP x - dlt x)
    (q4_pos W) (by linarith [W.H.lam1]) hp0 hST.hp.le (by have := hST.c4; unfold C4 at this; linarith)
    (fun y hy hyp => (hC.avoid y hy hyp (hyp.trans hST.hp)).2)
  have h5p : 0 ≤ G5 x (pp x) := by unfold G5; linarith
  have h4p : 0 ≤ G4 x (pp x) := by unfold G4; linarith
  exact h.1.2.1.1.2.2.2.2.1 (enEnd W hST h5p h4p hM)

/-! ## the metric package: `d0 <= L <= 1`, `θ d0 <= h` (A57 (7)/(8)), the cap (10), `z2 >= z1` at `1` -/

/-- `l0 = -B·J0` -/
noncomputable def enL0 (x : Fin 7 → ℝ³) : ℝ := -⟪Jv x, x 2 - x 1⟫
/-- `W·B` -/
noncomputable def enWB (x : Fin 7 → ℝ³) : ℝ := ⟪WallEdges.Wv x, x 2 - x 1⟫

theorem en_Tp (F : S0xFac 9 s0x_S24 x) : Tv x (pp x) =
    (mm x + pp x * (1 - th x)) • (x 2 - x 1) + (hh x + pp x * th x) • (x 6 - x 1) := by
  unfold Tv sT sJ; rw [Wv_rep F]; unfold pp; module

theorem en_TvJ (y : ℝ) : Tv x y = WallEdges.Wv x - y • Jv x := rfl

theorem en_JC (F : S0xFac 9 s0x_S24 x) : ⟪Jv x, x 6 - x 1⟫ = ⟪Jv x, x 2 - x 1⟫ := by
  have h : ⟪Jv x, x 6 - x 2⟫ = 0 := (gram F).J_E
  rw [show x 6 - x 1 = (x 6 - x 2) + (x 2 - x 1) by abel, inner_add_right, h, zero_add]

theorem en_WC (F : S0xFac 9 s0x_S24 x) : ⟪WallEdges.Wv x, x 6 - x 1⟫ = enWB x := by
  rw [show x 6 - x 1 = (x 6 - x 2) + (x 2 - x 1) by abel, inner_add_right, hWE F, zero_add]; rfl

theorem en_dP (F : S0xFac 9 s0x_S24 x) : dlt x + pp x * PP x = (pp x + mm x + hh x) * enL0 x := by
  have a : ⟪Jv x, WallEdges.Wv x⟫ = -dlt x := (gram F).J_W
  have h1 : ⟪Jv x, Tv x (pp x)⟫ = -dlt x - pp x * PP x := by
    rw [en_TvJ, inner_sub_right, real_inner_smul_right, a]; unfold PP; ring
  rw [en_Tp F, inner_add_right, real_inner_smul_right, real_inner_smul_right, en_JC F] at h1
  unfold enL0; linear_combination h1

theorem en_QP (F : S0xFac 9 s0x_S24 x) : QQ x + pp x * dlt x = (pp x + mm x + hh x) * enWB x := by
  have a : ⟪WallEdges.Wv x, Jv x⟫ = -dlt x := (gram F).W_J
  have h1 : ⟪WallEdges.Wv x, Tv x (pp x)⟫ = QQ x + pp x * dlt x := by
    rw [en_TvJ, inner_sub_right, real_inner_smul_right, a]; unfold QQ; ring
  rw [en_Tp F, inner_add_right, real_inner_smul_right, real_inner_smul_right, en_WC F] at h1
  unfold enWB at *; linear_combination -h1

/-- `L l0 - W·B = -A·T(p)` -/
theorem en_LW (F : S0xFac 9 s0x_S24 x) :
    (mm x + hh x) * enL0 x - enWB x = -⟪x 0 - x 1, Tv x (pp x)⟫ := by
  have a : ⟪Jv x, WallEdges.Wv x⟫ = -dlt x := (gram F).J_W
  have e2 : mm x • (x 2 - x 1) + hh x • (x 6 - x 1) = WallEdges.Wv x - pp x • (x 0 - x 1) := by
    rw [Wv_rep F]; unfold pp; abel
  have e1 : (mm x + hh x) * enL0 x = -⟪Jv x, mm x • (x 2 - x 1) + hh x • (x 6 - x 1)⟫ := by
    unfold enL0; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, en_JC F]; ring
  rw [e1, e2, inner_sub_right (Jv x) (WallEdges.Wv x) (pp x • (x 0 - x 1)), real_inner_smul_right, a, en_TvJ,
    inner_sub_right (x 0 - x 1) (WallEdges.Wv x) (pp x • Jv x), real_inner_smul_right,
    real_inner_comm (Jv x) (x 0 - x 1)]
  have e4 : dlt x = -⟪x 0 - x 1, WallEdges.Wv x⟫ + enWB x := by
    unfold dlt enWB
    rw [show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by abel, inner_sub_left, real_inner_comm (x 2 - x 1)]
    ring
  rw [e4]; ring

/-- pure Gram algebra for `θ d0 <= h` (A57 (8), third line) -/
theorem en_algb (ab ac bc X Y p m h θ : ℝ) (hWE : p * ac + m * bc + h * Y = p * ab + m * X + h * bc)
    (hθ : θ * (Y - 2 * bc + X) = ac - bc - ab + X) :
    (Y - 2 * bc + X) * (h * (-(ab - X) + θ * (bc - X)) - θ * (p * ab + m * X + h * bc)) =
      (p + m + h) * ((X - bc) * (-ac) + (ac - ab) * (-bc)) := by
  linear_combination (h * (bc - X) - (p * ab + m * X + h * bc)) * hθ + (X - ab) * hWE

section metric
variable {s t : ℝ} (h : N2Hyp x F s t) (hST : StrictTan x F)
include h hST

theorem en_l0_pos : 0 < enL0 x := by
  have W := wd_of psiPos h
  have hδ := W.hδ
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hZ : 0 < pp x + mm x + hh x := by linarith [mm_pos F W.H.hO W.H.hR, W.H.hhp]
  have hden : 0 < dlt x + pp x * PP x := by
    rcases (add_nonneg W.hδ (mul_nonneg hp0.le (PP_nonneg (x := x)))).lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have hd : dlt x = 0 := by linarith [mul_nonneg hp0.le (PP_nonneg (x := x))]
      have hpP : pp x * PP x = 0 := by linarith
      have hP0 : PP x = 0 := (mul_eq_zero.1 hpP).resolve_left hp0.ne'
      have g := hST.g5
      have hQ : 0 < QQ x := W.H.Qp
      unfold G5 at g; rw [hd, hP0] at g; linarith
  rw [en_dP F] at hden
  exact pos_of_mul_pos_right hden hZ.le

theorem en_d0l0 : enD0 x * enL0 x = enWB x := by
  have W := wd_of psiPos h
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hZ : 0 < pp x + mm x + hh x := by linarith [mm_pos F W.H.hO W.H.hR, W.H.hhp]
  have hl := en_l0_pos h hST
  unfold enD0; rw [en_QP F, en_dP F]; field_simp

/-- `d0 <= 1` (A57 (7): `d0 <= L <= 1`) -/
theorem en_d1 : enD0 x ≤ 1 := by
  have W := wd_of psiPos h
  have hl := en_l0_pos h hST
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hO := W.H.hO
  have hθ0 := th_pos W
  have hθ1 := th_lt W
  have hm := mm_pos F W.H.hO W.H.hR
  have hhp := W.H.hhp
  have hLW := en_LW F
  rw [en_Tp F, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hLW
  have hWB : enWB x ≤ (mm x + hh x) * enL0 x := by
    nlinarith [mul_nonneg (by nlinarith : (0:ℝ) ≤ mm x + pp x * (1 - th x)) (neg_nonneg.2 hO.1),
      mul_nonneg (by nlinarith : (0:ℝ) ≤ hh x + pp x * th x) (neg_nonneg.2 hO.2.1)]
  have hL : mm x + hh x ≤ 1 := by
    have := W.H.hq; have := W.H.hr; unfold mm hh; linarith
  have e := en_d0l0 h hST
  nlinarith

/-- `θ d0 <= h` (A57 (7)/(8), uses `i >= j`) -/
theorem en_θd : th x * enD0 x ≤ hh x := by
  have W := wd_of psiPos h
  have hl := en_l0_pos h hST
  have hO := W.H.hO
  have hD := D_pos F
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hZ : 0 < pp x + mm x + hh x := by linarith [mm_pos F W.H.hO W.H.hR, W.H.hhp]
  have e := en_d0l0 h hST
  -- Gram scalars
  have hWB : enWB x = pp x * ⟪x 0 - x 1, x 2 - x 1⟫ + mm x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      hh x * ⟪x 6 - x 1, x 2 - x 1⟫ := by
    unfold enWB; rw [Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hWC : pp x * ⟪x 0 - x 1, x 6 - x 1⟫ + mm x * ⟪x 2 - x 1, x 6 - x 1⟫ + hh x * ⟪x 6 - x 1, x 6 - x 1⟫ =
      enWB x := by
    rw [← en_WC F, Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hcb : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have hE : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  have hA2 : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
  have gD : ∀ C B : ℝ³, ⟪C - B, C - B⟫ = ⟪C, C⟫ - 2 * ⟪B, C⟫ + ⟪B, B⟫ := by
    intro C B; simp only [inner_sub_left, inner_sub_right]; rw [real_inner_comm B C]; ring
  have gχ : ∀ A B C : ℝ³, ⟪C - B, A - B⟫ = ⟪A, C⟫ - ⟪B, C⟫ - ⟪A, B⟫ + ⟪B, B⟫ := by
    intro A B C; simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm A C, real_inner_comm B C, real_inner_comm A B]; ring
  have gl : ∀ (A B C : ℝ³) (θ : ℝ), -⟪(A - B) - θ • (C - B), B⟫ = -(⟪A, B⟫ - ⟪B, B⟫) + θ * (⟪B, C⟫ - ⟪B, B⟫) := by
    intro A B C θ; simp only [inner_sub_left, real_inner_smul_left]; rw [real_inner_comm B C]; ring
  have hDD : DD x = ⟪x 6 - x 1, x 6 - x 1⟫ - 2 * ⟪x 2 - x 1, x 6 - x 1⟫ + ⟪x 2 - x 1, x 2 - x 1⟫ := by
    unfold DD; rw [hE]; exact gD _ _
  have hχ : chi x = ⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ +
      ⟪x 2 - x 1, x 2 - x 1⟫ := by
    unfold chi; rw [hE, hA2]; exact gχ _ _ _
  have hl0 : enL0 x = -(⟪x 0 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫) +
      th x * (⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫) := by
    unfold enL0 Jv sJ; rw [hE, hA2]; exact gl _ _ _ _
  have hθ : th x * DD x = chi x := (gram F).hθ
  rw [hDD, hχ] at hθ
  have key := en_algb ⟪x 0 - x 1, x 2 - x 1⟫ ⟪x 0 - x 1, x 6 - x 1⟫ ⟪x 2 - x 1, x 6 - x 1⟫
    ⟪x 2 - x 1, x 2 - x 1⟫ ⟪x 6 - x 1, x 6 - x 1⟫ (pp x) (mm x) (hh x) (th x)
    (by rw [hWC, hWB, hcb]) hθ
  rw [← hl0, ← hcb, ← hWB, hcb, ← hDD] at key
  have hX : 0 ≤ ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_nonneg
  have hij := hST.hij
  have hΔ : ⟪x 0 - x 1, x 6 - x 2⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ := by
    rw [hE, inner_sub_right]
  have hpos : 0 ≤ (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫) * (-⟪x 0 - x 1, x 6 - x 1⟫) +
      (⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) * (-⟪x 2 - x 1, x 6 - x 1⟫) := by
    have := hO.2.2
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫)
      (neg_nonneg.2 hO.2.1), mul_nonneg (by linarith : (0:ℝ) ≤ ⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫)
      (neg_nonneg.2 hO.2.2)]
  have h2 : 0 ≤ DD x * (hh x * enL0 x - th x * enWB x) := by rw [key]; exact mul_nonneg hZ.le hpos
  have h3 : 0 ≤ hh x * enL0 x - th x * enWB x := by
    have hD' : 0 < DD x := by unfold DD; exact hD
    by_contra hc; push Not at hc; nlinarith [mul_neg_of_pos_of_neg hD' hc]
  rw [← e] at h3
  have h4 : 0 ≤ enL0 x * (hh x - th x * enD0 x) := by
    have : enL0 x * (hh x - th x * enD0 x) = hh x * enL0 x - th x * (enD0 x * enL0 x) := by ring
    rw [this]; exact h3
  have h5 : 0 ≤ hh x - th x * enD0 x := by
    by_contra hc; push Not at hc; nlinarith [mul_neg_of_pos_of_neg hl hc]
  linarith

end metric

/-- the remaining metric inequality (A57 (13)): `F(d0, Xend) > 0` on the strict tangent residue -/
def EnF0 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), N2Hyp x F s t →
  Cover11 (B5 x) (B4 x) (pp x) (ys F) → StrictTan x F → 0 < enFF F (enD0 x) (enXe x)

/-- what is left of `A54.ResB` outside the strict tangent residue (`V > U`, `i >= j`, `λ > θ`) -/
def ResRefl : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), N2Hyp x F s t →
  Cover11 (B5 x) (B4 x) (pp x) (ys F) →
  Residue12 (QQ x) (dlt x) (PP x) (pp x) (ys F) (D5 x) (lam x) (e5 x) (D4 x) (1 - lam x) (e4 x) →
  ¬ StrictTan x F → False


set_option maxHeartbeats 1000000 in
open Minimality.FootView012 in
/-- the A57 cap (10): `R(1+μ) <= p+m-hμ`, with `μ >= 0`, `-B·C <= μ B·B` (A8 package (2): `h012(x4) >= 1`) -/
theorem en_capR {s t : ℝ} (h : N2Hyp x F s t) :
    0 ≤ mu012 x ∧ -Gm x 1 2 ≤ mu012 x * Gm x 1 1 ∧
      enRR x * (1 + mu012 x) ≤ pp x + mm x - hh x * mu012 x := by
  have W := wd_of psiPos h
  have hO := W.H.hO
  obtain ⟨-, h4, -, -⟩ := Minimality.A8.pkg2 h.1 h.2.2.1
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := rfl
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  have nA1 : ⟪F.N 1, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub 1 0 1, F.zero 1 0 (by decide), F.zero 1 1 (by decide)]; ring
  have nB1 : ⟪F.N 1, x 2 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 1 2 1, F.zero 1 1 (by decide)]; linarith [F.neg 1 2 (by decide)]
  have nA5 : ⟪F.N 5, x 0 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 5 0 1, F.zero 5 1 (by decide)]; linarith [F.neg 5 0 (by decide)]
  have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nA5 (by rw [h0, inner_zero_right]))
  have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nB1 (by rw [h0, inner_zero_right]))
  have cAB := cs_strict nA1 nB1 hg
  have hMp : 0 < Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 := by rw [g00, g11, g01]; linarith
  have hM : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact hMp.ne'
  rw [h012_eq F hM 4] at h4
  obtain ⟨y0, y1, y2⟩ := TailK1aClose.yf_obl F 4
  rw [y0, y1, y2] at h4
  have hμM : mu012 x * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) =
      (Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2) := by
    rw [mu012_eq x]; field_simp
    exact mul_div_cancel_right₀ _ (by intro h0; nlinarith [hMp])
  have i0 : 0 ≤ -Gm x 0 1 := by rw [g01]; linarith [hO.1]
  have j0 : 0 ≤ -Gm x 0 2 := by rw [g02]; linarith [hO.2.1]
  have k0 : 0 ≤ -Gm x 1 2 := by rw [g12]; linarith [hO.2.2]
  have hX' : 0 < Gm x 1 1 := by rw [g11]; exact hX
  have hg' : 0 < Gm x 0 0 := by rw [g00]; exact hg
  have hnum : 0 ≤ (Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2) :=
    add_nonneg (mul_nonneg (by linarith) j0) (mul_nonneg (by linarith) k0)
  have hμ0 : 0 ≤ mu012 x := by
    rw [mu012_eq x]; exact div_nonneg hnum hMp.le
  have hμX : -Gm x 1 2 ≤ mu012 x * Gm x 1 1 := by
    have e : (mu012 x * Gm x 1 1 + Gm x 1 2) * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) =
        (Gm x 1 1 - Gm x 0 1) * (Gm x 1 1 * (-Gm x 0 2) + (-Gm x 0 1) * (-Gm x 1 2)) := by
      linear_combination Gm x 1 1 * hμM
    have h0 : 0 ≤ (mu012 x * Gm x 1 1 + Gm x 1 2) * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) := by
      rw [e]; exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg hX'.le j0) (mul_nonneg i0 k0))
    have h1 : 0 ≤ mu012 x * Gm x 1 1 + Gm x 1 2 := by
      by_contra hc; push Not at hc; linarith [mul_neg_of_neg_of_pos hc hMp]
    linarith
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hm := mm_pos F W.H.hO W.H.hR
  have hhp := W.H.hhp
  have hF4 := F4_pos F W.H.hO W.H.hR W.H.hC
  have hZ : 0 < pp x + mm x + hh x := by linarith
  have hF4Z : F4 x * (pp x + mm x + hh x) = oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1 := by
    unfold F4 pp; unfold pp at hZ; field_simp
  have hR4 : F4 x * enRR x = 1 - (oblX0 x 4 - pp x * F4 x) + (mm x * F4 x - oblX2 x 4) := by
    unfold enRR enV4 enKa L4 K4 pp; field_simp
  have capF : F4 x * (pp x + mm x - enRR x - mu012 x * (hh x + enRR x)) =
      (oblX0 x 4 + oblX2 x 4) - oblX6 x 4 * mu012 x - 1 := by
    linear_combination (-(1 + mu012 x)) * hR4 - mu012 x * hF4Z
  have hc0 : 0 ≤ pp x + mm x - enRR x - mu012 x * (hh x + enRR x) := by
    have : 0 ≤ F4 x * (pp x + mm x - enRR x - mu012 x * (hh x + enRR x)) := by rw [capF]; linarith
    by_contra hc; push Not at hc; linarith [mul_neg_of_pos_of_neg hF4 hc]
  refine ⟨hμ0, hμX, ?_⟩
  have : enRR x * (1 + mu012 x) - (pp x + mm x - hh x * mu012 x) =
      -(pp x + mm x - enRR x - mu012 x * (hh x + enRR x)) := by ring
  linarith

/-- `R r0(1) >= 1` (from `κ >= 0`) -/
theorem en_Rr (W : WD x F) : 1 ≤ enRR x * enR0 F 1 := by
  have hα := en_a3 F
  have hω0 := nW3 F W.H.hS
  have hRa := en_Ra W
  have hF4 := F4_pos F W.H.hO W.H.hR W.H.hC
  have hKa : 0 ≤ enKa x := div_nonneg (K4_nonneg F W.H.hO W.H.hR W.H.hC W.H.h4) hF4.le
  have hr1 : enR0 F 1 * ⟪F.N 3, WallEdges.Wv x⟫ = ⟪F.N 3, x 0 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫ := by
    unfold enR0; field_simp
  have e : ⟪F.N 3, WallEdges.Wv x⟫ * (enRR x * enR0 F 1 - 1) = enKa x * ⟪F.N 3, x 0 - x 2⟫ := by
    linear_combination enRR x * hr1 + hRa
  have h0 : ⟪F.N 3, WallEdges.Wv x⟫ * 0 ≤ ⟪F.N 3, WallEdges.Wv x⟫ * (enRR x * enR0 F 1 - 1) := by
    rw [mul_zero, e]; exact mul_nonneg hKa hα.le
  linarith [le_of_mul_le_mul_left h0 hω0]

set_option maxHeartbeats 1000000 in
open Minimality.FootView012 in
/-- **the cap (10) and `z2 >= z1` at `τ = 1`** (A57 sec. 1b/1d) -/
theorem en_cap {s t : ℝ} (h : N2Hyp x F s t) (hST : StrictTan x F) :
    1 ≤ (pp x + mm x) * enR0 F 1 ∧ 0 ≤ ⟪x 2 - x 1, enT F 1⟫ := by
  have W := wd_of psiPos h
  have hO := W.H.hO
  obtain ⟨hμ0, hμX, capR⟩ := en_capR h
  have hRr := en_Rr W
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hhp := W.H.hhp
  have hr1p : 0 < enR0 F 1 := enR0_pos W zero_le_one le_rfl
  have hRp : 0 < enRR x := by
    by_contra hc; push Not at hc; nlinarith [mul_nonpos_of_nonpos_of_nonneg hc hr1p.le]
  have hRm : enRR x ≤ pp x + mm x := by
    have := mul_nonneg hμ0 (add_pos hhp hRp).le
    have e : enRR x * (1 + mu012 x) = enRR x + mu012 x * enRR x := by ring
    nlinarith
  refine ⟨le_trans hRr (mul_le_mul_of_nonneg_right hRm hr1p.le), ?_⟩
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  have i0 : 0 ≤ -Gm x 0 1 := by rw [g01]; linarith [hO.1]
  have k0 : 0 ≤ -Gm x 1 2 := by rw [g12]; linarith [hO.2.2]
  have hX' : 0 ≤ Gm x 1 1 := by rw [g11]; exact real_inner_self_nonneg
  have hθ0 := th_pos W
  have hθ1 := th_lt W
  have hrθ := en_r0_anti hST.hV W hθ1.le
  have hr0ys := en_r0θ W
  have hpr : pp x * enR0 F 1 < 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hrθ hp0.le, mul_lt_mul_of_pos_right hST.hp (enR0_pos W hθ0.le hθ1.le)]
  have e : ⟪x 2 - x 1, enT F 1⟫ = (pp x * enR0 F 1 - 1) * Gm x 0 1 + (mm x * enR0 F 1 + 1 - 1) * Gm x 1 1 +
      (hh x * enR0 F 1 + 1) * Gm x 1 2 := by
    rw [en_coord F 1, g01, g11, g12]; simp only [inner_add_right, real_inner_smul_right]
    rw [real_inner_comm (x 2 - x 1) (x 0 - x 1)]
  rw [e]
  have c1 : 0 ≤ mm x - (enRR x - pp x + (enRR x + hh x) * mu012 x) := by
    have : enRR x * (1 + mu012 x) - (pp x + mm x - hh x * mu012 x) =
      -(mm x - (enRR x - pp x + (enRR x + hh x) * mu012 x)) := by ring
    linarith
  have t1 := mul_nonneg (sub_nonneg.2 hpr.le) i0
  have t2 := mul_nonneg (mul_nonneg hr1p.le hX') c1
  have t3 := mul_nonneg (by linarith : (0:ℝ) ≤ enRR x * enR0 F 1 - pp x * enR0 F 1) hX'
  have t4 := mul_nonneg (mul_nonneg (add_pos hRp hhp).le hr1p.le) (by linarith : (0:ℝ) ≤ mu012 x * Gm x 1 1 + Gm x 1 2)
  have t5 := mul_nonneg (sub_nonneg.2 hRr) k0
  have key : (pp x * enR0 F 1 - 1) * Gm x 0 1 + (mm x * enR0 F 1 + 1 - 1) * Gm x 1 1 +
      (hh x * enR0 F 1 + 1) * Gm x 1 2 =
      (1 - pp x * enR0 F 1) * (-Gm x 0 1) + enR0 F 1 * Gm x 1 1 * (mm x - (enRR x - pp x + (enRR x + hh x) * mu012 x)) +
      (enRR x * enR0 F 1 - pp x * enR0 F 1) * Gm x 1 1 +
      (enRR x + hh x) * enR0 F 1 * (mu012 x * Gm x 1 1 + Gm x 1 2) + (enRR x * enR0 F 1 - 1) * (-Gm x 1 2) := by ring
  rw [key]; linarith

/-- `G5(p), G4(p) >= 0` from Cover11 and the strict tangent residue (A47 `good_side`) -/
theorem en_Gp {s t : ℝ} (h : N2Hyp x F s t) (hC : Cover11 (B5 x) (B4 x) (pp x) (ys F)) (hST : StrictTan x F) :
    0 ≤ G5 x (pp x) ∧ 0 ≤ G4 x (pp x) := by
  have W := wd_of psiPos h
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have g5 := good_side (c := lam x) (e := e5 x) (Q' := QQ x - D5 x * dlt x) (S := D5 x * PP x - dlt x)
    (q5_pos W) W.H.lamp hp0 hST.hp.le (by have := hST.c5; unfold C5 at this; linarith)
    (fun y hy hyp => (hC.avoid y hy hyp (hyp.trans hST.hp)).1)
  have g4 := good_side (c := 1 - lam x) (e := e4 x) (Q' := QQ x - D4 x * dlt x) (S := D4 x * PP x - dlt x)
    (q4_pos W) (by linarith [W.H.lam1]) hp0 hST.hp.le (by have := hST.c4; unfold C4 at this; linarith)
    (fun y hy hyp => (hC.avoid y hy hyp (hyp.trans hST.hp)).2)
  exact ⟨by unfold G5; linarith, by unfold G4; linarith⟩

set_option maxHeartbeats 1000000 in
/-- **A57 sec. 1b, case `x6 < 1`**: `F(d0, x6) > 0`. -/
theorem en_F0_lt {s t : ℝ} (h : N2Hyp x F s t) (hC : Cover11 (B5 x) (B4 x) (pp x) (ys F))
    (hST : StrictTan x F) (hx6 : enX6 x < 1) : 0 < enFF F (enD0 x) (enXe x) := by
  have W := wd_of psiPos h
  have hXe : enXe x = enX6 x := min_eq_right hx6.le
  rw [hXe]
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hys := ys_pos W
  have hθ0 := th_pos W
  have hθ1 := th_lt W
  have hF5 := F5_pos F W.H.hhp
  have hL5 := L5_pos F W.H.hhp W.H.hwall
  have hB5 := B5_pos F W.H.hS W.H.hhp W.H.hwall
  have hD5 : 0 < D5 x := div_pos hL5 hF5
  have hu : 0 < enU x := div_pos hB5 hF5
  have hlam := W.H.lamp
  have hlam1 := W.H.lam1
  have hP := PP_nonneg (x := x)
  have hδ := W.hδ
  have hQ : 0 < QQ x := W.H.Qp
  have hD := D_pos F
  have hl := en_l0_pos h hST
  have hZ : 0 < pp x + mm x + hh x := by linarith [mm_pos F W.H.hO W.H.hR, W.H.hhp]
  have hden : 0 < dlt x + pp x * PP x := by rw [en_dP F]; exact mul_pos hZ hl
  obtain ⟨h5p, -⟩ := en_Gp h hC hST
  have hD5d : D5 x ≤ enD0 x := by
    unfold enD0; rw [le_div_iff₀ hden]; unfold G5 at h5p; linarith
  have hd1 := en_d1 h hST
  have hd0 : 0 < enD0 x := lt_of_lt_of_le hD5 hD5d
  have hcap := (en_cap h hST).1
  have hα := en_a3 F
  have hαε := en_a3e F
  have hV := hST.hV
  have hω := en_om F
  have hua := en_ua W
  have hω0 := nW3 F W.H.hS
  have hr1 : enR0 F 1 * ⟪F.N 3, WallEdges.Wv x⟫ = ⟪F.N 3, x 0 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫ := by
    unfold enR0; field_simp
  have hr1p : 0 < enR0 F 1 := enR0_pos W zero_le_one le_rfl
  have hr1le : enR0 F 1 ≤ 1 := by
    by_contra hc; push Not at hc
    nlinarith [mul_lt_mul_of_pos_right hc hω0, mul_pos (sub_pos.2 hlam1) hV]
  have hx6θ : th x < enX6 x := by
    unfold enX6; have := div_pos (mul_pos hu hlam) hD5; linarith [hST.hlt]
  have hr6 := en_r0_anti hV W hx6.le
  have hd0D : enD0 x * (dlt x + pp x * PP x) = QQ x + pp x * dlt x := by unfold enD0; field_simp
  -- `S0 = d0 P - δ > 0`
  have hS0 : 0 < enD0 x * PP x - dlt x := by
    have g := hST.g5; unfold G5 at g h5p
    have : 0 < (ys F - pp x) * (D5 x * PP x - dlt x) := by nlinarith
    have := pos_of_mul_pos_right this (sub_pos.2 hST.hp).le
    nlinarith [mul_le_mul_of_nonneg_right hD5d hP]
  -- EdgeHyp: `Q + u δ <= u λ χ`
  have hE := h.2.2.2.2.2.2.2.2
  have hχ : 0 < chi x := hE.2.2.2.1
  have hedge : QQ x + enU x * dlt x ≤ enU x * lam x * chi x := by
    have e1 := hE.2.2.2.2.1
    have eN : x 5 - x 0 = F5 x • WallEdges.Wv x + (L5 x - 1) • (x 0 - x 2) := by
      have := id3 F W.H.hhp W.H.hwall
      rw [show x 5 - x 0 = (x 5 - x 2) - (x 0 - x 2) by abel, this]; module
    have e3 : x 3 - x 2 = WallEdges.Wv x + lam x • (x 6 - x 2) := by unfold WallEdges.Wv; abel
    rw [eN, e3] at e1
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at e1
    rw [hWE F, haW x, (gram F).hAE] at e1
    have hq : ⟪WallEdges.Wv x, WallEdges.Wv x⟫ = QQ x := rfl
    rw [hq] at e1
    have hFu : F5 x * enU x = 1 - L5 x := by unfold enU; field_simp
    have e2 : F5 x * (QQ x + enU x * dlt x - enU x * lam x * chi x) =
        F5 x * QQ x + (1 - L5 x) * dlt x - lam x * ((1 - L5 x) * chi x) := by rw [← hFu]; ring
    by_contra hc; push Not at hc
    have := mul_pos hF5 (sub_pos.2 hc)
    linarith
  -- `λ r1 < η`
  have hm := mm_pos F W.H.hO W.H.hR
  have hml : mm x ≤ lam x := by have := W.H.hq; unfold mm; linarith
  have hul : enU x * lam x < 1 - lam x := by
    have h6 : enU x * lam x / D5 x < 1 - lam x := by unfold enX6 at hx6; linarith
    rw [div_lt_iff₀ hD5] at h6
    nlinarith [mul_le_mul_of_nonneg_left hD5d (by linarith : (0:ℝ) ≤ 1 - lam x)]
  have hlr : lam x * enR0 F 1 < 1 - lam x := by
    have e : enU x * (lam x * enR0 F 1) * ⟪F.N 3, x 0 - x 2⟫ = (enU x - (1 - lam x)) * ⟪F.N 3, x 0 - x 2⟫ := by
      linear_combination lam x * hr1 + (lam x * enR0 F 1 - 1) * hua - hω
    have e' : enU x * (lam x * enR0 F 1) = enU x - (1 - lam x) := by
      have := mul_right_cancel₀ hα.ne' e; linarith
    nlinarith
  have hpr : 1 - pp x * enR0 F 1 ≤ pp x := by
    nlinarith [mul_le_mul_of_nonneg_right hml hr1p.le, mul_le_mul_of_nonneg_left hr1le hp0.le,
      mul_le_mul_of_nonneg_left hr1le hlam.le]
  -- the chain
  have hFF : enFF F (enD0 x) (enX6 x) =
      -(1 - pp x * enR0 F (enX6 x)) * (enD0 x * PP x - dlt x) + enD0 x * chi x * (enX6 x - th x) := by
    unfold enFF; rw [← (gram F).hθ]; linear_combination -enR0 F (enX6 x) * hd0D
  rw [hFF]
  have c1 : (1 - pp x * enR0 F (enX6 x)) * (enD0 x * PP x - dlt x) ≤
      pp x * (enD0 x * PP x - dlt x) := by
    nlinarith [mul_le_mul_of_nonneg_left hr6 hp0.le]
  have c2 : pp x * (enD0 x * PP x - dlt x) ≤ enU x * lam x * chi x := by
    nlinarith [mul_nonneg hd0.le hδ, mul_nonneg hu.le hδ]
  have c3 : enU x * lam x < enD0 x * (enX6 x - th x) := by
    have : enU x * lam x / D5 x < enX6 x - th x := by unfold enX6; linarith [hST.hlt]
    rw [div_lt_iff₀ hD5] at this
    nlinarith [mul_le_mul_of_nonneg_left hD5d (by linarith : (0:ℝ) ≤ enX6 x - th x)]
  nlinarith [mul_lt_mul_of_pos_right c3 hχ]

/-- the remaining metric inequality (A57 (13), case `x6 >= 1`): `F(d0, 1) > 0` -/
def EnF1 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), N2Hyp x F s t →
  Cover11 (B5 x) (B4 x) (pp x) (ys F) → StrictTan x F → 1 ≤ enX6 x → 0 < enFF F (enD0 x) 1

theorem enF0_of (h1 : EnF1) : EnF0 := by
  intro x F s t h hC hST
  rcases lt_or_ge (enX6 x) 1 with hx | hx
  · exact en_F0_lt h hC hST hx
  · have : enXe x = 1 := min_eq_left hx
    rw [this]; exact h1 x F s t h hC hST hx

/-- **A54.ResB** from the reflected residue and the one remaining metric inequality -/
theorem resB_of (h1 : EnF1) (hR : ResRefl) : ResB := by
  intro x F s t h hC h12
  by_cases hS : StrictTan x F
  · exact en_false h hC hS ⟨enF0_of h1 x F s t h hC hS, en_θd h hS, en_d1 h hS, en_cap h hS⟩
  · exact hR x F s t h hC h12 hS

/-- A57 (7), third bound: `m(u-h) <= p σ d0` (Astra: reflected cap `A47.u_le` + identity (9)). -/
def En7c : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), N2Hyp x F s t →
  Cover11 (B5 x) (B4 x) (pp x) (ys F) → StrictTan x F →
  mm x * (enU x - hh x) ≤ pp x * (1 - th x) * enD0 x

/-- the equality configuration of the A57 chain at `x = 1` (Astra A57: forces `κ = 0`, `μ = 0`,
`j = k = 0`, then contradicts EdgeHyp (2)) -/
def EnEq : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), N2Hyp x F s t →
  Cover11 (B5 x) (B4 x) (pp x) (ys F) → StrictTan x F →
  dlt x = 0 → QQ x = enU x * lam x * chi x → hh x = 1 - lam x →
  mm x * enR0 F 1 = 1 - pp x * enR0 F 1 → mm x * (enU x - hh x) = pp x * (1 - th x) * enD0 x → False

set_option maxHeartbeats 1000000 in
/-- **A57 sec. 1b, case `x = 1`**: `F(d0, 1) > 0` from (7c) and the equality exclusion. -/
theorem en_F1 (h7x : mm x * (enU x - hh x) ≤ pp x * (1 - th x) * enD0 x) (hEq : EnEq) {s t : ℝ}
    (h : N2Hyp x F s t)
    (hC : Cover11 (B5 x) (B4 x) (pp x) (ys F)) (hST : StrictTan x F) : 0 < enFF F (enD0 x) 1 := by
  have W := wd_of psiPos h
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hF5 := F5_pos F W.H.hhp
  have hL5 := L5_pos F W.H.hhp W.H.hwall
  have hB5 := B5_pos F W.H.hS W.H.hhp W.H.hwall
  have hD5 : 0 < D5 x := div_pos hL5 hF5
  have hu : 0 < enU x := div_pos hB5 hF5
  have hlam := W.H.lamp
  have hlam1 := W.H.lam1
  have hP := PP_nonneg (x := x)
  have hδ := W.hδ
  have hl := en_l0_pos h hST
  have hZ : 0 < pp x + mm x + hh x := by linarith [mm_pos F W.H.hO W.H.hR, W.H.hhp]
  have hden : 0 < dlt x + pp x * PP x := by rw [en_dP F]; exact mul_pos hZ hl
  obtain ⟨h5p, -⟩ := en_Gp h hC hST
  have hD5d : D5 x ≤ enD0 x := by
    unfold enD0; rw [le_div_iff₀ hden]; unfold G5 at h5p; linarith
  have hd0 : 0 < enD0 x := lt_of_lt_of_le hD5 hD5d
  have hcap := (en_cap h hST).1
  have hα := en_a3 F
  have hω := en_om F
  have hω0 := nW3 F W.H.hS
  have hua := en_ua W
  have hr1 : enR0 F 1 * ⟪F.N 3, WallEdges.Wv x⟫ = ⟪F.N 3, x 0 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫ := by
    unfold enR0; field_simp
  have hr1p : 0 < enR0 F 1 := enR0_pos W zero_le_one le_rfl
  have hθ0 := th_pos W
  have hθ1 := th_lt W
  have hrθ := en_r0_anti hST.hV W hθ1.le
  have hpr : pp x * enR0 F 1 < 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hrθ hp0.le, mul_lt_mul_of_pos_right hST.hp (enR0_pos W hθ0.le hθ1.le),
      en_r0θ W]
  have hd0D : enD0 x * (dlt x + pp x * PP x) = QQ x + pp x * dlt x := by unfold enD0; field_simp
  -- EdgeHyp: `Q + u δ <= u λ χ`
  have hE := h.2.2.2.2.2.2.2.2
  have hχ : 0 < chi x := hE.2.2.2.1
  have hedge : QQ x + enU x * dlt x ≤ enU x * lam x * chi x := by
    have e1 := hE.2.2.2.2.1
    have eN : x 5 - x 0 = F5 x • WallEdges.Wv x + (L5 x - 1) • (x 0 - x 2) := by
      have := id3 F W.H.hhp W.H.hwall
      rw [show x 5 - x 0 = (x 5 - x 2) - (x 0 - x 2) by abel, this]; module
    have e3 : x 3 - x 2 = WallEdges.Wv x + lam x • (x 6 - x 2) := by unfold WallEdges.Wv; abel
    rw [eN, e3] at e1
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at e1
    rw [hWE F, haW x, (gram F).hAE] at e1
    have hq : ⟪WallEdges.Wv x, WallEdges.Wv x⟫ = QQ x := rfl
    rw [hq] at e1
    have hFu : F5 x * enU x = 1 - L5 x := by unfold enU; field_simp
    have e2 : F5 x * (QQ x + enU x * dlt x - enU x * lam x * chi x) =
        F5 x * QQ x + (1 - L5 x) * dlt x - lam x * ((1 - L5 x) * chi x) := by rw [← hFu]; ring
    by_contra hc; push Not at hc
    have := mul_pos hF5 (sub_pos.2 hc)
    linarith
  -- `u λ r1 = u - η`
  have e' : enU x * (lam x * enR0 F 1) = enU x - (1 - lam x) := by
    have e : enU x * (lam x * enR0 F 1) * ⟪F.N 3, x 0 - x 2⟫ = (enU x - (1 - lam x)) * ⟪F.N 3, x 0 - x 2⟫ := by
      linear_combination lam x * hr1 + (lam x * enR0 F 1 - 1) * hua - hω
    exact mul_right_cancel₀ hα.ne' e
  have huη : 1 - lam x < enU x := by nlinarith [mul_pos hu (mul_pos hlam hr1p)]
  have hhη : hh x ≤ 1 - lam x := by have := W.H.hr; unfold hh; linarith
  have hFF : enFF F (enD0 x) 1 =
      -(1 - pp x * enR0 F 1) * (enD0 x * PP x - dlt x) + enD0 x * chi x * (1 - th x) := by
    unfold enFF; rw [← (gram F).hθ]; linear_combination -enR0 F 1 * hd0D
  rw [hFF]
  by_contra hc; push Not at hc
  set a := 1 - pp x * enR0 F 1 with ha_def
  have ha : 0 < a := by rw [ha_def]; linarith
  have hpS : pp x * (enD0 x * PP x - dlt x) = QQ x - enD0 x * dlt x := by linear_combination hd0D
  have X1 : 0 ≤ enU x * lam x * chi x - pp x * (enD0 x * PP x - dlt x) := by
    rw [hpS]; nlinarith [mul_nonneg hd0.le hδ, mul_nonneg hu.le hδ]
  have s1 := mul_nonneg (mul_pos hr1p ha).le X1
  have s2 := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ mm x * enR0 F 1 - a) (by linarith : (0:ℝ) ≤ enU x - (1 - lam x))) hχ.le
  have s3 := mul_nonneg (mul_nonneg (mul_nonneg (mm_pos F W.H.hO W.H.hR).le hr1p.le) (by linarith : (0:ℝ) ≤ (1 - lam x) - hh x)) hχ.le
  have s4 := mul_nonneg (mul_nonneg hr1p.le hχ.le) (sub_nonneg.2 h7x)
  have hsum : enR0 F 1 * a * (enU x * lam x * chi x - pp x * (enD0 x * PP x - dlt x)) +
      (mm x * enR0 F 1 - a) * (enU x - (1 - lam x)) * chi x +
      mm x * enR0 F 1 * ((1 - lam x) - hh x) * chi x +
      enR0 F 1 * chi x * (pp x * (1 - th x) * enD0 x - mm x * (enU x - hh x)) =
      enR0 F 1 * pp x * (enD0 x * chi x * (1 - th x) - a * (enD0 x * PP x - dlt x)) := by
    linear_combination a * chi x * e'
  have hneg : enR0 F 1 * pp x * (enD0 x * chi x * (1 - th x) - a * (enD0 x * PP x - dlt x)) ≤ 0 := by
    have : enD0 x * chi x * (1 - th x) - a * (enD0 x * PP x - dlt x) ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hr1p hp0).le this
  have z1 : enR0 F 1 * a * (enU x * lam x * chi x - pp x * (enD0 x * PP x - dlt x)) = 0 := by linarith
  have z2 : (mm x * enR0 F 1 - a) * (enU x - (1 - lam x)) * chi x = 0 := by linarith
  have z3 : mm x * enR0 F 1 * ((1 - lam x) - hh x) * chi x = 0 := by linarith
  have z4 : enR0 F 1 * chi x * (pp x * (1 - th x) * enD0 x - mm x * (enU x - hh x)) = 0 := by linarith
  have y1 : enU x * lam x * chi x - pp x * (enD0 x * PP x - dlt x) = 0 := by
    rcases mul_eq_zero.1 z1 with h0 | h0
    · exact absurd h0 (mul_pos hr1p ha).ne'
    · exact h0
  rw [hpS] at y1
  have hδ0 : dlt x = 0 := by
    have : (enD0 x + enU x) * dlt x ≤ 0 := by nlinarith
    rcases (mul_nonpos_iff.1 this) with ⟨-, h0⟩ | ⟨h0, -⟩
    · linarith
    · linarith
  have yQ : QQ x = enU x * lam x * chi x := by rw [hδ0] at y1 hedge; linarith
  have y2 : mm x * enR0 F 1 = a := by
    rcases mul_eq_zero.1 z2 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · linarith
      · linarith
    · linarith
  have y3 : hh x = 1 - lam x := by
    rcases mul_eq_zero.1 z3 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · exact absurd h0 (mul_pos (mm_pos F W.H.hO W.H.hR) hr1p).ne'
      · linarith
    · linarith
  have y4 : mm x * (enU x - hh x) = pp x * (1 - th x) * enD0 x := by
    rcases mul_eq_zero.1 z4 with h0 | h0
    · exact absurd h0 (mul_pos hr1p hχ).ne'
    · linarith
  exact hEq x F s t h hC hST hδ0 yQ y3 (by rw [y2]) y4

theorem enF1_of (h7 : En7c) (hEq : EnEq) : EnF1 :=
  fun _ _ _ _ h hC hST _ => en_F1 (h7 _ _ _ _ h hC hST) hEq h hC hST

/-- **A54.ResB**, narrowed: the reflected residue, the bound (7c) and the equality exclusion -/
theorem resB_of2 (h7 : En7c) (hEq : EnEq) (hR : ResRefl) : ResB :=
  resB_of (enF1_of h7 hEq) hR

/-- identity (8) of A57 (times `D l0`), in Gram scalars `ab = A·B`, `ac = A·C`, `bc = B·C` -/
theorem en_id8 {ab ac bc X Y p m h θ : ℝ} (hWE : p * ac + m * bc + h * Y = p * ab + m * X + h * bc)
    (hθ : θ * (Y - 2 * bc + X) = ac - bc - ab + X) :
    (Y - 2 * bc + X) * (m * (-(ab - X) + θ * (bc - X)) - (1 - θ) * (p * ab + m * X + h * bc)) =
      (p + m + h) * ((Y - 2 * bc + X) * (1 - θ) * (-ab) + (ac - ab) * (bc - ab)) := by
  linear_combination ((p * ab + m * X + h * bc) - (p + m + h) * ab - m * (X - bc)) * hθ + (ab - bc) * hWE

/-- identity (9) of A57 -/
theorem en_id9 {g ab ac bc X Y p m h θ : ℝ} (hWE : p * ac + m * bc + h * Y = p * ab + m * X + h * bc)
    (hθ : θ * (Y - 2 * bc + X) = ac - bc - ab + X) :
    (Y - 2 * bc + X) * (m * (-ab) * (-(ab - X) + θ * (bc - X)) - p * (g - ab) * (1 - θ) * (-ab)) -
      p * (g - ab) * (ac - ab) * (bc - ab) =
    (Y - 2 * bc + X) * (1 - θ) * (-ab) * ((p * ab + m * X + h * bc) - (p * g + m * ab + h * ac)) +
      (ac - ab) * ((-ab) * ((p * ab + m * X + h * bc) - (p * g + m * ab + h * ac)) + p * (ab * ac + g * (-bc))) := by
  linear_combination (m * ab * (X - bc) + p * (g - ab) * (-ab) +
    (-ab) * ((p * ab + m * X + h * bc) - (p * g + m * ab + h * ac))) * hθ + (-ab) * (ac - bc) * hWE

set_option maxHeartbeats 600000 in
/-- **A57 (7), third bound, algebraic core**: the reflected cap and (8), (9) give `m(u-h) <= pσd0`. -/
theorem en_7c_alg {g X Y ab ac bc p m h θ d0 u μ : ℝ}
    (hg0 : 0 < g) (hgY : 0 < g * Y - ac ^ 2) (hab : ab ≤ 0) (hac : ac ≤ 0) (hbc : bc ≤ 0)
    (hΔ : 0 ≤ ac - ab) (hD : 0 < Y - 2 * bc + X) (hθ : θ * (Y - 2 * bc + X) = ac - bc - ab + X)
    (hσ : θ ≤ 1) (hWE : p * ac + m * bc + h * Y = p * ab + m * X + h * bc)
    (hl : 0 < -(ab - X) + θ * (bc - X)) (hd : d0 * (-(ab - X) + θ * (bc - X)) = p * ab + m * X + h * bc)
    (hδ : 0 ≤ (p * ab + m * X + h * bc) - (p * g + m * ab + h * ac))
    (hp : 0 < p) (hm : 0 < m) (hh : 0 < h)
    (hμ : μ * (g * Y - ac ^ 2) = (Y - ac) * (-ab) + (g - ac) * (-bc))
    (hcap : u * (1 + μ) ≤ p + h - m * μ) :
    m * (u - h) ≤ p * (1 - θ) * d0 := by
  have hZ : 0 < p + m + h := by linarith
  have hga : 0 < g - ab := by linarith
  have hμg : 0 ≤ μ * g + ab := by
    have e : (μ * g + ab) * (g * Y - ac ^ 2) = (g - ac) * (ac * ab - g * bc) := by linear_combination g * hμ
    have q1 := mul_nonneg (neg_nonneg.2 hac) (neg_nonneg.2 hab)
    have q2 := mul_nonneg hg0.le (neg_nonneg.2 hbc)
    have q12 : ac * ab - g * bc = (-ac) * (-ab) + g * (-bc) := by ring
    have h0 : 0 ≤ (g - ac) * (ac * ab - g * bc) :=
      mul_nonneg (by linarith) (by rw [q12]; exact add_nonneg q1 q2)
    by_contra hc; push Not at hc; linarith [mul_neg_of_neg_of_pos hc hgY]
  have hμ0 : 0 ≤ μ := by
    by_contra hc; push Not at hc; linarith [mul_neg_of_neg_of_pos hc hg0]
  have e1 : 0 ≤ (p + h - u) * (1 + μ) - (p + m + h) * μ := by
    have : (p + h - u) * (1 + μ) - (p + m + h) * μ = (p + h - m * μ) - u * (1 + μ) := by ring
    linarith
  have hc1 : 0 ≤ (p + h - u) * (g - ab) - (p + m + h) * (-ab) := by
    have key : (1 + μ) * ((p + h - u) * (g - ab) - (p + m + h) * (-ab)) =
        (g - ab) * ((p + h - u) * (1 + μ) - (p + m + h) * μ) + (p + m + h) * (μ * g + ab) := by ring
    have : 0 ≤ (1 + μ) * ((p + h - u) * (g - ab) - (p + m + h) * (-ab)) := by
      rw [key]; exact add_nonneg (mul_nonneg hga.le e1) (mul_nonneg hZ.le hμg)
    by_contra hc; push Not at hc; linarith [mul_neg_of_pos_of_neg (by linarith : (0:ℝ) < 1 + μ) hc]
  have i8 := en_id8 (p := p) (m := m) (h := h) hWE hθ
  have i9 := en_id9 (g := g) (p := p) (m := m) (h := h) hWE hθ
  have r9 : 0 ≤ (Y - 2 * bc + X) * (1 - θ) * (-ab) * ((p * ab + m * X + h * bc) - (p * g + m * ab + h * ac)) +
      (ac - ab) * ((-ab) * ((p * ab + m * X + h * bc) - (p * g + m * ab + h * ac)) + p * (ab * ac + g * (-bc))) := by
    have t1 := mul_nonneg (mul_nonneg (mul_nonneg hD.le (by linarith : (0:ℝ) ≤ 1 - θ)) (neg_nonneg.2 hab)) hδ
    have q3 : 0 ≤ ab * ac := by
      rw [show ab * ac = (-ab) * (-ac) by ring]; exact mul_nonneg (neg_nonneg.2 hab) (neg_nonneg.2 hac)
    have t2 : 0 ≤ (-ab) * ((p * ab + m * X + h * bc) - (p * g + m * ab + h * ac)) + p * (ab * ac + g * (-bc)) :=
      add_nonneg (mul_nonneg (neg_nonneg.2 hab) hδ) (mul_nonneg hp.le (add_nonneg q3 (mul_nonneg hg0.le (neg_nonneg.2 hbc))))
    exact add_nonneg t1 (mul_nonneg hΔ t2)
  have r1 := mul_nonneg (mul_nonneg (mul_nonneg hm.le hl.le) hD.le) hc1
  have eq : (-(ab - X) + θ * (bc - X)) * (Y - 2 * bc + X) * (g - ab) * (p * (1 - θ) * d0 - m * (u - h)) =
      (m * (-(ab - X) + θ * (bc - X)) * (Y - 2 * bc + X)) * ((p + h - u) * (g - ab) - (p + m + h) * (-ab)) +
      (p + m + h) * ((Y - 2 * bc + X) * (1 - θ) * (-ab) * ((p * ab + m * X + h * bc) - (p * g + m * ab + h * ac)) +
      (ac - ab) * ((-ab) * ((p * ab + m * X + h * bc) - (p * g + m * ab + h * ac)) + p * (ab * ac + g * (-bc)))) := by
    linear_combination (Y - 2 * bc + X) * (g - ab) * p * (1 - θ) * hd - p * (g - ab) * i8 + (p + m + h) * i9
  have : 0 ≤ (-(ab - X) + θ * (bc - X)) * (Y - 2 * bc + X) * (g - ab) * (p * (1 - θ) * d0 - m * (u - h)) := by
    rw [eq]; exact add_nonneg r1 (mul_nonneg hZ.le r9)
  have hpos : 0 < (-(ab - X) + θ * (bc - X)) * (Y - 2 * bc + X) * (g - ab) := mul_pos (mul_pos hl hD) hga
  by_contra hc; push Not at hc
  linarith [mul_neg_of_pos_of_neg hpos (by linarith : p * (1 - θ) * d0 - m * (u - h) < 0)]

/-- the reflected `A8.pkg2` cap (`A47.u_le` conclusion) with `μ' = ((Y+j)i+(g+j)k)/(gY-j²)` -/
noncomputable def enMu' (x : Fin 7 → ℝ³) : ℝ :=
  ((⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫) * (-⟪x 0 - x 1, x 2 - x 1⟫) +
    (⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫) * (-⟪x 2 - x 1, x 6 - x 1⟫)) /
  (⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ ^ 2)

/-- Astra A56/A57: `u(1+μ') <= p + h - mμ'` (`A47.u_le` at the mirror `A8.pkg2`; the mirror needs
`¬ IsRupert`, not in `N2Hyp`) -/
def EnRefCap : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), N2Hyp x F s t →
  Cover11 (B5 x) (B4 x) (pp x) (ys F) → StrictTan x F →
  enU x * (1 + enMu' x) ≤ pp x + hh x - mm x * enMu' x

/-- (7c) at one point, from the reflected cap there -/
theorem en7c_loc {s t : ℝ} (h : N2Hyp x F s t) (hST : StrictTan x F)
    (hcap : enU x * (1 + enMu' x) ≤ pp x + hh x - mm x * enMu' x) :
    mm x * (enU x - hh x) ≤ pp x * (1 - th x) * enD0 x := by
  have W := wd_of psiPos h
  have hl := en_l0_pos h hST
  have hO := W.H.hO
  have hD := D_pos F
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have e := en_d0l0 h hST
  have hWB : enWB x = pp x * ⟪x 0 - x 1, x 2 - x 1⟫ + mm x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      hh x * ⟪x 6 - x 1, x 2 - x 1⟫ := by
    unfold enWB; rw [Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hWC : pp x * ⟪x 0 - x 1, x 6 - x 1⟫ + mm x * ⟪x 2 - x 1, x 6 - x 1⟫ + hh x * ⟪x 6 - x 1, x 6 - x 1⟫ =
      enWB x := by
    rw [← en_WC F, Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hWA : ⟪WallEdges.Wv x, x 0 - x 1⟫ = pp x * ⟪x 0 - x 1, x 0 - x 1⟫ + mm x * ⟪x 0 - x 1, x 2 - x 1⟫ +
      hh x * ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (x 2 - x 1) (x 0 - x 1), real_inner_comm (x 6 - x 1) (x 0 - x 1)]
  have hcb : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have hE : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  have hA2 : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
  have gD : ∀ C B : ℝ³, ⟪C - B, C - B⟫ = ⟪C, C⟫ - 2 * ⟪B, C⟫ + ⟪B, B⟫ := by
    intro C B; simp only [inner_sub_left, inner_sub_right]; rw [real_inner_comm B C]; ring
  have gχ : ∀ A B C : ℝ³, ⟪C - B, A - B⟫ = ⟪A, C⟫ - ⟪B, C⟫ - ⟪A, B⟫ + ⟪B, B⟫ := by
    intro A B C; simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm A C, real_inner_comm B C, real_inner_comm A B]; ring
  have gl : ∀ (A B C : ℝ³) (θ : ℝ), -⟪(A - B) - θ • (C - B), B⟫ = -(⟪A, B⟫ - ⟪B, B⟫) + θ * (⟪B, C⟫ - ⟪B, B⟫) := by
    intro A B C θ; simp only [inner_sub_left, real_inner_smul_left]; rw [real_inner_comm B C]; ring
  have hDD : DD x = ⟪x 6 - x 1, x 6 - x 1⟫ - 2 * ⟪x 2 - x 1, x 6 - x 1⟫ + ⟪x 2 - x 1, x 2 - x 1⟫ := by
    unfold DD; rw [hE]; exact gD _ _
  have hχ : chi x = ⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ +
      ⟪x 2 - x 1, x 2 - x 1⟫ := by
    unfold chi; rw [hE, hA2]; exact gχ _ _ _
  have hl0 : enL0 x = -(⟪x 0 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫) +
      th x * (⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫) := by
    unfold enL0 Jv sJ; rw [hE, hA2]; exact gl _ _ _ _
  have hθ : th x * DD x = chi x := (gram F).hθ
  rw [hDD, hχ] at hθ
  have hδ : dlt x = enWB x - ⟪WallEdges.Wv x, x 0 - x 1⟫ := by
    unfold dlt enWB; rw [hA2, inner_sub_left, real_inner_comm (x 0 - x 1), real_inner_comm (x 2 - x 1)]; ring
  have hδ0 := W.hδ
  rw [hδ, hWA, hWB, hcb] at hδ0
  -- nondegeneracy `A, C` independent (facet 0 = 012 misses 6)
  have nA0 : ⟪F.N 0, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub 0 0 1, F.zero 0 0 (by decide), F.zero 0 1 (by decide)]; ring
  have nC0 : ⟪F.N 0, x 6 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 0 6 1, F.zero 0 1 (by decide)]; linarith [F.neg 0 6 (by decide)]
  have nA5 : ⟪F.N 5, x 0 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 5 0 1, F.zero 5 1 (by decide)]; linarith [F.neg 5 0 (by decide)]
  have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nA5 (by rw [h0, inner_zero_right]))
  have cAC := cs_strict nA0 nC0 hg
  have hΔ := hST.hij
  rw [hE, inner_sub_right] at hΔ
  have hd : enD0 x * (-(⟪x 0 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫) +
      th x * (⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫)) =
      pp x * ⟪x 0 - x 1, x 2 - x 1⟫ + mm x * ⟪x 2 - x 1, x 2 - x 1⟫ + hh x * ⟪x 2 - x 1, x 6 - x 1⟫ := by
    rw [← hl0, e, hWB, hcb]
  have hμ : enMu' x * (⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ ^ 2) =
      (⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫) * (-⟪x 0 - x 1, x 2 - x 1⟫) +
      (⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫) * (-⟪x 2 - x 1, x 6 - x 1⟫) := by
    unfold enMu'; exact div_mul_cancel₀ _ (by linarith : (0:ℝ) < ⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 6 - x 1, x 6 - x 1⟫ -
      ⟪x 0 - x 1, x 6 - x 1⟫ ^ 2).ne'
  exact en_7c_alg hg (by linarith) hO.1 hO.2.1 hO.2.2 (by linarith) (by rw [← hDD]; exact hD) hθ
    (th_lt W).le (by rw [hWC, hWB, hcb]) (by rw [← hl0]; exact hl) hd (by linarith) hp0
    (mm_pos F W.H.hO W.H.hR) W.H.hhp hμ hcap

theorem en7c_of (hRC : EnRefCap) : En7c :=
  fun _ _ _ _ h hC hST => en7c_loc h hST (hRC _ _ _ _ h hC hST)

/-- **A54.ResB**, narrowed further: the reflected cap, the equality exclusion, the reflected residue -/
theorem resB_of3 (hRC : EnRefCap) (hEq : EnEq) (hR : ResRefl) : ResB :=
  resB_of2 (en7c_of hRC) hEq hR

set_option maxHeartbeats 1000000 in
open Minimality.FootView012 in
/-- **the equality configuration is empty** (Astra A57 sec. 1b, corrected): equality forces
`R = p + m`, `κ = 0`, `μ = 0`, hence `A·C = B·C = 0`, and then EdgeHyp at `x4` fails. -/
theorem enEq_proof : EnEq := by
  intro x F s t h hC hST hδ0 hQ hη hmr h7
  have W := wd_of psiPos h
  have hO := W.H.hO
  obtain ⟨hμ0, hμX, capR⟩ := en_capR h
  have hRr := en_Rr W
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hm := mm_pos F W.H.hO W.H.hR
  have hhp := W.H.hhp
  have hr1p : 0 < enR0 F 1 := enR0_pos W zero_le_one le_rfl
  have hRp : 0 < enRR x := by
    by_contra hc; push Not at hc; nlinarith [mul_nonpos_of_nonpos_of_nonneg hc hr1p.le]
  -- `R = p + m`, `μ = 0`
  have hRle : enRR x + (enRR x + hh x) * mu012 x ≤ pp x + mm x := by
    have : enRR x * (1 + mu012 x) - (pp x + mm x - hh x * mu012 x) =
      enRR x + (enRR x + hh x) * mu012 x - (pp x + mm x) := by ring
    linarith
  have hRμ := mul_nonneg (add_pos hRp hhp).le hμ0
  have hRpm : enRR x = pp x + mm x := by
    have h1 : (pp x + mm x) * enR0 F 1 = 1 := by linarith
    have h2 : (pp x + mm x - enRR x) * enR0 F 1 ≤ 0 := by nlinarith
    have h3 : pp x + mm x - enRR x ≤ 0 := by
      by_contra hc; push Not at hc; linarith [mul_pos hc hr1p]
    linarith
  have hμ00 : mu012 x = 0 := by
    have : (enRR x + hh x) * mu012 x ≤ 0 := by linarith
    have h0 : (enRR x + hh x) * mu012 x = 0 := le_antisymm this hRμ
    rcases mul_eq_zero.1 h0 with h0 | h0
    · linarith
    · exact h0
  -- `κ = 0`
  have hRr1 : enRR x * enR0 F 1 = 1 := by rw [hRpm]; linarith
  have hα := en_a3 F
  have hω0 := nW3 F W.H.hS
  have hRa := en_Ra W
  have hF4 := F4_pos F W.H.hO W.H.hR W.H.hC
  have hr1 : enR0 F 1 * ⟪F.N 3, WallEdges.Wv x⟫ = ⟪F.N 3, x 0 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫ := by
    unfold enR0; field_simp
  have hκ : enKa x * ⟪F.N 3, x 0 - x 2⟫ = 0 := by
    have e : ⟪F.N 3, WallEdges.Wv x⟫ * (enRR x * enR0 F 1 - 1) = enKa x * ⟪F.N 3, x 0 - x 2⟫ := by
      linear_combination enRR x * hr1 + hRa
    rw [← e, hRr1]; ring
  have hκ0 : enKa x = 0 := by
    rcases mul_eq_zero.1 hκ with h0 | h0
    · exact h0
    · exact absurd h0 hα.ne'
  have hK4 : K4 x = 0 := by
    have : enKa x * F4 x = K4 x := by unfold enKa; field_simp
    rw [← this, hκ0, zero_mul]
  have hFR : F4 x * enRR x = 1 - L4 x := by
    have : F4 x * enRR x = 1 - L4 x + K4 x := by unfold enRR enV4 enKa; field_simp
    rw [this, hK4]; ring
  -- `μ = 0` gives `A·C = B·C = 0`
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := rfl
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  have nA1 : ⟪F.N 1, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub 1 0 1, F.zero 1 0 (by decide), F.zero 1 1 (by decide)]; ring
  have nB1 : ⟪F.N 1, x 2 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 1 2 1, F.zero 1 1 (by decide)]; linarith [F.neg 1 2 (by decide)]
  have nA5 : ⟪F.N 5, x 0 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 5 0 1, F.zero 5 1 (by decide)]; linarith [F.neg 5 0 (by decide)]
  have nC0 : ⟪F.N 0, x 6 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 0 6 1, F.zero 0 1 (by decide)]; linarith [F.neg 0 6 (by decide)]
  have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nA5 (by rw [h0, inner_zero_right]))
  have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nB1 (by rw [h0, inner_zero_right]))
  have hY : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nC0 (by rw [h0, inner_zero_right]))
  have cAB := cs_strict nA1 nB1 hg
  have hMp : 0 < Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 := by rw [g00, g11, g01]; linarith
  have hμM : mu012 x * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) =
      (Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2) := by
    rw [mu012_eq x]; field_simp
    exact mul_div_cancel_right₀ _ (by intro h0; nlinarith [hMp])
  rw [hμ00, zero_mul] at hμM
  have hnum := hμM.symm
  have hX' : 0 < Gm x 1 1 := by rw [g11]; exact hX
  have hg' : 0 < Gm x 0 0 := by rw [g00]; exact hg
  have i0 : 0 ≤ -Gm x 0 1 := by rw [g01]; linarith [hO.1]
  have j0 : 0 ≤ -Gm x 0 2 := by rw [g02]; linarith [hO.2.1]
  have k0 : 0 ≤ -Gm x 1 2 := by rw [g12]; linarith [hO.2.2]
  have t1 := mul_nonneg (by linarith : (0:ℝ) ≤ Gm x 1 1 - Gm x 0 1) j0
  have t2 := mul_nonneg (by linarith : (0:ℝ) ≤ Gm x 0 0 - Gm x 0 1) k0
  have hac : Gm x 0 2 = 0 := by
    have : (Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith
  have hbc : Gm x 1 2 = 0 := by
    have : (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith
  rw [g02] at hac
  rw [g12] at hbc
  -- `Q = Z h Y` and `ψ = Y + A·B`
  have hWB : enWB x = pp x * ⟪x 0 - x 1, x 2 - x 1⟫ + mm x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      hh x * ⟪x 6 - x 1, x 2 - x 1⟫ := by
    unfold enWB; rw [Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hWC : pp x * ⟪x 0 - x 1, x 6 - x 1⟫ + mm x * ⟪x 2 - x 1, x 6 - x 1⟫ + hh x * ⟪x 6 - x 1, x 6 - x 1⟫ =
      enWB x := by
    rw [← en_WC F, Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  rw [hac, hbc] at hWC
  have hQZ := en_QP F
  rw [hδ0] at hQZ
  have hE : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  have hA2 : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
  have gD : ∀ C B : ℝ³, ⟪C - B, C - B⟫ = ⟪C, C⟫ - 2 * ⟪B, C⟫ + ⟪B, B⟫ := by
    intro C B; simp only [inner_sub_left, inner_sub_right]; rw [real_inner_comm B C]; ring
  have gχ : ∀ A B C : ℝ³, ⟪C - B, A - B⟫ = ⟪A, C⟫ - ⟪B, C⟫ - ⟪A, B⟫ + ⟪B, B⟫ := by
    intro A B C; simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm A C, real_inner_comm B C, real_inner_comm A B]; ring
  have hψ : DD x - chi x = ⟪x 6 - x 1, x 6 - x 1⟫ + ⟪x 0 - x 1, x 2 - x 1⟫ := by
    have h1 : DD x = ⟪x 6 - x 1, x 6 - x 1⟫ - 2 * ⟪x 2 - x 1, x 6 - x 1⟫ + ⟪x 2 - x 1, x 2 - x 1⟫ := by
      unfold DD; rw [hE]; exact gD _ _
    have h2 : chi x = ⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ +
        ⟪x 2 - x 1, x 2 - x 1⟫ := by
      unfold chi; rw [hE, hA2]; exact gχ _ _ _
    rw [h1, h2, hac, hbc]; ring
  have hψp : 0 < DD x - chi x := by linarith [W.hψ]
  -- EdgeHyp at `x4`
  have hEd := (h.2.2.2.2.2.2.2.2).2.2.2.2.2
  have eM : x 4 - x 0 = F4 x • WallEdges.Wv x + (K4 x - L4 x + 1) • (x 6 - x 2) + (L4 x - 1) • (x 0 - x 2) := by
    rw [show x 4 - x 0 = (x 4 - x 6) + (x 6 - x 2) - (x 0 - x 2) by abel, id4 F W.H.hO W.H.hR,
      show x 0 - x 6 = (x 0 - x 2) - (x 6 - x 2) by abel]
    module
  have e3 : x 3 - x 6 = WallEdges.Wv x + (lam x - 1) • (x 6 - x 2) := by
    unfold WallEdges.Wv; module
  have G := gram F
  have hEW : ⟪x 6 - x 2, WallEdges.Wv x⟫ = 0 := hWE' F
  have hAE : ⟪x 0 - x 2, x 6 - x 2⟫ = chi x := G.hAE
  have hEE : ⟪x 6 - x 2, x 6 - x 2⟫ = DD x := G.hE
  have hWW : ⟪WallEdges.Wv x, WallEdges.Wv x⟫ = QQ x := G.hW
  have hWE0 : ⟪WallEdges.Wv x, x 6 - x 2⟫ = 0 := G.hWE
  have hME : ⟪x 4 - x 0, x 6 - x 2⟫ = F4 x * enRR x * (DD x - chi x) := by
    rw [eM]; simp only [inner_add_left, real_inner_smul_left]
    rw [hWE0, hEE, hAE, hFR, hK4]; ring
  have hMp' : 0 < ⟪x 4 - x 0, x 6 - x 2⟫ := by
    rw [hME]; exact mul_pos (mul_pos hF4 hRp) hψp
  rcases hEd with hEd | ⟨hEd, -⟩
  · rw [eM, e3] at hEd
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at hEd
    simp only [hWW, hWE0, hEW, hEE, G.hAW, hAE, hδ0, hK4] at hEd
    -- `F4 Q <= η F4 R ψ`, `Q = Z h Y`, `η = h`, `R = p + m`
    have hQ' : QQ x = (pp x + mm x + hh x) * (hh x * ⟪x 6 - x 1, x 6 - x 1⟫) := by
      linear_combination hQZ - (pp x + mm x + hh x) * hWC
    have key : F4 x * (QQ x - (1 - lam x) * enRR x * (DD x - chi x)) ≤ 0 := by
      have : F4 x * (QQ x - (1 - lam x) * enRR x * (DD x - chi x)) =
          F4 x * QQ x - (1 - lam x) * ((F4 x * enRR x) * (DD x - chi x)) := by ring
      rw [this, hFR]; linarith
    have key2 : QQ x - (1 - lam x) * enRR x * (DD x - chi x) ≤ 0 := by
      by_contra hc; push Not at hc; linarith [mul_pos hF4 hc]
    rw [hQ', ← hη, hRpm, hψ] at key2
    have hab : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 := hO.1
    have e : (pp x + mm x + hh x) * (hh x * ⟪x 6 - x 1, x 6 - x 1⟫) -
        hh x * (pp x + mm x) * (⟪x 6 - x 1, x 6 - x 1⟫ + ⟪x 0 - x 1, x 2 - x 1⟫) =
        hh x * hh x * ⟪x 6 - x 1, x 6 - x 1⟫ + hh x * (pp x + mm x) * (-⟪x 0 - x 1, x 2 - x 1⟫) := by ring
    linarith [mul_pos (mul_pos hhp hhp) hY, mul_nonneg (mul_nonneg hhp.le (add_pos hp0 hm).le) (neg_nonneg.2 hab)]
  · linarith

/-- **A54.ResB**, narrowed to the reflected cap and the reflected residue -/
theorem resB_of4 (hRC : EnRefCap) (hR : ResRefl) : ResB :=
  resB_of3 hRC enEq_proof hR

set_option maxHeartbeats 1000000 in
open Minimality.FootView012 Minimality.T24.Sym in
/-- **the reflected cap at a non-Rupert point**: `A8.pkg2` at the mirror `x ∘ pi24` (`h012 >= 1` at the
mirror's vertex 4 = our vertex 5) gives `u(1+μ') <= p + h - mμ'`. -/
theorem en_refCap {s t : ℝ} (h : N2Hyp x F s t) (hRup : ¬ IsRupert (Finset.univ.image x)) :
    enU x * (1 + enMu' x) ≤ pp x + hh x - mm x * enMu' x := by
  have W := wd_of psiPos h
  have hm := Minimality.G13Assembly2.coreRest_mirror h.1 hRup
  have hY3 : Yf (x ∘ pi24) 3 2 ≤ 1 := by
    rw [(TailK1aClose.yf_obl (sym24 F) 3).2.2, Minimality.A20Mirror.oblX6_pi24_3,
      ← (TailK1aClose.yf_obl F 3).2.1]
    exact h.2.1
  obtain ⟨-, h4, -, -⟩ := Minimality.A8.pkg2 hm hY3
  have g00 : Gm (x ∘ pi24) 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram, pi24]
  have g11 : Gm (x ∘ pi24) 1 1 = ⟪x 6 - x 1, x 6 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram, pi24]
  have g01 : Gm (x ∘ pi24) 0 1 = ⟪x 0 - x 1, x 6 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram, pi24]
  have g02 : Gm (x ∘ pi24) 0 2 = ⟪x 0 - x 1, x 2 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram, pi24]
  have g12 : Gm (x ∘ pi24) 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram, pi24, real_inner_comm]
  have nA0 : ⟪F.N 0, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub 0 0 1, F.zero 0 0 (by decide), F.zero 0 1 (by decide)]; ring
  have nC0 : ⟪F.N 0, x 6 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 0 6 1, F.zero 0 1 (by decide)]; linarith [F.neg 0 6 (by decide)]
  have nA5 : ⟪F.N 5, x 0 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 5 0 1, F.zero 5 1 (by decide)]; linarith [F.neg 5 0 (by decide)]
  have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nA5 (by rw [h0, inner_zero_right]))
  have cAC := cs_strict nA0 nC0 hg
  have hMp : 0 < Gm (x ∘ pi24) 0 0 * Gm (x ∘ pi24) 1 1 - Gm (x ∘ pi24) 0 1 ^ 2 := by
    rw [g00, g11, g01]; linarith
  have hM : M22_012 (x ∘ pi24) ≠ 0 := by rw [M22_012_eq]; exact hMp.ne'
  rw [h012_eq (sym24 F) hM 4] at h4
  obtain ⟨y0, y1, y2⟩ := TailK1aClose.yf_obl (sym24 F) 4
  rw [y0, y1, y2, oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_4] at h4
  have hμM : mu012 (x ∘ pi24) * (Gm (x ∘ pi24) 0 0 * Gm (x ∘ pi24) 1 1 - Gm (x ∘ pi24) 0 1 ^ 2) =
      (Gm (x ∘ pi24) 1 1 - Gm (x ∘ pi24) 0 1) * (-Gm (x ∘ pi24) 0 2) +
      (Gm (x ∘ pi24) 0 0 - Gm (x ∘ pi24) 0 1) * (-Gm (x ∘ pi24) 1 2) := by
    rw [mu012_eq (x ∘ pi24)]; field_simp
    exact mul_div_cancel_right₀ _ (by intro h0; nlinarith [hMp])
  rw [g00, g11, g01, g02, g12] at hμM
  rw [g00, g11, g01] at hMp
  have hμ' : mu012 (x ∘ pi24) = enMu' x := by
    unfold enMu'; rw [eq_div_iff hMp.ne']; linear_combination hμM
  rw [hμ'] at h4
  -- coordinates of `x5`
  have hhp := W.H.hhp
  have hwall := W.H.hwall
  have e5 := Minimality.T24.M4.eq5 F
  have c1 : oblX0 x 5 = F5 x * oblX0 x 3 + L5 x := by unfold L5; ring
  have c3 : oblX6 x 5 = F5 x * hh x := by unfold F5; field_simp
  have c2 : oblX2 x 5 = F5 x * mm x - L5 x + 1 := by
    unfold L5
    linear_combination e5 - F5 x * hwall + omega5 x * c3
  have hF5 := F5_pos F hhp
  have key : F5 x * (pp x + hh x - mm x * enMu' x - enU x * (1 + enMu' x)) =
      (oblX0 x 5 + oblX6 x 5) - oblX2 x 5 * enMu' x - 1 := by
    rw [c1, c2, c3]; unfold enU pp; field_simp; ring
  by_contra hc; push Not at hc
  linarith [mul_neg_of_pos_of_neg hF5 (by linarith : pp x + hh x - mm x * enMu' x - enU x * (1 + enMu' x) < 0)]

theorem enRefCap_or (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) (h : N2Hyp x F s t) :
    IsRupert (Finset.univ.image x) ∨ enU x * (1 + enMu' x) ≤ pp x + hh x - mm x * enMu' x := by
  by_cases hRup : IsRupert (Finset.univ.image x)
  · exact Or.inl hRup
  · exact Or.inr (en_refCap h hRup)

/-- **main result**: modulo the reflected residue `ResRefl` (non-strict tangent cases), every
`A54.ResB` point is Rupert. -/
theorem resB_rupert (hR : ResRefl) (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (h : N2Hyp x F s t) (hC : Cover11 (B5 x) (B4 x) (pp x) (ys F))
    (h12 : Residue12 (QQ x) (dlt x) (PP x) (pp x) (ys F) (D5 x) (lam x) (e5 x) (D4 x) (1 - lam x) (e4 x)) :
    IsRupert (Finset.univ.image x) := by
  by_contra hRup
  by_cases hS : StrictTan x F
  · have h7x := en7c_loc h hS (en_refCap h hRup)
    have hF : 0 < enFF F (enD0 x) (enXe x) := by
      rcases lt_or_ge (enX6 x) 1 with hx | hx
      · exact en_F0_lt h hC hS hx
      · rw [show enXe x = 1 from min_eq_left hx]; exact en_F1 h7x enEq_proof h hC hS
    exact en_false h hC hS ⟨hF, en_θd h hS, en_d1 h hS, en_cap h hS⟩
  · exact hR x F s t h hC h12 hS


/-- Root form: `ResRefl` closes `A54.ResB` (an `N2Hyp` point lies in `CoreRestDomain`, which excludes `IsRupert`). -/
theorem resB_of_refl (hR : ResRefl) : ResB := by
  intro x F s t h hC h12
  exact G10DUWire.notRupert_of_coreRest h.1 (resB_rupert hR x F s t h hC h12)

end Minimality.A57
