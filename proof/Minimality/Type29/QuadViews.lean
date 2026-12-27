module

public import Minimality.Type29.EdgeTies
public import Minimality.GenQuad

/-!
# Type 29: quadrilateral shadows

A view `v = v1 (x4 - x1) + v2 (x5 - x1) + v3 (x3 - x1)` whose rim is one of the quadrilaterals 1435, 1235, 0143 fails in exactly
one way: which diagonal pair is high is decided by the facing signs alone (`rows1435`, `rows1235`, `rows0143`; edge-on facets
allowed, with a tilt).  Two region theorems follow by adding rows:
* `closed_BI_DG`: views on the lines 015/356 (rim 1235) and 035/234 (rim 1435);
* `closed_0143`: three views with the rim 0143.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29K1 Minimality.LexCell Minimality.GenQuad

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

open StageG

namespace QuadView

/-! ### The rims 1435 and 0143 -/

def cycSlab : ZMod 4 → Fin 7 := ![1, 4, 3, 5]

theorem cycSlab_inj : Function.Injective cycSlab := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

theorem cycSlab_ud : S0xCycUD s0x_S29 cycSlab ({5, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 3, 4, 6} : Finset (Fin 9)) := by
  unfold S0xCycUD
  intro i
  fin_cases i <;> decide

def cyc0143 : ZMod 4 → Fin 7 := ![0, 1, 4, 3]

theorem cyc0143_inj : Function.Injective cyc0143 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

theorem cyc0143_ud : S0xCycUD s0x_S29 cyc0143 ({1, 3, 5, 7, 8} : Finset (Fin 9)) ({0, 2, 4, 6} : Finset (Fin 9)) := by
  unfold S0xCycUD
  intro i
  fin_cases i <;> decide

/-- Minus the view `v1 (x4 - x1) + v2 (x5 - x1) + v3 (x3 - x1)`. -/
noncomputable def Y (_N : NF29 x) (v1 v2 v3 : ℝ) : ℝ³ :=
  -(v1 • (x 4 - x 1) + v2 • (x 5 - x 1) + v3 • (x 3 - x 1))

/-- The facing of facet `t` at `Y`, up to the factor `D^2`. -/
noncomputable def ff (N : NF29 x) (v1 v2 v3 : ℝ) (t : Fin 9) : ℝ :=
  v1 * (slk N t 4 - slk N t 1) + v2 * (slk N t 5 - slk N t 1) + v3 * (slk N t 3 - slk N t 1)

theorem inner_Y (N : NF29 x) (v1 v2 v3 : ℝ) (t : Fin 9) :
    ⟪(s0x_fac29 N.facets).N t, Y N v1 v2 v3⟫ = N.D ^ 2 * ff N v1 v2 v3 t := by
  simp only [Y, inner_neg_right, inner_add_right, real_inner_smul_right, EdgeTie.facing_eq, ff]; ring

local macro "ffs" l:ident : tactic =>
  `(tactic| (
    unfold ff
    simp only [$l:ident]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    ring))

theorem ff_0 (N : NF29 x) (v1 v2 v3 : ℝ) : ff N v1 v2 v3 0 = v1 * (N.h2 * N.b0 - N.h0 * N.b2) +
    v2 * (N.h0 * N.a2 - N.h2 * N.a0) + v3 * (N.a0 * N.b2 - N.a2 * N.b0) := by ffs slk_012
theorem ff_1 (N : NF29 x) (v1 v2 v3 : ℝ) : ff N v1 v2 v3 1 = v1 * N.h0 - v3 * N.a0 := by ffs slk_015
theorem ff_2 (N : NF29 x) (v1 v2 v3 : ℝ) : ff N v1 v2 v3 2 = v1 * (N.b0 * (1 - N.h2) - N.b2 * (1 - N.h0)) +
    v2 * (N.a2 * (1 - N.h0) - N.a0 * (1 - N.h2)) - v3 * (N.a0 * N.b2 - N.a2 * N.b0) := by ffs slk_023
theorem ff_3 (N : NF29 x) (v1 v2 v3 : ℝ) : ff N v1 v2 v3 3 = v1 * (1 - N.b0 - N.h0) + (v2 + v3) * N.a0 := by
  ffs slk_035
theorem ff_4 (N : NF29 x) (v1 v2 v3 : ℝ) : ff N v1 v2 v3 4 = v2 * N.h2 - v3 * N.b2 := by ffs slk_124
theorem ff_5 (N : NF29 x) (v1 v2 v3 : ℝ) : ff N v1 v2 v3 5 = v3 := by ffs slk_1456
theorem ff_6 (N : NF29 x) (v1 v2 v3 : ℝ) : ff N v1 v2 v3 6 = (v1 + v3) * N.b2 + v2 * (1 - N.a2 - N.h2) := by
  ffs slk_234
theorem ff_7 (N : NF29 x) (v1 v2 v3 : ℝ) : ff N v1 v2 v3 7 = v2 * (N.s - 1) - (v1 + v3) * N.t := by ffs slk_346
theorem ff_8 (N : NF29 x) (v1 v2 v3 : ℝ) : ff N v1 v2 v3 8 = v1 * (N.t - 1) - (v2 + v3) * N.s := by ffs slk_356

/-- Facet `t` is up at `Y`, or edge-on and turned up by the tilt `w`. -/
def Up (N : NF29 x) (v1 v2 v3 : ℝ) (w : ℝ³) (t : Fin 9) : Prop :=
  0 < ff N v1 v2 v3 t ∨ (ff N v1 v2 v3 t = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N t, w⟫)
/-- Facet `t` is down at `Y`, or edge-on and turned down by the tilt `w`. -/
def Dn (N : NF29 x) (v1 v2 v3 : ℝ) (w : ℝ³) (t : Fin 9) : Prop :=
  ff N v1 v2 v3 t < 0 ∨ (ff N v1 v2 v3 t = 0 ∧ ⟪(s0x_fac29 N.facets).N t, w⟫ < 0)

private theorem Up.nonneg {N : NF29 x} {v1 v2 v3 : ℝ} {w : ℝ³} {t : Fin 9} (h : Up N v1 v2 v3 w t) : 0 ≤ ff N v1 v2 v3 t := by
  rcases h with h | h
  exacts [h.le, h.1.ge]
private theorem Dn.nonpos {N : NF29 x} {v1 v2 v3 : ℝ} {w : ℝ³} {t : Fin 9} (h : Dn N v1 v2 v3 w t) : ff N v1 v2 v3 t ≤ 0 := by
  rcases h with h | h
  exacts [h.le, h.1.le]

theorem Up.lex {N : NF29 x} {v1 v2 v3 : ℝ} {w : ℝ³} {t : Fin 9} (h : Up N v1 v2 v3 w t) :
    LexPos3 ⟪(s0x_fac29 N.facets).N t, Y N v1 v2 v3⟫ ⟪(s0x_fac29 N.facets).N t, w⟫
      ⟪(s0x_fac29 N.facets).N t, (0 : ℝ³)⟫ := by
  rw [inner_Y]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl (mul_pos (stageG_D2pos N) h)
  · exact Or.inr ⟨by rw [h]; ring, Or.inl h'⟩
theorem Dn.lex {N : NF29 x} {v1 v2 v3 : ℝ} {w : ℝ³} {t : Fin 9} (h : Dn N v1 v2 v3 w t) :
    LexPos3 (-⟪(s0x_fac29 N.facets).N t, Y N v1 v2 v3⟫) (-⟪(s0x_fac29 N.facets).N t, w⟫)
      (-⟪(s0x_fac29 N.facets).N t, (0 : ℝ³)⟫) := by
  rw [inner_Y]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl (by nlinarith [mul_pos (stageG_D2pos N) (neg_pos.2 h)])
  · exact Or.inr ⟨by rw [h]; ring, Or.inl (neg_pos.2 h')⟩

/-! ### Which diagonal is high: pure algebra

`z_i` are the depths along `v` relative to `x1`; `Q = ⟪v, v⟫ > 0`. -/

private theorem cross1435 {v1 v2 v3 z3 z4 z5 : ℝ} (h1 : v1 ≤ 0) (h2 : v2 ≤ 0) (h3 : 0 < v3) (hs : v1 + v2 + v3 ≤ 0)
    (hQ : 0 < v1 * z4 + v2 * z5 + v3 * z3) : ¬ (0 ≤ z4 ∧ z3 ≤ z4 ∧ 0 ≤ z5 ∧ z3 ≤ z5) := by
  rintro ⟨a1, a2, a3, a4⟩
  rcases le_total z4 z5 with h | h
  · linarith only [mul_nonneg (neg_nonneg.2 h2) (sub_nonneg.2 h), mul_nonneg h3.le (sub_nonneg.2 a2), mul_nonneg (neg_nonneg.2 hs) a1, hQ, h2, h, h3, a2, hs, a1]
  · linarith only [hQ, mul_nonneg (neg_nonneg.2 h1) (sub_nonneg.2 h), mul_nonneg h3.le (sub_nonneg.2 a4), mul_nonneg (neg_nonneg.2 hs) a3]

/-- `A, B ≥ 0 ≥ C`, `A + B + C ≥ 0`: the pair with weights `A, B` cannot be the low one. -/
private theorem crossQuad {A B C z2 z3 z5 : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : C ≤ 0) (hs : 0 ≤ A + B + C)
    (hQ : 0 < A * z2 + B * z5 + C * z3) : ¬ (z2 ≤ 0 ∧ z2 ≤ z3 ∧ z5 ≤ 0 ∧ z5 ≤ z3) := by
  rintro ⟨a1, a2, a3, a4⟩
  rcases le_total z2 z5 with h | h
  · linarith only [mul_nonneg hA (sub_nonneg.2 h), mul_nonneg (neg_nonneg.2 hC) (sub_nonneg.2 a4), mul_nonneg hs (neg_nonneg.2 a3), hQ, hA, h, hC, a4, hs, a3]
  · linarith only [hQ, mul_nonneg hB (sub_nonneg.2 h), mul_nonneg (neg_nonneg.2 hC) (sub_nonneg.2 a2), mul_nonneg hs (neg_nonneg.2 a1)]

/-- The weights of `x2, x5, x3` for the rim 1235 have the signs of `crossQuad`. -/
private theorem weights1235 {A B C e k K M J c g5 : ℝ} (hk : 0 < k) (he : 0 < e) (hK : 0 < K) (hc : 0 < c)
    (hJ : 0 < J) (hG : 0 < M + g5) (hid : k * M - e * K = c * J)
    (f0 : K * B + M * C ≤ 0) (f4 : 0 ≤ k * B + e * C) (f2 : g5 * B ≤ M * (A + C)) :
    0 ≤ B ∧ C ≤ 0 ∧ 0 ≤ A + B + C := by
  have hC : C ≤ 0 := by
    by_contra hn
    push Not at hn
    nlinarith only [hid, hn, mul_nonneg hK.le f4, mul_nonneg hk.le (neg_nonneg.2 f0), mul_pos hn (mul_pos hc hJ)]
  have hB : 0 ≤ B := by
    by_contra hn
    push Not at hn
    linarith only [f4, mul_pos hk (neg_pos.2 hn), mul_nonneg he.le (neg_nonneg.2 hC)]
  refine ⟨hB, hC, ?_⟩
  by_contra hn
  push Not at hn
  have hM : 0 < M := by
    by_contra h; push Not at h
    linarith only [mul_pos he hK, mul_pos hc hJ, mul_nonneg hk.le (neg_nonneg.2 h), hid, he, hK,
      hc, hJ, hk, h]
  linarith only [mul_pos hM (neg_pos.2 hn), mul_nonneg hG.le hB, f2, hM, hn, hG, hB]

/-- The weights of `x0, x4, x3` for the rim 0143. -/
private theorem weights0143 {V E F J M a n : ℝ} (hJ : 0 < J) (hM : 0 < M) (han : 0 < a + n) (hF : 0 ≤ F)
    (f0 : J * E + M * F ≤ 0) (f3 : 0 ≤ n * E - a * (V + F)) (ha : 0 < a) : E ≤ 0 ∧ V + E + F ≤ 0 := by
  have hE : E ≤ 0 := by
    by_contra hn
    push Not at hn
    linarith only [f0, mul_pos hJ hn, mul_nonneg hM.le hF]
  refine ⟨hE, ?_⟩
  by_contra hn
  push Not at hn
  linarith only [f3, mul_pos ha hn, mul_nonneg han.le (neg_nonneg.2 hE)]

/-! ### The rows of a Nopert -/

def cyc1235 : ZMod 4 → Fin 7 := ![1, 2, 3, 5]

private theorem cyc1235_inj : Function.Injective cyc1235 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

private theorem cyc1235_ud : S0xCycUD s0x_S29 cyc1235 ({4, 5, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 3} : Finset (Fin 9)) := by
  unfold S0xCycUD
  intro i
  fin_cases i <;> decide

/-- The four depths of a quadrilateral rim: without a strict alternation the view succeeds. -/
theorem lexAny_quad (N : NF29 x) {c : ZMod 4 → Fin 7} (hc : Function.Injective c) {U D : Finset (Fin 9)}
    (hud : S0xCycUD s0x_S29 c U D) (b w : ℝ³)
    (hU : ∀ t ∈ U, LexPos3 ⟪(s0x_fac29 N.facets).N t, b⟫ ⟪(s0x_fac29 N.facets).N t, w⟫
      ⟪(s0x_fac29 N.facets).N t, (0 : ℝ³)⟫)
    (hD : ∀ t ∈ D, LexPos3 (-⟪(s0x_fac29 N.facets).N t, b⟫) (-⟪(s0x_fac29 N.facets).N t, w⟫)
      (-⟪(s0x_fac29 N.facets).N t, (0 : ℝ³)⟫))
    (h1 : ¬ (⟪x (c 1), b⟫ ≤ ⟪x (c 0), b⟫ ∧ ⟪x (c 1), b⟫ ≤ ⟪x (c 2), b⟫ ∧
      ⟪x (c 3), b⟫ ≤ ⟪x (c 0), b⟫ ∧ ⟪x (c 3), b⟫ ≤ ⟪x (c 2), b⟫))
    (h2 : ¬ (⟪x (c 0), b⟫ ≤ ⟪x (c 1), b⟫ ∧ ⟪x (c 0), b⟫ ≤ ⟪x (c 3), b⟫ ∧
      ⟪x (c 2), b⟫ ≤ ⟪x (c 1), b⟫ ∧ ⟪x (c 2), b⟫ ≤ ⟪x (c 3), b⟫)) : LexAny29 (s0x_fac29 N.facets) := by
  refine GenQuad.lexAny_of_clauses (s0x_fac29 N.facets) (k := 4) (le_refl 4) hc hud b w 0 hU hD ?_
  intro B b' c' d' hb hbc hcd hd
  have e1 : b' = 1 := by omega
  have e2 : c' = 2 := by omega
  have e3 : d' = 3 := by omega
  subst e1 e2 e3
  fin_cases B
  · exact lexClause_of_notM (fun h => h1 h)
  · exact lexClause_of_notM (fun ⟨a1, a2, a3, a4⟩ => h2 ⟨a3, a4, a1, a2⟩)
  · exact lexClause_of_notM (fun ⟨a1, a2, a3, a4⟩ => h1 ⟨a4, a3, a2, a1⟩)
  · exact lexClause_of_notM (fun ⟨a1, a2, a3, a4⟩ => h2 ⟨a2, a1, a4, a3⟩)

/-- `⟪v, v⟫` through the depths along `Y = -v`. -/
private theorem Y_self (N : NF29 x) {v1 v2 v3 : ℝ} (h3 : 0 < v3) :
    0 < v1 * (⟪x 1, Y N v1 v2 v3⟫ - ⟪x 4, Y N v1 v2 v3⟫) + v2 * (⟪x 1, Y N v1 v2 v3⟫ - ⟪x 5, Y N v1 v2 v3⟫) +
      v3 * (⟪x 1, Y N v1 v2 v3⟫ - ⟪x 3, Y N v1 v2 v3⟫) := by
  have hne : Y N v1 v2 v3 ≠ 0 := by
    intro h
    have h5 := inner_Y N v1 v2 v3 5
    rw [h, inner_zero_right, ff_5] at h5
    exact absurd h5.symm (mul_pos (stageG_D2pos N) h3).ne'
  have h1 : 0 < ⟪Y N v1 v2 v3, Y N v1 v2 v3⟫ := real_inner_self_pos.2 hne
  have h2 : ⟪Y N v1 v2 v3, Y N v1 v2 v3⟫ = -(v1 * (⟪x 4, Y N v1 v2 v3⟫ - ⟪x 1, Y N v1 v2 v3⟫) +
      v2 * (⟪x 5, Y N v1 v2 v3⟫ - ⟪x 1, Y N v1 v2 v3⟫) + v3 * (⟪x 3, Y N v1 v2 v3⟫ - ⟪x 1, Y N v1 v2 v3⟫)) := by
    conv_lhs => rw [show Y N v1 v2 v3 = -(v1 • (x 4 - x 1) + v2 • (x 5 - x 1) + v3 • (x 3 - x 1)) from rfl,
      inner_neg_left, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      inner_sub_left, inner_sub_left, inner_sub_left]
    rfl
  linarith

/-- **Rim 1435** (the link of `x6`): in a Nopert `x1, x3` lie weakly above `x4, x5` along `v = -Y`. -/
theorem rows1435 (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) {v1 v2 v3 : ℝ} (w : ℝ³) (h3 : 0 < v3)
    (f0 : Dn N v1 v2 v3 w 0) (f1 : Dn N v1 v2 v3 w 1) (f2 : Dn N v1 v2 v3 w 2) (f3 : Dn N v1 v2 v3 w 3)
    (f4 : Dn N v1 v2 v3 w 4) (f6 : Dn N v1 v2 v3 w 6) (f7 : Up N v1 v2 v3 w 7) (f8 : Up N v1 v2 v3 w 8) :
    ⟪x 1, Y N v1 v2 v3⟫ ≤ ⟪x 4, Y N v1 v2 v3⟫ ∧ ⟪x 1, Y N v1 v2 v3⟫ ≤ ⟪x 5, Y N v1 v2 v3⟫ ∧
    ⟪x 3, Y N v1 v2 v3⟫ ≤ ⟪x 4, Y N v1 v2 v3⟫ ∧ ⟪x 3, Y N v1 v2 v3⟫ ≤ ⟪x 5, Y N v1 v2 v3⟫ := by
  have hQ := Y_self N (v1 := v1) (v2 := v2) h3
  have g1 := f1.nonpos; have g4 := f4.nonpos; have g7 := f7.nonneg; have g8 := f8.nonneg
  rw [ff_1] at g1; rw [ff_4] at g4; rw [ff_7] at g7; rw [ff_8] at g8
  have ha := N.ha0; have hh := N.hh0; have hk := N.hh2; have he := N.hb2; have hS := N.hst
  have hv1 : v1 ≤ 0 := by
    by_contra hn; push Not at hn; linarith only [mul_pos hn hh, mul_pos h3 (neg_pos.2 ha), g1, hn, hh, h3, ha]
  have hv2 : v2 ≤ 0 := by
    by_contra hn; push Not at hn; linarith only [mul_pos hn hk, mul_pos h3 (neg_pos.2 he), g4, hn, hk, h3, he]
  have hs : v1 + v2 + v3 ≤ 0 := by
    by_contra hn; push Not at hn
    have : v3 * (N.s + N.t - 1) + (v2 * (N.s - 1) - (v1 + v3) * N.t) + (v1 * (N.t - 1) - (v2 + v3) * N.s) =
      -(v1 + v2 + v3) := by ring
    linarith only [mul_pos h3 (by linarith : 0 < N.s + N.t - 1), hS, g7, g8, hn, h3]
  have hc := cross1435 hv1 hv2 h3 hs hQ
  by_contra hcon
  refine hN.2 (Minimality.Gen.lexAny_hasInwardMotion _ N.inj (lexAny_quad N cycSlab_inj cycSlab_ud (Y N v1 v2 v3) w ?_ ?_ ?_ ?_))
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact Up.lex (Or.inl (by rw [ff_5]; exact h3))
    · exact f7.lex
    · exact f8.lex
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [f0.lex, f1.lex, f2.lex, f3.lex, f4.lex, f6.lex]
  · show ¬ (⟪x 4, Y N v1 v2 v3⟫ ≤ ⟪x 1, Y N v1 v2 v3⟫ ∧ ⟪x 4, Y N v1 v2 v3⟫ ≤ ⟪x 3, Y N v1 v2 v3⟫ ∧
      ⟪x 5, Y N v1 v2 v3⟫ ≤ ⟪x 1, Y N v1 v2 v3⟫ ∧ ⟪x 5, Y N v1 v2 v3⟫ ≤ ⟪x 3, Y N v1 v2 v3⟫)
    rintro ⟨a1, a2, a3, a4⟩
    exact hc ⟨by linarith, by linarith, by linarith, by linarith⟩
  · show ¬ (⟪x 1, Y N v1 v2 v3⟫ ≤ ⟪x 4, Y N v1 v2 v3⟫ ∧ ⟪x 1, Y N v1 v2 v3⟫ ≤ ⟪x 5, Y N v1 v2 v3⟫ ∧
      ⟪x 3, Y N v1 v2 v3⟫ ≤ ⟪x 4, Y N v1 v2 v3⟫ ∧ ⟪x 3, Y N v1 v2 v3⟫ ≤ ⟪x 5, Y N v1 v2 v3⟫)
    exact hcon

/-- **Rim 1235** (the link of `x0`): in a Nopert `x2, x5` lie weakly above `x1, x3` along `v = -Y`. -/
theorem rows1235 (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (ha2 : N.a2 < 0) {v1 v2 v3 : ℝ} (w : ℝ³)
    (h3 : 0 < v3) (f0 : Dn N v1 v2 v3 w 0) (f1 : Dn N v1 v2 v3 w 1) (f2 : Dn N v1 v2 v3 w 2) (f3 : Dn N v1 v2 v3 w 3)
    (f4 : Up N v1 v2 v3 w 4) (f6 : Up N v1 v2 v3 w 6) (f7 : Up N v1 v2 v3 w 7) (f8 : Up N v1 v2 v3 w 8) :
    ⟪x 2, Y N v1 v2 v3⟫ ≤ ⟪x 1, Y N v1 v2 v3⟫ ∧ ⟪x 2, Y N v1 v2 v3⟫ ≤ ⟪x 3, Y N v1 v2 v3⟫ ∧
    ⟪x 5, Y N v1 v2 v3⟫ ≤ ⟪x 1, Y N v1 v2 v3⟫ ∧ ⟪x 5, Y N v1 v2 v3⟫ ≤ ⟪x 3, Y N v1 v2 v3⟫ := by
  have hQ := Y_self N (v1 := v1) (v2 := v2) h3
  have g0 := f0.nonpos; have g1 := f1.nonpos; have g2 := f2.nonpos; have g4 := f4.nonneg
  rw [ff_0] at g0; rw [ff_1] at g1; rw [ff_2] at g2; rw [ff_4] at g4
  have ha := N.ha0; have hh := N.hh0; have hk := N.hh2; have he := N.hb2
  have hv1 : v1 ≤ 0 := by
    by_contra hn; push Not at hn; linarith only [mul_pos hn hh, mul_pos h3 (neg_pos.2 ha), g1, hn, hh, h3, ha]
  have hcc : 0 < -N.a2 := neg_pos.2 ha2
  -- weights of x2, x5, x3 in `c v`
  obtain ⟨w5, w3, ws⟩ := weights1235 (A := -v1) (B := -N.a2 * v2 + N.b2 * v1) (C := -N.a2 * v3 + N.h2 * v1) (e := -N.b2)
    (k := N.h2) (K := N.h0 * N.a2 - N.h2 * N.a0) (M := N.a0 * N.b2 - N.a2 * N.b0) (J := N.h2 * N.b0 - N.h0 * N.b2)
    (c := -N.a2) (g5 := N.a2 * (1 - N.h0) - N.a0 * (1 - N.h2)) hk (neg_pos.2 he) N.hF5 hcc N.hF4 N.hDG5 (by ring)
    (by linarith only [mul_nonneg hcc.le (neg_nonneg.2 g0), hcc, g0, g4]) (by linarith only [mul_nonneg hcc.le g4, hcc, g0, g4])
    (by linarith only [mul_nonneg hcc.le (neg_nonneg.2 g2), hcc, g2])
  have hr : x 2 - x 1 = N.a2 • (x 4 - x 1) + N.b2 • (x 5 - x 1) + N.h2 • (x 3 - x 1) := by nf29_vec N
  have hz := congrArg (fun y => ⟪y, Y N v1 v2 v3⟫) hr
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at hz
  have hc := crossQuad (z2 := ⟪x 1, Y N v1 v2 v3⟫ - ⟪x 2, Y N v1 v2 v3⟫) (z5 := ⟪x 1, Y N v1 v2 v3⟫ - ⟪x 5, Y N v1 v2 v3⟫)
    (z3 := ⟪x 1, Y N v1 v2 v3⟫ - ⟪x 3, Y N v1 v2 v3⟫) (neg_nonneg.2 hv1) w5 w3 ws
    (by
      have h := mul_pos hcc hQ
      have e : -v1 * (⟪x 1, Y N v1 v2 v3⟫ - ⟪x 2, Y N v1 v2 v3⟫) + (-N.a2 * v2 + N.b2 * v1) *
          (⟪x 1, Y N v1 v2 v3⟫ - ⟪x 5, Y N v1 v2 v3⟫) + (-N.a2 * v3 + N.h2 * v1) *
          (⟪x 1, Y N v1 v2 v3⟫ - ⟪x 3, Y N v1 v2 v3⟫) = -N.a2 * (v1 * (⟪x 1, Y N v1 v2 v3⟫ - ⟪x 4, Y N v1 v2 v3⟫) +
          v2 * (⟪x 1, Y N v1 v2 v3⟫ - ⟪x 5, Y N v1 v2 v3⟫) + v3 * (⟪x 1, Y N v1 v2 v3⟫ - ⟪x 3, Y N v1 v2 v3⟫)) := by
        linear_combination v1 * hz
      rw [e]; exact h)
  by_contra hcon
  refine hN.2 (Minimality.Gen.lexAny_hasInwardMotion _ N.inj (lexAny_quad N cyc1235_inj cyc1235_ud (Y N v1 v2 v3) w ?_ ?_ ?_ ?_))
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact f4.lex
    · exact Up.lex (Or.inl (by rw [ff_5]; exact h3))
    · exact f6.lex
    · exact f7.lex
    · exact f8.lex
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    exacts [f0.lex, f1.lex, f2.lex, f3.lex]
  · show ¬ (⟪x 2, Y N v1 v2 v3⟫ ≤ ⟪x 1, Y N v1 v2 v3⟫ ∧ ⟪x 2, Y N v1 v2 v3⟫ ≤ ⟪x 3, Y N v1 v2 v3⟫ ∧
      ⟪x 5, Y N v1 v2 v3⟫ ≤ ⟪x 1, Y N v1 v2 v3⟫ ∧ ⟪x 5, Y N v1 v2 v3⟫ ≤ ⟪x 3, Y N v1 v2 v3⟫)
    exact hcon
  · show ¬ (⟪x 1, Y N v1 v2 v3⟫ ≤ ⟪x 2, Y N v1 v2 v3⟫ ∧ ⟪x 1, Y N v1 v2 v3⟫ ≤ ⟪x 5, Y N v1 v2 v3⟫ ∧
      ⟪x 3, Y N v1 v2 v3⟫ ≤ ⟪x 2, Y N v1 v2 v3⟫ ∧ ⟪x 3, Y N v1 v2 v3⟫ ≤ ⟪x 5, Y N v1 v2 v3⟫)
    rintro ⟨a1, a2, a3, a4⟩
    exact hc ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Rim 0143** (the link of `x2`): in a Nopert `x1, x3` lie weakly above `x0, x4` along `v = -Y`. -/
theorem rows0143 (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hb0 : 0 < N.b0) {v1 v2 v3 : ℝ} (w : ℝ³)
    (h3 : 0 < v3) (f0 : Dn N v1 v2 v3 w 0) (f1 : Up N v1 v2 v3 w 1) (f2 : Dn N v1 v2 v3 w 2) (f3 : Up N v1 v2 v3 w 3)
    (f4 : Dn N v1 v2 v3 w 4) (f6 : Dn N v1 v2 v3 w 6) (f7 : Up N v1 v2 v3 w 7) (f8 : Up N v1 v2 v3 w 8) :
    ⟪x 1, Y N v1 v2 v3⟫ ≤ ⟪x 0, Y N v1 v2 v3⟫ ∧ ⟪x 1, Y N v1 v2 v3⟫ ≤ ⟪x 4, Y N v1 v2 v3⟫ ∧
    ⟪x 3, Y N v1 v2 v3⟫ ≤ ⟪x 0, Y N v1 v2 v3⟫ ∧ ⟪x 3, Y N v1 v2 v3⟫ ≤ ⟪x 4, Y N v1 v2 v3⟫ := by
  have hQ := Y_self N (v1 := v1) (v2 := v2) h3
  have g0 := f0.nonpos; have g3 := f3.nonneg; have g4 := f4.nonpos
  rw [ff_0] at g0; rw [ff_3] at g3; rw [ff_4] at g4
  have ha := N.ha0; have hh := N.hh0; have hk := N.hh2; have he := N.hb2
  have hv2 : v2 ≤ 0 := by
    by_contra hn; push Not at hn; linarith only [mul_pos hn hk, mul_pos h3 (neg_pos.2 he), g4, hn, hk, h3, he]
  have hF : 0 ≤ N.b0 * v3 - N.h0 * v2 := by linarith only [mul_pos hb0 h3, mul_nonneg hh.le (neg_nonneg.2 hv2), hb0, h3, hh, hv2]
  obtain ⟨w4, ws⟩ := weights0143 (V := v2) (E := N.b0 * v1 - N.a0 * v2) (F := N.b0 * v3 - N.h0 * v2)
    (J := N.h2 * N.b0 - N.h0 * N.b2) (M := N.a0 * N.b2 - N.a2 * N.b0) (a := -N.a0) (n := 1 - N.b0 - N.h0)
    N.hF4 N.hDD (by linarith only [N.t345_0, hb0, g0]) hF (by linarith only [mul_nonneg hb0.le (neg_nonneg.2 g0), hb0, g0])
    (by linarith only [mul_nonneg hb0.le g3, hb0, g3]) (neg_pos.2 ha)
  have hr : x 0 - x 1 = N.a0 • (x 4 - x 1) + N.b0 • (x 5 - x 1) + N.h0 • (x 3 - x 1) := by nf29_vec N
  have hz := congrArg (fun y => ⟪y, Y N v1 v2 v3⟫) hr
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at hz
  have hc := crossQuad (z2 := ⟪x 0, Y N v1 v2 v3⟫ - ⟪x 1, Y N v1 v2 v3⟫) (z5 := ⟪x 4, Y N v1 v2 v3⟫ - ⟪x 1, Y N v1 v2 v3⟫)
    (z3 := ⟪x 3, Y N v1 v2 v3⟫ - ⟪x 1, Y N v1 v2 v3⟫) (neg_nonneg.2 hv2) (neg_nonneg.2 w4) (neg_nonpos.2 hF)
    (by linarith)
    (by
      have h := mul_pos hb0 hQ
      have e : -v2 * (⟪x 0, Y N v1 v2 v3⟫ - ⟪x 1, Y N v1 v2 v3⟫) + -(N.b0 * v1 - N.a0 * v2) *
          (⟪x 4, Y N v1 v2 v3⟫ - ⟪x 1, Y N v1 v2 v3⟫) + -(N.b0 * v3 - N.h0 * v2) *
          (⟪x 3, Y N v1 v2 v3⟫ - ⟪x 1, Y N v1 v2 v3⟫) = N.b0 * (v1 * (⟪x 1, Y N v1 v2 v3⟫ - ⟪x 4, Y N v1 v2 v3⟫) +
          v2 * (⟪x 1, Y N v1 v2 v3⟫ - ⟪x 5, Y N v1 v2 v3⟫) + v3 * (⟪x 1, Y N v1 v2 v3⟫ - ⟪x 3, Y N v1 v2 v3⟫)) := by
        linear_combination (-v2) * hz
      rw [e]; exact h)
  by_contra hcon
  refine hN.2 (Minimality.Gen.lexAny_hasInwardMotion _ N.inj (lexAny_quad N cyc0143_inj cyc0143_ud (Y N v1 v2 v3) w ?_ ?_ ?_ ?_))
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact f1.lex
    · exact f3.lex
    · exact Up.lex (Or.inl (by rw [ff_5]; exact h3))
    · exact f7.lex
    · exact f8.lex
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    exacts [f0.lex, f2.lex, f4.lex, f6.lex]
  · show ¬ (⟪x 1, Y N v1 v2 v3⟫ ≤ ⟪x 0, Y N v1 v2 v3⟫ ∧ ⟪x 1, Y N v1 v2 v3⟫ ≤ ⟪x 4, Y N v1 v2 v3⟫ ∧
      ⟪x 3, Y N v1 v2 v3⟫ ≤ ⟪x 0, Y N v1 v2 v3⟫ ∧ ⟪x 3, Y N v1 v2 v3⟫ ≤ ⟪x 4, Y N v1 v2 v3⟫)
    exact hcon
  · show ¬ (⟪x 0, Y N v1 v2 v3⟫ ≤ ⟪x 1, Y N v1 v2 v3⟫ ∧ ⟪x 0, Y N v1 v2 v3⟫ ≤ ⟪x 3, Y N v1 v2 v3⟫ ∧
      ⟪x 4, Y N v1 v2 v3⟫ ≤ ⟪x 1, Y N v1 v2 v3⟫ ∧ ⟪x 4, Y N v1 v2 v3⟫ ≤ ⟪x 3, Y N v1 v2 v3⟫)
    rintro ⟨a1, a2, a3, a4⟩
    exact hc ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Inner products in the corner frame `U = x3 - x6`, `B = x4 - x6`, `C = x5 - x6` -/

/-! ### Region theorem 1: the views 015/356 and 035/234

Letters `a = -a0, b = b0, h = h0, c = -a2, e = -b2, k = h2`; `n = 1 - b - h`, `w = 1 + c - k`. -/

/-! ### Satisfiability

Shapes `(a0, b0, h0, a2, b2, h2, s, t)` of the domain (first line of each conjunction) in the two regions. -/

end QuadView

end Minimality.H29
