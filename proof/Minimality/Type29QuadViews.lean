module

public import Minimality.Type29SlabTlt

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
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM Minimality.LexCell Minimality.GenQuad

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

open StageG StageGL5

namespace QuadView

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

theorem Up.nonneg {N : NF29 x} {v1 v2 v3 : ℝ} {w : ℝ³} {t : Fin 9} (h : Up N v1 v2 v3 w t) : 0 ≤ ff N v1 v2 v3 t := by
  rcases h with h | h
  exacts [h.le, h.1.ge]
theorem Dn.nonpos {N : NF29 x} {v1 v2 v3 : ℝ} {w : ℝ³} {t : Fin 9} (h : Dn N v1 v2 v3 w t) : ff N v1 v2 v3 t ≤ 0 := by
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

theorem cross1435 {v1 v2 v3 z3 z4 z5 : ℝ} (h1 : v1 ≤ 0) (h2 : v2 ≤ 0) (h3 : 0 < v3) (hs : v1 + v2 + v3 ≤ 0)
    (hQ : 0 < v1 * z4 + v2 * z5 + v3 * z3) : ¬ (0 ≤ z4 ∧ z3 ≤ z4 ∧ 0 ≤ z5 ∧ z3 ≤ z5) := by
  rintro ⟨a1, a2, a3, a4⟩
  rcases le_total z4 z5 with h | h
  · nlinarith [mul_nonneg (neg_nonneg.2 h2) (sub_nonneg.2 h), mul_nonneg h3.le (sub_nonneg.2 a2),
      mul_nonneg (neg_nonneg.2 hs) a1]
  · nlinarith [mul_nonneg (neg_nonneg.2 h1) (sub_nonneg.2 h), mul_nonneg h3.le (sub_nonneg.2 a4),
      mul_nonneg (neg_nonneg.2 hs) a3]

/-- `A, B ≥ 0 ≥ C`, `A + B + C ≥ 0`: the pair with weights `A, B` cannot be the low one. -/
theorem crossQuad {A B C z2 z3 z5 : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : C ≤ 0) (hs : 0 ≤ A + B + C)
    (hQ : 0 < A * z2 + B * z5 + C * z3) : ¬ (z2 ≤ 0 ∧ z2 ≤ z3 ∧ z5 ≤ 0 ∧ z5 ≤ z3) := by
  rintro ⟨a1, a2, a3, a4⟩
  rcases le_total z2 z5 with h | h
  · nlinarith [mul_nonneg hA (sub_nonneg.2 h), mul_nonneg (neg_nonneg.2 hC) (sub_nonneg.2 a4),
      mul_nonneg hs (neg_nonneg.2 a3)]
  · nlinarith [mul_nonneg hB (sub_nonneg.2 h), mul_nonneg (neg_nonneg.2 hC) (sub_nonneg.2 a2),
      mul_nonneg hs (neg_nonneg.2 a1)]

/-- The weights of `x2, x5, x3` for the rim 1235 have the signs of `crossQuad`. -/
theorem weights1235 {A B C e k K M J c g5 : ℝ} (hk : 0 < k) (he : 0 < e) (hK : 0 < K) (hc : 0 < c)
    (hJ : 0 < J) (hG : 0 < M + g5) (hid : k * M - e * K = c * J)
    (f0 : K * B + M * C ≤ 0) (f4 : 0 ≤ k * B + e * C) (f2 : g5 * B ≤ M * (A + C)) :
    0 ≤ B ∧ C ≤ 0 ∧ 0 ≤ A + B + C := by
  have hC : C ≤ 0 := by
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg hK.le f4, mul_nonneg hk.le (neg_nonneg.2 f0), mul_pos hn (mul_pos hc hJ)]
  have hB : 0 ≤ B := by
    by_contra hn
    push Not at hn
    nlinarith [mul_pos hk (neg_pos.2 hn), mul_nonneg he.le (neg_nonneg.2 hC)]
  refine ⟨hB, hC, ?_⟩
  by_contra hn
  push Not at hn
  have hM : 0 < M := by
    by_contra h; push Not at h
    nlinarith [mul_pos he hK, mul_pos hc hJ, mul_nonneg hk.le (neg_nonneg.2 h)]
  nlinarith [mul_pos hM (neg_pos.2 hn), mul_nonneg hG.le hB]

/-- The weights of `x0, x4, x3` for the rim 0143. -/
theorem weights0143 {V E F J M a n : ℝ} (hJ : 0 < J) (hM : 0 < M) (han : 0 < a + n) (hF : 0 ≤ F)
    (f0 : J * E + M * F ≤ 0) (f3 : 0 ≤ n * E - a * (V + F)) (ha : 0 < a) : E ≤ 0 ∧ V + E + F ≤ 0 := by
  have hE : E ≤ 0 := by
    by_contra hn
    push Not at hn
    nlinarith [mul_pos hJ hn, mul_nonneg hM.le hF]
  refine ⟨hE, ?_⟩
  by_contra hn
  push Not at hn
  nlinarith [mul_pos ha hn, mul_nonneg han.le (neg_nonneg.2 hE)]

/-! ### The rows of a Nopert -/

def cyc1235 : ZMod 4 → Fin 7 := ![1, 2, 3, 5]

theorem cyc1235_inj : Function.Injective cyc1235 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

theorem cyc1235_ud : S0xCycUD s0x_S29 cyc1235 ({4, 5, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 3} : Finset (Fin 9)) := by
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
theorem Y_self (N : NF29 x) {v1 v2 v3 : ℝ} (h3 : 0 < v3) :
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
theorem rows1435 (N : NF29 x) (hN : IsNopert (univ.image x)) {v1 v2 v3 : ℝ} (w : ℝ³) (h3 : 0 < v3)
    (f0 : Dn N v1 v2 v3 w 0) (f1 : Dn N v1 v2 v3 w 1) (f2 : Dn N v1 v2 v3 w 2) (f3 : Dn N v1 v2 v3 w 3)
    (f4 : Dn N v1 v2 v3 w 4) (f6 : Dn N v1 v2 v3 w 6) (f7 : Up N v1 v2 v3 w 7) (f8 : Up N v1 v2 v3 w 8) :
    ⟪x 1, Y N v1 v2 v3⟫ ≤ ⟪x 4, Y N v1 v2 v3⟫ ∧ ⟪x 1, Y N v1 v2 v3⟫ ≤ ⟪x 5, Y N v1 v2 v3⟫ ∧
    ⟪x 3, Y N v1 v2 v3⟫ ≤ ⟪x 4, Y N v1 v2 v3⟫ ∧ ⟪x 3, Y N v1 v2 v3⟫ ≤ ⟪x 5, Y N v1 v2 v3⟫ := by
  have hQ := Y_self N (v1 := v1) (v2 := v2) h3
  have g1 := f1.nonpos; have g4 := f4.nonpos; have g7 := f7.nonneg; have g8 := f8.nonneg
  rw [ff_1] at g1; rw [ff_4] at g4; rw [ff_7] at g7; rw [ff_8] at g8
  have ha := N.ha0; have hh := N.hh0; have hk := N.hh2; have he := N.hb2; have hS := N.hst
  have hv1 : v1 ≤ 0 := by
    by_contra hn; push Not at hn; nlinarith [mul_pos hn hh, mul_pos h3 (neg_pos.2 ha)]
  have hv2 : v2 ≤ 0 := by
    by_contra hn; push Not at hn; nlinarith [mul_pos hn hk, mul_pos h3 (neg_pos.2 he)]
  have hs : v1 + v2 + v3 ≤ 0 := by
    by_contra hn; push Not at hn
    have : v3 * (N.s + N.t - 1) + (v2 * (N.s - 1) - (v1 + v3) * N.t) + (v1 * (N.t - 1) - (v2 + v3) * N.s) =
      -(v1 + v2 + v3) := by ring
    nlinarith [mul_pos h3 (by linarith : 0 < N.s + N.t - 1)]
  have hc := cross1435 hv1 hv2 h3 hs hQ
  by_contra hcon
  refine hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj (lexAny_quad N cycSlab_inj cycSlab_ud (Y N v1 v2 v3) w ?_ ?_ ?_ ?_))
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
theorem rows1235 (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) {v1 v2 v3 : ℝ} (w : ℝ³)
    (h3 : 0 < v3) (f0 : Dn N v1 v2 v3 w 0) (f1 : Dn N v1 v2 v3 w 1) (f2 : Dn N v1 v2 v3 w 2) (f3 : Dn N v1 v2 v3 w 3)
    (f4 : Up N v1 v2 v3 w 4) (f6 : Up N v1 v2 v3 w 6) (f7 : Up N v1 v2 v3 w 7) (f8 : Up N v1 v2 v3 w 8) :
    ⟪x 2, Y N v1 v2 v3⟫ ≤ ⟪x 1, Y N v1 v2 v3⟫ ∧ ⟪x 2, Y N v1 v2 v3⟫ ≤ ⟪x 3, Y N v1 v2 v3⟫ ∧
    ⟪x 5, Y N v1 v2 v3⟫ ≤ ⟪x 1, Y N v1 v2 v3⟫ ∧ ⟪x 5, Y N v1 v2 v3⟫ ≤ ⟪x 3, Y N v1 v2 v3⟫ := by
  have hQ := Y_self N (v1 := v1) (v2 := v2) h3
  have g0 := f0.nonpos; have g1 := f1.nonpos; have g2 := f2.nonpos; have g4 := f4.nonneg
  rw [ff_0] at g0; rw [ff_1] at g1; rw [ff_2] at g2; rw [ff_4] at g4
  have ha := N.ha0; have hh := N.hh0; have hk := N.hh2; have he := N.hb2
  have hv1 : v1 ≤ 0 := by
    by_contra hn; push Not at hn; nlinarith [mul_pos hn hh, mul_pos h3 (neg_pos.2 ha)]
  have hcc : 0 < -N.a2 := neg_pos.2 ha2
  -- weights of x2, x5, x3 in `c v`
  obtain ⟨w5, w3, ws⟩ := weights1235 (A := -v1) (B := -N.a2 * v2 + N.b2 * v1) (C := -N.a2 * v3 + N.h2 * v1) (e := -N.b2)
    (k := N.h2) (K := N.h0 * N.a2 - N.h2 * N.a0) (M := N.a0 * N.b2 - N.a2 * N.b0) (J := N.h2 * N.b0 - N.h0 * N.b2)
    (c := -N.a2) (g5 := N.a2 * (1 - N.h0) - N.a0 * (1 - N.h2)) hk (neg_pos.2 he) N.hF5 hcc N.hF4 N.hDG5 (by ring)
    (by nlinarith [mul_nonneg hcc.le (neg_nonneg.2 g0)]) (by nlinarith [mul_nonneg hcc.le g4])
    (by nlinarith [mul_nonneg hcc.le (neg_nonneg.2 g2)])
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
  refine hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj (lexAny_quad N cyc1235_inj cyc1235_ud (Y N v1 v2 v3) w ?_ ?_ ?_ ?_))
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
theorem rows0143 (N : NF29 x) (hN : IsNopert (univ.image x)) (hb0 : 0 < N.b0) {v1 v2 v3 : ℝ} (w : ℝ³)
    (h3 : 0 < v3) (f0 : Dn N v1 v2 v3 w 0) (f1 : Up N v1 v2 v3 w 1) (f2 : Dn N v1 v2 v3 w 2) (f3 : Up N v1 v2 v3 w 3)
    (f4 : Dn N v1 v2 v3 w 4) (f6 : Dn N v1 v2 v3 w 6) (f7 : Up N v1 v2 v3 w 7) (f8 : Up N v1 v2 v3 w 8) :
    ⟪x 1, Y N v1 v2 v3⟫ ≤ ⟪x 0, Y N v1 v2 v3⟫ ∧ ⟪x 1, Y N v1 v2 v3⟫ ≤ ⟪x 4, Y N v1 v2 v3⟫ ∧
    ⟪x 3, Y N v1 v2 v3⟫ ≤ ⟪x 0, Y N v1 v2 v3⟫ ∧ ⟪x 3, Y N v1 v2 v3⟫ ≤ ⟪x 4, Y N v1 v2 v3⟫ := by
  have hQ := Y_self N (v1 := v1) (v2 := v2) h3
  have g0 := f0.nonpos; have g3 := f3.nonneg; have g4 := f4.nonpos
  rw [ff_0] at g0; rw [ff_3] at g3; rw [ff_4] at g4
  have ha := N.ha0; have hh := N.hh0; have hk := N.hh2; have he := N.hb2
  have hv2 : v2 ≤ 0 := by
    by_contra hn; push Not at hn; nlinarith [mul_pos hn hk, mul_pos h3 (neg_pos.2 he)]
  have hF : 0 ≤ N.b0 * v3 - N.h0 * v2 := by nlinarith [mul_pos hb0 h3, mul_nonneg hh.le (neg_nonneg.2 hv2)]
  obtain ⟨w4, ws⟩ := weights0143 (V := v2) (E := N.b0 * v1 - N.a0 * v2) (F := N.b0 * v3 - N.h0 * v2)
    (J := N.h2 * N.b0 - N.h0 * N.b2) (M := N.a0 * N.b2 - N.a2 * N.b0) (a := -N.a0) (n := 1 - N.b0 - N.h0)
    N.hF4 N.hDD (by linarith [N.t345_0]) hF (by nlinarith [mul_nonneg hb0.le (neg_nonneg.2 g0)])
    (by nlinarith [mul_nonneg hb0.le g3]) (neg_pos.2 ha)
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
  refine hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj (lexAny_quad N SlabT.cyc0143_inj SlabT.cyc0143_ud (Y N v1 v2 v3) w ?_ ?_ ?_ ?_))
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

theorem inner3 (U B C : ℝ³) (a b c u q r : ℝ) : ⟪a • U + b • B + c • C, u • U + q • B + r • C⟫ =
    a * u * ⟪U, U⟫ + b * q * ⟪B, B⟫ + c * r * ⟪C, C⟫ + (a * q + b * u) * ⟪U, B⟫ + (a * r + c * u) * ⟪U, C⟫ +
      (b * r + c * q) * ⟪B, C⟫ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm U B, real_inner_comm U C, real_inner_comm B C]; ring

/-- A row `x i ≤ x j` at `Y`, in the corner frame: `S (x i - x j) = α U + β B + γ C` and `m v = u U + q B + r C`. -/
theorem row_frame (N : NF29 x) {i j : Fin 7} {v1 v2 v3 m α β γ u q r : ℝ} (hm : 0 < m)
    (h : ⟪x i, Y N v1 v2 v3⟫ ≤ ⟪x j, Y N v1 v2 v3⟫)
    (e1 : (N.s + N.t - 1) • (x j - x i) = α • (x 3 - x 6) + β • (x 4 - x 6) + γ • (x 5 - x 6))
    (e2 : m • Y N v1 v2 v3 = -(u • (x 3 - x 6) + q • (x 4 - x 6) + r • (x 5 - x 6))) :
    α * u * ⟪x 3 - x 6, x 3 - x 6⟫ + β * q * ⟪x 4 - x 6, x 4 - x 6⟫ + γ * r * ⟪x 5 - x 6, x 5 - x 6⟫ +
      (α * q + β * u) * ⟪x 3 - x 6, x 4 - x 6⟫ + (α * r + γ * u) * ⟪x 3 - x 6, x 5 - x 6⟫ +
      (β * r + γ * q) * ⟪x 4 - x 6, x 5 - x 6⟫ ≤ 0 := by
  rw [← inner3, ← e1]
  have e3 : u • (x 3 - x 6) + q • (x 4 - x 6) + r • (x 5 - x 6) = -(m • Y N v1 v2 v3) := by rw [e2, neg_neg]
  rw [e3, inner_neg_right, real_inner_smul_left, real_inner_smul_right, inner_sub_left]
  have hS : 0 < N.s + N.t - 1 := by linarith [N.hst]
  have := mul_nonneg hS.le (mul_nonneg hm.le (sub_nonneg.2 h))
  linarith

theorem facet_lt {N : NF29 x} {t : Fin 9} {i j : Fin 7} (hi : i ∉ s0x_S29 t) (hj : j ∈ s0x_S29 t) :
    ⟪(s0x_fac29 N.facets).N t, x i - x j⟫ < 0 := by
  rw [(s0x_fac29 N.facets).inner_sub, (s0x_fac29 N.facets).zero t j hj]
  linarith [(s0x_fac29 N.facets).neg t i hi]
theorem facet_gt {N : NF29 x} {t : Fin 9} {i j : Fin 7} (hi : i ∈ s0x_S29 t) (hj : j ∉ s0x_S29 t) :
    0 < ⟪(s0x_fac29 N.facets).N t, x i - x j⟫ := by
  rw [(s0x_fac29 N.facets).inner_sub, (s0x_fac29 N.facets).zero t i hi]
  linarith [(s0x_fac29 N.facets).neg t j hj]

/-! ### Region theorem 1: the views 015/356 and 035/234

Letters `a = -a0, b = b0, h = h0, c = -a2, e = -b2, k = h2`; `n = 1 - b - h`, `w = 1 + c - k`. -/

/-- Shape conditions of `closed_BI_DG`. -/
structure RegionBIDG (a b h c e k s t : ℝ) : Prop where
  A1 : h * s < a
  A2 : a * (1 - t) < s * (b + h)
  A4 : 0 < k * (a * (1 - t) - h * s) + e * h * s
  A5 : 0 < e * s * (a - h) + (1 + c - k) * (a * (1 - t) - h * s)
  A6 : (1 - b - h) * (1 + c - k) < a * e
  A7 : a * e + b * (1 + c - k) - e * h < 1 + c - k
  A8 : a * (e - k) < (1 - b - h) * (1 + c)
  UU : (a - h * s) * (a * e - (1 - b - h) * (1 + c - k)) < (a + (1 - b - h)) * (1 - k) * (h * s)
  UC : (a - h * s) * (s + t - 1) * (a * e - (1 - b - h) * (1 + c - k)) ≤
    (a + (1 - b - h)) * ((t * (1 + c - k) - e * (s - 1)) * a - (1 - k) * (a - h * s) * (s + t - 1))

/-- The certificate: rows `x3 ≤ x2` at 015/356 and `x5 ≤ x3` at 035/234 contradict `OB6`. -/
theorem alg_BIDG {a b h c e k s t uu ub uc bb bc cc : ℝ} (H : RegionBIDG a b h c e k s t) (hh : 0 < h) (hs : 0 < s)
    (hS : 0 < s + t - 1) (han : 0 < a + (1 - b - h)) (hLb : 0 < s * (1 + e - k) + c * (1 - t))
    (hq3 : 0 < s * (1 - b - h) + a * (1 - t)) (hew : 0 < e + (1 + c - k)) (hE35 : (1 - b - h) * c < a * (1 + e - k))
    (huu : 0 < uu) (hub : ub ≤ 0) (huc : uc ≤ 0) (hbc : bc ≤ 0)
    (r1 : (s + t - 1) * (1 - k) * (h * s) * uu + -(s * (1 + e - k) + c * (1 - t)) * 0 * bb +
      -(t * (1 + c - k) - e * (s - 1)) * (a - h * s) * cc +
      ((s + t - 1) * (1 - k) * 0 + -(s * (1 + e - k) + c * (1 - t)) * (h * s)) * ub +
      ((s + t - 1) * (1 - k) * (a - h * s) + -(t * (1 + c - k) - e * (s - 1)) * (h * s)) * uc +
      (-(s * (1 + e - k) + c * (1 - t)) * (a - h * s) + -(t * (1 + c - k) - e * (s - 1)) * 0) * bc ≤ 0)
    (r2 : -(s + t - 1) * ((s + t - 1) * (a * e - (1 - b - h) * (1 + c - k))) * uu +
      0 * ((s * (1 - b - h) + a * (1 - t)) * (e + (1 + c - k))) * bb +
      (s + t - 1) * ((a + (1 - b - h)) * (t * (1 + c - k) - e * (s - 1))) * cc +
      (-(s + t - 1) * ((s * (1 - b - h) + a * (1 - t)) * (e + (1 + c - k))) +
        0 * ((s + t - 1) * (a * e - (1 - b - h) * (1 + c - k)))) * ub +
      (-(s + t - 1) * ((a + (1 - b - h)) * (t * (1 + c - k) - e * (s - 1))) +
        (s + t - 1) * ((s + t - 1) * (a * e - (1 - b - h) * (1 + c - k)))) * uc +
      (0 * ((a + (1 - b - h)) * (t * (1 + c - k) - e * (s - 1))) +
        (s + t - 1) * ((s * (1 - b - h) + a * (1 - t)) * (e + (1 + c - k)))) * bc ≤ 0) : False := by
  have hA : 0 < a - h * s := sub_pos.2 H.A1
  set S := s + t - 1 with hSd
  have c1 : 0 < S * ((a + (1 - b - h)) * (1 - k) * (h * s) - (a - h * s) * (a * e - (1 - b - h) * (1 + c - k))) :=
    mul_pos hS (sub_pos.2 H.UU)
  have c2 : 0 ≤ (a + (1 - b - h)) * (s * (1 + e - k) + c * (1 - t)) * (h * s) +
      (a - h * s) * ((s * (1 - b - h) + a * (1 - t)) * (e + (1 + c - k))) := by positivity
  have c3 := sub_nonneg.2 H.UC
  have c4 : 0 ≤ (a - h * s) * S * (a * (1 + e - k) - (1 - b - h) * c) :=
    mul_nonneg (mul_pos hA hS).le (sub_nonneg.2 hE35.le)
  have key : S * ((a + (1 - b - h)) * ((s + t - 1) * (1 - k) * (h * s) * uu + -(s * (1 + e - k) + c * (1 - t)) * 0 * bb +
      -(t * (1 + c - k) - e * (s - 1)) * (a - h * s) * cc +
      ((s + t - 1) * (1 - k) * 0 + -(s * (1 + e - k) + c * (1 - t)) * (h * s)) * ub +
      ((s + t - 1) * (1 - k) * (a - h * s) + -(t * (1 + c - k) - e * (s - 1)) * (h * s)) * uc +
      (-(s * (1 + e - k) + c * (1 - t)) * (a - h * s) + -(t * (1 + c - k) - e * (s - 1)) * 0) * bc)) +
      (a - h * s) * (-(s + t - 1) * ((s + t - 1) * (a * e - (1 - b - h) * (1 + c - k))) * uu +
      0 * ((s * (1 - b - h) + a * (1 - t)) * (e + (1 + c - k))) * bb +
      (s + t - 1) * ((a + (1 - b - h)) * (t * (1 + c - k) - e * (s - 1))) * cc +
      (-(s + t - 1) * ((s * (1 - b - h) + a * (1 - t)) * (e + (1 + c - k))) +
        0 * ((s + t - 1) * (a * e - (1 - b - h) * (1 + c - k)))) * ub +
      (-(s + t - 1) * ((a + (1 - b - h)) * (t * (1 + c - k) - e * (s - 1))) +
        (s + t - 1) * ((s + t - 1) * (a * e - (1 - b - h) * (1 + c - k)))) * uc +
      (0 * ((a + (1 - b - h)) * (t * (1 + c - k) - e * (s - 1))) +
        (s + t - 1) * ((s * (1 - b - h) + a * (1 - t)) * (e + (1 + c - k)))) * bc) =
      S * (S * ((a + (1 - b - h)) * (1 - k) * (h * s) - (a - h * s) * (a * e - (1 - b - h) * (1 + c - k))) * uu +
        ((a + (1 - b - h)) * (s * (1 + e - k) + c * (1 - t)) * (h * s) +
          (a - h * s) * ((s * (1 - b - h) + a * (1 - t)) * (e + (1 + c - k)))) * -ub +
        ((a + (1 - b - h)) * ((t * (1 + c - k) - e * (s - 1)) * a - (1 - k) * (a - h * s) * S) -
          (a - h * s) * S * (a * e - (1 - b - h) * (1 + c - k))) * -uc +
        (a - h * s) * S * (a * (1 + e - k) - (1 - b - h) * c) * -bc) := by
    rw [hSd]; ring
  have p1 := mul_pos c1 huu
  have p2 := mul_nonneg c2 (neg_nonneg.2 hub)
  have p3 := mul_nonneg c3 (neg_nonneg.2 huc)
  have p4 := mul_nonneg c4 (neg_nonneg.2 hbc)
  have q1 := mul_nonneg hS.le (mul_nonneg han.le (neg_nonneg.2 r1))
  have q2 := mul_nonneg hA.le (neg_nonneg.2 r2)
  have := mul_pos hS (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg p1 p2) p3) p4)
  linarith

/-- 012 is down when 015 and 124 are. -/
theorem f012_neg {a b h c e k v1 v2 u : ℝ} (hb : 0 < b) (hh : 0 < h) (he : 0 < e) (hk : 0 < k) (hu : 0 < u)
    (hK : 0 < a * k - c * h) (f1 : h * v1 + a * u < 0) (f4 : k * v2 + e * u < 0) :
    v1 * (k * b + h * e) + v2 * (a * k - c * h) + u * (a * e + b * c) < 0 := by
  have hv2 : v2 < 0 := by by_contra hn; push Not at hn; nlinarith [mul_nonneg hk.le hn, mul_pos he hu]
  have h1 : b * (k * v1 + c * u) < 0 := by
    refine mul_neg_of_pos_of_neg hb ?_
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg hh.le hn, mul_pos hk (neg_pos.2 f1), mul_pos hu hK]
  nlinarith [mul_pos he (neg_pos.2 f1), mul_pos (neg_pos.2 hv2) hK]

set_option maxHeartbeats 2000000 in
/-- **Region theorem 1.**  On `RegionBIDG` no type-29 solid of the Stage G domain is a Nopert. -/
theorem closed_BI_DG (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (H : RegionBIDG (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t) : False := by
  have ha := neg_pos.2 N.ha0; have hb := hD.hb0; have hh := N.hh0; have hc := neg_pos.2 hD.ha2
  have he := neg_pos.2 N.hb2; have hk := N.hh2; have hs := N.hs; have ht := N.ht
  have hS : 0 < N.s + N.t - 1 := by linarith [N.hst]
  have hM := N.hDD; have hK := N.hF5; have hG5 := N.hDG5; have hE35 := N.hE35; have hE24 := N.hE24
  have h035 := N.d035; have h234 := N.d234; have h0 := N.t345_0; have h2 := N.t345_2
  have hq3 : 0 < N.s * (1 - N.b0 - N.h0) + -N.a0 * (1 - N.t) := by linarith
  have hew : 0 < -N.b2 + (1 + -N.a2 - N.h2) := by linarith
  have hu : 0 < -N.a0 * -N.b2 - (1 - N.b0 - N.h0) * (1 + -N.a2 - N.h2) := sub_pos.2 H.A6
  have hA := H.A1
  -- the view 015/356, rim 1235
  have R1 := (rows1235 N hN hD.ha2 (v1 := N.a0 * N.s) (v2 := -N.a0 * (1 - N.t) - N.h0 * N.s) (v3 := N.h0 * N.s)
    (x 6 - x 1) (mul_pos hh hs)
    (Or.inl (by rw [ff_0]; linarith [mul_pos hK (sub_pos.2 H.A2)]))
    (Or.inr ⟨by rw [ff_1]; ring, facet_lt (by decide) (by decide)⟩)
    (Or.inl (by
      rw [ff_2]
      have e1 : 0 < N.s - (N.s * (N.b0 + N.h0) - -N.a0 * (1 - N.t)) := by linarith
      linarith [mul_pos hG5 (sub_pos.2 H.A2), mul_pos hM e1]))
    (Or.inl (by rw [ff_3]; linarith [mul_pos ha hq3]))
    (Or.inl (by rw [ff_4]; linarith [H.A4]))
    (Or.inl (by rw [ff_6]; linarith [H.A5]))
    (Or.inl (by rw [ff_7]; linarith [mul_pos hS (sub_pos.2 H.A1)]))
    (Or.inr ⟨by rw [ff_8]; ring, facet_gt (by decide) (by decide)⟩)).2.1
  -- the view 035/234, rim 1435
  have k1 : N.h0 * (-(-N.a0 * (-N.b2 + (1 + -N.a2 - N.h2)))) +
      -N.a0 * (-N.a0 * -N.b2 - (1 - N.b0 - N.h0) * (1 + -N.a2 - N.h2)) < 0 := by
    linarith [mul_pos ha (sub_pos.2 H.A7)]
  have k4 : N.h2 * (-(-N.b2 * (-N.a0 + (1 - N.b0 - N.h0)))) +
      -N.b2 * (-N.a0 * -N.b2 - (1 - N.b0 - N.h0) * (1 + -N.a2 - N.h2)) < 0 := by
    linarith [mul_pos he (sub_pos.2 H.A8)]
  have R2 := (rows1435 N hN (v1 := -(-N.a0 * (-N.b2 + (1 + -N.a2 - N.h2)))) (v2 := -(-N.b2 * (-N.a0 + (1 - N.b0 - N.h0))))
    (v3 := -N.a0 * -N.b2 - (1 - N.b0 - N.h0) * (1 + -N.a2 - N.h2)) (x 1 - x 3) hu
    (Or.inl (by
      rw [ff_0]
      have := f012_neg (c := -N.a2) hb hh he hk hu (by linarith) k1 k4
      linarith))
    (Or.inl (by rw [ff_1]; linarith))
    (Or.inl (by rw [ff_2]; linarith [mul_pos hG5 hE24]))
    (Or.inr ⟨by rw [ff_3]; ring, facet_lt (by decide) (by decide)⟩)
    (Or.inl (by rw [ff_4]; linarith))
    (Or.inr ⟨by rw [ff_6]; ring, facet_lt (by decide) (by decide)⟩)
    (Or.inl (by rw [ff_7]; linarith [mul_pos (by linarith : 0 < -N.a0 + (1 - N.b0 - N.h0)) h234]))
    (Or.inl (by rw [ff_8]; linarith [mul_pos hq3 hew]))).2.2.2
  have r1 := row_frame N one_pos R1 (α := (N.s + N.t - 1) * (1 - N.h2))
    (β := -(N.s * (1 + -N.b2 - N.h2) + -N.a2 * (1 - N.t))) (γ := -(N.t * (1 + -N.a2 - N.h2) - -N.b2 * (N.s - 1)))
    (u := N.h0 * N.s) (q := 0) (r := -N.a0 - N.h0 * N.s) (by nf29_vec N) (by unfold Y; nf29_vec N)
  have r2 := row_frame N hS R2 (α := -(N.s + N.t - 1)) (β := 0) (γ := N.s + N.t - 1)
    (u := (N.s + N.t - 1) * (-N.a0 * -N.b2 - (1 - N.b0 - N.h0) * (1 + -N.a2 - N.h2)))
    (q := (N.s * (1 - N.b0 - N.h0) + -N.a0 * (1 - N.t)) * (-N.b2 + (1 + -N.a2 - N.h2)))
    (r := (-N.a0 + (1 - N.b0 - N.h0)) * (N.t * (1 + -N.a2 - N.h2) - -N.b2 * (N.s - 1)))
    (by nf29_vec N) (by unfold Y; nf29_vec N)
  have hLb : 0 < N.s * (1 + -N.b2 - N.h2) + -N.a2 * (1 - N.t) := by
    -- `x2` is strictly inside 356
    have h8 := (s0x_fac29 N.facets).neg 8 2 (by decide)
    rw [stageG_fval, slk_356] at h8
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h8
    by_contra hn; push Not at hn
    linarith [mul_nonneg (stageG_D2pos N).le (neg_nonneg.2 hn)]
  exact alg_BIDG H hh hs hS (by linarith) hLb hq3 hew (by linarith)
    (real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))) hD.hOB.1 hD.hOB.2.1 hD.hOB.2.2 r1 r2

/-! ### Region theorem 2: three views with the rim 0143 -/

/-- Shape conditions of `closed_0143`.  `M = ae + bc`, `J = bk + eh`, `K = ak - ch`, `g = -g5`, `R, r` the data of facet 023
(`r/R` is the ratio of the view 346/023), `p` a ratio larger than `r/R`. -/
structure Region0143 (a b h c e k s t M J K g R r p : ℝ) : Prop where
  hg : 0 < g
  hr : 0 < r
  hp : r < p * R
  -- the view `p U + B`
  D0 : p * (M - s * J - t * K) < (s - 1) * J + t * K
  D1 : h * (s - 1) < p * (a - h * s)
  D3 : p * (s * (1 - b - h) + a * (1 - t)) < a * t - (s - 1) * (1 - b - h)
  D4 : p * (e - k * t) < k * t
  -- the view 346/023
  C0 : r * (M - s * J - t * K) < R * ((s - 1) * J + t * K)
  C1 : R * (h * (s - 1)) < r * (a - h * s)
  -- the view 015/023
  B4 : g * J < k * M
  B6 : g * (a * e + b * (1 + c - k) - e * h) < (1 + c - k) * M
  B7 : 0 < (1 - s) * M + g * (t * (a - h) + b * (s - 1))
  -- the certificate
  I0 : p * (s - 1) * M ≤ g * (t * (a - h) + b * (s - 1)) * (1 + p)
  I1 : g * (b + t * h) * (1 + p) < p * M
  I2 : (s - 1) * p * (R + r) * M ≤ r * g * (t * (a - h) + b * (s - 1)) * (1 + p)

/-- The certificate of `closed_0143`. -/
theorem alg_0143 {b t S g R p L T1 T2 ub uc bb X0 X3 X1 : ℝ} (hS : 0 < S) (hg : 0 < g) (hR : 0 < R) (hb : 0 < b)
    (ht : 0 < t) (ht1 : t ≤ 1) (hp : 0 < p) (hL : 0 ≤ L) (h1 : 0 < T1) (h2 : 0 ≤ T2) (hbb : 0 < bb) (hub : ub ≤ 0) (huc : uc ≤ 0)
    (r0 : X0 ≤ 0) (r3 : X3 ≤ 0) (r1 : X1 ≤ 0)
    (key : S * (g * t * R * X0 + L * X1) + p * t * R * X3 = S * (S * R * T1 * bb +
      -(S * R * T1 + (1 - t) * T2 + S * g * R * (1 + p) * b) * ub + -(t * T2) * uc)) : False := by
  have p1 : 0 < S * R * T1 * bb := by positivity
  have hc : 0 ≤ S * R * T1 + (1 - t) * T2 + S * g * R * (1 + p) * b := by
    have := mul_nonneg (sub_nonneg.2 ht1) h2
    positivity
  have p2 := mul_nonneg hc (neg_nonneg.2 hub)
  have p3 := mul_nonneg (mul_nonneg ht.le h2) (neg_nonneg.2 huc)
  have q0 := mul_nonneg (mul_pos (mul_pos hg ht) hR).le (neg_nonneg.2 r0)
  have q3 := mul_nonneg (mul_pos (mul_pos hp ht) hR).le (neg_nonneg.2 r3)
  have q1 := mul_nonneg hL (neg_nonneg.2 r1)
  have q4 := mul_nonneg hS.le (add_nonneg q0 q1)
  have q5 := mul_pos hS (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg p1 p2) p3)
  linarith

/-- The view `p' U + q' B` of the plane of 346 as a `Y`, rim 0143: the four rows. -/
theorem rows0143_346 (N : NF29 x) (hN : IsNopert (univ.image x)) (hb0 : 0 < N.b0) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (f0 : ff N (q - N.s * (p + q)) (-(N.t * (p + q))) p 0 < 0) (f1 : 0 < ff N (q - N.s * (p + q)) (-(N.t * (p + q))) p 1)
    (f2 : ff N (q - N.s * (p + q)) (-(N.t * (p + q))) p 2 ≤ 0) (f3 : 0 < ff N (q - N.s * (p + q)) (-(N.t * (p + q))) p 3)
    (f4 : ff N (q - N.s * (p + q)) (-(N.t * (p + q))) p 4 < 0) :
    ⟪x 1, Y N (q - N.s * (p + q)) (-(N.t * (p + q))) p⟫ ≤ ⟪x 0, Y N (q - N.s * (p + q)) (-(N.t * (p + q))) p⟫ ∧
    ⟪x 1, Y N (q - N.s * (p + q)) (-(N.t * (p + q))) p⟫ ≤ ⟪x 4, Y N (q - N.s * (p + q)) (-(N.t * (p + q))) p⟫ := by
  have hS : 0 < N.s + N.t - 1 := by linarith [N.hst]
  have R := rows0143 N hN hb0 (v1 := q - N.s * (p + q)) (v2 := -(N.t * (p + q))) (v3 := p) (x 6 - x 0) hp (Or.inl f0)
    (Or.inl f1) (by
      rcases lt_or_eq_of_le f2 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, facet_lt (by decide) (by decide)⟩)
    (Or.inl f3) (Or.inl f4)
    (Or.inl (by rw [ff_6]; linarith [mul_pos (add_pos hp hq) N.d234]))
    (Or.inr ⟨by rw [ff_7]; ring, facet_gt (by decide) (by decide)⟩)
    (Or.inl (by rw [ff_8]; linarith [mul_pos hq hS]))
  exact ⟨R.1, R.2.1⟩

set_option maxHeartbeats 2000000 in
/-- **Region theorem 2.**  On `Region0143` (some `p`) no type-29 solid of the Stage G domain with `t ≤ 1` is a Nopert. -/
theorem closed_0143 (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht1 : N.t ≤ 1) {M J K g R r p : ℝ}
    (hMd : M = N.a0 * N.b2 - N.a2 * N.b0) (hJd : J = N.h2 * N.b0 - N.h0 * N.b2) (hKd : K = N.h0 * N.a2 - N.h2 * N.a0)
    (hgd : g = -(N.a2 * (1 - N.h0) - N.a0 * (1 - N.h2)))
    (hRd : R = M + N.s * (N.b0 * (1 - N.h2) - N.b2 * (1 - N.h0)) - N.t * g)
    (hrd : r = (1 - N.s) * (N.b0 * (1 - N.h2) - N.b2 * (1 - N.h0)) + N.t * g)
    (H : Region0143 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t M J K g R r p) : False := by
  have ha := neg_pos.2 N.ha0; have hb := hD.hb0; have hh := N.hh0; have hc := neg_pos.2 hD.ha2
  have he := neg_pos.2 N.hb2; have hk := N.hh2; have hs := N.hs; have ht := N.ht
  have hS : 0 < N.s + N.t - 1 := by linarith [N.hst]
  have hM : 0 < M := by rw [hMd]; exact N.hDD
  have hK : 0 < K := by rw [hKd]; exact N.hF5
  have hMg : 0 < M - g := by rw [hMd, hgd]; linarith [N.hDG5]
  have hR : 0 < R := by rw [hRd, hMd, hgd]; linarith [N.d023]
  have h035 := N.d035
  have hq3 : 0 < N.s * (1 - N.b0 - N.h0) + -N.a0 * (1 - N.t) := by linarith
  obtain ⟨hg, hr, hp, D0, D1, D3, D4, C0, C1, B4, B6, B7, I0, I1, I2⟩ := H
  have hp0 : 0 < p := by
    by_contra hn; push Not at hn; linarith [mul_nonneg (neg_nonneg.2 hn) hR.le]
  have hr2 : r = (1 - N.s) * (N.b0 * (1 - N.h2) - N.b2 * (1 - N.h0)) - N.t * (N.a2 * (1 - N.h0) - N.a0 * (1 - N.h2)) := by
    rw [hrd, hgd]; ring
  have hR2 : R = N.a0 * N.b2 - N.a2 * N.b0 + N.s * (N.b0 * (1 - N.h2) - N.b2 * (1 - N.h0)) +
      N.t * (N.a2 * (1 - N.h0) - N.a0 * (1 - N.h2)) := by rw [hRd, hMd, hgd]; ring
  have e2 : ∀ p' q' : ℝ, ff N (q' - N.s * (p' + q')) (-(N.t * (p' + q'))) p' 2 = q' * r - p' * R := by
    intro p' q'; rw [ff_2, hr2, hR2]; ring
  have e0 : ∀ p' q' : ℝ, ff N (q' - N.s * (p' + q')) (-(N.t * (p' + q'))) p' 0 =
      p' * (M - N.s * J - N.t * K) - q' * ((N.s - 1) * J + N.t * K) := by
    intro p' q'; rw [ff_0, hMd, hJd, hKd]; ring
  -- view `p U + B`
  have R0 := (rows0143_346 N hN hb hp0 one_pos (by rw [e0]; linarith) (by rw [ff_1]; linarith) (by rw [e2]; linarith)
    (by rw [ff_3]; linarith) (by rw [ff_4]; linarith)).1
  -- view 346/023
  have k3 : 0 < R * (-N.a0 * N.t - (N.s - 1) * (1 - N.b0 - N.h0)) - r * (N.s * (1 - N.b0 - N.h0) + -N.a0 * (1 - N.t)) := by
    linarith [mul_pos hR (sub_pos.2 D3), mul_pos hq3 (sub_pos.2 hp)]
  have k4 : 0 < R * (N.h2 * N.t) - r * (-N.b2 - N.h2 * N.t) := by
    rcases le_total (-N.b2 - N.h2 * N.t) 0 with h | h
    · linarith [mul_pos hR (mul_pos hk ht), mul_nonneg hr.le (neg_nonneg.2 h)]
    · linarith [mul_pos hR (sub_pos.2 D4), mul_nonneg h (sub_pos.2 hp).le]
  have RC := (rows0143_346 N hN hb hr hR (by rw [e0]; linarith) (by rw [ff_1]; linarith) (by rw [e2]; linarith)
    (by rw [ff_3]; linarith) (by rw [ff_4]; linarith)).2
  -- view 015/023
  have k8 : 0 < N.s * M - g * (N.s * (N.b0 + N.h0) - -N.a0 * (1 - N.t)) := by
    have e1 : 0 < N.s - (N.s * (N.b0 + N.h0) - -N.a0 * (1 - N.t)) := by linarith
    linarith [mul_pos hg e1, mul_pos hs hMg]
  have RB := (rows0143 N hN hb (v1 := -(-N.a0 * g)) (v2 := N.b0 * g - M) (v3 := g * N.h0) (x 5 - x 2) (mul_pos hg hh)
    (Or.inl (by
      rw [ff_0]
      have : -(-N.a0 * g) * (N.h2 * N.b0 - N.h0 * N.b2) + (N.b0 * g - M) * (N.h0 * N.a2 - N.h2 * N.a0) +
        g * N.h0 * (N.a0 * N.b2 - N.a2 * N.b0) = -(K * M) := by rw [hKd]; ring
      rw [this]; linarith [mul_pos hK hM]))
    (Or.inr ⟨by rw [ff_1]; ring, facet_gt (by decide) (by decide)⟩)
    (Or.inr ⟨by rw [ff_2, hMd, hgd]; ring, facet_lt (by decide) (by decide)⟩)
    (Or.inl (by rw [ff_3]; linarith [mul_pos ha hMg]))
    (Or.inl (by rw [ff_4]; rw [hJd] at B4; linarith))
    (Or.inl (by rw [ff_6]; linarith))
    (Or.inl (by rw [ff_7]; linarith))
    (Or.inl (by rw [ff_8]; linarith))).2.2.2
  have r0 := row_frame N one_pos R0 (α := (N.s + N.t - 1) * N.h0) (β := -(N.s * (N.b0 + N.h0) - -N.a0 * (1 - N.t)))
    (γ := N.t * (-N.a0 - N.h0) + N.b0 * (N.s - 1)) (u := p) (q := 1) (r := 0) (by nf29_vec N) (by unfold Y; nf29_vec N)
  have r1 := row_frame N one_pos RC (α := 0) (β := -(1 - N.t)) (γ := -N.t) (u := r) (q := R) (r := 0)
    (by nf29_vec N) (by unfold Y; nf29_vec N)
  have r3 := row_frame N hS RB (α := -(N.s + N.t - 1)) (β := N.s + N.t - 1) (γ := 0)
    (u := (N.s + N.t - 1) * (g * N.h0)) (q := N.s * M - g * (N.s * (N.b0 + N.h0) - -N.a0 * (1 - N.t)))
    (r := (1 - N.s) * M + g * (N.t * (-N.a0 - N.h0) + N.b0 * (N.s - 1))) (by nf29_vec N)
    (by unfold Y; nf29_vec N)
  have hL : 0 ≤ g * (N.t * (-N.a0 - N.h0) + N.b0 * (N.s - 1)) * (1 + p) - p * (N.s - 1) * M :=
    sub_nonneg.2 I0
  exact alg_0143 hS hg hR hb ht ht1 hp0 hL (sub_pos.2 I1) (sub_nonneg.2 I2)
    (real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide : (4 : Fin 7) ≠ 6)))) hD.hOB.1 hD.hOB.2.1 r0 r3 r1
    (by ring)

/-! ### Satisfiability

Shapes `(a0, b0, h0, a2, b2, h2, s, t)` of the domain (first line of each conjunction) in the two regions. -/

theorem sat_BIDG : ∃ a0 b0 h0 a2 b2 h2 s t : ℝ, (NFShape h0 h2 a0 b2 a2 b0 s t ∧ 0 < b0 ∧ a2 < 0 ∧
    h0 * (1 - a2 - b2) - h2 * (1 - a0 - b0) < 0 ∧ t < 1 ∧ h0 < h2) ∧ RegionBIDG (-a0) b0 h0 (-a2) (-b2) h2 s t :=
  ⟨-1, 3/4, 1/8, -1, -1/4, 1/2, 1, 3/4, by unfold NFShape; norm_num, by constructor <;> norm_num⟩

theorem sat_0143 : ∃ a0 b0 h0 a2 b2 h2 s t : ℝ, (NFShape h0 h2 a0 b2 a2 b0 s t ∧ 0 < b0 ∧ a2 < 0 ∧
    h0 * (1 - a2 - b2) - h2 * (1 - a0 - b0) < 0 ∧ t < 1 ∧ h0 < h2) ∧
    Region0143 (-a0) b0 h0 (-a2) (-b2) h2 s t 2 (5/8) (1/2) (1/2) 2 (3/8) (1/3) :=
  ⟨-2, 1/2, 1/2, -2, -1/2, 3/4, 1, 3/4, by unfold NFShape; norm_num, by constructor <;> norm_num⟩

end QuadView

end Minimality.H29
