module

public import Minimality.Type29.StageGTies

/-!
# Type 29: a Nopert on the Stage G domain has `t < 1`

The views in the plane of facet 346, `W N p q = -(p (x3 - x6) + q (x4 - x6))` with `p, q > 0`, close the whole slab `1 ≤ t`:

* `viewA_closed`: facets 015, 035 down: rim 1435.
* `viewB_closed`: facets 015, 035 up: rim 0143.

Both rims are robustly unimodal for every `OB6` metric, except exact ties, and these fall to one tilt; the right-angle stratum at
`t = 1` is the argument of `Type29/ResidueT1.lean`, which needs no bound on `s` (section `T1Right`).  Three choices of `(p, q)` suffice:
the view also edge-on to 035 (`E3 ≤ 0`), to 023 (`Bst > 0`), or close to the one edge-on to 015.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM Minimality.LexCell Minimality.GenQuad

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

open StageG StageGL5

local macro "ev_simp3" : tactic =>
  `(tactic| (
    try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    try simp only [StageG.d, StageG.f, StageG.S, StageG.M, StageG.P, StageG.Q, StageG.g4,
      StageG.g5, StageG.J4, StageG.J5, StageG.R, StageG.P0, StageG.D2, StageG.r, StageG.Bst,
      gH, M2A, D2A]))

/-! ### The right-angle stratum at `t = 1`, for every `s`

Copy of the part of `Type29/ResidueT1.lean` that mentions `ShapeT1`, with the field `1 < s` replaced by `b0 + h0 < 1`. -/

namespace T1Right

structure ShapeR (a0 b0 h0 a2 b2 h2 : ℝ) : Prop where
  hh0 : 0 < h0
  ha0 : a0 < 0
  hb2 : b2 < 0
  ha2 : a2 < 0
  hb0 : 0 < b0
  hF5 : 0 < h0 * a2 - h2 * a0
  hDD : 0 < a0 * b2 - a2 * b0
  hDG4 : 0 < a0 * b2 - a2 * b0 + (b0 * (1 - h2) - b2 * (1 - h0))
  hE35 : (b0 - 1 + h0) * a2 - a0 * b2 + a0 * (1 - h2) < 0
  hp : b0 + h0 < 1

private theorem alg_p (a0 b0 h0 a2 b2 h2 : ℝ) (H : ShapeR a0 b0 h0 a2 b2 h2) : b0 + h0 < 1 := H.hp

private theorem alg_q (a0 b0 h0 a2 b2 h2 : ℝ) (H : ShapeR a0 b0 h0 a2 b2 h2) : b2 + h2 < 1 := by
  have hp := alg_p _ _ _ _ _ _ H
  have h1 := H.hE35; have h2' := H.ha0; have h3 := H.ha2
  by_contra hq
  push Not at hq
  linarith only [mul_nonneg (neg_nonneg.2 h2'.le) (sub_nonneg.2 hq),
    mul_pos (neg_pos.2 h3) (sub_pos.2 hp), h1, h2', hq, h3, hp]

private theorem alg_K (a0 b0 h0 a2 b2 h2 : ℝ) (H : ShapeR a0 b0 h0 a2 b2 h2) :
    0 < a0 * (b2 + h2 - 1) - a2 * (b0 + h0 - 1) := by
  have h1 := H.hE35; linarith only [h1]

private theorem alg_F (a0 b0 h0 a2 b2 h2 : ℝ) (H : ShapeR a0 b0 h0 a2 b2 h2) :
    0 < b0 * (1 - h2) - b2 * (1 - h0) := by
  have hp := alg_p _ _ _ _ _ _ H; have hq := alg_q _ _ _ _ _ _ H
  have hb := H.hb0; have he := H.hb2
  linarith only [mul_pos hb (by linarith : 0 < 1 - h2 - b2),
    mul_pos (neg_pos.2 he) (by linarith : 0 < 1 - b0 - h0), hq, hp, hb, he]

private theorem alg_E1 (a0 b0 h0 a2 b2 h2 : ℝ) (H : ShapeR a0 b0 h0 a2 b2 h2)
    (hpq : b2 + h2 ≤ b0 + h0) :
    a0 * (b0 + h0) * (1 - h2) - a0 * b2 + h0 * a2 * (b0 + h0 - 1) < 0 := by
  have hp := alg_p _ _ _ _ _ _ H
  have h5 := H.hF5; have ha := H.ha0
  linarith only [mul_pos h5 (sub_pos.2 hp), mul_nonneg (neg_pos.2 ha).le (sub_nonneg.2 hpq), h5,
    hp, ha, hpq]

private theorem alg_C0 (a0 b0 h0 a2 b2 h2 : ℝ) (H : ShapeR a0 b0 h0 a2 b2 h2)
    (hpq : b0 + h0 < b2 + h2) : a0 * (b2 + h2) - a2 * (b0 + h0) < 0 := by
  have hq := alg_q _ _ _ _ _ _ H; have hK := alg_K _ _ _ _ _ _ H
  have hc := H.ha2
  have hp0 : 0 < b0 + h0 := add_pos H.hb0 H.hh0
  have hac : a0 < a2 := by
    by_contra h
    push Not at h
    linarith only [mul_nonneg (sub_nonneg.2 h) (sub_pos.2 hq).le,
      mul_pos (neg_pos.2 hc) (sub_pos.2 hpq), hK, h, hq, hc, hpq]
  linarith only [mul_pos (sub_pos.2 hac) (hp0.trans hpq), mul_pos (neg_pos.2 hc) (sub_pos.2 hpq),
    hac, hp0, hpq, hc]

private theorem VL_order (N : NF29 x) (ht : N.t = 1) (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0)
    (hBC : ⟪x 4 - x 6, x 5 - x 6⟫ = 0) (hw : ⟪x 3 - x 6, x 4 - x 6⟫ < 0) (hS : ShapeR N.a0 N.b0 N.h0 N.a2 N.b2 N.h2) :
    ⟪x 1 - x 6, VLResT1 N⟫ < ⟪x 4 - x 6, VLResT1 N⟫ ∧ ⟪x 4 - x 6, VLResT1 N⟫ < 0 ∧ 0 < ⟪x 3 - x 6, VLResT1 N⟫ := by
  obtain ⟨e3, e4, e1⟩ := VL_depths N ht hUC hBC
  have hF : 0 < pF N := alg_F _ _ _ _ _ _ hS
  have hK : 0 < kK N := alg_K _ _ _ _ _ _ hS
  have hs : 0 < N.s := N.hs
  have g3 : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have g5 : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hsF : 0 < N.s * pF N := mul_pos hs hF
  have z4 : ⟪x 4 - x 6, VLResT1 N⟫ < 0 := by rw [e4]; exact mul_neg_of_pos_of_neg hsF hw
  refine ⟨?_, z4, by rw [e3]; exact mul_pos hsF g3⟩
  by_contra hc
  push Not at hc
  nlinarith only [mul_nonneg hs.le (sub_nonneg.2 hc), mul_pos (add_pos hK hsF) g5, e1, hs, hc, hK,
    hsF, g5, e4]

/-! ### The line view `N023 x N356` : facings -/

private theorem VL_signs (N : NF29 x) (ht : N.t = 1) (S : ShapeR N.a0 N.b0 N.h0 N.a2 N.b2 N.h2)
    (hpq : N.b2 + N.h2 ≤ N.b0 + N.h0) :
    ⟪(s0x_fac29 N.facets).N 0, VLResT1 N⟫ ≤ 0 ∧ ⟪(s0x_fac29 N.facets).N 1, VLResT1 N⟫ < 0 ∧
    ⟪(s0x_fac29 N.facets).N 3, VLResT1 N⟫ < 0 ∧ ⟪(s0x_fac29 N.facets).N 5, VLResT1 N⟫ < 0 ∧
    0 < ⟪(s0x_fac29 N.facets).N 6, VLResT1 N⟫ ∧ 0 < ⟪(s0x_fac29 N.facets).N 7, VLResT1 N⟫ := by
  have hD := stageG_D2pos N
  have hs : 0 < N.s := N.hs
  have hF : 0 < pF N := alg_F _ _ _ _ _ _ S
  have hK : 0 < kK N := alg_K _ _ _ _ _ _ S
  have hq := alg_q _ _ _ _ _ _ S
  have hp := alg_p _ _ _ _ _ _ S
  have hE1 := alg_E1 _ _ _ _ _ _ S hpq
  have h6 : 0 < N.a0 * N.b2 - N.a2 * N.b0 + pF N := by unfold pF; linarith [S.hDG4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [VL_f0 N ht]
    have e : N.s * (-(N.a0 * N.b2 - N.a2 * N.b0)) * ((N.b0 + N.h0) - (N.b2 + N.h2)) ≤ 0 := by
      linarith only [mul_nonneg (mul_pos hs S.hDD).le (sub_nonneg.2 hpq), hs, hpq]
    linarith only [mul_nonneg hD.le (neg_nonneg.2 e), hD, e]
  · rw [VL_f1 N]; exact mul_neg_of_pos_of_neg hD (mul_neg_of_pos_of_neg hs hE1)
  · rw [VL_f3 N ht]
    exact mul_neg_of_pos_of_neg hD (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hs (by linarith)) hK)
  · rw [VL_f5 N]; exact mul_neg_of_pos_of_neg hD (neg_neg_of_pos (mul_pos hs hF))
  · rw [VL_f6 N ht]; exact mul_pos hD (mul_pos (mul_pos hs (sub_pos.2 hq)) h6)
  · rw [VL_f7 N ht]; exact mul_pos hD (mul_pos hs (add_pos hK (mul_pos hs hF)))

private theorem VL_f4_pos (N : NF29 x) (ht : N.t = 1) (S : ShapeR N.a0 N.b0 N.h0 N.a2 N.b2 N.h2)
    (hq : 0 < N.b2 + N.h2) : 0 < ⟪(s0x_fac29 N.facets).N 4, VLResT1 N⟫ := by
  rw [VL_f4 N ht]
  exact mul_pos (stageG_D2pos N) (mul_pos (mul_pos N.hs hq) (alg_F _ _ _ _ _ _ S))

private theorem VL_f4_neg (N : NF29 x) (ht : N.t = 1) (S : ShapeR N.a0 N.b0 N.h0 N.a2 N.b2 N.h2)
    (hq : N.b2 + N.h2 < 0) : ⟪(s0x_fac29 N.facets).N 4, VLResT1 N⟫ < 0 := by
  rw [VL_f4 N ht]
  exact mul_neg_of_pos_of_neg (stageG_D2pos N) (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg N.hs hq) (alg_F _ _ _ _ _ _ S))

private theorem VL_robA (N : NF29 x) (ht : N.t = 1) (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0)
    (hBC : ⟪x 4 - x 6, x 5 - x 6⟫ = 0) (hw : ⟪x 3 - x 6, x 4 - x 6⟫ < 0)
    (S : ShapeR N.a0 N.b0 N.h0 N.a2 N.b2 N.h2) :
    RobUni (fun i : ZMod 5 => ⟪x ((![1, 2, 3, 6, 4] : ZMod 5 → Fin 7) i), VLResT1 N⟫) := by
  obtain ⟨o1, o2, o3⟩ := VL_order N ht hUC hBC hw S
  have hR : RobUni (fun i : ZMod 5 => ⟪x ((![1, 2, 3, 6, 4] : ZMod 5 → Fin 7) i) - x 6, VLResT1 N⟫) := by
    refine robUni5_chain _ 2 (Or.inr ⟨?_, ?_, ?_⟩)
    · show ⟪x 1 - x 6, VLResT1 N⟫ < ⟪x 4 - x 6, VLResT1 N⟫
      exact o1
    · show ⟪x 4 - x 6, VLResT1 N⟫ < ⟪x 6 - x 6, VLResT1 N⟫
      rw [sub_self, inner_zero_left]; exact o2
    · show ⟪x 6 - x 6, VLResT1 N⟫ < ⟪x 3 - x 6, VLResT1 N⟫
      rw [sub_self, inner_zero_left]; exact o3
  exact CornerSnap.robUni_of_sub_eq (fun i j => by simp only [inner_sub_left]; ring) hR

private theorem VL_robB (N : NF29 x) (ht : N.t = 1) (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0)
    (hBC : ⟪x 4 - x 6, x 5 - x 6⟫ = 0) (hw : ⟪x 3 - x 6, x 4 - x 6⟫ < 0)
    (S : ShapeR N.a0 N.b0 N.h0 N.a2 N.b2 N.h2) :
    RobUni (fun i : ZMod 4 => ⟪x ((![2, 3, 6, 4] : ZMod 4 → Fin 7) i), VLResT1 N⟫) := by
  obtain ⟨o1, o2, o3⟩ := VL_order N ht hUC hBC hw S
  have hR : RobUni (fun i : ZMod 4 => ⟪x ((![2, 3, 6, 4] : ZMod 4 → Fin 7) i) - x 6, VLResT1 N⟫) := by
    refine robUni4_chain _ 1 (Or.inr ⟨?_, ?_⟩)
    · show ⟪x 4 - x 6, VLResT1 N⟫ < ⟪x 6 - x 6, VLResT1 N⟫
      rw [sub_self, inner_zero_left]; exact o2
    · show ⟪x 6 - x 6, VLResT1 N⟫ < ⟪x 3 - x 6, VLResT1 N⟫
      rw [sub_self, inner_zero_left]; exact o3
  exact CornerSnap.robUni_of_sub_eq (fun i j => by simp only [inner_sub_left]; ring) hR

/-! ### Lexicographic tilt leaves A, B (line view, rims 12364 and 2364) -/
/-- Facing data of the facets `0, 1, 3, 5, 6, 7` at the tilted view. -/
private theorem VL_tiltFacets (N : NF29 x) (ht : N.t = 1) (S : ShapeR N.a0 N.b0 N.h0 N.a2 N.b2 N.h2)
    (hpq : N.b2 + N.h2 ≤ N.b0 + N.h0) (w : ℝ³) (hF0 : DnAt N w 0) :
    DnAt N w 0 ∧ DnAt N w 1 ∧ DnAt N w 3 ∧ DnAt N w 5 ∧ UpAt N w 6 ∧ UpAt N w 7 := by
  obtain ⟨-, s1, s3, s5, s6, s7⟩ := VL_signs N ht S hpq
  exact ⟨hF0, Or.inl s1, Or.inl s3, Or.inl s5, Or.inl s6, Or.inl s7⟩

private theorem lexLeafA (N : NF29 x) (ht : N.t = 1) (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0)
    (hBC : ⟪x 4 - x 6, x 5 - x 6⟫ = 0) (hw : ⟪x 3 - x 6, x 4 - x 6⟫ < 0)
    (S : ShapeR N.a0 N.b0 N.h0 N.a2 N.b2 N.h2) (hpq : N.b2 + N.h2 ≤ N.b0 + N.h0) (w : ℝ³)
    (hF0 : DnAt N w 0) (h4 : UpAt N w 4) (d2 : DnAt N w 2) (d8 : DnAt N w 8) :
    LexAny29 (s0x_fac29 N.facets) := by
  obtain ⟨d0, d1, d3, d5, u6, u7⟩ := VL_tiltFacets N ht S hpq w hF0
  refine lexAny_rimRes N (k := 5) (by norm_num) _ cycAResT1_inj {4, 6, 7} {0, 1, 2, 3, 5, 8}
    cycA_ud w ?_ ?_ (VL_robA N ht hUC hBC hw S)
  · intro t h; simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> assumption
  · intro t h; simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem lexLeafB (N : NF29 x) (ht : N.t = 1) (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0)
    (hBC : ⟪x 4 - x 6, x 5 - x 6⟫ = 0) (hw : ⟪x 3 - x 6, x 4 - x 6⟫ < 0)
    (S : ShapeR N.a0 N.b0 N.h0 N.a2 N.b2 N.h2) (hpq : N.b2 + N.h2 ≤ N.b0 + N.h0) (w : ℝ³)
    (hF0 : DnAt N w 0) (h4 : DnAt N w 4) (d2 : DnAt N w 2) (d8 : DnAt N w 8) :
    LexAny29 (s0x_fac29 N.facets) := by
  obtain ⟨d0, d1, d3, d5, u6, u7⟩ := VL_tiltFacets N ht S hpq w hF0
  refine lexAny_rimRes N (k := 4) (by norm_num) _ cycBResT1_inj {6, 7} {0, 1, 2, 3, 4, 5, 8}
    cycB_ud w ?_ ?_ (VL_robB N ht hUC hBC hw S)
  · intro t h; simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl <;> assumption
  · intro t h; simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem segC_facings (N : NF29 x) (S : ShapeR N.a0 N.b0 N.h0 N.a2 N.b2 N.h2)
    (hpq : N.b0 + N.h0 < N.b2 + N.h2) :
    ∀ t, (3 : Fin 7) ∉ s0x_S29 t → (5 : Fin 7) ∉ s0x_S29 t →
      (patCResT1 t = true → 0 < (s0x_fac29 N.facets).f t (x 5) - (s0x_fac29 N.facets).f t (x 3)) ∧
      (patCResT1 t = false → (s0x_fac29 N.facets).f t (x 5) - (s0x_fac29 N.facets).f t (x 3) < 0) := by
  have hD := stageG_D2pos N
  have hq : 0 < N.b2 + N.h2 := lt_trans (add_pos S.hb0 S.hh0) hpq
  intro t h3 h5
  have H : ∀ t : Fin 9, (3 : Fin 7) ∉ s0x_S29 t → (5 : Fin 7) ∉ s0x_S29 t → t = 0 ∨ t = 4 := by
    decide
  rcases H t h3 h5 with rfl | rfl
  · exact ⟨fun h => absurd h (by decide), fun _ => by
      rw [seg_f0]; exact mul_neg_of_pos_of_neg hD (alg_C0 _ _ _ _ _ _ S hpq)⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => by
      rw [seg_f4]; exact neg_neg_of_pos (mul_pos hD hq)⟩
private theorem leafCResT1 (N : NF29 x) (ht : N.t = 1) (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0)
    (hBC : ⟪x 4 - x 6, x 5 - x 6⟫ = 0) (hw : ⟪x 3 - x 6, x 4 - x 6⟫ < 0)
    (S : ShapeR N.a0 N.b0 N.h0 N.a2 N.b2 N.h2) (hpq : N.b0 + N.h0 < N.b2 + N.h2) :
    H29GSegLeaf N.facets 3 5 patCResT1 := by
  refine ⟨goodC, segC_facings N S hpq, ?_⟩
  exact h29g_robUni_tr patCResT1 (k := 5) (by decide) ![0, 1, 4, 6, 3]
    (by intro i; fin_cases i <;> decide) (x 5 - x 3) (segC_rob N ht hUC hBC hw)

private theorem N0_coef (N : NF29 x) (ht : N.t = 1) (S : ShapeR N.a0 N.b0 N.h0 N.a2 N.b2 N.h2)
    (a b : ℝ) (h : (s0x_fac29 N.facets).N 0 = a • (s0x_fac29 N.facets).N 2 +
      b • (s0x_fac29 N.facets).N 8) : 0 < a := by
  have h1 := congrArg (fun v => ⟪v, x 5 - x 6⟫) h
  simp only [inner_add_left, real_inner_smul_left, e0_56 N ht, e2_56 N ht, e8_56 N, mul_zero,
    add_zero] at h1
  have hD := stageG_D2pos N
  have hF := alg_F _ _ _ _ _ _ S
  have hF4 := N.hF4
  have hs := N.hs
  have hF' : 0 < pF N := hF
  by_contra hneg
  push Not at hneg
  linarith only [mul_pos hD (mul_pos hs hF4),
    mul_nonneg (mul_pos hD (mul_pos hs hF')).le (neg_nonneg.2 hneg), h1, hD, hs, hF4, hF', hneg]

private theorem N4_coef (N : NF29 x) (ht : N.t = 1) (S : ShapeR N.a0 N.b0 N.h0 N.a2 N.b2 N.h2)
    (hq : N.b2 + N.h2 = 0) (a b : ℝ) (h : (s0x_fac29 N.facets).N 4 = a • (s0x_fac29 N.facets).N 2 +
      b • (s0x_fac29 N.facets).N 8) : a ≤ 0 ∧ b < 0 := by
  have hD := stageG_D2pos N
  have hF : 0 < pF N := alg_F _ _ _ _ _ _ S
  have hs := N.hs
  have hp := alg_p _ _ _ _ _ _ S
  have h1 := congrArg (fun v => ⟪v, x 5 - x 6⟫) h
  simp only [inner_add_left, real_inner_smul_left, e4_56 N ht, e2_56 N ht, e8_56 N, mul_zero,
    add_zero] at h1
  have ha : a = 0 := by
    have : a * (N.D ^ 2 * (N.s * pF N)) = 0 := h1.symm
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h (mul_pos hD (mul_pos hs hF)).ne'
  have h2 := congrArg (fun v => ⟪v, x 3 - x 0⟫) h
  simp only [inner_add_left, real_inner_smul_left, e4_30 N, e2_30 N, e8_30 N ht, mul_zero,
    zero_add, ha] at h2
  have hh2 : N.h2 = -N.b2 := by linarith
  rw [hh2] at h2
  have key : (b * N.s - N.b2) * (N.D ^ 2 * (1 - (N.b0 + N.h0))) = 0 := by
    linear_combination (-1 : ℝ) * h2
  have hp1 : 0 < N.D ^ 2 * (1 - (N.b0 + N.h0)) := mul_pos hD (by linarith)
  have hbs : b * N.s = N.b2 := by
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · exact absurd h hp1.ne'
  refine ⟨ha.le, ?_⟩
  by_contra hneg
  push Not at hneg
  linarith only [mul_nonneg hneg hs.le, S.hb2, hbs, hneg, hs]

/-- **No Nopert on the stratum `t = 1`, `x3 - x6` and `x4 - x6` both perpendicular to `x5 - x6`** (for every `s`). -/
theorem rightAngles_false (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (hp1 : N.b0 + N.h0 < 1) (hOB : OB6 x) (hZ : ¬ Z29 x) (ht : N.t = 1) (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0)
    (hBC : ⟪x 4 - x 6, x 5 - x 6⟫ = 0) : False := by
  have S : ShapeR N.a0 N.b0 N.h0 N.a2 N.b2 N.h2 :=
    ⟨N.hh0, N.ha0, N.hb2, ha2, hb0, N.hF5, N.hDD, N.hDG4, N.hE35, hp1⟩
  have hw : ⟪x 3 - x 6, x 4 - x 6⟫ < 0 := by
    rcases lt_or_eq_of_le hOB.1 with h | h
    · exact h
    · exact absurd ⟨h, hUC, hBC⟩ hZ
  rcases lt_or_ge (N.b0 + N.h0) (N.b2 + N.h2) with hp | hpq
  · exact hN.2 (h29g_seg_hasInwardMotion N.facets (leafCResT1 N ht hUC hBC hw S hp))
  · obtain ⟨w, hw2, hw8, hw0, hw4⟩ := exists_tiltResT1 ((s0x_fac29 N.facets).N 2)
      ((s0x_fac29 N.facets).N 8) (VLResT1 N) ((s0x_fac29 N.facets).N 0)
      ((s0x_fac29 N.facets).N 4) (VL_cross_ne N) (VL_f2 N ht) (VL_f8 N)
      (VL_ne N (VL_order N ht hUC hBC hw S).2.2)
      (fun _ a b h => N0_coef N ht S a b h)
      (fun h4 a b h => by
        have hq : N.b2 + N.h2 = 0 := by
          rw [VL_f4 N ht] at h4
          have hD := stageG_D2pos N
          have hF : 0 < pF N := alg_F _ _ _ _ _ _ S
          rcases mul_eq_zero.1 h4 with h' | h'
          · exact absurd h' hD.ne'
          · rcases mul_eq_zero.1 h' with h'' | h''
            · exact (mul_eq_zero.1 h'').resolve_left N.hs.ne'
            · exact absurd h'' hF.ne'
        exact N4_coef N ht S hq a b h)
    have hF0 : DnAt N w 0 := by
      obtain ⟨s0, -⟩ := VL_signs N ht S hpq
      rcases lt_or_eq_of_le s0 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hw0 h⟩
    have d2 : DnAt N w 2 := Or.inr ⟨VL_f2 N ht, hw2⟩
    have d8 : DnAt N w 8 := Or.inr ⟨VL_f8 N, hw8⟩
    have hL : LexAny29 (s0x_fac29 N.facets) := by
      rcases lt_trichotomy (N.b2 + N.h2) 0 with hq | hq | hq
      · exact lexLeafB N ht hUC hBC hw S hpq w hF0 (Or.inl (VL_f4_neg N ht S hq)) d2 d8
      · have h0 := VL_f4_zero N ht hq
        exact lexLeafA N ht hUC hBC hw S hpq w hF0 (Or.inr ⟨h0, hw4 h0⟩) d2 d8
      · exact lexLeafA N ht hUC hBC hw S hpq w hF0 (Or.inl (VL_f4_pos N ht S hq)) d2 d8
    exact hN.2 (Minimality.Gen.lexAny_hasInwardMotion _ N.inj hL)

end T1Right

namespace SlabT

/-! ### Views in the plane of facet 346 -/

/-- The view `-(p (x3 - x6) + q (x4 - x6))`, in the plane of facet 346. -/
noncomputable def W (_N : NF29 x) (p q : ℝ) : ℝ³ := -(p • (x 3 - x 6) + q • (x 4 - x 6))

/-- The facing value of facet `t` at `W N p q`, up to the factor `D^2`. -/
noncomputable def wf (N : NF29 x) (p q : ℝ) (t : Fin 9) : ℝ :=
  p * (slk N t 3 - slk N t 6) + q * (slk N t 4 - slk N t 6)

/-- `p3 = a t - (s-1)(1-b-h)`: up to the factor, the slope of facet 035 in `q`. -/
noncomputable def p3 (N : NF29 x) : ℝ := -N.a0 * N.t - (N.s - 1) * (1 - N.b0 - N.h0)
/-- `q3 = s (1-b-h) - a (t-1) > 0`: the slack of `x6` at facet 035. -/
noncomputable def q3 (N : NF29 x) : ℝ := N.s * (1 - N.b0 - N.h0) + N.a0 * (N.t - 1)
/-- `E3 = (a-h) t - (s-1)(1-b)`: the sign decides between the rims 1435 and 0143. -/
noncomputable def E3 (N : NF29 x) : ℝ := (-N.a0 - N.h0) * N.t - (N.s - 1) * (1 - N.b0)

private theorem inner_W (N : NF29 x) (p q : ℝ) (t : Fin 9) :
    ⟪(s0x_fac29 N.facets).N t, W N p q⟫ = N.D ^ 2 * wf N p q t := by
  have h1 := (s0x_fac29 N.facets).inner_sub t 3 6
  have h2 := (s0x_fac29 N.facets).inner_sub t 4 6
  simp only [W, inner_neg_right, inner_add_right, real_inner_smul_right, h1, h2, stageG_fval, wf]
  ring

private theorem wf_0 (N : NF29 x) (p q : ℝ) : wf N p q 0 =
    p * (M N - N.s * P N - N.t * Q N) - q * ((N.s - 1) * P N + N.t * Q N) := by
  unfold wf; simp only [slk_012]; ev_simp3; ring
private theorem wf_1 (N : NF29 x) (p q : ℝ) : wf N p q 1 = p * (-N.a0 - N.h0 * N.s) - q * (N.h0 * (N.s - 1)) := by
  unfold wf; simp only [slk_015]; ev_simp3; ring
private theorem wf_2 (N : NF29 x) (p q : ℝ) : wf N p q 2 = -(p * R N) + q * r N := by
  unfold wf; simp only [slk_023]; ev_simp3; ring
private theorem wf_3 (N : NF29 x) (p q : ℝ) : wf N p q 3 = -(p * q3 N) + q * p3 N := by
  unfold wf q3 p3; simp only [slk_035]; ev_simp3; ring
private theorem wf_4 (N : NF29 x) (p q : ℝ) : wf N p q 4 = p * (-N.b2 - N.h2 * N.t) - q * (N.h2 * N.t) := by
  unfold wf; simp only [slk_124]; ev_simp3; ring
private theorem wf_5 (N : NF29 x) (p q : ℝ) : wf N p q 5 = p := by
  unfold wf; simp only [slk_1456]; ev_simp3; ring
private theorem wf_6 (N : NF29 x) (p q : ℝ) : wf N p q 6 = -((p + q) * (N.b2 * N.s + (1 - N.h2 - N.a2) * N.t - N.b2)) := by
  unfold wf; simp only [slk_234]; ev_simp3; ring
private theorem wf_7 (N : NF29 x) (p q : ℝ) : wf N p q 7 = 0 := by
  unfold wf; simp only [slk_346]; ev_simp3; ring
private theorem wf_8 (N : NF29 x) (p q : ℝ) : wf N p q 8 = q * S N := by
  unfold wf; simp only [slk_356]; ev_simp3; ring

/-! ### Depths: pure algebra

Depths at `W` relative to `x6`: `d0, d1, d3 = u, d4 = v, d5 = c`. -/

/-- `4, 5` weakly below `1, 3` is impossible. -/
private theorem algA_first (p q s t d1 u v c : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (hd1 : (s + t - 1) * d1 = s * v + t * c) (hS : 0 < s + t - 1) (hc : 0 ≤ c) (hv : p * u + q * v < 0)
    (hrim : q * (1 - s) ≤ p * s) : ¬ (c ≤ d1 ∧ c ≤ u) := by
  rintro ⟨h1, h2⟩
  have h3 : (s - 1) * c ≤ s * v := by linarith only [mul_nonneg hS.le (sub_nonneg.2 h1), hd1, hS, h1]
  linarith only [mul_pos hs (neg_pos.2 hv), mul_nonneg hq.le (sub_nonneg.2 h3),
    mul_nonneg hc (sub_nonneg.2 hrim), mul_nonneg (mul_pos hp hs).le (sub_nonneg.2 h2), hs, hv, hq,
    h3, hc, hrim, hp, h2]

/-- `1` weakly below `4, 5` forces a tie. -/
private theorem algA_second (s t d1 v c : ℝ) (hs : 0 < s) (ht : 1 ≤ t)
    (hd1 : (s + t - 1) * d1 = s * v + t * c) (hS : 0 < s + t - 1) (hc : 0 ≤ c)
    (h1 : d1 ≤ v) (h2 : d1 ≤ c) : c = 0 ∧ (1 < t → d1 = 0) := by
  have h3 : t * c ≤ (t - 1) * v := by linarith only [mul_nonneg hS.le (sub_nonneg.2 h1), hd1, hS, h1]
  have h4 : s * v ≤ (s - 1) * c := by linarith only [mul_nonneg hS.le (sub_nonneg.2 h2), hd1, hS, h2]
  have h5 : (s + t - 1) * c ≤ 0 := by
    linarith only [mul_nonneg hs.le (sub_nonneg.2 h3),
      mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 h4), hs, h3, ht, h4]
  have hc0 : c = 0 := le_antisymm (by by_contra h; push Not at h; linarith only [mul_pos hS h, h5, hS, h]) hc
  subst hc0
  refine ⟨rfl, fun ht1 => ?_⟩
  have h6 : 0 ≤ v := by
    by_contra h; push Not at h; linarith only [mul_pos (sub_pos.2 ht1) (neg_pos.2 h), h3, ht1, h]
  have h7 : v = 0 := le_antisymm (by by_contra h; push Not at h; linarith only [mul_pos hs h, h4, hs, h]) h6
  subst h7
  have : (s + t - 1) * d1 = 0 := by rw [hd1]; ring
  exact (mul_eq_zero.1 this).resolve_left hS.ne'

/-- `1, 3` weakly below `0, 4` is impossible, unless `t = 1` and `c = 0`. -/
private theorem algB_second (a b h p q s t d0 d1 u v c : ℝ) (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hh1 : h ≤ 1)
    (hp : 0 < p) (hs : 0 < s) (ht : 1 ≤ t)
    (hd1 : (s + t - 1) * d1 = s * v + t * c) (hS : 0 < s + t - 1) (hc : 0 ≤ c) (hv : p * u + q * v < 0)
    (hd0 : d0 - d1 = a * (d1 - v) + b * (c - d1) + h * (u - d1)) (hT : 1 < t ∨ 0 < c) :
    ¬ (d1 ≤ d0 ∧ d1 ≤ v ∧ u ≤ d0 ∧ u ≤ v) := by
  rintro ⟨e1, e2, e3, e4⟩
  have h3 : t * c ≤ (t - 1) * v := by linarith only [mul_nonneg hS.le (sub_nonneg.2 e2), hd1, hS, e2]
  have hv0 : 0 ≤ v := by
    rcases eq_or_lt_of_le ht with ht1 | ht1
    · subst ht1; rcases hT with h | h
      · exact absurd h (lt_irrefl _)
      · linarith only [h3, h]
    · by_contra hn; push Not at hn; linarith only [mul_pos (sub_pos.2 ht1) (neg_pos.2 hn), mul_nonneg (by linarith : 0 ≤ t) hc, ht1, h3, hn, hc]
  have h4 : (s + t - 1) * (c - d1) = (s - 1) * c - s * v := by linear_combination (-1 : ℝ) * hd1
  have h5 : (s - 1) * c - s * v ≤ 0 := by
    rcases le_total s 1 with h | h
    · linarith only [mul_nonneg (sub_nonneg.2 h) hc, mul_nonneg hs.le hv0, h, hc, hs, hv0]
    · have : t * ((s - 1) * c - s * v) ≤ -((s + t - 1) * v) := by linarith only [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h3), h, h3]
      by_contra hn; push Not at hn
      linarith only [mul_pos (by linarith : 0 < t) hn, mul_nonneg hS.le hv0, ht, this, hn, hS,
        hv0]
  have h6 : c - d1 ≤ 0 := by by_contra hn; push Not at hn; linarith only [mul_pos hS hn, hd1, h5, hS, hn]
  have h7 : 0 ≤ a * (v - d1) := mul_nonneg ha.le (by linarith)
  have h8 : 0 ≤ b * (d1 - c) := mul_nonneg hb.le (by linarith)
  have h9 : 0 ≤ u - d1 := by by_contra hn; push Not at hn; linarith only [mul_pos hh (neg_pos.2 hn), hd0, e1, h7, h8, hh, hn]
  have h10 : 0 ≤ (1 - h) * (u - d1) := mul_nonneg (by linarith) h9
  have h11 : a * (v - d1) = 0 := by linarith only [h7, hd0, e3, h8, h10]
  have h12 : b * (d1 - c) = 0 := by linarith only [h8, hd0, e3, h7, h10]
  have h13 : v = d1 := by rcases mul_eq_zero.1 h11 with h | h <;> linarith only [ha, h, e2]
  have h14 : c = d1 := by rcases mul_eq_zero.1 h12 with h | h <;> linarith only [hb, h, h6]
  have h15 : d1 = 0 := by rw [h13, h14] at hd1; linarith
  subst h15; subst h13
  linarith only [mul_nonneg hp.le h9, hv, hp, h9]

/-- `0, 4` weakly below `1, 3` is impossible. -/
private theorem algB_first (a b h p q s t d0 d1 u v c : ℝ) (hb : 0 < b) (hh : 0 < h)
    (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (ht : 1 ≤ t) (ha : 0 < a)
    (hd1 : (s + t - 1) * d1 = s * v + t * c) (hS : 0 < s + t - 1) (hc : 0 ≤ c) (hv : p * u + q * v < 0)
    (hd0 : d0 - d1 = a * (d1 - v) + b * (c - d1) + h * (u - d1)) (hP0 : 0 < t * (1 + a - b - h) + b * (s + t - 1))
    (hC : q * (b * (1 - s) - a * t) ≤ p * (a * t + b * s)) :
    ¬ (d0 ≤ d1 ∧ d0 ≤ u ∧ v ≤ d1 ∧ v ≤ u) := by
  rintro ⟨e1, e2, e3, e4⟩
  have hv0 : v < 0 := by
    by_contra hn; push Not at hn
    linarith only [mul_nonneg hp.le (hn.trans e4), mul_nonneg hq.le hn, hv, hp, hn, e4, hq]
  set Y := b * (1 - s) - a * t with hY
  have habs : 0 < a * t + b * s := by positivity
  have hX : 0 < -Y * u + -v * (a * t + b * s) := by
    rcases le_or_gt Y 0 with h0 | h0
    · linarith only [mul_nonneg (neg_nonneg.2 h0) (sub_nonneg.2 e4), mul_pos (neg_pos.2 hv0) hb, h0, e4, hv0, hb]
    · have k1 := mul_pos h0 (neg_pos.2 hv)
      have k2 := mul_nonneg (neg_pos.2 hv0).le (sub_nonneg.2 hC)
      have k3 : 0 < p * (-Y * u + -v * (a * t + b * s)) := by linarith
      exact (pos_iff_pos_of_mul_pos k3).1 hp
  have ht0 : 0 < t := by linarith
  have hSd : (s + t - 1) * (d0 - d1) = -Y * c + -v * (a * (t - 1) + b * s) + h * ((s + t - 1) * (u - d1)) := by
    rw [hd0, hY]; linear_combination (a - b) * hd1
  have hSu : (s + t - 1) * (u - d1) = (s + t - 1) * u - s * v - t * c := by linear_combination (-1 : ℝ) * hd1
  rcases le_total d1 u with h1 | h1
  · have k1 : 0 ≤ (s + t - 1) * (u - d1) := mul_nonneg hS.le (by linarith)
    have k2 : (s + t - 1) * (d0 - d1) ≤ 0 := by linarith only [mul_nonneg hS.le (sub_nonneg.2 e1), hS, e1]
    have k3 : 0 < a * (t - 1) + b * s := by linarith only [mul_pos hb hs, mul_nonneg ha.le (sub_nonneg.2 ht), hb, hs, ha, ht]
    have k4 : 0 < -Y * c + -v * (a * (t - 1) + b * s) := by
      rcases le_or_gt Y 0 with h0 | h0
      · linarith only [mul_nonneg (neg_nonneg.2 h0) hc, mul_pos (neg_pos.2 hv0) k3, h0, hc, hv0, k3]
      · have k5 : t * (-Y * c + -v * (a * (t - 1) + b * s)) = (s + t - 1) * (-Y * u + -v * (a * t + b * s)) +
            Y * ((s + t - 1) * (u - d1)) := by rw [hSu, hY]; ring
        have k6 := mul_pos hS hX
        have k7 := mul_nonneg h0.le k1
        exact (pos_iff_pos_of_mul_pos (by rw [k5]; linarith)).1 ht0
    have k8 := mul_nonneg hh.le k1
    linarith
  · have k1 : 0 ≤ (s + t - 1) * (d1 - u) := mul_nonneg hS.le (by linarith)
    have k2 : (s + t - 1) * (d0 - u) ≤ 0 := by linarith only [mul_nonneg hS.le (sub_nonneg.2 e2), hS, e2]
    have k5 : t * ((s + t - 1) * (d0 - u)) = (s + t - 1) * (-Y * u + -v * (a * t + b * s)) +
        (t * (1 + a - b - h) + b * (s + t - 1)) * ((s + t - 1) * (d1 - u)) := by
      have e : (s + t - 1) * (d0 - u) = (s + t - 1) * (d0 - d1) - (s + t - 1) * (u - d1) := by ring
      have e' : (s + t - 1) * (d1 - u) = -((s + t - 1) * (u - d1)) := by ring
      rw [e, e', hSd, hSu, hY]; ring
    have k6 := mul_pos hS hX
    have k7 := mul_nonneg hP0.le k1
    have k8 := mul_nonneg ht0.le (neg_nonneg.2 k2)
    linarith

/-! ### Depths at the view -/

private theorem W_ne (N : NF29 x) {p q : ℝ} (hp : 0 < p) : W N p q ≠ 0 := by
  intro h0
  have h := inner_W N p q 5
  rw [h0, inner_zero_right, wf_5] at h
  exact absurd h.symm (mul_pos (stageG_D2pos N) hp).ne'

private theorem W_depths (N : NF29 x) (hOB : OB6 x) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (N.s + N.t - 1) * ⟪x 1 - x 6, W N p q⟫ = N.s * ⟪x 4 - x 6, W N p q⟫ + N.t * ⟪x 5 - x 6, W N p q⟫ ∧
    0 ≤ ⟪x 5 - x 6, W N p q⟫ ∧ p * ⟪x 3 - x 6, W N p q⟫ + q * ⟪x 4 - x 6, W N p q⟫ < 0 ∧
    ⟪x 0 - x 6, W N p q⟫ - ⟪x 1 - x 6, W N p q⟫ = -N.a0 * (⟪x 1 - x 6, W N p q⟫ - ⟪x 4 - x 6, W N p q⟫) +
      N.b0 * (⟪x 5 - x 6, W N p q⟫ - ⟪x 1 - x 6, W N p q⟫) + N.h0 * (⟪x 3 - x 6, W N p q⟫ - ⟪x 1 - x 6, W N p q⟫) ∧
    (⟪x 5 - x 6, W N p q⟫ = 0 → ⟪x 3 - x 6, x 5 - x 6⟫ = 0 ∧ ⟪x 4 - x 6, x 5 - x 6⟫ = 0) := by
  have hc : ⟪x 5 - x 6, W N p q⟫ = p * -⟪x 3 - x 6, x 5 - x 6⟫ + q * -⟪x 4 - x 6, x 5 - x 6⟫ := by
    simp only [W, inner_neg_right, inner_add_right, real_inner_smul_right]
    rw [real_inner_comm (x 3 - x 6), real_inner_comm (x 4 - x 6)]; ring
  have a1 : 0 ≤ p * -⟪x 3 - x 6, x 5 - x 6⟫ := mul_nonneg hp.le (neg_nonneg.2 hOB.2.1)
  have a2 : 0 ≤ q * -⟪x 4 - x 6, x 5 - x 6⟫ := mul_nonneg hq.le (neg_nonneg.2 hOB.2.2)
  refine ⟨?_, by rw [hc]; linarith, ?_, ?_, fun h => ?_⟩
  · have hr : (N.s + N.t - 1) • (x 1 - x 6) = N.s • (x 4 - x 6) + N.t • (x 5 - x 6) := by nf29_vec N
    have := congrArg (fun y => ⟪y, W N p q⟫) hr
    simpa only [inner_add_left, real_inner_smul_left] using this
  · have h1 : 0 < ⟪W N p q, W N p q⟫ := real_inner_self_pos.2 (W_ne N hp)
    have h2 : ⟪W N p q, W N p q⟫ = -(p * ⟪x 3 - x 6, W N p q⟫ + q * ⟪x 4 - x 6, W N p q⟫) := by
      conv_lhs => rw [show W N p q = -(p • (x 3 - x 6) + q • (x 4 - x 6)) from rfl, inner_neg_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left]
      rfl
    linarith
  · have hr : (x 0 - x 6) - (x 1 - x 6) = (-N.a0) • ((x 1 - x 6) - (x 4 - x 6)) +
        N.b0 • ((x 5 - x 6) - (x 1 - x 6)) + N.h0 • ((x 3 - x 6) - (x 1 - x 6)) := by nf29_vec N
    have := congrArg (fun y => ⟪y, W N p q⟫) hr
    simpa only [inner_add_left, inner_sub_left, real_inner_smul_left] using this
  · rw [hc] at h
    have b1 : p * -⟪x 3 - x 6, x 5 - x 6⟫ = 0 := by linarith
    have b2 : q * -⟪x 4 - x 6, x 5 - x 6⟫ = 0 := by linarith
    exact ⟨neg_eq_zero.1 ((mul_eq_zero.1 b1).resolve_left hp.ne'), neg_eq_zero.1 ((mul_eq_zero.1 b2).resolve_left hq.ne')⟩

/-! ### Rim 1435: facets 015, 035 down -/

private theorem lexPos_dn {N : NF29 x} {p q : ℝ} {w : ℝ³} {t : Fin 9}
    (h : wf N p q t < 0 ∨ (wf N p q t ≤ 0 ∧ ⟪(s0x_fac29 N.facets).N t, w⟫ < 0)) :
    LexPos3 (-⟪(s0x_fac29 N.facets).N t, W N p q⟫) (-⟪(s0x_fac29 N.facets).N t, w⟫)
      (-⟪(s0x_fac29 N.facets).N t, (0 : ℝ³)⟫) := by
  have hD := stageG_D2pos N
  rw [inner_W]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl (by linarith only [mul_pos hD (neg_pos.2 h), hD, h])
  · rcases lt_or_eq_of_le h with h | h
    · exact Or.inl (by nlinarith [mul_pos hD (neg_pos.2 h)])
    · exact Or.inr ⟨by rw [h]; ring, Or.inl (neg_pos.2 h')⟩

private theorem lexPos_up {N : NF29 x} {p q : ℝ} {w : ℝ³} {t : Fin 9}
    (h : 0 < wf N p q t ∨ (wf N p q t = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N t, w⟫)) :
    LexPos3 ⟪(s0x_fac29 N.facets).N t, W N p q⟫ ⟪(s0x_fac29 N.facets).N t, w⟫
      ⟪(s0x_fac29 N.facets).N t, (0 : ℝ³)⟫ := by
  rw [inner_W]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl (mul_pos (stageG_D2pos N) h)
  · exact Or.inr ⟨by rw [h]; ring, Or.inl h'⟩

private theorem wf_6_neg (N : NF29 x) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : wf N p q 6 < 0 := by
  rw [wf_6]; exact neg_neg_of_pos (mul_pos (add_pos hp hq) N.d234)

private theorem wf_8_pos (N : NF29 x) {p q : ℝ} (hq : 0 < q) : 0 < wf N p q 8 := by
  rw [wf_8]; exact mul_pos hq (by unfold S; linarith [N.hst])

private theorem lexA (N : NF29 x) {p q : ℝ} (w : ℝ³) (hp : 0 < p) (hq : 0 < q) (f0 : wf N p q 0 < 0)
    (f1 : wf N p q 1 ≤ 0) (f2 : wf N p q 2 < 0) (f3 : wf N p q 3 ≤ 0) (f4 : wf N p q 4 < 0)
    (hw1 : ⟪(s0x_fac29 N.facets).N 1, w⟫ < 0) (hw3 : ⟪(s0x_fac29 N.facets).N 3, w⟫ < 0)
    (hw7 : 0 < ⟪(s0x_fac29 N.facets).N 7, w⟫)
    (hfirst : ¬ (⟪x 4, W N p q⟫ ≤ ⟪x 1, W N p q⟫ ∧ ⟪x 4, W N p q⟫ ≤ ⟪x 3, W N p q⟫ ∧
      ⟪x 5, W N p q⟫ ≤ ⟪x 1, W N p q⟫ ∧ ⟪x 5, W N p q⟫ ≤ ⟪x 3, W N p q⟫))
    (hsec : ¬ (⟪x 1, W N p q⟫ ≤ ⟪x 4, W N p q⟫ ∧ ⟪x 1, W N p q⟫ ≤ ⟪x 5, W N p q⟫) ∨
      (⟪x 5, W N p q⟫ = ⟪x 1, W N p q⟫ ∧ ⟪x 5, w⟫ < ⟪x 1, w⟫)) : LexAny29 (s0x_fac29 N.facets) := by
  refine GenQuad.lexAny_of_clauses (s0x_fac29 N.facets) (k := 4) (le_refl 4)
    (c := cycSlab) cycSlab_inj (U := {5, 7, 8}) (Dn := {0, 1, 2, 3, 4, 6}) cycSlab_ud (W N p q) w 0 ?_ ?_ ?_
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact lexPos_up (Or.inl (by rw [wf_5]; exact hp))
    · exact lexPos_up (Or.inr ⟨wf_7 N p q, hw7⟩)
    · exact lexPos_up (Or.inl (wf_8_pos N hq))
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact lexPos_dn (Or.inl f0)
    · exact lexPos_dn (Or.inr ⟨f1, hw1⟩)
    · exact lexPos_dn (Or.inl f2)
    · exact lexPos_dn (Or.inr ⟨f3, hw3⟩)
    · exact lexPos_dn (Or.inl f4)
    · exact lexPos_dn (Or.inl (wf_6_neg N hp hq))
  · intro B b' c' d' hb hbc hcd hd
    have e1 : b' = 1 := by omega
    have e2 : c' = 2 := by omega
    have e3 : d' = 3 := by omega
    subst e1 e2 e3
    have hlt : ⟪x 5, W N p q⟫ = ⟪x 1, W N p q⟫ ∧ ⟪x 5, w⟫ < ⟪x 1, w⟫ →
        LexLt3 (⟪x 5, W N p q⟫, ⟪x 5, w⟫, ⟪x 5, (0 : ℝ³)⟫) (⟪x 1, W N p q⟫, ⟪x 1, w⟫, ⟪x 1, (0 : ℝ³)⟫) := by
      rintro ⟨h0, h1⟩
      exact Or.inr ⟨by simp only [h0, sub_self], Or.inl (by simpa using h1)⟩
    fin_cases B
    · exact lexClause_of_notM (fun h => hfirst h)
    · rcases hsec with h | h
      · exact lexClause_of_notM (fun ⟨_, _, a3, a4⟩ => h ⟨a3, a4⟩)
      · exact Or.inr (Or.inr (Or.inr (hlt h)))
    · exact lexClause_of_notM (fun ⟨a1, a2, a3, a4⟩ => hfirst ⟨a4, a3, a2, a1⟩)
    · rcases hsec with h | h
      · exact lexClause_of_notM (fun ⟨a1, a2, _, _⟩ => h ⟨a2, a1⟩)
      · exact Or.inl (hlt h)

/-- The tilt `-t (x5 - x1) + μ (x4 - x1)` with `μ > max 0 (1 - s)`: facets 015, 035 turn down, 346 turns up. -/
private theorem tiltA (N : NF29 x) (hg : N.b0 + N.h0 < 1) {μ : ℝ} (hμ : 0 < μ) (hμ' : 1 - N.s < μ) :
    ⟪(s0x_fac29 N.facets).N 1, -(N.t • (x 5 - x 1)) + μ • (x 4 - x 1)⟫ < 0 ∧
    ⟪(s0x_fac29 N.facets).N 3, -(N.t • (x 5 - x 1)) + μ • (x 4 - x 1)⟫ < 0 ∧
    0 < ⟪(s0x_fac29 N.facets).N 7, -(N.t • (x 5 - x 1)) + μ • (x 4 - x 1)⟫ := by
  have hD := stageG_D2pos N
  have ht := N.ht
  have ha := N.ha0
  have hh := N.hh0
  simp only [inner_add_right, inner_neg_right, real_inner_smul_right, EdgeTie.facing_eq, slk_015, slk_035, slk_346]
  ev_simp3
  refine ⟨?_, ?_, ?_⟩
  · have : 0 < N.D ^ 2 * (μ * N.h0) := by positivity
    linarith only [this]
  · have h1 : 0 < N.D ^ 2 * (N.t * -N.a0 + μ * (1 - N.b0 - N.h0)) :=
      mul_pos hD (add_pos (mul_pos ht (by linarith)) (mul_pos hμ (by linarith)))
    linarith only [h1]
  · have h1 : 0 < N.D ^ 2 * (N.t * (μ - (1 - N.s))) := mul_pos hD (mul_pos ht (by linarith))
    nlinarith

/-- With `x4 - x6` perpendicular to `x5 - x6` some such tilt puts `x5` below `x1`. -/
private theorem exists_mu (N : NF29 x) (hBC : ⟪x 4 - x 6, x 5 - x 6⟫ = 0) :
    ∃ μ : ℝ, 0 < μ ∧ 1 - N.s < μ ∧ ⟪x 5 - x 1, -(N.t • (x 5 - x 1)) + μ • (x 4 - x 1)⟫ < 0 := by
  have hS : 0 < N.s + N.t - 1 := by linarith [N.hst]
  have hE : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  set g := ⟪x 5 - x 1, x 4 - x 1⟫ with hgdef
  have hY : (1 - N.s) * g < N.t * ⟪x 5 - x 1, x 5 - x 1⟫ := by
    have e1 : x 4 - x 6 = (1 - N.s) • (x 4 - x 1) - N.t • (x 5 - x 1) := by nf29_vec N
    have e2 : (N.s + N.t - 1) • (x 5 - x 1) = (N.s - 1) • (x 5 - x 6) - N.s • (x 4 - x 6) := by nf29_vec N
    have h1 := congrArg (fun y => ⟪y, x 4 - x 6⟫) e2
    simp only [inner_sub_left, real_inner_smul_left, real_inner_comm (x 4 - x 6) (x 5 - x 6), hBC] at h1
    have h1' : (N.s + N.t - 1) * ⟪x 5 - x 1, x 4 - x 6⟫ = -(N.s * ⟪x 4 - x 6, x 4 - x 6⟫) := by
      rw [← real_inner_smul_left, e2, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm (x 4 - x 6) (x 5 - x 6), hBC]; ring
    have h2 : ⟪x 5 - x 1, x 4 - x 6⟫ = (1 - N.s) * g - N.t * ⟪x 5 - x 1, x 5 - x 1⟫ := by
      conv_lhs => rw [e1]
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    by_contra hn
    push Not at hn
    linarith only [mul_nonneg hS.le (by linarith : 0 ≤ ⟪x 5 - x 1, x 4 - x 6⟫),
      mul_pos N.hs hB, h2, hn, h1', hS, hB]
  have hmax : max 0 (1 - N.s) * g < N.t * ⟪x 5 - x 1, x 5 - x 1⟫ := by
    rcases max_choice 0 (1 - N.s) with h | h <;> rw [h]
    · rw [zero_mul]; exact mul_pos N.ht hE
    · exact hY
  set m := max 0 (1 - N.s) with hm
  set δ := N.t * ⟪x 5 - x 1, x 5 - x 1⟫ - m * g with hδ
  have hδ0 : 0 < δ := by linarith
  have hgp : 0 < |g| + 1 := by positivity
  have hε : 0 < δ / (|g| + 1) := div_pos hδ0 hgp
  refine ⟨m + δ / (|g| + 1), by linarith [le_max_left 0 (1 - N.s)], by linarith [le_max_right 0 (1 - N.s)], ?_⟩
  rw [inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right, ← hgdef]
  have h1 : δ / (|g| + 1) * (|g| + 1) = δ := div_mul_cancel₀ _ hgp.ne'
  nlinarith [mul_nonneg hε.le (sub_nonneg.2 (le_abs_self g))]

/-- **Rim 1435.**  Views in the plane of 346 with facets 015, 035 weakly down. -/
theorem viewA_closed (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) (ht : 1 ≤ N.t)
    (hg : N.b0 + N.h0 < 1) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (f0 : wf N p q 0 < 0)
    (f1 : wf N p q 1 ≤ 0) (f2 : wf N p q 2 < 0) (f3 : wf N p q 3 ≤ 0) (f4 : wf N p q 4 < 0)
    (hrim : q * (1 - N.s) ≤ p * N.s) : False := by
  have hS : 0 < N.s + N.t - 1 := by linarith [N.hst]
  obtain ⟨h1, hc, hv, -, htie⟩ := W_depths N hD.hOB hp hq
  have hA := algA_first p q N.s N.t _ _ _ _ hp hq N.hs h1 hS hc hv hrim
  have hB := algA_second N.s N.t _ _ _ N.hs ht h1 hS hc
  simp only [inner_sub_left] at hA
  suffices hL : LexAny29 (s0x_fac29 N.facets) from hN.2 (Minimality.Gen.lexAny_hasInwardMotion _ N.inj hL)
  by_cases hc0 : ⟪x 5 - x 6, W N p q⟫ = 0
  · obtain ⟨hUC, hBC⟩ := htie hc0
    rcases eq_or_lt_of_le ht with ht1 | ht1
    · exact (T1Right.rightAngles_false N hN hD.ha2 hD.hb0 hg hD.hOB hD.hZ ht1.symm hUC hBC).elim
    obtain ⟨μ, hμ, hμ', hlt⟩ := exists_mu N hBC
    obtain ⟨w1, w3, w7⟩ := tiltA N hg hμ hμ'
    refine lexA N _ hp hq f0 f1 f2 f3 f4 w1 w3 w7 (fun h => hA ⟨by linarith [h.2.2.1], by linarith [h.2.2.2]⟩) ?_
    by_cases hle : ⟪x 1, W N p q⟫ ≤ ⟪x 4, W N p q⟫ ∧ ⟪x 1, W N p q⟫ ≤ ⟪x 5, W N p q⟫
    · refine Or.inr ⟨?_, by rw [inner_sub_left] at hlt; linarith⟩
      have h0 := (hB (by simp only [inner_sub_left]; linarith [hle.1])
        (by simp only [inner_sub_left]; linarith [hle.2])).2 ht1
      rw [inner_sub_left] at h0 hc0
      linarith
    · exact Or.inl hle
  · obtain ⟨w1, w3, w7⟩ := tiltA N hg (μ := |1 - N.s| + 1) (by positivity) (by linarith [le_abs_self (1 - N.s)])
    refine lexA N _ hp hq f0 f1 f2 f3 f4 w1 w3 w7 (fun h => hA ⟨by linarith [h.2.2.1], by linarith [h.2.2.2]⟩)
      (Or.inl fun hle => hc0 ?_)
    exact (hB (by simp only [inner_sub_left]; linarith [hle.1]) (by simp only [inner_sub_left]; linarith [hle.2])).1

/-! ### Rim 0143: facets 015, 035 up -/

/-- The rim 0143. -/
def cyc0143 : ZMod 4 → Fin 7 := ![0, 1, 4, 3]

theorem cyc0143_inj : Function.Injective cyc0143 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

theorem cyc0143_ud : S0xCycUD s0x_S29 cyc0143 ({1, 3, 5, 7, 8} : Finset (Fin 9)) ({0, 2, 4, 6} : Finset (Fin 9)) := by
  unfold S0xCycUD
  intro i
  fin_cases i <;> decide

/-- **Rim 0143.**  Views in the plane of 346 with facets 015, 035 up; 012 and 023 may be edge-on. -/
theorem viewB_closed (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) (ht : 1 ≤ N.t)
    (hh1 : N.h0 ≤ 1) (hg : N.b0 + N.h0 < 1) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (f0 : wf N p q 0 ≤ 0)
    (f1 : 0 < wf N p q 1) (f2 : wf N p q 2 ≤ 0) (f3 : 0 < wf N p q 3) (f4 : wf N p q 4 < 0)
    (hC : q * (N.b0 * (1 - N.s) - -N.a0 * N.t) ≤ p * (-N.a0 * N.t + N.b0 * N.s)) : False := by
  have hS : 0 < N.s + N.t - 1 := by linarith [N.hst]
  have ha : 0 < -N.a0 := neg_pos.2 N.ha0
  obtain ⟨h1, hc, hv, hd0, htie⟩ := W_depths N hD.hOB hp hq
  have hT : 1 < N.t ∨ 0 < ⟪x 5 - x 6, W N p q⟫ := by
    rcases eq_or_lt_of_le ht with ht1 | ht1
    · refine Or.inr (lt_of_le_of_ne hc fun h => ?_)
      obtain ⟨hUC, hBC⟩ := htie h.symm
      exact T1Right.rightAngles_false N hN hD.ha2 hD.hb0 hg hD.hOB hD.hZ ht1.symm hUC hBC
    · exact Or.inl ht1
  have hP0 : 0 < N.t * (1 + -N.a0 - N.b0 - N.h0) + N.b0 * (N.s + N.t - 1) :=
    add_pos (mul_pos N.ht (by linarith)) (mul_pos hD.hb0 hS)
  have k1 := algB_first (-N.a0) N.b0 N.h0 p q N.s N.t _ _ _ _ _ hD.hb0 N.hh0 hp hq N.hs ht ha h1 hS hc hv hd0 hP0 hC
  have k2 := algB_second (-N.a0) N.b0 N.h0 p q N.s N.t _ _ _ _ _ ha hD.hb0 N.hh0 hh1 hp N.hs ht h1 hS hc hv hd0 hT
  simp only [inner_sub_left] at k1 k2
  have hw0 : ⟪(s0x_fac29 N.facets).N 0, x 4 - x 0⟫ < 0 := by
    rw [(s0x_fac29 N.facets).inner_sub, (s0x_fac29 N.facets).zero 0 0 (by decide)]
    linarith [(s0x_fac29 N.facets).neg 0 4 (by decide)]
  have hw2 : ⟪(s0x_fac29 N.facets).N 2, x 4 - x 0⟫ < 0 := by
    rw [(s0x_fac29 N.facets).inner_sub, (s0x_fac29 N.facets).zero 2 0 (by decide)]
    linarith [(s0x_fac29 N.facets).neg 2 4 (by decide)]
  have hw7 : 0 < ⟪(s0x_fac29 N.facets).N 7, x 4 - x 0⟫ := by
    rw [(s0x_fac29 N.facets).inner_sub, (s0x_fac29 N.facets).zero 7 4 (by decide)]
    linarith [(s0x_fac29 N.facets).neg 7 0 (by decide)]
  suffices hL : LexAny29 (s0x_fac29 N.facets) from hN.2 (Minimality.Gen.lexAny_hasInwardMotion _ N.inj hL)
  refine GenQuad.lexAny_of_clauses (s0x_fac29 N.facets) (k := 4) (le_refl 4)
    (c := cyc0143) cyc0143_inj (U := {1, 3, 5, 7, 8}) (Dn := {0, 2, 4, 6}) cyc0143_ud (W N p q) (x 4 - x 0) 0 ?_ ?_ ?_
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact lexPos_up (Or.inl f1)
    · exact lexPos_up (Or.inl f3)
    · exact lexPos_up (Or.inl (by rw [wf_5]; exact hp))
    · exact lexPos_up (Or.inr ⟨wf_7 N p q, hw7⟩)
    · exact lexPos_up (Or.inl (wf_8_pos N hq))
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact lexPos_dn (Or.inr ⟨f0, hw0⟩)
    · exact lexPos_dn (Or.inr ⟨f2, hw2⟩)
    · exact lexPos_dn (Or.inl f4)
    · exact lexPos_dn (Or.inl (wf_6_neg N hp hq))
  · intro B b' c' d' hb hbc hcd hd
    have e1 : b' = 1 := by omega
    have e2 : c' = 2 := by omega
    have e3 : d' = 3 := by omega
    subst e1 e2 e3
    have m1 : ¬ (⟪x 1, W N p q⟫ ≤ ⟪x 0, W N p q⟫ ∧ ⟪x 1, W N p q⟫ ≤ ⟪x 4, W N p q⟫ ∧
        ⟪x 3, W N p q⟫ ≤ ⟪x 0, W N p q⟫ ∧ ⟪x 3, W N p q⟫ ≤ ⟪x 4, W N p q⟫) := fun ⟨a1, a2, a3, a4⟩ =>
      k2 ⟨by linarith, by linarith, by linarith, by linarith⟩
    have m2 : ¬ (⟪x 0, W N p q⟫ ≤ ⟪x 1, W N p q⟫ ∧ ⟪x 0, W N p q⟫ ≤ ⟪x 3, W N p q⟫ ∧
        ⟪x 4, W N p q⟫ ≤ ⟪x 1, W N p q⟫ ∧ ⟪x 4, W N p q⟫ ≤ ⟪x 3, W N p q⟫) := fun ⟨a1, a2, a3, a4⟩ =>
      k1 ⟨by linarith, by linarith, by linarith, by linarith⟩
    fin_cases B
    · exact lexClause_of_notM (fun h => m1 h)
    · exact lexClause_of_notM (fun ⟨a1, a2, a3, a4⟩ => m2 ⟨a3, a4, a1, a2⟩)
    · exact lexClause_of_notM (fun ⟨a1, a2, a3, a4⟩ => m1 ⟨a4, a3, a2, a1⟩)
    · exact lexClause_of_notM (fun ⟨a1, a2, a3, a4⟩ => m2 ⟨a2, a1, a4, a3⟩)

/-! ### Shape identities -/

private theorem E3_eq (N : NF29 x) : E3 N = p3 N - N.h0 * S N := by unfold E3 p3 S; ring
private theorem aE3_eq (N : NF29 x) : -N.a0 * E3 N = p3 N * (-N.a0 - N.h0 * N.s) - q3 N * (N.h0 * (N.s - 1)) := by
  unfold E3 p3 q3; ring
private theorem det32 (N : NF29 x) : p3 N * R N - q3 N * r N = P0 N * J5 N := by
  unfold p3 q3 r; unfold R J4 J5 P0 M g4 g5 d S; ring
private theorem Bst_eq (N : NF29 x) : Bst N = r N * (-N.a0 - N.h0 * N.s) - R N * (N.h0 * (N.s - 1)) := by
  unfold Bst r; unfold R J4 P0 D2 Q M g4 g5 d f S; ring
private theorem aP_eq (N : NF29 x) : -N.a0 * P N = N.b0 * Q N + N.h0 * M N := by unfold P Q M; ring
private theorem q3_pos (N : NF29 x) : 0 < q3 N := by unfold q3; linarith [N.d035]
private theorem rimA_eq (N : NF29 x) : p3 N * N.s - q3 N * (1 - N.s) = -N.a0 * S N := by unfold p3 q3 S; ring
private theorem rimB_eq (N : NF29 x) : r N * (-N.a0 * N.t + N.b0 * N.s) - R N * (N.b0 * (1 - N.s) - -N.a0 * N.t) = M N * P0 N := by
  unfold r; unfold R J4 P0 M g4 g5 d S; ring

/-- `1 ≤ t` gives `b + h < 1` (facet 035). -/
private theorem bh_lt_one (N : NF29 x) (ht : 1 ≤ N.t) : N.b0 + N.h0 < 1 := by
  have h := q3_pos N
  unfold q3 at h
  by_contra hn
  push Not at hn
  linarith only [mul_nonneg N.hs.le (by linarith : 0 ≤ N.b0 + N.h0 - 1),
    mul_nonneg (neg_pos.2 N.ha0).le (sub_nonneg.2 ht), hn, h, ht]

private theorem g4_pos (N : NF29 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hg : N.b0 + N.h0 < 1) : 0 < g4 N := by
  have h5 := N.hDG5
  have ha := neg_pos.2 N.ha0
  have hc := neg_pos.2 ha2
  have he := neg_pos.2 N.hb2
  by_contra hn
  unfold g4 at hn
  push Not at hn
  linarith only [mul_pos hb0 h5, mul_nonneg ha.le (neg_nonneg.2 hn),
    mul_pos (mul_pos ha he) (sub_pos.2 hg), mul_pos (mul_pos hb0 hc) (sub_pos.2 hg), hb0, h5, ha,
    hn, he, hg, hc]

/-- A positive number below three positive bounds. -/
private theorem exists_small (A B C X Y Z : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    ∃ ε : ℝ, 0 < ε ∧ ε * A ≤ X ∧ ε * B ≤ Y ∧ ε * C ≤ Z := by
  refine ⟨min (min (X / A) (Y / B)) (Z / C), by positivity, ?_, ?_, ?_⟩
  · exact (le_div_iff₀ hA).1 ((min_le_left _ _).trans (min_le_left _ _))
  · exact (le_div_iff₀ hB).1 ((min_le_left _ _).trans (min_le_right _ _))
  · exact (le_div_iff₀ hC).1 (min_le_right _ _)

/-! ### The three views -/

/-- `E3 ≤ 0`: the view edge-on to 035 (or close to `-(x4 - x6)` if `p3 ≤ 0`). -/
private theorem closed_E3_nonpos (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) (ht : 1 ≤ N.t)
    (hE : E3 N ≤ 0) : False := by
  obtain ⟨hS, hd, hf, hM, hP, hQ, hJ4, hJ5, hR, hD2, hP0⟩ := stageG_pos N hD.hb0
  have hg := bh_lt_one N ht
  have hq := q3_pos N
  have ha := neg_pos.2 N.ha0
  have he := neg_pos.2 N.hb2
  have hh := N.hh0
  have hk := N.hh2
  have ht0 := N.ht
  have hb := hD.hb0
  have hdet := det32 N
  have hPJ := mul_pos hP0 hJ5
  rcases lt_or_ge 0 (p3 N) with hp | hp
  · refine viewA_closed N hN hD ht hg hp hq ?_ ?_ ?_ ?_ ?_ ?_
    · have e : wf N (p3 N) (q3 N) 0 = M N * E3 N - (S N * N.b0 + N.t * (-N.a0 + (1 - N.b0 - N.h0))) * Q N := by
        rw [wf_0, E3_eq]
        have := aP_eq N
        unfold p3 q3 S
        linear_combination (N.s + N.t - 1) * (-1 : ℝ) * this
      rw [e]
      have : 0 < (S N * N.b0 + N.t * (-N.a0 + (1 - N.b0 - N.h0))) * Q N :=
        mul_pos (add_pos (mul_pos hS hb) (mul_pos ht0 (by linarith))) hQ
      linarith only [mul_nonneg hM.le (neg_nonneg.2 hE), this, hM, hE]
    · rw [wf_1, ← aE3_eq]; linarith only [mul_nonneg ha.le (neg_nonneg.2 hE), ha, hE]
    · rw [wf_2]; linarith
    · rw [wf_3]; linarith
    · have e : wf N (p3 N) (q3 N) 4 = -N.b2 * E3 N + -N.b2 * N.h0 * S N - N.h2 * N.t * (-N.a0 + (1 - N.b0 - N.h0)) := by
        rw [wf_4, E3_eq]; unfold p3 q3; ring
      rw [e]
      have hV := hD.hV
      unfold NF29.V at hV
      unfold D2 f at hD2
      linarith only [mul_nonneg he.le (neg_nonneg.2 hE), mul_pos hh hD2,
        mul_pos ht0 (neg_pos.2 hV), he, hE, hh, hD2, ht0, hV]
    · have := rimA_eq N; linarith only [mul_pos ha hS, this, ha, hS]
  · have hg1 : 0 < 1 - N.b0 - N.h0 := by linarith
    have hs1 : 1 < N.s := by
      by_contra hn; push Not at hn
      unfold p3 at hp
      linarith only [mul_pos ha ht0, mul_nonneg (sub_nonneg.2 hn) hg1.le, hp, ha, ht0, hn, hg1]
    have hσ := sub_pos.2 hs1
    have hr : r N < 0 := by
      by_contra hn; push Not at hn
      linarith only [mul_nonneg hq.le hn, mul_nonneg (neg_nonneg.2 hp) hR.le, hdet, hPJ, hq, hn,
        hp, hR]
    obtain ⟨ε, hε, h1, h2, h3⟩ := exists_small (M N) (-N.a0) (-N.b2) ((N.s - 1) * P N + N.t * Q N)
      (N.h0 * (N.s - 1)) (N.h2 * N.t) hM ha he (by positivity) (by positivity) (by positivity)
    have hs0 := N.hs
    refine viewA_closed N hN hD ht hg hε one_pos ?_ ?_ ?_ ?_ ?_ ?_
    · rw [wf_0]; linarith only [mul_pos hε (add_pos (mul_pos hs0 hP) (mul_pos ht0 hQ)), h1, hε, hs0, hP, ht0, hQ]
    · rw [wf_1]; linarith only [mul_pos hε (mul_pos hh hs0), h2, hε, hh, hs0]
    · rw [wf_2]; linarith only [mul_pos hε hR, hr, hε, hR]
    · rw [wf_3]; linarith only [mul_pos hε hq, hp, hε, hq]
    · rw [wf_4]; linarith only [mul_pos hε (mul_pos hk ht0), h3, hε, hk, ht0]
    · linarith only [mul_pos hε hs0, hs1, hε, hs0]

/-- `r, Bst > 0`, `D2 ≤ P0`: the view edge-on to 023 (Cell I, with its ties and without its bounds). -/
private theorem closed_023 (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) (ht : 1 ≤ N.t) (hh1 : N.h0 ≤ 1)
    (hr : 0 < r N) (hB : 0 < Bst N) (hPD : D2 N ≤ P0 N) : False := by
  obtain ⟨hS, hd, hf, hM, hP, hQ, hJ4, hJ5, hR, hD2, hP0⟩ := stageG_pos N hD.hb0
  have he := neg_pos.2 N.hb2
  refine viewB_closed N hN hD ht hh1 (bh_lt_one N ht) hr hR ?_ ?_ ?_ ?_ ?_ ?_
  · have e : wf N (r N) (R N) 0 = -(M N * (P0 N - D2 N)) := by
      rw [← linFace_A]; unfold wf linFace; ring
    rw [e]; linarith only [mul_nonneg hM.le (sub_nonneg.2 hPD), hM, hPD]
  · rw [wf_1, ← Bst_eq]; exact hB
  · rw [wf_2]; linarith
  · rw [wf_3]; linarith [det32 N, mul_pos hP0 hJ5]
  · have e : wf N (r N) (R N) 4 = -(-N.b2 * P0 N + (P N + N.b2) * D2 N) := by
      rw [← linFace_E]; unfold wf linFace; ring
    rw [e]; linarith only [mul_nonneg he.le (sub_nonneg.2 hPD), mul_pos hP hD2, he, hPD, hP, hD2]
  · linarith [rimB_eq N, mul_pos hM hP0]

/-- `1 ≤ s`, `E3 > 0`, `Bst ≤ 0`: a view close to the one edge-on to 015. -/
private theorem closed_015 (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) (ht : 1 ≤ N.t) (hh1 : N.h0 ≤ 1)
    (hs : 1 ≤ N.s) (hE : 0 < E3 N) (hB : Bst N ≤ 0) : False := by
  obtain ⟨hS, hd, hf, hM, hP, hQ, hJ4, hJ5, hR, hD2, hP0⟩ := stageG_pos N hD.hb0
  have hg := bh_lt_one N ht
  have hq := q3_pos N
  have ha := neg_pos.2 N.ha0
  have he := neg_pos.2 N.hb2
  have hh := N.hh0
  have hk := N.hh2
  have ht0 := N.ht
  have hs0 := N.hs
  have hb := hD.hb0
  have hσ := sub_nonneg.2 hs
  have hp : 0 < p3 N := by have := E3_eq N; linarith only [mul_pos hh hS, hE, this, hh, hS]
  have hq' : 0 < -N.a0 - N.h0 * N.s := by
    have h1 := aE3_eq N
    by_contra hn; push Not at hn
    linarith only [mul_pos ha hE, mul_nonneg hp.le (neg_nonneg.2 hn),
      mul_nonneg hq.le (mul_nonneg hh.le hσ), h1, ha, hE, hp, hn, hq, hh, hσ]
  have hE4 : 0 < N.h2 * N.t * (-N.a0 - N.h0) - N.h0 * (N.s - 1) * -N.b2 := by
    have hE' := hE
    unfold E3 at hE'
    have hV := hD.hV
    unfold NF29.V at hV
    have hd2 := N.d234
    by_contra hn; push Not at hn
    have h1 : 0 < N.h2 * ((-N.a0 - N.h0) * N.t - (N.s - 1) * (1 - N.b0)) := mul_pos hk hE'
    have h2 : 0 < (N.s - 1) * (N.h0 * -N.b2 - N.h2 * (1 - N.b0)) := by linarith only [hn, h1]
    have h3 : 0 < N.h0 * -N.b2 - N.h2 * (1 - N.b0) := by
      by_contra h; push Not at h; linarith only [mul_nonneg hσ (neg_nonneg.2 h), hn, h1, hσ, h]
    linarith only [mul_pos hh hd2,
      mul_pos ht0 (by linarith : 0 < N.h2 * -N.a0 - N.h0 * (1 - N.a2)), hV, h3, hn, hh, hd2,
      ht0]
  have hX : 0 < Q N * (E3 N + (N.s - 1)) := mul_pos hQ (by linarith)
  obtain ⟨ε, hε, h1, h2, h3⟩ := exists_small (M N) (2 * q3 N) (-N.b2) (Q N * (E3 N + (N.s - 1)))
    (-N.a0 * E3 N) _ hM (by positivity) he hX (mul_pos ha hE) hE4
  have hp' : 0 < N.h0 * (N.s - 1) + ε := by linarith only [mul_nonneg hh.le hσ, hε, hh, hσ]
  refine viewB_closed N hN hD ht hh1 hg hp' hq' ?_ ?_ ?_ ?_ ?_ ?_
  · have e : wf N (N.h0 * (N.s - 1) + ε) (-N.a0 - N.h0 * N.s) 0 =
        -(Q N * (E3 N + (N.s - 1))) + ε * (M N - N.s * P N - N.t * Q N) := by
      rw [wf_0]; unfold E3 Q P M; ring
    rw [e]; linarith [mul_pos hε (add_pos (mul_pos hs0 hP) (mul_pos ht0 hQ))]
  · rw [wf_1]; linarith [mul_pos hε hq']
  · rw [wf_2]; linarith [Bst_eq N, mul_pos hε hR]
  · rw [wf_3]; linarith [aE3_eq N, mul_pos ha hE]
  · rw [wf_4]; linarith [mul_pos hε (mul_pos hk ht0)]
  · have k1 := mul_pos hp' (add_pos (mul_pos ha ht0) (mul_pos hb hs0))
    have k2 : 0 ≤ (-N.a0 - N.h0 * N.s) * (N.b0 * (N.s - 1) + -N.a0 * N.t) :=
      mul_nonneg hq'.le (add_nonneg (mul_nonneg hb.le hσ) (mul_pos ha ht0).le)
    linarith

/-! ### The slab `1 ≤ t` is closed -/

/-- No live cell `E02a`, `h0 < h2`: `D2 ≤ P0`. -/
private theorem D2_le_P0 (N : NF29 x) (hl : ¬ EdgeTie.LiveE02a N) (hk : N.h0 < N.h2) : D2 N ≤ P0 N := by
  by_contra hn
  push Not at hn
  have hD := stageG_D2pos N
  refine hl ⟨?_, ?_⟩
  · rw [EdgeTie.facing_eq]; refine mul_pos hD ?_
    simp only [slk_1456]; ev_simp3; linarith
  · rw [EdgeTie.facing_eq]; refine mul_pos hD ?_
    simp only [slk_346]; unfold P0 D2 d f S at hn; ev_simp3; linarith

/-- **A type-29 Nopert on the Stage G domain has `t < 1`.** -/
theorem t_lt_one (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) : N.t < 1 := by
  by_contra ht
  push Not at ht
  have hT := edgeTieResid N hN hD
  have hh1 := hT.h0
  have hg := bh_lt_one N ht
  have hg4 := g4_pos N hD.ha2 hD.hb0 hg
  have hq := q3_pos N
  have ha := neg_pos.2 N.ha0
  have hh := N.hh0
  obtain ⟨hS, hd, hf, hM, hP, hQ, hJ4, hJ5, hR, hD2, hP0⟩ := stageG_pos N hD.hb0
  rcases le_or_gt (E3 N) 0 with hE | hE
  · exact closed_E3_nonpos N hN hD ht hE
  have hr_eq : r N = (1 - N.s) * g4 N - N.t * g5 N := by unfold r R J4; ring
  -- the view edge-on to 023, once its three signs are known
  have key : 0 < r N → 0 < Bst N → False := fun hr hB => by
    refine closed_023 N hN hD ht hh1 hr hB (D2_le_P0 N hT.live.2.2.2.2.1 ?_)
    by_contra hk
    push Not at hk
    rcases hT.h20 hk with ⟨h5, hs⟩ | ⟨h, -⟩
    · rw [hr_eq, hs] at hr; linarith only [mul_pos N.ht h5, hr, h5]
    · linarith [hD.hb0]
  have hp : 0 < p3 N := by have := E3_eq N; linarith only [mul_pos hh hS, hE, this, hh, hS]
  have hE' := aE3_eq N
  have hB' := Bst_eq N
  have hdet := det32 N
  rcases lt_or_ge N.s 1 with hs | hs
  · have h5 : g5 N ≤ 0 := by
      by_contra hn
      push Not at hn
      rcases lt_or_ge (N.a2 + N.h2) 1 with h | h
      · exact hs.ne (hT.g5s hn h)
      · unfold g5 at hn
        linarith only [mul_nonneg (neg_pos.2 hD.ha2).le (sub_nonneg.2 hh1),
          mul_nonneg ha.le (by linarith [hD.ha2] : 0 ≤ N.h2 - 1), h, hn, hh1, ha]
    have hr : 0 < r N := by rw [hr_eq]; linarith only [mul_pos (sub_pos.2 hs) hg4, mul_nonneg N.ht.le (neg_nonneg.2 h5), hs, hg4, h5]
    refine key hr ?_
    have h1s : 0 < N.h0 * (1 - N.s) := mul_pos hh (sub_pos.2 hs)
    rcases le_or_gt 0 (-N.a0 - N.h0 * N.s) with h | h
    · rw [hB']; linarith only [mul_nonneg hr.le h, mul_pos hR h1s, hr, h, hR, h1s]
    · have e : q3 N * Bst N = R N * (-N.a0 * E3 N) - (-N.a0 - N.h0 * N.s) * (P0 N * J5 N) := by
        rw [hB', hE', ← hdet]; ring
      by_contra hn
      push Not at hn
      linarith only [mul_pos hR (mul_pos ha hE), mul_pos (neg_pos.2 h) (mul_pos hP0 hJ5),
        mul_nonneg hq.le (neg_nonneg.2 hn), e, hR, ha, hE, h, hP0, hJ5, hq, hn]
  · rcases le_or_gt (Bst N) 0 with hB | hB
    · exact closed_015 N hN hD ht hh1 hs hE hB
    · refine key ?_ hB
      have hσ := mul_nonneg hh.le (sub_nonneg.2 hs)
      have hq' : 0 < -N.a0 - N.h0 * N.s := by
        by_contra hn; push Not at hn
        linarith only [mul_pos ha hE, mul_nonneg hp.le (neg_nonneg.2 hn), mul_nonneg hq.le hσ, hE',
          ha, hE, hp, hn, hq, hσ]
      by_contra hn; push Not at hn
      linarith only [mul_nonneg (neg_nonneg.2 hn) hq'.le, mul_nonneg hR.le hσ, hB', hB, hn, hq',
        hR, hσ]

theorem a2_add_h2_le_one_of {x : Fin 7 → ℝ³} {N : NF29 x} (hT : EdgeTieResid N) (ht : N.t < 1) :
    N.a2 + N.h2 ≤ 1 := hT.ah ht

/-! ### Satisfiability

Shapes `(a0, b0, h0, a2, b2, h2, s, t)` of the domain with `1 ≤ t`, one per view (edge-on to 035, 023, close to 015), and
numbers for the hypotheses of the depth lemmas. -/

end SlabT

end Minimality.H29
