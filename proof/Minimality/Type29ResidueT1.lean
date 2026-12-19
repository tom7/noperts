module

public import Minimality.Type29SlabT1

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

/-! ### Pure algebra at `t = 1` -/

structure ShapeT1 (a0 b0 h0 a2 b2 h2 s : ℝ) : Prop where
  hh0 : 0 < h0
  ha0 : a0 < 0
  hb2 : b2 < 0
  ha2 : a2 < 0
  hb0 : 0 < b0
  hF5 : 0 < h0 * a2 - h2 * a0
  hDD : 0 < a0 * b2 - a2 * b0
  hDG4 : 0 < a0 * b2 - a2 * b0 + (b0 * (1 - h2) - b2 * (1 - h0))
  hE35 : (b0 - 1 + h0) * a2 - a0 * b2 + a0 * (1 - h2) < 0
  hs1 : 1 < s
  d035 : 0 < -((b0 - 1 + h0) * s)

theorem alg_p (a0 b0 h0 a2 b2 h2 s : ℝ) (H : ShapeT1 a0 b0 h0 a2 b2 h2 s) : b0 + h0 < 1 := by
  have := H.d035; have := H.hs1; nlinarith

theorem alg_q (a0 b0 h0 a2 b2 h2 s : ℝ) (H : ShapeT1 a0 b0 h0 a2 b2 h2 s) : b2 + h2 < 1 := by
  have hp := alg_p _ _ _ _ _ _ _ H
  have h1 := H.hE35; have h2' := H.ha0; have h3 := H.ha2
  by_contra hq
  push Not at hq
  nlinarith [mul_nonneg (neg_nonneg.2 h2'.le) (sub_nonneg.2 hq), mul_pos (neg_pos.2 h3) (sub_pos.2 hp)]

theorem alg_K (a0 b0 h0 a2 b2 h2 s : ℝ) (H : ShapeT1 a0 b0 h0 a2 b2 h2 s) :
    0 < a0 * (b2 + h2 - 1) - a2 * (b0 + h0 - 1) := by
  have h1 := H.hE35; nlinarith

theorem alg_F (a0 b0 h0 a2 b2 h2 s : ℝ) (H : ShapeT1 a0 b0 h0 a2 b2 h2 s) :
    0 < b0 * (1 - h2) - b2 * (1 - h0) := by
  have hp := alg_p _ _ _ _ _ _ _ H; have hq := alg_q _ _ _ _ _ _ _ H
  have hb := H.hb0; have he := H.hb2
  nlinarith [mul_pos hb (by linarith : 0 < 1 - h2 - b2), mul_pos (neg_pos.2 he) (by linarith : 0 < 1 - b0 - h0)]

theorem alg_E1 (a0 b0 h0 a2 b2 h2 s : ℝ) (H : ShapeT1 a0 b0 h0 a2 b2 h2 s)
    (hpq : b2 + h2 ≤ b0 + h0) :
    a0 * (b0 + h0) * (1 - h2) - a0 * b2 + h0 * a2 * (b0 + h0 - 1) < 0 := by
  have hp := alg_p _ _ _ _ _ _ _ H
  have h5 := H.hF5; have ha := H.ha0
  nlinarith [mul_pos h5 (sub_pos.2 hp), mul_nonneg (neg_pos.2 ha).le (sub_nonneg.2 hpq)]

theorem alg_C0 (a0 b0 h0 a2 b2 h2 s : ℝ) (H : ShapeT1 a0 b0 h0 a2 b2 h2 s)
    (hpq : b0 + h0 < b2 + h2) : a0 * (b2 + h2) - a2 * (b0 + h0) < 0 := by
  have hq := alg_q _ _ _ _ _ _ _ H; have hK := alg_K _ _ _ _ _ _ _ H
  have hc := H.ha2
  have hp0 : 0 < b0 + h0 := add_pos H.hb0 H.hh0
  have hac : a0 < a2 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_pos.2 hq).le, mul_pos (neg_pos.2 hc) (sub_pos.2 hpq)]
  nlinarith [mul_pos (sub_pos.2 hac) (hp0.trans hpq), mul_pos (neg_pos.2 hc) (sub_pos.2 hpq)]

/-! ### RobUni from a monotone chain of consecutive positions -/

private theorem zmod5_tab' : ((0 : ZMod 5) + 1 = 1) ∧ ((0 : ZMod 5) + 2 = 2) ∧ ((0 : ZMod 5) + 3 = 3) ∧
    ((0 : ZMod 5) + 4 = 4) ∧ ((1 : ZMod 5) + 1 = 2) ∧ ((1 : ZMod 5) + 2 = 3) ∧
    ((1 : ZMod 5) + 3 = 4) ∧ ((1 : ZMod 5) + 4 = 0) ∧ ((2 : ZMod 5) + 1 = 3) ∧
    ((2 : ZMod 5) + 2 = 4) ∧ ((2 : ZMod 5) + 3 = 0) ∧ ((2 : ZMod 5) + 4 = 1) ∧
    ((3 : ZMod 5) + 1 = 4) ∧ ((3 : ZMod 5) + 2 = 0) ∧ ((3 : ZMod 5) + 3 = 1) ∧
    ((3 : ZMod 5) + 4 = 2) ∧ ((4 : ZMod 5) + 1 = 0) ∧ ((4 : ZMod 5) + 2 = 1) ∧
    ((4 : ZMod 5) + 3 = 2) ∧ ((4 : ZMod 5) + 4 = 3) := by decide

/-- A 5-cycle with four consecutive strictly monotone values is robustly unimodal. -/
theorem robUni5_chain (z : ZMod 5 → ℝ) (i : ZMod 5)
    (h : (z i < z (i + 1) ∧ z (i + 1) < z (i + 2) ∧ z (i + 2) < z (i + 3)) ∨
      (z (i + 3) < z (i + 2) ∧ z (i + 2) < z (i + 1) ∧ z (i + 1) < z i)) : RobUni z := by
  obtain ⟨a01, a02, a03, a04, a11, a12, a13, a14, a21, a22, a23, a24, a31, a32, a33, a34,
    a41, a42, a43, a44⟩ := zmod5_tab'
  intro B b c d hb hbc hcd hd
  have hB := (by decide : ∀ B : ZMod 5, B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4) B
  have hi := (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) i
  have hbcd : (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 1 ∧ c = 2 ∧ d = 4) ∨ (b = 1 ∧ c = 3 ∧ d = 4) ∨
      (b = 2 ∧ c = 3 ∧ d = 4) := by omega
  rintro ⟨h1, h2, h3, h4⟩
  rcases hbcd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases hB with rfl | rfl | rfl | rfl | rfl <;>
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  simp only [Nat.cast_one, Nat.cast_ofNat, a01, a02, a03, a04, a11, a12, a13, a14, a21, a22, a23,
    a24, a31, a32, a33, a34, a41, a42, a43, a44] at h1 h2 h3 h4 h <;>
  rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> linarith

private theorem zmod4_tab' : ((0 : ZMod 4) + 1 = 1) ∧ ((0 : ZMod 4) + 2 = 2) ∧ ((0 : ZMod 4) + 3 = 3) ∧
    ((1 : ZMod 4) + 1 = 2) ∧ ((1 : ZMod 4) + 2 = 3) ∧ ((1 : ZMod 4) + 3 = 0) ∧
    ((2 : ZMod 4) + 1 = 3) ∧ ((2 : ZMod 4) + 2 = 0) ∧ ((2 : ZMod 4) + 3 = 1) ∧
    ((3 : ZMod 4) + 1 = 0) ∧ ((3 : ZMod 4) + 2 = 1) ∧ ((3 : ZMod 4) + 3 = 2) := by decide

/-- A 4-cycle with three consecutive strictly monotone values is robustly unimodal. -/
theorem robUni4_chain (z : ZMod 4 → ℝ) (i : ZMod 4)
    (h : (z i < z (i + 1) ∧ z (i + 1) < z (i + 2)) ∨ (z (i + 2) < z (i + 1) ∧ z (i + 1) < z i)) :
    RobUni z := by
  obtain ⟨a01, a02, a03, a11, a12, a13, a21, a22, a23, a31, a32, a33⟩ := zmod4_tab'
  intro B b c d hb hbc hcd hd
  have hB := (by decide : ∀ B : ZMod 4, B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3) B
  have hi := (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i
  have hbcd : b = 1 ∧ c = 2 ∧ d = 3 := by omega
  obtain ⟨rfl, rfl, rfl⟩ := hbcd
  rintro ⟨h1, h2, h3, h4⟩
  rcases hB with rfl | rfl | rfl | rfl <;> rcases hi with rfl | rfl | rfl | rfl <;>
  simp only [Nat.cast_one, Nat.cast_ofNat, a01, a02, a03, a11, a12, a13, a21, a22, a23, a31, a32,
    a33] at h1 h2 h3 h4 h <;>
  rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-! ### The line view `N023 x N356` -/

noncomputable def pF (N : NF29 x) : ℝ := N.b0 * (1 - N.h2) - N.b2 * (1 - N.h0)
noncomputable def kK (N : NF29 x) : ℝ := N.a0 * (N.b2 + N.h2 - 1) - N.a2 * (N.b0 + N.h0 - 1)

/-- At `t = 1`: `V = s F U - (K + s F) C`, `U = x3 - x6`, `C = x5 - x6`, perpendicular to the normals of
facets 023 and 356. -/
noncomputable def VLResT1 (N : NF29 x) : ℝ³ :=
  (N.s * pF N) • (x 3 - x 6) - (kK N + N.s * pF N) • (x 5 - x 6)

theorem inner_VL (N : NF29 x) (t : Fin 9) :
    ⟪(s0x_fac29 N.facets).N t, VLResT1 N⟫ = -(N.D ^ 2) * ((N.s * pF N) * (slk N t 3 - slk N t 6) -
      (kK N + N.s * pF N) * (slk N t 5 - slk N t 6)) := by
  have h1 := (s0x_fac29 N.facets).inner_sub t 3 6
  have h2 := (s0x_fac29 N.facets).inner_sub t 5 6
  simp only [VLResT1, inner_sub_right, real_inner_smul_right, h1, h2, stageG_fval]
  ring

theorem VL_f2 (N : NF29 x) (ht : N.t = 1) : ⟪(s0x_fac29 N.facets).N 2, VLResT1 N⟫ = 0 := by
  rw [inner_VL]; simp only [slk_023]; ev_simp3; simp only [ht, pF, kK]; ring
theorem VL_f8 (N : NF29 x) : ⟪(s0x_fac29 N.facets).N 8, VLResT1 N⟫ = 0 := by
  rw [inner_VL]; simp only [slk_356]; ev_simp3; simp only [pF, kK]; ring
theorem VL_f0 (N : NF29 x) (ht : N.t = 1) : ⟪(s0x_fac29 N.facets).N 0, VLResT1 N⟫ =
    N.D ^ 2 * (N.s * (-(N.a0 * N.b2 - N.a2 * N.b0)) * ((N.b0 + N.h0) - (N.b2 + N.h2))) := by
  rw [inner_VL]; simp only [slk_012]; ev_simp3; simp only [ht, pF, kK]; ring
theorem VL_f1 (N : NF29 x) : ⟪(s0x_fac29 N.facets).N 1, VLResT1 N⟫ =
    N.D ^ 2 * (N.s * (N.a0 * (N.b0 + N.h0) * (1 - N.h2) - N.a0 * N.b2 + N.h0 * N.a2 * (N.b0 + N.h0 - 1))) := by
  rw [inner_VL]; simp only [slk_015]; ev_simp3; simp only [pF, kK]; ring
theorem VL_f3 (N : NF29 x) (ht : N.t = 1) : ⟪(s0x_fac29 N.facets).N 3, VLResT1 N⟫ =
    N.D ^ 2 * (N.s * (N.b0 + N.h0 - 1) * kK N) := by
  rw [inner_VL]; simp only [slk_035]; ev_simp3; simp only [ht, pF, kK]; ring
theorem VL_f4 (N : NF29 x) (ht : N.t = 1) : ⟪(s0x_fac29 N.facets).N 4, VLResT1 N⟫ =
    N.D ^ 2 * (N.s * (N.b2 + N.h2) * pF N) := by
  rw [inner_VL]; simp only [slk_124]; ev_simp3; simp only [ht, pF, kK]; ring
theorem VL_f5 (N : NF29 x) : ⟪(s0x_fac29 N.facets).N 5, VLResT1 N⟫ =
    N.D ^ 2 * (-(N.s * pF N)) := by
  rw [inner_VL]; simp only [slk_1456]; ev_simp3; simp only [pF, kK]; ring
theorem VL_f6 (N : NF29 x) (ht : N.t = 1) : ⟪(s0x_fac29 N.facets).N 6, VLResT1 N⟫ =
    N.D ^ 2 * (N.s * (1 - (N.b2 + N.h2)) * (N.a0 * N.b2 - N.a2 * N.b0 + pF N)) := by
  rw [inner_VL]; simp only [slk_234]; ev_simp3; simp only [ht, pF, kK]; ring
theorem VL_f7 (N : NF29 x) (ht : N.t = 1) : ⟪(s0x_fac29 N.facets).N 7, VLResT1 N⟫ =
    N.D ^ 2 * (N.s * (kK N + N.s * pF N)) := by
  rw [inner_VL]; simp only [slk_346]; ev_simp3; simp only [ht, pF, kK]; ring

/-! ### Depths -/

theorem shapeT1_of (N : NF29 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hC : CellT1Slab N)
    (ht : N.t = 1) : ShapeT1 N.a0 N.b0 N.h0 N.a2 N.b2 N.h2 N.s := by
  obtain ⟨hs1, -⟩ := hC
  have d2 := N.d035; rw [ht] at d2
  exact ⟨N.hh0, N.ha0, N.hb2, ha2, hb0, N.hF5, N.hDD, N.hDG4, N.hE35, hs1, by linarith⟩

theorem VL_depths (N : NF29 x) (ht : N.t = 1) (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0)
    (hBC : ⟪x 4 - x 6, x 5 - x 6⟫ = 0) :
    ⟪x 3 - x 6, VLResT1 N⟫ = N.s * pF N * ⟪x 3 - x 6, x 3 - x 6⟫ ∧
    ⟪x 4 - x 6, VLResT1 N⟫ = N.s * pF N * ⟪x 3 - x 6, x 4 - x 6⟫ ∧
    N.s * ⟪x 1 - x 6, VLResT1 N⟫ = N.s * (N.s * pF N * ⟪x 3 - x 6, x 4 - x 6⟫) -
      (kK N + N.s * pF N) * ⟪x 5 - x 6, x 5 - x 6⟫ := by
  have hU' : ⟪x 5 - x 6, x 3 - x 6⟫ = 0 := by rw [real_inner_comm]; exact hUC
  have e3 : ⟪x 3 - x 6, VLResT1 N⟫ = N.s * pF N * ⟪x 3 - x 6, x 3 - x 6⟫ := by
    simp only [VLResT1, inner_sub_right, real_inner_smul_right, hUC]; ring
  have e4 : ⟪x 4 - x 6, VLResT1 N⟫ = N.s * pF N * ⟪x 3 - x 6, x 4 - x 6⟫ := by
    have hc := real_inner_comm (x 3 - x 6) (x 4 - x 6)
    unfold VLResT1
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hBC, hc]; ring
  have eC : ⟪x 5 - x 6, VLResT1 N⟫ = -((kK N + N.s * pF N) * ⟪x 5 - x 6, x 5 - x 6⟫) := by
    simp only [VLResT1, inner_sub_right, real_inner_smul_right, hU']; ring
  have hr : (N.s + N.t - 1) • (x 1 - x 6) = N.s • (x 4 - x 6) + N.t • (x 5 - x 6) := by nf29_vec N
  have e1 := inner_comb_add (VLResT1 N) _ _ _ _ _ _ hr
  rw [real_inner_comm (x 1 - x 6) (VLResT1 N), real_inner_comm (x 4 - x 6) (VLResT1 N),
    real_inner_comm (x 5 - x 6) (VLResT1 N), eC, e4, ht] at e1
  refine ⟨e3, e4, ?_⟩
  linarith

theorem VL_order (N : NF29 x) (ht : N.t = 1) (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0)
    (hBC : ⟪x 4 - x 6, x 5 - x 6⟫ = 0) (hw : ⟪x 3 - x 6, x 4 - x 6⟫ < 0) (hS : ShapeT1 N.a0 N.b0 N.h0 N.a2 N.b2 N.h2 N.s) :
    ⟪x 1 - x 6, VLResT1 N⟫ < ⟪x 4 - x 6, VLResT1 N⟫ ∧ ⟪x 4 - x 6, VLResT1 N⟫ < 0 ∧ 0 < ⟪x 3 - x 6, VLResT1 N⟫ := by
  obtain ⟨e3, e4, e1⟩ := VL_depths N ht hUC hBC
  have hF : 0 < pF N := alg_F _ _ _ _ _ _ _ hS
  have hK : 0 < kK N := alg_K _ _ _ _ _ _ _ hS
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
  nlinarith [mul_nonneg hs.le (sub_nonneg.2 hc), mul_pos (add_pos hK hsF) g5]

/-! ### The line view `N023 x N356` : facings -/

theorem VL_signs (N : NF29 x) (ht : N.t = 1) (S : ShapeT1 N.a0 N.b0 N.h0 N.a2 N.b2 N.h2 N.s)
    (hpq : N.b2 + N.h2 ≤ N.b0 + N.h0) :
    ⟪(s0x_fac29 N.facets).N 0, VLResT1 N⟫ ≤ 0 ∧ ⟪(s0x_fac29 N.facets).N 1, VLResT1 N⟫ < 0 ∧
    ⟪(s0x_fac29 N.facets).N 3, VLResT1 N⟫ < 0 ∧ ⟪(s0x_fac29 N.facets).N 5, VLResT1 N⟫ < 0 ∧
    0 < ⟪(s0x_fac29 N.facets).N 6, VLResT1 N⟫ ∧ 0 < ⟪(s0x_fac29 N.facets).N 7, VLResT1 N⟫ := by
  have hD := stageG_D2pos N
  have hs : 0 < N.s := N.hs
  have hF : 0 < pF N := alg_F _ _ _ _ _ _ _ S
  have hK : 0 < kK N := alg_K _ _ _ _ _ _ _ S
  have hq := alg_q _ _ _ _ _ _ _ S
  have hp := alg_p _ _ _ _ _ _ _ S
  have hE1 := alg_E1 _ _ _ _ _ _ _ S hpq
  have h6 : 0 < N.a0 * N.b2 - N.a2 * N.b0 + pF N := by unfold pF; linarith [S.hDG4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [VL_f0 N ht]
    have e : N.s * (-(N.a0 * N.b2 - N.a2 * N.b0)) * ((N.b0 + N.h0) - (N.b2 + N.h2)) ≤ 0 := by
      nlinarith [mul_nonneg (mul_pos hs S.hDD).le (sub_nonneg.2 hpq)]
    nlinarith [mul_nonneg hD.le (neg_nonneg.2 e)]
  · rw [VL_f1 N]; exact mul_neg_of_pos_of_neg hD (mul_neg_of_pos_of_neg hs hE1)
  · rw [VL_f3 N ht]
    exact mul_neg_of_pos_of_neg hD (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hs (by linarith)) hK)
  · rw [VL_f5 N]; exact mul_neg_of_pos_of_neg hD (neg_neg_of_pos (mul_pos hs hF))
  · rw [VL_f6 N ht]; exact mul_pos hD (mul_pos (mul_pos hs (sub_pos.2 hq)) h6)
  · rw [VL_f7 N ht]; exact mul_pos hD (mul_pos hs (add_pos hK (mul_pos hs hF)))

theorem VL_f4_pos (N : NF29 x) (ht : N.t = 1) (S : ShapeT1 N.a0 N.b0 N.h0 N.a2 N.b2 N.h2 N.s)
    (hq : 0 < N.b2 + N.h2) : 0 < ⟪(s0x_fac29 N.facets).N 4, VLResT1 N⟫ := by
  rw [VL_f4 N ht]
  exact mul_pos (stageG_D2pos N) (mul_pos (mul_pos N.hs hq) (alg_F _ _ _ _ _ _ _ S))

theorem VL_f4_neg (N : NF29 x) (ht : N.t = 1) (S : ShapeT1 N.a0 N.b0 N.h0 N.a2 N.b2 N.h2 N.s)
    (hq : N.b2 + N.h2 < 0) : ⟪(s0x_fac29 N.facets).N 4, VLResT1 N⟫ < 0 := by
  rw [VL_f4 N ht]
  exact mul_neg_of_pos_of_neg (stageG_D2pos N) (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg N.hs hq) (alg_F _ _ _ _ _ _ _ S))

theorem VL_f4_zero (N : NF29 x) (ht : N.t = 1) (hq : N.b2 + N.h2 = 0) :
    ⟪(s0x_fac29 N.facets).N 4, VLResT1 N⟫ = 0 := by
  rw [VL_f4 N ht, hq]; ring

def patLResT1 (b : Bool) : Fin 9 → Bool := ![false, false, false, false, b, false, true, true, false]

theorem VL_cross_ne (N : NF29 x) :
    cross ((s0x_fac29 N.facets).N 2) ((s0x_fac29 N.facets).N 8) ≠ 0 := by
  refine cross_ne_zero_of _ _ (x 0 - x 3) (facetN_ne N 2 0 1 (by decide) (by decide)) ?_ ?_
  · rw [(s0x_fac29 N.facets).inner_sub, (s0x_fac29 N.facets).zero 2 0 (by decide),
      (s0x_fac29 N.facets).zero 2 3 (by decide), sub_self]
  · rw [(s0x_fac29 N.facets).inner_sub, (s0x_fac29 N.facets).zero 8 3 (by decide)]
    have := (s0x_fac29 N.facets).neg 8 0 (by decide)
    intro h; linarith

theorem VL_ne (N : NF29 x) (h3 : 0 < ⟪x 3 - x 6, VLResT1 N⟫) : VLResT1 N ≠ 0 := by
  intro h0; rw [h0, inner_zero_right] at h3; exact lt_irrefl _ h3

theorem VL_robA (N : NF29 x) (ht : N.t = 1) (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0)
    (hBC : ⟪x 4 - x 6, x 5 - x 6⟫ = 0) (hw : ⟪x 3 - x 6, x 4 - x 6⟫ < 0)
    (S : ShapeT1 N.a0 N.b0 N.h0 N.a2 N.b2 N.h2 N.s) :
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

theorem VL_robB (N : NF29 x) (ht : N.t = 1) (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0)
    (hBC : ⟪x 4 - x 6, x 5 - x 6⟫ = 0) (hw : ⟪x 3 - x 6, x 4 - x 6⟫ < 0)
    (S : ShapeT1 N.a0 N.b0 N.h0 N.a2 N.b2 N.h2 N.s) :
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

/-- Facet `t` is up at the view `VLResT1` tilted by `w` (lexicographically positive). -/
def UpAt (N : NF29 x) (w : ℝ³) (t : Fin 9) : Prop :=
  0 < ⟪(s0x_fac29 N.facets).N t, VLResT1 N⟫ ∨
    (⟪(s0x_fac29 N.facets).N t, VLResT1 N⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N t, w⟫)

def DnAt (N : NF29 x) (w : ℝ³) (t : Fin 9) : Prop :=
  ⟪(s0x_fac29 N.facets).N t, VLResT1 N⟫ < 0 ∨
    (⟪(s0x_fac29 N.facets).N t, VLResT1 N⟫ = 0 ∧ ⟪(s0x_fac29 N.facets).N t, w⟫ < 0)

theorem lexUResT1 {N : NF29 x} {w : ℝ³} {t : Fin 9} (h : UpAt N w t) :
    LexPos3 ⟪(s0x_fac29 N.facets).N t, VLResT1 N⟫ ⟪(s0x_fac29 N.facets).N t, w⟫
      ⟪(s0x_fac29 N.facets).N t, (0 : ℝ³)⟫ := by
  rcases h with h | ⟨h0, h1⟩
  · exact Or.inl h
  · exact Or.inr ⟨h0, Or.inl h1⟩

theorem lexDResT1 {N : NF29 x} {w : ℝ³} {t : Fin 9} (h : DnAt N w t) :
    LexPos3 (-⟪(s0x_fac29 N.facets).N t, VLResT1 N⟫) (-⟪(s0x_fac29 N.facets).N t, w⟫)
      (-⟪(s0x_fac29 N.facets).N t, (0 : ℝ³)⟫) := by
  rcases h with h | ⟨h0, h1⟩
  · exact Or.inl (neg_pos.2 h)
  · exact Or.inr ⟨by rw [h0, neg_zero], Or.inl (neg_pos.2 h1)⟩

theorem lexAny_rimRes (N : NF29 x) {k : ℕ} [NeZero k] (hk : 4 ≤ k) (c : ZMod k → Fin 7)
    (hc : Function.Injective c) (U Dn : Finset (Fin 9)) (hcyc : S0xCycUD s0x_S29 c U Dn) (w : ℝ³)
    (hU : ∀ t ∈ U, UpAt N w t) (hD : ∀ t ∈ Dn, DnAt N w t)
    (hRob : RobUni (fun i : ZMod k => ⟪x (c i), VLResT1 N⟫)) : LexAny29 (s0x_fac29 N.facets) :=
  GenQuad.lexAny_of_clauses (s0x_fac29 N.facets) hk hc hcyc (VLResT1 N) w 0
    (fun t ht => lexUResT1 (hU t ht)) (fun t ht => lexDResT1 (hD t ht))
    (fun B b c d hb hbc hcd hd => lexClause_of_notM (hRob B b c d hb hbc hcd hd))

abbrev cycAResT1 : ZMod 5 → Fin 7 := ![1, 2, 3, 6, 4]
abbrev cycBResT1 : ZMod 4 → Fin 7 := ![2, 3, 6, 4]

theorem cycAResT1_inj : Function.Injective cycAResT1 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

theorem cycBResT1_inj : Function.Injective cycBResT1 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

theorem cycA_ud : S0xCycUD s0x_S29 cycAResT1 ({4, 6, 7} : Finset (Fin 9))
    ({0, 1, 2, 3, 5, 8} : Finset (Fin 9)) := by
  unfold S0xCycUD; intro i; fin_cases i <;> decide
theorem cycB_ud : S0xCycUD s0x_S29 cycBResT1 ({6, 7} : Finset (Fin 9))
    ({0, 1, 2, 3, 4, 5, 8} : Finset (Fin 9)) := by
  unfold S0xCycUD; intro i; fin_cases i <;> decide

/-- Facing data of the facets `0, 1, 3, 5, 6, 7` at the tilted view. -/
theorem VL_tiltFacets (N : NF29 x) (ht : N.t = 1) (S : ShapeT1 N.a0 N.b0 N.h0 N.a2 N.b2 N.h2 N.s)
    (hpq : N.b2 + N.h2 ≤ N.b0 + N.h0) (w : ℝ³) (hF0 : DnAt N w 0) :
    DnAt N w 0 ∧ DnAt N w 1 ∧ DnAt N w 3 ∧ DnAt N w 5 ∧ UpAt N w 6 ∧ UpAt N w 7 := by
  obtain ⟨-, s1, s3, s5, s6, s7⟩ := VL_signs N ht S hpq
  exact ⟨hF0, Or.inl s1, Or.inl s3, Or.inl s5, Or.inl s6, Or.inl s7⟩

theorem lexLeafA (N : NF29 x) (ht : N.t = 1) (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0)
    (hBC : ⟪x 4 - x 6, x 5 - x 6⟫ = 0) (hw : ⟪x 3 - x 6, x 4 - x 6⟫ < 0)
    (S : ShapeT1 N.a0 N.b0 N.h0 N.a2 N.b2 N.h2 N.s) (hpq : N.b2 + N.h2 ≤ N.b0 + N.h0) (w : ℝ³)
    (hF0 : DnAt N w 0) (h4 : UpAt N w 4) (d2 : DnAt N w 2) (d8 : DnAt N w 8) :
    LexAny29 (s0x_fac29 N.facets) := by
  obtain ⟨d0, d1, d3, d5, u6, u7⟩ := VL_tiltFacets N ht S hpq w hF0
  refine lexAny_rimRes N (k := 5) (by norm_num) _ cycAResT1_inj {4, 6, 7} {0, 1, 2, 3, 5, 8}
    cycA_ud w ?_ ?_ (VL_robA N ht hUC hBC hw S)
  · intro t h; simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> assumption
  · intro t h; simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem lexLeafB (N : NF29 x) (ht : N.t = 1) (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0)
    (hBC : ⟪x 4 - x 6, x 5 - x 6⟫ = 0) (hw : ⟪x 3 - x 6, x 4 - x 6⟫ < 0)
    (S : ShapeT1 N.a0 N.b0 N.h0 N.a2 N.b2 N.h2 N.s) (hpq : N.b2 + N.h2 ≤ N.b0 + N.h0) (w : ℝ³)
    (hF0 : DnAt N w 0) (h4 : DnAt N w 4) (d2 : DnAt N w 2) (d8 : DnAt N w 8) :
    LexAny29 (s0x_fac29 N.facets) := by
  obtain ⟨d0, d1, d3, d5, u6, u7⟩ := VL_tiltFacets N ht S hpq w hF0
  refine lexAny_rimRes N (k := 4) (by norm_num) _ cycBResT1_inj {6, 7} {0, 1, 2, 3, 4, 5, 8}
    cycB_ud w ?_ ?_ (VL_robB N ht hUC hBC hw S)
  · intro t h; simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl <;> assumption
  · intro t h; simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-! ### Choice of the tilt -/

theorem lagrange_cross (A B : ℝ³) : ⟪cross A B, cross A B⟫ = ⟪A, A⟫ * ⟪B, B⟫ - ⟪A, B⟫ ^ 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp only [cross]
  simp
  ring

theorem solve2 (A B : ℝ³) (hc : cross A B ≠ 0) (X Y : ℝ) :
    ∃ α β : ℝ, ⟪A, α • A + β • B⟫ = X ∧ ⟪B, α • A + β • B⟫ = Y := by
  have hΔ : ⟪A, A⟫ * ⟪B, B⟫ - ⟪A, B⟫ ^ 2 ≠ 0 := by
    rw [← lagrange_cross]; exact (real_inner_self_pos.2 hc).ne'
  have hba : ⟪B, A⟫ = ⟪A, B⟫ := real_inner_comm _ _
  refine ⟨(X * ⟪B, B⟫ - Y * ⟪A, B⟫) / (⟪A, A⟫ * ⟪B, B⟫ - ⟪A, B⟫ ^ 2),
    (Y * ⟪A, A⟫ - X * ⟪A, B⟫) / (⟪A, A⟫ * ⟪B, B⟫ - ⟪A, B⟫ ^ 2), ?_, ?_⟩
  · simp only [inner_add_right, real_inner_smul_right]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ]; ring
  · simp only [inner_add_right, real_inner_smul_right, hba]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ]; ring

theorem span2 (A B N : ℝ³) (hc : cross A B ≠ 0) (hN : ⟪N, cross A B⟫ = 0) :
    ∃ α β : ℝ, N = α • A + β • B := by
  obtain ⟨α, β, h1, h2⟩ := solve2 A B hc ⟪A, N⟫ ⟪B, N⟫
  have hM1 : ⟪N - (α • A + β • B), A⟫ = 0 := by
    rw [inner_sub_left, real_inner_comm A N, real_inner_comm A (α • A + β • B), h1]; ring
  have hM2 : ⟪N - (α • A + β • B), B⟫ = 0 := by
    rw [inner_sub_left, real_inner_comm B N, real_inner_comm B (α • A + β • B), h2]; ring
  obtain ⟨σ, hσ⟩ := eq_smul_cross_of_perp hc hM1 hM2
  have hCA : ⟪A, cross A B⟫ = 0 := by rw [real_inner_comm]; exact inner_cross_left A B
  have hCB : ⟪B, cross A B⟫ = 0 := by rw [real_inner_comm]; exact inner_cross_right A B
  have hM3 : ⟪N - (α • A + β • B), cross A B⟫ = 0 := by
    rw [inner_sub_left, hN, inner_add_left, real_inner_smul_left, real_inner_smul_left, hCA, hCB]
    ring
  rw [hσ, real_inner_smul_left] at hM3
  have hσ0 : σ = 0 := by
    rcases mul_eq_zero.1 hM3 with h | h
    · exact h
    · exact absurd (inner_self_eq_zero.1 h) hc
  rw [hσ0, zero_smul] at hσ
  exact ⟨α, β, sub_eq_zero.1 hσ⟩

/-- A tilt `w` with `A.w < 0`, `B.w < 0`, `N0.w < 0` and `N4.w > 0` when `N0`, `N4` are perpendicular to
`V` (`V` is parallel to `A x B`) and their coefficients in `A`, `B` have the stated signs. -/
theorem exists_tiltResT1 (A B V N0 N4 : ℝ³) (hc : cross A B ≠ 0) (hVA : ⟪A, V⟫ = 0)
    (hVB : ⟪B, V⟫ = 0) (hV0 : V ≠ 0)
    (h0 : ⟪N0, V⟫ = 0 → ∀ a b : ℝ, N0 = a • A + b • B → 0 < a)
    (h4 : ⟪N4, V⟫ = 0 → ∀ a b : ℝ, N4 = a • A + b • B → a ≤ 0 ∧ b < 0) :
    ∃ w : ℝ³, ⟪A, w⟫ < 0 ∧ ⟪B, w⟫ < 0 ∧ (⟪N0, V⟫ = 0 → ⟪N0, w⟫ < 0) ∧
      (⟪N4, V⟫ = 0 → 0 < ⟪N4, w⟫) := by
  obtain ⟨σ, hσ⟩ := eq_smul_cross_of_perp hc (by rw [real_inner_comm]; exact hVA)
    (by rw [real_inner_comm]; exact hVB)
  have hσ0 : σ ≠ 0 := by
    rintro rfl; rw [zero_smul] at hσ; exact hV0 hσ
  have perp : ∀ N : ℝ³, ⟪N, V⟫ = 0 → ⟪N, cross A B⟫ = 0 := by
    intro N hN
    rw [hσ, real_inner_smul_right] at hN
    exact (mul_eq_zero.1 hN).resolve_left hσ0
  have hXY : ∃ X Y : ℝ, X < 0 ∧ Y < 0 ∧
      (⟪N0, V⟫ = 0 → ∃ a b : ℝ, N0 = a • A + b • B ∧ a * X + b * Y < 0) := by
    by_cases hp : ⟪N0, V⟫ = 0
    · obtain ⟨a, b, hab⟩ := span2 A B N0 hc (perp N0 hp)
      have ha := h0 hp a b hab
      have e : a * (-((|b| + 1) / a)) = -(|b| + 1) := by field_simp
      refine ⟨-((|b| + 1) / a), -1, by have := div_pos (by positivity : 0 < |b| + 1) ha; linarith,
        by norm_num, fun _ => ⟨a, b, hab, ?_⟩⟩
      rw [e]; linarith [neg_le_abs b]
    · exact ⟨-1, -1, by norm_num, by norm_num, fun h => absurd h hp⟩
  obtain ⟨X, Y, hX, hY, hN⟩ := hXY
  obtain ⟨α, β, hA, hB⟩ := solve2 A B hc X Y
  refine ⟨α • A + β • B, by rw [hA]; exact hX, by rw [hB]; exact hY, ?_, ?_⟩
  · intro hp
    obtain ⟨a, b, hab, hlt⟩ := hN hp
    have := congrArg (fun v => ⟪v, α • A + β • B⟫) hab
    simp only [inner_add_left, real_inner_smul_left, hA, hB] at this
    linarith
  · intro hp
    obtain ⟨a', b', hab'⟩ := span2 A B N4 hc (perp N4 hp)
    obtain ⟨ha', hb'⟩ := h4 hp a' b' hab'
    have := congrArg (fun v => ⟪v, α • A + β • B⟫) hab'
    simp only [inner_add_left, real_inner_smul_left, hA, hB] at this
    nlinarith [mul_nonneg (neg_nonneg.2 ha') (neg_nonneg.2 hX.le),
      mul_pos (neg_pos.2 hb') (neg_pos.2 hY)]

/-! ### Leaf C (segment view `x5 - x3`, rim 01463) -/

def patCResT1 : Fin 9 → Bool := ![false, true, false, true, false, true, false, false, true]

theorem goodC : (h29g_seg 3 5 patCResT1).Good s0x_S29 := by decide

theorem seg_f0 (N : NF29 x) : (s0x_fac29 N.facets).f 0 (x 5) - (s0x_fac29 N.facets).f 0 (x 3) =
    N.D ^ 2 * (N.a0 * (N.b2 + N.h2) - N.a2 * (N.b0 + N.h0)) := by
  simp only [fdiffB, slk_012]; ev_simp3; ring

theorem seg_f4 (N : NF29 x) : (s0x_fac29 N.facets).f 4 (x 5) - (s0x_fac29 N.facets).f 4 (x 3) =
    -(N.D ^ 2 * (N.b2 + N.h2)) := by
  simp only [fdiffB, slk_124]; ev_simp3; ring

theorem segC_facings (N : NF29 x) (S : ShapeT1 N.a0 N.b0 N.h0 N.a2 N.b2 N.h2 N.s)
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
      rw [seg_f0]; exact mul_neg_of_pos_of_neg hD (alg_C0 _ _ _ _ _ _ _ S hpq)⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => by
      rw [seg_f4]; exact neg_neg_of_pos (mul_pos hD hq)⟩

theorem W_order (N : NF29 x) (ht : N.t = 1) (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0)
    (hBC : ⟪x 4 - x 6, x 5 - x 6⟫ = 0) (hw : ⟪x 3 - x 6, x 4 - x 6⟫ < 0) :
    ⟪x 3 - x 6, x 5 - x 3⟫ < 0 ∧ 0 < ⟪x 4 - x 6, x 5 - x 3⟫ ∧
      ⟪x 4 - x 6, x 5 - x 3⟫ < ⟪x 1 - x 6, x 5 - x 3⟫ := by
  have hW : x 5 - x 3 = (x 5 - x 6) - (x 3 - x 6) := by abel
  have hs : 0 < N.s := N.hs
  have g3 : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have g5 : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hU' : ⟪x 5 - x 6, x 3 - x 6⟫ = 0 := by rw [real_inner_comm]; exact hUC
  have hc := real_inner_comm (x 3 - x 6) (x 4 - x 6)
  have z3 : ⟪x 3 - x 6, x 5 - x 3⟫ = -⟪x 3 - x 6, x 3 - x 6⟫ := by
    rw [hW, inner_sub_right, hUC]; ring
  have z4 : ⟪x 4 - x 6, x 5 - x 3⟫ = -⟪x 3 - x 6, x 4 - x 6⟫ := by
    rw [hW, inner_sub_right, hBC]; linarith [hc]
  have zC : ⟪x 5 - x 6, x 5 - x 3⟫ = ⟪x 5 - x 6, x 5 - x 6⟫ := by
    rw [hW, inner_sub_right, hU']; ring
  have hr : (N.s + N.t - 1) • (x 1 - x 6) = N.s • (x 4 - x 6) + N.t • (x 5 - x 6) := by nf29_vec N
  have e1 := inner_comb_add (x 5 - x 3) _ _ _ _ _ _ hr
  rw [real_inner_comm (x 1 - x 6) (x 5 - x 3), real_inner_comm (x 4 - x 6) (x 5 - x 3),
    real_inner_comm (x 5 - x 6) (x 5 - x 3), zC, ht] at e1
  refine ⟨by rw [z3]; linarith, by rw [z4]; linarith, ?_⟩
  by_contra hcn
  push Not at hcn
  nlinarith [mul_nonneg hs.le (sub_nonneg.2 hcn)]

theorem segC_rob (N : NF29 x) (ht : N.t = 1) (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0)
    (hBC : ⟪x 4 - x 6, x 5 - x 6⟫ = 0) (hw : ⟪x 3 - x 6, x 4 - x 6⟫ < 0) :
    RobUni (fun i : ZMod 5 => ⟪x ((![0, 1, 4, 6, 3] : ZMod 5 → Fin 7) i), x 5 - x 3⟫) := by
  obtain ⟨o1, o2, o3⟩ := W_order N ht hUC hBC hw
  have hR : RobUni (fun i : ZMod 5 =>
      ⟪x ((![0, 1, 4, 6, 3] : ZMod 5 → Fin 7) i) - x 6, x 5 - x 3⟫) := by
    refine robUni5_chain _ 1 (Or.inr ⟨?_, ?_, ?_⟩)
    · show ⟪x 3 - x 6, x 5 - x 3⟫ < ⟪x 6 - x 6, x 5 - x 3⟫
      rw [sub_self, inner_zero_left]; exact o1
    · show ⟪x 6 - x 6, x 5 - x 3⟫ < ⟪x 4 - x 6, x 5 - x 3⟫
      rw [sub_self, inner_zero_left]; exact o2
    · show ⟪x 4 - x 6, x 5 - x 3⟫ < ⟪x 1 - x 6, x 5 - x 3⟫
      exact o3
  exact CornerSnap.robUni_of_sub_eq (fun i j => by simp only [inner_sub_left]; ring) hR

theorem leafCResT1 (N : NF29 x) (ht : N.t = 1) (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0)
    (hBC : ⟪x 4 - x 6, x 5 - x 6⟫ = 0) (hw : ⟪x 3 - x 6, x 4 - x 6⟫ < 0)
    (S : ShapeT1 N.a0 N.b0 N.h0 N.a2 N.b2 N.h2 N.s) (hpq : N.b0 + N.h0 < N.b2 + N.h2) :
    H29GSegLeaf N.facets 3 5 patCResT1 := by
  refine ⟨goodC, segC_facings N S hpq, ?_⟩
  exact h29g_robUni_tr patCResT1 (k := 5) (by decide) ![0, 1, 4, 6, 3]
    (by intro i; fin_cases i <;> decide) (x 5 - x 3) (segC_rob N ht hUC hBC hw)


/-! ### Coefficients of the edge-on facet normals -/

theorem inner_x_slk (N : NF29 x) (t : Fin 9) (i j : Fin 7) :
    ⟪(s0x_fac29 N.facets).N t, x i - x j⟫ = -(N.D ^ 2) * (slk N t i - slk N t j) := by
  rw [(s0x_fac29 N.facets).inner_sub, stageG_fval, stageG_fval]; ring

theorem e0_56 (N : NF29 x) (ht : N.t = 1) : ⟪(s0x_fac29 N.facets).N 0, x 5 - x 6⟫ =
    N.D ^ 2 * (N.s * (N.h2 * N.b0 - N.h0 * N.b2)) := by
  rw [inner_x_slk]; simp only [slk_012]; ev_simp3; simp only [ht]; ring

theorem e2_56 (N : NF29 x) (ht : N.t = 1) :
    ⟪(s0x_fac29 N.facets).N 2, x 5 - x 6⟫ = N.D ^ 2 * (N.s * pF N) := by
  rw [inner_x_slk]; simp only [slk_023]; ev_simp3; simp only [ht, pF]; ring

theorem e4_56 (N : NF29 x) (ht : N.t = 1) : ⟪(s0x_fac29 N.facets).N 4, x 5 - x 6⟫ = 0 := by
  rw [inner_x_slk]; simp only [slk_124]; ev_simp3; simp only [ht]; ring

theorem e8_56 (N : NF29 x) : ⟪(s0x_fac29 N.facets).N 8, x 5 - x 6⟫ = 0 := by
  rw [inner_x_slk]; simp only [slk_356]; ev_simp3; ring

theorem e2_30 (N : NF29 x) : ⟪(s0x_fac29 N.facets).N 2, x 3 - x 0⟫ = 0 := by
  rw [inner_x_slk]; simp only [slk_023]; ev_simp3; ring

theorem e8_30 (N : NF29 x) (ht : N.t = 1) : ⟪(s0x_fac29 N.facets).N 8, x 3 - x 0⟫ =
    N.D ^ 2 * ((1 - (N.b0 + N.h0)) * N.s) := by
  rw [inner_x_slk]; simp only [slk_356]; ev_simp3; simp only [ht]; ring

theorem e4_30 (N : NF29 x) : ⟪(s0x_fac29 N.facets).N 4, x 3 - x 0⟫ =
    N.D ^ 2 * (N.b2 + N.b0 * N.h2 - N.b2 * N.h0) := by
  rw [inner_x_slk]; simp only [slk_124]; ev_simp3; ring

theorem N0_coef (N : NF29 x) (ht : N.t = 1) (S : ShapeT1 N.a0 N.b0 N.h0 N.a2 N.b2 N.h2 N.s)
    (a b : ℝ) (h : (s0x_fac29 N.facets).N 0 = a • (s0x_fac29 N.facets).N 2 +
      b • (s0x_fac29 N.facets).N 8) : 0 < a := by
  have h1 := congrArg (fun v => ⟪v, x 5 - x 6⟫) h
  simp only [inner_add_left, real_inner_smul_left, e0_56 N ht, e2_56 N ht, e8_56 N, mul_zero,
    add_zero] at h1
  have hD := stageG_D2pos N
  have hF := alg_F _ _ _ _ _ _ _ S
  have hF4 := N.hF4
  have hs := N.hs
  have hF' : 0 < pF N := hF
  by_contra hneg
  push Not at hneg
  nlinarith [mul_pos hD (mul_pos hs hF4), mul_nonneg (mul_pos hD (mul_pos hs hF')).le (neg_nonneg.2 hneg)]

theorem N4_coef (N : NF29 x) (ht : N.t = 1) (S : ShapeT1 N.a0 N.b0 N.h0 N.a2 N.b2 N.h2 N.s)
    (hq : N.b2 + N.h2 = 0) (a b : ℝ) (h : (s0x_fac29 N.facets).N 4 = a • (s0x_fac29 N.facets).N 2 +
      b • (s0x_fac29 N.facets).N 8) : a ≤ 0 ∧ b < 0 := by
  have hD := stageG_D2pos N
  have hF : 0 < pF N := alg_F _ _ _ _ _ _ _ S
  have hs := N.hs
  have hp := alg_p _ _ _ _ _ _ _ S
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
  nlinarith [mul_nonneg hneg hs.le, S.hb2]

/-! ### The final theorem -/

/-- **The stratum `ResidueT1` is empty**, with no tie hypotheses: for `p < q` the segment leaf, for `p >= q`
the lexicographic tilt at the line view. -/
theorem residueT1_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (hOB : OB6 x) (hZ : ¬ Z29 x) (hC : CellT1Slab N) (hR : ResidueT1 N) : False := by
  obtain ⟨ht, -, -, -, hUC, hBC⟩ := hR
  have S := shapeT1_of N ha2 hb0 hC ht
  have hw : ⟪x 3 - x 6, x 4 - x 6⟫ < 0 := by
    rcases lt_or_eq_of_le hOB.1 with h | h
    · exact h
    · exact absurd ⟨h, hUC, hBC⟩ hZ
  rcases lt_or_ge (N.b0 + N.h0) (N.b2 + N.h2) with hp | hpq
  · exact hN.2 (h29g_seg_isRupert N.facets (leafCResT1 N ht hUC hBC hw S hp))
  · obtain ⟨w, hw2, hw8, hw0, hw4⟩ := exists_tiltResT1 ((s0x_fac29 N.facets).N 2)
      ((s0x_fac29 N.facets).N 8) (VLResT1 N) ((s0x_fac29 N.facets).N 0)
      ((s0x_fac29 N.facets).N 4) (VL_cross_ne N) (VL_f2 N ht) (VL_f8 N)
      (VL_ne N (VL_order N ht hUC hBC hw S).2.2)
      (fun _ a b h => N0_coef N ht S a b h)
      (fun h4 a b h => by
        have hq : N.b2 + N.h2 = 0 := by
          rw [VL_f4 N ht] at h4
          have hD := stageG_D2pos N
          have hF : 0 < pF N := alg_F _ _ _ _ _ _ _ S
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
    exact hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj hL)

/-- **The cell `CellT1Slab` is empty** on the domain of Stage G (class `K1a`, `OB6`, off `Z29`). -/
theorem not_cellT1Slab_all (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0)
    (hb0 : 0 < N.b0) (hOB : OB6 x) (hZ : ¬ Z29 x) : ¬ CellT1Slab N :=
  fun hC => residueT1_false N hN ha2 hb0 hOB hZ hC (residueT1_of_cellT1Slab N hN hb0 hOB hC)

/-! ### Non-vacuity (the 11 fields of `ShapeT1` only; the full 24 conditions are checked in the report) -/

theorem sat_shapeT1_q0 : ∃ a0 b0 h0 a2 b2 h2 s : ℝ, ShapeT1 a0 b0 h0 a2 b2 h2 s ∧ b2 + h2 = 0 :=
  ⟨-37641/65536, 7415/16384, 16907/65536, -23971/32768, -18443/32768, 18443/32768, 126729/65536, by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num⟩

theorem sat_shapeT1_pq : ∃ a0 b0 h0 a2 b2 h2 s : ℝ, ShapeT1 a0 b0 h0 a2 b2 h2 s ∧ b0 + h0 = b2 + h2 :=
  ⟨-57853/65536, 5523/65536, 5340/65536, -8418/65536, -30018/65536, 40881/65536, 124686/65536, by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num⟩

theorem sat_shapeT1_gen : ∃ a0 b0 h0 a2 b2 h2 s : ℝ, ShapeT1 a0 b0 h0 a2 b2 h2 s ∧
    0 < b2 + h2 ∧ b2 + h2 < b0 + h0 :=
  ⟨-37641/65536, 7415/16384, 16907/65536, -23971/32768, -18443/32768, 22387/32768, 126729/65536, by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> norm_num⟩

end Minimality.H29
