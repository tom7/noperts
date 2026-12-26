module

public import Minimality.Type29.StageGOneLeaf
public import Minimality.GenQuad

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

/-! ### The rim 1435 -/

def cycSlab : ZMod 4 → Fin 7 := ![1, 4, 3, 5]

theorem cycSlab_inj : Function.Injective cycSlab := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

theorem cycSlab_ud : S0xCycUD s0x_S29 cycSlab ({5, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 3, 4, 6} : Finset (Fin 9)) := by
  unfold S0xCycUD
  intro i
  fin_cases i <;> decide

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

private theorem inner_VL (N : NF29 x) (t : Fin 9) :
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

/-! ### The line view `N023 x N356` : facings -/

theorem VL_f4_zero (N : NF29 x) (ht : N.t = 1) (hq : N.b2 + N.h2 = 0) :
    ⟪(s0x_fac29 N.facets).N 4, VLResT1 N⟫ = 0 := by
  rw [VL_f4 N ht, hq]; ring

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

/-! ### Lexicographic tilt leaves A, B (line view, rims 12364 and 2364) -/

/-- Facet `t` is up at the view `VLResT1` tilted by `w` (lexicographically positive). -/
def UpAt (N : NF29 x) (w : ℝ³) (t : Fin 9) : Prop :=
  0 < ⟪(s0x_fac29 N.facets).N t, VLResT1 N⟫ ∨
    (⟪(s0x_fac29 N.facets).N t, VLResT1 N⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N t, w⟫)

def DnAt (N : NF29 x) (w : ℝ³) (t : Fin 9) : Prop :=
  ⟪(s0x_fac29 N.facets).N t, VLResT1 N⟫ < 0 ∨
    (⟪(s0x_fac29 N.facets).N t, VLResT1 N⟫ = 0 ∧ ⟪(s0x_fac29 N.facets).N t, w⟫ < 0)

private theorem lexUResT1 {N : NF29 x} {w : ℝ³} {t : Fin 9} (h : UpAt N w t) :
    LexPos3 ⟪(s0x_fac29 N.facets).N t, VLResT1 N⟫ ⟪(s0x_fac29 N.facets).N t, w⟫
      ⟪(s0x_fac29 N.facets).N t, (0 : ℝ³)⟫ := by
  rcases h with h | ⟨h0, h1⟩
  · exact Or.inl h
  · exact Or.inr ⟨h0, Or.inl h1⟩

private theorem lexDResT1 {N : NF29 x} {w : ℝ³} {t : Fin 9} (h : DnAt N w t) :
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

/-! ### Choice of the tilt -/

theorem lagrange_cross (A B : ℝ³) : ⟪cross A B, cross A B⟫ = ⟪A, A⟫ * ⟪B, B⟫ - ⟪A, B⟫ ^ 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp only [cross]
  simp
  ring

private theorem solve2 (A B : ℝ³) (hc : cross A B ≠ 0) (X Y : ℝ) :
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

private theorem span2 (A B N : ℝ³) (hc : cross A B ≠ 0) (hN : ⟪N, cross A B⟫ = 0) :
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

private theorem W_order (N : NF29 x) (ht : N.t = 1) (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0)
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

/-! ### Coefficients of the edge-on facet normals -/

private theorem inner_x_slk (N : NF29 x) (t : Fin 9) (i j : Fin 7) :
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

end Minimality.H29
