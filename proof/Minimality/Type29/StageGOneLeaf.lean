module

public import Minimality.Type29.StageGCells

/-!
# Type 29: the cell III

The line view `V = M2 B + D2 C`, parallel to the facets 1456 and 234, has the rim 1435. On `CellIII` it is a view with an inward motion.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-! ### Pure real algebra -/

/-- Sign lemma H1 (pure). `d1,d3,d4,d5` depths, `g = 1-a2-h2`, `e = -b2`. -/
theorem h1_robUni (g e s t d1 d3 d4 d5 : ℝ) (hg : 0 < g) (he : 0 < e) (hst : 1 < s + t)
    (hM : 0 < (1 - t) * g + s * e) (hD : 0 < t * g + e * (1 - s))
    (hd1 : (s + t - 1) * d1 = s * d4 + t * d5) (hd3 : d3 ≤ 0)
    (hp : 0 < ((1 - t) * g + s * e) * d4 + (t * g + e * (1 - s)) * d5) :
    RobUni (tmZ4 d1 d4 d3 d5) := by
  rw [robUni4_iff]
  have hS : 0 < s + t - 1 := by linarith
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    nlinarith [mul_nonneg hM.le (sub_nonneg.2 h2), mul_nonneg hD.le (sub_nonneg.2 h4)]
  · rintro ⟨h1, h2, h3, h4⟩
    rcases le_total d5 d4 with h | h
    · have hq : s * d4 + (1 - s) * d5 ≤ 0 := by
        have : (s + t - 1) * d1 ≤ (s + t - 1) * d5 := mul_le_mul_of_nonneg_left h4 hS.le
        nlinarith
      have hgS : 0 ≤ g * (s + t - 1) := (mul_pos hg hS).le
      nlinarith [mul_nonneg (add_pos hM hD).le (neg_nonneg.2 hq), mul_nonneg hgS (sub_nonneg.2 h)]
    · have hq : (1 - t) * d4 + t * d5 ≤ 0 := by
        have : (s + t - 1) * d1 ≤ (s + t - 1) * d4 := mul_le_mul_of_nonneg_left h3 hS.le
        nlinarith
      have heS : 0 ≤ e * (s + t - 1) := (mul_pos he hS).le
      nlinarith [mul_nonneg (add_pos hM hD).le (neg_nonneg.2 hq), mul_nonneg heS (sub_nonneg.2 h)]

/-! ### Shape quantities -/

namespace StageGL5

/-- `g = 1 - a2 - h2` (`1+c-k`). -/
def gH (N : NF29 x) : ℝ := 1 - N.a2 - N.h2
/-- `M2 = (1-t) g + s e`, `e = -b2`. -/
def M2A (N : NF29 x) : ℝ := (1 - N.t) * gH N + N.s * (-N.b2)
/-- `D2 = t g + e (1-s)`. -/
def D2A (N : NF29 x) : ℝ := N.t * gH N + (-N.b2) * (1 - N.s)

/-- The CellIII view `V = M2 B + D2 C`, `B = x4 - x6`, `C = x5 - x6`. -/
noncomputable def VH (N : NF29 x) : ℝ³ := M2A N • (x 4 - x 6) + D2A N • (x 5 - x 6)

/-- facing of facet `t` at `VH`, up to `D²`. -/
noncomputable def faceH (N : NF29 x) (t : Fin 9) : ℝ :=
  -(M2A N * (slk N t 4 - slk N t 6) + D2A N * (slk N t 5 - slk N t 6))

end StageGL5

open StageG StageGL5

/-- **Cell III** (H1): `M2 > 0`, `g > 0`, `h2 < 1`, and the facing of facet 035 (`P6 < 0`). -/
def CellIII (N : NF29 x) : Prop :=
  0 < M2A N ∧ 0 < gH N ∧ N.h2 < 1 ∧ 0 < gH N * (1 - N.b0 - N.h0) - N.a0 * N.b2

/-- hypothetical rim-1435 facing pattern. -/
def patIII : Fin 9 → Bool := ![true, true, true, true, true, false, true, false, false]

private theorem goodIII56 : (h29g_lin 5 6 patIII).Good s0x_S29 := by decide
private theorem goodIII65 : (h29g_lin 6 5 patIII).Good s0x_S29 := by decide

/-! ### CellIII: closed forms of the facings at `VH` -/

local macro "ev_simp" : tactic =>
  `(tactic| (
    try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    try simp only [StageG.d, StageG.f, StageG.S, StageG.M, StageG.P, StageG.Q, StageG.g4,
      StageG.g5, StageG.J4, StageG.J5, StageG.R, StageG.P0, StageG.D2, StageG.r, StageG.Bst,
      gH, M2A, D2A]))

private theorem faceH_0 (N : NF29 x) : faceH N 0 = S N * (N.h2 * M N + (1 - N.h2) * P N) := by
  unfold faceH; rw [slk_012, slk_012, slk_012]; ev_simp; ring
private theorem faceH_1 (N : NF29 x) : faceH N 1 = N.h0 * S N * gH N := by
  unfold faceH; rw [slk_015, slk_015, slk_015]; ev_simp; ring
private theorem faceH_2 (N : NF29 x) : faceH N 2 = S N * (1 - N.h2) * J4 N := by
  unfold faceH; rw [slk_023, slk_023, slk_023]; ev_simp; ring
private theorem faceH_3 (N : NF29 x) : faceH N 3 = S N * (gH N * (1 - N.b0 - N.h0) - N.a0 * N.b2) := by
  unfold faceH; rw [slk_035, slk_035, slk_035]; ev_simp; ring
private theorem faceH_4 (N : NF29 x) : faceH N 4 = -N.b2 * N.h2 * S N := by
  unfold faceH; rw [slk_124, slk_124, slk_124]; ev_simp; ring
private theorem faceH_5 (N : NF29 x) : faceH N 5 = 0 := by
  unfold faceH; rw [slk_1456, slk_1456, slk_1456]; ev_simp; ring
private theorem faceH_6 (N : NF29 x) : faceH N 6 = 0 := by
  unfold faceH; rw [slk_234, slk_234, slk_234]; ev_simp; ring
private theorem faceH_7 (N : NF29 x) : faceH N 7 = -(S N * D2A N) := by
  unfold faceH; rw [slk_346, slk_346, slk_346]; ev_simp; ring
private theorem faceH_8 (N : NF29 x) : faceH N 8 = -(S N * M2A N) := by
  unfold faceH; rw [slk_356, slk_356, slk_356]; ev_simp; ring

private theorem inner_VH (N : NF29 x) (t : Fin 9) :
    ⟪(s0x_fac29 N.facets).N t, VH N⟫ = N.D ^ 2 * faceH N t := by
  have h1 := (s0x_fac29 N.facets).inner_sub t 4 6
  have h2 := (s0x_fac29 N.facets).inner_sub t 5 6
  simp only [VH, inner_add_right, real_inner_smul_right, h1, h2, stageG_fval, faceH]
  ring

private theorem D2A_eq (N : NF29 x) : D2A N = N.b2 * N.s + (1 - N.h2 - N.a2) * N.t - N.b2 := by
  unfold D2A gH; ring

private theorem III_pos (N : NF29 x) :
    0 < S N ∧ 0 < D2A N := by
  refine ⟨by unfold S; linarith [N.hst], ?_⟩
  rw [D2A_eq]; exact N.d234

private theorem VH_facings (N : NF29 x) (hC : CellIII N) : ∀ t : Fin 9, t ≠ 5 → t ≠ 6 →
    (patIII t = true → 0 < ⟪(s0x_fac29 N.facets).N t, VH N⟫) ∧
    (patIII t = false → ⟪(s0x_fac29 N.facets).N t, VH N⟫ < 0) := by
  obtain ⟨hM2, hg, hh2, hK⟩ := hC
  obtain ⟨hS, hD2⟩ := III_pos N
  have hD := stageG_D2pos N
  have hMM := N.hDD
  have hP : 0 < P N := by unfold P; linarith [N.hF4]
  have hM : 0 < M N := by unfold M; linarith [N.hDD]
  have hJ4 : 0 < J4 N := by unfold J4 M g4; linarith [N.hDG4]
  intro t
  fin_cases t <;> intro h5 h6 <;> try simp only [Fin.isValue] at h5 h6 ⊢
  · rw [inner_VH, show faceH N ⟨0, by decide⟩ = _ from faceH_0 N]
    have h0p : 0 < N.h2 * M N + (1 - N.h2) * P N :=
      add_pos (mul_pos N.hh2 hM) (mul_pos (sub_pos.2 hh2) hP)
    exact ⟨fun _ => mul_pos hD (mul_pos hS h0p), fun h => absurd h (by decide)⟩
  · rw [inner_VH, show faceH N ⟨1, by decide⟩ = _ from faceH_1 N]
    exact ⟨fun _ => mul_pos hD (mul_pos (mul_pos N.hh0 hS) hg), fun h => absurd h (by decide)⟩
  · rw [inner_VH, show faceH N ⟨2, by decide⟩ = _ from faceH_2 N]
    exact ⟨fun _ => mul_pos hD (mul_pos (mul_pos hS (sub_pos.2 hh2)) hJ4),
      fun h => absurd h (by decide)⟩
  · rw [inner_VH, show faceH N ⟨3, by decide⟩ = _ from faceH_3 N]
    exact ⟨fun _ => mul_pos hD (mul_pos hS hK), fun h => absurd h (by decide)⟩
  · rw [inner_VH, show faceH N ⟨4, by decide⟩ = _ from faceH_4 N]
    exact ⟨fun _ => mul_pos hD (mul_pos (mul_pos (by linarith [N.hb2]) N.hh2) hS),
      fun h => absurd h (by decide)⟩
  · exact absurd rfl h5
  · exact absurd rfl h6
  · rw [inner_VH, show faceH N ⟨7, by decide⟩ = _ from faceH_7 N]
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hS hD2]⟩
  · rw [inner_VH, show faceH N ⟨8, by decide⟩ = _ from faceH_8 N]
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hS hM2]⟩

private theorem VH_ne (N : NF29 x) (hC : CellIII N) : VH N ≠ 0 := by
  obtain ⟨hM2, hg, hh2, hK⟩ := hC
  have hS : 0 < S N := by unfold S; linarith [N.hst]
  intro h0
  have := inner_VH N 1
  rw [h0, inner_zero_right, faceH_1] at this
  have := mul_pos (mul_pos N.hh0 hS) hg
  nlinarith [stageG_D2pos N]

/-- `cross N_5 N_6` is a nonzero multiple of `VH`. -/
private theorem cross56_eq (N : NF29 x) (hC : CellIII N) :
    ∃ κ : ℝ, κ ≠ 0 ∧ cross ((s0x_fac29 N.facets).N 5) ((s0x_fac29 N.facets).N 6) = κ • VH N := by
  set F := s0x_fac29 N.facets with hF
  obtain ⟨hS, hD2⟩ := III_pos N
  have hD := stageG_D2pos N
  have hV0 := VH_ne N hC
  have h5 : ⟪VH N, F.N 5⟫ = 0 := by rw [real_inner_comm, hF, inner_VH, faceH_5, mul_zero]
  have h6 : ⟪VH N, F.N 6⟫ = 0 := by rw [real_inner_comm, hF, inner_VH, faceH_6, mul_zero]
  have hw5 : ⟪F.N 5, x 4 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 5 4 (by decide), F.zero 5 6 (by decide), sub_self]
  have hw6 : ⟪F.N 6, x 4 - x 6⟫ = N.D ^ 2 * D2A N := by
    have e6 : slk N 6 6 = D2A N := by
      rw [slk_234]; ev_simp; ring
    rw [F.inner_sub, F.zero 6 4 (by decide), hF, stageG_fval, e6]; ring
  have hc : cross (F.N 5) (F.N 6) ≠ 0 := by
    intro h0
    have e := cross_cross_eq (F.N 5) (F.N 6) (x 4 - x 6)
    rw [h0, cross_zero_left29, hw5, zero_smul, zero_sub, hw6] at e
    have hN5 : F.N 5 = 0 := by
      have e' : (N.D ^ 2 * D2A N) • F.N 5 = 0 := by rw [← neg_eq_zero]; exact e.symm
      rcases smul_eq_zero.1 e' with h | h
      · exact absurd h (mul_pos hD hD2).ne'
      · exact h
    have hneg := F.neg 5 0 (by decide)
    have := F.inner_sub 5 0 1
    rw [hN5, inner_zero_left, F.zero 5 1 (by decide)] at this
    linarith
  obtain ⟨σ, hσ⟩ := eq_smul_cross_of_perp hc h5 h6
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hσ
    exact hV0 hσ
  refine ⟨σ⁻¹, inv_ne_zero hσ0, ?_⟩
  rw [hσ, smul_smul, inv_mul_cancel₀ hσ0, one_smul]

/-- Generic line leaf from facings and a RobUni on an explicit cycle. -/
theorem lin_view_leaf (N : NF29 x) (X Y : Fin 9) (pat : Fin 9 → Bool) {k : ℕ}
    (hk : h29g_k pat = k) (c : ZMod k → Fin 7) (hc : ∀ a : ZMod k, c a = (h29g_cyc pat).getD a.val 0)
    (V : ℝ³) (κ : ℝ) (hκ : 0 < κ)
    (hW : cross ((s0x_fac29 N.facets).N X) ((s0x_fac29 N.facets).N Y) = κ • V)
    (hgood : (h29g_lin X Y pat).Good s0x_S29)
    (hfac : ∀ t : Fin 9, t ≠ X → t ≠ Y →
      (pat t = true → 0 < ⟪(s0x_fac29 N.facets).N t, V⟫) ∧
      (pat t = false → ⟪(s0x_fac29 N.facets).N t, V⟫ < 0))
    (hRob : RobUni (fun i : ZMod k => ⟪x (c i), V⟫)) :
    H29GLinLeaf N.facets X Y pat := by
  refine ⟨hgood, fun t htX htY => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hfac t htX htY
    change (pat t = true → 0 < ⟪(s0x_fac29 N.facets).N t,
        cross ((s0x_fac29 N.facets).N X) ((s0x_fac29 N.facets).N Y)⟫) ∧
      (pat t = false → ⟪(s0x_fac29 N.facets).N t,
        cross ((s0x_fac29 N.facets).N X) ((s0x_fac29 N.facets).N Y)⟫ < 0)
    rw [hW, real_inner_smul_right]
    exact ⟨fun h => mul_pos hκ (h1 h), fun h => mul_neg_of_pos_of_neg hκ (h2 h)⟩
  · change RobUni (fun a => ⟪x (h29g_c pat a),
      cross ((s0x_fac29 N.facets).N X) ((s0x_fac29 N.facets).N Y)⟫)
    rw [hW]
    refine h29g_robUni_tr pat hk c hc (κ • V) ?_
    simp only [real_inner_smul_right]
    exact robUni_smul29 hRob hκ

/-- **Cell III, geometric**: the linFG leaf (rim 1435) at the facet pair `5, 6`. -/
theorem cellIII_leaf (N : NF29 x) (hOB : OB6 x) (hC : CellIII N) :
    H29GLinLeaf N.facets 5 6 patIII ∨ H29GLinLeaf N.facets 6 5 patIII := by
  have hC' := hC
  obtain ⟨hM2, hg, hh2, hK⟩ := hC
  obtain ⟨hS, hD2⟩ := III_pos N
  have hfac := VH_facings N hC'
  obtain ⟨κ, hκ0, hκ⟩ := cross56_eq N hC'
  have hV0 := VH_ne N hC'
  -- depths
  have hd4 : ⟪x 4 - x 6, VH N⟫ = ⟪x 4 - x 6, VH N⟫ := rfl
  have hL : ∀ w : ℝ³, ⟪VH N, w⟫ = M2A N * ⟪x 4 - x 6, w⟫ + D2A N * ⟪x 5 - x 6, w⟫ := by
    intro w; rw [VH, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hR : ∀ w : ℝ³, ⟪w, VH N⟫ = M2A N * ⟪w, x 4 - x 6⟫ + D2A N * ⟪w, x 5 - x 6⟫ := by
    intro w; rw [VH, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hp : 0 < M2A N * ⟪x 4 - x 6, VH N⟫ + D2A N * ⟪x 5 - x 6, VH N⟫ := by
    rw [← hL]; exact real_inner_self_pos.2 hV0
  have hd3 : ⟪x 3 - x 6, VH N⟫ ≤ 0 := by
    rw [hR]
    nlinarith [mul_nonneg hM2.le (neg_nonneg.2 hOB.1), mul_nonneg hD2.le (neg_nonneg.2 hOB.2.1)]
  have hd1 : (S N) * ⟪x 1 - x 6, VH N⟫ = N.s * ⟪x 4 - x 6, VH N⟫ + N.t * ⟪x 5 - x 6, VH N⟫ := by
    have hv : S N • (x 1 - x 6) = N.s • (x 4 - x 6) + N.t • (x 5 - x 6) := by
      unfold S; nf29_vec N
    have := congrArg (fun w => ⟪w, VH N⟫) hv
    simpa [inner_add_left, real_inner_smul_left] using this
  have hRob0 := h1_robUni (gH N) (-N.b2) N.s N.t ⟪x 1 - x 6, VH N⟫ ⟪x 3 - x 6, VH N⟫
    ⟪x 4 - x 6, VH N⟫ ⟪x 5 - x 6, VH N⟫ hg (by linarith [N.hb2]) N.hst hM2
    (by have := hD2; rw [D2A] at this; exact this) (by unfold S at hd1; linarith) hd3
    (by have : (1 - N.t) * gH N + N.s * (-N.b2) = M2A N := rfl
        have h2 : N.t * gH N + (-N.b2) * (1 - N.s) = D2A N := rfl
        rw [this, h2]; exact hp)
  have e : tmZ4 ⟪x 1 - x 6, VH N⟫ ⟪x 4 - x 6, VH N⟫ ⟪x 3 - x 6, VH N⟫ ⟪x 5 - x 6, VH N⟫ =
      fun i : ZMod 4 => ⟪x ((![1, 4, 3, 5] : ZMod 4 → Fin 7) i) - x 6, VH N⟫ := by
    funext i; fin_cases i <;> rfl
  rw [e] at hRob0
  have hRob : RobUni (fun i : ZMod 4 => ⟪x ((![1, 4, 3, 5] : ZMod 4 → Fin 7) i), VH N⟫) :=
    CornerSnap.robUni_of_sub_eq (fun i j => by simp only [inner_sub_left]; ring) hRob0
  have hk : h29g_k patIII = 4 := by decide
  have hc : ∀ a : ZMod 4, (![1, 4, 3, 5] : ZMod 4 → Fin 7) a = (h29g_cyc patIII).getD a.val 0 := by
    intro a; fin_cases a <;> decide
  rcases lt_or_gt_of_ne hκ0 with hneg | hpos
  · right
    refine lin_view_leaf N 6 5 patIII hk _ hc (VH N) (-κ) (by linarith) ?_ goodIII65
      (fun t h6 h5 => hfac t h5 h6) hRob
    rw [cross_swap29, hκ, neg_smul]
  · left
    exact lin_view_leaf N 5 6 patIII hk _ hc (VH N) κ hpos hκ goodIII56 hfac hRob

/-! ### The cell III contains no nopert -/

theorem not_cellIII_of_genResid (N : NF29 x) (hOB : OB6 x) (hres : H29GenResid N.facets) :
    ¬ CellIII N := by
  obtain ⟨hs, hl⟩ := hres
  intro hC
  rcases cellIII_leaf N hOB hC with h | h
  · exact hl _ _ _ h
  · exact hl _ _ _ h

/-! ### Generic helpers -/

theorem fdiffB (N : NF29 x) (t : Fin 9) (i j : Fin 7) :
    (s0x_fac29 N.facets).f t (x i) - (s0x_fac29 N.facets).f t (x j) =
      -(N.D ^ 2) * (slk N t i - slk N t j) := by
  rw [stageG_fval, stageG_fval]; ring

theorem facetN_ne (N : NF29 x) (t : Fin 9) (a b : Fin 7) (ha : a ∈ s0x_S29 t)
    (hb : b ∉ s0x_S29 t) : (s0x_fac29 N.facets).N t ≠ 0 := by
  intro h0
  have h := (s0x_fac29 N.facets).inner_sub t a b
  rw [h0, inner_zero_left, (s0x_fac29 N.facets).zero t a ha] at h
  have := (s0x_fac29 N.facets).neg t b hb
  linarith

theorem cross_ne_zero_of (A B w : ℝ³) (hA : A ≠ 0) (hAw : ⟪A, w⟫ = 0) (hBw : ⟪B, w⟫ ≠ 0) :
    cross A B ≠ 0 := by
  intro h0
  have e := cross_cross_eq A B w
  rw [h0, cross_zero_left29, hAw, zero_smul, zero_sub] at e
  have : ⟪B, w⟫ • A = 0 := by rw [← neg_eq_zero]; exact e.symm
  rcases smul_eq_zero.1 this with h | h
  · exact hBw h
  · exact hA h

theorem inner_comb_add (u v w z : ℝ³) (a b c : ℝ) (h : a • v = b • w + c • z) :
    a * ⟪u, v⟫ = b * ⟪u, w⟫ + c * ⟪u, z⟫ := by
  have := congrArg (fun y => ⟪u, y⟫) h
  simpa only [real_inner_smul_right, inner_add_right] using this

/-! ### Facings of the edge 15 -/

theorem slk15_2 (N : NF29 x) : slk N 2 5 - slk N 2 1 = g5 N := by
  rw [slk_023, slk_023]; ev_simp; ring
theorem slk15_6 (N : NF29 x) : slk N 6 5 - slk N 6 1 = gH N := by
  rw [slk_234, slk_234]; ev_simp; ring
theorem slk15_7 (N : NF29 x) : slk N 7 5 - slk N 7 1 = N.s - 1 := by
  rw [slk_346, slk_346]; ev_simp; ring

end Minimality.H29
