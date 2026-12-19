module

public import Minimality.Type29StageGCells

/-!
# T29L5: two one-leaf cells (CellIII, CellIV) for Stage G

CellIII: line view `V = M2 B + D2 C` (parallel to facets 1456 and 234), rim 1435, `H29GLinLeaf 5 6`.
CellIV: segment view `x5 - x6` (rim 1235), `H29GSegLeaf 5 6 capSegment1235Pattern`.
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

/-- Sign lemma H3 (pure). `c = -a2`, `k = h2`, `e = -b2`. -/
theorem h3_robUni (c k e s t d1 d2 d3 d5 : ℝ) (hc : 0 < c) (hsk : c < s * k) (hse : c * t < s * e)
    (hs1 : 0 ≤ s * (1 - k) + c) (hd5 : 0 < d5) (hd3 : d3 ≤ 0)
    (hid : (s * k - c) * (d3 - d2) =
      (s * (1 - k) + c) * (d2 - d1) + (s * e - c * t) * (d5 - d1) + c * (0 - d3)) :
    RobUni (tmZ4 d1 d2 d3 d5) := by
  rw [robUni4_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    linarith
  · rintro ⟨h1, h2, h3, h4⟩
    have hA : 0 ≤ (s * (1 - k) + c) * (d2 - d1) := mul_nonneg hs1 (by linarith)
    have hB : 0 ≤ (s * e - c * t) * (d5 - d1) := mul_nonneg (by linarith) (by linarith)
    have hC : 0 ≤ c * (0 - d3) := mul_nonneg hc.le (by linarith)
    have hL : (s * k - c) * (d3 - d2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hC0 : c * (0 - d3) = 0 := by linarith
    have hB0 : (s * e - c * t) * (d5 - d1) = 0 := by linarith
    have hL0 : (s * k - c) * (d3 - d2) = 0 := by linarith
    have hd3' : d3 = 0 := by
      rcases mul_eq_zero.1 hC0 with h | h
      · exact absurd h hc.ne'
      · linarith
    have hd51 : d5 = d1 := by
      rcases mul_eq_zero.1 hB0 with h | h
      · linarith
      · linarith
    have hd2 : d3 = d2 := by
      rcases mul_eq_zero.1 hL0 with h | h
      · linarith
      · linarith
    linarith

/-- `M2 > 0` in CellIV (pure). `c = -a2`, `k = h2`, `e = -b2`. -/
theorem m2_pos_of_cellIV (c k e s t : ℝ) (hc : 0 < c) (ht0 : 0 < t) (ht : t < 1)
    (hst : 1 < s + t) (hse : c * t < s * e) (hs1 : 0 ≤ s * (1 - k) + c) :
    0 < (1 - t) * (1 + c - k) + s * e := by
  rcases le_total k 1 with hk | hk
  · nlinarith [mul_nonneg (sub_pos.2 ht).le (by linarith : (0:ℝ) ≤ 1 + c - k)]
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ k - 1) (by linarith : (0:ℝ) ≤ s + t - 1)]

/-- RobUni of a 4-cycle is invariant under negation. -/
theorem robUni4_neg (a0 a1 a2 a3 : ℝ) (h : RobUni (tmZ4 a0 a1 a2 a3)) :
    RobUni (tmZ4 (-a0) (-a1) (-a2) (-a3)) := by
  rw [robUni4_iff] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hh => h2 ⟨?_, ?_, ?_, ?_⟩, fun hh => h1 ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    linarith [hh.1, hh.2.1, hh.2.2.1, hh.2.2.2]

/-! ### Shape quantities -/

namespace StageGL5

/-- `g = 1 - a2 - h2` (Astra's `1+c-k`). -/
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

/-- **Cell IV** (H3): `c > 0`, `s k > c`, `s e > c t`, `s(1-k)+c ≥ 0`, `t < 1`, and the facings of
facets 012, 023 at `x5 - x6`. -/
def CellIV (N : NF29 x) : Prop :=
  N.a2 < 0 ∧ -N.a2 < N.s * N.h2 ∧ -N.a2 * N.t < N.s * (-N.b2) ∧ 0 ≤ N.s * (1 - N.h2) - N.a2 ∧
    N.t < 1 ∧ 0 < (N.t - 1) * Q N + N.s * P N ∧ 0 < (N.t - 1) * g5 N + N.s * g4 N

/-- hypothetical rim-1435 facing pattern. -/
def patIII : Fin 9 → Bool := ![true, true, true, true, true, false, true, false, false]

theorem goodIII56 : (h29g_lin 5 6 patIII).Good s0x_S29 := by decide
theorem goodIII65 : (h29g_lin 6 5 patIII).Good s0x_S29 := by decide
theorem goodIV56 : (h29g_seg 5 6 capSegment1235Pattern).Good s0x_S29 := by decide

/-! ### CellIII: closed forms of the facings at `VH` -/

section III

local macro "ev_simp" : tactic =>
  `(tactic| (
    try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    try simp only [StageG.d, StageG.f, StageG.S, StageG.M, StageG.P, StageG.Q, StageG.g4,
      StageG.g5, StageG.J4, StageG.J5, StageG.R, StageG.P0, StageG.D2, StageG.r, StageG.Bst,
      gH, M2A, D2A]))

theorem faceH_0 (N : NF29 x) : faceH N 0 = S N * (N.h2 * M N + (1 - N.h2) * P N) := by
  unfold faceH; rw [slk_012, slk_012, slk_012]; ev_simp; ring
theorem faceH_1 (N : NF29 x) : faceH N 1 = N.h0 * S N * gH N := by
  unfold faceH; rw [slk_015, slk_015, slk_015]; ev_simp; ring
theorem faceH_2 (N : NF29 x) : faceH N 2 = S N * (1 - N.h2) * J4 N := by
  unfold faceH; rw [slk_023, slk_023, slk_023]; ev_simp; ring
theorem faceH_3 (N : NF29 x) : faceH N 3 = S N * (gH N * (1 - N.b0 - N.h0) - N.a0 * N.b2) := by
  unfold faceH; rw [slk_035, slk_035, slk_035]; ev_simp; ring
theorem faceH_4 (N : NF29 x) : faceH N 4 = -N.b2 * N.h2 * S N := by
  unfold faceH; rw [slk_124, slk_124, slk_124]; ev_simp; ring
theorem faceH_5 (N : NF29 x) : faceH N 5 = 0 := by
  unfold faceH; rw [slk_1456, slk_1456, slk_1456]; ev_simp; ring
theorem faceH_6 (N : NF29 x) : faceH N 6 = 0 := by
  unfold faceH; rw [slk_234, slk_234, slk_234]; ev_simp; ring
theorem faceH_7 (N : NF29 x) : faceH N 7 = -(S N * D2A N) := by
  unfold faceH; rw [slk_346, slk_346, slk_346]; ev_simp; ring
theorem faceH_8 (N : NF29 x) : faceH N 8 = -(S N * M2A N) := by
  unfold faceH; rw [slk_356, slk_356, slk_356]; ev_simp; ring

theorem inner_VH (N : NF29 x) (t : Fin 9) :
    ⟪(s0x_fac29 N.facets).N t, VH N⟫ = N.D ^ 2 * faceH N t := by
  have h1 := (s0x_fac29 N.facets).inner_sub t 4 6
  have h2 := (s0x_fac29 N.facets).inner_sub t 5 6
  simp only [VH, inner_add_right, real_inner_smul_right, h1, h2, stageG_fval, faceH]
  ring

theorem D2A_eq (N : NF29 x) : D2A N = N.b2 * N.s + (1 - N.h2 - N.a2) * N.t - N.b2 := by
  unfold D2A gH; ring

theorem III_pos (N : NF29 x) :
    0 < S N ∧ 0 < D2A N := by
  refine ⟨by unfold S; linarith [N.hst], ?_⟩
  rw [D2A_eq]; exact N.d234

theorem VH_facings (N : NF29 x) (hC : CellIII N) : ∀ t : Fin 9, t ≠ 5 → t ≠ 6 →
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

theorem VH_ne (N : NF29 x) (hC : CellIII N) : VH N ≠ 0 := by
  obtain ⟨hM2, hg, hh2, hK⟩ := hC
  have hS : 0 < S N := by unfold S; linarith [N.hst]
  intro h0
  have := inner_VH N 1
  rw [h0, inner_zero_right, faceH_1] at this
  have := mul_pos (mul_pos N.hh0 hS) hg
  nlinarith [stageG_D2pos N]

/-- `cross N_5 N_6` is a nonzero multiple of `VH`. -/
theorem cross56_eq (N : NF29 x) (hC : CellIII N) :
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

end III

/-! ### CellIV -/

section IV

local macro "ev_simp" : tactic =>
  `(tactic| (
    try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    try simp only [StageG.d, StageG.f, StageG.S, StageG.M, StageG.P, StageG.Q, StageG.g4,
      StageG.g5, StageG.J4, StageG.J5, StageG.R, StageG.P0, StageG.D2, StageG.r, StageG.Bst,
      gH, M2A, D2A]))

theorem slk56_0 (N : NF29 x) : slk N 0 6 - slk N 0 5 = (N.t - 1) * Q N + N.s * P N := by
  rw [slk_012, slk_012]; ev_simp; ring
theorem slk56_2 (N : NF29 x) : slk N 2 6 - slk N 2 5 = (N.t - 1) * g5 N + N.s * g4 N := by
  rw [slk_023, slk_023]; ev_simp; ring
theorem slk56_4 (N : NF29 x) : slk N 4 6 - slk N 4 5 = N.h2 * (N.t - 1) := by
  rw [slk_124, slk_124]; ev_simp; ring
theorem slk56_6 (N : NF29 x) : slk N 6 6 - slk N 6 5 = -M2A N := by
  rw [slk_234, slk_234]; ev_simp; ring

theorem seg56_facings (N : NF29 x) (hC : CellIV N) :
    ∀ t, (5 : Fin 7) ∉ s0x_S29 t → (6 : Fin 7) ∉ s0x_S29 t →
      (capSegment1235Pattern t = true →
        0 < (s0x_fac29 N.facets).f t (x 6) - (s0x_fac29 N.facets).f t (x 5)) ∧
      (capSegment1235Pattern t = false →
        (s0x_fac29 N.facets).f t (x 6) - (s0x_fac29 N.facets).f t (x 5) < 0) := by
  obtain ⟨hc, hsk, hse, hs1, ht1, h0, h2⟩ := hC
  have hD := stageG_D2pos N
  have hM2 : 0 < M2A N := by
    have := m2_pos_of_cellIV (-N.a2) N.h2 (-N.b2) N.s N.t (by linarith) N.ht ht1 N.hst
      (by linarith) (by linarith)
    unfold M2A gH
    nlinarith
  intro t hi hj
  have ht : t = 0 ∨ t = 2 ∨ t = 4 ∨ t = 6 := by
    have H : ∀ t : Fin 9, (5 : Fin 7) ∉ s0x_S29 t → (6 : Fin 7) ∉ s0x_S29 t →
        t = 0 ∨ t = 2 ∨ t = 4 ∨ t = 6 := by decide
    exact H t hi hj
  rcases ht with rfl | rfl | rfl | rfl
  · rw [stageG_fval, stageG_fval]
    have := slk56_0 N
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hD h0]⟩
  · rw [stageG_fval, stageG_fval]
    have := slk56_2 N
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hD h2]⟩
  · rw [stageG_fval, stageG_fval]
    have := slk56_4 N
    exact ⟨fun _ => by nlinarith [mul_pos hD (mul_pos N.hh2 (sub_pos.2 ht1))],
      fun h => absurd h (by decide)⟩
  · rw [stageG_fval, stageG_fval]
    have := slk56_6 N
    exact ⟨fun _ => by nlinarith [mul_pos hD hM2], fun h => absurd h (by decide)⟩

/-- Vector identity for H3. -/
theorem h3_vec (N : NF29 x) :
    (N.s * N.h2 + N.a2) • (x 3 - x 2) =
      (N.s * (1 - N.h2) - N.a2) • (x 2 - x 1) + (N.s * (-N.b2) + N.a2 * N.t) • (x 5 - x 1)
        + (-N.a2) • (x 6 - x 3) := by
  nf29_vec N

/-- **Cell IV, geometric**: seg56 leaf with rim 1235. -/
theorem cellIV_leaf (N : NF29 x) (hOB : OB6 x) (hC : CellIV N) :
    H29GSegLeaf N.facets 5 6 capSegment1235Pattern := by
  have hC' := hC
  obtain ⟨hc, hsk, hse, hs1, ht1, h0, h2⟩ := hC
  refine ⟨goodIV56, seg56_facings N hC', ?_⟩
  have hC5 : x 5 - x 6 ≠ 0 := sub_ne_zero.2 (N.inj.ne (by decide))
  have hd5 : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 hC5
  have hd3 : ⟪x 3 - x 6, x 5 - x 6⟫ ≤ 0 := hOB.2.1
  have hid : (N.s * N.h2 + N.a2) * (⟪x 3 - x 6, x 5 - x 6⟫ - ⟪x 2 - x 6, x 5 - x 6⟫) =
      (N.s * (1 - N.h2) - N.a2) * (⟪x 2 - x 6, x 5 - x 6⟫ - ⟪x 1 - x 6, x 5 - x 6⟫) +
      (N.s * (-N.b2) + N.a2 * N.t) * (⟪x 5 - x 6, x 5 - x 6⟫ - ⟪x 1 - x 6, x 5 - x 6⟫) +
      (-N.a2) * (0 - ⟪x 3 - x 6, x 5 - x 6⟫) := by
    have := congrArg (fun w => ⟪w, x 5 - x 6⟫) (h3_vec N)
    simp only [inner_add_left, real_inner_smul_left, inner_sub_left] at this
    simp only [inner_sub_left] at *
    linarith
  have hRob0 := h3_robUni (-N.a2) N.h2 (-N.b2) N.s N.t ⟪x 1 - x 6, x 5 - x 6⟫ ⟪x 2 - x 6, x 5 - x 6⟫
    ⟪x 3 - x 6, x 5 - x 6⟫ ⟪x 5 - x 6, x 5 - x 6⟫ (by linarith) (by linarith)
    (by linarith) (by linarith) hd5 hd3 (by linarith)
  have hRob1 := robUni4_neg _ _ _ _ hRob0
  have e : tmZ4 (-⟪x 1 - x 6, x 5 - x 6⟫) (-⟪x 2 - x 6, x 5 - x 6⟫) (-⟪x 3 - x 6, x 5 - x 6⟫)
      (-⟪x 5 - x 6, x 5 - x 6⟫) =
      fun i : ZMod 4 => -⟪x ((![1, 2, 3, 5] : ZMod 4 → Fin 7) i) - x 6, x 5 - x 6⟫ := by
    funext i; fin_cases i <;> rfl
  rw [e] at hRob1
  have hneg : ∀ y : ℝ³, ⟪y, x 6 - x 5⟫ = -⟪y, x 5 - x 6⟫ := by
    intro y; rw [← inner_neg_right]; congr 1; abel
  have hRob : RobUni (fun i : ZMod 4 => ⟪x ((![1, 2, 3, 5] : ZMod 4 → Fin 7) i), x 6 - x 5⟫) :=
    CornerSnap.robUni_of_sub_eq (fun i j => by simp only [inner_sub_left, hneg]; ring) hRob1
  exact h29g_robUni_tr capSegment1235Pattern (k := 4) (by decide) ![1, 2, 3, 5]
    (by intro i; fin_cases i <;> decide) (x 6 - x 5) hRob

end IV

/-! ### Emptiness in the residual -/

theorem not_cellIII_of_genResid (N : NF29 x) (hOB : OB6 x) (hres : H29GenResid N.facets) :
    ¬ CellIII N := by
  obtain ⟨hs, hl⟩ := hres
  intro hC
  rcases cellIII_leaf N hOB hC with h | h
  · exact hl _ _ _ h
  · exact hl _ _ _ h

theorem not_cellIV_of_genResid (N : NF29 x) (hOB : OB6 x) (hres : H29GenResid N.facets) :
    ¬ CellIV N := by
  obtain ⟨hs, hl⟩ := hres
  intro hC
  exact hs _ _ _ (cellIV_leaf N hOB hC)

/-! ### Satisfiability (raw shape coordinates; `NF29` numeric fields and the cell inequalities) -/

/-- The numeric `NF29` shape hypotheses. -/
def NFShape (h0 h2 a0 b2 a2 b0 s t : ℝ) : Prop :=
  0 < h0 ∧ 0 < h2 ∧ a0 < 0 ∧ b2 < 0 ∧ a0 + b0 + h0 < 1 ∧ a2 + b2 + h2 < 1 ∧
    0 < h2 * b0 - h0 * b2 ∧ 0 < h0 * a2 - h2 * a0 ∧ 0 < a0 * b2 - a2 * b0 ∧
    0 < a0 * b2 - a2 * b0 + (b0 * (1 - h2) - b2 * (1 - h0)) ∧
    0 < a0 * b2 - a2 * b0 + (a2 * (1 - h0) - a0 * (1 - h2)) ∧
    (b0 - 1 + h0) * a2 - a0 * b2 + a0 * (1 - h2) < 0 ∧
    0 < a0 * b2 + (1 - h2 - a2) * b0 - b2 * (1 - h0) ∧ 0 < s ∧ 0 < t ∧ 1 < s + t ∧
    0 < a0 * b2 - a2 * b0 + s * (b0 * (1 - h2) - b2 * (1 - h0)) +
      t * (a2 * (1 - h0) - a0 * (1 - h2)) ∧
    0 < -((b0 - 1 + h0) * s - a0 * t + a0) ∧ 0 < b2 * s + (1 - h2 - a2) * t - b2

theorem sat_cellIII : ∃ a0 b0 h0 a2 b2 h2 s t : ℝ, NFShape h0 h2 a0 b2 a2 b0 s t ∧
    0 < (1 - t) * (1 - a2 - h2) + s * (-b2) ∧ 0 < 1 - a2 - h2 ∧ h2 < 1 ∧
      0 < (1 - a2 - h2) * (1 - b0 - h0) - a0 * b2 :=
  ⟨-41/2048, 171/512, 5/1024, -41/4096, -5/1024, 411/2048, 3071/4096, 3081/4096, by
    unfold NFShape; norm_num⟩

theorem sat_cellIV : ∃ a0 b0 h0 a2 b2 h2 s t : ℝ, NFShape h0 h2 a0 b2 a2 b0 s t ∧
    a2 < 0 ∧ -a2 < s * h2 ∧ -a2 * t < s * (-b2) ∧ 0 ≤ s * (1 - h2) - a2 ∧ t < 1 ∧
      0 < (t - 1) * (h0 * a2 - h2 * a0) + s * (h2 * b0 - h0 * b2) ∧
      0 < (t - 1) * (a2 * (1 - h0) - a0 * (1 - h2)) + s * (b0 * (1 - h2) - b2 * (1 - h0)) :=
  ⟨-1081/2048, 11252999/16777216, 441/1024, -3457/4096, -1191/2048, 39/32, 23431357/16777216,
    1511/4096, by unfold NFShape; norm_num⟩

end Minimality.H29
