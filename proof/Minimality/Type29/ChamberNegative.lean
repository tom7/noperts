module

public import Minimality.Type29.ChamberFacings

@[expose] public section

/-! The triangular and quadrilateral rims on the negative second-axis ray. -/

set_option autoImplicit false
open Finset Filter
open scoped RealInnerProductSpace Topology
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S Minimality.NF29 Minimality.LexCell

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

private def negQRim : ZMod 3 → Fin 7 := ![1, 2, 4]

private theorem chamberQ_tangent (N : NF29 x) :
    ⟪(s0x_fac29 N.facets).N 0, chamberQView N⟫ = 0 ∧
    ⟪(s0x_fac29 N.facets).N 5, chamberQView N⟫ = 0 := by
  let F := s0x_fac29 N.facets
  let q := chamberQView N
  have htie (i : Fin 9) (j k : Fin 7) (hj : j ∈ s0x_S29 i) (hk : k ∈ s0x_S29 i) :
    ⟪F.N i, x j - x k⟫ = 0 := by
    rw [← F.hN i, F.zero i j hj, F.zero i k hk, sub_self]
  constructor
  · change ⟪F.N 0, -(N.h0 • (x 2 - x 1) - N.h2 • (x 0 - x 1))⟫ = 0
    rw [inner_neg_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      htie 0 2 1 (by decide) (by decide), htie 0 0 1 (by decide) (by decide)]
    ring
  · change ⟪F.N 5, chamberQView N⟫ = 0
    rw [chamberQView, crossingDirection015023 N, inner_neg_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, htie 5 4 1 (by decide) (by decide),
      htie 5 5 1 (by decide) (by decide)]
    ring

/-- When facet 234 is in front on the negative-transverse Q ray, the
positive tilt of 012 and 1456 leaves only facet 124 on the back. -/
theorem isRupert_of_chamber_negative_axis5_triangle (N : NF29 x)
    (h02 : N.h0 < N.h2) (h5 : chamberQAxis5 N < 0)
    (hproj : 0 < N.b2 * N.P4 + (N.a2 + N.h2 - 1) * N.P5) :
    IsRupert (univ.image x) := by
  let F := s0x_fac29 N.facets
  let q := chamberQView N
  let tilt := x 1 - x 3
  let U : Finset (Fin 9) := {0, 1, 2, 3, 5, 6, 7, 8}
  let Dn : Finset (Fin 9) := {4}
  have h4 : chamberQAxis4 N < 0 := lt_of_not_ge fun h =>
    (not_lt_of_ge (chamberQAxis5_pos_of_axis4_nonneg N h).le) h5
  obtain ⟨hu, h124⟩ := chamberQ_base_facings N h02
  have hD2 : 0 < N.D ^ 2 := sq_pos_of_ne_zero N.hD
  have h346 : 0 < ⟪F.N 7, q⟫ := by
    rw [chamberQ_facing346 N]
    exact mul_pos (neg_pos.mpr h5) hD2
  have h356 : 0 < ⟪F.N 8, q⟫ := by
    rw [chamberQ_facing356 N]
    exact mul_pos (neg_pos.mpr h4) hD2
  have h234 : 0 < ⟪F.N 6, q⟫ := by
    rw [chamberQ_facing234 N]
    exact mul_pos hproj hD2
  have hq : q ≠ 0 := by
    intro he
    rw [he, inner_zero_right] at h346
    exact (lt_irrefl 0) h346
  have hqzero := chamberQ_tangent N
  obtain ⟨ht0, ht5⟩ := chamberQOther_tilt_signs N
  have hUp (i : Fin 9) (hi : i ∈ U) :
      LexPos3 ⟪F.N i, q⟫ ⟪F.N i, tilt⟫ 0 := by
    simp only [U, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨hqzero.1, Or.inl (ht0)⟩
    · exact Or.inl (hu 1 (by decide))
    · exact Or.inl (hu 2 (by decide))
    · exact Or.inl (hu 3 (by decide))
    · exact Or.inr ⟨hqzero.2, Or.inl (ht5)⟩
    · exact Or.inl h234
    · exact Or.inl h346
    · exact Or.inl h356
  have hDown (i : Fin 9) (hi : i ∈ Dn) : ⟪F.N i, q⟫ < 0 := by
    have he : i = 4 := mem_singleton.mp hi
    simpa [he] using h124
  have hWeak : CellLe F U Dn q := by
    refine ⟨fun i hi => ?_, fun i hi => (hDown i hi).le⟩
    rcases hUp i hi with h | ⟨h, _⟩
    · exact h.le
    · exact h.ge
  have hcell : ∀ᶠ e in 𝓝[>] (0 : ℝ), CellAt F U Dn (q + e • tilt) := by
    refine (Filter.eventually_all_finset U |>.2 fun i hi => ?_).and
      (Filter.eventually_all_finset Dn |>.2 fun i hi => ?_)
    · filter_upwards [ev_lexPos3 (hUp i hi)] with e he
      simpa only [inner_add_right, real_inner_smul_right, mul_zero, add_zero] using he
    · filter_upwards [ev_lexPos3 (Or.inl (neg_pos.mpr (hDown i hi)) :
          LexPos3 (-⟪F.N i, q⟫) (-⟪F.N i, tilt⟫) 0)] with e he
      rw [inner_add_right, real_inner_smul_right]
      linarith only [he]
  obtain ⟨e, hcell⟩ := hcell.exists
  obtain ⟨D⟩ := silL_of_cell F (c := negQRim) (by decide) hWeak hcell
  exact s0x_sil_isRupert_lex le_rfl N.inj (by decide) hq D (by
    intro _ b c d hb hbc hcd hd
    omega)

private def negQQuadRim : ZMod 4 → Fin 7 := ![1, 2, 3, 4]

/-- The only possible weak depth cone on the negative second-axis
quadrilateral, including the wall where facet 234 is tangent. -/
def ChamberNegativeFailure (N : NF29 x) : Prop :=
  let q := chamberQView N
  ⟪x 2, q⟫ ≤ ⟪x 1, q⟫ ∧ ⟪x 2, q⟫ ≤ ⟪x 3, q⟫ ∧
    ⟪x 4, q⟫ ≤ ⟪x 1, q⟫ ∧ ⟪x 4, q⟫ ≤ ⟪x 3, q⟫

private theorem chamberNegative_failure_of_tilt (N : NF29 x)
    (h02 : N.h0 < N.h2) (h5 : chamberQAxis5 N ≤ 0)
    (hf : N.b2 * N.P4 + (N.a2 + N.h2 - 1) * N.P5 ≤ 0)
    (tilt w : ℝ³)
    (hUp : ∀ i ∈ ({0, 5, 7} : Finset (Fin 9)),
      LexPos3 ⟪(s0x_fac29 N.facets).N i, chamberQView N⟫
        ⟪(s0x_fac29 N.facets).N i, tilt⟫ ⟪(s0x_fac29 N.facets).N i, w⟫)
    (hDown : LexPos3 (-⟪(s0x_fac29 N.facets).N 6, chamberQView N⟫)
      (-⟪(s0x_fac29 N.facets).N 6, tilt⟫) (-⟪(s0x_fac29 N.facets).N 6, w⟫))
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) : ChamberNegativeFailure N := by
  let F := s0x_fac29 N.facets
  let q := chamberQView N
  have h4 : chamberQAxis4 N < 0 := lt_of_not_ge fun h =>
    (not_lt_of_ge h5) (chamberQAxis5_pos_of_axis4_nonneg N h)
  obtain ⟨hu, h124⟩ := chamberQ_base_facings N h02
  have h356 : 0 < ⟪F.N 8, q⟫ := by
    rw [chamberQ_facing356 N]
    exact mul_pos (neg_pos.mpr h4) (sq_pos_of_ne_zero N.hD)
  have hq : q ≠ 0 := by
    intro he
    rw [he, inner_zero_right] at h356
    exact (lt_irrefl 0) h356
  by_contra h
  apply hn
  refine lexAny_of_clauses F (le_refl 4) (c := negQQuadRim) (by decide)
    (U := {0, 1, 2, 3, 5, 7, 8}) (Dn := {4, 6}) (by decide) q tilt w ?_ ?_ ?_
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hUp 0 (by decide)
    · exact Or.inl (hu 1 (by decide))
    · exact Or.inl (hu 2 (by decide))
    · exact Or.inl (hu 3 (by decide))
    · exact hUp 5 (by decide)
    · exact hUp 7 (by decide)
    · exact Or.inl h356
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Or.inl (neg_pos.mpr h124)
    · exact hDown
  · exact clauses_four (p := fun i => x (negQQuadRim i))
      (lexClause_of_notM h) (lexClause_of_frontOf hq (chamberQ_front13_of_facing N hf))

theorem chamberNegative_failure_of_not_lexAny (N : NF29 x)
    (h02 : N.h0 < N.h2) (h5 : chamberQAxis5 N < 0)
    (hf : N.b2 * N.P4 + (N.a2 + N.h2 - 1) * N.P5 ≤ 0)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) : ChamberNegativeFailure N := by
  let F := s0x_fac29 N.facets
  obtain ⟨hz0, hz5⟩ := chamberQ_tangent N
  obtain ⟨ht0, ht5⟩ := chamberQOther_tilt_signs N
  refine chamberNegative_failure_of_tilt N h02 h5.le hf (x 1 - x 3) 0 ?_ ?_ hn
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact Or.inr ⟨hz0, Or.inl ht0⟩
    · exact Or.inr ⟨hz5, Or.inl ht5⟩
    · apply Or.inl
      rw [chamberQ_facing346 N]
      exact mul_pos (neg_pos.mpr h5) (sq_pos_of_ne_zero N.hD)
  · have h234 : ⟪F.N 6, chamberQView N⟫ ≤ 0 := by
      rw [chamberQ_facing234 N]
      exact mul_nonpos_of_nonpos_of_nonneg hf (sq_nonneg _)
    rcases h234.eq_or_lt with he | hl
    · refine Or.inr ⟨by rw [he, neg_zero], Or.inl (neg_pos.mpr ?_)⟩
      rw [← F.hN 6, F.zero 6 3 (by decide), sub_zero]
      exact F.neg 6 1 (by decide)
    · exact Or.inl (neg_pos.mpr hl)

/-- On the axis wall a tilt along 43 and then 41 retains the 1234 rim
when the first tilt faces facet 012 forward. -/
theorem chamberNegative_failure_of_axis5_eq (N : NF29 x)
    (h02 : N.h0 < N.h2) (h5 : chamberQAxis5 N = 0) (ht : N.P5 < N.D02)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) : ChamberNegativeFailure N := by
  let F := s0x_fac29 N.facets
  have h5' : 0 ≤ chamberQAxis5 N := h5.ge
  have hf := chamberQ_projected24 N h5'
  have hD := sq_pos_of_ne_zero N.hD
  obtain ⟨hz0, hz5⟩ := chamberQ_tangent N
  refine chamberNegative_failure_of_tilt N h02 h5.le hf.le (x 4 - x 3) (x 4 - x 1) ?_ ?_ hn
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · refine Or.inr ⟨hz0, Or.inl ?_⟩
      rw [← F.hN 0]
      change 0 < N.f012.f (x 4) - N.f012.f (x 3)
      have hid : N.f012.f (x 4) - N.f012.f (x 3) = (N.D02 - N.P5) * N.D ^ 2 := by
        dsimp only [f012, Face16.ofPoly, NF29.D02, NF29.P5]
        nf29_simp N
        simp only [det3c, NF29.D]
        ring
      rw [hid]
      exact mul_pos (sub_pos.mpr ht) hD
    · refine Or.inr ⟨hz5, Or.inl ?_⟩
      rw [← F.hN 5, F.zero 5 4 (by decide), zero_sub, neg_pos]
      exact F.neg 5 3 (by decide)
    · refine Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩
      · rw [chamberQ_facing346 N, h5, neg_zero, zero_mul]
      · rw [← F.hN 7, F.zero 7 4 (by decide), F.zero 7 3 (by decide), sub_self]
      · rw [← F.hN 7, F.zero 7 4 (by decide), zero_sub, neg_pos]
        exact F.neg 7 1 (by decide)
  · apply Or.inl
    rw [chamberQ_facing234 N]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos hf hD)

private theorem chamber_edge14_scaled (N : NF29 x) :
    S_sp N.s N.t • (x 1 - x 4) =
      (1 - N.t) • (x 4 - x 6) + N.t • (x 5 - x 6) := by
  calc
    _ = S_sp N.s N.t • (x 1 - x 6) - S_sp N.s N.t • (x 4 - x 6) := by module
    _ = _ := by
      rw [(nf29_q_coords N).2.1]
      dsimp [S_sp]
      module

/-- On the axis wall the four-rim failure row 4 ≤ 1 gives a lower
bound on the magnitude of the transverse Gram entry. -/
theorem ChamberNegativeFailure.axis5_gram (N : NF29 x) (h5 : chamberQAxis5 N = 0)
    (h : ChamberNegativeFailure N) :
    (1 - N.t) * ⟪x 4 - x 6, x 4 - x 6⟫ + N.t * ⟪x 4 - x 6, x 5 - x 6⟫ ≤ 0 := by
  have h4 := lt_of_not_ge fun hp =>
    (not_lt_of_ge h5.le) (chamberQAxis5_pos_of_axis4_nonneg N hp)
  have hq := chamberQ_scaled_coordinates N
  rw [h5, zero_smul, add_zero] at hq
  have hrow : 0 ≤ ⟪x 1 - x 4, chamberQView N⟫ := by
    rw [inner_sub_left, sub_nonneg]
    exact h.2.2.1
  have he := congrArg (fun v : ℝ³ => ⟪x 1 - x 4, v⟫) hq
  simp only [real_inner_smul_right] at he
  have hn : ⟪x 1 - x 4, x 4 - x 6⟫ ≤ 0 := by
    by_contra! hp
    have hS : 0 ≤ S_sp N.s N.t := (sub_pos.mpr N.hst).le
    linarith only [he, mul_nonneg hS hrow, mul_neg_of_neg_of_pos h4 hp]
  have hc := congrArg (fun v : ℝ³ => ⟪v, x 4 - x 6⟫) (chamber_edge14_scaled N)
  rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm (x 4 - x 6) (x 5 - x 6)] at hc
  have hS : 0 ≤ S_sp N.s N.t := (sub_pos.mpr N.hst).le
  exact hc ▸ mul_nonpos_of_nonneg_of_nonpos hS hn

/-- Transverse coefficients of the first view in the scaled corner frame. -/
noncomputable def chamberFirst4 (N : NF29 x) : ℝ :=
  (-N.dG) * (D035_sp N.a0 N.b0 N.h0 N.s N.t - N.s) + N.D02 * N.s

noncomputable def chamberFirst5 (N : NF29 x) : ℝ :=
  (-N.dG) * (P0_sp N.a0 N.b0 N.h0 N.s N.t - N.t) + N.D02 * (1 - N.s)

private theorem chamberFirst_scaled (N : NF29 x) :
    S_sp N.s N.t • N.u015_023 x =
      ((-N.dG) * (S_sp N.s N.t * N.h0)) • (x 3 - x 6) +
        chamberFirst4 N • (x 4 - x 6) + chamberFirst5 N • (x 5 - x 6) := by
  rw [u015023_decomp N]
  dsimp [chamberFirst4, chamberFirst5, D035_sp, P0_sp, S_sp, NF29.dG, NF29.D02]
  nf29_vec N

/-- On the axis wall, failure of the first view gives an upper bound
on the transverse Gram correlation. -/
theorem chamberAxis5_first_gram_of_not_lexAny (N : NF29 x) (hOB : OB6 x)
    (hc : GramCutoffCell N) (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (h02 : N.h0 ≤ N.h2) (h5 : chamberQAxis5 N = 0)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    0 ≤ chamberFirst4 N * ⟪x 4 - x 6, x 4 - x 6⟫ +
      chamberFirst5 N * ⟪x 4 - x 6, x 5 - x 6⟫ := by
  have h4 : chamberQAxis4 N < 0 := lt_of_not_ge fun hp =>
    (not_lt_of_ge h5.le) (chamberQAxis5_pos_of_axis4_nonneg N hp)
  have hband := (exists_failure015023_iff N hc).1 ⟨_, gramSchurFloor_lt_nf29 N,
    failureRows015023_of_not_lexAny N hc hf hn⟩
  have hcross : ⟪chamberQView N, N.u015_023 x⟫ ≤ 0 := by
    rw [chamberQView, inner_neg_left, neg_nonpos, crossingDirection015023 N]
    exact crossed015023_nonneg N hband h02
  have hq := chamberQ_scaled_coordinates N
  rw [h5, zero_smul, add_zero] at hq
  let e := x 4 - x 6
  have hS : 0 ≤ S_sp N.s N.t := (sub_pos.mpr N.hst).le
  have he := congrArg (fun v : ℝ³ => ⟪v, N.u015_023 x⟫) hq
  simp only [real_inner_smul_left] at he
  have hfirst : 0 ≤ ⟪e, N.u015_023 x⟫ := by
    by_contra! hp
    linarith only [he, mul_nonpos_of_nonneg_of_nonpos hS hcross,
      mul_pos_of_neg_of_neg h4 hp]
  have hgram := congrArg (fun v : ℝ³ => ⟪v, e⟫) (chamberFirst_scaled N)
  simp only [real_inner_smul_left, inner_add_left] at hgram
  have h3 := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (neg_nonneg.mpr hc.1.le) (mul_nonneg hS N.hh0.le)) hOB.1
  have hfirst' := mul_nonneg hS hfirst
  rw [← real_inner_comm (N.u015_023 x) e] at hgram
  rw [← real_inner_comm (x 5 - x 6) e] at hgram
  linarith only [hgram, hfirst', h3]

/-- The four-rim obstruction forces a negative fourth depth, and a
positive fifth depth when t < 1. -/
theorem ChamberNegativeFailure.transverse (N : NF29 x)
    (h5 : chamberQAxis5 N ≤ 0) (hf : ChamberNegativeFailure N) :
    ⟪chamberQView N, x 4 - x 6⟫ < 0 ∧
      (N.t < 1 → 0 < ⟪chamberQView N, x 5 - x 6⟫) := by
  let q := chamberQView N
  let S := S_sp N.s N.t
  have hS : 0 < S := sub_pos.mpr N.hst
  have hq : q ≠ 0 := by
    intro he
    have h4 : chamberQAxis4 N < 0 := lt_of_not_ge fun h =>
      (not_lt_of_ge h5) (chamberQAxis5_pos_of_axis4_nonneg N h)
    have h356 := chamberQ_facing356 N
    change ⟪(s0x_fac29 N.facets).N 8, q⟫ = _ at h356
    rw [he, inner_zero_right] at h356
    exact (ne_of_gt (mul_pos (neg_pos.mpr h4) (sq_pos_of_ne_zero N.hD))) h356.symm
  have h41 := hf.2.2.1
  change ⟪x 4, q⟫ ≤ ⟪x 1, q⟫ at h41
  have he := congrArg (fun v : ℝ³ => ⟪q, v⟫) (chamber_edge14_scaled N)
  change ⟪q, S • (x 1 - x 4)⟫ = _ at he
  rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    ← real_inner_comm q (x 1 - x 4), inner_sub_left] at he
  have hm := mul_nonneg hS.le (sub_nonneg.mpr h41)
  have hlin : 0 ≤ (1 - N.t) * ⟪q, x 4 - x 6⟫ + N.t * ⟪q, x 5 - x 6⟫ :=
    he ▸ hm
  have hself := congrArg (fun v : ℝ³ => ⟪q, v⟫) (chamberQ_scaled_coordinates N)
  change ⟪q, S • q⟫ = _ at hself
  simp only [real_inner_smul_right, inner_add_right] at hself
  have hdet : N.t * chamberQAxis4 N - (1 - N.t) * chamberQAxis5 N = -(S * N.P5) := by
    unfold chamberQAxis4 chamberQAxis5 S S_sp
    ring
  have hP5 : 0 < N.P5 := by simpa [NF29.P5, mul_comm] using N.hF4
  have hpos : 0 < (S * N.P5) * (-⟪q, x 4 - x 6⟫) := by
    calc
      0 < N.t * (S * ⟪q, q⟫) :=
        mul_pos N.ht (mul_pos hS (real_inner_self_pos.mpr hq))
      _ ≤ N.t * (S * ⟪q, q⟫) - chamberQAxis5 N *
          ((1 - N.t) * ⟪q, x 4 - x 6⟫ + N.t * ⟪q, x 5 - x 6⟫) :=
        by linarith only [mul_nonpos_of_nonpos_of_nonneg h5 hlin]
      _ = (S * N.P5) * (-⟪q, x 4 - x 6⟫) := by
        rw [hself, ← neg_neg (S * N.P5), ← hdet]
        ring
  have h4 := neg_pos.mp (pos_of_mul_pos_right hpos (mul_pos hS hP5).le)
  refine ⟨h4, fun ht => ?_⟩
  have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr ht) h4
  exact pos_of_mul_pos_right (by linarith only [hlin, hneg]) N.ht.le

/-- On the nonpositive second-axis ray, the 1234 obstruction bounds the
normal-form height of vertex 2 uniformly over the obtuse metrics. -/
theorem ChamberNegativeFailure.height_bound (N : NF29 x) (hOB : OB6 x)
    (h5 : chamberQAxis5 N ≤ 0) (hf : ChamberNegativeFailure N) :
    N.b2 + N.t * (N.h2 - 1) ≤ 0 ∧
      (N.t ≤ N.D234 → N.b2 + N.t * N.h2 ≤ 0) := by
  let q := chamberQView N
  let z (i : Fin 7) := ⟪q, x i - x 6⟫
  let S := S_sp N.s N.t
  let p := P2_sp N.a2 N.b2 N.h2 N.s N.t
  have hS : 0 < S := sub_pos.mpr N.hst
  have hz4 : z 4 < 0 := (hf.transverse N h5).1
  have hq4 : chamberQAxis4 N < 0 := lt_of_not_ge fun h =>
    (not_lt_of_ge h5) (chamberQAxis5_pos_of_axis4_nonneg N h)
  have hz3 : 0 ≤ z 3 := by
    have he := congrArg (fun v : ℝ³ => ⟪v, x 3 - x 6⟫) (chamberQ_scaled_coordinates N)
    simp only [inner_add_left, real_inner_smul_left] at he
    rw [real_inner_comm (x 3 - x 6) (x 4 - x 6),
      real_inner_comm (x 3 - x 6) (x 5 - x 6)] at he
    exact nonneg_of_mul_nonneg_right (he ▸ add_nonneg
      (mul_nonneg_of_nonpos_of_nonpos hq4.le hOB.1)
      (mul_nonneg_of_nonpos_of_nonpos h5 hOB.2.1)) hS
  have depth {i j : Fin 7} (h : ⟪x i, q⟫ ≤ ⟪x j, q⟫) : z i ≤ z j := by
    simpa only [z, ← real_inner_comm q, inner_sub_left, sub_le_sub_iff_right] using h
  have hd21 := depth hf.1
  have hd23 := depth hf.2.1
  have hd41 := depth hf.2.2.1
  have he1 : S * z 1 = N.s * z 4 + N.t * z 5 := by
    simpa only [inner_add_right, real_inner_smul_right, z] using
      congrArg (fun v : ℝ³ => ⟪q, v⟫) (nf29_q_coords N).2.1
  have he2 : S * z 2 = p * z 4 + N.D234 * z 5 + (S * N.h2) * z 3 := by
    have he : S • (x 2 - x 6) =
        p • (x 4 - x 6) + N.D234 • (x 5 - x 6) + (S * N.h2) • (x 3 - x 6) :=
      (nf29_q_coords N).2.2
    simpa only [inner_add_right, real_inner_smul_right, z] using
      congrArg (fun v : ℝ³ => ⟪q, v⟫) he
  have hl : (1 - N.t) * (-z 4) ≤ N.t * z 5 := by
    have hh := mul_le_mul_of_nonneg_left hd41 hS.le
    dsimp only [S, S_sp] at he1 hh
    nlinarith only [he1, hh]
  have compare {D p' : ℝ} (hD : 0 ≤ D) (hu : D * z 5 ≤ p' * (-z 4)) :
      D * (1 - N.t) - N.t * p' ≤ 0 := by
    have hc : (D * (1 - N.t) - N.t * p') * (-z 4) ≤ 0 := calc
      _ = D * ((1 - N.t) * (-z 4)) - N.t * (p' * (-z 4)) := by ring
      _ ≤ D * (N.t * z 5) - N.t * (D * z 5) :=
        sub_le_sub (mul_le_mul_of_nonneg_left hl hD) (mul_le_mul_of_nonneg_left hu N.ht.le)
      _ = 0 := by ring
    exact nonpos_of_mul_nonpos_left hc (neg_pos.mpr hz4)
  have hid : N.D234 * (1 - N.t) - N.t * p = S * (N.b2 + N.t * (N.h2 - 1)) := by
    dsimp only [S, p, S_sp, P2_sp, NF29.D234]
    ring
  constructor
  · by_cases hh : 1 ≤ N.h2
    · have hu : N.D234 * z 5 ≤ p * (-z 4) := by
        nlinarith only [he2, mul_le_mul_of_nonneg_left hd23 hS.le,
          mul_nonneg (mul_nonneg hS.le (sub_nonneg.mpr hh)) hz3]
      exact nonpos_of_mul_nonpos_right (hid ▸ compare N.d234.le hu) hS
    · exact add_nonpos N.hb2.le
        (mul_nonpos_of_nonneg_of_nonpos N.ht.le (sub_nonpos.mpr (le_of_not_ge hh)))
  · intro hD
    have hu : (N.D234 - N.t) * z 5 ≤ (p - N.s) * (-z 4) := by
      nlinarith only [he1, he2, mul_le_mul_of_nonneg_left hd21 hS.le,
        mul_nonneg (mul_nonneg hS.le N.hh2.le) hz3]
    have hid' : (N.D234 - N.t) * (1 - N.t) - N.t * (p - N.s) =
        S * (N.b2 + N.t * N.h2) := by
      calc
        _ = (N.D234 * (1 - N.t) - N.t * p) + N.t * S := by dsimp only [S, S_sp]; ring
        _ = _ := by rw [hid]; ring
    exact nonpos_of_mul_nonpos_right (hid' ▸ compare (sub_nonneg.mpr hD) hu) hS

end Minimality.H29
