module

public import Minimality.Type29ChamberFacings

@[expose] public section

/-! The triangular and quadrilateral rims on the negative second-axis ray. -/

set_option autoImplicit false
open Finset Filter
open scoped RealInnerProductSpace Topology
open Minimality.GenQuad Minimality.H21 Minimality.H29S Minimality.NF29 Minimality.LexCell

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

theorem chamberNegative_failure_of_not_lexAny (N : NF29 x)
    (h02 : N.h0 < N.h2) (h5 : chamberQAxis5 N < 0)
    (hf : N.b2 * N.P4 + (N.a2 + N.h2 - 1) * N.P5 ≤ 0)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) : ChamberNegativeFailure N := by
  let F := s0x_fac29 N.facets
  let q := chamberQView N
  let tilt := x 1 - x 3
  have h4 : chamberQAxis4 N < 0 := lt_of_not_ge fun h =>
    (not_lt_of_ge (chamberQAxis5_pos_of_axis4_nonneg N h).le) h5
  obtain ⟨hu, h124⟩ := chamberQ_base_facings N h02
  obtain ⟨hz0, hz5⟩ := chamberQ_tangent N
  obtain ⟨ht0, ht5⟩ := chamberQOther_tilt_signs N
  have h346 : 0 < ⟪F.N 7, q⟫ := by
    rw [chamberQ_facing346 N]
    exact mul_pos (neg_pos.mpr h5) (sq_pos_of_ne_zero N.hD)
  have hq : q ≠ 0 := by
    intro he
    rw [he, inner_zero_right] at h346
    exact (lt_irrefl 0) h346
  by_contra h
  apply hn
  refine lexAny_of_clauses F (le_refl 4) (c := negQQuadRim) (by decide)
    (U := {0, 1, 2, 3, 5, 7, 8}) (Dn := {4, 6}) (by decide) q tilt 0 ?_ ?_ ?_
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨hz0, Or.inl ht0⟩
    · exact Or.inl (hu 1 (by decide))
    · exact Or.inl (hu 2 (by decide))
    · exact Or.inl (hu 3 (by decide))
    · exact Or.inr ⟨hz5, Or.inl ht5⟩
    · exact Or.inl h346
    · apply Or.inl
      rw [chamberQ_facing356 N]
      exact mul_pos (neg_pos.mpr h4) (sq_pos_of_ne_zero N.hD)
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Or.inl (neg_pos.mpr h124)
    · have h234 : ⟪F.N 6, q⟫ ≤ 0 := by
        rw [chamberQ_facing234 N]
        exact mul_nonpos_of_nonpos_of_nonneg hf (sq_nonneg _)
      rcases h234.eq_or_lt with he | hl
      · refine Or.inr ⟨by rw [he, neg_zero], Or.inl (neg_pos.mpr ?_)⟩
        dsimp only [tilt]
        rw [← F.hN 6, F.zero 6 3 (by decide), sub_zero]
        exact F.neg 6 1 (by decide)
      · exact Or.inl (neg_pos.mpr hl)
  · exact clauses_four (p := fun i => x (negQQuadRim i))
      (lexClause_of_notM h) (lexClause_of_frontOf hq (chamberQ_front13_of_facing N hf))

/-- The four-rim obstruction forces a negative fourth depth, and a
positive fifth depth when t < 1. -/
theorem ChamberNegativeFailure.transverse (N : NF29 x)
    (h5 : chamberQAxis5 N < 0) (hf : ChamberNegativeFailure N) :
    ⟪chamberQView N, x 4 - x 6⟫ < 0 ∧
      (N.t < 1 → 0 < ⟪chamberQView N, x 5 - x 6⟫) := by
  let q := chamberQView N
  let S := S_sp N.s N.t
  have hS : 0 < S := sub_pos.mpr N.hst
  have hq : q ≠ 0 := by
    intro he
    have h346 := chamberQ_facing346 N
    change ⟪(s0x_fac29 N.facets).N 7, q⟫ = _ at h346
    rw [he, inner_zero_right] at h346
    exact (ne_of_gt (mul_pos (neg_pos.mpr h5) (sq_pos_of_ne_zero N.hD))) h346.symm
  have h41 := hf.2.2.1
  change ⟪x 4, q⟫ ≤ ⟪x 1, q⟫ at h41
  have hd : S • (x 1 - x 4) =
      (1 - N.t) • (x 4 - x 6) + N.t • (x 5 - x 6) := by
    have h1 := (nf29_q_coords N).2.1
    calc
      _ = S • (x 1 - x 6) - S • (x 4 - x 6) := by module
      _ = _ := by
        change S_sp N.s N.t • (x 1 - x 6) - _ = _
        rw [h1]
        dsimp [S, S_sp]
        module
  have he := congrArg (fun v : ℝ³ => ⟪q, v⟫) hd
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
        by linarith only [mul_nonpos_of_nonpos_of_nonneg h5.le hlin]
      _ = (S * N.P5) * (-⟪q, x 4 - x 6⟫) := by
        rw [hself, ← neg_neg (S * N.P5), ← hdet]
        ring
  have h4 := neg_pos.mp (pos_of_mul_pos_right hpos (mul_pos hS hP5).le)
  refine ⟨h4, fun ht => ?_⟩
  have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr ht) h4
  exact pos_of_mul_pos_right (by linarith only [hlin, hneg]) N.ht.le

end Minimality.H29
