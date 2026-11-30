module

public import Minimality.Type29ChamberFacings

@[expose] public section

/-! The Q ray with negative transverse coefficients and triangular rim 124. -/

set_option autoImplicit false
open Finset Filter
open scoped RealInnerProductSpace Topology
open Minimality.GenQuad Minimality.H21 Minimality.H29S Minimality.NF29 Minimality.LexCell

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

private def negQRim : ZMod 3 → Fin 7 := ![1, 2, 4]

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
  have htie (i : Fin 9) (j k : Fin 7) (hj : j ∈ s0x_S29 i) (hk : k ∈ s0x_S29 i) :
      ⟪F.N i, x j - x k⟫ = 0 := by
    rw [← F.hN i, F.zero i j hj, F.zero i k hk, sub_self]
  have hqzero : ⟪F.N 0, q⟫ = 0 ∧ ⟪F.N 5, q⟫ = 0 := by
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
  have htilt (i : Fin 9) (hi : i = 0 ∨ i = 5) : 0 < ⟪F.N i, tilt⟫ := by
    have hi1 : 1 ∈ s0x_S29 i := by rcases hi with rfl | rfl <;> decide
    have hi3 : 3 ∉ s0x_S29 i := by rcases hi with rfl | rfl <;> decide
    change 0 < ⟪F.N i, x 1 - x 3⟫
    rw [← F.hN i, F.zero i 1 hi1, zero_sub, neg_pos]
    exact F.neg i 3 hi3
  have hUp (i : Fin 9) (hi : i ∈ U) :
      LexPos3 ⟪F.N i, q⟫ ⟪F.N i, tilt⟫ 0 := by
    simp only [U, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨hqzero.1, Or.inl (htilt 0 (Or.inl rfl))⟩
    · exact Or.inl (hu 1 (by decide))
    · exact Or.inl (hu 2 (by decide))
    · exact Or.inl (hu 3 (by decide))
    · exact Or.inr ⟨hqzero.2, Or.inl (htilt 5 (Or.inr rfl))⟩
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

end Minimality.H29
