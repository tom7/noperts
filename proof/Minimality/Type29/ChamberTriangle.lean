module

public import Minimality.Type29.ChamberNegative

@[expose] public section

/-! The 012 × 234 view with triangular silhouette 023. -/

set_option autoImplicit false
open Finset Filter
open scoped RealInnerProductSpace Topology
open Minimality.GenQuad Minimality.H21 Minimality.H29S Minimality.LexCell

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- A ray tangent to both 012 and 234, oriented toward the triangle cell. -/
noncomputable def chamber023TriangleView (N : NF29 x) : ℝ³ :=
  let F := s0x_fac29 N.facets
  (-F.f 6 (x 0)) • (x 1 - x 2) + F.f 6 (x 1) • (x 0 - x 2)

/-- The strict facings away from the two defining tangent facets. -/
def Chamber023Triangle (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  let q := chamber023TriangleView N
  (∀ i ∈ ({1, 3, 4, 5, 7, 8} : Finset (Fin 9)), 0 < ⟪F.N i, q⟫) ∧
    ⟪F.N 2, q⟫ < 0

private def triangle023 : ZMod 3 → Fin 7 := ![0, 2, 3]

/-- A tilt towards both tangent facets leaves only 023 on the back,
so the triangular silhouette works for every metric. -/
theorem isRupert_of_chamber023Triangle (N : NF29 x) (h : Chamber023Triangle N) :
    IsRupert (univ.image x) := by
  let F := s0x_fac29 N.facets
  let q := chamber023TriangleView N
  let tilt : ℝ³ := x 2 - x 5
  let U : Finset (Fin 9) := {0, 1, 3, 4, 5, 6, 7, 8}
  let Dn : Finset (Fin 9) := {2}
  have hz0 : ⟪F.N 0, q⟫ = 0 := by
    dsimp only [q, chamber023TriangleView]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ← F.hN 0, ← F.hN 0,
      F.zero 0 1 (by decide), F.zero 0 2 (by decide), F.zero 0 0 (by decide)]
    ring
  have hz6 : ⟪F.N 6, q⟫ = 0 := by
    dsimp only [q, chamber023TriangleView]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ← F.hN 6, ← F.hN 6,
      F.zero 6 2 (by decide)]
    ring
  have ht (i : Fin 9) (hi : i = 0 ∨ i = 6) : 0 < ⟪F.N i, tilt⟫ := by
    have hi2 : 2 ∈ s0x_S29 i := by rcases hi with rfl | rfl <;> decide
    have hi5 : 5 ∉ s0x_S29 i := by rcases hi with rfl | rfl <;> decide
    change 0 < ⟪F.N i, x 2 - x 5⟫
    rw [← F.hN i, F.zero i 2 hi2, zero_sub, neg_pos]
    exact F.neg i 5 hi5
  have hup (i : Fin 9) (hi : i ∈ U) : LexPos3 ⟪F.N i, q⟫ ⟪F.N i, tilt⟫ 0 := by
    by_cases he : i = 0 ∨ i = 6
    · exact Or.inr ⟨he.elim (fun hi => hi ▸ hz0) (fun hi => hi ▸ hz6), Or.inl (ht i he)⟩
    · apply Or.inl (h.1 i ?_)
      simp only [U, mem_insert, mem_singleton] at hi ⊢
      tauto
  have hdown (i : Fin 9) (hi : i ∈ Dn) : ⟪F.N i, q⟫ < 0 := by
    have he : i = 2 := mem_singleton.mp hi
    simpa only [he] using h.2
  have hq : q ≠ 0 := by
    intro he
    have hn := hdown 2 (by decide)
    rw [he, inner_zero_right] at hn
    exact (lt_irrefl 0) hn
  have hweak : CellLe F U Dn q := by
    refine ⟨fun i hi => ?_, fun i hi => (hdown i hi).le⟩
    rcases hup i hi with hp | ⟨he, _⟩
    · exact hp.le
    · exact he.ge
  have hcell : ∀ᶠ e in 𝓝[>] (0 : ℝ), CellAt F U Dn (q + e • tilt) := by
    refine (Filter.eventually_all_finset U |>.2 fun i hi => ?_).and
      (Filter.eventually_all_finset Dn |>.2 fun i hi => ?_)
    · filter_upwards [ev_lexPos3 (hup i hi)] with e he
      simpa only [inner_add_right, real_inner_smul_right, mul_zero, add_zero] using he
    · filter_upwards [ev_lexPos3 (Or.inl (neg_pos.mpr (hdown i hi)) :
          LexPos3 (-⟪F.N i, q⟫) (-⟪F.N i, tilt⟫) 0)] with e he
      rw [inner_add_right, real_inner_smul_right]
      linarith only [he]
  obtain ⟨e, he⟩ := hcell.exists
  obtain ⟨D⟩ := silL_of_cell F (c := triangle023) (by decide) hweak he
  exact s0x_sil_isRupert_lex le_rfl N.inj (by decide) hq D (by
    intro _ b c d hb hbc hcd hd
    omega)

end Minimality.H29

end
