module

public import Minimality.Type29.ChamberNegative

@[expose] public section

/-! The 015 × 023 tangent view with triangular silhouettes 035 and 012. -/

set_option autoImplicit false
open Finset Filter
open scoped RealInnerProductSpace Topology
open Minimality.GenQuad Minimality.H21 Minimality.H29S Minimality.LexCell

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- A ray tangent to 015 and 023, with a fixed orientation in the normal form. -/
noncomputable def chamber015023TriangleView (N : NF29 x) : ℝ³ :=
  let F := s0x_fac29 N.facets
  (F.f 2 (x 5) - F.f 2 (x 1)) • (x 0 - x 1) +
    F.f 2 (x 1) • (x 5 - x 1)

/-- The two strict facing patterns of the 015 × 023 triangle census. -/
def Chamber015023Triangle (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  let q := chamber015023TriangleView N
  ((∀ i ∈ ({0, 4, 5, 6, 7, 8} : Finset (Fin 9)), 0 < ⟪F.N i, q⟫) ∧
      ⟪F.N 3, q⟫ < 0) ∨
    ((∀ i ∈ ({3, 4, 5, 6, 7, 8} : Finset (Fin 9)), ⟪F.N i, q⟫ < 0) ∧
      0 < ⟪F.N 0, q⟫)

private theorem triangle015_of_facings (N : NF29 x) (q : ℝ³)
    (c : ZMod 3 → Fin 7) (hc : Function.Injective c) (U Dn : Finset (Fin 9))
    (hcyc : S0xCycUD s0x_S29 c U Dn)
    (k : Fin 9) (hk : k ∈ Dn)
    (hz1 : ⟪(s0x_fac29 N.facets).N 1, q⟫ = 0)
    (hz2 : ⟪(s0x_fac29 N.facets).N 2, q⟫ = 0)
    (hpos : ∀ i ∈ U, i ≠ 1 → i ≠ 2 → 0 < ⟪(s0x_fac29 N.facets).N i, q⟫)
    (hdown : ∀ i ∈ Dn, ⟪(s0x_fac29 N.facets).N i, q⟫ < 0) :
    IsRupert (univ.image x) := by
  let F := s0x_fac29 N.facets
  let tilt : ℝ³ := x 0 - x 6
  have ht (i : Fin 9) (hi : i = 1 ∨ i = 2) : 0 < ⟪F.N i, tilt⟫ := by
    have hi0 : 0 ∈ s0x_S29 i := by rcases hi with rfl | rfl <;> decide
    have hi6 : 6 ∉ s0x_S29 i := by rcases hi with rfl | rfl <;> decide
    change 0 < ⟪F.N i, x 0 - x 6⟫
    rw [← F.hN i, F.zero i 0 hi0, zero_sub, neg_pos]
    exact F.neg i 6 hi6
  have hup (i : Fin 9) (hi : i ∈ U) :
      LexPos3 ⟪F.N i, q⟫ ⟪F.N i, tilt⟫ 0 := by
    by_cases he : i = 1 ∨ i = 2
    · exact Or.inr ⟨he.elim (fun hi => hi ▸ hz1) (fun hi => hi ▸ hz2), Or.inl (ht i he)⟩
    · exact Or.inl (hpos i hi (fun h => he (Or.inl h)) (fun h => he (Or.inr h)))
  have hq : q ≠ 0 := by
    intro he
    have hn := hdown k hk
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
  obtain ⟨D⟩ := silL_of_cell F hcyc hweak he
  exact s0x_sil_isRupert_lex le_rfl N.inj hc hq D (by
    intro _ b c d hb hbc hcd hd
    omega)

private def rim035 : ZMod 3 → Fin 7 := ![0, 3, 5]
private def rim012 : ZMod 3 → Fin 7 := ![0, 1, 2]

/-- Tilt both tangent facets forward. In either facing pattern a single
facet sits on the back and gives a triangular silhouette. -/
theorem isRupert_of_chamber015023Triangle (N : NF29 x)
    (h : Chamber015023Triangle N) : IsRupert (univ.image x) := by
  let F := s0x_fac29 N.facets
  let q := chamber015023TriangleView N
  have hz1 : ⟪F.N 1, q⟫ = 0 := by
    dsimp only [q, chamber015023TriangleView]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      ← F.hN 1, ← F.hN 1,
      F.zero 1 0 (by decide), F.zero 1 1 (by decide),
      F.zero 1 5 (by decide)]
    ring
  have hz2 : ⟪F.N 2, q⟫ = 0 := by
    dsimp only [q, chamber015023TriangleView]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      ← F.hN 2, ← F.hN 2,
      F.zero 2 0 (by decide)]
    ring
  rcases h with h | h
  · refine triangle015_of_facings N q rim035 (by decide) {0, 1, 2, 4, 5, 6, 7, 8} {3}
      (by decide) 3 (by decide) hz1 hz2 ?_ ?_
    · intro i hi h1 h2
      apply h.1 i
      simp only [mem_insert, mem_singleton] at hi ⊢
      tauto
    · intro i hi
      rw [mem_singleton.mp hi]
      exact h.2
  · refine triangle015_of_facings N (-q) rim012 (by decide) {1, 2, 3, 4, 5, 6, 7, 8} {0}
      (by decide) 0 (by decide) ?_ ?_ ?_ ?_
    · change ⟪F.N 1, -q⟫ = 0
      rw [inner_neg_right, hz1, neg_zero]
    · change ⟪F.N 2, -q⟫ = 0
      rw [inner_neg_right, hz2, neg_zero]
    · intro i hi h1 h2
      rw [inner_neg_right]
      apply neg_pos.mpr (h.1 i ?_)
      simp only [mem_insert, mem_singleton] at hi ⊢
      tauto
    · intro i hi
      rw [mem_singleton.mp hi, inner_neg_right]
      exact neg_neg_of_pos h.2

end Minimality.H29

end
