module

public import Minimality.Type29.ChamberFifthRay
public import Minimality.SixClass
public import Minimality.GenericCollar

@[expose] public section

/-! A uniform Rupert neighborhood of the collapsed Type 29 cap. -/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Minimality.NF29 Minimality.H29K1

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- The hull of the six vertices before the cap at 6 is added. -/
def fifthEdgeBaseHull (x : Fin 7 → ℝ³) : Set ℝ³ :=
  convexHull ℝ (x '' {i | i ≠ 6})

/-- The six-vertex base is a solid Rupert polytope. -/
theorem fifthEdgeBaseHull_rupert (N : NF29 x) : IsRupertSet (fifthEdgeBaseHull x) := by
  classical
  let S : Finset (Fin 7) := Finset.univ.erase 6
  let V := S.image x
  have hV : (↑V : Set ℝ³) = x '' {i | i ≠ 6} := by
    ext p
    simp [V, S]
  have hcard : V.card ≤ 6 := (Finset.card_image_le (s := S)).trans (by decide)
  have hdet : det3 (x 4 - x 1) (x 5 - x 1) (x 3 - x 1) ≠ 0 := by
    have h4 : x 4 - x 1 = N.E₁ := by nf29_vec N
    have h5 : x 5 - x 1 = N.E₂ := by nf29_vec N
    have h3 : x 3 - x 1 = -N.E₃ := by nf29_vec N
    rw [h4, h5, h3]
    have h : det3 N.E₁ N.E₂ (-N.E₃) = -(det3 N.E₁ N.E₂ N.E₃) := by
      simp only [det3_expand, PiLp.neg_apply]
      ring
    rw [h]
    exact neg_ne_zero.mpr N.hD
  have hind := affineIndependent_of_det3 hdet
  have hsub : ({x 1, x 4, x 5, x 3} : Set ℝ³) ⊆ (↑V : Set ℝ³) := by
    rw [hV]
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [⟨1, by decide, rfl⟩, ⟨4, by decide, rfl⟩, ⟨5, by decide, rfl⟩, ⟨3, by decide, rfl⟩]
  have hint := (not_coplanar_iff_interior_convexHull_nonempty (↑V : Set ℝ³)).mp
    (fun hc => not_coplanar_of_affineIndependent hind (hc.subset hsub))
  rw [fifthEdgeBaseHull, ← hV]
  exact (rupert_iff_rupert_set V).1 (Minimality.isRupert_of_card_le_six V hcard hint)

/-- A single shadow of the six-vertex base accommodates every cap
vertex in a uniform neighborhood of the whole base hull. -/
theorem fifthEdge_base_cap_collar (N : NF29 x) :
    ∃ ε > 0, ∀ y : ℝ³, (∃ p ∈ fifthEdgeBaseHull x, dist y p < ε) →
      IsRupertPair (convexHull ℝ (Set.range (Function.update x 6 y))) (fifthEdgeBaseHull x) := by
  have hcompact : IsCompact (fifthEdgeBaseHull x) :=
    ((Set.toFinite {i : Fin 7 | i ≠ 6}).image x).isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨ε, hε, hcol⟩ := Minimality.GenericCollar.exists_collar_convexHull hcompact
    (convex_convexHull ℝ _) (fifthEdgeBaseHull_rupert N)
  refine ⟨ε, hε, fun y hy => hcol _ ?_⟩
  rintro _ ⟨i, rfl⟩
  by_cases hi : i = 6
  · subst i
    rw [Function.update_self]
    exact hy
  · rw [Function.update_of_ne hi]
    exact ⟨x i, subset_convexHull ℝ _ ⟨i, hi, rfl⟩, by simpa using hε⟩

/-- The capped hull's inner shadow fits into a shadow of just the
six fixed vertices. -/
def FifthEdgeBaseCapFit (x : Fin 7 → ℝ³) : Prop :=
  IsRupertPair (convexHull ℝ (Set.range x)) (fifthEdgeBaseHull x)

theorem rupert_of_fifthEdge_base_cap_fit (h : FifthEdgeBaseCapFit x) :
    IsRupert (Finset.univ.image x) := by
  classical
  have hrange : (↑(Finset.univ.image x) : Set ℝ³) = Set.range x := by
    ext p
    simp
  apply (rupert_iff_rupert_set _).2
  rw [hrange]
  have hout : fifthEdgeBaseHull x ⊆ convexHull ℝ (Set.range x) :=
    convexHull_mono fun _ ⟨i, _, hp⟩ => ⟨i, hp⟩
  obtain ⟨R, hR, d, Q, hQ, hf⟩ := h
  refine ⟨R, hR, d, Q, hQ, ?_⟩
  exact hf.trans (interior_mono (Set.image_mono hout))

end Minimality.H29

end
