module

public import Simplicial.Types
public import MinimalityExtra.TetrahedronChain

@[expose] public section

/-!
# The types that are chains of tetrahedra

Types 31 and 32 are chains of four tetrahedra, so their solids have a triangular shadow
(`MinimalityExtra.tetrahedronChainHasTriangularShadow`). `OrientedFaces.hasTriangularShadow` reduces
this to a finite check: The triangles that belong to exactly one tetrahedron are listed faces.
-/

open scoped RealInnerProductSpace
open Minimality Finset MinimalityExtra

namespace Simplicial

/-- A listed face is the zero set of an affine function that is negative at the other vertices. -/
theorem OrientedFaces.exists_affine {k : Fin 5} {x : Fin 7 → ℝ³} (h : OrientedFaces k x)
    {f : Fin 7 × Fin 7 × Fin 7} (hf : f ∈ faces k) : ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i,
      (i = f.1 ∨ i = f.2.1 ∨ i = f.2.2 → φ (x i) = 0) ∧
      (¬ (i = f.1 ∨ i = f.2.1 ∨ i = f.2.2) → φ (x i) < 0) := by
  set M := Minimality.cross (x f.2.1 - x f.1) (x f.2.2 - x f.1) with hM
  refine ⟨(-(innerSL ℝ M).toLinearMap).toAffineMap + AffineMap.const ℝ ℝ³ ⟪M, x f.1⟫, fun i => ?_⟩
  have e : ((-(innerSL ℝ M).toLinearMap).toAffineMap + AffineMap.const ℝ ℝ³ ⟪M, x f.1⟫) (x i) =
      -Minimality.det3 (x f.2.1 - x f.1) (x f.2.2 - x f.1) (x i - x f.1) := by
    rw [Minimality.det3, ← hM, inner_sub_right]
    simp; ring
  rw [e]
  constructor
  · rintro (rfl | rfl | rfl) <;> simp only [Minimality.det3_expand] <;> simp <;> ring
  · intro hi
    simp only [not_or] at hi
    exact neg_neg_of_pos (h f hf i hi.1 hi.2.1 hi.2.2)

/-- If the faces of a type are the triangles that belong to exactly one tetrahedron of the chain
`T 0, …, T 3`, then every solid of this type has a triangular shadow. -/
theorem OrientedFaces.hasTriangularShadow {k : Fin 5} {x : Fin 7 → ℝ³} (h : OrientedFaces k x)
    (T : ℕ → Finset ℕ) (h0 : T 0 = {0, 1, 2, 3})
    (hT : ∀ j < 3, ∃ d ∈ T j, d ≠ j + 3 ∧ T (j + 1) = insert (j + 4) ((T j).erase d))
    (hsub : ∀ j < 4, T j ⊆ range 7)
    (hf : ∀ t ∈ (range 7).powersetCard 3, ((range 4).filter (t ⊆ T ·)).card = 1 →
      ∃ f ∈ faces k, t = {f.1.val, f.2.1.val, f.2.2.val}) :
    HasTriangularShadow (univ.image x) := by
  have key := tetrahedronChainHasTriangularShadow 7 (fun i => if h : i < 7 then x ⟨i, h⟩ else 0) T
    ⟨by omega, h0, fun j hj => hT j (by omega), fun t hc ⟨j, ⟨hj, ht⟩, hu⟩ => ?_⟩
  · convert key using 1
    ext v
    simp only [mem_image, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, i.2, by simp⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, by simp [hi]⟩
  · obtain ⟨f, hf, rfl⟩ := hf t (mem_powersetCard.2 ⟨ht.trans (hsub j (by omega)), hc⟩)
      (card_eq_one.2 ⟨j, by
        ext i; simp only [mem_filter, mem_range, mem_singleton]
        exact ⟨fun hi => hu i ⟨by omega, hi.2⟩, by rintro rfl; exact ⟨by omega, ht⟩⟩⟩)
    obtain ⟨φ, hφ⟩ := h.exists_affine hf
    refine ⟨φ, fun i hi => ?_⟩
    have := hφ ⟨i, hi⟩
    simpa only [hi, dite_true, mem_insert, mem_singleton, Fin.ext_iff] using this

end Simplicial

end
