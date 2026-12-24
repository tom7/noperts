module

public import MinimalityExtra.HubEdge
public import MinimalityExtra.Simplicial.Chain

/-!
# Type 30 with an angle of at most 90 degrees at the hub
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace Simplicial

open MinimalityExtra

/-- The faces of a solid of type 30 have outer normals. -/
theorem HasType.exists_isOuterNormal {k : Fin 5} {x : Fin 7 → ℝ³} (h : HasType k x)
    {f : Fin 7 × Fin 7 × Fin 7} (hf : f ∈ faces k) :
    ∃ m, IsOuterNormal x {f.1, f.2.1, f.2.2} m := by
  obtain ⟨φ, hφ⟩ := h.exists_affine hf
  refine ⟨(InnerProductSpace.toDual ℝ ℝ³).symm (LinearMap.toContinuousLinearMap φ.linear), ?_⟩
  have e : ∀ i j, ⟪(InnerProductSpace.toDual ℝ ℝ³).symm (LinearMap.toContinuousLinearMap φ.linear), x j⟫ -
      ⟪(InnerProductSpace.toDual ℝ ℝ³).symm (LinearMap.toContinuousLinearMap φ.linear), x i⟫ =
      φ (x j) - φ (x i) := by
    intro i j
    rw [← inner_sub_right, InnerProductSpace.toDual_symm_apply]
    simpa using φ.linear_apply_vsub (x j) (x i)
  intro i hi j
  have h1 := (hφ i).1 (by simpa using hi)
  have h2 := e i j
  exact ⟨fun hj => by have := (hφ j).1 (by simpa using hj); linarith,
    fun hj => by have := (hφ j).2 (by simpa using hj); linarith⟩

/-- **Type 30 with an angle of at most 90 degrees at the hub.** The hub is `0`, and `0 e` is one of its
three edges to the other corners of the tetrahedron. The caps `a` and `b` are at this edge and the third
cap is `p`. If the dihedral angle at `0 e` is at most 90 degrees, and no three vertices are in a plane
perpendicular to the plane of `0`, `e`, `p`, the solid is locally Rupert. -/
theorem isLocallyRupert_type30 {x : Fin 7 → ℝ³} (h : HasType 0 x) {e a b p : Fin 7}
    (he : (e, a, b, p) ∈ ({(1, 4, 6, 5), (2, 5, 4, 6), (3, 6, 5, 4)} : Finset (Fin 7 × Fin 7 × Fin 7 × Fin 7)))
    {m m' : ℝ³} (hm : IsOuterNormal x {0, e, a} m) (hm' : IsOuterNormal x {0, e, b} m')
    (hang : ⟪m, m'⟫ ≤ 0)
    (hgen : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → MinimalityExtra.det3 (x j - x i) (x k - x i)
      (MinimalityExtra.cross (x e - x 0) (x p - x 0)) ≠ 0) :
    IsLocallyRupert (univ.image x) := by
  have key : ∀ π : Equiv.Perm (Fin 7), π 0 = 0 → π 1 = e → π 4 = a → π 6 = b → π 5 = p →
      (∀ t ∈ ({{0, 4, 2}, {0, 2, 5}, {0, 5, 3}, {0, 3, 6}, {1, 2, 4}, {1, 3, 6}} : Finset (Finset (Fin 7))),
        ∃ f ∈ faces 0, t.map π.toEmbedding = {f.1, f.2.1, f.2.2}) →
      IsLocallyRupert (univ.image x) := by
    intro π h0 h1 h4 h6 h5 ht
    have tr : ∀ (t : Finset (Fin 7)) (l : ℝ³), IsOuterNormal x (t.map π.toEmbedding) l →
        IsOuterNormal (x ∘ π) t l := by
      intro t l hl i hi j
      have := hl (π i) (by simpa using hi) (π j)
      simpa using this
    have := rightHubEdgeIsLocallyRupert (x ∘ π) m m' (tr _ _ (by simpa [h0, h1, h4] using hm))
      (tr _ _ (by simpa [h0, h1, h6] using hm')) hang (fun t htt => ?_) (fun i j k h1' h2 h3 => ?_)
    · rwa [← image_image, image_univ_equiv] at this
    · obtain ⟨f, hf, hft⟩ := ht t htt
      obtain ⟨l, hl⟩ := h.exists_isOuterNormal hf
      exact ⟨l, tr _ _ (hft ▸ hl)⟩
    · simp only [Function.comp, h0, h1, h5]
      exact hgen _ _ _ (π.injective.ne h1') (π.injective.ne h2) (π.injective.ne h3)
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at he
  rcases he with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact key 1 rfl rfl rfl rfl rfl (by decide +kernel)
  · exact key ⟨![0, 2, 3, 1, 5, 6, 4], ![0, 3, 1, 2, 6, 4, 5], by decide, by decide⟩
      rfl rfl rfl rfl rfl (by decide +kernel)
  · exact key ⟨![0, 3, 1, 2, 6, 4, 5], ![0, 2, 3, 1, 5, 6, 4], by decide, by decide⟩
      rfl rfl rfl rfl rfl (by decide +kernel)

end Simplicial
