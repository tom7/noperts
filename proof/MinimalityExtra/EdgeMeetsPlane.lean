module

public import MinimalityExtra.EdgeMeetsPlanePerpendicular

/-!
# An edge that meets the plane of the other three corners of its shadow

Proofs of `EdgeThroughThePlaneOfItsShadowIsLocallyRupert` and `EdgeThroughThePlaneOfItsShadowByDeterminants`, and an example with seven points.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace EdgeMeetsPlane

open _root_.MinimalityExtra.LeverPentagon (S cramer4)
open _root_.MinimalityExtra.EdgeRow (outline_of_sign mem_plane)

/-- The theorem without the linear map. -/
theorem edge_id {n : ℕ} {x : Fin n → ℝ³} {a : ℝ³} {c : Fin 4 → Fin n} (hn : n ≤ 6) (hc : Function.Injective c) (h : HasOutline x (a - x (c 0)) c)
    (hs : (segment ℝ (x (c 0)) a ∩ affineSpan ℝ {x (c 1), x (c 2), x (c 3)}).Nonempty) : IsLocallyRupert (univ.image (Fin.cons a x : Fin (n + 1) → ℝ³)) := by
  by_contra hL
  obtain ⟨k1, k3⟩ := quadrilateralAtAnEdgeIsPerpendicular n x a c hc h hs hL
  exact hL (perpendicular hn hc h k1 k3)

end EdgeMeetsPlane

open EdgeMeetsPlane in
theorem edgeThroughThePlaneOfItsShadowIsLocallyRupert : EdgeThroughThePlaneOfItsShadowIsLocallyRupert := by
  intro n x a c hn hc h ⟨s, hs, hp⟩ L
  have e : (fun i => L ((Fin.cons a x : Fin (n + 1) → ℝ³) i)) = Fin.cons (L a) fun i => L (x i) := by
    funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
  rw [e]
  refine edge_id hn hc (by rw [← map_sub]; exact PairOfOutlines.outline_map L h) ⟨L s, ?_, ?_⟩
  · obtain ⟨r, t, r0, t0, rt, rfl⟩ := hs
    exact ⟨r, t, r0, t0, rt, by simp⟩
  · have := AffineSubspace.mem_map_of_mem (L : ℝ³ →ₗ[ℝ] ℝ³).toAffineMap hp
    rw [AffineSubspace.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton] at this
    exact this

open EdgeMeetsPlane LeverPentagon EdgeRow in
theorem edgeThroughThePlaneOfItsShadowByDeterminants : EdgeThroughThePlaneOfItsShadowByDeterminants := by
  intro n x a c σ hn hc h hp
  have g := h 1 (c 3) (hc.ne (by decide)) (hc.ne (by decide))
  rw [show (1 + 1 : Fin 4) = 2 from rfl] at g
  have g0 : det3 (x (c 1) - x (c 2)) (x (c 3) - x (c 2)) (a - x (c 0)) ≠ 0 := fun e => by
    have k : det3 (x (c 2) - x (c 1)) (x (c 3) - x (c 1)) (a - x (c 0)) = - det3 (x (c 1) - x (c 2)) (x (c 3) - x (c 2)) (a - x (c 0)) := by simp only [det3, PiLp.sub_apply]; ring
    rw [k, e] at g; simp at g
  have d0 : a - x (c 0) ≠ 0 := fun e => g0 (by rw [e]; simp [det3])
  refine edgeThroughThePlaneOfItsShadowIsLocallyRupert n x a c hn hc (outline_of_sign (σ := σ) d0 fun i j j1 j2 => h i j j1 j2) ?_
  obtain ⟨B, hB⟩ : ∃ B, B = x (c 1) - x (c 2) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = x (c 3) - x (c 2) := ⟨_, rfl⟩
  rw [← hB, ← hE] at hp g0
  have lin : det3 B E (a - x (c 2)) = det3 B E (x (c 0) - x (c 2)) + det3 B E (a - x (c 0)) := by simp only [det3, PiLp.sub_apply]; ring
  obtain ⟨u, hu⟩ : ∃ u, u = det3 B E (x (c 0) - x (c 2)) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = det3 B E (a - x (c 0)) := ⟨_, rfl⟩
  rw [lin, ← hu, ← hv] at hp
  rw [← hv] at g0
  -- the point of the edge in the plane
  obtain ⟨t, ht⟩ : ∃ t, t = -u / v := ⟨_, rfl⟩
  have tv : t * v = -u := by rw [ht, div_mul_cancel₀ _ g0]
  have vv : 0 < v * v := mul_self_pos.2 g0
  have t0 : 0 ≤ t ∧ t ≤ 1 := by
    have k : (v * v) * (t * (1 - t)) = -(u * (u + v)) := by linear_combination (v - t * v + u) * tv
    have k' : 0 ≤ t * (1 - t) := le_of_mul_le_mul_left (by rw [k, mul_zero]; linarith) vv
    constructor <;> nlinarith
  obtain ⟨s, hs⟩ : ∃ s, s = (1 - t) • x (c 0) + t • a := ⟨_, rfl⟩
  have z : det3 B E (s - x (c 2)) = 0 := by
    have : det3 B E (s - x (c 2)) = det3 B E (x (c 0) - x (c 2)) + t * det3 B E (a - x (c 0)) := by rw [hs]; simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, ← hu, ← hv, tv]; ring
  refine ⟨s, ⟨1 - t, t, by linarith, t0.1, by ring, hs.symm⟩, ?_⟩
  have cr := cramer4 B E (s - x (c 2)) (a - x (c 0))
  rw [z, zero_smul, ← hv] at cr
  obtain ⟨β, hβ⟩ : ∃ β, β = -(v⁻¹ * det3 E (s - x (c 2)) (a - x (c 0))) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = -(v⁻¹ * det3 (s - x (c 2)) B (a - x (c 0))) := ⟨_, rfl⟩
  have eq : s - x (c 2) = β • B + δ • E := by
    have k := congrArg (fun y => v⁻¹ • y) cr
    simp only [smul_add, smul_smul, inv_mul_cancel₀ g0, one_smul, smul_zero] at k
    rw [hβ, hδ, neg_smul, neg_smul, ← sub_eq_zero, ← k]; abel
  refine mem_plane (β := β) (γ := 1 - β - δ) (δ := δ) (by ring) ?_
  rw [← sub_add_cancel s (x (c 2)), eq, hB, hE]; module

namespace EdgeMeetsPlane

/-- The example of the docstring, with seven points. -/
theorem example_isLocallyRupert (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L ((Fin.cons (pt 0 0 10) ![pt 0 0 (-20), pt 5 (-4) 0, pt 10 0 0, pt 5 4 0, pt 5 1 20, pt 5 (-1) 20] : Fin 7 → ℝ³) i)) := by
  refine edgeThroughThePlaneOfItsShadowByDeterminants 6 _ _ ![0, 1, 2, 3] 1 le_rfl (by decide) (fun i j => ?_) ?_ L
  · fin_cases i <;> fin_cases j <;> simp [det3, pt] <;> norm_num
  · simp [det3, pt]; norm_num

end EdgeMeetsPlane

end MinimalityExtra
