module

public import MinimalityExtra.AcuteCorner
public import MinimalityExtra.Simplicial.Types

@[expose] public section

/-!
# The angles at the apex of a type 34 solid

A solid of type 34 is an octahedron with a cap `6` on the face `012`; the vertex opposite to `k` in the
octahedron is `k + 3`. The vertex `6` has degree 3. So the acute corner theorem applies: If the
shadow along an edge `6k` is a quadrilateral with the corner `k + 3` opposite to `6`, and the solid is not
locally Rupert, then this edge makes no acute angle with the two other edges at `6`. In the Septopert,
all three angles at `6` are right angles.
-/

open scoped RealInnerProductSpace
open Finset Minimality

namespace Simplicial

/-- The shadow of `x` along the edge from `6` to `k` is the convex quadrilateral `6`, `k + 2`, `k + 3`,
`k + 1` (the outer two are the other neighbors of `6`, with numbers mod 3). The two other vertices project
into the interior, or lie below the corner `k + 3` or below one of the two sides at this corner, where up
is the direction from `6` to `k`. -/
def ApexShadowIsQuadrilateral (x : Fin 7 → ℝ³) (k : Fin 3) : Prop :=
  let a : Fin 3 → ℝ³ := ![x 0, x 1, x 2]
  let b : Fin 3 → ℝ³ := ![x 3, x 4, x 5]
  let u := a k - x 6
  (∃ y ∈ openSegment ℝ (x 6) (b k), ∃ t : ℝ, y - t • u ∈ openSegment ℝ (a (k + 2)) (a (k + 1))) ∧
    ∀ i, i ≠ k →
      (∃ t : ℝ, b i + t • u ∈ intrinsicInterior ℝ (convexHull ℝ {x 6, a (k + 2), b k, a (k + 1)})) ∨
      (∃ t : ℝ, 0 < t ∧ b i + t • u ∈
        {b k} ∪ openSegment ℝ (a (k + 2)) (b k) ∪ openSegment ℝ (b k) (a (k + 1)))

/-- If the diagonals `cq` and `pr` cross in the shadow along `u`, and `q` and `u` are on the same side of
the plane `cpr`, then `cq` is above `pr` at the crossing. -/
theorem crossing_nonneg {c p q r u : ℝ³} (hu : 0 < det3 (p - c) (r - c) u)
    (hq : 0 < det3 (p - c) (r - c) (q - c))
    (h : ∃ y ∈ openSegment ℝ c q, ∃ t : ℝ, y - t • u ∈ openSegment ℝ p r) :
    ∃ y ∈ openSegment ℝ c q, ∃ t : ℝ, 0 ≤ t ∧ y - t • u ∈ openSegment ℝ p r := by
  obtain ⟨_, ⟨l', l, hl', hl, hll, rfl⟩, t, m', m, hm', hm, hmm, e⟩ := h
  refine ⟨_, ⟨l', l, hl', hl, hll, rfl⟩, t, ?_, m', m, hm', hm, hmm, e⟩
  have e' : l • (q - c) = m' • (p - c) + m • (r - c) + t • u := by
    rw [show l' = 1 - l by linarith, show m' = 1 - m by linarith] at e
    rw [show m' = 1 - m by linarith]
    linear_combination (norm := module) -e
  have h1 : l * det3 (p - c) (r - c) (q - c) = t * det3 (p - c) (r - c) u := by
    have h2 : det3 (p - c) (r - c) (l • (q - c)) = t * det3 (p - c) (r - c) u := by
      rw [e']; simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [← h2]; simp only [det3, real_inner_smul_right]
  exact (pos_of_mul_pos_left (h1 ▸ mul_pos hl hq) hu.le).le

/-- **The angles at the apex of type 34.** If a solid of type 34 is not locally Rupert and its shadow
along the edge `6k` is the quadrilateral of `ApexShadowIsQuadrilateral`, then this edge makes no acute angle
with the other edges at `6`. -/
theorem not_acute_type34 {x : Fin 7 → ℝ³} (h : OrientedFaces 4 x)
    (hN : ¬ IsLocallyRupert (univ.image x)) {k : Fin 3} (hS : ApexShadowIsQuadrilateral x k) :
    ∀ i, i ≠ k → ⟪(![x 0, x 1, x 2] : Fin 3 → ℝ³) i - x 6, (![x 0, x 1, x 2] : Fin 3 → ℝ³) k - x 6⟫ ≤ 0 := by
  -- the determinants at the three faces of the apex
  have D1 : ∀ l, l ≠ 0 → l ≠ 6 → l ≠ 1 → 0 < det3 (x 1 - x 6) (x 0 - x 6) (x l - x 6) := by
    intro l h1 h2 h3
    have := h (0, 6, 1) (by decide) l h1 h2 h3
    have e : det4 (x 0) (x 6) (x 1) (x l) = det3 (x 1 - x 6) (x 0 - x 6) (x l - x 6) := by
      change det3 _ _ _ = _
      simp only [det3_expand, PiLp.sub_apply]; ring
    rwa [← e]
  have D2 : ∀ l, l ≠ 1 → l ≠ 6 → l ≠ 2 → 0 < det3 (x 2 - x 6) (x 1 - x 6) (x l - x 6) := by
    intro l h1 h2 h3
    have := h (1, 6, 2) (by decide) l h1 h2 h3
    have e : det4 (x 1) (x 6) (x 2) (x l) = det3 (x 2 - x 6) (x 1 - x 6) (x l - x 6) := by
      change det3 _ _ _ = _
      simp only [det3_expand, PiLp.sub_apply]; ring
    rwa [← e]
  have D3 : ∀ l, l ≠ 0 → l ≠ 2 → l ≠ 6 → 0 < det3 (x 0 - x 6) (x 2 - x 6) (x l - x 6) := by
    intro l h1 h2 h3
    have := h (0, 2, 6) (by decide) l h1 h2 h3
    have e : det4 (x 0) (x 2) (x 6) (x l) = det3 (x 0 - x 6) (x 2 - x 6) (x l - x 6) := by
      change det3 _ _ _ = _
      simp only [det3_expand, PiLp.sub_apply]; ring
    rwa [← e]
  have key : ∀ {d p q r : Fin 7} {s t : Fin 7}, 0 < det3 (x p - x 6) (x r - x 6) (x d - x 6) →
      0 < det3 (x p - x 6) (x r - x 6) (x q - x 6) →
      (∃ y ∈ openSegment ℝ (x 6) (x q), ∃ t : ℝ, y - t • (x d - x 6) ∈ openSegment ℝ (x p) (x r)) →
      (∀ l, l = 6 ∨ l = p ∨ l = q ∨ l = r ∨ l = d ∨ l = s ∨ l = t) →
      (∀ l, l = s ∨ l = t →
        (∃ t : ℝ, x l + t • (x d - x 6) ∈ intrinsicInterior ℝ (convexHull ℝ {x 6, x p, x q, x r})) ∨
        (∃ t : ℝ, 0 < t ∧ x l + t • (x d - x 6) ∈
          {x q} ∪ openSegment ℝ (x p) (x q) ∪ openSegment ℝ (x q) (x r))) →
      ⟪x p - x 6, x d - x 6⟫ ≤ 0 ∧ ⟪x r - x 6, x d - x 6⟫ ≤ 0 := by
    intro d p q r s t hd hq hx hl hst
    by_contra hc
    have hc' : 0 < ⟪x p - x 6, x d - x 6⟫ ∨ 0 < ⟪x r - x 6, x d - x 6⟫ := by
      by_contra hn; exact hc (by simpa only [not_or, not_lt] using hn)
    refine hN (AcuteCorner.hasInwardMotion_of_acuteCorner (mem_image_of_mem x (mem_univ 6))
      (mem_image_of_mem x (mem_univ p)) (mem_image_of_mem x (mem_univ q))
      (mem_image_of_mem x (mem_univ r)) hd.ne' (crossing_nonneg hd hq hx) ?_ hc').isLocallyRupert
    intro v hv v1 v2 v3 v4
    obtain ⟨l, -, rfl⟩ := mem_image.1 hv
    refine AcuteCorner.hidden_of_position ?_
    rcases hl l with rfl | rfl | rfl | rfl | rfl | hl | hl
    · exact absurd rfl v1
    · exact absurd rfl v2
    · exact absurd rfl v3
    · exact absurd rfl v4
    · exact .inr (.inl ⟨1, one_pos, .inl (.inl (by simp))⟩)
    · exact (hst l (.inl hl)).imp_right .inr
    · exact (hst l (.inr hl)).imp_right .inr
  obtain ⟨hx, hb⟩ := hS
  fin_cases k
  · have := @key 0 2 3 1 4 5 (D2 0 (by decide) (by decide) (by decide))
      (D2 3 (by decide) (by decide) (by decide)) hx (by decide)
      (by rintro l (rfl | rfl); exacts [hb 1 (by decide), hb 2 (by decide)])
    intro i hi; fin_cases i
    exacts [absurd rfl hi, this.2, this.1]
  · have := @key 1 0 4 2 3 5 (D3 1 (by decide) (by decide) (by decide))
      (D3 4 (by decide) (by decide) (by decide)) hx (by decide)
      (by rintro l (rfl | rfl); exacts [hb 0 (by decide), hb 2 (by decide)])
    intro i hi; fin_cases i
    exacts [this.1, absurd rfl hi, this.2]
  · have := @key 2 1 5 0 3 4 (D1 2 (by decide) (by decide) (by decide))
      (D1 5 (by decide) (by decide) (by decide)) hx (by decide)
      (by rintro l (rfl | rfl); exacts [hb 0 (by decide), hb 1 (by decide)])
    intro i hi; fin_cases i
    exacts [this.2, this.1, absurd rfl hi]

end Simplicial

end
