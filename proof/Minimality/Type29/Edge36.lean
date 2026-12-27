module

public import MathlibSubset
public import Minimality.Type29.Edge34

/-!
# Type 29: the edge 36

Along the edge 36 the row 1, 4 of the rim 1435 is `0 ≤ (1 - t) ⟪U, B⟫ + t ⟪U, C⟫` with `U = x3 - x6`, `B = x4 - x6`, `C = x5 - x6`.
Both products are `≤ 0` (`OB6`), so both vanish; then the row 1, 5 at a view next to it (towards the edge 56) is `0 ≤ s ⟪B, C⟫ - (s - 1) |C|²`, which is false for `1 < s`.
The edge 36 lies in the cone of 1435 as soon as `a < h s` and `e < t k`; the other conditions are convexity.
So `1 < s`, `a < h s`, `e < t k` never hold together: no other hypothesis on the shape.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts

namespace Minimality.H29.Edge36
open Minimality.H29.Edge34

section geom
variable {x : Fin 7 → ℝ³}

/-- **The edge 36**: `1 < s`, `a < h s`, `e < t k` never hold together.  `T` is convexity (`x6` against the facet 023). -/
theorem edge36_false (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1)
    (T : 0 < s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c))
    (hs1 : 1 < s) (hsa : a < h * s) (hte : e < t * k) : False := by
  have hh := H.hh
  have hs := H.hs
  have ht := H.ht
  have hk0 := H.hk
  have he := H.he
  have ht0 : 0 < 1 - t := sub_pos.2 ht1
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hks : 0 < k * s - c := by
    have p1 := mul_pos hk0 (sub_pos.2 hsa)
    have p2 : 0 < h * (k * s - c) := by linarith [H.x0F4]
    exact (mul_pos_iff_of_pos_left hh).1 p2
  have E0 : 0 < s * (k * b + h * e) + t * (k * a - h * c) - (a * e + b * c) := by
    linarith [mul_pos he (sub_pos.2 hsa), mul_pos H.hb hks, mul_pos ht H.x0F4]
  have E1 := sub_pos.2 hsa
  have E4 := sub_pos.2 hte
  -- the view along the edge 36
  have r14 : 0 ≤ ⟪x 1 - x 4, Y N s t (-1)⟫ := by
    refine row_gen N hN ha2 hb0 L 2 (v := ![s, t, -1]) (d := ![0, 0, 1]) ?_ 0
    facing_lex [rimSgn] [H.x0F8, H.x2F7]
  -- the frame
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  have h36 : x 3 - x 6 = (x 3 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h56 : x 5 - x 6 = (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have y1 : Y N s t (-1) = x 3 - x 6 := by rw [h36]; unfold Y; module
  obtain ⟨hUB, hUC, hBC⟩ := hOB
  have hCC : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have p1 := mul_nonneg hsg.le r14
  rw [frame14 N L, y1, real_inner_comm (x 3 - x 6), real_inner_comm (x 3 - x 6)] at p1
  have a1 := mul_nonneg ht0.le (neg_nonneg.2 hUB)
  have a2 := mul_nonneg ht.le (neg_nonneg.2 hUC)
  have zB : ⟪x 3 - x 6, x 4 - x 6⟫ = 0 := by
    have : (1 - t) * ⟪x 3 - x 6, x 4 - x 6⟫ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left ht0.ne'
  have zC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0 := by
    have : t * ⟪x 3 - x 6, x 5 - x 6⟫ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left ht.ne'
  -- so the row 1, 5 is zero, and the row next to it, towards `x5 - x6`, is `0 ≤`
  have r15 : 0 ≤ ⟪x 1 - x 5, Y N s (t - 1) 0⟫ := by
    refine row_lex N hN ha2 hb0 L 2 (v := ![s, t, -1]) (d := ![s, t - 1, 0]) (d' := ![0, 0, 1]) ?_ 1 (le_of_eq ?_)
    · facing_lex [rimSgn] [H.x0F8, H.x2F7]
    · have z : (s + t - 1) * ⟪x 1 - x 5, Y N s t (-1)⟫ = 0 := by
        rw [frame15 N L, y1, real_inner_comm (x 3 - x 6), real_inner_comm (x 3 - x 6), zB, zC]; ring
      exact (mul_eq_zero.1 z).resolve_left hsg.ne'
  have p2 := mul_nonneg hsg.le r15
  rw [show Y N s (t - 1) 0 = x 5 - x 6 by rw [h56]; unfold Y; module, frame15 N L] at p2
  linarith [mul_nonneg hs.le (neg_nonneg.2 hBC), mul_pos (sub_pos.2 hs1) hCC]

/-- The wall `Edge36N`: for `1 < s`, the edge 36 is not in the cone of 1435. -/
def Edge36N (N : NF29 x) : Prop := 1 < N.s → -N.a0 < N.h0 * N.s → N.t * N.h2 ≤ -N.b2

theorem edge36N_of (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x) (ht1 : N.t < 1) : Edge36N N := by
  intro hs1 hsa
  by_contra hcon
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have i1 := inside N L (i := 2) (j := 3) (p := 6) (by decide) (by decide)
  simp [ffp, rimCpt] at i1
  exact edge36_false N hN hOB ha2 hb0 L (cvx_of N ha2 hb0) ht1 (by linarith) hs1 hsa (not_le.1 hcon)

end geom

end Minimality.H29.Edge36
