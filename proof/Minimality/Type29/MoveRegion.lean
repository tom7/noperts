module

public import Minimality.Type29.Rim
public import Minimality.Type29.Transport

/-!
# Type 29: the row of the moving view between `x5 - x6` and `x1 - x4`

Letters as in `Type29.Transport`.  At a view `W = -a' X + b' Y` between `x5 - x6` and `x1 - x4` one of the rims 1235, 12305, 1205 is available, according to
the sides of the facets 023 and 035.  Each closes the shape if `x2`, `x3`, `x4` are below `x1` and `x5` is not (`rowW`).
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29 Minimality.H29.QuadView Minimality.H29.Edge34 Minimality.EdgeTie

namespace Minimality.H29.MoveRegion

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- **The row of the moving view**: `0 ≤ ⟪x2 - x1, W⟫` at `W = -a' X + b' Y` between `x5 - x6` and `x1 - x4`, if `x5` is not below `x1`, and `x3`, `x4` are. -/
theorem rowW (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hs : 1 < s)
    (hg : 0 < 1 + c - k) (h1 : h ≤ 1) (hq : a * (1 - k) - c * (1 - h) ≤ 0) (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    {a' b' : ℝ} (ha : 0 < a') (hb : 0 ≤ b') (hab : s * b' < (1 - t) * a')
    (z5 : 0 ≤ ⟪x 5 - x 1, b' • (x 5 - x 1) - a' • (x 4 - x 1)⟫) (z4 : ⟪x 4 - x 1, b' • (x 5 - x 1) - a' • (x 4 - x 1)⟫ < 0)
    (z3 : ⟪x 3 - x 1, b' • (x 5 - x 1) - a' • (x 4 - x 1)⟫ < 0) : 0 ≤ ⟪x 2 - x 1, b' • (x 5 - x 1) - a' • (x 4 - x 1)⟫ := by
  have hn : ¬ LexAny29 (s0x_fac29 N.facets) := fun h => hN.2 (Minimality.Gen.lexAny_hasInwardMotion _ N.inj h)
  obtain ⟨R, u, d, n, m, z, G⟩ : ∃ R u d n m z, Gram x R u d n m z := ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hd := (G.det_pos N).1
  have e2 : x 2 - x 1 = k • (x 3 - x 1) - c • (x 4 - x 1) - e • (x 5 - x 1) := by
    rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
  rw [e2]
  simp only [inner_sub_left (_ • _), inner_sub_left (_ - _), inner_sub_right _ (_ • _), real_inner_smul_left, real_inner_smul_right, real_inner_comm (x 4 - x 1),
    real_inner_comm (x 5 - x 1) (x 3 - x 1), G.XX, G.XY, G.YY, G.XZ, G.YZ] at z5 z4 z3 ⊢
  by_contra! z2
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  -- the facings
  have f0 : 0 < (k * b + h * e) * a' - (k * a - h * c) * b' :=
    pos_of_mul_pos_right (a := s) (by linarith [mul_pos hL ha, mul_pos H.x0F4 (sub_pos.2 hab)]) H.hs.le
  have f23 : 0 ≤ a * (a' * (b * (1 - k) + e * (1 - h)) - b' * (a * (1 - k) - c * (1 - h))) +
      (a * (1 - k) - c * (1 - h)) * (a' * (1 - b - h) + b' * a) := by
    linarith [mul_nonneg ha.le (mul_nonneg (sub_nonneg.2 h1) H.x5F2.le)]
  have p1 := mul_pos H.hh ha
  have p4 := mul_nonneg H.hk.le hb
  have p6 := mul_pos H.he ha
  have p6' := mul_nonneg hg.le hb
  have p7 := mul_pos H.ht ha
  have p7' := mul_nonneg (sub_nonneg.2 hs.le) hb
  have hk := H.hk
  have ha0 := H.ha
  have p0 := H.x0F4
  -- `x3` is below `x0`
  have d3 := mul_nonneg (sub_nonneg.2 h1) (neg_pos.2 z3).le
  have d4 := mul_pos H.ha (neg_pos.2 z4)
  have d5 := mul_nonneg H.hb.le z5
  rcases lt_or_ge (a' * (b * (1 - k) + e * (1 - h)) - b' * (a * (1 - k) - c * (1 - h))) 0 with n2 | n2
  · have n3 : a' * (1 - b - h) + b' * a < 0 := by
      by_contra! h'
      linarith [mul_pos H.ha (neg_pos.2 n2), mul_nonneg (neg_nonneg.2 hq) h']
    exact rimG hn L G (a', -b', 0) (0, -1, 0) (0, 0, -1) 4 [0] [5, 1, 2] {0, 1} {2, 3, 4, 5, 6, 7, 8} (by rim_lex []) (by rim_lex []) (by rim_lex []) (by rim_lex [])
  · rcases lt_or_ge (a' * (1 - b - h) + b' * a) 0 with n3 | n3
    · exact rimG hn L G (a', -b', 0) (0, -1, 0) (0, 0, -1) 5 [3, 0] [5, 1, 2] {0, 1, 2} {3, 4, 5, 6, 7, 8} (by rim_lex []) (by rim_lex []) (by rim_lex []) (by rim_lex [])
    · exact rimG hn L G (a', -b', 0) (0, -1, 0) (0, 0, -1) 4 [3] [5, 1, 2] {0, 1, 2, 3} {4, 5, 6, 7, 8} (by rim_lex []) (by rim_lex []) (by rim_lex []) (by rim_lex [])

end Minimality.H29.MoveRegion
