module

public import Minimality.Type29.Edge34

/-!
# Type 29: the cell III

The view is parallel to the facets 1456 and 234, with the rim 1435. Its rows put `x4` and `x5` below `x3`, and `OB6` puts `x3` below `x6`; but the view is a
positive combination of `x4 - x6` and `x5 - x6`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29K1
open Minimality.H29 Minimality.H29.QuadView Minimality.H29.RimCerts Minimality.H29.Edge34

namespace Minimality.H29.CellIII

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

theorem cell_false (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht : t < 1) (hg : 0 < 1 + c - k) (hk : k < 1)
    (hK : 0 < (1 + c - k) * (1 - b - h) - a * e) : False := by
  have hM : 0 < (1 - t) * (1 + c - k) + s * e := add_pos (mul_pos (sub_pos.2 ht) hg) (mul_pos H.hs H.he)
  have hv : ∀ i, 0 < -rimSgn 2 i * ffp a b h c e k s t (![1 + c - k, e, 0] 0) (![1 + c - k, e, 0] 1) (![1 + c - k, e, 0] 2) i ∨
      (0 ≤ -rimSgn 2 i * ffp a b h c e k s t (![1 + c - k, e, 0] 0) (![1 + c - k, e, 0] 1) (![1 + c - k, e, 0] 2) i ∧
        0 < -rimSgn 2 i * ffp a b h c e k s t (![0, 0, -1] 0) (![0, 0, -1] 1) (![0, 0, -1] 2) i) := by
    have hk' := sub_pos.2 hk
    facing_lex [rimSgn] [mul_pos H.hk (add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)), mul_pos hk' (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)), mul_pos H.hh hg,
      mul_pos hk' H.x4F2, mul_pos H.he H.hk, H.x2F7, H.he]
  have r4 := row_gen N hN ha2 hb0 L 2 (v := ![1 + c - k, e, 0]) (d := ![0, 0, -1]) hv 2
  have r5 := row_gen N hN ha2 hb0 L 2 (v := ![1 + c - k, e, 0]) (d := ![0, 0, -1]) hv 3
  have hf := frame_Y N L (1 + c - k) e 0
  have h1 : ⟪(s0x_fac29 N.facets).N 1, Y N (1 + c - k) e 0⟫ = N.D ^ 2 * ffp a b h c e k s t (1 + c - k) e 0 1 := by rw [inner_Y, ff_eq L]
  simp only [ffp, rimPair, Matrix.cons_val, Fin.isValue] at hf h1 r4 r5
  generalize Y N (1 + c - k) e 0 = V at *
  have hV : 0 < ⟪V, V⟫ := real_inner_self_pos.2 fun h0 => by
    rw [h0, inner_zero_right] at h1
    linarith [mul_pos (stageG_D2pos N) (mul_pos hg H.hh)]
  have hS := sub_pos.2 H.hst
  have e3 := congrArg (fun w => ⟪x 3 - x 6, w⟫) hf
  have eV := congrArg (fun w => ⟪w, V⟫) hf
  simp only [inner_neg_right, inner_neg_left, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at e3 eV
  have d3 : ⟪x 3 - x 6, V⟫ ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (a := s + t - 1) ?_ hS
    linarith [mul_nonneg hM.le (neg_nonneg.2 hOB.1), mul_nonneg H.x2F7.le (neg_nonneg.2 hOB.2.1)]
  have d4 : ⟪x 4 - x 6, V⟫ ≤ 0 := by
    rw [show x 4 - x 6 = (x 3 - x 6) - (x 3 - x 4) by abel, inner_sub_left]; linarith
  have d5 : ⟪x 5 - x 6, V⟫ ≤ 0 := by
    rw [show x 5 - x 6 = (x 3 - x 6) - (x 3 - x 5) by abel, inner_sub_left]; linarith
  linarith [mul_pos hS hV, mul_nonneg hM.le (neg_nonneg.2 d4), mul_nonneg H.x2F7.le (neg_nonneg.2 d5)]

end Minimality.H29.CellIII
