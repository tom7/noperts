module

public import Minimality.Type29.TieS1c

/-!
# Type 29: the order wall `(1 - t) K ≤ s κ`

`K = k a - h c`, `κ = h (1 + e) - k (1 - b)`.  On the main side (`1 ≤ s`, `q < 0`, `J < 0`, `h < a`, `H < M`) the inequality
`s κ < (1 - t) K` is impossible off `m = 1`: the region W5 is exactly the part with `0 ≤ (s - 1) κ + t K`, and the rest is in the cell III.
It gives `0 < κ` and `0 < L = s H - (1 - t) K`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView

namespace Minimality.H29.WallM
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.EdgeTie Minimality.H29.TieKC Minimality.H29.WallOrd

section scalar
variable {a b h c e k s t : ℝ}

/-- The last condition of `RegionTr` holds on the whole chamber:
`s p - (1 - t) q = (k - 1) x0F8 + (1 - h) x2F8` with the two facet inequalities of `Cvx`. -/
theorem hii_of (H : Cvx a b h c e k s t) (ht : t < 1) (h1 : h ≤ 1) (hq : a * (1 - k) - c * (1 - h) < 0) :
    0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)) := by
  have hb := H.hb; have he := H.he; have hs := H.hs
  rcases le_or_gt k 1 with hk | hk
  · nlinarith [mul_nonneg hb.le (sub_nonneg.2 hk), mul_nonneg he.le (sub_nonneg.2 h1), mul_pos (sub_pos.2 ht) (neg_pos.2 hq),
      mul_nonneg hs.le (add_nonneg (mul_nonneg hb.le (sub_nonneg.2 hk)) (mul_nonneg he.le (sub_nonneg.2 h1)))]
  · have e1 : s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)) =
        (k - 1) * ((1 - t) * a - s * b - s * h + s) + (1 - h) * ((1 - t) * c + s * e - s * k + s) := by ring
    rw [e1]
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) H.x0F8) (mul_nonneg (by linarith) H.x2F8.le)

end scalar

section wall
variable {x : Fin 7 → ℝ³}

/-- **Wall M**: `m < 1`, i.e. `g (1 - b) > e (a - h)`, on the main side (`1 < s`, `q < 0`, `J < 0`), given the guards
`k ≤ c`, `h (1 + c) ≤ k a`, `u ≥ 0` and off the ties `m = 1`, `t c = s e`.  The other side is `RegionTr`. -/
def WallMN (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
    (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 → N.h2 ≤ -N.a2 → N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)) →
        N.t * -N.a2 ≠ N.s * -N.b2 →
          (1 + -N.a2 - N.h2) * (N.b0 - 1) + -N.b2 * (-N.a0 - N.h0) < 0

/-- `WallMN` without the tie guard. -/
def WallMN1T (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
    (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 → N.h2 ≤ -N.a2 → N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)) →
          (1 + -N.a2 - N.h2) * (N.b0 - 1) + -N.b2 * (-N.a0 - N.h0) < 0

theorem wallM_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1)
    (hTr : ¬ Transport.RegionTrN N) (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hO : WallOrdN N) : WallMN N := by
  intro hs hq hJ hm1 hck h4 hu htie
  by_contra hm
  push Not at hm
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  have hah := hA.ha (by linarith) hhk
  have hHM := hMH hs.le (by linarith) hhk
  have o := hO hs.le hq hJ hm1
  have hp := ord_pos H ht hhk o
  refine hTr ⟨⟨hs, ht, by linarith, hhk, hah, by linarith [hHM, mul_comm N.b0 N.h2], hck, h4, by linarith, hu⟩, hp.2, Or.inl hm,
    Or.inr ⟨htie, hii_of H ht h1 hq⟩⟩

end wall

end Minimality.H29.WallM
