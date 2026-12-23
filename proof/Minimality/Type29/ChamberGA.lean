module

public import Minimality.Type29.TieS1

/-!
# Type 29: the walls `h s ≤ a` and `t k < c` for `1 ≤ s`

Letters as in `Type29.Chamber`; `ga = t (k - c) - (1 - s) e`, `be = s k - (1 - t) c - s e`, `q ≤ 0`, `h < k`, `1 ≤ s`.  No new view is used.
* `h s ≤ a`.  If `a < h s`, then `h (k s - c) > k a - h c > 0`, so `c < k s` and `s e ≤ t c` by `P1456N`; so `s (t k - e) = t (s k - c) + (t c - s e) > 0`, against the wall `Edge36N`.
* `ga ≤ 0` or `k s < c`.  If `c ≤ k s`, then `s e ≤ t c`, so with `0 < ga` also `0 < be` and `e < t k`: the shape is in `RegionW9` if `(s - 1)(1 - b - h) < t a`, and in cell III if not.
* `t k < c`, because `t k - c = ga - (1 - t) c - (s - 1) e`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView

namespace Minimality.H29.ChamberGA
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.H29.Edge36

section scalar
variable {a b h c e k s t : ℝ}

theorem w9_of_ga (H : Cvx a b h c e k s t) (hs : 1 ≤ s) (hL : h < a) (hq : a * (1 - k) ≤ c * (1 - h)) (hE : s * e ≤ t * c)
    (hck : c ≤ k * s) (hga : 0 < t * (k - c) - (1 - s) * e) (hbt : 0 < t * a - (s - 1) * (1 - b - h)) :
    RegionW9 a b h c e k s t := by
  have hs1 := sub_nonneg.2 hs
  have hte : e < t * k := by linarith
  have hbe : 0 < s * k - (1 - t) * c - s * e := by
    by_contra hb
    push Not at hb
    have h1 : s * k = c := by linarith
    have h2 : s * e = t * c := by linarith
    have h3 : s * (t * k - e) = 0 := by linear_combination t * h1 - h2
    exact (mul_pos H.hs (sub_pos.2 hte)).ne' h3
  have hn : b + h ≤ 1 → 0 ≤ 1 - b - h := fun h => by linarith
  have hF3 : 0 < a * k + (1 - b - h) * c - a * e := by
    have j : 0 < s * (a * k + (1 - b - h) * c - a * e) := by linarith [mul_pos H.ha hbe, mul_pos H.hc H.x0F8]
    exact pos_of_mul_pos_right j H.hs.le
  refine ⟨hbe, hga, by linarith, hte, hbt, ?_, ?_, fun hn1 => ?_, fun hs' => absurd hs (not_le.2 hs')⟩
  · have j : 0 < t * (a - h) + (s - 1) * b := add_pos_of_pos_of_nonneg (mul_pos H.ht (sub_pos.2 hL)) (mul_nonneg hs1 H.hb.le)
    linarith [mul_pos H.ha hga, mul_pos hF3 j]
  · linarith [mul_pos H.x2F3 H.x0F7]
  · have h1 : h ≤ 1 := by linarith [H.hb]
    have j : 0 < a * (b * (1 - k) + e * (1 - h)) := by
      linarith [mul_pos H.hb H.x2F3, mul_nonneg (sub_nonneg.2 h1) H.x2F3.le, mul_nonneg (sub_nonneg.2 hq) (hn hn1), mul_nonneg H.x5F2.le (hn hn1)]
    exact (pos_of_mul_pos_right j H.ha.le).le

end scalar

section geom
variable {x : Fin 7 → ℝ³}

/-- **Walls for `1 ≤ s`** (if `q ≤ 0`, `h < k`): `h s ≤ a`;  `ga ≤ 0` or `k s < c`;  `t k < c`. -/
structure WallGA (a h c e k s t : ℝ) : Prop where
  has : h * s ≤ a
  hga : t * (k - c) - (1 - s) * e ≤ 0 ∨ k * s < c
  htk : t * k < c

/-- `WallGA` in the letters of the normal form. -/
def WallGAN (N : NF29 x) : Prop :=
  1 ≤ N.s → -N.a0 * (1 - N.h2) ≤ -N.a2 * (1 - N.h0) → N.h0 < N.h2 → WallGA (-N.a0) N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem wallGA_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (hC : ¬ StageGCells N) (ht1 : N.t < 1)
    (hg : N.a2 + N.h2 ≤ 1) (hP : P1456N N) (hE36 : Edge36N N) (hA : ChamberHA.WallHAN N) : WallGAN N := by
  intro hs hq hhk
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have H := cvx_of N hD.ha2 hD.hb0
  have hL := hA.ha hq hhk
  have han : 0 < -N.a0 + (1 - N.b0 - N.h0) := by linarith [N.t345_0]
  have hP' : -N.a2 ≤ N.h2 * N.s → N.s * -N.b2 ≤ N.t * -N.a2 := hP (by linarith) hhk
  have k2 : N.t * (N.h2 - -N.a2) - (1 - N.s) * -N.b2 ≤ 0 ∨ N.h2 * N.s < -N.a2 := by
    by_contra hc
    push Not at hc
    obtain ⟨hga, hck⟩ := hc
    rcases lt_or_ge 0 (N.t * -N.a0 - (N.s - 1) * (1 - N.b0 - N.h0)) with hb | hb
    · exact regionW9_false N hN hD.ha2 hD.hb0 hD.hOB ht1 h1 hg (w9_of_ga H hs hL hq (hP' hck) hck hga hb)
    · obtain ⟨k1, hK⟩ := ChamberMH.cell3_of H han hs hb
      have hgH : 0 < gH N := by unfold gH; linarith [hD.ha2]
      refine hC (Or.inr (Or.inr (Or.inl ⟨?_, hgH, k1, ?_⟩)))
      · unfold M2A
        exact add_pos (mul_pos (sub_pos.2 ht1) hgH) (mul_pos H.hs H.he)
      · unfold gH; linarith
  refine ⟨?_, k2, ?_⟩
  · by_contra ha
    push Not at ha
    have hs1 : 1 < N.s := lt_of_le_of_ne hs fun h => by rw [← h] at ha; linarith
    have hck : -N.a2 < N.h2 * N.s := by
      have j : 0 < N.h0 * (N.h2 * N.s - -N.a2) := by linarith [H.x0F4, mul_pos H.hk (sub_pos.2 ha)]
      linarith [pos_of_mul_pos_right j H.hh.le]
    have j : 0 < N.s * (N.t * N.h2 - -N.b2) := by linarith [mul_pos H.ht (sub_pos.2 hck), hP' hck.le]
    have hte := pos_of_mul_pos_right j H.hs.le
    exact absurd hte (not_lt.2 (by linarith [hE36 hs1 ha]))
  · rcases k2 with h | h
    · linarith [mul_pos (sub_pos.2 ht1) H.hc, mul_nonneg (sub_nonneg.2 hs) H.he.le]
    · linarith [mul_nonneg (sub_nonneg.2 hs) H.hk.le, mul_pos (sub_pos.2 ht1) H.hk]

end geom

end Minimality.H29.ChamberGA
