module

public import Minimality.Type29FarRegion

/-!
# Type 29: the region of the moving view beyond `x5 - x6` (`m < 1`, near `k = 1`)
Letters as in `Type29FarRegion`; `V = g X + e Y`, `D = (k - 1) P - V`.  Suppose `0 ≤ ⟪D, Q⟫`.
* `rowW`: a view `W = -a' X + b' Y` between `x5 - x6` and `x1 - x4` has the rim 1235, 12305 or 1205, and each closes the shape if `x2`, `x3`, `x4` are below `x1` and `x5` is above.
* The view orthogonal to `Y` (if `0 < ⟪X, Y⟫`), or `-X` (if not), then bounds `⟪Y, Y⟫` from above through the far pentagon, `⟪V, V⟫ ≤ k ⟪V, P⟫` for `1 ≤ k` (`Far.row_R`; `Far.row_D` for `k < 1`).
* The corner `⟪B, C⟫ ≤ 0` with `0 ≤ ⟪D, Q⟫` and `⟪Y, T⟫ ≤ 0` bounds `⟪Y, Y⟫` from below (`bc_low`).
For `1 ≤ k` the two bounds contradict each other under two short inequalities (`MoveGe`).
The moving view beyond `x5 - x6` is an idea of Astra (A175, section 2).
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.MoveRegion
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

open Minimality.H29.ChamberJ Minimality.H29.FarRegion

section scalar
variable {a b h c e k s t xx xy yy x tt : ℝ}

/-- `⟪B, C⟫ ≤ 0` in the letters `⟪V, X⟫`, `⟪V, Y⟫`, `⟪Y, Y⟫`, `V = g X + e Y`. -/
theorem bc_low (hBC : s * (s - 1) * xx - ((s - 1) * (1 - t) - s * t) * xy - t * (1 - t) * yy ≤ 0) :
    s * (s - 1) * (1 + c - k) * ((1 + c - k) * xx + e * xy) -
        (s * (s - 1) * e + ((s - 1) * (1 - t) - s * t) * (1 + c - k)) * ((1 + c - k) * xy + e * yy) ≤
      (t * (1 + c - k) - (s - 1) * e) * ((1 - t) * (1 + c - k) + s * e) * yy := by
  linarith [mul_nonneg (sq_nonneg (1 + c - k)) (neg_nonneg.2 hBC)]

/-- The elimination for `1 ≤ k`, `0 < ⟪X, Y⟫`. -/
theorem pos_ge (hk1 : 1 ≤ k) (hck : k ≤ c) (hs : 1 < s) (hh : 0 < h) (hk : 0 < k) (hg : 0 < 1 + c - k) (hah : h < a)
    (hK : 0 < k * a - h * c) (hth : 0 < t * (1 + c - k) - (s - 1) * e)
    (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    (E : s * h * (c - k) * (t * (1 + c - k) - (s - 1) * e) * (k * a - h * c) * (k * a - h * (1 + c)) <
      k * (s - 1) * (a - h) * (h * c + a * (1 - k)) * (s * (k * b + h * e) - (1 - t) * (k * a - h * c)))
    (hyy : 0 < yy) (hx : 1 - t ≤ s * x)
    (hYT : h * (1 + c - k) ≤ (a - h) * ((1 + c - k) * xy + e * yy))
    (hDQ : (k * b + h * e) * ((1 + c - k) * xy + e * yy + (1 - k)) ≤ (k * a - h * c) * ((1 + c - k) * xx + e * xy + (1 - k) * x))
    (hfar : (1 + c - k) * ((1 + c - k) * xx + e * xy) + e * ((1 + c - k) * xy + e * yy) ≤ k * ((1 + c - k) * x + e))
    (hBC : s * (s - 1) * xx - ((s - 1) * (1 - t) - s * t) * xy - t * (1 - t) * yy ≤ 0)
    (hS : k * (yy * x - xy) ≤ (c - k) * (xx * yy - xy ^ 2)) : False := by
  have hs0 : 0 < s := by linarith
  have hs1 := sub_pos.2 hs
  have hck' := sub_nonneg.2 hck
  have hd := sub_pos.2 hah
  have hk0 := sub_nonneg.2 hk1
  have lo := bc_low (c := c) (e := e) (k := k) hBC
  have U : k * ((1 + c - k) * x + e) * yy ≤
      ((1 + c - k) * xy + e * yy) * (k * (1 + c - k) - (c - k) * ((1 + c - k) * xy + e * yy)) := by
    linarith [mul_le_mul_of_nonneg_left hfar (mul_nonneg hck' hyy.le), mul_le_mul_of_nonneg_left hS (sq_nonneg (1 + c - k))]
  have j0 : ((1 - t) * (1 + c - k) + s * e) * yy ≤ s * (((1 + c - k) * x + e) * yy) := by
    linarith [mul_le_mul_of_nonneg_left hx (mul_pos hg hyy).le]
  set v := (1 + c - k) * xy + e * yy with hv
  set w := (1 + c - k) * xx + e * xy with hw
  set th := t * (1 + c - k) - (s - 1) * e with hth'
  set K := k * a - h * c with hK'
  set H := k * b + h * e with hH'
  set Ln := s * H - (1 - t) * K with hLn
  set g := 1 + c - k with hg'
  have hv0 : 0 < v := pos_of_mul_pos_right ((mul_pos hh hg).trans_le hYT) hd.le
  have j3 : k * (s - 1) * g * Ln * (v - (k - 1)) ≤ K * s * th * (c - k) * v * (k - v) := by
    have i1 := mul_le_mul_of_nonneg_left j0 (mul_pos (mul_pos hk hK) hth).le
    have i2 := mul_le_mul_of_nonneg_left U (mul_pos (mul_pos hs0 hK) hth).le
    have i3 := mul_le_mul_of_nonneg_left lo (mul_pos hk hK).le
    have i4 := mul_le_mul_of_nonneg_left hDQ (mul_pos (mul_pos hk (mul_pos hs0 hs1)) hg).le
    have i5 := mul_le_mul_of_nonneg_left hx (mul_nonneg (mul_pos (mul_pos hk hs1) (mul_pos hg hK)).le hk0)
    have id1 : k * K * (s * (s - 1) * g * w - (s * (s - 1) * e + ((s - 1) * (1 - t) - s * t) * g) * v) ≤
        s * K * th * (v * (k * g - (c - k) * v)) := by linarith
    have id2 : K * (s * (s - 1) * e + ((s - 1) * (1 - t) - s * t) * g) * v = (s * (s - 1) * g * H - (s - 1) * g * Ln - s * th * K) * v := by
      rw [hLn, hth']; ring
    have id3 : k * g = k + k * (c - k) := by rw [hg']; ring
    rw [id3] at id1
    linarith [congrArg (fun z => k * z) id2, congrArg (fun z => k * (s - 1) * g * (1 - k) * z) hLn]
  have hC : 0 ≤ K * s * th * (c - k) := mul_nonneg (mul_pos (mul_pos hK hs0) hth).le hck'
  have hA : 0 < k * (s - 1) * g * Ln := mul_pos (mul_pos (mul_pos hk hs1) hg) hL
  set A := k * (s - 1) * g * Ln with hA'
  set Cc := K * s * th * (c - k) with hCc
  set d := a - h with hd'
  have hal' : h * c + a * (1 - k) = h * g - (k - 1) * d := by rw [hg', hd']; ring
  have h44 : k * a - h * (1 + c) = k * d - h * g := by rw [hg', hd']; ring
  have E' : Cc * (h * g) * (k * d - h * g) < A * d * (h * g - (k - 1) * d) := by
    rw [hal', h44] at E
    linarith [mul_lt_mul_of_pos_left E hg]
  have hhg := mul_pos hh hg
  have b0 : 0 < d * A - Cc * (k * d - h * g) := by
    refine pos_of_mul_pos_right (a := h * g) ?_ hhg.le
    linarith [mul_nonneg (mul_pos hA hd).le (mul_nonneg hk0 hd.le)]
  have b1 : d * A - Cc * (k * d - h * g) ≤ d * A - Cc * (d * (k - v)) := by linarith [mul_le_mul_of_nonneg_left hYT hC]
  have b2 := mul_le_mul hYT b1 b0.le (mul_pos hd hv0).le
  linarith [mul_le_mul_of_nonneg_left j3 (mul_pos hd hd).le]

/-- The elimination for `1 ≤ k`, `⟪X, Y⟫ ≤ 0`. -/
theorem neg_ge (hs : 1 < s) (he : 0 < e) (hg : 0 < 1 + c - k) (hk : 0 < k) (hah : h < a)
    (E : s * e * (k * a - h * (1 + c)) < k * (1 - t) * (a - h)) (hxx : 0 ≤ xx) (hxy : xy ≤ 0) (hx : 1 - t ≤ s * x)
    (hYT : h * (1 + c - k) ≤ (a - h) * ((1 + c - k) * xy + e * yy))
    (hfar : (1 + c - k) * ((1 + c - k) * xx + e * xy) + e * ((1 + c - k) * xy + e * yy) ≤ k * ((1 + c - k) * x + e))
    (hS : k * x ≤ (c - k) * xx + e * xy) : False := by
  have hs0 : 0 < s := by linarith
  have hd := sub_pos.2 hah
  have i1 : k * x + e * ((1 + c - k) * xy + e * yy) ≤ k * e := by
    linarith [mul_le_mul_of_nonneg_left hS hg.le, mul_nonneg he.le (neg_nonneg.2 hxy), hxx, hS]
  linarith [mul_le_mul_of_nonneg_left i1 (mul_pos hs0 hd).le, mul_le_mul_of_nonneg_left hx (mul_pos hk hd).le,
    mul_le_mul_of_nonneg_left hYT (mul_pos hs0 he).le]

/-- The elimination for `k < 1`, `0 < ⟪X, Y⟫`. -/
theorem pos_lt (hk1 : k < 1) (hck : k ≤ c) (hs : 1 < s) (hh : 0 < h) (hk : 0 < k) (hhk : h < k) (he : 0 < e) (hg : 0 < 1 + c - k) (hah : h < a)
    (hK : 0 < k * a - h * c) (hth : 0 < t * (1 + c - k) - (s - 1) * e) (ht1 : t < 1)
    (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)) {M0 Z1 Z2 R0 : ℝ}
    (hZ1 : Z1 = h * k * (1 + c - k) ^ 2 - (c - k) * M0)
    (hZ2 : Z2 = (k - h) * ((1 - t) * (1 + c - k) + s * e) * Z1 - (c - k) * k * (1 - k) * (s * R0 - (1 + c - k) * (k * a - h * c) * (1 - t)))
    (E1 : 0 ≤ Z1) (E2 : 0 < Z2)
    (E : ((1 - t) * (1 + c - k) + s * e) * (t * (1 + c - k) - (s - 1) * e) * (k * a - h * c) * s * (k - h) * h * (1 + c - k) ^ 2 *
        (k * (a - h) - (c - k) * h) <
      (a - h) * ((s - 1) * (1 + c - k) * (s * (k * b + h * e) - (1 - t) * (k * a - h * c)) +
        s * (t * (1 + c - k) - (s - 1) * e) * (k * a - h * c)) * Z2)
    (hyy : 0 < yy) (hx : 1 - t ≤ s * x) (hQ : (k * a - h * c) * x ≤ k * b + h * e)
    (hYT : h * (1 + c - k) ≤ (a - h) * ((1 + c - k) * xy + e * yy))
    (hDQ : (k * b + h * e) * ((1 + c - k) * xy + e * yy + (1 - k)) ≤ (k * a - h * c) * ((1 + c - k) * xx + e * xy + (1 - k) * x))
    (hz : (k - h) * tt + (1 + c - k) * (k * a - h * c) * x ≤ R0)
    (hfar : h * (1 + c - k) * ((1 + c - k) * ((1 + c - k) * xx + e * xy) + e * ((1 + c - k) * xy + e * yy)) ≤
      M0 * ((1 + c - k) * x + e) + k * (1 - k) * tt)
    (hBC : s * (s - 1) * xx - ((s - 1) * (1 - t) - s * t) * xy - t * (1 - t) * yy ≤ 0)
    (hS : k * (yy * x - xy) ≤ (c - k) * (xx * yy - xy ^ 2)) : False := by
  have hs0 : 0 < s := by linarith
  have hs1 := sub_pos.2 hs
  have hck' := sub_nonneg.2 hck
  have hd := sub_pos.2 hah
  have hn := sub_pos.2 hk1
  have hkh := sub_pos.2 hhk
  have hhg := mul_pos hh hg
  have lo := bc_low (c := c) (e := e) (k := k) hBC
  have U : yy * (Z1 * ((1 + c - k) * x + e) - (c - k) * (k * (1 - k) * tt)) ≤
      h * (1 + c - k) * (((1 + c - k) * xy + e * yy) * (k * (1 + c - k) - (c - k) * ((1 + c - k) * xy + e * yy))) := by
    rw [hZ1]
    linarith [mul_le_mul_of_nonneg_left hfar (mul_nonneg hck' hyy.le), mul_le_mul_of_nonneg_left hS (mul_nonneg hhg.le (sq_nonneg (1 + c - k)))]
  have hG0 : 0 < (1 - t) * (1 + c - k) + s * e := add_pos (mul_pos (sub_pos.2 ht1) hg) (mul_pos hs0 he)
  set v := (1 + c - k) * xy + e * yy with hv
  set w := (1 + c - k) * xx + e * xy with hw
  set th := t * (1 + c - k) - (s - 1) * e with hth'
  set K := k * a - h * c with hK'
  set H := k * b + h * e with hH'
  set Ln := s * H - (1 - t) * K with hLn
  have hv0 : 0 < v := pos_of_mul_pos_right (hhg.trans_le hYT) hd.le
  have B : Z2 ≤ s * (k - h) * (Z1 * ((1 + c - k) * x + e) - (c - k) * (k * (1 - k) * tt)) := by
    rw [hZ2]
    have hq := mul_nonneg hck' (mul_pos hk hn).le
    linarith [mul_le_mul_of_nonneg_left hx (mul_nonneg hkh.le (mul_nonneg E1 hg.le)), mul_le_mul_of_nonneg_left hz (mul_nonneg hs0.le hq),
      mul_le_mul_of_nonneg_left hx (mul_nonneg hq (mul_pos hg hK).le)]
  have V : Z2 * yy ≤ s * (k - h) * (h * (1 + c - k) * (v * (k * (1 + c - k) - (c - k) * v))) := by
    linarith [mul_le_mul_of_nonneg_right B hyy.le, mul_le_mul_of_nonneg_left U (mul_pos hs0 hkh).le]
  have Lo : ((s - 1) * (1 + c - k) * Ln + s * th * K) * v ≤ K * (th * ((1 - t) * (1 + c - k) + s * e)) * yy := by
    have i3 := mul_le_mul_of_nonneg_left lo hK.le
    have i4 := mul_le_mul_of_nonneg_left hDQ (mul_pos (mul_pos hs0 hs1) hg).le
    have i5 := mul_nonneg (mul_pos (mul_pos (mul_pos hs0 hs1) hg) hn).le (sub_nonneg.2 hQ)
    have id2 : K * (s * (s - 1) * e + ((s - 1) * (1 - t) - s * t) * (1 + c - k)) * v =
        (s * (s - 1) * (1 + c - k) * H - (s - 1) * (1 + c - k) * Ln - s * th * K) * v := by
      rw [hLn, hth']; ring
    linarith
  have hW1 : 0 < (s - 1) * (1 + c - k) * Ln + s * th * K := add_pos (mul_pos (mul_pos hs1 hg) hL) (mul_pos (mul_pos hs0 hth) hK)
  have hKG : 0 < K * (th * ((1 - t) * (1 + c - k) + s * e)) := mul_pos hK (mul_pos hth hG0)
  have F : ((s - 1) * (1 + c - k) * Ln + s * th * K) * Z2 ≤
      K * (th * ((1 - t) * (1 + c - k) + s * e)) * (s * (k - h) * (h * (1 + c - k) * (k * (1 + c - k) - (c - k) * v))) := by
    refine le_of_mul_le_mul_left (a := v) ?_ hv0
    linarith [mul_le_mul_of_nonneg_left Lo E2.le, mul_le_mul_of_nonneg_left V hKG.le]
  linarith [mul_le_mul_of_nonneg_left F hd.le, mul_le_mul_of_nonneg_left hYT (mul_nonneg (mul_pos hKG (mul_pos (mul_pos hs0 hkh) hhg)).le hck')]

/-- The elimination for `k < 1`, `⟪X, Y⟫ ≤ 0`. -/
theorem neg_lt (hk1 : k < 1) (hs : 1 < s) (hh : 0 < h) (hk : 0 < k) (hhk : h < k) (he : 0 < e) (hg : 0 < 1 + c - k) (hah : h < a) {M0 Z3 R0 : ℝ}
    (hZ3 : Z3 = (k - h) * (h * (1 + c - k) * (1 + c - k + 1) * k - M0 * (1 + c - k)) + k * (1 - k) * (1 + c - k) * (k * a - h * c))
    (E3 : 0 ≤ Z3)
    (E : (a - h) * s * ((k - h) * M0 * e + k * (1 - k) * R0) < (a - h) * Z3 * (1 - t) + s * (k - h) * (h * (1 + c - k)) ^ 2 * e)
    (hxx : 0 ≤ xx) (hxy : xy ≤ 0) (hx : 1 - t ≤ s * x)
    (hYT : h * (1 + c - k) ≤ (a - h) * ((1 + c - k) * xy + e * yy))
    (hz : (k - h) * tt + (1 + c - k) * (k * a - h * c) * x ≤ R0)
    (hfar : h * (1 + c - k) * ((1 + c - k) * ((1 + c - k) * xx + e * xy) + e * ((1 + c - k) * xy + e * yy)) ≤
      M0 * ((1 + c - k) * x + e) + k * (1 - k) * tt)
    (hS : k * x ≤ (c - k) * xx + e * xy) : False := by
  have hs0 : 0 < s := by linarith
  have hd := sub_pos.2 hah
  have hn := sub_pos.2 hk1
  have hkh := sub_pos.2 hhk
  have hhg := mul_pos hh hg
  have i0 : (1 + c - k + 1) * (k * x) + e * ((1 + c - k) * xy + e * yy) ≤
      (1 + c - k) * ((1 + c - k) * xx + e * xy) + e * ((1 + c - k) * xy + e * yy) := by
    linarith [mul_le_mul_of_nonneg_left hS hg.le, mul_nonneg he.le (neg_nonneg.2 hxy), hxx, hS]
  have i1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left i0 hhg.le) hkh.le
  have i2 := mul_le_mul_of_nonneg_left hfar hkh.le
  have i3 := mul_le_mul_of_nonneg_left hz (mul_pos hk hn).le
  have i4 : Z3 * x + (k - h) * (h * (1 + c - k)) * e * ((1 + c - k) * xy + e * yy) ≤ (k - h) * M0 * e + k * (1 - k) * R0 := by
    rw [hZ3]; linarith
  linarith [mul_le_mul_of_nonneg_left i4 (mul_pos hs0 hd).le, mul_le_mul_of_nonneg_left hx (mul_nonneg hd.le E3),
    mul_le_mul_of_nonneg_left hYT (mul_pos (mul_pos hs0 (mul_pos hkh hhg)) he).le]

end scalar

section scalar
variable {a b h c e k s t : ℝ}

/-- The shape conditions for `1 ≤ k`. -/
structure MoveGe (a b h c e k s t : ℝ) : Prop where
  hk : 1 ≤ k
  pos : s * h * (c - k) * (t * (1 + c - k) - (s - 1) * e) * (k * a - h * c) * (k * a - h * (1 + c)) < k * (s - 1) * (a - h) * (h * c + a * (1 - k)) * (s * (k * b + h * e) - (1 - t) * (k * a - h * c))
  neg : s * e * (k * a - h * (1 + c)) < k * (1 - t) * (a - h)

/-- The shape conditions for `k < 1`. -/
structure MoveLt (a b h c e k s t : ℝ) : Prop where
  hk : k < 1
  z1 : 0 ≤ (h * k * (1 + c - k) ^ 2 - (c - k) * (k * (h * c + a * (1 - k)) - (1 - k) * h * (1 + c - k)))
  z2 : 0 < ((k - h) * ((1 - t) * (1 + c - k) + s * e) * (h * k * (1 + c - k) ^ 2 - (c - k) * (k * (h * c + a * (1 - k)) - (1 - k) * h * (1 + c - k))) - (c - k) * k * (1 - k) * (s * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + (k - h) * ((1 + c - k) * (1 - b) - e * (a - h))) - (1 + c - k) * (k * a - h * c) * (1 - t)))
  pos : ((1 - t) * (1 + c - k) + s * e) * (t * (1 + c - k) - (s - 1) * e) * (k * a - h * c) * s * (k - h) * h * (1 + c - k) ^ 2 * (k * (a - h) - (c - k) * h) <
    (a - h) * ((s - 1) * (1 + c - k) * (s * (k * b + h * e) - (1 - t) * (k * a - h * c)) + s * (t * (1 + c - k) - (s - 1) * e) * (k * a - h * c)) *
      ((k - h) * ((1 - t) * (1 + c - k) + s * e) * (h * k * (1 + c - k) ^ 2 - (c - k) * (k * (h * c + a * (1 - k)) - (1 - k) * h * (1 + c - k))) - (c - k) * k * (1 - k) * (s * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + (k - h) * ((1 + c - k) * (1 - b) - e * (a - h))) - (1 + c - k) * (k * a - h * c) * (1 - t)))
  z3 : 0 ≤ ((k - h) * (h * (1 + c - k) * (1 + c - k + 1) * k - (k * (h * c + a * (1 - k)) - (1 - k) * h * (1 + c - k)) * (1 + c - k)) + k * (1 - k) * (1 + c - k) * (k * a - h * c))
  neg : (a - h) * s * ((k - h) * (k * (h * c + a * (1 - k)) - (1 - k) * h * (1 + c - k)) * e + k * (1 - k) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + (k - h) * ((1 + c - k) * (1 - b) - e * (a - h)))) <
    (a - h) * ((k - h) * (h * (1 + c - k) * (1 + c - k + 1) * k - (k * (h * c + a * (1 - k)) - (1 - k) * h * (1 + c - k)) * (1 + c - k)) + k * (1 - k) * (1 + c - k) * (k * a - h * c)) * (1 - t) +
      s * (k - h) * (h * (1 + c - k)) ^ 2 * e

/-- The fields of `RegionMove` without the guard `t c ≠ s e`; `belowM` needs only these (Astra A182). -/
structure RegionMove0 (a b h c e k s t : ℝ) : Prop extends GuardT a b h c e k s t where
  hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)
  hm : 0 < (1 + c - k) * (1 - b) - e * (a - h)
  hq : a * (1 - k) - c * (1 - h) ≤ 0
  h1 : h ≤ 1
  hor : (1 - t) * (k * a - h * c) < s * (h * (1 + e) - k * (1 - b))
  hE : MoveGe a b h c e k s t ∨ MoveLt a b h c e k s t

/-- The region: the second case of the exchange at `P` is forced (`(1 - t)/s < κ/K`), and one of the two lists holds. -/
structure RegionMove (a b h c e k s t : ℝ) : Prop extends RegionMove0 a b h c e k s t where
  hne : t * c ≠ s * e

end scalar

section geom
variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- Exact evaluation of `⟪(s0x_fac29 N.facets).N i, Y N v0 v1 v2⟫ = N.D ^ 2 * ffp ... i`. -/
theorem inner_N_Y (N : NF29 x) (L : Lt N a b h c e k s t) (v0 v1 v2 : ℝ) (i : Fin 9) :
    ⟪(s0x_fac29 N.facets).N i, Y N v0 v1 v2⟫ = N.D ^ 2 * ffp a b h c e k s t v0 v1 v2 i := by
  have hY : Y N v0 v1 v2 = (-v0) • (x 4 - x 1) + (-v1) • (x 5 - x 1) + (-v2) • (x 3 - x 1) := by
    simp only [Y]; module
  rw [hY, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, facing_eq, facing_eq, facing_eq]
  have ha' : N.a0 = -a := by linarith [L.ha]
  have hb' : N.b0 = b := L.hb.symm
  have hh' : N.h0 = h := L.hh.symm
  have hc' : N.a2 = -c := by linarith [L.hc]
  have he' : N.b2 = -e := by linarith [L.he]
  have hk' : N.h2 = k := L.hk.symm
  have hs' : N.s = s := L.hs.symm
  have ht' : N.t = t := L.ht.symm
  fin_cases i
  · simp [slk_012, ffp, ha', hb', hh', hc', he', hk']; ring
  · simp [slk_015, ffp, ha', hh', hc', hk']; ring
  · simp [slk_023, ffp, ha', hb', hh', hc', he', hk']; ring
  · simp [slk_035, ffp, ha', hb', hh', hc', he', hk']; ring
  · simp [slk_124, ffp, hb', hh', he', hk']; ring
  · simp [slk_1456, ffp, hh', hk']; ring
  · simp [slk_234, ffp, ha', hb', hh', hc', he', hk']; ring
  · simp [slk_346, ffp, ha', hb', hh', hc', he', hk', hs', ht']; ring
  · simp [slk_356, ffp, ha', hb', hh', hc', he', hk', hs', ht']; ring

/-- The rim 1235 with `x2` below `x1` and `x3` below `x5`. -/
theorem rimM1235 (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) {v0 v1 : ℝ³}
    (hU : ∀ t ∈ ({0, 1, 2, 3} : Finset (Fin 9)), 0 < ⟪(s0x_fac29 N.facets).N t, v0⟫ ∨
      ⟪(s0x_fac29 N.facets).N t, v0⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N t, v1⟫)
    (hDn : ∀ t ∈ ({4, 5, 6, 7, 8} : Finset (Fin 9)), 0 < -⟪(s0x_fac29 N.facets).N t, v0⟫ ∨
      -⟪(s0x_fac29 N.facets).N t, v0⟫ = 0 ∧ 0 < -⟪(s0x_fac29 N.facets).N t, v1⟫)
    (z21 : ⟪x 2, v0⟫ < ⟪x 1, v0⟫) (z35 : ⟪x 3, v0⟫ < ⟪x 5, v0⟫) : False := by
  set F := s0x_fac29 N.facets with hF
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 4) (by norm_num)
    (c := (![1, 2, 3, 5] : ZMod 4 → Fin 7))
    (by have h : Function.Injective (![1, 2, 3, 5] : Fin 4 → Fin 7) := by decide
        exact h) (U := {0, 1, 2, 3}) (Dn := {4, 5, 6, 7, 8})
    (by unfold S0xCycUD; decide) v0 v1 0 (fun t ht => (hU t ht).imp id fun h => ⟨h.1, Or.inl h.2⟩)
    (fun t ht => (hDn t ht).imp id fun h => ⟨h.1, Or.inl h.2⟩)
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) := by omega
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hcase
  · rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have m1 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m1
      have m2 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m2
      have m3 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m3
      have m4 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m4
      simp at m1 m2 m3 m4
      linarith

/-- The rim 12305, when facet 035 has changed sides. -/
theorem rimM12305 (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) {v0 v1 : ℝ³}
    (hU : ∀ t ∈ ({0, 1, 2} : Finset (Fin 9)), 0 < ⟪(s0x_fac29 N.facets).N t, v0⟫ ∨
      ⟪(s0x_fac29 N.facets).N t, v0⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N t, v1⟫)
    (hDn : ∀ t ∈ ({3, 4, 5, 6, 7, 8} : Finset (Fin 9)), 0 < -⟪(s0x_fac29 N.facets).N t, v0⟫ ∨
      -⟪(s0x_fac29 N.facets).N t, v0⟫ = 0 ∧ 0 < -⟪(s0x_fac29 N.facets).N t, v1⟫)
    (z21 : ⟪x 2, v0⟫ < ⟪x 1, v0⟫) (z30 : ⟪x 3, v0⟫ < ⟪x 0, v0⟫) (z15 : ⟪x 1, v0⟫ < ⟪x 5, v0⟫) : False := by
  set F := s0x_fac29 N.facets with hF
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
    (c := (![1, 2, 3, 0, 5] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![1, 2, 3, 0, 5] : Fin 5 → Fin 7) := by decide
        exact h) (U := {0, 1, 2}) (Dn := {3, 4, 5, 6, 7, 8})
    (by unfold S0xCycUD; decide) v0 v1 0 (fun t ht => (hU t ht).imp id fun h => ⟨h.1, Or.inl h.2⟩)
    (fun t ht => (hDn t ht).imp id fun h => ⟨h.1, Or.inl h.2⟩)
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨ (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨ (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have m1 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m1
      have m2 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m2
      have m3 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m3
      have m4 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m4
      simp at m1 m2 m3 m4
      linarith

/-- The rim 1205, when the facets 023 and 035 have changed sides. -/
theorem rimM1205 (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) {v0 v1 : ℝ³}
    (hU : ∀ t ∈ ({0, 1} : Finset (Fin 9)), 0 < ⟪(s0x_fac29 N.facets).N t, v0⟫ ∨
      ⟪(s0x_fac29 N.facets).N t, v0⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N t, v1⟫)
    (hDn : ∀ t ∈ ({2, 3, 4, 5, 6, 7, 8} : Finset (Fin 9)), 0 < -⟪(s0x_fac29 N.facets).N t, v0⟫ ∨
      -⟪(s0x_fac29 N.facets).N t, v0⟫ = 0 ∧ 0 < -⟪(s0x_fac29 N.facets).N t, v1⟫)
    (z21 : ⟪x 2, v0⟫ < ⟪x 1, v0⟫) (z15 : ⟪x 1, v0⟫ < ⟪x 5, v0⟫) : False := by
  set F := s0x_fac29 N.facets with hF
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 4) (by norm_num)
    (c := (![1, 2, 0, 5] : ZMod 4 → Fin 7))
    (by have h : Function.Injective (![1, 2, 0, 5] : Fin 4 → Fin 7) := by decide
        exact h) (U := {0, 1}) (Dn := {2, 3, 4, 5, 6, 7, 8})
    (by unfold S0xCycUD; decide) v0 v1 0 (fun t ht => (hU t ht).imp id fun h => ⟨h.1, Or.inl h.2⟩)
    (fun t ht => (hDn t ht).imp id fun h => ⟨h.1, Or.inl h.2⟩)
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) := by omega
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hcase
  · rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have m1 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m1
      have m2 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m2
      have m3 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m3
      have m4 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m4
      simp at m1 m2 m3 m4
      linarith

/-- **The row of the moving view**, strict form: at `W = -a' X + b' Y` between `x5 - x6` and `x1 - x4`. -/
theorem rowW0 (N : NF29 x) (hN : IsNopert (univ.image x)) (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hs : 1 < s)
    (hg : 0 < 1 + c - k) (h1 : h ≤ 1) (hq : a * (1 - k) - c * (1 - h) ≤ 0) (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    {a' b' : ℝ} (ha : 0 < a') (hb : 0 < b') (hab : s * b' < (1 - t) * a')
    (z5 : 0 < ⟪x 5 - x 1, b' • (x 5 - x 1) - a' • (x 4 - x 1)⟫) (z4 : ⟪x 4 - x 1, b' • (x 5 - x 1) - a' • (x 4 - x 1)⟫ < 0)
    (z3 : ⟪x 3 - x 1, b' • (x 5 - x 1) - a' • (x 4 - x 1)⟫ < 0) (z2 : ⟪x 2 - x 1, b' • (x 5 - x 1) - a' • (x 4 - x 1)⟫ < 0) : False := by
  have hn : ¬ LexAny29 (s0x_fac29 N.facets) := fun hlex => hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj hlex)
  have hD := stageG_D2pos N
  have eY : b' • (x 5 - x 1) - a' • (x 4 - x 1) = Y N a' (-b') 0 := by simp only [Y]; module
  have eZ : x 3 - x 1 = Y N 0 0 (-1) := by simp only [Y]; module
  have e0 : x 0 - x 1 = h • (x 3 - x 1) - a • (x 4 - x 1) + b • (x 5 - x 1) := by
    rw [L.ha, L.hb, L.hh, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  set W := b' • (x 5 - x 1) - a' • (x 4 - x 1) with hW
  have hK := H.x0F4
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have hs1 := sub_pos.2 hs
  have y0 := congrArg (fun y => ⟪y, W⟫) e0
  simp only [inner_add_left, inner_sub_left (_ • _) (_ • _), real_inner_smul_left] at y0
  have d03 : ⟪x 3 - x 1, W⟫ < ⟪x 0 - x 1, W⟫ := by
    linarith [mul_nonneg (sub_nonneg.2 h1) (neg_pos.2 z3).le, mul_pos H.ha (neg_pos.2 z4), mul_pos H.hb z5]
  simp only [inner_sub_left (x _) (x _) W] at z5 z4 z3 z2 d03
  have F := fun i => inner_N_Y N L a' (-b') 0 i
  have G := fun i => inner_N_Y N L 0 0 (-1) i
  rw [← eY] at F
  rw [← eZ] at G
  have p0 : 0 < ⟪(s0x_fac29 N.facets).N 0, W⟫ := by
    rw [F 0]; refine mul_pos hD ?_; simp [ffp]
    have : 0 < s * ((k * b + h * e) * a' - (k * a - h * c) * b') := by linarith [mul_pos hL ha, mul_pos hK (sub_pos.2 hab)]
    linarith [pos_of_mul_pos_right this H.hs.le]
  have p1 : 0 < ⟪(s0x_fac29 N.facets).N 1, W⟫ := by
    rw [F 1]; refine mul_pos hD ?_; simp [ffp]; linarith [mul_pos H.hh ha]
  have n4 : ⟪(s0x_fac29 N.facets).N 4, W⟫ < 0 := by
    rw [F 4]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]; linarith [mul_pos H.hk hb]
  have n5 : ⟪(s0x_fac29 N.facets).N 5, W⟫ = 0 := by rw [F 5]; simp [ffp]
  have n5' : ⟪(s0x_fac29 N.facets).N 5, x 3 - x 1⟫ < 0 := by
    rw [G 5]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]
  have n6 : ⟪(s0x_fac29 N.facets).N 6, W⟫ < 0 := by
    rw [F 6]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]; linarith [mul_pos H.he ha, mul_pos hg hb]
  have n7 : ⟪(s0x_fac29 N.facets).N 7, W⟫ < 0 := by
    rw [F 7]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]; linarith [mul_pos H.ht ha, mul_pos hs1 hb]
  have n8 : ⟪(s0x_fac29 N.facets).N 8, W⟫ < 0 := by
    rw [F 8]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]; linarith
  have p2' : 0 < ⟪(s0x_fac29 N.facets).N 2, x 3 - x 1⟫ := by
    rw [G 2]; refine mul_pos hD ?_; simp [ffp]; linarith
  have p3' : 0 < ⟪(s0x_fac29 N.facets).N 3, x 3 - x 1⟫ := by
    rw [G 3]; refine mul_pos hD ?_; simp [ffp]; linarith [H.ha]
  have lnk : 0 ≤ a * ⟪(s0x_fac29 N.facets).N 2, W⟫ + (a * (1 - k) - c * (1 - h)) * ⟪(s0x_fac29 N.facets).N 3, W⟫ := by
    rw [F 2, F 3]
    have : 0 ≤ N.D ^ 2 * (a' * ((1 - h) * ((a * e + b * c) + (a * (1 - k) - c * (1 - h))))) :=
      mul_nonneg hD.le (mul_nonneg ha.le (mul_nonneg (sub_nonneg.2 h1) H.x5F2.le))
    refine le_of_le_of_eq this ?_
    simp [ffp]; ring
  rcases lt_or_ge ⟪(s0x_fac29 N.facets).N 2, W⟫ 0 with n2 | p2
  · have n3 : ⟪(s0x_fac29 N.facets).N 3, W⟫ < 0 := by
      by_contra h'
      push Not at h'
      linarith [mul_pos H.ha (neg_pos.2 n2), mul_nonneg (neg_nonneg.2 hq) h']
    exact rimM1205 N hn (v0 := W) (v1 := x 3 - x 1)
      (fun i hi => by
        fin_cases i <;> first
          | exact absurd hi (by decide)
          | exact Or.inl p0
          | exact Or.inl p1)
      (fun i hi => by
        fin_cases i <;> first
          | exact absurd hi (by decide)
          | exact Or.inl (neg_pos.2 n2)
          | exact Or.inl (neg_pos.2 n3)
          | exact Or.inl (neg_pos.2 n4)
          | exact Or.inr ⟨by rw [neg_eq_zero]; exact n5, neg_pos.2 n5'⟩
          | exact Or.inl (neg_pos.2 n6)
          | exact Or.inl (neg_pos.2 n7)
          | exact Or.inl (neg_pos.2 n8))
      (by linarith) (by linarith)
  · rcases lt_or_ge ⟪(s0x_fac29 N.facets).N 3, W⟫ 0 with n3 | p3
    · exact rimM12305 N hn (v0 := W) (v1 := x 3 - x 1)
        (fun i hi => by
          fin_cases i <;> first
            | exact absurd hi (by decide)
            | exact Or.inl p0
            | exact Or.inl p1
            | exact p2.lt_or_eq.imp id fun h => ⟨h.symm, p2'⟩)
        (fun i hi => by
          fin_cases i <;> first
            | exact absurd hi (by decide)
            | exact Or.inl (neg_pos.2 n3)
            | exact Or.inl (neg_pos.2 n4)
            | exact Or.inr ⟨by rw [neg_eq_zero]; exact n5, neg_pos.2 n5'⟩
            | exact Or.inl (neg_pos.2 n6)
            | exact Or.inl (neg_pos.2 n7)
            | exact Or.inl (neg_pos.2 n8))
        (by linarith) (by linarith) (by linarith)
    · exact rimM1235 N hn (v0 := W) (v1 := x 3 - x 1)
        (fun i hi => by
          fin_cases i <;> first
            | exact absurd hi (by decide)
            | exact Or.inl p0
            | exact Or.inl p1
            | exact p2.lt_or_eq.imp id fun h => ⟨h.symm, p2'⟩
            | exact p3.lt_or_eq.imp id fun h => ⟨h.symm, p3'⟩)
        (fun i hi => by
          fin_cases i <;> first
            | exact absurd hi (by decide)
            | exact Or.inl (neg_pos.2 n4)
            | exact Or.inr ⟨by rw [neg_eq_zero]; exact n5, neg_pos.2 n5'⟩
            | exact Or.inl (neg_pos.2 n6)
            | exact Or.inl (neg_pos.2 n7)
            | exact Or.inl (neg_pos.2 n8))
        (by linarith) (by linarith)

theorem eps1 {p q : ℝ} (hp : p < 0) : ∃ d, 0 < d ∧ ∀ ε, 0 < ε → ε ≤ d → p + ε * q < 0 := by
  refine ⟨-p / (2 * (|q| + 1)), div_pos (by linarith) (by positivity), fun ε h0 h => ?_⟩
  rw [le_div_iff₀ (by positivity)] at h
  linarith [mul_le_mul_of_nonneg_left (le_abs_self q) h0.le, mul_nonneg h0.le (abs_nonneg q)]

/-- **The row of the moving view**: `0 ≤ ⟪x2 - x1, W⟫` at `W = -a' X + b' Y` between `x5 - x6` and `x1 - x4`, if `x5` is not below `x1`, and `x3`, `x4` are. -/
theorem rowW (N : NF29 x) (hN : IsNopert (univ.image x)) (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hs : 1 < s)
    (hg : 0 < 1 + c - k) (h1 : h ≤ 1) (hq : a * (1 - k) - c * (1 - h) ≤ 0) (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    {a' b' : ℝ} (ha : 0 < a') (hb : 0 ≤ b') (hab : s * b' < (1 - t) * a')
    (z5 : 0 ≤ ⟪x 5 - x 1, b' • (x 5 - x 1) - a' • (x 4 - x 1)⟫) (z4 : ⟪x 4 - x 1, b' • (x 5 - x 1) - a' • (x 4 - x 1)⟫ < 0)
    (z3 : ⟪x 3 - x 1, b' • (x 5 - x 1) - a' • (x 4 - x 1)⟫ < 0) : 0 ≤ ⟪x 2 - x 1, b' • (x 5 - x 1) - a' • (x 4 - x 1)⟫ := by
  by_contra z2
  push Not at z2
  have hyy : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  obtain ⟨d1, h1', k1⟩ := eps1 (q := ⟪x 4 - x 1, x 5 - x 1⟫) z4
  obtain ⟨d2, h2', k2⟩ := eps1 (q := ⟪x 3 - x 1, x 5 - x 1⟫) z3
  obtain ⟨d3, h3', k3⟩ := eps1 (q := ⟪x 2 - x 1, x 5 - x 1⟫) z2
  obtain ⟨d4, h4', k4⟩ := eps1 (q := s) (sub_neg.2 hab)
  set ε := min (min d1 d2) (min d3 d4) with hε
  have h0 : 0 < ε := lt_min (lt_min h1' h2') (lt_min h3' h4')
  have l1 : ε ≤ d1 := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : ε ≤ d2 := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : ε ≤ d3 := (min_le_right _ _).trans (min_le_left _ _)
  have l4 : ε ≤ d4 := (min_le_right _ _).trans (min_le_right _ _)
  have eW : (b' + ε) • (x 5 - x 1) - a' • (x 4 - x 1) = (b' • (x 5 - x 1) - a' • (x 4 - x 1)) + ε • (x 5 - x 1) := by module
  refine rowW0 N hN L H hs hg h1 hq hL ha (b' := b' + ε) (by linarith) (by linarith [k4 ε h0 l4]) ?_ ?_ ?_ ?_ <;>
    rw [eW, inner_add_right, real_inner_smul_right]
  · linarith [mul_pos h0 hyy]
  · exact k1 ε h0 l1
  · exact k2 ε h0 l2
  · exact k3 ε h0 l3

set_option maxHeartbeats 800000 in
/-- **`x2` is below `x3` at `Q`** in the region. -/
theorem belowM (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : RegionMove0 a b h c e k s t) : ⟪x 2 - x 3, QQ x h k⟫ < 0 := by
  have G := R.toGuardT
  obtain ⟨-, h5, h34⟩ := rowsT' N hN ha2 hb0 L H G (by linarith [R.hm])
  have hqP := qP_pos N hN hOB L H G R.hL h34
  have hs1 := sub_pos.2 G.hs
  have hK := H.x0F4
  have hah := sub_pos.2 G.hah
  have hH : 0 < k * b + h * e := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  have hg := G.hg
  have hal := G.hal
  have hkh := sub_pos.2 G.hhk
  obtain ⟨hbp, -⟩ := signsP N hOB
  have eB : x 4 - x 6 = (1 - s) • (x 4 - x 1) - t • (x 5 - x 1) := by rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have eC : x 5 - x 6 = (1 - t) • (x 5 - x 1) - s • (x 4 - x 1) := by rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have eV := D_V N L
  have eT := TT_V (a := a) (h := h) (c := c) (e := e) (k := k) N
  have e0 := g_x0 N L
  have e2 := hg_x2 N L
  have eQ := QQ_eq N L
  by_contra hd
  push Not at hd
  set X := x 4 - x 1 with hX
  set Yv := x 5 - x 1 with hYv
  set P := x 3 - x 4 with hP
  set D := x 2 - x 3 with hD
  set T := TT x a h c e k with hT
  have e14 : x 1 - x 4 = -X := by rw [hX]; abel
  have e24 : x 2 - x 4 = D + P := by rw [hD, hP]; abel
  have e20 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 5) - Yv := by rw [hYv]; abel
  have e50 : x 5 - x 0 = -(x 0 - x 5) := by abel
  have e02 : x 0 - x 2 = -(x 2 - x 0) := by abel
  have aYT : ⟪Yv, T⟫ = (h * c + a * (1 - k)) * ⟪Yv, P⟫ + (a - h) * ⟪Yv, D⟫ := by
    rw [hT, TT_eq N L, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have aQ : ⟪D, QQ x h k⟫ = -((k * a - h * c) * ⟪X, D⟫) + (k * b + h * e) * ⟪Yv, D⟫ := by
    rw [eQ, e14, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_neg_right, real_inner_comm X D, real_inner_comm Yv D]; ring
  have aQP : ⟪QQ x h k, P⟫ = -((k * a - h * c) * ⟪X, P⟫) + (k * b + h * e) * ⟪Yv, P⟫ := by
    rw [eQ, e14, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_neg_left]; ring
  have aBP : ⟪x 4 - x 6, P⟫ = (1 - s) * ⟪X, P⟫ - t * ⟪Yv, P⟫ := by rw [eB, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have aCP : ⟪x 5 - x 6, P⟫ = (1 - t) * ⟪Yv, P⟫ - s * ⟪X, P⟫ := by rw [eC, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have aBD : ⟪x 4 - x 6, D⟫ = (1 - s) * ⟪X, D⟫ - t * ⟪Yv, D⟫ := by rw [eB, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have aCD : ⟪x 5 - x 6, D⟫ = (1 - t) * ⟪Yv, D⟫ - s * ⟪X, D⟫ := by rw [eC, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have aPT : ⟪P, T⟫ = h * (1 + c - k) * ⟪P, P⟫ - (a - h) * ((1 + c - k) * ⟪X, P⟫ + e * ⟪Yv, P⟫) := by
    rw [eT, inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm X P, real_inner_comm Yv P]
  have aPD : ⟪P, D⟫ = (k - 1) * ⟪P, P⟫ - ((1 + c - k) * ⟪X, P⟫ + e * ⟪Yv, P⟫) := by
    rw [eV, inner_sub_right, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm X P, real_inner_comm Yv P]
  have aDD : ⟪D, D⟫ = (k - 1) * ⟪P, D⟫ - ((1 + c - k) * ⟪X, D⟫ + e * ⟪Yv, D⟫) := by
    nth_rewrite 1 [eV]
    rw [inner_sub_left, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have a0 : ∀ z, (1 + c - k) * ⟪x 0 - x 5, z⟫ = ⟪T, z⟫ - ((1 + c - k) * (1 - b) - e * (a - h)) * ⟪Yv, z⟫ := by
    intro z; rw [← real_inner_smul_left, e0, inner_sub_left, real_inner_smul_left]
  have a2 : ∀ z, h * (1 + c - k) * ⟪x 2 - x 1, z⟫ =
      k * ⟪T, z⟫ + (1 + c - k) * (k * a - h * c) * ⟪X, z⟫ + e * (k * a - h * (1 + c)) * ⟪Yv, z⟫ := by
    intro z; rw [← real_inner_smul_left, e2, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  -- the sign of `⟪Y, P⟫`
  have hYP : 0 < ⟪Yv, P⟫ := by
    by_contra hn
    push Not at hn
    have i1 : 0 < (k * a - h * c) * -⟪X, P⟫ := by linarith [mul_nonneg hH.le (neg_nonneg.2 hn)]
    have i2 := pos_of_mul_pos_right i1 hK.le
    linarith [mul_pos hs1 i2, mul_nonneg H.ht.le (neg_nonneg.2 hn)]
  have f1 : (h * c + a * (1 - k)) * ⟪Yv, P⟫ ≤ (a - h) * -⟪Yv, D⟫ := by linarith
  have hdY : 0 < -⟪Yv, D⟫ := pos_of_mul_pos_right ((mul_pos hal hYP).trans_le f1) hah.le
  have f2 : (k * b + h * e) * -⟪Yv, D⟫ ≤ (k * a - h * c) * -⟪X, D⟫ := by linarith
  have hdX : 0 < -⟪X, D⟫ := pos_of_mul_pos_right ((mul_pos hH hdY).trans_le f2) hK.le
  have hBD : 0 < ⟪x 4 - x 6, D⟫ := by rw [aBD]; linarith [mul_pos hs1 hdX, mul_pos H.ht hdY]
  have hCD' : (s * (k * b + h * e) - (1 - t) * (k * a - h * c)) * -⟪Yv, D⟫ ≤ (k * a - h * c) * ⟪x 5 - x 6, D⟫ := by
    rw [aCD]; linarith [mul_le_mul_of_nonneg_left f2 H.hs.le]
  have hCD : 0 < ⟪x 5 - x 6, D⟫ := pos_of_mul_pos_right ((mul_pos R.hL hdY).trans_le hCD') hK.le
  -- the exchange at `P`
  have ex := PRows.exchange2 N hN hOB (by linarith [L.ha, L.hh, G.hah])
    (by have := G.hHM; rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk] at this; linarith)
  rw [← hP] at ex
  have b0 := a0 P
  have b2 := a2 P
  have b20 : ⟪x 2 - x 0, P⟫ = ⟪x 2 - x 1, P⟫ - ⟪x 0 - x 5, P⟫ - ⟪Yv, P⟫ := by rw [e20, inner_sub_left, inner_sub_left]
  rw [e02, e50, inner_neg_left, inner_neg_left] at ex
  rw [real_inner_comm P T] at b0 b2
  have hhg := mul_pos H.hh hg
  have hm := R.hm
  set yP := ⟪Yv, P⟫
  set xP := ⟪X, P⟫
  set yD := ⟪Yv, D⟫ with hyD
  set xD := ⟪X, D⟫ with hxD
  set tP := ⟪P, T⟫
  set K := k * a - h * c with hKd
  set Hh := k * b + h * e with hHd
  set g := 1 + c - k with hgd
  set al := h * c + a * (1 - k) with hald
  set m1 := g * (1 - b) - e * (a - h) with hm1
  set ka := h * (1 + e) - k * (1 - b) with hka
  have hW : (g * Hh + e * K) * (al * yP) ≤ K * (a - h) * (g * -xD + e * -yD) := by
    have i1 := mul_le_mul_of_nonneg_left f2 (mul_pos hah hg).le
    have i2 := mul_le_mul_of_nonneg_left f1 (add_pos (mul_pos hg hH) (mul_pos H.he hK)).le
    linarith
  have cas : ((1 - t) * K ≤ s * ka ∧ ⟪x 5 - x 6, P⟫ ≤ 0 ∧ m1 * yP ≤ tP ∧ (k - h) * tP + g * K * xP ≤ (g * ka + (k - h) * m1) * yP) ∨
      (s * ka ≤ (1 - t) * K ∧ tP ≤ m1 * yP ∧ s * xP ≤ (1 - t) * yP ∧ ka * yP ≤ K * xP) := by
    have idk : h * (g - m1) - e * (k * a - h * (1 + c)) = g * ka + (k - h) * m1 := by rw [hm1, hka, hgd]; ring
    rcases ex with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩
    · right
      have i1 : tP ≤ m1 * yP := by linarith [mul_nonneg hg.le (neg_nonneg.2 x2)]
      have i2 : s * xP ≤ (1 - t) * yP := by linarith
      have i3 : g * (ka * yP) ≤ g * (K * xP) := by
        have j1 := mul_nonneg hhg.le (show 0 ≤ ⟪x 2 - x 0, P⟫ by linarith)
        rw [b20] at j1
        linarith [mul_le_mul_of_nonneg_left i1 hkh.le, congrArg (fun z => z * yP) idk, congrArg (fun z => h * z) b0]
      have i4 := le_of_mul_le_mul_left i3 hg
      refine ⟨?_, i1, i2, i4⟩
      refine le_of_mul_le_mul_right (a := yP) ?_ hYP
      linarith [mul_le_mul_of_nonneg_left i4 H.hs.le, mul_le_mul_of_nonneg_left i2 hK.le]
    · left
      have i1 : m1 * yP ≤ tP := by linarith [mul_nonneg hg.le (show 0 ≤ ⟪x 0 - x 5, P⟫ by linarith)]
      have i2 : (1 - t) * yP ≤ s * xP := by linarith
      have i5 : (k - h) * tP + g * K * xP ≤ (g * ka + (k - h) * m1) * yP := by
        have j1 := mul_nonneg hhg.le (neg_nonneg.2 x2)
        rw [b20] at j1
        linarith [congrArg (fun z => z * yP) idk, congrArg (fun z => h * z) b0]
      have i3 : g * (K * xP) ≤ g * (ka * yP) := by linarith [mul_le_mul_of_nonneg_left i1 hkh.le]
      have i4 := le_of_mul_le_mul_left i3 hg
      refine ⟨?_, x1, i1, i5⟩
      refine le_of_mul_le_mul_right (a := yP) ?_ hYP
      linarith [mul_le_mul_of_nonneg_left i4 H.hs.le, mul_le_mul_of_nonneg_left i2 hK.le]
  -- the second case of the exchange
  rcases cas with ⟨-, o1, i1, i2⟩ | ⟨o, -, -, -⟩
  swap
  · exact absurd o (not_le.2 R.hor)
  have hxX : (1 - t) * yP ≤ s * xP := by linarith
  have hxP : 0 < xP := pos_of_mul_pos_right ((mul_pos (sub_pos.2 G.ht1) hYP).trans_le hxX) H.hs.le
  have hyy : 0 < ⟪Yv, Yv⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hxx : 0 < ⟪X, X⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hdet : 0 < ⟪X, X⟫ * ⟪Yv, Yv⟫ - ⟪X, Yv⟫ ^ 2 := by
    by_contra hcon
    push Not at hcon
    have hZ : ⟪⟪Yv, Yv⟫ • X - ⟪X, Yv⟫ • Yv, ⟪Yv, Yv⟫ • X - ⟪X, Yv⟫ • Yv⟫ = ⟪Yv, Yv⟫ * (⟪X, X⟫ * ⟪Yv, Yv⟫ - ⟪X, Yv⟫ ^ 2) := by
      simp only [inner_sub_left (_ • _) (_ • _), inner_sub_right _ (_ • _) (_ • _), real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm X Yv]; ring
    have hZ0 : ⟪Yv, Yv⟫ • X - ⟪X, Yv⟫ • Yv = 0 := by
      rw [← real_inner_self_nonpos, hZ]; exact mul_nonpos_of_nonneg_of_nonpos hyy.le hcon
    have q0 : ⟪(s0x_fac29 N.facets).N 1, Yv⟫ = 0 := edge_zero (s0x_fac29 N.facets) 1 (by decide) (by decide)
    have q1 : ⟪(s0x_fac29 N.facets).N 1, X⟫ < 0 := edge_neg (s0x_fac29 N.facets) 1 (by decide) (by decide)
    have q2 := congrArg (fun y => ⟪(s0x_fac29 N.facets).N 1, y⟫) hZ0
    simp only [inner_sub_right _ (_ • _) (_ • _), real_inner_smul_right, inner_zero_right, q0] at q2
    linarith [mul_neg_of_pos_of_neg hyy q1]
  -- the Gram numbers of the base plane
  have axD : xD = (k - 1) * xP - (g * ⟪X, X⟫ + e * ⟪X, Yv⟫) := by
    rw [hxD, eV, inner_sub_right, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have ayD : yD = (k - 1) * yP - (g * ⟪X, Yv⟫ + e * ⟪Yv, Yv⟫) := by
    rw [hyD, eV, inner_sub_right, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm X Yv]
  have hBC : s * (s - 1) * ⟪X, X⟫ - ((s - 1) * (1 - t) - s * t) * ⟪X, Yv⟫ - t * (1 - t) * ⟪Yv, Yv⟫ ≤ 0 := by
    have h' := hOB.2.2
    rw [eB, eC] at h'
    simp only [inner_sub_left (_ • _) (_ • _), inner_sub_right _ (_ • _) (_ • _), real_inner_smul_left, real_inner_smul_right] at h'
    rw [real_inner_comm X Yv] at h'
    linarith
  have e31 : x 3 - x 1 = P + X := by rw [hX, hP]; abel
  have e21 : x 2 - x 1 = D + P + X := by rw [hD, hX, hP]; abel
  have a21 : ∀ z, ⟪x 2 - x 1, z⟫ = k * ⟪P, z⟫ + (k - c) * ⟪X, z⟫ - e * ⟪Yv, z⟫ := by
    intro z; rw [e21, inner_add_left, inner_add_left, eV, inner_sub_left, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hgd]; ring
  -- the moving view
  have hS1 : 0 < ⟪X, Yv⟫ → k * (⟪Yv, Yv⟫ * xP - ⟪X, Yv⟫ * yP) ≤ (c - k) * (⟪X, X⟫ * ⟪Yv, Yv⟫ - ⟪X, Yv⟫ ^ 2) := by
    intro hxy
    by_contra hcon
    push Not at hcon
    have aW : ∀ z, ⟪z, ⟪X, Yv⟫ • Yv - ⟪Yv, Yv⟫ • X⟫ = ⟪X, Yv⟫ * ⟪z, Yv⟫ - ⟪Yv, Yv⟫ * ⟪z, X⟫ := by
      intro z; rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    have hPX : ⟪P, X⟫ = xP := real_inner_comm X P
    have hPY : ⟪P, Yv⟫ = yP := real_inner_comm Yv P
    have hYX : ⟪Yv, X⟫ = ⟪X, Yv⟫ := real_inner_comm X Yv
    have hCY : s * ⟪X, Yv⟫ < (1 - t) * ⟪Yv, Yv⟫ := by
      have hcc : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
      have eSY : (s + t - 1) • Yv = (s - 1) • (x 5 - x 6) - s • (x 4 - x 6) := by rw [eB, eC]; module
      have f := congrArg (fun y => ⟪x 5 - x 6, y⟫) eSY
      simp only [inner_sub_right _ (_ • _) (_ • _), real_inner_smul_right] at f
      have f' : ⟪x 5 - x 6, Yv⟫ = (1 - t) * ⟪Yv, Yv⟫ - s * ⟪X, Yv⟫ := by rw [eC, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
      have hsg : 0 < s + t - 1 := by linarith [H.hst]
      have i3 : 0 < (s + t - 1) * ⟪x 5 - x 6, Yv⟫ := by
        rw [f, real_inner_comm (x 4 - x 6) (x 5 - x 6)]
        linarith [mul_pos hs1 hcc, mul_nonneg H.hs.le (neg_nonneg.2 hOB.2.2)]
      linarith [pos_of_mul_pos_right i3 hsg.le]
    have w4 : ⟪X, ⟪X, Yv⟫ • Yv - ⟪Yv, Yv⟫ • X⟫ < 0 := by rw [aW]; linarith
    have w2 : ⟪x 2 - x 1, ⟪X, Yv⟫ • Yv - ⟪Yv, Yv⟫ • X⟫ < 0 := by rw [a21, aW, aW, aW, hPX, hPY, hYX]; linarith
    have w3 : ⟪x 3 - x 1, ⟪X, Yv⟫ • Yv - ⟪Yv, Yv⟫ • X⟫ < 0 := by
      refine neg_of_mul_neg_right (a := k) ?_ H.hk.le
      rw [e31, inner_add_left]
      rw [a21, aW Yv, hYX] at w2
      linarith [mul_pos H.hc (neg_pos.2 w4)]
    exact absurd (rowW N hN L H G.hs hg R.h1 R.hq R.hL hyy hxy.le hCY (by rw [aW Yv, hYX]; linarith) w4 w3) (not_le.2 w2)
  have hS2 : ⟪X, Yv⟫ ≤ 0 → k * xP ≤ (c - k) * ⟪X, X⟫ + e * ⟪X, Yv⟫ := by
    intro hxy
    have aW : ∀ z, ⟪z, (0 : ℝ) • Yv - (1 : ℝ) • X⟫ = -⟪z, X⟫ := by
      intro z; rw [zero_smul, one_smul, zero_sub, inner_neg_right]
    have hPX : ⟪P, X⟫ = xP := real_inner_comm X P
    have hYX : ⟪Yv, X⟫ = ⟪X, Yv⟫ := real_inner_comm X Yv
    have := rowW N hN L H G.hs hg R.h1 R.hq R.hL (a' := 1) (b' := 0) one_pos le_rfl (by linarith [G.ht1])
      (by rw [aW, hYX]; linarith) (by rw [aW]; linarith) (by rw [aW, e31, inner_add_left, hPX]; linarith)
    rw [a21, aW, aW, aW, hPX, hYX] at this
    linarith
  -- scale to `⟪Y, P⟫ = 1`
  have hy0 := hYP.ne'
  obtain ⟨xx, hxx'⟩ : ∃ z, ⟪X, X⟫ = yP * z := ⟨_, (mul_div_cancel₀ _ hy0).symm⟩
  obtain ⟨xy, hxy'⟩ : ∃ z, ⟪X, Yv⟫ = yP * z := ⟨_, (mul_div_cancel₀ _ hy0).symm⟩
  obtain ⟨yy, hyy'⟩ : ∃ z, ⟪Yv, Yv⟫ = yP * z := ⟨_, (mul_div_cancel₀ _ hy0).symm⟩
  obtain ⟨xq, hxq⟩ : ∃ z, xP = yP * z := ⟨_, (mul_div_cancel₀ _ hy0).symm⟩
  obtain ⟨tt, htt⟩ : ∃ z, tP = yP * z := ⟨_, (mul_div_cancel₀ _ hy0).symm⟩
  rw [hxx', hxy', hyy'] at hBC hS1
  rw [hxx', hxy'] at hS2 axD
  rw [hxy', hyy'] at ayD
  rw [hxx'] at hxx
  rw [hyy'] at hyy
  rw [hxq] at axD hxX i2 hS1 hS2 aQP
  rw [htt] at i1 i2
  have pyy : 0 < yy := pos_of_mul_pos_right hyy hYP.le
  have pxx : 0 < xx := pos_of_mul_pos_right hxx hYP.le
  have sc : ∀ {p q : ℝ}, yP * p ≤ yP * q → p ≤ q := fun h => le_of_mul_le_mul_left h hYP
  have kx : 1 - t ≤ s * xq := sc (by linarith)
  have kQ : K * xq ≤ Hh := sc (by linarith)
  have kYT : h * g ≤ (a - h) * (g * xy + e * yy) := sc (by rw [ayD] at f1; rw [hald, hgd] at *; linarith)
  have kDQ : Hh * (g * xy + e * yy + (1 - k)) ≤ K * (g * xx + e * xy + (1 - k) * xq) := sc (by rw [axD, ayD] at f2; linarith)
  have kz : (k - h) * tt + g * K * xq ≤ g * ka + (k - h) * m1 := sc (by linarith)
  have kBC : s * (s - 1) * xx - ((s - 1) * (1 - t) - s * t) * xy - t * (1 - t) * yy ≤ 0 := by
    refine sc ?_; linarith
  have kS1 : 0 < xy → k * (yy * xq - xy) ≤ (c - k) * (xx * yy - xy ^ 2) := by
    intro h'
    have := hS1 (mul_pos hYP h')
    refine sc (sc ?_); linarith
  have kS2 : xy ≤ 0 → k * xq ≤ (c - k) * xx + e * xy := by
    intro h'
    have := hS2 (mul_nonpos_of_nonneg_of_nonpos hYP.le h')
    refine sc ?_; linarith
  have hth : 0 < t * g - (s - 1) * e := H.x2F7
  have idD : h * g * ⟪D + P, D⟫ = h * g * (g * -xD + e * -yD) - k * (1 - k) * tP - k * al * (g * xP + e * yP) := by
    rw [inner_add_left, aDD, aPD, aPT, hald, hgd]; ring
  rcases R.hE with E | E
  · -- `1 ≤ k`: the pentagon at `-V`
    have hk1 := E.hk
    set Rn := -(g • X + e • Yv) with hRn
    have hk0 := sub_nonneg.2 hk1
    have eR : Rn = D - (k - 1) • P := by rw [hRn, eV]; abel
    have aR : ∀ z, ⟪z, Rn⟫ = ⟪z, D⟫ - (k - 1) * ⟪z, P⟫ := by intro z; rw [eR, inner_sub_right, real_inner_smul_right]
    have idR : ⟪D + P, Rn⟫ = (g * -xD + e * -yD) - (g * xP + e * yP) := by
      rw [aR, inner_add_left, inner_add_left, aDD, real_inner_comm P D, aPD]; ring
    have far : ⟪D + P, Rn⟫ ≤ 0 := by
      by_contra main
      push Not at main
      have hBR : 0 < ⟪x 4 - x 6, Rn⟫ := by rw [aR]; linarith [mul_nonneg hk0 (neg_pos.2 hbp).le]
      have hCR : 0 < ⟪x 5 - x 6, Rn⟫ := by rw [aR]; linarith [mul_nonneg hk0 (neg_nonneg.2 o1)]
      have hTR : 0 < ⟪T, Rn⟫ := by
        refine pos_of_mul_pos_right (a := k) ?_ H.hk.le
        have e21 : ⟪x 2 - x 1, Rn⟫ = ⟪D + P, Rn⟫ + ⟪X, Rn⟫ := by rw [← e24, show x 2 - x 1 = (x 2 - x 4) + X by rw [hX]; abel, inner_add_left]
        have := a2 Rn
        rw [e21] at this
        have j0 : ⟪Rn, Rn⟫ = -(g * ⟪X, Rn⟫ + e * ⟪Yv, Rn⟫) := by
          nth_rewrite 1 [hRn]; rw [inner_neg_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        have j1 := mul_nonneg (sub_nonneg.2 G.h4) (real_inner_self_nonneg (x := Rn))
        rw [j0] at j1
        linarith [mul_pos hhg main, congrArg (fun z => (k * a - h * (1 + c)) * z) j0]
      have h05 : 0 < ⟪x 0 - x 5, Rn⟫ := by
        refine pos_of_mul_pos_right (a := g) ?_ hg.le
        rw [a0 Rn, aR Yv]; linarith [mul_pos hm hdY, mul_nonneg hm.le (mul_nonneg hk0 hYP.le)]
      have := Far.row_R N hN L H G.ht1 hg R.h1 hk1 hBR hCR h05
      rw [e24] at this
      linarith
    have kfar : g * (g * xx + e * xy) + e * (g * xy + e * yy) ≤ k * (g * xq + e) := by
      refine sc ?_; rw [idR, axD, ayD, hxq] at far; linarith
    rcases lt_or_ge 0 xy with h' | h'
    · exact pos_ge hk1 G.hck G.hs H.hh H.hk hg G.hah hK hth R.hL E.pos pyy kx kYT kDQ kfar kBC (kS1 h')
    · exact neg_ge G.hs H.he hg H.hk G.hah E.neg pxx.le h' kx kYT kfar (kS2 h')
  · -- `k < 1`: the pentagon at `D`
    have hk1 := E.hk
    have far : ⟪D + P, D⟫ ≤ 0 := by
      by_contra main
      push Not at main
      have hTD : 0 < ⟪T, D⟫ := by
        refine pos_of_mul_pos_right (a := k) ?_ H.hk.le
        have e21 : ⟪x 2 - x 1, D⟫ = ⟪D + P, D⟫ + ⟪X, D⟫ := by rw [← e24, show x 2 - x 1 = (x 2 - x 4) + X by rw [hX]; abel, inner_add_left]
        have := a2 D
        rw [e21, ← hxD, ← hyD] at this
        have j1 := mul_nonneg (sub_nonneg.2 G.h4) (add_pos (mul_pos hg hdX) (mul_pos H.he hdY)).le
        rw [hKd, hgd] at *
        linarith [mul_pos hhg main]
      have h05 : 0 < ⟪x 0 - x 5, D⟫ := by
        refine pos_of_mul_pos_right (a := g) ?_ hg.le
        rw [a0 D]; linarith [mul_pos hm hdY]
      have := Far.row_D N hN L hg (by linarith) hk1 hBD hCD h05
      rw [e24] at this
      linarith
    have kfar : h * g * (g * (g * xx + e * xy) + e * (g * xy + e * yy)) ≤ (k * (h * c + a * (1 - k)) - (1 - k) * h * (1 + c - k)) * (g * xq + e) + k * (1 - k) * tt := by
      refine sc ?_
      have j1 := mul_nonneg hhg.le (neg_nonneg.2 far)
      rw [mul_neg, idD, axD, ayD, hxq, htt] at j1
      rw [hald] at j1; linarith
    rcases lt_or_ge 0 xy with h' | h'
    · exact pos_lt hk1 G.hck G.hs H.hh H.hk G.hhk H.he hg G.hah hK hth G.ht1 R.hL rfl rfl E.z1 E.z2 E.pos pyy kx kQ kYT kDQ kz kfar kBC (kS1 h')
    · exact neg_lt hk1 G.hs H.hh H.hk G.hhk H.he hg G.hah rfl E.z3 E.neg pxx.le h' kx kYT kz kfar (kS2 h')

/-- **No Nopert in the region `RegionMove`.** -/
theorem move_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : RegionMove a b h c e k s t) : False :=
  endgame N hN hOB ha2 hb0 L H (add_pos (mul_pos H.ht H.x0F4) (mul_pos (sub_pos.2 R.hs) (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he))))
    R.ht1 R.hg R.hhk R.hL (belowM N hN hOB ha2 hb0 L H R.toRegionMove0) (Or.inr ⟨R.hne, hF0_of H R.h1 R.hhk R.hq⟩)

/-- `RegionMove` in the letters of the normal form. -/
def RegionMoveN (N : NF29 x) : Prop := RegionMove (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem regionMove_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) : ¬ RegionMoveN N :=
  fun R => move_false N hN hOB ha2 hb0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (cvx_of N ha2 hb0) R

end geom

/-- The open statement `FarRegion.StageGOpen29Q33` with one more hypothesis, the shape is not in `RegionMoveN`. -/
def StageGOpen29Q34 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → TieS1b.WallS1bN x N → ¬ FarRegion.RegionFarN N → ¬ RegionMoveN N → False

theorem stageGOpen29Q33_of_Q34 (hQ : StageGOpen29Q34) : FarRegion.StageGOpen29Q33 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR
    (regionMove_false N hI hD.hOB hD.ha2 hD.hb0)

end Minimality.H29.MoveRegion
