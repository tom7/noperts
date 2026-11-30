module

public import Minimality.Type24OffOB1SpineA5f

/-!
# Type 24 off-`OB1`: the S3 sliver of the J0a locus, part g (job SPINEA5J)

nopert229 notes/SPINEA5-SPEC.md, section SPINEA5J.  The two depth letters of `spa5_v1_up_geom'`
(`d = x 3 - x 6`, `z v = ⟪x v, d⟫`):
* `spa5_B_pos`, `spa5_B_geom`: `z0 < z5` from the Mid letters `⟪x 6 - x 4, e5⟫ ≤ 0`, `⟪x 4 - x 5, e5⟫ ≤ 0`;
* `spa5_w_of_affW`, `spa5_w_vec`, `spa5_w_pos`: `z6 < z2` from Mid (`mid1`, `mid3`), `U1`, `⟪e4, e5⟫ ≥ 0` and
  the affine condition AffW (an explicit multiplier `l3` with a 2×2 PSD condition; Cauchy–Schwarz on `e4, e5`).
  The U1 multiplier is forced to be `|α|`.  AffW holds on 4412 / 4415 exact locus points (SAMPLED).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- B > 0 (pure real). -/
theorem spa5_B_pos {s t q c p5 : ℝ} (hs : s ≤ 1) (ht : 0 < t) (hst : 1 < s + t) (hq : 0 < q)
    (hcq : c ≤ q) (h : p5 ≤ c) : 0 < s * c + t * q - p5 := by
  rcases le_or_gt c 0 with hc | hc
  · nlinarith [mul_nonneg (sub_nonneg.2 hs) (neg_nonneg.2 hc), mul_pos ht hq]
  · nlinarith [mul_pos (sub_pos.2 hst) hc, mul_nonneg ht.le (sub_nonneg.2 hcq)]

/-- B > 0 (geometric), from mid1 and mid2. -/
theorem spa5_B_geom {s t : ℝ} (hs : s ≤ 1) (ht : 0 < t) (hst : 1 < s + t) (h5 : x 5 ≠ x 0)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (mid1 : ⟪x 6 - x 4, x 5 - x 0⟫ ≤ 0) (mid2 : ⟪x 4 - x 5, x 5 - x 0⟫ ≤ 0) :
    ⟪x 0, x 3 - x 6⟫ < ⟪x 5, x 3 - x 6⟫ := by
  have hq : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.2 (sub_ne_zero.2 h5)
  have h1 : ⟪x 6 - x 0, x 5 - x 0⟫ ≤ ⟪x 4 - x 0, x 5 - x 0⟫ := by
    have : x 6 - x 4 = (x 6 - x 0) - (x 4 - x 0) := by abel
    rw [this, inner_sub_left] at mid1; linarith
  have h2 : ⟪x 4 - x 0, x 5 - x 0⟫ ≤ ⟪x 5 - x 0, x 5 - x 0⟫ := by
    have : x 4 - x 5 = (x 4 - x 0) - (x 5 - x 0) := by abel
    rw [this, inner_sub_left] at mid2; linarith
  have key := spa5_B_pos hs ht hst hq h2 h1
  have e : x 3 - x 6 = s • (x 4 - x 0) + t • (x 5 - x 0) - (x 6 - x 0) := by
    rw [← hdec]; abel
  have : ⟪x 5 - x 0, x 3 - x 6⟫ = s * ⟪x 4 - x 0, x 5 - x 0⟫ + t * ⟪x 5 - x 0, x 5 - x 0⟫
      - ⟪x 6 - x 0, x 5 - x 0⟫ := by
    rw [e, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (x 5 - x 0) (x 4 - x 0), real_inner_comm (x 5 - x 0) (x 6 - x 0)]
  rw [inner_sub_left] at this
  linarith

/-- w > 0 from the affine data (pure real). -/
theorem spa5_w_of_affW {G44 G45 G46 G55 G56 al be s t l3 gam r45 : ℝ}
    (hm1 : 0 ≤ G45 - G56) (hm3 : 0 ≤ al * G45 + (be - 1) * G55 + G56)
    (hU1 : G44 - G45 - G46 + G56 < 0) (hc : 0 ≤ G45) (hal : al < 0) (hab : al + be < 0) (hl3 : -al - be ≤ l3)
    (hgam : 0 ≤ gam) (hs : s ≤ 1)
    (hR55 : 0 ≤ be * t - l3 * (be - 1))
    (hr : 2 * r45 = al * t + be * (s - 1) + l3 * (-al - 1) - gam)
    (hdet : r45 ^ 2 ≤ (-al * (1 - s)) * (be * t - l3 * (be - 1)))
    (hCS : G45 ^ 2 ≤ G44 * G55) (h44 : 0 < G44) (h55 : 0 < G55) :
    0 < al * s * G44 + (al * t + be * s) * G45 + be * t * G55 - al * G46 - be * G56 := by
  have hR44 : 0 ≤ -al * (1 - s) := mul_nonneg (by linarith) (by linarith)
  have hX : 0 ≤ (-al * (1 - s)) * G44 + (be * t - l3 * (be - 1)) * G55 :=
    add_nonneg (mul_nonneg hR44 h44.le) (mul_nonneg hR55 h55.le)
  have hY : (r45 * G45) ^ 2 ≤ ((-al * (1 - s)) * G44 + (be * t - l3 * (be - 1)) * G55) ^ 2 / 4 := by
    have h1 : (r45 * G45) ^ 2 ≤ ((-al * (1 - s)) * (be * t - l3 * (be - 1))) * (G44 * G55) := by
      rw [mul_pow]
      exact mul_le_mul hdet hCS (sq_nonneg _) (le_trans (sq_nonneg _) hdet)
    nlinarith [sq_nonneg ((-al * (1 - s)) * G44 - (be * t - l3 * (be - 1)) * G55)]
  have hb : -((-al * (1 - s)) * G44 + (be * t - l3 * (be - 1)) * G55) ≤ 2 * (r45 * G45) := by
    have := abs_le_of_sq_le_sq' (a := 2 * (r45 * G45)) (b := (-al * (1 - s)) * G44 + (be * t - l3 * (be - 1)) * G55)
      (by nlinarith) hX
    exact this.1
  have hbr : 0 ≤ (-al * (1 - s)) * G44 + 2 * r45 * G45 + (be * t - l3 * (be - 1)) * G55 := by nlinarith
  have hl1 : 0 ≤ l3 + al + be := by linarith
  have id : al * s * G44 + (al * t + be * s) * G45 + be * t * G55 - al * G46 - be * G56 =
      (l3 + al + be) * (G45 - G56) + l3 * (al * G45 + (be - 1) * G55 + G56)
      + (-al) * (-(G44 - G45 - G46 + G56)) + gam * G45
      + ((-al * (1 - s)) * G44 + 2 * r45 * G45 + (be * t - l3 * (be - 1)) * G55) := by
    have : 2 * r45 * G45 = (al * t + be * (s - 1) + l3 * (-al - 1) - gam) * G45 := by rw [hr]
    rw [this]; ring
  rw [id]
  have t1 := mul_nonneg hl1 hm1
  have t2 := mul_nonneg (by linarith : (0:ℝ) ≤ l3) hm3
  have t3 : 0 < (-al) * (-(G44 - G45 - G46 + G56)) := mul_pos (by linarith) (by linarith)
  have t4 := mul_nonneg hgam hc
  linarith


/-- Vector form of the wrapper (`u v z = e4 e5 e6`). -/
theorem spa5_w_vec {s t α β l3 gam r45 : ℝ} (u v z : ℝ³) (hu : u ≠ 0) (hv : v ≠ 0)
    (mid1 : ⟪z - u, v⟫ ≤ 0) (mid3 : ⟪v - z - α • u - β • v, v⟫ ≤ 0)
    (U1 : ⟪v - u, z - u⟫ < 0) (hc : 0 ≤ ⟪u, v⟫)
    (hal : α < 0) (hab : α + β < 0) (hl3 : -α - β ≤ l3) (hgam : 0 ≤ gam) (hs : s ≤ 1)
    (hR55 : 0 ≤ β * t - l3 * (β - 1))
    (hr : 2 * r45 = α * t + β * (s - 1) + l3 * (-α - 1) - gam)
    (hdet : r45 ^ 2 ≤ (-α * (1 - s)) * (β * t - l3 * (β - 1))) :
    0 < ⟪α • u + β • v, s • u + t • v - z⟫ := by
  have g44 : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
  have g55 : 0 < ⟪v, v⟫ := real_inner_self_pos.2 hv
  have cs := real_inner_mul_inner_self_le u v
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right] at mid1 mid3 U1 ⊢
  simp only [real_inner_comm u v, real_inner_comm v z] at mid1 mid3 U1 hc cs ⊢
  have key := spa5_w_of_affW (G44 := ⟪u, u⟫) (G45 := ⟪u, v⟫) (G46 := ⟪u, z⟫) (G55 := ⟪v, v⟫)
    (G56 := ⟪v, z⟫) (al := α) (be := β) (s := s) (t := t) (l3 := l3) (gam := gam) (r45 := r45)
    (by linarith) (by linarith) (by linarith) hc hal hab hl3 hgam hs hR55 hr hdet
    (by nlinarith) g44 g55
  linarith

/-- Geometric wrapper: `hw` of `spa5_v1_up_geom'` from the affine data. -/
theorem spa5_w_pos {s t α β l3 gam r45 : ℝ} (h4 : x 4 ≠ x 0) (h5 : x 5 ≠ x 0)
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (mid1 : ⟪x 6 - x 4, x 5 - x 0⟫ ≤ 0) (mid3 : ⟪x 5 - x 2, x 5 - x 0⟫ ≤ 0)
    (U1 : ⟪x 5 - x 4, x 6 - x 4⟫ < 0) (hc : 0 ≤ ⟪x 4 - x 0, x 5 - x 0⟫)
    (hal : α < 0) (hab : α + β < 0) (hl3 : -α - β ≤ l3) (hgam : 0 ≤ gam) (hs : s ≤ 1)
    (hR55 : 0 ≤ β * t - l3 * (β - 1))
    (hr : 2 * r45 = α * t + β * (s - 1) + l3 * (-α - 1) - gam)
    (hdet : r45 ^ 2 ≤ (-α * (1 - s)) * (β * t - l3 * (β - 1))) :
    ⟪x 6, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫ := by
  have a1 : x 6 - x 4 = (x 6 - x 0) - (x 4 - x 0) := by abel
  have a2 : x 5 - x 2 = (x 5 - x 0) - (x 6 - x 0) - α • (x 4 - x 0) - β • (x 5 - x 0) := by
    have : x 2 = x 6 + (α • (x 4 - x 0) + β • (x 5 - x 0)) := by rw [← hd]; abel
    rw [this]; abel
  have a3 : x 5 - x 4 = (x 5 - x 0) - (x 4 - x 0) := by abel
  have a5 : x 3 - x 6 = s • (x 4 - x 0) + t • (x 5 - x 0) - (x 6 - x 0) := by rw [← hdec]; abel
  rw [a1] at mid1 U1
  rw [a2] at mid3
  rw [a3] at U1
  have := spa5_w_vec (s := s) (t := t) (α := α) (β := β) (l3 := l3) (gam := gam) (r45 := r45)
    (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) (sub_ne_zero.2 h4) (sub_ne_zero.2 h5) mid1 mid3 U1 hc hal hab hl3 hgam
    hs hR55 hr hdet
  rw [← hd, ← a5] at this
  rw [← sub_pos, ← inner_sub_left]
  exact this

end Minimality.T24.OSpec
