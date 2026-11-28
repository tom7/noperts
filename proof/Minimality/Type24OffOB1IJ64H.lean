module

public import Minimality.Type24OffOB1IJ64G

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the double wall of the right-angle `64` tie with `1` at or below `6` along `e5` (job J64DW)

nopert229 notes/RESMAP-OFFOB1.md section J64DW.

On the double wall (`a4 = a5 = 1`) the planes `0345` and `126` are parallel, and on the `64` tie with the right
angle `0 4 3` the vectors `i = x 0 - x 4`, `j = x 3 - x 4`, `x 6 - x 4` form a cube corner.  Every vector `w ⊥ N126`
decomposes orthogonally in `i, j` (`j64h_dec`); the vertical facets `346` (`N346 ∥ -i`) and `046` (`N046 ∥ -j`)
give positive coordinates to the bottom differences `x 1 - x 6`, `x 2 - x 6` (`j64h_pos`).

Level 1 along the bottom edge `d = x 2 - x 6` makes `126 236 0345` edge-on and every other facet sign membership;
level 2 along the vertical edge `± (x 4 - x 6)` decides `126 236 0345` by membership.  The split letter is `0` vs
`1` along `d`:
* `0` below `1`: the view `(d, x 4 - x 6, x 5 - x 4)`, rim `0 1 2 3 4` with `4` the minimum (`j64h_pos`) and
  `1 < 2` along `d` (`j64h_12`, a plane argument: the edge `12` of `012` has its normal in the cone of the top
  vertex `0`, and `1`, `2` lie on either side of `6` along `e5`) (**`J64HAp`**);
* `1` below `0`: the view `(d, x 6 - x 4, x 5 - x 4)`, rim `0 1 6 3 5` with `6` the minimum and `0 < 5` along `d`
  (= `6` below `2` along `e5`) (**`J64HAm`**).
What is left (`J64HL`): the tie `0 ~ 1` along `d`, or `1` below `0` with `6 ~ 2` along `e5`, or `0` below `1` with
`6` below `1` along `e5` (only possible in the `5`-valley, which `J64E5DL` leaves open on the wall).
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IJ64H
open Minimality.LexCell Minimality.GenRev Minimality.T24.ViewGen

/-- The plane algebra of `j64h_12` (orthogonal frame `i, j` with `|i|² = A`, `|j|² = B`; `(a1, b1)`, `(a2, b2)`,
`(ae, be)` the coordinates `⟪·, i⟫`, `⟪·, j⟫` of `x 1 - x 6`, `x 2 - x 6`, `e5`; `(L0, L1)` those of `N012`):
with `m = (A be, -B ae)` the identities `|m|² E(P1, P2) = D(m, P1) E(m, P2) - E(m, P1) D(m, P2)`,
`|n|² E(P1, P2) = E(n, r) D(n, P1)` and `|n|² D(r, P2) = A B E(n, r) E(n, P2)` (`r = P2 - P1 ⊥ n`) give
`D(n, P1) D(r, P2) = A B E(n, P2) E(P1, P2) > 0`. -/
theorem j64h_alg {A B a1 b1 a2 b2 ae be L0 L1 : ℝ} (hA : 0 < A) (hB : 0 < B) (hL0 : 0 < L0)
    (hn5 : B * ae * L0 + A * be * L1 < 0) (hn1 : 0 < B * a1 * L0 + A * b1 * L1)
    (hr : B * a2 * L0 + A * b2 * L1 = B * a1 * L0 + A * b1 * L1)
    (ha1 : 0 < a1) (hb1 : 0 < b1) (ha2 : 0 < a2) (hb2 : 0 < b2) (hae : ae < 0) (hbe : 0 < be)
    (h16 : B * a1 * ae + A * b1 * be ≤ 0) (h26 : 0 ≤ B * a2 * ae + A * b2 * be)
    (hr0 : 0 < B * (a2 - a1) * (a2 - a1) + A * (b2 - b1) * (b2 - b1)) :
    0 < B * (a2 - a1) * a2 + A * (b2 - b1) * b2 := by
  have hAB : 0 < A * B := mul_pos hA hB
  have hmm : 0 < B * (A * be) ^ 2 + A * (B * ae) ^ 2 := by positivity
  have dm1 : 0 < A * B * (be * a1 - ae * b1) :=
    mul_pos hAB (by nlinarith [mul_pos hbe ha1, mul_pos (neg_pos.mpr hae) hb1])
  have dm2 : 0 < A * B * (be * a2 - ae * b2) :=
    mul_pos hAB (by nlinarith [mul_pos hbe ha2, mul_pos (neg_pos.mpr hae) hb2])
  have i1 : (B * (A * be) ^ 2 + A * (B * ae) ^ 2) * (a1 * b2 - b1 * a2) =
      A * B * (be * a1 - ae * b1) * (B * a2 * ae + A * b2 * be) -
        (B * a1 * ae + A * b1 * be) * (A * B * (be * a2 - ae * b2)) := by ring
  have e0 : 0 ≤ a1 * b2 - b1 * a2 := by
    have : 0 ≤ (B * (A * be) ^ 2 + A * (B * ae) ^ 2) * (a1 * b2 - b1 * a2) := by
      rw [i1]; linarith [mul_nonneg dm1.le h26, mul_nonneg (neg_nonneg.mpr h16) dm2.le]
    by_contra hn; push Not at hn; nlinarith [mul_neg_of_pos_of_neg hmm hn]
  have hnr : B * (a2 - a1) * L0 + A * (b2 - b1) * L1 = 0 := by linarith
  have hnn : 0 < B * L0 ^ 2 + A * L1 ^ 2 := by positivity
  have i2 : (B * L0 ^ 2 + A * L1 ^ 2) * (a1 * b2 - b1 * a2) =
      (L0 * (b2 - b1) - L1 * (a2 - a1)) * (B * a1 * L0 + A * b1 * L1) -
        (B * (a2 - a1) * L0 + A * (b2 - b1) * L1) * (L0 * b1 - L1 * a1) := by ring
  rw [hnr, zero_mul, sub_zero] at i2
  have i3 : (B * L0 ^ 2 + A * L1 ^ 2) * (B * (a2 - a1) * a2 + A * (b2 - b1) * b2) =
      (B * (a2 - a1) * L0 + A * (b2 - b1) * L1) * (B * a2 * L0 + A * b2 * L1) +
        A * B * (L0 * (b2 - b1) - L1 * (a2 - a1)) * (L0 * b2 - L1 * a2) := by ring
  rw [hnr, zero_mul, zero_add] at i3
  have en2 : 0 < L0 * b2 - L1 * a2 := by
    rcases le_or_gt L1 0 with hl | hl
    · linarith [mul_pos hL0 hb2, mul_nonneg (neg_nonneg.mpr hl) ha2.le]
    · have dmn : 0 < A * B * (be * L0 - ae * L1) :=
        mul_pos hAB (by nlinarith [mul_pos hbe hL0, mul_pos (neg_pos.mpr hae) hl])
      have i4 : (B * (A * be) ^ 2 + A * (B * ae) ^ 2) * (L0 * b2 - L1 * a2) =
          A * B * (be * L0 - ae * L1) * (B * a2 * ae + A * b2 * be) -
            (B * ae * L0 + A * be * L1) * (A * B * (be * a2 - ae * b2)) := by ring
      have : 0 < (B * (A * be) ^ 2 + A * (B * ae) ^ 2) * (L0 * b2 - L1 * a2) := by
        rw [i4]; linarith [mul_nonneg dmn.le h26, mul_pos (neg_pos.mpr hn5) dm2]
      exact pos_of_mul_pos_right this hmm.le
  have ep : 0 < a1 * b2 - b1 * a2 := by
    rcases e0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, mul_zero] at i2
      have hz : L0 * (b2 - b1) - L1 * (a2 - a1) = 0 := by
        rcases mul_eq_zero.mp i2.symm with h' | h'
        · exact h'
        · linarith
      have i5 : (B * L0 ^ 2 + A * L1 ^ 2) * (B * (a2 - a1) * (a2 - a1) + A * (b2 - b1) * (b2 - b1)) =
          (B * (a2 - a1) * L0 + A * (b2 - b1) * L1) ^ 2 + A * B * (L0 * (b2 - b1) - L1 * (a2 - a1)) ^ 2 := by
        ring
      rw [hnr, hz] at i5
      nlinarith [mul_pos hnn hr0]
  have i6 : (B * L0 ^ 2 + A * L1 ^ 2) * ((B * a1 * L0 + A * b1 * L1) * (B * (a2 - a1) * a2 + A * (b2 - b1) * b2)) =
      (B * L0 ^ 2 + A * L1 ^ 2) * (A * B * (L0 * b2 - L1 * a2) * (a1 * b2 - b1 * a2)) := by
    linear_combination (B * a1 * L0 + A * b1 * L1) * i3 - (A * B * (L0 * b2 - L1 * a2)) * i2
  have i7 := mul_left_cancel₀ hnn.ne' i6
  have : 0 < (B * a1 * L0 + A * b1 * L1) * (B * (a2 - a1) * a2 + A * (b2 - b1) * b2) := by
    rw [i7]; exact mul_pos (mul_pos hAB en2) ep
  exact pos_of_mul_pos_right this hn1.le

/-- On the double wall the top-plane vectors `x 0 - x 4`, `x 3 - x 4` are `⊥ N126`. -/
theorem j64h_n5ij (F : S0xFac 9 s0x_S24 x) (ha4 : oblX0 x 4 = 1) (ha5 : oblX0 x 5 = 1) :
    ⟪F.N 5, x 0 - x 4⟫ = 0 ∧ ⟪F.N 5, x 3 - x 4⟫ = 0 := by
  obtain ⟨s, t, _hs0, _ht0, _hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have e4 := j64f_n5e F ha4
  have e5 := j64f_n5e F ha5
  have e3 : ⟪F.N 5, x 3 - x 0⟫ = 0 := by
    rw [hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right, e4, e5]; ring
  constructor
  · rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_right, e4, neg_zero]
  · rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, inner_sub_right, e3, e4, sub_zero]

/-- **Orthogonal decomposition on the double wall**: for `w ⊥ N126` and every `N`,
`|i|² |j|² ⟪N, w⟫ = |j|² ⟪w, i⟫ ⟪N, i⟫ + |i|² ⟪w, j⟫ ⟪N, j⟫` (`i = x 0 - x 4 ⊥ j = x 3 - x 4`, `gram_decomp`). -/
theorem j64h_dec (F : S0xFac 9 s0x_S24 x) (ha4 : oblX0 x 4 = 1) (ha5 : oblX0 x 5 = 1)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {w : ℝ³} (hw : ⟪F.N 5, w⟫ = 0) (N : ℝ³) :
    ⟪x 0 - x 4, x 0 - x 4⟫ * ⟪x 3 - x 4, x 3 - x 4⟫ * ⟪N, w⟫ =
      ⟪x 3 - x 4, x 3 - x 4⟫ * ⟪w, x 0 - x 4⟫ * ⟪N, x 0 - x 4⟫ +
        ⟪x 0 - x 4, x 0 - x 4⟫ * ⟪w, x 3 - x 4⟫ * ⟪N, x 3 - x 4⟫ := by
  obtain ⟨hi, hj⟩ := j64h_n5ij F ha4 ha5
  have hp := Minimality.T24.SAT.det_perp' (x 0 - x 4) (x 3 - x 4) w (F.N 5) hi hj
  rw [hw, mul_zero] at hp
  have hN : 0 < ⟪F.N 5, F.N 5⟫ := real_inner_self_pos.2 (N_ne_zero F 5)
  have hd : det3 (x 0 - x 4) (x 3 - x 4) w = 0 := by
    rcases mul_eq_zero.mp hp with h | h
    · exact h
    · linarith
  have e := Q45.gram_decomp (x 0 - x 4) (x 3 - x 4) w N
  rw [hd, zero_mul, add_zero, hra] at e
  linear_combination e

/-- **Cube-corner coordinates are positive**: for `w ⊥ N126`, `346` down along `w` gives `⟪w, x 0 - x 4⟫ > 0`
and `046` down along `w` gives `⟪w, x 3 - x 4⟫ > 0` (`N346 ⊥ j`, `N046 ⊥ i`). -/
theorem j64h_pos (F : S0xFac 9 s0x_S24 x) (ha4 : oblX0 x 4 = 1) (ha5 : oblX0 x 5 = 1)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {w : ℝ³} (hw : ⟪F.N 5, w⟫ = 0) :
    (⟪F.N 8, w⟫ < 0 → 0 < ⟪w, x 0 - x 4⟫) ∧ (⟪F.N 4, w⟫ < 0 → 0 < ⟪w, x 3 - x 4⟫) := by
  have hA : 0 < ⟪x 0 - x 4, x 0 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have hB : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have hAB := mul_pos hA hB
  constructor
  · intro h
    have e := j64h_dec F ha4 ha5 hra hw (F.N 8)
    rw [j64g_z F (t := 8) (a := 3) (b := 4) (by decide) (by decide), mul_zero, add_zero] at e
    have n8 := j64g_up F (t := 8) (a := 4) (b := 0) (by decide) (by decide)
    have n8' : ⟪F.N 8, x 0 - x 4⟫ < 0 := by
      rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_right]; linarith
    by_contra hn; push Not at hn
    nlinarith [mul_neg_of_pos_of_neg hAB h, mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hB.le hn)
      n8'.le]
  · intro h
    have e := j64h_dec F ha4 ha5 hra hw (F.N 4)
    rw [j64g_z F (t := 4) (a := 0) (b := 4) (by decide) (by decide), mul_zero, zero_add] at e
    have n4 := j64g_dn F (t := 4) (a := 3) (b := 4) (by decide) (by decide)
    by_contra hn; push Not at hn
    nlinarith [mul_neg_of_pos_of_neg hAB h, mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hA.le hn)
      n4.le]

/-- The bottom-face differences are `⊥ N126`. -/
theorem j64h_n5b (F : S0xFac 9 s0x_S24 x) {a b : Fin 7} (ha : a ∈ s0x_S24 5) (hb : b ∈ s0x_S24 5) :
    ⟪F.N 5, x a - x b⟫ = 0 := j64g_z F ha hb

/-- `0345` is edge-on along the bottom edge `d = x 2 - x 6` of the double wall. -/
theorem j64h_n3d (F : S0xFac 9 s0x_S24 x) (ha4 : oblX0 x 4 = 1) (ha5 : oblX0 x 5 = 1)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) : ⟪F.N 3, x 2 - x 6⟫ = 0 := by
  have hA : 0 < ⟪x 0 - x 4, x 0 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have hB : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have e := j64h_dec F ha4 ha5 hra (j64h_n5b F (a := 2) (b := 6) (by decide) (by decide)) (F.N 3)
  rw [j64g_z F (t := 3) (a := 0) (b := 4) (by decide) (by decide),
    j64g_z F (t := 3) (a := 3) (b := 4) (by decide) (by decide)] at e
  have : ⟪x 0 - x 4, x 0 - x 4⟫ * ⟪x 3 - x 4, x 3 - x 4⟫ * ⟪F.N 3, x 2 - x 6⟫ = 0 := by rw [e]; ring
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (mul_pos hA hB).ne'
  · exact h

/-- `4 ~ 6` along `d = x 2 - x 6` on the double wall at the cube corner. -/
theorem j64h_46d (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (ha4 : oblX0 x 4 = 1) (ha5 : oblX0 x 5 = 1) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) :
    ⟪x 4, x 2 - x 6⟫ = ⟪x 6, x 2 - x 6⟫ := by
  have hA : 0 < ⟪x 0 - x 4, x 0 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have hB : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have e := j64h_dec F ha4 ha5 hra (j64h_n5b F (a := 2) (b := 6) (by decide) (by decide)) (x 6 - x 4)
  have z1 : ⟪x 6 - x 4, x 0 - x 4⟫ = 0 := by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_right, h4, neg_zero]
  have z2 : ⟪x 6 - x 4, x 3 - x 4⟫ = 0 := by
    rw [show x 3 - x 4 = (x 0 - x 4) - (x 0 - x 3) by abel, inner_sub_right, z1, j64g_63 F h4 h5, sub_zero]
  rw [z1, z2] at e
  have : ⟪x 0 - x 4, x 0 - x 4⟫ * ⟪x 3 - x 4, x 3 - x 4⟫ * ⟪x 6 - x 4, x 2 - x 6⟫ = 0 := by rw [e]; ring
  have h0 : ⟪x 6 - x 4, x 2 - x 6⟫ = 0 := by
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (mul_pos hA hB).ne'
    · exact h
  rw [inner_sub_left] at h0; linarith

/-- **`1` below `2` along `d = x 2 - x 6` on the double wall** (`c > 0`, `1` at or below `6` and `6` at or below
`2` along `e5`): `j64h_alg` in the cube-corner frame (`N012` down on `e4`, `e5`, up on `x 1 - x 6`; `12 ⊥ N012`). -/
theorem j64h_12 (F : S0xFac 9 s0x_S24 x) (ha4 : oblX0 x 4 = 1) (ha5 : oblX0 x 5 = 1)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hc : 0 < ⟪x 4 - x 0, x 5 - x 0⟫)
    (h16 : ⟪x 1, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫) (h26 : ⟪x 6, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫) :
    ⟪x 1, x 2 - x 6⟫ < ⟪x 2, x 2 - x 6⟫ := by
  have hA : 0 < ⟪x 0 - x 4, x 0 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have hB : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have hAB := mul_pos hA hB
  have w1 := j64h_n5b F (a := 1) (b := 6) (by decide) (by decide)
  have w2 := j64h_n5b F (a := 2) (b := 6) (by decide) (by decide)
  have wr := j64h_n5b F (a := 2) (b := 1) (by decide) (by decide)
  have we : ⟪F.N 5, x 5 - x 0⟫ = 0 := j64f_n5e F ha5
  have D0e := j64h_dec F ha4 ha5 hra we (F.N 0)
  have D01 := j64h_dec F ha4 ha5 hra w1 (F.N 0)
  have D02 := j64h_dec F ha4 ha5 hra w2 (F.N 0)
  have De1 := j64h_dec F ha4 ha5 hra w1 (x 5 - x 0)
  have De2 := j64h_dec F ha4 ha5 hra w2 (x 5 - x 0)
  have Drr := j64h_dec F ha4 ha5 hra wr (x 2 - x 1)
  have Dg := j64h_dec F ha4 ha5 hra wr (x 2 - x 6)
  have hr12 : x 2 - x 1 = (x 2 - x 6) - (x 1 - x 6) := by abel
  have ri : ⟪x 2 - x 1, x 0 - x 4⟫ = ⟪x 2 - x 6, x 0 - x 4⟫ - ⟪x 1 - x 6, x 0 - x 4⟫ := by
    rw [hr12, inner_sub_left]
  have rj : ⟪x 2 - x 1, x 3 - x 4⟫ = ⟪x 2 - x 6, x 3 - x 4⟫ - ⟪x 1 - x 6, x 3 - x 4⟫ := by
    rw [hr12, inner_sub_left]
  have p1 := j64h_pos F ha4 ha5 hra w1
  have p2 := j64h_pos F ha4 ha5 hra w2
  have pe := j64h_pos F ha4 ha5 hra we
  have ha1 := p1.1 (j64g_dn F (t := 8) (a := 1) (b := 6) (by decide) (by decide))
  have hb1 := p1.2 (j64g_dn F (t := 4) (a := 1) (b := 6) (by decide) (by decide))
  have ha2 := p2.1 (j64g_dn F (t := 8) (a := 2) (b := 6) (by decide) (by decide))
  have hb2 := p2.2 (j64g_dn F (t := 4) (a := 2) (b := 6) (by decide) (by decide))
  have hbe := pe.2 (j64g_dn F (t := 4) (a := 5) (b := 0) (by decide) (by decide))
  have hae : ⟪x 5 - x 0, x 0 - x 4⟫ < 0 := by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_right, real_inner_comm]; linarith
  have hL0 := j64g_up F (t := 0) (a := 0) (b := 4) (by decide) (by decide)
  have hn5 : ⟪x 3 - x 4, x 3 - x 4⟫ * ⟪x 5 - x 0, x 0 - x 4⟫ * ⟪F.N 0, x 0 - x 4⟫ +
      ⟪x 0 - x 4, x 0 - x 4⟫ * ⟪x 5 - x 0, x 3 - x 4⟫ * ⟪F.N 0, x 3 - x 4⟫ < 0 := by
    rw [← D0e]; exact mul_neg_of_pos_of_neg hAB (j64g_dn F (t := 0) (a := 5) (b := 0) (by decide) (by decide))
  have hn1 : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ * ⟪x 1 - x 6, x 0 - x 4⟫ * ⟪F.N 0, x 0 - x 4⟫ +
      ⟪x 0 - x 4, x 0 - x 4⟫ * ⟪x 1 - x 6, x 3 - x 4⟫ * ⟪F.N 0, x 3 - x 4⟫ := by
    rw [← D01]; exact mul_pos hAB (j64g_up F (t := 0) (a := 1) (b := 6) (by decide) (by decide))
  have n0dd : ⟪F.N 0, x 2 - x 6⟫ = ⟪F.N 0, x 1 - x 6⟫ := by
    rw [F.inner_sub 0 2 6, F.inner_sub 0 1 6, F.zero 0 1 (by decide), F.zero 0 2 (by decide)]
  have hr : ⟪x 3 - x 4, x 3 - x 4⟫ * ⟪x 2 - x 6, x 0 - x 4⟫ * ⟪F.N 0, x 0 - x 4⟫ +
      ⟪x 0 - x 4, x 0 - x 4⟫ * ⟪x 2 - x 6, x 3 - x 4⟫ * ⟪F.N 0, x 3 - x 4⟫ =
      ⟪x 3 - x 4, x 3 - x 4⟫ * ⟪x 1 - x 6, x 0 - x 4⟫ * ⟪F.N 0, x 0 - x 4⟫ +
      ⟪x 0 - x 4, x 0 - x 4⟫ * ⟪x 1 - x 6, x 3 - x 4⟫ * ⟪F.N 0, x 3 - x 4⟫ := by
    rw [← D01, ← D02, n0dd]
  have e1 : ⟪x 5 - x 0, x 1 - x 6⟫ ≤ 0 := by
    rw [inner_sub_right, real_inner_comm (x 1) (x 5 - x 0), real_inner_comm (x 6) (x 5 - x 0)]; linarith
  have e2 : 0 ≤ ⟪x 5 - x 0, x 2 - x 6⟫ := by
    rw [inner_sub_right, real_inner_comm (x 2) (x 5 - x 0), real_inner_comm (x 6) (x 5 - x 0)]; linarith
  have h16' : ⟪x 3 - x 4, x 3 - x 4⟫ * ⟪x 1 - x 6, x 0 - x 4⟫ * ⟪x 5 - x 0, x 0 - x 4⟫ +
      ⟪x 0 - x 4, x 0 - x 4⟫ * ⟪x 1 - x 6, x 3 - x 4⟫ * ⟪x 5 - x 0, x 3 - x 4⟫ ≤ 0 := by
    rw [← De1]; exact mul_nonpos_of_nonneg_of_nonpos hAB.le e1
  have h26' : 0 ≤ ⟪x 3 - x 4, x 3 - x 4⟫ * ⟪x 2 - x 6, x 0 - x 4⟫ * ⟪x 5 - x 0, x 0 - x 4⟫ +
      ⟪x 0 - x 4, x 0 - x 4⟫ * ⟪x 2 - x 6, x 3 - x 4⟫ * ⟪x 5 - x 0, x 3 - x 4⟫ := by
    rw [← De2]; exact mul_nonneg hAB.le e2
  have hr0 : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ * (⟪x 2 - x 6, x 0 - x 4⟫ - ⟪x 1 - x 6, x 0 - x 4⟫) *
      (⟪x 2 - x 6, x 0 - x 4⟫ - ⟪x 1 - x 6, x 0 - x 4⟫) + ⟪x 0 - x 4, x 0 - x 4⟫ *
      (⟪x 2 - x 6, x 3 - x 4⟫ - ⟪x 1 - x 6, x 3 - x 4⟫) * (⟪x 2 - x 6, x 3 - x 4⟫ - ⟪x 1 - x 6, x 3 - x 4⟫) := by
    rw [← ri, ← rj, ← Drr]
    exact mul_pos hAB (real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide)))
  have key := j64h_alg hA hB hL0 hn5 hn1 hr ha1 hb1 ha2 hb2 hae hbe h16' h26' hr0
  rw [← ri, ← rj] at key
  have hg : 0 < ⟪x 0 - x 4, x 0 - x 4⟫ * ⟪x 3 - x 4, x 3 - x 4⟫ * ⟪x 2 - x 6, x 2 - x 1⟫ := by
    rw [Dg]; exact key
  have h := pos_of_mul_pos_right hg hAB.le
  rw [inner_sub_right, real_inner_comm (x 2) (x 2 - x 6), real_inner_comm (x 1) (x 2 - x 6)] at h
  linarith

def rimHAp : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
def UHAp : Finset (Fin 9) := {0, 2, 3, 6}
def DnHAp : Finset (Fin 9) := {1, 4, 5, 7, 8}
def rimHAm : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
def UHAm : Finset (Fin 9) := {0, 2, 5, 6, 7}
def DnHAm : Finset (Fin 9) := {1, 3, 4, 8}

/-- `4` below `0` and `3` along `d = x 2 - x 6` on the double wall (cube-corner coordinates of `d`). -/
theorem j64h_4d (F : S0xFac 9 s0x_S24 x) (ha4 : oblX0 x 4 = 1) (ha5 : oblX0 x 5 = 1)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) :
    ⟪x 4, x 2 - x 6⟫ < ⟪x 0, x 2 - x 6⟫ ∧ ⟪x 4, x 2 - x 6⟫ < ⟪x 3, x 2 - x 6⟫ := by
  have p2 := j64h_pos F ha4 ha5 hra (j64h_n5b F (a := 2) (b := 6) (by decide) (by decide))
  have ha2 := p2.1 (j64g_dn F (t := 8) (a := 2) (b := 6) (by decide) (by decide))
  have hb2 := p2.2 (j64g_dn F (t := 4) (a := 2) (b := 6) (by decide) (by decide))
  rw [real_inner_comm, inner_sub_left] at ha2 hb2
  constructor <;> linarith

set_option maxHeartbeats 2000000 in
/-- **`J64HAp`**: on the double wall of the right-angle `64` tie with `c > 0`, `1` at or below `6` and `6` at or
below `2` along `e5`, and `0` below `1` along `d = x 2 - x 6`, the view `(d, x 4 - x 6, x 5 - x 4)` is a lex cell
(up `012 025 235 0345`; rim `0 1 2 3 4` with `4 < 0 < 1 < 2` and `4 < 3`). -/
theorem lexAny_of_j64HAp (F : S0xFac 9 s0x_S24 x) (ha4 : oblX0 x 4 = 1) (ha5 : oblX0 x 5 = 1)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hc : 0 < ⟪x 4 - x 0, x 5 - x 0⟫)
    (h16 : ⟪x 1, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫) (h26 : ⟪x 6, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫)
    (h01 : ⟪x 0, x 2 - x 6⟫ < ⟪x 1, x 2 - x 6⟫) : Gen.LexAny F := by
  obtain ⟨d40, d43⟩ := j64h_4d F ha4 ha5 hra
  exact lexAny_of_view F ![.pair 2 6, .pair 4 6, .pair 5 4] 0 rimHAp UHAp DnHAp
    [(3, 0, .zero)] (j64h_n3d F ha4 ha5 hra)
    [[(4, 0, 0, .neg)], [(0, 1, 0, .neg)], [(1, 2, 0, .neg)], [(4, 3, 0, .neg)]]
    ⟨d40, h01, j64h_12 F ha4 ha5 hra hc h16 h26, d43⟩
    [] trivial [] trivial (by decide)

set_option maxHeartbeats 2000000 in
/-- **`J64HAm`**: on the double wall of the right-angle `64` tie, `1` below `0` and `0` below `5` along
`d = x 2 - x 6` (the latter is `6` below `2` along `e5`), the view `(d, x 6 - x 4, x 5 - x 4)` is a lex cell (up
`012 025 126 235 236`; rim `0 1 6 3 5` with `6 < 1 < 0 < 5` and `6 < 3`). -/
theorem lexAny_of_j64HAm (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (ha4 : oblX0 x 4 = 1) (ha5 : oblX0 x 5 = 1)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (h10 : ⟪x 1, x 2 - x 6⟫ < ⟪x 0, x 2 - x 6⟫)
    (h05 : ⟪x 0, x 2 - x 6⟫ < ⟪x 5, x 2 - x 6⟫) : Gen.LexAny F := by
  obtain ⟨_, d43⟩ := j64h_4d F ha4 ha5 hra
  have e46 := j64h_46d F h4 h5 ha4 ha5 hra
  have p := j64h_pos F ha4 ha5 hra (j64h_n5b F (a := 1) (b := 6) (by decide) (by decide))
  have ha1 := p.1 (j64g_dn F (t := 8) (a := 1) (b := 6) (by decide) (by decide))
  have hb1 := p.2 (j64g_dn F (t := 4) (a := 1) (b := 6) (by decide) (by decide))
  have p2 := j64h_pos F ha4 ha5 hra (j64h_n5b F (a := 2) (b := 6) (by decide) (by decide))
  have ha2 := p2.1 (j64g_dn F (t := 8) (a := 2) (b := 6) (by decide) (by decide))
  have hb2 := p2.2 (j64g_dn F (t := 4) (a := 2) (b := 6) (by decide) (by decide))
  have hA : 0 < ⟪x 0 - x 4, x 0 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have hB : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have D := j64h_dec F ha4 ha5 hra (j64h_n5b F (a := 1) (b := 6) (by decide) (by decide)) (x 2 - x 6)
  have h61 : ⟪x 6, x 2 - x 6⟫ < ⟪x 1, x 2 - x 6⟫ := by
    have : 0 < ⟪x 0 - x 4, x 0 - x 4⟫ * ⟪x 3 - x 4, x 3 - x 4⟫ * ⟪x 2 - x 6, x 1 - x 6⟫ := by
      rw [D]
      have := mul_pos (mul_pos hB ha1) ha2
      have := mul_pos (mul_pos hA hb1) hb2
      linarith
    have h := pos_of_mul_pos_right this (mul_pos hA hB).le
    rw [inner_sub_right, real_inner_comm (x 1) (x 2 - x 6), real_inner_comm (x 6) (x 2 - x 6)] at h
    linarith
  exact lexAny_of_view F ![.pair 2 6, .pair 6 4, .pair 5 4] 0 rimHAm UHAm DnHAm
    [(3, 0, .zero)] (j64h_n3d F ha4 ha5 hra)
    [[(6, 1, 0, .neg)], [(1, 0, 0, .neg)], [(6, 3, 0, .neg)], [(0, 5, 0, .neg)]]
    ⟨h61, h10, (by linarith : ⟪x 6, x 2 - x 6⟫ < ⟪x 3, x 2 - x 6⟫), h05⟩
    [] trivial [] trivial (by decide)

end IJ64H

end Minimality.T24.OSpec

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IJ64HRes
open Minimality.LexCell

/-- **What `J64HAp` / `J64HAm` leave on the double wall** (on the `64` tie with the right angle `0 4 3`, `c > 0`,
`a4 = a5 = 1`, `6` at or below `2` along `e5`): the tie `0 ~ 1` along `d = x 2 - x 6`; or `1` below `0` along `d`
with `6 ~ 2` along `e5`; or `0` below `1` along `d` with `6` below `1` along `e5`.  A condition on `x` alone;
`_F` only fixes the labelling. -/
def J64HL {x : Fin 7 → ℝ³} (_F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 → ⟪x 0 - x 4, x 3 - x 4⟫ = 0 →
    0 < ⟪x 4 - x 0, x 5 - x 0⟫ → oblX0 x 4 = 1 → oblX0 x 5 = 1 → ⟪x 6, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ →
    ⟪x 0, x 2 - x 6⟫ = ⟪x 1, x 2 - x 6⟫ ∨
    (⟪x 1, x 2 - x 6⟫ < ⟪x 0, x 2 - x 6⟫ ∧ ⟪x 6, x 5 - x 0⟫ = ⟪x 2, x 5 - x 0⟫) ∨
    (⟪x 0, x 2 - x 6⟫ < ⟪x 1, x 2 - x 6⟫ ∧ ⟪x 6, x 5 - x 0⟫ < ⟪x 1, x 5 - x 0⟫)

/-- **Without a lex cell the double wall satisfies `J64HL`** (`lexAny_of_j64HAp`, `lexAny_of_j64HAm`). -/
theorem j64HL_of (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) : J64HL F := by
  intro h4 h5 hra hc ha4 ha5 h26
  rcases lt_trichotomy ⟪x 0, x 2 - x 6⟫ ⟪x 1, x 2 - x 6⟫ with h | h | h
  · refine Or.inr (Or.inr ⟨h, ?_⟩)
    by_contra h16; push Not at h16
    exact hL (lexAny_of_j64HAp F ha4 ha5 hra hc h16 h26 h)
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨h, ?_⟩)
    rcases h26.lt_or_eq with h26' | h26'
    · refine absurd (lexAny_of_j64HAm F h4 h5 ha4 ha5 hra h ?_) hL
      have : 0 < ⟪x 5 - x 0, x 2 - x 6⟫ := by
        rw [inner_sub_right, real_inner_comm (x 2) (x 5 - x 0), real_inner_comm (x 6) (x 5 - x 0)]; linarith
      rw [inner_sub_left] at this; linarith
    · exact h26'

/-- The double-wall narrowing on both sides: `J64HL F` (the `64` tie) and `J64HL (π24 F)` (the `52` tie). -/
def J64RightH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  J64HL F ∧ J64HL (Sym.sym24 F)

/-- **Without a lex cell, `J64RightH F`** (`j64HL_of` for `F` and `π24 F`). -/
theorem j64RightH_of (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) : J64RightH F :=
  ⟨j64HL_of F hL, j64HL_of (Sym.sym24 F) (fun h => hL (Sym.lexAny_sym F h))⟩

/-- `Q45ResWR43` with the double wall of the right-angle ties narrowed (`J64RightH`). -/
def Q45ResWR46 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR43 F ∧ J64RightH F

/-- **On the hole, `Q45ResWR43 ⊆ Q45ResWR46`** (`j64RightH_of`). -/
theorem q45ResWR46_of_R43 {F : S0xFac 9 s0x_S24 x} (hr : Q45ResWR43 F) (hF : HoleFull x F) : Q45ResWR46 F :=
  ⟨hr, j64RightH_of F hF.1.2.2.2.1⟩

/-- [OPEN] **The special piece with the double wall of the right-angle ties narrowed, Rupert form**:
`OpenSpecialR43` with `Q45ResWR46` in place of `Q45ResWR43` (equivalent to it: `openSpecialR46_iff_R43`). -/
def OpenSpecialR46 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR46 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR46 ↔ OpenSpecialR43` (`q45ResWR46_of_R43`; the other direction is
`Q45ResWR46 ⊆ Q45ResWR43`). -/
theorem openSpecialR46_iff_R43 : OpenSpecialR46 ↔ OpenSpecialR43 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR46_of_R43 hr hF) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR46 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R46 (h : OpenSpecialR46) : OpenSpecialQU :=
  openSpecialQU_of_R43 (openSpecialR46_iff_R43.1 h)

/-- [PROVED] Generic + special (double wall of the right-angle ties narrowed) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R46 (h1 : OpenOB1) (h2 : OpenSpecialR46) : Open24Rupert :=
  open24Rupert_of_split_R43 h1 (openSpecialR46_iff_R43.1 h2)

end IJ64HRes

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR46` (J64DW). -/
theorem open24Rupert_of_cellCoverEmpty28_R46 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR46) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R43 hN (OSpec.openSpecialR46_iff_R43.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR46`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R46 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR46) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R43 hN (OSpec.openSpecialR46_iff_R43.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR46`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R46 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR46) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R43 hN (OSpec.openSpecialR46_iff_R43.1 hS)

end Minimality.T24.Cell
