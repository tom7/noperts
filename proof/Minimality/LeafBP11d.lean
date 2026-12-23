module

public import Minimality.LeafBP11a
public import Minimality.LeafBTie
public import Minimality.A585

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.LeafB.P11d

structure Inputs
    (g X Y i j k a b c d e f p q r w s t : ℝ) : Prop where
  hg   : 0 < g
  hX   : 0 < X
  hY   : 0 < Y
  hi   : 0 ≤ i
  hj   : 0 ≤ j
  hk   : 0 ≤ k
  hgX  : i ^ 2 < g * X
  hgY  : j ^ 2 < g * Y
  hXY  : 0 < X * Y - k ^ 2
  hdet : Y * i ^ 2 + 2 * k * i * j + X * j ^ 2 <
           g * (X * Y - k ^ 2)
  hji  : j < X + i

  ha   : 0 < a
  hb   : 0 < b
  hc   : 0 < c
  hd   : 0 < d
  he   : 0 < e
  hf   : 0 < f
  hp   : 0 < p
  hal  : 0 < 1 - a
  hbe  : 0 < 1 - d
  hcal : 1 - a < c
  hebe : 1 - d < e
  hfbe : 1 - d ≤ f
  hq1  : q ≤ 1
  hr1  : r ≤ 1

  hs   : 0 < s
  ht   : 0 < t
  hs1  : s < 1
  ht1  : t < 1
  hst  : 1 < s + t
  ep   : p = 1 - s * (1 - a) - t * (1 - d)
  eq   : q = s * b + t * e
  er   : r = s * c + t * f
  hw0  : 0 < w
  hw   : p * w = q + r - 1

  cap4 : c * ((X + i) * j + (g + i) * k) ≤
           (b - (1 - a)) * (g * X - i ^ 2)
  cap5 : e * ((Y + j) * i + (g + j) * k) ≤
           (f - (1 - d)) * (g * Y - j ^ 2)
  cap126 : d * ((Y + k) * i + (X + k) * j) ≤
             (e + f - 1) * (X * Y - k ^ 2)

  a20 : (e + f - (1 - d)) * (g + i) ≤
          (e + f - (1 - d)) * w * (X + i) -
            (1 + w) * f * (X + i - j + k)

  k8 : p * (1 - c) ≤ a * (1 - r)

  t8 : 0 ≤
    ((X + i) * q - p * (g + i)) * (1 - c) +
    (a * (g + i) - (X + i) * b) * (1 - r)

  f2 : f * (b - (1 - a)) < c * (e - (1 - d))

  tr : (g + X + 2 * i) * b * (e + f - (1 - d)) ≤
    (b + c - (1 - a)) *
      ((g + i) * (e + f - (1 - d)) -
        (g + i + (j - k)) * f)

  pn : (s + t) *
    ((1 - d) ^ 2 * g + e ^ 2 * X + f ^ 2 * Y +
      2 * (1 - d) * e * i + 2 * (1 - d) * f * j -
      2 * e * f * k) ≤
    (X + i) * e + (g + i) * (1 - d) + f * (j - k)

variable {g X Y i j k a b c d e f p q r w s t : ℝ}

private theorem Inputs.scale
    (D : Inputs g X Y i j k a b c d e f p q r w s t)
    {z : ℝ} (hz : 0 < z) :
    Inputs (z*g) (z*X) (z*Y) (z*i) (z*j) (z*k)
      a b c d e f p q r w s t := by
  have hz2 := mul_pos hz hz
  have hz3 := mul_pos hz2 hz
  refine ⟨mul_pos hz D.hg, mul_pos hz D.hX,
    mul_pos hz D.hY, mul_nonneg hz.le D.hi,
    mul_nonneg hz.le D.hj, mul_nonneg hz.le D.hk,
    ?_, ?_, ?_, ?_, ?_,
    D.ha, D.hb, D.hc, D.hd, D.he, D.hf, D.hp,
    D.hal, D.hbe, D.hcal, D.hebe, D.hfbe, D.hq1, D.hr1,
    D.hs, D.ht, D.hs1, D.ht1, D.hst, D.ep, D.eq, D.er,
    D.hw0, D.hw, ?_, ?_, ?_, ?_, D.k8, ?_, D.f2, ?_, ?_⟩
  · linarith only [mul_lt_mul_of_pos_left D.hgX hz2]
  · linarith only [mul_lt_mul_of_pos_left D.hgY hz2]
  · linarith only [mul_pos hz2 D.hXY]
  · linarith only [mul_lt_mul_of_pos_left D.hdet hz3]
  · linarith only [mul_lt_mul_of_pos_left D.hji hz]
  · linarith only [mul_le_mul_of_nonneg_left D.cap4 hz2.le]
  · linarith only [mul_le_mul_of_nonneg_left D.cap5 hz2.le]
  · linarith only [mul_le_mul_of_nonneg_left D.cap126 hz2.le]
  · linarith only [mul_le_mul_of_nonneg_left D.a20 hz.le]
  · linarith only [mul_nonneg hz.le D.t8]
  · linarith only [mul_le_mul_of_nonneg_left D.tr hz.le]
  · linarith only [mul_le_mul_of_nonneg_left D.pn hz.le]


/-- Dispatcher.  The two scalar closers are hypotheses (normalised: `X + i = 1`). -/
theorem single_false
    (hle : ∀ {g X Y i j k a b c d e f p q r w s t : ℝ},
      Inputs g X Y i j k a b c d e f p q r w s t → X + i = 1 → j ≤ k → False)
    (hgt : ∀ {g X Y i j k a b c d e f p q r w s t : ℝ},
      Inputs g X Y i j k a b c d e f p q r w s t → X + i = 1 → k < j → False)
    (D : Inputs g X Y i j k a b c d e f p q r w s t) : False := by
  have hρ : 0 < X + i := add_pos_of_pos_of_nonneg D.hX D.hi
  let z := (X + i)⁻¹
  have hz : 0 < z := inv_pos.mpr hρ
  have Dn := D.scale hz
  have hunit : z * X + z * i = 1 := by
    rw [← mul_add]
    exact inv_mul_cancel₀ hρ.ne'
  rcases le_or_gt j k with hjk | hkj
  · exact hle Dn hunit (mul_le_mul_of_nonneg_left hjk hz.le)
  · exact hgt Dn hunit (mul_lt_mul_of_pos_left hkj hz)

theorem t8_of
    {K I J u v L ρ ell : ℝ}
    (hK : 0 < K) (hL : 0 < L)
    (h4 : K = a * I + b * J + c * K)
    (h3 : K = p * I + q * J + r * K)
    (hW : 0 ≤ u * I + v * J)
    (hu : u * L = ρ) (hv : v * L = ell)
    (hD : 0 < a * q - b * p) :
    0 ≤ (ρ * q - p * ell) * (1 - c) +
      (a * ell - ρ * b) * (1 - r) := by
  have h0 : 0 ≤ ρ * I + ell * J := by
    calc
      0 ≤ L * (u * I + v * J) := mul_nonneg hL.le hW
      _ = ρ * I + ell * J := by
        linear_combination I * hu + J * hv
  apply le_of_mul_le_mul_left _ hK
  rw [mul_zero]
  calc
    0 ≤ (a * q - b * p) * (ρ * I + ell * J) :=
      mul_nonneg hD.le h0
    _ = K * ((ρ * q - p * ell) * (1 - c) +
        (a * ell - ρ * b) * (1 - r)) := by
      symm
      linear_combination
        (ρ * q - p * ell) * h4 + (a * ell - ρ * b) * h3


theorem tr_of
    {K T z L S : ℝ}
    (hK : 0 < K) (hb : 0 < b) (hL : 0 < L)
    (h4 : K = a * K + b * T + c * K)
    (hR : (d - 1 + z + f) * K + (e - z) * T ≤ 0)
    (hproj : L * (e - z) = S) :
    L * b * (e + f - (1 - d)) ≤
      (b + c - (1 - a)) * S := by
  have hb0 :
      b * (e + f - (1 - d)) ≤
        (b + c - (1 - a)) * (e - z) := by
    apply le_of_mul_le_mul_left _ hK
    have hm := mul_le_mul_of_nonneg_left hR hb.le
    linear_combination hm + (e - z) * h4
  calc
    L * b * (e + f - (1 - d)) =
        L * (b * (e + f - (1 - d))) := by ring
    _ ≤ L * ((b + c - (1 - a)) * (e - z)) :=
      mul_le_mul_of_nonneg_left hb0 hL.le
    _ = (b + c - (1 - a)) * S := by
      rw [← hproj]
      ring


end Minimality.LeafB.P11d

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafB

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT
open Minimality.T24 Minimality.TailK2Close
open Minimality.T24.Corner

set_option maxHeartbeats 4000000 in
theorem part11d_of
    (hle : ∀ {g X Y i j k a b c d e f p q r w s t : ℝ},
      P11d.Inputs g X Y i j k a b c d e f p q r w s t → X + i = 1 → j ≤ k → False)
    (hgt : ∀ {g X Y i j k a b c d e f p q r w s t : ℝ},
      P11d.Inputs g X Y i j k a b c d e f p q r w s t → X + i = 1 → k < j → False) :
    Minimality.LeafB.Part11d_Single := by
  intro x F s t h hD4 hD5 hN

  have hL := h.1
  have cr := hL.cr
  have raw := P11aB.br_raw h
    ⟨UV10.k_ge_Vi h, UV10.k_ge_Uj h⟩

  let g := Gm x 0 0
  let X := Gm x 1 1
  let Y := Gm x 2 2
  let i := -Gm x 0 1
  let j := -Gm x 0 2
  let k := -Gm x 1 2
  let a := oblX0 x 4
  let b := oblX2 x 4
  let c := oblX6 x 4
  let d := oblX0 x 5
  let e := oblX2 x 5
  let f := oblX6 x 5
  let p := oblX0 x 3
  let q := oblX2 x 3
  let r := oblX6 x 3
  let w := omega3 x

  -- Gram signs and minors
  have hg := raw.hg
  have hX := raw.hX
  have hY := raw.hY
  have hi := raw.hi
  have hj := raw.hj
  have hk := raw.hk
  have hgX := raw.hgX
  have hgY := raw.hgY
  obtain ⟨-, -, -, -, -, -, hXY0⟩ :=
    A590.gram_facts F cr.1
  have hXY : 0 < X * Y - k ^ 2 := by
    dsimp [X, Y, k]
    rw [neg_sq]
    exact hXY0
  have hdet := B2.b2hdet_of F
  have hji := raw.hji

  -- Shape signs
  have ha := raw.ha
  have hb := raw.hb
  have hc := raw.hc
  have hd := raw.hd
  have he := raw.he
  have hf := raw.hf
  have hp := raw.hp
  have hal := raw.al_pos
  have hbe := raw.be_pos
  have hcal := raw.cal
  have hebe := raw.ebe
  have hfbe := raw.fbe
  have hq1 := raw.hq1
  have hr1 := raw.hr1

  -- Quad
  have hs := cr.2.2.2.2.1
  have ht := cr.2.2.2.2.2.1
  have hx3 := cr.2.2.2.2.2.2.1
  have hs1 := hL.s1
  have ht1 := hL.t1
  have hst : 1 < s + t := by
    linarith only [TailHinge.s_add_t_gt_one F hx3]
  obtain ⟨ep0, eq0, er0⟩ := A61.quad_obl F hs ht hx3
  have ep : p = 1 - s * (1 - a) - t * (1 - d) := by
    dsimp [p, a, d]
    linarith only [ep0]
  have eq : q = s * b + t * e := eq0
  have er : r = s * c + t * f := er0
  have hw0 := raw.hw1
  have hw := raw.hw

  -- Three caps
  have cap4 := raw.hcap4
  have cap5 := raw.hcap5
  have c126 := A84.cap126_5 F cr hL.q1 hL.r1
    hL.res hL.s1 hL.t1 hL.tau cr.2.1.1.2.2.2.1
  have cap126 :
      d * ((Y + k) * i + (X + k) * j) ≤
        (e + f - 1) * (X * Y - k ^ 2) := by
    have hh :
        d * (((Y + k) * i + (X + k) * j) /
          (X * Y - k ^ 2)) ≤ e + f - 1 := by
      unfold A84.muCap at c126
      dsimp [d, e, f, X, Y, i, j, k]
      linarith only [c126]
    rw [← mul_div_assoc] at hh
    exact (div_le_iff₀ hXY).mp hh

  -- A20, weak facet-8 determinant, strict facet-2 support
  have a20 := raw.h6b
  have k8 := raw.h7a
  have f2 := P11aB.br_delta F

  -- Tie vector coefficients
  have hL0 := Tie.L0_pos hL
  have hlu : Tie.l0 x * Tie.L0 x = X + i := by
    unfold Tie.l0
    exact div_mul_cancel₀ _ hL0.ne'
  have huv : Tie.u0 x * Tie.L0 x = g + i := by
    unfold Tie.u0
    exact div_mul_cancel₀ _ hL0.ne'

  -- Facet 8
  have hK8 : 0 < -F.f 8 (x 1) :=
    neg_pos.mpr (F.neg 8 1 (by decide))
  have e84 := Tie.facet_rel F 8 4 (by decide)
  have e83 := Tie.facet_rel F 8 3 (by decide)
  simp only [UV10.fa, UV10.fb, UV10.fc,
    F.zero 8 6 (by decide), zero_sub] at e84 e83
  have hw8 := Tie.row1_uv h hD5
  rw [Tie.W0_def, Tie.f8_dirv, zero_mul, add_zero] at hw8
  have t8 := P11d.t8_of hK8 hL0 e84 e83 hw8 hlu huv
    (A585.aqbp_pos F)

  -- Facet 4 at the projected vector
  have hK4 : 0 < -F.f 4 (x 1) :=
    neg_pos.mpr (F.neg 4 1 (by decide))
  have e44 := Tie.facet_rel F 4 4 (by decide)
  simp only [UV10.fa, UV10.fb, UV10.fc,
    F.zero 4 0 (by decide), F.zero 4 6 (by decide),
    zero_sub] at e44

  have hr4 := Tie.row3_uv h hD5
  rw [Tie.Rs_dirv F, Tie.f4_dirv] at hr4

  have hproj :
      Tie.L0 x * (e - Tie.lam x) =
        (g + i) * (e + f - (1 - d)) -
          (g + i + (j - k)) * f := by
    dsimp [Tie.L0, g, X, i, j, k, d, e, f]
    linarith only [Tie.Rs_tie_gram hL]

  have tr := P11d.tr_of hK4 hb hL0 e44 hr4 hproj

  -- PN in physical products
  have pn0 :
      (s + t) * Ng2 x ≤
        ⟪x 5 - x 0, x 2 - x 0⟫ := by
    have h5 := hL.p5
    unfold Res236K.P5 at h5
    rw [show x 3 - x 2 =
          (x 3 - x 0) - (x 2 - x 0) by abel,
        hx3, inner_sub_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_right] at h5
    unfold Ng2 Pg at hN
    rw [show ⟪x 4 - x 0, x 5 - x 0⟫ =
          ⟪x 5 - x 0, x 4 - x 0⟫ from
            real_inner_comm _ _] at hN
    unfold Ng2
    linarith only [h5, mul_le_mul_of_nonneg_left hN hs.le]

  -- Expand only the two products left in PN
  have pn :
      (s + t) *
        ((1 - d) ^ 2 * g + e ^ 2 * X + f ^ 2 * Y +
          2 * (1 - d) * e * i + 2 * (1 - d) * f * j -
          2 * e * f * k) ≤
        (X + i) * e + (g + i) * (1 - d) + f * (j - k) := by
    rw [Tie.NZ F] at pn0
    unfold Ng2 at pn0
    rw [Tie.xv_sub0 F 5, Tie.ddot] at pn0
    dsimp [g, X, Y, i, j, k, d, e, f]
    linarith only [pn0]

  have D : P11d.Inputs g X Y i j k
      a b c d e f p q r w s t :=
    ⟨hg, hX, hY, hi, hj, hk, hgX, hgY, hXY, hdet, hji,
     ha, hb, hc, hd, he, hf, hp, hal, hbe, hcal, hebe,
     hfbe, hq1, hr1,
     hs, ht, hs1, ht1, hst, ep, eq, er, hw0, hw,
     cap4, cap5, cap126, a20, k8, t8, f2, tr, pn⟩
  exact P11d.single_false hle hgt D

end Minimality.LeafB
