module

public import Minimality.Cell2Up025
public import Minimality.Type24VVFree
public import Minimality.Type24TailCerts
public import Minimality.TailR0Cells
public import Minimality.TailK2Close

@[expose] public section

set_option autoImplicit false

/-!
# b17f5: first lemmas of the BoxL2 cover (Astra cascade B17)

* `f5_sectorA_lexAny`, `f5_lexAny`: the lex view `(x5 - x0, x4 - x0, x2 - x0)`, rim `2-5-3-6`, positive facets
  `{6, 7}`, negative `{2, 3, 5, 8}`.
* `n8_F5_eq`, `n5_F5_neg_iff`: metric-free facet signs at `F5 = x5 - x0`.
* `e_rows_strict`: the strict rows `z3 < z6`, `z5 < z2` at `E = x2 - x0` on the crown.
-/

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
open Minimality.LexCell Minimality.H24K.SAT Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36
open Minimality.ChainAssembly Minimality.TailK2Close Minimality.CoverOB1

namespace Minimality.B17

variable {x : Fin 7 → ℝ³}

/-! ## (1) the F5 sector A -/

/-- `RobUni` of a 4-cycle from `z0 < z1` and `z3 < z2`. -/
theorem robUni4_opp {z : ZMod 4 → ℝ} (h01 : z 0 < z 1) (h32 : z 3 < z 2) : RobUni z := by
  have ha : ((0 : ZMod 4) + 1 = 1) ∧ ((0 : ZMod 4) + 2 = 2) ∧ ((0 : ZMod 4) + 3 = 3) ∧
      ((1 : ZMod 4) + 1 = 2) ∧ ((1 : ZMod 4) + 2 = 3) ∧ ((1 : ZMod 4) + 3 = 0) ∧
      ((2 : ZMod 4) + 1 = 3) ∧ ((2 : ZMod 4) + 2 = 0) ∧ ((2 : ZMod 4) + 3 = 1) ∧
      ((3 : ZMod 4) + 1 = 0) ∧ ((3 : ZMod 4) + 2 = 1) ∧ ((3 : ZMod 4) + 3 = 2) := by decide
  obtain ⟨a01, a02, a03, a11, a12, a13, a21, a22, a23, a31, a32, a33⟩ := ha
  intro B b c d hb hbc hcd hd
  have hB : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 := by revert B; decide
  have hb1 : b = 1 := by omega
  have hc2 : c = 2 := by omega
  have hd3 : d = 3 := by omega
  subst hb1 hc2 hd3
  rintro ⟨h1, h2, h3, h4⟩
  rcases hB with rfl | rfl | rfl | rfl <;>
  simp only [Nat.cast_one, Nat.cast_ofNat, a01, a02, a03, a11, a12, a13, a21, a22, a23,
    a31, a32, a33] at h1 h2 h3 h4 <;>
  linarith

/-- The rim `2-5-3-6`. -/
def f5Rim : ZMod 4 → Fin 7 := ![2, 5, 3, 6]

theorem f5Rim_inj : Function.Injective f5Rim := by decide
theorem f5Rim_cyc : S0xCycUD s0x_S24 f5Rim {6, 7} {2, 3, 5, 8} := by decide +kernel

/-- Facet signs at `F5 = x5 - x0`, `F4 = x4 - x0`, `E = x2 - x0` that follow from membership. -/
theorem f5_n6 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 6, x 5 - x 0⟫ := by
  rw [← F.hN, F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)]
theorem f5_n2 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 2, x 5 - x 0⟫ = 0 := by
  rw [← F.hN, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring
theorem f5_n3 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
  rw [← F.hN, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
theorem f4_n2 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 2, x 4 - x 0⟫ < 0 := by
  rw [← F.hN, F.zero 2 0 (by decide)]; linarith [F.neg 2 4 (by decide)]
theorem f4_n3 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
  rw [← F.hN, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring

/-- **F5 sector A.**  Lex view `(x5 - x0, x4 - x0, x2 - x0)`, facet signs `n5, n8 < 0 < n7` at `F5`, and `RobUni`
of the rim `2-5-3-6` at `F5`. -/
theorem f5_sectorA_lexAny (F : S0xFac 9 s0x_S24 x)
    (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0) (h8 : ⟪F.N 8, x 5 - x 0⟫ < 0) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (hrob : RobUni (fun i : ZMod 4 => ⟪x (![2, 5, 3, 6] i), x 5 - x 0⟫)) : Gen.LexAny F := by
  refine VVFree.lexAny_of_lexView F (by norm_num) f5Rim_inj f5Rim_cyc (x 5 - x 0) (x 4 - x 0) (x 2 - x 0) ?_ ?_ hrob
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Or.inl (f5_n6 F)
    · exact Or.inl h7
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨by rw [f5_n2 F, neg_zero], Or.inl (neg_pos.2 (f4_n2 F))⟩
    · refine Or.inr ⟨by rw [f5_n3 F, neg_zero], Or.inr ⟨by rw [f4_n3 F, neg_zero], ?_⟩⟩
      exact neg_pos.2 (C2Up025.e_n3 F)
    · exact Or.inl (neg_pos.2 h5)
    · exact Or.inl (neg_pos.2 h8)

/-- **(29) form.**  `z2 < z5` and `z6 < z3` at `F5` give the rim condition. -/
theorem f5_lexAny (F : S0xFac 9 s0x_S24 x)
    (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0) (h8 : ⟪F.N 8, x 5 - x 0⟫ < 0) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (h25 : ⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫) (h63 : ⟪x 6, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫) :
    Gen.LexAny F := by
  refine f5_sectorA_lexAny F h5 h8 h7 (robUni4_opp ?_ ?_)
  · show ⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫; exact h25
  · show ⟪x 6, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫; exact h63

/-! ## (2) metric-free facet signs at `F5` -/

/-- `t n8.F5 = (s - 1) f8(x0)` (from `x3 - x0 = s F4 + t F5`, `3, 4 ∈ 346`). -/
theorem n8_F5_eq (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    t * ⟪F.N 8, x 5 - x 0⟫ = (s - 1) * F.f 8 (x 0) := by
  have h3 : ⟪F.N 8, x 3 - x 0⟫ = F.f 8 (x 3) - F.f 8 (x 0) := (F.hN 8 _ _).symm
  have h4 : ⟪F.N 8, x 4 - x 0⟫ = F.f 8 (x 4) - F.f 8 (x 0) := (F.hN 8 _ _).symm
  have e := congrArg (fun y => ⟪F.N 8, y⟫) hx3
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [h3, h4, F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at e
  linear_combination (-1 : ℝ) * e

/-- `n5.F5 = (d - 1) f5(x0)` in frame coordinates, so `n5.F5 < 0 <-> 1 < d`. -/
theorem n5_F5_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 5, x 5 - x 0⟫ = (Yf x 5 0 - 1) * F.f 5 (x 0) := by
  have hE := T24.TailCerts.frameE_det_ne_of_fac F
  have h := Frame.frame_eq x 1 0 2 6 hE 5
  rw [TailR0Cells.emb_frameE_eq] at h
  have hx : x 5 - x 1 = Yf x 5 0 • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) + Yf x 5 2 • (x 6 - x 1) := by
    rw [h]; simp only [Yf]; abel
  have e := congrArg (fun y => ⟪F.N 5, y⟫) hx
  simp only [inner_add_right, real_inner_smul_right] at e
  have a0 : ⟪F.N 5, x 0 - x 1⟫ = F.f 5 (x 0) - F.f 5 (x 1) := (F.hN 5 _ _).symm
  have a2 : ⟪F.N 5, x 2 - x 1⟫ = F.f 5 (x 2) - F.f 5 (x 1) := (F.hN 5 _ _).symm
  have a6 : ⟪F.N 5, x 6 - x 1⟫ = F.f 5 (x 6) - F.f 5 (x 1) := (F.hN 5 _ _).symm
  have a5 : ⟪F.N 5, x 5 - x 1⟫ = F.f 5 (x 5) - F.f 5 (x 1) := (F.hN 5 _ _).symm
  have a50 : ⟪F.N 5, x 5 - x 0⟫ = F.f 5 (x 5) - F.f 5 (x 0) := (F.hN 5 _ _).symm
  rw [a0, a2, a6, a5, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
  rw [a50]
  linear_combination e

theorem n5_F5_neg_iff (F : S0xFac 9 s0x_S24 x) : ⟪F.N 5, x 5 - x 0⟫ < 0 ↔ 1 < Yf x 5 0 := by
  rw [n5_F5_eq F]
  have h0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  constructor
  · intro h
    by_contra hn
    push Not at hn
    nlinarith
  · intro h; nlinarith

/-! ## (3) strict rows at `E` -/

/-- The algebra of A17 (47), in Gram entries. -/
theorem rows_alg (a b c g k p q r w d e f : ℝ) (hp : 0 < p) (hr : 1 < r) (hq : q ≤ 1) (hw : 0 < w)
    (hwp : w * p = q + r - 1) (hb : b ≤ 0) (hk : k ≤ 0) (hc : 0 < c) (hD : w * (c - b) < a - b)
    (hT : 0 ≤ p * (a + w * b) + (q - 1) * (b + w * c) + r * (g + w * k))
    (hf : 0 < f) (hwd : 0 < w * d - e - f + 1) (hrd : 0 < r * d - p * f) :
    p * (b - a) + q * (c - b) + (r - 1) * (k - g) < 0 ∧
      d * (b - a) + (e - 1) * (c - b) + f * (k - g) < 0 := by
  have hA : 0 < c - b := by linarith
  have hD' : 0 < a - b - w * (c - b) := by linarith
  have hQe : r * (c - b) - (p + q - 1) * (b + w * c) =
      (1 - q) * (1 + w) * c + (r + p + q - 1) * (-b) := by linear_combination (-c) * hwp
  have hQ : 0 ≤ r * (c - b) - (p + q - 1) * (b + w * c) := by
    rw [hQe]
    have h1 : 0 ≤ (1 - q) * (1 + w) * c := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hc.le
    have h2 : 0 ≤ (r + p + q - 1) * (-b) := mul_nonneg (by nlinarith) (by linarith)
    linarith
  have hkk : 0 ≤ r * (1 + w) * (-k) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hX : r * ((k - g) - (c - b)) ≤ p * (a - b - w * (c - b)) := by nlinarith
  have hpD : 0 < p * (a - b - w * (c - b)) := mul_pos hp hD'
  have hY : 0 ≤ (r - 1) * (p * (a - b - w * (c - b)) - r * ((k - g) - (c - b))) :=
    mul_nonneg (by linarith) (by linarith)
  constructor
  · have hrG : r * (p * (b - a) + q * (c - b) + (r - 1) * (k - g)) < 0 := by
      have e1 : r * (p * (b - a) + q * (c - b) + (r - 1) * (k - g)) =
          -(p * (a - b - w * (c - b))) - (r - 1) * (p * (a - b - w * (c - b)) - r * ((k - g) - (c - b))) := by
        linear_combination (-(c - b) * r) * hwp
      rw [e1]; linarith
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r) hn]
  · have hrG : r * (d * (b - a) + (e - 1) * (c - b) + f * (k - g)) < 0 := by
      have e1 : r * (d * (b - a) + (e - 1) * (c - b) + f * (k - g)) =
          -((r * d - p * f) * (a - b - w * (c - b))) - r * (w * d - e - f + 1) * (c - b)
          - f * (p * (a - b - w * (c - b)) - r * ((k - g) - (c - b))) := by
        ring
      have t1 : 0 < (r * d - p * f) * (a - b - w * (c - b)) := mul_pos hrd hD'
      have t2 : 0 < r * (w * d - e - f + 1) * (c - b) := mul_pos (mul_pos (by linarith) hwd) hA
      have t3 : 0 ≤ f * (p * (a - b - w * (c - b)) - r * ((k - g) - (c - b))) :=
        mul_nonneg hf.le (by linarith)
      rw [e1]; linarith
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r) hn]

/-- Affine functional of a facet in oblique coordinates at `x1`. -/
theorem b17_frep (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 7) :
    F.f t (x v) - F.f t (x 1) = oblX0 x v * (F.f t (x 0) - F.f t (x 1)) +
      oblX2 x v * (F.f t (x 2) - F.f t (x 1)) + oblX6 x v * (F.f t (x 6) - F.f t (x 1)) := by
  have h := congrArg (fun y => ⟪F.N t, y⟫) (Minimality.Cell2LC.hrep x F v)
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h
  exact h

/-- `wd - e - f + 1 > 0` (strict `236` support at `x5`). -/
theorem wd_pos (F : S0xFac 9 s0x_S24 x) :
    0 < omega3 x * oblX0 x 5 - oblX2 x 5 - oblX6 x 5 + 1 := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hwp := omega3_mul_X0 F
  have h3 := b17_frep F 7 3
  have h5 := b17_frep F 7 5
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at h3
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at h5
  have hu : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have h50 : F.f 7 (x 5) < 0 := F.neg 7 5 (by decide)
  have key : oblX0 x 3 * F.f 7 (x 5) =
      F.f 7 (x 1) * (oblX0 x 3 * (omega3 x * oblX0 x 5 - oblX2 x 5 - oblX6 x 5 + 1)) := by
    linear_combination (oblX0 x 3) * h5 - (oblX0 x 5) * h3 + (-(F.f 7 (x 1) * oblX0 x 5)) * hwp
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg hp.le (neg_nonneg.2 hn), mul_pos hp (neg_pos.2 hu), mul_nonneg (mul_nonneg hp.le (neg_nonneg.2 hn)) (neg_nonneg.2 hu.le), mul_pos hp (neg_pos.2 h50)]

/-- `r d - p f > 0` (`n6` incidences). -/
theorem rd_pf_pos (F : S0xFac 9 s0x_S24 x) :
    0 < oblX6 x 3 * oblX0 x 5 - oblX0 x 3 * oblX6 x 5 := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hwp := omega3_mul_X0 F
  have hWd := wd_pos F
  have h3 := b17_frep F 6 3
  have h5 := b17_frep F 6 5
  rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at h3
  rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at h5
  have hu : F.f 6 (x 1) < 0 := F.neg 6 1 (by decide)
  have hz : F.f 6 (x 6) < 0 := F.neg 6 6 (by decide)
  have key : (oblX6 x 3 * oblX0 x 5 - oblX0 x 3 * oblX6 x 5) * F.f 6 (x 6) =
      F.f 6 (x 1) * (oblX0 x 3 * (omega3 x * oblX0 x 5 - oblX2 x 5 - oblX6 x 5 + 1)) := by
    linear_combination (-(oblX0 x 5)) * h3 + (oblX0 x 3) * h5 + (-(F.f 6 (x 1) * oblX0 x 5)) * hwp
  have hneg : F.f 6 (x 1) * (oblX0 x 3 * (omega3 x * oblX0 x 5 - oblX2 x 5 - oblX6 x 5 + 1)) < 0 :=
    mul_neg_of_neg_of_pos hu (mul_pos hp hWd)
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg (neg_nonneg.2 hn) (neg_nonneg.2 hz.le)]

/-- **(47), strict.**  `z3 < z6` and `z5 < z2` at `E = x2 - x0` on the strict crown. -/
theorem e_rows_strict (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 ≤ 1)
    (hD : omega3 x * (Gm x 1 1 - Gm x 0 1) < Gm x 0 0 - Gm x 0 1)
    (h23 : ⟪x 2, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫) :
    ⟪x 3, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫ ∧ ⟪x 5, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫ := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hw := omega3_pos_of_r F hr
  have hwp := omega3_mul_X0 F
  have hb : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 := hO.1
  have hk : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0 := hO.2.2
  have hc : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := by
    refine real_inner_self_pos.2 fun h => ?_
    have h0 : x 2 = x 1 := sub_eq_zero.1 h
    have z := F.zero 1 1 (by decide)
    have n := F.neg 1 2 (by decide)
    rw [h0] at n; linarith
  have eb : bE9 x = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by
    simp only [bE9, capView, one_smul, zero_smul, add_zero]
  have r3 := Minimality.Cell2LC.hrep x F 3
  have r5 := Minimality.Cell2LC.hrep x F 5
  have hD' : omega3 x * (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) <
      ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ := by
    simpa [Gm, frameGram] using hD
  set e0 := x 0 - x 1 with he0
  set e2 := x 2 - x 1 with he2
  set e6 := x 6 - x 1 with he6
  have ex : ∀ v : Fin 7, x v = x 1 + (x v - x 1) := fun v => by abel
  have c02 : ⟪e2, e0⟫ = ⟪e0, e2⟫ := real_inner_comm e0 e2
  have c06 : ⟪e6, e0⟫ = ⟪e0, e6⟫ := real_inner_comm e0 e6
  have c26 : ⟪e6, e2⟫ = ⟪e2, e6⟫ := real_inner_comm e2 e6
  have hE : x 2 - x 0 = e2 - e0 := by simp only [he0, he2]; abel
  have hT : 0 ≤ oblX0 x 3 * (⟪e0, e0⟫ + omega3 x * ⟪e0, e2⟫) +
      (oblX2 x 3 - 1) * (⟪e0, e2⟫ + omega3 x * ⟪e2, e2⟫) +
      oblX6 x 3 * (⟪e0, e6⟫ + omega3 x * ⟪e2, e6⟫) := by
    have h1 : ⟪x 3 - x 2, bE9 x⟫ = ⟪x 3 - x 1, bE9 x⟫ - ⟪e2, bE9 x⟫ := by
      rw [← inner_sub_left]; congr 1; simp only [he2]; abel
    have h2 : 0 ≤ ⟪x 3 - x 2, bE9 x⟫ := by rw [inner_sub_left]; linarith
    rw [h1, r3, eb] at h2
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      c02, c06, c26] at h2
    linarith
  have z36 : ⟪x 3, x 2 - x 0⟫ - ⟪x 6, x 2 - x 0⟫ =
      oblX0 x 3 * (⟪e0, e2⟫ - ⟪e0, e0⟫) + oblX2 x 3 * (⟪e2, e2⟫ - ⟪e0, e2⟫) +
        (oblX6 x 3 - 1) * (⟪e2, e6⟫ - ⟪e0, e6⟫) := by
    rw [← inner_sub_left, show x 3 - x 6 = (oblX0 x 3 • e0 + oblX2 x 3 • e2 + oblX6 x 3 • e6) - e6 by
      rw [← r3]; simp only [he6]; abel, hE]
    simp only [inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left, c02, c06, c26]
    ring
  have z52 : ⟪x 5, x 2 - x 0⟫ - ⟪x 2, x 2 - x 0⟫ =
      oblX0 x 5 * (⟪e0, e2⟫ - ⟪e0, e0⟫) + (oblX2 x 5 - 1) * (⟪e2, e2⟫ - ⟪e0, e2⟫) +
        oblX6 x 5 * (⟪e2, e6⟫ - ⟪e0, e6⟫) := by
    rw [← inner_sub_left, show x 5 - x 2 = (oblX0 x 5 • e0 + oblX2 x 5 • e2 + oblX6 x 5 • e6) - e2 by
      rw [← r5]; simp only [he2]; abel, hE]
    simp only [inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left, c02, c06, c26]
    ring
  have := rows_alg ⟪e0, e0⟫ ⟪e0, e2⟫ ⟪e2, e2⟫ ⟪e0, e6⟫ ⟪e2, e6⟫ (oblX0 x 3) (oblX2 x 3) (oblX6 x 3)
    (omega3 x) (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) hp hr hq hw hwp hb hk hc hD' hT hf (wd_pos F) (rd_pf_pos F)
  constructor <;> linarith [this.1, this.2]

end Minimality.B17
