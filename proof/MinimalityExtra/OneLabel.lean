module

public import MinimalityExtra.ApexEdgeHeights
public import MinimalityExtra.OneLabelViews

/-!
# A bipyramid over a pentagon: one label and one inequality

Proof of `BipyramidWithOneLabelAndAShapeBoundIsLocallyRupert`.

The pentagon is `0 1 2 3 4`, the apices are `5` and `6`. `p`, `e`, `g` are the vectors from `3` to `5`, `4`, `6`.

- `bound`: the two rows and the heights of `ApexEdgeHeights` contradict the shape bound.
- `exX`: a solid with `b < 1` that satisfies all hypotheses.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace OneLabel

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring outline_of)
open SweepThroughAFace (view inner_view Values)
open PlaneThroughTwoEdges (Bip)
open AnglesOfABipyramid (bip_of)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k s1 R H s0 G N t : ℝ}

/-- **The faces and the shape bound contradict each other** if the solid is not locally Rupert. -/
theorem bound (W : Ring x U V a b m i d f J c k) (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (s10 : 0 < s1) (n0 : b * s1 < m)
    (K : d * (a - 1) < b * (1 - i)) (hu : (a - 1) * f ≤ (1 - i) * m) (hv : i * (m - a + 1) ≤ f - 1 + i) (tie : i * (m - a + 1) < f - 1 + i ∨ 1 < f)
    (δ0 : d + 1 < i + f) (M0 : m < a - 1 + b) (κ : (a + b - 1) * (1 - f) ≤ m * (i - d))
    (test : ((1 - i) * m - (a - 1) * f) * ((a - 1) * (f - d * s1) - (1 - i) * (m - b * s1)) < s1 * ((a - 1) - (m - b * s1)) * (b * (1 - i) - d * (a - 1)))
    (hL : ¬ IsLocallyRupert (univ.image x)) : False := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have d0 := W.d0
  have c0 := W.c0
  have i1 : i < 1 := W.iJ.trans W.J1
  have J0 : 0 < J := i0.trans W.iJ
  have j0 : 0 < 1 - i := sub_pos.2 i1
  obtain ⟨R, hR⟩ : ∃ R, (1 - i) * R = f - d * s1 := ⟨(f - d * s1) / (1 - i), mul_div_cancel₀ _ j0.ne'⟩
  obtain ⟨R1, nR, H, s0, G, N, e1, e2, Vs0, G0⟩ := faces W es hR
  have Vs : Values x U V a b m i d f J c k s1 R H s0 G N := ⟨Vs0, G0 K⟩
  have R0 : 0 < R := one_pos.trans R1
  have s1s0 := Vs.ss
  have s11 : s1 < 1 := Vs.ss.trans Vs.s01
  have β0 : 0 < a - 1 := pos_of_mul_pos_left ((sub_pos.2 n0).trans nR) R0.le
  have ev := W.ev
  -- the faces `125`, `126` at `1`
  have B : x 1 - x 3 = view x i (-d) f := by rw [view, W.hB]; module
  have eG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := by
    obtain ⟨p, p0, h⟩ := Vs.u1
    have e : ⟪U 1, x 1 - x 3⟫ = ⟪U 1, view x 1 0 0⟫ := by
      have h1 := on W.a1 1 5
      rw [inner_sub_right] at h1
      simp only [view, one_smul, zero_smul, add_zero, inner_sub_right]
      linarith
    rw [B, h, h] at e
    have e' := mul_left_cancel₀ p0.ne' e
    have h2 := b0.ne'
    field_simp at e'
    linear_combination e'
  have eN : i * N - d * ((N + m - a) / b) + f = 1 := by
    obtain ⟨p, p0, h⟩ := Vs.v1
    have e : ⟪V 1, x 1 - x 3⟫ = ⟪V 1, view x 0 0 1⟫ := by
      have h1 := on W.b1 1 6
      rw [inner_sub_right] at h1
      simp only [view, one_smul, zero_smul, zero_add, inner_sub_right]
      linarith
    rw [B, h, h] at e
    have e' := mul_left_cancel₀ p0.ne' e
    linear_combination e'
  have F1 : (1 - J - c) / k < 1 := by
    obtain ⟨p, p0, h⟩ := Vs.u4
    have h1 : ⟪U 4, view x 0 0 1⟫ < ⟪U 4, view x 1 0 0⟫ := by
      have h2 := off W.a4 6 5
      simp only [view, one_smul, zero_smul, zero_add, add_zero, inner_sub_right] at h2 ⊢
      linarith
    rw [h, h] at h1
    have h3 := lt_of_mul_lt_mul_left h1 p0.le
    linarith
  have G0 := Vs.G0
  have Kp : 0 < b * (1 - i) - d * (a - 1) := sub_pos.2 K
  -- where `125` is seen from the side
  obtain ⟨t, ht⟩ : ∃ t, t * (b * (1 - i) - d * (a - 1)) = (1 - i) * m - (a - 1) * f := ⟨_, div_mul_cancel₀ _ Kp.ne'⟩
  have t0 : 0 ≤ t := nonneg_of_mul_nonneg_left (b := b * (1 - i) - d * (a - 1)) (ht ▸ sub_nonneg.2 hu) Kp
  have ts : t < s1 := by
    have e : (s1 - t) * (b * (1 - i) - d * (a - 1)) = (1 - i) * ((a - 1) * R - (m - b * s1)) := by linear_combination -ht - (a - 1) * hR
    exact sub_pos.1 (pos_of_mul_pos_left (e ▸ mul_pos j0 (sub_pos.2 nR)) Kp.le)
  have ut : (m * G + 1 - a) / b = G * t := by
    rw [div_eq_iff b0.ne']
    have h : (b * f - d * m) * (m * G + 1 - a - G * t * b) = 0 := by
      linear_combination (m - t * b) * eG - b * ht
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left L0.ne')
  have ev1 : (N + m - a) / b * (i * b - d) = 1 - f - i * (a - m) := by
    have h2 := b0.ne'
    have h3 : (N + m - a) / b * b = N + m - a := div_mul_cancel₀ _ h2
    linear_combination eN + i * h3
  have ib : 0 < i * b - d := sub_pos.2 di
  have v0 : (N + m - a) / b ≤ 0 := by
    refine le_of_mul_le_mul_right ?_ ib
    rw [zero_mul, ev1]; linarith
  have tie' : (N + m - a) / b < 0 ∨ N < 0 := by
    rcases tie with h | h
    · refine .inl (neg_of_mul_neg_left (b := i * b - d) ?_ ib.le)
      rw [ev1]; linarith
    · rcases v0.lt_or_eq with h' | h'
      · exact .inl h'
      · rw [h', mul_zero, sub_zero] at eN
        exact .inr (neg_of_mul_neg_right (a := i) (by linarith) i0.le)
  have s00 : 0 < s0 := s10.trans s1s0
  have u0 : 0 ≤ (m * G + 1 - a) / b := ut ▸ mul_nonneg G0.le t0
  have low := lower_row W Vs hL b0 G0 R1 F1 δ0 t0 ts s11 s1s0 n0 ut (v0.trans t0)
  have up := upper_row W Vs hL b0 G0 s10 s00 δ0 M0 κ u0 v0 tie'
  -- the heights
  have G2 : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := by
    refine real_inner_self_pos.2 fun h => Δ ?_
    rw [h]; simp [det3]
  obtain ⟨X, hX⟩ : ∃ X, ⟪x 5 - x 3, x 6 - x 3⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ G2.ne').symm⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, ⟪x 2 - x 3, x 6 - x 3⟫ = Z * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ G2.ne').symm⟩
  obtain ⟨S, hS⟩ : ∃ S, ⟪x 4 - x 3, x 6 - x 3⟫ = S * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ G2.ne').symm⟩
  have v1 : 1 - f - i * (a - m) < (i * b - d) * s1 := lt_of_le_of_lt (by linarith) (mul_pos ib s10)
  obtain ⟨X0, aX, -, -, s1S, -, ang⟩ := ApexEdgeHeights.heights W ⟨e1, e2, es, s10, n0, v1, Kp⟩ hL hX hZ hS
  -- the two rows in the coordinates
  have low' : 0 ≤ (1 - i) * ⟪x 4 - x 3, x 5 - x 3⟫ + d * ⟪x 4 - x 3, x 4 - x 3⟫ - f * (S * ⟪x 6 - x 3, x 6 - x 3⟫) -
      t * (1 - i) * (X * ⟪x 6 - x 3, x 6 - x 3⟫) - t * d * (S * ⟪x 6 - x 3, x 6 - x 3⟫) + t * f * ⟪x 6 - x 3, x 6 - x 3⟫ := by
    have e : x 5 - x 1 = view x (1 - i) d (-f) := by
      rw [show x 5 - x 1 = (x 5 - x 3) - (x 1 - x 3) by abel, B, view, view]; module
    rw [e] at low
    simp only [view, zero_smul, zero_add, one_smul, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at low
    rw [real_inner_comm (x 4 - x 3) (x 6 - x 3), real_inner_comm (x 5 - x 3) (x 6 - x 3), hX, hS] at low
    linear_combination low
  have up' : 0 ≤ i * ⟪x 4 - x 3, x 5 - x 3⟫ - d * ⟪x 4 - x 3, x 4 - x 3⟫ + (f - 1) * (S * ⟪x 6 - x 3, x 6 - x 3⟫) := by
    have e : x 1 - x 6 = view x i (-d) (f - 1) := by
      rw [show x 1 - x 6 = (x 1 - x 3) - (x 6 - x 3) by abel, B, view, view]; module
    rw [e] at up
    simp only [view, zero_smul, zero_add, add_zero, one_smul, inner_add_right, real_inner_smul_right] at up
    rw [hS] at up
    linear_combination up
  have sum : 0 ≤ S * (X - 1) + t * (f - (1 - i) * X - d * S) := by
    refine nonneg_of_mul_nonneg_left (b := ⟪x 6 - x 3, x 6 - x 3⟫) ?_ G2
    rw [hX] at ang
    linarith
  -- the algebra
  obtain ⟨Xm, hXm⟩ : ∃ z, z * (a - 1) = m - b * s1 := ⟨_, div_mul_cancel₀ _ β0.ne'⟩
  have XXm : X ≤ Xm := by
    refine le_of_mul_le_mul_right ?_ β0
    rw [hXm]
    linarith [mul_le_mul_of_nonneg_left s1S b0.le]
  have XmR : Xm < R := by
    refine lt_of_mul_lt_mul_right (a := a - 1) ?_ β0.le
    rw [hXm, mul_comm R]; exact nR
  have T : t * (1 - i) * (R - Xm) < s1 * (1 - Xm) := by
    refine lt_of_mul_lt_mul_right (a := (a - 1) * (b * (1 - i) - d * (a - 1))) ?_ (mul_pos β0 Kp).le
    have e1 : t * (1 - i) * (R - Xm) * ((a - 1) * (b * (1 - i) - d * (a - 1))) =
        ((1 - i) * m - (a - 1) * f) * ((a - 1) * (f - d * s1) - (1 - i) * (m - b * s1)) := by
      rw [← ht, ← hR, ← hXm]; ring
    have e2 : s1 * (1 - Xm) * ((a - 1) * (b * (1 - i) - d * (a - 1))) = s1 * ((a - 1) - (m - b * s1)) * (b * (1 - i) - d * (a - 1)) := by
      rw [← hXm]; ring
    rw [e1, e2]; exact test
  have Xm1 : Xm < 1 := by
    have h1 : 0 ≤ t * (1 - i) * (R - Xm) := mul_nonneg (mul_nonneg t0 j0.le) (sub_pos.2 XmR).le
    exact sub_pos.1 (pos_of_mul_pos_right (h1.trans_lt T) s10.le)
  have tj : t * (1 - i) ≤ s1 := (mul_le_of_le_one_right t0 (by linarith)).trans ts.le
  have h1 : S * (X - 1) ≤ s1 * (X - 1) := mul_le_mul_of_nonpos_right s1S (by linarith)
  have h2 : 0 ≤ t * d * (S - s1) := mul_nonneg (mul_nonneg t0 d0.le) (sub_nonneg.2 s1S)
  have h3 : 0 ≤ (s1 - t * (1 - i)) * (Xm - X) := mul_nonneg (sub_nonneg.2 tj) (sub_nonneg.2 XXm)
  have e : t * (f - (1 - i) * X - d * S) = t * (1 - i) * (R - X) - t * d * (S - s1) := by linear_combination -t * hR
  linarith

end OneLabel

/-- **One label and one inequality.** -/
theorem bipyramidWithOneLabelAndAShapeBoundIsLocallyRupert : BipyramidWithOneLabelAndAShapeBoundIsLocallyRupert := by
  intro x U V a b m i d f J c k s1 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 es s10 n0 K hu hv tie δ0 M0 κ test A
  have W : StoppedWall.Ring x U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  by_contra hL
  exact OneLabel.bound (W.map A) es s10 n0 K hu hv tie δ0 M0 κ test hL

namespace OneLabel

/-! ### An example -/

/-- A solid with `b = 22/127 < 1`. -/
noncomputable def exX : Fin 7 → ℝ³ :=
  ![!₂[4, -2, 8], !₂[5, -4, -5], !₂[-6, -5, -1], !₂[-6, 8, -3], !₂[2, 6, 6], !₂[-6, -5, 1], !₂[5, 2, -6]]

noncomputable def exU : Fin 5 → ℝ³ := ![!₂[25, -137, 23], !₂[2, -22, 0], !₂[-26, 0, 0], !₂[-109, 32, 104], !₂[-62, 6, 86]]

noncomputable def exV : Fin 5 → ℝ³ := ![!₂[80, 1, 6], !₂[-23, -11, -66], !₂[-51, -22, -143], !₂[60, 123, -26], !₂[104, 30, 16]]

theorem outer_of_values {t : Finset (Fin 7)} {n : ℝ³} {v : ℝ} (h : ∀ j, (j ∈ t → ⟪n, exX j⟫ = v) ∧ (j ∉ t → ⟪n, exX j⟫ < v)) : IsOuterNormal exX t n :=
  fun i hi j => by
    rw [(h i).1 hi]; exact h j

/-- The solid `exX` satisfies all hypotheses of `BipyramidWithOneLabelAndAShapeBoundIsLocallyRupert`. So all its linear images are locally Rupert. -/
theorem ex_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun j => A (exX j)) := by
  refine MinimalityExtra.bipyramidWithOneLabelAndAShapeBoundIsLocallyRupert exX exU exV (131/127) (22/127) (16/127) (764/1703) (121/1703) (1791/1703) (916/1703) (1763/1703) (266/1703) (681/1028)
    ?u0 ?u1 ?u2 ?u3 ?u4 ?v0 ?v1 ?v2 ?v3 ?v4 ?hm ?hA ?hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) A
  case u0 =>
    refine outer_of_values (v := 558) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, PiLp.inner_apply, Fin.sum_univ_three]
  case u1 =>
    refine outer_of_values (v := 98) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, PiLp.inner_apply, Fin.sum_univ_three]
  case u2 =>
    refine outer_of_values (v := 156) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, PiLp.inner_apply, Fin.sum_univ_three]
  case u3 =>
    refine outer_of_values (v := 598) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, PiLp.inner_apply, Fin.sum_univ_three]
  case u4 =>
    refine outer_of_values (v := 428) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, PiLp.inner_apply, Fin.sum_univ_three]
  case v0 =>
    refine outer_of_values (v := 366) fun j => ?_
    fin_cases j <;> norm_num [exX, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case v1 =>
    refine outer_of_values (v := 259) fun j => ?_
    fin_cases j <;> norm_num [exX, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case v2 =>
    refine outer_of_values (v := 559) fun j => ?_
    fin_cases j <;> norm_num [exX, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case v3 =>
    refine outer_of_values (v := 702) fun j => ?_
    fin_cases j <;> norm_num [exX, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case v4 =>
    refine outer_of_values (v := 484) fun j => ?_
    fin_cases j <;> norm_num [exX, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case hm =>
    ext l
    fin_cases l <;> norm_num [exX]
  case hA =>
    ext l
    fin_cases l <;> norm_num [exX]
  case hB =>
    ext l
    fin_cases l <;> norm_num [exX]

end OneLabel

end MinimalityExtra
