module

public import MinimalityExtra.TricappedInequalities.CornerOne.Tests
public import MinimalityExtra.TricappedInequalities.CornerOne.SecondCase
public import MinimalityExtra.TricappedInequalities.InnerShapeInequalities

/-!
# Parallel sides: the corner `1` above the cap `5`

The statement `CornerOne` about nine numbers. With `θ = p e / M` the row `ten` is `i X + j (b + z) ≤ E`; for `1 < θ` the numbers `i`,
    `j` are those of `θ = 1`.
For `0 ≤ Φ` the inequality is `Shape.caseOne`, and for `Φ < 0` it is `caseTwo`. The sign of `Φ` is known for `1 < θ`, from the test `l1`.
-/

@[expose] public section

namespace MinimalityExtra.TricappedInnerShapeInequalities

open TricappedCornerOne

/-- **The corner `1` above the cap `5`.** -/
theorem cornerOne : CornerOne := by
  intro n R hMG T t hT _ Y HY z F X E H H'
  have N := signs R
  obtain ⟨p, q, r, s, e, D⟩ := n
  have s0 : 0 < s := R.s0
  have e0 : 0 < e := R.e0
  have p0 : 0 < p := N.p0
  have hκ : Num.ka ⟨p, q, r, s, e, D⟩ Y * Y = Y - D := by
    have Y0 : Y ≠ 0 := (N.b0.trans HY.bY).ne'
    simp only [Num.ka]; field_simp
  have ten := H.ten
  have ML := H.ML
  have NR := H'.NR
  have bY := HY.bY
  have DY : D < Y := HY.DY
  have A := H.A
  generalize Num.ka ⟨p, q, r, s, e, D⟩ Y = κ at hκ ML
  obtain ⟨h, P, J, G, M, c, L, S', N', K₀, Fz, S⟩ : ∃ h P J G M c L S' N' K₀ Fz : ℝ,
      Shape p q r s D (1 - s) (p - s) (1 - s + r * s) (1 - r) (D - 1 + q) h P J G M c L S' N' K₀ Fz := by
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, s0, R.sp, R.p1, R.q1, R.r0, R.r1, R.D1, R.sD, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have h := mul_lt_mul_of_pos_left R.lev R.r0
      have e : r * (1 - q + (1 - s) / r) = r * (1 - q) + (1 - s) := by rw [mul_add, mul_div_cancel₀ _ R.r0.ne']
      change r * (1 - q + (1 - s) / r) < r * D at h
      linarith
    · have h : q * ((1 - s + r * s) * D) < (s * (p + q) - p) * (r + q - r * q) := hMG
      exact h.trans_eq (by ring)
  have hM := S.hM.symm
  have hP := S.hP.symm
  have hK := S.hK.symm
  have hc := S.hc
  have hN := S.hN
  subst hc hN
  have Te := S.tests
  have KM := S.KM
  have M0 := S.M0
  have K0 := S.K0
  have a0 := S.a0
  have D0 := S.D0
  have P0 := S.P0
  have N0 : 0 < 1 - s + r * s + z := add_pos_of_pos_of_nonneg S.b0 H.z0
  have hPP : Num.P ⟨p, q, r, s, e, D⟩ = P := hP
  have goal : Num.goal ⟨p, q, r, s, e, D⟩ (1 + P) (p - s * (1 + P)) (-D) Y z F X E =
      (1 + P) * (E + (Y - (1 - s + r * s)) * z) - (M + s * D) * (X + (Y - (1 - s + r * s)) * F) + D * (Y + z) := by
    have c : M + s * D = s * (1 + P) - p := S.cU
    rw [c]; simp only [Num.goal, Num.b]; ring
  rw [hPP]
  change 0 < Num.goal ⟨p, q, r, s, e, D⟩ (1 + P) (p - s * (1 + P)) (-D) Y z F X E
  rw [goal]
  have ML' : 0 ≤ s * D + s * (1 - κ * (1 - r)) * z - s * (D - (1 - s + r * s) * (1 - κ) - (p - s) * r) * F - (p - s * κ) * X - κ * E := ML
  have A' : (1 - s + r * s) * F ≤ X := sub_nonneg.1 A
  have Qe : Num.a ⟨p, q, r, s, e, D⟩ + s * D + p * e = p - s + s * D + p * e := rfl
  have Q0 : 0 < p - s + s * D + p * e := add_pos (add_pos a0 (mul_pos s0 D0)) (mul_pos p0 e0)
  have hρ : Num.rho ⟨p, q, r, s, e, D⟩ = max ((p - s) / s) ((p - s) * P / (p - s + s * D + p * e)) := by rw [← hP]; rfl
  have ten' : 0 ≤ (p - s - Num.rho ⟨p, q, r, s, e, D⟩ * s) * X + (1 + Num.rho ⟨p, q, r, s, e, D⟩) * E -
      (p + q - 1 - Num.rho ⟨p, q, r, s, e, D⟩) * (1 - s + r * s + z) := ten
  have sM : s * P - (p - s) - s * D = M := by rw [← hP, ← hM]; ring
  rcases le_total (p * e) M with hθ | hθ
  · -- the second value of `ρ`
    have e1 : Num.rho ⟨p, q, r, s, e, D⟩ = (p - s) * P / (p - s + s * D + p * e) := by
      rw [hρ, max_eq_right]
      rw [div_le_div_iff₀ s0 Q0, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) a0.le
    have e2 := div_mul_cancel₀ ((p - s) * P) Q0.ne'
    rw [← e1] at e2
    generalize Num.rho ⟨p, q, r, s, e, D⟩ = ρ at e2 ten'
    have Kp : 0 < K₀ + p * e := add_pos K0 (mul_pos p0 e0)
    have row : (p - s) * (M - p * e) * X + (M * D + (p + q - 1) * (p * e)) * (1 - s + r * s + z) ≤ (K₀ + p * e) * E := by
      have h := mul_nonneg Q0.le ten'
      refine sub_nonneg.1 (h.trans_eq ?_)
      rw [← hK]
      rw [← hP] at e2
      rw [← hM]
      linear_combination (-s * X + E + (1 - s + r * s + z)) * e2
    have hθM : p * e = p * e / M * M := (div_mul_cancel₀ _ M0.ne').symm
    have θ1 : p * e / M ≤ 1 := (div_le_one M0).2 hθ
    have θ0 : 0 < p * e / M := div_pos (mul_pos p0 e0) M0
    generalize p * e / M = θ at hθM θ1 θ0
    obtain ⟨i, hi⟩ : ∃ i, i = (p - s) * (M - p * e) / (K₀ + p * e) := ⟨_, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, j = (M * D + (p + q - 1) * (p * e)) / (K₀ + p * e) := ⟨_, rfl⟩
    have hi' : i * (K₀ + p * e) = (p - s) * (M - p * e) := by rw [hi, div_mul_cancel₀ _ Kp.ne']
    have hj' : j * (K₀ + p * e) = M * D + (p + q - 1) * (p * e) := by rw [hj, div_mul_cancel₀ _ Kp.ne']
    have i0 : 0 ≤ i := by rw [hi]; exact div_nonneg (mul_nonneg a0.le (sub_nonneg.2 hθ)) Kp.le
    have k0 : 0 < p + q - 1 := N.k0
    have j0 : 0 < j := by rw [hj]; exact div_pos (add_pos (mul_pos M0 D0) (mul_pos k0 (mul_pos p0 e0))) Kp
    have tn : i * X + j * (1 - s + r * s + z) ≤ E := by
      refine le_of_mul_le_mul_left (a := K₀ + p * e) ?_ Kp
      refine le_of_eq_of_le ?_ row
      linear_combination X * hi' + (1 - s + r * s + z) * hj'
    rcases le_or_gt ((M + s * D) * (s * D - (1 - s + r * s) * j)) (D * ((p - s) * (1 - s) + s * D + (1 - s + r * s) * i)) with Φ | Φ
    · refine S.caseOne i0 j0 ?_ ?_ bY DY hκ H.z0 A' tn ML' Φ
      · linarith [mul_nonneg i0 (mul_pos p0 e0).le, mul_pos a0 (mul_pos p0 e0)]
      · refine mul_right_cancel₀ Kp.ne' ?_
        linear_combination p * hj' + (p + q) * hi' + M * hK + p * e * hM
    · have hk : (1 - θ) * K₀ + θ * (p * P) = K₀ + p * e := by linear_combination (-θ) * KM - hθM
      refine CornerOneSecondCase.caseTwo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S Te e θ (K₀ + p * e) i j Y κ T t z F X E
        ⟨e0, R.es, θ1, hθM, hk.symm, ?_, ?_, bY, DY, hκ, hT.st, hT.tq, hT.tT, ?_, H.z0, H.F0, H.X0, H.E0, A', tn, ML', fun h => ?_⟩ Φ
      · linear_combination hi' - (p - s) * hθM
      · linear_combination hj' + (p + q - 1) * hθM + M * θ * hP
      · have := hT.TD
        change 1 - q + T ≤ D at this
        linarith
      · refine (NR (show 0 < s - e + q - 1 by have := S.hh; linarith)).trans_eq ?_
        rw [S.hh, S.hJ]; simp only [Num.J]; ring
  · -- the first value of `ρ`
    have e1 : Num.rho ⟨p, q, r, s, e, D⟩ = (p - s) / s := by
      rw [hρ, max_eq_left]
      rw [div_le_div_iff₀ Q0 s0, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) a0.le
    have e2 := div_mul_cancel₀ (p - s) s0.ne'
    rw [← e1] at e2
    generalize Num.rho ⟨p, q, r, s, e, D⟩ = ρ at e2 ten'
    have hj := mul_div_cancel₀ M p0.ne'
    have j0 := div_pos M0 p0
    generalize M / p = j at hj j0
    have tn : 0 * X + j * (1 - s + r * s + z) ≤ E := by
      refine le_of_mul_le_mul_left (a := p) ?_ p0
      have h := mul_nonneg s0.le ten'
      refine sub_nonneg.1 (h.trans_eq ?_)
      rw [← hM] at hj
      linear_combination (-s * X + E + (1 - s + r * s + z)) * e2 + (1 - s + r * s + z) * hj
    refine S.caseOne le_rfl j0 (by rw [zero_mul]; exact (mul_pos a0 M0).le) (by rw [mul_zero, add_zero]; exact hj) bY DY hκ H.z0 A' tn ML' ?_
    refine sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := p) (Te.l1.trans_eq ?_) p0)
    linear_combination (-((M + s * D) * (1 - s + r * s))) * hj

end MinimalityExtra.TricappedInnerShapeInequalities
