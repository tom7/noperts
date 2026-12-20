module

public import Minimality.OffBandT2C1

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Minimality.OffBandT2PaLift

open Minimality Minimality.OffBandT2Cert Minimality.OffBandT2Res4 Minimality.OffBandT2G0
  Minimality.OffBandT2C1 Minimality.OffBandT2Rows Minimality.OffBandT2Assemble Minimality.T24.ResidueRows

/-! ## (1) identity (B), per component -/

theorem identB (Z1 Z2 d e f rho0 rho1 : ℝ) (k : Fin 6) :
    Z2 * rho1 * cfG ![-d, 1 - e, -f] ![0, Z1, Z2] k +
      ((e - 1) * Z2 - f * Z1) * cfG ![0, Z1, Z2] ![rho0, rho1, 0] k =
    -f * rho1 * cfG ![0, Z1, Z2] ![0, Z1, Z2] k +
      (((e - 1) * Z2 - f * Z1) * rho0 - d * Z2 * rho1) * cfG ![1, 0, 0] ![0, Z1, Z2] k := by
  fin_cases k <;> simp [cfG] <;> ring

theorem cfG_Z (Z1 Z2 : ℝ) :
    cfG ![0, Z1, Z2] ![0, Z1, Z2] = ![0, Z1 * Z1, Z2 * Z2, 0, 0, Z1 * Z2 + Z2 * Z1] := by
  funext k; fin_cases k <;> simp [cfG]

theorem cfG_e0Z (Z1 Z2 : ℝ) : cfG ![1, 0, 0] ![0, Z1, Z2] = ![0, 0, 0, Z1, Z2, 0] := by
  funext k; fin_cases k <;> simp [cfG]

/-! ## (2) the target is ObDualOK -/

theorem obDual_target (Z1 Z2 f rho1 D : ℝ) (hf : 0 < f) (hρ : 0 < rho1) (h1 : 0 ≤ Z1) (h2 : 0 ≤ Z2)
    (hZ : Z1 ≠ 0 ∨ Z2 ≠ 0) (hD : 0 ≤ D) :
    ObDualOK ![0, -f * rho1 * (Z1 * Z1), -f * rho1 * (Z2 * Z2), D * Z1, D * Z2,
      -f * rho1 * (Z1 * Z2 + Z2 * Z1)] := by
  have hfr : 0 < f * rho1 := mul_pos hf hρ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
    nlinarith [mul_self_nonneg Z1]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
    nlinarith [mul_self_nonneg Z2]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
    right
    rcases hZ with h | h
    · left
      have : 0 < Z1 * Z1 := mul_self_pos.2 h
      nlinarith
    · right
      have : 0 < Z2 * Z2 := mul_self_pos.2 h
      nlinarith
  · left; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
    positivity
  · left; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
    positivity
  · right; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
    nlinarith

/-! ## (3) the lift, generic label -/

theorem lift_core (x : Sh) (hpa : x.p = x.a) (hqb : 0 ≤ x.q - x.b) (hrc : 0 ≤ x.r - x.c)
    (hZ : x.q ≠ x.b ∨ x.r ≠ x.c) (hf : 0 < x.f) (lab : Fin 9) (rho0 rho1 : ℝ) (hl7 : lab ≠ 7)
    (hlabS : t2S9 x lab = ![x.p - x.a, x.q - x.b, x.r - x.c])
    (hlabR : t2R9 x lab = ![rho0, rho1, 0]) (hρ : 0 < rho1)
    (lam0 : Fin 9 → ℝ) (h0 : ∀ i, 0 ≤ lam0 i) (κ : ℝ) (hκ : 0 < κ) (hLab : 0 < lam0 lab)
    (hm : mOf (t2S9 x) (t2R9 x) lam0 =
      fun k => κ * cfG ![1, 0, 0] ![x.p - x.a, x.q - x.b, x.r - x.c] k) :
    ∃ Γ : ℝ, ∃ lam : Fin 9 → ℝ, 0 ≤ Γ ∧ (∀ i, 0 ≤ lam i) ∧
      (∀ i, i ≠ 7 → i ≠ lab → lam i = Γ * lam0 i) ∧ ObDualOK (mOf (t2S9 x) (t2R9 x) lam) := by
  have hz0 : x.p - x.a = 0 := by rw [hpa]; ring
  rw [hz0] at hlabS hm
  set Z1 := x.q - x.b with hZ1
  set Z2 := x.r - x.c with hZ2
  set β := (x.e - 1) * Z2 - x.f * Z1 with hβ
  set δ := β * rho0 - x.d * Z2 * rho1 with hδ
  set Γ : ℝ := max 0 (max (-β / lam0 lab) (-δ / κ)) with hΓ
  have hΓ0 : 0 ≤ Γ := le_max_left _ _
  have hΓ1 : -β ≤ Γ * lam0 lab := by
    have : -β / lam0 lab ≤ Γ := le_trans (le_max_left _ _) (le_max_right _ _)
    rwa [div_le_iff₀ hLab] at this
  have hΓ2 : -δ ≤ Γ * κ := by
    have : -δ / κ ≤ Γ := le_trans (le_max_right _ _) (le_max_right _ _)
    rwa [div_le_iff₀ hκ] at this
  obtain ⟨lam, hlam⟩ : ∃ lam : Fin 9 → ℝ, lam = fun i =>
    Γ * lam0 i + (if i = 7 then Z2 * rho1 else 0) + (if i = lab then β else 0) := ⟨_, rfl⟩
  have hZ1' : 0 ≤ Z1 := hqb
  have hZ2' : 0 ≤ Z2 := hrc
  refine ⟨Γ, lam, hΓ0, ?_, ?_, ?_⟩
  · intro i
    simp only [hlam]
    by_cases h7 : i = 7
    · subst h7
      have : (7 : Fin 9) ≠ lab := fun h => hl7 h.symm
      rw [ite_eq_left rfl, ite_eq_right this, add_zero]
      have := mul_nonneg hZ2' hρ.le
      have := mul_nonneg hΓ0 (h0 7)
      linarith
    · by_cases hi : i = lab
      · subst hi; simp only [h7, if_false, if_true, zero_add]; linarith
      · simp only [h7, hi, if_false, add_zero]; exact mul_nonneg hΓ0 (h0 i)
  · intro i h7 hi; simp only [hlam, h7, hi, if_false, add_zero]
  · have hlin : ∀ k, mOf (t2S9 x) (t2R9 x) lam k =
        Γ * mOf (t2S9 x) (t2R9 x) lam0 k + Z2 * rho1 * cfG (t2S9 x 7) (t2R9 x 7) k +
          β * cfG (t2S9 x lab) (t2R9 x lab) k := by
      intro k
      simp only [mOf, hlam, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_assoc, ← Finset.mul_sum]
    have hS7 : t2S9 x 7 = ![-x.d, 1 - x.e, -x.f] := by simp [t2S9]
    have hR7 : t2R9 x 7 = ![0, Z1, Z2] := by
      simp only [t2R9, hZ1, hZ2]; simp [hz0]
    have hv : ∀ k, mOf (t2S9 x) (t2R9 x) lam k =
        -x.f * rho1 * cfG ![0, Z1, Z2] ![0, Z1, Z2] k +
          (Γ * κ + δ) * cfG ![1, 0, 0] ![0, Z1, Z2] k := by
      intro k
      rw [hlin, hS7, hR7, hlabS, hlabR, hm]
      have := identB Z1 Z2 x.d x.e x.f rho0 rho1 k
      simp only []
      linear_combination this
    have hD : 0 ≤ Γ * κ + δ := by linarith
    have key := obDual_target Z1 Z2 x.f rho1 (Γ * κ + δ) hf hρ hZ1' hZ2'
      (by
        rcases hZ with h | h
        · left; intro h'; exact h (by linarith)
        · right; intro h'; exact h (by linarith)) hD
    have hfun : mOf (t2S9 x) (t2R9 x) lam = ![0, -x.f * rho1 * (Z1 * Z1), -x.f * rho1 * (Z2 * Z2),
        (Γ * κ + δ) * Z1, (Γ * κ + δ) * Z2, -x.f * rho1 * (Z1 * Z2 + Z2 * Z1)] := by
      funext k
      rw [hv, cfG_Z, cfG_e0Z]
      fin_cases k <;> simp
    rw [hfun]
    exact key

/-! ## (4) the lift at `p = a`, label chosen by `gam` -/

theorem certOK9_pa_lift (x : Sh) (hpa : x.p = x.a) (hqb : 0 ≤ x.q - x.b) (hrc : 0 ≤ x.r - x.c)
    (hZ : x.q ≠ x.b ∨ x.r ≠ x.c) (hf : 0 < x.f) (hb : 0 < x.b)
    (hbep : gam x ≤ 0 → 0 < bepG x)
    (lam0 : Fin 9 → ℝ) (h0 : ∀ i, 0 ≤ lam0 i)
    (h6 : gam x ≤ 0 → lam0 6 = 0) (h5 : 0 < gam x → lam0 5 = 0)
    (κ : ℝ) (hκ : 0 < κ)
    (hLab : (gam x ≤ 0 → 0 < lam0 5) ∧ (0 < gam x → 0 < lam0 6))
    (hm : mOf (t2S9 x) (t2R9 x) lam0 =
      fun k => κ * cfG ![1, 0, 0] ![x.p - x.a, x.q - x.b, x.r - x.c] k) :
    ∃ lam, CertOK9 x lam := by
  by_cases hg : gam x ≤ 0
  · have hS : t2S9 x 5 = ![x.p - x.a, x.q - x.b, x.r - x.c] := by simp [t2S9]
    have hR : t2R9 x 5 = ![x.d * x.r - x.f * x.p, bepG x, 0] := by
      funext k; fin_cases k <;> simp [t2R9, bepG] <;> ring
    obtain ⟨Γ, lam, -, hl, hrest, hob⟩ := lift_core x hpa hqb hrc hZ hf 5 _ _ (by decide) hS hR
      (hbep hg) lam0 h0 κ hκ (hLab.1 hg) hm
    refine ⟨lam, hl, fun _ => ?_, fun h => absurd hg (not_le.2 h), hob⟩
    rw [hrest 6 (by decide) (by decide), h6 hg, mul_zero]
  · have hg' : 0 < gam x := not_le.1 hg
    have hS : t2S9 x 6 = ![x.p - x.a, x.q - x.b, x.r - x.c] := by simp [t2S9]
    have hR : t2R9 x 6 = ![x.a + x.c - 1, x.b, 0] := by simp [t2R9]
    obtain ⟨Γ, lam, -, hl, hrest, hob⟩ := lift_core x hpa hqb hrc hZ hf 6 _ _ (by decide) hS hR
      hb lam0 h0 κ hκ (hLab.2 hg') hm
    refine ⟨lam, hl, fun h => absurd h hg, fun _ => ?_, hob⟩
    rw [hrest 5 (by decide) (by decide), h5 hg', mul_zero]

/-! ## (5) cell C1 at `p = a` -/

theorem certOK9_C1_pa (x : Sh) (hx : T2F x) (hc : 0 < x.c) (hf : 0 < x.f) (hpa : x.p = x.a)
    (hhd5 : 0 < hd5 x) (hB4 : 0 < B4 x) (hT1 : 0 < T1 x) (hF1 : 0 < F1c x) (hL : 0 < Lc1 x)
    (htie : tie x = 0) : ∃ lam, CertOK9 x lam := by
  have hb := hx.hb
  have hK : 0 < hd5 x * Lc1 x := mul_pos hhd5 hL
  have hZ : x.q ≠ x.b ∨ x.r ≠ x.c := by
    by_contra hcon
    push Not at hcon
    have : T1 x = 0 := by simp [T1, hpa, hcon.1, hcon.2]
    linarith
  have hnn : ∀ i, 0 ≤ lamC1 x i := by
    intro i
    by_cases hg : gam x ≤ 0
    · have hbe := bep_pos x hx hg
      simp only [lamC1, hg, ↓reduceIte]
      fin_cases i <;> simp [lamC1N] <;> positivity
    · simp only [lamC1, hg, ↓reduceIte]
      fin_cases i <;> simp [lamC1P] <;> positivity
  refine certOK9_pa_lift x hpa (by linarith [hx.hbq]) (by linarith [hx.hcr]) hZ hf hb
    (bep_pos x hx) (lamC1 x) hnn (fun hg => by simp [lamC1, hg, lamC1N])
    (fun hg => by simp [lamC1, not_le.2 hg, lamC1P]) (hd5 x * Lc1 x) hK ⟨?_, ?_⟩ ?_
  · intro hg
    have hbe := bep_pos x hx hg
    simp only [lamC1, hg, ↓reduceIte, lamC1N]
    simp only [Matrix.cons_val, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    positivity
  · intro hg
    simp only [lamC1, not_le.2 hg, ↓reduceIte, lamC1P]
    simp only [Matrix.cons_val, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    positivity
  · exact mOf_C1 x htie

/-- **Frame form** of `certOK9_C1_pa`: as `certOK9_C1_Y` with `Y 3 0 = Y 4 0`. -/
theorem certOK9_C1_pa_Y {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : 1 < s)
    (hq1 : 1 < Y 3 1) (hA4 : 1 < Y 4 0 + Y 4 2)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hσ : OffBandT2Wire.sigB Y s t = 0) (hτ : 0 ≤ OffBandT2Wire.tauB Y s t)
    (hpa : Y 3 0 = Y 4 0) (hL : 0 < Lc1 (shY Y)) : ∃ lam, CertOK9 (shY Y) lam := by
  have hx := t2f_of_facts H hs1 hq1 hA4 hg
  obtain ⟨hhd5, hB4, hT1, htie⟩ := c1_facts H
  have hF1 : 0 < F1c (shY Y) := (f12_Y H hs1 hσ hτ hA4).2.1
  exact certOK9_C1_pa _ hx H.p42 H.p52 hpa hhd5 hB4 hT1 hF1 hL (by rw [htie, hσ, neg_zero])

/-- Non-vacuity: an exact in-locus sample point (p = a, from the s630 sampler) satisfies the
numeric hypotheses of `certOK9_C1_pa` (with `Lc1 > 0`, `tie = 0`). -/
example : ∃ x : Sh, x.p = x.a ∧ T2F x ∧ 0 < x.c ∧ 0 < x.f ∧ 0 < hd5 x ∧ 0 < B4 x ∧ 0 < T1 x ∧
    0 < F1c x ∧ 0 < Lc1 x ∧ tie x = 0 := by
  refine ⟨⟨1057201/1000000, 82621174820241317/40243500000000000, 747426382597206257020016809/97782713649670500000000000, 1057201/1000000, 859/50000, 875539/1000000, 758539/1000000, 829571/500000, 15023627350157391/7289329729000000⟩, rfl, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨by norm_num, by norm_num, by norm_num [hd5], by norm_num [B4],
      by norm_num [T1], by norm_num [F1c], ?_, by norm_num [tie]⟩
    simp only [Lc1]
    split_ifs with h
    · norm_num [lsel5, F1c, gam, bepG, Xs]
    · norm_num [Xs]

end Minimality.OffBandT2PaLift
