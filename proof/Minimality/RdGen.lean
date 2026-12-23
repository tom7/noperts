module

public import Minimality.EdgeRd

@[expose] public section

/-!
# Theorem R from a slot certificate, with points hidden at first order (§22.8, §22.10)

A.10's Theorem R (`isRupert_rd_std`, `isRupert_rd`, `isRupert_of_rdRim`) takes (H2) and (H4) and
builds the certificate of the limit system itself (`rd_limit_cert`).  Here:
* the certificate is an input (`isRupert_rdG_std`, `isRupert_rdG`, `RdRimG`), so that Lemma
  22.10's certificate (`rd_limit_cert0`: `σ_g = σ_mf`, (H4) failing) applies too;
* a point may be hidden only at first order along the tilt (`RdSlideHidden`): at a vertex view
  the other middle of the quadrilateral `F_j` lies over the chord at `u₀` and is hidden by the
  tilt along `F_k`'s circle.

* `RdSlideHidden`, `RdSlideHidden.eventually`, `RdSlideHidden.frame`.
* `rd_limit_cert0` (Lemma 22.10).
* `isRupert_rdG_std`, `isRupert_rdG`, `RdRimG`, `RdRim.toG`, `isRupert_of_rdRimG`.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter
private theorem SlideTest.smul_T {ρ : ℝ} {X Y T U : ℝ³} (h : SlideTest ρ X Y T U) {r : ℝ} (hr : 0 < r) :
    SlideTest ρ X Y (r • T) U := by
  have hs : det3 X Y (r • T) = r * det3 X Y T := by
    simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring
  rcases h with h | ⟨h0, h1⟩
  · left; rw [hs]; nlinarith only [h, hr]
  · exact Or.inr ⟨by rw [hs, h0, mul_zero], h1⟩

private theorem RdSlideHidden.smul_T {V : Finset ℝ³} {T U x : ℝ³} (h : RdSlideHidden V T U x) {r : ℝ}
    (hr : 0 < r) : RdSlideHidden V (r • T) U x := by
  obtain ⟨ρ, hρ, a, ha, b, hb, c, hc, h0, h1, h2, h3⟩ := h
  exact ⟨ρ, hρ, a, ha, b, hb, c, hc, h0.smul_T hr, h1.smul_T hr, h2.smul_T hr, h3.smul_T hr⟩

/-- Points hidden at first order stay so in frame coordinates (either orientation). -/
private theorem RdSlideHidden.frame {V : Finset ℝ³} {v S T N U x : ℝ³} (hF : IsFrame S T N)
    (h : RdSlideHidden V T U x) :
    RdSlideHidden (V.image fun y => (orthoFrameMat S T N).toEuclideanLin (y - v)) (pt 0 1 0)
      (pt ⟪U, S⟫ ⟪U, T⟫ ⟪U, N⟫) ((orthoFrameMat S T N).toEuclideanLin (x - v)) := by
  classical
  obtain ⟨ρ, hρ, a, ha, b, hb, c, hc, h0, h1, h2, h3⟩ := h
  have hsq := hF.det3_sq
  obtain ⟨-, hTT, -, hST, -, hTN⟩ := hF
  set ε := det3 S T N with hε
  have hT : pt 0 1 0 = pt ⟪T, S⟫ ⟪T, T⟫ ⟪T, N⟫ := by
    rw [real_inner_comm, hST, hTT, hTN]
  have key : ∀ W p q r : ℝ³, det3 ((orthoFrameMat S T N).toEuclideanLin (p - v) -
      (orthoFrameMat S T N).toEuclideanLin (r - v)) ((orthoFrameMat S T N).toEuclideanLin (q - v) -
      (orthoFrameMat S T N).toEuclideanLin (r - v)) (pt ⟪W, S⟫ ⟪W, T⟫ ⟪W, N⟫) =
        ε * det3 (p - r) (q - r) W := by
    intro W p q r
    rw [← map_sub, ← map_sub, show p - v - (r - v) = p - r by abel,
      show q - v - (r - v) = q - r by abel, orthoFrameMat_apply, orthoFrameMat_apply,
      det3_frameCoords]
  have tr : ∀ p q r : ℝ³, SlideTest ρ (p - r) (q - r) T U →
      SlideTest (ρ * ε) ((orthoFrameMat S T N).toEuclideanLin (p - v) -
        (orthoFrameMat S T N).toEuclideanLin (r - v))
        ((orthoFrameMat S T N).toEuclideanLin (q - v) -
        (orthoFrameMat S T N).toEuclideanLin (r - v)) (pt 0 1 0) (pt ⟪U, S⟫ ⟪U, T⟫ ⟪U, N⟫) := by
    intro p q r hs
    rw [hT]
    unfold SlideTest
    rw [key, key]
    rcases hs with hs | ⟨hs0, hs1⟩
    · left
      have : ρ * ε * (ε * det3 (p - r) (q - r) T) = (ε * ε) * (ρ * det3 (p - r) (q - r) T) := by
        ring
      rw [this, hsq, one_mul]; exact hs
    · right
      refine ⟨by rw [hs0, mul_zero], ?_⟩
      have : ρ * ε * (ε * det3 (p - r) (q - r) U) = (ε * ε) * (ρ * det3 (p - r) (q - r) U) := by
        ring
      rw [this, hsq, one_mul]; exact hs1
  have hε0 : ε ≠ 0 := by intro h0; rw [h0, mul_zero] at hsq; exact zero_ne_one hsq
  exact ⟨ρ * ε, mul_ne_zero hρ hε0, _, mem_image_of_mem _ ha, _, mem_image_of_mem _ hb, _,
    mem_image_of_mem _ hc, tr b c a h0, tr b x a h1, tr c x b h2, tr a x c h3⟩

/-- **Lemma 22.10's certificate of the limit system** (`σ_g = σ_mf`, so (H4) fails and
`D(f) > 0`): as `rd_limit_cert`, with `K = 0` in place of (H2) and `D(f) > 0` in place of (H4);
`D(v)` may have either sign (the weight `M` is taken large). -/
theorem rd_limit_cert0 {sm tm sf tf s1 t1 s2 t2 ρ s0 : ℝ}
    (hsm : 0 < sm) (hmf : sm < sf) (h12 : s1 < s2)
    (htm : 0 < tm) (ht1 : 0 < t1) (htf : tf < 0) (ht2 : t2 < 0)
    (hK0 : (tf - tm) * (s2 - s1) = (t2 - t1) * (sf - sm))
    (hDf : (t2 - t1) * (sf - s1) < (s2 - s1) * (tf - t1))
    (hρ : ρ * (t2 - t1) = s2 - s1) (hs0 : s0 = s1 - ρ * t1) :
    ∃ θ M : ℝ, 0 < θ ∧ 0 < M ∧
      0 < sm * (-s0 - θ) + M * θ * (sm - ρ * tm) ∧
      0 < sm * ((sm - s0 - ρ * tm) - θ) + M * (tm + θ) * (sm - ρ * tm) ∧
      0 < (sf - sm) * ((sm - s0 - ρ * tm) - θ) +
        M * (tm + θ) * ((sf - sm) - ρ * (tf - tm)) ∧
      0 < (sf - sm) * ((sf - s0 - ρ * tf) - θ) +
        M * (tf + θ) * ((sf - sm) - ρ * (tf - tm)) ∧
      0 < (s2 - s1) * θ ∧
      0 < -ρ * M * (0 + θ) ∧ 0 < -ρ * M * (t1 + θ) ∧
      0 < ρ * M * (tf + θ) ∧ 0 < ρ * M * (t2 + θ) := by
  have ht12 : 0 < t1 - t2 := by linarith only [ht1, ht2]
  have hρneg : ρ < 0 := by
    by_contra hc; push Not at hc
    linarith only [mul_nonpos_of_nonneg_of_nonpos hc (by linarith : t2 - t1 ≤ 0), h12, ht1, ht2, hρ]
  -- `K = 0`: `(s_f − s_m) − ρ (t_f − t_m) = 0`
  have hK : (sf - sm) - ρ * (tf - tm) = 0 := by
    have : ((sf - sm) - ρ * (tf - tm)) * (t1 - t2) = 0 := by
      linear_combination (tf - tm) * hρ + hK0
    exact (mul_eq_zero.mp this).resolve_right ht12.ne'
  set DF := sf - s0 - ρ * tf with hDF
  have hDF' : 0 < DF := by
    have : DF * (t1 - t2) = (sf - s1) * (t1 - t2) + (s2 - s1) * (tf - t1) := by
      rw [hDF, hs0]; linear_combination (tf - t1) * hρ
    by_contra hc; push Not at hc
    linarith only [mul_nonpos_of_nonpos_of_nonneg hc ht12.le, hDf, this]
  have hDM : sm - s0 - ρ * tm = DF := by rw [hDF]; linear_combination -hK
  have hsmρ : 0 < sm - ρ * tm := by linarith only [mul_pos (neg_pos.mpr hρneg) htm, hsm]
  set θ := min (DF / 2) (min (-tf / 2) (-t2 / 2)) with hθdef
  have hθ : 0 < θ := lt_min (by linarith only [hDF']) (lt_min (by linarith only [htf]) (by linarith only [ht2]))
  have hθF : θ < DF := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hDF'])
  have hθf : θ < -tf := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith only [htf])
  have hθ2 : θ < -t2 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith only [ht2])
  set A := |sm * (s0 + θ)| + 1 with hA
  have hA0 : 0 < A := by positivity
  have hθs : 0 < θ * (sm - ρ * tm) := mul_pos hθ hsmρ
  set M := A / (θ * (sm - ρ * tm)) with hMdef
  have hM : 0 < M := div_pos hA0 hθs
  have hMθ : M * θ * (sm - ρ * tm) = A := by
    rw [hMdef, mul_assoc]; exact div_mul_cancel₀ _ hθs.ne'
  refine ⟨θ, M, hθ, hM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := le_abs_self (sm * (s0 + θ))
    linarith only [hMθ, this]
  · rw [hDM]
    exact add_pos (mul_pos hsm (by linarith only [hθF])) (mul_pos (mul_pos hM (by linarith only [htm, hθ])) hsmρ)
  · rw [hDM, hK, mul_zero, add_zero]; exact mul_pos (by linarith only [hmf]) (by linarith only [hθF])
  · rw [hK, mul_zero, add_zero]; exact mul_pos (by linarith only [hmf]) (by linarith only [hθF])
  · exact mul_pos (by linarith only [h12]) hθ
  · have := mul_pos (mul_pos (neg_pos.mpr hρneg) hM) hθ; linarith only [this]
  · exact mul_pos (mul_pos (neg_pos.mpr hρneg) hM) (by linarith only [ht1, hθ])
  · exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hρneg hM) (by linarith only [hθf])
  · exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hρneg hM) (by linarith only [hθ2])

/-- **Theorem R from a certificate, frame-free** (as `isRupert_rd`, with the certificate `W1`–`W9`
and points hidden at first order along the tilt toward `g_v` allowed). -/
theorem isRupert_rdG (V M : Finset ℝ³) {v m f gf gv S T N : ℝ³}
    {sm tm sf tf s1 t1 s2 t2 h ρ θ M' : ℝ} (hF : IsFrame S T N)
    (hv : v ∈ V) (hm : m ∈ V) (hf : f ∈ V) (hgf : gf ∈ V) (hgv : gv ∈ V)
    (cm : ⟪m - v, S⟫ = sm ∧ ⟪m - v, T⟫ = tm ∧ ⟪m - v, N⟫ = 0)
    (cf : ⟪f - v, S⟫ = sf ∧ ⟪f - v, T⟫ = tf ∧ ⟪f - v, N⟫ = 0)
    (cgf : ⟪gf - v, S⟫ = s2 ∧ ⟪gf - v, T⟫ = t2 ∧ ⟪gf - v, N⟫ = -h)
    (cgv : ⟪gv - v, S⟫ = s1 ∧ ⟪gv - v, T⟫ = t1 ∧ ⟪gv - v, N⟫ = -h)
    (hh : 0 < h) (hsm : 0 < sm) (hmf : sm < sf) (h12 : s1 < s2)
    (htm : 0 < tm) (ht1 : 0 < t1) (htf : tf < 0) (ht2 : t2 < 0)
    (hρ : ρ * (t2 - t1) = s2 - s1)
    (W1 : 0 < sm * (-(s1 - ρ * t1) - θ) + M' * θ * (sm - ρ * tm))
    (W2 : 0 < sm * ((sm - (s1 - ρ * t1) - ρ * tm) - θ) + M' * (tm + θ) * (sm - ρ * tm))
    (W3 : 0 < (sf - sm) * ((sm - (s1 - ρ * t1) - ρ * tm) - θ) +
        M' * (tm + θ) * ((sf - sm) - ρ * (tf - tm)))
    (W4 : 0 < (sf - sm) * ((sf - (s1 - ρ * t1) - ρ * tf) - θ) +
        M' * (tf + θ) * ((sf - sm) - ρ * (tf - tm)))
    (W5 : 0 < (s2 - s1) * θ)
    (W6 : 0 < -ρ * M' * (0 + θ)) (W7 : 0 < -ρ * M' * (t1 + θ))
    (W8 : 0 < ρ * M' * (tf + θ)) (W9 : 0 < ρ * M' * (t2 + θ))
    (hM : ∀ x ∈ M, ∃ p q : ℝ, x = v + p • (gv - v) + q • T ∧ q ≠ 0 ∧
      ((0 < p ∧ p < 1) ∨ (p = 0 ∧ q < 0)))
    (hrest : ∀ x ∈ V, x ∉ M → x = v ∨ x = m ∨ x = f ∨ x = gf ∨ x = gv ∨ RdHidden V T x ∨
      RdSlideHidden V T (gv - v) x) :
    IsRupert V := by
  classical
  set Φ : ℝ³ → ℝ³ := fun x => (orthoFrameMat S T N).toEuclideanLin (x - v) with hΦ
  have hΦx : ∀ x, Φ x = pt ⟪x - v, S⟫ ⟪x - v, T⟫ ⟪x - v, N⟫ := fun x => orthoFrameMat_apply _ _ _ _
  have hF' := hF
  refine isRupert_of_frame_image V (v := v) hF ?_
  obtain ⟨hSS, hTT, hNN, hST, hSN, hTN⟩ := hF
  have mem : ∀ x ∈ V, Φ x ∈ V.image Φ := fun x hx => mem_image_of_mem _ hx
  have Φv : Φ v = pt 0 0 0 := by rw [hΦx]; simp
  have Φm : Φ m = pt sm tm 0 := by rw [hΦx, cm.1, cm.2.1, cm.2.2]
  have Φf : Φ f = pt sf tf 0 := by rw [hΦx, cf.1, cf.2.1, cf.2.2]
  have Φgf : Φ gf = pt s2 t2 (-h) := by rw [hΦx, cgf.1, cgf.2.1, cgf.2.2]
  have Φgv : Φ gv = pt s1 t1 (-h) := by rw [hΦx, cgv.1, cgv.2.1, cgv.2.2]
  refine isRupert_rdG_std (V.image Φ) (M.image Φ) (Φv ▸ mem v hv) (Φm ▸ mem m hm)
    (Φf ▸ mem f hf) (Φgf ▸ mem gf hgf) (Φgv ▸ mem gv hgv) hh hsm hmf h12 htm ht1 htf ht2 hρ
    W1 W2 W3 W4 W5 W6 W7 W8 W9 ?_ ?_
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨p, q, rfl, hq, hp⟩ := hM x hx
    refine ⟨p, q, ?_, hq, hp⟩
    rw [hΦx, show v + p • (gv - v) + q • T - v = p • (gv - v) + q • T by abel]
    have hTS : ⟪T, S⟫ = 0 := by rw [real_inner_comm]; exact hST
    simp only [inner_add_left, inner_smul_left, conj_trivial, cgv.1, cgv.2.1, cgv.2.2, hTS, hTT,
      hTN]
    congr 1 <;> ring
  · intro y hy hyM
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have hxM : x ∉ M := fun h => hyM (mem_image_of_mem _ h)
    rcases hrest x hx hxM with rfl | rfl | rfl | rfl | rfl | hid | hsl
    · exact Or.inl Φv
    · exact Or.inr (Or.inl Φm)
    · exact Or.inr (Or.inr (Or.inl Φf))
    · exact Or.inr (Or.inr (Or.inr (Or.inl Φgf)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Φgv))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (hid.frame ⟨hSS, hTT, hNN, hST, hSN, hTN⟩))))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))
      have := hsl.frame (v := v) hF'
      rwa [cgv.1, cgv.2.1, cgv.2.2] at this

/-- **The `R_d` conditions with a certificate** for the five-corner rim `v m f g_f g_v` at the
view along `e`: the frame and coordinates of `RdRim`, (H1), and slot weights `W1`–`W9` of the
limit system (from (H2) and (H4), `RdRim.toG`, or from Lemma 22.10). -/
def RdRimG (v m f gf gv e : ℝ³) : Prop :=
  ∃ (S N : ℝ³) (sm tm sf tf s1 t1 s2 t2 h ρ θ M' : ℝ), IsFrame S (‖e‖⁻¹ • e) N ∧
    (⟪m - v, S⟫ = sm ∧ ⟪m - v, ‖e‖⁻¹ • e⟫ = tm ∧ ⟪m - v, N⟫ = 0) ∧
    (⟪f - v, S⟫ = sf ∧ ⟪f - v, ‖e‖⁻¹ • e⟫ = tf ∧ ⟪f - v, N⟫ = 0) ∧
    (⟪gf - v, S⟫ = s2 ∧ ⟪gf - v, ‖e‖⁻¹ • e⟫ = t2 ∧ ⟪gf - v, N⟫ = -h) ∧
    (⟪gv - v, S⟫ = s1 ∧ ⟪gv - v, ‖e‖⁻¹ • e⟫ = t1 ∧ ⟪gv - v, N⟫ = -h) ∧
    0 < h ∧ 0 < sm ∧ sm < sf ∧ s1 < s2 ∧ 0 < tm ∧ 0 < t1 ∧ tf < 0 ∧ t2 < 0 ∧
    ρ * (t2 - t1) = s2 - s1 ∧ 0 < θ ∧ 0 < M' ∧
    0 < sm * (-(s1 - ρ * t1) - θ) + M' * θ * (sm - ρ * tm) ∧
    0 < sm * ((sm - (s1 - ρ * t1) - ρ * tm) - θ) + M' * (tm + θ) * (sm - ρ * tm) ∧
    0 < (sf - sm) * ((sm - (s1 - ρ * t1) - ρ * tm) - θ) +
        M' * (tm + θ) * ((sf - sm) - ρ * (tf - tm)) ∧
    0 < (sf - sm) * ((sf - (s1 - ρ * t1) - ρ * tf) - θ) +
        M' * (tf + θ) * ((sf - sm) - ρ * (tf - tm)) ∧
    0 < (s2 - s1) * θ ∧
    0 < -ρ * M' * (0 + θ) ∧ 0 < -ρ * M' * (t1 + θ) ∧
    0 < ρ * M' * (tf + θ) ∧ 0 < ρ * M' * (t2 + θ)

/-- (H2) and (H4) give a certificate (`rd_limit_cert`). -/
theorem RdRim.toG {v m f gf gv e : ℝ³} (h : RdRim v m f gf gv e) : RdRimG v m f gf gv e := by
  obtain ⟨S, N, sm, tm, sf, tf, s1, t1, s2, t2, h, hF, cm, cf, cgf, cgv, hh, hsm, hmf, h12, htm,
    ht1, htf, ht2, hH2, hDv, hDf⟩ := h
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ * (t2 - t1) = s2 - s1 :=
    ⟨(s2 - s1) / (t2 - t1), div_mul_cancel₀ _ (by linarith only [ht1, ht2])⟩
  obtain ⟨θ, M', hθ, hM', W1, W2, W3, W4, W5, W6, W7, W8, W9⟩ :=
    rd_limit_cert (s0 := s1 - ρ * t1) hsm hmf h12 htm ht1 htf ht2 hH2 hDv hDf hρ rfl
  exact ⟨S, N, sm, tm, sf, tf, s1, t1, s2, t2, h, ρ, θ, M', hF, cm, cf, cgf, cgv, hh, hsm, hmf,
    h12, htm, ht1, htf, ht2, hρ, hθ, hM', W1, W2, W3, W4, W5, W6, W7, W8, W9⟩

/-- **Theorem R along a view `e` from a certificate** (`RdRimG`), with `F_k`'s middles at
`v + p (g_v − v) + q e` and every other point strictly hidden at `e`, or hidden at first order
along the tilt toward `g_v` (`RdSlideHidden`). -/
theorem isRupert_of_rdRimG (V M : Finset ℝ³) {v m f gf gv e : ℝ³} (hR : RdRimG v m f gf gv e)
    (he : e ≠ 0) (hv : v ∈ V) (hm : m ∈ V) (hf : f ∈ V) (hgf : gf ∈ V) (hgv : gv ∈ V)
    (hM : ∀ x ∈ M, ∃ p q : ℝ, x = v + p • (gv - v) + q • e ∧ q ≠ 0 ∧
      ((0 < p ∧ p < 1) ∨ (p = 0 ∧ q < 0)))
    (hrest : ∀ x ∈ V, x ∉ M → x = v ∨ x = m ∨ x = f ∨ x = gf ∨ x = gv ∨ RdHidden V e x ∨
      RdSlideHidden V e (gv - v) x) :
    IsRupert V := by
  obtain ⟨S, N, sm, tm, sf, tf, s1, t1, s2, t2, h, ρ, θ, M', hF, cm, cf, cgf, cgv, hh, hsm, hmf,
    h12, htm, ht1, htf, ht2, hρ, hθ, hM', W1, W2, W3, W4, W5, W6, W7, W8, W9⟩ := hR
  have hn : 0 < ‖e‖ := norm_pos_iff.mpr he
  have heT : e = ‖e‖ • (‖e‖⁻¹ • e) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  refine isRupert_rdG V M hF hv hm hf hgf hgv cm cf cgf cgv hh hsm hmf h12 htm ht1 htf ht2 hρ
     W1 W2 W3 W4 W5 W6 W7 W8 W9 ?_ ?_
  · intro x hx
    obtain ⟨p, q, hx, hq, hp⟩ := hM x hx
    refine ⟨p, q * ‖e‖, ?_, mul_ne_zero hq hn.ne', ?_⟩
    · rw [hx, mul_smul, ← heT]
    · rcases hp with hp | ⟨hp, hq'⟩
      · exact Or.inl hp
      · exact Or.inr ⟨hp, mul_neg_of_neg_of_pos hq' hn⟩
  · intro x hx hxM
    rcases hrest x hx hxM with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.smul (inv_pos.mpr hn)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h.smul_T (inv_pos.mpr hn)))))))

set_option maxHeartbeats 1000000 in
/-- **Lemma 22.10's conditions** (the projection of `g` parallel to `[m, f]`: `m, f, g_f, g_v`
coplanar, so (H4) fails and `D(f) > 0`).  As `rdRim_of_H` with the coplanarity in place of
Lemma E; the certificate is `rd_limit_cert0`.  Statement of `rdRim_of_H` follows.  `m = v + s (f − v) + δ (v − w)`
(`0 < s < 1`, `δ > 0`: the middle of `F_j` above the chord, in the orientation `v − w` with
the kept apex `v` on top), `g_v` off `F_j`'s plane, the rim `v f g_f g_v` oriented, the far edge
`g ∥ F_j`, Lemma E strict (`v`, `w` on opposite sides of the plane `f g_f g_v`), (H1) along
`v − w`, and the foot of the double normal on the open chord `(v, f)`.  Then `RdRim`. -/
theorem rdRimG0_of_H {v m f gf gv w : ℝ³} {s δ : ℝ}
    (hm : m = v + s • (f - v) + δ • (v - w)) (hs0 : 0 < s) (hs1 : s < 1)
    (hoff : det3 (v - w) (f - v) (gv - v) ≠ 0)
    (horient : 0 < det3 (f - v) (gf - v) (v - w) * det3 (gv - gf) (v - gf) (v - w))
    (hpar : det3 (v - w) (f - v) (gf - gv) = 0)
    (hcopl : det3 (f - m) (gf - m) (gv - m) = 0)
    (hH1 : 0 < ⟪m - v, v - w⟫ ∧ 0 < ⟪gv - v, v - w⟫ ∧ ⟪f - v, v - w⟫ < 0 ∧
      ⟪gf - v, v - w⟫ < 0)
    (hfeet : ∃ lam mu : ℝ, 0 < lam ∧ lam < 1 ∧
      ⟪v + lam • (f - v) - (gv + mu • (gf - gv)), v - w⟫ = 0 ∧
      ⟪v + lam • (f - v) - (gv + mu • (gf - gv)), f - v⟫ = 0) :
    RdRimG v m f gf gv (v - w) := by
  obtain ⟨lam, mu, hl0, hl1, hD1, hD2⟩ := hfeet
  obtain ⟨u, rfl⟩ : ∃ u, w = v - u := ⟨v - w, by abel⟩
  simp only [sub_sub_cancel] at *
  have hu : u ≠ 0 := by rintro rfl; apply hoff; simp [det3_expand]
  have huu : 0 < ⟪u, u⟫ := real_inner_self_pos.mpr hu
  obtain ⟨S, N, hF, hfS, huS, r, hr, hNX, hgvN⟩ := exists_rdFrame hoff
  have hL : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set L := ‖u‖ with hL_def
  set T := L⁻¹ • u with hT_def
  have hTX : ∀ X, ⟪X, T⟫ = L⁻¹ * ⟪X, u⟫ := fun X => real_inner_smul_right _ _ _
  have huL : ⟪u, u⟫ = L * L := by rw [real_inner_self_eq_norm_sq]; ring
  have hLT : L • T = u := by rw [hT_def, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have hdetu : ∀ X Y, det3 X Y u = L * det3 X Y T := by
    intro X Y; conv_lhs => rw [← hLT]
    simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring
  set ε := det3 S T N with hε
  have hεε : ε * ε = 1 := hF.det3_sq
  have hmv : m - v = s • (f - v) + δ • u := by rw [hm]; abel
  have νf : ⟪f - v, N⟫ = 0 := by rw [hNX]; simp only [det3_expand]; ring
  have νu : ⟪u, N⟫ = 0 := by rw [hNX]; simp only [det3_expand]; ring
  have νm : ⟪m - v, N⟫ = 0 := by
    rw [hmv, inner_add_left, real_inner_smul_left, real_inner_smul_left, νf, νu]; ring
  have νg : ⟪gf - v, N⟫ = ⟪gv - v, N⟫ := by
    have : det3 u (f - v) (gf - v) - det3 u (f - v) (gv - v) = det3 u (f - v) (gf - gv) := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    rw [hNX, hNX, ← sub_eq_zero, ← mul_sub, this, hpar, mul_zero]
  have hTS : ⟪T, S⟫ = 0 := by rw [real_inner_comm]; exact hF.2.2.2.1
  have hTT : ⟪T, T⟫ = 1 := hF.2.1
  have hTN : ⟪T, N⟫ = 0 := hF.2.2.2.2.2
  have uS : ⟪u, S⟫ = 0 := huS
  have uT : ⟪u, T⟫ = L := by rw [hTX, huL]; field_simp
  have smv : ⟪m - v, S⟫ = s * ⟪f - v, S⟫ := by
    rw [hmv, inner_add_left, real_inner_smul_left, real_inner_smul_left, uS]; ring
  -- (H1)
  have hLi : 0 < L⁻¹ := inv_pos.mpr hL
  obtain ⟨h1m, h1gv, h1f, h1gf⟩ := hH1
  have htm : 0 < ⟪m - v, T⟫ := by rw [hTX]; exact mul_pos hLi h1m
  have ht1 : 0 < ⟪gv - v, T⟫ := by rw [hTX]; exact mul_pos hLi h1gv
  have htf : ⟪f - v, T⟫ < 0 := by rw [hTX]; exact mul_neg_of_pos_of_neg hLi h1f
  have ht2 : ⟪gf - v, T⟫ < 0 := by rw [hTX]; exact mul_neg_of_pos_of_neg hLi h1gf
  -- the orientation of the rim: `s₁ < s₂`
  have h12 : ⟪gv - v, S⟫ < ⟪gf - v, S⟫ := by
    rw [det3_cyc v gf gv u, hdetu, hdetu, hF.det3_T, hF.det3_T, νf, νg] at horient
    have e : L * (ε * (0 * ⟪gf - v, S⟫ - ⟪f - v, S⟫ * ⟪gv - v, N⟫)) *
        (L * (ε * (⟪gv - v, N⟫ * ⟪gv - v, S⟫ - ⟪gf - v, S⟫ * ⟪gv - v, N⟫))) =
        (L * L) * (ε * ε) * (⟪f - v, S⟫ * (⟪gv - v, N⟫ * ⟪gv - v, N⟫)) *
          (⟪gf - v, S⟫ - ⟪gv - v, S⟫) := by ring
    rw [e, hεε, mul_one] at horient
    have hpos : 0 < L * L * (⟪f - v, S⟫ * (⟪gv - v, N⟫ * ⟪gv - v, N⟫)) :=
      mul_pos (mul_pos hL hL) (mul_pos hfS (mul_pos_of_neg_of_neg hgvN hgvN))
    have := pos_of_mul_pos_right horient hpos.le
    linarith only [this]
  -- `K = 0` from the coplanarity of `m, f, g_f, g_v`
  have hK0 : (⟪f - v, T⟫ - ⟪m - v, T⟫) * (⟪gf - v, S⟫ - ⟪gv - v, S⟫) =
      (⟪gf - v, T⟫ - ⟪gv - v, T⟫) * (⟪f - v, S⟫ - ⟪m - v, S⟫) := by
    have co : ∀ (P : ℝ³) (Y : ℝ³), ⟪P - m, Y⟫ = ⟪P - v, Y⟫ - ⟪m - v, Y⟫ := by
      intro P Y; rw [← inner_sub_left]; congr 1; abel
    have hpt : ∀ a b c a' b' c' a'' b'' c'' : ℝ, det3 (pt a b c) (pt a' b' c') (pt a'' b'' c'') =
        (b * c' - c * b') * a'' + (c * a' - a * c') * b'' + (a * b' - b * a') * c'' := by
      intro a b c a' b' c' a'' b'' c''; simp only [det3_expand, pt_zero, pt_one, pt_two]
    have hC := hcopl
    rw [hF.det3_eq, ← hε, co f S, co f T, co f N, co gf S, co gf T, co gf N, co gv S, co gv T,
      co gv N, νf, νm, νg, hpt] at hC
    have hn0 : ⟪gv - v, N⟫ ≠ 0 := hgvN.ne
    have hε0 : ε ≠ 0 := by intro h0; rw [h0, mul_zero] at hεε; exact zero_ne_one hεε
    have : ε * (⟪gv - v, N⟫ * ((⟪f - v, T⟫ - ⟪m - v, T⟫) * (⟪gf - v, S⟫ - ⟪gv - v, S⟫) -
        (⟪gf - v, T⟫ - ⟪gv - v, T⟫) * (⟪f - v, S⟫ - ⟪m - v, S⟫))) = 0 := by
      linear_combination -hC
    have h2 := (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hε0)).resolve_left hn0
    linarith only [h2]
  -- the foot of the double normal
  have hDv : v + lam • (f - v) - (gv + mu • (gf - gv)) =
      lam • (f - v) - (gv - v) - mu • ((gf - v) - (gv - v)) := by module
  have hct : lam * ⟪f - v, T⟫ = ⟪gv - v, T⟫ + mu * (⟪gf - v, T⟫ - ⟪gv - v, T⟫) := by
    have := inner_foot hDv T
    rw [hTX, hD1, mul_zero] at this
    linarith only [this]
  have hcs : lam * ⟪f - v, S⟫ = ⟪gv - v, S⟫ + mu * (⟪gf - v, S⟫ - ⟪gv - v, S⟫) := by
    have hpar2 := hF.inner_eq (v + lam • (f - v) - (gv + mu • (gf - gv))) (f - v)
    rw [hD2, νf, mul_zero, add_zero, hTX, hD1, mul_zero, zero_mul, add_zero] at hpar2
    have h0 : ⟪v + lam • (f - v) - (gv + mu • (gf - gv)), S⟫ = 0 :=
      (mul_eq_zero.mp hpar2.symm).resolve_right hfS.ne'
    rw [inner_foot hDv S] at h0
    linarith only [h0]
  have hsmf : ⟪m - v, S⟫ < ⟪f - v, S⟫ := by
    rw [smv]; have := mul_lt_mul_of_pos_right hs1 hfS; linarith only [this]
  have hsm0 : 0 < ⟪m - v, S⟫ := by rw [smv]; exact mul_pos hs0 hfS
  -- `D(f) > 0`: the foot is on the open chord, and (H4) fails
  have hX : ⟪f - v, S⟫ * (⟪gf - v, T⟫ - ⟪gv - v, T⟫) - ⟪f - v, T⟫ * (⟪gf - v, S⟫ - ⟪gv - v, S⟫) < 0 := by
    have e : ⟪f - v, S⟫ * (⟪gf - v, T⟫ - ⟪gv - v, T⟫) - ⟪f - v, T⟫ * (⟪gf - v, S⟫ - ⟪gv - v, S⟫) =
        ⟪m - v, S⟫ * (⟪gf - v, T⟫ - ⟪gv - v, T⟫) - ⟪m - v, T⟫ * (⟪gf - v, S⟫ - ⟪gv - v, S⟫) := by
      linear_combination -hK0
    rw [e]
    linarith only [mul_pos hsm0 (by linarith : (0:ℝ) < ⟪gv - v, T⟫ - ⟪gf - v, T⟫), mul_pos htm (by linarith : (0:ℝ) < ⟪gf - v, S⟫ - ⟪gv - v, S⟫), h12, ht1, ht2]

  have hDf : (⟪gf - v, T⟫ - ⟪gv - v, T⟫) * (⟪f - v, S⟫ - ⟪gv - v, S⟫) <
      (⟪gf - v, S⟫ - ⟪gv - v, S⟫) * (⟪f - v, T⟫ - ⟪gv - v, T⟫) := by
    have : (⟪gf - v, T⟫ - ⟪gv - v, T⟫) * (⟪f - v, S⟫ - ⟪gv - v, S⟫) -
        (⟪gf - v, S⟫ - ⟪gv - v, S⟫) * (⟪f - v, T⟫ - ⟪gv - v, T⟫) =
        (1 - lam) * (⟪f - v, S⟫ * (⟪gf - v, T⟫ - ⟪gv - v, T⟫) -
          ⟪f - v, T⟫ * (⟪gf - v, S⟫ - ⟪gv - v, S⟫)) := by
      linear_combination (⟪gf - v, T⟫ - ⟪gv - v, T⟫) * hcs - (⟪gf - v, S⟫ - ⟪gv - v, S⟫) * hct
    linarith only [mul_neg_of_pos_of_neg (sub_pos.mpr hl1) hX, this]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ * (⟪gf - v, T⟫ - ⟪gv - v, T⟫) = ⟪gf - v, S⟫ - ⟪gv - v, S⟫ :=
    ⟨(⟪gf - v, S⟫ - ⟪gv - v, S⟫) / (⟪gf - v, T⟫ - ⟪gv - v, T⟫), div_mul_cancel₀ _ (by linarith only [ht1, ht2])⟩
  obtain ⟨θ, M', hθ, hM', W1, W2, W3, W4, W5, W6, W7, W8, W9⟩ :=
    rd_limit_cert0 (s0 := ⟪gv - v, S⟫ - ρ * ⟪gv - v, T⟫) hsm0 hsmf h12 htm ht1 htf ht2 hK0 hDf
      hρ rfl
  unfold RdRimG
  exact ⟨S, N, ⟪m - v, S⟫, ⟪m - v, T⟫, ⟪f - v, S⟫, ⟪f - v, T⟫, ⟪gv - v, S⟫, ⟪gv - v, T⟫,
    ⟪gf - v, S⟫, ⟪gf - v, T⟫, -⟪gv - v, N⟫, ρ, θ, M', hF, ⟨rfl, rfl, νm⟩, ⟨rfl, rfl, νf⟩,
    ⟨rfl, rfl, by rw [νg, neg_neg]⟩, ⟨rfl, rfl, by rw [neg_neg]⟩, neg_pos.mpr hgvN,
    hsm0, hsmf, h12, htm, ht1, htf, ht2, hρ, hθ, hM', W1, W2, W3, W4, W5, W6, W7, W8, W9⟩

end Minimality

end
