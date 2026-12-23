module

public import Minimality.LevelCorner

/-!
# LevelCorner2

Level Corner Slide Lemma with several level points (LCSL2): every point other than J is short of J or level with it, off the floor wall and no steeper than W (slope condition). Window exists_window2 for a finite family (e large, eventually atTop per level point). Normal form level_core2_param / level_core2 / level_core2_rupert, Euclidean form level_corner_euclid2. Spec: nopert229 notes RISK-OFFOB1-1201.md section K0: c1 = 1 BY GENERAL LEMMAS (2026-12-03).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Minimality.Split.LevelCorner
open Minimality.Split
open Minimality.Split.Corner (U U_ne row_A)
open Minimality (pt pt_zero pt_one pt_two cross IsFrame orthoFrameMat orthoFrameMat_apply
  isRupert_of_frame_image)

/-- `a e + b` is eventually positive as `e → ∞` when `a ≥ 0` and `b > 0` in case `a = 0`. -/
private theorem lc2_ev_affine (a b : ℝ) (ha : 0 ≤ a) (hb : a = 0 → 0 < b) :
    ∀ᶠ e in atTop, 0 < e * a + b := by
  rcases ha.eq_or_lt with h | h
  · refine Eventually.of_forall fun e => ?_
    rw [← h]; simpa using hb h.symm
  · filter_upwards [eventually_gt_atTop (-b / a)] with e he
    have := (div_lt_iff₀ h).1 he
    linarith

/-- The window for the turn `e` and the tilt `A`, for a finite family of level points
`(h i, ·, y i)` all no steeper than the wall point `W = (hW, 0, yW)` (`y i hW ≤ yW h i`):
take `hW / yW < m < hW / (yW - H)`, `A = -(e yW + m hW) / hW`, `e` large. -/
theorem exists_window2 {ι : Type*} [Finite ι] (h y : ι → ℝ) (lev : ι → Prop) (hW yW H : ℝ)
    (hhW : 0 < hW) (hH : 0 < H) (hyW : H < yW)
    (hlev : ∀ i, lev i → 0 < h i ∧ 0 < y i ∧ y i * hW ≤ yW * h i) :
    ∃ e A : ℝ, 0 < e ∧ (∀ i, lev i → 0 < -(h i ^ 2) - y i * (A * h i + e * y i)) ∧
      0 < hW ^ 2 - (H - yW) * (A * hW + e * yW) := by
  have hd : 0 < yW - H := sub_pos.2 hyW
  have hyW0 : 0 < yW := by linarith
  obtain ⟨m, hm1, hm2⟩ := exists_between (div_lt_div_of_pos_left hhW hd (by linarith : yW - H < yW))
  have hm1' : hW < m * yW := (div_lt_iff₀ hyW0).1 hm1
  have hm2' : m * (yW - H) < hW := (lt_div_iff₀ hd).1 hm2
  have hev : ∀ i, ∀ᶠ e in atTop, lev i →
      0 < e * (y i * (yW * h i - y i * hW)) + hW * h i * (m * y i - h i) := by
    intro i
    by_cases hi : lev i
    · obtain ⟨h0, y0, sl⟩ := hlev i hi
      refine (lc2_ev_affine _ _ (mul_nonneg y0.le (by linarith)) ?_).mono fun e he _ => he
      intro ha
      have hD : yW * h i - y i * hW = 0 := (mul_eq_zero.1 ha).resolve_left y0.ne'
      have hlt : h i < m * y i := by nlinarith only [mul_lt_mul_of_pos_left hm1' y0, hD, hm1', y0, hH, hyW]
      exact mul_pos (mul_pos hhW h0) (sub_pos.2 hlt)
    · exact Eventually.of_forall fun e h' => absurd h' hi
  obtain ⟨e, he, hall⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 hev)).exists
  refine ⟨e, -(e * yW + m * hW) / hW, he, fun i hi => ?_, ?_⟩
  · have key : hW * (-(h i ^ 2) - y i * (-(e * yW + m * hW) / hW * h i + e * y i)) =
        e * (y i * (yW * h i - y i * hW)) + hW * h i * (m * y i - h i) := by
      field_simp; ring
    have := hall i hi
    rw [← key] at this
    exact pos_of_mul_pos_right this hhW.le
  · have key : -(e * yW + m * hW) / hW * hW + e * yW = -(m * hW) := by
      field_simp; ring
    rw [key]; linarith only [mul_pos hhW (sub_pos.2 hm2'), hhW, hm2']

/-- The Level Corner Slide Lemma with several level points, motion parameters given: every
point other than `J` is short of `J` or level with it (off the floor) with the tilt inequality. -/
private theorem level_core2_param {n : ℕ} (x : Fin n → ℝ³) (c J M P W : Fin n) (L H e A t1 Tm : ℝ)
    (hL : 0 < L) (hH : 0 < H) (hc : x c = pt 0 0 0) (hJ : x J = pt 0 L 0) (hM : x M = pt 0 0 H)
    (hQ : ∀ i, 0 ≤ x i 1 ∧ 0 ≤ x i 2)
    (hD : ∀ i, i ≠ c → i ≠ J → i ≠ M → 0 < x i 0)
    (hP1 : x P 1 = L) (hP2 : 0 < x P 2)
    (hNj : ∀ i, i ≠ J → x i 1 < L ∨
      (x i 1 = L ∧ 0 < x i 2 ∧ 0 < -(x i 0 ^ 2) - x i 2 * (A * x i 0 + e * x i 2)))
    (hW1 : x W 1 = 0) (hW2 : H < x W 2) (hWu : ∀ i, i ≠ W → x i 1 = 0 → x i 2 ≤ H)
    (he : 0 < e) (ht1 : 0 < t1) (hTm : 0 < Tm)
    (hAW : 0 < x W 0 ^ 2 - (H - x W 2) * (A * x W 0 + e * x W 2))
    (hJ1 : 0 < (1 - e) * L + Tm)
    (hJ2 : 0 < x P 0 * ((1 - e) * L + Tm) - x P 2 * (t1 - A * L)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), FreeAt (univ.image x) (U s) := by
  classical
  have mem : ∀ j, x j ∈ univ.image x := fun j => mem_image_of_mem x (mem_univ j)
  have hWc : W ≠ c := by rintro rfl; rw [hc] at hW2; simp at hW2; linarith
  have hWJ : W ≠ J := by rintro rfl; rw [hJ] at hW2; simp at hW2; linarith
  have hWM : W ≠ M := by rintro rfl; rw [hM] at hW2; simp at hW2
  have hW0 := hD W hWc hWJ hWM
  have hrow : ∀ i, ∀ᶠ s in 𝓝[>] (0:ℝ),
      TiltCert (univ.image x) (U s) (Om e A s) (Tau t1 Tm s) (x i) := by
    intro i
    by_cases hic : i = c
    · subst hic
      filter_upwards [row_c L H e A t1 Tm hL hH ht1 hTm] with s hs
      exact Or.inl ⟨x M, mem M, x J, mem J, by rw [hc, hJ, hM]; exact hs⟩
    by_cases hiJ : i = J
    · subst hiJ
      filter_upwards [row_J L e A t1 Tm (x P) hL hP1 hP2 hJ1 hJ2] with s hs
      exact Or.inl ⟨x c, mem c, x P, mem P, by rw [hc, hJ]; exact hs⟩
    by_cases hiM : i = M
    · subst hiM
      filter_upwards [row_M H e A t1 Tm (x W) hH he hW0 hW1 hW2] with s hs
      exact Or.inl ⟨x W, mem W, x c, mem c, by rw [hc, hM]; exact hs⟩
    by_cases hiW : i = W
    · subst hiW
      filter_upwards [row_W L H e A t1 Tm (x i) hL hW0 hW1 hW2 hAW] with s hs
      exact Or.inl ⟨x J, mem J, x M, mem M, by rw [hJ, hM]; exact hs⟩
    have h0 := hD i hic hiJ hiM
    rcases hNj i hiJ with hiL | ⟨hi1, hi2, hAP⟩
    swap
    · filter_upwards [row_P L e A t1 Tm (x i) hL h0 hi1 hi2 hAP] with s hs
      exact Or.inl ⟨x J, mem J, x c, mem c, by rw [hc, hJ]; exact hs⟩
    rcases lt_or_ge (H * x i 1 + L * x i 2) (L * H) with hA | hB
    · filter_upwards [row_A L H (x i) hL hH h0 (hQ i).1 (hQ i).2 hA] with s hs
      exact Or.inr ⟨x c, mem c, x J, mem J, x M, mem M, by rw [hc, hJ, hM]; exact hs⟩
    rcases (hQ i).1.lt_or_eq with hx | hx
    · have hy : 0 < x i 2 := by nlinarith only [mul_pos hH (sub_pos.2 hiL), hB, hH, hiL, hL]
      filter_upwards [row_D L e A t1 Tm (x i) hL h0 hx hiL hy] with s hs
      exact Or.inl ⟨x J, mem J, x c, mem c, by rw [hc, hJ]; exact hs⟩
    · have hy : x i 2 = H := by
        refine le_antisymm (hWu i hiW hx.symm) ?_
        rw [← hx] at hB; nlinarith only [hB, hL]
      filter_upwards [row_T L H (x i) (x W) hL hH h0 hx.symm hy hW1 hW2] with s hs
      exact Or.inr ⟨x J, mem J, x W, mem W, x M, mem M, by rw [hJ, hM]; exact hs⟩
  filter_upwards [Filter.eventually_all.2 hrow] with s hs
  refine ⟨Om e A s, Tau t1 Tm s, fun y hy => ?_⟩
  obtain ⟨i, -, rfl⟩ := mem_image.1 hy
  exact hs i

/-- **Level Corner Slide Lemma with several level points, normal form.**  As `level_core`, but
(L) is replaced by: `P` has `x₁ = L`, `x₂ > 0`, and every point `i ≠ J` has `x₁ < L` or is level
(`x₁ = L`, `x₂ > 0`) and no steeper than `W` (`x i 2 * x W 0 ≤ x W 2 * x i 0`). -/
theorem level_core2 {n : ℕ} (x : Fin n → ℝ³) (c J M P W : Fin n) (L H : ℝ)
    (hL : 0 < L) (hH : 0 < H) (hc : x c = pt 0 0 0) (hJ : x J = pt 0 L 0) (hM : x M = pt 0 0 H)
    (hQ : ∀ i, 0 ≤ x i 1 ∧ 0 ≤ x i 2)
    (hD : ∀ i, i ≠ c → i ≠ J → i ≠ M → 0 < x i 0)
    (hP1 : x P 1 = L) (hP2 : 0 < x P 2)
    (hNj : ∀ i, i ≠ J → x i 1 < L ∨
      (x i 1 = L ∧ 0 < x i 2 ∧ x i 2 * x W 0 ≤ x W 2 * x i 0))
    (hW1 : x W 1 = 0) (hW2 : H < x W 2) (hWu : ∀ i, i ≠ W → x i 1 = 0 → x i 2 ≤ H) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), FreeAt (univ.image x) (U s) := by
  have hPc : P ≠ c := by rintro rfl; rw [hc] at hP1; simp at hP1; linarith
  have hPJ : P ≠ J := by rintro rfl; rw [hJ] at hP2; simp at hP2
  have hPM : P ≠ M := by rintro rfl; rw [hM] at hP1; simp at hP1; linarith
  have hWc : W ≠ c := by rintro rfl; rw [hc] at hW2; simp at hW2; linarith
  have hWJ : W ≠ J := by rintro rfl; rw [hJ] at hW2; simp at hW2; linarith
  have hWM : W ≠ M := by rintro rfl; rw [hM] at hW2; simp at hW2
  have hP0 := hD P hPc hPJ hPM
  have hW0 := hD W hWc hWJ hWM
  have hlev0 : ∀ i, i ≠ J → x i 1 = L → 0 < x i 0 := fun i hiJ h1 =>
    hD i (by rintro rfl; rw [hc] at h1; simp at h1; linarith) hiJ
      (by rintro rfl; rw [hM] at h1; simp at h1; linarith)
  obtain ⟨e, A, he, hAP, hAW⟩ := exists_window2 (fun i => x i 0) (fun i => x i 2)
    (fun i => i ≠ J ∧ x i 1 = L ∧ 0 < x i 2 ∧ x i 2 * x W 0 ≤ x W 2 * x i 0)
    (x W 0) (x W 2) H hW0 hH hW2 (fun i hi => ⟨hlev0 i hi.1 hi.2.1, hi.2.2.1, hi.2.2.2⟩)
  set Tm := |(1 - e) * L| + x P 2 * |1 - A * L| / x P 0 + 1 with hTm_def
  have hTm : 0 < Tm := by positivity
  have hq : x P 0 * (x P 2 * |1 - A * L| / x P 0) = x P 2 * |1 - A * L| := by field_simp
  have hJ1 : 0 < (1 - e) * L + Tm := by
    have : 0 ≤ x P 2 * |1 - A * L| / x P 0 := by positivity
    linarith [neg_abs_le ((1 - e) * L)]
  have hJ2 : 0 < x P 0 * ((1 - e) * L + Tm) - x P 2 * (1 - A * L) := by
    have h1 : 0 ≤ x P 0 * ((1 - e) * L + |(1 - e) * L|) :=
      mul_nonneg hP0.le (by linarith [neg_abs_le ((1 - e) * L)])
    have h2 : 0 ≤ x P 2 * (|1 - A * L| - (1 - A * L)) :=
      mul_nonneg hP2.le (sub_nonneg.2 (le_abs_self _))
    have : x P 0 * ((1 - e) * L + Tm) - x P 2 * (1 - A * L) =
        x P 0 * ((1 - e) * L + |(1 - e) * L|) + x P 2 * (|1 - A * L| - (1 - A * L)) + x P 0 := by
      rw [hTm_def]; linear_combination hq
    rw [this]; linarith
  refine level_core2_param x c J M P W L H e A 1 Tm hL hH hc hJ hM hQ hD hP1 hP2 ?_ hW1 hW2 hWu
    he one_pos hTm hAW hJ1 hJ2
  intro i hiJ
  exact (hNj i hiJ).imp id fun h => ⟨h.1, h.2.1, hAP i ⟨hiJ, h⟩⟩

private theorem level_core2_rupert {n : ℕ} (x : Fin n → ℝ³) (c J M P W : Fin n) (L H : ℝ)
    (hL : 0 < L) (hH : 0 < H) (hc : x c = pt 0 0 0) (hJ : x J = pt 0 L 0) (hM : x M = pt 0 0 H)
    (hQ : ∀ i, 0 ≤ x i 1 ∧ 0 ≤ x i 2)
    (hD : ∀ i, i ≠ c → i ≠ J → i ≠ M → 0 < x i 0)
    (hP1 : x P 1 = L) (hP2 : 0 < x P 2)
    (hNj : ∀ i, i ≠ J → x i 1 < L ∨
      (x i 1 = L ∧ 0 < x i 2 ∧ x i 2 * x W 0 ≤ x W 2 * x i 0))
    (hW1 : x W 1 = 0) (hW2 : H < x W 2) (hWu : ∀ i, i ≠ W → x i 1 = 0 → x i 2 ≤ H) :
    IsRupert (univ.image x) := by
  obtain ⟨s, hs⟩ :=
    (level_core2 x c J M P W L H hL hH hc hJ hM hQ hD hP1 hP2 hNj hW1 hW2 hWu).exists
  exact FreeAt.isRupert (U_ne s) hs

/-- **Level Corner Slide Lemma with several level points, Euclidean form.**  As
`level_corner_euclid`, but instead of a unique level point: every point `i ≠ J` is short of `J`
(`⟪x i - x c, e⟫ < ⟪e, e⟫`) or level with `J`, off the wall `⟪·, f⟫ = 0`, and no steeper than `W`
(`⟪x i - x c, f⟫ ⟪x W - x c, g⟫ ≤ ⟪x W - x c, f⟫ ⟪x i - x c, g⟫`).  `P` is one level point. -/
theorem level_corner_euclid2 {n : ℕ} (x : Fin n → ℝ³) (c J M P W : Fin n) (e f g : ℝ³)
    (he : x J - x c = e) (hf : x M - x c = f)
    (he0 : e ≠ 0) (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hef : ⟪e, f⟫ = 0) (heg : ⟪e, g⟫ = 0) (hfg : ⟪f, g⟫ = 0)
    (hD : ∀ i, i ≠ c → i ≠ J → i ≠ M → 0 < ⟪x i - x c, g⟫)
    (hQ : ∀ i, 0 ≤ ⟪x i - x c, e⟫ ∧ 0 ≤ ⟪x i - x c, f⟫)
    (hPe : ⟪x P - x c, e⟫ = ⟪e, e⟫) (hPf : 0 < ⟪x P - x c, f⟫)
    (hNj : ∀ i, i ≠ J → ⟪x i - x c, e⟫ < ⟪e, e⟫ ∨
      (⟪x i - x c, e⟫ = ⟪e, e⟫ ∧ 0 < ⟪x i - x c, f⟫ ∧
        ⟪x i - x c, f⟫ * ⟪x W - x c, g⟫ ≤ ⟪x W - x c, f⟫ * ⟪x i - x c, g⟫))
    (hWe : ⟪x W - x c, e⟫ = 0) (hWf : ⟪f, f⟫ < ⟪x W - x c, f⟫)
    (hWu : ∀ i, i ≠ W → ⟪x i - x c, e⟫ = 0 → ⟪x i - x c, f⟫ ≤ ⟪f, f⟫) :
    IsRupert (univ.image x) := by
  classical
  have hL : 0 < ‖e‖ := norm_pos_iff.2 he0
  have hH : 0 < ‖f‖ := norm_pos_iff.2 hf0
  have hG : 0 < ‖g‖ := norm_pos_iff.2 hg0
  have hee : ⟪e, e⟫ = ‖e‖ ^ 2 := real_inner_self_eq_norm_sq e
  have hff : ⟪f, f⟫ = ‖f‖ ^ 2 := real_inner_self_eq_norm_sq f
  have hfe : ⟪f, e⟫ = 0 := by rw [real_inner_comm]; exact hef
  set A : ℝ³ := ‖g‖⁻¹ • g with hA
  set B : ℝ³ := ‖e‖⁻¹ • e with hB
  set C : ℝ³ := ‖f‖⁻¹ • f with hC
  have hFr : IsFrame A B C := by
    refine ⟨AcuteEdge.frame_unit hg0, AcuteEdge.frame_unit he0, AcuteEdge.frame_unit hf0, ?_, ?_, ?_⟩
    · rw [hA, hB, real_inner_smul_left, real_inner_smul_right, real_inner_comm, heg]; ring
    · rw [hA, hC, real_inner_smul_left, real_inner_smul_right, real_inner_comm, hfg]; ring
    · rw [hB, hC, real_inner_smul_left, real_inner_smul_right, hef]; ring
  set d : Fin n → ℝ³ := fun i => pt (‖g‖⁻¹ * ⟪x i - x c, g⟫) (‖e‖⁻¹ * ⟪x i - x c, e⟫)
    (‖f‖⁻¹ * ⟪x i - x c, f⟫) with hd
  have hcR : IsRupert (univ.image d) := by
    refine level_core2_rupert d c J M P W ‖e‖ ‖f‖ hL hH ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [hd]
    · simp only [hd, he, hee, heg, hef, mul_zero]
      congr 1; field_simp
    · simp only [hd, hf, hff, hfg, hfe, mul_zero]
      congr 1; field_simp
    · intro i
      simp only [hd, pt_one, pt_two]
      exact ⟨mul_nonneg (inv_nonneg.2 hL.le) (hQ i).1, mul_nonneg (inv_nonneg.2 hH.le) (hQ i).2⟩
    · intro i h1 h2 h3
      simp only [hd, pt_zero]
      exact mul_pos (inv_pos.2 hG) (hD i h1 h2 h3)
    · simp only [hd, pt_one, hPe, hee]
      field_simp
    · simp only [hd, pt_two]
      exact mul_pos (inv_pos.2 hH) hPf
    · intro i hi
      simp only [hd, pt_zero, pt_one, pt_two]
      rcases hNj i hi with h | ⟨h1, h2, h3⟩
      · left
        rw [hee] at h
        rw [inv_mul_lt_iff₀ hL]; linarith only [h]
      · right
        refine ⟨?_, mul_pos (inv_pos.2 hH) h2, ?_⟩
        · rw [h1, hee]; field_simp
        · have hk : 0 ≤ ‖f‖⁻¹ * ‖g‖⁻¹ := by positivity
          linarith only [mul_le_mul_of_nonneg_left h3 hk, h3, hk]
    · simp only [hd, pt_one, hWe, mul_zero]
    · simp only [hd, pt_two]
      rw [lt_inv_mul_iff₀ hH]; linarith only [hWf, hff]
    · intro i hi h0
      simp only [hd, pt_one, pt_two] at h0 ⊢
      have h0' : ⟪x i - x c, e⟫ = 0 := by
        rcases mul_eq_zero.1 h0 with h | h
        · exact absurd h (inv_ne_zero hL.ne')
        · exact h
      have := hWu i hi h0'
      rw [hff] at this
      rw [inv_mul_le_iff₀ hH]; linarith only [this]
  apply isRupert_of_frame_image (univ.image x) (v := x c) hFr
  rw [Finset.image_image]
  convert hcR using 2
  funext i
  simp only [Function.comp_apply, orthoFrameMat_apply, hd, hA, hB, hC, real_inner_smul_right]

end Minimality.Split.LevelCorner
