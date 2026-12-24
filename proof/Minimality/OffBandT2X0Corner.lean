module

public import Minimality.OffBandT2Res13
public import Minimality.CornerSlide
public import Minimality.LevelCorner

@[expose] public section

/-!
# The X = 0 stratum of the off-band tie T2 has an inward motion (cube corners at x4 / x5)

On the pinned X = 0 family (`X0Pins`: `u = x5 - x2 ⟂ α = x4 - x0, β = x5 - x0`, right angles of the quad 0435 at
x4 and x5) the vertices x4 and x5 are Euclidean cube corners.  The Corner Slide Lemma closes `lam < 1` (corner 4,
J = 3, M = 6, depth `x0 - x4`, witness 2) and `lam > 1` (corner 5, J = 3, M = 2, depth `x0 - x5`, witness 6); the
Level Corner Slide Lemma closes `lam = 1` (corner 4, J = 6, M = 0, depth `x3 - x4`, level point 2, wall point 5).
The metric scale `|u|` never enters.  Consequently `OffBandT2Residual12` holds.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace
open Finset

namespace Minimality.OffBandT2X0Corner

/-! ## Coordinate forms of the two corner lemmas -/

section Coords

private theorem coord_inner {v g e f : ℝ³} {k a b q : ℝ} (hv : k • v = a • g + b • e + q • f)
    (hef : ⟪e, f⟫ = 0) (heg : ⟪e, g⟫ = 0) (hfg : ⟪f, g⟫ = 0) :
    k * ⟪v, g⟫ = a * ⟪g, g⟫ ∧ k * ⟪v, e⟫ = b * ⟪e, e⟫ ∧ k * ⟪v, f⟫ = q * ⟪f, f⟫ := by
  have hge : ⟪g, e⟫ = 0 := by rw [real_inner_comm]; exact heg
  have hgf : ⟪g, f⟫ = 0 := by rw [real_inner_comm]; exact hfg
  have hfe : ⟪f, e⟫ = 0 := by rw [real_inner_comm]; exact hef
  have h1 : ∀ w, k * ⟪v, w⟫ = a * ⟪g, w⟫ + b * ⟪e, w⟫ + q * ⟪f, w⟫ := by
    intro w
    rw [← real_inner_smul_left, hv, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, heg, hfg]; ring
  · rw [h1, hge, hfe]; ring
  · rw [h1, hgf, hef]; ring

private theorem tr_pos {k a X G : ℝ} (hk : 0 < k) (hG : 0 < G) (h : k * X = a * G) (ha : 0 < a) : 0 < X :=
  (pos_iff_pos_of_mul_pos (h ▸ mul_pos ha hG)).1 hk

private theorem tr_nonneg {k a X G : ℝ} (hk : 0 < k) (hG : 0 < G) (h : k * X = a * G) (ha : 0 ≤ a) : 0 ≤ X := by
  by_contra hX
  nlinarith [mul_nonneg ha hG.le, mul_neg_of_pos_of_neg hk (not_le.1 hX)]

private theorem tr_lt {k a X G : ℝ} (hk : 0 < k) (hG : 0 < G) (h : k * X = a * G) (ha : a < k) : X < G := by
  have : k * X < k * G := by rw [h]; exact mul_lt_mul_of_pos_right ha hG
  exact lt_of_mul_lt_mul_left this hk.le

private theorem tr_gt {k a X G : ℝ} (hk : 0 < k) (hG : 0 < G) (h : k * X = a * G) (ha : k < a) : G < X := by
  have : k * G < k * X := by rw [h]; exact mul_lt_mul_of_pos_right ha hG
  exact lt_of_mul_lt_mul_left this hk.le

private theorem tr_le {k a X G : ℝ} (hk : 0 < k) (hG : 0 < G) (h : k * X = a * G) (ha : a ≤ k) : X ≤ G := by
  have : k * X ≤ k * G := by rw [h]; exact mul_le_mul_of_nonneg_right ha hG.le
  exact le_of_mul_le_mul_left this hk

private theorem tr_eq {k a X G : ℝ} (hk : 0 < k) (h : k * X = a * G) (ha : a = k) : X = G := by
  rw [ha] at h; exact mul_left_cancel₀ hk.ne' h

private theorem tr_zero {k a X G : ℝ} (hk : 0 < k) (h : k * X = a * G) (ha : a = 0) : X = 0 := by
  rw [ha, zero_mul] at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h hk.ne'
  · exact h

private theorem tr_zero_rev {k a X G : ℝ} (hG : 0 < G) (h : k * X = a * G) (hX : X = 0) : a = 0 := by
  rw [hX, mul_zero] at h
  rcases mul_eq_zero.1 h.symm with h | h
  · exact h
  · exact absurd h hG.ne'

/-- **Corner Slide Lemma in scaled orthogonal coordinates.**  `k i • (x i - x c) = a i • g + b i • e + q i • f`
with `e = x J - x c`, `f = x M - x c`, `g` pairwise orthogonal and `k > 0`: the hypotheses of `corner_euclid`
become sign conditions on `a, b, q, k`. -/
private theorem corner_coords {n : ℕ} (x : Fin n → ℝ³) (c J M : Fin n) (g : ℝ³) (k a b q : Fin n → ℝ)
    (hJ : x J ≠ x c) (hM : x M ≠ x c) (hg0 : g ≠ 0)
    (hef : ⟪x J - x c, x M - x c⟫ = 0) (heg : ⟪x J - x c, g⟫ = 0) (hfg : ⟪x M - x c, g⟫ = 0)
    (hx : ∀ i, k i • (x i - x c) = a i • g + b i • (x J - x c) + q i • (x M - x c))
    (hk : ∀ i, 0 < k i) (hD : ∀ i, i ≠ c → i ≠ J → i ≠ M → 0 < a i) (hQ : ∀ i, 0 ≤ b i ∧ 0 ≤ q i)
    (hNj : ∀ i, i ≠ J → b i < k i) (hOm : ∃ j, k j < q j) : HasInwardMotion (univ.image x) := by
  have he0 : x J - x c ≠ 0 := sub_ne_zero.2 hJ
  have hf0 : x M - x c ≠ 0 := sub_ne_zero.2 hM
  have hG := real_inner_self_pos.2 hg0
  have hE := real_inner_self_pos.2 he0
  have hF := real_inner_self_pos.2 hf0
  have C := fun i => coord_inner (hx i) hef heg hfg
  refine Minimality.Split.Corner.corner_euclid x c J M _ _ g rfl rfl he0 hf0 hg0 hef heg hfg ?_ ?_ ?_ ?_
  · intro i h1 h2 h3; exact tr_pos (hk i) hG (C i).1 (hD i h1 h2 h3)
  · intro i
    exact ⟨tr_nonneg (hk i) hE (C i).2.1 (hQ i).1, tr_nonneg (hk i) hF (C i).2.2 (hQ i).2⟩
  · intro i hi; exact tr_lt (hk i) hE (C i).2.1 (hNj i hi)
  · obtain ⟨j, hj⟩ := hOm; exact ⟨j, tr_gt (hk j) hF (C j).2.2 hj⟩

/-- **Level Corner Slide Lemma in scaled orthogonal coordinates.** -/
private theorem level_coords {n : ℕ} (x : Fin n → ℝ³) (c J M P W : Fin n) (g : ℝ³) (k a b q : Fin n → ℝ)
    (hJ : x J ≠ x c) (hM : x M ≠ x c) (hg0 : g ≠ 0)
    (hef : ⟪x J - x c, x M - x c⟫ = 0) (heg : ⟪x J - x c, g⟫ = 0) (hfg : ⟪x M - x c, g⟫ = 0)
    (hx : ∀ i, k i • (x i - x c) = a i • g + b i • (x J - x c) + q i • (x M - x c))
    (hk : ∀ i, 0 < k i) (hD : ∀ i, i ≠ c → i ≠ J → i ≠ M → 0 < a i) (hQ : ∀ i, 0 ≤ b i ∧ 0 ≤ q i)
    (hPe : b P = k P) (hPf : 0 < q P) (hNj : ∀ i, i ≠ J → i ≠ P → b i < k i)
    (hWe : b W = 0) (hWf : k W < q W) (hWu : ∀ i, i ≠ W → b i = 0 → q i ≤ k i) :
    HasInwardMotion (univ.image x) := by
  have he0 : x J - x c ≠ 0 := sub_ne_zero.2 hJ
  have hf0 : x M - x c ≠ 0 := sub_ne_zero.2 hM
  have hG := real_inner_self_pos.2 hg0
  have hE := real_inner_self_pos.2 he0
  have hF := real_inner_self_pos.2 hf0
  have C := fun i => coord_inner (hx i) hef heg hfg
  refine Minimality.Split.LevelCorner.level_corner_euclid x c J M P W _ _ g rfl rfl he0 hf0 hg0 hef heg hfg
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i h1 h2 h3; exact tr_pos (hk i) hG (C i).1 (hD i h1 h2 h3)
  · intro i
    exact ⟨tr_nonneg (hk i) hE (C i).2.1 (hQ i).1, tr_nonneg (hk i) hF (C i).2.2 (hQ i).2⟩
  · exact tr_eq (hk P) (C P).2.1 hPe
  · exact tr_pos (hk P) hF (C P).2.2 hPf
  · intro i h1 h2; exact tr_lt (hk i) hE (C i).2.1 (hNj i h1 h2)
  · exact tr_zero (hk W) (C W).2.1 hWe
  · exact tr_gt (hk W) hF (C W).2.2 hWf
  · intro i hi h0
    exact tr_le (hk i) hF (C i).2.2 (hWu i hi (tr_zero_rev hE (C i).2.1 h0))

end Coords

/-! ## The X = 0 family -/

section X0
open Minimality.OffBandT2Res8 Minimality.OffBandT2Res13

variable {x : Fin 7 → ℝ³} {s t lam d e f : ℝ}

/-- Orthogonality facts in the pinned basis. -/
private theorem x0_orth (h6 : x 4 - x 6 = lam • (x 5 - x 2)) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hP : X0Pins x) :
    ⟪x 3 - x 4, x 6 - x 4⟫ = 0 ∧ ⟪x 3 - x 4, x 0 - x 4⟫ = 0 ∧ ⟪x 6 - x 4, x 0 - x 4⟫ = 0 ∧
    ⟪x 3 - x 5, x 2 - x 5⟫ = 0 ∧ ⟪x 3 - x 5, x 0 - x 5⟫ = 0 ∧ ⟪x 2 - x 5, x 0 - x 5⟫ = 0 := by
  obtain ⟨Q3, Q4⟩ := pins_abs hx3 hP
  have P1 := hP.1
  have P2 := hP.2.1
  have w34 : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) + (0 : ℝ) • (x 5 - x 2) := by
    linear_combination (norm := module) hx3
  have w64 : x 6 - x 4 = (0 : ℝ) • (x 4 - x 0) + (0 : ℝ) • (x 5 - x 0) + (-lam) • (x 5 - x 2) := by
    linear_combination (norm := module) (-1 : ℝ) • h6
  have w04 : x 0 - x 4 = (-1 : ℝ) • (x 4 - x 0) + (0 : ℝ) • (x 5 - x 0) + (0 : ℝ) • (x 5 - x 2) := by
    module
  have w35 : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) + (0 : ℝ) • (x 5 - x 2) := by
    linear_combination (norm := module) hx3
  have w25 : x 2 - x 5 = (0 : ℝ) • (x 4 - x 0) + (0 : ℝ) • (x 5 - x 0) + (-1 : ℝ) • (x 5 - x 2) := by
    module
  have w05 : x 0 - x 5 = (0 : ℝ) • (x 4 - x 0) + (-1 : ℝ) • (x 5 - x 0) + (0 : ℝ) • (x 5 - x 2) := by
    module
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w34, w64, gramPin3 P1 P2]; ring
  · rw [w34, w04, gramPin3 P1 P2]; linear_combination -Q3
  · rw [w64, w04, gramPin3 P1 P2]; ring
  · rw [w35, w25, gramPin3 P1 P2]; ring
  · rw [w35, w05, gramPin3 P1 P2]; linear_combination -Q4
  · rw [w25, w05, gramPin3 P1 P2]; ring

variable (hinj : Function.Injective x) (hs : 1 < s) (ht : 1 < t) (hl : 0 < lam) (hd : 0 < d)
  (he : 1 < e) (hf : 0 < f) (h6 : x 4 - x 6 = lam • (x 5 - x 2))
  (h1 : (d + e + f - 1) • (x 1 - x 0) =
      f • (x 4 - x 0) + (e - 1) • (x 5 - x 0) - (e + lam * f) • (x 5 - x 2))
  (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hP : X0Pins x)
include hinj hs ht hl hd he hf h6 h1 hx3 hP

/-- Call A: `lam < 1`, corner 4, J = 3, M = 6, depth `x0 - x4`, witness 2. -/
private theorem x0_rupert_lt (hlt : lam < 1) : HasInwardMotion (univ.image x) := by
  obtain ⟨o1, o2, o3, -, -, -⟩ := x0_orth h6 hx3 hP
  have hD0 : 0 < d + e + f - 1 := by linarith
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  have hde : 0 < d + e - 1 := by linarith
  refine corner_coords x 4 3 6 (x 0 - x 4)
    ![1, t * lam * (d + e + f - 1), t * lam, 1, 1, t, 1]
    ![1, lam * (t * (d + e + f - 1) - t * f + (e - 1) * (s - 1)), lam * (s + t - 1), 0, 0, s + t - 1, 0]
    ![0, lam * (e - 1), lam, 1, 0, 1, 0]
    ![0, t * (e + lam * f), t, 0, 0, 0, 1]
    (fun h => absurd (hinj h) (by decide)) (fun h => absurd (hinj h) (by decide))
    (sub_ne_zero.2 (fun h => absurd (hinj h) (by decide))) o1 o2 o3 ?_ ?_ ?_ ?_ ?_ ⟨2, ?_⟩
  · intro i
    fin_cases i
    · show (1 : ℝ) • (x 0 - x 4) = (1 : ℝ) • (x 0 - x 4) + (0 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4)
      module
    · show (t * lam * (d + e + f - 1)) • (x 1 - x 4) =
        (lam * (t * (d + e + f - 1) - t * f + (e - 1) * (s - 1))) • (x 0 - x 4) +
          (lam * (e - 1)) • (x 3 - x 4) + (t * (e + lam * f)) • (x 6 - x 4)
      linear_combination (norm := module) (lam * t) • h1 + (lam - e * lam) • hx3 + (t * (e + lam * f)) • h6
    · show (t * lam) • (x 2 - x 4) =
        (lam * (s + t - 1)) • (x 0 - x 4) + lam • (x 3 - x 4) + t • (x 6 - x 4)
      linear_combination (norm := module) (-lam) • hx3 + t • h6
    · show (1 : ℝ) • (x 3 - x 4) = (0 : ℝ) • (x 0 - x 4) + (1 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4)
      module
    · show (1 : ℝ) • (x 4 - x 4) = (0 : ℝ) • (x 0 - x 4) + (0 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4)
      module
    · show t • (x 5 - x 4) = (s + t - 1) • (x 0 - x 4) + (1 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4)
      linear_combination (norm := module) (-1 : ℝ) • hx3
    · show (1 : ℝ) • (x 6 - x 4) = (0 : ℝ) • (x 0 - x 4) + (0 : ℝ) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4)
      module
  · intro i; fin_cases i <;> simp <;> positivity
  · have hA1 : 0 < lam * (t * (d + e + f - 1) - t * f + (e - 1) * (s - 1)) :=
      mul_pos hl (by nlinarith [mul_pos ht0 hde, mul_pos (sub_pos.2 he) (sub_pos.2 hs)])
    intro i h1 h2 h3; fin_cases i <;> simp at h1 h2 h3 ⊢ <;> nlinarith [mul_pos ht0 hde, mul_pos hl ht0]
  · intro i; fin_cases i <;> simp <;> constructor <;> nlinarith [mul_pos hl hf]
  · intro i hi; fin_cases i <;> simp at hi ⊢ <;> nlinarith [mul_pos hl ht0, mul_pos ht0 hD0, mul_pos hl hD0]
  · show t * lam < t; nlinarith

/-- Call B: `1 < lam`, corner 5, J = 3, M = 2, depth `x0 - x5`, witness 6. -/
private theorem x0_rupert_gt (hgt : 1 < lam) : HasInwardMotion (univ.image x) := by
  obtain ⟨-, -, -, o1, o2, o3⟩ := x0_orth h6 hx3 hP
  have hD0 : 0 < d + e + f - 1 := by linarith
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  refine corner_coords x 5 3 2 (x 0 - x 5)
    ![1, s * (d + e + f - 1), 1, 1, s, 1, s]
    ![1, f * (t - 1) + s * (d + f), 0, 0, s + t - 1, 0, s + t - 1]
    ![0, f, 0, 1, 1, 0, 1]
    ![0, s * (e + lam * f), 1, 0, 0, 0, s * lam]
    (fun h => absurd (hinj h) (by decide)) (fun h => absurd (hinj h) (by decide))
    (sub_ne_zero.2 (fun h => absurd (hinj h) (by decide))) o1 o2 o3 ?_ ?_ ?_ ?_ ?_ ⟨6, ?_⟩
  · intro i
    fin_cases i
    · show (1 : ℝ) • (x 0 - x 5) = (1 : ℝ) • (x 0 - x 5) + (0 : ℝ) • (x 3 - x 5) + (0 : ℝ) • (x 2 - x 5)
      module
    · show (s * (d + e + f - 1)) • (x 1 - x 5) =
        (f * (t - 1) + s * (d + f)) • (x 0 - x 5) + f • (x 3 - x 5) + (s * (e + lam * f)) • (x 2 - x 5)
      linear_combination (norm := module) s • h1 + (-f) • hx3
    · show (1 : ℝ) • (x 2 - x 5) = (0 : ℝ) • (x 0 - x 5) + (0 : ℝ) • (x 3 - x 5) + (1 : ℝ) • (x 2 - x 5)
      module
    · show (1 : ℝ) • (x 3 - x 5) = (0 : ℝ) • (x 0 - x 5) + (1 : ℝ) • (x 3 - x 5) + (0 : ℝ) • (x 2 - x 5)
      module
    · show s • (x 4 - x 5) = (s + t - 1) • (x 0 - x 5) + (1 : ℝ) • (x 3 - x 5) + (0 : ℝ) • (x 2 - x 5)
      linear_combination (norm := module) (-1 : ℝ) • hx3
    · show (1 : ℝ) • (x 5 - x 5) = (0 : ℝ) • (x 0 - x 5) + (0 : ℝ) • (x 3 - x 5) + (0 : ℝ) • (x 2 - x 5)
      module
    · show s • (x 6 - x 5) = (s + t - 1) • (x 0 - x 5) + (1 : ℝ) • (x 3 - x 5) + (s * lam) • (x 2 - x 5)
      linear_combination (norm := module) (-1 : ℝ) • hx3 + (-s) • h6
  · intro i; fin_cases i <;> simp <;> positivity
  · intro i h1 h2 h3; fin_cases i <;> simp at h1 h2 h3 ⊢ <;> nlinarith [mul_pos ht0 hd, mul_pos hf ht0]
  · intro i; fin_cases i <;> simp <;> (try constructor) <;> nlinarith [mul_pos hl hf]
  · intro i hi; fin_cases i <;> simp at hi ⊢ <;> nlinarith [mul_pos hs0 hD0]
  · show s < s * lam; nlinarith

/-- Call C: `lam = 1` (needs `1 < d`), Level Corner Slide at corner 4, J = 6, M = 0, depth `x3 - x4`,
level point 2, wall point 5. -/
private theorem x0_rupert_eq (heq : lam = 1) (hd1 : 1 < d) : HasInwardMotion (univ.image x) := by
  obtain ⟨o1, o2, o3, -, -, -⟩ := x0_orth h6 hx3 hP
  subst heq
  have hD0 : 0 < d + e + f - 1 := by linarith
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  refine level_coords x 4 6 0 2 5 (x 3 - x 4)
    ![1, t * (d + e + f - 1), t, 1, 1, t, 1]
    ![0, e - 1, 1, 1, 0, 1, 0]
    ![0, t * (e + f), t, 0, 0, 0, 1]
    ![1, t * (d + e - 1) + (e - 1) * (s - 1), s + t - 1, 0, 0, s + t - 1, 0]
    (fun h => absurd (hinj h) (by decide)) (fun h => absurd (hinj h) (by decide))
    (sub_ne_zero.2 (fun h => absurd (hinj h) (by decide)))
    o3 (by rw [real_inner_comm]; exact o1)
    (by rw [real_inner_comm]; exact o2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · show (1 : ℝ) • (x 0 - x 4) = (0 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) + (1 : ℝ) • (x 0 - x 4)
      module
    · show (t * (d + e + f - 1)) • (x 1 - x 4) =
        (e - 1) • (x 3 - x 4) + (t * (e + f)) • (x 6 - x 4) +
          (t * (d + e - 1) + (e - 1) * (s - 1)) • (x 0 - x 4)
      linear_combination (norm := module) t • h1 + (1 - e) • hx3 + (t * (e + f)) • h6
    · show t • (x 2 - x 4) = (1 : ℝ) • (x 3 - x 4) + t • (x 6 - x 4) + (s + t - 1) • (x 0 - x 4)
      linear_combination (norm := module) (-1 : ℝ) • hx3 + t • h6
    · show (1 : ℝ) • (x 3 - x 4) = (1 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) + (0 : ℝ) • (x 0 - x 4)
      module
    · show (1 : ℝ) • (x 4 - x 4) = (0 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) + (0 : ℝ) • (x 0 - x 4)
      module
    · show t • (x 5 - x 4) = (1 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) + (s + t - 1) • (x 0 - x 4)
      linear_combination (norm := module) (-1 : ℝ) • hx3
    · show (1 : ℝ) • (x 6 - x 4) = (0 : ℝ) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4) + (0 : ℝ) • (x 0 - x 4)
      module
  · intro i; fin_cases i <;> simp <;> positivity
  · intro i h1 h2 h3; fin_cases i <;> simp at h1 h2 h3 ⊢; linarith
  · intro i; fin_cases i <;> simp <;> (try constructor) <;> nlinarith [mul_pos ht0 hD0, mul_pos ht0 hf]
  · rfl
  · show (0 : ℝ) < s + t - 1; linarith
  · intro i h1 h2; fin_cases i <;> simp at h1 h2 ⊢ <;> nlinarith [mul_pos ht0 hD0]
  · rfl
  · show t < s + t - 1; linarith
  · intro i hi h0; fin_cases i <;> simp at hi h0 ⊢ <;>
      rcases h0 with h0 | h0 <;> linarith

/-- **x0_rupert**: the pinned X = 0 family has an inward motion for every `|u|`, given `1 < d` when `lam = 1`. -/
private theorem x0_rupert (hd1 : lam = 1 → 1 < d) : HasInwardMotion (univ.image x) := by
  rcases lt_trichotomy lam 1 with h | h | h
  · exact x0_rupert_lt hinj hs ht hl hd he hf h6 h1 hx3 hP h
  · exact x0_rupert_eq hinj hs ht hl hd he hf h6 h1 hx3 hP h (hd1 h)
  · exact x0_rupert_gt hinj hs ht hl hd he hf h6 h1 hx3 hP h

end X0

/-! ## Wiring: `OffBandT2Residual12` holds -/

section Wire
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.OffBandT2Res8

theorem residual12_holds : OffBandT2Res12.OffBandT2Residual12 := by
  intro x F s t hdom hT _ hL _ hLD hg' hst hσ _ _ _ _ _ hτ _ _ hNz hNR
  exfalso
  apply hNR
  obtain ⟨hs1, ht1, hl0, hd, he, hf, -, -, hv, h1⟩ := x0_data hdom hT hg' hσ hτ
  have hP := OffBandT2X0Final.x0Pins_of_rows' hdom hT hL hLD hg' hst hσ hτ hNR
  have hx3 := hdom.2.2.2.2.2.2.1
  refine x0_rupert (TailR0Cells.inj_of_fac24 F) hs1 ht1 hl0 hd he hf hv h1 hx3 hP ?_
  intro h
  simp only [NzY] at hNz
  rw [h] at hNz
  linarith

end Wire

end Minimality.OffBandT2X0Corner
