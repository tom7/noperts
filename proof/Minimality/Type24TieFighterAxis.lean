module

public import Minimality.Type24KenobiEdgeView
public import Minimality.CSLCorner

/-!
# Type24TieFighterAxis

Project TIE Fighter (OB1-TIE-FIGHTER.md, OB1-EDGE-STRIP.md): axis-edge split certificates on the cube-corner stratum T3.  With the three ties at x 1, the lex view along a tied edge x c - x 1 (an axis of the cube frame) has metric-free depth signs (a positive multiple of one cube coordinate) and metric-free facet pattern (2x2 crosses times the frame determinant), so a split certificate whose rows and facet signs hold as shape inequalities gives Gen.SplitAny for every metric with the ties (tieFighter_T3_axisSplit); 8 named instances cover the most frequent certificates (axis certificates exist on 273 / 400 random T3 shapes).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.M4 Minimality.T24.A7 Minimality.T24.Sym Minimality.T24.A8

namespace Minimality.T24.TieFighter

/-- The three tied edges at the cube corner `x 1`, as frame vectors: `x 0 - x 1`, `x 2 - x 1`, `x 6 - x 1`. -/
noncomputable def fr (x : Fin 7 → ℝ³) (c : Fin 3) : ℝ³ := x (![0, 2, 6] c) - x 1

/-- Cube-frame coordinate of `u` along the frame vector `f c` (a positive multiple of the cube coordinate). -/
noncomputable def tfY (f : Fin 3 → ℝ³) (u : ℝ³) (c : Fin 3) : ℝ := ⟪u, f c⟫

/-- 2x2 cross product of the `(c+1, c+2)` cube coordinates (the projection along `f c`). -/
noncomputable def tfCr (f : Fin 3 → ℝ³) (c : Fin 3) (u v : ℝ³) : ℝ :=
  tfY f u (c + 1) * tfY f v (c + 2) - tfY f u (c + 2) * tfY f v (c + 1)

/-- 3x3 determinant of the cube coordinates. -/
noncomputable def tfDet (f : Fin 3 → ℝ³) (u v w : ℝ³) : ℝ :=
  (tfY f u 1 * tfY f v 2 - tfY f u 2 * tfY f v 1) * tfY f w 0 +
  (tfY f u 2 * tfY f v 0 - tfY f u 0 * tfY f v 2) * tfY f w 1 +
  (tfY f u 0 * tfY f v 1 - tfY f u 1 * tfY f v 0) * tfY f w 2

theorem tf_gram3 (u v w a b c : ℝ³) :
    det3 u v w * det3 a b c =
      (⟪u,a⟫ * ⟪v,b⟫ - ⟪u,b⟫ * ⟪v,a⟫) * ⟪w,c⟫ + (⟪u,b⟫ * ⟪v,c⟫ - ⟪u,c⟫ * ⟪v,b⟫) * ⟪w,a⟫ +
      (⟪u,c⟫ * ⟪v,a⟫ - ⟪u,a⟫ * ⟪v,c⟫) * ⟪w,b⟫ := by
  simp only [det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

theorem tf_det3_dY (f : Fin 3 → ℝ³) (u v w : ℝ³) :
    det3 u v w * det3 (f 0) (f 1) (f 2) = tfDet f u v w := by
  rw [tf_gram3]; simp only [tfDet, tfY]; ring

section frame
variable {f : Fin 3 → ℝ³} (hf : ∀ i j, i ≠ j → ⟪f i, f j⟫ = 0)

include hf in
theorem tf_frame_sq : det3 (f 0) (f 1) (f 2) ^ 2 = ⟪f 0, f 0⟫ * ⟪f 1, f 1⟫ * ⟪f 2, f 2⟫ := by
  have h := tf_gram3 (f 0) (f 1) (f 2) (f 0) (f 1) (f 2)
  have h01 := hf 0 1 (by decide); have h02 := hf 0 2 (by decide); have h12 := hf 1 2 (by decide)
  have h10 := hf 1 0 (by decide); have h20 := hf 2 0 (by decide); have h21 := hf 2 1 (by decide)
  rw [sq, h, h01, h02, h12, h10, h20, h21]; ring

include hf in
theorem tf_det3_row (c : Fin 3) (u v : ℝ³) :
    det3 u v (f c) * det3 (f 0) (f 1) (f 2) = ⟪f c, f c⟫ * tfCr f c u v := by
  rw [tf_det3_dY]
  have h01 := hf 0 1 (by decide); have h02 := hf 0 2 (by decide); have h12 := hf 1 2 (by decide)
  have h10 := hf 1 0 (by decide); have h20 := hf 2 0 (by decide); have h21 := hf 2 1 (by decide)
  fin_cases c <;> simp [tfDet, tfCr, tfY, h01, h02, h12, h10, h20, h21] <;> ring

end frame

theorem fr_orth {x : Fin 7 → ℝ³} (h01 : ⟪x 0 - x 1, x 2 - x 1⟫ = 0) (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ = 0)
    (h12 : ⟪x 2 - x 1, x 6 - x 1⟫ = 0) : ∀ i j, i ≠ j → ⟪fr x i, fr x j⟫ = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals simp only [fr, Matrix.cons_val_one, Matrix.cons_val]
  all_goals first | exact h01 | exact h02 | exact h12 | (rw [real_inner_comm]; first | exact h01 | exact h02 | exact h12)

theorem fr_norm_pos {x : Fin 7 → ℝ³} (hx : Function.Injective x) (c : Fin 3) : 0 < ⟪fr x c, fr x c⟫ := by
  have : fr x c ≠ 0 := by
    intro h
    have h2 : x (![0, 2, 6] c) = x 1 := sub_eq_zero.mp h
    have := hx h2
    fin_cases c <;> simp at this
  exact real_inner_self_pos.mpr this

/-- Metric-free axis-edge split, core.  View: lex view `(s1 f_c, s2 f_{c+1}, s3 f_{c+2})` at the cube corner. -/
theorem tieFighter_T3_axisSplit {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h01 : ⟪x 0 - x 1, x 2 - x 1⟫ = 0) (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ = 0)
    (h12 : ⟪x 2 - x 1, x 6 - x 1⟫ = 0) (c c1 c2 : Fin 3) (hc1 : c + 1 = c1) (hc2 : c + 2 = c2)
    (s1 s2 s3 : ℝ) (hs1 : s1 ≠ 0)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (cyc : ZMod k → Fin 7) (hc : Function.Injective cyc)
    (pat : Fin 9 → Bool) (hcyc : S0xCycOK s0x_S24 cyc pat)
    (hfac : ∀ t : Fin 9,
      LexPos3 (if pat t then s1 * ⟪F.N t, fr x c⟫ else -(s1 * ⟪F.N t, fr x c⟫))
              (if pat t then s2 * ⟪F.N t, fr x c1⟫ else -(s2 * ⟪F.N t, fr x c1⟫))
              (if pat t then s3 * ⟪F.N t, fr x c2⟫ else -(s3 * ⟪F.N t, fr x c2⟫)))
    (a cc : ZMod k) (hca : cc ≠ a) (hca1 : cc ≠ a + 1) (σ : ℝ)
    (hrows : ∀ i : ZMod k, i ≠ a → ∀ j : ZMod k, (j = i ∨ j = i + 1) → j ≠ cc →
      0 < σ * tfY (fr x) (x (cyc j) - x (cyc cc)) c *
        tfCr (fr x) c (x (cyc (i + 1)) - x (cyc i)) (x (cyc (a + 1)) - x (cyc a))) :
    Gen.SplitAny F := by
  subst hc1 hc2
  have hort := fr_orth h01 h02 h12
  have hL := fr_norm_pos (Minimality.EdgeViewLink.inj_of_fac24 F) c
  have hsq := tf_frame_sq hort
  have hL0 := fr_norm_pos (Minimality.EdgeViewLink.inj_of_fac24 F) 0
  have hL1 := fr_norm_pos (Minimality.EdgeViewLink.inj_of_fac24 F) 1
  have hL2 := fr_norm_pos (Minimality.EdgeViewLink.inj_of_fac24 F) 2
  have hΔ : det3 (fr x 0) (fr x 1) (fr x 2) ≠ 0 := by
    intro h; rw [h] at hsq; have := mul_pos (mul_pos hL0 hL1) hL2; nlinarith
  refine splitAny_of_edgeView F 1 (![0, 2, 6] c) (![0, 2, 6] (c + 1)) (![0, 2, 6] (c + 2)) s1 s2 s3 hk cyc hc
    pat hcyc hfac a cc hca hca1 (σ * det3 (fr x 0) (fr x 1) (fr x 2)) ?_
  intro i hi j hj hjc
  have h := hrows i hi j hj hjc
  have hD : tfY (fr x) (x (cyc j) - x (cyc cc)) c ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
  refine ⟨s1 * tfY (fr x) (x (cyc j) - x (cyc cc)) c, Or.inl ?_, Or.inl ?_⟩
  · have : ⟪x (cyc j) - x (cyc cc), x (![0, 2, 6] c) - x 1⟫ = tfY (fr x) (x (cyc j) - x (cyc cc)) c := rfl
    rw [this]
    have := mul_self_pos.mpr (mul_ne_zero hs1 hD); nlinarith
  · have hr := tf_det3_row hort c (x (cyc (i + 1)) - x (cyc i)) (x (cyc (a + 1)) - x (cyc a))
    have e : x (![0, 2, 6] c) - x 1 = fr x c := rfl
    rw [e]
    have key : σ * det3 (fr x 0) (fr x 1) (fr x 2) * (s1 * tfY (fr x) (x (cyc j) - x (cyc cc)) c) *
        (s1 * det3 (x (cyc (i + 1)) - x (cyc i)) (x (cyc (a + 1)) - x (cyc a)) (fr x c)) =
        s1 ^ 2 * ⟪fr x c, fr x c⟫ * (σ * tfY (fr x) (x (cyc j) - x (cyc cc)) c *
        tfCr (fr x) c (x (cyc (i + 1)) - x (cyc i)) (x (cyc (a + 1)) - x (cyc a))) := by
      linear_combination (σ * s1 ^ 2 * tfY (fr x) (x (cyc j) - x (cyc cc)) c) * hr
    rw [key]
    have : 0 < s1 ^ 2 := by positivity
    positivity

/-- `⟪N, x i - x j⟫` from incidence: zero, positive, negative. -/
theorem tf_N_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) {i j : Fin 7}
    (hi : i ∈ s0x_S24 t) (hj : j ∈ s0x_S24 t) : ⟪F.N t, x i - x j⟫ = 0 := by
  rw [F.inner_sub, F.zero t i hi, F.zero t j hj]; simp

theorem tf_N_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) {i j : Fin 7}
    (hi : i ∉ s0x_S24 t) (hj : j ∈ s0x_S24 t) : ⟪F.N t, x i - x j⟫ < 0 := by
  rw [F.inner_sub, F.zero t j hj]; simpa using F.neg t i hi

theorem tf_N_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) {i j : Fin 7}
    (hi : i ∈ s0x_S24 t) (hj : j ∉ s0x_S24 t) : 0 < ⟪F.N t, x i - x j⟫ := by
  rw [F.inner_sub, F.zero t i hi]; simpa using F.neg t j hj

/-- Facet normal against the axis `f c`, metric-free: three vertices `p q r` of facet `t`, an off vertex `s`. -/
theorem tf_facet_axis {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h01 : ⟪x 0 - x 1, x 2 - x 1⟫ = 0) (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ = 0)
    (h12 : ⟪x 2 - x 1, x 6 - x 1⟫ = 0) (c : Fin 3) (t : Fin 9) {p q r s : Fin 7}
    (hp : p ∈ s0x_S24 t) (hq : q ∈ s0x_S24 t) (hr : r ∈ s0x_S24 t) :
    ⟪F.N t, fr x c⟫ * tfDet (fr x) (x q - x p) (x s - x p) (x r - x p) =
      -⟪F.N t, x s - x p⟫ * ⟪fr x c, fr x c⟫ * tfCr (fr x) c (x q - x p) (x r - x p) := by
  have hort := fr_orth h01 h02 h12
  have h1 : ⟪F.N t, x q - x p⟫ = 0 := tf_N_zero F t hq hp
  have h2 : ⟪F.N t, x r - x p⟫ = 0 := tf_N_zero F t hr hp
  have key := det3_mul_inner_eq h1 h2 (w := x s - x p) (w' := fr x c)
  have hr' := tf_det3_row hort c (x q - x p) (x r - x p)
  have hd := tf_det3_dY (fr x) (x q - x p) (x s - x p) (x r - x p)
  have hd2 : det3 (x q - x p) (fr x c) (x r - x p) = -det3 (x q - x p) (x r - x p) (fr x c) := by
    simp only [det3_expand]; ring
  rw [← hd]
  calc ⟪F.N t, fr x c⟫ * (det3 (x q - x p) (x s - x p) (x r - x p) * det3 (fr x 0) (fr x 1) (fr x 2))
      = (det3 (x q - x p) (x s - x p) (x r - x p) * ⟪F.N t, fr x c⟫) * det3 (fr x 0) (fr x 1) (fr x 2) := by ring
    _ = (det3 (x q - x p) (fr x c) (x r - x p) * ⟪F.N t, x s - x p⟫) * det3 (fr x 0) (fr x 1) (fr x 2) := by rw [key]
    _ = _ := by rw [hd2]; linear_combination (-⟪F.N t, x s - x p⟫) * hr'

theorem tf_facet_axis_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h01 : ⟪x 0 - x 1, x 2 - x 1⟫ = 0) (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ = 0)
    (h12 : ⟪x 2 - x 1, x 6 - x 1⟫ = 0) (c : Fin 3) (t : Fin 9) {p q r s : Fin 7}
    (hp : p ∈ s0x_S24 t) (hq : q ∈ s0x_S24 t) (hr : r ∈ s0x_S24 t) (hs : s ∉ s0x_S24 t)
    (h : 0 < tfCr (fr x) c (x q - x p) (x r - x p) * tfDet (fr x) (x q - x p) (x s - x p) (x r - x p)) :
    0 < ⟪F.N t, fr x c⟫ := by
  have key := tf_facet_axis F h01 h02 h12 c t (s := s) hp hq hr
  have hz := tf_N_neg F t hs hp
  have hL := fr_norm_pos (Minimality.EdgeViewLink.inj_of_fac24 F) c
  have hK : 0 < -⟪F.N t, x s - x p⟫ * ⟪fr x c, fr x c⟫ := mul_pos (by linarith) hL
  have h3 : ⟪F.N t, fr x c⟫ * tfDet (fr x) (x q - x p) (x s - x p) (x r - x p) ^ 2 =
      (-⟪F.N t, x s - x p⟫ * ⟪fr x c, fr x c⟫) * (tfCr (fr x) c (x q - x p) (x r - x p) *
        tfDet (fr x) (x q - x p) (x s - x p) (x r - x p)) := by
    linear_combination (tfDet (fr x) (x q - x p) (x s - x p) (x r - x p)) * key
  by_contra hn; push Not at hn
  have := mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg (tfDet (fr x) (x q - x p) (x s - x p) (x r - x p)))
  have := mul_pos hK h
  linarith

theorem tf_facet_axis_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h01 : ⟪x 0 - x 1, x 2 - x 1⟫ = 0) (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ = 0)
    (h12 : ⟪x 2 - x 1, x 6 - x 1⟫ = 0) (c : Fin 3) (t : Fin 9) {p q r s : Fin 7}
    (hp : p ∈ s0x_S24 t) (hq : q ∈ s0x_S24 t) (hr : r ∈ s0x_S24 t) (hs : s ∉ s0x_S24 t)
    (h : tfCr (fr x) c (x q - x p) (x r - x p) * tfDet (fr x) (x q - x p) (x s - x p) (x r - x p) < 0) :
    ⟪F.N t, fr x c⟫ < 0 := by
  have key := tf_facet_axis F h01 h02 h12 c t (s := s) hp hq hr
  have hz := tf_N_neg F t hs hp
  have hL := fr_norm_pos (Minimality.EdgeViewLink.inj_of_fac24 F) c
  have hK : 0 < -⟪F.N t, x s - x p⟫ * ⟪fr x c, fr x c⟫ := mul_pos (by linarith) hL
  have h3 : ⟪F.N t, fr x c⟫ * tfDet (fr x) (x q - x p) (x s - x p) (x r - x p) ^ 2 =
      (-⟪F.N t, x s - x p⟫ * ⟪fr x c, fr x c⟫) * (tfCr (fr x) c (x q - x p) (x r - x p) *
        tfDet (fr x) (x q - x p) (x s - x p) (x r - x p)) := by
    linear_combination (tfDet (fr x) (x q - x p) (x s - x p) (x r - x p)) * key
  by_contra hn; push Not at hn
  have := mul_nonneg hn (sq_nonneg (tfDet (fr x) (x q - x p) (x s - x p) (x r - x p)))
  have := mul_pos hK (neg_pos.mpr h)
  nlinarith

/-- Lexicographic positivity from a three-way case split. -/
theorem tf_lex3 {A B C : ℝ} (h : 0 < A ∨ (A = 0 ∧ 0 < B) ∨ (A = 0 ∧ B = 0 ∧ 0 < C)) : LexPos3 A B C := by
  unfold LexPos3; tauto

theorem tf_v_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (e : Fin 3)
    (h1 : ![0, 2, 6] e ∈ s0x_S24 t) (h2 : 1 ∉ s0x_S24 t) : 0 < ⟪F.N t, fr x e⟫ := tf_N_pos F t h1 h2
theorem tf_v_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (e : Fin 3)
    (h1 : ![0, 2, 6] e ∉ s0x_S24 t) (h2 : 1 ∈ s0x_S24 t) : ⟪F.N t, fr x e⟫ < 0 := tf_N_neg F t h1 h2
theorem tf_v_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (e : Fin 3)
    (h1 : ![0, 2, 6] e ∈ s0x_S24 t) (h2 : 1 ∈ s0x_S24 t) : ⟪F.N t, fr x e⟫ = 0 := tf_N_zero F t h1 h2

-- s47899_0_0 01234/40/3- ok=1
def tfCyc_E16_01234_40_3m : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
def tfPat_E16_01234_40_3m : Fin 9 → Bool := ![true, false, true, true, false, false, true, false, false]

theorem tieFighter_T3_axis_E16_01234_40_3m {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h01 : ⟪x 0 - x 1, x 2 - x 1⟫ = 0) (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ = 0)
    (h12 : ⟪x 2 - x 1, x 6 - x 1⟫ = 0)
    (hU2_2 :  tfCr (fr x) 2 (x 2 - x 0) (x 5 - x 0) * tfDet (fr x) (x 2 - x 0) (x 1 - x 0) (x 5 - x 0) < 0)
    (hU3_2 :  tfCr (fr x) 2 (x 3 - x 0) (x 4 - x 0) * tfDet (fr x) (x 3 - x 0) (x 1 - x 0) (x 4 - x 0) < 0)
    (hU6_2 :  tfCr (fr x) 2 (x 3 - x 2) (x 5 - x 2) * tfDet (fr x) (x 3 - x 2) (x 0 - x 2) (x 5 - x 2) < 0)
    (hrows : ∀ i : ZMod 5, i ≠ 4 → ∀ j : ZMod 5, (j = i ∨ j = i + 1) → j ≠ 3 →
    0 < (-1 : ℝ) * tfY (fr x) (x (tfCyc_E16_01234_40_3m j) - x (tfCyc_E16_01234_40_3m 3)) 2 *
      tfCr (fr x) 2 (x (tfCyc_E16_01234_40_3m (i + 1)) - x (tfCyc_E16_01234_40_3m i)) (x (tfCyc_E16_01234_40_3m (4 + 1)) - x (tfCyc_E16_01234_40_3m 4))) :
    Gen.SplitAny F := by
  have hinj : Function.Injective tfCyc_E16_01234_40_3m := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  have hcyc : S0xCycOK s0x_S24 tfCyc_E16_01234_40_3m tfPat_E16_01234_40_3m := by decide
  refine tieFighter_T3_axisSplit F h01 h02 h12 2 0 1 (by decide) (by decide) (-1) 1 1 (by norm_num) (by omega) tfCyc_E16_01234_40_3m hinj tfPat_E16_01234_40_3m hcyc ?_ 4 3 (by decide) (by decide) (-1) hrows
  intro t
  fin_cases t
  · have h0 : ⟪F.N 0, fr x 2⟫ < 0 := tf_v_neg F 0 2 (by decide) (by decide)
    simp [tfPat_E16_01234_40_3m]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : ⟪F.N 1, fr x 2⟫ = 0 := tf_v_zero F 1 2 (by decide) (by decide)
    have h1 : ⟪F.N 1, fr x 0⟫ = 0 := tf_v_zero F 1 0 (by decide) (by decide)
    have h2 : ⟪F.N 1, fr x 1⟫ < 0 := tf_v_neg F 1 1 (by decide) (by decide)
    simp [tfPat_E16_01234_40_3m]
    exact tf_lex3 (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩))
  · have h0 : ⟪F.N 2, fr x 2⟫ < 0 := tf_facet_axis_neg F h01 h02 h12 2 2 (p := 0) (q := 2) (r := 5) (s := 1) (by decide) (by decide) (by decide) (by decide) hU2_2
    simp [tfPat_E16_01234_40_3m]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : ⟪F.N 3, fr x 2⟫ < 0 := tf_facet_axis_neg F h01 h02 h12 2 3 (p := 0) (q := 3) (r := 4) (s := 1) (by decide) (by decide) (by decide) (by decide) hU3_2
    simp [tfPat_E16_01234_40_3m]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : 0 < ⟪F.N 4, fr x 2⟫ := tf_v_pos F 4 2 (by decide) (by decide)
    simp [tfPat_E16_01234_40_3m]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : ⟪F.N 5, fr x 2⟫ = 0 := tf_v_zero F 5 2 (by decide) (by decide)
    have h1 : ⟪F.N 5, fr x 0⟫ < 0 := tf_v_neg F 5 0 (by decide) (by decide)
    simp [tfPat_E16_01234_40_3m]
    exact tf_lex3 (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
  · have h0 : ⟪F.N 6, fr x 2⟫ < 0 := tf_facet_axis_neg F h01 h02 h12 2 6 (p := 2) (q := 3) (r := 5) (s := 0) (by decide) (by decide) (by decide) (by decide) hU6_2
    simp [tfPat_E16_01234_40_3m]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : 0 < ⟪F.N 7, fr x 2⟫ := tf_v_pos F 7 2 (by decide) (by decide)
    simp [tfPat_E16_01234_40_3m]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : 0 < ⟪F.N 8, fr x 2⟫ := tf_v_pos F 8 2 (by decide) (by decide)
    simp [tfPat_E16_01234_40_3m]
    exact tf_lex3 (Or.inl (by linarith))

-- exact check ok=1

-- s82018_0_0 01234/23/4+ ok=1
def tfCyc_E16_01234_23_4p : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
def tfPat_E16_01234_23_4p : Fin 9 → Bool := ![true, false, true, true, false, false, true, false, false]

theorem tieFighter_T3_axis_E16_01234_23_4p {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h01 : ⟪x 0 - x 1, x 2 - x 1⟫ = 0) (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ = 0)
    (h12 : ⟪x 2 - x 1, x 6 - x 1⟫ = 0)
    (hU2_2 :  tfCr (fr x) 2 (x 2 - x 0) (x 5 - x 0) * tfDet (fr x) (x 2 - x 0) (x 1 - x 0) (x 5 - x 0) < 0)
    (hU3_2 :  tfCr (fr x) 2 (x 3 - x 0) (x 4 - x 0) * tfDet (fr x) (x 3 - x 0) (x 1 - x 0) (x 4 - x 0) < 0)
    (hU6_2 :  tfCr (fr x) 2 (x 3 - x 2) (x 5 - x 2) * tfDet (fr x) (x 3 - x 2) (x 0 - x 2) (x 5 - x 2) < 0)
    (hrows : ∀ i : ZMod 5, i ≠ 2 → ∀ j : ZMod 5, (j = i ∨ j = i + 1) → j ≠ 4 →
    0 < (1 : ℝ) * tfY (fr x) (x (tfCyc_E16_01234_23_4p j) - x (tfCyc_E16_01234_23_4p 4)) 2 *
      tfCr (fr x) 2 (x (tfCyc_E16_01234_23_4p (i + 1)) - x (tfCyc_E16_01234_23_4p i)) (x (tfCyc_E16_01234_23_4p (2 + 1)) - x (tfCyc_E16_01234_23_4p 2))) :
    Gen.SplitAny F := by
  have hinj : Function.Injective tfCyc_E16_01234_23_4p := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  have hcyc : S0xCycOK s0x_S24 tfCyc_E16_01234_23_4p tfPat_E16_01234_23_4p := by decide
  refine tieFighter_T3_axisSplit F h01 h02 h12 2 0 1 (by decide) (by decide) (-1) 1 1 (by norm_num) (by omega) tfCyc_E16_01234_23_4p hinj tfPat_E16_01234_23_4p hcyc ?_ 2 4 (by decide) (by decide) (1) hrows
  intro t
  fin_cases t
  · have h0 : ⟪F.N 0, fr x 2⟫ < 0 := tf_v_neg F 0 2 (by decide) (by decide)
    simp [tfPat_E16_01234_23_4p]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : ⟪F.N 1, fr x 2⟫ = 0 := tf_v_zero F 1 2 (by decide) (by decide)
    have h1 : ⟪F.N 1, fr x 0⟫ = 0 := tf_v_zero F 1 0 (by decide) (by decide)
    have h2 : ⟪F.N 1, fr x 1⟫ < 0 := tf_v_neg F 1 1 (by decide) (by decide)
    simp [tfPat_E16_01234_23_4p]
    exact tf_lex3 (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩))
  · have h0 : ⟪F.N 2, fr x 2⟫ < 0 := tf_facet_axis_neg F h01 h02 h12 2 2 (p := 0) (q := 2) (r := 5) (s := 1) (by decide) (by decide) (by decide) (by decide) hU2_2
    simp [tfPat_E16_01234_23_4p]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : ⟪F.N 3, fr x 2⟫ < 0 := tf_facet_axis_neg F h01 h02 h12 2 3 (p := 0) (q := 3) (r := 4) (s := 1) (by decide) (by decide) (by decide) (by decide) hU3_2
    simp [tfPat_E16_01234_23_4p]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : 0 < ⟪F.N 4, fr x 2⟫ := tf_v_pos F 4 2 (by decide) (by decide)
    simp [tfPat_E16_01234_23_4p]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : ⟪F.N 5, fr x 2⟫ = 0 := tf_v_zero F 5 2 (by decide) (by decide)
    have h1 : ⟪F.N 5, fr x 0⟫ < 0 := tf_v_neg F 5 0 (by decide) (by decide)
    simp [tfPat_E16_01234_23_4p]
    exact tf_lex3 (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
  · have h0 : ⟪F.N 6, fr x 2⟫ < 0 := tf_facet_axis_neg F h01 h02 h12 2 6 (p := 2) (q := 3) (r := 5) (s := 0) (by decide) (by decide) (by decide) (by decide) hU6_2
    simp [tfPat_E16_01234_23_4p]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : 0 < ⟪F.N 7, fr x 2⟫ := tf_v_pos F 7 2 (by decide) (by decide)
    simp [tfPat_E16_01234_23_4p]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : 0 < ⟪F.N 8, fr x 2⟫ := tf_v_pos F 8 2 (by decide) (by decide)
    simp [tfPat_E16_01234_23_4p]
    exact tf_lex3 (Or.inl (by linarith))

-- exact check ok=1

-- s8095_0_0 12346/46/3+ ok=1
def tfCyc_E01_12346_46_3p : ZMod 5 → Fin 7 := ![1, 2, 3, 4, 6]
def tfPat_E01_12346_46_3p : Fin 9 → Bool := ![false, false, false, false, false, true, false, true, true]

theorem tieFighter_T3_axis_E01_12346_46_3p {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h01 : ⟪x 0 - x 1, x 2 - x 1⟫ = 0) (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ = 0)
    (h12 : ⟪x 2 - x 1, x 6 - x 1⟫ = 0)
    (hU6_0 : 0 < tfCr (fr x) 0 (x 3 - x 2) (x 5 - x 2) * tfDet (fr x) (x 3 - x 2) (x 0 - x 2) (x 5 - x 2) )
    (hU7_0 :  tfCr (fr x) 0 (x 3 - x 2) (x 6 - x 2) * tfDet (fr x) (x 3 - x 2) (x 0 - x 2) (x 6 - x 2) < 0)
    (hU8_0 :  tfCr (fr x) 0 (x 4 - x 3) (x 6 - x 3) * tfDet (fr x) (x 4 - x 3) (x 0 - x 3) (x 6 - x 3) < 0)
    (hrows : ∀ i : ZMod 5, i ≠ 3 → ∀ j : ZMod 5, (j = i ∨ j = i + 1) → j ≠ 2 →
    0 < (1 : ℝ) * tfY (fr x) (x (tfCyc_E01_12346_46_3p j) - x (tfCyc_E01_12346_46_3p 2)) 0 *
      tfCr (fr x) 0 (x (tfCyc_E01_12346_46_3p (i + 1)) - x (tfCyc_E01_12346_46_3p i)) (x (tfCyc_E01_12346_46_3p (3 + 1)) - x (tfCyc_E01_12346_46_3p 3))) :
    Gen.SplitAny F := by
  have hinj : Function.Injective tfCyc_E01_12346_46_3p := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  have hcyc : S0xCycOK s0x_S24 tfCyc_E01_12346_46_3p tfPat_E01_12346_46_3p := by decide
  refine tieFighter_T3_axisSplit F h01 h02 h12 0 1 2 (by decide) (by decide) (-1) 1 1 (by norm_num) (by omega) tfCyc_E01_12346_46_3p hinj tfPat_E01_12346_46_3p hcyc ?_ 3 2 (by decide) (by decide) (1) hrows
  intro t
  fin_cases t
  · have h0 : ⟪F.N 0, fr x 0⟫ = 0 := tf_v_zero F 0 0 (by decide) (by decide)
    have h1 : ⟪F.N 0, fr x 1⟫ = 0 := tf_v_zero F 0 1 (by decide) (by decide)
    have h2 : ⟪F.N 0, fr x 2⟫ < 0 := tf_v_neg F 0 2 (by decide) (by decide)
    simp [tfPat_E01_12346_46_3p]
    exact tf_lex3 (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩))
  · have h0 : ⟪F.N 1, fr x 0⟫ = 0 := tf_v_zero F 1 0 (by decide) (by decide)
    have h1 : ⟪F.N 1, fr x 1⟫ < 0 := tf_v_neg F 1 1 (by decide) (by decide)
    simp [tfPat_E01_12346_46_3p]
    exact tf_lex3 (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
  · have h0 : 0 < ⟪F.N 2, fr x 0⟫ := tf_v_pos F 2 0 (by decide) (by decide)
    simp [tfPat_E01_12346_46_3p]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : 0 < ⟪F.N 3, fr x 0⟫ := tf_v_pos F 3 0 (by decide) (by decide)
    simp [tfPat_E01_12346_46_3p]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : 0 < ⟪F.N 4, fr x 0⟫ := tf_v_pos F 4 0 (by decide) (by decide)
    simp [tfPat_E01_12346_46_3p]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : ⟪F.N 5, fr x 0⟫ < 0 := tf_v_neg F 5 0 (by decide) (by decide)
    simp [tfPat_E01_12346_46_3p]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : 0 < ⟪F.N 6, fr x 0⟫ := tf_facet_axis_pos F h01 h02 h12 0 6 (p := 2) (q := 3) (r := 5) (s := 0) (by decide) (by decide) (by decide) (by decide) hU6_0
    simp [tfPat_E01_12346_46_3p]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : ⟪F.N 7, fr x 0⟫ < 0 := tf_facet_axis_neg F h01 h02 h12 0 7 (p := 2) (q := 3) (r := 6) (s := 0) (by decide) (by decide) (by decide) (by decide) hU7_0
    simp [tfPat_E01_12346_46_3p]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : ⟪F.N 8, fr x 0⟫ < 0 := tf_facet_axis_neg F h01 h02 h12 0 8 (p := 3) (q := 4) (r := 6) (s := 0) (by decide) (by decide) (by decide) (by decide) hU8_0
    simp [tfPat_E01_12346_46_3p]
    exact tf_lex3 (Or.inl (by linarith))

-- exact check ok=1

-- s12538_0_0 12346/23/4- ok=1
def tfCyc_E01_12346_23_4m : ZMod 5 → Fin 7 := ![1, 2, 3, 4, 6]
def tfPat_E01_12346_23_4m : Fin 9 → Bool := ![false, false, false, false, false, true, false, true, true]

theorem tieFighter_T3_axis_E01_12346_23_4m {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h01 : ⟪x 0 - x 1, x 2 - x 1⟫ = 0) (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ = 0)
    (h12 : ⟪x 2 - x 1, x 6 - x 1⟫ = 0)
    (hU6_0 : 0 < tfCr (fr x) 0 (x 3 - x 2) (x 5 - x 2) * tfDet (fr x) (x 3 - x 2) (x 0 - x 2) (x 5 - x 2) )
    (hU7_0 :  tfCr (fr x) 0 (x 3 - x 2) (x 6 - x 2) * tfDet (fr x) (x 3 - x 2) (x 0 - x 2) (x 6 - x 2) < 0)
    (hU8_0 :  tfCr (fr x) 0 (x 4 - x 3) (x 6 - x 3) * tfDet (fr x) (x 4 - x 3) (x 0 - x 3) (x 6 - x 3) < 0)
    (hrows : ∀ i : ZMod 5, i ≠ 1 → ∀ j : ZMod 5, (j = i ∨ j = i + 1) → j ≠ 3 →
    0 < (-1 : ℝ) * tfY (fr x) (x (tfCyc_E01_12346_23_4m j) - x (tfCyc_E01_12346_23_4m 3)) 0 *
      tfCr (fr x) 0 (x (tfCyc_E01_12346_23_4m (i + 1)) - x (tfCyc_E01_12346_23_4m i)) (x (tfCyc_E01_12346_23_4m (1 + 1)) - x (tfCyc_E01_12346_23_4m 1))) :
    Gen.SplitAny F := by
  have hinj : Function.Injective tfCyc_E01_12346_23_4m := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  have hcyc : S0xCycOK s0x_S24 tfCyc_E01_12346_23_4m tfPat_E01_12346_23_4m := by decide
  refine tieFighter_T3_axisSplit F h01 h02 h12 0 1 2 (by decide) (by decide) (-1) 1 1 (by norm_num) (by omega) tfCyc_E01_12346_23_4m hinj tfPat_E01_12346_23_4m hcyc ?_ 1 3 (by decide) (by decide) (-1) hrows
  intro t
  fin_cases t
  · have h0 : ⟪F.N 0, fr x 0⟫ = 0 := tf_v_zero F 0 0 (by decide) (by decide)
    have h1 : ⟪F.N 0, fr x 1⟫ = 0 := tf_v_zero F 0 1 (by decide) (by decide)
    have h2 : ⟪F.N 0, fr x 2⟫ < 0 := tf_v_neg F 0 2 (by decide) (by decide)
    simp [tfPat_E01_12346_23_4m]
    exact tf_lex3 (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩))
  · have h0 : ⟪F.N 1, fr x 0⟫ = 0 := tf_v_zero F 1 0 (by decide) (by decide)
    have h1 : ⟪F.N 1, fr x 1⟫ < 0 := tf_v_neg F 1 1 (by decide) (by decide)
    simp [tfPat_E01_12346_23_4m]
    exact tf_lex3 (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
  · have h0 : 0 < ⟪F.N 2, fr x 0⟫ := tf_v_pos F 2 0 (by decide) (by decide)
    simp [tfPat_E01_12346_23_4m]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : 0 < ⟪F.N 3, fr x 0⟫ := tf_v_pos F 3 0 (by decide) (by decide)
    simp [tfPat_E01_12346_23_4m]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : 0 < ⟪F.N 4, fr x 0⟫ := tf_v_pos F 4 0 (by decide) (by decide)
    simp [tfPat_E01_12346_23_4m]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : ⟪F.N 5, fr x 0⟫ < 0 := tf_v_neg F 5 0 (by decide) (by decide)
    simp [tfPat_E01_12346_23_4m]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : 0 < ⟪F.N 6, fr x 0⟫ := tf_facet_axis_pos F h01 h02 h12 0 6 (p := 2) (q := 3) (r := 5) (s := 0) (by decide) (by decide) (by decide) (by decide) hU6_0
    simp [tfPat_E01_12346_23_4m]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : ⟪F.N 7, fr x 0⟫ < 0 := tf_facet_axis_neg F h01 h02 h12 0 7 (p := 2) (q := 3) (r := 6) (s := 0) (by decide) (by decide) (by decide) (by decide) hU7_0
    simp [tfPat_E01_12346_23_4m]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : ⟪F.N 8, fr x 0⟫ < 0 := tf_facet_axis_neg F h01 h02 h12 0 8 (p := 3) (q := 4) (r := 6) (s := 0) (by decide) (by decide) (by decide) (by decide) hU8_0
    simp [tfPat_E01_12346_23_4m]
    exact tf_lex3 (Or.inl (by linarith))

-- exact check ok=1

-- s82018_0_0 01634/63/4- ok=1
def tfCyc_E12_01634_63_4m : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 4]
def tfPat_E12_01634_63_4m : Fin 9 → Bool := ![false, true, false, false, true, false, false, false, true]

theorem tieFighter_T3_axis_E12_01634_63_4m {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h01 : ⟪x 0 - x 1, x 2 - x 1⟫ = 0) (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ = 0)
    (h12 : ⟪x 2 - x 1, x 6 - x 1⟫ = 0)
    (hU3_1 : 0 < tfCr (fr x) 1 (x 3 - x 0) (x 4 - x 0) * tfDet (fr x) (x 3 - x 0) (x 1 - x 0) (x 4 - x 0) )
    (hU4_1 :  tfCr (fr x) 1 (x 4 - x 0) (x 6 - x 0) * tfDet (fr x) (x 4 - x 0) (x 1 - x 0) (x 6 - x 0) < 0)
    (hU8_1 :  tfCr (fr x) 1 (x 4 - x 3) (x 6 - x 3) * tfDet (fr x) (x 4 - x 3) (x 0 - x 3) (x 6 - x 3) < 0)
    (hrows : ∀ i : ZMod 5, i ≠ 2 → ∀ j : ZMod 5, (j = i ∨ j = i + 1) → j ≠ 4 →
    0 < (-1 : ℝ) * tfY (fr x) (x (tfCyc_E12_01634_63_4m j) - x (tfCyc_E12_01634_63_4m 4)) 1 *
      tfCr (fr x) 1 (x (tfCyc_E12_01634_63_4m (i + 1)) - x (tfCyc_E12_01634_63_4m i)) (x (tfCyc_E12_01634_63_4m (2 + 1)) - x (tfCyc_E12_01634_63_4m 2))) :
    Gen.SplitAny F := by
  have hinj : Function.Injective tfCyc_E12_01634_63_4m := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  have hcyc : S0xCycOK s0x_S24 tfCyc_E12_01634_63_4m tfPat_E12_01634_63_4m := by decide
  refine tieFighter_T3_axisSplit F h01 h02 h12 1 2 0 (by decide) (by decide) (-1) 1 1 (by norm_num) (by omega) tfCyc_E12_01634_63_4m hinj tfPat_E12_01634_63_4m hcyc ?_ 2 4 (by decide) (by decide) (-1) hrows
  intro t
  fin_cases t
  · have h0 : ⟪F.N 0, fr x 1⟫ = 0 := tf_v_zero F 0 1 (by decide) (by decide)
    have h1 : ⟪F.N 0, fr x 2⟫ < 0 := tf_v_neg F 0 2 (by decide) (by decide)
    simp [tfPat_E12_01634_63_4m]
    exact tf_lex3 (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
  · have h0 : ⟪F.N 1, fr x 1⟫ < 0 := tf_v_neg F 1 1 (by decide) (by decide)
    simp [tfPat_E12_01634_63_4m]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : 0 < ⟪F.N 2, fr x 1⟫ := tf_v_pos F 2 1 (by decide) (by decide)
    simp [tfPat_E12_01634_63_4m]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : 0 < ⟪F.N 3, fr x 1⟫ := tf_facet_axis_pos F h01 h02 h12 1 3 (p := 0) (q := 3) (r := 4) (s := 1) (by decide) (by decide) (by decide) (by decide) hU3_1
    simp [tfPat_E12_01634_63_4m]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : ⟪F.N 4, fr x 1⟫ < 0 := tf_facet_axis_neg F h01 h02 h12 1 4 (p := 0) (q := 4) (r := 6) (s := 1) (by decide) (by decide) (by decide) (by decide) hU4_1
    simp [tfPat_E12_01634_63_4m]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : ⟪F.N 5, fr x 1⟫ = 0 := tf_v_zero F 5 1 (by decide) (by decide)
    have h1 : ⟪F.N 5, fr x 2⟫ = 0 := tf_v_zero F 5 2 (by decide) (by decide)
    have h2 : ⟪F.N 5, fr x 0⟫ < 0 := tf_v_neg F 5 0 (by decide) (by decide)
    simp [tfPat_E12_01634_63_4m]
    exact tf_lex3 (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩))
  · have h0 : 0 < ⟪F.N 6, fr x 1⟫ := tf_v_pos F 6 1 (by decide) (by decide)
    simp [tfPat_E12_01634_63_4m]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : 0 < ⟪F.N 7, fr x 1⟫ := tf_v_pos F 7 1 (by decide) (by decide)
    simp [tfPat_E12_01634_63_4m]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : ⟪F.N 8, fr x 1⟫ < 0 := tf_facet_axis_neg F h01 h02 h12 1 8 (p := 3) (q := 4) (r := 6) (s := 0) (by decide) (by decide) (by decide) (by decide) hU8_1
    simp [tfPat_E12_01634_63_4m]
    exact tf_lex3 (Or.inl (by linarith))

-- exact check ok=1

-- s48603_0_0 016435/50/4+ ok=1
def tfCyc_E12_016435_50_4p : ZMod 6 → Fin 7 := ![0, 1, 6, 4, 3, 5]
def tfPat_E12_016435_50_4p : Fin 9 → Bool := ![false, true, false, true, true, false, false, false, false]

theorem tieFighter_T3_axis_E12_016435_50_4p {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h01 : ⟪x 0 - x 1, x 2 - x 1⟫ = 0) (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ = 0)
    (h12 : ⟪x 2 - x 1, x 6 - x 1⟫ = 0)
    (hU3_1 :  tfCr (fr x) 1 (x 3 - x 0) (x 4 - x 0) * tfDet (fr x) (x 3 - x 0) (x 1 - x 0) (x 4 - x 0) < 0)
    (hU4_1 :  tfCr (fr x) 1 (x 4 - x 0) (x 6 - x 0) * tfDet (fr x) (x 4 - x 0) (x 1 - x 0) (x 6 - x 0) < 0)
    (hU8_1 : 0 < tfCr (fr x) 1 (x 4 - x 3) (x 6 - x 3) * tfDet (fr x) (x 4 - x 3) (x 0 - x 3) (x 6 - x 3) )
    (hrows : ∀ i : ZMod 6, i ≠ 5 → ∀ j : ZMod 6, (j = i ∨ j = i + 1) → j ≠ 3 →
    0 < (1 : ℝ) * tfY (fr x) (x (tfCyc_E12_016435_50_4p j) - x (tfCyc_E12_016435_50_4p 3)) 1 *
      tfCr (fr x) 1 (x (tfCyc_E12_016435_50_4p (i + 1)) - x (tfCyc_E12_016435_50_4p i)) (x (tfCyc_E12_016435_50_4p (5 + 1)) - x (tfCyc_E12_016435_50_4p 5))) :
    Gen.SplitAny F := by
  have hinj : Function.Injective tfCyc_E12_016435_50_4p := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  have hcyc : S0xCycOK s0x_S24 tfCyc_E12_016435_50_4p tfPat_E12_016435_50_4p := by decide
  refine tieFighter_T3_axisSplit F h01 h02 h12 1 2 0 (by decide) (by decide) (-1) 1 1 (by norm_num) (by omega) tfCyc_E12_016435_50_4p hinj tfPat_E12_016435_50_4p hcyc ?_ 5 3 (by decide) (by decide) (1) hrows
  intro t
  fin_cases t
  · have h0 : ⟪F.N 0, fr x 1⟫ = 0 := tf_v_zero F 0 1 (by decide) (by decide)
    have h1 : ⟪F.N 0, fr x 2⟫ < 0 := tf_v_neg F 0 2 (by decide) (by decide)
    simp [tfPat_E12_016435_50_4p]
    exact tf_lex3 (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
  · have h0 : ⟪F.N 1, fr x 1⟫ < 0 := tf_v_neg F 1 1 (by decide) (by decide)
    simp [tfPat_E12_016435_50_4p]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : 0 < ⟪F.N 2, fr x 1⟫ := tf_v_pos F 2 1 (by decide) (by decide)
    simp [tfPat_E12_016435_50_4p]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : ⟪F.N 3, fr x 1⟫ < 0 := tf_facet_axis_neg F h01 h02 h12 1 3 (p := 0) (q := 3) (r := 4) (s := 1) (by decide) (by decide) (by decide) (by decide) hU3_1
    simp [tfPat_E12_016435_50_4p]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : ⟪F.N 4, fr x 1⟫ < 0 := tf_facet_axis_neg F h01 h02 h12 1 4 (p := 0) (q := 4) (r := 6) (s := 1) (by decide) (by decide) (by decide) (by decide) hU4_1
    simp [tfPat_E12_016435_50_4p]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : ⟪F.N 5, fr x 1⟫ = 0 := tf_v_zero F 5 1 (by decide) (by decide)
    have h1 : ⟪F.N 5, fr x 2⟫ = 0 := tf_v_zero F 5 2 (by decide) (by decide)
    have h2 : ⟪F.N 5, fr x 0⟫ < 0 := tf_v_neg F 5 0 (by decide) (by decide)
    simp [tfPat_E12_016435_50_4p]
    exact tf_lex3 (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩))
  · have h0 : 0 < ⟪F.N 6, fr x 1⟫ := tf_v_pos F 6 1 (by decide) (by decide)
    simp [tfPat_E12_016435_50_4p]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : 0 < ⟪F.N 7, fr x 1⟫ := tf_v_pos F 7 1 (by decide) (by decide)
    simp [tfPat_E12_016435_50_4p]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : 0 < ⟪F.N 8, fr x 1⟫ := tf_facet_axis_pos F h01 h02 h12 1 8 (p := 3) (q := 4) (r := 6) (s := 0) (by decide) (by decide) (by decide) (by decide) hU8_1
    simp [tfPat_E12_016435_50_4p]
    exact tf_lex3 (Or.inl (by linarith))

-- exact check ok=1

-- s12538_0_0 01235/23/5+ ok=1
def tfCyc_E16_01235_23_5p : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 5]
def tfPat_E16_01235_23_5p : Fin 9 → Bool := ![true, false, true, false, false, false, true, false, false]

theorem tieFighter_T3_axis_E16_01235_23_5p {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h01 : ⟪x 0 - x 1, x 2 - x 1⟫ = 0) (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ = 0)
    (h12 : ⟪x 2 - x 1, x 6 - x 1⟫ = 0)
    (hU2_2 :  tfCr (fr x) 2 (x 2 - x 0) (x 5 - x 0) * tfDet (fr x) (x 2 - x 0) (x 1 - x 0) (x 5 - x 0) < 0)
    (hU3_2 : 0 < tfCr (fr x) 2 (x 3 - x 0) (x 4 - x 0) * tfDet (fr x) (x 3 - x 0) (x 1 - x 0) (x 4 - x 0) )
    (hU6_2 :  tfCr (fr x) 2 (x 3 - x 2) (x 5 - x 2) * tfDet (fr x) (x 3 - x 2) (x 0 - x 2) (x 5 - x 2) < 0)
    (hrows : ∀ i : ZMod 5, i ≠ 2 → ∀ j : ZMod 5, (j = i ∨ j = i + 1) → j ≠ 4 →
    0 < (1 : ℝ) * tfY (fr x) (x (tfCyc_E16_01235_23_5p j) - x (tfCyc_E16_01235_23_5p 4)) 2 *
      tfCr (fr x) 2 (x (tfCyc_E16_01235_23_5p (i + 1)) - x (tfCyc_E16_01235_23_5p i)) (x (tfCyc_E16_01235_23_5p (2 + 1)) - x (tfCyc_E16_01235_23_5p 2))) :
    Gen.SplitAny F := by
  have hinj : Function.Injective tfCyc_E16_01235_23_5p := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  have hcyc : S0xCycOK s0x_S24 tfCyc_E16_01235_23_5p tfPat_E16_01235_23_5p := by decide
  refine tieFighter_T3_axisSplit F h01 h02 h12 2 0 1 (by decide) (by decide) (-1) 1 1 (by norm_num) (by omega) tfCyc_E16_01235_23_5p hinj tfPat_E16_01235_23_5p hcyc ?_ 2 4 (by decide) (by decide) (1) hrows
  intro t
  fin_cases t
  · have h0 : ⟪F.N 0, fr x 2⟫ < 0 := tf_v_neg F 0 2 (by decide) (by decide)
    simp [tfPat_E16_01235_23_5p]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : ⟪F.N 1, fr x 2⟫ = 0 := tf_v_zero F 1 2 (by decide) (by decide)
    have h1 : ⟪F.N 1, fr x 0⟫ = 0 := tf_v_zero F 1 0 (by decide) (by decide)
    have h2 : ⟪F.N 1, fr x 1⟫ < 0 := tf_v_neg F 1 1 (by decide) (by decide)
    simp [tfPat_E16_01235_23_5p]
    exact tf_lex3 (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩))
  · have h0 : ⟪F.N 2, fr x 2⟫ < 0 := tf_facet_axis_neg F h01 h02 h12 2 2 (p := 0) (q := 2) (r := 5) (s := 1) (by decide) (by decide) (by decide) (by decide) hU2_2
    simp [tfPat_E16_01235_23_5p]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : 0 < ⟪F.N 3, fr x 2⟫ := tf_facet_axis_pos F h01 h02 h12 2 3 (p := 0) (q := 3) (r := 4) (s := 1) (by decide) (by decide) (by decide) (by decide) hU3_2
    simp [tfPat_E16_01235_23_5p]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : 0 < ⟪F.N 4, fr x 2⟫ := tf_v_pos F 4 2 (by decide) (by decide)
    simp [tfPat_E16_01235_23_5p]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : ⟪F.N 5, fr x 2⟫ = 0 := tf_v_zero F 5 2 (by decide) (by decide)
    have h1 : ⟪F.N 5, fr x 0⟫ < 0 := tf_v_neg F 5 0 (by decide) (by decide)
    simp [tfPat_E16_01235_23_5p]
    exact tf_lex3 (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
  · have h0 : ⟪F.N 6, fr x 2⟫ < 0 := tf_facet_axis_neg F h01 h02 h12 2 6 (p := 2) (q := 3) (r := 5) (s := 0) (by decide) (by decide) (by decide) (by decide) hU6_2
    simp [tfPat_E16_01235_23_5p]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : 0 < ⟪F.N 7, fr x 2⟫ := tf_v_pos F 7 2 (by decide) (by decide)
    simp [tfPat_E16_01235_23_5p]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : 0 < ⟪F.N 8, fr x 2⟫ := tf_v_pos F 8 2 (by decide) (by decide)
    simp [tfPat_E16_01235_23_5p]
    exact tf_lex3 (Or.inl (by linarith))

-- exact check ok=1

-- s8687_0_0 125346/25/4- ok=1
def tfCyc_E01_125346_25_4m : ZMod 6 → Fin 7 := ![1, 2, 5, 3, 4, 6]
def tfPat_E01_125346_25_4m : Fin 9 → Bool := ![false, false, false, false, false, true, true, true, true]

theorem tieFighter_T3_axis_E01_125346_25_4m {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h01 : ⟪x 0 - x 1, x 2 - x 1⟫ = 0) (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ = 0)
    (h12 : ⟪x 2 - x 1, x 6 - x 1⟫ = 0)
    (hU6_0 :  tfCr (fr x) 0 (x 3 - x 2) (x 5 - x 2) * tfDet (fr x) (x 3 - x 2) (x 0 - x 2) (x 5 - x 2) < 0)
    (hU7_0 :  tfCr (fr x) 0 (x 3 - x 2) (x 6 - x 2) * tfDet (fr x) (x 3 - x 2) (x 0 - x 2) (x 6 - x 2) < 0)
    (hU8_0 :  tfCr (fr x) 0 (x 4 - x 3) (x 6 - x 3) * tfDet (fr x) (x 4 - x 3) (x 0 - x 3) (x 6 - x 3) < 0)
    (hrows : ∀ i : ZMod 6, i ≠ 1 → ∀ j : ZMod 6, (j = i ∨ j = i + 1) → j ≠ 4 →
    0 < (-1 : ℝ) * tfY (fr x) (x (tfCyc_E01_125346_25_4m j) - x (tfCyc_E01_125346_25_4m 4)) 0 *
      tfCr (fr x) 0 (x (tfCyc_E01_125346_25_4m (i + 1)) - x (tfCyc_E01_125346_25_4m i)) (x (tfCyc_E01_125346_25_4m (1 + 1)) - x (tfCyc_E01_125346_25_4m 1))) :
    Gen.SplitAny F := by
  have hinj : Function.Injective tfCyc_E01_125346_25_4m := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  have hcyc : S0xCycOK s0x_S24 tfCyc_E01_125346_25_4m tfPat_E01_125346_25_4m := by decide
  refine tieFighter_T3_axisSplit F h01 h02 h12 0 1 2 (by decide) (by decide) (-1) 1 1 (by norm_num) (by omega) tfCyc_E01_125346_25_4m hinj tfPat_E01_125346_25_4m hcyc ?_ 1 4 (by decide) (by decide) (-1) hrows
  intro t
  fin_cases t
  · have h0 : ⟪F.N 0, fr x 0⟫ = 0 := tf_v_zero F 0 0 (by decide) (by decide)
    have h1 : ⟪F.N 0, fr x 1⟫ = 0 := tf_v_zero F 0 1 (by decide) (by decide)
    have h2 : ⟪F.N 0, fr x 2⟫ < 0 := tf_v_neg F 0 2 (by decide) (by decide)
    simp [tfPat_E01_125346_25_4m]
    exact tf_lex3 (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩))
  · have h0 : ⟪F.N 1, fr x 0⟫ = 0 := tf_v_zero F 1 0 (by decide) (by decide)
    have h1 : ⟪F.N 1, fr x 1⟫ < 0 := tf_v_neg F 1 1 (by decide) (by decide)
    simp [tfPat_E01_125346_25_4m]
    exact tf_lex3 (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
  · have h0 : 0 < ⟪F.N 2, fr x 0⟫ := tf_v_pos F 2 0 (by decide) (by decide)
    simp [tfPat_E01_125346_25_4m]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : 0 < ⟪F.N 3, fr x 0⟫ := tf_v_pos F 3 0 (by decide) (by decide)
    simp [tfPat_E01_125346_25_4m]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : 0 < ⟪F.N 4, fr x 0⟫ := tf_v_pos F 4 0 (by decide) (by decide)
    simp [tfPat_E01_125346_25_4m]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : ⟪F.N 5, fr x 0⟫ < 0 := tf_v_neg F 5 0 (by decide) (by decide)
    simp [tfPat_E01_125346_25_4m]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : ⟪F.N 6, fr x 0⟫ < 0 := tf_facet_axis_neg F h01 h02 h12 0 6 (p := 2) (q := 3) (r := 5) (s := 0) (by decide) (by decide) (by decide) (by decide) hU6_0
    simp [tfPat_E01_125346_25_4m]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : ⟪F.N 7, fr x 0⟫ < 0 := tf_facet_axis_neg F h01 h02 h12 0 7 (p := 2) (q := 3) (r := 6) (s := 0) (by decide) (by decide) (by decide) (by decide) hU7_0
    simp [tfPat_E01_125346_25_4m]
    exact tf_lex3 (Or.inl (by linarith))
  · have h0 : ⟪F.N 8, fr x 0⟫ < 0 := tf_facet_axis_neg F h01 h02 h12 0 8 (p := 3) (q := 4) (r := 6) (s := 0) (by decide) (by decide) (by decide) (by decide) hU8_0
    simp [tfPat_E01_125346_25_4m]
    exact tf_lex3 (Or.inl (by linarith))

-- exact check ok=1


end Minimality.T24.TieFighter
