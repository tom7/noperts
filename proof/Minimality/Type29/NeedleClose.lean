module

public import Minimality.Type29.NeedleRows
public import Minimality.Type29.NeedleG10B
public import Minimality.Type29.NeedleCornerA
public import Minimality.Type29.NeedleSharp

@[expose] public section

set_option autoImplicit false

/-!
# Type 29: a needle has an inward motion

The regions are `28 ≤ a` (both signs of `1 - k`) and `22.4 ≤ a`, `1 ≤ k`. From the rows of a solid in normal form we get
`NeedleBounds`, then `ConeBounds`, then every corner condition of `hasInwardMotion_of_cones` except the one at `A`,
and that one is `NeedleBounds.cone_A`.
-/

open scoped RealInnerProductSpace
open Finset

namespace Minimality.H29.NeedleMotion

variable {x : Fin 7 → ℝ³}

/-- The corner condition at `A` for the parameters `lam ^ 2 = 0.36 w`, `sig r = tau w`, `mu lam = sig + h r N / 10`. -/
def CornerA (N : NF29 x) : Prop :=
  ∀ lam mu sig : ℝ, 0 < lam → lam ^ 2 = 9 / 25 * cw N →
    sig * cr N = tauOf (cN N) (cM N) (cL N) (cl N) (cr N) (cq N) N.h2 * cw N →
    mu * lam = sig + N.h0 * cr N * cN N / 10 →
    Cone (cN N) (cM N) (cL N) lam (tauOf (cN N) (cM N) (cL N) (cl N) (cr N) (cq N) N.h2) mu sig
      (-cq N) N.h2 (cη N) (cl N) 0 (cν N) (-N.h0) N.h0 (cz N)

/-- The bounds of a needle give the corner condition at `A`. -/
theorem cornerA_of_needleBounds (N : NF29 x) {t : ℝ}
    (B : NeedleBounds (cN N) (cM N) (cL N) (cl N) (cr N) (cq N) N.h0 N.h2 (cw N) t (cν N) (cη N) (cz N) (cy N)) :
    CornerA N := B.cone_A

/-! ### Scalar lemmas -/

/-- For `1 ≤ k` the row `F·F ≤ k F·P` shows that `q` is at most a little more than `k M / N`. -/
theorem q_le_of_row {N M l r q k w x ν η z y : ℝ} (hN : 0 < N) (hM : 0 < M) (hMN : M ≤ N) (hl : 0 < l)
    (hl1 : l ≤ 79 / 1000 * r) (hr : 3067 / 10000 ≤ r) (hr1 : r ≤ 1) (hk1 : 1 ≤ k) (hk : k ≤ 1038 / 1000) (hq : 0 ≤ q)
    (hlq : l + q ≤ k) (hw : 0 < w) (hw1 : w ≤ 447 / 10000) (hx : 0 < x) (hrx : r * x ≤ w) (hν : -(79 / 1000) ≤ ν)
    (hη : η = k * w - (l + q) * x + ν) (hy : y ≤ w) (hz : z ≤ 1)
    (hMg : (1 - y) * w ≤ (l + r) * M) (hOA : (k - q) * M ≤ (z - η) * w)
    (hF : (l + q) * (N + x ^ 2) ≤ k * (M + x * w)) : q * N ≤ k * M + 79 / 1000 * r * N := by
  have ha : 0 < l + r := by linarith
  -- `0.0699 w ≤ 0.079 r N`
  have h1 : 699 / 10000 * w ≤ 79 / 1000 * r * N := by
    have g1 := mul_le_mul_of_nonneg_right (show 9553 / 10000 ≤ 1 - y by linarith) hw.le
    have g2 : (l + r) * M ≤ 1079 / 1000 * r * N := mul_le_mul (by linarith) hMN hM.le (by linarith)
    linarith
  have h2 : x * (k * w - (l + q) * x) ≤ 699 / 10000 * w := by
    rcases le_total (18 / 100) (l + q) with hm | hm
    · have hm0 : 0 < l + q := by linarith
      refine le_of_mul_le_mul_left ?_ hm0
      have g1 : (k * w) ^ 2 ≤ 1078 / 1000 * (447 / 10000 * w) := by
        have e1 : k ^ 2 ≤ 1078 / 1000 := by nlinarith
        have e2 := mul_le_mul_of_nonneg_right hw1 hw.le
        have := mul_le_mul e1 (show w ^ 2 ≤ 447 / 10000 * w by linarith) (sq_nonneg w) (by norm_num)
        linarith
      have g2 := mul_le_mul_of_nonneg_right hm hw.le
      have g3 := sq_nonneg (k * w - 2 * ((l + q) * x))
      have g4 : (l + q) * (x * (k * w - (l + q) * x)) = (k * w) ^ 2 / 4 - (k * w - 2 * ((l + q) * x)) ^ 2 / 4 := by ring
      rw [g4]
      linarith
    · have hxw : x ≤ 1000 / 306 * w := by
        have := mul_le_mul_of_nonneg_right hr hx.le; linarith
      have g1 : (l + q) * x ≤ k * w := by
        have := mul_le_mul_of_nonneg_right hm hx.le
        have := mul_le_mul_of_nonneg_right hk1 hw.le
        linarith
      have g2 : k - q ≤ (l + r) * (113 / 100) := by
        refine le_of_mul_le_mul_right ?_ hw
        have e1 := mul_le_mul_of_nonneg_left hMg (show 0 ≤ k - q by linarith)
        have e2 := mul_le_mul_of_nonneg_left hOA ha.le
        have e3 := mul_le_mul_of_nonneg_left (show z - η ≤ 1079 / 1000 by linarith) (mul_pos ha hw).le
        have e4 := mul_le_mul_of_nonneg_left (show 9553 / 10000 ≤ 1 - y by linarith)
          (mul_nonneg (show 0 ≤ k - q by linarith) hw.le)
        have e5 := mul_pos ha hw
        linarith
      have g3 : 67 / 100 ≤ r := by linarith
      have g4 : 67 / 100 * x ≤ w := (mul_le_mul_of_nonneg_right g3 hx.le).trans hrx
      have g5 : k * w * x ≤ 1038 / 1000 * (447 / 10000) * x :=
        mul_le_mul_of_nonneg_right (mul_le_mul hk hw1 hw.le (by norm_num)) hx.le
      have g6 : 0 ≤ (l + q) * x ^ 2 := by positivity
      linarith
  have h3 := mul_pos hl hN
  linarith

section
variable {N : NF29 x}

/-- `F·F ≤ k F·P` in coordinates. -/
theorem row_F (R : NeedleRows N)
    (hF : ⟪(1 + -N.a2 - N.h2) • (x 4 - x 1) + (-N.b2) • (x 5 - x 1), (1 + -N.a2 - N.h2) • (x 4 - x 1) + (-N.b2) • (x 5 - x 1)⟫ ≤
      N.h2 * ⟪(1 + -N.a2 - N.h2) • (x 4 - x 1) + (-N.b2) • (x 5 - x 1), x 3 - x 4⟫) :
    (cl N + cq N) * (cN N + cx N ^ 2) ≤ N.h2 * (cM N + cx N * cw N) := by
  have hg := cg_pos R
  have h1 : (1 + -N.a2 - N.h2) * (-N.b2 / (1 + -N.a2 - N.h2)) = -N.b2 := mul_div_cancel₀ _ hg.ne'
  have h2 : (1 + -N.a2 - N.h2) * cν N + -N.b2 = (cl N + cq N) * cx N := by
    rw [cl_add_cq N]; linear_combination -(1 + -N.a2 - N.h2) * cl_cx R - h1
  have e : (1 + -N.a2 - N.h2) • (x 4 - x 1) + (-N.b2) • (x 5 - x 1) =
      (cl N + cq N) • cB N + (0 : ℝ) • cH N + ((cl N + cq N) * cx N) • (x 5 - x 1) := by
    rw [← h2, cl_add_cq N]; nth_rewrite 1 [vX N R.hah]; module
  rw [e, vP N, inner_comb, inner_comb] at hF
  have hG := cYY_pos N
  have hm : 0 < cl N + cq N := add_pos (cl_pos N R.hah) (cq_pos R)
  refine le_of_mul_le_mul_left ?_ (mul_pos hm hG)
  linarith

/-- The row `K ≤ h s`: `k - q ≤ l + r`, strictly. -/
theorem kq_lt (R : NeedleRows N) (hSZ : N.h2 * -N.a0 - N.h0 * -N.a2 < N.h0 * N.s) :
    N.h2 - cl N - cq N < cr N := by
  have h1 := mul_lt_mul_of_pos_left hSZ (cl_pos N R.hah)
  have h2 := cl_mul_a R
  have h3 : N.h0 * (N.h2 - cl N - cq N) < N.h0 * cr N := by
    unfold cq cr; linear_combination h1 - N.h2 * h2
  exact lt_of_mul_lt_mul_left h3 N.hh0.le

/-- The far row for `1 ≤ k`, in coordinates; `p = 1 - δ`. -/
theorem row_far (R : NeedleRows N)
    (hFar : ((1 + -N.a2 - N.h2) * (N.h2 * N.b0 + N.h0 * -N.b2) + -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2)) *
        (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) ≤
      (-N.a0 - N.h0) * ((1 + -N.a2 - N.h2) * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)) +
        -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2))) :
    N.h2 * (1 - (N.h2 - cl N - cq N) * (N.b0 + (-N.a0 - N.h0) / (1 + -N.a2 - N.h2) * -N.b2)) ≤
      N.h0 * (1 + (N.h2 - cl N - cq N) * (-N.b2 / (1 + -N.a2 - N.h2))) := by
  have hg := cg_pos R
  have hah := sub_pos.2 R.hah
  obtain ⟨f, hf⟩ : ∃ f, f = -N.b2 / (1 + -N.a2 - N.h2) := ⟨_, rfl⟩
  have he : -N.b2 = (1 + -N.a2 - N.h2) * f := by rw [hf, mul_div_cancel₀ _ hg.ne']
  have e1 : (-N.a0 - N.h0) / (1 + -N.a2 - N.h2) * -N.b2 = (-N.a0 - N.h0) * f := by rw [hf]; ring
  have hla := cl_mul' R
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = N.h2 - cl N - cq N := ⟨_, rfl⟩
  have e2 : (-N.a0 - N.h0) * (1 - σ) = N.h0 * -N.a2 + -N.a0 * (1 - N.h2) := by
    rw [hσ]; unfold cq; linear_combination (1 + -N.a2 - N.h2) * hla
  rw [← hf, e1, ← hσ]
  rw [← e2, he] at hFar
  refine le_of_mul_le_mul_left ?_ (mul_pos hah hg)
  linear_combination hFar

/-- For `1 ≤ k` the point `O` is not close to `Y`. -/
theorem h_ge_of_one_le (R : NeedleRows N) (hb0 : 0 < N.b0) (hk1 : 1 ≤ N.h2) (hr1 : cr N < 1)
    (hl : cl N ≤ 79 / 1000 * cr N) (hw : cw N ≤ 447 / 10000) (hν : cν N ≤ 0) (hy : 0 ≤ cy N)
    (hSZ : N.h2 - cl N - cq N < cr N)
    (hFar : N.h2 * (1 - (N.h2 - cl N - cq N) * (N.b0 + (-N.a0 - N.h0) / (1 + -N.a2 - N.h2) * -N.b2)) ≤
      N.h0 * (1 + (N.h2 - cl N - cq N) * (-N.b2 / (1 + -N.a2 - N.h2)))) : 45 / 100 < N.h0 := by
  have hr := cr_pos R
  have hl0 := cl_pos N R.hah
  have hw0 := cw_pos R hr1
  have hx0 : 0 < cx N := hw0.trans_le (row_YT R)
  have hM := crN_le_M R hν (by linarith)
  have hg := cg_pos R
  obtain ⟨f, hf⟩ : ∃ f, f = -N.b2 / (1 + -N.a2 - N.h2) := ⟨_, rfl⟩
  have hf0 : 0 < f := by rw [hf]; exact div_pos R.he hg
  have e1 : (-N.a0 - N.h0) / (1 + -N.a2 - N.h2) * -N.b2 = (-N.a0 - N.h0) * f := by rw [hf]; ring
  have hδ := R.hδ
  rw [e1] at hFar hδ
  rw [← hf] at hFar
  have hfr : (N.s - 1) * f < N.t := by rw [hf]; exact J_pos R
  have hs1 : 0 < N.s - 1 := sub_pos.2 R.hs
  have ecr : cr N = (N.s - 1) * cl N := rfl
  have hE : cl N / cr N * ((N.s - 1) * f) = f := by rw [ecr]; field_simp
  have hNN : 0 < cN N := (cM_pos R hr1 hν (by linarith)).trans_le (cM_le_cN R hr1)
  refine h_lower_of_one_le (N := cr N ^ 2 * cN N) (D := cr N * cM N) (R := 1 / cr N) (ep := cl N / cr N) (h := N.h0)
    (k := N.h2) (u := (cl N + cq N) / cr N) (w := cw N) (x := cr N * cx N)
    (p := N.b0 + (-N.a0 - N.h0) * f) (E := (N.s - 1) * f) (ρ := (N.h2 - cl N - cq N) / cr N)
    (by field_simp; ring) hk1 ((one_lt_div hr).2 hr1) N.hh0 (div_pos (by linarith [lq_lt R]) hr)
    ((div_lt_one hr).2 hSZ) ?_ ?_ hw0 ?_ (mul_pos hr hx0) ?_ ?_ (by linarith) (mul_pos hs1 hf0)
    (by linarith [R.ht1]) (div_pos hl0 hr) ((div_le_iff₀ hr).2 hl) ?_ ?_
  · have := mul_le_mul_of_nonneg_left hM hr.le; linarith
  · have h1 := crN_le R hν (by linarith)
    have h2 := mul_nonneg hy hw0.le
    have h3 := mul_pos (mul_pos hr hl0) hNN
    linarith
  · rw [one_div, inv_mul_cancel_left₀ hr.ne']; exact row_YT R
  · linarith [y_gt R, row_UY R]
  · have := mul_pos (sub_pos.2 R.hah) hf0; linarith
  · rw [hE]
    refine le_of_mul_le_mul_left ?_ hr
    have a1 : cr N * (N.h2 * (1 / cr N - (N.h2 - cl N - cq N) / cr N * (N.b0 + (-N.a0 - N.h0) * f))) =
        N.h2 * (1 - (N.h2 - cl N - cq N) * (N.b0 + (-N.a0 - N.h0) * f)) := by field_simp
    have a2 : cr N * (N.h0 * (1 / cr N + (N.h2 - cl N - cq N) / cr N * f)) =
        N.h0 * (1 + (N.h2 - cl N - cq N) * f) := by field_simp
    rw [a1, a2]; exact hFar
  · rw [hE]
    have hAZ := row_AZ R
    have hzz := one_sub_z R
    rw [e1] at hzz
    have hηη := η_eq' R
    have hlx := cl_cx R
    rw [← hf] at hlx
    have a1 : (cl N + cq N) / cr N * (cr N * cx N) = (cl N + cq N) * cx N := by field_simp
    have a2 : cr N * cx N * ((N.h2 - cl N - cq N) / cr N + cl N / cr N) = (N.h2 - cq N) * cx N := by field_simp; ring
    have a3 : ((N.h2 - cl N - cq N) / cr N + cl N / cr N) *
        ((cl N + cq N) / cr N * (cr N ^ 2 * cN N) - (N.h2 - 1) * (cr N * cM N)) =
        (N.h2 - cq N) * ((cl N + cq N) * cN N - (N.h2 - 1) * cM N) := by field_simp; ring
    have b1 : N.h2 * cz N - N.h0 * cη N = N.h2 * (N.b0 + (-N.a0 - N.h0) * f) - N.h0 * ((N.h2 - cq N) * cx N) + N.h0 * f := by
      linear_combination -N.h2 * hzz - N.h0 * hηη + N.h0 * hlx
    rw [a1, mul_assoc N.h0 (cr N * cx N), a2, mul_assoc N.h0 (_ + _), a3, ← b1]
    linarith

/-! ### The regions -/

/-- **The bounds of the corners give the motion.** -/
theorem hasInwardMotion_of_sharp (hah : N.h0 < -N.a0) {t : ℝ}
    (B : NeedleBounds (cN N) (cM N) (cL N) (cl N) (cr N) (cq N) N.h0 N.h2 (cw N) t (cν N) (cη N) (cz N) (cy N))
    (S : Sharp (cN N) (cM N) (cl N) (cr N) (cq N) N.h0 N.h2 (cw N) (cz N)) :
    HasInwardMotion (univ.image x) :=
  hasInwardMotion_of_coneBounds N hah (coneBounds_of_needleBounds B S) (cornerA_of_needleBounds N B)

/-- **The case `1 ≤ k`**, for `28 ≤ a` with `R < 3.26` and for `22.4 ≤ a` with `R < 2.2`; here `R = 1 / r`. -/
theorem hasInwardMotion_of_one_le (R : NeedleRows N) (hb0 : 0 < N.b0) (hk1 : 1 ≤ N.h2) (hk : N.h2 ≤ 1038 / 1000)
    (hν : cν N ≤ 0) (hr1 : cr N < 1) (hl : cl N ≤ 79 / 1000 * cr N) (hw : cw N ≤ 1 / -N.a0)
    (hreg : (28 ≤ -N.a0 ∧ 3067 / 10000 ≤ cr N) ∨ (224 / 10 ≤ -N.a0 ∧ 4545 / 10000 ≤ cr N))
    (hSZ : N.h2 * -N.a0 - N.h0 * -N.a2 < N.h0 * N.s) (hAK : -N.a0 * (N.h2 - 1) < N.h2 * (1 - N.h0))
    (hFar : ((1 + -N.a2 - N.h2) * (N.h2 * N.b0 + N.h0 * -N.b2) + -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2)) *
        (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) ≤
      (-N.a0 - N.h0) * ((1 + -N.a2 - N.h2) * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)) +
        -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2)))
    (hF : ⟪(1 + -N.a2 - N.h2) • (x 4 - x 1) + (-N.b2) • (x 5 - x 1), (1 + -N.a2 - N.h2) • (x 4 - x 1) + (-N.b2) • (x 5 - x 1)⟫ ≤
      N.h2 * ⟪(1 + -N.a2 - N.h2) • (x 4 - x 1) + (-N.b2) • (x 5 - x 1), x 3 - x 4⟫) : HasInwardMotion (univ.image x) := by
  have ha : 224 / 10 ≤ -N.a0 := by rcases hreg with h | h <;> linarith
  have hr0 : 3067 / 10000 ≤ cr N := by rcases hreg with h | h <;> linarith
  have hw1 : cw N ≤ 447 / 10000 := by
    refine hw.trans ((div_le_iff₀ (by linarith)).2 (by linarith))
  have hl0 := cl_pos N R.hah
  have hw0 := cw_pos R hr1
  have hx0 : 0 < cx N := hw0.trans_le (row_YT R)
  have hl47 : cl N ≤ 47 / 1000 := by
    have h1 := cl_mul' R
    have h2 := mul_le_mul_of_nonneg_left (show 214 / 10 ≤ -N.a0 - N.h0 by linarith [R.hh1]) hl0.le
    linarith [R.hh1]
  have hM := cM_pos R hr1 hν (by linarith)
  have hMN := cM_le_cN R hr1
  have hNN := hM.trans_le hMN
  have hML := cM_le_cL R hr1
  have hrx : cr N * cx N ≤ cw N := by linarith [y_gt R, row_UY R]
  have hf1 : -N.b2 / (1 + -N.a2 - N.h2) ≤ 79 / 1000 := by
    have h1 : (N.s - 1) * (-N.b2 / (1 + -N.a2 - N.h2)) ≤ 1 := by linarith [J_pos R, R.ht1]
    have h2 := mul_le_mul_of_nonneg_left h1 hl0.le
    have h3 : cr N * (-N.b2 / (1 + -N.a2 - N.h2)) ≤ cr N * (79 / 1000) := by
      have : cr N = (N.s - 1) * cl N := rfl
      calc cr N * (-N.b2 / (1 + -N.a2 - N.h2)) = cl N * ((N.s - 1) * (-N.b2 / (1 + -N.a2 - N.h2))) := by rw [this]; ring
        _ ≤ _ := by linarith
    exact le_of_mul_le_mul_left h3 (cr_pos R)
  have hν1 : -(79 / 1000) ≤ cν N := by
    have := mul_pos hl0 hx0; linarith [cl_cx R]
  have hOA := row_OA R
  have hOA' : (N.h2 - cq N) * cM N ≤ (cz N - cη N) * cw N := by
    have := mul_nonneg (sub_nonneg.2 R.hhk.le) (sub_nonneg.2 hML); linarith
  have hq : cq N * cN N ≤ N.h2 * cM N + 79 / 1000 * cr N * cN N :=
    q_le_of_row hNN hM hMN hl0 hl hr0 hr1.le hk1 hk (cq_pos R).le (lq_lt R).le hw0 hw1 hx0 hrx hν1 (η_eq' R)
      (by linarith [row_UY R]) (cz_lt R).le (row_CP R) hOA' (row_F R hF)
  have hy : 0 ≤ cy N :=
    y_nonneg_of_rows hNN hw0 hM hMN hML hl0 hr0 hk (lq_lt R).le R.hhk.le (row_YT R)
      (by
        have := mul_le_mul_of_nonneg_left (row_YT R) (add_pos hl0 (cq_pos R)).le
        linarith [η_eq' R]) (y_gt R) (cz_lt R).le (row_BC R) (row_CP R) (row_AC R) hq hOA
  have hh := h_ge_of_one_le R hb0 hk1 hr1 hl hw1 hν hy (kq_lt R hSZ) (row_far R hFar)
  have B := needleBounds_of_rows R hν (by linarith) hk (by linarith) (by linarith) hr1 hl47 hw1 hq
  have hk2 : N.h2 ≤ 10255 / 10000 := by
    have h1 := mul_le_mul_of_nonneg_right ha (sub_nonneg.2 hk1)
    have h2 := mul_le_mul_of_nonneg_left (show 1 - N.h0 ≤ 55 / 100 by linarith) (show 0 ≤ N.h2 by linarith)
    linarith
  have hw28 : 28 ≤ -N.a0 → cw N ≤ 1 / 28 := fun h => hw.trans (one_div_le_one_div_of_le (by norm_num) h)
  refine hasInwardMotion_of_sharp R.hah B
    { z_lt := cz_lt R, l_le := hl47, l_le_r := hl, w_le_r := ?_, r_ge := hr0, w_le := ?_
      h_ge := h_ge_of_row B hl hw1 hk2 (row_AZ R) }
  · rcases hreg with ⟨h1, h2⟩ | ⟨-, h2⟩
    · linarith [hw28 h1]
    · linarith
  · rcases hreg with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact Or.inl (hw28 h1)
    · exact Or.inr (Or.inl ⟨hk1, h2, hw1⟩)

/-- For `28 ≤ a` and `k < 1` the rows exclude `g < 10`. -/
theorem ten_le_g (R : NeedleRows N) (ha : 28 ≤ -N.a0) (hk0 : 884 / 1000 ≤ N.h2) (hk1 : N.h2 < 1) (hr0 : 3067 / 10000 ≤ cr N)
    (hr1 : cr N < 1) (hl : cl N ≤ 79 / 1000 * cr N) (hw : cw N ≤ 1 / 28) : 10 ≤ 1 + -N.a2 - N.h2 := by
  by_contra hg
  push Not at hg
  have hl0 := cl_pos N R.hah
  have hw0 := cw_pos R hr1
  have hh0 := N.hh0
  have hl27 : 27 * cl N ≤ N.h0 := by
    have := mul_le_mul_of_nonneg_left (show 27 ≤ -N.a0 - N.h0 by linarith [R.hh1]) hl0.le
    linarith [cl_mul' R]
  have hq9 : cq N ≤ 9 * cl N := by unfold cq; exact mul_le_mul_of_nonneg_right (by linarith) hl0.le
  have hq3 : cq N ≤ N.h2 / 3 := by linarith [R.hhk]
  have hν : cν N ≤ 0 := by
    by_contra hν
    push Not at hν
    have h1 := row_AXp R hν.le
    have h2 := row_CP R
    have h3 := row_BC R
    have hy1 : 0 < 1 - cy N := by
      by_contra h
      push Not at h
      have h4 := mul_nonneg (mul_pos hν (cw_pos R hr1)).le hν.le
      have h5 := y_gt R
      have h6 := row_UY R
      have h7 := row_ZY R
      have h8 := mul_pos (cr_pos R) (hw0.trans_le (row_YT R))
      have h9 : cl N * (N.h0 * (cw N + cν N)) ≤ cl N * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hl0.le
        by_contra hc
        push Not at hc
        have g1 : cl N * (cz N - N.h0 * (cw N + cν N)) < 0 := mul_neg_of_pos_of_neg hl0 (by linarith [cz_lt R])
        have g2 : 0 < N.h0 * (1 + cl N) * cw N := by positivity
        linarith
      have h10 : 0 ≤ cl N * (cl N + cr N) := by positivity
      have h11 := cl_cx R
      have h12 : cl N * cx N ≤ 79 / 1000 * cw N := by
        have := mul_le_mul_of_nonneg_right hl (hw0.trans_le (row_YT R)).le
        linarith
      have h13 : 0 < -N.b2 / (1 + -N.a2 - N.h2) := div_pos R.he (cg_pos R)
      linarith
    have ha' : 0 < cl N + cr N := by linarith
    have h4 : cr N * cN N ≤ cM N := by
      refine le_of_mul_le_mul_left ?_ ha'
      have := mul_le_mul_of_nonneg_right (show cy N - cν N ≤ cw N by linarith [row_UY R]) hy1.le
      linarith
    have hM : 0 < cM N := pos_of_mul_pos_right ((mul_pos hy1 hw0).trans_le h2) ha'.le
    have hNN := hM.trans_le (cM_le_cN R hr1)
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ N.h2 by linarith)
    have h6 : N.h2 * cr N ≤ cq N := le_of_mul_le_mul_right (by linarith) hNN
    have h7 := mul_le_mul_of_nonneg_right hk0 (cr_pos R).le
    linarith
  have hM := cM_pos R hr1 hν (by linarith)
  have hMN := cM_le_cN R hr1
  have hNN := hM.trans_le hMN
  have hML := cM_le_cL R hr1
  have hrM := crN_le_M R hν (by linarith)
  have hqN : cq N * cN N ≤ N.h2 * cM N := by
    have h5 := mul_le_mul_of_nonneg_left hrM (show 0 ≤ N.h2 by linarith)
    have h7 := mul_le_mul_of_nonneg_right hk0 (cr_pos R).le
    have h8 := mul_le_mul_of_nonneg_right (show cq N ≤ N.h2 * cr N by linarith) hNN.le
    linarith
  have ha' : 0 < cl N + cr N := by linarith
  have hη : 0 ≤ cη N := nonneg_of_mul_nonneg_right ((mul_nonneg ha'.le (sub_nonneg.2 hqN)).trans (row_AC R))
    (by linarith [row_UY R])
  have hkM := h_lower (D := N.h2 - cq N) rfl (by linarith) R.hhk.le hh0 hMN hML hw0 (row_YT R)
    (add_pos hl0 (cq_pos R)) (sub_nonneg.2 hk1.le) hη hM (row_OA R) (row_AZ R)
  have hD : N.h2 - cq N ≤ 112 / 100 * cr N := by
    have h1 := mul_nonneg (sub_nonneg.2 R.hhk.le) (sub_nonneg.2 hML)
    have h2 := mul_le_mul_of_nonneg_left (row_CP R) (show 0 ≤ N.h2 - cq N by linarith)
    have h3 := mul_le_mul_of_nonneg_left (show (N.h2 - cq N) * cM N ≤ (cz N - cη N) * cw N by linarith [row_OA R]) ha'.le
    have h4 := mul_le_mul_of_nonneg_left (show cz N - cη N ≤ 1 by linarith [cz_lt R]) (mul_pos ha' hw0).le
    have h5 := mul_le_mul_of_nonneg_left (show 27 / 28 ≤ 1 - cy N by linarith [row_UY R])
      (mul_nonneg (show 0 ≤ N.h2 - cq N by linarith) hw0.le)
    have h6 : (N.h2 - cq N) * (27 / 28) ≤ cl N + cr N := by
      refine le_of_mul_le_mul_right ?_ hw0; linarith
    linarith
  have hh : 436 / 1000 ≤ N.h0 := by
    have h1 : N.h2 * cr N ≤ N.h0 := by
      refine le_of_mul_le_mul_right ?_ hNN
      have := mul_le_mul_of_nonneg_left hrM (show 0 ≤ N.h2 by linarith); linarith
    have h2 := mul_le_mul hk0 (show 52 / 100 ≤ cr N by linarith) (by norm_num) (show 0 ≤ N.h2 by linarith)
    linarith
  have B := needleBounds_of_rows R hν hk0 (by linarith) hh (by linarith) hr1 (by linarith [R.hh1]) (by linarith)
    (by have := mul_pos (cr_pos R) hNN; linarith)
  have := q_lb B
    { z_lt := cz_lt R, l_le := by linarith [R.hh1], l_le_r := hl, w_le_r := by linarith, r_ge := hr0
      w_le := Or.inl hw, h_ge := fun _ => by have := mul_pos (show 0 < N.h2 by linarith) hM; linarith } hw
  linarith

open WallG10 in
/-- The row `(1 - t) a ≤ s (b + h)` in the letters of `parOf N`. -/
theorem row_E01 (R : NeedleRows N) (hg : 10 ≤ 1 + -N.a2 - N.h2)
    (hE01 : (1 - N.t) * -N.a0 ≤ N.s * (N.b0 + N.h0)) :
    (1 - (parOf N).t) * (parOf N).a ≤ (1 + (parOf N).r / (parOf N).l) * ((parOf N).b + (parOf N).h) := by
  have hl0 := cl_pos N R.hah
  have hgn : 1 + -N.a2 - N.h2 ≠ 0 := by linarith
  have e1 : (parOf N).t = N.t := by
    change (N.t - (N.s - 1) * (-N.b2 / (1 + -N.a2 - N.h2))) + (N.s - 1) * cl N * (-N.b2 / (1 + -N.a2 - N.h2)) / cl N = _
    field_simp; ring
  have e2 : (parOf N).a = -N.a0 := by
    change N.h0 * (1 + cl N) / cl N = _
    rw [← cl_mul_a R]; field_simp
  have e3 : (parOf N).b = N.b0 := by
    change 1 - (1 - N.b0 - (-N.a0 - N.h0) * (-N.b2 / (1 + -N.a2 - N.h2))) - N.h0 * (-N.b2 / (1 + -N.a2 - N.h2)) / cl N = _
    have h1 : N.h0 * (-N.b2 / (1 + -N.a2 - N.h2)) / cl N = (-N.a0 - N.h0) * (-N.b2 / (1 + -N.a2 - N.h2)) := by
      rw [div_eq_iff hl0.ne']; linear_combination -(-N.b2 / (1 + -N.a2 - N.h2)) * cl_mul' R
    rw [h1]; ring
  have e4 : 1 + (parOf N).r / (parOf N).l = N.s := by
    change 1 + (N.s - 1) * cl N / cl N = _
    field_simp; ring
  rw [e1, e2, e3, e4]; exact hE01

open WallG10 in
/-- **The case `28 ≤ a`, `k < 1`.** Here `10 ≤ g`, so the bounds of the region `10 ≤ g` apply. -/
theorem hasInwardMotion_of_lt_one (R : NeedleRows N) (hH : G10.Par.Hyp (parOf N)) (ha : 28 ≤ -N.a0)
    (hk0 : 884 / 1000 ≤ N.h2) (hr0 : 3067 / 10000 ≤ cr N) (hl : cl N ≤ 79 / 1000 * cr N) (hw : cw N ≤ 1 / -N.a0)
    (hE01 : (1 - N.t) * -N.a0 ≤ N.s * (N.b0 + N.h0)) : HasInwardMotion (univ.image x) := by
  have hk1 : N.h2 < 1 := hH.hk1
  have hr1 : cr N < 1 := hH.hr1
  have hw28 : cw N ≤ 1 / 28 := hw.trans (one_div_le_one_div_of_le (by norm_num) ha)
  have hg := ten_le_g R ha hk0 hk1 hr0 hr1 hl hw28
  have hl0 := cl_pos N R.hah
  have hz : (parOf N).z ≤ 1 / 10 := by
    have : (parOf N).z = 1 / (1 + -N.a2 - N.h2) := rfl
    rw [this, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hE := row_E01 R hg hE01
  have B := G10.Motion.needleBounds hH hz hE
  have hkM := G10.Motion.kMp_le_hNp hH hz
  rw [parOf_Np N R.hah, parOf_Mp N R.hah] at hkM
  rw [parOf_η N R.hah R.hck, parOf_z N R.hah, parOf_y N R.hah, parOf_nu N R.hah, parOf_q N, parOf_Np N R.hah,
    parOf_Mp N R.hah, parOf_Lp N] at B
  have hkM' : N.h2 * cM N ≤ N.h0 * cN N := hkM
  have hM : 0 < cM N := B.M_pos
  refine hasInwardMotion_of_sharp R.hah B
    { z_lt := cz_lt R, l_le := ?_, l_le_r := hl, w_le_r := by linarith, r_ge := hr0
      w_le := Or.inl hw28
      h_ge := fun _ => by
        have := mul_pos (show 0 < N.h2 by linarith) hM; linarith }
  have := mul_le_mul_of_nonneg_left (show 27 ≤ -N.a0 - N.h0 by linarith [R.hh1]) hl0.le
  linarith [cl_mul' R, R.hh1]

open WallG10 in
/-- **The region `10 ≤ g`, `k < 1`** (every `a`): the hypotheses at the place where `G10Glue.close_of` is used. -/
theorem g10_needle_motion (R : NeedleRows N) (hH : G10.Par.Hyp (parOf N)) (hg : 10 ≤ 1 + -N.a2 - N.h2)
    (hE01 : (1 - N.t) * -N.a0 ≤ N.s * (N.b0 + N.h0)) : HasInwardMotion (univ.image x) := by
  have hz : (parOf N).z ≤ 1 / 10 := by
    have : (parOf N).z = 1 / (1 + -N.a2 - N.h2) := rfl
    rw [this, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hE := row_E01 R hg hE01
  have B := G10.Motion.needleBounds hH hz hE
  have hkM := G10.Motion.kMp_le_hNp hH hz
  obtain ⟨hl, hlr, hw, hwl⟩ := G10.Motion.sharp_ranges hH hz hE
  have hr := G10.Motion.r_ge' hH hz hE
  have hk : 949 / 1000 < N.h2 := (G10.Stub3.a_n hH hz).2.1
  have el : (parOf N).l = cl N := rfl
  have er : (parOf N).r = cr N := rfl
  have ew : (parOf N).w = cw N := rfl
  rw [el] at hl hlr hwl; rw [er] at hlr hr; rw [ew] at hw hwl
  rw [parOf_Np N R.hah, parOf_Mp N R.hah] at hkM
  rw [parOf_η N R.hah R.hck, parOf_z N R.hah, parOf_y N R.hah, parOf_nu N R.hah, parOf_q N, parOf_Np N R.hah,
    parOf_Mp N R.hah, parOf_Lp N] at B
  have hkM' : N.h2 * cM N ≤ N.h0 * cN N := hkM
  have hM : 0 < cM N := B.M_pos
  have hl0 := cl_pos N R.hah
  have hwr : cw N ≤ cr N / 8 := by linarith
  exact hasInwardMotion_of_sharp R.hah B
    { z_lt := cz_lt R, l_le := by linarith, l_le_r := hlr, w_le_r := hwr, r_ge := hr
      w_le := Or.inr (Or.inr ⟨hk.le, hw⟩)
      h_ge := fun _ => by have := mul_pos (show 0 < N.h2 by linarith) hM; linarith }

/-! ### The call sites, in the letters of the regions -/

open WallQuadRow in
/-- `R < ρ` gives `1 / ρ < r`, and `ε < e` gives `l < e r`. -/
theorem ranges_of (hs : 1 < N.s) (hah : N.h0 < -N.a0) {e ρ : ℝ} (hε : eps_of N.s ≤ e)
    (hR : R_of (-N.a0) N.h0 N.s ≤ ρ) (hR1 : 1 < R_of (-N.a0) N.h0 N.s) :
    cr N < 1 ∧ cl N ≤ e * cr N ∧ 1 ≤ ρ * cr N := by
  have hl0 := cl_pos N hah
  have hr : 0 < cr N := mul_pos (sub_pos.2 hs) hl0
  have h1 := R_mul_cr N hah hs
  have h2 := eps_eq N hah
  refine ⟨?_, ?_, ?_⟩
  · have := mul_lt_mul_of_pos_right hR1 hr; linarith
  · have h3 := mul_le_mul_of_nonneg_right hε hr.le
    rw [h2] at h3
    linear_combination h3 - cl N * h1
  · have := mul_le_mul_of_nonneg_right hR hr.le; linarith

theorem cw_eq : cw N = (⟪x 3 - x 1, x 5 - x 1⟫ - ⟪x 4 - x 1, x 5 - x 1⟫) / ⟪x 5 - x 1, x 5 - x 1⟫ := by
  rw [cw, ← inner_sub_left, sub_sub_sub_cancel_right]

open WallQuadRow in
/-- **The region `22.4 < a < 28`, `1 ≤ k`**: the hypotheses at the place where `k1_needle_close` is used. -/
theorem k1_needle_motion (R : NeedleRows N) (hb0 : 0 < N.b0) (hε : eps_of N.s < 42 / 1000) (ha : 224 / 10 < -N.a0)
    (hR1 : 1 < R_of (-N.a0) N.h0 N.s) (hR : R_of (-N.a0) N.h0 N.s < 22 / 10) (hk1 : 1 ≤ N.h2) (hk : N.h2 < 1031 / 1000)
    (hν : ⟪x 4 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ < 0)
    (hw : (⟪x 3 - x 1, x 5 - x 1⟫ - ⟪x 4 - x 1, x 5 - x 1⟫) / ⟪x 5 - x 1, x 5 - x 1⟫ ≤ 1 / -N.a0)
    (hSZ : N.h2 * -N.a0 - N.h0 * -N.a2 < N.h0 * N.s) (hAK : -N.a0 * (N.h2 - 1) < N.h2 * (1 - N.h0))
    (hFar : ((1 + -N.a2 - N.h2) * (N.h2 * N.b0 + N.h0 * -N.b2) + -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2)) *
        (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) ≤
      (-N.a0 - N.h0) * ((1 + -N.a2 - N.h2) * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)) +
        -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2)))
    (hF : ⟪(1 + -N.a2 - N.h2) • (x 4 - x 1) + (-N.b2) • (x 5 - x 1), (1 + -N.a2 - N.h2) • (x 4 - x 1) + (-N.b2) • (x 5 - x 1)⟫ ≤
      N.h2 * ⟪(1 + -N.a2 - N.h2) • (x 4 - x 1) + (-N.b2) • (x 5 - x 1), x 3 - x 4⟫) : HasInwardMotion (univ.image x) := by
  obtain ⟨h1, h2, h3⟩ := ranges_of R.hs R.hah hε.le hR.le hR1
  exact hasInwardMotion_of_one_le R hb0 hk1 (by linarith) hν.le h1 (by linarith [cr_pos R]) (cw_eq.trans_le hw)
    (Or.inr ⟨ha.le, by linarith⟩) hSZ hAK hFar hF

open WallQuadRow in
/-- **The region `28 ≤ a`**: the hypotheses at the place where `a28_needle_close` is used. For `k < 1` they include the
hypotheses of the region `10 ≤ g`, which hold for every `k < 1`. -/
theorem a28_needle_motion (R : NeedleRows N) (hb0 : 0 < N.b0) (ha : 28 ≤ -N.a0) (hε : eps_of N.s < 79 / 1000)
    (hR1 : 1 < R_of (-N.a0) N.h0 N.s) (hR : R_of (-N.a0) N.h0 N.s < 326 / 100) (hk0 : 884 / 1000 < N.h2)
    (hw : (⟪x 3 - x 1, x 5 - x 1⟫ - ⟪x 4 - x 1, x 5 - x 1⟫) / ⟪x 5 - x 1, x 5 - x 1⟫ ≤ 1 / -N.a0)
    (hlt : N.h2 < 1 → G10.Par.Hyp (WallG10.parOf N) ∧ (1 - N.t) * -N.a0 ≤ N.s * (N.b0 + N.h0))
    (hge : 1 ≤ N.h2 → N.h2 ≤ 1038 / 1000 ∧ ⟪x 4 - x 1, x 5 - x 1⟫ < 0 ∧ N.h2 * -N.a0 - N.h0 * -N.a2 < N.h0 * N.s ∧
      -N.a0 * (N.h2 - 1) < N.h2 * (1 - N.h0) ∧
      ((1 + -N.a2 - N.h2) * (N.h2 * N.b0 + N.h0 * -N.b2) + -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2)) *
        (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) ≤
      (-N.a0 - N.h0) * ((1 + -N.a2 - N.h2) * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)) +
        -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2)) ∧
      ⟪(1 + -N.a2 - N.h2) • (x 4 - x 1) + (-N.b2) • (x 5 - x 1), (1 + -N.a2 - N.h2) • (x 4 - x 1) + (-N.b2) • (x 5 - x 1)⟫ ≤
        N.h2 * ⟪(1 + -N.a2 - N.h2) • (x 4 - x 1) + (-N.b2) • (x 5 - x 1), x 3 - x 4⟫) : HasInwardMotion (univ.image x) := by
  obtain ⟨h1, h2, h3⟩ := ranges_of R.hs R.hah hε.le hR.le hR1
  have hr0 : 3067 / 10000 ≤ cr N := by linarith
  rcases lt_or_ge N.h2 1 with hk | hk
  · obtain ⟨hH, hE⟩ := hlt hk
    exact hasInwardMotion_of_lt_one R hH ha hk0.le hr0 h2 (cw_eq.trans_le hw) hE
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hge hk
    exact hasInwardMotion_of_one_le R hb0 hk g1 (div_neg_of_neg_of_pos g2 (cYY_pos N)).le h1 h2 (cw_eq.trans_le hw)
      (Or.inl ⟨ha, hr0⟩) g3 g4 g5 g6

end

end Minimality.H29.NeedleMotion
