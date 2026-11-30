module

public import Minimality.Type24OffOB1SpineA5r

/-!
# Type 24 off-`OB1`: the J0b S3 cell, reversed-chain side (job J0BS3-A)

nopert229 notes/SPINEA5-SPEC.md, sections J0BS3, J0BS3-L.
* `JbCtx`, `spa5b_ctx`, `spa5b_frame1`, `spa5b_Tq_geom`, facet lemmas `spa5b_N*`: the J0b frame (no J0a hypothesis);
* `jb_L6`, `jb_L8`, `jb_L9`, `spa5b_chain`; `spa5b_S3r`: the S3r cell (`G < 0`) via `spa5b_Dm_of_letters`;
* `spa5b_cell`: `ResJ0bT` off adjacent S2, split on `G < 0`; still takes `c1 < 1` and the S3f letter records.
-/

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4
open Minimality.T24.ViewGen Minimality.LexCell

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-! # J0BS3-A: J0b S3 letters and composer.  Frame `e4 = x4 - x0`, `e5 = x5 - x0`, `e6 = x6 - x0`,
`w = x2 - x6 = α e4 + β e5`, `B = x3 - x4 = (s-1) e4 + t e5`, `G = <w, B>`. -/

/-- The frame facts shared by the facet identities (all piece-free; J0b: `α < 0`, `0 < β` from `kOm < 0`). -/
structure JbCtx (F : S0xFac 9 s0x_S24 x) (α β s t a b c1 : ℝ) : Prop where
  hq : 0 < ⟪x 5 - x 0, x 5 - x 0⟫
  hG : ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2 < ⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫
  hα : α < 0
  hβ : 0 < β
  hc1p : 0 < c1
  hs0 : 0 < s
  hP : α * c1 < a
  hb1 : b < β * c1
  hAB : a * β - b * α < 0

/-- L6 (`w4 < 0` on S3r). -/
theorem jb_L6 {g c q s t α β : ℝ} (hGm : c ^ 2 < g * q) (hq : 0 < q) (hs : 1 < s) (ht : 0 < t) (hα : α < 0)
    (hβ : 0 < β) (hG : (s - 1) * (α * g + β * c) + t * (α * c + β * q) < 0) : α * g + β * c < 0 := by
  by_cases hB : 0 ≤ α * c + β * q
  · by_contra h
    push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 hs.le) h, mul_nonneg ht.le hB]
  · push Not at hB
    have hc : 0 < c := by
      by_contra h; push Not at h
      nlinarith [mul_nonneg (neg_nonneg.2 hα.le) (neg_nonneg.2 h), mul_pos hβ hq]
    have : q * (α * g + β * c) < 0 := by
      nlinarith [mul_pos hc (neg_pos.2 hB), mul_pos (neg_pos.2 hα) (sub_pos.2 hGm)]
    by_contra h; push Not at h
    nlinarith [mul_nonneg hq.le h]

/-- L8 (`235 -` on S3r): 2D Lagrange identity. -/
theorem jb_L8 {g c q s t α β : ℝ} (hGm : c ^ 2 < g * q) (hq : 0 < q) (hs : 1 < s) (ht : 0 < t) (hα : α < 0)
    (hβ : 0 < β) (hBy : 0 ≤ (s - 1) * s * g + ((s - 1) * (t - 1) + t * s) * c + t * (t - 1) * q)
    (hG : (s - 1) * (α * g + β * c) + t * (α * c + β * q) < 0) :
    s * (α * g + β * c) + (t - 1) * (α * c + β * q) < 0 := by
  have hB2 : 0 < (s - 1) ^ 2 * g + 2 * (s - 1) * t * c + t ^ 2 * q := by
    have : 0 < q * ((s - 1) ^ 2 * g + 2 * (s - 1) * t * c + t ^ 2 * q) := by
      nlinarith [sq_nonneg ((s - 1) * c + t * q), mul_pos (pow_pos (sub_pos.2 hs) 2) (sub_pos.2 hGm)]
    exact pos_of_mul_pos_right this hq.le
  have key : ((s - 1) ^ 2 * g + 2 * (s - 1) * t * c + t ^ 2 * q) *
      (s * (α * g + β * c) + (t - 1) * (α * c + β * q)) =
      ((s - 1) * s * g + ((s - 1) * (t - 1) + t * s) * c + t * (t - 1) * q) *
        ((s - 1) * (α * g + β * c) + t * (α * c + β * q)) +
      (g * q - c ^ 2) * (1 - s - t) * ((s - 1) * β - t * α) := by ring
  have h1 := mul_nonneg hBy (neg_nonneg.2 hG.le)
  have h2 : 0 < (g * q - c ^ 2) * (s + t - 1) * ((s - 1) * β - t * α) :=
    mul_pos (mul_pos (sub_pos.2 hGm) (by linarith)) (by nlinarith)
  by_contra h; push Not at h
  nlinarith [mul_nonneg hB2.le h]

/-- L9 (`016 +` on S3r). -/
theorem jb_L9 {a b w4 wB α β : ℝ} (hb : 0 < b) (hβ : 0 < β) (hw : 0 < α * w4 + β * wB) (hAB : a * β - b * α < 0)
    (h4 : w4 < 0) : 0 < a * w4 + b * wB := by
  have : 0 < β * (a * w4 + b * wB) := by nlinarith [mul_pos hb hw, mul_pos_of_neg_of_neg hAB h4]
  exact pos_of_mul_pos_right this hβ.le

theorem jb_gram (e4 e5 : ℝ³) (u1 u2 v1 v2 : ℝ) :
    ⟪u1 • e4 + u2 • e5, v1 • e4 + v2 • e5⟫ =
      u1 * v1 * ⟪e4, e4⟫ + (u1 * v2 + u2 * v1) * ⟪e4, e5⟫ + u2 * v2 * ⟪e5, e5⟫ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm e4 e5]
  ring

/-- Chain: on the reversed side (`G < 0`), `z5 ≤ z4` along `B`. -/
theorem spa5b_chain {B D : ℝ³} (hmid : J0MidLex x B D) (hG : ⟪x 2 - x 6, B⟫ < 0) : 0 ≤ ⟪x 4 - x 5, B⟫ := by
  rcases hmid with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exfalso
    have a' : 0 ≤ ⟪x 4 - x 6, B⟫ := by rcases a with a | a; exacts [a.le, a.1.ge]
    have b' : 0 ≤ ⟪x 5 - x 4, B⟫ := by rcases b with a | a; exacts [a.le, a.1.ge]
    have c' : 0 ≤ ⟪x 2 - x 5, B⟫ := by rcases c with a | a; exacts [a.le, a.1.ge]
    have : ⟪x 2 - x 6, B⟫ = ⟪x 4 - x 6, B⟫ + ⟪x 5 - x 4, B⟫ + ⟪x 2 - x 5, B⟫ := by
      simp only [← inner_add_left]; congr 1; abel
    linarith
  · rcases b with b | b; exacts [b.le, b.1.ge]

theorem spa5b_ctx (F : S0xFac 9 s0x_S24 x) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) (hk : kOm x < 0) :
    0 < ⟪x 5 - x 0, x 5 - x 0⟫ ∧ ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2 < ⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ ∧
      α < 0 ∧ 0 < β := by
  have hpos := spa5_Om_D_pos F
  have hD : det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hpos; exact lt_irrefl _ hpos
  have hs := spa5_sum_neg F hd hk
  have n5 := spa5r_negg F 4 5 0 (by decide) (by decide)
  have hqq : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rcases (real_inner_self_nonneg (x := x 5 - x 0)).lt_or_eq with h | h
    · exact h
    · exfalso
      have := inner_self_eq_zero.1 h.symm
      rw [this, inner_zero_right] at n5; exact lt_irrefl _ n5
  have hβ : 0 < β := by
    have e1 : ⟪F.N 4, x 2 - x 6⟫ < 0 := by
      rw [F.inner_sub, F.zero 4 6 (by decide)]; linarith [F.neg 4 2 (by decide)]
    rw [hd, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      spa5r_ort F 4 4 0 (by decide) (by decide)] at e1
    nlinarith
  exact ⟨hqq, spa5_gram_pos hD, by linarith, hβ⟩

/-- D4 (crossing in the `w` direction), piece-free. -/
theorem spa5b_Tq_geom {F : S0xFac 9 s0x_S24 x} {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) {lam mu h u v : ℝ}
    (ha : ⟪x 4 - x 0, x 6 - x 0⟫ = u * ⟪x 4 - x 0, x 4 - x 0⟫ + v * ⟪x 4 - x 0, x 5 - x 0⟫)
    (hb : ⟪x 5 - x 0, x 6 - x 0⟫ = u * ⟪x 4 - x 0, x 5 - x 0⟫ + v * ⟪x 5 - x 0, x 5 - x 0⟫)
    (hm : 0 ≤ mu) (hm1 : mu ≤ 1) (hG : ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2 < ⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫)
    (hα : α < 0) (hβ : 0 < β) (hs : α + β < 0)
    (hX : x 6 - x 0 + lam • (x 2 - x 6) = (1 - mu) • (x 4 - x 0) + mu • (x 5 - x 0) + h • F.N 3) :
    β ≤ u * β + v * (-α) ∧ u * β + v * (-α) ≤ -α := by
  have h4 : ⟪x 4 - x 0, F.N 3⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have h5 : ⟪x 5 - x 0, F.N 3⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  rw [hd] at hX
  obtain ⟨e1, e2⟩ := spa5n_cross_vec ha hb h4 h5 hG hX
  exact spa5n_Tq hm hm1 (by linarith) (by nlinarith [e1, e2])

theorem spa5b_N1_eq {F : S0xFac 9 s0x_S24 x} {s t : ℝ} {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) (C : JbCtx F α β s t a b c1) :
    ∃ k : ℝ, 0 < k ∧ ⟪F.N 1, spa5r_MD x (F.N 3)⟫ = k * (a * ⟪x 4 - x 0, x 2 - x 6⟫ + b * ⟪x 5 - x 0, x 2 - x 6⟫) := by
  obtain ⟨hq, hG, hα, hβ, hc1p, hs0, hP, hb1, hAB⟩ := C
  obtain ⟨h4, h5, hN⟩ := spa5r_N3facts F
  have e2 : x 2 - x 0 = α • (x 4 - x 0) + β • (x 5 - x 0) + (1 : ℝ) • (x 6 - x 0) := by
    rw [one_smul, ← hd]; abel
  have e3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) + (0 : ℝ) • (x 6 - x 0) := by rw [hdec]; simp
  have w4 : ⟪x 4 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w]
  have wB : ⟪x 5 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w, real_inner_comm (x 4 - x 0)]
  have hww : 0 < α * ⟪x 4 - x 0, x 2 - x 6⟫ + β * ⟪x 5 - x 0, x 2 - x 6⟫ := by
    rw [w4, wB]
    have : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ * (α * (α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫) +
        β * (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)) := by
      nlinarith [mul_pos (show 0 < α ^ 2 by nlinarith) (sub_pos.2 hG), sq_nonneg (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)]
    exact pos_of_mul_pos_right this hq.le
  unfold spa5r_MD
  have id := spa5r_facet_id (e4 := x 4 - x 0) (e5 := x 5 - x 0) (e6 := x 6 - x 0) (N := F.N 1)
    (N3 := F.N 3) (w := x 2 - x 6) (P := x 1 - x 0) (R := x 6 - x 0) (Y := x 2 - x 0)
    (pa := a) (pb := b) (pk := c1) (ra := 0) (rb := 0) (rk := 1) (ya := α) (yb := β) (yk := 1)
    hx1 (by simp) e2 h4 h5 (spa5r_ort F 1 1 0 (by decide) (by decide))
    (spa5r_ort F 1 6 0 (by decide) (by decide))
  have hY := spa5r_negg F 1 2 0 (by decide) (by decide)
  generalize ⟪F.N 1, det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) • cross (x 2 - x 6) (F.N 3)⟫ = X at id ⊢
  have key : X * (b * α - a * β) = (⟪F.N 1, x 2 - x 0⟫ * ⟪F.N 3, x 6 - x 0⟫) *
      (a * ⟪x 4 - x 0, x 2 - x 6⟫ + b * ⟪x 5 - x 0, x 2 - x 6⟫) := by
    linear_combination id
  exact spa5r_scale (by nlinarith [mul_pos_of_neg_of_neg hY hN]) key

theorem spa5b_N4_eq {F : S0xFac 9 s0x_S24 x} {s t : ℝ} {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) (C : JbCtx F α β s t a b c1) :
    ∃ k : ℝ, 0 < k ∧ ⟪F.N 4, spa5r_MD x (F.N 3)⟫ = k * (-⟪x 4 - x 0, x 2 - x 6⟫) := by
  obtain ⟨hq, hG, hα, hβ, hc1p, hs0, hP, hb1, hAB⟩ := C
  obtain ⟨h4, h5, hN⟩ := spa5r_N3facts F
  have e2 : x 2 - x 0 = α • (x 4 - x 0) + β • (x 5 - x 0) + (1 : ℝ) • (x 6 - x 0) := by
    rw [one_smul, ← hd]; abel
  have e3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) + (0 : ℝ) • (x 6 - x 0) := by rw [hdec]; simp
  have w4 : ⟪x 4 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w]
  have wB : ⟪x 5 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w, real_inner_comm (x 4 - x 0)]
  have hww : 0 < α * ⟪x 4 - x 0, x 2 - x 6⟫ + β * ⟪x 5 - x 0, x 2 - x 6⟫ := by
    rw [w4, wB]
    have : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ * (α * (α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫) +
        β * (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)) := by
      nlinarith [mul_pos (show 0 < α ^ 2 by nlinarith) (sub_pos.2 hG), sq_nonneg (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)]
    exact pos_of_mul_pos_right this hq.le
  unfold spa5r_MD
  have id := spa5r_facet_id (e4 := x 4 - x 0) (e5 := x 5 - x 0) (e6 := x 6 - x 0) (N := F.N 4)
    (N3 := F.N 3) (w := x 2 - x 6) (P := x 4 - x 0) (R := x 6 - x 0) (Y := x 5 - x 0)
    (pa := 1) (pb := 0) (pk := 0) (ra := 0) (rb := 0) (rk := 1) (ya := 0) (yb := 1) (yk := 0)
    (by simp) (by simp) (by simp) h4 h5 (spa5r_ort F 4 4 0 (by decide) (by decide))
    (spa5r_ort F 4 6 0 (by decide) (by decide))
  have hY := spa5r_negg F 4 5 0 (by decide) (by decide)
  generalize ⟪F.N 4, det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) • cross (x 2 - x 6) (F.N 3)⟫ = X at id ⊢
  have key : X * 1 = (⟪F.N 4, x 5 - x 0⟫ * ⟪F.N 3, x 6 - x 0⟫) * (-⟪x 4 - x 0, x 2 - x 6⟫) := by
    linear_combination (-1 : ℝ) * id
  exact spa5r_scale (by nlinarith [mul_pos_of_neg_of_neg hY hN]) key

theorem spa5b_N6_eq {F : S0xFac 9 s0x_S24 x} {s t : ℝ} {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) (C : JbCtx F α β s t a b c1) :
    ∃ k : ℝ, 0 < k ∧ ⟪F.N 6, spa5r_MD x (F.N 3)⟫ = k * ⟪x 3 - x 5, x 2 - x 6⟫ := by
  obtain ⟨hq, hG, hα, hβ, hc1p, hs0, hP, hb1, hAB⟩ := C
  obtain ⟨h4, h5, hN⟩ := spa5r_N3facts F
  have e2 : x 2 - x 0 = α • (x 4 - x 0) + β • (x 5 - x 0) + (1 : ℝ) • (x 6 - x 0) := by
    rw [one_smul, ← hd]; abel
  have e3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) + (0 : ℝ) • (x 6 - x 0) := by rw [hdec]; simp
  have w4 : ⟪x 4 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w]
  have wB : ⟪x 5 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w, real_inner_comm (x 4 - x 0)]
  have hww : 0 < α * ⟪x 4 - x 0, x 2 - x 6⟫ + β * ⟪x 5 - x 0, x 2 - x 6⟫ := by
    rw [w4, wB]
    have : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ * (α * (α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫) +
        β * (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)) := by
      nlinarith [mul_pos (show 0 < α ^ 2 by nlinarith) (sub_pos.2 hG), sq_nonneg (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)]
    exact pos_of_mul_pos_right this hq.le
  unfold spa5r_MD
  have hz : ⟪x 3 - x 5, x 2 - x 6⟫ = s * ⟪x 4 - x 0, x 2 - x 6⟫ + (t - 1) * ⟪x 5 - x 0, x 2 - x 6⟫ := by
    have : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
      have h : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
      rw [h, hdec]; module
    rw [this, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have id := spa5r_facet_id (e4 := x 4 - x 0) (e5 := x 5 - x 0) (e6 := x 6 - x 0) (N := F.N 6)
    (N3 := F.N 3) (w := x 2 - x 6) (P := x 3 - x 2) (R := x 5 - x 2) (Y := x 0 - x 2)
    (pa := s - α) (pb := t - β) (pk := -1) (ra := -α) (rb := 1 - β) (rk := -1) (ya := -α) (yb := -β) (yk := -1)
    (by have h : x 3 - x 2 = (x 3 - x 0) - (x 2 - x 0) := by abel
        rw [h, e3, e2]; module)
    (by have h : x 5 - x 2 = (x 5 - x 0) - (x 2 - x 0) := by abel
        rw [h, e2]; module)
    (by have h : x 0 - x 2 = -(x 2 - x 0) := by abel
        rw [h, e2]; module)
    h4 h5 (spa5r_ort F 6 3 2 (by decide) (by decide)) (spa5r_ort F 6 5 2 (by decide) (by decide))
  have hY := spa5r_negg F 6 0 2 (by decide) (by decide)
  generalize ⟪F.N 6, det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) • cross (x 2 - x 6) (F.N 3)⟫ = X at id ⊢
  rw [hz]
  have key : X * s = (⟪F.N 6, x 0 - x 2⟫ * ⟪F.N 3, x 6 - x 0⟫) *
      (s * ⟪x 4 - x 0, x 2 - x 6⟫ + (t - 1) * ⟪x 5 - x 0, x 2 - x 6⟫) := by
    linear_combination (-1 : ℝ) * id
  exact spa5r_scale (by nlinarith [mul_pos_of_neg_of_neg hY hN]) key

theorem spa5b_N7_neg {F : S0xFac 9 s0x_S24 x} {s t : ℝ} {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) (C : JbCtx F α β s t a b c1) :
    ⟪F.N 7, spa5r_MD x (F.N 3)⟫ < 0 := by
  obtain ⟨hq, hG, hα, hβ, hc1p, hs0, hP, hb1, hAB⟩ := C
  obtain ⟨h4, h5, hN⟩ := spa5r_N3facts F
  have e2 : x 2 - x 0 = α • (x 4 - x 0) + β • (x 5 - x 0) + (1 : ℝ) • (x 6 - x 0) := by
    rw [one_smul, ← hd]; abel
  have e3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) + (0 : ℝ) • (x 6 - x 0) := by rw [hdec]; simp
  have w4 : ⟪x 4 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w]
  have wB : ⟪x 5 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w, real_inner_comm (x 4 - x 0)]
  have hww : 0 < α * ⟪x 4 - x 0, x 2 - x 6⟫ + β * ⟪x 5 - x 0, x 2 - x 6⟫ := by
    rw [w4, wB]
    have : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ * (α * (α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫) +
        β * (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)) := by
      nlinarith [mul_pos (show 0 < α ^ 2 by nlinarith) (sub_pos.2 hG), sq_nonneg (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)]
    exact pos_of_mul_pos_right this hq.le
  unfold spa5r_MD
  have id := spa5r_facet_id (e4 := x 4 - x 0) (e5 := x 5 - x 0) (e6 := x 6 - x 0) (N := F.N 7)
    (N3 := F.N 3) (w := x 2 - x 6) (P := x 3 - x 2) (R := x 6 - x 2) (Y := x 0 - x 2)
    (pa := s - α) (pb := t - β) (pk := -1) (ra := -α) (rb := -β) (rk := 0) (ya := -α) (yb := -β) (yk := -1)
    (by have h : x 3 - x 2 = (x 3 - x 0) - (x 2 - x 0) := by abel
        rw [h, e3, e2]; module)
    (by have h : x 6 - x 2 = -(x 2 - x 6) := by abel
        rw [h, hd]; module)
    (by have h : x 0 - x 2 = -(x 2 - x 0) := by abel
        rw [h, e2]; module)
    h4 h5 (spa5r_ort F 7 3 2 (by decide) (by decide)) (spa5r_ort F 7 6 2 (by decide) (by decide))
  have hY := spa5r_negg F 7 0 2 (by decide) (by decide)
  generalize ⟪F.N 7, det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) • cross (x 2 - x 6) (F.N 3)⟫ = X at id ⊢
  have key : X * (s * β - t * α) = ⟪F.N 7, x 0 - x 2⟫ * (⟪F.N 3, x 6 - x 0⟫ *
      (-(α * ⟪x 4 - x 0, x 2 - x 6⟫ + β * ⟪x 5 - x 0, x 2 - x 6⟫))) := by
    linear_combination id
  exact spa5r_neg_of_pos_neg (by nlinarith) (mul_neg_of_neg_of_pos hY (mul_pos_of_neg_of_neg hN (by linarith))) key


theorem spa5b_N5_iff {F : S0xFac 9 s0x_S24 x} {s t : ℝ} {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) (C : JbCtx F α β s t a b c1) (hc1 : c1 ≤ 1) :
    (0 < ⟪F.N 5, spa5r_MD x (F.N 3)⟫ ↔ c1 < 1) ∧ (⟪F.N 5, spa5r_MD x (F.N 3)⟫ = 0 ↔ c1 = 1) := by
  obtain ⟨hq, hG, hα, hβ, hc1p, hs0, hP, hb1, hAB⟩ := C
  obtain ⟨h4, h5, hN⟩ := spa5r_N3facts F
  have e2 : x 2 - x 0 = α • (x 4 - x 0) + β • (x 5 - x 0) + (1 : ℝ) • (x 6 - x 0) := by
    rw [one_smul, ← hd]; abel
  have e3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) + (0 : ℝ) • (x 6 - x 0) := by rw [hdec]; simp
  have w4 : ⟪x 4 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w]
  have wB : ⟪x 5 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w, real_inner_comm (x 4 - x 0)]
  have hww : 0 < α * ⟪x 4 - x 0, x 2 - x 6⟫ + β * ⟪x 5 - x 0, x 2 - x 6⟫ := by
    rw [w4, wB]
    have : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ * (α * (α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫) +
        β * (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)) := by
      nlinarith [mul_pos (show 0 < α ^ 2 by nlinarith) (sub_pos.2 hG), sq_nonneg (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)]
    exact pos_of_mul_pos_right this hq.le
  unfold spa5r_MD
  have id := spa5r_facet_id (e4 := x 4 - x 0) (e5 := x 5 - x 0) (e6 := x 6 - x 0) (N := F.N 5)
    (N3 := F.N 3) (w := x 2 - x 6) (P := x 2 - x 1) (R := x 6 - x 1) (Y := x 0 - x 1)
    (pa := α - a) (pb := β - b) (pk := 1 - c1) (ra := -a) (rb := -b) (rk := 1 - c1) (ya := -a) (yb := -b) (yk := -c1)
    (by have h : x 2 - x 1 = (x 2 - x 0) - (x 1 - x 0) := by abel
        rw [h, e2, hx1]; module)
    (by have h : x 6 - x 1 = (x 6 - x 0) - (x 1 - x 0) := by abel
        rw [h, hx1]; module)
    (by have h : x 0 - x 1 = -(x 1 - x 0) := by abel
        rw [h, hx1]; module)
    h4 h5 (spa5r_ort F 5 2 1 (by decide) (by decide)) (spa5r_ort F 5 6 1 (by decide) (by decide))
  have hY := spa5r_negg F 5 0 1 (by decide) (by decide)
  generalize ⟪F.N 5, det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) • cross (x 2 - x 6) (F.N 3)⟫ = X at id ⊢
  have key : X * (b * α - a * β) = (⟪F.N 5, x 0 - x 1⟫ * ⟪F.N 3, x 6 - x 0⟫ *
      (α * ⟪x 4 - x 0, x 2 - x 6⟫ + β * ⟪x 5 - x 0, x 2 - x 6⟫)) * (1 - c1) := by
    linear_combination id
  exact spa5r_N5_sign (by nlinarith) (mul_pos (mul_pos_of_neg_of_neg hY hN) hww) hc1 key


theorem spa5b_N2_eq {F : S0xFac 9 s0x_S24 x} {s t : ℝ} {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) (C : JbCtx F α β s t a b c1) :
    ∃ k : ℝ, 0 < k ∧ ⟪F.N 2, spa5r_MD x (F.N 3)⟫ = k * ⟪x 5 - x 0, x 2 - x 6⟫ := by
  obtain ⟨hq, hG, hα, hβ, hc1p, hs0, hP, hb1, hAB⟩ := C
  obtain ⟨h4, h5, hN⟩ := spa5r_N3facts F
  have e2 : x 2 - x 0 = α • (x 4 - x 0) + β • (x 5 - x 0) + (1 : ℝ) • (x 6 - x 0) := by
    rw [one_smul, ← hd]; abel
  have e3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) + (0 : ℝ) • (x 6 - x 0) := by rw [hdec]; simp
  have w4 : ⟪x 4 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w]
  have wB : ⟪x 5 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w, real_inner_comm (x 4 - x 0)]
  have hww : 0 < α * ⟪x 4 - x 0, x 2 - x 6⟫ + β * ⟪x 5 - x 0, x 2 - x 6⟫ := by
    rw [w4, wB]
    have : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ * (α * (α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫) +
        β * (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)) := by
      nlinarith [mul_pos (show 0 < α ^ 2 by nlinarith) (sub_pos.2 hG), sq_nonneg (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)]
    exact pos_of_mul_pos_right this hq.le
  unfold spa5r_MD
  have id := spa5r_facet_id (e4 := x 4 - x 0) (e5 := x 5 - x 0) (e6 := x 6 - x 0) (N := F.N 2)
    (N3 := F.N 3) (w := x 2 - x 6) (P := x 2 - x 0) (R := x 5 - x 0) (Y := x 4 - x 0)
    (pa := α) (pb := β) (pk := 1) (ra := 0) (rb := 1) (rk := 0) (ya := 1) (yb := 0) (yk := 0)
    e2 (by simp) (by simp) h4 h5 (spa5r_ort F 2 2 0 (by decide) (by decide))
    (spa5r_ort F 2 5 0 (by decide) (by decide))
  have hY := spa5r_negg F 2 4 0 (by decide) (by decide)
  generalize ⟪F.N 2, det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) • cross (x 2 - x 6) (F.N 3)⟫ = X at id ⊢
  have key : X * (-1) = ⟪F.N 2, x 4 - x 0⟫ * (⟪F.N 3, x 6 - x 0⟫ * (-⟪x 5 - x 0, x 2 - x 6⟫)) := by
    linear_combination id
  exact ⟨⟪F.N 2, x 4 - x 0⟫ * ⟪F.N 3, x 6 - x 0⟫, mul_pos_of_neg_of_neg hY hN, by linear_combination (-1 : ℝ) * key⟩

theorem spa5b_N0_eq {F : S0xFac 9 s0x_S24 x} {s t : ℝ} {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) (C : JbCtx F α β s t a b c1) :
    ⟪F.N 0, spa5r_MD x (F.N 3)⟫ * (β * c1 - b) = (⟪F.N 0, x 4 - x 0⟫ * ⟪F.N 3, x 6 - x 0⟫) *
      (-((a - α * c1) * ⟪x 4 - x 0, x 2 - x 6⟫ + (b - β * c1) * ⟪x 5 - x 0, x 2 - x 6⟫)) := by
  obtain ⟨hq, hG, hα, hβ, hc1p, hs0, hP, hb1, hAB⟩ := C
  obtain ⟨h4, h5, hN⟩ := spa5r_N3facts F
  have e2 : x 2 - x 0 = α • (x 4 - x 0) + β • (x 5 - x 0) + (1 : ℝ) • (x 6 - x 0) := by
    rw [one_smul, ← hd]; abel
  have e3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) + (0 : ℝ) • (x 6 - x 0) := by rw [hdec]; simp
  have w4 : ⟪x 4 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w]
  have wB : ⟪x 5 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w, real_inner_comm (x 4 - x 0)]
  unfold spa5r_MD
  have id := spa5r_facet_id (e4 := x 4 - x 0) (e5 := x 5 - x 0) (e6 := x 6 - x 0) (N := F.N 0)
    (N3 := F.N 3) (w := x 2 - x 6) (P := x 1 - x 0) (R := x 2 - x 0) (Y := x 4 - x 0)
    (pa := a) (pb := b) (pk := c1) (ra := α) (rb := β) (rk := 1) (ya := 1) (yb := 0) (yk := 0)
    hx1 e2 (by simp) h4 h5 (spa5r_ort F 0 1 0 (by decide) (by decide))
    (spa5r_ort F 0 2 0 (by decide) (by decide))
  have hY := spa5r_negg F 0 4 0 (by decide) (by decide)
  rw [w4, wB] at id
  generalize ⟪F.N 0, det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) • cross (x 2 - x 6) (F.N 3)⟫ = X at id ⊢
  have key : X * (b - c1 * β) = ⟪F.N 0, x 4 - x 0⟫ * (⟪F.N 3, x 6 - x 0⟫ *
      ((a + c1 * -α) * (β * ⟪x 4 - x 0, x 5 - x 0⟫ - -α * ⟪x 4 - x 0, x 4 - x 0⟫) +
        (b - c1 * β) * (β * ⟪x 5 - x 0, x 5 - x 0⟫ - -α * ⟪x 4 - x 0, x 5 - x 0⟫))) := by
    linear_combination id
  rw [w4, wB]
  linear_combination (-1 : ℝ) * key



theorem spa5b_N8 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) (C : JbCtx F α β s t a b c1) :
    ⟪F.N 8, spa5r_MD x (F.N 3)⟫ * t = (⟪F.N 8, x 0 - x 3⟫ * ⟪F.N 3, x 6 - x 0⟫) * ⟪x 4 - x 3, x 2 - x 6⟫ := by
  obtain ⟨hq, hG, hα, hβ, hc1p, hs0, hP, hb1, hAB⟩ := C
  obtain ⟨h4, h5, hN⟩ := spa5r_N3facts F
  have e2 : x 2 - x 0 = α • (x 4 - x 0) + β • (x 5 - x 0) + (1 : ℝ) • (x 6 - x 0) := by
    rw [one_smul, ← hd]; abel
  have e3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) + (0 : ℝ) • (x 6 - x 0) := by rw [hdec]; simp
  have w4 : ⟪x 4 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w]
  have wB : ⟪x 5 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w, real_inner_comm (x 4 - x 0)]
  have hww : 0 < α * ⟪x 4 - x 0, x 2 - x 6⟫ + β * ⟪x 5 - x 0, x 2 - x 6⟫ := by
    rw [w4, wB]
    have : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ * (α * (α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫) +
        β * (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)) := by
      nlinarith [mul_pos (show 0 < α ^ 2 by nlinarith) (sub_pos.2 hG), sq_nonneg (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)]
    exact pos_of_mul_pos_right this hq.le
  unfold spa5r_MD
  have hz2 : ⟪x 4 - x 3, x 2 - x 6⟫ = (1 - s) * ⟪x 4 - x 0, x 2 - x 6⟫ - t * ⟪x 5 - x 0, x 2 - x 6⟫ := by
    have : x 4 - x 3 = (1 - s) • (x 4 - x 0) + (-t) • (x 5 - x 0) := by
      have h : x 4 - x 3 = (x 4 - x 0) - (x 3 - x 0) := by abel
      rw [h, hdec]; module
    rw [this, inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  have id := spa5r_facet_id (e4 := x 4 - x 0) (e5 := x 5 - x 0) (e6 := x 6 - x 0) (N := F.N 8)
    (N3 := F.N 3) (w := x 2 - x 6) (P := x 4 - x 3) (R := x 6 - x 3) (Y := x 0 - x 3)
    (pa := 1 - s) (pb := -t) (pk := 0) (ra := -s) (rb := -t) (rk := 1) (ya := -s) (yb := -t) (yk := 0)
    (by have h : x 4 - x 3 = (x 4 - x 0) - (x 3 - x 0) := by abel
        rw [h, e3]; module)
    (by have h : x 6 - x 3 = (x 6 - x 0) - (x 3 - x 0) := by abel
        rw [h, e3]; module)
    (by have h : x 0 - x 3 = -(x 3 - x 0) := by abel
        rw [h, e3]; module)
    h4 h5 (spa5r_ort F 8 4 3 (by decide) (by decide)) (spa5r_ort F 8 6 3 (by decide) (by decide))
  have hY := spa5r_negg F 8 0 3 (by decide) (by decide)
  generalize ⟪F.N 8, det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) • cross (x 2 - x 6) (F.N 3)⟫ = X at id ⊢
  have key : X * t = ⟪F.N 8, x 0 - x 3⟫ * (⟪F.N 3, x 6 - x 0⟫ * ((1 - s) * ⟪x 4 - x 0, x 2 - x 6⟫ - t * ⟪x 5 - x 0, x 2 - x 6⟫)) := by
    linear_combination id
  rw [← hz2] at key
  rw [key]; ring

theorem spa5b_frame1 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0))
    (hα : α < 0) (hβ : 0 < β) :
    0 < c1 ∧ 0 < s ∧ α * c1 < a ∧ b < β * c1 ∧ a * β - b * α < 0 := by
  have rel1 : ∀ t' : Fin 9, F.f t' (x 1) - F.f t' (x 0) = a * (F.f t' (x 4) - F.f t' (x 0)) +
      b * (F.f t' (x 5) - F.f t' (x 0)) + c1 * (F.f t' (x 6) - F.f t' (x 0)) := by
    intro t'
    have := congrArg (fun w => ⟪F.N t', w⟫) hx1
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at this
    linarith
  have rel2 : ∀ t' : Fin 9, F.f t' (x 2) - F.f t' (x 6) = α * (F.f t' (x 4) - F.f t' (x 0)) +
      β * (F.f t' (x 5) - F.f t' (x 0)) := by
    intro t'
    have := congrArg (fun w => ⟪F.N t', w⟫) hd
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at this
    linarith
  have rel3 : ∀ t' : Fin 9, F.f t' (x 3) - F.f t' (x 0) = s * (F.f t' (x 4) - F.f t' (x 0)) +
      t * (F.f t' (x 5) - F.f t' (x 0)) := by
    intro t'
    have := congrArg (fun w => ⟪F.N t', w⟫) hdec
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at this
    linarith
  have z0 := F.zero 0 0 (by decide); have z1 := F.zero 0 1 (by decide); have z2 := F.zero 0 2 (by decide)
  have y0 := F.zero 1 0 (by decide); have y1 := F.zero 1 1 (by decide); have y6 := F.zero 1 6 (by decide)
  have w3 := F.zero 3 0 (by decide); have w4 := F.zero 3 4 (by decide); have w5 := F.zero 3 5 (by decide)
  have w33 := F.zero 3 3 (by decide)
  have v0 := F.zero 2 0 (by decide); have v2 := F.zero 2 2 (by decide); have v5 := F.zero 2 5 (by decide)
  have u2 := F.zero 7 2 (by decide); have u3 := F.zero 7 3 (by decide); have u6 := F.zero 7 6 (by decide)
  have r1 := rel1 0; have r2 := rel2 0; have r3 := rel1 1; have r4 := rel2 1
  have r5 := rel1 3; have r6 := rel3 2; have r7 := rel2 7; have r8 := rel3 7; have r9 := rel1 7
  simp only [z0, z1, z2, y0, y1, y6, w3, w4, w5, v0, v5, u2, u3, u6, sub_zero, zero_sub] at r1 r2 r3 r4 r5 r6 r7 r8 r9
  have sg := spa5_abc (a := a) (b := b) (c1 := c1) (α := α) (β := β) (s := s) (t := t)
    (n4 := F.f 0 (x 4)) (n5 := F.f 0 (x 5)) (n6 := F.f 0 (x 6)) (k4 := F.f 1 (x 4)) (k5 := F.f 1 (x 5))
    (k2 := F.f 1 (x 2)) (u1 := F.f 3 (x 1)) (u6 := F.f 3 (x 6)) (v3 := F.f 2 (x 3)) (v4 := F.f 2 (x 4))
    (h0 := F.f 7 (x 0)) (h4 := F.f 7 (x 4)) (h5 := F.f 7 (x 5)) (h1 := F.f 7 (x 1))
    (by linarith) (by linarith) ht
    (F.neg 0 4 (by decide)) (F.neg 0 5 (by decide)) (F.neg 0 6 (by decide))
    (by linarith) (by linarith)
    (F.neg 1 4 (by decide)) (F.neg 1 2 (by decide))
    (by linarith) (by linarith)
    (F.neg 3 1 (by decide)) (F.neg 3 6 (by decide)) (by linarith)
    (F.neg 2 3 (by decide)) (F.neg 2 4 (by decide)) (by linarith)
    (F.neg 7 0 (by decide)) (F.neg 7 1 (by decide))
    (by linarith) (by linarith) (by linarith)
  exact ⟨sg.1, sg.2.1, sg.2.2.1, sg.2.2.2.1, sg.2.2.2.2.1⟩


set_option maxHeartbeats 4000000 in
/-- **The J0b S3r cell** (`G = <x2 - x6, x3 - x4> < 0`): view `Dm = (MD, w, N3)`, all letters derived (c1 < 1 supplied). -/
theorem spa5b_S3r {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hk : kOm x < 0) (hs1 : 1 < s)
    (hmid : J0MidLex x (x 3 - x 4) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) (hc1lt : c1 < 1)
    {lam mu h : ℝ} (hm : 0 ≤ mu) (hm1 : mu ≤ 1)
    (hX : x 6 - x 0 + lam • (x 2 - x 6) = (1 - mu) • (x 4 - x 0) + mu • (x 5 - x 0) + h • F.N 3)
    (hGneg : ⟪x 2 - x 6, x 3 - x 4⟫ < 0) : Gen.LexAny F := by
  obtain ⟨hq, hG, hα, hβ⟩ := spa5b_ctx F hd hk
  have hs0 : 0 < s := by linarith
  obtain ⟨hc1p, -, hP, hb1, hAB⟩ := spa5b_frame1 (F := F) hd hdec ht hx1 hα hβ
  have C : JbCtx F α β s t a b c1 := ⟨hq, hG, hα, hβ, hc1p, hs0, hP, hb1, hAB⟩
  have hsum := spa5_sum_neg F hd hk
  have hF := spa5m_F235_geom F hs0 hd hdec
  obtain ⟨hab_a, hab_b⟩ := spa5r_ab (F := F) hx1
  obtain ⟨hN3a, hN3b, hN⟩ := spa5r_N3facts F
  have hpos := spa5_Om_D_pos F
  have hDt : det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hpos; exact lt_irrefl _ hpos
  have hGm : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2 := by linarith
  have hGne : ⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2 ≠ 0 := hGm.ne'
  obtain ⟨u, v, ha, hb⟩ : ∃ u v : ℝ,
      ⟪x 4 - x 0, x 6 - x 0⟫ = u * ⟪x 4 - x 0, x 4 - x 0⟫ + v * ⟪x 4 - x 0, x 5 - x 0⟫ ∧
      ⟪x 5 - x 0, x 6 - x 0⟫ = u * ⟪x 4 - x 0, x 5 - x 0⟫ + v * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    refine ⟨(⟪x 4 - x 0, x 6 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 5 - x 0, x 6 - x 0⟫ * ⟪x 4 - x 0, x 5 - x 0⟫) /
      (⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2),
      (⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 6 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ * ⟪x 4 - x 0, x 6 - x 0⟫) /
      (⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2), ?_, ?_⟩
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hGne]; ring
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hGne]; ring
  obtain ⟨hT1, hT2⟩ := spa5b_Tq_geom hd ha hb hm hm1 hG hα hβ hsum hX
  obtain ⟨T, hTd⟩ : ∃ T, T = u * β + v * (-α) := ⟨_, rfl⟩
  rw [← hTd] at hT1 hT2
  have hTpos : 0 < T := by linarith
  obtain ⟨K, hKd⟩ : ∃ K, K = ⟪F.N 3, x 6 - x 0⟫ *
      (⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2) := ⟨_, rfl⟩
  have hK : K < 0 := by rw [hKd]; exact mul_neg_of_neg_of_pos hN hGm
  have dep : ∀ (pa pb pk : ℝ) (y : ℝ³), y = pa • (x 4 - x 0) + pb • (x 5 - x 0) + pk • (x 6 - x 0) →
      ⟪y, spa5r_MD x (F.N 3)⟫ = K * (pa * β - pb * α + pk * T) := by
    intro pa pb pk y hy
    rw [spa5r_depth (F := F) hd ha hb hy, hKd, hTd]; ring
  have dv : ∀ (i : Fin 7) (pa pb pk : ℝ), x i - x 6 = pa • (x 4 - x 0) + pb • (x 5 - x 0) + pk • (x 6 - x 0) →
      ⟪x i, spa5r_MD x (F.N 3)⟫ = ⟪x 6, spa5r_MD x (F.N 3)⟫ + K * (pa * β - pb * α + pk * T) := by
    intro i pa pb pk hy
    have := dep pa pb pk _ hy
    rw [inner_sub_left] at this; linarith
  have v0 := dv 0 0 0 (-1) (by module)
  have v1 := dv 1 a b (c1 - 1) (by
    have : x 1 - x 6 = (x 1 - x 0) - (x 6 - x 0) := by abel
    rw [this, hx1]; module)
  have v3 := dv 3 s t (-1) (by
    have : x 3 - x 6 = (x 3 - x 0) - (x 6 - x 0) := by abel
    rw [this, hdec]; module)
  have v4 := dv 4 1 0 (-1) (by module)
  have v5 := dv 5 0 1 (-1) (by module)
  have v2 : ⟪x 2, spa5r_MD x (F.N 3)⟫ = ⟪x 6, spa5r_MD x (F.N 3)⟫ := by
    have := spa5r_wMD x (F.N 3); rw [inner_sub_left] at this; linarith
  have hN3w : ⟪F.N 3, x 2 - x 6⟫ = 0 := by
    rw [hd, inner_add_right, real_inner_smul_right, real_inner_smul_right, hN3a, hN3b]; ring
  have w4 : ⟪x 4 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w]
  have wB : ⟪x 5 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w, real_inner_comm (x 4 - x 0)]
  have hww : ⟪x 2 - x 6, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 2 - x 6⟫ + β * ⟪x 5 - x 0, x 2 - x 6⟫ := by
    nth_rewrite 1 [hd]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hww0 : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := by
    rw [hww, w4, wB]
    have key : ⟪x 5 - x 0, x 5 - x 0⟫ * (α * (α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫) +
        β * (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)) =
        (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫) ^ 2 +
          α ^ 2 * (⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2) := by ring
    have : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ * (α * (α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫) +
        β * (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)) := by
      rw [key]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_neg hα) hGm)
    exact pos_of_mul_pos_right this hq.le
  have hN30 : 0 < ⟪F.N 3, F.N 3⟫ := by
    refine real_inner_self_pos.2 ?_
    intro h0; rw [h0] at hN; simp at hN
  have hwN : ⟪x 2 - x 6, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact hN3w
  -- G and the chain
  have eB : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
    have : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
    rw [this, hdec]; module
  have ey : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    have : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
    rw [this, hdec]; module
  have hGeq : ⟪x 2 - x 6, x 3 - x 4⟫ = (s - 1) * ⟪x 4 - x 0, x 2 - x 6⟫ + t * ⟪x 5 - x 0, x 2 - x 6⟫ := by
    rw [eB, spa5n_inner_w, real_inner_comm (x 2 - x 6) (x 4 - x 0), real_inner_comm (x 2 - x 6) (x 5 - x 0)]
  have hG' := hGneg
  rw [hGeq, w4, wB] at hG'
  have chain := spa5b_chain hmid hGneg
  have hBy : 0 ≤ (s - 1) * s * ⟪x 4 - x 0, x 4 - x 0⟫ + ((s - 1) * (t - 1) + t * s) * ⟪x 4 - x 0, x 5 - x 0⟫ +
      t * (t - 1) * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    have e : ⟪x 3 - x 4, x 3 - x 5⟫ = (s - 1) * s * ⟪x 4 - x 0, x 4 - x 0⟫ +
        ((s - 1) * (t - 1) + t * s) * ⟪x 4 - x 0, x 5 - x 0⟫ + t * (t - 1) * ⟪x 5 - x 0, x 5 - x 0⟫ := by
      rw [eB, ey, jb_gram] <;> ring
    have h1 : ⟪x 3 - x 4, x 3 - x 5⟫ = ⟪x 3 - x 4, x 3 - x 4⟫ + ⟪x 3 - x 4, x 4 - x 5⟫ := by
      rw [← inner_add_right]; congr 1; abel
    rw [← e, h1]
    nlinarith [real_inner_self_nonneg (x := x 3 - x 4), real_inner_comm (x 3 - x 4) (x 4 - x 5), chain]
  have L6 : ⟪x 4 - x 0, x 2 - x 6⟫ < 0 := by
    rw [w4]; exact jb_L6 hG hq hs1 ht hα hβ hG'
  have L8 : s * ⟪x 4 - x 0, x 2 - x 6⟫ + (t - 1) * ⟪x 5 - x 0, x 2 - x 6⟫ < 0 := by
    rw [w4, wB]; exact jb_L8 hG hq hs1 ht hα hβ hBy hG'
  have L9 : 0 < a * ⟪x 4 - x 0, x 2 - x 6⟫ + b * ⟪x 5 - x 0, x 2 - x 6⟫ :=
    jb_L9 hab_b hβ (by rw [← hww]; exact hww0) hAB L6
  have L7 : 0 < ⟪x 4 - x 3, x 2 - x 6⟫ := by
    have : ⟪x 4 - x 3, x 2 - x 6⟫ = -⟪x 2 - x 6, x 3 - x 4⟫ := by
      have e : x 4 - x 3 = -(x 3 - x 4) := by abel
      rw [e, inner_neg_left, real_inner_comm]
    rw [this]; linarith
  -- facets
  obtain ⟨k1, hk1, e1⟩ := spa5b_N1_eq hd hdec ht hx1 C
  obtain ⟨k4, hk4, e4⟩ := spa5b_N4_eq hd hdec ht hx1 C
  obtain ⟨k6, hk6, e6⟩ := spa5b_N6_eq hd hdec ht hx1 C
  have f7 := spa5b_N7_neg hd hdec ht hx1 C
  have f5 := spa5b_N5_iff hd hdec ht hx1 C hc1lt.le
  have f3 := spa5r_N3MD x (F.N 3)
  have f8 : 0 < ⟪F.N 8, spa5r_MD x (F.N 3)⟫ := by
    have e8 := spa5b_N8 hd hdec ht hx1 C
    have hY := spa5r_negg F 8 0 3 (by decide) (by decide)
    have : 0 < (⟪F.N 8, x 0 - x 3⟫ * ⟪F.N 3, x 6 - x 0⟫) * ⟪x 4 - x 3, x 2 - x 6⟫ :=
      mul_pos (mul_pos_of_neg_of_neg hY hN) L7
    rw [← e8] at this
    exact pos_of_mul_pos_right (by rwa [mul_comm] at this) ht.le
  -- nonvanishing / lex trichotomy
  have nz : ∀ i : Fin 9, F.N i ≠ 0 →
      ¬ (⟪F.N i, spa5r_MD x (F.N 3)⟫ = 0 ∧ ⟪F.N i, F.N 3⟫ = 0 ∧ ⟪F.N i, x 2 - x 6⟫ = 0) := by
    intro i hi ⟨c1', c2', c3'⟩
    exact spa5r_notall0 hi hDt hwN hww0 hN30 c1' c2' c3'
  have n0 : F.N 0 ≠ 0 := spa5r_N_ne 0 4 0 (by decide) (by decide)
  have n2 : F.N 2 ≠ 0 := spa5r_N_ne 2 4 0 (by decide) (by decide)
  set MD := spa5r_MD x (F.N 3) with hMDd
  have triDm : ∀ i : Fin 9, F.N i ≠ 0 →
      FacLex F levDm ![MD, 0, 0] i true ∨ FacLex F levDm ![MD, 0, 0] i false := by
    intro i hi
    rcases spa5r_lex_tri (a := ⟪F.N i, MD⟫) (b := ⟪F.N i, x 2 - x 6⟫) (c := ⟪F.N i, F.N 3⟫) (by
      rintro ⟨c1', c2', c3'⟩
      exact nz i hi ⟨c1', c3', c2'⟩) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have x012 : ¬ (FacLex F levDm ![MD, 0, 0] 0 false ∧ FacLex F levDm ![MD, 0, 0] 2 true) := by
    rintro ⟨h0, h2⟩
    obtain ⟨k2, hk2, e2⟩ := spa5b_N2_eq hd hdec ht hx1 C
    have hX2 : 0 ≤ ⟪F.N 2, MD⟫ := by
      have h2' : LexPos3 ⟪F.N 2, MD⟫ ⟪F.N 2, x 2 - x 6⟫ ⟪F.N 2, F.N 3⟫ := h2
      rcases h2' with p | ⟨p, -⟩
      · exact p.le
      · exact p.ge
    have hwB0 : 0 ≤ ⟪x 5 - x 0, x 2 - x 6⟫ := by
      rw [e2] at hX2
      by_contra hc; push Not at hc
      nlinarith [mul_pos hk2 (neg_pos.2 hc)]
    have e0 := spa5b_N0_eq hd hdec ht hx1 C
    have hY0 := spa5r_negg F 0 4 0 (by decide) (by decide)
    have hYH : 0 < ⟪F.N 0, x 4 - x 0⟫ * ⟪F.N 3, x 6 - x 0⟫ := mul_pos_of_neg_of_neg hY0 hN
    have Qneg : (a - α * c1) * ⟪x 4 - x 0, x 2 - x 6⟫ + (b - β * c1) * ⟪x 5 - x 0, x 2 - x 6⟫ < 0 := by
      nlinarith [mul_pos (sub_pos.2 hP) (neg_pos.2 L6), mul_nonneg (show 0 ≤ β * c1 - b by linarith) hwB0]
    have hpr : 0 < (⟪F.N 0, x 4 - x 0⟫ * ⟪F.N 3, x 6 - x 0⟫) *
        (-((a - α * c1) * ⟪x 4 - x 0, x 2 - x 6⟫ + (b - β * c1) * ⟪x 5 - x 0, x 2 - x 6⟫)) :=
      mul_pos hYH (neg_pos.2 Qneg)
    rw [← e0] at hpr
    have hX0 : 0 < ⟪F.N 0, MD⟫ := pos_of_mul_pos_right (by rwa [mul_comm] at hpr) (by linarith)
    have h0' : LexPos3 (-⟪F.N 0, MD⟫) (-⟪F.N 0, x 2 - x 6⟫) (-⟪F.N 0, F.N 3⟫) := h0
    rcases h0' with p | ⟨p, -⟩ <;> linarith
  have d35 : ⟪x 3, MD⟫ < ⟪x 5, MD⟫ := by
    rw [v3, v5]
    have := spa5r_cmp hK (show (0 * β - 1 * α + -1 * T) < (s * β - t * α + -1 * T) by linarith)
    linarith
  have d60 : ⟪x 6, MD⟫ < ⟪x 0, MD⟫ := by
    rw [v0]; nlinarith [mul_neg_of_neg_of_pos hK hTpos]
  have d61 : ⟪x 6, MD⟫ < ⟪x 1, MD⟫ := by
    rw [v1]
    have : a * β - b * α + (c1 - 1) * T < 0 := by nlinarith [mul_pos (sub_pos.2 hc1lt) hTpos]
    have := mul_pos_of_neg_of_neg hK this
    linarith
  have d52 : ⟪x 5, MD⟫ ≤ ⟪x 2, MD⟫ := by
    rw [v5, v2]
    have := spa5r_cmp_le hK (show (0 : ℝ) ≤ 0 * β - 1 * α + -1 * T by linarith)
    linarith
  have d26N : ⟪x 2, F.N 3⟫ = ⟪x 6, F.N 3⟫ := by
    rw [inner_sub_right] at hN3w
    have c2 := real_inner_comm (x 2) (F.N 3)
    have c6 := real_inner_comm (x 6) (F.N 3)
    linarith
  have d26w : ⟪x 6, x 2 - x 6⟫ < ⟪x 2, x 2 - x 6⟫ := by
    have := hww0; rw [inner_sub_left] at this; linarith
  refine spa5b_Dm_of_letters ⟨?_, ?_, ?_, ?_, f7, f8, f3, hN3w, triDm 0 n0, triDm 2 n2, x012, d35, d52, v2, d26N, d26w,
    d60, d61⟩
  · rw [e1]; exact mul_pos hk1 L9
  · rw [e4]; exact mul_pos hk4 (neg_pos.2 L6)
  · exact f5.1.2 hc1lt
  · rw [e6]
    have : ⟪x 3 - x 5, x 2 - x 6⟫ = s * ⟪x 4 - x 0, x 2 - x 6⟫ + (t - 1) * ⟪x 5 - x 0, x 2 - x 6⟫ := by
      have : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := ey
      rw [this, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [this]; exact mul_neg_of_pos_of_neg hk6 L8

/-- **J0b S3 composer.**  `ResJ0bT` off adjacent S2, gate `G = <x2 - x6, x3 - x4>`: `G < 0` (S3r) is closed by `Dm`
(all letters derived; `c1 < 1` is a hypothesis); `¬ G < 0` (S3f, including the excluded `G = 0`) uses the SPINEA5R pair
through the explicit letter hypotheses `hDp`, `hD` (for an arbitrary split `Bq`). -/
theorem spa5b_cell {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0bT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 3 - x 4) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) (hc1lt : c1 < 1)
    {lam mu h : ℝ} (hm : 0 ≤ mu) (hm1 : mu ≤ 1)
    (hX : x 6 - x 0 + lam • (x 2 - x 6) = (1 - mu) • (x 4 - x 0) + mu • (x 5 - x 0) + h • F.N 3)
    (Bq : Prop)
    (hDp : ¬ ⟪x 2 - x 6, x 3 - x 4⟫ < 0 → ¬ Bq → LettersDp F (spa5r_MD x (F.N 3)))
    (hD : ¬ ⟪x 2 - x 6, x 3 - x 4⟫ < 0 → Bq → LettersD F (spa5r_MD x (F.N 3))) : Gen.LexAny F := by
  obtain ⟨⟨hk, hs1, -, -⟩, hleft⟩ := hT
  have hmid : J0MidLex x (x 3 - x 4) (x 4 - x 0) := by
    rcases hleft with h' | ⟨-, -, -, h'⟩
    · exact absurd h' hn
    · exact h'
  by_cases hG : ⟪x 2 - x 6, x 3 - x 4⟫ < 0
  · exact spa5b_S3r hk hs1 hmid hd hdec ht hx1 hc1lt hm hm1 hX hG
  · exact spa5r_cover Bq (hDp hG) (hD hG)

/-! Satisfiable instances of the pure lemmas. -/
example : True := by
  have := jb_L6 (g := 1) (c := 0) (q := 1) (s := 2) (t := 1 / 2) (α := -1) (β := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have := jb_L8 (g := 1) (c := 0) (q := 1) (s := 2) (t := 1 / 2) (α := -1) (β := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have := jb_L9 (a := -1) (b := 1 / 4) (w4 := -1) (wB := 1) (α := -1) (β := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  trivial

end Minimality.T24.OSpec
