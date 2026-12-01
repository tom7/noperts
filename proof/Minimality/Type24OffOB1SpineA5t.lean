module

public import Minimality.Type24OffOB1SpineA5s

/-!
# Type 24 off-`OB1`, A5 / S3, `J0b`: the forward chain `S3f` and the closed cell (job J0BS3-C)

nopert229 notes/SPINEA5-SPEC.md, sections J0BS3 / J0BS3-L.  `jb_c1_lt` derives `c1 < 1` (from `spa5p_c1_le` and the
frame letters `b1`, `b4`); `spa5b_G_ne` excludes the gate tie `G = 0` under `J0MidLex`; `spa5b_S3f` closes the side
`G > 0` through `spa5r_cover` (views `D'` / `D`, the `Tq = be ∧ w4 ≤ 0` branch via `mu = 0`, `lam ∈ (0,1)`).
* `spa5b_cell'`: `ResJ0bT` with `¬ Q45S2AdjJ0` gives `Gen.LexAny F` (no remaining letter hypotheses);
* `spa5b_resJ0bU`, `spa5b_resJ0bF`: `Q45S2AdjJ0 ∨ LexAny`, as `spa5w_resJ0aF` for `J0a`.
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

/-! # J0BS3-C: J0b S3 cell, `c1 < 1` and the S3f letters derived. -/

/-- `wB > 0` on S3f (`G > 0`). -/
theorem jb_wB {g c q s t α β : ℝ} (hg : 0 < g) (hGm : c ^ 2 < g * q) (hs : 1 < s) (ht : 0 < t) (hα : α < 0)
    (hβ : 0 < β) (hG : 0 < (s - 1) * (α * g + β * c) + t * (α * c + β * q)) : 0 < α * c + β * q := by
  by_contra h
  push Not at h
  have hq : 0 < q := by
    by_contra hq; push Not at hq
    nlinarith [mul_nonneg hg.le (neg_nonneg.2 hq), sq_nonneg c]
  have hw4 : 0 < α * g + β * c := by
    by_contra h4; push Not at h4
    nlinarith [mul_nonneg (sub_nonneg.2 hs.le) (neg_nonneg.2 h4), mul_nonneg ht.le (neg_nonneg.2 h)]
  have hc : 0 < c := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.2 hα.le) hg.le, mul_nonneg hβ.le (neg_nonneg.2 hc)]
  nlinarith [mul_pos hq hw4, mul_pos hc hc, mul_nonneg hc.le (neg_nonneg.2 h), mul_pos (neg_pos.2 hα) (sub_pos.2 hGm)]

theorem jb_lam {u v α β lam : ℝ} (hS : α + β < 0) (h : lam * (α + β) = 1 - u - v)
    (hp : (u + v - 1) * (u + v + α + β - 1) ≤ 0) : 0 ≤ lam ∧ lam ≤ 1 := by
  have e1 : u + v - 1 = -(lam * (α + β)) := by linear_combination h
  have e2 : u + v + α + β - 1 = (α + β) * (1 - lam) := by linear_combination h
  rw [e1, e2] at hp
  have hS2 : 0 < (α + β) ^ 2 := sq_pos_of_neg hS
  have : 0 ≤ lam * (1 - lam) := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos hS2 (neg_pos.2 hc)]
  constructor <;> nlinarith

theorem jb_triv (n a : ℝ³) : ⟪n, cross a n⟫ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross]
  simp
  ring

theorem jb_triv2 (n a : ℝ³) (h : ℝ) : ⟪n, cross a (h • n)⟫ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross,
    PiLp.smul_apply, smul_eq_mul]
  simp
  ring

theorem spa5b_lit {n e4 e5 : ℝ³} {u v h α β : ℝ} :
    ⟪n, cross (e5 - e4) ((u • e4 + v • e5 + h • n) - e4)⟫ = -(u + v - 1) * det3 e4 e5 n ∧
    ⟪n, cross (e5 - e4) ((α • e4 + β • e5) + ((u • e4 + v • e5 + h • n) - e4))⟫ =
      -(u + v + α + β - 1) * det3 e4 e5 n := by
  constructor <;>
  · simp only [det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp
    ring

/-- `G = 0` is empty on the J0b locus (the `J0MidLex` chain forces `z4 = z5`, hence `B = 0`). -/
theorem spa5b_G_ne (F : S0xFac 9 s0x_S24 x) {s t α β : ℝ} (hmid : J0MidLex x (x 3 - x 4) (x 4 - x 0))
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hsum : α + β < 0)
    (hG0 : ⟪x 2 - x 6, x 3 - x 4⟫ = 0) : False := by
  have eB : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
    have : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
    rw [this, hdec]; module
  have h45 : ⟪x 4 - x 5, x 3 - x 4⟫ = 0 := by
    have n45 : ⟪x 4 - x 5, x 3 - x 4⟫ = -⟪x 5 - x 4, x 3 - x 4⟫ := by
      rw [← inner_neg_left, neg_sub]
    rcases hmid with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · have a' : 0 ≤ ⟪x 4 - x 6, x 3 - x 4⟫ := by rcases a with a | a; exacts [a.le, a.1.ge]
      have b' : 0 ≤ ⟪x 5 - x 4, x 3 - x 4⟫ := by rcases b with a | a; exacts [a.le, a.1.ge]
      have c' : 0 ≤ ⟪x 2 - x 5, x 3 - x 4⟫ := by rcases c with a | a; exacts [a.le, a.1.ge]
      have : ⟪x 2 - x 6, x 3 - x 4⟫ = ⟪x 4 - x 6, x 3 - x 4⟫ + ⟪x 5 - x 4, x 3 - x 4⟫ + ⟪x 2 - x 5, x 3 - x 4⟫ := by
        simp only [← inner_add_left]; congr 1; abel
      linarith
    · have a' : 0 ≤ ⟪x 5 - x 2, x 3 - x 4⟫ := by rcases a with a | a; exacts [a.le, a.1.ge]
      have b' : 0 ≤ ⟪x 4 - x 5, x 3 - x 4⟫ := by rcases b with a | a; exacts [a.le, a.1.ge]
      have c' : 0 ≤ ⟪x 6 - x 4, x 3 - x 4⟫ := by rcases c with a | a; exacts [a.le, a.1.ge]
      have : ⟪x 6 - x 2, x 3 - x 4⟫ = ⟪x 5 - x 2, x 3 - x 4⟫ + ⟪x 4 - x 5, x 3 - x 4⟫ + ⟪x 6 - x 4, x 3 - x 4⟫ := by
        simp only [← inner_add_left]; congr 1; abel
      have h62 : ⟪x 6 - x 2, x 3 - x 4⟫ = -⟪x 2 - x 6, x 3 - x 4⟫ := by
        rw [← inner_neg_left, neg_sub]
      linarith
  have e45 : ⟪x 4 - x 5, x 3 - x 4⟫ = ⟪x 4 - x 0, x 3 - x 4⟫ - ⟪x 5 - x 0, x 3 - x 4⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have eG : ⟪x 2 - x 6, x 3 - x 4⟫ = α * ⟪x 4 - x 0, x 3 - x 4⟫ + β * ⟪x 5 - x 0, x 3 - x 4⟫ := by
    rw [hd, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have eBB : ⟪x 3 - x 4, x 3 - x 4⟫ = (s - 1) * ⟪x 4 - x 0, x 3 - x 4⟫ + t * ⟪x 5 - x 0, x 3 - x 4⟫ := by
    nth_rewrite 1 [eB]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hp : ⟪x 4 - x 0, x 3 - x 4⟫ = 0 := by
    have hpq : ⟪x 4 - x 0, x 3 - x 4⟫ - ⟪x 5 - x 0, x 3 - x 4⟫ = 0 := by linarith
    have hG1 : α * ⟪x 4 - x 0, x 3 - x 4⟫ + β * ⟪x 5 - x 0, x 3 - x 4⟫ = 0 := by linarith
    have : (α + β) * ⟪x 4 - x 0, x 3 - x 4⟫ = 0 := by linear_combination hG1 + β * hpq
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have hq : ⟪x 5 - x 0, x 3 - x 4⟫ = 0 := by linarith
  have hB0 : ⟪x 3 - x 4, x 3 - x 4⟫ = 0 := by rw [eBB, hp, hq]; ring
  have : x 3 - x 4 = 0 := inner_self_eq_zero.1 hB0
  have T := M4.type24OfFac F
  exact absurd (T.inj (sub_eq_zero.1 this)) (by decide)

/-- `c1 < 1` on J0b from the frame letters (`a4, a5 ≥ 1`, `ω3 > 0`, `b1`, `b4`) and `s > 1`. -/
theorem jb_c1_lt {F : S0xFac 9 s0x_S24 x} {s t α β a b c1 : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 1 < s) (ht : 0 < t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) : c1 < 1 := by
  have hle := spa5p_c1_le (F := F) hd hdec (by linarith) ht h4 h5 hω hx1
  refine lt_of_le_of_ne hle ?_
  intro hc1
  have T := M4.type24OfFac F
  have n3 : ∀ i j : Fin 7, ⟪F.N 3, x i - x j⟫ = F.f 3 (x i) - F.f 3 (x j) := fun i j => F.inner_sub 3 i j
  have hrep : ∀ v : Fin 7, x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) +
      oblX6 x v • (x 6 - x 1) := fun v => by
    have := T.rep v
    rw [← sub_eq_iff_eq_add'] at this
    rw [← this]; abel
  have z0 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  have h26 : F.f 3 (x 2) = F.f 3 (x 6) := by have := n3 2 6; have := spa5n_S3 (F := F) hd; linarith
  have h6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have f1 : F.f 3 (x 1) = c1 * F.f 3 (x 6) := by
    have := congrArg (fun w => ⟪F.N 3, w⟫) hx1
    simp only [inner_add_right, real_inner_smul_right] at this
    have e4 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by rw [n3, F.zero 3 4 (by decide), z0]; ring
    have e5 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by rw [n3, F.zero 3 5 (by decide), z0]; ring
    rw [e4, e5, n3, n3, z0] at this
    linarith
  have key : ∀ v : Fin 7, F.f 3 (x v) = 0 → oblX0 x v = 1 := by
    intro v hv
    have := congrArg (fun w => ⟪F.N 3, w⟫) (hrep v)
    simp only [inner_add_right, real_inner_smul_right, n3] at this
    rw [hv, z0, h26, f1] at this
    have e : F.f 3 (x 6) * (c1 * (oblX0 x v + oblX2 x v + oblX6 x v - 1) - (oblX2 x v + oblX6 x v)) = 0 := by
      linear_combination this
    have := (mul_eq_zero.1 e).resolve_left h6.ne
    rw [hc1] at this
    linarith
  have a3 := key 3 (F.zero 3 3 (by decide))
  have a4 := key 4 (F.zero 3 4 (by decide))
  have a5 := key 5 (F.zero 3 5 (by decide))
  have n0 : ∀ i j : Fin 7, ⟪F.N 0, x i - x j⟫ = F.f 0 (x i) - F.f 0 (x j) := fun i j => F.inner_sub 0 i j
  have f0c : ∀ v : Fin 7, F.f 0 (x v) = oblX6 x v * F.f 0 (x 6) := by
    intro v
    have := congrArg (fun w => ⟪F.N 0, w⟫) (hrep v)
    simp only [inner_add_right, real_inner_smul_right, n0] at this
    rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at this
    linarith
  have h06 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have h05 : F.f 0 (x 5) < 0 := F.neg 0 5 (by decide)
  have c5 : 0 < oblX6 x 5 := by
    have := f0c 5
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.2 hc) (neg_nonneg.2 h06.le)]
  have hc3 : oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
    have := congrArg (fun w => ⟪F.N 0, w⟫) hdec
    simp only [inner_add_right, real_inner_smul_right, n0] at this
    rw [F.zero 0 0 (by decide), f0c 3, f0c 4, f0c 5] at this
    have e : F.f 0 (x 6) * (oblX6 x 3 - (s * oblX6 x 4 + t * oblX6 x 5)) = 0 := by linear_combination this
    have := (mul_eq_zero.1 e).resolve_left h06.ne
    linarith
  rw [a3, a4] at b1
  rw [a4, a5] at b4
  rw [hc3] at b1
  nlinarith [mul_pos (sub_pos.2 hs) (show 0 < oblX6 x 4 by linarith), mul_pos ht c5]

set_option maxHeartbeats 16000000 in
/-- **The J0b S3f cell** (`G = <x2 - x6, x3 - x4> > 0`): the SPINEA5R pair `D'` / `D` with all letters derived
(`c1 < 1` supplied; `lam in [0,1]` is the crossing parameter along `x2 - x6`).  `hv` (x 6 not directly over x 4
along `N3`) replaces the S4 locus: it is only used for `lam ≠ 0`. -/
theorem spa5b_S3f {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hk : kOm x < 0) (hs1 : 1 < s)
    (hmid : J0MidLex x (x 3 - x 4) (x 4 - x 0)) (hS2 : ¬ Q45S2LocusJ0_e34 x) (hv : ∀ h : ℝ, x 6 - x 4 ≠ h • F.N 3) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) (hc1lt : c1 < 1)
    {lam mu h : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hm : 0 ≤ mu) (hm1 : mu ≤ 1)
    (hX : x 6 - x 0 + lam • (x 2 - x 6) = (1 - mu) • (x 4 - x 0) + mu • (x 5 - x 0) + h • F.N 3)
    (hGnn : ¬ ⟪x 2 - x 6, x 3 - x 4⟫ < 0) : Gen.LexAny F := by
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
  have hN3w' : ⟪F.N 3, x 6 - x 2⟫ = 0 := by
    rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_right, hN3w, neg_zero]
  have eB : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
    have : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
    rw [this, hdec]; module
  have hGeq : ⟪x 2 - x 6, x 3 - x 4⟫ = (s - 1) * ⟪x 4 - x 0, x 2 - x 6⟫ + t * ⟪x 5 - x 0, x 2 - x 6⟫ := by
    rw [eB, spa5n_inner_w, real_inner_comm (x 2 - x 6) (x 4 - x 0), real_inner_comm (x 2 - x 6) (x 5 - x 0)]
  have hGpos : 0 < ⟪x 2 - x 6, x 3 - x 4⟫ :=
    lt_of_le_of_ne (not_lt.1 hGnn) (fun h0 => spa5b_G_ne F hmid hd hdec hsum h0.symm)
  have hG' := hGpos
  rw [hGeq, w4, wB] at hG'
  have hg0 : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := by
    have T := M4.type24OfFac F
    exact real_inner_self_pos.2 (sub_ne_zero.2 (fun h => absurd (T.inj h) (by decide)))
  have hwB : 0 < ⟪x 5 - x 0, x 2 - x 6⟫ := by
    rw [wB]; exact jb_wB hg0 (by linarith) hs1 ht hα hβ hG'
  have hQ : (a - α * c1) * ⟪x 4 - x 0, x 2 - x 6⟫ + (b - β * c1) * ⟪x 5 - x 0, x 2 - x 6⟫ < 0 := by
    by_cases hc : 0 ≤ ⟪x 4 - x 0, x 5 - x 0⟫
    · have Q := spa5r_Q012 (a := a) (b := b) (c1 := c1) (A := -α) (be := β) (g := ⟪x 4 - x 0, x 4 - x 0⟫)
        (c := ⟪x 4 - x 0, x 5 - x 0⟫) (q := ⟪x 5 - x 0, x 5 - x 0⟫) hq (by linarith) (by linarith)
        (by linarith) (by linarith) hb1 hc (by linarith) (by rw [wB] at hwB; linarith)
      rw [w4, wB]; nlinarith [Q]
    · push Not at hc
      have h4n : ⟪x 4 - x 0, x 2 - x 6⟫ < 0 := by
        rw [w4]; nlinarith [mul_pos (neg_pos.2 hα) hg0, mul_pos hβ (neg_pos.2 hc)]
      nlinarith [mul_pos (sub_pos.2 hP) (neg_pos.2 h4n), mul_pos (sub_pos.2 hb1) hwB]
  -- facets
  obtain ⟨k1, hk1, e1⟩ := spa5b_N1_eq hd hdec ht hx1 C
  obtain ⟨k4, hk4, e4⟩ := spa5b_N4_eq hd hdec ht hx1 C
  obtain ⟨k2, hk2, e2⟩ := spa5b_N2_eq hd hdec ht hx1 C
  have f7 := spa5b_N7_neg hd hdec ht hx1 C
  have f5 := (spa5b_N5_iff hd hdec ht hx1 C hc1lt.le).1.2 hc1lt
  have f3 := spa5r_N3MD x (F.N 3)
  have f2 : 0 < ⟪F.N 2, spa5r_MD x (F.N 3)⟫ := by rw [e2]; exact mul_pos hk2 hwB
  have f0 : 0 < ⟪F.N 0, spa5r_MD x (F.N 3)⟫ := by
    have e0 := spa5b_N0_eq hd hdec ht hx1 C
    have hY0 := spa5r_negg F 0 4 0 (by decide) (by decide)
    have hYH : 0 < ⟪F.N 0, x 4 - x 0⟫ * ⟪F.N 3, x 6 - x 0⟫ := mul_pos_of_neg_of_neg hY0 hN
    have hpr : 0 < (⟪F.N 0, x 4 - x 0⟫ * ⟪F.N 3, x 6 - x 0⟫) *
        (-((a - α * c1) * ⟪x 4 - x 0, x 2 - x 6⟫ + (b - β * c1) * ⟪x 5 - x 0, x 2 - x 6⟫)) :=
      mul_pos hYH (neg_pos.2 hQ)
    rw [← e0] at hpr
    exact pos_of_mul_pos_right (by rwa [mul_comm] at hpr) (by linarith)
  have f8 : ⟪F.N 8, spa5r_MD x (F.N 3)⟫ < 0 := by
    have e8 := spa5b_N8 hd hdec ht hx1 C
    have hY := spa5r_negg F 8 0 3 (by decide) (by decide)
    have L7 : ⟪x 4 - x 3, x 2 - x 6⟫ < 0 := by
      have : ⟪x 4 - x 3, x 2 - x 6⟫ = -⟪x 2 - x 6, x 3 - x 4⟫ := by
        have e : x 4 - x 3 = -(x 3 - x 4) := by abel
        rw [e, inner_neg_left, real_inner_comm]
      rw [this]; linarith
    have : (⟪F.N 8, x 0 - x 3⟫ * ⟪F.N 3, x 6 - x 0⟫) * ⟪x 4 - x 3, x 2 - x 6⟫ < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hY hN) L7
    rw [← e8] at this
    by_contra hge; push Not at hge
    nlinarith [mul_nonneg hge ht.le]
  have n1 : F.N 1 ≠ 0 := spa5r_N_ne 1 4 0 (by decide) (by decide)
  have n4 : F.N 4 ≠ 0 := spa5r_N_ne 4 1 0 (by decide) (by decide)
  have n5 : F.N 5 ≠ 0 := spa5r_N_ne 5 0 1 (by decide) (by decide)
  have n6 : F.N 6 ≠ 0 := spa5r_N_ne 6 0 2 (by decide) (by decide)
  have nz : ∀ i : Fin 9, F.N i ≠ 0 → ∀ (w' : ℝ³) (hw' : w' = x 2 - x 6 ∨ w' = x 6 - x 2),
      ¬ (⟪F.N i, spa5r_MD x (F.N 3)⟫ = 0 ∧ ⟪F.N i, F.N 3⟫ = 0 ∧ ⟪F.N i, w'⟫ = 0) := by
    intro i hi w' hw' ⟨c1', c2', c3'⟩
    have c3'' : ⟪F.N i, x 2 - x 6⟫ = 0 := by
      rcases hw' with rfl | rfl
      · exact c3'
      · rw [show x 2 - x 6 = -(x 6 - x 2) by abel, inner_neg_right, c3', neg_zero]
    exact spa5r_notall0 hi hDt hwN hww0 hN30 c1' c2' c3''
  set MD := spa5r_MD x (F.N 3) with hMDd
  have hneg : ∀ y : ℝ³, ⟪y, x 6 - x 2⟫ = -⟪y, x 2 - x 6⟫ := by
    intro y; rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_right]
  have triDp : ∀ i : Fin 9, F.N i ≠ 0 →
      FacLex F levDp ![MD, 0, 0] i true ∨ FacLex F levDp ![MD, 0, 0] i false := by
    intro i hi
    rcases spa5r_lex_tri (a := ⟪F.N i, MD⟫) (b := ⟪F.N i, -F.N 3⟫) (c := ⟪F.N i, x 6 - x 2⟫) (by
      rintro ⟨c1', c2', c3'⟩
      refine nz i hi (x 6 - x 2) (Or.inr rfl) ⟨c1', ?_, c3'⟩
      rw [inner_neg_right] at c2'; linarith) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have triD : ∀ i : Fin 9, F.N i ≠ 0 →
      FacLex F levD ![MD, 0, 0] i true ∨ FacLex F levD ![MD, 0, 0] i false := by
    intro i hi
    rcases spa5r_lex_tri (a := ⟪F.N i, MD⟫) (b := ⟪F.N i, x 6 - x 2⟫) (c := ⟪F.N i, F.N 3⟫) (by
      rintro ⟨c1', c2', c3'⟩
      exact nz i hi (x 6 - x 2) (Or.inr rfl) ⟨c1', c3', c2'⟩) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hw4Dp : FacLex F levDp ![MD, 0, 0] 4 true → ⟪x 4 - x 0, x 2 - x 6⟫ ≤ 0 := by
    intro hh
    have hh' : LexPos3 ⟪F.N 4, MD⟫ ⟪F.N 4, -F.N 3⟫ ⟪F.N 4, x 6 - x 2⟫ := hh
    rw [e4] at hh'
    rcases hh' with p | ⟨p, -⟩
    · by_contra hc; push Not at hc; nlinarith [mul_pos hk4 hc]
    · have := (mul_eq_zero.1 p).resolve_left hk4.ne'; linarith
  have hsel : ⟪x 4 - x 0, x 2 - x 6⟫ ≤ 0 → 0 < a * ⟪x 4 - x 0, x 2 - x 6⟫ + b * ⟪x 5 - x 0, x 2 - x 6⟫ :=
    fun hw => spa5r_sel hab_a hab_b hw hwB
  have d35 : ⟪x 3, MD⟫ < ⟪x 5, MD⟫ := by
    rw [v3, v5]
    have := spa5r_cmp hK (show (0 * β - 1 * α + -1 * T) < (s * β - t * α + -1 * T) by linarith)
    linarith
  have d40 : ⟪x 4, MD⟫ < ⟪x 0, MD⟫ := by
    rw [v4, v0]
    have := spa5r_cmp hK (show (0 * β - 0 * α + -1 * T) < (1 * β - 0 * α + -1 * T) by linarith)
    linarith
  have d60 : ⟪x 6, MD⟫ < ⟪x 0, MD⟫ := by
    rw [v0]; nlinarith [mul_neg_of_neg_of_pos hK hTpos]
  have d61 : ⟪x 6, MD⟫ < ⟪x 1, MD⟫ := by
    rw [v1]
    have : a * β - b * α + (c1 - 1) * T < 0 := by nlinarith [mul_pos (sub_pos.2 hc1lt) hTpos]
    have := mul_pos_of_neg_of_neg hK this
    linarith
  have d26N : ⟪x 2, F.N 3⟫ = ⟪x 6, F.N 3⟫ := by
    rw [inner_sub_right] at hN3w
    have c2 := real_inner_comm (x 2) (F.N 3)
    have c6 := real_inner_comm (x 6) (F.N 3)
    linarith
  refine spa5r_cover (MD := MD) (T = β ∧ ⟪x 4 - x 0, x 2 - x 6⟫ ≤ 0) (fun hB => ?_) (fun hB => ?_)
  · -- view D'
    refine ⟨f0, f2, f3, f7, f8, ?_, triDp 1 n1, triDp 4 n4, triDp 6 n6, ?_, d35, ?_, v2, d26N, d40, d60, d61, ?_⟩
    · show LexPos3 ⟪F.N 5, MD⟫ ⟪F.N 5, -F.N 3⟫ ⟪F.N 5, x 6 - x 2⟫
      exact Or.inl f5
    · rintro ⟨h4t, h1f⟩
      have hZ := hsel (hw4Dp h4t)
      have h1f' : LexPos3 (-⟪F.N 1, MD⟫) (-⟪F.N 1, -F.N 3⟫) (-⟪F.N 1, x 6 - x 2⟫) := h1f
      rw [e1] at h1f'
      rcases h1f' with p | ⟨p, -⟩
      · linarith [mul_pos hk1 hZ]
      · linarith [mul_pos hk1 hZ]
    · rw [v5, v2]
      have := spa5r_cmp_le hK (show (0 : ℝ) ≤ 0 * β - 1 * α + -1 * T by linarith)
      linarith
    · intro h4t
      have hw := hw4Dp h4t
      have hbT : β < T := lt_of_le_of_ne hT1 (fun h => hB ⟨h.symm, hw⟩)
      rw [v4]
      have := mul_pos_of_neg_of_neg hK (show 1 * β - 0 * α + -1 * T < 0 by linarith)
      linarith
  · -- view D
    obtain ⟨hTb, hw4⟩ := hB
    have hZ := hsel hw4
    have hX0 := hX
    rw [hd] at hX0
    have h4' : ⟪x 4 - x 0, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact hN3a
    have h5' : ⟪x 5 - x 0, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact hN3b
    obtain ⟨cu, cv⟩ := spa5n_cross_vec ha hb h4' h5' hG hX0
    have hmu0 : mu = 0 := by
      have hu' : u = 1 - mu - lam * α := by linarith
      have hv' : v = mu - lam * β := by linarith
      have hT' : u * β + v * (-α) = β := by rw [← hTd]; exact hTb
      rw [hu', hv'] at hT'
      have : mu * (α + β) = 0 := by linear_combination (-1 : ℝ) * hT'
      rcases mul_eq_zero.1 this with h0 | h0
      · exact h0
      · exact absurd h0 (by linarith)
    have hX'' : x 6 - x 0 + lam • (x 2 - x 6) = (x 4 - x 0) + h • F.N 3 := by
      rw [hX, hmu0]; simp
    have hx46 : x 4 - x 6 = lam • (x 2 - x 6) - h • F.N 3 := by
      have e : x 4 - x 6 = ((x 4 - x 0) + h • F.N 3) - (x 6 - x 0) - h • F.N 3 := by module
      rw [e, ← hX'']; module
    have hS3 : F.f 3 (x 2) = F.f 3 (x 6) := by
      have := F.inner_sub 3 2 6; have := spa5n_S3 (F := F) hd; linarith
    have hl0' : lam ≠ 0 := by
      intro hl
      rw [hl] at hx46
      have h64 : x 6 - x 4 = h • F.N 3 := by
        have : x 6 - x 4 = -(x 4 - x 6) := by abel
        rw [this, hx46]; module
      exact hv h h64
    have hl1' : lam ≠ 1 := by
      intro hl
      rw [hl] at hx46
      have h42 : x 4 - x 2 = -(h • F.N 3) := by
        have : x 4 - x 2 = (x 4 - x 6) - (x 2 - x 6) := by abel
        rw [this, hx46]; module
      have hS2' := not_not.1 hS2
      have c : ⟪x 4 - x 2, x 3 - x 4⟫ ≠ 0 ∨ ⟪x 4 - x 2, x 4 - x 0⟫ ≠ 0 := hS2' 1 3 (by decide)
      rcases c with c | c
      · apply c
        rw [h42, inner_neg_left, real_inner_smul_left,
          spa5r_ort F 3 3 4 (by decide) (by decide)]; ring
      · apply c
        rw [h42, inner_neg_left, real_inner_smul_left,
          spa5r_ort F 3 4 0 (by decide) (by decide)]; ring
    have hlpos : 0 < lam := lt_of_le_of_ne hl0 (Ne.symm hl0')
    have hllt : lam < 1 := lt_of_le_of_ne hl1 hl1'
    have hY : 0 < ⟪x 4 - x 6, x 2 - x 6⟫ := by
      rw [hx46, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hN3w]
      linarith [mul_pos hlpos hww0]
    have e24 : x 2 - x 4 = (1 - lam) • (x 2 - x 6) + h • F.N 3 := by
      have : x 2 - x 4 = (x 2 - x 6) - (x 4 - x 6) := by abel
      rw [this, hx46]; module
    have hY3 : 0 < ⟪x 2 - x 4, x 2 - x 6⟫ := by
      rw [e24, inner_add_left, real_inner_smul_left, real_inner_smul_left, hN3w]
      linarith [mul_pos (sub_pos.2 hllt) hww0]
    refine ⟨f0, ?_, f2, f3, hN3w', f7, f8, ?_, triD 5 n5, triD 6 n6, d35, ?_, ?_, ?_, d40, d60, d61, v2, ?_, ?_, ?_⟩
    · rw [e1]; exact mul_pos hk1 hZ
    · show LexPos3 ⟪F.N 4, MD⟫ ⟪F.N 4, x 6 - x 2⟫ ⟪F.N 4, F.N 3⟫
      rw [e4]
      rcases hw4.lt_or_eq with hlt1 | heq
      · exact Or.inl (mul_pos hk4 (by linarith))
      · refine Or.inr ⟨by rw [heq]; ring, Or.inl ?_⟩
        rw [hneg]; linarith [spa5r_N4w_neg (F := F) hβ hd]
    · rw [v5, v2]
      have := mul_neg_of_neg_of_pos hK (show 0 < 0 * β - 1 * α + -1 * T by linarith)
      linarith
    · rw [v3, v4]
      have := spa5r_cmp hK (show (1 * β - 0 * α + -1 * T) < (s * β - t * α + -1 * T) by
        nlinarith [mul_pos (sub_pos.2 hs1) hβ, mul_pos ht (neg_pos.2 hα)])
      linarith
    · rw [v5, v4]
      have := spa5r_cmp hK (show (1 * β - 0 * α + -1 * T) < (0 * β - 1 * α + -1 * T) by linarith)
      linarith
    · have h0 : (1 : ℝ) * β - 0 * α + -1 * T = 0 := by linarith
      rw [v4, h0]; ring
    · rw [hneg, hneg]
      rw [inner_sub_left] at hY
      linarith
    · rw [hneg, hneg]
      rw [inner_sub_left] at hY3
      linarith


/-- **The J0b crossing letters, derived**: on `ResJ0bT` off adjacent S2 the S3 locus holds, `x 2 - x 6` is in the
plane `span(e4, e5)`, `x 1` has a frame, and the N3-offset crossing `hX` holds with `lam, mu ∈ [0, 1]`
(`lam` from the near pair `4 5` against the segment `6 2`, `mu` from the line `6 2` against the chord). -/
theorem spa5b_letters_v {F : S0xFac 9 s0x_S24 x} (hk : kOm x < 0) (hnP : ¬ J0PairOff F)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) :
    (∃ α β : ℝ, x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) ∧
    (∃ a b c1 : ℝ, x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) ∧
    ∀ {α β : ℝ}, x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0) →
      ∃ lam mu h : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ 0 ≤ mu ∧ mu ≤ 1 ∧
        x 6 - x 0 + lam • (x 2 - x 6) = (1 - mu) • (x 4 - x 0) + mu • (x 5 - x 0) + h • F.N 3 := by
  have hpos := spa5_Om_D_pos F
  have hD : det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hpos; exact lt_irrefl _ hpos
  obtain ⟨h4, h5, hN⟩ := spa5r_N3facts F
  have hw3 : ⟪F.N 3, x 2 - x 6⟫ = 0 := by rw [F.inner_sub, hS3]; ring
  have hd : ∃ α β : ℝ, x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0) := by
    obtain ⟨a, b, c, hc⟩ := spa5_cramer (v := x 2 - x 6) hD
    have := congrArg (fun w => ⟪F.N 3, w⟫) hc
    simp only [inner_add_right, real_inner_smul_right, hw3, h4, h5] at this
    have hc0 : c = 0 := by
      rcases mul_eq_zero.1 (show c * ⟪F.N 3, x 6 - x 0⟫ = 0 by linarith) with h | h
      · exact h
      · exact absurd h hN.ne
    subst hc0
    exact ⟨a, b, by rw [hc]; simp⟩
  refine ⟨hd, ?_, ?_⟩
  · obtain ⟨a, b, c, hc⟩ := spa5_cramer (v := x 1 - x 0) hD
    exact ⟨a, b, c, hc⟩
  intro α β hαβ
  have hK : det3 (x 4 - x 0) (x 5 - x 0) (F.N 3) ≠ 0 := by
    have P := spa5r_par1 (N := F.N 3) (P := x 4 - x 0) (R := x 5 - x 0) (Y := x 6 - x 0) (Z := F.N 3) h4 h5
    intro hK0
    rw [hK0, mul_zero] at P
    have hNN : ⟪F.N 3, F.N 3⟫ ≠ 0 := by
      intro h0
      have : F.N 3 = 0 := inner_self_eq_zero.1 h0
      rw [this] at hN; simp at hN
    exact mul_ne_zero hNN hD P
  obtain ⟨u, v, h, hp⟩ := spa5_cramer (v := x 6 - x 0) hK
  have hpp : ∃ u v h : ℝ, x 6 - x 0 = u • (x 4 - x 0) + v • (x 5 - x 0) + h • F.N 3 := ⟨_, _, _, hp⟩
  clear hp
  obtain ⟨u, v, h, hp⟩ := hpp
  have hpair : (⟪F.N 3, cross (x 2 - x 6) (x 4 - x 6)⟫ * ⟪F.N 3, cross (x 2 - x 6) (x 5 - x 6)⟫) ≤ 0 := by
    unfold J0PairOff at hnP
    push Not at hnP
    exact hnP.2
  have hpair1 : (⟪F.N 3, cross (x 5 - x 4) (x 6 - x 4)⟫ * ⟪F.N 3, cross (x 5 - x 4) (x 2 - x 4)⟫) ≤ 0 := by
    unfold J0PairOff at hnP
    push Not at hnP
    exact hnP.1
  have e4' : x 4 - x 6 = (x 4 - x 0) - (u • (x 4 - x 0) + v • (x 5 - x 0) + h • F.N 3) := by
    rw [← hp]; abel
  have e5' : x 5 - x 6 = (x 5 - x 0) - (u • (x 4 - x 0) + v • (x 5 - x 0) + h • F.N 3) := by
    rw [← hp]; abel
  have e54 : x 5 - x 4 = (x 5 - x 0) - (x 4 - x 0) := by abel
  have e64 : x 6 - x 4 = (u • (x 4 - x 0) + v • (x 5 - x 0) + h • F.N 3) - (x 4 - x 0) := by
    rw [← hp]; abel
  have e24 : x 2 - x 4 = (α • (x 4 - x 0) + β • (x 5 - x 0)) +
      ((u • (x 4 - x 0) + v • (x 5 - x 0) + h • F.N 3) - (x 4 - x 0)) := by
    rw [← hαβ, ← hp]; abel
  obtain ⟨l1, l2⟩ := spa5w_lit (n := F.N 3) (e4 := x 4 - x 0) (e5 := x 5 - x 0) (u := u) (v := v) (h := h) (α := α) (β := β)
  obtain ⟨m1, m2⟩ := spa5b_lit (n := F.N 3) (e4 := x 4 - x 0) (e5 := x 5 - x 0) (u := u) (v := v) (h := h) (α := α) (β := β)
  rw [hαβ, e4', e5', l1, l2] at hpair
  rw [e54, e64, e24, m1, m2] at hpair1
  have hK2 : 0 < det3 (x 4 - x 0) (x 5 - x 0) (F.N 3) ^ 2 := by positivity
  have hm : 0 ≤ (α * v + β * (1 - u)) * (α * (1 - v) + β * u) := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (neg_pos.2 hc) hK2]
  have hsum := spa5_sum_neg F hαβ hk
  have hlam : (u + v - 1) * (u + v + α + β - 1) ≤ 0 := by
    have e : (-(u + v - 1) * det3 (x 4 - x 0) (x 5 - x 0) (F.N 3)) *
        (-(u + v + α + β - 1) * det3 (x 4 - x 0) (x 5 - x 0) (F.N 3)) =
        ((u + v - 1) * (u + v + α + β - 1)) * det3 (x 4 - x 0) (x 5 - x 0) (F.N 3) ^ 2 := by ring
    rw [e] at hpair1
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hc hK2]
  obtain ⟨lam, mu, hm0, hm1, c1, c2⟩ := spa5w_core (u := u) (v := v) (α := α) (β := β) (by linarith) hm
  have hl := jb_lam (u := u) (v := v) (α := α) (β := β) (lam := lam) hsum (by linear_combination c1 + c2) hlam
  refine ⟨lam, mu, h, hl.1, hl.2, hm0, hm1, ?_⟩
  rw [hp, hαβ]
  have : (1 - mu) = u + lam * α := by linarith
  rw [this, ← c2]
  module

/-- `spa5b_letters_v` from `ResJ0bT`. -/
theorem spa5b_letters {F : S0xFac 9 s0x_S24 x} {s : ℝ} (hT : ResJ0bT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 3 - x 4) (x 4 - x 0)) :
    (∃ α β : ℝ, x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) ∧
    (∃ a b c1 : ℝ, x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) ∧
    ∀ {α β : ℝ}, x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0) →
      ∃ lam mu h : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ 0 ≤ mu ∧ mu ≤ 1 ∧
        x 6 - x 0 + lam • (x 2 - x 6) = (1 - mu) • (x 4 - x 0) + mu • (x 5 - x 0) + h • F.N 3 := by
  obtain ⟨hS2, hnP, hnS4, -⟩ : ¬ Q45S2LocusJ0_e34 x ∧ ¬ J0PairOff F ∧ ¬ Q45S4LocusJ0 F ∧
      J0MidLex x (x 3 - x 4) (x 4 - x 0) := by
    rcases hT.2 with h | h
    · exact absurd h hn
    · exact h
  have hS3 : F.f 3 (x 2) = F.f 3 (x 6) := by
    rcases hT.1.2.2.2 with h | h | h
    · exact h
    · exact absurd h hnS4
    · exact absurd h hS2
  exact spa5b_letters_v hT.1.1 hnP hS3

/-- **J0b S3 cell, weak form** (`spa5b_cell'` with `hv` for the `¬ Q45S4LocusJ0 F` conjunct and S3 explicit). -/
theorem spa5b_cell_v {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hk : kOm x < 0) (hs1 : 1 < s)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (hS2 : ¬ Q45S2LocusJ0_e34 x) (hnP : ¬ J0PairOff F)
    (hmid : J0MidLex x (x 3 - x 4) (x 4 - x 0)) (hv : ∀ h : ℝ, x 6 - x 4 ≠ h • F.N 3)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) : Gen.LexAny F := by
  obtain ⟨⟨α, β, hd⟩, ⟨a, b, c1, hx1⟩, hX⟩ := spa5b_letters_v hk hnP hS3
  obtain ⟨lam, mu, h, hl0, hl1, hm, hm1, hX'⟩ := hX hd
  have hc1 := jb_c1_lt (F := F) hd hdec hs1 ht h4 h5 hω b1 b4 hx1
  by_cases hG : ⟪x 2 - x 6, x 3 - x 4⟫ < 0
  · exact spa5b_S3r hk hs1 hmid hd hdec ht hx1 hc1 hm hm1 hX' hG
  · exact spa5b_S3f hk hs1 hmid hS2 hv hd hdec ht hx1 hc1 hl0 hl1 hm hm1 hX' hG

/-- On S3, `¬ Q45S4LocusJ0 F` gives `hv`: the S4 locus (vertex 6 over `x 4` along `N3`) holds there. -/
theorem spa5b_hv_of_S4 {F : S0xFac 9 s0x_S24 x} (hS3 : F.f 3 (x 2) = F.f 3 (x 6))
    (hS4 : ¬ Q45S4LocusJ0 F) : ∀ h : ℝ, x 6 - x 4 ≠ h • F.N 3 := by
  intro h h64
  have hS4' := not_not.1 hS4
  rw [ite_eq_right (by rw [hS3]; exact lt_irrefl _)] at hS4'
  rcases hS4' with c | c | c
  · exact c (by rw [h64]; exact jb_triv2 _ _ _)
  · rw [h64, real_inner_smul_left, spa5r_ort F 3 5 4 (by decide) (by decide)] at c
    simp at c
  · have e65 : x 6 - x 5 = h • F.N 3 + (x 4 - x 5) := by rw [← h64]; abel
    rw [e65, inner_add_left, real_inner_smul_left, spa5r_ort F 3 4 5 (by decide) (by decide)] at c
    linarith [real_inner_self_nonneg (x := x 4 - x 5)]

/-- **The J0b S3 cell, closed.**  `ResJ0bT` off adjacent S2, with `x 3 - x 0 = s e4 + t e5` and the frame letters
`a4, a5 ≥ 1`, `ω3 > 0`, `b1`, `b4`: `LexAny`.  `c1 < 1`, the S3f letters and the crossing are derived. -/
theorem spa5b_cell' {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0bT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 3 - x 4) (x 4 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) : Gen.LexAny F := by
  obtain ⟨hS2, hnP, hS4, hmid⟩ : ¬ Q45S2LocusJ0_e34 x ∧ ¬ J0PairOff F ∧ ¬ Q45S4LocusJ0 F ∧
      J0MidLex x (x 3 - x 4) (x 4 - x 0) := hT.2.resolve_left hn
  have hS3 : F.f 3 (x 2) = F.f 3 (x 6) := by
    rcases hT.1.2.2.2 with h | h | h
    · exact h
    · exact absurd h hS4
    · exact absurd h hS2
  exact spa5b_cell_v hT.1.1 hT.1.2.1 hS3 hS2 hnP hmid (spa5b_hv_of_S4 hS3 hS4) hdec ht h4 h5 hω b1 b4

/-- The J0b residue after the J0 tilt (`ResJ0bU`): adjacent S2 or `LexAny`. -/
theorem spa5b_resJ0bU {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hU : ResJ0bU F s)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) :
    Q45S2AdjJ0 x (x 3 - x 4) (x 4 - x 0) ∨ Gen.LexAny F := by
  by_cases hn : Q45S2AdjJ0 x (x 3 - x 4) (x 4 - x 0)
  · exact Or.inl hn
  · exact Or.inr (spa5b_cell' hU.1 hn hdec ht h4 h5 hω b1 b4)

/-- The same for `ResJ0bF` (the further cuts only shrink the residue). -/
theorem spa5b_resJ0bF {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : ResJ0bF F s)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) :
    Q45S2AdjJ0 x (x 3 - x 4) (x 4 - x 0) ∨ Gen.LexAny F :=
  spa5b_resJ0bU hF.1.1 hdec ht h4 h5 hω b1 b4

/-! Satisfiable instances of the pure lemmas. -/
example : True := by
  have := jb_wB (g := 1) (c := 0) (q := 1) (s := 2) (t := 1) (α := -1) (β := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have := jb_lam (u := 1) (v := 1 / 2) (α := -2) (β := 1) (lam := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  trivial

end Minimality.T24.OSpec
