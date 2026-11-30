module

public import Minimality.Type24OffOB1SpineA5i

/-!
# Type 24 off-`OB1`: the S3 sliver of the J0a locus, part j (job SPINEA5N)

nopert229 notes/SPINEA5-SPEC.md, sections SPINEA5M / SPINEA5N.  The not-L branch split by the sign of
`T = ⟪x 1 - x 0, x 2 - x 6⟫`: view `E = (x2 - x6, -N3, x0 - x4)` (rim `0 1 6 3 5`) for `T < 0`, its mirror `Em`
(rim `0 1 2 3 4`) for `T > 0`.
* derived letters `spa5n_C5`, `spa5n_w65/w34/w20(_geom)`, the dihedral letters `spa5n_N126_geom`, `spa5n_N236_geom`;
* cells `spa5_E_cell`, `spa5_Em_cell`.  Hypotheses not yet derived: strict `wB > 0`, `c1 ≤ 1` in the x1 frame,
  the in-plane crossing (N3-offset form), and for `Em` the letter `0 < ⟪x 2 - x 1, x 5 - x 0⟫`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-! ### SPINEA5N pure real lemmas.  Plane letters: `g q c` Gram of `e4 e5`, `A = -α > 0`, `be = β`,
`wE = -A g + be c`, `wB = -A c + be q`, `Tq = u be + v A`. -/

/-- D1: `z1 - z5 = T - wB < 0`. -/
theorem spa5n_C5 {T wB : ℝ} (hT : T < 0) (hB : 0 ≤ wB) : T - wB < 0 := by linarith

/-- D3 (atom 6<5): `⟪x5 - x6, w⟫ = -u wE + (1-v) wB > 0`. -/
theorem spa5n_w65 {g c q u v A be : ℝ} (hu : 0 < u) (hA : 0 < A) (hG : 0 < g * q - c ^ 2) (hq : 0 < q)
    (hm : 0 ≤ q - u * c - v * q) (hB : 0 ≤ -A * c + be * q) :
    0 < -u * (-A * g + be * c) + (1 - v) * (-A * c + be * q) := by
  have key : q * (-u * (-A * g + be * c) + (1 - v) * (-A * c + be * q)) =
      u * A * (g * q - c ^ 2) + (q - u * c - v * q) * (-A * c + be * q) := by ring
  have : 0 < q * (-u * (-A * g + be * c) + (1 - v) * (-A * c + be * q)) := by
    rw [key]; nlinarith [mul_pos (mul_pos hu hA) hG, mul_nonneg hm hB]
  exact pos_of_mul_pos_right this hq.le

/-- D8 (atom 3<4 of Em): `⟪x3 - x4, w⟫ = (s-1) wE + t wB > 0`. -/
theorem spa5n_w34 {g c q s t A be : ℝ} (hs : s ≤ 1) (hst : 1 < s + t) (hA : 0 < A) (hG : 0 < g * q - c ^ 2)
    (hq : 0 < q) (hcq : c ≤ q) (hB : 0 < -A * c + be * q) :
    0 < (s - 1) * (-A * g + be * c) + t * (-A * c + be * q) := by
  have key : q * ((s - 1) * (-A * g + be * c) + t * (-A * c + be * q)) =
      (1 - s) * A * (g * q - c ^ 2) + ((s - 1) * c + t * q) * (-A * c + be * q) := by ring
  have h2 : 0 < (s - 1) * c + t * q := by nlinarith [mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 hcq)]
  have : 0 < q * ((s - 1) * (-A * g + be * c) + t * (-A * c + be * q)) := by
    rw [key]; nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hs) hA.le) hG.le, mul_pos h2 hB]
  exact pos_of_mul_pos_right this hq.le

/-- D4: crossing in the `w` direction.  `f(4) = be - Tq`, `f(5) = A - Tq`, `(1-mu) f(4) + mu f(5) = 0`. -/
theorem spa5n_Tq {u v A be mu : ℝ} (hmu : 0 ≤ mu) (hmu1 : mu ≤ 1) (hAb : be < A)
    (hK : (1 - mu) * (be - (u * be + v * A)) + mu * (A - (u * be + v * A)) = 0) :
    be ≤ u * be + v * A ∧ u * be + v * A ≤ A := by
  constructor
  · by_contra h; push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 hmu1) (sub_nonneg.2 h.le), mul_nonneg hmu (by linarith : 0 ≤ A - (u * be + v * A))]
  · by_contra h; push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 hmu1) (sub_nonneg.2 h.le), mul_nonneg hmu (sub_nonneg.2 h.le)]

/-- D4 consequence (F235): `Tq < s be + t A`. -/
theorem spa5n_Tq_lt {s t A be Tq : ℝ} (hTA : Tq ≤ A) (hF : A * (1 - t) < be * s) : Tq < s * be + t * A := by
  linarith

/-- D7: `u ≤ A` (i.e. `u + α ≤ 0`) from `Tq ≤ A`, mid3 and `wB > 0`. -/
theorem spa5n_u_le {c q u v A be : ℝ} (hA : 0 < A) (hq : 0 < q) (hTA : u * be + v * A ≤ A)
    (hm3 : q ≤ (u - A) * c + (v + be) * q) (hB : 0 < -A * c + be * q) : u ≤ A := by
  by_contra h; push Not at h
  have hU : 0 < u - A := sub_pos.2 h
  nlinarith [mul_pos hU hB, mul_nonneg hA.le (sub_nonneg.2 hm3), mul_nonneg hq.le (sub_nonneg.2 hTA)]

/-- D7 (atom 2<0 of Em): `⟪x2 - x0, w⟫ = (u-A) wE + (v+be) wB > 0`. -/
theorem spa5n_w20 {g c q u v A be : ℝ} (hA : 0 < A) (hG : 0 < g * q - c ^ 2) (hq : 0 < q) (huA : u ≤ A)
    (hm3 : 0 < (u - A) * c + (v + be) * q) (hB : 0 < -A * c + be * q) :
    0 < (u - A) * (-A * g + be * c) + (v + be) * (-A * c + be * q) := by
  have key : q * ((u - A) * (-A * g + be * c) + (v + be) * (-A * c + be * q)) =
      (A - u) * A * (g * q - c ^ 2) + ((u - A) * c + (v + be) * q) * (-A * c + be * q) := by ring
  have : 0 < q * ((u - A) * (-A * g + be * c) + (v + be) * (-A * c + be * q)) := by
    rw [key]; nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 huA) hA.le) hG.le, mul_pos hm3 hB]
  exact pos_of_mul_pos_right this hq.le

/-- D9 (derived half): `p1 - p2 = P + (1-c1)(A-u) > 0`. -/
theorem spa5n_p12 {P c1 A u : ℝ} (hP : 0 < P) (hc1 : c1 ≤ 1) (hAu : u ≤ A) : 0 < P + (1 - c1) * (A - u) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hAu)]

/-- D6, `rho(x1 - x6) = Gm [(1-c1) Tq - (a be + b A)] > 0` (`al = -A`, so `a be - b al = a be + b A`). -/
theorem spa5n_rho1 {a b c1 A be Tq : ℝ} (hc1 : c1 ≤ 1) (hT : 0 < Tq) (hab : a * be + b * A < 0) :
    0 < (1 - c1) * Tq - (a * be + b * A) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hc1) hT.le]

/-! ### Satisfiable instances (g = q = 1, c = 0, A = 2, be = 1, u = 3/2, v = 0, Tq = 3/2). -/

example : True := by
  have := spa5n_C5 (T := -1) (wB := 1) (by norm_num) (by norm_num)
  have := spa5n_w65 (g := 1) (c := 0) (q := 1) (u := 3 / 2) (v := 0) (A := 2) (be := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have := spa5n_w34 (g := 1) (c := 0) (q := 1) (s := 1 / 2) (t := 3 / 4) (A := 2) (be := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have := spa5n_Tq (u := 3 / 2) (v := 0) (A := 2) (be := 1) (mu := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have := spa5n_Tq_lt (A := 2) (be := 1) (s := 3 / 4) (t := 3 / 4) (Tq := 3 / 2) (by norm_num) (by norm_num)
  have := spa5n_u_le (c := 0) (q := 1) (u := 3 / 2) (v := 0) (A := 2) (be := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have := spa5n_w20 (g := 1) (c := 0) (q := 1) (u := 3 / 2) (v := 0) (A := 2) (be := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have := spa5n_p12 (P := 1) (c1 := 1 / 2) (A := 2) (u := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
  have := spa5n_rho1 (a := -1) (b := -1 / 2) (c1 := 1 / 2) (A := 2) (be := 1) (Tq := 3 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  trivial


/-! ### Geometric forms (plane frame `e4 = x4 - x0`, `e5 = x5 - x0`, `w = x2 - x6 = α e4 + β e5`) -/

/-- Context: `u v` of `spa5_u_geom`, Mid facts, Gram positivity, `α < -1`, `1 ≤ β`. -/
theorem spa5n_ctx {F : S0xFac 9 s0x_S24 x} {s : ℝ} (hT : ResJ0aT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) :
    ∃ u v : ℝ, 1 < u ∧ ⟪x 4 - x 0, x 6 - x 0⟫ = u * ⟪x 4 - x 0, x 4 - x 0⟫ + v * ⟪x 4 - x 0, x 5 - x 0⟫ ∧
      ⟪x 5 - x 0, x 6 - x 0⟫ = u * ⟪x 4 - x 0, x 5 - x 0⟫ + v * ⟪x 5 - x 0, x 5 - x 0⟫ ∧
      0 < ⟪x 5 - x 0, x 5 - x 0⟫ ∧ ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2 < ⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ ∧
      ⟪x 5 - x 0, x 6 - x 0⟫ ≤ ⟪x 4 - x 0, x 5 - x 0⟫ ∧ ⟪x 4 - x 0, x 5 - x 0⟫ ≤ ⟪x 5 - x 0, x 5 - x 0⟫ ∧
      0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ ∧ α < -1 ∧ 1 ≤ β := by
  obtain ⟨hPO, hm, h45, h25, hq⟩ := spa5_mid_fwd hT hn
  obtain ⟨u, v, hu, ha, hb⟩ := spa5_u_geom hT hn hd
  have hab := spa5_beta_ge_one' hT hn hNT hd
  have hpos := spa5_Om_D_pos F
  have hD : det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) ≠ 0 := fun h => by rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos
  have m1 : ⟪x 6 - x 4, x 5 - x 0⟫ ≤ 0 := by
    have e : x 4 - x 6 = -(x 6 - x 4) := by abel
    rcases hm with h | ⟨h, -⟩ <;> rw [e, inner_neg_left] at h <;> linarith
  have h1 : ⟪x 6 - x 0, x 5 - x 0⟫ ≤ ⟪x 4 - x 0, x 5 - x 0⟫ := by
    have : x 6 - x 4 = (x 6 - x 0) - (x 4 - x 0) := by abel
    rw [this, inner_sub_left] at m1; linarith
  have h2 : ⟪x 4 - x 0, x 5 - x 0⟫ ≤ ⟪x 5 - x 0, x 5 - x 0⟫ := by
    have : x 5 - x 4 = (x 5 - x 0) - (x 4 - x 0) := by abel
    rw [this, inner_sub_left] at h45; linarith
  refine ⟨u, v, hu, ha, hb, hq, spa5_gram_pos hD, ?_, h2, h25, hab.1, hab.2⟩
  rw [real_inner_comm]; exact h1

/-- vector algebra for the atoms: inner products against `w = α e4 + β e5`. -/
theorem spa5n_inner_w {e4 e5 y : ℝ³} {α β : ℝ} :
    ⟪y, α • e4 + β • e5⟫ = α * ⟪y, e4⟫ + β * ⟪y, e5⟫ := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]

/-- Atom `6 < 5` of E: `⟪x6, w⟫ < ⟪x5, w⟫` for `w = x2 - x6` (strict `wB > 0`). -/
theorem spa5n_w65_geom {F : S0xFac 9 s0x_S24 x} {s : ℝ} (hT : ResJ0aT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hwB : 0 < ⟪x 5 - x 0, x 2 - x 6⟫) : ⟪x 6, x 2 - x 6⟫ < ⟪x 5, x 2 - x 6⟫ := by
  obtain ⟨u, v, hu, ha, hb, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  rw [← sub_pos, ← inner_sub_left, show x 5 - x 6 = (x 5 - x 0) - (x 6 - x 0) by abel, hd]
  rw [hd] at hwB
  generalize x 4 - x 0 = e4 at *
  generalize x 5 - x 0 = e5 at *
  generalize x 6 - x 0 = e6 at *
  have c1 := real_inner_comm e4 e5
  have c2 := real_inner_comm e4 e6
  have c3 := real_inner_comm e5 e6
  have e : ⟪e5 - e6, α • e4 + β • e5⟫ = α * (⟪e4, e5⟫ - (u * ⟪e4, e4⟫ + v * ⟪e4, e5⟫))
      + β * (⟪e5, e5⟫ - (u * ⟪e4, e5⟫ + v * ⟪e5, e5⟫)) := by
    rw [spa5n_inner_w, inner_sub_left, inner_sub_left, c1, c2, c3, ha, hb]
  rw [spa5n_inner_w, c1] at hwB
  rw [e]
  have key := spa5n_w65 (g := ⟪e4, e4⟫) (c := ⟪e4, e5⟫) (q := ⟪e5, e5⟫)
    (u := u) (v := v) (A := -α) (be := β) (by linarith) (by linarith) (by nlinarith) hq
    (by rw [hb] at h1; nlinarith) (by nlinarith)
  nlinarith [key]

/-- Atom `3 < 4` of Em: `⟪x4, w⟫ < ⟪x3, w⟫`. -/
theorem spa5n_w34_geom {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hst : 1 < s + t)
    (hwB : 0 < ⟪x 5 - x 0, x 2 - x 6⟫) : ⟪x 4, x 2 - x 6⟫ < ⟪x 3, x 2 - x 6⟫ := by
  obtain ⟨u, v, hu, ha, hb, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  have hs1 := hT.1.2.1
  have h34 : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
    have : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
    rw [this, hdec, sub_smul, one_smul]; abel
  rw [← sub_pos, ← inner_sub_left, h34, hd]
  rw [hd] at hwB
  generalize x 4 - x 0 = e4 at *
  generalize x 5 - x 0 = e5 at *
  have c1 := real_inner_comm e4 e5
  have e : ⟪(s - 1) • e4 + t • e5, α • e4 + β • e5⟫ = (s - 1) * (α * ⟪e4, e4⟫ + β * ⟪e4, e5⟫)
      + t * (α * ⟪e4, e5⟫ + β * ⟪e5, e5⟫) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, spa5n_inner_w, spa5n_inner_w, c1]
  rw [spa5n_inner_w, c1] at hwB
  rw [e]
  have key := spa5n_w34 (g := ⟪e4, e4⟫) (c := ⟪e4, e5⟫) (q := ⟪e5, e5⟫)
    (s := s) (t := t) (A := -α) (be := β) hs1 hst (by linarith) (by nlinarith) hq h2 (by nlinarith)
  nlinarith [key]

/-- Crossing in the plane coordinates (vector form). -/
theorem spa5n_cross_vec {e4 e5 e6 n : ℝ³} {α β u v lam mu h : ℝ}
    (ha : ⟪e4, e6⟫ = u * ⟪e4, e4⟫ + v * ⟪e4, e5⟫) (hb : ⟪e5, e6⟫ = u * ⟪e4, e5⟫ + v * ⟪e5, e5⟫)
    (h4 : ⟪e4, n⟫ = 0) (h5 : ⟪e5, n⟫ = 0) (hG : ⟪e4, e5⟫ ^ 2 < ⟪e4, e4⟫ * ⟪e5, e5⟫)
    (hv : e6 + lam • (α • e4 + β • e5) = (1 - mu) • e4 + mu • e5 + h • n) :
    u + lam * α = 1 - mu ∧ v + lam * β = mu := by
  have c1 := real_inner_comm e4 e5
  have i4 := congrArg (fun w => ⟪e4, w⟫) hv
  have i5 := congrArg (fun w => ⟪e5, w⟫) hv
  simp only [inner_add_right, real_inner_smul_right, ha, hb, h4, h5, c1] at i4 i5
  have hG' : ⟪e4, e4⟫ * ⟪e5, e5⟫ - ⟪e4, e5⟫ ^ 2 ≠ 0 := by nlinarith
  have hX1 : (u + lam * α - (1 - mu)) * (⟪e4, e4⟫ * ⟪e5, e5⟫ - ⟪e4, e5⟫ ^ 2) = 0 := by
    linear_combination ⟪e5, e5⟫ * i4 - ⟪e4, e5⟫ * i5
  have hY1 : (v + lam * β - mu) * (⟪e4, e4⟫ * ⟪e5, e5⟫ - ⟪e4, e5⟫ ^ 2) = 0 := by
    linear_combination ⟪e4, e4⟫ * i5 - ⟪e4, e5⟫ * i4
  have h1 := (mul_eq_zero.1 hX1).resolve_right hG'
  have h2 := (mul_eq_zero.1 hY1).resolve_right hG'
  constructor <;> linarith

/-- Crossing in the `w` direction (D4) from the in-plane crossing of `[4,5]` and `[6,2]`
(`x6 - x0 + lam w = (1-mu) e4 + mu e5 + h N3`), for the `u v` of `spa5_u_geom`. -/
theorem spa5n_Tq_geom {F : S0xFac 9 s0x_S24 x} {s : ℝ} (hT : ResJ0aT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) {lam mu h u v : ℝ}
    (ha : ⟪x 4 - x 0, x 6 - x 0⟫ = u * ⟪x 4 - x 0, x 4 - x 0⟫ + v * ⟪x 4 - x 0, x 5 - x 0⟫)
    (hb : ⟪x 5 - x 0, x 6 - x 0⟫ = u * ⟪x 4 - x 0, x 5 - x 0⟫ + v * ⟪x 5 - x 0, x 5 - x 0⟫)
    (hm : 0 ≤ mu) (hm1 : mu ≤ 1)
    (hX : x 6 - x 0 + lam • (x 2 - x 6) = (1 - mu) • (x 4 - x 0) + mu • (x 5 - x 0) + h • F.N 3) :
    β ≤ u * β + v * (-α) ∧ u * β + v * (-α) ≤ -α := by
  obtain ⟨u0, v0, hu, ha0, hb0, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  have hs := spa5_sum_neg F hd hT.1.1
  have h4 : ⟪x 4 - x 0, F.N 3⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have h5 : ⟪x 5 - x 0, F.N 3⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  rw [hd] at hX
  obtain ⟨e1, e2⟩ := spa5n_cross_vec ha hb h4 h5 hG hX
  exact spa5n_Tq hm hm1 (by linarith) (by nlinarith [e1, e2])

/-- Atom `2 < 0` of Em: `⟪x0, w⟫ < ⟪x2, w⟫` (needs the crossing and strict `wB > 0`). -/
theorem spa5n_w20_geom {F : S0xFac 9 s0x_S24 x} {s : ℝ} (hT : ResJ0aT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) {lam mu h : ℝ}
    (hm : 0 ≤ mu) (hm1 : mu ≤ 1)
    (hX : x 6 - x 0 + lam • (x 2 - x 6) = (1 - mu) • (x 4 - x 0) + mu • (x 5 - x 0) + h • F.N 3)
    (hwB : 0 < ⟪x 5 - x 0, x 2 - x 6⟫) : ⟪x 0, x 2 - x 6⟫ < ⟪x 2, x 2 - x 6⟫ := by
  obtain ⟨u, v, hu, ha, hb, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  obtain ⟨hT1, hT2⟩ := spa5n_Tq_geom hT hn hNT hd ha hb hm hm1 hX
  have hq5 : ⟪x 2 - x 0, x 5 - x 0⟫ = ⟪x 2 - x 5, x 5 - x 0⟫ + ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [← inner_add_left]; congr 1; abel
  have e20 : x 2 - x 0 = (x 6 - x 0) + (α • (x 4 - x 0) + β • (x 5 - x 0)) := by rw [← hd]; abel
  rw [← sub_pos, ← inner_sub_left, e20, hd]
  rw [hd] at hwB
  rw [e20, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hq5
  generalize x 4 - x 0 = e4 at *
  generalize x 5 - x 0 = e5 at *
  generalize x 6 - x 0 = e6 at *
  have c1 := real_inner_comm e4 e5
  have c2 := real_inner_comm e4 e6
  have c3 := real_inner_comm e5 e6
  rw [spa5n_inner_w, c1] at hwB
  rw [c3, hb] at hq5
  have hm3 : 0 < (u - -α) * ⟪e4, e5⟫ + (v + β) * ⟪e5, e5⟫ := by nlinarith
  have hu2 := spa5n_u_le (c := ⟪e4, e5⟫) (q := ⟪e5, e5⟫) (u := u) (v := v) (A := -α) (be := β) (by linarith) hq
    hT2 (by nlinarith) (by nlinarith)
  have key := spa5n_w20 (g := ⟪e4, e4⟫) (c := ⟪e4, e5⟫) (q := ⟪e5, e5⟫) (u := u) (v := v) (A := -α) (be := β)
    (by linarith) (by nlinarith) hq hu2 hm3 (by nlinarith)
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, c1, c2, c3, ha, hb]
  nlinarith [key]


/-! ### Dihedral letters (D6): vector algebra -/

/-- `N ⊥ a, b`: `⟪a × b, y⟫ N = ⟪N, y⟫ (a × b)`, in inner-product form with a second such pair. -/
theorem spa5n_par {a b y N a' b' y' N' : ℝ³} (h1 : ⟪N, a⟫ = 0) (h2 : ⟪N, b⟫ = 0)
    (h1' : ⟪N', a'⟫ = 0) (h2' : ⟪N', b'⟫ = 0) :
    ⟪N, N'⟫ * (det3 a b y * det3 a' b' y') = ⟪N, y⟫ * ⟪N', y'⟫ * ⟪cross a b, cross a' b'⟫ := by
  have V : ∀ (a b y N : ℝ³), ⟪N, a⟫ = 0 → ⟪N, b⟫ = 0 →
      det3 a b y • N = ⟪N, y⟫ • cross a b := by
    intro a b y N h1 h2
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h1 h2
    ext i
    fin_cases i <;>
    · simp only [det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross,
        PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      simp
      first
      | linear_combination ((y 1 * a 2 - y 2 * a 1)) * h2 - ((y 1 * b 2 - y 2 * b 1)) * h1
      | linear_combination ((y 2 * a 0 - y 0 * a 2)) * h2 - ((y 2 * b 0 - y 0 * b 2)) * h1
      | linear_combination ((y 0 * a 1 - y 1 * a 0)) * h2 - ((y 0 * b 1 - y 1 * b 0)) * h1
  have e := congrArg₂ (fun p q => ⟪p, q⟫) (V a b y N h1 h2) (V a' b' y' N' h1' h2')
  simp only [real_inner_smul_left, real_inner_smul_right] at e
  unfold det3 at e ⊢
  linarith [e]


theorem spa5n_binet (y w e4 e5 : ℝ³) :
    ⟪cross y w, cross e4 e5⟫ = ⟪y, e4⟫ * ⟪w, e5⟫ - ⟪y, e5⟫ * ⟪w, e4⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross]
  simp
  ring

theorem spa5n_det3_frame (e4 e5 e6 : ℝ³) (a b k α β : ℝ) :
    det3 (a • e4 + b • e5 + k • e6) (α • e4 + β • e5) (-e6) = -(a * β - b * α) * det3 e4 e5 e6 := by
  simp only [det3_expand]
  simp
  ring

/-- Dihedral identity: `N ⊥ y, w` (`y = a e4 + b e5 + k e6`, `w = α e4 + β e5`), `N3 ⊥ e4, e5`. -/
theorem spa5n_dih_id {e4 e5 e6 N N3 : ℝ³} {α β a b k u v : ℝ}
    (hN : ⟪N, a • e4 + b • e5 + k • e6⟫ = 0) (hNw : ⟪N, α • e4 + β • e5⟫ = 0)
    (h4 : ⟪N3, e4⟫ = 0) (h5 : ⟪N3, e5⟫ = 0)
    (ha : ⟪e4, e6⟫ = u * ⟪e4, e4⟫ + v * ⟪e4, e5⟫) (hb : ⟪e5, e6⟫ = u * ⟪e4, e5⟫ + v * ⟪e5, e5⟫) :
    ⟪N, N3⟫ * (-(a * β - b * α) * (det3 e4 e5 e6 * det3 e4 e5 e6)) =
      ⟪N, -e6⟫ * ⟪N3, e6⟫ * ((⟪e4, e4⟫ * ⟪e5, e5⟫ - ⟪e4, e5⟫ ^ 2) * ((a * β - b * α) + k * (u * β - v * α))) := by
  have P := spa5n_par (y := -e6) (y' := e6) (a := a • e4 + b • e5 + k • e6) (b := α • e4 + β • e5)
    (a' := e4) (b' := e5) hN hNw h4 h5
  rw [spa5n_det3_frame, spa5n_binet] at P
  have c1 := real_inner_comm e4 e5
  have c2 := real_inner_comm e4 e6
  have c3 := real_inner_comm e5 e6
  simp only [inner_add_left, real_inner_smul_left, c1, c2, c3, ha, hb] at P
  linear_combination P


/-- The frame `x1 - x0 = a e4 + b e5 + c1 e6` and its sign facts (the `spa5_abc` block of `spa5_v1_up_geom'`). -/
theorem spa5n_frame1 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) :
    0 < c1 ∧ 0 < s ∧ α * c1 < a ∧ b < β * c1 ∧ a * β - b * α < 0 := by
  have hab := spa5_beta_ge_one' hT hn hNT hd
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
    (by linarith [hab.1]) (by linarith [hab.2]) ht
    (F.neg 0 4 (by decide)) (F.neg 0 5 (by decide)) (F.neg 0 6 (by decide))
    (by linarith) (by linarith)
    (F.neg 1 4 (by decide)) (F.neg 1 2 (by decide))
    (by linarith) (by linarith)
    (F.neg 3 1 (by decide)) (F.neg 3 6 (by decide)) (by linarith)
    (F.neg 2 3 (by decide)) (F.neg 2 4 (by decide)) (by linarith)
    (F.neg 7 0 (by decide)) (F.neg 7 1 (by decide))
    (by linarith) (by linarith) (by linarith)
  exact ⟨sg.1, sg.2.1, sg.2.2.1, sg.2.2.2.1, sg.2.2.2.2.1⟩


/-- Dihedral letters (D6), common part: `⟪N, N3⟫ * (-(a β - b α) * D²) = ⟪N, x0 - x6⟫ ⟪N3, x6 - x0⟫ Gm (...)`
for a facet `N ∋ x6, x2, y` with `y - x6 = a e4 + b e5 + k e6`. -/
theorem spa5n_dih_geom {F : S0xFac 9 s0x_S24 x} {i : Fin 9} {y : ℝ³} {α β a b k u v : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hy : y = a • (x 4 - x 0) + b • (x 5 - x 0) + k • (x 6 - x 0))
    (hi2 : F.f i (x 2) = 0) (hi6 : F.f i (x 6) = 0) (hiy : ⟪F.N i, y⟫ = 0)
    (ha : ⟪x 4 - x 0, x 6 - x 0⟫ = u * ⟪x 4 - x 0, x 4 - x 0⟫ + v * ⟪x 4 - x 0, x 5 - x 0⟫)
    (hb : ⟪x 5 - x 0, x 6 - x 0⟫ = u * ⟪x 4 - x 0, x 5 - x 0⟫ + v * ⟪x 5 - x 0, x 5 - x 0⟫) :
    ⟪F.N i, F.N 3⟫ * (-(a * β - b * α) * (det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) *
        det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0))) =
      ⟪F.N i, x 0 - x 6⟫ * ⟪F.N 3, x 6 - x 0⟫ * ((⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ -
        ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2) * ((a * β - b * α) + k * (u * β - v * α))) := by
  have h4 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have h5 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  have hw : ⟪F.N i, α • (x 4 - x 0) + β • (x 5 - x 0)⟫ = 0 := by
    rw [← hd, F.inner_sub, hi2, hi6]; ring
  have := spa5n_dih_id (e4 := x 4 - x 0) (e5 := x 5 - x 0) (e6 := x 6 - x 0) (N := F.N i) (N3 := F.N 3)
    (α := α) (β := β) (a := a) (b := b) (k := k) (u := u) (v := v) (hy ▸ hiy) hw h4 h5 ha hb
  rw [show -(x 6 - x 0) = x 0 - x 6 by abel] at this
  exact this

set_option maxHeartbeats 1000000 in
/-- Dihedral letter `⟪N126, N3⟫ < 0` (facet 5).  Extra hypotheses: the frame `x1 - x0 = a e4 + b e5 + c1 e6`
(`spa5_cramer`), `c1 ≤ 1` (D5, not derived here), the in-plane crossing of `[4,5]` and `[6,2]`. -/
theorem spa5n_N126_geom {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) (hc1 : c1 ≤ 1)
    {lam mu h : ℝ} (hm : 0 ≤ mu) (hm1 : mu ≤ 1)
    (hX : x 6 - x 0 + lam • (x 2 - x 6) = (1 - mu) • (x 4 - x 0) + mu • (x 5 - x 0) + h • F.N 3) :
    ⟪F.N 5, F.N 3⟫ < 0 := by
  obtain ⟨u, v, hu, ha, hb, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  obtain ⟨hT1, hT2⟩ := spa5n_Tq_geom hT hn hNT hd ha hb hm hm1 hX
  obtain ⟨hc1p, hs0, hP, hb1, hAB⟩ := spa5n_frame1 hT hn hNT hd hdec ht hx1
  have hpos := spa5_Om_D_pos F
  have hD : det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) ≠ 0 := fun h => by rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos
  have hy : x 1 - x 6 = a • (x 4 - x 0) + b • (x 5 - x 0) + (c1 - 1) • (x 6 - x 0) := by
    rw [sub_smul, one_smul, ← add_sub_assoc, ← hx1]; abel
  have key := spa5n_dih_geom (F := F) (i := 5) (y := x 1 - x 6) (a := a) (b := b) (k := c1 - 1) (u := u) (v := v) hd hy
    (F.zero 5 2 (by decide)) (F.zero 5 6 (by decide))
    (by rw [F.inner_sub, F.zero 5 1 (by decide), F.zero 5 6 (by decide)]; ring) ha hb
  have n0 : ⟪F.N 5, x 0 - x 6⟫ < 0 := by
    rw [F.inner_sub, F.zero 5 6 (by decide)]; linarith [F.neg 5 0 (by decide)]
  have n6 : ⟪F.N 3, x 6 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 6 (by decide)]
  have hGm : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2 := by nlinarith
  have hD2 : 0 < det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) :=
    mul_self_pos.2 hD
  have hbr : (a * β - b * α) + (c1 - 1) * (u * β - v * α) < 0 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hc1) (show 0 ≤ u * β - v * α by nlinarith)]
  have hL : 0 < -(a * β - b * α) * (det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) *
      det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0)) := mul_pos (by linarith) hD2
  have hR : ⟪F.N 5, x 0 - x 6⟫ * ⟪F.N 3, x 6 - x 0⟫ * ((⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ -
      ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2) * ((a * β - b * α) + (c1 - 1) * (u * β - v * α))) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg n0 n6) (mul_neg_of_pos_of_neg hGm hbr)
  rw [← key] at hR
  by_contra hcon
  push Not at hcon
  nlinarith [mul_nonneg hcon hL.le]

set_option maxHeartbeats 1000000 in
/-- Dihedral letter `⟪N236, N3⟫ < 0` (facet 7).  Extra hypotheses: the in-plane crossing of `[4,5]` and `[6,2]`. -/
theorem spa5n_N236_geom {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t)
    {lam mu h : ℝ} (hm : 0 ≤ mu) (hm1 : mu ≤ 1)
    (hX : x 6 - x 0 + lam • (x 2 - x 6) = (1 - mu) • (x 4 - x 0) + mu • (x 5 - x 0) + h • F.N 3) :
    ⟪F.N 7, F.N 3⟫ < 0 := by
  obtain ⟨u, v, hu, ha, hb, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  obtain ⟨hT1, hT2⟩ := spa5n_Tq_geom hT hn hNT hd ha hb hm hm1 hX
  obtain ⟨hs, -⟩ := spa5m_facets F ht (by linarith) (by linarith) hd hdec
  have hF := spa5m_F235_geom F hs hd hdec
  have hlt := spa5n_Tq_lt (Tq := u * β + v * (-α)) (A := -α) (be := β) (s := s) (t := t) hT2 (by linarith)
  have hpos := spa5_Om_D_pos F
  have hD : det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) ≠ 0 := fun h => by rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos
  have hy : x 3 - x 6 = s • (x 4 - x 0) + t • (x 5 - x 0) + (-1 : ℝ) • (x 6 - x 0) := by
    rw [neg_smul, one_smul, ← sub_eq_add_neg, ← hdec]; abel
  have key := spa5n_dih_geom (F := F) (i := 7) (y := x 3 - x 6) (a := s) (b := t) (k := -1) (u := u) (v := v) hd hy
    (F.zero 7 2 (by decide)) (F.zero 7 6 (by decide))
    (by rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 6 (by decide)]; ring) ha hb
  have n0 : ⟪F.N 7, x 0 - x 6⟫ < 0 := by
    rw [F.inner_sub, F.zero 7 6 (by decide)]; linarith [F.neg 7 0 (by decide)]
  have n6 : ⟪F.N 3, x 6 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 6 (by decide)]
  have hGm : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2 := by nlinarith
  have hD2 : 0 < det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) :=
    mul_self_pos.2 hD
  have hbr : 0 < (s * β - t * α) + (-1) * (u * β - v * α) := by nlinarith
  have hL : -(s * β - t * α) * (det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) *
      det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0)) < 0 :=
    mul_neg_of_neg_of_pos (by nlinarith) hD2
  have hR : 0 < ⟪F.N 7, x 0 - x 6⟫ * ⟪F.N 3, x 6 - x 0⟫ * ((⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ -
      ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2) * ((s * β - t * α) + (-1) * (u * β - v * α))) :=
    mul_pos (mul_pos_of_neg_of_neg n0 n6) (mul_pos hGm hbr)
  rw [← key] at hR
  by_contra hcon
  push Not at hcon
  nlinarith [mul_nonneg hcon (neg_nonneg.2 hL.le)]


/-- `u ≤ A = -α` in geometric form (D7), for the `u v` of `spa5_u_geom`. -/
theorem spa5n_ule_geom {F : S0xFac 9 s0x_S24 x} {s : ℝ} (hT : ResJ0aT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) {lam mu h u v : ℝ}
    (ha : ⟪x 4 - x 0, x 6 - x 0⟫ = u * ⟪x 4 - x 0, x 4 - x 0⟫ + v * ⟪x 4 - x 0, x 5 - x 0⟫)
    (hb : ⟪x 5 - x 0, x 6 - x 0⟫ = u * ⟪x 4 - x 0, x 5 - x 0⟫ + v * ⟪x 5 - x 0, x 5 - x 0⟫)
    (hm : 0 ≤ mu) (hm1 : mu ≤ 1)
    (hX : x 6 - x 0 + lam • (x 2 - x 6) = (1 - mu) • (x 4 - x 0) + mu • (x 5 - x 0) + h • F.N 3)
    (hwB : 0 < ⟪x 5 - x 0, x 2 - x 6⟫) : u ≤ -α := by
  obtain ⟨u0, v0, hu, ha0, hb0, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  obtain ⟨hT1, hT2⟩ := spa5n_Tq_geom hT hn hNT hd ha hb hm hm1 hX
  have hq5 : ⟪x 2 - x 0, x 5 - x 0⟫ = ⟪x 2 - x 5, x 5 - x 0⟫ + ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [← inner_add_left]; congr 1; abel
  have e20 : x 2 - x 0 = (x 6 - x 0) + (α • (x 4 - x 0) + β • (x 5 - x 0)) := by rw [← hd]; abel
  rw [hd] at hwB
  rw [e20, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hq5
  clear ha0 hb0
  generalize x 4 - x 0 = e4 at *
  generalize x 5 - x 0 = e5 at *
  generalize x 6 - x 0 = e6 at *
  have c1 := real_inner_comm e4 e5
  have c3 := real_inner_comm e5 e6
  rw [spa5n_inner_w, c1] at hwB
  rw [c3, hb] at hq5
  exact spa5n_u_le (c := ⟪e4, e5⟫) (q := ⟪e5, e5⟫) (u := u) (v := v) (A := -α) (be := β) (by linarith) hq
    hT2 (by nlinarith) (by nlinarith)

/-- Atom `2 < 1` of Em (D9): `⟪x1, w⟫ < ⟪x2, w⟫` from `z21e5 = ⟪x2 - x1, e5⟫ > 0`, `c1 ≤ 1`, `x1` frame. -/
theorem spa5n_w21_geom {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) (hc1 : c1 ≤ 1)
    {lam mu h : ℝ} (hm : 0 ≤ mu) (hm1 : mu ≤ 1)
    (hX : x 6 - x 0 + lam • (x 2 - x 6) = (1 - mu) • (x 4 - x 0) + mu • (x 5 - x 0) + h • F.N 3)
    (hwB : 0 < ⟪x 5 - x 0, x 2 - x 6⟫) (hz : 0 < ⟪x 2 - x 1, x 5 - x 0⟫) :
    ⟪x 1, x 2 - x 6⟫ < ⟪x 2, x 2 - x 6⟫ := by
  obtain ⟨u, v, hu, ha, hb, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  have hule := spa5n_ule_geom hT hn hNT hd ha hb hm hm1 hX hwB
  obtain ⟨hc1p, hs0, hP, hb1, hAB⟩ := spa5n_frame1 hT hn hNT hd hdec ht hx1
  have e21 : x 2 - x 1 = (α - a) • (x 4 - x 0) + (β - b) • (x 5 - x 0) + (1 - c1) • (x 6 - x 0) := by
    have : x 2 - x 1 = (x 2 - x 6) + (x 6 - x 0) - (x 1 - x 0) := by abel
    rw [this, hd, hx1]; simp only [sub_smul, one_smul]; abel
  rw [← sub_pos, ← inner_sub_left, e21, hd]
  rw [e21] at hz
  rw [hd] at hwB
  have hbr : 0 < (a - α * c1) + (1 - c1) * (-α - u) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hule)]
  generalize x 4 - x 0 = e4 at *
  generalize x 5 - x 0 = e5 at *
  generalize x 6 - x 0 = e6 at *
  have k1 := real_inner_comm e4 e5
  have k2 := real_inner_comm e4 e6
  have k3 := real_inner_comm e5 e6
  rw [spa5n_inner_w, k1] at hwB
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, k1, k2, k3, ha, hb]
    at hz ⊢
  have hGm : 0 < ⟪e4, e4⟫ * ⟪e5, e5⟫ - ⟪e4, e5⟫ ^ 2 := by nlinarith
  refine pos_of_mul_pos_right (a := ⟪e5, e5⟫) ?_ hq.le
  nlinarith [mul_pos (mul_pos (show 0 < -α by linarith) hGm) hbr, mul_pos hwB hz]


/-! ### The cells E (T < 0) and Em (T > 0) -/

open Minimality.LexCell Minimality.T24.ViewGen

/-- E = (x2 - x6, -N3, x0 - x4), rim 0 1 6 3 5. -/
def levE : Fin 3 → Lev := ![.pair 2 6, .nrm 3 false, .pair 0 4]
def rimE : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
def UE : Finset (Fin 9) := {0, 2, 5, 6, 7}
def DnE : Finset (Fin 9) := {1, 3, 4, 8}
/-- Em = (x6 - x2, -N3, x0 - x5), rim 0 1 2 3 4. -/
def levEm : Fin 3 → Lev := ![.pair 6 2, .nrm 3 false, .pair 0 5]
def rimEm : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
def UEm : Finset (Fin 9) := {1, 4, 5, 7, 8}
def DnEm : Finset (Fin 9) := {0, 2, 3, 6}

theorem okE : viewOK levE rimE UE DnE [(3, 0, .zero), (5, 1, .pos), (7, 1, .pos)]
    [[(1, 0, 0, .neg)], [(1, 5, 0, .neg)], [(0, 5, 0, .neg)], [(6, 3, 0, .neg)]] [] [] = true := by decide

theorem okEm : viewOK levEm rimEm UEm DnEm [(3, 0, .zero), (5, 1, .pos), (7, 1, .pos)]
    [[(1, 0, 0, .neg)], [(2, 0, 0, .neg)], [(3, 4, 0, .neg)], [(2, 1, 0, .neg)]] [] [] = true := by decide


theorem spa5n_S3 {F : S0xFac 9 s0x_S24 x} {α β : ℝ} (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) :
    ⟪F.N 3, x 2 - x 6⟫ = 0 := by
  have h4 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have h5 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  rw [hd, spa5n_inner_w, h4, h5]; ring

set_option maxHeartbeats 1000000 in
/-- **E cell** (`T < 0`): `Gen.LexAny F` by the view `E = (x2 - x6, -N3, x0 - x4)`, rim `0 1 6 3 5`.
Extra hypotheses beyond `spa5_v1_up_geom''` (minus `hUP`, `hL`): the frame `a b c1` of `x1`, `c1 ≤ 1` (D5),
the in-plane crossing, strict `wB > 0`, `T < 0`. -/
theorem spa5_E_cell {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hst : 1 < s + t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) (hc1 : c1 ≤ 1)
    {lam mu h : ℝ} (hm : 0 ≤ mu) (hm1 : mu ≤ 1)
    (hX : x 6 - x 0 + lam • (x 2 - x 6) = (1 - mu) • (x 4 - x 0) + mu • (x 5 - x 0) + h • F.N 3)
    (hwB : 0 < ⟪x 5 - x 0, x 2 - x 6⟫)
    (hTn : ⟪x 1 - x 0, x 2 - x 6⟫ < 0) : Gen.LexAny F := by
  obtain ⟨u, v, hu, ha, hb, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  have n126 := spa5n_N126_geom hT hn hNT hd hdec ht hx1 hc1 hm hm1 hX
  have n236 := spa5n_N236_geom hT hn hNT hd hdec ht hm hm1 hX
  have hw63 := spa5_w_geom hT hn hd hdec (by linarith) ht hst
  rw [← sub_pos, ← inner_sub_left, real_inner_comm] at hw63
  rw [inner_sub_left] at hw63 hTn hwB
  have h10 : ⟪x 1, x 2 - x 6⟫ < ⟪x 0, x 2 - x 6⟫ := by linarith
  have h15 : ⟪x 1, x 2 - x 6⟫ < ⟪x 5, x 2 - x 6⟫ := by linarith
  have h05 : ⟪x 0, x 2 - x 6⟫ < ⟪x 5, x 2 - x 6⟫ := by linarith
  have h63 : ⟪x 6, x 2 - x 6⟫ < ⟪x 3, x 2 - x 6⟫ := by linarith
  exact lexAny_of_view F levE (fun _ => 0) rimE UE DnE [(3, 0, .zero), (5, 1, .pos), (7, 1, .pos)]
    ⟨spa5n_S3 hd, by show 0 < ⟪F.N 5, -F.N 3⟫; rw [inner_neg_right]; linarith,
      by show 0 < ⟪F.N 7, -F.N 3⟫; rw [inner_neg_right]; linarith⟩
    [[(1, 0, 0, .neg)], [(1, 5, 0, .neg)], [(0, 5, 0, .neg)], [(6, 3, 0, .neg)]] ⟨h10, h15, h05, h63⟩ [] trivial
    [] trivial okE

set_option maxHeartbeats 1000000 in
/-- **Em cell** (`T > 0`): view `Em = (x6 - x2, -N3, x0 - x5)`, rim `0 1 2 3 4`.  Extra: as `spa5_E_cell` with `T > 0`
and the open letter `z21e5 = ⟪x2 - x1, e5⟫ > 0`. -/
theorem spa5_Em_cell {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hst : 1 < s + t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) (hc1 : c1 ≤ 1)
    {lam mu h : ℝ} (hm : 0 ≤ mu) (hm1 : mu ≤ 1)
    (hX : x 6 - x 0 + lam • (x 2 - x 6) = (1 - mu) • (x 4 - x 0) + mu • (x 5 - x 0) + h • F.N 3)
    (hwB : 0 < ⟪x 5 - x 0, x 2 - x 6⟫)
    (hTp : 0 < ⟪x 1 - x 0, x 2 - x 6⟫) (hz : 0 < ⟪x 2 - x 1, x 5 - x 0⟫) : Gen.LexAny F := by
  obtain ⟨u, v, hu, ha, hb, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  have n126 := spa5n_N126_geom hT hn hNT hd hdec ht hx1 hc1 hm hm1 hX
  have n236 := spa5n_N236_geom hT hn hNT hd hdec ht hm hm1 hX
  have w20 := spa5n_w20_geom hT hn hNT hd hm hm1 hX hwB
  have w34 := spa5n_w34_geom hT hn hNT hd hdec hst hwB
  have w21 := spa5n_w21_geom hT hn hNT hd hdec ht hx1 hc1 hm hm1 hX hwB hz
  have hv : ∀ v, ⟪x v, x 6 - x 2⟫ = -⟪x v, x 2 - x 6⟫ := by
    intro v; rw [← inner_neg_right]; congr 1; abel
  have hS3 : ⟪F.N 3, x 6 - x 2⟫ = 0 := by
    rw [← neg_sub, inner_neg_right, spa5n_S3 hd]; ring
  rw [inner_sub_left] at hTp
  have h10 : ⟪x 1, x 6 - x 2⟫ < ⟪x 0, x 6 - x 2⟫ := by rw [hv, hv]; linarith
  have h20 : ⟪x 2, x 6 - x 2⟫ < ⟪x 0, x 6 - x 2⟫ := by rw [hv, hv]; linarith
  have h34 : ⟪x 3, x 6 - x 2⟫ < ⟪x 4, x 6 - x 2⟫ := by rw [hv, hv]; linarith
  have h21 : ⟪x 2, x 6 - x 2⟫ < ⟪x 1, x 6 - x 2⟫ := by rw [hv, hv]; linarith
  exact lexAny_of_view F levEm (fun _ => 0) rimEm UEm DnEm [(3, 0, .zero), (5, 1, .pos), (7, 1, .pos)]
    ⟨hS3, by show 0 < ⟪F.N 5, -F.N 3⟫; rw [inner_neg_right]; linarith,
      by show 0 < ⟪F.N 7, -F.N 3⟫; rw [inner_neg_right]; linarith⟩
    [[(1, 0, 0, .neg)], [(2, 0, 0, .neg)], [(3, 4, 0, .neg)], [(2, 1, 0, .neg)]] ⟨h10, h20, h34, h21⟩ [] trivial
    [] trivial okEm

end Minimality.T24.OSpec
