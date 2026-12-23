module

public import MathlibSubset
public import Minimality.Type24OffOB1SpineA5f
public import Minimality.Type24OffOB1SpineA5b
public import Minimality.Type24OffOB1SpineA5d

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
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45 Minimality.T24.A19 Minimality.T24.M4

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-! ### SPINEA5N pure real lemmas.  Plane letters: `g q c` Gram of `e4 e5`, `A = -α > 0`, `be = β`,
`wE = -A g + be c`, `wB = -A c + be q`, `Tq = u be + v A`. -/

/-- D1: `z1 - z5 = T - wB < 0`. -/
private theorem spa5n_C5 {T wB : ℝ} (hT : T < 0) (hB : 0 ≤ wB) : T - wB < 0 := by linarith

/-- D3 (atom 6<5): `⟪x5 - x6, w⟫ = -u wE + (1-v) wB > 0`. -/
private theorem spa5n_w65 {g c q u v A be : ℝ} (hu : 0 < u) (hA : 0 < A) (hG : 0 < g * q - c ^ 2) (hq : 0 < q)
    (hm : 0 ≤ q - u * c - v * q) (hB : 0 ≤ -A * c + be * q) :
    0 < -u * (-A * g + be * c) + (1 - v) * (-A * c + be * q) := by
  have key : q * (-u * (-A * g + be * c) + (1 - v) * (-A * c + be * q)) =
      u * A * (g * q - c ^ 2) + (q - u * c - v * q) * (-A * c + be * q) := by ring
  have : 0 < q * (-u * (-A * g + be * c) + (1 - v) * (-A * c + be * q)) := by
    rw [key]; nlinarith [mul_pos (mul_pos hu hA) hG, mul_nonneg hm hB]
  exact pos_of_mul_pos_right this hq.le

/-- D8 (atom 3<4 of Em): `⟪x3 - x4, w⟫ = (s-1) wE + t wB > 0`. -/
private theorem spa5n_w34 {g c q s t A be : ℝ} (hs : s ≤ 1) (hst : 1 < s + t) (hA : 0 < A) (hG : 0 < g * q - c ^ 2)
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
private theorem spa5n_u_le {c q u v A be : ℝ} (hA : 0 < A) (hq : 0 < q) (hTA : u * be + v * A ≤ A)
    (hm3 : q ≤ (u - A) * c + (v + be) * q) (hB : 0 < -A * c + be * q) : u ≤ A := by
  by_contra h; push Not at h
  have hU : 0 < u - A := sub_pos.2 h
  nlinarith [mul_pos hU hB, mul_nonneg hA.le (sub_nonneg.2 hm3), mul_nonneg hq.le (sub_nonneg.2 hTA)]

/-- D7 (atom 2<0 of Em): `⟪x2 - x0, w⟫ = (u-A) wE + (v+be) wB > 0`. -/
private theorem spa5n_w20 {g c q u v A be : ℝ} (hA : 0 < A) (hG : 0 < g * q - c ^ 2) (hq : 0 < q) (huA : u ≤ A)
    (hm3 : 0 < (u - A) * c + (v + be) * q) (hB : 0 < -A * c + be * q) :
    0 < (u - A) * (-A * g + be * c) + (v + be) * (-A * c + be * q) := by
  have key : q * ((u - A) * (-A * g + be * c) + (v + be) * (-A * c + be * q)) =
      (A - u) * A * (g * q - c ^ 2) + ((u - A) * c + (v + be) * q) * (-A * c + be * q) := by ring
  have : 0 < q * ((u - A) * (-A * g + be * c) + (v + be) * (-A * c + be * q)) := by
    rw [key]; nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 huA) hA.le) hG.le, mul_pos hm3 hB]
  exact pos_of_mul_pos_right this hq.le

/-- D9 (derived half): `p1 - p2 = P + (1-c1)(A-u) > 0`. -/
private theorem spa5n_p12 {P c1 A u : ℝ} (hP : 0 < P) (hc1 : c1 ≤ 1) (hAu : u ≤ A) : 0 < P + (1 - c1) * (A - u) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hAu)]

/-- D6, `rho(x1 - x6) = Gm [(1-c1) Tq - (a be + b A)] > 0` (`al = -A`, so `a be - b al = a be + b A`). -/
private theorem spa5n_rho1 {a b c1 A be Tq : ℝ} (hc1 : c1 ≤ 1) (hT : 0 < Tq) (hab : a * be + b * A < 0) :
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

/-- vector algebra for the atoms: inner products against `w = α e4 + β e5`. -/
theorem spa5n_inner_w {e4 e5 y : ℝ³} {α β : ℝ} :
    ⟪y, α • e4 + β • e5⟫ = α * ⟪y, e4⟫ + β * ⟪y, e5⟫ := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]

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

/-! ### Dihedral letters (D6): vector algebra -/

theorem spa5n_binet (y w e4 e5 : ℝ³) :
    ⟪cross y w, cross e4 e5⟫ = ⟪y, e4⟫ * ⟪w, e5⟫ - ⟪y, e5⟫ * ⟪w, e4⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross]
  simp
  ring

/-! ### The cells E (T < 0) and Em (T > 0) -/

open Minimality.LexCell Minimality.T24.ViewGen

theorem spa5n_S3 {F : S0xFac 9 s0x_S24 x} {α β : ℝ} (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) :
    ⟪F.N 3, x 2 - x 6⟫ = 0 := by
  have h4 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have h5 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  rw [hd, spa5n_inner_w, h4, h5]; ring

end Minimality.T24.OSpec
