module

public import Minimality.OffBandT2Res6
public import Minimality.OffBandT2Edge02
public import Minimality.SeamRouteFrame
public import Minimality.Type24CollarA2S
public import Minimality.OffBandT2X0Pin
public import Minimality.OffBandT2Res7
public import Minimality.OffBandT2Free

@[expose] public section

/-!
# s654: the X = 0 edge of T2 (`tauB = 0`) by the edge-02 view V1

On `tauB = 0` (with `sigma = 0`): `x4 - x6 = lam (x5 - x2)`.  With the four pins
(`X0Pins`: `u ⟂ α, β`, `<α, x3 - x4> = 0`, `<β, x3 - x5> = 0`, `α = x4 - x0`, `β = x5 - x0`, `u = x5 - x2`)
every letter of V1 (lex view `(x0 - x2, x0 - x3, x0 - x4)`, rim 1-2-5-3-6, tie `z5 = z3` broken by the
flipped level-1 entry) holds as soon as `N_z = e - lam (d + e - 1) >= 0`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.OffBandT2Res8

/-! ## (L0) V1 with the flipped level-1 entry -/

section L0
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer Minimality.T24.ViewCell
  Minimality.OffBandT2Edge02

variable {x : Fin 7 → ℝ³}

/-- Tie variant with the flipped level-1 entry `(5, 3, 1, .pos)`: `z5 = z3` at level 0 and
`⟪x3, x0 - x3⟫ < ⟪x5, x0 - x3⟫` at level 1 (rim max at 5). -/
private theorem lexAny_of_e02_tie' (F : S0xFac 9 s0x_S24 x) (hf : F.f 8 (x 2) < F.f 8 (x 0))
    (h21 : ⟪x 2, x 0 - x 2⟫ < ⟪x 1, x 0 - x 2⟫) (h16 : ⟪x 1, x 0 - x 2⟫ < ⟪x 6, x 0 - x 2⟫)
    (h63 : ⟪x 6, x 0 - x 2⟫ < ⟪x 3, x 0 - x 2⟫) (h25 : ⟪x 2, x 0 - x 2⟫ < ⟪x 5, x 0 - x 2⟫)
    (h53 : ⟪x 5, x 0 - x 2⟫ = ⟪x 3, x 0 - x 2⟫) (h53' : ⟪x 3, x 0 - x 3⟫ < ⟪x 5, x 0 - x 3⟫) :
    Gen.LexAny F :=
  lexAny_of_cells F levE02 ![0, 0, 0] [[[(8, 0, .pos)]]] (e02_f8 F hf)
    [[(2, 1, 0, .neg)], [(1, 6, 0, .neg)], [(6, 3, 0, .neg)], [(2, 5, 0, .neg)], [(5, 3, 0, .zero)],
      [(5, 3, 1, .pos)]]
    ⟨h21, h16, h63, h25, h53, h53'⟩ [] trivial [] trivial (by decide)

end L0

/-! ## (L2) `N_z > 0` (pure reals) -/

/-- `N_z = e - lam (d + e - 1) > 0` from `0 < lam < 1`, `e > 1` and `lam d <= 1 ∨ d <= 1`. -/
theorem nz_pos {lam d e : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (he : 1 < e)
    (h : lam * d ≤ 1 ∨ d ≤ 1) : 0 < e - lam * (d + e - 1) := by
  rcases h with h | h
  · linarith only [mul_pos (by linarith : (0 : ℝ) < e - 1) (by linarith : (0 : ℝ) < 1 - lam), he, hl1, h]
  · linarith only [mul_pos (by linarith : (0 : ℝ) < e) (by linarith : (0 : ℝ) < 1 - lam), mul_nonneg hl0.le (by linarith : (0 : ℝ) ≤ 1 - d), hl0, hl1, he, h]

example : (0 : ℝ) < 2 - (1 / 2) * (1 + 2 - 1) :=
  nz_pos (lam := 1 / 2) (d := 1) (e := 2) (by norm_num) (by norm_num) (by norm_num) (Or.inr le_rfl)

/-! ## (L1, L4) abstract inner-product identities -/

section Abs
variable {α β u : ℝ³}

/-- (a) identity, abstract: `α = x4 - x0`, `β = x5 - x0`, `u = x5 - x2`; the left vector is
`W (x6 - x1)`, the right one `x0 - x2`. -/
private theorem a_ident_abs {s t lam d e : ℝ} (P1 : ⟪u, α⟫ = 0) (P2 : ⟪u, β⟫ = 0)
    (P3 : (s - 1) * ⟪α, α⟫ + t * ⟪α, β⟫ = 0) (P4 : s * ⟪α, β⟫ + (t - 1) * ⟪β, β⟫ = 0) :
    t * (t - 1) * ⟪(d + e - 1) • α - (e - 1) • β + (e - lam * (d + e - 1)) • u, u - β⟫ =
      (s - 1) * ⟪α, α⟫ * ((s + t - 1) * (e - 1) + (t - 1) * d) +
        t * (t - 1) * ⟪u, u⟫ * (e - lam * (d + e - 1)) := by
  have hαu : ⟪α, u⟫ = 0 := by rw [real_inner_comm]; exact P1
  have hβu : ⟪β, u⟫ = 0 := by rw [real_inner_comm]; exact P2
  simp only [inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left]
  linear_combination t * (t - 1) * (d + e - 1) * hαu - t * (t - 1) * (e - 1) * hβu
    - t * (t - 1) * (e - lam * (d + e - 1)) * P2
    - ((s + t - 1) * (e - 1) + (t - 1) * d) * P3 + t * (e - 1) * P4

/-- (L4) abstract: left vector `x2 - x6 = β - α + (lam - 1) u`, right `x6 - x3 = (1-s) α - t β - lam u`. -/
private theorem z26_ident_abs {s t lam : ℝ} (P1 : ⟪u, α⟫ = 0) (P2 : ⟪u, β⟫ = 0)
    (P3 : (s - 1) * ⟪α, α⟫ + t * ⟪α, β⟫ = 0) (P4 : s * ⟪α, β⟫ + (t - 1) * ⟪β, β⟫ = 0) :
    t * (t - 1) * ⟪β - α + (lam - 1) • u, (1 - s) • α - t • β - lam • u⟫ =
      t * (t - 1) * lam * (1 - lam) * ⟪u, u⟫ - (s - 1) * (s + t - 1) * ⟪α, α⟫ := by
  have hαu : ⟪α, u⟫ = 0 := by rw [real_inner_comm]; exact P1
  have hβu : ⟪β, u⟫ = 0 := by rw [real_inner_comm]; exact P2
  have hBA : ⟪β, α⟫ = ⟪α, β⟫ := real_inner_comm _ _
  simp only [inner_add_left, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  linear_combination t * (t - 1) * lam * hαu - t * (t - 1) * lam * hβu
    + t * (t - 1) * (lam - 1) * (1 - s) * P1 - t * (t - 1) * (lam - 1) * t * P2
    + t * (t - 1) * (1 - s) * hBA + (t ^ 2 + s - 1) * P3 + (-t ^ 2) * P4

end Abs

/-! ## Point-level identities from the pinned data -/

section Pts
open Minimality Minimality.H21 Minimality.T24.SAT
variable {x : Fin 7 → ℝ³}

/-- The four pins of the X = 0 edge, Euclidean form. -/
def X0Pins (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 5 - x 2, x 4 - x 0⟫ = 0 ∧ ⟪x 5 - x 2, x 5 - x 0⟫ = 0 ∧ ⟪x 4 - x 0, x 3 - x 4⟫ = 0 ∧
    ⟪x 5 - x 0, x 3 - x 5⟫ = 0

theorem pins_abs {s t : ℝ} (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hP : X0Pins x) :
    (s - 1) * ⟪x 4 - x 0, x 4 - x 0⟫ + t * ⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧
    s * ⟪x 4 - x 0, x 5 - x 0⟫ + (t - 1) * ⟪x 5 - x 0, x 5 - x 0⟫ = 0 := by
  obtain ⟨-, -, P3, P4⟩ := hP
  have e34 : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
    have : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
    rw [this, hx3]; module
  have e35 : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    have : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
    rw [this, hx3]; module
  rw [e34, inner_add_right, real_inner_smul_right, real_inner_smul_right] at P3
  rw [e35, inner_add_right, real_inner_smul_right, real_inner_smul_right] at P4
  refine ⟨P3, ?_⟩
  rw [real_inner_comm (x 4 - x 0) (x 5 - x 0)] at P4
  linarith

/-- (L1) the (a) identity at point level. -/
private theorem a_ident {s t lam d e f : ℝ} (h6 : x 4 - x 6 = lam • (x 5 - x 2))
    (h1 : (d + e + f - 1) • (x 1 - x 0) =
      f • (x 4 - x 0) + (e - 1) • (x 5 - x 0) - (e + lam * f) • (x 5 - x 2))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hP : X0Pins x) :
    t * (t - 1) * (d + e + f - 1) * ⟪x 6 - x 1, x 0 - x 2⟫ =
      (s - 1) * ⟪x 4 - x 0, x 4 - x 0⟫ * ((s + t - 1) * (e - 1) + (t - 1) * d) +
        t * (t - 1) * ⟪x 5 - x 2, x 5 - x 2⟫ * (e - lam * (d + e - 1)) := by
  obtain ⟨P3, P4⟩ := pins_abs hx3 hP
  have hv : (d + e + f - 1) • (x 6 - x 1) = (d + e - 1) • (x 4 - x 0) - (e - 1) • (x 5 - x 0) +
      (e - lam * (d + e - 1)) • (x 5 - x 2) := by
    calc (d + e + f - 1) • (x 6 - x 1)
        = (d + e + f - 1) • ((x 4 - x 0) - (x 4 - x 6)) - (d + e + f - 1) • (x 1 - x 0) := by
          rw [← smul_sub]; congr 1; abel
      _ = (d + e + f - 1) • ((x 4 - x 0) - lam • (x 5 - x 2)) -
            (f • (x 4 - x 0) + (e - 1) • (x 5 - x 0) - (e + lam * f) • (x 5 - x 2)) := by
          rw [h6, h1]
      _ = _ := by module
  have h02 : x 0 - x 2 = (x 5 - x 2) - (x 5 - x 0) := by abel
  rw [mul_assoc (t * (t - 1)), ← real_inner_smul_left, hv, h02]
  exact a_ident_abs hP.1 hP.2.1 P3 P4

/-- (L4) `z2 - z6 = lam (1 - lam) |u|^2 - D` at view `x6 - x3`, times `t (t - 1)`. -/
theorem z26_ident {s t lam : ℝ} (h6 : x 4 - x 6 = lam • (x 5 - x 2))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hP : X0Pins x) :
    t * (t - 1) * ⟪x 2 - x 6, x 6 - x 3⟫ =
      t * (t - 1) * lam * (1 - lam) * ⟪x 5 - x 2, x 5 - x 2⟫ -
        (s - 1) * (s + t - 1) * ⟪x 4 - x 0, x 4 - x 0⟫ := by
  obtain ⟨P3, P4⟩ := pins_abs hx3 hP
  have e26 : x 2 - x 6 = (x 5 - x 0) - (x 4 - x 0) + (lam - 1) • (x 5 - x 2) := by
    have : x 2 - x 6 = (x 4 - x 6) - (x 4 - x 0) + (x 5 - x 0) - (x 5 - x 2) := by abel
    rw [this, h6]; module
  have e63 : x 6 - x 3 = (1 - s) • (x 4 - x 0) - t • (x 5 - x 0) - lam • (x 5 - x 2) := by
    have : x 6 - x 3 = (x 4 - x 0) - (x 4 - x 6) - (x 3 - x 0) := by abel
    rw [this, h6, hx3]; module
  rw [e26, e63]
  exact z26_ident_abs hP.1 hP.2.1 P3 P4

/-- (L4) branches 2 and 3 (`z6 <= z2` at view `x6 - x3`) force `lam < 1`. -/
theorem lam_lt_one {s t lam : ℝ} (hs : 1 < s) (ht : 1 < t) (hl : 0 < lam)
    (h40 : x 4 ≠ x 0) (h6 : x 4 - x 6 = lam • (x 5 - x 2))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hP : X0Pins x)
    (hbr : ⟪x 6, x 6 - x 3⟫ ≤ ⟪x 2, x 6 - x 3⟫) : lam < 1 := by
  have hz := z26_ident h6 hx3 hP
  have hA : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.2 (sub_ne_zero.2 h40)
  have hU : 0 ≤ ⟪x 5 - x 2, x 5 - x 2⟫ := real_inner_self_nonneg
  have h26 : 0 ≤ ⟪x 2 - x 6, x 6 - x 3⟫ := by rw [inner_sub_left]; linarith
  have htt : 0 < t * (t - 1) := mul_pos (by linarith) (by linarith)
  have hD : 0 < (s - 1) * (s + t - 1) * ⟪x 4 - x 0, x 4 - x 0⟫ :=
    mul_pos (mul_pos (by linarith) (by linarith)) hA
  by_contra hc
  push Not at hc
  have : t * (t - 1) * lam * (1 - lam) * ⟪x 5 - x 2, x 5 - x 2⟫ ≤ 0 := by
    have h1 : t * (t - 1) * lam * (1 - lam) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos htt hl).le (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg h1 hU
  linarith only [mul_nonneg htt.le h26, hz, hD, this, htt, h26]

/-! ## The V1 letters -/

theorem fac_ne (F : S0xFac 9 s0x_S24 x) (k : Fin 9) {i j : Fin 7} (hi : i ∈ s0x_S24 k)
    (hj : j ∉ s0x_S24 k) : x i ≠ x j := by
  intro h
  have h1 := F.zero k i hi
  have h2 := F.neg k j hj
  rw [← h] at h2
  linarith

/-- (f) `f8(x2) < f8(x0)` on the pinned family (facet 8 = 346). -/
theorem f8_letter (F : S0xFac 9 s0x_S24 x) {s t lam d e f : ℝ} (hs : 1 < s) (ht : 0 < t)
    (hl : 0 < lam) (hd : 0 < d) (he : 1 < e) (hf : 0 < f)
    (h6 : x 4 - x 6 = lam • (x 5 - x 2))
    (h1 : (d + e + f - 1) • (x 1 - x 0) =
      f • (x 4 - x 0) + (e - 1) • (x 5 - x 0) - (e + lam * f) • (x 5 - x 2))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : F.f 8 (x 2) < F.f 8 (x 0) := by
  have z3 := F.zero 8 3 (by decide)
  have z4 := F.zero 8 4 (by decide)
  have z6 := F.zero 8 6 (by decide)
  have n1 := F.neg 8 1 (by decide)
  have k16 := F.hN 8 (x 1) (x 6)
  have k46 := F.hN 8 (x 4) (x 6)
  have k36 := F.hN 8 (x 3) (x 6)
  have k02 := F.hN 8 (x 0) (x 2)
  have E6 := congrArg (fun v => ⟪F.N 8, v⟫) h6
  have E1 := congrArg (fun v => ⟪F.N 8, v⟫) h1
  have E3 := congrArg (fun v => ⟪F.N 8, v⟫) hx3
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right] at E6 E1 E3 k16 k46 k36 k02
  have E25 : ⟪F.N 8, x 5⟫ = ⟪F.N 8, x 2⟫ := by
    have : lam * (⟪F.N 8, x 5⟫ - ⟪F.N 8, x 2⟫) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hl.ne'
    · linarith
  have E34 : ⟪F.N 8, x 3⟫ = ⟪F.N 8, x 4⟫ := by linarith
  have key : (t * d + (e - 1) * (s + t - 1)) * (⟪F.N 8, x 5⟫ - ⟪F.N 8, x 0⟫) =
      (s - 1) * (d + e + f - 1) * (⟪F.N 8, x 1⟫ - ⟪F.N 8, x 4⟫) := by
    linear_combination -(s - 1) * E1 - (d + e - 1) * E3 + (d + e - 1) * E34
      + (s - 1) * (e + lam * f) * E25
  have hS0 : 0 < t * d + (e - 1) * (s + t - 1) :=
    by linarith only [mul_pos ht hd, mul_pos (by linarith : (0 : ℝ) < e - 1) (by linarith : (0 : ℝ) < s + t - 1), he, hs, ht, hd]
  have hW : 0 < (s - 1) * (d + e + f - 1) := mul_pos (by linarith) (by linarith)
  have h14 : ⟪F.N 8, x 1⟫ - ⟪F.N 8, x 4⟫ < 0 := by linarith
  have hneg : (t * d + (e - 1) * (s + t - 1)) * (⟪F.N 8, x 5⟫ - ⟪F.N 8, x 0⟫) < 0 := by
    rw [key]; exact mul_neg_of_pos_of_neg hW h14
  have h50 : ⟪F.N 8, x 5⟫ - ⟪F.N 8, x 0⟫ < 0 := by
    by_contra hc; push Not at hc; linarith only [mul_nonneg hS0.le hc, hneg, hS0, hc]
  linarith

/-- **V1 on the pinned X = 0 family**: every letter of `lexAny_of_e02_tie'`, given `N_z >= 0`. -/
private theorem v1_close (F : S0xFac 9 s0x_S24 x) {s t lam d e f : ℝ} (hs : 1 < s) (ht : 1 < t)
    (hl : 0 < lam) (hd : 0 < d) (he : 1 < e) (hf : 0 < f) (hNz : 0 ≤ e - lam * (d + e - 1))
    (h6 : x 4 - x 6 = lam • (x 5 - x 2))
    (h1 : (d + e + f - 1) • (x 1 - x 0) =
      f • (x 4 - x 0) + (e - 1) • (x 5 - x 0) - (e + lam * f) • (x 5 - x 2))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hP : X0Pins x)
    (hOB : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0) (h02 : ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) :
    Gen.LexAny F := by
  have n40 : x 4 ≠ x 0 := fac_ne F 0 (i := 0) (j := 4) (by decide) (by decide) |>.symm
  have n52 : x 5 ≠ x 2 := (fac_ne F 5 (i := 2) (j := 5) (by decide) (by decide)).symm
  have n53 : x 5 ≠ x 3 := (fac_ne F 7 (i := 3) (j := 5) (by decide) (by decide)).symm
  have n12 : x 1 ≠ x 2 := fac_ne F 1 (i := 1) (j := 2) (by decide) (by decide)
  have P1 := hP.1
  have P2 := hP.2.1
  have P4 := hP.2.2.2
  have P4' := (pins_abs hx3 hP).2
  have hf8 := f8_letter F hs (by linarith) hl hd he hf h6 h1 hx3
  have e02 : x 0 - x 2 = (x 5 - x 2) - (x 5 - x 0) := by abel
  have h21 : ⟪x 2, x 0 - x 2⟫ < ⟪x 1, x 0 - x 2⟫ := by
    have e : x 0 - x 2 = (x 0 - x 1) + (x 1 - x 2) := by abel
    have hpos : 0 < ⟪x 1 - x 2, x 1 - x 2⟫ := real_inner_self_pos.2 (sub_ne_zero.2 n12)
    have hc : ⟪x 1 - x 2, x 0 - x 1⟫ = -⟪x 0 - x 1, x 2 - x 1⟫ := by
      rw [real_inner_comm, ← inner_neg_right, neg_sub]
    have : 0 < ⟪x 1 - x 2, x 0 - x 2⟫ := by
      rw [e, inner_add_right, hc]; linarith
    rw [inner_sub_left] at this; linarith
  have h16 : ⟪x 1, x 0 - x 2⟫ < ⟪x 6, x 0 - x 2⟫ := by
    have hid := a_ident h6 h1 hx3 hP
    have hA : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.2 (sub_ne_zero.2 n40)
    have hU : 0 ≤ ⟪x 5 - x 2, x 5 - x 2⟫ := real_inner_self_nonneg
    have hK : 0 < (s - 1) * ⟪x 4 - x 0, x 4 - x 0⟫ * ((s + t - 1) * (e - 1) + (t - 1) * d) := by
      apply mul_pos (mul_pos (by linarith) hA)
      linarith only [mul_pos (by linarith : (0 : ℝ) < s + t - 1) (by linarith : (0 : ℝ) < e - 1),
        mul_pos (by linarith : (0 : ℝ) < t - 1) hd, hs, ht, he, hd]
    have hU2 : 0 ≤ t * (t - 1) * ⟪x 5 - x 2, x 5 - x 2⟫ * (e - lam * (d + e - 1)) :=
      mul_nonneg (mul_nonneg (mul_pos (by linarith) (by linarith)).le hU) hNz
    have hc : 0 < t * (t - 1) * (d + e + f - 1) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hpos : 0 < t * (t - 1) * (d + e + f - 1) * ⟪x 6 - x 1, x 0 - x 2⟫ := by
      rw [hid]; linarith
    have := (pos_iff_pos_of_mul_pos hpos).1 hc
    rw [inner_sub_left] at this; linarith
  have h63 : ⟪x 6, x 0 - x 2⟫ < ⟪x 3, x 0 - x 2⟫ := by
    have k : ⟪x 3, x 0 - x 2⟫ - ⟪x 6, x 0 - x 2⟫ = ⟪x 2, x 6 - x 3⟫ - ⟪x 0, x 6 - x 3⟫ := by
      simp only [inner_sub_right]
      rw [real_inner_comm (x 6) (x 2), real_inner_comm (x 3) (x 2), real_inner_comm (x 6) (x 0),
        real_inner_comm (x 3) (x 0)]
      ring
    linarith
  have h25 : ⟪x 2, x 0 - x 2⟫ < ⟪x 5, x 0 - x 2⟫ := by
    have : 0 < ⟪x 5 - x 2, x 0 - x 2⟫ := by
      rw [e02, inner_sub_right, P2, sub_zero]; exact real_inner_self_pos.2 (sub_ne_zero.2 n52)
    rw [inner_sub_left] at this; linarith
  have h53 : ⟪x 5, x 0 - x 2⟫ = ⟪x 3, x 0 - x 2⟫ := by
    have e35 : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
      have : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
      rw [this, hx3]; module
    have hαu : ⟪x 4 - x 0, x 5 - x 2⟫ = 0 := by rw [real_inner_comm]; exact P1
    have hβu : ⟪x 5 - x 0, x 5 - x 2⟫ = 0 := by rw [real_inner_comm]; exact P2
    have : ⟪x 3 - x 5, x 0 - x 2⟫ = 0 := by
      rw [e35, e02, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_sub_right (x 4 - x 0) (x 5 - x 2) (x 5 - x 0),
        inner_sub_right (x 5 - x 0) (x 5 - x 2) (x 5 - x 0), hαu, hβu]
      linear_combination -P4'
    rw [inner_sub_left] at this; linarith
  have h53' : ⟪x 3, x 0 - x 3⟫ < ⟪x 5, x 0 - x 3⟫ := by
    have e : x 0 - x 3 = (x 5 - x 3) - (x 5 - x 0) := by abel
    have hv : ⟪x 5 - x 3, x 5 - x 0⟫ = 0 := by
      rw [real_inner_comm, ← neg_sub (x 3) (x 5), inner_neg_right, P4, neg_zero]
    have : 0 < ⟪x 5 - x 3, x 0 - x 3⟫ := by
      rw [e, inner_sub_right, hv, sub_zero]; exact real_inner_self_pos.2 (sub_ne_zero.2 n53)
    rw [inner_sub_left] at this; linarith
  exact lexAny_of_e02_tie' F hf8 h21 h16 h63 h25 h53 h53'

end Pts

/-! ## The bridge from the Residual6 hypotheses (frame `Y = frameY x 1 0 2 6`) -/

section Bridge
open Finset Minimality Minimality.T24 Minimality.T24.TailCerts Minimality.T24.Sym Minimality.TailSplit
  Minimality.TailK2Close Minimality.TailK2Wire Minimality.TailLam2Split Minimality.TailFlipFacet
  Minimality.OffBandWlog Minimality.CoverOB1 Minimality.HeadMirrorMid Minimality.T24.Corner
  Minimality.Frame Minimality.H21 Minimality.T24.Stmt Minimality.TailWire
  Minimality.T24.ChamberAssembly Minimality.EdgeTilt Minimality.MidQuad Minimality.MidQuad2
  Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly Minimality.TailMirror
  Minimality.OpenSeven Minimality.OffBandT2Free
  Minimality.OffBandT2Guards Minimality.OffBandT2Wire Minimality.OffBandFreeRows
open Minimality.OffBandT2Cert Minimality.OffBandT2Res4 Minimality.OffBandT2Signs Minimality.T24.ResidueRows
  Minimality.OffBandT2Res5 Minimality.OffBandT2Res6 Minimality.T24.CollarA2S Minimality.SeamRoute3
  Minimality.RimCell

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-- `N_z = e - lam (d + e - 1)` in frame entries, `lam = b / (e - 1)`. -/
noncomputable def NzY (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  Y 5 1 - Y 4 1 / (Y 5 1 - 1) * (Y 5 0 + Y 5 1 - 1)

private theorem emb_lin (M : Matrix (Fin 3) (Fin 3) ℝ) (a b c : ℝ) (u v w : Fin 3 → ℝ) :
    emb M (a • u + b • v - c • w) = a • emb M u + b • emb M v - c • emb M w := by
  simp only [emb, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, WithLp.toLp_add,
    WithLp.toLp_sub, WithLp.toLp_smul]

private theorem emb_smul' (M : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ) (u : Fin 3 → ℝ) :
    emb M (a • u) = a • emb M u := by
  simp only [emb, Matrix.mulVec_smul, WithLp.toLp_smul]

/-- (L5 + parametrisation) On `tauB = 0` (with `sigma = 0`): `s, t > 1`, `lam = b/(e-1) > 0`,
`(a, b, c) = (lam d, lam (e-1), 1 + lam f)`, `x4 - x6 = lam (x5 - x2)` and the position of `x1`. -/
theorem x0_data (hdom : CoreRestDomain x F s t) (hT : Tail x) (hg' : gdet (x ∘ pi24) < 0)
    (hσ : sigma542 F = 0) (hτ0 : OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0) :
    1 < s ∧ 1 < t ∧ 0 < frameY x 1 0 2 6 4 1 / (frameY x 1 0 2 6 5 1 - 1) ∧
    0 < frameY x 1 0 2 6 5 0 ∧ 1 < frameY x 1 0 2 6 5 1 ∧ 0 < frameY x 1 0 2 6 5 2 ∧
    frameY x 1 0 2 6 4 0 =
      frameY x 1 0 2 6 4 1 / (frameY x 1 0 2 6 5 1 - 1) * frameY x 1 0 2 6 5 0 ∧
    frameY x 1 0 2 6 4 2 =
      1 + frameY x 1 0 2 6 4 1 / (frameY x 1 0 2 6 5 1 - 1) * frameY x 1 0 2 6 5 2 ∧
    x 4 - x 6 = (frameY x 1 0 2 6 4 1 / (frameY x 1 0 2 6 5 1 - 1)) • (x 5 - x 2) ∧
    (frameY x 1 0 2 6 5 0 + frameY x 1 0 2 6 5 1 + frameY x 1 0 2 6 5 2 - 1) • (x 1 - x 0) =
      frameY x 1 0 2 6 5 2 • (x 4 - x 0) + (frameY x 1 0 2 6 5 1 - 1) • (x 5 - x 0) -
        (frameY x 1 0 2 6 5 1 +
          frameY x 1 0 2 6 4 1 / (frameY x 1 0 2 6 5 1 - 1) * frameY x 1 0 2 6 5 2) •
            (x 5 - x 2) := by
  have C := tailCtx_of hdom hT
  have H := C.facts
  have hs1 := s_gt_one_T2 hdom hT hg' hσ
  have hσB := sigB_of_sigma F H hσ
  obtain ⟨-, -, he⟩ := xy_T2 H hs1 hσB (le_of_eq hτ0.symm) C.hA4
  have hE := frameE_det_ne_of_fac F
  have k46 := sub_emb_g x 1 0 2 6 hE 4 6
  have k52 := sub_emb_g x 1 0 2 6 hE 5 2
  have k10 := sub_emb_g x 1 0 2 6 hE 1 0
  have k40 := sub_emb_g x 1 0 2 6 hE 4 0
  have k50 := sub_emb_g x 1 0 2 6 hE 5 0
  have hgd := gdet_eq F C.hs C.ht C.hx3
  have hT' : gdet x < 0 := hT
  unfold OffBandT2Wire.sigB at hσB
  unfold OffBandT2Wire.tauB at hτ0
  have p0 := congrFun H.hx3 0
  have p1 := congrFun H.hx3 1
  have p2 := congrFun H.hx3 2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at p0 p1 p2
  simp at p0 p1 p2
  set Y := frameY x 1 0 2 6 with hY
  set lam := Y 4 1 / (Y 5 1 - 1) with hlam
  have hE1 : 0 < Y 5 1 - 1 := by linarith
  have hb : Y 4 1 = lam * (Y 5 1 - 1) := by rw [hlam]; field_simp
  have hl : 0 < lam := div_pos H.p41 hE1
  have hst := H.hst
  have hX0 : (Y 5 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 5 0 + Y 5 2) = 0 := by
    have h : (s + t - 1) * ((Y 5 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 5 0 + Y 5 2)) = 0 := by
      linear_combination t * hτ0 - (t - 1) * hσB
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hst.ne'
    · exact h
  have hP0 : (Y 4 2 - 1) * (Y 5 0 + Y 5 1 - 1) - Y 5 2 * (Y 4 0 + Y 4 1) = 0 := by
    have h : t * ((Y 4 2 - 1) * (Y 5 0 + Y 5 1 - 1) - Y 5 2 * (Y 4 0 + Y 4 1)) = 0 := by
      linear_combination hσB - (s - 1) * hX0
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h H.ht.ne'
    · exact h
  have hAC : (Y 5 1 - 1) * ((Y 4 0 - lam * Y 5 0) + (Y 4 2 - 1 - lam * Y 5 2)) = 0 := by
    linear_combination hX0 + (Y 5 0 + Y 5 2) * hb
  have hAC' : (Y 4 0 - lam * Y 5 0) + (Y 4 2 - 1 - lam * Y 5 2) = 0 := by
    rcases mul_eq_zero.1 hAC with h | h
    · exact absurd h hE1.ne'
    · exact h
  have hW : 0 < Y 5 0 + Y 5 1 + Y 5 2 - 1 := by linarith [H.p50, H.p52]
  have hC2 : (Y 4 2 - 1 - lam * Y 5 2) * (Y 5 0 + Y 5 1 + Y 5 2 - 1) = 0 := by
    linear_combination hP0 + Y 5 2 * hb + Y 5 2 * hAC'
  have hC0 : Y 4 2 = 1 + lam * Y 5 2 := by
    rcases mul_eq_zero.1 hC2 with h | h
    · linarith
    · exact absurd h hW.ne'
  have hA0 : Y 4 0 = lam * Y 5 0 := by linarith
  have hp : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by linarith
  have hq : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by linarith
  have hr : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by linarith
  have hg2 : gdet x = -(lam * (Y 5 0 + Y 5 1 + Y 5 2 - 1)) * (t - 1) := by
    rw [hgd, hp, hq, hr, hA0, hb, hC0]; ring
  have ht1 : 1 < t := by
    have h : 0 < (lam * (Y 5 0 + Y 5 1 + Y 5 2 - 1)) * (t - 1) := by linarith
    have := (pos_iff_pos_of_mul_pos h).1 (mul_pos hl hW)
    linarith
  refine ⟨hs1, ht1, hl, H.p50, he, H.p52, hA0, hC0, ?_, ?_⟩
  · rw [k46, k52, ← emb_smul']
    congr 1
    funext k
    fin_cases k <;> simp [Matrix.vecHead, Matrix.vecTail, H.hY6, H.hY2, hA0, hb, hC0]
  · rw [k10, k40, k50, k52, ← emb_lin, ← emb_smul']
    congr 1
    funext k
    fin_cases k <;> simp [Matrix.vecHead, Matrix.vecTail, H.hY0, H.hY1, H.hY2, hA0, hb, hC0] <;> ring

/-- (L3) On `x4 - x6 = lam (x5 - x2)` (so `kJ = 0`), `¬ Q45HalfPred` forces `a <= 1 ∨ d <= 1`. -/
theorem ad_le_of_notPred (hdom : CoreRestDomain x F s t) {lam : ℝ}
    (ha : frameY x 1 0 2 6 4 0 = lam * frameY x 1 0 2 6 5 0)
    (hb : frameY x 1 0 2 6 4 1 = lam * (frameY x 1 0 2 6 5 1 - 1))
    (hc : frameY x 1 0 2 6 4 2 = 1 + lam * frameY x 1 0 2 6 5 2)
    (hn : ¬ T24.Q45HalfPred F) : frameY x 1 0 2 6 4 0 ≤ 1 ∨ frameY x 1 0 2 6 5 0 ≤ 1 := by
  obtain ⟨_, _, _, _, hs, ht, hx3, _⟩ := hdom
  have H := facts_of_fac F hs ht hx3
  have hE := frameE_det_ne_of_fac F
  by_contra hcon
  push Not at hcon
  apply notHyp_of_notPred F hs ht hx3 hn
  have hk : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 := by
    rw [det3_g x 1 0 2 6 hE 5 6 2 6 4 6]
    have : (Matrix.of ![frameY x 1 0 2 6 5 - frameY x 1 0 2 6 6, frameY x 1 0 2 6 2 - frameY x 1 0 2 6 6,
        frameY x 1 0 2 6 4 - frameY x 1 0 2 6 6]).det = 0 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6]
      simp [ha, hb, hc]
      ring
    rw [this, mul_zero]
  have f5 : ∀ i : Fin 7, 1 < frameY x 1 0 2 6 i 0 → ⟪F.N 5, x i - x 0⟫ < 0 := by
    intro i hi
    have k := F.hN 5 (x i) (x 0)
    rw [f5_frame F hE i] at k
    have h0 := F.neg 5 0 (by decide)
    rw [← k]
    linarith only [mul_pos (sub_pos.2 hi) (neg_pos.2 h0), hi, h0]
  unfold T24.Q45.Q45HalfHyp
  refine ⟨fun h => ?_, fun h => ?_, fun _ => ⟨f5 4 hcon.1, f5 5 hcon.2⟩⟩
  · rw [hk, zero_mul] at h; exact absurd h (lt_irrefl 0)
  · rw [hk, zero_mul] at h; exact absurd h (lt_irrefl 0)

/-- **V1 closes the X = 0 edge** wherever `N_z >= 0` (pins as a hypothesis). -/
private theorem x0_lexAny (hdom : CoreRestDomain x F s t) (hT : Tail x) (hg' : gdet (x ∘ pi24) < 0)
    (hσ : sigma542 F = 0) (h02 : ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫)
    (hτ0 : OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0) (hP : X0Pins x)
    (hNz : 0 ≤ NzY (frameY x 1 0 2 6)) : Gen.LexAny F := by
  obtain ⟨hs1, ht1, hl, hd, he, hf, -, -, hv, h1⟩ := x0_data hdom hT hg' hσ hτ0
  have hOB : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 := hdom.1.1
  exact v1_close F hs1 ht1 hl hd he hf hNz hv h1 hdom.2.2.2.2.2.2.1 hP hOB h02

/-- `N_z > 0` off branch 1 when `¬ Q45HalfPred` (L3 + L4 + L2). -/
private theorem nz_pos_of (hdom : CoreRestDomain x F s t) (hT : Tail x) (hg' : gdet (x ∘ pi24) < 0)
    (hσ : sigma542 F = 0) (hτ0 : OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0) (hP : X0Pins x)
    (hn : ¬ T24.Q45HalfPred F) (hbr : ⟪x 6, x 6 - x 3⟫ ≤ ⟪x 2, x 6 - x 3⟫) :
    0 < NzY (frameY x 1 0 2 6) := by
  obtain ⟨hs1, ht1, hl, hd, he, hf, ha, hc, hv, h1⟩ := x0_data hdom hT hg' hσ hτ0
  have n40 : x 4 ≠ x 0 := (fac_ne F 0 (i := 0) (j := 4) (by decide) (by decide)).symm
  have hl1 := lam_lt_one hs1 ht1 hl n40 hv hdom.2.2.2.2.2.2.1 hP hbr
  have hb : frameY x 1 0 2 6 4 1 =
      frameY x 1 0 2 6 4 1 / (frameY x 1 0 2 6 5 1 - 1) * (frameY x 1 0 2 6 5 1 - 1) := by
    field_simp [(by linarith only [he] : (0 : ℝ) < frameY x 1 0 2 6 5 1 - 1).ne']
  unfold NzY
  rcases ad_le_of_notPred hdom ha hb hc hn with h | h
  · exact nz_pos hl hl1 he (Or.inl (by rw [← ha]; exact h))
  · exact nz_pos hl hl1 he (Or.inr h)

/-- **x0_close** (merge form): the Residual6 hypotheses with `tauB = 0`, the pins and `N_z >= 0`
are contradictory. -/
theorem x0_close (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hdom : CoreRestDomain x F s t) (hT : Tail x) (hg' : gdet (x ∘ pi24) < 0)
    (hσ : sigma542 F = 0) (h02 : ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫)
    (hτ0 : OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0) (hNR : ¬ IsRupert (univ.image x))
    (hP : X0Pins x) (hNz : ¬ NzY (frameY x 1 0 2 6) < 0) : False :=
  hNR (T24.EM.isRupert_of_lexAny F (x0_lexAny hdom hT hg' hσ h02 hτ0 hP (not_lt.1 hNz)))

/-- **x0_close'**: with `¬ Q45HalfPred`, only branch 1 with `N_z < 0` is left. -/
private theorem x0_close' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hdom : CoreRestDomain x F s t) (hT : Tail x) (hg' : gdet (x ∘ pi24) < 0)
    (hσ : sigma542 F = 0) (h02 : ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫)
    (hpat : (⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) ∨
        (⟪x 5, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 6, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) ∨
        (⟪x 2, x 6 - x 3⟫ = ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 4, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧
          ⟪x 5, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫))
    (hτ0 : OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0) (hNR : ¬ IsRupert (univ.image x))
    (hP : X0Pins x) (hn : ¬ T24.Q45HalfPred F)
    (hb1 : ¬ ((⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) ∧
      NzY (frameY x 1 0 2 6) < 0)) : False := by
  apply x0_close x F s t hdom hT hg' hσ h02 hτ0 hNR hP
  intro hneg
  rcases hpat with h | h | h
  · exact hb1 ⟨h, hneg⟩
  · exact absurd hneg (not_lt.2 (nz_pos_of hdom hT hg' hσ hτ0 hP hn h.2.le).le)
  · exact absurd hneg (not_lt.2 (nz_pos_of hdom hT hg' hσ hτ0 hP hn h.1.symm.le).le)

end Bridge

/-! ## The pins from the rows (guards `P4N`, `L2N` as in `t2_all_rows`) -/

section Pins
open Finset Minimality Minimality.T24 Minimality.T24.TailCerts Minimality.T24.Sym Minimality.TailSplit
  Minimality.TailK2Close Minimality.TailK2Wire Minimality.TailLam2Split Minimality.TailFlipFacet
  Minimality.OffBandWlog Minimality.CoverOB1 Minimality.HeadMirrorMid Minimality.T24.Corner
  Minimality.Frame Minimality.H21 Minimality.T24.Stmt Minimality.TailWire
  Minimality.T24.ChamberAssembly Minimality.EdgeTilt Minimality.MidQuad Minimality.MidQuad2
  Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly Minimality.TailMirror
  Minimality.OpenSeven Minimality.OffBandT2Free
  Minimality.OffBandT2Guards Minimality.OffBandT2Wire Minimality.OffBandFreeRows
open Minimality.OffBandT2Cert Minimality.OffBandT2Res4 Minimality.OffBandT2Signs Minimality.T24.ResidueRows
  Minimality.OffBandT2Res5 Minimality.OffBandT2Res6 Minimality.T24.CollarA2S Minimality.SeamRoute3
  Minimality.RimCell

open Finset Minimality Minimality.T24 Minimality.T24.TailCerts Minimality.TailSplit Minimality.TailK2Close
  Minimality.TailLam2Split Minimality.TailFlipFacet Minimality.CoverOB1 Minimality.Frame Minimality.H21
  Minimality.T24.SAT Minimality.MidAssembly Minimality.OffBandT2Guards Minimality.OffBandT2Wire
  Minimality.OffBandT2Cert Minimality.OffBandT2Res4 Minimality.OffBandDepths Minimality.OffBandT2Rows
  Minimality.OffBandT2Assemble Minimality.OffBandT2X0Pin Minimality.T24.CollarA2S Minimality.T24.CollarI1
  Minimality.T24.Sym Minimality.T24.ResidueRows

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

theorem pr_Gm_eq (x : Fin 7 → ℝ³) (u v : Fin 3 → ℝ) :
    pr (Gm x) u v = ipG (frameGram x 1 0 2 6) u v := by
  simp only [pr, Gm, ipG, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
    frameGram_symm x 1 0 2 6 1 0, frameGram_symm x 1 0 2 6 2 0, frameGram_symm x 1 0 2 6 2 1]
  ring

/-- **X0Pins from the rows**: on `tauB = 0`, the six rows D1, D4, L2, L8, P4, N5 (Rupert otherwise;
L2 / P4 under the named guards `L2N`, `P4N` of `t2_all_rows`) vanish and pin the metric. -/
theorem x0Pins_of_rows (hdom : CoreRestDomain x F s t) (hT : Tail x) (hL : 0 ≤ Lam2 x)
    (hLD : 0 ≤ LamD (Yf x)) (hg' : gdet (x ∘ pi24) < 0) (hst : sigma542 F ≤ tau542 F)
    (hσ : sigma542 F = 0) (hτ0 : OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0)
    (hpa : frameY x 1 0 2 6 3 0 ≠ frameY x 1 0 2 6 4 0)
    (hNR : ¬ IsRupert (univ.image x)) : X0Pins x := by
  obtain ⟨hs1, ht1, hl, hd, he, hf, ha, hc, -, -⟩ := x0_data hdom hT hg' hσ hτ0
  have C := tailCtx_of hdom hT
  have H := C.facts
  have hE := frameE_det_ne_of_fac F
  have hσB := sigB_of_sigma F H hσ
  have hN5 : 0 ≤ pr (Gm x) (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 4)
      (frameY x 1 0 2 6 5 - frameY x 1 0 2 6 2) :=
    row_of F hNR fun E hE' hn => n5_of_not_rupert H hs1 hσB (le_of_eq hτ0.symm) C.hA4 E hE' hn
  rcases t2_rows hdom hT hL hLD hg' with hR | hAD
  · exact absurd hR hNR
  have hgm0 := gm_of_mirror F C.facts hg'
  have hτ' := tau_of_T2 hdom hst hσ
  have hL2 : 0 ≤ pr (Gm x) (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 5)
      ![frameY x 1 0 2 6 5 0 + frameY x 1 0 2 6 5 1 - 1, 0, frameY x 1 0 2 6 5 2] :=
    l2_of_T2 hdom hT hg' hst hσ (l2n_of C.facts hs1 hσB hτ' C.hA4 hgm0) hNR
  have hP4 : 0 ≤ pr (Gm x) (sigS6 (frameY x 1 0 2 6)) (rayS6 (frameY x 1 0 2 6)) := by
    rcases lt_or_gt_of_ne hpa with h | h
    · exact row_of F hNR fun E hE' hn =>
        p4_Y C.facts hs1 hσB hτ' C.hA4 (p4N_of C.facts hs1 hσB hτ' C.hA4 hgm0 h) E hE' hn
    · exact row_of F hNR fun E hE' hn => p4_pgt_Y C.facts hs1 hσB hτ' C.hA4 h E hE' hn
  obtain ⟨⟨hD1, -, -, hD4⟩, -, -⟩ := hAD
  have p0 := congrFun H.hx3 0
  have p1 := congrFun H.hx3 1
  have p2 := congrFun H.hx3 2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at p0 p1 p2
  simp at p0 p1 p2
  have e40 := inner_g x 1 0 2 6 hE 4 0 4 0
  have e45 := inner_g x 1 0 2 6 hE 4 0 5 0
  have e55 := inner_g x 1 0 2 6 hE 5 0 5 0
  have e524 := inner_g x 1 0 2 6 hE 5 2 4 0
  have e525 := inner_g x 1 0 2 6 hE 5 2 5 0
  rw [← pr_Gm_eq] at e40 e45 e55 e524 e525
  set Y := frameY x 1 0 2 6 with hY
  set lam := Y 4 1 / (Y 5 1 - 1) with hlam
  have hE1 : 0 < Y 5 1 - 1 := by linarith
  have hb : Y 4 1 = lam * (Y 5 1 - 1) := by rw [hlam]; field_simp
  have hp : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by linarith only [p0]
  have hq : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by linarith
  have hr : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by linarith
  have hgpos : 0 < gam46 Y := by
    have : gam46 Y = lam * Y 5 2 * (t - 1) * (Y 5 0 + Y 5 1 + Y 5 2 - 1) := by
      unfold gam46; rw [hp, hq, hr, ha, hb, hc]; ring
    rw [this]
    exact mul_pos (mul_pos (mul_pos hl hf) (by linarith)) (by linarith)
  have hL8 : 0 ≤ pr (Gm x) (Y 3 - Y 4) ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0] := by
    exact l8_of_T2' hdom hT hg' hσ hgpos.le hNR
  have hs : ∀ i j, Gm x i j = Gm x j i := fun i j => by
    have := congrArg (fun M => M j i) (Gm_symm x)
    simpa [Matrix.transpose_apply] using this
  have hD1' : 0 ≤ pr (Gm x) (t2S9 (shY Y) 1) (t2R9 (shY Y) 1) := by
    convert hD1 using 2 <;> funext k <;> fin_cases k <;> simp [t2S9, t2R9, shY, H.hY0, H.hY6]
  have hD4' : 0 ≤ pr (Gm x) (t2S9 (shY Y) 2) (t2R9 (shY Y) 2) := by
    convert hD4 using 2 <;> funext k <;> fin_cases k <;> simp [t2S9, t2R9, shY, H.hY0, H.hY2]
  have hL2' : 0 ≤ pr (Gm x) (t2S9 (shY Y) 4) (t2R9 (shY Y) 4) := by
    convert hL2 using 2 <;> funext k <;> fin_cases k <;> simp [t2S9, t2R9, shY]
  have hL8' : 0 ≤ pr (Gm x) (t2S9 (shY Y) 6) (t2R9 (shY Y) 6) := by
    convert hL8 using 2 <;> funext k <;> fin_cases k <;> simp [t2S9, t2R9, shY]
  have hP4' : 0 ≤ pr (Gm x) (t2S9 (shY Y) 7) (t2R9 (shY Y) 7) := by
    convert hP4 using 2 <;> funext k <;> fin_cases k <;> simp [t2S9, t2R9, shY, sigS6, rayS6, H.hY2] <;> ring
  have hN5' : 0 ≤ pr (Gm x) (t2S9 (shY Y) 8) (t2R9 (shY Y) 8) := by
    convert hN5 using 2 <;> funext k <;> fin_cases k <;> simp [t2S9, t2R9, shY, H.hY0, H.hY2]
  have ha' : (shY Y).a = lam * (shY Y).d := by simp only [shY]; exact ha
  have hb' : (shY Y).b = lam * ((shY Y).e - 1) := by simp only [shY]; exact hb
  have hc' : (shY Y).c = 1 + lam * (shY Y).f := by simp only [shY]; exact hc
  have hp' : (shY Y).p = 1 + s * ((shY Y).a - 1) + t * ((shY Y).d - 1) := by simp only [shY]; exact hp
  have hq' : (shY Y).q = s * (shY Y).b + t * (shY Y).e := by simp only [shY]; exact hq
  have hr' : (shY Y).r = s * (shY Y).c + t * (shY Y).f := by simp only [shY]; exact hr
  obtain ⟨z1, z2, -, -, z7, z8⟩ := rows_zero_of_X0 hs (shY Y) lam s t hl (by simpa [shY] using hf)
    (by linarith) (by simpa [shY] using he) ha' hb' hc' hp' hq' hr' hD1' hD4' hL2' hL8' hP4' hN5'
  obtain ⟨i1, i2, i3, i4⟩ := pins_of_X0 hs (shY Y) lam s t (by linarith) ha' hb' hc' hp' hq' hr'
    z1 z2 z7 z8
  have vA : Y 4 - Y 0 = ![(shY Y).a - 1, (shY Y).b, (shY Y).c] := by
    funext k; fin_cases k <;> simp [shY, H.hY0]
  have vB : Y 5 - Y 0 = ![(shY Y).d - 1, (shY Y).e, (shY Y).f] := by
    funext k; fin_cases k <;> simp [shY, H.hY0]
  have vU : Y 5 - Y 2 = ![(shY Y).d, (shY Y).e - 1, (shY Y).f] := by
    funext k; fin_cases k <;> simp [shY, H.hY2]
  rw [vA] at e40 e45 e524
  rw [vB] at e45 e55 e525
  rw [vU] at e524 e525
  have e34 : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
    have : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
    rw [this, C.hx3]; module
  have e35 : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    have : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
    rw [this, C.hx3]; module
  refine ⟨by rw [e524]; exact i1, by rw [e525]; exact i2, ?_, ?_⟩
  · rw [e34, inner_add_right, real_inner_smul_right, real_inner_smul_right, e40, e45]; exact i3
  · rw [e35, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm, e45, e55]
    exact i4

/-- **x0_close with the pins from the rows**: Residual6 hypotheses, `tauB = 0`, the guards `P4N`, `L2N`,
`¬ Q45HalfPred`, and not (branch 1 with `N_z < 0`): contradiction. -/
private theorem x0_close_rows (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hdom : CoreRestDomain x F s t) (hT : Tail x) (hL : 0 ≤ Lam2 x) (hLD : 0 ≤ LamD (Yf x))
    (hg' : gdet (x ∘ pi24) < 0) (hst : sigma542 F ≤ tau542 F) (hσ : sigma542 F = 0)
    (h02 : ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫)
    (hpat : (⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) ∨
        (⟪x 5, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 6, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) ∨
        (⟪x 2, x 6 - x 3⟫ = ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 4, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧
          ⟪x 5, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫))
    (hτ0 : OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0)
    (hpa : frameY x 1 0 2 6 3 0 ≠ frameY x 1 0 2 6 4 0)
    (hNR : ¬ IsRupert (univ.image x)) (hn : ¬ T24.Q45HalfPred F)
    (hb1 : ¬ ((⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) ∧
      NzY (frameY x 1 0 2 6) < 0)) : False :=
  x0_close' x F s t hdom hT hg' hσ h02 hpat hτ0 hNR
    (x0Pins_of_rows hdom hT hL hLD hg' hst hσ hτ0 hpa hNR) hn hb1

end Pins


section Res8
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.OSpec Minimality.T24.Q45
  Minimality.T24.ViewGen Minimality.LexCell Minimality.OffBandT2Edge25 Minimality.OffBandWlog
  Minimality.TailSplit Minimality.OffBandT2Res6 Minimality.OffBandT2Res7 Minimality.OffBandT2Cert
  Minimality.T24.TailCerts Minimality.T24.Sym Minimality.TailK2Close Minimality.TailK2Wire Minimality.TailLam2Split
  Minimality.TailFlipFacet Minimality.CoverOB1 Minimality.Frame Minimality.T24.Stmt Minimality.TailWire
  Minimality.OffBandT2Wire Minimality.OffBandT2Free Minimality.T24.ResidueRows Minimality.OffBandT2Signs
  Minimality.MidAssembly Minimality.T24.Corner Minimality.T24.Mer Minimality.T24.ChamberAssembly
  Minimality.OffBandT2Assemble Minimality.OffBandT2Res4 Minimality.T24.Q45 Minimality.OffBandT2Res5

/-- `OffBandT2Residual7` with its `tauB = 0` disjunct restricted to the unclosed part of the X = 0 edge:
`Q45HalfPred`, or branch 1 with `N_z < 0`, or `p = a`. -/
def OffBandT2Residual8 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      0 ≤ ⟪F.N 2, x 6 - x 3⟫ → 0 ≤ LamD (Yf x) → gdet (x ∘ pi24) < 0 →
      sigma542 F ≤ tau542 F → sigma542 F = 0 → F.f 4 (x 5) ≤ F.f 4 (x 2) →
      ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ⟪x 5, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 0, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ((⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) ∨
        (⟪x 5, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 6, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) ∨
        (⟪x 2, x 6 - x 3⟫ = ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 4, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧
          ⟪x 5, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫)) →
      ((OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0 ∧
          (T24.Q45HalfPred F ∨
            (((⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) ∧
              NzY (frameY x 1 0 2 6) < 0)) ∨
            frameY x 1 0 2 6 3 0 = frameY x 1 0 2 6 4 0)) ∨
        (T24.Q45HalfPred F ∧ T24.Q45.Q45Special' F ∧
          frameY x 1 0 2 6 4 0 < frameY x 1 0 2 6 3 0 ∧
          0 < OffBandT2Wire.tauB (frameY x 1 0 2 6) s t ∧ kOm x < 0 ∧ 1 < s ∧
          (F.f 4 (x 5) = F.f 4 (x 2) ∨ J52Tie x) ∧
          (ResB2T x s ∨
            (ResJ0b F s ∧ Q45S2AdjJ0 x (x 3 - x 4) (x 4 - x 0) ∧
              ¬ J0TiltOK F (x 3 - x 4) (x 4 - x 0))))) → ¬ IsRupert (univ.image x) →
      (CellA5 (shY (frameY x 1 0 2 6)) ∨ CellA8 (shY (frameY x 1 0 2 6)) ∨
          ∃ lam, CertOK9 (shY (frameY x 1 0 2 6)) lam)

theorem residual7_of_residual8 (h : OffBandT2Residual8) : OffBandT2Residual7 := by
  intro x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat hQ hNR
  rcases hQ with hτ0 | hQ
  · by_cases hn : T24.Q45HalfPred F
    · exact h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat
        (Or.inl ⟨hτ0, Or.inl hn⟩) hNR
    by_cases hb1 : (⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) ∧
        NzY (frameY x 1 0 2 6) < 0
    · exact h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat
        (Or.inl ⟨hτ0, Or.inr (Or.inl hb1)⟩) hNR
    by_cases hpa : frameY x 1 0 2 6 3 0 = frameY x 1 0 2 6 4 0
    · exact h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat
        (Or.inl ⟨hτ0, Or.inr (Or.inr hpa)⟩) hNR
    exact (x0_close_rows x F s t hdom hT hL hLD hg' hst hσ h02 hpat hτ0 hpa hNR hn hb1).elim
  · exact h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat (Or.inr hQ) hNR

end Res8

end Minimality.OffBandT2Res8
