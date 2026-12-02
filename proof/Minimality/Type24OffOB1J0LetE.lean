module

public import Minimality.Type24OffOB1Res
public import Minimality.Type24OffOB1K0W
public import Minimality.Type24OffOB1K0VmAC
public import Minimality.Type24OffOB1SpineA5q
public import Minimality.Type24OffOB1J0LetA

/-!
# Type24OffOB1J0LetE

Carbon A133 vertex-difference letters on the J0 pieces: D23^- (metric-free on its region, Regime II), D23^+, D36^+ / D36^- (Regime III), D06^- (x = C/A only), D03^- / D03^+ (z = B/A only). Exact referee: A133 CHECK J (RISK-OFFOB1-1201), 0 failures of region => view. Workflow lean-tiered: Haiku 5/7, Sonnet the other 2; duplicate a131 frame defs removed (imported from J0LetA).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}


/-! A133 CHECK J: Carbon's vertex-difference letters D23^-, D23^+, D36^+, D36^-, D06^-, D03^-, D03^+ (A133 CHECK J).
Common hypotheses = the J0 sampler's: nine facets strict, `J64RA64w`, decomposition `x3 - x0 = s (x4 - x0) + t (x5 - x0)`, `0 < s`, `0 < t`, `1 < s + t`.
Regions are Carbon's, cross-multiplied (`x = C/A`, `y = C/B`, `z = B/A` with A = vmA, B = vmB, C = vmC; alpha_2 = vmAl, beta_2 = vmBe, gamma_2 = vmGa;
b3 = oblX2 x 3, c3 = oblX6 x 3, a3 = oblX0 x 3). -/

-- from h_a133_D23m_1.lean
/-! A133 D23m: lex view `lex(x2 - x3, x0 - x2, x0 - x1)` on the 4-rim `0 - 5 - 2 - 6 - 0`. -/

def a133_D23mL : Fin 3 → Lev := ![.pair 2 3, .pair 0 2, .pair 0 1]
def a133_D23mRim : ZMod 4 → Fin 7 := ![0, 5, 2, 6]

theorem a133_D23m_e2 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (k : Fin 9) :
    F.f k (x 2) = F.f k (x 4) + vmAl x * (F.f k (x 0) - F.f k (x 4)) +
      vmBe x * (F.f k (x 3) - F.f k (x 4)) + vmGa x * (F.f k (x 6) - F.f k (x 4)) := by
  unfold vmAl vmBe vmGa
  linear_combination vm_expand F hc hRA hd k 2

theorem a133_D23m_span (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (w : ℝ³) :
    ⟪w, x 2 - x 4⟫ = vmAl x * ⟪w, x 0 - x 4⟫ + vmBe x * ⟪w, x 3 - x 4⟫ +
      vmGa x * ⟪w, x 6 - x 4⟫ := by
  have e := congrArg (fun u => ⟪w, u⟫) (vm_span F hc hRA hd (x 2 - x 4))
  simp only [inner_add_right, real_inner_smul_right] at e
  unfold vmAl vmBe vmGa
  linear_combination e

theorem a133_D23m_w (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (u : ℝ³) :
    ⟪u, x 2 - x 3⟫ = vmAl x * ⟪u, x 0 - x 4⟫ + (vmBe x - 1) * ⟪u, x 3 - x 4⟫ +
      vmGa x * ⟪u, x 6 - x 4⟫ := by
  rw [← sub_sub_sub_cancel_right (x 2) (x 3) (x 4), inner_sub_right,
    a133_D23m_span F hc hRA hd u]
  ring

theorem a133_D23m_v5 {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    x 3 - x 4 = (1 - s - t) • (x 0 - x 4) + t • (x 5 - x 4) := v4063_vec1 hd

theorem a133_D23m_p5 (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (y : ℝ³) :
    ⟪x 3 - x 4, y⟫ = (1 - s - t) * ⟪x 0 - x 4, y⟫ + t * ⟪x 5 - x 4, y⟫ := by
  rw [a133_D23m_v5 hd, inner_add_left, real_inner_smul_left, real_inner_smul_left]

theorem a133_D23m_q5A (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) :
    ⟪x 5 - x 4, x 0 - x 4⟫ = (s + t - 1) / t * vmA x := by
  have h := a133_D23m_p5 hRA hd (x 0 - x 4)
  have hRA3 : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hRA
  have e0 : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
  have h1 : t * ⟪x 5 - x 4, x 0 - x 4⟫ = (s + t - 1) * vmA x := by
    linear_combination -h + hRA3 - (1 - s - t) * e0
  rw [div_mul_eq_mul_div, eq_div_iff ht0.ne']
  linear_combination h1

theorem a133_D23m_q5B (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) :
    ⟪x 5 - x 4, x 3 - x 4⟫ = 1 / t * vmB x := by
  have h := a133_D23m_p5 hRA hd (x 3 - x 4)
  have e3 : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
  have h1 : t * ⟪x 5 - x 4, x 3 - x 4⟫ = vmB x := by
    linear_combination -h + e3 - (1 - s - t) * hRA
  rw [one_div_mul_eq_div, eq_div_iff ht0.ne']
  linear_combination h1

theorem a133_D23m_q5C (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) :
    ⟪x 5 - x 4, x 6 - x 4⟫ = 0 := by
  have h := a133_D23m_p5 hRA hd (x 6 - x 4)
  have hCB : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by
    rw [real_inner_comm]; exact (vm_orth hc hd).2
  have hCA : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by
    rw [real_inner_comm]; exact (vm_orth hc hd).1
  have h1 : t * ⟪x 5 - x 4, x 6 - x 4⟫ = 0 := by
    linear_combination -h + hCB - (1 - s - t) * hCA
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd h2 ht0.ne'
  · exact h2

theorem a133_D23m_d50 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (q5A : ⟪x 5 - x 4, x 0 - x 4⟫ = (s + t - 1) / t * vmA x)
    (q5B : ⟪x 5 - x 4, x 3 - x 4⟫ = 1 / t * vmB x)
    (q5C : ⟪x 5 - x 4, x 6 - x 4⟫ = 0)
    (p0A : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x) (p0B : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (p0C : ⟪x 0 - x 4, x 6 - x 4⟫ = 0) :
    ⟪x 5 - x 0, x 2 - x 3⟫ = vmAl x * (((s + t - 1) / t - 1) * vmA x) +
      (vmBe x - 1) * (1 / t * vmB x) := by
  rw [a133_D23m_w F hc hRA hd]
  have e : x 5 - x 0 = (x 5 - x 4) - (x 0 - x 4) := by abel
  rw [e, inner_sub_left (x 5 - x 4) (x 0 - x 4) (x 0 - x 4),
    inner_sub_left (x 5 - x 4) (x 0 - x 4) (x 3 - x 4),
    inner_sub_left (x 5 - x 4) (x 0 - x 4) (x 6 - x 4),
    q5A, p0A, q5B, p0B, q5C, p0C]
  ring

theorem a133_D23m_d52 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (q5A : ⟪x 5 - x 4, x 0 - x 4⟫ = (s + t - 1) / t * vmA x)
    (q5B : ⟪x 5 - x 4, x 3 - x 4⟫ = 1 / t * vmB x)
    (q5C : ⟪x 5 - x 4, x 6 - x 4⟫ = 0)
    (p2A : ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x)
    (p2B : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x)
    (p2C : ⟪x 2 - x 4, x 6 - x 4⟫ = vmGa x * vmC x) :
    ⟪x 2 - x 5, x 2 - x 3⟫ = vmAl x * (vmAl x - (s + t - 1) / t) * vmA x +
      (vmBe x - 1) * (vmBe x - 1 / t) * vmB x + vmGa x * (vmGa x * vmC x) := by
  rw [a133_D23m_w F hc hRA hd]
  have e : x 2 - x 5 = (x 2 - x 4) - (x 5 - x 4) := by abel
  rw [e, inner_sub_left (x 2 - x 4) (x 5 - x 4) (x 0 - x 4),
    inner_sub_left (x 2 - x 4) (x 5 - x 4) (x 3 - x 4),
    inner_sub_left (x 2 - x 4) (x 5 - x 4) (x 6 - x 4),
    p2A, q5A, p2B, q5B, p2C, q5C]
  ring

theorem a133_D23m_f0 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb3 : 1 ≤ oblX2 x 3)
    (hbe : 1 < vmBe x) (hal0 : 0 < vmAl x) :
    LexPos3 ⟪F.N 0, x 2 - x 3⟫ ⟪F.N 0, x 0 - x 2⟫ ⟪F.N 0, x 0 - x 1⟫ := by
  simp only [LexPos3, F.inner_sub]
  have h2 := F.zero 0 2 (by decide)
  have h3 := F.neg 0 3 (by decide)
  left
  linarith

theorem a133_D23m_f1 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb3 : 1 ≤ oblX2 x 3)
    (hbe : 1 < vmBe x) (hal0 : 0 < vmAl x) :
    LexPos3 ⟪F.N 1, x 2 - x 3⟫ ⟪F.N 1, x 0 - x 2⟫ ⟪F.N 1, x 0 - x 1⟫ := by
  simp only [LexPos3, F.inner_sub]
  have e := fac_eval F 1 3
  rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e
  have n2 := F.neg 1 2 (by decide)
  have z0 := F.zero 1 0 (by decide)
  have hL0 : 0 ≤ F.f 1 (x 2) - F.f 1 (x 3) := by
    have e' : F.f 1 (x 3) = oblX2 x 3 * F.f 1 (x 2) := by linear_combination e
    rw [e']
    nlinarith [mul_nonneg (sub_nonneg.2 hb3) (neg_nonneg.2 n2.le)]
  rcases eq_or_lt_of_le hL0 with h | h
  · right
    exact ⟨h.symm, Or.inl (by linarith)⟩
  · left
    exact h

theorem a133_D23m_f2 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb3 : 1 ≤ oblX2 x 3)
    (hbe : 1 < vmBe x) (hal0 : 0 < vmAl x) :
    LexPos3 ⟪F.N 2, x 2 - x 3⟫ ⟪F.N 2, x 0 - x 2⟫ ⟪F.N 2, x 0 - x 1⟫ := by
  simp only [LexPos3, F.inner_sub]
  have h2 := F.zero 2 2 (by decide)
  have h3 := F.neg 2 3 (by decide)
  left
  linarith

theorem a133_D23m_f3 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb3 : 1 ≤ oblX2 x 3)
    (hbe : 1 < vmBe x) (hal0 : 0 < vmAl x) :
    LexPos3 (-⟪F.N 3, x 2 - x 3⟫) (-⟪F.N 3, x 0 - x 2⟫) (-⟪F.N 3, x 0 - x 1⟫) := by
  simp only [LexPos3, F.inner_sub]
  have h3 := F.zero 3 3 (by decide)
  have h2 := F.neg 3 2 (by decide)
  left
  linarith

theorem a133_D23m_f4 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb3 : 1 ≤ oblX2 x 3)
    (hbe : 1 < vmBe x) (hal0 : 0 < vmAl x) :
    LexPos3 (-⟪F.N 4, x 2 - x 3⟫) (-⟪F.N 4, x 0 - x 2⟫) (-⟪F.N 4, x 0 - x 1⟫) := by
  simp only [LexPos3, F.inner_sub]
  have e := a133_D23m_e2 F hc hRA hd 4
  rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide)] at e
  have h3 := F.neg 4 3 (by decide)
  left
  nlinarith [mul_pos (sub_pos.2 hbe) (neg_pos.2 h3)]

theorem a133_D23m_f5 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb3 : 1 ≤ oblX2 x 3)
    (hbe : 1 < vmBe x) (hal0 : 0 < vmAl x) :
    LexPos3 ⟪F.N 5, x 2 - x 3⟫ ⟪F.N 5, x 0 - x 2⟫ ⟪F.N 5, x 0 - x 1⟫ := by
  simp only [LexPos3, F.inner_sub]
  have h2 := F.zero 5 2 (by decide)
  have h3 := F.neg 5 3 (by decide)
  left
  linarith

theorem a133_D23m_f6 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb3 : 1 ≤ oblX2 x 3)
    (hbe : 1 < vmBe x) (hal0 : 0 < vmAl x) :
    LexPos3 (-⟪F.N 6, x 2 - x 3⟫) (-⟪F.N 6, x 0 - x 2⟫) (-⟪F.N 6, x 0 - x 1⟫) := by
  simp only [LexPos3, F.inner_sub]
  have z2 := F.zero 6 2 (by decide)
  have z3 := F.zero 6 3 (by decide)
  have n0 := F.neg 6 0 (by decide)
  right
  exact ⟨by linarith, Or.inl (by linarith)⟩

theorem a133_D23m_f7 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb3 : 1 ≤ oblX2 x 3)
    (hbe : 1 < vmBe x) (hal0 : 0 < vmAl x) :
    LexPos3 (-⟪F.N 7, x 2 - x 3⟫) (-⟪F.N 7, x 0 - x 2⟫) (-⟪F.N 7, x 0 - x 1⟫) := by
  simp only [LexPos3, F.inner_sub]
  have z2 := F.zero 7 2 (by decide)
  have z3 := F.zero 7 3 (by decide)
  have n0 := F.neg 7 0 (by decide)
  right
  exact ⟨by linarith, Or.inl (by linarith)⟩

theorem a133_D23m_f8 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb3 : 1 ≤ oblX2 x 3)
    (hbe : 1 < vmBe x) (hal0 : 0 < vmAl x) :
    LexPos3 (-⟪F.N 8, x 2 - x 3⟫) (-⟪F.N 8, x 0 - x 2⟫) (-⟪F.N 8, x 0 - x 1⟫) := by
  simp only [LexPos3, F.inner_sub]
  have e := a133_D23m_e2 F hc hRA hd 8
  have z3 := F.zero 8 3 (by decide)
  have z4 := F.zero 8 4 (by decide)
  have z6 := F.zero 8 6 (by decide)
  rw [z4, z6] at e
  rw [z3] at e ⊢
  have n0 := F.neg 8 0 (by decide)
  left
  nlinarith [mul_pos hal0 (neg_pos.2 n0)]

theorem a133_D23m (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hs1 : 1 < s) (ht1 : 1 < t) (hbe : 1 < vmBe x) (hal : s + t - 1 < t * vmAl x) (hb3 : 1 ≤ oblX2 x 3) : Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hR : ⟪x 0 - x 4, x 3 - x 4⟫ = 0 := hRA.2.2
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hm0 : 0 < s + t - 1 := by linarith
  have hal0 : 0 < vmAl x := by nlinarith
  have hm' : (s + t - 1) / t < vmAl x := (div_lt_iff₀ ht0).2 (by linarith [mul_comm t (vmAl x)])
  have hq : 1 < (s + t - 1) / t := (one_lt_div ht0).2 (by linarith)
  have hinv : 1 / t < 1 := (div_lt_one ht0).2 ht1
  have hinvpos : 0 < 1 / t := one_div_pos.2 ht0
  have q5A := a133_D23m_q5A F hc hR hd ht0
  have q5B := a133_D23m_q5B F hc hR hd ht0
  have q5C := a133_D23m_q5C F hc hR hd ht0
  have p0A : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
  have p0B : ⟪x 0 - x 4, x 3 - x 4⟫ = 0 := hR
  have p0C : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by
    rw [real_inner_comm]; exact (vm_orth hc hd).1
  have p2A : ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x := by
    unfold vmAl; rw [div_mul_cancel₀ _ hA.ne']
  have p2B : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x := by
    unfold vmBe; rw [div_mul_cancel₀ _ hB.ne']
  have p2C : ⟪x 2 - x 4, x 6 - x 4⟫ = vmGa x * vmC x := by
    unfold vmGa; rw [div_mul_cancel₀ _ hC.ne']
  have d50 := a133_D23m_d50 F hc hR hd q5A q5B q5C p0A p0B p0C
  have d52 := a133_D23m_d52 F hc hR hd q5A q5B q5C p2A p2B p2C
  rw [inner_sub_left (x 5) (x 0)] at d50
  rw [inner_sub_left (x 2) (x 5)] at d52
  have p1 : 0 < vmAl x * (((s + t - 1) / t - 1) * vmA x) :=
    mul_pos hal0 (mul_pos (by linarith) hA)
  have p2 : 0 < (vmBe x - 1) * (1 / t * vmB x) := mul_pos (by linarith) (mul_pos hinvpos hB)
  have h05 : ⟪x 0, x 2 - x 3⟫ < ⟪x 5, x 2 - x 3⟫ := by linarith
  have k1 : 0 < vmAl x * (vmAl x - (s + t - 1) / t) * vmA x :=
    mul_pos (mul_pos hal0 (by linarith)) hA
  have k2 : 0 < (vmBe x - 1) * (vmBe x - 1 / t) * vmB x :=
    mul_pos (mul_pos (by linarith) (by linarith)) hB
  have k3 : 0 ≤ vmGa x * (vmGa x * vmC x) := by
    rw [← mul_assoc]; exact mul_nonneg (mul_self_nonneg _) hC.le
  have h52 : ⟪x 5, x 2 - x 3⟫ < ⟪x 2, x 2 - x 3⟫ := by linarith
  have f0 := a133_D23m_f0 F hc hR hd hb3 hbe hal0
  have f1 := a133_D23m_f1 F hc hR hd hb3 hbe hal0
  have f2 := a133_D23m_f2 F hc hR hd hb3 hbe hal0
  have f3 := a133_D23m_f3 F hc hR hd hb3 hbe hal0
  have f4 := a133_D23m_f4 F hc hR hd hb3 hbe hal0
  have f5 := a133_D23m_f5 F hc hR hd hb3 hbe hal0
  have f6 := a133_D23m_f6 F hc hR hd hb3 hbe hal0
  have f7 := a133_D23m_f7 F hc hR hd hb3 hbe hal0
  have f8 := a133_D23m_f8 F hc hR hd hb3 hbe hal0
  exact lexAny_of_view F a133_D23mL (![0, 0, 0] : Fin 3 → ℝ³) a133_D23mRim
    ({0, 1, 2, 5} : Finset (Fin 9)) ({3, 4, 6, 7, 8} : Finset (Fin 9)) [] trivial
    [[(0, 5, 0, SignType.neg)], [(5, 2, 0, SignType.neg)]] ⟨h05, h52⟩
    [(0, true), (1, true), (2, true), (5, true), (3, false), (4, false), (6, false), (7, false), (8, false)]
    ⟨f0, f1, f2, f5, f3, f4, f6, f7, f8⟩ [] trivial (by decide)

-- from h_a133_D36p_1.lean
/-! A133 J3 letter D36^+ = lex(x3 - x6, +e_A, +e_B): view for the `a133_D36p` theorem. -/

def a133_D36pL : Fin 3 → Lev := ![Lev.pair 3 6, Lev.pair 0 4, Lev.pair 3 4]
def a133_D36pRim : ZMod 4 → Fin 7 := ![0, 2, 3, 4]

theorem a133_D36p_f0 (F : S0xFac 9 s0x_S24 x) (hc3 : 1 < oblX6 x 3) :
    ⟪F.N 0, x 3 - x 6⟫ < 0 := by
  have e3 := fac_eval F 0 3
  rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e3
  have f6 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  rw [F.inner_sub 0 3 6, e3]
  nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 hc3) f6]

theorem a133_D36p_f2 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hn2 : a131nC2 x s < (1 - s) * vmGa x) :
    0 < ⟪F.N 2, x 3 - x 6⟫ := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  have hga := vm_gamma_pos F hc h3 hd
  have e := vm_expand F hc h3 hd 2 2
  change F.f 2 (x 2) - F.f 2 (x 4) = vmAl x * (F.f 2 (x 0) - F.f 2 (x 4))
    + vmBe x * (F.f 2 (x 3) - F.f 2 (x 4)) + vmGa x * (F.f 2 (x 6) - F.f 2 (x 4)) at e
  rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide)] at e
  have hd2 : ⟪F.N 2, x 3 - x 0⟫ = s * ⟪F.N 2, x 4 - x 0⟫ + t * ⟪F.N 2, x 5 - x 0⟫ := by
    rw [hd, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [F.inner_sub 2 3 0, F.inner_sub 2 4 0, F.inner_sub 2 5 0, F.zero 2 0 (by decide),
    F.zero 2 5 (by decide)] at hd2
  have E2 : F.f 2 (x 3) = s * F.f 2 (x 4) := by linarith
  have f4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have key : vmGa x * (F.f 2 (x 3) - F.f 2 (x 6)) = -F.f 2 (x 4) * ((1 - s) * vmGa x - a131nC2 x s) := by
    unfold a131nC2
    linear_combination (vmGa x + vmBe x) * E2 + e
  have hpos : 0 < vmGa x * (F.f 2 (x 3) - F.f 2 (x 6)) := by
    rw [key]
    apply mul_pos (by linarith) (by linarith)
  rw [F.inner_sub 2 3 6]
  exact pos_of_mul_pos_right hpos hga.le

theorem a133_D36p_f7 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hbg : 1 < vmBe x + vmGa x) :
    ⟪F.N 7, x 0 - x 4⟫ < 0 := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  have hal := vm_alpha_pos F hc h3 hd
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have e := vm_expand F hc h3 hd 7 2
  change F.f 7 (x 2) - F.f 7 (x 4) = vmAl x * (F.f 7 (x 0) - F.f 7 (x 4))
    + vmBe x * (F.f 7 (x 3) - F.f 7 (x 4)) + vmGa x * (F.f 7 (x 6) - F.f 7 (x 4)) at e
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at e
  rw [F.inner_sub 7 0 4]
  have hk : vmAl x * (F.f 7 (x 0) - F.f 7 (x 4)) = F.f 7 (x 4) * (vmBe x + vmGa x - 1) := by
    linear_combination -e
  have hneg : F.f 7 (x 4) * (vmBe x + vmGa x - 1) < 0 :=
    mul_neg_of_neg_of_pos f4 (by linarith)
  have hmul : vmAl x * (F.f 7 (x 0) - F.f 7 (x 4)) < 0 := by rw [hk]; exact hneg
  exact neg_of_mul_neg_right hmul hal.le

theorem a133_D36p_lex (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hy : vmC x * vmGa x < vmBe x * vmB x) :
    LexLt3 (lexZ F a133_D36pL (![0, 0, 0] : Fin 3 → ℝ³) 4) (lexZ F a133_D36pL (![0, 0, 0] : Fin 3 → ℝ³) 0) ∧
    LexLt3 (lexZ F a133_D36pL (![0, 0, 0] : Fin 3 → ℝ³) 0) (lexZ F a133_D36pL (![0, 0, 0] : Fin 3 → ℝ³) 2) ∧
    LexLt3 (lexZ F a133_D36pL (![0, 0, 0] : Fin 3 → ℝ³) 0) (lexZ F a133_D36pL (![0, 0, 0] : Fin 3 → ℝ³) 3) := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hd
  have hBA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0 := h3
  have hCA' : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hb2 : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x := by
    unfold vmBe; rw [div_mul_cancel₀ _ hB.ne']
  have hc2 : ⟪x 2 - x 4, x 6 - x 4⟫ = vmGa x * vmC x := by
    unfold vmGa; rw [div_mul_cancel₀ _ hC.ne']
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  have g0 : ⟪x 0 - x 4, x 3 - x 6⟫ = 0 := by
    rw [show x 3 - x 6 = (x 3 - x 4) - (x 6 - x 4) by abel, inner_sub_right]
    linarith [hBA, hCA']
  have g2 : ⟪x 2 - x 4, x 3 - x 6⟫ = vmBe x * vmB x - vmGa x * vmC x := by
    rw [show x 3 - x 6 = (x 3 - x 4) - (x 6 - x 4) by abel, inner_sub_right]
    linarith [hb2, hc2]
  have g3 : ⟪x 3 - x 4, x 3 - x 6⟫ = vmB x := by
    have e : ⟪x 3 - x 4, x 3 - x 6⟫ = ⟪x 3 - x 4, x 3 - x 4⟫ - ⟪x 3 - x 4, x 6 - x 4⟫ := by
      rw [show x 3 - x 6 = (x 3 - x 4) - (x 6 - x 4) by abel, inner_sub_right]
    have hBB : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
    linarith [e, hBC, hBB]
  have l40 : LexLt3 (lexZ F a133_D36pL (![0, 0, 0] : Fin 3 → ℝ³) 4)
      (lexZ F a133_D36pL (![0, 0, 0] : Fin 3 → ℝ³) 0) := by
    show LexLt3 (⟪x 4, x 3 - x 6⟫, ⟪x 4, x 0 - x 4⟫, ⟪x 4, x 3 - x 4⟫)
      (⟪x 0, x 3 - x 6⟫, ⟪x 0, x 0 - x 4⟫, ⟪x 0, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    right
    refine ⟨?_, Or.inl ?_⟩
    · rw [← inner_sub_left]; exact g0
    · rw [← inner_sub_left]; exact hA
  have l02 : LexLt3 (lexZ F a133_D36pL (![0, 0, 0] : Fin 3 → ℝ³) 0)
      (lexZ F a133_D36pL (![0, 0, 0] : Fin 3 → ℝ³) 2) := by
    show LexLt3 (⟪x 0, x 3 - x 6⟫, ⟪x 0, x 0 - x 4⟫, ⟪x 0, x 3 - x 4⟫)
      (⟪x 2, x 3 - x 6⟫, ⟪x 2, x 0 - x 4⟫, ⟪x 2, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    have e : ⟪x 2, x 3 - x 6⟫ - ⟪x 0, x 3 - x 6⟫ = ⟪x 2 - x 4, x 3 - x 6⟫ - ⟪x 0 - x 4, x 3 - x 6⟫ := by
      rw [← inner_sub_left, ← inner_sub_left]; congr 1; abel
    rw [e, g2, g0]
    linarith
  have l03 : LexLt3 (lexZ F a133_D36pL (![0, 0, 0] : Fin 3 → ℝ³) 0)
      (lexZ F a133_D36pL (![0, 0, 0] : Fin 3 → ℝ³) 3) := by
    show LexLt3 (⟪x 0, x 3 - x 6⟫, ⟪x 0, x 0 - x 4⟫, ⟪x 0, x 3 - x 4⟫)
      (⟪x 3, x 3 - x 6⟫, ⟪x 3, x 0 - x 4⟫, ⟪x 3, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    have e : ⟪x 3, x 3 - x 6⟫ - ⟪x 0, x 3 - x 6⟫ = ⟪x 3 - x 4, x 3 - x 6⟫ - ⟪x 0 - x 4, x 3 - x 6⟫ := by
      rw [← inner_sub_left, ← inner_sub_left]; congr 1; abel
    rw [e, g3, g0]
    linarith
  exact ⟨l40, l02, l03⟩

theorem a133_D36p (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hbg : 1 < vmBe x + vmGa x) (hn2 : a131nC2 x s < (1 - s) * vmGa x) (hc3 : 1 < oblX6 x 3)
    (hy : vmC x * vmGa x < vmBe x * vmB x) : Gen.LexAny F := by
  obtain ⟨l40, l02, l03⟩ := a133_D36p_lex F hRA hd hy
  exact lexAny_of_view F a133_D36pL (![0, 0, 0] : Fin 3 → ℝ³) a133_D36pRim
    ({2, 3, 6} : Finset (Fin 9)) ({0, 1, 4, 5, 7, 8} : Finset (Fin 9))
    [(0, 0, .neg), (2, 0, .pos), (7, 1, .neg)]
    ⟨a133_D36p_f0 F hc3, a133_D36p_f2 F hRA hd hn2, a133_D36p_f7 F hRA hd hbg⟩
    [] trivial [] trivial
    [[(4, 0)], [(0, 2)], [(0, 3)]] ⟨l40, l02, l03⟩ (by decide)

-- from h_a133_D36m_1.lean
/-! A133 D36m: lex view `lex(x3 - x6, -e_A, +e_B)` on the 4-rim `0 - 4 - 6 - 2 - 0`. -/

def a133_D36m_L : Fin 3 → Lev := ![Lev.pair 3 6, Lev.pair 4 0, Lev.pair 3 4]
def a133_D36m_Rim : ZMod 4 → Fin 7 := ![0, 4, 6, 2]

theorem a133_D36m_lt (F : S0xFac 9 s0x_S24 x) (L : Fin 3 → Lev) (fr : Fin 3 → ℝ³) (v w : Fin 7) :
    LexLt3 (lexZ F L fr v) (lexZ F L fr w) ↔
      LexPos3 (⟪x w - x 4, lvec F L fr 0⟫ - ⟪x v - x 4, lvec F L fr 0⟫)
        (⟪x w - x 4, lvec F L fr 1⟫ - ⟪x v - x 4, lvec F L fr 1⟫)
        (⟪x w - x 4, lvec F L fr 2⟫ - ⟪x v - x 4, lvec F L fr 2⟫) := by
  have h : ∀ y : ℝ³, ⟪x w, y⟫ - ⟪x v, y⟫ = ⟪x w - x 4, y⟫ - ⟪x v - x 4, y⟫ := by
    intro y; rw [inner_sub_left, inner_sub_left]; ring
  unfold LexLt3 lexZ lvec
  dsimp only
  rw [h, h, h]

theorem a133_D36m_R (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (k : Fin 9) :
    F.f k (x 3) - F.f k (x 4) =
      (1 - s - t) * (F.f k (x 0) - F.f k (x 4)) + t * (F.f k (x 5) - F.f k (x 4)) := by
  have h := congrArg (fun w => ⟪F.N k, w⟫) hd
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h
  linear_combination h

theorem a133_D36m_g0 (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 0, x 3 - x 6⟫ = (oblX6 x 3 - 1) * F.f 0 (x 6) := by
  have e := fac_eval F 0 3
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e
  rw [F.inner_sub, e]
  ring

theorem a133_D36m_tab (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 0 - x 4, x 3 - x 6⟫ = 0 ∧ ⟪x 2 - x 4, x 3 - x 6⟫ = vmBe x * vmB x - vmGa x * vmC x ∧
    ⟪x 6 - x 4, x 3 - x 6⟫ = -vmC x ∧ ⟪x 0 - x 4, x 4 - x 0⟫ = -vmA x ∧
    ⟪x 2 - x 4, x 4 - x 0⟫ = -(vmAl x * vmA x) ∧ ⟪x 0 - x 4, x 3 - x 4⟫ = 0 ∧
    ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x ∧ ⟪x 6 - x 4, x 4 - x 0⟫ = 0 ∧
    ⟪x 6 - x 4, x 3 - x 4⟫ = 0 := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hA0 := hA.ne'
  have hB0 := hB.ne'
  have hC0 := hC.ne'
  have hA' : vmA x = ⟪x 0 - x 4, x 0 - x 4⟫ := rfl
  have hC' : vmC x = ⟪x 6 - x 4, x 6 - x 4⟫ := rfl
  have hAl : ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x := by
    unfold vmAl; field_simp
  have hBe : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x := by
    unfold vmBe; field_simp
  have hGa : ⟪x 2 - x 4, x 6 - x 4⟫ = vmGa x * vmC x := by
    unfold vmGa; field_simp
  have hor := vm_orth hc hd
  have e1 : x 3 - x 6 = (x 3 - x 4) - (x 6 - x 4) := by abel
  have e2 : x 4 - x 0 = -(x 0 - x 4) := by abel
  have Ta0 : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by
    rw [real_inner_comm]; exact hor.1
  refine ⟨?_, ?_, ?_, ?_, ?_, hRA, hBe, hc.1, hor.2⟩
  · rw [e1, inner_sub_right]; linarith
  · rw [e1, inner_sub_right]; linarith
  · rw [e1, inner_sub_right]; linarith
  · rw [e2, inner_neg_right]; linarith
  · rw [e2, inner_neg_right]; linarith

theorem a133_D36m_l20 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hy : vmBe x * vmB x < vmC x * vmGa x ∨ (vmC x * vmGa x = vmBe x * vmB x ∧ 1 < vmAl x)) :
    LexLt3 (lexZ F a133_D36m_L (![0, 0, 0] : Fin 3 → ℝ³) 2)
      (lexZ F a133_D36m_L (![0, 0, 0] : Fin 3 → ℝ³) 0) := by
  obtain ⟨T1, T2, T3, T4, T5, T6, T7, T8, T9⟩ := a133_D36m_tab F hc hRA hd
  obtain ⟨hA, -, -⟩ := vm_ABC_pos F
  rw [a133_D36m_lt]
  show LexPos3 (⟪x 0 - x 4, x 3 - x 6⟫ - ⟪x 2 - x 4, x 3 - x 6⟫)
    (⟪x 0 - x 4, x 4 - x 0⟫ - ⟪x 2 - x 4, x 4 - x 0⟫)
    (⟪x 0 - x 4, x 3 - x 4⟫ - ⟪x 2 - x 4, x 3 - x 4⟫)
  simp only [T1, T2, T4, T5, T6, T7]
  unfold LexPos3
  rcases hy with h | ⟨h, h1⟩
  · exact Or.inl (by linarith)
  · refine Or.inr ⟨by linarith, Or.inl ?_⟩
    nlinarith [mul_pos hA (sub_pos.2 h1)]

theorem a133_D36m_l60 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hC : 0 < vmC x) :
    LexLt3 (lexZ F a133_D36m_L (![0, 0, 0] : Fin 3 → ℝ³) 6)
      (lexZ F a133_D36m_L (![0, 0, 0] : Fin 3 → ℝ³) 0) := by
  obtain ⟨T1, T2, T3, T4, T5, T6, T7, T8, T9⟩ := a133_D36m_tab F hc hRA hd
  rw [a133_D36m_lt]
  show LexPos3 (⟪x 0 - x 4, x 3 - x 6⟫ - ⟪x 6 - x 4, x 3 - x 6⟫)
    (⟪x 0 - x 4, x 4 - x 0⟫ - ⟪x 6 - x 4, x 4 - x 0⟫)
    (⟪x 0 - x 4, x 3 - x 4⟫ - ⟪x 6 - x 4, x 3 - x 4⟫)
  simp only [T1, T3, T4, T6, T8, T9]
  unfold LexPos3
  exact Or.inl (by linarith)

theorem a133_D36m_l04 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hA : 0 < vmA x) :
    LexLt3 (lexZ F a133_D36m_L (![0, 0, 0] : Fin 3 → ℝ³) 0)
      (lexZ F a133_D36m_L (![0, 0, 0] : Fin 3 → ℝ³) 4) := by
  obtain ⟨T1, T2, T3, T4, T5, T6, T7, T8, T9⟩ := a133_D36m_tab F hc hRA hd
  have z4 : ∀ y : ℝ³, ⟪x 4 - x 4, y⟫ = 0 := fun y => by rw [sub_self, inner_zero_left]
  rw [a133_D36m_lt]
  show LexPos3 (⟪x 4 - x 4, x 3 - x 6⟫ - ⟪x 0 - x 4, x 3 - x 6⟫)
    (⟪x 4 - x 4, x 4 - x 0⟫ - ⟪x 0 - x 4, x 4 - x 0⟫)
    (⟪x 4 - x 4, x 3 - x 4⟫ - ⟪x 0 - x 4, x 3 - x 4⟫)
  simp only [z4, T1, T4, T6]
  unfold LexPos3
  exact Or.inr ⟨by ring, Or.inl (by linarith)⟩

theorem a133_D36m_f2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hn2 : 1 - vmAl x + (s - 1) * vmBe x < (1 - s) * vmGa x) (hγ : 0 < vmGa x) :
    0 < ⟪F.N 2, x 3 - x 6⟫ := by
  have R2 := a133_D36m_R F hd 2
  rw [F.zero 2 0 (by decide), F.zero 2 5 (by decide)] at R2
  have e2 := vm_expand F hc hRA hd 2 2
  rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide)] at e2
  have eA : ⟪x 2 - x 4, x 0 - x 4⟫ / vmA x = vmAl x := rfl
  have eB : ⟪x 2 - x 4, x 3 - x 4⟫ / vmB x = vmBe x := rfl
  have eC : ⟪x 2 - x 4, x 6 - x 4⟫ / vmC x = vmGa x := rfl
  rw [eA, eB, eC] at e2
  have key : vmGa x * (F.f 2 (x 3) - F.f 2 (x 6)) =
      F.f 2 (x 4) * ((s - 1) * vmGa x + (1 - vmAl x + (s - 1) * vmBe x)) := by
    linear_combination e2 + (vmBe x + vmGa x) * R2
  have hq : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have hY : (s - 1) * vmGa x + (1 - vmAl x + (s - 1) * vmBe x) < 0 := by
    nlinarith
  have hXY : 0 < vmGa x * (F.f 2 (x 3) - F.f 2 (x 6)) := by
    rw [key]; exact mul_pos_of_neg_of_neg hq hY
  rw [F.inner_sub]
  nlinarith

theorem a133_D36m_f7 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbg : 1 < vmBe x + vmGa x) (hα : 0 < vmAl x) :
    0 < ⟪F.N 7, x 4 - x 0⟫ := by
  have e7 := vm_expand F hc hRA hd 7 2
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at e7
  have eA : ⟪x 2 - x 4, x 0 - x 4⟫ / vmA x = vmAl x := rfl
  have eB : ⟪x 2 - x 4, x 3 - x 4⟫ / vmB x = vmBe x := rfl
  have eC : ⟪x 2 - x 4, x 6 - x 4⟫ / vmC x = vmGa x := rfl
  rw [eA, eB, eC] at e7
  have hq : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have hm : vmAl x * (F.f 7 (x 4) - F.f 7 (x 0)) = (-F.f 7 (x 4)) * (vmBe x + vmGa x - 1) := by
    linear_combination e7
  have hpos : 0 < vmAl x * (F.f 7 (x 4) - F.f 7 (x 0)) := by
    rw [hm]; exact mul_pos (neg_pos.2 hq) (by linarith)
  have h7 : 0 < F.f 7 (x 4) - F.f 7 (x 0) := by nlinarith
  rw [F.inner_sub]; exact h7

theorem a133_D36m (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hbg : 1 < vmBe x + vmGa x) (hn2 : a131nC2 x s < (1 - s) * vmGa x) (hc3 : 1 ≤ oblX6 x 3)
    (hy : vmBe x * vmB x < vmC x * vmGa x ∨ (vmC x * vmGa x = vmBe x * vmB x ∧ 1 < vmAl x)) : Gen.LexAny F
 := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hRA' : ⟪x 0 - x 4, x 3 - x 4⟫ = 0 := hRA.2.2
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hγ : 0 < vmGa x := vm_gamma_pos F hc hRA' hd
  have hα : 0 < vmAl x := vm_alpha_pos F hc hRA' hd
  have l20 := a133_D36m_l20 F hc hRA' hd hy
  have l60 := a133_D36m_l60 F hc hRA' hd hC
  have l04 := a133_D36m_l04 F hc hRA' hd hA
  have f2 := a133_D36m_f2 F hc hRA' hd hn2 hγ
  have f7 := a133_D36m_f7 F hc hRA' hd hbg hα
  rcases eq_or_lt_of_le hc3 with h1 | h1
  · have hz0 : ⟪F.N 0, x 3 - x 6⟫ = 0 := by
      rw [a133_D36m_g0, ← h1]; ring
    exact lexAny_of_view F a133_D36m_L (![0, 0, 0] : Fin 3 → ℝ³) a133_D36m_Rim
      ({2, 3, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 4, 5} : Finset (Fin 9))
      [(0, 0, SignType.zero), (2, 0, SignType.pos), (7, 1, SignType.pos)] ⟨hz0, f2, f7⟩
      [] trivial [] trivial [[(2, 0)], [(6, 0)], [(0, 4)]] ⟨l20, l60, l04⟩ (by decide)
  · have hn0 : ⟪F.N 0, x 3 - x 6⟫ < 0 := by
      rw [a133_D36m_g0]
      exact mul_neg_of_pos_of_neg (sub_pos.2 h1) (F.neg 0 6 (by decide))
    exact lexAny_of_view F a133_D36m_L (![0, 0, 0] : Fin 3 → ℝ³) a133_D36m_Rim
      ({2, 3, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 4, 5} : Finset (Fin 9))
      [(0, 0, SignType.neg), (2, 0, SignType.pos), (7, 1, SignType.pos)] ⟨hn0, f2, f7⟩
      [] trivial [] trivial [[(2, 0)], [(6, 0)], [(0, 4)]] ⟨l20, l60, l04⟩ (by decide)

-- from h_a133_D06m_1.lean
/-! ### A133 D06m: lex view `lex(x0 - x6, x2 - x0, free)`, cycle `0 1 2 3 4` -/

def a133d6L : Fin 3 → Lev := ![Lev.pair 0 6, Lev.pair 2 0, Lev.free]
def a133d6Fr : Fin 3 → ℝ³ := ![0, 0, 0]
def a133d6Rim : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]

theorem a133_D06m_beta (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < vmBe x := by
  have e : F.f 4 (x 2) - F.f 4 (x 4) = vmAl x * (F.f 4 (x 0) - F.f 4 (x 4)) +
      vmBe x * (F.f 4 (x 3) - F.f 4 (x 4)) + vmGa x * (F.f 4 (x 6) - F.f 4 (x 4)) :=
    vm_expand F hc hRA hd 4 2
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e
  have f2 : F.f 4 (x 2) < 0 := F.neg 4 2 (by decide)
  have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  by_contra hn
  nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (neg_nonneg.2 f3.le)]

theorem a133_D06m_l0 (F : S0xFac 9 s0x_S24 x) : (a133d6L 0).vec F (a133d6Fr 0) = x 0 - x 6 := rfl
theorem a133_D06m_l1 (F : S0xFac 9 s0x_S24 x) : (a133d6L 1).vec F (a133d6Fr 1) = x 2 - x 0 := rfl
theorem a133_D06m_l2 (F : S0xFac 9 s0x_S24 x) : (a133d6L 2).vec F (a133d6Fr 2) = 0 := rfl

theorem a133_D06m_key (F : S0xFac 9 s0x_S24 x) (v w : Fin 7) :
    LexLt3 (lexZ F a133d6L a133d6Fr v) (lexZ F a133d6L a133d6Fr w) ↔
      LexPos3 (⟪x w - x 4, x 0 - x 6⟫ - ⟪x v - x 4, x 0 - x 6⟫)
        (⟪x w - x 4, x 2 - x 0⟫ - ⟪x v - x 4, x 2 - x 0⟫)
        (⟪x w - x 4, (0 : ℝ³)⟫ - ⟪x v - x 4, (0 : ℝ³)⟫) := by
  have h : ∀ y : ℝ³, ⟪x w, y⟫ - ⟪x v, y⟫ = ⟪x w - x 4, y⟫ - ⟪x v - x 4, y⟫ := by
    intro y; rw [inner_sub_left, inner_sub_left]; ring
  unfold LexLt3 lexZ
  dsimp only
  rw [a133_D06m_l0 F, a133_D06m_l1 F, a133_D06m_l2 F, h, h, h]

theorem a133_D06m_f6 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hm : 0 < s + t - 1) (hga : 0 < vmGa x) (hn6 : a131nC6 x s t < (t - 1) * vmGa x) :
    0 < ⟪F.N 6, x 0 - x 6⟫ := by
  have e5 := w_e5 F hd 6
  have e2 := w_e2 F hc hRA hd 6
  rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at e5
  rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e2
  have hP : 0 < -F.f 6 (x 4) := neg_pos.2 (F.neg 6 4 (by decide))
  have h5 : (s + t - 1) * (F.f 6 (x 0) - F.f 6 (x 4)) = (t - 1) * (-F.f 6 (x 4)) := by
    linear_combination (-1 : ℝ) * e5
  have h2 : vmGa x * (F.f 6 (x 6) - F.f 6 (x 4)) =
      (1 - vmBe x) * (-F.f 6 (x 4)) - vmAl x * (F.f 6 (x 0) - F.f 6 (x 4)) := by
    linear_combination (-1 : ℝ) * e2
  have key : (s + t - 1) * vmGa x * ((F.f 6 (x 0) - F.f 6 (x 4)) - (F.f 6 (x 6) - F.f 6 (x 4))) =
      (-F.f 6 (x 4)) * ((t - 1) * vmGa x - a131nC6 x s t) := by
    unfold a131nC6
    linear_combination (vmGa x + vmAl x) * h5 - (s + t - 1) * h2
  have hpos : 0 < (s + t - 1) * vmGa x * ((F.f 6 (x 0) - F.f 6 (x 4)) - (F.f 6 (x 6) - F.f 6 (x 4))) := by
    rw [key]; exact mul_pos hP (by linarith)
  have hpos2 := pos_of_mul_pos_right hpos (mul_nonneg hm.le hga.le)
  rw [F.inner_sub]
  linarith

theorem a133_D06m_rim (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hA : 0 < vmA x) (hB : 0 < vmB x) (hC : 0 < vmC x) (hbe : 0 < vmBe x)
    (hx : vmC x * vmGa x < vmAl x * vmA x)
    (h1 : 1 < a131Al1 x - vmC x / vmA x * a131Ga1 x ∨
      vmAl x - vmC x / vmA x * vmGa x < a131Al1 x - vmC x / vmA x * a131Ga1 x) :
    LexRimFacts F a133d6L a133d6Fr [[(4, 3)], [(3, 2)], [(4, 0)], [(0, 1), (2, 1)]] := by
  obtain ⟨hc1, hc2⟩ := hc
  have o06 : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, real_inner_comm, inner_neg_right, hc1, neg_zero]
  have h1' : ⟪x 4 - x 0, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hc1
  have h2' : ⟪x 5 - x 0, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hc2
  have o36 : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by
    have e : x 3 - x 4 = s • (x 4 - x 0) + t • (x 5 - x 0) + (x 0 - x 4) := by
      rw [← hd]; abel
    rw [e, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, h1', h2', o06]
    ring
  have o03 : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hRA
  have hBe : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x := by
    unfold vmBe; rw [div_mul_cancel₀ _ hB.ne']
  have hAl : ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x := by
    unfold vmAl; rw [div_mul_cancel₀ _ hA.ne']
  have hGa : ⟪x 2 - x 4, x 6 - x 4⟫ = vmGa x * vmC x := by
    unfold vmGa; rw [div_mul_cancel₀ _ hC.ne']
  have q1 : ⟪x 1 - x 4, x 0 - x 4⟫ = a131Al1 x * vmA x := by
    unfold a131Al1; rw [div_mul_cancel₀ _ hA.ne']
  have q2 : ⟪x 1 - x 4, x 6 - x 4⟫ = a131Ga1 x * vmC x := by
    unfold a131Ga1; rw [div_mul_cancel₀ _ hC.ne']
  have hA0 : vmA x ≠ 0 := hA.ne'
  have hC0 : vmC x ≠ 0 := hC.ne'
  have k1 : vmC x / vmA x * a131Ga1 x * vmA x = a131Ga1 x * vmC x := by field_simp
  have k2 : vmC x / vmA x * vmGa x * vmA x = vmGa x * vmC x := by field_simp
  have f1_0 : ⟪x 1 - x 4, x 0 - x 6⟫ = a131Al1 x * vmA x - a131Ga1 x * vmC x := by
    rw [show x 0 - x 6 = (x 0 - x 4) - (x 6 - x 4) by abel, inner_sub_right, q1, q2]
  have f2_0 : ⟪x 2 - x 4, x 0 - x 6⟫ = vmAl x * vmA x - vmGa x * vmC x := by
    rw [show x 0 - x 6 = (x 0 - x 4) - (x 6 - x 4) by abel, inner_sub_right, hAl, hGa]
  have f0_0 : ⟪x 0 - x 4, x 0 - x 6⟫ = vmA x := by
    rw [show x 0 - x 6 = (x 0 - x 4) - (x 6 - x 4) by abel, inner_sub_right, o06]
    have : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
    linarith
  have f3_0 : ⟪x 3 - x 4, x 0 - x 6⟫ = 0 := by
    rw [show x 0 - x 6 = (x 0 - x 4) - (x 6 - x 4) by abel, inner_sub_right]
    linarith [o03, o36]
  have f3_1 : ⟪x 3 - x 4, x 2 - x 0⟫ = vmBe x * vmB x := by
    rw [show x 2 - x 0 = (x 2 - x 4) - (x 0 - x 4) by abel, inner_sub_right,
      real_inner_comm (x 2 - x 4) (x 3 - x 4), hBe, o03, sub_zero]
  have e44 : ∀ y : ℝ³, ⟪x 4 - x 4, y⟫ = 0 := fun y => by simp
  have a43 : LexLt3 (lexZ F a133d6L a133d6Fr 4) (lexZ F a133d6L a133d6Fr 3) := by
    rw [a133_D06m_key]
    unfold LexPos3
    right
    exact ⟨by linarith [e44 (x 0 - x 6), f3_0],
      Or.inl (by linarith [e44 (x 2 - x 0), f3_1, mul_pos hbe hB])⟩
  have a32 : LexLt3 (lexZ F a133d6L a133d6Fr 3) (lexZ F a133d6L a133d6Fr 2) := by
    rw [a133_D06m_key]
    unfold LexPos3
    left
    linarith [f2_0, f3_0, hx, mul_comm (vmC x) (vmGa x)]
  have a40 : LexLt3 (lexZ F a133d6L a133d6Fr 4) (lexZ F a133d6L a133d6Fr 0) := by
    rw [a133_D06m_key]
    unfold LexPos3
    left
    linarith [f0_0, e44 (x 0 - x 6)]
  have a01 : LexLt3 (lexZ F a133d6L a133d6Fr 0) (lexZ F a133d6L a133d6Fr 1) ∨
      LexLt3 (lexZ F a133d6L a133d6Fr 2) (lexZ F a133d6L a133d6Fr 1) := by
    rcases h1 with h | h
    · left
      rw [a133_D06m_key]
      unfold LexPos3
      left
      have := mul_lt_mul_of_pos_right h hA
      nlinarith [f1_0, f0_0, k1]
    · right
      rw [a133_D06m_key]
      unfold LexPos3
      left
      have := mul_lt_mul_of_pos_right h hA
      nlinarith [f1_0, f2_0, k1, k2]
  exact ⟨a43, a32, a40, a01⟩

theorem a133_D06m (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hn6 : a131nC6 x s t < (t - 1) * vmGa x) (hx : vmC x * vmGa x < vmAl x * vmA x)
    (h1 : 1 < a131Al1 x - vmC x / vmA x * a131Ga1 x ∨
      vmAl x - vmC x / vmA x * vmGa x < a131Al1 x - vmC x / vmA x * a131Ga1 x) : Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hRA' : ⟪x 0 - x 4, x 3 - x 4⟫ = 0 := hRA.2.2
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hga : 0 < vmGa x := vm_gamma_pos F hc hRA' hd
  have hbe : 0 < vmBe x := a133_D06m_beta F hc hRA' hd
  have hm : 0 < s + t - 1 := by linarith
  have h6 := a133_D06m_f6 F hc hRA' hd hm hga hn6
  have hl := a133_D06m_rim F hc hRA' hd hA hB hC hbe hx h1
  exact lexAny_of_view F a133d6L a133d6Fr a133d6Rim ({0, 2, 3, 6} : Finset (Fin 9))
    ({1, 4, 5, 7, 8} : Finset (Fin 9)) [(6, 0, SignType.pos)] h6 [] trivial [] trivial
    [[(4, 3)], [(3, 2)], [(4, 0)], [(0, 1), (2, 1)]] hl (by decide)

-- from h_a133_D03m_1.lean
/-! ### a133_D03m: letter D03^- = lex(x0 - x3, +e_C, +e_A) (Carbon A133 J5). -/

structure a133_D03m_JIp (x : Fin 7 → ℝ³) (s t : ℝ) : Prop where
  ip0A : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x
  ip0B : ⟪x 0 - x 4, x 3 - x 4⟫ = 0
  ip0C : ⟪x 0 - x 4, x 6 - x 4⟫ = 0
  ip2A : ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x
  ip2B : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x
  ip2C : ⟪x 2 - x 4, x 6 - x 4⟫ = vmGa x * vmC x
  ip3A : ⟪x 3 - x 4, x 0 - x 4⟫ = 0
  ip3B : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x
  ip3C : ⟪x 3 - x 4, x 6 - x 4⟫ = 0
  ip4A : ⟪x 4 - x 4, x 0 - x 4⟫ = 0
  ip4B : ⟪x 4 - x 4, x 3 - x 4⟫ = 0
  ip4C : ⟪x 4 - x 4, x 6 - x 4⟫ = 0
  ip5A : ⟪x 5 - x 4, x 0 - x 4⟫ = (s + t - 1) / t * vmA x
  ip5B : ⟪x 5 - x 4, x 3 - x 4⟫ = 1 / t * vmB x
  ip5C : ⟪x 5 - x 4, x 6 - x 4⟫ = 0
  ip6A : ⟪x 6 - x 4, x 0 - x 4⟫ = 0
  ip6B : ⟪x 6 - x 4, x 3 - x 4⟫ = 0
  ip6C : ⟪x 6 - x 4, x 6 - x 4⟫ = vmC x

theorem a133_D03m_ip (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht0 : 0 < t) : a133_D03m_JIp x s t := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hd
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  have hBA : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hRA
  have v5 := v4063_vec1 (x := x) hd
  have p5 : ∀ y : ℝ³, ⟪x 3 - x 4, y⟫ = (1 - s - t) * ⟪x 0 - x 4, y⟫ + t * ⟪x 5 - x 4, y⟫ := by
    intro y; rw [v5, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have q5A := p5 (x 0 - x 4)
  have q5B := p5 (x 3 - x 4)
  have q5C := p5 (x 6 - x 4)
  have e0 : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
  have e3 : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
  rw [e0, hBA] at q5A
  rw [e3, hRA] at q5B
  rw [hBC, hAC] at q5C
  refine ⟨rfl, hRA, hAC, ?_, ?_, ?_, hBA, rfl, hBC, by simp, by simp, by simp, ?_, ?_, ?_, hCA, hCB, rfl⟩
  · unfold vmAl; field_simp
  · unfold vmBe; field_simp
  · unfold vmGa; field_simp
  · field_simp; linarith
  · field_simp; linarith
  · have : t * ⟪x 5 - x 4, x 6 - x 4⟫ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h ht0.ne'
    · exact h

local macro "d03ips " I:term : tactic => `(tactic| simp only [a133_D03m_JIp.ip0A $I, a133_D03m_JIp.ip0B $I,
  a133_D03m_JIp.ip0C $I, a133_D03m_JIp.ip2A $I, a133_D03m_JIp.ip2B $I, a133_D03m_JIp.ip2C $I,
  a133_D03m_JIp.ip3A $I, a133_D03m_JIp.ip3B $I, a133_D03m_JIp.ip3C $I, a133_D03m_JIp.ip4A $I,
  a133_D03m_JIp.ip4B $I, a133_D03m_JIp.ip4C $I, a133_D03m_JIp.ip5A $I, a133_D03m_JIp.ip5B $I,
  a133_D03m_JIp.ip5C $I, a133_D03m_JIp.ip6A $I, a133_D03m_JIp.ip6B $I, a133_D03m_JIp.ip6C $I])

theorem a133_D03m_f5v (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    F.f 5 (x v) = oblX0 x v * F.f 5 (x 0) := by
  have e := fac_eval F 5 v
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
  simp only [sub_self, mul_zero, add_zero, zero_add, sub_zero] at e
  exact e

theorem a133_D03m_lexLt (F : S0xFac 9 s0x_S24 x) (L : Fin 3 → Lev) (fr : Fin 3 → ℝ³) (v w : Fin 7) :
    LexLt3 (lexZ F L fr v) (lexZ F L fr w) ↔
      LexPos3 (⟪x w - x 4, lvec F L fr 0⟫ - ⟪x v - x 4, lvec F L fr 0⟫)
        (⟪x w - x 4, lvec F L fr 1⟫ - ⟪x v - x 4, lvec F L fr 1⟫)
        (⟪x w - x 4, lvec F L fr 2⟫ - ⟪x v - x 4, lvec F L fr 2⟫) := by
  have h : ∀ y : ℝ³, ⟪x w, y⟫ - ⟪x v, y⟫ = ⟪x w - x 4, y⟫ - ⟪x v - x 4, y⟫ := by
    intro y; rw [inner_sub_left, inner_sub_left]; ring
  unfold LexLt3 lexZ lvec
  dsimp only
  rw [h, h, h]

/-- The letter frame: `D03^- = lex(x0 - x3, +e_C, +e_A)`, rim `0 - 4 - 6 - 2 - 5 - 0`. -/
def a133_D03m_L : Fin 3 → Lev := ![Lev.pair 0 3, Lev.pair 6 4, Lev.pair 0 4]
def a133_D03m_fr : Fin 3 → ℝ³ := ![0, 0, 0]
def a133_D03m_Rim : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]

theorem a133_D03m_e03 (y : ℝ³) : ⟪y, x 0 - x 3⟫ = ⟪y, x 0 - x 4⟫ - ⟪y, x 3 - x 4⟫ := by
  rw [← inner_sub_right]; congr 1; abel

theorem a133_D03m_lt (F : S0xFac 9 s0x_S24 x) (v w : Fin 7) :
    LexLt3 (lexZ F a133_D03m_L a133_D03m_fr v) (lexZ F a133_D03m_L a133_D03m_fr w) ↔
      LexPos3 (⟪x w - x 4, x 0 - x 3⟫ - ⟪x v - x 4, x 0 - x 3⟫)
        (⟪x w - x 4, x 6 - x 4⟫ - ⟪x v - x 4, x 6 - x 4⟫)
        (⟪x w - x 4, x 0 - x 4⟫ - ⟪x v - x 4, x 0 - x 4⟫) :=
  a133_D03m_lexLt F a133_D03m_L a133_D03m_fr v w

theorem a133_D03m_pos_div (X t : ℝ) (ht : 0 < t) (h : 0 < t * X) : 0 < X := by
  by_contra hn
  push_neg at hn
  nlinarith

theorem a133_D03m_l46 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (I : a133_D03m_JIp x s t) (hC : 0 < vmC x) :
    LexLt3 (lexZ F a133_D03m_L a133_D03m_fr 4) (lexZ F a133_D03m_L a133_D03m_fr 6) := by
  rw [a133_D03m_lt]
  simp only [a133_D03m_e03]
  d03ips I
  unfold LexPos3
  exact Or.inr ⟨by ring, Or.inl (by linarith)⟩

theorem a133_D03m_l62 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (I : a133_D03m_JIp x s t)
    (hz1 : vmB x * vmBe x < vmAl x * vmA x) :
    LexLt3 (lexZ F a133_D03m_L a133_D03m_fr 6) (lexZ F a133_D03m_L a133_D03m_fr 2) := by
  rw [a133_D03m_lt]
  simp only [a133_D03m_e03]
  d03ips I
  unfold LexPos3
  exact Or.inl (by linarith)

theorem a133_D03m_l25 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (I : a133_D03m_JIp x s t) (ht0 : 0 < t)
    (hz2 : (t * vmAl x - (s + t - 1)) * vmA x < vmB x * (t * vmBe x - 1)) :
    LexLt3 (lexZ F a133_D03m_L a133_D03m_fr 2) (lexZ F a133_D03m_L a133_D03m_fr 5) := by
  rw [a133_D03m_lt]
  simp only [a133_D03m_e03]
  d03ips I
  unfold LexPos3
  refine Or.inl (a133_D03m_pos_div _ t ht0 ?_)
  have ht := ht0.ne'
  have e : t * (((s + t - 1) / t * vmA x - 1 / t * vmB x) - (vmAl x * vmA x - vmBe x * vmB x))
      = vmB x * (t * vmBe x - 1) - (t * vmAl x - (s + t - 1)) * vmA x := by
    field_simp
    ring
  nlinarith [e, hz2]

theorem a133_D03m_l50 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (I : a133_D03m_JIp x s t) (ht0 : 0 < t)
    (hA : 0 < vmA x) (hB : 0 < vmB x) (hs1 : s ≤ 1) :
    LexLt3 (lexZ F a133_D03m_L a133_D03m_fr 5) (lexZ F a133_D03m_L a133_D03m_fr 0) := by
  rw [a133_D03m_lt]
  simp only [a133_D03m_e03]
  d03ips I
  unfold LexPos3
  refine Or.inl (a133_D03m_pos_div _ t ht0 ?_)
  have ht := ht0.ne'
  have e : t * ((vmA x - 0) - ((s + t - 1) / t * vmA x - 1 / t * vmB x))
      = (1 - s) * vmA x + vmB x := by
    field_simp
    ring
  nlinarith [e, mul_nonneg (sub_nonneg.2 hs1) hA.le, hB]

theorem a133_D03m (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (ha3 : 1 < oblX0 x 3) (hs1 : s ≤ 1) (hz1 : vmB x * vmBe x < vmAl x * vmA x)
    (hz2 : (t * vmAl x - (s + t - 1)) * vmA x < vmB x * (t * vmBe x - 1)) : Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hRA' := hRA.2.2
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have I := a133_D03m_ip F hc hRA' hd ht0
  have hf0 : 0 < ⟪F.N 0, x 0 - x 3⟫ := by
    rw [F.inner_sub]; linarith [F.zero 0 0 (by decide), F.neg 0 3 (by decide)]
  have hf1 : 0 < ⟪F.N 1, x 0 - x 3⟫ := by
    rw [F.inner_sub]; linarith [F.zero 1 0 (by decide), F.neg 1 3 (by decide)]
  have hf2 : 0 < ⟪F.N 2, x 0 - x 3⟫ := by
    rw [F.inner_sub]; linarith [F.zero 2 0 (by decide), F.neg 2 3 (by decide)]
  have hf4 : 0 < ⟪F.N 4, x 0 - x 3⟫ := by
    rw [F.inner_sub]; linarith [F.zero 4 0 (by decide), F.neg 4 3 (by decide)]
  have hf5 : 0 < ⟪F.N 5, x 0 - x 3⟫ := by
    rw [F.inner_sub, a133_D03m_f5v F 3]
    nlinarith [mul_pos (sub_pos.2 ha3) (neg_pos.2 (F.neg 5 0 (by decide)))]
  have hf6 : ⟪F.N 6, x 0 - x 3⟫ < 0 := by
    rw [F.inner_sub]; linarith [F.neg 6 0 (by decide), F.zero 6 3 (by decide)]
  have hf7 : ⟪F.N 7, x 0 - x 3⟫ < 0 := by
    rw [F.inner_sub]; linarith [F.neg 7 0 (by decide), F.zero 7 3 (by decide)]
  have hf8 : ⟪F.N 8, x 0 - x 3⟫ < 0 := by
    rw [F.inner_sub]; linarith [F.neg 8 0 (by decide), F.zero 8 3 (by decide)]
  have hf3a : ⟪F.N 3, x 0 - x 3⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 3 (by decide)]; ring
  have hf3b : ⟪F.N 3, x 6 - x 4⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide)]; linarith [F.neg 3 6 (by decide)]
  have hl3 : LexPos3 (-⟪F.N 3, x 0 - x 3⟫) (-⟪F.N 3, x 6 - x 4⟫) (-⟪F.N 3, x 0 - x 4⟫) := by
    rw [hf3a]
    exact Or.inr ⟨by ring, Or.inl (by linarith)⟩
  have l46 := a133_D03m_l46 F I hC
  have l62 := a133_D03m_l62 F I hz1
  have l25 := a133_D03m_l25 F I ht0 hz2
  have l50 := a133_D03m_l50 F I ht0 hA hB hs1
  exact lexAny_of_view F a133_D03m_L a133_D03m_fr a133_D03m_Rim ({0, 1, 2, 4, 5} : Finset (Fin 9))
    ({3, 6, 7, 8} : Finset (Fin 9))
    [(0, 0, SignType.pos), (1, 0, SignType.pos), (2, 0, SignType.pos), (4, 0, SignType.pos),
      (5, 0, SignType.pos), (6, 0, SignType.neg), (7, 0, SignType.neg), (8, 0, SignType.neg)]
    ⟨hf0, hf1, hf2, hf4, hf5, hf6, hf7, hf8⟩ [] trivial [(3, false)] hl3
    [[(4, 6)], [(6, 2)], [(2, 5)], [(5, 0)]] ⟨l46, l62, l25, l50⟩ (by decide)


def a133_D23p_L : Fin 3 → Lev := ![Lev.pair 2 3, Lev.pair 2 0, Lev.pair 0 1]
def a133_D23p_Rim : ZMod 4 → Fin 7 := ![0, 5, 3, 6]

theorem a133_D23p_dif (v u : Fin 7) (w : ℝ³) :
    ⟪x v, w⟫ - ⟪x u, w⟫ = ⟪x v - x 4, w⟫ - ⟪x u - x 4, w⟫ := by
  rw [inner_sub_left, inner_sub_left]; ring

theorem a133_D23p_K {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    t * ⟪x 5 - x 4, x 2 - x 3⟫ = ⟪x 3 - x 4, x 2 - x 3⟫ + (s + t - 1) * ⟪x 0 - x 4, x 2 - x 3⟫ := by
  have v : t • (x 5 - x 4) = (x 3 - x 4) + (s + t - 1) • (x 0 - x 4) := by
    linear_combination (norm := module) (-1 : ℝ) • hd
  have e := congrArg (fun y => ⟪y, x 2 - x 3⟫) v
  simp only [real_inner_smul_left, inner_add_left] at e
  linarith

theorem a133_D23p_P0 (hRA0 : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hA : 0 < vmA x) :
    ⟪x 0 - x 4, x 2 - x 3⟫ = vmAl x * vmA x := by
  have h1 : x 2 - x 3 = (x 2 - x 4) - (x 3 - x 4) := by abel
  rw [h1, inner_sub_right, real_inner_comm (x 2 - x 4), hRA0, sub_zero, vmAl, div_mul_cancel₀ _ hA.ne']

theorem a133_D23p_P3 (hB : 0 < vmB x) :
    ⟪x 3 - x 4, x 2 - x 3⟫ = vmBe x * vmB x - vmB x := by
  have h1 : x 2 - x 3 = (x 2 - x 4) - (x 3 - x 4) := by abel
  have hBB : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
  rw [h1, inner_sub_right, real_inner_comm (x 2 - x 4), hBB, vmBe, div_mul_cancel₀ _ hB.ne']

theorem a133_D23p_P6 (hC0 : ⟪x 6 - x 4, x 3 - x 4⟫ = 0) (hC : 0 < vmC x) :
    ⟪x 6 - x 4, x 2 - x 3⟫ = vmGa x * vmC x := by
  have h1 : x 2 - x 3 = (x 2 - x 4) - (x 3 - x 4) := by abel
  rw [h1, inner_sub_right, hC0, sub_zero, real_inner_comm (x 2 - x 4), vmGa, div_mul_cancel₀ _ hC.ne']

theorem a133_D23p_realA (s t Q0 Q3 Q5 : ℝ) (hs : 0 < s) (ht0 : 0 < t) (ht1 : 1 < t) (hQ0 : 0 < Q0)
    (hK : t * Q5 = Q3 + (s + t - 1) * Q0) (ha : (s + t - 1) * Q0 < (t - 1) * Q3) :
    Q0 < Q5 ∧ Q5 < Q3 := by
  constructor
  · by_contra h
    push_neg at h
    have h1 : Q3 ≤ (1 - s) * Q0 := by nlinarith [mul_le_mul_of_nonneg_left h ht0.le]
    nlinarith [mul_nonneg (sub_nonneg.2 ht1.le) (sub_nonneg.2 h1), mul_pos (mul_pos hs ht0) hQ0]
  · by_contra h
    push_neg at h
    nlinarith [mul_le_mul_of_nonneg_left h ht0.le]

theorem a133_D23p_realB (s t Q0 Q3 Q5 : ℝ) (hs : 0 < s) (ht0 : 0 < t) (ht1 : 1 < t) (hQ0 : 0 < Q0)
    (hK : t * Q5 = Q3 + (s + t - 1) * Q0) (hb : Q3 < (1 - s) * Q0) :
    Q3 < Q5 ∧ Q5 < Q0 := by
  constructor
  · by_contra h
    push_neg at h
    nlinarith [mul_le_mul_of_nonneg_left h ht0.le, mul_lt_mul_of_pos_left hb (sub_pos.2 ht1),
      mul_pos (mul_pos hs ht0) hQ0]
  · by_contra h
    push_neg at h
    nlinarith [mul_le_mul_of_nonneg_left h ht0.le]

theorem a133_D23p_realCD (s t Q0 Q3 Q5 : ℝ) (hs : 0 < s) (ht0 : 0 < t) (ht1 : 1 < t)
    (hK : t * Q5 = Q3 + (s + t - 1) * Q0) (ha : ¬ ((s + t - 1) * Q0 < (t - 1) * Q3))
    (ha' : (s + t - 1) * Q0 ≠ (t - 1) * Q3) (hb : ¬ (Q3 < (1 - s) * Q0)) (hb' : Q3 ≠ (1 - s) * Q0) :
    Q0 < Q5 ∧ Q3 < Q5 := by
  constructor
  · by_contra h
    push_neg at h
    have h1 : Q3 ≤ (1 - s) * Q0 := by nlinarith [mul_le_mul_of_nonneg_left h ht0.le]
    exact absurd (le_antisymm h1 (not_lt.1 hb)) hb'
  · by_contra h
    push_neg at h
    have h1 : (s + t - 1) * Q0 ≤ (t - 1) * Q3 := by nlinarith [mul_le_mul_of_nonneg_left h ht0.le]
    exact absurd (le_antisymm h1 (not_lt.1 ha)) ha'

theorem a133_D23p_f1 (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) : 0 < ⟪F.N 1, x 2 - x 3⟫ := by
  have T := type24OfFac F
  have hrep := T.rep 3
  have h1 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [hrep]; abel
  have e := congrArg (fun w => ⟪F.N 1, w⟫) h1
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [F.inner_sub 1 3 1, F.inner_sub 1 0 1, F.inner_sub 1 2 1, F.inner_sub 1 6 1] at e
  rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e
  rw [F.inner_sub 1 2 3]
  have f12 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
  nlinarith [mul_pos (sub_pos.2 hb3) (neg_pos.2 f12)]

theorem a133_D23p_f4 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hbe : 1 < vmBe x) :
    ⟪F.N 4, x 2 - x 3⟫ < 0 := by
  have e := w_e2 F hc hRA hdec 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e
  have f43 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  rw [F.inner_sub 4 2 3]
  nlinarith [mul_pos (sub_pos.2 hbe) (neg_pos.2 f43)]

theorem a133_D23p_view (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA0 : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hbe : 1 < vmBe x) (hb3 : 1 < oblX2 x 3)
    (rf : List (List RimAtom)) (hrf : RimFacts F a133_D23p_L (![0, 0, 0] : Fin 3 → ℝ³) rf)
    (hok : viewOK a133_D23p_L a133_D23p_Rim ({0, 1, 2, 5, 6, 7} : Finset (Fin 9)) ({3, 4, 8} : Finset (Fin 9))
      [(1, 0, SignType.pos), (4, 0, SignType.neg)] rf [] [] = true) : Gen.LexAny F :=
  lexAny_of_view F a133_D23p_L (![0, 0, 0] : Fin 3 → ℝ³) a133_D23p_Rim ({0, 1, 2, 5, 6, 7} : Finset (Fin 9))
    ({3, 4, 8} : Finset (Fin 9)) [(1, 0, SignType.pos), (4, 0, SignType.neg)]
    ⟨a133_D23p_f1 F hb3, a133_D23p_f4 F hc hRA0 hdec hbe⟩ rf hrf [] trivial [] trivial hok

theorem a133_D23p_caseA (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (ht1 : 1 < t)
    (hbe : 1 < vmBe x) (hb3 : 1 < oblX2 x 3)
    (ha : (s + t - 1) * vmAl x * vmA x < (t - 1) * (vmBe x - 1) * vmB x) : Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  obtain ⟨hA, hB, -⟩ := vm_ABC_pos F
  have hal := vm_alpha_pos F hc hRA.2.2 hd
  have hK := a133_D23p_K hd
  have hP0 := a133_D23p_P0 hRA.2.2 hA
  have hP3 := a133_D23p_P3 hB
  have hQ0 : 0 < ⟪x 0 - x 4, x 2 - x 3⟫ := by rw [hP0]; exact mul_pos hal hA
  have ha' : (s + t - 1) * ⟪x 0 - x 4, x 2 - x 3⟫ < (t - 1) * ⟪x 3 - x 4, x 2 - x 3⟫ := by
    rw [hP0, hP3]; nlinarith [ha]
  obtain ⟨r1, r2⟩ := a133_D23p_realA s t _ _ _ hs ht0 ht1 hQ0 hK ha'
  have c05 : ⟪x 0, x 2 - x 3⟫ < ⟪x 5, x 2 - x 3⟫ := by
    have := a133_D23p_dif (x := x) 5 0 (x 2 - x 3); linarith
  have c53 : ⟪x 5, x 2 - x 3⟫ < ⟪x 3, x 2 - x 3⟫ := by
    have := a133_D23p_dif (x := x) 3 5 (x 2 - x 3); linarith
  exact a133_D23p_view F hc hRA.2.2 hd hbe hb3 [[(0, 5, 0, SignType.neg)], [(5, 3, 0, SignType.neg)]]
    ⟨c05, c53⟩ (by decide)

theorem a133_D23p_caseB (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (ht1 : 1 < t)
    (hbe : 1 < vmBe x) (hb3 : 1 < oblX2 x 3)
    (hb : vmB x * (vmBe x - 1) < (1 - s) * vmAl x * vmA x) : Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  obtain ⟨hA, hB, -⟩ := vm_ABC_pos F
  have hal := vm_alpha_pos F hc hRA.2.2 hd
  have hK := a133_D23p_K hd
  have hP0 := a133_D23p_P0 hRA.2.2 hA
  have hP3 := a133_D23p_P3 hB
  have hQ0 : 0 < ⟪x 0 - x 4, x 2 - x 3⟫ := by rw [hP0]; exact mul_pos hal hA
  have hb' : ⟪x 3 - x 4, x 2 - x 3⟫ < (1 - s) * ⟪x 0 - x 4, x 2 - x 3⟫ := by
    rw [hP0, hP3]; nlinarith [hb]
  obtain ⟨r1, r2⟩ := a133_D23p_realB s t _ _ _ hs ht0 ht1 hQ0 hK hb'
  have c35 : ⟪x 3, x 2 - x 3⟫ < ⟪x 5, x 2 - x 3⟫ := by
    have := a133_D23p_dif (x := x) 5 3 (x 2 - x 3); linarith
  have c50 : ⟪x 5, x 2 - x 3⟫ < ⟪x 0, x 2 - x 3⟫ := by
    have := a133_D23p_dif (x := x) 0 5 (x 2 - x 3); linarith
  exact a133_D23p_view F hc hRA.2.2 hd hbe hb3 [[(3, 5, 0, SignType.neg)], [(5, 0, 0, SignType.neg)]]
    ⟨c35, c50⟩ (by decide)

theorem a133_D23p_notAB (s t Q0 Q3 Q5 : ℝ) (hs : 0 < s) (ht0 : 0 < t) (hQ0 : 0 < Q0)
    (hK : t * Q5 = Q3 + (s + t - 1) * Q0) (ha : ¬ ((s + t - 1) * Q0 < (t - 1) * Q3))
    (hb : ¬ (Q3 < (1 - s) * Q0)) : Q0 < Q5 ∨ Q3 < Q5 := by
  have h1 : Q0 ≤ Q5 := by
    by_contra h; push Not at h
    nlinarith [mul_lt_mul_of_pos_left h ht0, not_lt.1 hb]
  have h2 : Q3 ≤ Q5 := by
    by_contra h; push Not at h
    nlinarith [mul_lt_mul_of_pos_left h ht0, not_lt.1 ha]
  rcases h1.lt_or_eq with h | h
  · exact Or.inl h
  · right
    rw [← h] at hK
    nlinarith [mul_pos hs hQ0]

theorem a133_D23p (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hs1 : s ≤ 1) (ht1 : 1 < t) (hbe : 1 < vmBe x) (hb3 : 1 < oblX2 x 3)
    (hreg : (s + t - 1) * vmAl x * vmA x < (t - 1) * (vmBe x - 1) * vmB x ∨
      vmB x * (vmBe x - 1) < (1 - s) * vmAl x * vmA x ∨
      vmC x * vmGa x < vmAl x * vmA x ∨ vmC x * vmGa x < (vmBe x - 1) * vmB x) : Gen.LexAny F := by
  by_cases ha : (s + t - 1) * vmAl x * vmA x < (t - 1) * (vmBe x - 1) * vmB x
  · exact a133_D23p_caseA F hRA hd hs ht0 ht1 hbe hb3 ha
  by_cases hb : vmB x * (vmBe x - 1) < (1 - s) * vmAl x * vmA x
  · exact a133_D23p_caseB F hRA hd hs ht0 ht1 hbe hb3 hb
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hal := vm_alpha_pos F hc hRA.2.2 hd
  have hC0 := (vm_orth hc hd).2
  have hK := a133_D23p_K hd
  have hP0 := a133_D23p_P0 hRA.2.2 hA
  have hP3 := a133_D23p_P3 hB
  have hP6 := a133_D23p_P6 hC0 hC
  have hQ0 : 0 < ⟪x 0 - x 4, x 2 - x 3⟫ := by rw [hP0]; exact mul_pos hal hA
  have ha' : ¬ ((s + t - 1) * ⟪x 0 - x 4, x 2 - x 3⟫ < (t - 1) * ⟪x 3 - x 4, x 2 - x 3⟫) := by
    rw [hP0, hP3]; intro h; exact ha (by nlinarith [h])
  have hb'' : ¬ (⟪x 3 - x 4, x 2 - x 3⟫ < (1 - s) * ⟪x 0 - x 4, x 2 - x 3⟫) := by
    rw [hP0, hP3]; intro h; exact hb (by nlinarith [h])
  have c05 : ⟪x 0, x 2 - x 3⟫ < ⟪x 5, x 2 - x 3⟫ ∨ ⟪x 3, x 2 - x 3⟫ < ⟪x 5, x 2 - x 3⟫ := by
    have d1 := a133_D23p_dif (x := x) 5 0 (x 2 - x 3)
    have d2 := a133_D23p_dif (x := x) 5 3 (x 2 - x 3)
    rcases a133_D23p_notAB s t _ _ _ hs ht0 hQ0 hK ha' hb'' with h | h
    · left; linarith
    · right; linarith
  have c6 : ⟪x 6, x 2 - x 3⟫ < ⟪x 0, x 2 - x 3⟫ ∨ ⟪x 6, x 2 - x 3⟫ < ⟪x 3, x 2 - x 3⟫ := by
    rcases hreg with h | h | h | h
    · exact absurd h ha
    · exact absurd h hb
    · left
      have := a133_D23p_dif (x := x) 0 6 (x 2 - x 3)
      rw [hP0, hP6] at this; nlinarith [h]
    · right
      have := a133_D23p_dif (x := x) 3 6 (x 2 - x 3)
      rw [hP3, hP6] at this; nlinarith [h]
  exact a133_D23p_view F hc hRA.2.2 hd hbe hb3
    [[(0, 5, 0, SignType.neg), (3, 5, 0, SignType.neg)],
     [(6, 0, 0, SignType.neg), (6, 3, 0, SignType.neg)]]
    ⟨c05, c6⟩ (by decide)

/-- Level vectors of D03^+ = lex(x0 - x3, -e_C, +e_A) (`-e_C` = `x4 - x6`). -/
def a133_D03p_L : Fin 3 → Lev := ![Lev.pair 0 3, Lev.pair 4 6, Lev.pair 0 4]

/-- The 5-cycle `2, 5, 3, 4, 6` of D03^+. -/
def a133_D03p_Rim : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]

/-- Facet 5 has no vertex of `x0 - x3` in it: `<N5, x0 - x3> = (1 - a3) f5(x0) > 0`. -/
theorem a133_D03p_f5 (F : S0xFac 9 s0x_S24 x) (ha3 : 1 < oblX0 x 3) :
    0 < ⟪F.N 5, x 0 - x 3⟫ := by
  have e := fac_eval F 5 3
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
  have h0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  rw [F.inner_sub 5 0 3, e]
  nlinarith [mul_pos (sub_pos.2 ha3) (neg_pos.2 h0)]

/-- Frame coordinates of `x2, x3, x5, x6` (`alpha_2`, `beta_2`, `m/t`, `1/t`, `gamma_2` data). -/
theorem a133_D03p_ip (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hRA : J64RA64w x)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) :
    ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x ∧ ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x ∧
    ⟪x 3 - x 4, x 0 - x 4⟫ = 0 ∧ ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x ∧
    ⟪x 5 - x 4, x 0 - x 4⟫ = (s + t - 1) / t * vmA x ∧ ⟪x 5 - x 4, x 3 - x 4⟫ = 1 / t * vmB x ∧
    ⟪x 6 - x 4, x 0 - x 4⟫ = 0 ∧ ⟪x 6 - x 4, x 3 - x 4⟫ = 0 ∧ ⟪x 6 - x 4, x 6 - x 4⟫ = vmC x := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth ⟨hRA.1, hRA.2.1⟩ hd
  have hBA : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hRA.2.2
  have hAB : ⟪x 0 - x 4, x 3 - x 4⟫ = 0 := hRA.2.2
  have v5 := v4063_vec1 (x := x) hd
  have p5 : ∀ y : ℝ³, ⟪x 3 - x 4, y⟫ = (1 - s - t) * ⟪x 0 - x 4, y⟫ + t * ⟪x 5 - x 4, y⟫ := by
    intro y; rw [v5, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h1 : ⟪x 3 - x 4, x 0 - x 4⟫ = (1 - s - t) * vmA x + t * ⟪x 5 - x 4, x 0 - x 4⟫ :=
    p5 (x 0 - x 4)
  have hX : t * ⟪x 5 - x 4, x 0 - x 4⟫ = (s + t - 1) * vmA x := by
    linear_combination hBA - h1
  have h2 : vmB x = (1 - s - t) * ⟪x 0 - x 4, x 3 - x 4⟫ + t * ⟪x 5 - x 4, x 3 - x 4⟫ :=
    p5 (x 3 - x 4)
  rw [hAB, mul_zero, zero_add] at h2
  have hY : t * ⟪x 5 - x 4, x 3 - x 4⟫ = vmB x := by linear_combination -h2
  have i2A : ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x := by
    unfold vmAl; exact (div_mul_cancel₀ _ hA.ne').symm
  have i2B : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x := by
    unfold vmBe; exact (div_mul_cancel₀ _ hB.ne').symm
  have i5A : ⟪x 5 - x 4, x 0 - x 4⟫ = (s + t - 1) / t * vmA x := by
    rw [div_mul_eq_mul_div, eq_div_iff ht0.ne']; linear_combination hX
  have i5B : ⟪x 5 - x 4, x 3 - x 4⟫ = 1 / t * vmB x := by
    rw [one_div_mul_eq_div, eq_div_iff ht0.ne']; linear_combination hY
  exact ⟨i2A, i2B, hBA, rfl, i5A, i5B, hCA, hCB, rfl⟩

/-- Lex differences along `L` in the frame at `x4`, first level `x0 - x3`. -/
theorem a133_D03p_d0 (v w : Fin 7) :
    ⟪x w, x 0 - x 3⟫ - ⟪x v, x 0 - x 3⟫ =
      (⟪x w - x 4, x 0 - x 4⟫ - ⟪x w - x 4, x 3 - x 4⟫) -
        (⟪x v - x 4, x 0 - x 4⟫ - ⟪x v - x 4, x 3 - x 4⟫) := by
  simp only [inner_sub_left, inner_sub_right]; ring

theorem a133_D03p_d1 (v w : Fin 7) :
    ⟪x w, x 4 - x 6⟫ - ⟪x v, x 4 - x 6⟫ = -⟪x w - x 4, x 6 - x 4⟫ + ⟪x v - x 4, x 6 - x 4⟫ := by
  simp only [inner_sub_left, inner_sub_right]; ring

/-- Lex comparison of depth triples, from the first-level inequality (positions in `x`). -/
theorem a133_D03p_lt (F : S0xFac 9 s0x_S24 x) (v w : Fin 7)
    (h : LexPos3 (⟪x w, x 0 - x 3⟫ - ⟪x v, x 0 - x 3⟫) (⟪x w, x 4 - x 6⟫ - ⟪x v, x 4 - x 6⟫)
      (⟪x w, x 0 - x 4⟫ - ⟪x v, x 0 - x 4⟫)) :
    LexLt3 (lexZ F a133_D03p_L (![0, 0, 0] : Fin 3 → ℝ³) v)
      (lexZ F a133_D03p_L (![0, 0, 0] : Fin 3 → ℝ³) w) := h

theorem a133_D03p_c35 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht0 : 0 < t) (ht1 : 1 ≤ t)
    (hst : 1 < s + t) (hA : 0 < vmA x) (hB : 0 < vmB x)
    (i3A : ⟪x 3 - x 4, x 0 - x 4⟫ = 0) (i3B : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x)
    (i5A : ⟪x 5 - x 4, x 0 - x 4⟫ = (s + t - 1) / t * vmA x)
    (i5B : ⟪x 5 - x 4, x 3 - x 4⟫ = 1 / t * vmB x) :
    LexLt3 (lexZ F a133_D03p_L (![0, 0, 0] : Fin 3 → ℝ³) 3)
      (lexZ F a133_D03p_L (![0, 0, 0] : Fin 3 → ℝ³) 5) := by
  refine a133_D03p_lt F 3 5 ?_
  rw [a133_D03p_d0 3 5, i5A, i5B, i3A, i3B]
  have hm : 0 < s + t - 1 := by linarith
  unfold LexPos3
  left
  have e : (s + t - 1) / t * vmA x - 1 / t * vmB x - (0 - vmB x) =
      ((s + t - 1) * vmA x + (t - 1) * vmB x) / t := by
    field_simp
    ring
  rw [e]
  refine div_pos ?_ ht0
  nlinarith [mul_pos hm hA, mul_nonneg (sub_nonneg.2 ht1) hB.le]

theorem a133_D03p_c52 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht0 : 0 < t)
    (hz2 : vmB x * (t * vmBe x - 1) < (t * vmAl x - (s + t - 1)) * vmA x)
    (i2A : ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x)
    (i2B : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x)
    (i5A : ⟪x 5 - x 4, x 0 - x 4⟫ = (s + t - 1) / t * vmA x)
    (i5B : ⟪x 5 - x 4, x 3 - x 4⟫ = 1 / t * vmB x) :
    LexLt3 (lexZ F a133_D03p_L (![0, 0, 0] : Fin 3 → ℝ³) 5)
      (lexZ F a133_D03p_L (![0, 0, 0] : Fin 3 → ℝ³) 2) := by
  refine a133_D03p_lt F 5 2 ?_
  rw [a133_D03p_d0 5 2, i2A, i2B, i5A, i5B]
  have e : (vmAl x * vmA x - vmBe x * vmB x) - ((s + t - 1) / t * vmA x - 1 / t * vmB x) =
      ((t * vmAl x - (s + t - 1)) * vmA x - vmB x * (t * vmBe x - 1)) / t := by
    field_simp
    ring
  unfold LexPos3
  left
  rw [e]
  refine div_pos ?_ ht0
  linarith [hz2]

theorem a133_D03p_c26 (F : S0xFac 9 s0x_S24 x)
    (hz1 : vmAl x * vmA x < vmB x * vmBe x)
    (i2A : ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x)
    (i2B : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x)
    (i6A : ⟪x 6 - x 4, x 0 - x 4⟫ = 0) (i6B : ⟪x 6 - x 4, x 3 - x 4⟫ = 0) :
    LexLt3 (lexZ F a133_D03p_L (![0, 0, 0] : Fin 3 → ℝ³) 2)
      (lexZ F a133_D03p_L (![0, 0, 0] : Fin 3 → ℝ³) 6) := by
  refine a133_D03p_lt F 2 6 ?_
  rw [a133_D03p_d0 2 6, i6A, i6B, i2A, i2B]
  unfold LexPos3
  left
  nlinarith [hz1, mul_comm (vmBe x) (vmB x)]

theorem a133_D03p_c64 (F : S0xFac 9 s0x_S24 x) (hC : 0 < vmC x)
    (i6A : ⟪x 6 - x 4, x 0 - x 4⟫ = 0) (i6B : ⟪x 6 - x 4, x 3 - x 4⟫ = 0)
    (i6C : ⟪x 6 - x 4, x 6 - x 4⟫ = vmC x) :
    LexLt3 (lexZ F a133_D03p_L (![0, 0, 0] : Fin 3 → ℝ³) 6)
      (lexZ F a133_D03p_L (![0, 0, 0] : Fin 3 → ℝ³) 4) := by
  refine a133_D03p_lt F 6 4 ?_
  rw [a133_D03p_d0 6 4, a133_D03p_d1 6 4, i6A, i6B]
  unfold LexPos3
  right
  refine ⟨by simp, Or.inl ?_⟩
  simp only [sub_self, inner_zero_left, neg_zero, zero_add, i6C]
  exact hC

theorem a133_D03p (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (ha3 : 1 < oblX0 x 3) (ht1 : 1 ≤ t) (hz1 : vmAl x * vmA x < vmB x * vmBe x)
    (hz2 : vmB x * (t * vmBe x - 1) < (t * vmAl x - (s + t - 1)) * vmA x) : Gen.LexAny F := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨i2A, i2B, i3A, i3B, i5A, i5B, i6A, i6B, i6C⟩ := a133_D03p_ip F hRA hd ht0
  exact lexAny_of_view F a133_D03p_L (![0, 0, 0] : Fin 3 → ℝ³) a133_D03p_Rim
    ({0, 1, 2, 3, 4, 5} : Finset (Fin 9)) ({6, 7, 8} : Finset (Fin 9)) [(5, 0, SignType.pos)]
    (a133_D03p_f5 F ha3) [] trivial [] trivial
    [[(3, 5)], [(5, 2)], [(2, 6)], [(6, 4)]]
    ⟨a133_D03p_c35 F ht0 ht1 hst hA hB i3A i3B i5A i5B,
     a133_D03p_c52 F ht0 hz2 i2A i2B i5A i5B,
     a133_D03p_c26 F hz1 i2A i2B i6A i6B,
     a133_D03p_c64 F hC i6A i6B i6C⟩ (by decide)


end Minimality.T24.OSpec
