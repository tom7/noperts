module

public import Minimality.A31Red
public import Minimality.Edge02

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.A31Red

namespace Minimality.P8P11

variable {x : Fin 7 → ℝ³} {s t : ℝ}

/-! ## 0. small vector facts -/

theorem isub (x : Fin 7 → ℝ³) (v w : Fin 7) (z : ℝ³) :
    ⟪x v - x w, z⟫ = ⟪x v - x 0, z⟫ - ⟪x w - x 0, z⟫ := by
  rw [← inner_sub_left]; congr 1; abel

theorem n2A (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 2, x 0 - x 1⟫ := by
  rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 1 (by decide)]

theorem n3A (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, x 0 - x 1⟫ := by
  rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]

theorem n2E (F : S0xFac 9 s0x_S24 x) : ⟪F.N 2, x 2 - x 0⟫ = 0 := by
  rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring

/-- `(C - B) . N = 0` from `b6 = b2`. -/
theorem cbN (hb : ⟪x 6 - x 0, x 5 - x 0⟫ = ⟪x 2 - x 0, x 5 - x 0⟫) : ⟪x 6 - x 2, x 5 - x 0⟫ = 0 := by
  rw [isub x 6 2]; linarith

/-- general decomposition in the plane orthogonal to `P`. -/
theorem decomp {N W E P : ℝ³} (hW : W ≠ 0) (hE : E ≠ 0) (hP : P ≠ 0)
    (hWE : ⟪W, E⟫ = 0) (hPN : ⟪P, N⟫ = 0) (hPW : ⟪P, W⟫ = 0) (hPE : ⟪P, E⟫ = 0) :
    N = (⟪N, W⟫ / ⟪W, W⟫) • W + (⟪N, E⟫ / ⟪E, E⟫) • E := by
  have hWW : ⟪W, W⟫ ≠ 0 := fun h => hW (inner_self_eq_zero.1 h)
  have hEE : ⟪E, E⟫ ≠ 0 := fun h => hE (inner_self_eq_zero.1 h)
  have hEW : ⟪E, W⟫ = 0 := by rw [real_inner_comm]; exact hWE
  have hWP : ⟪W, P⟫ = 0 := by rw [real_inner_comm]; exact hPW
  have hEP : ⟪E, P⟫ = 0 := by rw [real_inner_comm]; exact hPE
  have c1 : ⟪N, W⟫ / ⟪W, W⟫ * ⟪W, W⟫ = ⟪N, W⟫ := div_mul_cancel₀ _ hWW
  have c2 : ⟪N, E⟫ / ⟪E, E⟫ * ⟪E, E⟫ = ⟪N, E⟫ := div_mul_cancel₀ _ hEE
  set Z : ℝ³ := N - (⟪N, W⟫ / ⟪W, W⟫) • W - (⟪N, E⟫ / ⟪E, E⟫) • E with hZ
  have zW : ⟪W, Z⟫ = 0 := by
    rw [hZ, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hWE,
      real_inner_comm N W]
    linarith
  have zE : ⟪E, Z⟫ = 0 := by
    rw [hZ, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hEW,
      real_inner_comm N E]
    linarith
  have zP : ⟪P, Z⟫ = 0 := by
    rw [hZ, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hPN, hPW, hPE]
    ring
  have := p9_orth3 hW hE hP hWE hWP hEP zW zE
  rw [zP, zero_div, zero_smul] at this
  have h0 : N - (⟪N, W⟫ / ⟪W, W⟫) • W - (⟪N, E⟫ / ⟪E, E⟫) • E = 0 := this
  have : N = (⟪N, W⟫ / ⟪W, W⟫) • W + (⟪N, E⟫ / ⟪E, E⟫) • E := by
    rw [← sub_eq_zero, ← h0]; abel
  exact this

/-! ## 1. the W facts and the T3 identities -/

theorem w_facts (F : S0xFac 9 s0x_S24 x) (hF : B17Facts x F s t) :
    ⟪x 2 - x 0, Wn x⟫ = 0 ∧ ⟪x 6 - x 2, Wn x⟫ < 0 ∧ 0 < ⟪x 5 - x 0, Wn x⟫ ∧ ⟪F.N 2, Wn x⟫ = 0 ∧
      0 < ⟪F.N 3, Wn x⟫ := by
  obtain ⟨h02, h60, h05, -, -, -⟩ := wsign_depths F (facts_dom hF) (facts_boxL2 hF) (facts_up hF)
  have hws : 0 < ⟪F.N 3, Wn x⟫ := by
    unfold B17Facts at hF
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hws, -, -⟩ := hF
    exact hws.1
  refine ⟨?_, ?_, ?_, ?_, hws⟩
  · rw [inner_sub_left]; linarith
  · rw [inner_sub_left]; linarith
  · rw [inner_sub_left]; linarith
  · rw [inner_Wn F 2, n2_V025_zero F, mul_zero]

/-- `(C - B) . E > 0` on `b6 = b2` (A632 sec. 1, `chi < 0`). -/
theorem cbE_pos {F : S0xFac 9 s0x_S24 x} (hF : B17Facts x F s t)
    (hb : ⟪x 6 - x 0, x 5 - x 0⟫ = ⟪x 2 - x 0, x 5 - x 0⟫) : 0 < ⟪x 6 - x 2, x 2 - x 0⟫ := by
  obtain ⟨ew, cw, nw, n2w, n3w⟩ := w_facts F hF
  have hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫ := by rw [real_inner_comm]; exact facts_hb2 hF
  have hWne : Wn x ≠ 0 := fun h => by rw [h, inner_zero_right] at n3w; exact lt_irrefl _ n3w
  have hEne : x 2 - x 0 ≠ 0 := fun h => by
    have := Minimality.C2Up025.e_n3 F; rw [h, inner_zero_right] at this; exact lt_irrefl _ this
  have hPne : F.N 2 ≠ 0 := fun h => by
    have := n2A F; rw [h, inner_zero_left] at this; exact lt_irrefl _ this
  have hdec := decomp (N := x 5 - x 0) hWne hEne hPne (by rw [real_inner_comm]; exact ew)
    (f5_n2 F) n2w (n2E F)
  have e : ⟪x 6 - x 2, x 5 - x 0⟫ = (⟪x 5 - x 0, Wn x⟫ / ⟪Wn x, Wn x⟫) * ⟪x 6 - x 2, Wn x⟫ +
      (⟪x 5 - x 0, x 2 - x 0⟫ / ⟪x 2 - x 0, x 2 - x 0⟫) * ⟪x 6 - x 2, x 2 - x 0⟫ := by
    conv_lhs => rw [hdec]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [cbN hb] at e
  have hWW : 0 < ⟪Wn x, Wn x⟫ := real_inner_self_pos.2 hWne
  have hEE : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ := real_inner_self_pos.2 hEne
  have h1 : (⟪x 5 - x 0, Wn x⟫ / ⟪Wn x, Wn x⟫) * ⟪x 6 - x 2, Wn x⟫ < 0 :=
    mul_neg_of_pos_of_neg (div_pos nw hWW) cw
  have h2 : 0 < (⟪x 5 - x 0, x 2 - x 0⟫ / ⟪x 2 - x 0, x 2 - x 0⟫) * ⟪x 6 - x 2, x 2 - x 0⟫ := by linarith
  exact (pos_iff_pos_of_mul_pos h2).1 (div_pos hb2 hEE)

/-- `(C - B) . A < 0` on `b6 = b2` (`i < j`; needs `k >= 0` from `OB1`). -/
theorem cbA_neg {F : S0xFac 9 s0x_S24 x} (hF : B17Facts x F s t)
    (hb : ⟪x 6 - x 0, x 5 - x 0⟫ = ⟪x 2 - x 0, x 5 - x 0⟫) : ⟪x 6 - x 2, x 0 - x 1⟫ < 0 := by
  have hE := cbE_pos hF hb
  have hO : OB1 x := (facts_dom hF).1
  have hk : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0 := hO.2.2
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.mpr (hinj.ne (by decide)))
  have e : ⟪x 6 - x 2, x 0 - x 1⟫ = ⟪x 6 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 6 - x 2, x 2 - x 0⟫ := by
    have e1 : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
    have e2 : x 0 - x 1 = (x 2 - x 1) - (x 2 - x 0) := by abel
    rw [e2, inner_sub_right, e1, inner_sub_left]
  rw [e, real_inner_comm (x 2 - x 1) (x 6 - x 1)]
  linarith

/-- the tilt `T3 = b2 W - (N.W) E` (A632 sec. 1; `Wn` is the scaled `W`). -/
noncomputable def T3 (x : Fin 7 → ℝ³) : ℝ³ :=
  ⟪x 5 - x 0, x 2 - x 0⟫ • Wn x - ⟪x 5 - x 0, Wn x⟫ • (x 2 - x 0)

theorem t3_N : ⟪x 5 - x 0, T3 x⟫ = 0 := by
  unfold T3
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (x 2 - x 0) (x 5 - x 0)]
  ring

theorem t3_n2 {F : S0xFac 9 s0x_S24 x} (hF : B17Facts x F s t) : ⟪F.N 2, T3 x⟫ = 0 := by
  obtain ⟨-, -, -, n2w, -⟩ := w_facts F hF
  unfold T3
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, n2w, n2E F]; ring

theorem t3_n3 {F : S0xFac 9 s0x_S24 x} (hF : B17Facts x F s t) : 0 < ⟪F.N 3, T3 x⟫ := by
  obtain ⟨-, -, nw, -, n3w⟩ := w_facts F hF
  have hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫ := by rw [real_inner_comm]; exact facts_hb2 hF
  have e3 := Minimality.C2Up025.e_n3 F
  unfold T3
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith [mul_pos hb2 n3w, mul_pos nw (neg_pos.2 e3)]

theorem t3_cb {F : S0xFac 9 s0x_S24 x} (hF : B17Facts x F s t)
    (hb : ⟪x 6 - x 0, x 5 - x 0⟫ = ⟪x 2 - x 0, x 5 - x 0⟫) : ⟪x 6 - x 2, T3 x⟫ < 0 := by
  obtain ⟨-, cw, nw, -, -⟩ := w_facts F hF
  have hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫ := by rw [real_inner_comm]; exact facts_hb2 hF
  have hE := cbE_pos hF hb
  unfold T3
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith [mul_pos nw hE, mul_neg_of_pos_of_neg hb2 cw]

/-- `T2 = b2 N - b5 M`. -/
noncomputable def T2 (x : Fin 7 → ℝ³) : ℝ³ :=
  ⟪x 5 - x 0, x 2 - x 0⟫ • (x 5 - x 0) - ⟪x 5 - x 0, x 5 - x 0⟫ • (x 4 - x 0)

theorem t2_n3 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, T2 x⟫ = 0 := by
  unfold T2
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, f5_n3 F, f4_n3 F]; ring

theorem t2_n2 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 2, T2 x⟫ := by
  have hb5 := inner_F5_pos F
  have := f4_n2 F
  unfold T2
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, f5_n2 F]
  nlinarith [mul_pos hb5 (neg_pos.2 this)]

/-! ## 2. pair-closer wrappers on the rims `0-2-6-4` and `0-4-6-2-5` -/

theorem pp_0 : ppShort ((0 : ℕ) : ZMod 4) = 0 := by decide
theorem pp_1 : ppShort ((1 : ℕ) : ZMod 4) = 2 := by decide
theorem pp_2 : ppShort ((2 : ℕ) : ZMod 4) = 6 := by decide
theorem pp_3 : ppShort ((3 : ℕ) : ZMod 4) = 4 := by decide
theorem rn_0 : rimN ((0 : ℕ) : ZMod 5) = 0 := by decide
theorem rn_1 : rimN ((1 : ℕ) : ZMod 5) = 4 := by decide
theorem rn_2 : rimN ((2 : ℕ) : ZMod 5) = 6 := by decide
theorem rn_3 : rimN ((3 : ℕ) : ZMod 5) = 2 := by decide
theorem rn_4 : rimN ((4 : ℕ) : ZMod 5) = 5 := by decide

example : pairsRU 4 [(0, 1), (2, 1), (3, 2)] = true := by decide
example : pairsRU 5 [(1, 2), (2, 3), (3, 4), (0, 2)] = true := by decide
example : pairsRU 5 [(0, 1), (1, 2), (2, 3), (3, 4)] = true := by decide

/-- rim `0-2-6-4`: `0 < 2`, `6 < 2`, `4 < 6`. -/
theorem rim4_closer (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f2 : FU F b d e 2) (f3 : FU F b d e 3) (f6 : FU F b d e 6) (f7 : FU F b d e 7) (f8 : FU F b d e 8)
    (g0 : FD F b d e 0) (g1 : FD F b d e 1) (g4 : FD F b d e 4) (g5 : FD F b d e 5)
    (l02 : LL x b d e 0 2) (l62 : LL x b d e 6 2) (l46 : LL x b d e 4 6) : Gen.LexAny F := by
  refine ppShort_closer F b d e f2 f3 f6 f7 f8 g0 g1 g4 g5 [(0, 1), (2, 1), (3, 2)] ?_ (by decide)
  intro pr hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl
  · simp only [pp_0, pp_1]; exact l02
  · simp only [pp_2, pp_1]; exact l62
  · simp only [pp_3, pp_2]; exact l46

theorem rim5_gen (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f3 : FU F b d e 3) (f6 : FU F b d e 6) (f7 : FU F b d e 7) (f8 : FU F b d e 8)
    (g0 : FD F b d e 0) (g1 : FD F b d e 1) (g2 : FD F b d e 2) (g4 : FD F b d e 4) (g5 : FD F b d e 5)
    (prs : List (ℕ × ℕ)) (h : ∀ p ∈ prs, LL x b d e (rimN (p.1 : ℕ)) (rimN (p.2 : ℕ)))
    (hok : pairsRU 5 prs = true) : Gen.LexAny F := by
  refine gen_closer F rimN (by norm_num) rimN_inj _ _ rimN_cyc b d e ?_ ?_ prs h hok
  · intro t' ht'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl <;> assumption
  · intro t' ht'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- rim `0-4-6-2-5`, `0 < 6 < 2 < 5` and `4 < 6` (no order of `0` against `4` needed). -/
theorem rim5_A (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f3 : FU F b d e 3) (f6 : FU F b d e 6) (f7 : FU F b d e 7) (f8 : FU F b d e 8)
    (g0 : FD F b d e 0) (g1 : FD F b d e 1) (g2 : FD F b d e 2) (g4 : FD F b d e 4) (g5 : FD F b d e 5)
    (l06 : LL x b d e 0 6) (l46 : LL x b d e 4 6) (l62 : LL x b d e 6 2) (l25 : LL x b d e 2 5) :
    Gen.LexAny F := by
  refine rim5_gen F b d e f3 f6 f7 f8 g0 g1 g2 g4 g5 [(1, 2), (2, 3), (3, 4), (0, 2)] ?_ (by decide)
  intro pr hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl | rfl
  · simp only [rn_1, rn_2]; exact l46
  · simp only [rn_2, rn_3]; exact l62
  · simp only [rn_3, rn_4]; exact l25
  · simp only [rn_0, rn_2]; exact l06

/-- rim `0-4-6-2-5`, chain `0 < 4 < 6 < 2 < 5`. -/
theorem rim5_B (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f3 : FU F b d e 3) (f6 : FU F b d e 6) (f7 : FU F b d e 7) (f8 : FU F b d e 8)
    (g0 : FD F b d e 0) (g1 : FD F b d e 1) (g2 : FD F b d e 2) (g4 : FD F b d e 4) (g5 : FD F b d e 5)
    (l04 : LL x b d e 0 4) (l46 : LL x b d e 4 6) (l62 : LL x b d e 6 2) (l25 : LL x b d e 2 5) :
    Gen.LexAny F := by
  refine rim5_gen F b d e f3 f6 f7 f8 g0 g1 g2 g4 g5 [(0, 1), (1, 2), (2, 3), (3, 4)] ?_ (by decide)
  intro pr hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl | rfl
  · simp only [rn_0, rn_1]; exact l04
  · simp only [rn_1, rn_2]; exact l46
  · simp only [rn_2, rn_3]; exact l62
  · simp only [rn_3, rn_4]; exact l25

/-! ## 3. facet-sign helpers at `N = x5 - x0` -/

theorem fdN0 (F : S0xFac 9 s0x_S24 x) (d e : ℝ³) : FD F (x 5 - x 0) d e 0 := lp_neg (f5_n0 F)
theorem fdN1 (F : S0xFac 9 s0x_S24 x) (d e : ℝ³) : FD F (x 5 - x 0) d e 1 := lp_neg (f5_n1 F)
theorem fdN4 (F : S0xFac 9 s0x_S24 x) (d e : ℝ³) : FD F (x 5 - x 0) d e 4 := lp_neg (f5_n4 F)
theorem fdN5 (F : S0xFac 9 s0x_S24 x) (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0) (d e : ℝ³) :
    FD F (x 5 - x 0) d e 5 := lp_neg h5
theorem fuN6 (F : S0xFac 9 s0x_S24 x) (d e : ℝ³) : FU F (x 5 - x 0) d e 6 := lp_pos (f5_n6 F)
theorem fuN7 (F : S0xFac 9 s0x_S24 x) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫) (d e : ℝ³) :
    FU F (x 5 - x 0) d e 7 := lp_pos h7
theorem fuN2 (F : S0xFac 9 s0x_S24 x) (d e : ℝ³) (h : 0 < ⟪F.N 2, d⟫) : FU F (x 5 - x 0) d e 2 :=
  lp_tie (f5_n2 F) h
theorem fuN3 (F : S0xFac 9 s0x_S24 x) (d e : ℝ³) (h : 0 < ⟪F.N 3, d⟫) : FU F (x 5 - x 0) d e 3 :=
  lp_tie (f5_n3 F) h
theorem fdN2 (F : S0xFac 9 s0x_S24 x) (d e : ℝ³) (h : ⟪F.N 2, d⟫ < 0) : FD F (x 5 - x 0) d e 2 :=
  lp_tie (by rw [f5_n2 F, neg_zero]) (neg_pos.2 h)
/-- `n8` at `s = 1`: `n8.N = 0`, up if the tilt is positive. -/
theorem fuN8_s1 (F : S0xFac 9 s0x_S24 x) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t)
    (hs : s = 1) (d e : ℝ³) (h : 0 < ⟪F.N 8, d⟫) : FU F (x 5 - x 0) d e 8 :=
  lp_tie ((n8_F5_sign F hx3 ht).2.2 hs) h
/-- `n8` at `s <= 1` with tilt `M`-like positive at `s = 1`. -/
theorem fuN8_le (F : S0xFac 9 s0x_S24 x) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t)
    (hs : s ≤ 1) (d e : ℝ³) (h : s = 1 → 0 < ⟪F.N 8, d⟫) : FU F (x 5 - x 0) d e 8 := by
  rcases hs.lt_or_eq with h' | h'
  · exact lp_pos ((n8_F5_sign F hx3 ht).2.1 h')
  · exact fuN8_s1 F hx3 ht h' d e (h h')

theorem ll_tie' (x : Fin 7 → ℝ³) {v w : Fin 7} {b d e : ℝ³} (h0 : ⟪x v - x 0, b⟫ = ⟪x w - x 0, b⟫)
    (h : 0 < ⟪x w - x v, d⟫ ∨ (⟪x w - x v, d⟫ = 0 ∧ 0 < ⟪x w - x v, e⟫)) : LL x b d e v w :=
  ll_tie x (by rw [isub x w v]; linarith) h

theorem inner_neg_sw (x : Fin 7 → ℝ³) (v w : Fin 7) (z : ℝ³) : ⟪x v - x w, z⟫ = -⟪x w - x v, z⟫ := by
  rw [← inner_neg_left]; congr 1; abel

/-! ## 4. exist-lemmas for the tilt parameters -/

theorem exists_eps {m2 a2 m8 a8 : ℝ} (hm2 : m2 < 0) (ha2 : 0 < a2) (hm8 : 0 < m8) :
    ∃ ε : ℝ, 0 < ε ∧ m2 + ε * a2 < 0 ∧ 0 < m8 + ε * a8 := by
  have e1 : 0 < -m2 / (2 * a2) := div_pos (by linarith) (by linarith)
  have k1 : -m2 / (2 * a2) * a2 = -m2 / 2 := by field_simp
  rcases le_or_gt 0 a8 with h8 | h8
  · refine ⟨-m2 / (2 * a2), e1, by linarith, by nlinarith [mul_nonneg e1.le h8]⟩
  · have e2 : 0 < m8 / (-2 * a8) := div_pos hm8 (by linarith)
    have ha8 : a8 ≠ 0 := h8.ne
    have k2 : m8 / (-2 * a8) * a8 = -m8 / 2 := by field_simp
    refine ⟨min (-m2 / (2 * a2)) (m8 / (-2 * a8)), lt_min e1 e2, ?_, ?_⟩
    · nlinarith [min_le_left (-m2 / (2 * a2)) (m8 / (-2 * a8))]
    · nlinarith [min_le_right (-m2 / (2 * a2)) (m8 / (-2 * a8))]

theorem exists_lam {a c d e : ℝ} (hc : 0 < c) (he : e < 0) (h : 0 ≤ a ∨ (-a) * d < c * (-e)) :
    ∃ lam : ℝ, 0 < lam ∧ 0 < a + lam * c ∧ e + lam * d < 0 := by
  rcases le_or_gt d 0 with hd | hd
  · refine ⟨(|a| + 1) / c, div_pos (by positivity) hc, ?_, ?_⟩
    · have : (|a| + 1) / c * c = |a| + 1 := div_mul_cancel₀ _ hc.ne'
      nlinarith [neg_abs_le a]
    · nlinarith [mul_nonneg (div_pos (by positivity : 0 < |a| + 1) hc).le (neg_nonneg.2 hd)]
  · rcases le_or_gt 0 a with ha | ha
    · refine ⟨-e / (2 * d), div_pos (by linarith) (by linarith), by
        nlinarith [mul_pos (div_pos (by linarith : 0 < -e) (by linarith : 0 < 2 * d)) hc], ?_⟩
      have : -e / (2 * d) * d = -e / 2 := by field_simp
      linarith
    · have hh : (-a) * d < c * (-e) := by
        rcases h with h | h
        · linarith
        · exact h
      set p := -a / c with hp
      set q := -e / d with hq
      have pc : p * c = -a := div_mul_cancel₀ _ hc.ne'
      have qd : q * d = -e := div_mul_cancel₀ _ hd.ne'
      have pq : p < q := by
        by_contra hn
        push Not at hn
        nlinarith [mul_pos hc hd, mul_le_mul_of_nonneg_right hn (mul_pos hc hd).le]
      refine ⟨(p + q) / 2, ?_, ?_, ?_⟩
      · have : 0 < p := div_pos (by linarith) hc
        linarith
      · nlinarith [mul_pos hc (show 0 < (q - p) / 2 by linarith)]
      · nlinarith [mul_pos hd (show 0 < (q - p) / 2 by linarith)]

theorem exists_lam2 {D3 D2 C3 C2 : ℝ} (hD2 : 0 < D2) (hC2 : C2 < 0) (hC3 : C3 < 0)
    (hx : D3 * C2 > D2 * C3) : ∃ lam : ℝ, 0 < lam ∧ D3 - lam * D2 < 0 ∧ C3 - lam * C2 < 0 := by
  set v := D3 / D2 with hv
  set u := C3 / C2 with hu
  have vd : v * D2 = D3 := div_mul_cancel₀ _ hD2.ne'
  have uc : u * C2 = C3 := div_mul_cancel₀ _ hC2.ne
  have u0 : 0 < u := div_pos_of_neg_of_neg hC3 hC2
  have vu : v < u := by
    by_contra hn
    push Not at hn
    nlinarith [mul_le_mul_of_nonneg_right hn hD2.le, mul_pos hD2 (neg_pos.2 hC2)]
  have m0 : max v 0 < u := max_lt vu u0
  refine ⟨(max v 0 + u) / 2, ?_, ?_, ?_⟩
  · linarith [le_max_right v 0]
  · nlinarith [le_max_left v 0, mul_pos hD2 (show 0 < (u - max v 0) / 2 by linarith)]
  · nlinarith [mul_pos (neg_pos.2 hC2) (show 0 < (u - max v 0) / 2 by linarith)]

end Minimality.P8P11
