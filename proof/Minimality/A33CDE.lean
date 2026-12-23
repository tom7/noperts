module

public import Minimality.A33Sec3
public import Minimality.ChainTails3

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
open Minimality.ResS37 Minimality.O38Pencil Minimality.A33Sec3

namespace Minimality.A33CDE

variable {x : Fin 7 → ℝ³}

/-! ## 0. 5-cycle lex robustness -/

private theorem lexLt3_iff_toLex'' (p q : ℝ × ℝ × ℝ) :
    LexLt3 p q ↔ toLex (p.1, toLex (p.2.1, p.2.2)) < toLex (q.1, toLex (q.2.1, q.2.2)) := by
  simp only [LexLt3, LexPos3, Prod.Lex.lt_iff, ofLex_toLex]
  constructor
  · rintro (h | ⟨h1, h2 | ⟨h2', h3⟩⟩)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
    · exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
  · rintro (h | ⟨h1, h2 | ⟨h2', h3⟩⟩)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
    · exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩

private theorem ru5R {α : Type*} [LinearOrder α] {z : ZMod 5 → α} (h01 : z 0 < z 1) (h32 : z 3 < z 2)
    (h43 : z 4 < z 3) : GenRev.RobUniO z := by
  obtain ⟨a01, a02, a03, a04, a11, a12, a13, a14, a21, a22, a23, a24, a31, a32, a33, a34,
    a41, a42, a43, a44⟩ := Minimality.C2Up025.zmod5_add_tab
  intro B b c d hb hbc hcd hd
  have hB : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by revert B; decide
  have hbcd : (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 1 ∧ c = 2 ∧ d = 4) ∨ (b = 1 ∧ c = 3 ∧ d = 4) ∨
      (b = 2 ∧ c = 3 ∧ d = 4) := by omega
  rintro ⟨h1, h2, h3, h4⟩
  rcases hbcd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases hB with rfl | rfl | rfl | rfl | rfl <;>
  simp only [Nat.cast_one, Nat.cast_ofNat, a01, a02, a03, a04, a11, a12, a13, a14, a21, a22, a23,
    a24, a31, a32, a33, a34, a41, a42, a43, a44] at h1 h2 h3 h4 <;>
  order

/-- 5-cycle of lex depths with `v0 < v1`, `v3 < v2`, `v4 < v3`. -/
theorem rob5_R {v0 v1 v2 v3 v4 : ℝ × ℝ × ℝ} (h01 : LexLt3 v0 v1) (h32 : LexLt3 v3 v2)
    (h43 : LexLt3 v4 v3) : RobUniLex (fun i : ZMod 5 => ![v0, v1, v2, v3, v4] i) := by
  rw [GenRev.robUniLex_iff_O]
  have e : (fun i : ZMod 5 => toLex ((![v0, v1, v2, v3, v4] i).1,
      toLex ((![v0, v1, v2, v3, v4] i).2.1, (![v0, v1, v2, v3, v4] i).2.2))) =
      fun i : ZMod 5 => ![toLex (v0.1, toLex (v0.2.1, v0.2.2)), toLex (v1.1, toLex (v1.2.1, v1.2.2)),
        toLex (v2.1, toLex (v2.2.1, v2.2.2)), toLex (v3.1, toLex (v3.2.1, v3.2.2)),
        toLex (v4.1, toLex (v4.2.1, v4.2.2))] i := by
    funext i
    rcases cases5' i with rfl | rfl | rfl | rfl | rfl <;> simp
  rw [e]
  have a := (lexLt3_iff_toLex'' _ _).1 h01
  have b := (lexLt3_iff_toLex'' _ _).1 h32
  have c := (lexLt3_iff_toLex'' _ _).1 h43
  exact ru5R (by simpa using a) (by simpa using b) (by simpa using c)

/-! ## 1. pure algebra -/

theorem keyC_alg {p q r w g Y gAC : ℝ} (hp : 0 < p) (hY : 0 < Y) (hAC : gAC ≤ 0) (hq : q ≤ 1)
    (hwp : w * p = q + r - 1) (hm : g - gAC ≤ w * (Y - gAC)) (hcs : gAC * gAC ≤ g * Y) :
    p * (-gAC) ≤ r * Y := by
  have h1 : p * (g - gAC) ≤ (q + r - 1) * (Y - gAC) := by
    have := mul_le_mul_of_nonneg_left hm hp.le
    calc p * (g - gAC) ≤ p * (w * (Y - gAC)) := this
      _ = (q + r - 1) * (Y - gAC) := by rw [← hwp]; ring
  have hYj : 0 < Y - gAC := by linarith
  have h2 : p * (g - gAC) * Y ≤ (q + r - 1) * (Y - gAC) * Y := mul_le_mul_of_nonneg_right h1 hY.le
  have hpg : p * (-gAC) * (Y - gAC) ≤ p * (g - gAC) * Y := by
    linarith only [mul_le_mul_of_nonneg_left hcs hp.le, hcs, hp]
  by_contra h
  push Not at h
  have hq' : (q + r - 1) * Y ≤ r * Y := by nlinarith only [hY, hq]
  linarith only [mul_lt_mul_of_pos_right h hYj, mul_le_mul_of_nonneg_right hq' hYj.le, h2, hpg, h,
    hYj, hq']

theorem caseC_Cu_alg {p q r d e f Y gAC gBC : ℝ} (hp : 0 < p) (hY : 0 < Y) (hBC : gBC ≤ 0)
    (hpd : d ≤ p) (hqe : q ≤ e) (hrd : 0 < r * d - p * f) (hkey : p * (-gAC) ≤ r * Y) :
    0 < (p - d) * gAC + (q - e) * gBC + (r - f) * Y := by
  by_contra h
  push Not at h
  have h1 : 0 ≤ (p - d) * (r * Y - p * (-gAC)) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ p * ((q - e) * gBC) := mul_nonneg hp.le (mul_nonneg_of_nonpos_of_nonpos (by linarith) hBC)
  have h3 : 0 < Y * (r * d - p * f) := mul_pos hY hrd
  linarith only [mul_nonneg hp.le (neg_nonneg.2 h), h1, h2, h3, hp, h]

theorem caseC_Bu_alg {p q d e f r X gAB gBC : ℝ} (hAB : gAB ≤ 0) (hBC : gBC ≤ 0) (hX : 0 < X)
    (hpd : d ≤ p) (hqe : q < e) (hfr : f ≤ r) :
    (p - d) * gAB + (q - e) * X + (r - f) * gBC < 0 := by
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hpd) hAB,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hfr) hBC, mul_pos (sub_pos.2 hqe) hX, hpd, hAB,
    hfr, hBC, hqe, hX]

theorem wk_alg {p q r w g X Y gAB gAC gBC : ℝ} (hw : 0 < w) (hr : 0 < r) (hq : q ≤ 1)
    (hwp : w * p = q + r - 1) (hAB : gAB ≤ 0) (hAC : gAC ≤ 0)
    (hH : 0 ≤ p * g + (q - 1) * gAB + r * gAC + w * (p * gAB + (q - 1) * X + r * gBC))
    (hN : 0 ≤ g + 2 * w * gAB + w ^ 2 * X) (hm : g - gAC ≤ w * (Y - gAC)) :
    w * (-gBC) ≤ Y := by
  have e : r * (w * (-gAC) + w ^ 2 * (-gBC) - g + w * (-gAB)) =
      -(1 - q) * (g + 2 * w * gAB + w ^ 2 * X) - w * (p * g + (q - 1) * gAB + r * gAC +
        w * (p * gAB + (q - 1) * X + r * gBC)) := by
    linear_combination (g + w * gAB) * hwp
  have s1 : r * (w * (-gAC) + w ^ 2 * (-gBC) - g + w * (-gAB)) ≤ 0 := by
    rw [e]; linarith only [mul_nonneg (sub_nonneg.2 hq) hN, mul_nonneg hw.le hH, hq, hN, hw, hH]
  have s2 : w * (-gAC) + w ^ 2 * (-gBC) - g + w * (-gAB) ≤ 0 := by
    by_contra h; push Not at h; linarith only [mul_pos hr h, s1, hr, h]
  have s3 : w ^ 2 * (-gBC) ≤ w * Y := by linarith only [mul_nonneg hw.le (neg_nonneg.2 hAB), mul_nonneg hw.le (neg_nonneg.2 hAC), hAC, hm, s2, hw, hAB]
  by_contra h; push Not at h
  linarith only [mul_lt_mul_of_pos_left h hw, s3, h, hw]

theorem caseD_Cu_alg {p q r d e f w l Y gAC gBC : ℝ} (hY : 0 < Y) (hw : 0 < w) (hAC : gAC ≤ 0)
    (hpd : p < d) (hqe : e ≤ q) (hl : 1 < w * l) (hwk : w * (-gBC) ≤ Y)
    (h4 : 0 ≤ (r - f) + l * (e - q) - (d - p)) :
    0 < (p - d) * gAC + (q - e) * gBC + (r - f) * Y := by
  have hl0 : 0 < l := by
    by_contra h; push Not at h; linarith only [mul_nonpos_of_nonneg_of_nonpos hw.le h, hl, hw, h]
  have hlk : 0 ≤ l * Y + gBC := by
    by_contra h; push Not at h
    nlinarith [mul_lt_mul_of_pos_left h hw, mul_lt_mul_of_pos_right hl hY]
  have h1 : (d - p + l * (q - e)) * Y ≤ (r - f) * Y := by
    apply mul_le_mul_of_nonneg_right _ hY.le; linarith
  linarith only [mul_nonneg (sub_nonneg.2 hqe) hlk, mul_pos (sub_pos.2 hpd) hY,
    mul_nonneg (sub_pos.2 hpd).le (neg_nonneg.2 hAC), h1, hqe, hlk, hpd, hY, hAC]

theorem Bu_lex_alg {p q d e f r w X gAB gBC : ℝ} (hw : 0 < w) (hAB : gAB ≤ 0) (hBC : gBC ≤ 0)
    (hX : 0 < X) (hqe : e < q ∨ ¬ (gAB = 0 ∧ gBC = 0))
    (h0 : (p - d) * gAB + (q - e) * X + (r - f) * gBC = 0) :
    gAB + w * gBC < 0 := by
  by_contra h; push Not at h
  have h1 : gAB = 0 := by linarith only [mul_nonpos_of_nonneg_of_nonpos hw.le hBC, h, hw, hBC, hAB]
  have h2 : gBC = 0 := by
    by_contra h2
    have : gBC < 0 := lt_of_le_of_ne hBC h2
    nlinarith [mul_neg_of_pos_of_neg hw this]
  rcases hqe with h | h
  · rw [h1, h2] at h0; nlinarith [mul_pos (sub_pos.2 h) hX]
  · exact h ⟨h1, h2⟩


/-! ## 2. closers -/

section closers
variable (F : S0xFac 9 s0x_S24 x)
include F

/-- **Case C** (`p ≥ d`, `q < e`): view `(u, R, N)`, rim `0-1-6-2-5`. -/
theorem closerC38 (hfr : oblX6 x 5 ≤ oblX6 x 3) (hpd : oblX0 x 5 ≤ oblX0 x 3)
    (hqe : oblX2 x 3 < oblX2 x 5) (hy : 0 < ⟪x 2 - x 5, x 3 - x 5⟫)
    (hN0 : 0 ≤ ⟪x 5 - x 0, x 3 - x 5⟫) (hBu : ⟪x 2 - x 1, x 3 - x 5⟫ < 0)
    (hCu : 0 < ⟪x 6 - x 1, x 3 - x 5⟫) : Gen.LexAny F := by
  refine ⟨5, inferInstance, Edge35.c01625, {1, 3, 6, 7}, {0, 2, 5}, x 3 - x 5, x 3 - x 2, x 5 - x 0,
    by norm_num, Edge35.c01625_inj, Edge35.c01625_cyc, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl (n1u_pos F hqe)
    · exact Or.inr ⟨Edge35.n3_zero F, Or.inl (n3R_pos F)⟩
    · exact lp3_z (Edge35.n6_zero F) (n6R_zero F).ge (n6N_pos F)
    · exact Or.inl (Edge35.n7_pos F)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact lp3_of (neg_nonneg.2 (n0u_le F hfr)) (fun _ => (neg_pos.2 (n0R_neg F)).le)
        (fun _ hb => absurd hb (neg_pos.2 (n0R_neg F)).ne')
    · exact Or.inl (neg_pos.2 (Edge35.n2_neg F))
    · exact lp3_of (neg_nonneg.2 (n5u_le F hpd)) (fun _ => (neg_pos.2 (n5R_neg F)).le)
        (fun _ hb => absurd hb (neg_pos.2 (n5R_neg F)).ne')
  · have e : (fun i : ZMod 5 => (⟪x (Edge35.c01625 i), x 3 - x 5⟫, ⟪x (Edge35.c01625 i), x 3 - x 2⟫,
        ⟪x (Edge35.c01625 i), x 5 - x 0⟫)) =
        fun i : ZMod 5 => ![vv x (x 3 - x 5) (x 3 - x 2) (x 5 - x 0) 0, vv x (x 3 - x 5) (x 3 - x 2) (x 5 - x 0) 1,
          vv x (x 3 - x 5) (x 3 - x 2) (x 5 - x 0) 6, vv x (x 3 - x 5) (x 3 - x 2) (x 5 - x 0) 2,
          vv x (x 3 - x 5) (x 3 - x 2) (x 5 - x 0) 5] i := by
      funext i
      rcases cases5' i with rfl | rfl | rfl | rfl | rfl <;> simp [Edge35.c01625, vv]
    rw [e]
    refine rob5_R (lexlt_vv 0 1 _ _ _ ?_) (lexlt_vv 2 6 _ _ _ ?_) (lexlt_vv 5 2 _ _ _ ?_)
    · refine Or.inl ?_
      rw [show x 1 - x 0 = (x 1 - x 2) + (x 2 - x 5) + (x 5 - x 0) by abel]
      simp only [inner_add_left]
      rw [show x 1 - x 2 = -(x 2 - x 1) by abel, inner_neg_left]; linarith
    · refine Or.inl ?_
      rw [show x 6 - x 2 = (x 6 - x 1) + (x 1 - x 2) by abel]
      simp only [inner_add_left]
      rw [show x 1 - x 2 = -(x 2 - x 1) by abel, inner_neg_left]; linarith
    · exact Or.inl hy

/-- **Cases D, E** (`p < d`, `q ≥ e`, `B.u ≤ 0`): view `(u, P, N)`, rim `0-6-1-2-5`. -/
theorem closerDE (hw : 0 < omega3 x)
    (hwp : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1)
    (hp : 0 < oblX0 x 3) (hq0 : 0 < oblX2 x 3) (hq1 : oblX2 x 3 ≤ 1)
    (hfr : oblX6 x 5 ≤ oblX6 x 3) (hqe : oblX2 x 5 ≤ oblX2 x 3) (hpd : oblX0 x 3 < oblX0 x 5)
    (h4 : 0 ≤ ⟪F.N 4, x 3 - x 5⟫) (hy : 0 < ⟪x 2 - x 5, x 3 - x 5⟫)
    (hN0 : 0 ≤ ⟪x 5 - x 0, x 3 - x 5⟫) (hBu : ⟪x 2 - x 1, x 3 - x 5⟫ ≤ 0)
    (hBl : ⟪x 2 - x 1, x 3 - x 5⟫ = 0 → ⟪x 2 - x 1, Pv x⟫ < 0)
    (hCu : 0 < ⟪x 6 - x 1, x 3 - x 5⟫) : Gen.LexAny F := by
  refine ⟨5, inferInstance, Edge35.c06125, {3, 4, 5, 6}, {0, 1, 2}, x 3 - x 5, Pv x, x 5 - x 0,
    by norm_num, Edge35.c06125_inj, Edge35.c06125_cyc, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨Edge35.n3_zero F, Or.inl (n3P_pos F hwp hp hq0 hq1)⟩
    · exact lp3_of h4 (fun _ => (n4P_pos F hw).le) (fun _ hb => absurd hb (n4P_pos F hw).ne')
    · exact Or.inl (n5u_pos F hpd)
    · exact Or.inr ⟨Edge35.n6_zero F, (n6P_nonneg F hwp hp hq1).lt_or_eq.elim Or.inl
        (fun h => Or.inr ⟨h.symm, n6N_pos F⟩)⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact lp3_of (neg_nonneg.2 (n0u_le F hfr)) (fun _ => (neg_pos.2 (n0P_neg F hw)).le)
        (fun _ hb => absurd hb (neg_pos.2 (n0P_neg F hw)).ne')
    · exact lp3_of (neg_nonneg.2 (n1u_le F hqe)) (fun _ => by rw [n1P_zero F]; simp)
        (fun _ _ => neg_pos.2 (n1N_neg F))
    · exact Or.inl (neg_pos.2 (Edge35.n2_neg F))
  · have e : (fun i : ZMod 5 => (⟪x (Edge35.c06125 i), x 3 - x 5⟫, ⟪x (Edge35.c06125 i), Pv x⟫,
        ⟪x (Edge35.c06125 i), x 5 - x 0⟫)) =
        fun i : ZMod 5 => ![vv x (x 3 - x 5) (Pv x) (x 5 - x 0) 0, vv x (x 3 - x 5) (Pv x) (x 5 - x 0) 6,
          vv x (x 3 - x 5) (Pv x) (x 5 - x 0) 1, vv x (x 3 - x 5) (Pv x) (x 5 - x 0) 2,
          vv x (x 3 - x 5) (Pv x) (x 5 - x 0) 5] i := by
      funext i
      rcases cases5' i with rfl | rfl | rfl | rfl | rfl <;> simp [Edge35.c06125, vv]
    rw [e]
    refine rob5_R (lexlt_vv 0 6 _ _ _ ?_) (lexlt_vv 2 1 _ _ _ ?_) (lexlt_vv 5 2 _ _ _ ?_)
    · refine Or.inl ?_
      rw [show x 6 - x 0 = (x 6 - x 1) + (x 1 - x 2) + (x 2 - x 5) + (x 5 - x 0) by abel]
      simp only [inner_add_left]
      rw [show x 1 - x 2 = -(x 2 - x 1) by abel, inner_neg_left]; linarith
    · rw [show x 1 - x 2 = -(x 2 - x 1) by abel]
      simp only [inner_neg_left]
      refine lp3_of (by linarith) (fun h0 => ?_) (fun h0 hb => ?_)
      · have := hBl (by linarith); linarith
      · have := hBl (by linarith); linarith
    · exact Or.inl hy

end closers

/-! ## 3. metric bridge -/

theorem uB_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪x 2 - x 1, x 3 - x 5⟫ = (oblX0 x 3 - oblX0 x 5) * ⟪x 0 - x 1, x 2 - x 1⟫ +
      (oblX2 x 3 - oblX2 x 5) * ⟪x 2 - x 1, x 2 - x 1⟫ + (oblX6 x 3 - oblX6 x 5) * ⟪x 2 - x 1, x 6 - x 1⟫ := by
  rw [u_expand F]; simp only [inner_add_right, real_inner_smul_right]
  rw [real_inner_comm (x 0 - x 1) (x 2 - x 1)]

theorem uC_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪x 6 - x 1, x 3 - x 5⟫ = (oblX0 x 3 - oblX0 x 5) * ⟪x 0 - x 1, x 6 - x 1⟫ +
      (oblX2 x 3 - oblX2 x 5) * ⟪x 2 - x 1, x 6 - x 1⟫ + (oblX6 x 3 - oblX6 x 5) * ⟪x 6 - x 1, x 6 - x 1⟫ := by
  rw [u_expand F]; simp only [inner_add_right, real_inner_smul_right]
  rw [real_inner_comm (x 0 - x 1) (x 6 - x 1), real_inner_comm (x 2 - x 1) (x 6 - x 1)]

private theorem eRx (F : S0xFac 9 s0x_S24 x) :
    x 3 - x 2 = oblX0 x 3 • (x 0 - x 1) + (oblX2 x 3 - 1) • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
  have h3 := hxY F 3
  rw [(yf_obl F 3).1, (yf_obl F 3).2.1, (yf_obl F 3).2.2] at h3
  rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, h3]; module

theorem hH_gram (F : S0xFac 9 s0x_S24 x)
    (hH : 0 ≤ ⟪x 3 - x 2, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫) :
    0 ≤ oblX0 x 3 * ⟪x 0 - x 1, x 0 - x 1⟫ + (oblX2 x 3 - 1) * ⟪x 0 - x 1, x 2 - x 1⟫ +
      oblX6 x 3 * ⟪x 0 - x 1, x 6 - x 1⟫ + omega3 x * (oblX0 x 3 * ⟪x 0 - x 1, x 2 - x 1⟫ +
        (oblX2 x 3 - 1) * ⟪x 2 - x 1, x 2 - x 1⟫ + oblX6 x 3 * ⟪x 2 - x 1, x 6 - x 1⟫) := by
  rw [eRx F] at hH
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at hH
  rw [real_inner_comm (x 0 - x 1) (x 2 - x 1), real_inner_comm (x 0 - x 1) (x 6 - x 1),
    real_inner_comm (x 2 - x 1) (x 6 - x 1)] at hH
  linarith

theorem hN_gram (w : ℝ) :
    0 ≤ ⟪x 0 - x 1, x 0 - x 1⟫ + 2 * w * ⟪x 0 - x 1, x 2 - x 1⟫ + w ^ 2 * ⟪x 2 - x 1, x 2 - x 1⟫ := by
  have := real_inner_self_nonneg (x := (x 0 - x 1) + w • (x 2 - x 1))
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at this
  rw [real_inner_comm (x 0 - x 1) (x 2 - x 1)] at this
  nlinarith [this]

section close_from_facts
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem caseC_close (hF : B17Facts x F s t) (hO : Open38 x) (hy : 0 < ⟪x 2 - x 5, x 3 - x 5⟫)
    (hpd : oblX0 x 5 ≤ oblX0 x 3) (hqe : oblX2 x 3 < oblX2 x 5) : Gen.LexAny F := by
  have hCR := facts_dom hF
  have hO1 : OB1 x := hCR.1
  have hfr := fr_le F hCR.2.1.1.2.1
  obtain ⟨hq1, hq0, -, -⟩ := Minimality.A33Rows.crown_pack hCR (facts_hr hF)
  have hq1' : Yf x 3 1 ≤ 1 := facts_hq hF
  have hp : 0 < oblX0 x 3 := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hwp : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
    have := w_mul_p F; rwa [(yf_obl F 3).1, (yf_obl F 3).2.1, (yf_obl F 3).2.2] at this
  have hN0 : 0 ≤ ⟪x 5 - x 0, x 3 - x 5⟫ := by rw [real_inner_comm]; exact hO.2
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))
  have hY : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))
  have hkey := keyC_alg hp hY hO1.2.1 hq1 hwp (mirror_rows hCR hq1').1
    (real_inner_mul_inner_self_le (x 0 - x 1) (x 6 - x 1))
  have hrd := rd_pf_pos F
  have hCu : 0 < ⟪x 6 - x 1, x 3 - x 5⟫ := by
    rw [uC_eq F]
    exact caseC_Cu_alg hp hY hO1.2.2 hpd hqe.le hrd hkey
  have hBu : ⟪x 2 - x 1, x 3 - x 5⟫ < 0 := by
    rw [uB_eq F]
    exact caseC_Bu_alg hO1.1 hO1.2.2 hX hpd hqe hfr
  exact closerC38 F hfr hpd hqe hy hN0 hBu hCu

theorem caseDE_close (hF : B17Facts x F s t) (ht : t ≤ 1) (hO : Open38 x)
    (hy : 0 < ⟪x 2 - x 5, x 3 - x 5⟫)
    (hpd : oblX0 x 3 < oblX0 x 5) (hqe : oblX2 x 5 ≤ oblX2 x 3)
    (hBu : ⟪x 2 - x 1, x 3 - x 5⟫ ≤ 0)
    (hBl : ⟪x 2 - x 1, x 3 - x 5⟫ = 0 → oblX2 x 5 < oblX2 x 3 ∨
      ¬ (⟪x 0 - x 1, x 2 - x 1⟫ = 0 ∧ ⟪x 2 - x 1, x 6 - x 1⟫ = 0)) : Gen.LexAny F := by
  have hCR := facts_dom hF
  have hO1 : OB1 x := hCR.1
  have hfr := fr_le F hCR.2.1.1.2.1
  obtain ⟨hq1, hq0, -, hH⟩ := Minimality.A33Rows.crown_pack hCR (facts_hr hF)
  have hq1' : Yf x 3 1 ≤ 1 := facts_hq hF
  have hp : 0 < oblX0 x 3 := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hw := w_pos hCR
  have hwp : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
    have := w_mul_p F; rwa [(yf_obl F 3).1, (yf_obl F 3).2.1, (yf_obl F 3).2.2] at this
  have hN0 : 0 ≤ ⟪x 5 - x 0, x 3 - x 5⟫ := by rw [real_inner_comm]; exact hO.2
  have h4 := n4u_nonneg F hF ht
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))
  have hY : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))
  have hr1 : 1 < oblX6 x 3 := by
    have := facts_hr hF; rwa [(yf_obl F 3).2.2] at this
  have hwk := wk_alg (p := oblX0 x 3) hw (by linarith) hq1 hwp hO1.1 hO1.2.1 (hH_gram F hH) (hN_gram _)
    (mirror_rows hCR hq1').1
  have hl : 1 < omega3 x * omega4 x :=
    Minimality.ChainTails3.omega34_gt_one (Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR)
  have h4' : 0 ≤ (oblX6 x 3 - oblX6 x 5) + omega4 x * (oblX2 x 5 - oblX2 x 3) -
      (oblX0 x 5 - oblX0 x 3) := by
    rw [Edge35.n4_expr F] at h4
    have := F.neg 4 1 (by decide)
    by_contra hc; push Not at hc
    linarith only [mul_pos (neg_pos.2 this) (neg_pos.2 hc), h4, this, hc]
  have hCu : 0 < ⟪x 6 - x 1, x 3 - x 5⟫ := by
    rw [uC_eq F]
    exact caseD_Cu_alg hY hw hO1.2.1 hpd hqe hl hwk h4'
  have hBl' : ⟪x 2 - x 1, x 3 - x 5⟫ = 0 → ⟪x 2 - x 1, Pv x⟫ < 0 := by
    intro h0
    have hP : ⟪x 2 - x 1, Pv x⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ + omega3 x * ⟪x 2 - x 1, x 6 - x 1⟫ := by
      unfold Pv; rw [inner_add_right, real_inner_smul_right, real_inner_comm (x 0 - x 1) (x 2 - x 1)]
    rw [hP]
    rw [uB_eq F] at h0
    exact Bu_lex_alg hw hO1.1 hO1.2.2 hX (by
      rcases hBl (by rw [uB_eq F]; exact h0) with h | h
      · exact Or.inl h
      · exact Or.inr h) h0
  exact closerDE F hw hwp hp hq0 hq1 hfr hqe hpd h4 hy hN0 hBu hBl' hCu

end close_from_facts


/-! ## 4. the reduced residue -/

/-- `Open38Res` with case `C` removed, case `D` strengthened by `B.u > 0` (`B = x2 - x1`), and case `E`
strengthened by `B.u > 0 ∨ (A.B = 0 ∧ B.C = 0)` (`A = x0 - x1`, `C = x6 - x1`). -/
def Open38Res' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  B17Facts x F s t ∧ Open38 x ∧
  ⟪x 3 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧ ⟪x 6 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧
  (((1 < t ∨ (t = 1 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ = 0) ∨
      (t ≤ 1 ∧ 0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ oblX0 x 3 < oblX0 x 5 ∧ oblX2 x 5 < oblX2 x 3 ∧
        0 < ⟪x 2 - x 1, x 3 - x 5⟫)) ∧
    (RedA x ∨ RedB x F ∨ RedC x F ∨ RedD x F t)) ∨
   ((t ≤ 1 ∧ 0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ oblX0 x 3 < oblX0 x 5 ∧ oblX2 x 3 = 1 ∧ oblX2 x 5 = 1 ∧
      (0 < ⟪x 2 - x 1, x 3 - x 5⟫ ∨ (⟪x 0 - x 1, x 2 - x 1⟫ = 0 ∧ ⟪x 2 - x 1, x 6 - x 1⟫ = 0))) ∧
    (RedA x ∨ RedB x F ∨ RedD x F t)))

theorem open38Res'_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : Open38Res x F s t) :
    Open38Res' x F s t := by
  obtain ⟨hF, hO, h3, h6, hc⟩ := h
  have hnl := facts_hnl hF
  refine ⟨hF, hO, h3, h6, ?_⟩
  rcases hc with ⟨hA, hR⟩ | ⟨hA, hR⟩
  · left
    refine ⟨?_, hR⟩
    rcases hA with h1 | h1 | ⟨ht, hy, hpd, hqe⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · by_cases hB : ⟪x 2 - x 1, x 3 - x 5⟫ ≤ 0
      · exact absurd (caseDE_close F hF ht hO hy hpd hqe.le hB (fun _ => Or.inl hqe)) hnl
      · exact Or.inr (Or.inr ⟨ht, hy, hpd, hqe, not_le.1 hB⟩)
  · right
    refine ⟨?_, hR⟩
    rcases hA with ⟨ht, hy, hpd, hqe⟩ | ⟨ht, hy, hpd, hq1, he1⟩
    · exact absurd (caseC_close F hF hO hy hpd hqe) hnl
    · by_cases hres : 0 < ⟪x 2 - x 1, x 3 - x 5⟫ ∨ (⟪x 0 - x 1, x 2 - x 1⟫ = 0 ∧ ⟪x 2 - x 1, x 6 - x 1⟫ = 0)
      · exact ⟨ht, hy, hpd, hq1, he1, hres⟩
      · push Not at hres
        exact absurd (caseDE_close F hF ht hO hy hpd (by linarith) hres.1
          (fun _ => Or.inr (fun hh => by
            have := hres.2 hh.1; exact absurd hh.2 this))) hnl

/-- `ResOpen38` follows from `Open38Res' → False`. -/
theorem resOpen38_of_res' (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : Open38Res' x F s t → False) :
    ResOpen38 x F s t :=
  resOpen38_of_res F (fun h' => h (open38Res'_of F h'))

end Minimality.A33CDE
