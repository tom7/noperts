module

public import Minimality.Edge35
public import Minimality.O38SubC
public import Minimality.A33Rows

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
open Minimality.ResS37 Minimality.O38Pencil

namespace Minimality.A33Sec3

variable {x : Fin 7 → ℝ³}

/-! ## 0. lex helpers -/

theorem lp3_of {a b c : ℝ} (ha : 0 ≤ a) (hb : a = 0 → 0 ≤ b) (hc : a = 0 → b = 0 → 0 < c) :
    LexPos3 a b c := by
  rcases ha.lt_or_eq with h | h
  · exact Or.inl h
  · have h0 : a = 0 := h.symm
    rcases (hb h0).lt_or_eq with h' | h'
    · exact Or.inr ⟨h0, Or.inl h'⟩
    · exact Or.inr ⟨h0, Or.inr ⟨h'.symm, hc h0 h'.symm⟩⟩

theorem lp3_z {a b c : ℝ} (ha : a = 0) (hb : 0 ≤ b) (hc : 0 < c) : LexPos3 a b c :=
  lp3_of ha.ge (fun _ => hb) (fun _ _ => hc)

private theorem lexLt3_iff_toLex' (p q : ℝ × ℝ × ℝ) :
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

private theorem ru4g {α : Type*} [LinearOrder α] {v0 v1 v2 v3 : α}
    (H : ¬ (v1 ≤ v0 ∧ v1 ≤ v2 ∧ v3 ≤ v0 ∧ v3 ≤ v2) ∧ ¬ (v2 ≤ v1 ∧ v2 ≤ v3 ∧ v0 ≤ v1 ∧ v0 ≤ v3) ∧
      ¬ (v3 ≤ v2 ∧ v3 ≤ v0 ∧ v1 ≤ v2 ∧ v1 ≤ v0) ∧ ¬ (v0 ≤ v3 ∧ v0 ≤ v1 ∧ v2 ≤ v3 ∧ v2 ≤ v1)) :
    GenRev.RobUniO (fun i : ZMod 4 => ![v0,v1,v2,v3] i) := by
  intro B b c d hb hbc hcd hd hh
  have hB := (by decide : ∀ B : ZMod 4, B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3) B
  have hb1 : b < 4 := by omega
  have hc : c < 4 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d
  rcases hB with rfl | rfl | rfl | rfl
  all_goals (simp only [Nat.cast_one, Nat.cast_ofNat, Matrix.cons_val, show (0 : ZMod 4) + (1 : ZMod 4) = 1 from by decide, show (0 : ZMod 4) + (2 : ZMod 4) = 2 from by decide, show (0 : ZMod 4) + (3 : ZMod 4) = 3 from by decide, show (1 : ZMod 4) + (1 : ZMod 4) = 2 from by decide, show (1 : ZMod 4) + (2 : ZMod 4) = 3 from by decide, show (1 : ZMod 4) + (3 : ZMod 4) = 0 from by decide, show (2 : ZMod 4) + (1 : ZMod 4) = 3 from by decide, show (2 : ZMod 4) + (2 : ZMod 4) = 0 from by decide, show (2 : ZMod 4) + (3 : ZMod 4) = 1 from by decide, show (3 : ZMod 4) + (1 : ZMod 4) = 0 from by decide, show (3 : ZMod 4) + (2 : ZMod 4) = 1 from by decide, show (3 : ZMod 4) + (3 : ZMod 4) = 2 from by decide] at hh)
  all_goals (first
    | exact H.1 hh
    | exact H.2.1 hh
    | exact H.2.2.1 hh
    | exact H.2.2.2 hh)

/-- 4-cycle `v0 v1 v2 v3` of lex depths: `v0 < v3 < v2` (vertex 3 between its neighbours 0 and 2). -/
theorem rob4_mid {v0 v1 v2 v3 : ℝ × ℝ × ℝ} (h03 : LexLt3 v0 v3) (h32 : LexLt3 v3 v2) :
    RobUniLex (fun i : ZMod 4 => ![v0, v1, v2, v3] i) := by
  rw [GenRev.robUniLex_iff_O]
  have e : (fun i : ZMod 4 => toLex ((![v0, v1, v2, v3] i).1,
      toLex ((![v0, v1, v2, v3] i).2.1, (![v0, v1, v2, v3] i).2.2))) =
      fun i : ZMod 4 => ![toLex (v0.1, toLex (v0.2.1, v0.2.2)), toLex (v1.1, toLex (v1.2.1, v1.2.2)),
        toLex (v2.1, toLex (v2.2.1, v2.2.2)), toLex (v3.1, toLex (v3.2.1, v3.2.2))] i := by
    funext i
    rcases Edge35.cases4' i with rfl | rfl | rfl | rfl <;> simp
  rw [e]
  have a := (lexLt3_iff_toLex' _ _).1 h03
  have b := (lexLt3_iff_toLex' _ _).1 h32
  apply ru4g
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨e1, e2, e3, e4⟩ <;> order

/-- 4-cycle `v0 v1 v2 v3` of lex depths: `v0 < v1` and `v3 < v2` (opposite edges). -/
theorem rob4_opp {v0 v1 v2 v3 : ℝ × ℝ × ℝ} (h01 : LexLt3 v0 v1) (h32 : LexLt3 v3 v2) :
    RobUniLex (fun i : ZMod 4 => ![v0, v1, v2, v3] i) := by
  rw [GenRev.robUniLex_iff_O]
  have e : (fun i : ZMod 4 => toLex ((![v0, v1, v2, v3] i).1,
      toLex ((![v0, v1, v2, v3] i).2.1, (![v0, v1, v2, v3] i).2.2))) =
      fun i : ZMod 4 => ![toLex (v0.1, toLex (v0.2.1, v0.2.2)), toLex (v1.1, toLex (v1.2.1, v1.2.2)),
        toLex (v2.1, toLex (v2.2.1, v2.2.2)), toLex (v3.1, toLex (v3.2.1, v3.2.2))] i := by
    funext i
    rcases Edge35.cases4' i with rfl | rfl | rfl | rfl <;> simp
  rw [e]
  have a := (lexLt3_iff_toLex' _ _).1 h01
  have b := (lexLt3_iff_toLex' _ _).1 h32
  apply ru4g
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨e1, e2, e3, e4⟩ <;> order

/-- the depth triple of vertex `j` at the lex view `(a, b, c)`. -/
noncomputable def vv (x : Fin 7 → ℝ³) (a b c : ℝ³) (j : Fin 7) : ℝ × ℝ × ℝ := (⟪x j, a⟫, ⟪x j, b⟫, ⟪x j, c⟫)

theorem lexlt_vv (a b : Fin 7) (u T N : ℝ³)
    (h : LexPos3 ⟪x b - x a, u⟫ ⟪x b - x a, T⟫ ⟪x b - x a, N⟫) :
    LexLt3 (vv x u T N a) (vv x u T N b) := by
  simpa only [LexLt3, vv, inner_sub_left] using h

theorem cases5' (i : ZMod 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i; decide

/-! ## 1. basic facet / frame facts -/

section basic
variable (F : S0xFac 9 s0x_S24 x)
include F

theorem nv' (t : Fin 9) (a b : Fin 7) : ⟪F.N t, x a - x b⟫ = F.f t (x a) - F.f t (x b) :=
  (F.hN t _ _).symm

/-- the view `P = A + w C` (`A = x0 - x1`, `C = x6 - x1`). -/
noncomputable def Pv (x : Fin 7 → ℝ³) : ℝ³ := (x 0 - x 1) + omega3 x • (x 6 - x 1)

private theorem nP_eq (t : Fin 9) :
    ⟪F.N t, Pv x⟫ = (F.f t (x 0) - F.f t (x 1)) + omega3 x * (F.f t (x 6) - F.f t (x 1)) := by
  unfold Pv; rw [inner_add_right, real_inner_smul_right, nv' F t 0 1, nv' F t 6 1]

private theorem Pv_decomp (hwp : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1) :
    oblX0 x 3 • Pv x = oblX2 x 3 • (x 3 - x 2) + (1 - oblX2 x 3) • (x 3 - x 6) := by
  have hx := hxY F 3
  rw [(yf_obl F 3).1, (yf_obl F 3).2.1, (yf_obl F 3).2.2] at hx
  unfold Pv
  rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, hx]
  linear_combination (norm := module) hwp • (x 6 - x 1)

theorem pdec_inner (hwp : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1) (Z : ℝ³) :
    oblX0 x 3 * ⟪Z, Pv x⟫ = oblX2 x 3 * ⟪Z, x 3 - x 2⟫ + (1 - oblX2 x 3) * ⟪Z, x 3 - x 6⟫ := by
  have := congrArg (fun v => ⟪Z, v⟫) (Pv_decomp F hwp)
  simpa only [real_inner_smul_right, inner_add_right] using this

theorem n3P_pos (hwp : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1) (hp : 0 < oblX0 x 3)
    (hq0 : 0 < oblX2 x 3) (hq1 : oblX2 x 3 ≤ 1) : 0 < ⟪F.N 3, Pv x⟫ := by
  have e := pdec_inner F hwp (F.N 3)
  rw [nv', nv', F.zero 3 3 (by decide)] at e
  have a := F.neg 3 2 (by decide)
  have b := F.neg 3 6 (by decide)
  by_contra h; push Not at h
  linarith only [mul_nonneg hp.le (neg_nonneg.2 h), mul_pos hq0 (neg_pos.2 a),
    mul_nonneg (sub_nonneg.2 hq1) (neg_nonneg.2 b.le), e, hp, h, hq0, a, hq1, b]

theorem n6P_nonneg (hwp : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1) (hp : 0 < oblX0 x 3)
    (hq1 : oblX2 x 3 ≤ 1) : 0 ≤ ⟪F.N 6, Pv x⟫ := by
  have e := pdec_inner F hwp (F.N 6)
  rw [nv', nv', F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at e
  have b := F.neg 6 6 (by decide)
  by_contra h; push Not at h
  linarith only [mul_nonneg (sub_nonneg.2 hq1) (neg_nonneg.2 b.le), mul_pos hp (neg_pos.2 h), e,
    hq1, b, hp, h]

theorem n0P_neg (hw : 0 < omega3 x) : ⟪F.N 0, Pv x⟫ < 0 := by
  rw [nP_eq, F.zero 0 0 (by decide), F.zero 0 1 (by decide)]
  nlinarith only [F.neg 0 6 (by decide), hw]

theorem n1P_zero : ⟪F.N 1, Pv x⟫ = 0 := by
  rw [nP_eq, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]; ring

theorem n4P_pos (hw : 0 < omega3 x) : 0 < ⟪F.N 4, Pv x⟫ := by
  rw [nP_eq, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]
  nlinarith only [F.neg 4 1 (by decide), hw]

private theorem n5P_neg : ⟪F.N 5, Pv x⟫ < 0 := by
  rw [nP_eq, F.zero 5 1 (by decide), F.zero 5 6 (by decide)]
  nlinarith [F.neg 5 0 (by decide)]

theorem n6N_pos : 0 < ⟪F.N 6, x 5 - x 0⟫ := by
  rw [nv', F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)]

theorem n1N_neg : ⟪F.N 1, x 5 - x 0⟫ < 0 := by
  rw [nv', F.zero 1 0 (by decide)]; linarith [F.neg 1 5 (by decide)]

/-- facet values at `R = x3 - x2`. -/
theorem n3R_pos : 0 < ⟪F.N 3, x 3 - x 2⟫ := by
  rw [nv', F.zero 3 3 (by decide)]; linarith [F.neg 3 2 (by decide)]
theorem n6R_zero : ⟪F.N 6, x 3 - x 2⟫ = 0 := by
  rw [nv', F.zero 6 3 (by decide), F.zero 6 2 (by decide)]; ring
theorem n0R_neg : ⟪F.N 0, x 3 - x 2⟫ < 0 := by
  rw [nv', F.zero 0 2 (by decide)]; linarith [F.neg 0 3 (by decide)]
theorem n5R_neg : ⟪F.N 5, x 3 - x 2⟫ < 0 := by
  rw [nv', F.zero 5 2 (by decide)]; linarith [F.neg 5 3 (by decide)]
private theorem n1R_expr : ⟪F.N 1, x 3 - x 2⟫ = (oblX2 x 3 - 1) * F.f 1 (x 2) := by
  rw [nv', Edge35.f1_rep F 3]; ring

theorem n0u_le (hfr : oblX6 x 5 ≤ oblX6 x 3) : ⟪F.N 0, x 3 - x 5⟫ ≤ 0 := by
  rw [Edge35.nu_eq, Edge35.f0_rep F 3, Edge35.f0_rep F 5]
  have := F.neg 0 6 (by decide)
  linarith only [mul_nonneg (sub_nonneg.2 hfr) (neg_nonneg.2 this.le), hfr, this]

theorem n1u_le (hqe : oblX2 x 5 ≤ oblX2 x 3) : ⟪F.N 1, x 3 - x 5⟫ ≤ 0 := by
  rw [Edge35.n1_expr]
  have := F.neg 1 2 (by decide)
  linarith only [mul_nonneg (sub_nonneg.2 hqe) (neg_nonneg.2 this.le), hqe, this]

theorem n1u_pos (hqe : oblX2 x 3 < oblX2 x 5) : 0 < ⟪F.N 1, x 3 - x 5⟫ := by
  rw [Edge35.n1_expr]
  have := F.neg 1 2 (by decide)
  linarith only [mul_pos (sub_pos.2 hqe) (neg_pos.2 this), hqe, this]

theorem n5u_le (hpd : oblX0 x 5 ≤ oblX0 x 3) : ⟪F.N 5, x 3 - x 5⟫ ≤ 0 := by
  rw [Edge35.n5_expr]
  have := F.neg 5 0 (by decide)
  linarith only [mul_nonneg (sub_nonneg.2 hpd) (neg_nonneg.2 this.le), hpd, this]

theorem n5u_pos (hpd : oblX0 x 3 < oblX0 x 5) : 0 < ⟪F.N 5, x 3 - x 5⟫ := by
  rw [Edge35.n5_expr]
  have := F.neg 5 0 (by decide)
  linarith only [mul_pos (sub_pos.2 hpd) (neg_pos.2 this), hpd, this]

end basic

/-! ## 2. closers -/

/-- **Case A** (`p ≥ d`, `q ≥ e`): view `(u, P, N)`, rim `0-6-2-5`. -/
theorem closerA (F : S0xFac 9 s0x_S24 x) (hw : 0 < omega3 x)
    (hwp : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1)
    (hp : 0 < oblX0 x 3) (hq0 : 0 < oblX2 x 3) (hq1 : oblX2 x 3 ≤ 1)
    (hfr : oblX6 x 5 ≤ oblX6 x 3) (hqe : oblX2 x 5 ≤ oblX2 x 3) (hpd : oblX0 x 5 ≤ oblX0 x 3)
    (h4 : 0 ≤ ⟪F.N 4, x 3 - x 5⟫) (hN0 : 0 ≤ ⟪x 5 - x 0, x 3 - x 5⟫)
    (hy : 0 < ⟪x 2 - x 5, x 3 - x 5⟫) (hPN : 0 ≤ ⟪x 5 - x 0, Pv x⟫) : Gen.LexAny F := by
  refine ⟨4, inferInstance, Edge35.c0625, {3, 4, 6, 7}, {0, 1, 2, 5}, x 3 - x 5, Pv x, x 5 - x 0,
    le_rfl, Edge35.c0625_inj, Edge35.c0625_cyc, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨Edge35.n3_zero F, Or.inl (n3P_pos F hwp hp hq0 hq1)⟩
    · exact lp3_of h4 (fun _ => (n4P_pos F hw).le) (fun _ hb => absurd hb (n4P_pos F hw).ne')
    · exact Or.inr ⟨Edge35.n6_zero F, (n6P_nonneg F hwp hp hq1).lt_or_eq.elim Or.inl
        (fun h => Or.inr ⟨h.symm, n6N_pos F⟩)⟩
    · exact Or.inl (Edge35.n7_pos F)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp3_of (neg_nonneg.2 (n0u_le F hfr)) (fun _ => (neg_pos.2 (n0P_neg F hw)).le)
        (fun _ hb => absurd hb (neg_pos.2 (n0P_neg F hw)).ne')
    · exact lp3_of (neg_nonneg.2 (n1u_le F hqe)) (fun _ => by rw [n1P_zero F]; simp)
        (fun _ _ => neg_pos.2 (n1N_neg F))
    · exact Or.inl (neg_pos.2 (Edge35.n2_neg F))
    · exact lp3_of (neg_nonneg.2 (n5u_le F hpd)) (fun _ => (neg_pos.2 (n5P_neg F)).le)
        (fun _ hb => absurd hb (neg_pos.2 (n5P_neg F)).ne')
  · have e : (fun i : ZMod 4 => (⟪x (Edge35.c0625 i), x 3 - x 5⟫, ⟪x (Edge35.c0625 i), Pv x⟫,
        ⟪x (Edge35.c0625 i), x 5 - x 0⟫)) =
        fun i : ZMod 4 => ![vv x (x 3 - x 5) (Pv x) (x 5 - x 0) 0, vv x (x 3 - x 5) (Pv x) (x 5 - x 0) 6,
          vv x (x 3 - x 5) (Pv x) (x 5 - x 0) 2, vv x (x 3 - x 5) (Pv x) (x 5 - x 0) 5] i := by
      funext i
      rcases Edge35.cases4' i with rfl | rfl | rfl | rfl <;> simp [Edge35.c0625, vv]
    rw [e]
    refine rob4_mid (lexlt_vv 0 5 _ _ _ ?_) (lexlt_vv 5 2 _ _ _ ?_)
    · exact lp3_of hN0 (fun _ => hPN) (fun _ _ => inner_F5_pos F)
    · exact Or.inl hy


/-! ## 3. `r ≥ f` -/

private theorem eps1 (a c : ℝ) (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → 0 < a + ε * c := by
  refine ⟨a / (|c| + 1), by positivity, fun ε hε hεδ => ?_⟩
  have h1 : ε * |c| ≤ a / (|c| + 1) * |c| := mul_le_mul_of_nonneg_right hεδ (abs_nonneg _)
  have h2 : a / (|c| + 1) * |c| < a := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith only [abs_nonneg c, ha]
  linarith only [mul_le_mul_of_nonneg_left (neg_abs_le c) hε.le, h1, h2, hε]

section frle
variable (F : S0xFac 9 s0x_S24 x)
include F

private theorem li36 : LinearIndependent ℝ ![F.N 3, F.N 6] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 := congrArg (fun v => ⟪v, x 5 - x 2⟫) h
  have h2 := congrArg (fun v => ⟪v, x 3 - x 6⟫) h
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at h1 h2
  rw [nv' F 3 5 2, nv' F 6 5 2, F.zero 3 5 (by decide), F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at h1
  rw [nv' F 3 3 6, nv' F 6 3 6, F.zero 3 3 (by decide), F.zero 6 3 (by decide)] at h2
  have a := F.neg 3 2 (by decide)
  have b := F.neg 3 6 (by decide)
  have c := F.neg 6 6 (by decide)
  have hs : s = 0 := by
    have : s * (-(F.f 3 (x 2))) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  subst hs
  refine ⟨rfl, ?_⟩
  have : t * (-(F.f 6 (x 6))) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · linarith

/-- On the hole, `f ≤ r` (`FacetCellF` otherwise). -/
theorem fr_le (hnf : ¬ Z0.FacetCellF F) : oblX6 x 5 ≤ oblX6 x 3 := by
  by_contra hlt
  push Not at hlt
  have h0 : 0 < ⟪F.N 0, x 3 - x 5⟫ := by
    rw [Edge35.nu_eq, Edge35.f0_rep F 3, Edge35.f0_rep F 5]
    linarith only [mul_pos (sub_pos.2 hlt) (neg_pos.2 (F.neg 0 6 (by decide))), hlt]
  have h2 := Edge35.n2_neg F
  obtain ⟨T, hT3, hT6⟩ := O38SubC.tilt_exists_dot _ _ (li36 F) (-1) (-1)
  obtain ⟨δ1, hδ1, hδ1'⟩ := eps1 (-⟪F.N 2, x 3 - x 5⟫) ⟪F.N 2, T⟫ (by linarith)
  obtain ⟨δ2, hδ2, hδ2'⟩ := eps1 (⟪F.N 0, x 3 - x 5⟫) (-⟪F.N 0, T⟫) h0
  have hε : 0 < min δ1 δ2 := lt_min hδ1 hδ2
  have e1 := hδ1' _ hε (min_le_left _ _)
  have e2 := hδ2' _ hε (min_le_right _ _)
  refine hnf ⟨2, -(x 3 - x 5) + (min δ1 δ2) • T, ?_, ?_⟩
  · rw [inner_add_right, inner_neg_right, real_inner_smul_right]; exact e1
  · intro s hs
    have hs' : s = 0 ∨ s = 6 ∨ s = 3 := by simpa [Z0.nb] using hs
    rcases hs' with rfl | rfl | rfl
    · rw [inner_add_right, inner_neg_right, real_inner_smul_right]; linarith only [e2]
    · rw [inner_add_right, inner_neg_right, real_inner_smul_right, Edge35.n6_zero F, hT6]; linarith
    · rw [inner_add_right, inner_neg_right, real_inner_smul_right, Edge35.n3_zero F, hT3]; linarith

end frle

/-! ## 4. Gram strictness and Case B -/

private theorem gram2_of (A B Z : ℝ³) (hg : 0 < ⟪A, A⟫) (hZA : ⟪Z, A⟫ = 0) (hZB : ⟪Z, B⟫ ≠ 0) :
    ⟪A, B⟫ ^ 2 < ⟪A, A⟫ * ⟪B, B⟫ := by
  have hv0 : (⟪A, A⟫ • B - ⟪A, B⟫ • A) ≠ 0 := by
    intro h0
    have := congrArg (fun w => ⟪Z, w⟫) h0
    simp only [inner_sub_right, real_inner_smul_right, inner_zero_right, hZA, mul_zero, sub_zero] at this
    rcases mul_eq_zero.1 this with h | h
    · exact hg.ne' h
    · exact hZB h
  have hvv := real_inner_self_pos.2 hv0
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm A B] at hvv
  nlinarith only [mul_pos hg hvv, hvv, hg]

private theorem gram_AB (F : S0xFac 9 s0x_S24 x) :
    ⟪x 0 - x 1, x 2 - x 1⟫ ^ 2 < ⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 2 - x 1, x 2 - x 1⟫ := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  refine gram2_of _ _ (F.N 1) (real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))) ?_ ?_
  · rw [nv' F 1 0 1, F.zero 1 0 (by decide), F.zero 1 1 (by decide)]; ring
  · rw [nv' F 1 2 1, F.zero 1 1 (by decide)]; linarith [F.neg 1 2 (by decide)]

private theorem caseB_alg {a b c g X gAB gAC gBC : ℝ} (ha : a < 0) (hb : b ≤ 0) (hc : 0 ≤ c) (hg : 0 < g)
    (hAB : gAB ≤ 0) (hAC : gAC ≤ 0) (hBC : gBC ≤ 0) (hG : gAB ^ 2 < g * X)
    (hlt : a * g + b * gAB + c * gAC < a * gAB + b * X + c * gBC) :
    a * g + b * gAB + c * gAC < 0 := by
  by_contra h
  push Not at h
  have hX : 0 < X := by
    by_contra hX; push Not at hX
    linarith only [mul_nonpos_of_nonneg_of_nonpos hg.le hX, sq_nonneg gAB, hG, hg, hX]
  have hb2 : -a * g ≤ b * gAB := by
    linarith only [mul_nonpos_of_nonneg_of_nonpos hc hAC, h, hc, hAC]
  have h1 : 0 < b * gAB := by linarith only [mul_neg_of_neg_of_pos ha hg, hb2, ha, hg]
  have hb' : b < 0 := lt_of_le_of_ne hb (by rintro rfl; simp at h1)
  have hAB' : gAB < 0 := lt_of_le_of_ne hAB (by rintro rfl; simp at h1)
  have hkey : (a * gAB + b * X) * (-gAB) < 0 := by
    linarith only [mul_le_mul_of_nonneg_right hb2 hX.le, mul_neg_of_neg_of_pos ha (sub_pos.2 hG),
      hb2, hX, ha, hG]
  have hneg : a * gAB + b * X < 0 := by
    by_contra h'; push Not at h'
    linarith only [mul_nonneg h' (neg_nonneg.2 hAB), hkey, h', hAB]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hc hBC, hlt, h, hneg, hc, hBC]

theorem u_expand (F : S0xFac 9 s0x_S24 x) :
    x 3 - x 5 = (oblX0 x 3 - oblX0 x 5) • (x 0 - x 1) + (oblX2 x 3 - oblX2 x 5) • (x 2 - x 1) +
      (oblX6 x 3 - oblX6 x 5) • (x 6 - x 1) := by
  have h3 := hxY F 3
  have h5 := hxY F 5
  rw [(yf_obl F 3).1, (yf_obl F 3).2.1, (yf_obl F 3).2.2] at h3
  rw [(yf_obl F 5).1, (yf_obl F 5).2.1, (yf_obl F 5).2.2] at h5
  rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, h3, h5]; module

/-- Case B metric: `A.u < 0`. -/
theorem caseB_Au (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hfr : oblX6 x 5 ≤ oblX6 x 3)
    (hpd : oblX0 x 3 < oblX0 x 5) (hqe : oblX2 x 3 ≤ oblX2 x 5)
    (hy : 0 < ⟪x 2 - x 5, x 3 - x 5⟫) (hN0 : 0 ≤ ⟪x 5 - x 0, x 3 - x 5⟫) :
    ⟪x 0 - x 1, x 3 - x 5⟫ < 0 := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))
  have ue := u_expand F
  have eA : ⟪x 0 - x 1, x 3 - x 5⟫ = (oblX0 x 3 - oblX0 x 5) * ⟪x 0 - x 1, x 0 - x 1⟫ +
      (oblX2 x 3 - oblX2 x 5) * ⟪x 0 - x 1, x 2 - x 1⟫ + (oblX6 x 3 - oblX6 x 5) * ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [ue]; simp only [inner_add_right, real_inner_smul_right]
  have eB : ⟪x 2 - x 1, x 3 - x 5⟫ = (oblX0 x 3 - oblX0 x 5) * ⟪x 0 - x 1, x 2 - x 1⟫ +
      (oblX2 x 3 - oblX2 x 5) * ⟪x 2 - x 1, x 2 - x 1⟫ + (oblX6 x 3 - oblX6 x 5) * ⟪x 2 - x 1, x 6 - x 1⟫ := by
    rw [ue]; simp only [inner_add_right, real_inner_smul_right]
    rw [real_inner_comm (x 0 - x 1) (x 2 - x 1)]
  have hlt : ⟪x 0 - x 1, x 3 - x 5⟫ < ⟪x 2 - x 1, x 3 - x 5⟫ := by
    have e : ⟪x 2 - x 0, x 3 - x 5⟫ = ⟪x 2 - x 5, x 3 - x 5⟫ + ⟪x 5 - x 0, x 3 - x 5⟫ := by
      rw [← inner_add_left]; congr 1; abel
    have e2 : ⟪x 2 - x 0, x 3 - x 5⟫ = ⟪x 2 - x 1, x 3 - x 5⟫ - ⟪x 0 - x 1, x 3 - x 5⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    linarith
  rw [eA]
  rw [eA, eB] at hlt
  exact caseB_alg (by linarith) (by linarith) (by linarith) hg hO.1 hO.2.1 hO.2.2 (gram_AB F) hlt

/-- **Case B** (`p < d`, `q < e` or `q = e < 1`): view `(u, R, N)`, rim `0-1-2-5`. -/
theorem closerB (F : S0xFac 9 s0x_S24 x)
    (hfr : oblX6 x 5 ≤ oblX6 x 3) (hpd : oblX0 x 3 < oblX0 x 5)
    (hq' : oblX2 x 3 < oblX2 x 5 ∨ (oblX2 x 3 = oblX2 x 5 ∧ oblX2 x 3 < 1))
    (hAu : ⟪x 0 - x 1, x 3 - x 5⟫ < 0) (hy : 0 < ⟪x 2 - x 5, x 3 - x 5⟫) : Gen.LexAny F := by
  refine ⟨4, inferInstance, Edge35.c0125, {1, 3, 5, 6}, {0, 2}, x 3 - x 5, x 3 - x 2, x 5 - x 0,
    le_rfl, Edge35.c0125_inj, Edge35.c0125_cyc, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · rcases hq' with h | ⟨h, h'⟩
      · exact Or.inl (n1u_pos F h)
      · refine Or.inr ⟨by rw [Edge35.n1_expr, h]; ring, Or.inl ?_⟩
        rw [n1R_expr F]
        linarith only [mul_pos (sub_pos.2 h') (neg_pos.2 (F.neg 1 2 (by decide))), h']
    · exact Or.inr ⟨Edge35.n3_zero F, Or.inl (n3R_pos F)⟩
    · exact Or.inl (n5u_pos F hpd)
    · exact lp3_z (Edge35.n6_zero F) (n6R_zero F).ge (n6N_pos F)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact lp3_of (neg_nonneg.2 (n0u_le F hfr)) (fun _ => (neg_pos.2 (n0R_neg F)).le)
        (fun _ hb => absurd hb (neg_pos.2 (n0R_neg F)).ne')
    · exact Or.inl (neg_pos.2 (Edge35.n2_neg F))
  · have e : (fun i : ZMod 4 => (⟪x (Edge35.c0125 i), x 3 - x 5⟫, ⟪x (Edge35.c0125 i), x 3 - x 2⟫,
        ⟪x (Edge35.c0125 i), x 5 - x 0⟫)) =
        fun i : ZMod 4 => ![vv x (x 3 - x 5) (x 3 - x 2) (x 5 - x 0) 0, vv x (x 3 - x 5) (x 3 - x 2) (x 5 - x 0) 1,
          vv x (x 3 - x 5) (x 3 - x 2) (x 5 - x 0) 2, vv x (x 3 - x 5) (x 3 - x 2) (x 5 - x 0) 5] i := by
      funext i
      rcases Edge35.cases4' i with rfl | rfl | rfl | rfl <;> simp [Edge35.c0125, vv]
    rw [e]
    refine rob4_opp (lexlt_vv 0 1 _ _ _ ?_) (lexlt_vv 5 2 _ _ _ ?_)
    · refine Or.inl ?_
      rw [← neg_sub, inner_neg_left]; linarith
    · exact Or.inl hy


/-! ## 5. `W` facts (A33 (9)-(12)) -/

theorem yu_real {Ee b f W2 uE uW uN uy NW : ℝ} (hE : 0 < Ee) (hb0 : 0 < b) (hb1 : b < Ee)
    (hf : 0 < f) (hW : 0 < W2) (hNW : NW = f * W2)
    (hN0 : 0 ≤ uN) (hW0 : uW ≤ 0)
    (h1 : uN = uE * b / Ee + uW * NW / W2) (h2 : uy = uE * (Ee - b) / Ee + uW * (-NW) / W2) :
    0 ≤ uy ∧ (uy = 0 → uE = 0 ∧ uW = 0 ∧ uN = 0) := by
  subst hNW
  have hl : 0 < b / Ee := div_pos hb0 hE
  have hl1 : b / Ee < 1 := (div_lt_one hE).2 hb1
  have h1' : uN = uE * (b / Ee) + uW * f := by rw [h1]; field_simp
  have h2' : uy = uE * (1 - b / Ee) - uW * f := by rw [h2]; field_simp; ring
  have huf : uW * f ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hW0 hf.le
  have hlE : 0 ≤ uE * (b / Ee) := by linarith
  have hE0 : 0 ≤ uE := by
    by_contra h; push Not at h
    linarith only [mul_neg_of_neg_of_pos h hl, hN0, h1', huf, h, hl]
  have hp1 : 0 ≤ uE * (1 - b / Ee) := mul_nonneg hE0 (by linarith)
  refine ⟨by linarith, fun hz => ?_⟩
  have hA : uE * (1 - b / Ee) = 0 := by linarith only [hp1, h2', huf, hz]
  have hB : uW * f = 0 := by linarith only [h2', hp1, hz, huf]
  have hE' : uE = 0 := by
    rcases mul_eq_zero.1 hA with h | h
    · exact h
    · linarith only [hl1, h]
  have hW' : uW = 0 := by
    rcases mul_eq_zero.1 hB with h | h
    · exact h
    · exact absurd h hf.ne'
  refine ⟨hE', hW', ?_⟩
  rw [h1', hE', hW']; ring

section wfacts
variable (F : S0xFac 9 s0x_S24 x)
include F

theorem b2_lt_EE (hO : Open38 x) : ⟪x 2 - x 0, x 5 - x 0⟫ < ⟪x 2 - x 0, x 2 - x 0⟫ := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  by_contra h
  push Not at h
  have h1 := hO.1
  have hy : x 2 - x 5 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have hyy := real_inner_self_pos.2 hy
  have e1 : ⟪x 5 - x 2, x 5 - x 0⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 2 - x 0, x 5 - x 0⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have e2 : ⟪x 2 - x 5, x 2 - x 5⟫ = ⟪x 2 - x 0, x 2 - x 0⟫ - 2 * ⟪x 2 - x 0, x 5 - x 0⟫ +
      ⟪x 5 - x 0, x 5 - x 0⟫ := by
    have : x 2 - x 5 = (x 2 - x 0) - (x 5 - x 0) := by abel
    rw [this]; simp only [real_inner_self_eq_norm_sq, norm_sub_sq_real]
  linarith

theorem u_decomp {s t : ℝ} (hF : B17Facts x F s t) :
    x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
  rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, facts_hx3 hF]; module

theorem n4u_nonneg {s t : ℝ} (hF : B17Facts x F s t) (ht : t ≤ 1) : 0 ≤ ⟪F.N 4, x 3 - x 5⟫ := by
  rw [u_decomp F hF, inner_add_right, real_inner_smul_right, real_inner_smul_right, nv' F 4 4 0,
    nv' F 4 5 0, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]
  nlinarith [F.neg 4 5 (by decide)]

/-- A33 (11), (12): for `t ≤ 1`, `y.u ≥ 0` (`y = x2 - x5`, `u = x3 - x5`), with equality only if `t = 1`
and `M.N = M.E = 0`. -/
theorem yu_main {s t : ℝ} (hF : B17Facts x F s t) (hO : Open38 x) (ht : t ≤ 1) :
    0 ≤ ⟪x 2 - x 5, x 3 - x 5⟫ ∧ (⟪x 2 - x 5, x 3 - x 5⟫ = 0 →
      t = 1 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ = 0) := by
  have hCR := facts_dom hF
  have hO1 : OB1 x := hCR.1
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hF' := hF
  unfold B17Facts at hF'
  obtain ⟨-, hbox, -, -, -, -, -, -, hup, -, hws, -, -⟩ := hF'
  have hWne : Wn x ≠ 0 := by
    intro h; have := hws.1; rw [h, inner_zero_right] at this; exact lt_irrefl _ this
  have hEne : x 2 - x 0 ≠ 0 := sub_ne_zero.2 (hinj.ne (by decide))
  have hN2ne := N_ne_zero F 2
  obtain ⟨d0, d2, -, -, -, -⟩ := depth_all F hO1
  have hEW : ⟪x 2 - x 0, Wn x⟫ = 0 := by
    rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, inner_sub_left, d0, d2]; ring
  have hEN2 : ⟪x 2 - x 0, F.N 2⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
  have hWN2 : ⟪Wn x, F.N 2⟫ = 0 := by
    rw [real_inner_comm, inner_Wn F 2, n2_V025_zero F, mul_zero]
  have hNN2 : ⟪x 5 - x 0, F.N 2⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring
  have hyN2 : ⟪x 2 - x 5, F.N 2⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 2 2 (by decide), F.zero 2 5 (by decide)]; ring
  have hMW : ⟪x 4 - x 0, Wn x⟫ ≤ 0 := by
    obtain ⟨-, -, -, h40, -, -⟩ := wsign_depths F hCR hbox hup
    rw [inner_sub_left]; linarith
  have hEE : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ := real_inner_self_pos.2 hEne
  have hWW : 0 < ⟪Wn x, Wn x⟫ := real_inner_self_pos.2 hWne
  have hNW := O38SubC.NW_eq F hO1
  have hf := yf52_pos' F
  have hb : 0 < ⟪x 5 - x 0, x 2 - x 0⟫ := by rw [real_inner_comm]; exact facts_hb2 hF
  have hb' : ⟪x 5 - x 0, x 2 - x 0⟫ < ⟪x 2 - x 0, x 2 - x 0⟫ := by
    rw [real_inner_comm]; exact b2_lt_EE F hO
  have hs := facts_hs hF
  have hNWpos : 0 < ⟪x 5 - x 0, Wn x⟫ := by rw [hNW]; exact mul_pos hf hWW
  have k1 := O38SubC.orth3_inner (x 2 - x 0) (Wn x) (F.N 2) (x 3 - x 5) (x 5 - x 0) hEne hWne hN2ne
    hEW hEN2 hWN2
  have k2 := O38SubC.orth3_inner (x 2 - x 0) (Wn x) (F.N 2) (x 3 - x 5) (x 2 - x 5) hEne hWne hN2ne
    hEW hEN2 hWN2
  have hyE : ⟪x 2 - x 5, x 2 - x 0⟫ = ⟪x 2 - x 0, x 2 - x 0⟫ - ⟪x 5 - x 0, x 2 - x 0⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have hyW : ⟪x 2 - x 5, Wn x⟫ = -⟪x 5 - x 0, Wn x⟫ := by
    rw [show x 2 - x 5 = (x 2 - x 0) - (x 5 - x 0) by abel, inner_sub_left, hEW]; ring
  rw [hNN2] at k1
  rw [hyE, hyW, hyN2] at k2
  have hu := u_decomp F hF
  have hUW : ⟪x 3 - x 5, Wn x⟫ = s * ⟪x 4 - x 0, Wn x⟫ + (t - 1) * ⟪x 5 - x 0, Wn x⟫ := by
    rw [hu, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hW0 : ⟪x 3 - x 5, Wn x⟫ ≤ 0 := by
    rw [hUW]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hs.le hMW,
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hNWpos.le, hs, hMW, ht, hNWpos]
  have hN0 : 0 ≤ ⟪x 3 - x 5, x 5 - x 0⟫ := hO.2
  obtain ⟨hy0, hyeq⟩ := yu_real (Ee := ⟪x 2 - x 0, x 2 - x 0⟫) (b := ⟪x 5 - x 0, x 2 - x 0⟫) (f := Yf x 5 2)
    (W2 := ⟪Wn x, Wn x⟫) (uE := ⟪x 3 - x 5, x 2 - x 0⟫) (uW := ⟪x 3 - x 5, Wn x⟫)
    (uN := ⟪x 3 - x 5, x 5 - x 0⟫) (uy := ⟪x 3 - x 5, x 2 - x 5⟫) (NW := ⟪x 5 - x 0, Wn x⟫)
    hEE hb hb' hf hWW hNW hN0 hW0 (by rw [k1]; ring) (by rw [k2]; ring)
  rw [real_inner_comm (x 2 - x 5) (x 3 - x 5)] at hy0 hyeq
  refine ⟨hy0, fun hz => ?_⟩
  obtain ⟨hE0, hW0', -⟩ := hyeq hz
  have ht1 : t = 1 := by
    have h0 : (t - 1) * ⟪x 5 - x 0, Wn x⟫ = 0 := by
      rw [hUW] at hW0'
      linarith only [mul_nonpos_of_nonneg_of_nonpos hs.le hMW,
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hNWpos.le, hW0', hs, hMW, ht, hNWpos]
    rcases mul_eq_zero.1 h0 with h | h
    · linarith only [h, ht]
    · exact absurd h hNWpos.ne'
  subst ht1
  have hME : ⟪x 4 - x 0, x 2 - x 0⟫ = 0 := by
    have : s * ⟪x 4 - x 0, x 2 - x 0⟫ = 0 := by
      rw [hu, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hE0
      simpa using hE0
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hs.ne'
    · exact h
  have hMN : ⟪x 4 - x 0, x 5 - x 0⟫ = 0 := by
    have hN00 : ⟪x 3 - x 5, x 5 - x 0⟫ = 0 := by
      have := (yu_real (Ee := ⟪x 2 - x 0, x 2 - x 0⟫) (b := ⟪x 5 - x 0, x 2 - x 0⟫) (f := Yf x 5 2)
        (W2 := ⟪Wn x, Wn x⟫) (uE := ⟪x 3 - x 5, x 2 - x 0⟫) (uW := ⟪x 3 - x 5, Wn x⟫)
        (uN := ⟪x 3 - x 5, x 5 - x 0⟫) (uy := ⟪x 3 - x 5, x 2 - x 5⟫) (NW := ⟪x 5 - x 0, Wn x⟫)
        hEE hb hb' hf hWW hNW hN0 hW0 (by rw [k1]; ring) (by rw [k2]; ring)).2
      rw [real_inner_comm (x 2 - x 5) (x 3 - x 5)] at this
      exact (this hz).2.2
    have : s * ⟪x 4 - x 0, x 5 - x 0⟫ = 0 := by
      rw [hu, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hN00
      simpa using hN00
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hs.ne'
    · exact h
  exact ⟨rfl, hMN, hME⟩

end wfacts


/-! ## 6. the common edge-35 reduction (A33 section 3) -/

/-- The proved part of Astra's `Common38Rest`:  `t > 1`; or `t = 1`, `M.N = M.E = 0`; or `t ≤ 1`, `y.u > 0` and
one of the three sign cases `C` (`p ≥ d`, `q < e`), `D` (`p < d`, `q > e`), `E` (`p < d`, `q = e = 1`), which
are NOT closed here (cases A and B are). -/
def A33Res (x : Fin 7 → ℝ³) (t : ℝ) : Prop :=
  1 < t ∨ (t = 1 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ = 0) ∨
  (t ≤ 1 ∧ 0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ oblX0 x 5 ≤ oblX0 x 3 ∧ oblX2 x 3 < oblX2 x 5) ∨
  (t ≤ 1 ∧ 0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ oblX0 x 3 < oblX0 x 5 ∧ oblX2 x 5 < oblX2 x 3) ∨
  (t ≤ 1 ∧ 0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ oblX0 x 3 < oblX0 x 5 ∧ oblX2 x 3 = 1 ∧ oblX2 x 5 = 1)

section assembly
variable (F : S0xFac 9 s0x_S24 x)
include F

private theorem open38_a33 {s t : ℝ} (hF : B17Facts x F s t) (hO : Open38 x) : A33Res x t := by
  by_cases ht1 : 1 < t
  · exact Or.inl ht1
  push Not at ht1
  obtain ⟨hy0, heq⟩ := yu_main F hF hO ht1
  rcases hy0.lt_or_eq with hpos | hzero
  swap
  · exact Or.inr (Or.inl (heq hzero.symm))
  right; right
  have hCR := facts_dom hF
  have hO1 : OB1 x := hCR.1
  have hnl := facts_hnl hF
  have hfr := fr_le F hCR.2.1.1.2.1
  obtain ⟨hq1, hq0, -, -⟩ := A33Rows.crown_pack hCR (facts_hr hF)
  have hq1' : Yf x 3 1 ≤ 1 := facts_hq hF
  have hp : 0 < oblX0 x 3 := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hw := w_pos hCR
  have hwp : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
    have := w_mul_p F; rwa [(yf_obl F 3).1, (yf_obl F 3).2.1, (yf_obl F 3).2.2] at this
  have h4 := n4u_nonneg F hF ht1
  have hN0 : 0 ≤ ⟪x 5 - x 0, x 3 - x 5⟫ := by rw [real_inner_comm]; exact hO.2
  have hPN : 0 ≤ ⟪x 5 - x 0, Pv x⟫ := (mirror_rows hCR hq1').2
  by_cases hpd : oblX0 x 5 ≤ oblX0 x 3
  · by_cases hqe : oblX2 x 5 ≤ oblX2 x 3
    · exact absurd (closerA F hw hwp hp hq0 hq1 hfr hqe hpd h4 hN0 hpos hPN) hnl
    · push Not at hqe
      exact Or.inl ⟨ht1, hpos, hpd, hqe⟩
  · push Not at hpd
    rcases lt_trichotomy (oblX2 x 3) (oblX2 x 5) with hlt | heq' | hgt
    · exact absurd (closerB F hfr hpd (Or.inl hlt)
        (caseB_Au F hO1 hfr hpd hlt.le hpos hN0) hpos) hnl
    · by_cases hq1'' : oblX2 x 3 < 1
      · exact absurd (closerB F hfr hpd (Or.inr ⟨heq', hq1''⟩)
          (caseB_Au F hO1 hfr hpd heq'.le hpos hN0) hpos) hnl
      · have h1 : oblX2 x 3 = 1 := le_antisymm hq1 (not_lt.1 hq1'')
        exact Or.inr (Or.inr ⟨ht1, hpos, hpd, h1, by rw [← heq', h1]⟩)
    · exact Or.inr (Or.inl ⟨ht1, hpos, hpd, hgt⟩)

end assembly


/-! ## 7. composition with `O38SubC.open38_reduce_full` and `A33Rows.rows` -/

/-- the four disjuncts of `O38SubC.open38_reduce_full` (A30 (10)). -/
def RedA (x : Fin 7 → ℝ³) : Prop := 1 ≤ R5 x
def RedB (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop := chi x < 0 ∧ 0 ≤ Fv F 2 (Hh x)
def RedC (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  Yf x 3 1 = 1 ∧ Yf x 5 1 < 1 ∧ omega3 x < 1 ∧ gI x ≤ gK x ∧ Fv F 6 (Hh x) ≤ 0
def RedD (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  1 ≤ t ∧ Fv F 3 (Hh x) = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ ≤ 0

/-- the sign cases `C` and `E` of `A33Res`. -/
def A33C (x : Fin 7 → ℝ³) (t : ℝ) : Prop :=
  t ≤ 1 ∧ 0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ oblX0 x 5 ≤ oblX0 x 3 ∧ oblX2 x 3 < oblX2 x 5
def A33E (x : Fin 7 → ℝ³) (t : ℝ) : Prop :=
  t ≤ 1 ∧ 0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ oblX0 x 3 < oblX0 x 5 ∧ oblX2 x 3 = 1 ∧ oblX2 x 5 = 1

/-- `RedC` (`q = 1`, `e < 1`) is incompatible with case `C` (`q < e`). -/
theorem redC_C_false (F : S0xFac 9 s0x_S24 x) {t : ℝ} (hR : RedC x F) (hA : A33C x t) : False := by
  obtain ⟨hq, he, -⟩ := hR
  obtain ⟨-, -, -, hlt⟩ := hA
  rw [(yf_obl F 3).2.1] at hq
  rw [(yf_obl F 5).2.1] at he
  linarith

/-- `RedC` (`e < 1`) is incompatible with case `E` (`e = 1`). -/
theorem redC_E_false (F : S0xFac 9 s0x_S24 x) {t : ℝ} (hR : RedC x F) (hA : A33E x t) : False := by
  obtain ⟨-, he, -⟩ := hR
  obtain ⟨-, -, -, -, he1⟩ := hA
  rw [(yf_obl F 5).2.1] at he
  linarith

/-- The intersected residue: (the `A33` disjunction) ∧ (the `A30 (10)` disjunction) with the two
contradictory pairs `(C, RedC)`, `(E, RedC)` removed, on `B17Facts`, `Open38` and the rows `b3 ≤ b2`,
`b6 ≤ b2`. -/
def Open38Res (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  B17Facts x F s t ∧ Open38 x ∧
  ⟪x 3 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧ ⟪x 6 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧
  (((1 < t ∨ (t = 1 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ = 0) ∨
      (t ≤ 1 ∧ 0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ oblX0 x 3 < oblX0 x 5 ∧ oblX2 x 5 < oblX2 x 3)) ∧
    (RedA x ∨ RedB x F ∨ RedC x F ∨ RedD x F t)) ∨
   ((A33C x t ∨ A33E x t) ∧ (RedA x ∨ RedB x F ∨ RedD x F t)))

theorem open38Res_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : B17Facts x F s t) (hO : Open38 x) : Open38Res x F s t := by
  have hCR := facts_dom hF
  obtain ⟨h3, h6⟩ := A33Rows.rows hCR (facts_hr hF)
  refine ⟨hF, hO, h3, h6, ?_⟩
  have hA := open38_a33 F hF hO
  have hR := O38SubC.open38_reduce_full F hF hO
  rcases hA with h | h | h | h | h
  · exact Or.inl ⟨Or.inl h, hR⟩
  · exact Or.inl ⟨Or.inr (Or.inl h), hR⟩
  · right; refine ⟨Or.inl h, ?_⟩
    rcases hR with r | r | r | r
    · exact Or.inl r
    · exact Or.inr (Or.inl r)
    · exact absurd (redC_C_false F r h) id
    · exact Or.inr (Or.inr r)
  · exact Or.inl ⟨Or.inr (Or.inr h), hR⟩
  · right; refine ⟨Or.inr h, ?_⟩
    rcases hR with r | r | r | r
    · exact Or.inl r
    · exact Or.inr (Or.inl r)
    · exact absurd (redC_E_false F r h) id
    · exact Or.inr (Or.inr r)

/-- `ResOpen38` follows from `Open38Res → False`. -/
theorem resOpen38_of_res (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : Open38Res x F s t → False) : ResOpen38 x F s t :=
  fun hF hO => h (open38Res_of F hF hO)

end Minimality.A33Sec3
