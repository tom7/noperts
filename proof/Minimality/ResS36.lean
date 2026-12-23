module

public import Minimality.B17Asm

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.C2E9 Minimality.C2CrownA Minimality.CoverOB1 Minimality.T24.Sym

namespace Minimality.ResS36

variable {x : Fin 7 → ℝ³}

/-! ## small facts -/

theorem inner_M_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  exact real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))

private theorem inner_v_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  exact real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))

private theorem n4_M (F : S0xFac 9 s0x_S24 x) : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
  rw [← F.hN, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring

/-- strict Cauchy-Schwarz when `n . M = 0 > n . N`. -/
private theorem cs_pure (M N n : ℝ³) (hM : 0 < ⟪M, M⟫) (hnM : ⟪n, M⟫ = 0) (hnN : ⟪n, N⟫ < 0) :
    ⟪M, N⟫ ^ 2 < ⟪M, M⟫ * ⟪N, N⟫ := by
  have hw : N - (⟪M, N⟫ / ⟪M, M⟫) • M ≠ 0 := by
    intro h
    have := congrArg (fun y => ⟪n, y⟫) h
    simp only [inner_sub_right, real_inner_smul_right, inner_zero_right, hnM, mul_zero, sub_zero] at this
    linarith
  have hpos := real_inner_self_pos.2 hw
  have c : ⟪N, M⟫ = ⟪M, N⟫ := real_inner_comm _ _
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at hpos
  rw [c] at hpos
  generalize ⟪M, N⟫ = m at hpos ⊢
  generalize ⟪M, M⟫ = a at hpos hM ⊢
  generalize ⟪N, N⟫ = b at hpos ⊢
  have e : m / a * m = m ^ 2 / a := by ring
  have e2 : m / a * (m / a * a) = m ^ 2 / a := by field_simp
  have : 0 < b - m ^ 2 / a := by nlinarith only [hpos, e, e2]
  have h3 : 0 < (b * a - m ^ 2) / a := by
    have : (b * a - m ^ 2) / a = b - m ^ 2 / a := by field_simp
    rwa [this]
  have := (div_pos_iff_of_pos_right hM).1 h3
  linarith only [this]

theorem rs36_cs (F : S0xFac 9 s0x_S24 x) :
    ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2 < ⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ :=
  cs_pure _ _ (F.N 4) (inner_M_pos F) (n4_M F) (f5_n4 F)

theorem rs36_tilt (u M N : ℝ³) (l : ℝ) : ⟪u, -M - l • N⟫ = -⟪u, M⟫ - l * ⟪u, N⟫ := by
  rw [inner_sub_right, inner_neg_right, real_inner_smul_right]

/-- the tilt parameter `lam` of Astra's witness. -/
theorem exists_lam {s t b4 b5 M2 : ℝ} (hs : 1 < s) (ht : 0 < t) (hb5 : 0 < b5) (hM2 : 0 < M2)
    (hcs : b4 ^ 2 < M2 * b5) (hb3 : 0 < s * b4 + t * b5) :
    ∃ l : ℝ, 0 < l ∧ -b4 < l * b5 ∧ l * (s - 1) < t ∧ 0 < M2 + l * b4 := by
  have hs1 : 0 < s - 1 := by linarith
  rcases le_or_gt 0 b4 with h4 | h4
  · have hl : 0 < t / (2 * (s - 1)) := by positivity
    refine ⟨t / (2 * (s - 1)), hl, by nlinarith only [h4, hb5, hl, hM2], ?_, by nlinarith only [h4, hb5, hl, hM2]⟩
    have : t / (2 * (s - 1)) * (s - 1) = t / 2 := by field_simp
    rw [this]; linarith
  · have hnb : 0 < -b4 := by linarith
    have h1 : -b4 / b5 < t / (s - 1) := by
      rw [div_lt_div_iff₀ hb5 hs1]; nlinarith
    have h2 : -b4 / b5 < M2 / (-b4) := by
      rw [div_lt_div_iff₀ hb5 hnb]; nlinarith
    obtain ⟨l, hl1, hl2⟩ := exists_between (lt_min h1 h2)
    have hL : 0 < -b4 / b5 := div_pos hnb hb5
    have hl0 : 0 < l := by linarith
    refine ⟨l, hl0, ?_, ?_, ?_⟩
    · have := (div_lt_iff₀ hb5).1 hl1; linarith
    · have := (lt_div_iff₀ hs1).1 (lt_of_lt_of_le hl2 (min_le_left _ _)); linarith
    · have := (lt_div_iff₀ hnb).1 (lt_of_lt_of_le hl2 (min_le_right _ _)); linarith

/-! ## the rims `0-4-3-2-5` and `0-4-3-6-2-5` -/

def ppA : ZMod 5 → Fin 7 := ![0, 4, 3, 2, 5]
def ppB : ZMod 6 → Fin 7 := ![0, 4, 3, 6, 2, 5]
private theorem ppA_inj : Function.Injective ppA := by decide
private theorem ppB_inj : Function.Injective ppB := by decide
private theorem ppA_cyc : S0xCycUD s0x_S24 ppA {3, 6} {0, 1, 2, 4, 5, 7, 8} := by decide +kernel
private theorem ppB_cyc : S0xCycUD s0x_S24 ppB {3, 6, 7} {0, 1, 2, 4, 5, 8} := by decide +kernel
example : pairsRU 5 [(1, 0), (2, 1), (3, 2), (3, 4), (4, 0)] = true := by decide
example : pairsRU 6 [(1, 0), (2, 1), (3, 2), (4, 5), (5, 0)] = true := by decide

private theorem lp_down {a b c : ℝ} (h : a < 0) : LexPos3 (-a) b c := Or.inl (neg_pos.2 h)

/-- the closer on the rim `0-4-3-2-5` (7 down). -/
private theorem ppA_closer (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f3 : FU F b d e 3) (f6 : FU F b d e 6)
    (g0 : FD F b d e 0) (g1 : FD F b d e 1) (g2 : FD F b d e 2) (g4 : FD F b d e 4) (g5 : FD F b d e 5)
    (g7 : FD F b d e 7) (g8 : FD F b d e 8)
    (h40 : LL x b d e 4 0) (h34 : LL x b d e 3 4) (h23 : LL x b d e 2 3) (h25 : LL x b d e 2 5)
    (h50 : LL x b d e 5 0) : Gen.LexAny F := by
  refine gen_closer F ppA (by norm_num) ppA_inj _ _ ppA_cyc b d e ?_ ?_
    [(1, 0), (2, 1), (3, 2), (3, 4), (4, 0)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact h40
    · exact h34
    · exact h23
    · exact h25
    · exact h50

/-- the closer on the rim `0-4-3-6-2-5` (7 up). -/
private theorem ppB_closer (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f3 : FU F b d e 3) (f6 : FU F b d e 6) (f7 : FU F b d e 7)
    (g0 : FD F b d e 0) (g1 : FD F b d e 1) (g2 : FD F b d e 2) (g4 : FD F b d e 4) (g5 : FD F b d e 5)
    (g8 : FD F b d e 8)
    (h40 : LL x b d e 4 0) (h34 : LL x b d e 3 4) (h63 : LL x b d e 6 3) (h25 : LL x b d e 2 5)
    (h50 : LL x b d e 5 0) : Gen.LexAny F := by
  refine gen_closer F ppB (by norm_num) ppB_inj _ _ ppB_cyc b d e ?_ ?_
    [(1, 0), (2, 1), (3, 2), (4, 5), (5, 0)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact h40
    · exact h34
    · exact h63
    · exact h25
    · exact h50

/-! ## Case 4: `s > 1`, `M.v = N.v = 0`, `b3 > 0` -/

theorem rs36_case4 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 1 < s) (ht : 0 < t)
    (hvE : ⟪x 3 - x 6, x 2 - x 0⟫ < 0) (hr : 1 < oblX6 x 3)
    (h2 : 0 < ⟪F.N 2, x 6 - x 3⟫)
    (hMv : ⟪x 4 - x 0, x 3 - x 6⟫ = 0) (hNv : ⟪x 5 - x 0, x 3 - x 6⟫ = 0)
    (hb3 : 0 < ⟪x 3 - x 0, x 5 - x 0⟫) : Gen.LexAny F := by
  have hb5 := inner_F5_pos F
  have hM2 := inner_M_pos F
  have hcs := rs36_cs F
  have e3 := b3_eq hx3
  obtain ⟨lam, hl0, hl1, hl2, hl3⟩ := exists_lam hs ht hb5 hM2 hcs (by rw [← e3]; exact hb3)
  obtain ⟨T, hT⟩ : ∃ T : ℝ³, T = -(x 4 - x 0) - lam • (x 5 - x 0) := ⟨_, rfl⟩
  have c45 : ⟪x 5 - x 0, x 4 - x 0⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ := real_inner_comm _ _
  have hNT : ⟪x 5 - x 0, T⟫ < 0 := by
    rw [hT, rs36_tilt, c45]; linarith only [hl1]
  have hMT : ⟪x 4 - x 0, T⟫ < 0 := by
    rw [hT, rs36_tilt]; linarith only [hl3]
  have h34T : ⟪x 3 - x 4, T⟫ < 0 := by
    have e : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
      have : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
      rw [this, hx3]; module
    rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linarith only [mul_neg_of_pos_of_neg (sub_pos.2 hs) hMT, mul_neg_of_pos_of_neg ht hNT, hs, hMT,
      ht, hNT]
  have hn8T : ⟪F.N 8, T⟫ < 0 := by
    have ea : ⟪F.N 8, x 4 - x 0⟫ = -F.f 8 (x 0) := by
      rw [← F.hN, F.zero 8 4 (by decide)]; ring
    have ha := n8_F4_pos F
    have key := n8_F5_eq F hx3
    have e : ⟪F.N 8, T⟫ = -⟪F.N 8, x 4 - x 0⟫ - lam * ⟪F.N 8, x 5 - x 0⟫ := by
      rw [hT, rs36_tilt]
    have k2 : t * ⟪F.N 8, T⟫ = -(t - lam * (s - 1)) * ⟪F.N 8, x 4 - x 0⟫ := by
      rw [e, ea]; rw [ea] at ha; linear_combination (-lam) * key
    have : t * ⟪F.N 8, T⟫ < 0 := by
      rw [k2]; linarith only [mul_pos ha (sub_pos.2 hl2), ha, hl2]
    by_contra h; push Not at h; linarith only [mul_nonneg ht.le h, this, ht, h]
  -- depths at v
  have hv_M : ⟪x 4, x 3 - x 6⟫ = ⟪x 0, x 3 - x 6⟫ := by
    rw [inner_sub_left] at hMv; linarith
  have hv_N : ⟪x 5, x 3 - x 6⟫ = ⟪x 0, x 3 - x 6⟫ := by
    rw [inner_sub_left] at hNv; linarith
  have hv_3 : ⟪x 3, x 3 - x 6⟫ = ⟪x 0, x 3 - x 6⟫ := by
    have h : ⟪x 3 - x 0, x 3 - x 6⟫ = ⟪s • (x 4 - x 0) + t • (x 5 - x 0), x 3 - x 6⟫ := by rw [hx3]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hMv, hNv, inner_sub_left] at h
    linarith
  have hv_2 : ⟪x 2, x 3 - x 6⟫ < ⟪x 0, x 3 - x 6⟫ := by
    have c : ⟪x 2 - x 0, x 3 - x 6⟫ = ⟪x 3 - x 6, x 2 - x 0⟫ := real_inner_comm _ _
    rw [inner_sub_left] at c; linarith
  have hv_6 : ⟪x 6, x 3 - x 6⟫ < ⟪x 3, x 3 - x 6⟫ := by
    have := inner_v_pos F
    rw [inner_sub_left] at this; linarith
  have hT4 : ⟪x 4, T⟫ < ⟪x 0, T⟫ := by rw [inner_sub_left] at hMT; linarith
  have hT5 : ⟪x 5, T⟫ < ⟪x 0, T⟫ := by rw [inner_sub_left] at hNT; linarith
  have hT34 : ⟪x 3, T⟫ < ⟪x 4, T⟫ := by rw [inner_sub_left] at h34T; linarith
  have h40 : LL x (x 3 - x 6) T (x 6 - x 1) 4 0 := ll_of_eq_lt hv_M hT4
  have h34 : LL x (x 3 - x 6) T (x 6 - x 1) 3 4 := ll_of_eq_lt (hv_3.trans hv_M.symm) hT34
  have h23 : LL x (x 3 - x 6) T (x 6 - x 1) 2 3 := ll_of_lt (by rw [hv_3]; exact hv_2)
  have h25 : LL x (x 3 - x 6) T (x 6 - x 1) 2 5 := ll_of_lt (by rw [hv_N]; exact hv_2)
  have h50 : LL x (x 3 - x 6) T (x 6 - x 1) 5 0 := ll_of_eq_lt hv_N hT5
  have h63 : LL x (x 3 - x 6) T (x 6 - x 1) 6 3 := ll_of_lt hv_6
  have g0 : FD F (x 3 - x 6) T (x 6 - x 1) 0 := lp_down (v36_n0 F hr)
  have g1 : FD F (x 3 - x 6) T (x 6 - x 1) 1 := lp_down (v36_n1 F)
  have g2 : FD F (x 3 - x 6) T (x 6 - x 1) 2 := lp_down (v36_n2 F h2)
  have g4 : FD F (x 3 - x 6) T (x 6 - x 1) 4 := lp_down (v36_n4 F)
  have g5 : FD F (x 3 - x 6) T (x 6 - x 1) 5 := lp_down (v36_n5 F)
  have g8 : FD F (x 3 - x 6) T (x 6 - x 1) 8 :=
    Or.inr ⟨by rw [v36_n8 F, neg_zero], Or.inl (neg_pos.2 hn8T)⟩
  have f3 : FU F (x 3 - x 6) T (x 6 - x 1) 3 := Or.inl (v36_n3 F)
  have f6 : FU F (x 3 - x 6) T (x 6 - x 1) 6 := Or.inl (v36_n6 F)
  by_cases h7T : ⟪F.N 7, T⟫ < 0
  · exact ppA_closer F _ _ _ f3 f6 g0 g1 g2 g4 g5
      (Or.inr ⟨by rw [v36_n7 F, neg_zero], Or.inl (neg_pos.2 h7T)⟩) g8 h40 h34 h23 h25 h50
  · push Not at h7T
    refine ppB_closer F _ _ _ f3 f6 ?_ g0 g1 g2 g4 g5 g8 h40 h34 h63 h25 h50
    rcases h7T.lt_or_eq with h | h
    · exact Or.inr ⟨v36_n7 F, Or.inl h⟩
    · exact Or.inr ⟨v36_n7 F, Or.inr ⟨h.symm, v36_t7 F⟩⟩

/-! ## Case 1: `M.v > 0`, `N.v = 0` -/

theorem rs36_case1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 1 < s) (ht : 0 < t)
    (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫) (hN8 : ⟪F.N 8, x 5 - x 0⟫ < 0)
    (hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫)
    (hNv : ⟪x 5 - x 0, x 3 - x 6⟫ = 0) (hMv : 0 < ⟪x 4 - x 0, x 3 - x 6⟫) : Gen.LexAny F := by
  have hb5 := inner_F5_pos F
  have hM2 := inner_M_pos F
  have e3 := b3_eq hx3
  have f2 := f5_up_neg F h7 2 (by decide)
  have f3 := f5_up_neg F h7 3 (by decide)
  have f6 := f5_up_neg F h7 6 (by decide)
  have f7 := f5_up_neg F h7 7 (by decide)
  have g0 : FD F (x 5 - x 0) (-(x 4 - x 0)) (-(x 2 - x 0)) 0 := lp_neg (f5_n0 F)
  have g1 : FD F (x 5 - x 0) (-(x 4 - x 0)) (-(x 2 - x 0)) 1 := lp_neg (f5_n1 F)
  have g4 : FD F (x 5 - x 0) (-(x 4 - x 0)) (-(x 2 - x 0)) 4 := lp_neg (f5_n4 F)
  have g5 : FD F (x 5 - x 0) (-(x 4 - x 0)) (-(x 2 - x 0)) 5 := lp_neg h5
  have g8 : FD F (x 5 - x 0) (-(x 4 - x 0)) (-(x 2 - x 0)) 8 := lp_neg hN8
  have c2 : ⟪x 2 - x 0, x 5 - x 0⟫ = ⟪x 5 - x 0, x 2 - x 0⟫ := real_inner_comm _ _
  have c4 : ⟪x 4 - x 0, x 5 - x 0⟫ = ⟪x 5 - x 0, x 4 - x 0⟫ := real_inner_comm _ _
  have cv : ⟪x 3 - x 6, x 4 - x 0⟫ = ⟪x 4 - x 0, x 3 - x 6⟫ := real_inner_comm _ _
  have l01 : LL x (x 5 - x 0) (-(x 4 - x 0)) (-(x 2 - x 0)) 0 2 := by
    refine ll_of_lt ?_
    rw [inner_sub_left] at c2; linarith
  have l32 : LL x (x 5 - x 0) (-(x 4 - x 0)) (-(x 2 - x 0)) 3 6 := by
    refine ll_of_eq_lt ?_ ?_
    · have c : ⟪x 3 - x 6, x 5 - x 0⟫ = ⟪x 5 - x 0, x 3 - x 6⟫ := real_inner_comm _ _
      rw [inner_sub_left] at c; linarith
    · rw [inner_neg_right, inner_neg_right]
      rw [inner_sub_left] at cv; linarith
  have M2 : ⟪x 4, x 4 - x 0⟫ - ⟪x 0, x 4 - x 0⟫ = ⟪x 4 - x 0, x 4 - x 0⟫ := (inner_sub_left _ _ _).symm
  rcases le_or_gt ⟪x 4 - x 0, x 5 - x 0⟫ 0 with h4 | h4
  · have l40 : LL x (x 5 - x 0) (-(x 4 - x 0)) (-(x 2 - x 0)) 4 0 := by
      refine ll_of_le_tie ?_ ?_
      · rw [inner_sub_left] at h4; linarith
      · rw [inner_neg_right, inner_neg_right]; linarith
    refine ppLong_closer F _ _ _ f2 f3 f6 f7 g0 g1 g4 g5 g8 [(4, 0), (0, 1), (3, 2)] ?_ (by decide)
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact l40
    · exact l01
    · exact l32
  · have l04 : LL x (x 5 - x 0) (-(x 4 - x 0)) (-(x 2 - x 0)) 0 4 := by
      refine ll_of_lt ?_
      have := inner_sub_left (𝕜 := ℝ) (x 4) (x 0) (x 5 - x 0); linarith
    have l43 : LL x (x 5 - x 0) (-(x 4 - x 0)) (-(x 2 - x 0)) 4 3 := by
      refine ll_of_lt ?_
      have : ⟪x 3 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ = (s - 1) * ⟪x 4 - x 0, x 5 - x 0⟫ +
          t * ⟪x 5 - x 0, x 5 - x 0⟫ := by rw [e3]; ring
      have i3 := inner_sub_left (𝕜 := ℝ) (x 3) (x 0) (x 5 - x 0)
      have i4 := inner_sub_left (𝕜 := ℝ) (x 4) (x 0) (x 5 - x 0)
      linarith only [mul_pos (sub_pos.2 hs) h4, mul_pos ht hb5, e3, i3, i4, hs, h4, ht, hb5]
    refine ppLong_closer F _ _ _ f2 f3 f6 f7 g0 g1 g4 g5 g8 [(0, 4), (0, 1), (3, 2), (4, 3)] ?_ (by decide)
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact l04
    · exact l01
    · exact l32
    · exact l43

/-! ## Case 2: `N.v = 0`, `b3 <= 0` -/

theorem rs36_case2 (F : S0xFac 9 s0x_S24 x)
    (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫) (hN8 : ⟪F.N 8, x 5 - x 0⟫ < 0)
    (hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫) (hNv : ⟪x 5 - x 0, x 3 - x 6⟫ = 0)
    (hvE : ⟪x 3 - x 6, x 2 - x 0⟫ < 0) (hb3 : ⟪x 3 - x 0, x 5 - x 0⟫ ≤ 0) : Gen.LexAny F := by
  have hb5 := inner_F5_pos F
  have c2 : ⟪x 2 - x 0, x 5 - x 0⟫ = ⟪x 5 - x 0, x 2 - x 0⟫ := real_inner_comm _ _
  have cv : ⟪x 3 - x 6, x 5 - x 0⟫ = ⟪x 5 - x 0, x 3 - x 6⟫ := real_inner_comm _ _
  have l32 : LL x (x 5 - x 0) (x 2 - x 0) (x 4 - x 0) 3 2 := by
    refine ll_of_lt ?_
    rw [inner_sub_left] at c2 hb3; linarith
  have l35 : LL x (x 5 - x 0) (x 2 - x 0) (x 4 - x 0) 3 5 := by
    refine ll_of_lt ?_
    rw [inner_sub_left] at hb5 hb3; linarith
  have l36 : LL x (x 5 - x 0) (x 2 - x 0) (x 4 - x 0) 3 6 := by
    refine ll_of_eq_lt ?_ ?_
    · rw [inner_sub_left] at cv; linarith
    · rw [inner_sub_left] at hvE; linarith
  have l62 : LL x (x 5 - x 0) (x 2 - x 0) (x 4 - x 0) 6 2 := by
    refine ll_of_lt ?_
    have : ⟪x 3, x 5 - x 0⟫ = ⟪x 6, x 5 - x 0⟫ := by rw [inner_sub_left] at cv; linarith
    rw [inner_sub_left] at c2 hb3; linarith
  refine gen_closer F mmShort (by norm_num) mmShort_inj _ _ mmShort_cyc (x 5 - x 0) (x 2 - x 0) (x 4 - x 0)
    ?_ ?_ [(2, 0), (2, 1), (2, 3), (3, 0)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact lp_pos (f5_n6 F)
    · exact lp_pos h7
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨by rw [f5_n2 F, neg_zero], Or.inr ⟨by rw [C2Up025.e_n2 F, neg_zero],
        neg_pos.2 (f4_n2 F)⟩⟩
    · exact Or.inr ⟨by rw [f5_n3 F, neg_zero], Or.inl (neg_pos.2 (C2Up025.e_n3 F))⟩
    · exact lp_neg h5
    · exact lp_neg hN8
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact l32
    · exact l35
    · exact l36
    · exact l62

/-! ## Assembly -/

open Minimality.B17Asm in
theorem resS36_closed : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), ResS36 x F s t := by
  intro x F s t hF hd h5 hs h8 hv
  obtain ⟨hCR, hb, hr, hq, h2, -, h35, -, -, -, -, hb2, h7⟩ := hF
  have hL : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  obtain ⟨y30, y31, y32⟩ := TailK1aClose.yf_obl F 3
  have hr' : 1 < oblX6 x 3 := by rw [← y32]; exact hr
  have hq' : oblX2 x 3 ≤ 1 := by rw [← y31]; exact hq
  obtain ⟨-, -, -, hA, -⟩ := A11.crown_data_of_rgt1 hCR hr
  have hD := boxL2_D_pos hCR hb
  obtain ⟨h36, -⟩ := e_rows_strict F hCR.1 hr' hq' hD hA.2.1
  have hvE : ⟪x 3 - x 6, x 2 - x 0⟫ < 0 := by rw [inner_sub_left]; linarith
  have hNv : ⟪x 5 - x 0, x 3 - x 6⟫ = 0 := by rw [real_inner_comm]; exact hv
  have hb2' := hb2
  by_cases hb3 : 0 < ⟪x 3 - x 0, x 5 - x 0⟫
  · -- M.v >= 0
    have hMv : 0 ≤ ⟪x 4 - x 0, x 3 - x 6⟫ := by
      rcases h35 with h | h
      · exact h
      · by_contra hn
        push Not at hn
        have e6' : ⟪x 6 - x 0, x 3 - x 6⟫ = s * ⟪x 4 - x 0, x 3 - x 6⟫ - ⟪x 3 - x 6, x 3 - x 6⟫ := by
          have : x 6 - x 0 = (s • (x 4 - x 0) + t • (x 5 - x 0)) - (x 3 - x 6) := by rw [← hx3]; abel
          rw [this, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hNv]; ring
        rw [e6'] at h
        have := inner_v_pos F
        linarith only [mul_pos_of_neg_of_neg (sub_neg.2 hs) hn, h, this, hs, hn]
    rcases hMv.lt_or_eq with hpos | hz
    · exact hL (rs36_case1 F hx3 hs ht h5 h7 h8 hb2 hNv hpos)
    · exact hL (rs36_case4 F hx3 hs ht hvE hr' h2 hz.symm hNv hb3)
  · exact hL (rs36_case2 F h5 h7 h8 hb2 hNv hvE (not_lt.1 hb3))

end Minimality.ResS36
