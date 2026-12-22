module

public import Minimality.G13ViewA2
public import Minimality.EdgeOrient24
public import Minimality.RimBridge24
public import Minimality.W7Circle
public import Minimality.ChainTails13
public import Minimality.Circle012Lex
public import Minimality.L8T3
public import Minimality.SweepIds

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# W7Mid: the 5-rim `0-4-6-2-5` on the 236-circle (A355)

Scratch file (not in the tree).  Sections: 1 `[ID-W7-0/02/06]` and facings from `N7 . V012 > 0`;
2 lex view `(w7 t, eps (E1 - E2), E1 + E2)` and its rim bridge; 3 the main lemma on `I_mid`;
4 T04 / T05 (Lemma 1), outer regimes (Lemma 2); 5 `[ID-W7-04]`, `[ID-T04-RIGHT]`.
-/

namespace Minimality.W7Mid

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds

open Minimality.RimBridge24

variable {x : Fin 7 → ℝ³}

/-! ### 1. `[ID-W7-0/02/06]` and facings from `N7 . V012 > 0` -/

private theorem p3_pos' (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 0 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  rw [show Yf x 3 0 = oblX0 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)

private theorem c4_pos' (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 4 2 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 4
  rw [show Yf x 4 2 = oblX6 x 4 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 4) (by decide)

theorem w7_sub (x : Fin 7 → ℝ³) (t s : ℝ) : w7 x t = w7 x s + (t - s) • (x 2 - x 6) := by
  unfold w7; module

theorem w7_inner_sub (x : Fin 7 → ℝ³) (k : Fin 9) (F : S0xFac 9 s0x_S24 x) (t s : ℝ) :
    ⟪F.N k, w7 x t⟫ = ⟪F.N k, w7 x s⟫ + (t - s) * (F.f k (x 2) - F.f k (x 6)) := by
  rw [w7_sub x t s, inner_add_right, real_inner_smul_right, F.inner_sub]

/-- `N6 . w7(t) = (-f_6(x6)) (t - t6)`: sign of `t - t6`. -/
theorem w7_f6 (F : S0xFac 9 s0x_S24 x) (t : ℝ) :
    ⟪F.N 6, w7 x t⟫ = (-F.f 6 (x 6)) * (t - t6 x) := by
  have hp := (p3_pos' F).ne'
  have h0 : ⟪F.N 6, w7 x (t6 x)⟫ = 0 := by
    have h := congrArg (fun v => ⟪F.N 6, v⟫) (x3_sub_x2 F)
    simp only [F.inner_sub, real_inner_smul_right] at h
    rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at h
    rcases mul_eq_zero.mp (show Yf x 3 0 * ⟪F.N 6, w7 x (t6 x)⟫ = 0 by linarith) with h1 | h1
    · exact absurd h1 hp
    · exact h1
  rw [w7_inner_sub x 6 F t (t6 x), h0, F.zero 6 2 (by decide)]
  ring

/-- `N8 . w7(t) = (-f_8(x2)) (t8 - t)`: sign of `t8 - t`. -/
theorem w7_f8 (F : S0xFac 9 s0x_S24 x) (t : ℝ) :
    ⟪F.N 8, w7 x t⟫ = (-F.f 8 (x 2)) * (t8 x - t) := by
  have hp := (p3_pos' F).ne'
  have h0 : ⟪F.N 8, w7 x (t8 x)⟫ = 0 := by
    have h := congrArg (fun v => ⟪F.N 8, v⟫) (x3_sub_x6 F)
    simp only [F.inner_sub, real_inner_smul_right] at h
    rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at h
    rcases mul_eq_zero.mp (show Yf x 3 0 * ⟪F.N 8, w7 x (t8 x)⟫ = 0 by linarith) with h1 | h1
    · exact absurd h1 hp
    · exact h1
  rw [w7_inner_sub x 8 F t (t8 x), h0, F.zero 8 6 (by decide)]
  ring

theorem w7_f6_pos (F : S0xFac 9 s0x_S24 x) {t : ℝ} (ht : t6 x < t) : 0 < ⟪F.N 6, w7 x t⟫ := by
  rw [w7_f6]
  exact mul_pos (neg_pos.mpr (F.neg 6 6 (by decide))) (by linarith)

theorem w7_f8_pos (F : S0xFac 9 s0x_S24 x) {t : ℝ} (ht : t < t8 x) : 0 < ⟪F.N 8, w7 x t⟫ := by
  rw [w7_f8]
  exact mul_pos (neg_pos.mpr (F.neg 8 2 (by decide))) (by linarith)

/-- `N3 . w7(t) > 0` on `[t6, t8]` (both ends included). -/
theorem w7_f3_pos (F : S0xFac 9 s0x_S24 x) {t : ℝ} (h1 : t6 x ≤ t) (h2 : t ≤ t8 x) :
    0 < ⟪F.N 3, w7 x t⟫ := by
  have hp := p3_pos' F
  have hd : Yf x 3 0 * (t8 x - t6 x) = 1 := by
    rw [t8_sub_t6 F]; field_simp
  have ha : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have hb : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have h0 : Yf x 3 0 * ⟪F.N 3, w7 x (t6 x)⟫ = -F.f 3 (x 2) := by
    have h := congrArg (fun v => ⟪F.N 3, v⟫) (x3_sub_x2 F)
    simp only [F.inner_sub, real_inner_smul_right] at h
    rw [F.zero 3 3 (by decide)] at h
    linarith
  have hm0 : 0 ≤ Yf x 3 0 * (t - t6 x) := mul_nonneg hp.le (by linarith)
  have hm1 : Yf x 3 0 * (t - t6 x) ≤ 1 := by nlinarith
  have key : 0 < Yf x 3 0 * ⟪F.N 3, w7 x t⟫ := by
    rw [w7_inner_sub x 3 F t (t6 x), mul_add, h0]
    set m := Yf x 3 0 * (t - t6 x) with hm
    have e : Yf x 3 0 * ((t - t6 x) * (F.f 3 (x 2) - F.f 3 (x 6))) =
        m * (F.f 3 (x 2) - F.f 3 (x 6)) := by rw [hm]; ring
    rw [e]
    rcases le_or_gt m (1 / 2) with hh | hh
    · nlinarith [mul_nonneg hm0 (neg_nonneg.mpr hb.le)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (neg_nonneg.mpr ha.le)]
  exact pos_of_mul_pos_right key hp.le

theorem w7_f4_pos (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {t : ℝ} (ht : t < t4 x) :
    0 < ⟪F.N 4, w7 x t⟫ := by
  have h4 : (0 : ℝ) < 1 + omega4 x := by linarith [hC.2.1]
  have hk : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  rw [w7_f4]
  refine mul_pos hk ?_
  unfold t4 at ht
  rw [lt_div_iff₀ h4] at ht
  linarith

theorem w7_f2_pos (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {t : ℝ} (ht : t2 x < t) :
    0 < ⟪F.N 2, w7 x t⟫ := by
  have h5 : (0 : ℝ) < 1 + omega5 x := by linarith [hC.2.2.1]
  have hk : 0 < -F.f 2 (x 1) := neg_pos.mpr (F.neg 2 1 (by decide))
  rw [w7_f2]
  refine mul_pos hk ?_
  unfold t2 at ht
  rw [div_lt_iff₀ h5] at ht
  linarith

/-! ### 2. The lex view `(w7 t, eps (x2 - x6), (x2 - x1) + (x6 - x1))` -/

/-- Level 1: `eps (E1 - E2)`; `N7 . v1 = 0`. -/
noncomputable def w7v1 (x : Fin 7 → ℝ³) (ε : ℝ) : ℝ³ := ε • (x 2 - x 6)

/-- Level 2: `E1 + E2`; `N7 . v2 > 0`. -/
noncomputable def w7v2 (x : Fin 7 → ℝ³) : ℝ³ := (x 2 - x 1) + (x 6 - x 1)

/-- Height key of vertex `i` at the lex view `(w7 t, eps, .)`. -/
noncomputable def zlw (x : Fin 7 → ℝ³) (ε t : ℝ) (i : Fin 7) : Lex (ℝ × Lex (ℝ × ℝ)) :=
  zl (w7 x t) (w7v1 x ε) (w7v2 x) (x i)

/-- Level-0 height `z_i(t) = <x i - x 1, w7 t>`. -/
noncomputable def zt (x : Fin 7 → ℝ³) (t : ℝ) (i : Fin 7) : ℝ := ⟪x i - x 1, w7 x t⟫

theorem w7v1_n7 (F : S0xFac 9 s0x_S24 x) (ε : ℝ) : ⟪F.N 7, w7v1 x ε⟫ = 0 := by
  rw [w7v1, real_inner_smul_right, F.inner_sub, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
  ring

theorem w7v2_n7 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 7, w7v2 x⟫ := by
  rw [w7v2, inner_add_right, F.inner_sub, F.inner_sub, F.zero 7 2 (by decide),
    F.zero 7 6 (by decide)]
  have := F.neg 7 1 (by decide)
  linarith

theorem lexpos_n7 (F : S0xFac 9 s0x_S24 x) (ε t : ℝ) :
    LexPos3 ⟪F.N 7, w7 x t⟫ ⟪F.N 7, w7v1 x ε⟫ ⟪F.N 7, w7v2 x⟫ :=
  Or.inr ⟨w7_f7 F t, Or.inr ⟨w7v1_n7 F ε, w7v2_n7 F⟩⟩

theorem zl_lt_of_lt0 (u v1 v2 : ℝ³) {a b : ℝ³} (h : ⟪a, u⟫ < ⟪b, u⟫) :
    zl u v1 v2 a < zl u v1 v2 b := by
  unfold zl
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem zl_lt_of_eq0_lt1 (u v1 v2 : ℝ³) {a b : ℝ³} (h0 : ⟪a, u⟫ = ⟪b, u⟫)
    (h1 : ⟪a, v1⟫ < ⟪b, v1⟫) : zl u v1 v2 a < zl u v1 v2 b := by
  unfold zl
  rw [Prod.Lex.toLex_lt_toLex]
  refine Or.inr ⟨h0, ?_⟩
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inl h1

theorem zlw_lt_of_zt_lt (ε t : ℝ) {i j : Fin 7} (h : zt x t i < zt x t j) :
    zlw x ε t i < zlw x ε t j := by
  apply zl_lt_of_lt0
  unfold zt at h
  rw [inner_sub_left, inner_sub_left] at h
  linarith

theorem zlw_ne (F : S0xFac 9 s0x_S24 x) {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) {i j : Fin 7}
    (hij : i ≠ j) : zlw x ε t i ≠ zlw x ε t j := by
  intro h
  apply hij
  apply Minimality.H24.SAT.inj_of_fac F
  unfold zlw zl at h
  have h' := toLex_inj.mp h
  rw [Prod.mk.injEq] at h'
  have h'' := toLex_inj.mp h'.2
  rw [Prod.mk.injEq] at h''
  have e0 : ⟪x i - x j, w7 x t⟫ = 0 := by rw [inner_sub_left, h'.1]; ring
  have e1 : ⟪x i - x j, w7v1 x ε⟫ = 0 := by rw [inner_sub_left, h''.1]; ring
  have e2 : ⟪x i - x j, w7v2 x⟫ = 0 := by rw [inner_sub_left, h''.2]; ring
  set p := x i - x j with hpdef
  have eu : ⟪p, w7 x t⟫ = ⟪p, x 0 - x 1⟫ + t * ⟪p, x 2 - x 1⟫ + (omega3 x - t) * ⟪p, x 6 - x 1⟫ := by
    simp [w7, inner_add_right, real_inner_smul_right]
  have ev1 : ⟪p, w7v1 x ε⟫ = ε * (⟪p, x 2 - x 1⟫ - ⟪p, x 6 - x 1⟫) := by
    rw [w7v1, real_inner_smul_right, show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel,
      inner_sub_right]
  have ev2 : ⟪p, w7v2 x⟫ = ⟪p, x 2 - x 1⟫ + ⟪p, x 6 - x 1⟫ := by
    rw [w7v2, inner_add_right]
  rw [ev1] at e1
  rw [ev2] at e2
  rw [eu] at e0
  have hd : ⟪p, x 2 - x 1⟫ - ⟪p, x 6 - x 1⟫ = 0 := by
    rcases mul_eq_zero.mp e1 with h | h
    · exact absurd h hε
    · exact h
  have P1 : ⟪p, x 2 - x 1⟫ = 0 := by linarith
  have P2 : ⟪p, x 6 - x 1⟫ = 0 := by linarith
  have P0 : ⟪p, x 0 - x 1⟫ = 0 := by rw [P1, P2] at e0; linarith
  have hp : p = (Yf x i 0 - Yf x j 0) • (x 0 - x 1) + (Yf x i 1 - Yf x j 1) • (x 2 - x 1) +
      (Yf x i 2 - Yf x j 2) • (x 6 - x 1) := by
    have e1 := frame_vec F i
    have e2 := frame_vec F j
    calc p = (x i - x 1) - (x j - x 1) := by rw [hpdef]; abel
      _ = _ := by rw [e1, e2]; module
  have hpp : ⟪p, p⟫ = 0 := by
    calc ⟪p, p⟫ = ⟪p, (Yf x i 0 - Yf x j 0) • (x 0 - x 1) + (Yf x i 1 - Yf x j 1) • (x 2 - x 1) +
        (Yf x i 2 - Yf x j 2) • (x 6 - x 1)⟫ := by rw [← hp]
      _ = 0 := by
        simp only [inner_add_right, real_inner_smul_right, P0, P1, P2]; ring
  have := inner_self_eq_zero.mp hpp
  rw [hpdef] at this
  exact sub_eq_zero.mp this

/-! ### 3. Cyclic order lemmas (any linear order) -/

/-! ### 4. Rim data -/

private theorem r04625_inj : Function.Injective (![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) := by decide
private theorem r04625_a_mem : ∀ i : ZMod 5,
    (![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) i ∈ s0x_S24 ((![4, 4, 5, 2, 2] : ZMod 5 → Fin 9) i) ∧
    (![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) (i + 1 : ZMod 5) ∈
      s0x_S24 ((![4, 4, 5, 2, 2] : ZMod 5 → Fin 9) i) := by
  intro i; fin_cases i <;> decide
private theorem r04625_b_mem : ∀ i : ZMod 5,
    (![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) i ∈ s0x_S24 ((![3, 8, 7, 6, 3] : ZMod 5 → Fin 9) i) ∧
    (![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) (i + 1 : ZMod 5) ∈
      s0x_S24 ((![3, 8, 7, 6, 3] : ZMod 5 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem r0625_inj : Function.Injective (![0, 6, 2, 5] : ZMod 4 → Fin 7) := by decide
private theorem r0625_a_mem : ∀ i : ZMod 4,
    (![0, 6, 2, 5] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![1, 5, 2, 2] : ZMod 4 → Fin 9) i) ∧
    (![0, 6, 2, 5] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈
      s0x_S24 ((![1, 5, 2, 2] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide
private theorem r0625_b_mem : ∀ i : ZMod 4,
    (![0, 6, 2, 5] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![4, 7, 6, 3] : ZMod 4 → Fin 9) i) ∧
    (![0, 6, 2, 5] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈
      s0x_S24 ((![4, 7, 6, 3] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem r0462_inj : Function.Injective (![0, 4, 6, 2] : ZMod 4 → Fin 7) := by decide
private theorem r0462_a_mem : ∀ i : ZMod 4,
    (![0, 4, 6, 2] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![4, 4, 5, 0] : ZMod 4 → Fin 9) i) ∧
    (![0, 4, 6, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈
      s0x_S24 ((![4, 4, 5, 0] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide
private theorem r0462_b_mem : ∀ i : ZMod 4,
    (![0, 4, 6, 2] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![3, 8, 7, 2] : ZMod 4 → Fin 9) i) ∧
    (![0, 4, 6, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈
      s0x_S24 ((![3, 8, 7, 2] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

/-- Facings of the lex view at `t`: facet `7` is the edge-on one, lex-positive via levels 1, 2. -/
theorem lex_facing_dn (F : S0xFac 9 s0x_S24 x) (ε t : ℝ) {k : Fin 9}
    (h : ⟪F.N k, w7 x t⟫ < 0) :
    LexPos3 (-⟪F.N k, w7 x t⟫) (-⟪F.N k, w7v1 x ε⟫) (-⟪F.N k, w7v2 x⟫) :=
  Or.inl (neg_pos.mpr h)

theorem lex_facing_up (F : S0xFac 9 s0x_S24 x) (ε t : ℝ) {k : Fin 9}
    (h : 0 < ⟪F.N k, w7 x t⟫) :
    LexPos3 ⟪F.N k, w7 x t⟫ ⟪F.N k, w7v1 x ε⟫ ⟪F.N k, w7v2 x⟫ :=
  Or.inl h

theorem w7_ne_zero (F : S0xFac 9 s0x_S24 x) {t : ℝ} (h : 0 < ⟪F.N 3, w7 x t⟫) : w7 x t ≠ 0 := by
  intro h0; rw [h0, inner_zero_right] at h; exact lt_irrefl _ h

/-- Rim bridge for `0-4-6-2-5` at the lex view; unimodality of the lex heights as a hypothesis. -/
theorem isRupert_rim04625 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε t : ℝ}
    (ht4 : t4 x < t) (ht6 : t6 x < t) (ht2 : t < t2 x) (ht8 : t < t8 x)
    (huni : ∃ p : ZMod 5, ∀ i : ZMod 5, i ≠ p →
      zlw x ε t ((![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) i) <
        zlw x ε t ((![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) (i - 1 : ZMod 5)) ∨
      zlw x ε t ((![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) i) <
        zlw x ε t ((![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) (i + 1 : ZMod 5))) :
    IsRupert (univ.image x) := by
  have hN3 : 0 < ⟪F.N 3, w7 x t⟫ := w7_f3_pos F (by linarith) (by linarith)
  have hN4 : ⟪F.N 4, w7 x t⟫ < 0 := w7_f4_neg F hC ht4
  have hN2 : ⟪F.N 2, w7 x t⟫ < 0 := w7_f2_neg F hC ht2
  have hN5 : ⟪F.N 5, w7 x t⟫ < 0 := w7_f5_neg F t
  have hN6 : 0 < ⟪F.N 6, w7 x t⟫ := w7_f6_pos F ht6
  have hN8 : 0 < ⟪F.N 8, w7 x t⟫ := w7_f8_pos F ht8
  refine rimAny F (w7 x t) (w7v1 x ε) (w7v2 x) (w7_ne_zero F hN3) (by decide : 3 ≤ 5)
    ![0, 4, 6, 2, 5] r04625_inj ![4, 4, 5, 2, 2] ![3, 8, 7, 6, 3] r04625_a_mem r04625_b_mem
    (-orientSign x) (neg_ne_zero.mpr (orientSign_ne_zero x)) ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · show -orientSign x * Minimality.det3 (x 4 - x 0) (F.N 4) (F.N 3) < 0
      rw [det3_perm23]; linarith [edge04_34 F]
    · show -orientSign x * Minimality.det3 (x 6 - x 4) (F.N 4) (F.N 8) < 0
      linarith [edge46_48 F]
    · show -orientSign x * Minimality.det3 (x 2 - x 6) (F.N 5) (F.N 7) < 0
      rw [show x 2 - x 6 = -(x 6 - x 2) by abel, det3_neg_left]; linarith [edge26_57 F]
    · show -orientSign x * Minimality.det3 (x 5 - x 2) (F.N 2) (F.N 6) < 0
      linarith [edge25_26 F]
    · show -orientSign x * Minimality.det3 (x 0 - x 5) (F.N 2) (F.N 3) < 0
      rw [show x 0 - x 5 = -(x 5 - x 0) by abel, det3_neg_left]; linarith [edge05_23 F]
  · intro i
    fin_cases i
    · exact lex_facing_dn F ε t hN4
    · exact lex_facing_dn F ε t hN4
    · exact lex_facing_dn F ε t hN5
    · exact lex_facing_dn F ε t hN2
    · exact lex_facing_dn F ε t hN2
  · intro i
    fin_cases i
    · exact lex_facing_up F ε t hN3
    · exact lex_facing_up F ε t hN8
    · exact lexpos_n7 F ε t
    · exact lex_facing_up F ε t hN6
    · exact lex_facing_up F ε t hN3
  · obtain ⟨p, hp⟩ := huni
    refine ⟨p, fun i hi => ?_⟩
    rcases hp i hi with h | h
    · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h)
    · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h)

/-! ### 5. THE MAIN LEMMA on `I_mid` -/

/-! ### 6. T04 / T05 on `I_mid` (Lemma 1) -/

theorem zlw_eq0_lt1 {ε t : ℝ} {i j : Fin 7} (h0 : zt x t i = zt x t j)
    (h1 : ε * ⟪x i - x j, x 2 - x 6⟫ < 0) : zlw x ε t i < zlw x ε t j := by
  unfold zlw
  apply zl_lt_of_eq0_lt1
  · unfold zt at h0; rw [inner_sub_left, inner_sub_left] at h0; linarith
  · have e : ⟪x i - x j, w7v1 x ε⟫ = ε * ⟪x i - x j, x 2 - x 6⟫ := by
      rw [w7v1, real_inner_smul_right]
    rw [inner_sub_left] at e
    linarith

/-! ### 7. Outer regimes (Lemma 2): 4-rims -/

/-- Left outer regime rim `0-6-2-5`. -/
theorem isRupert_rim0625 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε t : ℝ}
    (ht0 : 0 < t) (ht6 : t6 x < t) (ht4 : t < t4 x) (ht8 : t < t8 x)
    (huni : ∃ p : ZMod 4, ∀ i : ZMod 4, i ≠ p →
      zlw x ε t ((![0, 6, 2, 5] : ZMod 4 → Fin 7) i) <
        zlw x ε t ((![0, 6, 2, 5] : ZMod 4 → Fin 7) (i - 1 : ZMod 4)) ∨
      zlw x ε t ((![0, 6, 2, 5] : ZMod 4 → Fin 7) i) <
        zlw x ε t ((![0, 6, 2, 5] : ZMod 4 → Fin 7) (i + 1 : ZMod 4))) :
    IsRupert (univ.image x) := by
  have ht2 : t < t2 x := by linarith [t4_le_t2 hC]
  have hN3 : 0 < ⟪F.N 3, w7 x t⟫ := w7_f3_pos F (by linarith) (by linarith)
  have hN4 : 0 < ⟪F.N 4, w7 x t⟫ := w7_f4_pos F hC ht4
  have hN1 : ⟪F.N 1, w7 x t⟫ < 0 := w7_f1_neg F ht0
  have hN2 : ⟪F.N 2, w7 x t⟫ < 0 := w7_f2_neg F hC ht2
  have hN5 : ⟪F.N 5, w7 x t⟫ < 0 := w7_f5_neg F t
  have hN6 : 0 < ⟪F.N 6, w7 x t⟫ := w7_f6_pos F ht6
  refine rimAny F (w7 x t) (w7v1 x ε) (w7v2 x) (w7_ne_zero F hN3) (by decide : 3 ≤ 4)
    ![0, 6, 2, 5] r0625_inj ![1, 5, 2, 2] ![4, 7, 6, 3] r0625_a_mem r0625_b_mem
    (-orientSign x) (neg_ne_zero.mpr (orientSign_ne_zero x)) ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · show -orientSign x * Minimality.det3 (x 6 - x 0) (F.N 1) (F.N 4) < 0
      linarith [edge06_14 F]
    · show -orientSign x * Minimality.det3 (x 2 - x 6) (F.N 5) (F.N 7) < 0
      rw [show x 2 - x 6 = -(x 6 - x 2) by abel, det3_neg_left]; linarith [edge26_57 F]
    · show -orientSign x * Minimality.det3 (x 5 - x 2) (F.N 2) (F.N 6) < 0
      linarith [edge25_26 F]
    · show -orientSign x * Minimality.det3 (x 0 - x 5) (F.N 2) (F.N 3) < 0
      rw [show x 0 - x 5 = -(x 5 - x 0) by abel, det3_neg_left]; linarith [edge05_23 F]
  · intro i
    fin_cases i
    · exact lex_facing_dn F ε t hN1
    · exact lex_facing_dn F ε t hN5
    · exact lex_facing_dn F ε t hN2
    · exact lex_facing_dn F ε t hN2
  · intro i
    fin_cases i
    · exact lex_facing_up F ε t hN4
    · exact lexpos_n7 F ε t
    · exact lex_facing_up F ε t hN6
    · exact lex_facing_up F ε t hN3
  · obtain ⟨p, hp⟩ := huni
    refine ⟨p, fun i hi => ?_⟩
    rcases hp i hi with h | h
    · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h)
    · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h)

/-- Right outer regime rim `0-4-6-2`. -/
theorem isRupert_rim0462 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε t : ℝ}
    (ht2 : t2 x < t) (ht6 : t6 x < t) (hto : t < omega3 x) (ht8 : t < t8 x)
    (huni : ∃ p : ZMod 4, ∀ i : ZMod 4, i ≠ p →
      zlw x ε t ((![0, 4, 6, 2] : ZMod 4 → Fin 7) i) <
        zlw x ε t ((![0, 4, 6, 2] : ZMod 4 → Fin 7) (i - 1 : ZMod 4)) ∨
      zlw x ε t ((![0, 4, 6, 2] : ZMod 4 → Fin 7) i) <
        zlw x ε t ((![0, 4, 6, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4))) :
    IsRupert (univ.image x) := by
  have ht4 : t4 x < t := by linarith [t4_le_t2 hC]
  have hN3 : 0 < ⟪F.N 3, w7 x t⟫ := w7_f3_pos F (by linarith) (by linarith)
  have hN4 : ⟪F.N 4, w7 x t⟫ < 0 := w7_f4_neg F hC ht4
  have hN0 : ⟪F.N 0, w7 x t⟫ < 0 := w7_f0_neg F hto
  have hN5 : ⟪F.N 5, w7 x t⟫ < 0 := w7_f5_neg F t
  have hN2 : 0 < ⟪F.N 2, w7 x t⟫ := w7_f2_pos F hC ht2
  have hN8 : 0 < ⟪F.N 8, w7 x t⟫ := w7_f8_pos F ht8
  refine rimAny F (w7 x t) (w7v1 x ε) (w7v2 x) (w7_ne_zero F hN3) (by decide : 3 ≤ 4)
    ![0, 4, 6, 2] r0462_inj ![4, 4, 5, 0] ![3, 8, 7, 2] r0462_a_mem r0462_b_mem
    (-orientSign x) (neg_ne_zero.mpr (orientSign_ne_zero x)) ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · show -orientSign x * Minimality.det3 (x 4 - x 0) (F.N 4) (F.N 3) < 0
      rw [det3_perm23]; linarith [edge04_34 F]
    · show -orientSign x * Minimality.det3 (x 6 - x 4) (F.N 4) (F.N 8) < 0
      linarith [edge46_48 F]
    · show -orientSign x * Minimality.det3 (x 2 - x 6) (F.N 5) (F.N 7) < 0
      rw [show x 2 - x 6 = -(x 6 - x 2) by abel, det3_neg_left]; linarith [edge26_57 F]
    · show -orientSign x * Minimality.det3 (x 0 - x 2) (F.N 0) (F.N 2) < 0
      rw [show x 0 - x 2 = -(x 2 - x 0) by abel, det3_neg_left]; linarith [edge02_02 F]
  · intro i
    fin_cases i
    · exact lex_facing_dn F ε t hN4
    · exact lex_facing_dn F ε t hN4
    · exact lex_facing_dn F ε t hN5
    · exact lex_facing_dn F ε t hN0
  · intro i
    fin_cases i
    · exact lex_facing_up F ε t hN3
    · exact lex_facing_up F ε t hN8
    · exact lexpos_n7 F ε t
    · exact lex_facing_up F ε t hN2
  · obtain ⟨p, hp⟩ := huni
    refine ⟨p, fun i hi => ?_⟩
    rcases hp i hi with h | h
    · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h)
    · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h)

/-! ### 8. `[ID-W7-04]`, `[ID-T04-RIGHT]` -/

private theorem w7_inner_g (u : ℝ³) (t : ℝ) :
    ⟪u, w7 x t⟫ = ⟪u, x 0 - x 1⟫ + t * ⟪u, x 2 - x 1⟫ + (omega3 x - t) * ⟪u, x 6 - x 1⟫ := by
  simp [w7, inner_add_right, real_inner_smul_right]

private theorem z0_g (t : ℝ) :
    ⟪x 0 - x 1, w7 x t⟫ = Gm x 0 0 + t * Gm x 0 1 + (omega3 x - t) * Gm x 0 2 := by
  rw [w7_inner_g]
  simp only [Gm, frameGram, Matrix.of_apply, Function.comp_apply, Fin.succ_zero_eq_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem z2_g (t : ℝ) :
    ⟪x 2 - x 1, w7 x t⟫ = Gm x 0 1 + t * Gm x 1 1 + (omega3 x - t) * Gm x 1 2 := by
  have hs01 : Gm x 1 0 = Gm x 0 1 := by
    simpa [Gm] using (congr_fun (congr_fun (Gm_symm x) 1) 0).symm
  rw [w7_inner_g]
  change Gm x 1 0 + t * Gm x 1 1 + (omega3 x - t) * Gm x 1 2 = _
  rw [hs01]

private theorem z6_g (t : ℝ) :
    ⟪x 6 - x 1, w7 x t⟫ = Gm x 0 2 + t * Gm x 1 2 + (omega3 x - t) * Gm x 2 2 := by
  have hs02 : Gm x 2 0 = Gm x 0 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Gm_symm x) 2) 0).symm
  have hs12 : Gm x 2 1 = Gm x 1 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Gm_symm x) 2) 1).symm
  rw [w7_inner_g]
  change Gm x 2 0 + t * Gm x 2 1 + (omega3 x - t) * Gm x 2 2 = _
  rw [hs02, hs12]

end Minimality.W7Mid
