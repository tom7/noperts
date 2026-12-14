module

public import Minimality.G13Tie
public import Minimality.G13Q

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G13TieProof: formalization of Carbon A368 (V012 lex views at the G13 ties)
-/

namespace Minimality.G13TieProof

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.T24.Z0 Minimality.T24.ChamberAssembly
  Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain Minimality.MuReciprocal
  Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
  Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails6 Minimality.ChainTails13
  Minimality.ViewA Minimality.G13ViewA Minimality.G13ViewA2 Minimality.G13Carbon Minimality.W7Circle
  Minimality.G13Generic Minimality.G13Kill Minimality.G13Assembly2 Minimality.G13Tie Minimality.G13Q
  Minimality.RimCell Minimality.Circle012Lex Minimality.RimBridge24 Minimality.RimBridge Minimality.ViewP Minimality.EdgeOrient24

variable {x : Fin 7 → ℝ³}

/-! ### 0. Local copies of private helpers -/

theorem f_expand'' (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7) :
    F.f t (x i) - F.f t (x 1) =
      Yf x i 0 * (F.f t (x 0) - F.f t (x 1)) +
      Yf x i 1 * (F.f t (x 2) - F.f t (x 1)) +
      Yf x i 2 * (F.f t (x 6) - F.f t (x 1)) := by
  have hE := frameE_det_ne_of_fac F
  have hi := frame_eq x 1 0 2 6 hE i
  have hx : x i - x 1 =
      Yf x i 0 • (x 0 - x 1) + Yf x i 1 • (x 2 - x 1) + Yf x i 2 • (x 6 - x 1) := by
    have h1 := congrArg (· - x 1) hi
    simp only [add_sub_cancel_left] at h1
    rw [h1]
    ext k
    simp [emb, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Yf]
    ring
  rw [← F.inner_sub t i 1, hx, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub t 0 1, F.inner_sub t 2 1, F.inner_sub t 6 1]

theorem f4_21q (F : S0xFac 9 s0x_S24 x) :
    F.f 4 (x 2) - F.f 4 (x 1) = -omega4 x * (-F.f 4 (x 1)) := by
  have h4 := f_expand'' F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at h4
  have ho4 : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := ViewA.omega4_mul_b F
  apply mul_left_cancel₀ (ViewA.b4_pos F).ne'
  linear_combination -h4 + (-F.f 4 (x 1)) * ho4

theorem n4_v012_eq' (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 4, V012 x⟫ =
      (-F.f 4 (x 1)) * ((Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1)) := by
  rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub 4 0 1, F.inner_sub 4 2 1, f4_21q F, F.zero 4 0 (by decide)]
  ring

theorem n3_v012_eq' (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 3, V012 x⟫ =
      (-F.f 3 (x 1)) * (Gm x 1 1 - Gm x 0 1) + (F.f 3 (x 2) - F.f 3 (x 1)) * (Gm x 0 0 - Gm x 0 1) := by
  rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub 3 0 1, F.inner_sub 3 2 1, F.zero 3 0 (by decide)]
  ring

theorem x6_pos' (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (hv : v = 3 ∨ v = 4 ∨ v = 5) :
    0 < Yf x v 2 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE v
  rw [show Yf x v 2 = oblX6 x v by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := v) (by rcases hv with rfl | rfl | rfl <;> decide)

/-! ### 1. Lemma L1 -/

/-- **L1 (A368).** `0 ≤ N4.V012 → 0 < N3.V012` (OB1 only). -/
theorem l1_n3_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (h4 : 0 ≤ ⟪F.N 4, V012 x⟫) :
    0 < ⟪F.N 3, V012 x⟫ := by
  obtain ⟨hA, hB, _, _⟩ := v012_pos_of_ob1 F hO
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have hk3 : 0 < -F.f 3 (x 1) := neg_pos.mpr (F.neg 3 1 (by decide))
  have hAB : 0 ≤ (Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1) := by
    rw [n4_v012_eq' F] at h4
    exact nonneg_of_mul_nonneg_right h4 hk4
  have ha := ViewA.b4_pos F
  have hc := x6_pos' F 4 (by simp)
  have ho4 : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := ViewA.omega4_mul_b F
  have h6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have h2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have he := f_expand'' F 3 4
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at he
  -- b * g2 > -k3 * b * (1 + o4)
  have hg2 : -(1 + omega4 x) * (-F.f 3 (x 1)) < F.f 3 (x 2) := by
    have h1 : Yf x 4 1 * (F.f 3 (x 2) + (1 + omega4 x) * (-F.f 3 (x 1))) =
        -(Yf x 4 2 * F.f 3 (x 6)) := by
      nlinarith [he, ho4]
    have h3 : 0 < Yf x 4 1 * (F.f 3 (x 2) + (1 + omega4 x) * (-F.f 3 (x 1))) := by
      rw [h1]; nlinarith [mul_pos hc (neg_pos.mpr h6)]
    have := (mul_pos_iff_of_pos_left ha).mp h3
    linarith
  rw [n3_v012_eq' F]
  nlinarith [mul_pos hk3 hA, mul_nonneg hk3.le hAB, mul_pos hB (sub_pos.mpr hg2),
    mul_nonneg hB.le hk3.le]

/-! ### 2. Lemma L2 -/

/-- **L2, pure real form.** -/
theorem l2_pure {d e f o5 p q r h3 h5 mu : ℝ} (hf : 0 < f) (hfr : f ≤ r)
    (he5 : d + e - o5 * f = 1) (hl : p + q - o5 * r < 1)
    (hh3 : h3 = p + q - r * mu) (hh5 : h5 = d + e - f * mu) :
    1 < h5 ∨ h3 < h5 := by
  by_cases h : 1 < h5
  · exact Or.inl h
  · right
    push Not at h
    have hid : f * (1 - h3) - r * (1 - h5) = f * (o5 * r - (p + q - 1)) := by
      rw [hh3, hh5]; linear_combination r * he5
    have hpos : 0 < f * (1 - h3) - r * (1 - h5) := by
      rw [hid]; exact mul_pos hf (by linarith)
    have : f * (1 - h5) ≤ r * (1 - h5) := mul_le_mul_of_nonneg_right hfr (by linarith)
    have : 0 < f * (1 - h3) - f * (1 - h5) := by linarith
    have : 0 < f * (h5 - h3) := by linarith
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hf).mp this)

/-- **L2 (A368), frame form.** `h2 < h5 ∨ h3 < h5`, strictly. -/
theorem l2_strict (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hMne : M22_012 x ≠ 0)
    (hch : Chamber24 x s t) (hfr : Yf x 5 2 ≤ Yf x 3 2) :
    h012 x 2 < h012 x 5 ∨ h012 x 3 < h012 x 5 := by
  obtain ⟨_, h2, _⟩ := h012_026 F hMne
  have hc := hch.cham
  rw [h2]
  exact l2_pure (d := Yf x 5 0) (e := Yf x 5 1) (f := Yf x 5 2) (o5 := omega5 x) (p := Yf x 3 0)
    (q := Yf x 3 1) (r := Yf x 3 2) hc.pc5 hfr hc.e5 hc.l025_3 (h012_eq F hMne 3) (h012_eq F hMne 5)



/-! ### 3. Lex-view tools -/

theorem zv_zero {u v1 v2 w : ℝ³} (hd : Minimality.det3 u v1 v2 ≠ 0) (h0 : ⟪w, u⟫ = 0)
    (h1 : ⟪w, v1⟫ = 0) (h2 : ⟪w, v2⟫ = 0) : w = 0 := by
  have hid : Minimality.det3 u v1 v2 • w =
      ⟪w, u⟫ • Minimality.cross v1 v2 + ⟪w, v1⟫ • Minimality.cross v2 u +
        ⟪w, v2⟫ • Minimality.cross u v1 := by
    ext i; fin_cases i <;>
      simp [Minimality.det3_expand, PiLp.inner_apply, Fin.sum_univ_three, Minimality.cross] <;> ring
  rw [h0, h1, h2] at hid
  simp only [zero_smul, add_zero] at hid
  exact (smul_eq_zero.mp hid).resolve_left hd

theorem zl_inj' {u v1 v2 : ℝ³} (hd : Minimality.det3 u v1 v2 ≠ 0) {a b : ℝ³}
    (h : zl u v1 v2 a = zl u v1 v2 b) : a = b := by
  unfold zl at h
  have h' := toLex_inj.mp h
  rw [Prod.mk.injEq] at h'
  have h'' := toLex_inj.mp h'.2
  rw [Prod.mk.injEq] at h''
  have := zv_zero (w := a - b) hd (by rw [inner_sub_left, h'.1, sub_self])
    (by rw [inner_sub_left, h''.1, sub_self]) (by rw [inner_sub_left, h''.2, sub_self])
  exact sub_eq_zero.mp this

theorem uni4_pure {α : Type*} [LinearOrder α] (f : ZMod 4 → α) (h30 : f 3 < f 0) (h01 : f 0 < f 1)
    (hne : f 1 ≠ f 2) : ∃ p : ZMod 4, ∀ i : ZMod 4, i ≠ p → f i < f (i - 1) ∨ f i < f (i + 1) := by
  have t : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have e0 : (0 : ZMod 4) - 1 = 3 := by decide
  have e1 : (1 : ZMod 4) - 1 = 0 := by decide
  have e2 : (2 : ZMod 4) - 1 = 1 := by decide
  have e3 : (3 : ZMod 4) - 1 = 2 := by decide
  have f0 : (0 : ZMod 4) + 1 = 1 := by decide
  have f1 : (1 : ZMod 4) + 1 = 2 := by decide
  have f2 : (2 : ZMod 4) + 1 = 3 := by decide
  have f3 : (3 : ZMod 4) + 1 = 0 := by decide
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨2, fun i hi => ?_⟩
    rcases t i with rfl | rfl | rfl | rfl <;> simp only [e0, e1, e2, e3, f0, f1, f2, f3] <;>
      first | exact absurd rfl hi | exact Or.inr h01 | exact Or.inr h | exact Or.inr h30
  · refine ⟨1, fun i hi => ?_⟩
    rcases t i with rfl | rfl | rfl | rfl <;> simp only [e0, e1, e2, e3, f0, f1, f2, f3] <;>
      first | exact absurd rfl hi | exact Or.inr h01 | exact Or.inl h | exact Or.inr h30

theorem uni5_pure {α : Type*} [LinearOrder α] (f : ZMod 5 → α) (h40 : f 4 < f 0) (h01 : f 0 < f 1)
    (hne12 : f 1 ≠ f 2) (hne23 : f 2 ≠ f 3) (hL : f 1 < f 2 ∨ f 3 < f 2) :
    ∃ p : ZMod 5, ∀ i : ZMod 5, i ≠ p → f i < f (i - 1) ∨ f i < f (i + 1) := by
  have t : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  have e0 : (0 : ZMod 5) - 1 = 4 := by decide
  have e1 : (1 : ZMod 5) - 1 = 0 := by decide
  have e2 : (2 : ZMod 5) - 1 = 1 := by decide
  have e3 : (3 : ZMod 5) - 1 = 2 := by decide
  have e4 : (4 : ZMod 5) - 1 = 3 := by decide
  have f0 : (0 : ZMod 5) + 1 = 1 := by decide
  have f1 : (1 : ZMod 5) + 1 = 2 := by decide
  have f2 : (2 : ZMod 5) + 1 = 3 := by decide
  have f3 : (3 : ZMod 5) + 1 = 4 := by decide
  have f4 : (4 : ZMod 5) + 1 = 0 := by decide
  rcases lt_or_gt_of_ne hne12 with h12 | h12
  · rcases lt_or_gt_of_ne hne23 with h23 | h23
    · refine ⟨3, fun i hi => ?_⟩
      rcases t i with rfl | rfl | rfl | rfl | rfl <;>
        simp only [e0, e1, e2, e3, e4, f0, f1, f2, f3, f4] <;>
        first | exact absurd rfl hi | exact Or.inr h01 | exact Or.inr h12 | exact Or.inr h23 |
          exact Or.inr h40
    · refine ⟨2, fun i hi => ?_⟩
      rcases t i with rfl | rfl | rfl | rfl | rfl <;>
        simp only [e0, e1, e2, e3, e4, f0, f1, f2, f3, f4] <;>
        first | exact absurd rfl hi | exact Or.inr h01 | exact Or.inr h12 | exact Or.inl h23 |
          exact Or.inr h40
  · have h32 : f 3 < f 2 := hL.resolve_left (not_lt.mpr h12.le)
    refine ⟨1, fun i hi => ?_⟩
    rcases t i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [e0, e1, e2, e3, e4, f0, f1, f2, f3, f4] <;>
      first | exact absurd rfl hi | exact Or.inr h01 | exact Or.inl h12 | exact Or.inl h32 |
        exact Or.inr h40

/-! ### 4. The two V012 rims (bridges) -/

theorem v012_rim4 (F : S0xFac 9 s0x_S24 x) (u v1 v2 : ℝ³) (hu : u ≠ 0)
    (hN0 : LexPos3 (-⟪F.N 0, u⟫) (-⟪F.N 0, v1⟫) (-⟪F.N 0, v2⟫))
    (hN7 : LexPos3 (-⟪F.N 7, u⟫) (-⟪F.N 7, v1⟫) (-⟪F.N 7, v2⟫))
    (hN1 : LexPos3 (-⟪F.N 1, u⟫) (-⟪F.N 1, v1⟫) (-⟪F.N 1, v2⟫))
    (hN2 : LexPos3 ⟪F.N 2, u⟫ ⟪F.N 2, v1⟫ ⟪F.N 2, v2⟫)
    (hN6 : LexPos3 ⟪F.N 6, u⟫ ⟪F.N 6, v1⟫ ⟪F.N 6, v2⟫)
    (hN8 : LexPos3 ⟪F.N 8, u⟫ ⟪F.N 8, v1⟫ ⟪F.N 8, v2⟫)
    (hN4 : LexPos3 ⟪F.N 4, u⟫ ⟪F.N 4, v1⟫ ⟪F.N 4, v2⟫)
    (huni : ∃ p : ZMod 4, ∀ i : ZMod 4, i ≠ p →
      LPv u v1 v2 (x ((![0, 2, 3, 6] : ZMod 4 → Fin 7) (i - 1 : ZMod 4)) - x ((![0, 2, 3, 6] : ZMod 4 → Fin 7) i)) ∨
      LPv u v1 v2 (x ((![0, 2, 3, 6] : ZMod 4 → Fin 7) (i + 1 : ZMod 4)) - x ((![0, 2, 3, 6] : ZMod 4 → Fin 7) i))) :
    IsRupert (univ.image x) := by
  refine rimAny F u v1 v2 hu (by decide : 3 ≤ 4) ![0, 2, 3, 6] (by decide : Function.Injective (![0, 2, 3, 6] : ZMod 4 → Fin 7)) ![0, 7, 7, 1] ![2, 6, 8, 4]
    ?_ ?_ (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ huni
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i
    fin_cases i
    · exact edge02_02 F
    · show orientSign x * Minimality.det3 (x 3 - x 2) (F.N 7) (F.N 6) < 0
      rw [det3_perm23]; linarith [edge23_67 F]
    · exact edge36_78 F
    · show orientSign x * Minimality.det3 (x 0 - x 6) (F.N 1) (F.N 4) < 0
      rw [show x 0 - x 6 = -(x 6 - x 0) by abel, det3_neg_left]; linarith [edge06_14 F]
  · intro i; fin_cases i
    · exact hN0
    · exact hN7
    · exact hN7
    · exact hN1
  · intro i; fin_cases i
    · exact hN2
    · exact hN6
    · exact hN8
    · exact hN4

theorem v012_rim5 (F : S0xFac 9 s0x_S24 x) (u v1 v2 : ℝ³) (hu : u ≠ 0)
    (hN0 : LexPos3 (-⟪F.N 0, u⟫) (-⟪F.N 0, v1⟫) (-⟪F.N 0, v2⟫))
    (hN6 : LexPos3 (-⟪F.N 6, u⟫) (-⟪F.N 6, v1⟫) (-⟪F.N 6, v2⟫))
    (hN7 : LexPos3 (-⟪F.N 7, u⟫) (-⟪F.N 7, v1⟫) (-⟪F.N 7, v2⟫))
    (hN1 : LexPos3 (-⟪F.N 1, u⟫) (-⟪F.N 1, v1⟫) (-⟪F.N 1, v2⟫))
    (hN2 : LexPos3 ⟪F.N 2, u⟫ ⟪F.N 2, v1⟫ ⟪F.N 2, v2⟫)
    (hN3 : LexPos3 ⟪F.N 3, u⟫ ⟪F.N 3, v1⟫ ⟪F.N 3, v2⟫)
    (hN8 : LexPos3 ⟪F.N 8, u⟫ ⟪F.N 8, v1⟫ ⟪F.N 8, v2⟫)
    (hN4 : LexPos3 ⟪F.N 4, u⟫ ⟪F.N 4, v1⟫ ⟪F.N 4, v2⟫)
    (huni : ∃ p : ZMod 5, ∀ i : ZMod 5, i ≠ p →
      LPv u v1 v2 (x ((![0, 2, 5, 3, 6] : ZMod 5 → Fin 7) (i - 1 : ZMod 5)) - x ((![0, 2, 5, 3, 6] : ZMod 5 → Fin 7) i)) ∨
      LPv u v1 v2 (x ((![0, 2, 5, 3, 6] : ZMod 5 → Fin 7) (i + 1 : ZMod 5)) - x ((![0, 2, 5, 3, 6] : ZMod 5 → Fin 7) i))) :
    IsRupert (univ.image x) := by
  refine rimAny F u v1 v2 hu (by decide : 3 ≤ 5) ![0, 2, 5, 3, 6] (by decide : Function.Injective (![0, 2, 5, 3, 6] : ZMod 5 → Fin 7)) ![0, 6, 6, 7, 1]
    ![2, 2, 3, 8, 4] ?_ ?_ (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ huni
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i
    fin_cases i
    · exact edge02_02 F
    · show orientSign x * Minimality.det3 (x 5 - x 2) (F.N 6) (F.N 2) < 0
      rw [det3_perm23]; linarith [edge25_26 F]
    · show orientSign x * Minimality.det3 (x 3 - x 5) (F.N 6) (F.N 3) < 0
      rw [show x 3 - x 5 = -(x 5 - x 3) by abel, det3_neg_left, det3_perm23]
      linarith [edge35_36 F]
    · exact edge36_78 F
    · show orientSign x * Minimality.det3 (x 0 - x 6) (F.N 1) (F.N 4) < 0
      rw [show x 0 - x 6 = -(x 6 - x 0) by abel, det3_neg_left]; linarith [edge06_14 F]
  · intro i; fin_cases i
    · exact hN0
    · exact hN6
    · exact hN6
    · exact hN7
    · exact hN1
  · intro i; fin_cases i
    · exact hN2
    · exact hN2
    · exact hN3
    · exact hN8
    · exact hN4



/-! ### 5. Case 1 of A368 with `N8.V012 > 0` -/

theorem inner_diff_h (hMne : M22_012 x ≠ 0) (i j : Fin 7) :
    ⟪x j - x i, V012 x⟫ = M22_012 x * (h012 x j - h012 x i) := by
  have e : ∀ k : Fin 7, ⟪x k - x 1, V012 x⟫ = h012 x k * M22_012 x := by
    intro k; rw [h012_eq_def]; field_simp
  rw [show x j - x i = (x j - x 1) - (x i - x 1) by abel, inner_sub_left, e j, e i]; ring

theorem inner_cross_cross' (a b c d : ℝ³) :
    ⟪Minimality.cross a b, Minimality.cross c d⟫ = ⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ := by
  simp only [Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp
  ring

theorem v012_facings' (F : S0xFac 9 s0x_S24 x) (hA : 0 < Gm x 1 1 - Gm x 0 1)
    (hB : 0 < Gm x 0 0 - Gm x 0 1) :
    ⟪F.N 0, V012 x⟫ = 0 ∧ ⟪F.N 1, V012 x⟫ < 0 ∧ 0 < ⟪F.N 2, V012 x⟫ ∧ ⟪F.N 5, V012 x⟫ < 0 := by
  have f00 : ⟪F.N 0, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide), F.zero 0 1 (by decide), sub_self]
  have f02 : ⟪F.N 0, x 2 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 1 (by decide), sub_self]
  have f10 : ⟪F.N 1, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 1 0 (by decide), F.zero 1 1 (by decide), sub_self]
  have f12 : ⟪F.N 1, x 2 - x 1⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 1 (by decide), sub_zero]; exact F.neg 1 2 (by decide)
  have f20 : 0 < ⟪F.N 2, x 0 - x 1⟫ := by
    rw [F.inner_sub, F.zero 2 0 (by decide), zero_sub, neg_pos]; exact F.neg 2 1 (by decide)
  have f22 : 0 < ⟪F.N 2, x 2 - x 1⟫ := by
    rw [F.inner_sub, F.zero 2 2 (by decide), zero_sub, neg_pos]; exact F.neg 2 1 (by decide)
  have f50 : ⟪F.N 5, x 0 - x 1⟫ < 0 := by
    rw [F.inner_sub, F.zero 5 1 (by decide), sub_zero]; exact F.neg 5 0 (by decide)
  have f52 : ⟪F.N 5, x 2 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_self]
  rw [V012_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [inner_add_right, real_inner_smul_right, f00, f02]
  · simp only [inner_add_right, real_inner_smul_right, f10, mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg hB f12
  · simp only [inner_add_right, real_inner_smul_right]
    exact add_pos (mul_pos hA f20) (mul_pos hB f22)
  · simp only [inner_add_right, real_inner_smul_right, f52, mul_zero, add_zero]
    exact mul_neg_of_pos_of_neg hA f50

/-- **Case 1 (strict part).** On `G13b1`, `N8.V012 > 0` already gives `IsRupert`
(view `V012`, `v1 = (x2 - x0) - N0`, `v2 = V012 × v1`; rim `0-2-3-6` or `0-2-5-3-6` according to
the lex sign of `N6`). -/
theorem case1_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hb : G13b1 x F) (h8 : 0 < ⟪F.N 8, V012 x⟫) : IsRupert (univ.image x) := by
  have hch := chamber24_of_hole hCR
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have hfr : Yf x 5 2 ≤ Yf x 3 2 := by
    have := hch.noCell.1.2.2.2.2.1
    have hq := hch.cham.qc
    simp only [Minimality.NoCell24.cfgY, Minimality.NoCell24.Cfg.r] at this
    simp only [Yf]; linarith
  obtain ⟨hA, hB, hM22, hmu⟩ := v012_pos_of_ob1 F hO
  have hMpos : 0 < M22_012 x := by rw [M22_012_eq]; exact hM22
  have hMne : M22_012 x ≠ 0 := hMpos.ne'
  have hmu_nn : 0 ≤ mu012 x := by rw [mu012_eq]; exact hmu
  obtain ⟨hf0, hf1, hf2, hf5⟩ := v012_facings' F hA hB
  have hN3 := l1_n3_pos F hO hb.1.le
  obtain ⟨h0, h2, h6⟩ := h012_026 F hMne
  have hL2 := l2_strict F hMne hch hfr
  have hVne : V012 x ≠ 0 := by
    intro h; rw [h, inner_zero_right] at hf2; exact lt_irrefl _ hf2
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hN0sq : 0 < ⟪F.N 0, F.N 0⟫ := by
    apply real_inner_self_pos.mpr
    intro h0'
    have h1 := F.inner_sub 0 3 0
    rw [h0', inner_zero_left, F.zero 0 0 (by decide)] at h1
    have := F.neg 0 3 (by decide)
    linarith
  have hP0 : ⟪F.N 0, x 2 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 0 (by decide), sub_self]
  have hPpos : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr (hinj.ne (by decide)))
  set V := V012 x with hV
  set v1 : ℝ³ := (x 2 - x 0) - F.N 0 with hv1
  set v2 : ℝ³ := Minimality.cross V v1 with hv2
  have hN0v1 : ⟪F.N 0, v1⟫ = -⟪F.N 0, F.N 0⟫ := by
    rw [hv1, inner_sub_right, hP0]; ring
  have hcr : v2 ≠ 0 := by
    intro hz
    have h1 := inner_cross_cross' V v1 V (F.N 0)
    have hVN : ⟪V, F.N 0⟫ = 0 := by rw [real_inner_comm]; exact hf0
    have hvN : ⟪v1, F.N 0⟫ = -⟪F.N 0, F.N 0⟫ := by rw [real_inner_comm]; exact hN0v1
    rw [← hv2, hz, inner_zero_left, hVN, hvN] at h1
    have : 0 < ⟪V, V⟫ := real_inner_self_pos.mpr hVne
    nlinarith
  have hd : Minimality.det3 V v1 v2 ≠ 0 := by
    have : Minimality.det3 V v1 v2 = ⟪v2, v2⟫ := rfl
    rw [this]; exact (real_inner_self_pos.mpr hcr).ne'
  have hzinj : ∀ i j : Fin 7, zl V v1 v2 (x i) = zl V v1 v2 (x j) → i = j :=
    fun i j h => hinj (zl_inj' hd h)
  -- facings
  have fN0 : LexPos3 (-⟪F.N 0, V⟫) (-⟪F.N 0, v1⟫) (-⟪F.N 0, v2⟫) :=
    Or.inr ⟨by rw [hf0]; simp, Or.inl (by rw [hN0v1]; linarith)⟩
  have fN7 : LexPos3 (-⟪F.N 7, V⟫) (-⟪F.N 7, v1⟫) (-⟪F.N 7, v2⟫) := Or.inl (by linarith [hb.2])
  have fN1 : LexPos3 (-⟪F.N 1, V⟫) (-⟪F.N 1, v1⟫) (-⟪F.N 1, v2⟫) := Or.inl (by linarith)
  have fN2 : LexPos3 ⟪F.N 2, V⟫ ⟪F.N 2, v1⟫ ⟪F.N 2, v2⟫ := Or.inl hf2
  have fN3 : LexPos3 ⟪F.N 3, V⟫ ⟪F.N 3, v1⟫ ⟪F.N 3, v2⟫ := Or.inl hN3
  have fN4 : LexPos3 ⟪F.N 4, V⟫ ⟪F.N 4, v1⟫ ⟪F.N 4, v2⟫ := Or.inl hb.1
  have fN8 : LexPos3 ⟪F.N 8, V⟫ ⟪F.N 8, v1⟫ ⟪F.N 8, v2⟫ := Or.inl h8
  -- order facts
  have o20 : zl V v1 v2 (x 0) < zl V v1 v2 (x 2) := by
    rw [← LPv_iff_lt]
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [inner_diff_h hMne, h0, h2]; ring
    · show 0 < ⟪x 2 - x 0, v1⟫
      have hP0' : ⟪x 2 - x 0, F.N 0⟫ = 0 := by rw [real_inner_comm]; exact hP0
      rw [hv1, inner_sub_right, hP0']; linarith
  have o06 : zl V v1 v2 (x 6) < zl V v1 v2 (x 0) := by
    rw [← LPv_iff_lt]
    refine Or.inl ?_
    show 0 < ⟪x 0 - x 6, V⟫
    rw [inner_diff_h hMne, h0, h6]
    nlinarith
  have hN6ne : F.N 6 ≠ 0 := by
    intro h6'
    have h1 := F.inner_sub 6 1 2
    rw [h6', inner_zero_left, F.zero 6 2 (by decide)] at h1
    have := F.neg 6 1 (by decide)
    linarith
  rcases LPv_trich V v1 v2 (F.N 6) with h | h | h
  · -- 4-rim
    refine v012_rim4 F V v1 v2 hVne fN0 fN7 fN1 fN2 h fN8 fN4 ?_
    obtain ⟨p, hp⟩ := uni4_pure (fun i : ZMod 4 => zl V v1 v2 (x ((![0, 2, 3, 6] : ZMod 4 → Fin 7) i)))
      o06 o20 (fun e => absurd (hzinj _ _ e) (by decide))
    refine ⟨p, fun i hi => ?_⟩
    rcases hp i hi with h' | h'
    · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h')
    · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h')
  · -- 5-rim
    have hN6 : LexPos3 (-⟪F.N 6, V⟫) (-⟪F.N 6, v1⟫) (-⟪F.N 6, v2⟫) := by
      have h' := h
      unfold LPv at h'
      simpa only [inner_neg_left] using h'
    refine v012_rim5 F V v1 v2 hVne fN0 hN6 fN7 fN1 fN2 fN3 fN8 fN4 ?_
    have hLz : zl V v1 v2 (x 2) < zl V v1 v2 (x 5) ∨ zl V v1 v2 (x 3) < zl V v1 v2 (x 5) := by
      rcases hL2 with h' | h'
      · left; rw [← LPv_iff_lt]; refine Or.inl ?_
        show 0 < ⟪x 5 - x 2, V⟫
        rw [inner_diff_h hMne]; exact mul_pos hMpos (by linarith)
      · right; rw [← LPv_iff_lt]; refine Or.inl ?_
        show 0 < ⟪x 5 - x 3, V⟫
        rw [inner_diff_h hMne]; exact mul_pos hMpos (by linarith)
    obtain ⟨p, hp⟩ := uni5_pure
      (fun i : ZMod 5 => zl V v1 v2 (x ((![0, 2, 5, 3, 6] : ZMod 5 → Fin 7) i)))
      o06 o20 (fun e => absurd (hzinj _ _ e) (by decide)) (fun e => absurd (hzinj _ _ e) (by decide))
      hLz
    refine ⟨p, fun i hi => ?_⟩
    rcases hp i hi with h' | h'
    · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h')
    · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h')
  · exfalso
    exact hN6ne (zv_zero hd h.1 h.2.1 h.2.2)



/-- **Partial `g13b1_N8_neg`.** On `G13Hyp ∧ G13b1`, `N8.V012 ≤ 0` (the strict `N8.V012 < 0` of A368 needs the
`N8.V012 = 0` sub-case, see REPORT). -/
theorem g13b1_N8_le (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hh : G13Hyp x F s t) (hb : G13b1 x F) :
    ⟪F.N 8, V012 x⟫ ≤ 0 := by
  by_contra h
  push Not at h
  have hR : ¬ IsRupert (univ.image x) := fun h' => hh.1.2.2.2.2.2.2.2 (Or.inl h')
  exact hR (case1_pos F hh.1 hb h)

end Minimality.G13TieProof
