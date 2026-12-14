module

public import Minimality.G10Core1
public import Minimality.W7Line
public import Minimality.W7Mid
public import Minimality.W6Views

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G10Core2: formalization of Carbon A381 (hand) -- `G1FailN4` replaced by the view `w7(min(t4, t6))`
on circle 236, the [GRAND-MIRACLE-W7] and [MIRACLE-U8-Q-GT-E].

Scratch file (module).
-/

namespace Minimality.G10Core2

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.W7Line Minimality.W6Circle
  Minimality.W6Views Minimality.G10DUWire Minimality.G10Core1

open Minimality.RimBridge24

variable {x : Fin 7 → ℝ³}

/-! ### 1. `w6(0) = p * w7(t6)` and `N4 . w6(0) <= 0 <-> t4 <= t6` -/

theorem w6_zero_eq_p_w7 (F : S0xFac 9 s0x_S24 x) : w6 x 0 = Yf x 3 0 • w7 x (t6 x) := by
  rw [w6_zero_eq']; exact x3_sub_x2 F

theorem n4_w6_zero_eq_w7 (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 4, w6 x 0⟫ = Yf x 3 0 * ⟪F.N 4, w7 x (t6 x)⟫ := by
  rw [w6_zero_eq_p_w7 F, real_inner_smul_right]

theorem n4_w6_zero_pos_iff_t (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    0 < ⟪F.N 4, w6 x 0⟫ ↔ t6 x < t4 x := by
  have hp := yf3_0_pos' F
  have hk : 0 < -F.f 4 (x 1) := neg_pos.2 (F.neg 4 1 (by decide))
  have h4 : (0 : ℝ) < 1 + omega4 x := by linarith [hC.2.1]
  have hK : 0 < Yf x 3 0 * ((-F.f 4 (x 1)) * (1 + omega4 x)) := mul_pos hp (mul_pos hk h4)
  rw [n4_w6_zero_eq_w7 F, w7_f4_eq F hC]
  have e : Yf x 3 0 * ((-F.f 4 (x 1)) * (1 + omega4 x) * (t4 x - t6 x)) =
      (Yf x 3 0 * ((-F.f 4 (x 1)) * (1 + omega4 x))) * (t4 x - t6 x) := by ring
  rw [e, mul_pos_iff_of_pos_left hK]
  constructor <;> intro h <;> linarith

theorem n4_w6_zero_nonpos_iff_t (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    ⟪F.N 4, w6 x 0⟫ ≤ 0 ↔ t4 x ≤ t6 x := by
  rw [← not_lt, ← not_lt, n4_w6_zero_pos_iff_t F hC]

/-! ### 2. [GRAND-MIRACLE-W7] -/

/-- Pure real core: `T0 + t T1 + (o3 - t) T2 > 0` for every `t` in `[0, o3]`. -/
theorem gm7_real {A B A' B' o3 t T0 T1 T2 P P' : ℝ} (hB : 0 < B) (hB' : 0 < B') (ho : 0 < o3)
    (hbox : B ≤ o3 * A) (hbox' : B' ≤ o3 * A') (ht0 : 0 ≤ t) (ht1 : t ≤ o3) (hT0 : T0 ≤ 0)
    (hP : A * T0 + B * T1 = P) (hP' : A' * T0 + B' * T2 = P') (hPp : 0 < P) (hPp' : 0 < P') :
    0 < T0 + t * T1 + (o3 - t) * T2 := by
  have hK : B * B' - t * B' * A - (o3 - t) * B * A' ≤ 0 := by
    have h1 : 0 ≤ t * B' * (o3 * A - B) := mul_nonneg (mul_nonneg ht0 hB'.le) (by linarith)
    have h2 : 0 ≤ (o3 - t) * B * (o3 * A' - B') :=
      mul_nonneg (mul_nonneg (by linarith) hB.le) (by linarith)
    have e : o3 * (B * B' - t * B' * A - (o3 - t) * B * A') =
        -(t * B' * (o3 * A - B)) - ((o3 - t) * B * (o3 * A' - B')) := by ring
    by_contra h; push Not at h
    nlinarith [mul_pos ho h]
  have hG : B * B' * (T0 + t * T1 + (o3 - t) * T2) =
      t * B' * P + (o3 - t) * B * P' + T0 * (B * B' - t * B' * A - (o3 - t) * B * A') := by
    linear_combination (t * B') * hP + ((o3 - t) * B) * hP'
  have hs : 0 < t * B' * P + (o3 - t) * B * P' := by
    rcases eq_or_lt_of_le ht0 with h | h
    · subst h
      have : 0 < (o3 - 0) * B * P' := mul_pos (mul_pos (by linarith) hB) hPp'
      linarith
    · have a1 : 0 < t * B' * P := mul_pos (mul_pos h hB') hPp
      have a2 : 0 ≤ (o3 - t) * B * P' := mul_nonneg (mul_nonneg (by linarith) hB.le) hPp'.le
      linarith
  have hpos : 0 < B * B' * (T0 + t * T1 + (o3 - t) * T2) := by
    rw [hG]
    have a3 : 0 ≤ T0 * (B * B' - t * B' * A - (o3 - t) * B * A') :=
      mul_nonneg_of_nonpos_of_nonpos hT0 hK
    linarith
  exact (mul_pos_iff_of_pos_left (mul_pos hB hB')).1 hpos

/-- `C(t) >= 0`, pure real form. -/
theorem w7_C_nonneg {A B A' B' o3 t : ℝ} (hB : 0 < B) (hB' : 0 < B') (ho : 0 < o3)
    (hbox : B ≤ o3 * A) (hbox' : B' ≤ o3 * A') (ht0 : 0 ≤ t) (ht1 : t ≤ o3) :
    0 ≤ t * (A / B) + (o3 - t) * (A' / B') - 1 := by
  have h1 : 1 / o3 ≤ A / B := by rw [div_le_div_iff₀ ho hB]; linarith
  have h2 : 1 / o3 ≤ A' / B' := by rw [div_le_div_iff₀ ho hB']; linarith
  have e : t * (1 / o3) + (o3 - t) * (1 / o3) = 1 := by field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left h1 ht0, mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 ht1)]

/-- The three-term decomposition of `w7(t)` (A381, [GRAND-MIRACLE-W7]):
`w7(t) = (t/B) V012 + ((o3 - t)/B') V016 - C(t) E0`. -/
theorem w7_decomp (t : ℝ) (hB : Gm x 0 0 - Gm x 0 1 ≠ 0) (hB' : Gm x 0 0 - Gm x 0 2 ≠ 0) :
    w7 x t = (t / (Gm x 0 0 - Gm x 0 1)) • V012 x +
      ((omega3 x - t) / (Gm x 0 0 - Gm x 0 2)) • V012 (x ∘ pi24) -
      (t * ((Gm x 1 1 - Gm x 0 1) / (Gm x 0 0 - Gm x 0 1)) +
        (omega3 x - t) * ((Gm x 2 2 - Gm x 0 2) / (Gm x 0 0 - Gm x 0 2)) - 1) • (x 0 - x 1) := by
  have hV : V012 x = (Gm x 1 1 - Gm x 0 1) • (x 0 - x 1) + (Gm x 0 0 - Gm x 0 1) • (x 2 - x 1) :=
    V012_eq x
  have hV' : V012 (x ∘ pi24) =
      (Gm x 2 2 - Gm x 0 2) • (x 0 - x 1) + (Gm x 0 0 - Gm x 0 2) • (x 6 - x 1) := by
    rw [V012_eq]; rfl
  rw [hV, hV']
  unfold w7
  ext k
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp
  ring

/-- **[GRAND-MIRACLE-W7].** On `BoxL1 /\ BoxR1`, `d <= 1`, `h012 x 5 > 1`, `h012 (x o pi24) 4 > 1`:
`z0(w7(t)) < z5(w7(t))` for every `t` in `[0, o3]` (no `q > 1`, no `U8Signs`, no `Alt62`). -/
theorem grand_miracle_w7 (F : S0xFac 9 s0x_S24 x) {s τ : ℝ} (hCR : CoreRestDomain x F s τ)
    (hR : ¬ IsRupert (univ.image x)) (hL1 : BoxL1 x F) (hR1 : BoxR1 x F)
    (hd : Yf x 5 0 ≤ 1) (h5 : 1 < h012 x 5) (h5' : 1 < h012 (x ∘ pi24) 4)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ omega3 x) : zt x t 0 < zt x t 5 := by
  have hCR' := G13Assembly2.coreRest_mirror hCR hR
  have hO := hCR.1
  have hO' := hCR'.1
  have B0 := Minimality.G13TieCProof.base_of_ob1 F hO
  have B1 := Minimality.G13TieCProof.base_of_ob1 (sym24 F) hO'
  obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO
  obtain ⟨hA', hB', -, -⟩ := v012_pos_of_ob1 (sym24 F) hO'
  have hbox := box_n7 F hL1.2
  have hbox'' := box_n7 (sym24 F) (show ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫ ≤ 0 from hR1.2)
  have ho3' : omega3 (x ∘ pi24) = omega3 x := omega3_comp_pi24 x
  rw [ho3'] at hbox''
  have e11 : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := rfl
  have e01 : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := rfl
  have e00 : Gm (x ∘ pi24) 0 0 = Gm x 0 0 := rfl
  have hA'' : 0 < Gm x 2 2 - Gm x 0 2 := hA'
  have hB'' : 0 < Gm x 0 0 - Gm x 0 2 := hB'
  rw [e11, e01, e00] at hbox''
  have ho : 0 < omega3 x := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hc hA.le]
  have hP : 0 < ⟪x 5 - x 0, V012 x⟫ := inner_V012_pos B0.hMpos B0.hh0 h5
  have hP' : 0 < ⟪x 5 - x 0, V012 (x ∘ pi24)⟫ :=
    inner_V012_pos (x := x ∘ pi24) B1.hMpos B1.hh0 (i := 4) h5'
  have hV : V012 x = (Gm x 1 1 - Gm x 0 1) • (x 0 - x 1) + (Gm x 0 0 - Gm x 0 1) • (x 2 - x 1) :=
    V012_eq x
  have hV' : V012 (x ∘ pi24) =
      (Gm x 2 2 - Gm x 0 2) • (x 0 - x 1) + (Gm x 0 0 - Gm x 0 2) • (x 6 - x 1) := by
    rw [V012_eq]; rfl
  have hS : x 5 - x 0 = (Yf x 5 0 - 1) • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) +
      Yf x 5 2 • (x 6 - x 1) := by
    have h5v := frame_vec F 5
    have : x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
    rw [this, h5v]; module
  have hT0 : ⟪x 5 - x 0, x 0 - x 1⟫ ≤ 0 := by
    rw [hS]
    simp only [inner_add_left, real_inner_smul_left]
    have h01 := hO.1
    have h02 := hO.2.1
    have c1 := real_inner_comm (x 0 - x 1) (x 2 - x 1)
    have c2 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
    have e1 := yf5_1_pos' F
    have e2 := yf5_2_pos' F
    have g0 : 0 ≤ ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_nonneg
    rw [c1, c2]
    nlinarith [mul_nonneg e1.le (neg_nonneg.2 h01), mul_nonneg e2.le (neg_nonneg.2 h02),
      mul_nonneg (sub_nonneg.2 hd) g0]
  have hcore := gm7_real (A := Gm x 1 1 - Gm x 0 1) (B := Gm x 0 0 - Gm x 0 1)
    (A' := Gm x 2 2 - Gm x 0 2) (B' := Gm x 0 0 - Gm x 0 2) (o3 := omega3 x) (t := t)
    (T0 := ⟪x 5 - x 0, x 0 - x 1⟫) (T1 := ⟪x 5 - x 0, x 2 - x 1⟫) (T2 := ⟪x 5 - x 0, x 6 - x 1⟫)
    (P := ⟪x 5 - x 0, V012 x⟫) (P' := ⟪x 5 - x 0, V012 (x ∘ pi24)⟫)
    hB hB'' ho hbox hbox'' ht0 ht1 hT0
    (by rw [hV, inner_add_right, real_inner_smul_right, real_inner_smul_right])
    (by rw [hV', inner_add_right, real_inner_smul_right, real_inner_smul_right]) hP hP'
  have hz : zt x t 5 - zt x t 0 = ⟪x 5 - x 0, w7 x t⟫ := by
    unfold zt; rw [← inner_sub_left]; congr 1; abel
  have : zt x t 5 - zt x t 0 = ⟪x 5 - x 0, x 0 - x 1⟫ + t * ⟪x 5 - x 0, x 2 - x 1⟫ +
      (omega3 x - t) * ⟪x 5 - x 0, x 6 - x 1⟫ := by
    rw [hz]; simp only [w7, inner_add_right, real_inner_smul_right]
  linarith

private theorem det3_rev' (p q : ℝ³) (u v : ℝ³) :
    Minimality.det3 (p - q) u v = -Minimality.det3 (q - p) u v := by
  rw [← neg_sub q p, det3_neg_left]

macro "edgeTac2 " E:term : tactic => `(tactic|
  first
  | linarith [$E]
  | (rw [det3_perm23]; linarith [$E])
  | (rw [det3_rev']; linarith [$E])
  | (rw [det3_rev', det3_perm23]; linarith [$E]))

/-! ### 3. The rim `0-5-3-6` at the lex view `(w7 t, eps (E1 - E2), -(E1 + E2))`, `eps < 0` -/

private theorem r0536_inj : Function.Injective (![0, 5, 3, 6] : ZMod 4 → Fin 7) := by decide

theorem lexdn_le (a b c : ℝ) (h : a < 0 ∨ (a = 0 ∧ b < 0)) : LexPos3 (-a) (-b) (-c) := by
  rcases h with h | ⟨h0, h1⟩
  · exact Or.inl (neg_pos.2 h)
  · exact Or.inr ⟨by rw [h0]; simp, Or.inl (neg_pos.2 h1)⟩

theorem lexup_le (a b c : ℝ) (h : 0 < a ∨ (a = 0 ∧ 0 < b)) : LexPos3 a b c := by
  rcases h with h | ⟨h0, h1⟩
  · exact Or.inl h
  · exact Or.inr ⟨h0, Or.inl h1⟩

theorem v1_inner (F : S0xFac 9 s0x_S24 x) (k : Fin 9) (ε : ℝ) :
    ⟪F.N k, w7v1 x ε⟫ = ε * (F.f k (x 2) - F.f k (x 6)) := by
  rw [w7v1, real_inner_smul_right, F.inner_sub]

theorem zt_le_of_zlw2_lt {ε t : ℝ} {i j : Fin 7} (h : zlw2 x ε t i < zlw2 x ε t j) :
    zt x t i ≤ zt x t j := by
  by_contra hc; push Not at hc
  exact absurd (zlw2_lt_of_zt_lt ε t hc) (not_lt.2 h.le)

/-- Rim bridge `0-5-3-6` at `w7(t)`, `0 < t <= min(t4, t6)`: facets `025`, `235`, `046` that are edge-on are
tilted by level 1 (`eps < 0`), `236` by level 2.  Hypotheses: `N3 > 0` and `z0 < z5` at `t`; conclusion
Rupert unless the weak pattern II (`z3 <= z5` and `z3 <= z6`). -/
theorem isRupert_rim0536_w7 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε t : ℝ} (hε : ε < 0)
    (ht0 : 0 < t) (ht4 : t ≤ t4 x) (ht6 : t ≤ t6 x) (hN3 : 0 < ⟪F.N 3, w7 x t⟫)
    (h05 : zt x t 0 < zt x t 5) (hII : ¬ (zt x t 3 ≤ zt x t 5 ∧ zt x t 3 ≤ zt x t 6)) :
    IsRupert (univ.image x) := by
  have ht2 : t ≤ t2 x := le_trans ht4 (t4_le_t2 hC)
  have ht8 : t < t8 x := lt_of_le_of_lt ht6 (t6_lt_t8 F)
  have hN8 : 0 < ⟪F.N 8, w7 x t⟫ := w7_f8_pos F ht8
  have hN1 : ⟪F.N 1, w7 x t⟫ < 0 := w7_f1_neg F ht0
  have hN2 : LexPos3 (-⟪F.N 2, w7 x t⟫) (-⟪F.N 2, w7v1 x ε⟫) (-⟪F.N 2, -(w7v2 x)⟫) := by
    rcases lt_or_eq_of_le ht2 with h | h
    · exact lexdn_gen F _ _ _ (w7_f2_neg F hC h)
    · apply lexdn_le; right
      refine ⟨by rw [h]; exact w7_f2_t2 F hC, ?_⟩
      rw [v1_inner, F.zero 2 2 (by decide)]
      have := F.neg 2 6 (by decide)
      nlinarith
  have hN6 : LexPos3 (-⟪F.N 6, w7 x t⟫) (-⟪F.N 6, w7v1 x ε⟫) (-⟪F.N 6, -(w7v2 x)⟫) := by
    rcases lt_or_eq_of_le ht6 with h | h
    · exact lexdn_gen F _ _ _ (w7_f6_neg F h)
    · apply lexdn_le; right
      refine ⟨by rw [w7_f6, h]; ring, ?_⟩
      rw [v1_inner, F.zero 6 2 (by decide)]
      have := F.neg 6 6 (by decide)
      nlinarith
  have hN4 : LexPos3 ⟪F.N 4, w7 x t⟫ ⟪F.N 4, w7v1 x ε⟫ ⟪F.N 4, -(w7v2 x)⟫ := by
    rcases lt_or_eq_of_le ht4 with h | h
    · exact lexup_gen F _ _ _ (w7_f4_pos F hC h)
    · apply lexup_le; right
      refine ⟨by rw [h]; exact w7_f4_t4 F hC, ?_⟩
      rw [v1_inner, F.zero 4 6 (by decide)]
      have := F.neg 4 2 (by decide)
      nlinarith
  refine rimAny F (w7 x t) (w7v1 x ε) (-(w7v2 x)) (w7_ne_zero F hN3) (by decide : 3 ≤ 4)
    ![0, 5, 3, 6] r0536_inj ![2, 6, 7, 1] ![3, 3, 8, 4]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
    (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · show (orientSign x) * Minimality.det3 (x 5 - x 0) (F.N 2) (F.N 3) < 0
      edgeTac2 (edge05_23 F)
    · show (orientSign x) * Minimality.det3 (x 3 - x 5) (F.N 6) (F.N 3) < 0
      edgeTac2 (edge35_36 F)
    · show (orientSign x) * Minimality.det3 (x 6 - x 3) (F.N 7) (F.N 8) < 0
      edgeTac2 (edge36_78 F)
    · show (orientSign x) * Minimality.det3 (x 0 - x 6) (F.N 1) (F.N 4) < 0
      edgeTac2 (edge06_14 F)
  · intro i; fin_cases i
    · exact hN2
    · exact hN6
    · exact lexdn_n7n F ε t
    · exact lexdn_gen F _ _ _ hN1
  · intro i; fin_cases i
    · exact lexup_gen F _ _ _ hN3
    · exact lexup_gen F _ _ _ hN3
    · exact lexup_gen F _ _ _ hN8
    · exact hN4
  · set f : ZMod 4 → Lex (ℝ × Lex (ℝ × ℝ)) :=
      fun i => zlw2 x ε t ((![0, 5, 3, 6] : ZMod 4 → Fin 7) i) with hf
    have hinj : Function.Injective f := fun i j hij => by
      by_contra hne
      exact zlw2_ne F hε.ne t (fun h => hne (r0536_inj h)) hij
    have hn : NoTwoMaxC f := by
      apply noTwoMaxC4
      rintro (⟨a1, a2, a3, a4⟩ | ⟨b1, b2, b3, b4⟩)
      · have a2' : zlw2 x ε t 5 < zlw2 x ε t 0 := a2
        exact absurd (zlw2_lt_of_zt_lt ε t h05) (not_lt.2 a2'.le)
      · have b2' : zlw2 x ε t 3 < zlw2 x ε t 5 := b2
        have b4' : zlw2 x ε t 3 < zlw2 x ε t 6 := b4
        exact hII ⟨zt_le_of_zlw2_lt b2', zt_le_of_zlw2_lt b4'⟩
    obtain ⟨p, hp⟩ := uni_of_noTwoMax (by decide) f hinj hn
    refine ⟨p, fun i hi => ?_⟩
    rcases hp i hi with h | h
    · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h)
    · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h)

/-! ### 4. `t* = min(t4, t6)`, pattern II, and the dispatch -/

/-- `t* = min (t4, t6)`. -/
noncomputable def tstar (x : Fin 7 → ℝ³) : ℝ := min (t4 x) (t6 x)

/-- Pattern II at `w7(t*)` (A381; verbatim, strict). -/
def PatII7 (x : Fin 7 → ℝ³) : Prop :=
  zt x (tstar x) 3 < zt x (tstar x) 5 ∧ zt x (tstar x) 3 < zt x (tstar x) 6

/-- Weak pattern II at `w7(t*)` (what the lex-tilted rim actually produces; equals `PatII7` without level-0
ties `z3 = z5` or `z3 = z6`). -/
def PatII7w (x : Fin 7 → ℝ³) : Prop :=
  zt x (tstar x) 3 ≤ zt x (tstar x) 5 ∧ zt x (tstar x) 3 ≤ zt x (tstar x) 6

theorem patII7_of_w (h : PatII7w x) (h5 : zt x (tstar x) 3 ≠ zt x (tstar x) 5)
    (h6 : zt x (tstar x) 3 ≠ zt x (tstar x) 6) : PatII7 x :=
  ⟨lt_of_le_of_ne h.1 h5, lt_of_le_of_ne h.2 h6⟩

theorem patII7w_of_strict (h : PatII7 x) : PatII7w x := ⟨h.1.le, h.2.le⟩

theorem t6_pos (F : S0xFac 9 s0x_S24 x) (hq : 1 < Yf x 3 1) : 0 < t6 x :=
  div_pos (by linarith) (yf3_0_pos' F)

theorem tstar_pos (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hq : 1 < Yf x 3 1) : 0 < tstar x :=
  lt_min (t4_pos hC) (t6_pos F hq)

theorem tstar_le_o3 (hC : CbarIn x) : tstar x ≤ omega3 x :=
  le_trans (min_le_left _ _) (le_trans (t4_le_t2 hC) (t2_lt_o3 hC).le)

/-- **Dispatch at `t*`.**  With `q > 1`, `z0 < z5` at `w7(t*)` and `N3 > 0` at `w7(t4)` when `t4 < t6`
(automatic when `t6 <= t4`): Rupert or weak pattern II at `w7(t*)`.  No `U8Signs`, `Alt62`, `G1FailN4`. -/
theorem isRupert_or_patII7 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hq : 1 < Yf x 3 1)
    (hz : zt x (tstar x) 0 < zt x (tstar x) 5)
    (hN3 : t4 x < t6 x → 0 < ⟪F.N 3, w7 x (t4 x)⟫) :
    IsRupert (univ.image x) ∨ PatII7w x := by
  by_cases hII : PatII7w x
  · exact Or.inr hII
  · left
    have hN3' : 0 < ⟪F.N 3, w7 x (tstar x)⟫ := by
      rcases le_or_gt (t6 x) (t4 x) with h | h
      · have e : tstar x = t6 x := min_eq_right h
        rw [e]; exact w7_f3_pos F le_rfl (t6_lt_t8 F).le
      · have e : tstar x = t4 x := min_eq_left h.le
        rw [e]; exact hN3 h
    exact isRupert_rim0536_w7 F hC (ε := -1) (by norm_num) (tstar_pos F hC hq)
      (min_le_left _ _) (min_le_right _ _) hN3' hz hII

/-! ### 5. `N3 . w7(t4)` in frame coordinates (correction to A381: `N3 > 0` is NOT free for `t4 < t6`) -/

theorem n3_t4_real {h f2 f6 a b c o3 o4 T : ℝ} (hT : T * (1 + o4) = 1 + o3)
    (ho4 : o4 * b = a + c - 1) (R4 : h = a * h + b * (f2 + h) + c * (f6 + h)) :
    (h + T * (f2 + h) + (o3 - T) * (f6 + h)) * (a + b + c - 1) =
      -f6 * (b + c + o3 * (1 - a)) := by
  linear_combination (((1 + o3) * h + o3 * f6) - (h + T * (f2 + h) + (o3 - T) * (f6 + h))) * ho4
    - (1 + o3) * R4 + b * (f2 - f6) * hT

/-- `N3 . w7(t4) * (a4 + b4 + c4 - 1) = -f3(x6) * (b4 + c4 + o3 (1 - a4))`. -/
theorem n3_w7_t4_mul (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    ⟪F.N 3, w7 x (t4 x)⟫ * (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1) =
      -F.f 3 (x 6) * (Yf x 4 1 + Yf x 4 2 + omega3 x * (1 - Yf x 4 0)) := by
  have h4 : (0 : ℝ) < 1 + omega4 x := by linarith [hC.2.1]
  have hT : t4 x * (1 + omega4 x) = 1 + omega3 x := by unfold t4; field_simp
  have ho4 : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := ViewA.omega4_mul_b F
  have hv := congrArg (fun v => ⟪F.N 3, v⟫) (frame_vec F 4)
  simp only [F.inner_sub, inner_add_right, real_inner_smul_right] at hv
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at hv
  have hw : ⟪F.N 3, w7 x (t4 x)⟫ =
      (0 - F.f 3 (x 1)) + t4 x * (F.f 3 (x 2) - F.f 3 (x 1)) +
        (omega3 x - t4 x) * (F.f 3 (x 6) - F.f 3 (x 1)) := by
    simp [w7, inner_add_right, real_inner_smul_right, F.inner_sub, F.zero 3 0 (by decide)]
  rw [hw]
  have R4 : (0 - F.f 3 (x 1)) = Yf x 4 0 * (0 - F.f 3 (x 1)) +
      Yf x 4 1 * (F.f 3 (x 2) + (0 - F.f 3 (x 1))) +
      Yf x 4 2 * (F.f 3 (x 6) + (0 - F.f 3 (x 1))) := by linarith [hv]
  have key := n3_t4_real (h := 0 - F.f 3 (x 1)) (f2 := F.f 3 (x 2)) (f6 := F.f 3 (x 6)) hT ho4 R4
  linear_combination key


/-- `N3 . w7(t4) > 0 <-> b4 + c4 + o3 (1 - a4) > 0` (frame coordinates of `x4`). -/
theorem n3_w7_t4_pos_iff (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    0 < ⟪F.N 3, w7 x (t4 x)⟫ ↔ 0 < Yf x 4 1 + Yf x 4 2 + omega3 x * (1 - Yf x 4 0) := by
  have hb : 0 < Yf x 4 1 := ViewA.b4_pos F
  have ho4 : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := ViewA.omega4_mul_b F
  have hS : 0 < Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1 := by nlinarith [hC.2.1]
  have h6 : 0 < -F.f 3 (x 6) := neg_pos.2 (F.neg 3 6 (by decide))
  have hm := n3_w7_t4_mul F hC
  constructor
  · intro h
    have : 0 < -F.f 3 (x 6) * (Yf x 4 1 + Yf x 4 2 + omega3 x * (1 - Yf x 4 0)) := by
      rw [← hm]; exact mul_pos h hS
    exact (mul_pos_iff_of_pos_left h6).1 this
  · intro h
    have : 0 < ⟪F.N 3, w7 x (t4 x)⟫ * (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1) := by
      rw [hm]; exact mul_pos h6 h
    exact (mul_pos_iff_of_pos_right hS).1 this

/-! ### 6. [MIRACLE-U8-Q-GT-E] -/

/-- **[MIRACLE-U8-Q-GT-E].**  `U8Signs` and `q > 1` give `e < q` and `f < r` (indeed `f < u f < r`). -/
theorem miracle_u8_q_gt_e (F : S0xFac 9 s0x_S24 x) {u : ℝ} (hU : U8Signs F u)
    (hq : 1 < Yf x 3 1) : Yf x 5 1 < Yf x 3 1 ∧ Yf x 5 2 < Yf x 3 2 := by
  obtain ⟨hu, -, hN0, hN1, -⟩ := hU
  have h0 := (n0_w6_neg_iff F u).1 hN0
  have h1 := (n1_w6_neg_iff F u).1 hN1
  have hf := yf5_2_pos' F
  refine ⟨?_, ?_⟩
  · rcases le_or_gt (Yf x 5 1) 1 with h | h
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hu.le) (sub_nonneg.2 h.le)]
  · nlinarith [mul_pos (sub_pos.2 hu) hf]

/-! ### 7. The cell theorems -/

/-- **CELL THEOREM (A381).**  First disjunct of `G10DUCore` (`S5_num > 0`), `q > 1`, `d <= 1`; no `U8Signs`,
no `G1FailN4`, no injectivity hypothesis: Rupert or (weak) pattern II at `w7(t*)`.  The only extra input
is `N3 > 0` at `w7(t4)` when `t4 < t6` (see `n3_w7_t4_pos_iff`). -/
theorem cell_w7_star (hC : G10DUCornerL) (F : S0xFac 9 s0x_S24 x) {s τ : ℝ}
    (hCR : CoreRestDomain x F s τ) (hL : BoxL1a x F) (hR : BoxR1a x F)
    (hS5 : 0 < Minimality.ChainTails3.S5_num x) (hq : 1 < Yf x 3 1) (hd : Yf x 5 0 ≤ 1)
    (hN3 : t4 x < t6 x → 0 < ⟪F.N 3, w7 x (t4 x)⟫) :
    IsRupert (univ.image x) ∨ PatII7w x := by
  by_cases hnot : IsRupert (univ.image x)
  · exact Or.inl hnot
  · have hCb : CbarIn x := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
    have h5 := h5_of_S5 F (Minimality.G13TieCProof.base_of_ob1 F hCR.1).hMpos hS5
    have h5' := h5'_of_cornerL hC hCR hnot hR
    have hz := grand_miracle_w7 F hCR hnot hL.1 (show BoxR1 x F from hR.1) hd h5 h5'
      (tstar_pos F hCb hq).le (tstar_le_o3 hCb)
    exact isRupert_or_patII7 F hCb hq hz hN3

/-- The same with `G1` (view `u8`) as a second view: Rupert, or pattern II at `w7(t*)` together with
the `(2, 6)` alternation at `u8`. -/
theorem cell_w7_star_g1 (hC : G10DUCornerL) (F : S0xFac 9 s0x_S24 x) {s τ : ℝ}
    (hCR : CoreRestDomain x F s τ) (hL : BoxL1a x F) (hR : BoxR1a x F)
    (hS5 : 0 < Minimality.ChainTails3.S5_num x) {u : ℝ} (hU : U8Signs F u)
    (hq : 1 < Yf x 3 1) (hd : Yf x 5 0 ≤ 1) (hN3 : t4 x < t6 x → 0 < ⟪F.N 3, w7 x (t4 x)⟫)
    (hinj8 : Function.Injective
      (fun i : ZMod 4 => zv x u ((![1, 6, 3, 2] : ZMod 4 → Fin 7) i))) :
    IsRupert (univ.image x) ∨ (PatII7w x ∧ Alt62 x u) := by
  by_cases hA : Alt62 x u
  · rcases cell_w7_star hC F hCR hL hR hS5 hq hd hN3 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hA⟩
  · obtain ⟨hu, hN8, hN0, hN1, hN5⟩ := hU
    exact Or.inl (isRupert_G1_of_not_alt62 F hCR.1 u hu hN8 hN0 hN1 hN5 hinj8 hA)

end Minimality.G10Core2
