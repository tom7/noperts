module

public import Minimality.ChainTails17
public import Minimality.EdgeOrient24

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# ChainTails18 — Final `¬S₂` wiring (`EdgeOrient24` + `N₆.V012 = 0` tie-break) & `S₂` `V1` sub-branch (`HT270`)

1. **`Rim02534Orient` from `EdgeOrient24` (`rim02534Orient_of_edgeOrient24`):**
   Discharges all 4 remaining edge orientations of `0-2-5-3-4` (`edge25_26`, `edge35_36`, `rim0234Orient34`).
2. **`N₆.V012 = 0` tie-break (`v2_f6_lexPos3_of_nonneg`):**
   On `0234`, facet `6` is on the `+` side (`b 1 = 6`). Since `v₁ = c₁ • (x 2 - x 0)` (`c₁ > 0`)
   and `⟪F.N 6, x 2 - x 0⟫ = -F.f 6 (x 0) > 0`, `0 ≤ ⟪F.N 6, V012 x⟫` already gives
   `LexPos3 ⟪F.N 6, u₀⟫ ⟪F.N 6, v₁⟫ ⟪F.N 6, v₂⟫` (including `N₆.V012 = 0`).
3. **`g10du_closed_of_not_S2_final`:**
   Single theorem closing `¬S₂` modulo only the two Carbon `Prop`s (`⟪F.N 7, V012 x⟫ < 0`,
   `Z4LtZ3WhenZ5Z0LeZ4 x`) and `Z5GtZ2WhenN6Neg x F` (`⟪F.N 6, V012 x⟫ < 0 → 0 < ⟪x 5 - x 2, V012 x⟫`).
-/

namespace Minimality.ChainTails18

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.CircleViews2 Minimality.ChainTails14 Minimality.ChainTails15
  Minimality.ChainTails16 Minimality.ChainTails17 Minimality.EdgeOrient24

/-! ### 1. `Rim02534Orient` from `EdgeOrient24` -/

/-- `Rim02534Orient` discharged verbatim from `EdgeOrient24` (`edge25_26`, `edge35_36`, `rim0234Orient34`). -/
public theorem rim02534Orient_of_edgeOrient24 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Rim02534Orient x F := by
  have h34 := rim0234Orient34 F
  unfold Rim0234Orient34 at h34
  refine ⟨?_, ?_, h34.1, h34.2⟩
  · have h := edge25_26 F
    have hd : Minimality.det3 (x 5 - x 2) (F.N 6) (F.N 2) =
        -Minimality.det3 (x 5 - x 2) (F.N 2) (F.N 6) := by
      simp only [Minimality.det3_expand]; ring
    rw [hd]; linarith
  · have h := edge35_36 F
    have hd : Minimality.det3 (x 3 - x 5) (F.N 6) (F.N 3) =
        Minimality.det3 (x 5 - x 3) (F.N 3) (F.N 6) := by
      simp only [Minimality.det3_expand, PiLp.sub_apply]; ring
    rw [hd]; exact h

/-! ### 2. `N₆.V012 = 0` tie-break on `0234` & `g10du_closed_of_not_S2_final` -/

/-- `0 ≤ ⟪F.N 6, V012 x⟫` already gives `LexPos3` for `⟪F.N 6, ·⟫` at `(u₀, v₁, v₂)`
(tie at `N₆.V012 = 0` resolved at `v₁ = c₁ • (x 2 - x 0)` since `2 ∈ S 6, 0 ∉ S 6`). -/
public theorem v2_f6_lexPos3_of_nonneg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hOB : OB1 x)
    (hf6 : 0 ≤ ⟪F.N 6, V012 x⟫) :
    let u₀ := orientSign x • Minimality.cross (F.N 0) (x 2 - x 0)
    let v₁ := Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0)
    let v₂ := -(F.N 0)
    LexPos3 ⟪F.N 6, u₀⟫ ⟪F.N 6, v₁⟫ ⟪F.N 6, v₂⟫ := by
  intro u₀ v₁ v₂
  obtain ⟨c, hc0, hu⟩ := v2_u0_pos_smul_V012 F hOB
  rcases eq_or_lt_of_le hf6 with h6z | h6gt
  · obtain ⟨c₁, hc1, hv1⟩ := v2_v1_pos_smul_x20 F
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · dsimp [u₀]; rw [hu, real_inner_smul_right, ← h6z, mul_zero]
    · dsimp [v₁]; rw [hv1, real_inner_smul_right, F.inner_sub, F.zero 6 2 (by decide), zero_sub]
      exact mul_pos hc1 (neg_pos.mpr (F.neg 6 0 (by decide)))
  · refine Or.inl ?_
    dsimp [u₀]; rw [hu, real_inner_smul_right]
    exact mul_pos hc0 h6gt

/-- `0 < ⟪x 5 - x 2, V012 x⟫` on the `⟪F.N 6, V012 x⟫ < 0` branch. -/
public def Z5GtZ2WhenN6Neg (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 6, V012 x⟫ < 0 → 0 < ⟪x 5 - x 2, V012 x⟫

private theorem r0432_a_mem' : ∀ i : ZMod 4,
    (![0, 4, 3, 2] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i) ∧
    (![0, 4, 3, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈ s0x_S24 ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem r0432_b_mem' : ∀ i : ZMod 4,
    (![0, 4, 3, 2] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i) ∧
    (![0, 4, 3, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈ s0x_S24 ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem r0234_a_mem' : ∀ i : ZMod 4,
    (![0, 2, 3, 4] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i) ∧
    (![0, 2, 3, 4] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈ s0x_S24 ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem r0234_b_mem' : ∀ i : ZMod 4,
    (![0, 2, 3, 4] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i) ∧
    (![0, 2, 3, 4] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈ s0x_S24 ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

/-- **Final `¬S₂` theorem (`g10du_closed_of_not_S2_final`):**
Closes `¬S₂` using `EdgeOrient24`, `v2_f4_lexPos3_of_le`, `v2_f6_lexPos3_of_nonneg`,
and `z4LtZ3OrZ0_of_when`, leaving ONLY the two Carbon `Prop`s (`⟪F.N 7, V012 x⟫ < 0`,
`Z4LtZ3WhenZ5Z0LeZ4 x`) and `Z5GtZ2WhenN6Neg x F`. -/
public theorem g10du_closed_of_not_S2_final {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hst : 1 < s + t) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hOB : OB1 x) (hL1a : BoxL1a x F) (hNotS2 : NotS2_V2 x F)
    (hn7 : ⟪F.N 7, V012 x⟫ < 0) (hZ4W : Z4LtZ3WhenZ5Z0LeZ4 x)
    (hZ52 : Z5GtZ2WhenN6Neg x F) :
    IsRupert (univ.image x) := by
  have hZ4 : Z4LtZ3OrZ0 x := z4LtZ3OrZ0_of_when hst ht hx3 hZ4W
  by_cases hn6 : 0 ≤ ⟪F.N 6, V012 x⟫
  · -- `0 ≤ N₆.V012`: rim `0-2-3-4` (`det > 0`) or `0-4-3-2` (`det < 0`), with `N₆ = 0` tie-broken at `v₁`
    have hE_ne : (frameE x 1 0 2 6).det ≠ 0 := frameE_det_ne_of_fac F
    have h0 := rim0234_edge0_orient F
    have h1 := rim0234_edge1_orient F
    have hO34 := rim0234Orient34 F
    unfold Rim0234Orient34 at hO34
    obtain ⟨c, hc0, hu⟩ := v2_u0_pos_smul_V012 F hOB
    let u₀ := orientSign x • Minimality.cross (F.N 0) (x 2 - x 0)
    let v₁ := Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0)
    let v₂ := -(F.N 0)
    have hu_eq : u₀ = c • V012 x := hu
    have h0_lt_2 : LexPos3 ⟪x 2 - x 0, u₀⟫ ⟪x 2 - x 0, v₁⟫ ⟪x 2 - x 0, v₂⟫ := by
      have h0z : ⟪x 2 - x 0, u₀⟫ = 0 := by
        rw [hu_eq, real_inner_smul_right, v012_x20_eq_zero x, mul_zero]
      exact Or.inr ⟨h0z, Or.inl (v2_v1_x20_pos F)⟩
    have h32_or := lexPos3_x32_or_x23 F
    have hf4_lex := v2_f4_lexPos3_of_le F hOB hL1a.1.1
    have hf6_lex := v2_f6_lexPos3_of_nonneg F hOB hn6
    have h0_lex : LexPos3 (-⟪F.N 0, u₀⟫) (-⟪F.N 0, v₁⟫) (-⟪F.N 0, v₂⟫) := by
      have h0u : -⟪F.N 0, u₀⟫ = 0 := by
        rw [hu_eq, real_inner_smul_right, v012_f0_eq_zero F, mul_zero, neg_zero]
      have h0v1 : -⟪F.N 0, v₁⟫ = 0 := by
        dsimp [v₁]
        have h : ⟪F.N 0, Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0)⟫ = 0 := by
          simp only [Minimality.cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
        rw [h, neg_zero]
      have h0v2 : 0 < -⟪F.N 0, v₂⟫ := by dsimp [v₂]; rw [inner_neg_right, neg_neg]; exact nn24 F 0
      exact Or.inr ⟨h0u, Or.inr ⟨h0v1, h0v2⟩⟩
    rcases lt_or_gt_of_ne hE_ne with hdet_lt | hdet_gt
    · have hos : orientSign x = -1 := by unfold orientSign; simp [not_lt.mpr hdet_lt.le]
      rw [hos] at h0 h1 hO34
      have hrim_rev : ∀ i : ZMod 4, Minimality.det3
          (x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4)) -
           x ((![0, 4, 3, 2] : ZMod 4 → Fin 7) i))
          (F.N ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i))
          (F.N ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i)) < 0 := by
        intro i; fin_cases i
        · change Minimality.det3 (x 4 - x 0) (F.N 4) (F.N 3) < 0
          rw [show x 4 - x 0 = -(x 0 - x 4) by abel]
          have hd : Minimality.det3 (-(x 0 - x 4)) (F.N 4) (F.N 3) =
              -Minimality.det3 (x 0 - x 4) (F.N 4) (F.N 3) := by
            simp only [Minimality.det3_expand, PiLp.neg_apply]; ring
          rw [hd]; linarith [hO34.2]
        · change Minimality.det3 (x 3 - x 4) (F.N 8) (F.N 3) < 0
          rw [show x 3 - x 4 = -(x 4 - x 3) by abel]
          have hd : Minimality.det3 (-(x 4 - x 3)) (F.N 8) (F.N 3) =
              -Minimality.det3 (x 4 - x 3) (F.N 8) (F.N 3) := by
            simp only [Minimality.det3_expand, PiLp.neg_apply]; ring
          rw [hd]; linarith [hO34.1]
        · change Minimality.det3 (x 2 - x 3) (F.N 7) (F.N 6) < 0
          rw [show x 2 - x 3 = -(x 3 - x 2) by abel]
          have hd : Minimality.det3 (-(x 3 - x 2)) (F.N 7) (F.N 6) =
              -Minimality.det3 (x 3 - x 2) (F.N 7) (F.N 6) := by
            simp only [Minimality.det3_expand, PiLp.neg_apply]; ring
          rw [hd]; linarith [h1]
        · change Minimality.det3 (x 0 - x 2) (F.N 0) (F.N 2) < 0
          rw [show x 0 - x 2 = -(x 2 - x 0) by abel]
          have hd : Minimality.det3 (-(x 2 - x 0)) (F.N 0) (F.N 2) =
              -Minimality.det3 (x 2 - x 0) (F.N 0) (F.N 2) := by
            simp only [Minimality.det3_expand, PiLp.neg_apply]; ring
          rw [hd]; linarith [h0]
      have hfaceA_rev : ∀ i : ZMod 4,
          LexPos3 (-⟪F.N ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i), u₀⟫)
                  (-⟪F.N ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i), v₁⟫)
                  (-⟪F.N ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i), v₂⟫) := by
        intro i; fin_cases i
        · exact hf4_lex
        · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hNotS2.2))
        · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hn7))
        · exact h0_lex
      have hfaceB_rev : ∀ i : ZMod 4,
          LexPos3 ⟪F.N ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i), u₀⟫
                  ⟪F.N ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i), v₁⟫
                  ⟪F.N ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i), v₂⟫ := by
        intro i; fin_cases i
        · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hNotS2.1)
        · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hNotS2.1)
        · exact hf6_lex
        · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 (v012_f2_pos F hOB))
      refine isRupert_of_c012_tie_02_mm_oriented F (by decide : 3 ≤ 4) ![0, 4, 3, 2]
        (by decide : Function.Injective (![0, 4, 3, 2] : ZMod 4 → Fin 7))
        ![4, 8, 7, 0] ![3, 3, 6, 2] r0432_a_mem' r0432_b_mem' hrim_rev hfaceA_rev hfaceB_rev ?_
      rcases h32_or with h3_gt_2 | h2_gt_3
      · refine ⟨2, fun i hi => ?_⟩
        fin_cases i
        · refine Or.inl ?_; change LexPos3 ⟪x 2 - x 0, u₀⟫ ⟪x 2 - x 0, v₁⟫ ⟪x 2 - x 0, v₂⟫; exact h0_lt_2
        · rcases hZ4 with hz43 | hz40
          · refine Or.inr (Or.inl ?_); change 0 < ⟪x 3 - x 4, u₀⟫
            rw [show x 3 - x 4 = -(x 4 - x 3) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
            exact mul_pos hc0 (neg_pos.mpr hz43)
          · refine Or.inl (Or.inl ?_); change 0 < ⟪x 0 - x 4, u₀⟫
            rw [show x 0 - x 4 = -(x 4 - x 0) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
            exact mul_pos hc0 (neg_pos.mpr hz40)
        · exact False.elim (hi rfl)
        · refine Or.inl ?_; change LexPos3 ⟪x 3 - x 2, u₀⟫ ⟪x 3 - x 2, v₁⟫ ⟪x 3 - x 2, v₂⟫; exact h3_gt_2
      · refine ⟨3, fun i hi => ?_⟩
        fin_cases i
        · refine Or.inl ?_; change LexPos3 ⟪x 2 - x 0, u₀⟫ ⟪x 2 - x 0, v₁⟫ ⟪x 2 - x 0, v₂⟫; exact h0_lt_2
        · rcases hZ4 with hz43 | hz40
          · refine Or.inr (Or.inl ?_); change 0 < ⟪x 3 - x 4, u₀⟫
            rw [show x 3 - x 4 = -(x 4 - x 3) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
            exact mul_pos hc0 (neg_pos.mpr hz43)
          · refine Or.inl (Or.inl ?_); change 0 < ⟪x 0 - x 4, u₀⟫
            rw [show x 0 - x 4 = -(x 4 - x 0) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
            exact mul_pos hc0 (neg_pos.mpr hz40)
        · refine Or.inr ?_; change LexPos3 ⟪x 2 - x 3, u₀⟫ ⟪x 2 - x 3, v₁⟫ ⟪x 2 - x 3, v₂⟫; exact h2_gt_3
        · exact False.elim (hi rfl)
    · have hos : orientSign x = 1 := by unfold orientSign; simp [hdet_gt]
      rw [hos, one_mul] at h0 h1 hO34
      have hrim : ∀ i : ZMod 4, Minimality.det3
          (x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) (i + 1 : ZMod 4)) -
           x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i))
          (F.N ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i))
          (F.N ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i)) < 0 := by
        intro i; fin_cases i
        · exact h0
        · exact h1
        · exact hO34.1
        · change Minimality.det3 (x 0 - x 4) (F.N 4) (F.N 3) < 0; simpa using hO34.2
      have hfaceA : ∀ i : ZMod 4,
          LexPos3 (-⟪F.N ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i), u₀⟫)
                  (-⟪F.N ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i), v₁⟫)
                  (-⟪F.N ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i), v₂⟫) := by
        intro i; fin_cases i
        · exact h0_lex
        · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hn7))
        · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hNotS2.2))
        · exact hf4_lex
      have hfaceB : ∀ i : ZMod 4,
          LexPos3 ⟪F.N ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i), u₀⟫
                  ⟪F.N ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i), v₁⟫
                  ⟪F.N ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i), v₂⟫ := by
        intro i; fin_cases i
        · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 (v012_f2_pos F hOB))
        · exact hf6_lex
        · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hNotS2.1)
        · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hNotS2.1)
      refine isRupert_of_c012_tie_02_mm_oriented F (by decide : 3 ≤ 4) ![0, 2, 3, 4]
        (by decide : Function.Injective (![0, 2, 3, 4] : ZMod 4 → Fin 7))
        ![0, 7, 8, 4] ![2, 6, 3, 3] r0234_a_mem' r0234_b_mem' hrim hfaceA hfaceB ?_
      rcases h32_or with h3_gt_2 | h2_gt_3
      · refine ⟨2, fun i hi => ?_⟩
        fin_cases i
        · refine Or.inr ?_; change LexPos3 ⟪x 2 - x 0, u₀⟫ ⟪x 2 - x 0, v₁⟫ ⟪x 2 - x 0, v₂⟫; exact h0_lt_2
        · refine Or.inr ?_; change LexPos3 ⟪x 3 - x 2, u₀⟫ ⟪x 3 - x 2, v₁⟫ ⟪x 3 - x 2, v₂⟫; exact h3_gt_2
        · exact False.elim (hi rfl)
        · rcases hZ4 with hz43 | hz40
          · refine Or.inl (Or.inl ?_); change 0 < ⟪x 3 - x 4, u₀⟫
            rw [show x 3 - x 4 = -(x 4 - x 3) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
            exact mul_pos hc0 (neg_pos.mpr hz43)
          · refine Or.inr (Or.inl ?_); change 0 < ⟪x 0 - x 4, u₀⟫
            rw [show x 0 - x 4 = -(x 4 - x 0) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
            exact mul_pos hc0 (neg_pos.mpr hz40)
      · refine ⟨1, fun i hi => ?_⟩
        fin_cases i
        · refine Or.inr ?_; change LexPos3 ⟪x 2 - x 0, u₀⟫ ⟪x 2 - x 0, v₁⟫ ⟪x 2 - x 0, v₂⟫; exact h0_lt_2
        · exact False.elim (hi rfl)
        · refine Or.inl ?_; change LexPos3 ⟪x 2 - x 3, u₀⟫ ⟪x 2 - x 3, v₁⟫ ⟪x 2 - x 3, v₂⟫; exact h2_gt_3
        · rcases hZ4 with hz43 | hz40
          · refine Or.inl (Or.inl ?_); change 0 < ⟪x 3 - x 4, u₀⟫
            rw [show x 3 - x 4 = -(x 4 - x 3) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
            exact mul_pos hc0 (neg_pos.mpr hz43)
          · refine Or.inr (Or.inl ?_); change 0 < ⟪x 0 - x 4, u₀⟫
            rw [show x 0 - x 4 = -(x 4 - x 0) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
            exact mul_pos hc0 (neg_pos.mpr hz40)
  · have hn6_lt : ⟪F.N 6, V012 x⟫ < 0 := not_le.mp hn6
    exact g10du_not_S2_n6_neg F hOB hL1a hNotS2 hn6_lt (rim02534Orient_of_edgeOrient24 F)
      (hZ52 hn6_lt) hZ4

end Minimality.ChainTails18
