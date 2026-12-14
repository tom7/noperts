module

public import Minimality.G10Core2

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G10Core3: formalization of Carbon A384 (hand) secs. 1 and 3.

1. `cell_w7_star'` : `cell_w7_star` without the hypothesis `hN3` (`N3 . w7(t4) > 0` when `t4 < t6`):
   `N3 . w7(t4) < 0` contradicts `not FacetCellF F` at facet 8; `N3 . w7(t4) = 0` closes by the rim `0-5-3-6`
   at the lex view `(w7(t4), E0, E1)`.
2. The `pi24` mirror cell for the SECOND disjunct of `G10DUCore` (`S4'_num > 0`, `r > 1`, `a <= 1`).
3. Summary theorem with the open cells named as Props.

Scratch file (module).
-/

namespace Minimality.G10Core3

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.W7Line Minimality.W6Circle
  Minimality.W6Views Minimality.G10DUWire Minimality.G10Core1 Minimality.G10Core2
  Minimality.FootView126 Minimality.FootView025 Minimality.ChainTails3 Minimality.ChainTails6
  Minimality.G13CornerProof Minimality.BoxV012Proof Minimality.G13Assembly2

open Minimality.RimBridge24

variable {x : Fin 7 → ℝ³}

/-! ### 1a. `N3 . w7(t4) < 0` is impossible (facet cell at facet 8) -/

theorem exists_eps3 {A B c d : ℝ} (hA : A < 0) (hB : 0 < B) :
    ∃ ε : ℝ, 0 < ε ∧ A - ε * c < 0 ∧ 0 < B - ε * d := by
  have hc : 0 < |c| + 1 := by positivity
  have hd : 0 < |d| + 1 := by positivity
  obtain ⟨e, he⟩ : ∃ e, e = min (-A / (|c| + 1)) (B / (|d| + 1)) := ⟨_, rfl⟩
  have h1 : e ≤ -A / (|c| + 1) := he ▸ min_le_left _ _
  have h2 : e ≤ B / (|d| + 1) := he ▸ min_le_right _ _
  have hepos : 0 < e := he ▸ lt_min (div_pos (by linarith) hc) (div_pos hB hd)
  rw [le_div_iff₀ hc] at h1
  rw [le_div_iff₀ hd] at h2
  refine ⟨e, hepos, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le c) hepos.le]
  · nlinarith [mul_le_mul_of_nonneg_left (le_abs_self d) hepos.le]

theorem n3_w7_t4_nonneg (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hFC : ¬ Minimality.T24.Z0.FacetCellF F)
    (h46 : t4 x < t6 x) : 0 ≤ ⟪F.N 3, w7 x (t4 x)⟫ := by
  by_contra hA
  push Not at hA
  have hB := w7_f8_pos F (lt_trans h46 (t6_lt_t8 F))
  obtain ⟨ε, hε, h3, h8⟩ := exists_eps3 (c := F.f 3 (x 6) - F.f 3 (x 1))
    (d := F.f 8 (x 6) - F.f 8 (x 1)) hA hB
  have key : ∀ k : Fin 9, ⟪F.N k, w7 x (t4 x) - ε • (x 6 - x 1)⟫ =
      ⟪F.N k, w7 x (t4 x)⟫ - ε * (F.f k (x 6) - F.f k (x 1)) := fun k => by
    rw [inner_sub_right, real_inner_smul_right, F.inner_sub]
  apply hFC
  refine ⟨8, w7 x (t4 x) - ε • (x 6 - x 1), ?_, ?_⟩
  · rw [key]; exact h8
  · intro s hs
    have hs' : s = 3 ∨ s = 4 ∨ s = 7 := by
      revert hs; fin_cases s <;> simp [Minimality.T24.Z0.nb]
    rcases hs' with rfl | rfl | rfl
    · rw [key]; exact h3
    · rw [key, w7_f4_t4 F hC, F.zero 4 6 (by decide)]
      have := F.neg 4 1 (by decide)
      nlinarith
    · rw [key, w7_f7 F, F.zero 7 6 (by decide)]
      have := F.neg 7 1 (by decide)
      nlinarith

/-! ### 1b. `N3 . w7(t4) = 0`: `x4 - x0 = (a4 - 1) w7(t4)`, hence `t4 < t2` -/

theorem x4_sub_x0_eq (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (h3 : ⟪F.N 3, w7 x (t4 x)⟫ = 0) : x 4 - x 0 = (Yf x 4 0 - 1) • w7 x (t4 x) := by
  have hm := n3_w7_t4_mul F hC
  rw [h3, zero_mul] at hm
  have h6 : 0 < -F.f 3 (x 6) := neg_pos.2 (F.neg 3 6 (by decide))
  have hQ : Yf x 4 1 + Yf x 4 2 + omega3 x * (1 - Yf x 4 0) = 0 := by
    rcases mul_eq_zero.1 hm.symm with h | h
    · linarith
    · exact h
  have h4 : (0 : ℝ) < 1 + omega4 x := by linarith [hC.2.1]
  have hT : t4 x * (1 + omega4 x) = 1 + omega3 x := by unfold t4; field_simp
  have ho4 : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := ViewA.omega4_mul_b F
  have hb : Yf x 4 1 = (Yf x 4 0 - 1) * t4 x := by
    have h0 : (Yf x 4 1 - (Yf x 4 0 - 1) * t4 x) * (1 + omega4 x) = 0 := by
      linear_combination ho4 - (Yf x 4 0 - 1) * hT + hQ
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · linarith
  have hc : Yf x 4 2 = (Yf x 4 0 - 1) * (omega3 x - t4 x) := by linear_combination hQ - hb
  have hv := frame_vec F 4
  have e : x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) := by abel
  rw [e, hv]
  simp only [w7]
  rw [hb, hc]
  module

theorem t4_lt_t2_of_n3_zero (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (h3 : ⟪F.N 3, w7 x (t4 x)⟫ = 0) : t4 x < t2 x := by
  refine lt_of_le_of_ne (t4_le_t2 hC) ?_
  intro heq
  have hv := x4_sub_x0_eq F hC h3
  have h2 : ⟪F.N 2, x 4 - x 0⟫ = (Yf x 4 0 - 1) * ⟪F.N 2, w7 x (t4 x)⟫ := by
    rw [hv, real_inner_smul_right]
  have h2' : ⟪F.N 2, w7 x (t4 x)⟫ = 0 := by rw [heq]; exact w7_f2_t2 F hC
  have h3' : ⟪F.N 2, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 2 0 (by decide)]
    have := F.neg 2 4 (by decide)
    linarith
  rw [h2, h2', mul_zero] at h3'
  exact lt_irrefl _ h3'

/-! ### 1c. The rim `0-5-3-6` at the lex view `(w7 t, E0, E1)` -/

private theorem r0536_inj' : Function.Injective (![0, 5, 3, 6] : ZMod 4 → Fin 7) := by decide

private theorem det3_rev3 (p q : ℝ³) (u v : ℝ³) :
    Minimality.det3 (p - q) u v = -Minimality.det3 (q - p) u v := by
  rw [← neg_sub q p, det3_neg_left]

macro "edgeTac3 " E:term : tactic => `(tactic|
  first
  | linarith [$E]
  | (rw [det3_perm23]; linarith [$E])
  | (rw [det3_rev3]; linarith [$E])
  | (rw [det3_rev3, det3_perm23]; linarith [$E]))

theorem n7_E0_neg (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) : ⟪F.N 7, x 0 - x 1⟫ < 0 := by
  have h := w7_f7 F 0
  simp only [w7, inner_add_right, real_inner_smul_right, F.inner_sub, zero_mul] at h
  rw [F.zero 7 6 (by decide)] at h
  rw [F.inner_sub]
  have h1 := F.neg 7 1 (by decide)
  have ho : 0 < omega3 x := hC.1
  nlinarith [mul_pos ho (neg_pos.2 h1)]

theorem zl_ne_E0 (F : S0xFac 9 s0x_S24 x) {t : ℝ} (ht : t < omega3 x) {i j : Fin 7} (hij : i ≠ j) :
    zl (w7 x t) (x 0 - x 1) (x 2 - x 1) (x i) ≠ zl (w7 x t) (x 0 - x 1) (x 2 - x 1) (x j) := by
  intro h
  apply hij
  apply Minimality.H24.SAT.inj_of_fac F
  unfold zl at h
  have h' := toLex_inj.mp h
  rw [Prod.mk.injEq] at h'
  have h'' := toLex_inj.mp h'.2
  rw [Prod.mk.injEq] at h''
  have e0 : ⟪x i - x j, w7 x t⟫ = 0 := by rw [inner_sub_left, h'.1]; ring
  have e1 : ⟪x i - x j, x 0 - x 1⟫ = 0 := by rw [inner_sub_left, h''.1]; ring
  have e2 : ⟪x i - x j, x 2 - x 1⟫ = 0 := by rw [inner_sub_left, h''.2]; ring
  set p := x i - x j with hpdef
  have eu : ⟪p, w7 x t⟫ = ⟪p, x 0 - x 1⟫ + t * ⟪p, x 2 - x 1⟫ + (omega3 x - t) * ⟪p, x 6 - x 1⟫ := by
    simp [w7, inner_add_right, real_inner_smul_right]
  rw [eu, e1, e2] at e0
  have P2 : ⟪p, x 6 - x 1⟫ = 0 := by
    have : (omega3 x - t) * ⟪p, x 6 - x 1⟫ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by linarith)
    · exact h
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
        simp only [inner_add_right, real_inner_smul_right, e1, e2, P2]; ring
  have := inner_self_eq_zero.mp hpp
  rw [hpdef] at this
  exact sub_eq_zero.mp this

theorem zt_le_of_zl_lt {t : ℝ} {v1 v2 : ℝ³} {i j : Fin 7}
    (h : zl (w7 x t) v1 v2 (x i) < zl (w7 x t) v1 v2 (x j)) : zt x t i ≤ zt x t j := by
  by_contra hc
  push Not at hc
  have : zl (w7 x t) v1 v2 (x j) < zl (w7 x t) v1 v2 (x i) := by
    apply zl_lt_of_lt0
    unfold zt at hc
    rw [inner_sub_left, inner_sub_left] at hc
    linarith
  exact absurd h (not_lt.2 this.le)

theorem zl_lt_of_zt_lt' {t : ℝ} (v1 v2 : ℝ³) {i j : Fin 7} (h : zt x t i < zt x t j) :
    zl (w7 x t) v1 v2 (x i) < zl (w7 x t) v1 v2 (x j) := by
  apply zl_lt_of_lt0
  unfold zt at h
  rw [inner_sub_left, inner_sub_left] at h
  linarith

/-- Rim bridge `0-5-3-6` at the lex view `(w7 t, E0, E1)`, `0 < t <= t4`, `t < t2`, `t < t6`,
`N3 . w7(t) >= 0` (the `E0` tilt puts `G`, `E` UP, `D` DOWN). -/
theorem isRupert_rim0536_E0 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {t : ℝ}
    (ht0 : 0 < t) (ht2 : t < t2 x) (ht4 : t ≤ t4 x) (ht6 : t < t6 x)
    (hN3 : 0 ≤ ⟪F.N 3, w7 x t⟫)
    (h05 : zt x t 0 < zt x t 5) (hII : ¬ (zt x t 3 ≤ zt x t 5 ∧ zt x t 3 ≤ zt x t 6)) :
    IsRupert (univ.image x) := by
  have ht3 : t < omega3 x := lt_trans ht2 (t2_lt_o3 hC)
  have ht8 : t < t8 x := lt_trans ht6 (t6_lt_t8 F)
  have hN8 : 0 < ⟪F.N 8, w7 x t⟫ := w7_f8_pos F ht8
  have hN1 : ⟪F.N 1, w7 x t⟫ < 0 := w7_f1_neg F ht0
  have hu : w7 x t ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at hN1; exact lt_irrefl _ hN1
  have hE3 : 0 < ⟪F.N 3, x 0 - x 1⟫ := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]
    have := F.neg 3 1 (by decide)
    linarith
  have hE4 : 0 < ⟪F.N 4, x 0 - x 1⟫ := by
    rw [F.inner_sub, F.zero 4 0 (by decide)]
    have := F.neg 4 1 (by decide)
    linarith
  have hN3l : LexPos3 ⟪F.N 3, w7 x t⟫ ⟪F.N 3, x 0 - x 1⟫ ⟪F.N 3, x 2 - x 1⟫ := by
    rcases hN3.lt_or_eq with h | h
    · exact lexup_gen F _ _ _ h
    · exact lexup_le _ _ _ (Or.inr ⟨h.symm, hE3⟩)
  have hN4l : LexPos3 ⟪F.N 4, w7 x t⟫ ⟪F.N 4, x 0 - x 1⟫ ⟪F.N 4, x 2 - x 1⟫ := by
    rcases lt_or_eq_of_le ht4 with h | h
    · exact lexup_gen F _ _ _ (w7_f4_pos F hC h)
    · exact lexup_le _ _ _ (Or.inr ⟨by rw [h]; exact w7_f4_t4 F hC, hE4⟩)
  refine rimAny F (w7 x t) (x 0 - x 1) (x 2 - x 1) hu (by decide : 3 ≤ 4)
    ![0, 5, 3, 6] r0536_inj' ![2, 6, 7, 1] ![3, 3, 8, 4]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
    (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · show (orientSign x) * Minimality.det3 (x 5 - x 0) (F.N 2) (F.N 3) < 0
      edgeTac3 (edge05_23 F)
    · show (orientSign x) * Minimality.det3 (x 3 - x 5) (F.N 6) (F.N 3) < 0
      edgeTac3 (edge35_36 F)
    · show (orientSign x) * Minimality.det3 (x 6 - x 3) (F.N 7) (F.N 8) < 0
      edgeTac3 (edge36_78 F)
    · show (orientSign x) * Minimality.det3 (x 0 - x 6) (F.N 1) (F.N 4) < 0
      edgeTac3 (edge06_14 F)
  · intro i; fin_cases i
    · exact lexdn_gen F _ _ _ (w7_f2_neg F hC ht2)
    · exact lexdn_gen F _ _ _ (w7_f6_neg F ht6)
    · exact lexdn_le _ _ _ (Or.inr ⟨w7_f7 F t, n7_E0_neg F hC⟩)
    · exact lexdn_gen F _ _ _ hN1
  · intro i; fin_cases i
    · exact hN3l
    · exact hN3l
    · exact lexup_gen F _ _ _ hN8
    · exact hN4l
  · set f : ZMod 4 → Lex (ℝ × Lex (ℝ × ℝ)) :=
      fun i => zl (w7 x t) (x 0 - x 1) (x 2 - x 1) (x ((![0, 5, 3, 6] : ZMod 4 → Fin 7) i)) with hf
    have hinj : Function.Injective f := fun i j hij => by
      by_contra hne
      exact zl_ne_E0 F ht3 (fun h => hne (r0536_inj' h)) hij
    have hn : NoTwoMaxC f := by
      apply noTwoMaxC4
      rintro (⟨a1, a2, a3, a4⟩ | ⟨b1, b2, b3, b4⟩)
      · have a2' : zl (w7 x t) (x 0 - x 1) (x 2 - x 1) (x 5) <
            zl (w7 x t) (x 0 - x 1) (x 2 - x 1) (x 0) := a2
        exact absurd (zl_lt_of_zt_lt' (x := x) (x 0 - x 1) (x 2 - x 1) h05) (not_lt.2 a2'.le)
      · have b2' : zl (w7 x t) (x 0 - x 1) (x 2 - x 1) (x 3) <
            zl (w7 x t) (x 0 - x 1) (x 2 - x 1) (x 5) := b2
        have b4' : zl (w7 x t) (x 0 - x 1) (x 2 - x 1) (x 3) <
            zl (w7 x t) (x 0 - x 1) (x 2 - x 1) (x 6) := b4
        exact hII ⟨zt_le_of_zl_lt b2', zt_le_of_zl_lt b4'⟩
    obtain ⟨p, hp⟩ := uni_of_noTwoMax (by decide) f hinj hn
    refine ⟨p, fun i hi => ?_⟩
    rcases hp i hi with h | h
    · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h)
    · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h)

/-! ### 1d. Dispatch at `t*` without `hN3`, and the cell theorem -/

/-- **Dispatch at `t*`, no `hN3`.**  With `q > 1`, `z0 < z5` at `w7(t*)`: Rupert or weak pattern II. -/
theorem isRupert_or_patII7' (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hFC : ¬ Minimality.T24.Z0.FacetCellF F)
    (hq : 1 < Yf x 3 1) (hz : zt x (tstar x) 0 < zt x (tstar x) 5) :
    IsRupert (univ.image x) ∨ PatII7w x := by
  by_cases hII : PatII7w x
  · exact Or.inr hII
  · left
    rcases le_or_gt (t6 x) (t4 x) with h | h
    · have e : tstar x = t6 x := min_eq_right h
      exact isRupert_rim0536_w7 F hC (ε := -1) (by norm_num) (tstar_pos F hC hq)
        (min_le_left _ _) (min_le_right _ _)
        (by rw [e]; exact w7_f3_pos F le_rfl (t6_lt_t8 F).le) hz hII
    · have e : tstar x = t4 x := min_eq_left h.le
      have hN := n3_w7_t4_nonneg F hC hFC h
      rcases hN.lt_or_eq with hp | hz0
      · exact isRupert_rim0536_w7 F hC (ε := -1) (by norm_num) (tstar_pos F hC hq)
          (min_le_left _ _) (min_le_right _ _) (by rw [e]; exact hp) hz hII
      · have ht42 := t4_lt_t2_of_n3_zero F hC hz0.symm
        have hz' : zt x (t4 x) 0 < zt x (t4 x) 5 := by rw [e] at hz; exact hz
        have hII' : ¬ (zt x (t4 x) 3 ≤ zt x (t4 x) 5 ∧ zt x (t4 x) 3 ≤ zt x (t4 x) 6) := by
          intro hh; apply hII; unfold PatII7w; rw [e]; exact hh
        exact isRupert_rim0536_E0 F hC (t4_pos hC) ht42 le_rfl h hz0.le hz' hII'

/-- Cell core (no `S5_num`, no `G10DUCornerL`): the cell argument from `h5`, `h5'` and the boxes. -/
theorem cell_core (F : S0xFac 9 s0x_S24 x) {s τ : ℝ} (hCR : CoreRestDomain x F s τ)
    (hL1 : BoxL1 x F) (hR1 : BoxR1 x F) (hq : 1 < Yf x 3 1) (hd : Yf x 5 0 ≤ 1)
    (h5 : 1 < h012 x 5) (h5' : 1 < h012 (x ∘ pi24) 4) :
    IsRupert (univ.image x) ∨ PatII7w x := by
  by_cases hnot : IsRupert (univ.image x)
  · exact Or.inl hnot
  · have hCb : CbarIn x := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
    have hz := grand_miracle_w7 F hCR hnot hL1 hR1 hd h5 h5'
      (tstar_pos F hCb hq).le (tstar_le_o3 hCb)
    exact isRupert_or_patII7' F hCb (noFC hCR) hq hz

/-- **CELL THEOREM (A384 sec. 1).**  `cell_w7_star` without `hN3`. -/
theorem cell_w7_star' (hC : G10DUCornerL) (F : S0xFac 9 s0x_S24 x) {s τ : ℝ}
    (hCR : CoreRestDomain x F s τ) (hL : BoxL1a x F) (hR : BoxR1a x F)
    (hS5 : 0 < Minimality.ChainTails3.S5_num x) (hq : 1 < Yf x 3 1) (hd : Yf x 5 0 ≤ 1) :
    IsRupert (univ.image x) ∨ PatII7w x := by
  by_cases hnot : IsRupert (univ.image x)
  · exact Or.inl hnot
  · have h5 := h5_of_S5 F (Minimality.G13TieCProof.base_of_ob1 F hCR.1).hMpos hS5
    have h5' := h5'_of_cornerL hC hCR hnot hR
    exact cell_core F hCR hL.1 hR.1 hq hd h5 h5'

/-- The same with `G1` as a second view (A381 `cell_w7_star_g1` without `hN3`). -/
theorem cell_w7_star_g1' (hC : G10DUCornerL) (F : S0xFac 9 s0x_S24 x) {s τ : ℝ}
    (hCR : CoreRestDomain x F s τ) (hL : BoxL1a x F) (hR : BoxR1a x F)
    (hS5 : 0 < Minimality.ChainTails3.S5_num x) {u : ℝ} (hU : U8Signs F u)
    (hq : 1 < Yf x 3 1) (hd : Yf x 5 0 ≤ 1)
    (hinj8 : Function.Injective
      (fun i : ZMod 4 => zv x u ((![1, 6, 3, 2] : ZMod 4 → Fin 7) i))) :
    IsRupert (univ.image x) ∨ (PatII7w x ∧ Alt62 x u) := by
  by_cases hA : Alt62 x u
  · rcases cell_w7_star' hC F hCR hL hR hS5 hq hd with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hA⟩
  · obtain ⟨hu, hN8, hN0, hN1, hN5⟩ := hU
    exact Or.inl (isRupert_G1_of_not_alt62 F hCR.1 u hu hN8 hN0 hN1 hN5 hinj8 hA)

/-! ### 2. The `pi24` mirror cell (second disjunct of `G10DUCore`) -/

theorem comp_pi24_pi24 (x : Fin 7 → ℝ³) : (x ∘ pi24) ∘ pi24 = x := by
  funext i; simp [Function.comp_apply]

theorem s5_comp_pi24 (F : S0xFac 9 s0x_S24 x) :
    S5_num (x ∘ pi24) = S4'_num x := by
  obtain ⟨h50, h51, h52⟩ := Minimality.G13Q.yf_pi24_swapQ F 5 4 rfl
  have hs21 : Gm x 2 1 = Gm x 1 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
  dsimp only [S5_num, S4'_num]
  rw [h50, h51, h52, show Gm (x ∘ pi24) 0 0 = Gm x 0 0 from rfl,
    show Gm (x ∘ pi24) 1 1 = Gm x 2 2 from rfl, show Gm (x ∘ pi24) 0 1 = Gm x 0 2 from rfl,
    show Gm (x ∘ pi24) 0 2 = Gm x 0 1 from rfl, show Gm (x ∘ pi24) 1 2 = Gm x 2 1 from rfl,
    hs21]

theorem boxL1_dm {F : S0xFac 9 s0x_S24 x} (h : BoxL1 x F) :
    BoxL1 ((x ∘ pi24) ∘ pi24) (sym24 (sym24 F)) := by
  unfold BoxL1 at h ⊢
  simp only [sym24_N, sig24_sig24]
  rw [comp_pi24_pi24]
  exact h

theorem boxL1a_dm {F : S0xFac 9 s0x_S24 x} (h : BoxL1a x F) :
    BoxL1a ((x ∘ pi24) ∘ pi24) (sym24 (sym24 F)) := by
  refine ⟨boxL1_dm h.1, ?_, ?_⟩
  · rw [comp_pi24_pi24]; exact h.2.1
  · rw [comp_pi24_pi24]; exact h.2.2

/-- **MIRROR CELL.**  Second disjunct of `G10DUCore` (`S4'_num > 0`), `r > 1` (`r = Yf x 3 2`),
`a <= 1` (`a = Yf x 4 0`): Rupert, or weak pattern II at `w7 (x o pi24) (tstar (x o pi24))`. -/
theorem cell_w7_star_mirror (hC : G10DUCornerL) (F : S0xFac 9 s0x_S24 x) {s τ : ℝ}
    (hCR : CoreRestDomain x F s τ) (hL : BoxL1a x F) (hR : BoxR1a x F)
    (hS4 : 0 < S4'_num x) (hr : 1 < Yf x 3 2) (ha : Yf x 4 0 ≤ 1) :
    IsRupert (univ.image x) ∨ PatII7w (x ∘ pi24) := by
  by_cases hnot : IsRupert (univ.image x)
  · exact Or.inl hnot
  · right
    have hCR' := coreRest_mirror hCR hnot
    have hnot' : ¬ IsRupert (univ.image (x ∘ pi24)) := fun h => hnot (isRupert_of_comp_pi24 h)
    have hS5' : 0 < S5_num (x ∘ pi24) := by rw [s5_comp_pi24 F]; exact hS4
    have h5 := h5_of_S5 (sym24 F) (Minimality.G13TieCProof.base_of_ob1 (sym24 F) hCR'.1).hMpos hS5'
    have h5' := h5'_of_cornerL hC hCR' hnot' (boxL1a_dm hL)
    have hq' : 1 < Yf (x ∘ pi24) 3 1 := by rw [(Minimality.G13Q.yf_pi24_swapQ F 3 3 rfl).2.1]; exact hr
    have hd' : Yf (x ∘ pi24) 5 0 ≤ 1 := by rw [(Minimality.G13Q.yf_pi24_swapQ F 5 4 rfl).1]; exact ha
    rcases cell_core (sym24 F) hCR' hR.1 (boxL1_dm hL.1) hq' hd' h5 h5' with h | h
    · exact absurd (isRupert_of_comp_pi24 h) hnot
    · exact h

/-! ### 3. Summary: the two disjuncts of `G10DUCore`, the cells and the open cells -/

/-- First disjunct of the `G10DUCore` antecedent (verbatim). -/
def G10DUDisj1 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 2, V126 x⟫ ≤ 0 ∧ (LC025Fail x F ∨ LC025Tie x F) ∧
      0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧
      (0 < S5_num x ∧ 0 < H3_num x ∧ 0 < H4_num x ∧
        (0 ≤ ⟪F.N 7, V025 x⟫ ∨ (⟪F.N 7, V025 x⟫ < 0 ∧ (0 < ⟪F.N 4, V025 x⟫ ∨ LC025Tie x F))))

/-- Second disjunct of the `G10DUCore` antecedent (verbatim). -/
def G10DUDisj2 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 4, V126 x⟫ ≤ 0 ∧ (LC025Fail (x ∘ pi24) (sym24 F) ∨ LC025Tie (x ∘ pi24) (sym24 F)) ∧
      0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧
      (0 < S4'_num x ∧ 0 < H3_num (x ∘ pi24) ∧ 0 < H4_num (x ∘ pi24) ∧
        (0 ≤ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ ∨
         (⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
          (0 < ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ ∨ LC025Tie (x ∘ pi24) (sym24 F)))))

theorem g10duCore_iff : G10DUCore ↔
    ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      CoreRestDomain x F s t → ¬ Minimality.T24.Z0.FacetCellF (sym24 F) → BoxL1a x F → BoxR1a x F →
      (LC126Fail x F ∨ LC126Tie x F) → (G10DUDisj1 x F ∨ G10DUDisj2 x F) → False :=
  Iff.rfl

/-- Open cell 1: first disjunct outside the proved cell (`q <= 1` or `d > 1`). -/
def G10DUOpenCell1 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ Minimality.T24.Z0.FacetCellF (sym24 F) → BoxL1a x F → BoxR1a x F →
    (LC126Fail x F ∨ LC126Tie x F) → G10DUDisj1 x F → (Yf x 3 1 ≤ 1 ∨ 1 < Yf x 5 0) →
    IsRupert (univ.image x) ∨ PatII7w x

/-- Open cell 2: second disjunct outside the proved mirror cell (`r <= 1` or `a > 1`). -/
def G10DUOpenCell2 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ Minimality.T24.Z0.FacetCellF (sym24 F) → BoxL1a x F → BoxR1a x F →
    (LC126Fail x F ∨ LC126Tie x F) → G10DUDisj2 x F → (Yf x 3 2 ≤ 1 ∨ 1 < Yf x 4 0) →
    IsRupert (univ.image x) ∨ PatII7w (x ∘ pi24)

/-- **Summary.**  On the antecedent of `G10DUCore`, the proved cells give `IsRupert` or pattern II
(at `x` for the first disjunct, at `x o pi24` for the second); the remaining cells are the Props
`G10DUOpenCell1`, `G10DUOpenCell2`. -/
theorem g10du_summary (hC : G10DUCornerL) (h1 : G10DUOpenCell1) (h2 : G10DUOpenCell2)
    (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hFC : ¬ Minimality.T24.Z0.FacetCellF (sym24 F)) (hL : BoxL1a x F) (hR : BoxR1a x F)
    (h126 : LC126Fail x F ∨ LC126Tie x F) (hd : G10DUDisj1 x F ∨ G10DUDisj2 x F) :
    IsRupert (univ.image x) ∨ PatII7w x ∨ PatII7w (x ∘ pi24) := by
  rcases hd with hd | hd
  · by_cases hc : 1 < Yf x 3 1 ∧ Yf x 5 0 ≤ 1
    · rcases cell_w7_star' hC F hCR hL hR hd.2.2.2.2.1 hc.1 hc.2 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have hc' : Yf x 3 1 ≤ 1 ∨ 1 < Yf x 5 0 := by
        by_contra hh; push Not at hh; exact hc ⟨hh.1, hh.2⟩
      rcases h1 x F s t hCR hFC hL hR h126 hd hc' with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · by_cases hc : 1 < Yf x 3 2 ∧ Yf x 4 0 ≤ 1
    · rcases cell_w7_star_mirror hC F hCR hL hR hd.2.2.2.2.1 hc.1 hc.2 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · have hc' : Yf x 3 2 ≤ 1 ∨ 1 < Yf x 4 0 := by
        by_contra hh; push Not at hh; exact hc ⟨hh.1, hh.2⟩
      rcases h2 x F s t hCR hFC hL hR h126 hd hc' with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

end Minimality.G10Core3
