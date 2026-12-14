module

public import Minimality.G11bN3Close

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Minimality.G11bN3Tie

open scoped RealInnerProductSpace
open Finset Minimality Minimality.G11bN3Close Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.G11bCells Minimality.G11bCells2
  Minimality.T24.Kenobi Minimality.FootView025 Minimality.G10RN7Kill Minimality.TailR0Cells
  Minimality.G10RN7 Minimality.G13Carbon Minimality.G13Generic Minimality.G13Kill
  Minimality.G13Assembly2 Minimality.G13Tie Minimality.G13Q Minimality.G13Corner8Proof
  Minimality.G13Corner3Proof Minimality.G10Corner Minimality.G10T246 Minimality.G12Letter Minimality.G13Corner7Proof
  Minimality.SweepIds Minimality.W7Mid Minimality.W7Line Minimality.W6Circle
  Minimality.W6Views Minimality.G10DUWire Minimality.G10Core1 Minimality.G10Core2
  Minimality.G10Core3 Minimality.RimBridge24


variable {x : Fin 7 → ℝ³}

/-- A tilt `v` in the cone `N3 v < 0, N4 v > 0, N7 v < 0` with `<d, v> ≠ 0` (for any `d ≠ 0`). -/
theorem n3t_tilt (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (h46 : t4 x < t6 x)
    (d : ℝ³) (hd : d ≠ 0) :
    ∃ v : ℝ³, 0 < ⟪F.N 4, v⟫ ∧ ⟪F.N 3, v⟫ < 0 ∧ ⟪F.N 7, v⟫ < 0 ∧ ⟪d, v⟫ ≠ 0 := by
  have hp := n3c_p3_pos F
  have f32 := F.neg 3 2 (by decide)
  have f36 := F.neg 3 6 (by decide)
  have f74 := F.neg 7 4 (by decide)
  set μ : ℝ := (-F.f 3 (x 2)) / (2 * (-F.f 3 (x 6))) with hμ
  have hμ0 : 0 < μ := div_pos (by linarith) (by linarith)
  have key : ∀ a b : ℝ, 0 < a → b / (2 * a) * a = b / 2 := by
    intro a b ha; field_simp
  have hμf : μ * (-F.f 3 (x 6)) = (-F.f 3 (x 2)) / 2 := key _ _ (by linarith)
  set v1 : ℝ³ := (x 2 - x 3) + μ • (x 4 - x 6) with hv1
  have a4 : 0 < ⟪F.N 4, v1⟫ := by
    have h6 : ⟪F.N 4, w7 x (t6 x)⟫ < 0 := w7_f4_neg F hC h46
    have h := congrArg (fun v => ⟪F.N 4, v⟫) (x3_sub_x2 F)
    simp only [real_inner_smul_right, F.inner_sub] at h
    rw [hv1, inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub,
      F.zero 4 4 (by decide), F.zero 4 6 (by decide)]
    nlinarith [mul_pos hp (neg_pos.2 h6)]
  have a3 : ⟪F.N 3, v1⟫ < 0 := by
    rw [hv1, inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub,
      F.zero 3 4 (by decide), F.zero 3 3 (by decide)]
    nlinarith
  have a7 : ⟪F.N 7, v1⟫ < 0 := by
    rw [hv1, inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub,
      F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)]
    nlinarith
  by_cases hz : ⟪d, v1⟫ = 0
  · have ev : ∀ g : ℝ → ℝ, Continuous g → 0 < g 0 → ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < g e :=
      fun g hg h0 => Filter.Eventually.filter_mono nhdsWithin_le_nhds
        ((hg.tendsto 0).eventually (lt_mem_nhds h0))
    have c4 := ev (fun e => ⟪F.N 4, v1 + e • d⟫) (by fun_prop) (by simpa using a4)
    have c3 := ev (fun e => -⟪F.N 3, v1 + e • d⟫) (by fun_prop) (by simpa using neg_pos.2 a3)
    have c7 := ev (fun e => -⟪F.N 7, v1 + e • d⟫) (by fun_prop) (by simpa using neg_pos.2 a7)
    obtain ⟨e, he4, he3, he7, he⟩ :=
      (c4.and (c3.and (c7.and self_mem_nhdsWithin))).exists
    refine ⟨v1 + e • d, he4, by simpa using he3, by simpa using he7, ?_⟩
    rw [inner_add_right, real_inner_smul_right, hz]
    have : 0 < ⟪d, d⟫ := real_inner_self_pos.2 hd
    have he' : 0 < e := he
    positivity
  · exact ⟨v1, a4, a3, a7, hz⟩

private theorem n3t_r0634_inj : Function.Injective (![0, 6, 3, 4] : ZMod 4 → Fin 7) := by decide

theorem n3t_a4_gt (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (h46 : t4 x < t6 x)
    (hN3 : ⟪F.N 3, w7 x (t4 x)⟫ = 0) : 1 < Yf x 4 0 := by
  have ht8 : t4 x < t8 x := lt_trans h46 (t6_lt_t8 F)
  have hN8 : 0 < ⟪F.N 8, w7 x (t4 x)⟫ := w7_f8_pos F ht8
  have hv := x4_sub_x0_eq F hC hN3
  have h : ⟪F.N 8, x 4 - x 0⟫ = (Yf x 4 0 - 1) * ⟪F.N 8, w7 x (t4 x)⟫ := by
    rw [hv, real_inner_smul_right]
  rw [F.inner_sub, F.zero 8 4 (by decide)] at h
  have := F.neg 8 0 (by decide)
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg (sub_nonneg.2 hc) hN8.le]

/-- The 4-rim `0-6-3-4` at `w7(t4)` tilted into `{N3 < 0, N4 > 0, N7 < 0}` (A409), with no tie split. -/
theorem isRupert_rim0634_N3zero (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x)
    (hL2 : BoxL2 x F) (hR2 : BoxR2 x F) (h46 : t4 x < t6 x)
    (hN3 : ⟪F.N 3, w7 x (t4 x)⟫ = 0) :
    IsRupert (univ.image x) := by
  have hd : x 3 - x 4 ≠ 0 := by
    intro h
    exact absurd ((Minimality.H24.SAT.inj_of_fac F) (sub_eq_zero.1 h)) (by decide)
  obtain ⟨v, hv4, hv3, hv7, hvd⟩ := n3t_tilt F hC h46 (x 3 - x 4) hd
  have ht0 := t4_pos hC
  have ht8 : t4 x < t8 x := lt_trans h46 (t6_lt_t8 F)
  have hN8 : 0 < ⟪F.N 8, w7 x (t4 x)⟫ := w7_f8_pos F ht8
  have hN1 : ⟪F.N 1, w7 x (t4 x)⟫ < 0 := w7_f1_neg F ht0
  have hne : w7 x (t4 x) ≠ 0 := by
    intro h0
    have := w7_f5_neg F (t4 x)
    rw [h0, inner_zero_right] at this
    exact lt_irrefl _ this
  have hz6 : ⟪x 6 - x 1, w7 x (t4 x)⟫ < ⟪x 0 - x 1, w7 x (t4 x)⟫ :=
    w7_z06_pos F hL2 hR2 hO hC ht0.le (le_trans (t4_le_t2 hC) (t2_lt_o3 hC).le)
  change zt x (t4 x) 6 < zt x (t4 x) 0 at hz6
  have dz : ∀ i j : Fin 7, ⟪x j - x i, w7 x (t4 x)⟫ = zt x (t4 x) j - zt x (t4 x) i := by
    intro i j
    unfold zt
    rw [← inner_sub_left, sub_sub_sub_cancel_right]
  have ha4 := n3t_a4_gt F hC h46 hN3
  have hz40 : zt x (t4 x) 0 < zt x (t4 x) 4 := by
    have h := x4_sub_x0_eq F hC hN3
    have h2 : ⟪x 4 - x 0, w7 x (t4 x)⟫ = (Yf x 4 0 - 1) * ⟪w7 x (t4 x), w7 x (t4 x)⟫ := by
      rw [h, inner_smul_left]; simp
    rw [dz] at h2
    have : 0 < ⟪w7 x (t4 x), w7 x (t4 x)⟫ := real_inner_self_pos.2 hne
    nlinarith [mul_pos (sub_pos.2 ha4) this]
  refine rimAny F (w7 x (t4 x)) v 0 hne (by decide : 3 ≤ 4)
    ![0, 6, 3, 4] n3t_r0634_inj ![1, 7, 3, 3] ![4, 8, 8, 4]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
    (-(orientSign x)) (neg_ne_zero.2 (orientSign_ne_zero x)) ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · show -(orientSign x) * Minimality.det3 (x 6 - x 0) (F.N 1) (F.N 4) < 0
      edgeTacN (edge06_14 F)
    · show -(orientSign x) * Minimality.det3 (x 3 - x 6) (F.N 7) (F.N 8) < 0
      edgeTacN (edge36_78 F)
    · show -(orientSign x) * Minimality.det3 (x 4 - x 3) (F.N 3) (F.N 8) < 0
      edgeTacN (edge34_38 F)
    · show -(orientSign x) * Minimality.det3 (x 0 - x 4) (F.N 3) (F.N 4) < 0
      edgeTacN (edge04_34 F)
  · intro i; fin_cases i
    · exact lexdn_gen F _ _ _ hN1
    · exact lexdn_le _ _ _ (Or.inr ⟨w7_f7 F _, hv7⟩)
    · exact lexdn_le _ _ _ (Or.inr ⟨hN3, hv3⟩)
    · exact lexdn_le _ _ _ (Or.inr ⟨hN3, hv3⟩)
  · intro i; fin_cases i
    · exact lexup_le _ _ _ (Or.inr ⟨w7_f4_t4 F hC, hv4⟩)
    · exact lexup_gen F _ _ _ hN8
    · exact lexup_gen F _ _ _ hN8
    · exact lexup_le _ _ _ (Or.inr ⟨w7_f4_t4 F hC, hv4⟩)
  · -- unimodality: x6 < x0 < x4 at level 0; only x3 versus x4 is open
    have e34 : ⟪x 3 - x 4, v⟫ ≠ 0 := hvd
    rcases lt_trichotomy (zt x (t4 x) 3) (zt x (t4 x) 4) with h | h | h
    · refine ⟨3, fun i hi => ?_⟩
      fin_cases i
      · exact Or.inl (Or.inl (show 0 < ⟪x 4 - x 0, w7 x (t4 x)⟫ by rw [dz]; linarith))
      · exact Or.inl (Or.inl (show 0 < ⟪x 0 - x 6, w7 x (t4 x)⟫ by rw [dz]; linarith))
      · exact Or.inr (Or.inl (show 0 < ⟪x 4 - x 3, w7 x (t4 x)⟫ by rw [dz]; linarith))
      · exact absurd rfl hi
    · have h0 : ⟪x 3 - x 4, w7 x (t4 x)⟫ = 0 := by rw [dz]; linarith
      rcases lt_or_gt_of_ne e34 with hv | hv
      · refine ⟨3, fun i hi => ?_⟩
        fin_cases i
        · exact Or.inl (Or.inl (show 0 < ⟪x 4 - x 0, w7 x (t4 x)⟫ by rw [dz]; linarith))
        · exact Or.inl (Or.inl (show 0 < ⟪x 0 - x 6, w7 x (t4 x)⟫ by rw [dz]; linarith))
        · refine Or.inr (Or.inr ⟨?_, Or.inl ?_⟩)
          · show ⟪x 4 - x 3, w7 x (t4 x)⟫ = 0
            rw [← neg_sub, inner_neg_left, h0]; simp
          · show 0 < ⟪x 4 - x 3, v⟫
            rw [← neg_sub, inner_neg_left]; linarith
        · exact absurd rfl hi
      · refine ⟨2, fun i hi => ?_⟩
        fin_cases i
        · exact Or.inl (Or.inl (show 0 < ⟪x 4 - x 0, w7 x (t4 x)⟫ by rw [dz]; linarith))
        · exact Or.inl (Or.inl (show 0 < ⟪x 0 - x 6, w7 x (t4 x)⟫ by rw [dz]; linarith))
        · exact absurd rfl hi
        · exact Or.inl (Or.inr ⟨h0, Or.inl hv⟩)
    · refine ⟨2, fun i hi => ?_⟩
      fin_cases i
      · exact Or.inl (Or.inl (show 0 < ⟪x 4 - x 0, w7 x (t4 x)⟫ by rw [dz]; linarith))
      · exact Or.inl (Or.inl (show 0 < ⟪x 0 - x 6, w7 x (t4 x)⟫ by rw [dz]; linarith))
      · exact absurd rfl hi
      · exact Or.inl (Or.inl (show 0 < ⟪x 3 - x 4, w7 x (t4 x)⟫ by rw [dz]; linarith))

theorem g11bResN3zeroTie : G11bResN3zeroTie := by
  intro x F hB h46 hN3 _ _
  obtain ⟨hO, hC, hL2, hR2, _⟩ := hB
  exact isRupert_rim0634_N3zero F hO hC hL2 hR2 h46 hN3

/-- `G11bResN3zero` directly: neither `¬S1G11b` nor the tie hypothesis is needed. -/
theorem g11bResN3zero : G11bResN3zero := by
  intro x F hB h46 hN3 _ _
  obtain ⟨hO, hC, hL2, hR2, _⟩ := hB
  exact isRupert_rim0634_N3zero F hO hC hL2 hR2 h46 hN3

end Minimality.G11bN3Tie
