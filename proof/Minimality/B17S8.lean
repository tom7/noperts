module

public import Minimality.B17S5W

@[expose] public section

set_option autoImplicit false

/-!
# b17s8: BoxL2 cascade step S8 (the Wsign survivor)

`b17_wsign`: on `CoreRestDomain x F s t`, `BoxL2 x F`, `0 < m + delta` and the Schur residue
`R <= (rho - N) P` (the negation of the `Wfour` hypothesis), either `Gen.LexAny F` or
`0 < n3.W` and `n8.W <= 0`.  Closers: rim `0264` (n3, n8 > 0) and rims `2536` / `25346` (n3 <= 0).
-/

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.V025N7 Minimality.B17P012 Minimality.C2E36 Minimality.B17
open Minimality.ChainAssembly Minimality.G13TieCProof

namespace Minimality.B17S8

variable {x : Fin 7 → ℝ³}

example : pairsRU 4 [(0, 1), (2, 0), (3, 0)] = true := by decide
example : pairsRU 5 [(0, 1), (4, 0), (3, 2)] = true := by decide

/-- long rim `2,5,3,4,6` with the pairs `2<5`, `6<2`, `4<3` (no `6<4` needed). -/
theorem mmLong_closer' (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f6 : FU F b d e 6) (f7 : FU F b d e 7) (f8 : FU F b d e 8)
    (g2 : FD F b d e 2) (g3 : FD F b d e 3) (g4 : FD F b d e 4) (g5 : FD F b d e 5)
    (h25 : LL x b d e 2 5) (h62 : LL x b d e 6 2) (h43 : LL x b d e 4 3) : Gen.LexAny F := by
  refine gen_closer F mmLong (by norm_num) mmLong_inj _ _ mmLong_cyc b d e ?_ ?_ [(0, 1), (4, 0), (3, 2)] ?_
    (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h25
    · exact h62
    · exact h43

theorem mmW_closer (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f6 : FU F b d e 6) (f7 : FU F b d e 7)
    (g2 : FD F b d e 2) (g3 : FD F b d e 3) (g4 : FD F b d e 4) (g5 : FD F b d e 5)
    (h8 : (FU F b d e 8 ∧ 0 ≤ ⟪F.N 8, b⟫) ∨ FD F b d e 8)
    (h25 : ⟪x 2, b⟫ < ⟪x 5, b⟫) (h62 : ⟪x 6, b⟫ < ⟪x 2, b⟫) (h63 : ⟪x 6, b⟫ < ⟪x 3, b⟫)
    (h43 : ⟪x 4, b⟫ < ⟪x 3, b⟫) : Gen.LexAny F := by
  rcases h8 with ⟨hu, -⟩ | hd
  · exact mmLong_closer' F b d e f6 f7 hu g2 g3 g4 g5 (ll_of_lt h25) (ll_of_lt h62) (ll_of_lt h43)
  · exact mmShort_closer F b d e f6 f7 g2 g3 g5 hd (ll_of_lt h25) (ll_of_lt h63)

theorem rho17_eq (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) : rho17 x = mu012 x := by
  obtain ⟨hA, hB, hM, -⟩ := v012_pos_of_ob1 F hO
  have hA' : Gm x 1 1 - Gm x 0 1 ≠ 0 := hA.ne'
  have hM' : Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 ≠ 0 := hM.ne'
  rw [mu012_eq]
  unfold rho17 T17 Z17 A025 B025
  field_simp

/-- survivor facts of `S7` / `BoxL2V012`, in the `rho17` / `Yf` language. -/
theorem wsign_surv {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (hCR : CoreRestDomain x F s t) (hbox : BoxL2 x F) :
    N17 x < rho17 x ∧ (Yf x 3 2 - 1) * rho17 x ≤ Yf x 3 0 + Yf x 3 1 ∧
      0 ≤ ((Yf x 3 0 + Yf x 3 1) - Yf x 3 2 * rho17 x) - ((Yf x 4 0 + Yf x 4 1) - Yf x 4 2 * rho17 x) := by
  have hO : OB1 x := hCR.1
  have hR := G10DUWire.notRupert_of_coreRest hCR
  have hV := BoxV012Proof.boxL2_v012 F hCR hR hbox
  obtain ⟨-, -, h34, h36⟩ := b17_p012 hCR hbox
  have B := base_of_ob1 F hO
  have hmu := rho17_eq F hO
  have h4lt : h012 x 4 < 1 := hV.2.2.2.2.1
  rw [h012_eq F B.hMpos.ne' 4] at h4lt h34
  rw [h012_eq F B.hMpos.ne' 3] at h34
  rw [B.hh6, h012_eq F B.hMpos.ne' 3] at h36
  have hc := yf42_pos' F
  rw [hmu]
  refine ⟨?_, by linarith, by linarith⟩
  unfold N17
  rw [div_lt_iff₀ hc]
  linarith

theorem sum4_pos {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (hCR : CoreRestDomain x F s t) :
    0 < Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1 := by
  have hC := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
  have hl : 0 < omega4 x := hC.2.1
  have ho4 : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := ViewA.omega4_mul_b F
  have T := M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  obtain ⟨b0, b1, b2⟩ := yf_obl F 4
  have hb' : 0 < Yf x 4 1 := by rw [b1]; exact hb
  nlinarith [mul_pos hl hb']

/-- the depth facts at `Wn` on the Wsign survivor. -/
theorem wsign_depths {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (hCR : CoreRestDomain x F s t) (hbox : BoxL2 x F)
    (hup : R17 x ≤ (rho17 x - N17 x) * P17 x) :
    ⟪x 0, Wn x⟫ = ⟪x 2, Wn x⟫ ∧ ⟪x 6, Wn x⟫ < ⟪x 0, Wn x⟫ ∧ ⟪x 0, Wn x⟫ < ⟪x 5, Wn x⟫ ∧
      ⟪x 4, Wn x⟫ ≤ ⟪x 0, Wn x⟫ ∧ ⟪x 6, Wn x⟫ < ⟪x 3, Wn x⟫ ∧ ⟪x 4, Wn x⟫ < ⟪x 3, Wn x⟫ := by
  have hO : OB1 x := hCR.1
  obtain ⟨hNr, h63, hg0⟩ := wsign_surv F hCR hbox
  have hsum := sum4_pos F hCR
  obtain ⟨hA, hB, hM, -⟩ := v012_pos_of_ob1 F hO
  obtain ⟨d0, d2, d6, d3, d4, d5⟩ := depth_all F hO
  have hR := R17_pos F hO
  have hNQ := N_lt_Q F
  have hc4 := yf42_pos' F
  have hr3 := yf32_pos' F
  have hAZ : 0 < Z17 x := div_pos hM (by unfold A025; exact hA)
  have hT : 0 < T17 x := div_pos (by unfold B025; exact hB) (by unfold A025; exact hA)
  have hP : 0 < P17 x := by
    by_contra h
    push Not at h
    have := mul_nonneg (sub_nonneg.2 hNr.le) (neg_nonneg.2 h)
    linarith only [this, hR, hup]
  have hcn : Yf x 4 2 * N17 x = Yf x 4 0 + Yf x 4 1 - 1 := by
    unfold N17; field_simp
  have hrq : Yf x 3 2 * Q17 x = Yf x 3 0 + Yf x 3 1 - 1 := by
    unfold Q17; field_simp
  have hPm : 0 ≤ (o5_of x - rho17 x) * P17 x := by
    have : (o5_of x - rho17 x) * P17 x = (o5_of x - rho17 x) ^ 2 * Z17 x / (1 + T17 x) := by
      simp only [P17]; ring
    rw [this]; exact div_nonneg (mul_nonneg (sq_nonneg _) hAZ.le) (by linarith)
  have z02 : ⟪x 0, Wn x⟫ = ⟪x 2, Wn x⟫ := by
    have : ⟪x 0 - x 1, Wn x⟫ = ⟪x 2 - x 1, Wn x⟫ := by rw [d0, d2]
    rw [inner_sub_left, inner_sub_left] at this; linarith
  have z60 : ⟪x 6, Wn x⟫ - ⟪x 0, Wn x⟫ = S17 x - P17 x := by
    have h1 : ⟪x 6 - x 1, Wn x⟫ = S17 x := d6
    have h2 : ⟪x 0 - x 1, Wn x⟫ = P17 x := d0
    rw [inner_sub_left] at h1 h2; linarith
  have z40 : ⟪x 4, Wn x⟫ - ⟪x 0, Wn x⟫ = Yf x 4 2 * (R17 x + (N17 x - rho17 x) * P17 x) := by
    rw [← inner_sub_left]; exact d4
  have z50 : ⟪x 5, Wn x⟫ - ⟪x 0, Wn x⟫ = Yf x 5 2 * (R17 x + (o5_of x - rho17 x) * P17 x) := by
    rw [← inner_sub_left]; exact d5
  have z30 : ⟪x 3, Wn x⟫ - ⟪x 0, Wn x⟫ = Yf x 3 2 * (R17 x + (Q17 x - rho17 x) * P17 x) := by
    rw [← inner_sub_left]; exact d3
  have hr1 : 0 < Yf x 3 2 - 1 := by
    have := A8.r_gt_of_n7_pos hCR hbox.2
    linarith
  have hN1 : 0 < N17 x + 1 := by
    have : N17 x + 1 = (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1) / Yf x 4 2 := by
      unfold N17; field_simp; ring
    rw [this]; exact div_pos hsum hc4
  have hNP : 0 < (N17 x + 1) * P17 x := mul_pos hN1 hP
  have hdiff36 : ⟪x 3, Wn x⟫ - ⟪x 6, Wn x⟫ =
      (Yf x 3 2 - 1) * R17 x + (Yf x 3 0 + Yf x 3 1 - (Yf x 3 2 - 1) * rho17 x) * P17 x := by
    have e1 : ⟪x 3, Wn x⟫ - ⟪x 6, Wn x⟫ = (⟪x 3, Wn x⟫ - ⟪x 0, Wn x⟫) - (⟪x 6, Wn x⟫ - ⟪x 0, Wn x⟫) := by ring
    rw [e1, z30, z60]
    simp only [S17]
    linear_combination (P17 x * 1) * hrq
  have hdiff34 : ⟪x 3, Wn x⟫ - ⟪x 4, Wn x⟫ = Yf x 3 2 * (Q17 x - N17 x) * P17 x +
      (Yf x 3 2 - Yf x 4 2) * (R17 x - (rho17 x - N17 x) * P17 x) := by
    have e1 : ⟪x 3, Wn x⟫ - ⟪x 4, Wn x⟫ = (⟪x 3, Wn x⟫ - ⟪x 0, Wn x⟫) - (⟪x 4, Wn x⟫ - ⟪x 0, Wn x⟫) := by ring
    rw [e1, z30, z40]
    ring
  have hg34 : ⟪x 3, Wn x⟫ - ⟪x 4, Wn x⟫ = (Yf x 3 2 - Yf x 4 2) * R17 x +
      (((Yf x 3 0 + Yf x 3 1) - Yf x 3 2 * rho17 x) - ((Yf x 4 0 + Yf x 4 1) - Yf x 4 2 * rho17 x)) * P17 x := by
    have e1 : ⟪x 3, Wn x⟫ - ⟪x 4, Wn x⟫ = (⟪x 3, Wn x⟫ - ⟪x 0, Wn x⟫) - (⟪x 4, Wn x⟫ - ⟪x 0, Wn x⟫) := by ring
    rw [e1, z30, z40]
    linear_combination (P17 x) * hrq - (P17 x) * hcn
  have hQN : 0 < Yf x 3 2 * (Q17 x - N17 x) * P17 x := mul_pos (mul_pos hr3 (sub_pos.2 hNQ)) hP
  refine ⟨z02, ?_, ?_, ?_, ?_, ?_⟩
  · have : S17 x - P17 x < 0 := by
      simp only [S17]
      linarith only [hup, hNP]
    linarith only [this, z60]
  · rw [← sub_pos, z50]
    exact mul_pos (yf52_pos' F) (by linarith only [hR, hPm])
  · rw [← sub_nonpos, z40]
    exact mul_nonpos_of_nonneg_of_nonpos hc4.le (by linarith only [hup])
  · have h1 := mul_pos hr1 hR
    have h2 := mul_nonneg (sub_nonneg.2 h63) hP.le
    have : 0 < ⟪x 3, Wn x⟫ - ⟪x 6, Wn x⟫ := by
      rw [hdiff36]; linarith only [h1, h2]
    linarith only [this]
  · suffices 0 < ⟪x 3, Wn x⟫ - ⟪x 4, Wn x⟫ by linarith only [this]
    rcases lt_trichotomy (Yf x 3 2) (Yf x 4 2) with h | h | h
    · have := mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 hup)
      rw [hdiff34]; linarith only [this, hQN]
    · have h0 : Yf x 3 2 - Yf x 4 2 = 0 := by linarith only [h]
      rw [hdiff34, h0, zero_mul, add_zero]; exact hQN
    · have h1 := mul_pos (sub_pos.2 h) hR
      have h2 := mul_nonneg hg0 hP.le
      rw [hg34]; linarith only [h1, h2]

/-- **S8, B17_Wsign.**  On the survivors of the earlier closers (`0 < m + delta`, Schur residue
`R <= (rho - N) P`), `Gen.LexAny F` or `0 < n3.W` and `n8.W <= 0` (so `b2 > 0`, see `wsign_b2_pos`). -/
theorem b17_wsign {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (hCR : CoreRestDomain x F s t) (hbox : BoxL2 x F)
    (hm : 0 < o5_of x * A025 x + delta012 x) (hup : R17 x ≤ (rho17 x - N17 x) * P17 x) :
    Gen.LexAny F ∨ (0 < ⟪F.N 3, Wn x⟫ ∧ ⟪F.N 8, Wn x⟫ ≤ 0) := by
  have hO : OB1 x := hCR.1
  obtain ⟨z02, z60, z05, z40, z63, z43⟩ := wsign_depths F hCR hbox hup
  obtain ⟨n7, n4, n1, n6, n0, n5⟩ := s3_of_ctx F hCR hbox hm
  obtain ⟨hA, hB, hM, -⟩ := v012_pos_of_ob1 F hO
  have hAB : 0 < A025 x + B025 x := by unfold A025 B025; linarith
  have hk : 0 < Yf x 5 2 := yf52_pos' F
  have hc0 : 0 < (Yf x 5 2 * (A025 x + B025 x))⁻¹ := inv_pos.2 (mul_pos hk hAB)
  have sc : ∀ {t : Fin 9}, ⟪F.N t, -V025 x⟫ < 0 → ⟪F.N t, Wn x⟫ < 0 := fun {t} h => by
    rw [inner_Wn F t]; exact mul_neg_of_pos_of_neg hc0 h
  have sp : ∀ {t : Fin 9}, 0 < ⟪F.N t, -V025 x⟫ → 0 < ⟪F.N t, Wn x⟫ := fun {t} h => by
    rw [inner_Wn F t]; exact mul_pos hc0 h
  have n2 : ⟪F.N 2, Wn x⟫ = 0 := by rw [inner_Wn F 2, n2_V025_zero F, mul_zero]
  have hn8e : 0 < ⟪F.N 8, x 6 - x 1⟫ := v36_t8 F
  by_cases h3 : 0 < ⟪F.N 3, Wn x⟫
  · by_cases h8 : ⟪F.N 8, Wn x⟫ ≤ 0
    · exact Or.inr ⟨h3, h8⟩
    · left
      push Not at h8
      -- tilt `N2 + eps (x2 - x0)`
      have hN2 : 0 < ⟪F.N 2, F.N 2⟫ := by
        apply real_inner_self_pos.2
        intro h
        have e := F.inner_sub 2 1 0
        rw [h, inner_zero_left, F.zero 2 0 (by decide)] at e
        have := F.neg 2 1 (by decide)
        linarith
      have f4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
      set c4 : ℝ := ⟪x 4 - x 0, x 2 - x 0⟫ with hc4
      have hcp : 0 < |c4| + 1 := by positivity
      set ε : ℝ := -F.f 2 (x 4) / (2 * (|c4| + 1)) with hε
      have hεp : 0 < ε := div_pos (by linarith) (by positivity)
      have hεe : ε * (|c4| + 1) = -F.f 2 (x 4) / 2 := by rw [hε]; field_simp
      have B := base_of_ob1 F hO
      have hPpos := B.hPpos
      have e20 : ⟪F.N 2, x 2 - x 0⟫ = 0 := by
        rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
      have e40 : ⟪F.N 2, x 4 - x 0⟫ = F.f 2 (x 4) := by
        rw [F.inner_sub, F.zero 2 0 (by decide)]; ring
      set dp : ℝ³ := F.N 2 + ε • (x 2 - x 0) with hdp
      have tn2 : 0 < ⟪F.N 2, dp⟫ := by
        rw [hdp, inner_add_right, real_inner_smul_right, e20]; linarith
      have t20 : 0 < ⟪x 2 - x 0, dp⟫ := by
        rw [hdp, inner_add_right, real_inner_smul_right, real_inner_comm, e20]
        have := mul_pos hεp hPpos
        linarith
      have t40 : ⟪x 4 - x 0, dp⟫ < 0 := by
        rw [hdp, inner_add_right, real_inner_smul_right, real_inner_comm, e40]
        have h1 : c4 ≤ |c4| := le_abs_self c4
        have h2 : ε * c4 ≤ ε * (|c4| + 1) := mul_le_mul_of_nonneg_left (by linarith) hεp.le
        linarith
      rw [inner_sub_left] at t20 t40
      refine ppShort_closer F (Wn x) dp (x 6 - x 1) (lp_tie n2 tn2) (lp_pos h3) (lp_pos (sp n6))
        (lp_pos (sp n7)) (lp_pos h8) (lp_neg (sc n0)) (lp_neg (sc n1)) (lp_neg (sc n4))
        (fd_of (sc n5).le (fun h => absurd h (sc n5).ne)) [(0, 1), (2, 0), (3, 0)] ?_ (by decide)
      intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ll_of_eq_lt z02 (by show ⟪x 0, dp⟫ < ⟪x 2, dp⟫; linarith)
      · exact ll_of_lt z60
      · exact ll_of_le_tie z40 (by show ⟪x 4, dp⟫ < ⟪x 0, dp⟫; linarith)
  · left
    push Not at h3
    have m3 : ⟪F.N 3, -(x 0 - x 1)⟫ < 0 := by
      rw [inner_neg_right, F.inner_sub, F.zero 3 0 (by decide)]
      have := F.neg 3 1 (by decide)
      linarith
    have m2 : ⟪F.N 2, -(x 0 - x 1)⟫ < 0 := by
      rw [inner_neg_right, F.inner_sub, F.zero 2 0 (by decide)]
      have := F.neg 2 1 (by decide)
      linarith
    exact mmW_closer F (Wn x) (-(x 0 - x 1)) (x 6 - x 1) (lp_pos (sp n6)) (lp_pos (sp n7))
      (fd_of n2.le (fun _ => m2)) (fd_of h3 (fun _ => m3)) (lp_neg (sc n4))
      (fd_of (sc n5).le (fun h => absurd h (sc n5).ne)) (class8 hn8e) (by linarith) (by linarith)
      (by linarith) z43

/-- corollary: `b2 = <x5 - x0, x2 - x0> > 0` on the Wsign survivor of `b17_wsign`. -/
theorem wsign_b2_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (h : 0 < ⟪F.N 3, Wn x⟫) :
    0 < ⟪x 5 - x 0, x 2 - x 0⟫ := by
  obtain ⟨hA, hB, hM, -⟩ := v012_pos_of_ob1 F hO
  have hAB : 0 < A025 x + B025 x := by unfold A025 B025; linarith
  have hc0 : 0 < (Yf x 5 2 * (A025 x + B025 x))⁻¹ := inv_pos.2 (mul_pos (yf52_pos' F) hAB)
  rw [inner_Wn F 3] at h
  have hpos : 0 < ⟪F.N 3, -V025 x⟫ := by
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg hc0.le (neg_nonneg.2 hn)]
  rw [← Minimality.C2Tie.n3_V025_neg_iff F]
  rw [inner_neg_right] at hpos
  linarith

end Minimality.B17S8
