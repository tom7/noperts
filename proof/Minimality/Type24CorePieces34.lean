module

public import Minimality.Type24CorePieces33

/-!
# Type 24 Core Pieces 34 (Task HT)

Closes `OB1UF4TieX`:
- Non-vacuity witness `(ht_ex_x, ht_ex_F)` with all 9 facets strict, `⟪F.N 4, x 3 - x 2⟫ = 0`,
  `C164Crown06 x`, and all `OB1UF4TieX` hypotheses (`ht_witness`).
- Branch 0 (`⟪F.N 4, x 3 - x 2⟫ = 0`): `ht_branch0`.
- Branch 1 (`0 < ⟪F.N 4, x 3 - x 2⟫`, `¬ Ob1u3E0Dist x`, `¬ F4TieHK x F`): `ht_branch1`.
- Combined bridge: `ht_ob1UF4TieX : OB1UF4TieX`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Split Minimality.T24.TwoCone

variable {x : Fin 7 → ℝ³}

/-! ## Non-vacuity witness for `OB1UF4TieX` (Branch 0 + `C164Crown06`) -/

noncomputable def ht_ex_x : Fin 7 → ℝ³ := ![
  !₂[6, 0, 0],
  !₂[0, 0, 0],
  !₂[0, 1, 0],
  !₂[31/10, 27/20, 25/4],
  !₂[115905/37076, 1/4, 15/2],
  !₂[146/31, 5/2, 1/2],
  !₂[0, 0, 5]
]

noncomputable def ht_ex_N : Fin 9 → ℝ³ := ![
  !₂[0, 0, -6],
  !₂[0, -30, 0],
  !₂[1/2, 3, -425/31],
  !₂[137/16, 561837/148304, 467855/148304],
  !₂[5/4, -1135665/37076, 3/2],
  !₂[-5, 0, 0],
  !₂[-46/5, 17289/620, 1861/620],
  !₂[-8, 31/2, 31/10],
  !₂[-49/16, 569831/148304, 2554757/741520]
]

noncomputable def ht_ex_F : S0xFac 9 s0x_S24 ht_ex_x where
  f t p := ⟪ht_ex_N t, p⟫ + (![0, 0, -3, -411/8, -15/2, 0, -17289/620, -31/2, -2554757/148304] : Fin 9 → ℝ) t
  N := ht_ex_N
  hN t p q := by simp only [inner_sub_right]; ring
  zero t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      simp [ht_ex_N, ht_ex_x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  neg t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      simp [ht_ex_N, ht_ex_x, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

/-! ## Branch 0: `⟪F.N 4, x 3 - x 2⟫ = 0` -/

private lemma ht_cross_eq_zero_smul (a u v : ℝ³) (h : cross u v = 0) :
    ⟪a, u⟫ • v = ⟪a, v⟫ • u := by
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  have h2 := congrArg (· 2) h
  simp [cross] at h0 h1 h2
  ext i
  fin_cases i <;>
    simp [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_three]
  · linear_combination a.ofLp 2 * h1 - a.ofLp 1 * h2
  · linear_combination a.ofLp 0 * h2 - a.ofLp 2 * h0
  · linear_combination a.ofLp 1 * h0 - a.ofLp 0 * h1

private lemma ht_cross_cross_eq (a u v : ℝ³) :
    cross a (cross u v) = ⟪a, v⟫ • u - ⟪a, u⟫ • v := by
  ext i
  fin_cases i <;>
    simp [cross, PiLp.inner_apply, Fin.sum_univ_three] <;>
    ring

private lemma ht_cross_236_ne_zero (F : S0xFac 9 s0x_S24 x) :
    cross (x 3 - x 2) (x 6 - x 2) ≠ 0 := by
  intro hcr
  have h32_ne : x 3 - x 2 ≠ 0 :=
    sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (3 : Fin 7) ≠ 2))
  have hsm := ht_cross_eq_zero_smul (x 3 - x 2) (x 3 - x 2) (x 6 - x 2) hcr
  have h63 : ⟪F.N 6, x 3 - x 2⟫ = 0 := by
    rw [← F.hN 6 (x 3) (x 2), F.zero 6 3 (by decide), F.zero 6 2 (by decide), sub_self]
  have h66 : ⟪F.N 6, x 6 - x 2⟫ < 0 := by
    rw [← F.hN 6 (x 6) (x 2), F.zero 6 2 (by decide), sub_zero]; exact F.neg 6 6 (by decide)
  have hn : 0 < ⟪x 3 - x 2, x 3 - x 2⟫ := real_inner_self_pos.mpr h32_ne
  have heq := congrArg (fun v => ⟪F.N 6, v⟫) hsm
  simp only [real_inner_smul_right, h63, mul_zero] at heq
  rcases mul_eq_zero.mp heq with h | h
  · exact hn.ne' h
  · exact h66.ne h

private lemma ht_kv_eq_smul_E0 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (h40 : ⟪F.N 4, x 3 - x 2⟫ = 0) :
    ∃ κ : ℝ, 0 < κ ∧ ob1uKv x = κ • (x 3 - x 2) := by
  have T := type24OfFac F
  obtain ⟨_, h0, _, _, h3⟩ := Fibre236.h236_vals T
  have d4 := Minimality.T24.A20.pencil236_decomp F 4
  have d0 := Minimality.T24.A20.pencil236_decomp F 0
  have d3 := Minimality.T24.A20.pencil236_decomp F 3
  rw [ob1u_h236_eq] at d4 d0 d3
  rw [T.oblX0_zero', Type24.oblX6_zero (x := x), h0] at d0
  rw [h3] at d3
  set U := Minimality.T24.A10.u07 x
  have e1 : 0 < ⟪F.N 4, x 6 - x 2⟫ := a236_N4_E1 F
  have hk0 : ⟪F.N 4, ob1uKv x⟫ = 0 := by
    rw [ob1uKv, inner_sub_right, real_inner_smul_right, real_inner_smul_right, ← F.hN 4 (x 4) (x 6),
      ← F.hN 4 (x 0) (x 6), F.zero 4 4 (by decide), F.zero 4 6 (by decide), F.zero 4 0 (by decide)]
    ring
  set A := (1 + omega3 x) * oblX0 x 4 - Fibre236.h236 x 4
  set C := (1 + omega3 x) * (oblX6 x 4 - 1) + Fibre236.h236 x 4
  set A' := oblX0 x 3
  set C' := oblX6 x 3
  have hkv : ob1uKv x = A • U + C • (x 6 - x 2) := by
    have : ob1uKv x = (1 + omega3 x) • ((x 4 - x 2) - (x 6 - x 2)) -
        Fibre236.h236 x 4 • ((x 0 - x 2) - (x 6 - x 2)) := by
      rw [ob1uKv, h0]; congr 2 <;> abel
    rw [this, d4, d0]; module
  have hw : x 3 - x 2 = A' • U + C' • (x 6 - x 2) := by rw [d3]; module
  have hA' : 0 < A' := T.X0_pos (v := 3) (by decide)
  have hA : 0 < A := by
    have e4 := T.eq4
    have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
    have : A = oblX2 x 4 * (1 + omega4 x) := by simp only [A, Fibre236.h236]; linear_combination e4
    rw [this]; exact mul_pos hb4 (by linarith [hC.2.1])
  have ik : A * ⟪F.N 4, U⟫ + C * ⟪F.N 4, x 6 - x 2⟫ = 0 := by
    rw [← hk0, hkv, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have iw : A' * ⟪F.N 4, U⟫ + C' * ⟪F.N 4, x 6 - x 2⟫ = 0 := by
    rw [← h40, hw, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  refine ⟨A / A', div_pos hA hA', ?_⟩
  have hC' : C = A / A' * C' := by
    field_simp
    have : (C * A' - A * C') * ⟪F.N 4, x 6 - x 2⟫ = 0 := by linear_combination A' * ik - A * iw
    linarith [(mul_eq_zero.mp this).resolve_right e1.ne']
  rw [hkv, hw, smul_add, smul_smul, smul_smul, hC', div_mul_cancel₀ A hA'.ne']

private lemma ht_K_nonpos_of_crown06 (F : S0xFac 9 s0x_S24 x) (ha3 : 0 < ⟪F.N 3, a2u x⟫)
    (hcr : C164Crown06 x) : C164K x ≤ 0 := by
  have hid := C164K_identity x
  have hh4 : 0 < Fibre236.h236 x 4 := h236_pos_of_fac F (v := 4) (by decide)
  have h40 : Fibre236.h236 x 4 < Fibre236.h236 x 0 := h236_lt_of_phi3u F ha3
  dsimp only [C164Crown06] at hcr
  have c0 : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 0, x 4 - x 3⟫ := le_trans (le_max_right _ _) (le_trans hcr (min_le_left _ _))
  have c6 : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 6, x 4 - x 3⟫ := le_trans (le_max_right _ _) (le_trans hcr (min_le_right _ _))
  have q1 := mul_nonpos_of_nonneg_of_nonpos hh4.le (sub_nonpos.mpr c0)
  have q2 := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr h40).le (sub_nonpos.mpr c6)
  linarith

private lemma ht_not_crown65_E0 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hP : C164EndShape x)
    (h40 : ⟪F.N 4, x 3 - x 2⟫ = 0) (ha3 : 0 < ⟪F.N 3, a2u x⟫) :
    ¬ (max ⟪x 0, x 3 - x 2⟫ ⟪x 3, x 3 - x 2⟫ ≤ min ⟪x 6, x 3 - x 2⟫ ⟪x 5, x 3 - x 2⟫) := by
  intro hc
  have h05 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 5, x 3 - x 2⟫ := le_trans (le_max_left _ _) (hc.trans (min_le_right _ _))
  have h36 : ⟪x 3, x 3 - x 2⟫ ≤ ⟪x 6, x 3 - x 2⟫ := le_trans (le_max_right _ _) (hc.trans (min_le_left _ _))
  have h35 : ⟪x 3, x 3 - x 2⟫ ≤ ⟪x 5, x 3 - x 2⟫ := le_trans (le_max_right _ _) (hc.trans (min_le_right _ _))
  have T := type24OfFac F
  obtain ⟨s, t, hs, hs1, ht, _, hdec⟩ := ob1u_decomp F hP
  obtain ⟨κ, hκ, hk⟩ := ht_kv_eq_smul_E0 F hC h40
  have hh0 : 0 < Fibre236.h236 x 0 := h236_pos_of_fac F (v := 0) (by decide)
  have hh4 : 0 < Fibre236.h236 x 4 := h236_pos_of_fac F (v := 4) (by decide)
  have hh5 : 0 < Fibre236.h236 x 5 := h236_pos_of_fac F (v := 5) (by decide)
  have h40' : Fibre236.h236 x 4 < Fibre236.h236 x 0 := h236_lt_of_phi3u F ha3
  have hD : t * Fibre236.h236 x 5 = (t + s - 1) * Fibre236.h236 x 0 - s * Fibre236.h236 x 4 := by
    have e := Minimality.T24.OSpec.dw_aff F hdec 7
    rw [ob1u_f7_eq F 3, ob1u_f7_eq F 0, ob1u_f7_eq F 4, ob1u_f7_eq F 5, (Fibre236.h236_vals T).2.2.2.2] at e
    have hf1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
    have : F.f 7 (x 1) * (t * Fibre236.h236 x 5 -
        ((t + s - 1) * Fibre236.h236 x 0 - s * Fibre236.h236 x 4)) = 0 := by linear_combination -e
    linarith [(mul_eq_zero.mp this).resolve_left hf1.ne]
  have hid : ((t + s - 1) * Fibre236.h236 x 0 - s * Fibre236.h236 x 4) • (x 0 - x 5) -
      (s * (Fibre236.h236 x 0 - Fibre236.h236 x 4)) • (x 6 - x 3) -
      ((1 - s) * Fibre236.h236 x 0 + s * Fibre236.h236 x 4) • (x 5 - x 3) -
      s • ob1uKv x = 0 := by
    have h3 : x 3 = x 0 + (s • (x 4 - x 0) + t • (x 5 - x 0)) := by rw [← hdec]; abel
    rw [h3, ob1uKv]; module
  have hz := congrArg (fun y => ⟪y, x 3 - x 2⟫) hid
  simp only [inner_sub_left, real_inner_smul_left, inner_zero_left] at hz
  have hkw : 0 < ⟪ob1uKv x, x 3 - x 2⟫ := by
    have h32_ne : x 3 - x 2 ≠ 0 :=
      sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (3 : Fin 7) ≠ 2))
    rw [hk, real_inner_smul_left]
    exact mul_pos hκ (real_inner_self_pos.mpr h32_ne)
  have p1 := mul_nonpos_of_nonneg_of_nonpos
    (by rw [← hD]; exact (mul_pos ht hh5).le :
      (0 : ℝ) ≤ (t + s - 1) * Fibre236.h236 x 0 - s * Fibre236.h236 x 4)
    (sub_nonpos.mpr h05)
  have p2 := mul_nonneg (mul_pos hs (sub_pos.mpr h40')).le (sub_nonneg.mpr h36)
  have p3 := mul_nonneg (by nlinarith : (0 : ℝ) ≤ (1 - s) * Fibre236.h236 x 0 + s * Fibre236.h236 x 4)
    (sub_nonneg.mpr h35)
  have p4 := mul_pos hs hkw
  linarith

private lemma ht_not_crown03_E0 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hP : C164EndShape x)
    (h40 : ⟪F.N 4, x 3 - x 2⟫ = 0) (hK : C164K x ≤ 0)
    (hnt : ¬ (⟪x 3, x 3 - x 2⟫ = ⟪x 5, x 3 - x 2⟫ ∧ ⟪x 0, x 3 - x 2⟫ = ⟪x 5, x 3 - x 2⟫)) :
    ¬ (max ⟪x 6, x 3 - x 2⟫ ⟪x 5, x 3 - x 2⟫ ≤ min ⟪x 0, x 3 - x 2⟫ ⟪x 3, x 3 - x 2⟫) := by
  intro hc
  obtain ⟨s, t, hs, hs1, _, hst, hdec⟩ := ob1u_decomp F hP
  obtain ⟨κ, hκ, hk⟩ := ht_kv_eq_smul_E0 F hC h40
  have L3 := ob1u3_identityL3 hdec (x 3 - x 2)
  have h50 : ⟪x 5, x 3 - x 2⟫ ≤ ⟪x 0, x 3 - x 2⟫ := le_trans (le_max_right _ _) (hc.trans (min_le_left _ _))
  have h53 : ⟪x 5, x 3 - x 2⟫ ≤ ⟪x 3, x 3 - x 2⟫ := le_trans (le_max_right _ _) (hc.trans (min_le_right _ _))
  have hKe : C164K x = κ * (⟪x 4, x 3 - x 2⟫ - ⟪x 3, x 3 - x 2⟫) := by
    rw [ob1u_C164K_eq, hk, real_inner_smul_left, real_inner_comm, inner_sub_left]
  have hd : ⟪x 4, x 3 - x 2⟫ - ⟪x 3, x 3 - x 2⟫ ≤ 0 := by
    by_contra h; push Not at h; linarith [mul_pos hκ h]
  have p1 := mul_nonneg (sub_pos.mpr hs1).le (sub_nonneg.mpr h53)
  have p2 := mul_nonneg (by linarith : (0 : ℝ) ≤ s + t - 1) (sub_nonneg.mpr h50)
  have p3 := mul_nonpos_of_nonneg_of_nonpos hs.le hd
  have hp1 : (1 - s) * (⟪x 3, x 3 - x 2⟫ - ⟪x 5, x 3 - x 2⟫) = 0 := by linarith
  have hp2 : (s + t - 1) * (⟪x 0, x 3 - x 2⟫ - ⟪x 5, x 3 - x 2⟫) = 0 := by linarith
  have h35 : ⟪x 3, x 3 - x 2⟫ = ⟪x 5, x 3 - x 2⟫ := by
    rcases mul_eq_zero.mp hp1 with h | h
    · linarith
    · linarith
  have h05 : ⟪x 0, x 3 - x 2⟫ = ⟪x 5, x 3 - x 2⟫ := by
    rcases mul_eq_zero.mp hp2 with h | h
    · linarith
    · linarith
  exact hnt ⟨h35, h05⟩

private lemma ht_fac_c0536t7_E0 (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (h40 : ⟪F.N 4, x 3 - x 2⟫ = 0) :
    ∀ i : Fin 3,
      0 < ⟪(wall_cell0536_t7_32_62 F).fac i, a236Seg x 0⟫ ∨
        ⟪(wall_cell0536_t7_32_62 F).fac i, a236Seg x 0⟫ = 0 ∧
          0 < ⟪(wall_cell0536_t7_32_62 F).fac i, x 6 - x 2⟫ := by
  have h10 : 0 < ⟪-F.N 1, x 3 - x 2⟫ := neg_N1_E0_pos F hb3
  have h30 : 0 < ⟪F.N 3, x 3 - x 2⟫ := a236_N3_E0 F
  have h41 : 0 < ⟪F.N 4, x 6 - x 2⟫ := a236_N4_E1 F
  have ha0 : a236Seg x 0 = x 3 - x 2 := by simp [a236Seg]
  intro i
  dsimp only [wall_cell0536_t7_32_62, cellWallOf]
  fin_cases i
  · left; rw [ha0]; exact h10
  · left; rw [ha0]; exact h30
  · right; rw [ha0]; exact ⟨h40, h41⟩

private lemma ht_branch0_no_persist (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hu : OB1URes x F) (hP : C164EndShape x) (hK : C164K x ≤ 0)
    (h40 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    (hPT : ¬ Ob1u3PersistTie x F)
    (hnt : ¬ (⟪x 3, x 3 - x 2⟫ = ⟪x 5, x 3 - x 2⟫ ∧ ⟪x 0, x 3 - x 2⟫ = ⟪x 5, x 3 - x 2⟫)) :
    ¬ WallE_cell0536_t7_32_62 x F := by
  have ha0 : a236Seg x 0 = x 3 - x 2 := by simp [a236Seg]
  have hw4 : a2w4 x F = x 3 - x 2 := by
    rw [a2w4, faceV3L4, h40, zero_div]; exact ha0
  simp only [Ob1u3PersistTie, hw4, not_or] at hPT
  obtain ⟨p06, p63, p35, p50⟩ := hPT
  have hnc65 : ¬ (max ⟪x 0, a236Seg x 0⟫ ⟪x 3, a236Seg x 0⟫ ≤
      min ⟪x 6, a236Seg x 0⟫ ⟪x 5, a236Seg x 0⟫) := by
    rw [ha0]; exact ht_not_crown65_E0 F hC hP h40 hu.2.1
  have hnc03 : ¬ (max ⟪x 6, a236Seg x 0⟫ ⟪x 5, a236Seg x 0⟫ ≤
      min ⟪x 0, a236Seg x 0⟫ ⟪x 3, a236Seg x 0⟫) := by
    rw [ha0]; exact ht_not_crown03_E0 F hC hP h40 hK hnt
  have hz0 : (1 - (0 : ℝ)) • (wall_cell0536_t7_32_62 F).E0 + (0 : ℝ) • (wall_cell0536_t7_32_62 F).E1 =
      x 3 - x 2 := by
    simp [wall_cell0536_t7_32_62, cellWallOf]
  have pg : ∀ {p q : ℝ³}, ¬ (⟪p, x 3 - x 2⟫ = ⟪q, x 3 - x 2⟫ ∧ ⟪p, x 6 - x 2⟫ = ⟪q, x 6 - x 2⟫) →
      Ob1u3PairGerm p q ((1 - (0 : ℝ)) • (wall_cell0536_t7_32_62 F).E0 +
        (0 : ℝ) • (wall_cell0536_t7_32_62 F).E1) (wall_cell0536_t7_32_62 F).E1 := by
    intro p q hne
    rw [hz0]
    by_cases h : ⟪p, x 3 - x 2⟫ = ⟪q, x 3 - x 2⟫
    · exact Or.inr ⟨h, fun h' => hne ⟨h, h'⟩⟩
    · exact Or.inl h
  exact ob1u3_not_wallE_of_germ4 (W := wall_cell0536_t7_32_62 F) rfl (le_refl 0) zero_lt_one rfl
    (ht_fac_c0536t7_E0 F hu.1 h40)
    (pg p06) (pg p63) (pg p35) (pg p50) hnc03 hnc65

private lemma ht_persistTie_smul_N7 (F : S0xFac 9 s0x_S24 x)
    {p q : Fin 7} (hpq_ne : p ≠ q)
    (hpq : ⟪x p, x 3 - x 2⟫ = ⟪x q, x 3 - x 2⟫ ∧ ⟪x p, x 6 - x 2⟫ = ⟪x q, x 6 - x 2⟫) :
    ∃ c : ℝ, c ≠ 0 ∧ x p - x q = c • F.N 7 := by
  have hne : cross (x 3 - x 2) (x 6 - x 2) ≠ 0 := ht_cross_236_ne_zero F
  set c236 := cross (x 3 - x 2) (x 6 - x 2)
  have h1 : ⟪x p - x q, x 3 - x 2⟫ = 0 := by rw [inner_sub_left, hpq.1, sub_self]
  have h2 : ⟪x p - x q, x 6 - x 2⟫ = 0 := by rw [inner_sub_left, hpq.2, sub_self]
  have hcr_pq : cross (x p - x q) c236 = 0 := by
    rw [ht_cross_cross_eq, h2, h1, zero_smul, zero_smul, sub_self]
  have h73 : ⟪F.N 7, x 3 - x 2⟫ = 0 := by
    rw [← F.hN 7 (x 3) (x 2), F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_self]
  have h76 : ⟪F.N 7, x 6 - x 2⟫ = 0 := by
    rw [← F.hN 7 (x 6) (x 2), F.zero 7 6 (by decide), F.zero 7 2 (by decide), sub_self]
  have hcr_N7 : cross (F.N 7) c236 = 0 := by
    rw [ht_cross_cross_eq, h76, h73, zero_smul, zero_smul, sub_self]
  have hsm1 := ht_cross_eq_zero_smul c236 (x p - x q) c236 hcr_pq
  have hsm2 := ht_cross_eq_zero_smul c236 (F.N 7) c236 hcr_N7
  have hc_pos : ⟪c236, c236⟫ ≠ 0 := (real_inner_self_pos.mpr hne).ne'
  have hN7c_ne : ⟪c236, F.N 7⟫ ≠ 0 := by
    intro h0
    have hN0 : ⟪c236, c236⟫ • F.N 7 = 0 := by rw [← hsm2, h0, zero_smul]
    have hN7_0 : F.N 7 = 0 := (smul_eq_zero.mp hN0).resolve_left hc_pos
    have h74 : ⟪F.N 7, x 4 - x 6⟫ < 0 := by
      rw [← F.hN 7 (x 4) (x 6), F.zero 7 6 (by decide), sub_zero]
      exact F.neg 7 4 (by decide)
    rw [hN7_0, inner_zero_left] at h74
    exact lt_irrefl 0 h74
  set c := ⟪c236, x p - x q⟫ / ⟪c236, F.N 7⟫
  have heq : x p - x q = c • F.N 7 := by
    apply smul_right_injective ℝ³ hc_pos
    calc ⟪c236, c236⟫ • (x p - x q) = ⟪c236, x p - x q⟫ • c236 := hsm1.symm
      _ = c • (⟪c236, F.N 7⟫ • c236) := by dsimp [c]; rw [smul_smul, div_mul_cancel₀ _ hN7c_ne]
      _ = c • (⟪c236, c236⟫ • F.N 7) := by rw [hsm2]
      _ = ⟪c236, c236⟫ • (c • F.N 7) := smul_comm _ _ _
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at heq
    exact hpq_ne ((EdgeViewLink.inj_of_fac24 F) (sub_eq_zero.mp heq))
  exact ⟨c, hc_ne, heq⟩

private noncomputable def ht_wK (x : Fin 7 → ℝ³) : ℝ³ :=
  Fibre236.h236 x 4 • (x 4 - x 0) + (Fibre236.h236 x 0 - Fibre236.h236 x 4) • (x 4 - x 6)

private lemma ht_wK_eq (x : Fin 7 → ℝ³) :
    ht_wK x = Fibre236.h236 x 0 • (x 4 - x 6) - Fibre236.h236 x 4 • (x 0 - x 6) := by
  dsimp [ht_wK]; module

private lemma ht_N7_eq_smul_eta (F : S0xFac 9 s0x_S24 x) :
    ∃ c : ℝ, 0 < c ∧ F.N 7 = c • Fibre236.eta236Vec x := by
  let T := M4.type24OfFac F
  have hne : cross (x 3 - x 2) (x 6 - x 2) ≠ 0 := ht_cross_236_ne_zero F
  set c236 := cross (x 3 - x 2) (x 6 - x 2)
  have hN7_cr : cross (F.N 7) c236 = 0 := by
    have h73 : ⟪F.N 7, x 3 - x 2⟫ = 0 := by
      rw [← F.hN 7 (x 3) (x 2), F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_self]
    have h76 : ⟪F.N 7, x 6 - x 2⟫ = 0 := by
      rw [← F.hN 7 (x 6) (x 2), F.zero 7 6 (by decide), F.zero 7 2 (by decide), sub_self]
    rw [ht_cross_cross_eq, h76, h73, zero_smul, zero_smul, sub_self]
  have heta_cr : cross (Fibre236.eta236Vec x) c236 = 0 := by
    have he3 : ⟪Fibre236.eta236Vec x, x 3 - x 2⟫ = 0 := by
      change Fibre236.eta236 x (x 3 - x 2) = 0
      rw [Fibre236.eta236_diff T 3 2, (Fibre236.h236_vals T).2.2.1, (Fibre236.h236_vals T).2.2.2.2, sub_self]
    have he6 : ⟪Fibre236.eta236Vec x, x 6 - x 2⟫ = 0 := by
      change Fibre236.eta236 x (x 6 - x 2) = 0
      rw [Fibre236.eta236_diff T 6 2, (Fibre236.h236_vals T).2.2.1, (Fibre236.h236_vals T).2.2.2.1, sub_self]
    rw [ht_cross_cross_eq, he6, he3, zero_smul, zero_smul, sub_self]
  have hsmN := ht_cross_eq_zero_smul c236 (F.N 7) c236 hN7_cr
  have hsmE := ht_cross_eq_zero_smul c236 (Fibre236.eta236Vec x) c236 heta_cr
  have hc_pos : ⟪c236, c236⟫ ≠ 0 := (real_inner_self_pos.mpr hne).ne'
  have hEc_ne : ⟪c236, Fibre236.eta236Vec x⟫ ≠ 0 := by
    intro h0
    have hE0 : ⟪c236, c236⟫ • Fibre236.eta236Vec x = 0 := by rw [← hsmE, h0, zero_smul]
    exact Fibre236.eta236Vec_ne_zero T.det_ne ((smul_eq_zero.mp hE0).resolve_left hc_pos)
  set c := ⟪c236, F.N 7⟫ / ⟪c236, Fibre236.eta236Vec x⟫
  have hN_eq : F.N 7 = c • Fibre236.eta236Vec x := by
    apply smul_right_injective ℝ³ hc_pos
    calc ⟪c236, c236⟫ • F.N 7 = ⟪c236, F.N 7⟫ • c236 := hsmN.symm
      _ = c • (⟪c236, Fibre236.eta236Vec x⟫ • c236) := by
          dsimp [c]; rw [smul_smul, div_mul_cancel₀ _ hEc_ne]
      _ = c • (⟪c236, c236⟫ • Fibre236.eta236Vec x) := by rw [hsmE]
      _ = ⟪c236, c236⟫ • (c • Fibre236.eta236Vec x) := smul_comm _ _ _
  have hc_pos' : 0 < c := by
    have h70 : ⟪F.N 7, x 0 - x 2⟫ < 0 := by
      rw [← F.hN 7 (x 0) (x 2), F.zero 7 2 (by decide), sub_zero]; exact F.neg 7 0 (by decide)
    rw [hN_eq, real_inner_smul_left] at h70
    change c * Fibre236.eta236 x (x 0 - x 2) < 0 at h70
    rw [Fibre236.eta236_diff T 0 2, (Fibre236.h236_vals T).2.2.1, zero_sub] at h70
    have h236_0 : 0 < Fibre236.h236 x 0 := h236_pos_of_fac F (v := 0) (by decide)
    nlinarith
  exact ⟨c, hc_pos', hN_eq⟩

private lemma ht_N7_wK_zero (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 7, ht_wK x⟫ = 0 := by
  let T := M4.type24OfFac F
  obtain ⟨c, _, hN_eq⟩ := ht_N7_eq_smul_eta F
  have heta_wK : Fibre236.eta236 x (ht_wK x) = 0 := by
    rw [ht_wK_eq]
    change ⟪Fibre236.eta236Vec x, Fibre236.h236 x 0 • (x 4 - x 6) - Fibre236.h236 x 4 • (x 0 - x 6)⟫ = 0
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    have d46 : Fibre236.eta236 x (x 4 - x 6) = Fibre236.h236 x 6 - Fibre236.h236 x 4 := Fibre236.eta236_diff T 4 6
    have d06 : Fibre236.eta236 x (x 0 - x 6) = Fibre236.h236 x 6 - Fibre236.h236 x 0 := Fibre236.eta236_diff T 0 6
    change Fibre236.h236 x 0 * Fibre236.eta236 x (x 4 - x 6) -
      Fibre236.h236 x 4 * Fibre236.eta236 x (x 0 - x 6) = 0
    rw [d46, d06, (Fibre236.h236_vals T).2.2.2.1]; ring
  rw [hN_eq, real_inner_smul_left]
  change c * Fibre236.eta236 x (ht_wK x) = 0
  rw [heta_wK, mul_zero]

private lemma ht_wK_eq_ob1uKv (F : S0xFac 9 s0x_S24 x) :
    ht_wK x = ob1uKv x := by
  let T := M4.type24OfFac F
  rw [ht_wK_eq, ob1uKv, (Fibre236.h236_vals T).2.1]

private lemma ht_N0_wK_pos (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (h40 : ⟪F.N 4, x 3 - x 2⟫ = 0) :
    0 < ⟪-F.N 0, ht_wK x⟫ := by
  obtain ⟨κ, hκ, hk⟩ := ht_kv_eq_smul_E0 F hC h40
  rw [ht_wK_eq_ob1uKv F, hk, real_inner_smul_right]
  refine mul_pos hκ ?_
  rw [inner_neg_left, neg_pos, ← F.hN 0 (x 3) (x 2), F.zero 0 2 (by decide), sub_zero]
  exact F.neg 0 3 (by decide)

private lemma ht_N5_wK_pos (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (h40 : ⟪F.N 4, x 3 - x 2⟫ = 0) :
    0 < ⟪-F.N 5, ht_wK x⟫ := by
  obtain ⟨κ, hκ, hk⟩ := ht_kv_eq_smul_E0 F hC h40
  rw [ht_wK_eq_ob1uKv F, hk, real_inner_smul_right]
  refine mul_pos hκ ?_
  rw [inner_neg_left, neg_pos, ← F.hN 5 (x 3) (x 2), F.zero 5 2 (by decide), sub_zero]
  exact F.neg 5 3 (by decide)

private lemma ht_N2_wK_pos (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (h40 : ⟪F.N 4, x 3 - x 2⟫ = 0) :
    0 < ⟪-F.N 2, ht_wK x⟫ := by
  obtain ⟨κ, hκ, hk⟩ := ht_kv_eq_smul_E0 F hC h40
  rw [ht_wK_eq_ob1uKv F, hk, real_inner_smul_right]
  exact mul_pos hκ (ob1u2_negN2_E0_pos F)

private lemma ht_no_persistTie_63 (F : S0xFac 9 s0x_S24 x) :
    ¬ (⟪x 6, x 3 - x 2⟫ = ⟪x 3, x 3 - x 2⟫ ∧ ⟪x 6, x 6 - x 2⟫ = ⟪x 3, x 6 - x 2⟫) := by
  rintro ⟨hE0, hE1⟩
  have h63_ne : x 6 - x 3 ≠ 0 :=
    sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (6 : Fin 7) ≠ 3))
  have h1 : ⟪x 6 - x 3, x 3 - x 2⟫ = 0 := by rw [inner_sub_left, hE0, sub_self]
  have h2 : ⟪x 6 - x 3, x 6 - x 2⟫ = 0 := by rw [inner_sub_left, hE1, sub_self]
  have h0 : ⟪x 6 - x 3, x 6 - x 3⟫ = 0 := by
    nth_rw 2 [show x 6 - x 3 = (x 6 - x 2) - (x 3 - x 2) by abel]
    rw [inner_sub_right, h2, h1, sub_self]
  exact (real_inner_self_pos.mpr h63_ne).ne' h0

private lemma ht_no_persistTie_26 (F : S0xFac 9 s0x_S24 x) :
    ¬ (⟪x 2, x 3 - x 2⟫ = ⟪x 6, x 3 - x 2⟫ ∧ ⟪x 2, x 6 - x 2⟫ = ⟪x 6, x 6 - x 2⟫) := by
  rintro ⟨_, hE1⟩
  have h62_ne : x 6 - x 2 ≠ 0 :=
    sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (6 : Fin 7) ≠ 2))
  have h0 : ⟪x 6 - x 2, x 6 - x 2⟫ = 0 := by
    rw [inner_sub_left, hE1.symm, sub_self]
  exact (real_inner_self_pos.mpr h62_ne).ne' h0

private lemma ht_segLet_of_germ_E0 {ι : Type*} [Fintype ι] [Nonempty ι] (E0 E1 : ℝ³) (forms : ι → ℝ³)
    (hg : ∀ i, 0 < ⟪forms i, E0⟫ ∨ (⟪forms i, E0⟫ = 0 ∧ 0 < ⟪forms i, E1⟫)) :
    SegLet forms E0 E1 := by
  have hex : ∀ i : ι, ∃ e : ℝ, 0 < e ∧
      ∀ t : ℝ, 0 < t → t < e → 0 < ⟪forms i, (1 - t) • E0 + t • E1⟫ := by
    intro i
    rcases hg i with h0 | ⟨h0, h1⟩
    · refine ⟨⟪forms i, E0⟫ / (|⟪forms i, E1 - E0⟫| + 1), div_pos h0 (by positivity),
        fun t ht0 hte => ?_⟩
      have hdiff : (1 - t) • E0 + t • E1 = E0 + t • (E1 - E0) := by module
      rw [hdiff, inner_add_right, real_inner_smul_right]
      have hbd : |t * ⟪forms i, E1 - E0⟫| < ⟪forms i, E0⟫ := by
        rw [abs_mul, abs_of_pos ht0]
        have hpos : 0 < |⟪forms i, E1 - E0⟫| + 1 := by positivity
        calc t * |⟪forms i, E1 - E0⟫|
            ≤ t * (|⟪forms i, E1 - E0⟫| + 1) := by nlinarith [ht0.le]
          _ < (⟪forms i, E0⟫ / (|⟪forms i, E1 - E0⟫| + 1)) * (|⟪forms i, E1 - E0⟫| + 1) :=
              mul_lt_mul_of_pos_right hte hpos
          _ = ⟪forms i, E0⟫ := by field_simp
      linarith [neg_abs_le (t * ⟪forms i, E1 - E0⟫)]
    · refine ⟨1, zero_lt_one, fun t ht0 _ => ?_⟩
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h0, mul_zero, zero_add]
      exact mul_pos ht0 h1
  choose ef hef_pos hef using hex
  let e_min := Finset.univ.inf' Finset.univ_nonempty ef
  have he_min : 0 < e_min := (Finset.lt_inf'_iff _).2 (fun i _ => hef_pos i)
  set t0 := min 1 e_min / 2
  have ht0_pos : 0 < t0 := by dsimp [t0]; positivity
  have ht0_lt1 : t0 < 1 := by
    have : t0 ≤ 1 / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  refine (segLet_iff _ _ _).2 ⟨t0, ht0_pos, ht0_lt1, fun i => ?_⟩
  have h1 : min 1 e_min ≤ ef i :=
    le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ i))
  have h2 : t0 ≤ ef i / 2 := div_le_div_of_nonneg_right h1 (by norm_num)
  exact hef i t0 ht0_pos (by linarith [hef_pos i])

private lemma ht_branch0_cellP_of_triplePt_lt (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hu : OB1URes x F) (_hP : C164EndShape x) (hcr : C164Crown06 x)
    (h40 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    (hz35 : ⟪x 3, x 3 - x 2⟫ = ⟪x 5, x 3 - x 2⟫)
    (hz05 : ⟪x 0, x 3 - x 2⟫ = ⟪x 5, x 3 - x 2⟫)
    (hz40 : ⟪x 4, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (hz65 : ⟪x 6, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫)
    (h50_lt : ⟪x 5, x 6 - x 2⟫ < ⟪x 0, x 6 - x 2⟫) :
    OB1CloseWallsX x F := by
  have hK0 : C164K x = 0 := by
    obtain ⟨κ, _, hk⟩ := ht_kv_eq_smul_E0 F hC h40
    rw [ob1u_C164K_eq, hk, real_inner_smul_left, real_inner_comm, inner_sub_left, hz40, hz35, hz05, sub_self, mul_zero]
  have h40_w : ⟪x 4, x 4 - x 3⟫ = ⟪x 0, x 4 - x 3⟫ := by
    have hid := C164K_identity x
    have hh4 : 0 < Fibre236.h236 x 4 := h236_pos_of_fac F (v := 4) (by decide)
    have h40' : Fibre236.h236 x 4 < Fibre236.h236 x 0 := h236_lt_of_phi3u F hu.2.1
    dsimp only [C164Crown06] at hcr
    have c0 : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 0, x 4 - x 3⟫ := le_trans (le_max_right _ _) (le_trans hcr (min_le_left _ _))
    have c6 : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 6, x 4 - x 3⟫ := le_trans (le_max_right _ _) (le_trans hcr (min_le_right _ _))
    have q1 := mul_nonpos_of_nonneg_of_nonpos hh4.le (sub_nonpos.mpr c0)
    have q2 := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr h40').le (sub_nonpos.mpr c6)
    have hq1 : Fibre236.h236 x 4 * (⟪x 4, x 4 - x 3⟫ - ⟪x 0, x 4 - x 3⟫) = 0 := by linarith
    rcases mul_eq_zero.mp hq1 with h | h
    · linarith
    · linarith
  have h04_46 : 0 < ⟪x 0 - x 4, x 4 - x 6⟫ := by
    obtain ⟨κ, hκ, hk⟩ := ht_kv_eq_smul_E0 F hC h40
    have hh4 : 0 < Fibre236.h236 x 4 := h236_pos_of_fac F (v := 4) (by decide)
    have h40' : Fibre236.h236 x 4 < Fibre236.h236 x 0 := h236_lt_of_phi3u F hu.2.1
    have h40_ne : x 4 - x 0 ≠ 0 :=
      sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (4 : Fin 7) ≠ 0))
    have hkv0 : ⟪ob1uKv x, x 4 - x 0⟫ = 0 := by
      rw [hk, real_inner_smul_left, real_inner_comm, inner_sub_left, hz40, sub_self, mul_zero]
    have heq : ob1uKv x = (Fibre236.h236 x 0 - Fibre236.h236 x 4) • (x 4 - x 6) +
        Fibre236.h236 x 4 • (x 4 - x 0) := by
      rw [ob1uKv]; module
    rw [heq, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hkv0
    have hpos : 0 < Fibre236.h236 x 4 * ⟪x 4 - x 0, x 4 - x 0⟫ :=
      mul_pos hh4 (real_inner_self_pos.mpr h40_ne)
    have hpos2 : 0 < (Fibre236.h236 x 0 - Fibre236.h236 x 4) * ⟪x 0 - x 4, x 4 - x 6⟫ := by
      rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left, real_inner_comm]
      linarith
    exact (mul_pos_iff.mp hpos2).elim (fun h => h.2) (fun h => absurd h.1 (sub_pos.mpr h40').not_gt)
  have h04_E1 : 0 < ⟪x 0 - x 4, x 3 - x 6⟫ := by
    have h36 : x 3 - x 6 = (x 4 - x 6) - (x 4 - x 3) := by abel
    have h04_43 : ⟪x 0 - x 4, x 4 - x 3⟫ = 0 := by rw [inner_sub_left, h40_w, sub_self]
    rw [h36, inner_sub_right, h04_43, sub_zero]
    exact h04_46
  have h50_E1P : 0 < ⟪x 5 - x 0, x 3 - x 6⟫ := by
    have h36 : x 3 - x 6 = (x 3 - x 2) - (x 6 - x 2) := by abel
    rw [h36, inner_sub_right, inner_sub_left, hz05, sub_self, zero_sub, neg_pos, inner_sub_left]
    linarith
  have h32_ne : x 3 - x 2 ≠ 0 :=
    sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (3 : Fin 7) ≠ 2))
  have hz23 : ⟪x 2, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ := by
    have hpos : 0 < ⟪x 3 - x 2, x 3 - x 2⟫ := real_inner_self_pos.mpr h32_ne
    rw [inner_sub_left] at hpos; linarith
  have hP_fac : ∀ i : Fin (wall_cellP_t7_32_36 F).n,
      0 < ⟪(wall_cellP_t7_32_36 F).fac i, x 3 - x 2⟫ ∨
        ⟪(wall_cellP_t7_32_36 F).fac i, x 3 - x 2⟫ = 0 ∧
          0 < ⟪(wall_cellP_t7_32_36 F).fac i, x 3 - x 6⟫ := by
    intro i; dsimp only [wall_cellP_t7_32_36, cellWallOf] at i ⊢; fin_cases i <;> dsimp
    · left; rw [inner_neg_left, neg_pos, ← F.hN 0 (x 3) (x 2), F.zero 0 2 (by decide), sub_zero]; exact F.neg 0 3 (by decide)
    · left; exact neg_N1_E0_pos F hu.1
    · left; exact ob1u2_negN2_E0_pos F
    · right; refine ⟨by rw [inner_neg_left, h40, neg_zero], ?_⟩
      rw [inner_neg_left, neg_pos, ← F.hN 4 (x 3) (x 6), F.zero 4 6 (by decide), sub_zero]; exact F.neg 4 3 (by decide)
  refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
  intro hW
  have : Nonempty (Fin (wall_cellP_t7_32_36 F).n ⊕ Fin cellP.k) := ⟨Sum.inr 0⟩
  have hPE0 : (wall_cellP_t7_32_36 F).E0 = x 3 - x 2 := rfl
  have hPE1 : (wall_cellP_t7_32_36 F).E1 = x 3 - x 6 := rfl
  have hfin5 : ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
  by_cases h26 : ⟪x 2, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫
  · refine hW.1 3 1 (ht_segLet_of_germ_E0 _ _ _ (fun j => ?_))
    rcases j with i | j
    · rw [hPE0, hPE1]; exact hP_fac i
    · rcases hfin5 j with rfl | rfl | rfl | rfl | rfl
      · change 0 < ⟪x 0 - x 4, x 3 - x 2⟫ ∨ ⟪x 0 - x 4, x 3 - x 2⟫ = 0 ∧ 0 < ⟪x 0 - x 4, x 3 - x 6⟫
        right; exact ⟨by rw [inner_sub_left, hz40, sub_self], h04_E1⟩
      · change 0 < ⟪x 4 - x 6, x 3 - x 2⟫ ∨ ⟪x 4 - x 6, x 3 - x 2⟫ = 0 ∧ 0 < ⟪x 4 - x 6, x 3 - x 6⟫
        left; rw [inner_sub_left]; linarith
      · change 0 < ⟪x 6 - x 2, x 3 - x 2⟫ ∨ ⟪x 6 - x 2, x 3 - x 2⟫ = 0 ∧ 0 < ⟪x 6 - x 2, x 3 - x 6⟫
        left; rw [inner_sub_left]; linarith
      · change 0 < ⟪x 5 - x 2, x 3 - x 2⟫ ∨ ⟪x 5 - x 2, x 3 - x 2⟫ = 0 ∧ 0 < ⟪x 5 - x 2, x 3 - x 6⟫
        left; rw [inner_sub_left]; linarith
      · change 0 < ⟪x 5 - x 0, x 3 - x 2⟫ ∨ ⟪x 5 - x 0, x 3 - x 2⟫ = 0 ∧ 0 < ⟪x 5 - x 0, x 3 - x 6⟫
        right; exact ⟨by rw [inner_sub_left, hz05, sub_self], h50_E1P⟩
  · have h62_le : ⟪x 6, x 3 - x 2⟫ ≤ ⟪x 2, x 3 - x 2⟫ := le_of_not_gt h26
    refine hW.1 2 2 (ht_segLet_of_germ_E0 _ _ _ (fun j => ?_))
    rcases j with i | j
    · rw [hPE0, hPE1]; exact hP_fac i
    · rcases hfin5 j with rfl | rfl | rfl | rfl | rfl
      · change 0 < ⟪x 0 - x 4, x 3 - x 2⟫ ∨ ⟪x 0 - x 4, x 3 - x 2⟫ = 0 ∧ 0 < ⟪x 0 - x 4, x 3 - x 6⟫
        right; exact ⟨by rw [inner_sub_left, hz40, sub_self], h04_E1⟩
      · change 0 < ⟪x 4 - x 6, x 3 - x 2⟫ ∨ ⟪x 4 - x 6, x 3 - x 2⟫ = 0 ∧ 0 < ⟪x 4 - x 6, x 3 - x 6⟫
        left; rw [inner_sub_left]; linarith
      · change 0 < ⟪x 2 - x 6, x 3 - x 2⟫ ∨ ⟪x 2 - x 6, x 3 - x 2⟫ = 0 ∧ 0 < ⟪x 2 - x 6, x 3 - x 6⟫
        rcases eq_or_lt_of_le h62_le with h62_eq | h62_lt
        · right; refine ⟨by rw [inner_sub_left, h62_eq, sub_self], ?_⟩
          have h62_ne : x 6 - x 2 ≠ 0 :=
            sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (6 : Fin 7) ≠ 2))
          have h36 : x 3 - x 6 = (x 3 - x 2) - (x 6 - x 2) := by abel
          rw [show x 2 - x 6 = -(x 6 - x 2) by abel, h36, inner_neg_left, inner_sub_right,
            show ⟪x 6 - x 2, x 3 - x 2⟫ = 0 by rw [inner_sub_left, h62_eq, sub_self], zero_sub, neg_neg]
          exact real_inner_self_pos.mpr h62_ne
        · left; rw [inner_sub_left]; linarith
      · change 0 < ⟪x 5 - x 2, x 3 - x 2⟫ ∨ ⟪x 5 - x 2, x 3 - x 2⟫ = 0 ∧ 0 < ⟪x 5 - x 2, x 3 - x 6⟫
        left; rw [inner_sub_left]; linarith
      · change 0 < ⟪x 5 - x 0, x 3 - x 2⟫ ∨ ⟪x 5 - x 0, x 3 - x 2⟫ = 0 ∧ 0 < ⟪x 5 - x 0, x 3 - x 6⟫
        right; exact ⟨by rw [inner_sub_left, hz05, sub_self], h50_E1P⟩

theorem ht_branch0_triplePt (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hu : OB1URes x F) (hP : C164EndShape x) (hcr : C164Crown06 x)
    (h40 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    (hPT : ¬ Ob1u3PersistTie x F)
    (hz35 : ⟪x 3, x 3 - x 2⟫ = ⟪x 5, x 3 - x 2⟫)
    (hz05 : ⟪x 0, x 3 - x 2⟫ = ⟪x 5, x 3 - x 2⟫) :
    OB1CloseWallsX x F := by
  have ha0 : a236Seg x 0 = x 3 - x 2 := by simp [a236Seg]
  have hw4 : a2w4 x F = x 3 - x 2 := by rw [a2w4, faceV3L4, h40, zero_div]; exact ha0
  simp only [Ob1u3PersistTie, hw4, not_or] at hPT
  obtain ⟨_, _, hp35, hp50⟩ := hPT
  have h35_E1 : ⟪x 3, x 6 - x 2⟫ ≠ ⟪x 5, x 6 - x 2⟫ := fun h => hp35 ⟨hz35, h⟩
  have h50_E1 : ⟪x 5, x 6 - x 2⟫ ≠ ⟪x 0, x 6 - x 2⟫ := fun h => hp50 ⟨hz05.symm, h⟩
  have hz65 : ⟪x 6, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫ := by
    by_contra h; push Not at h
    exact ht_not_crown65_E0 F hC hP h40 hu.2.1
      (max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith)))
  have hz40 : ⟪x 4, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫ := by
    obtain ⟨s, _, _, _, _, _, hdec⟩ := ob1u_decomp F hP
    have hd := congrArg (fun y => ⟪y, x 3 - x 2⟫) hdec
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at hd
    rw [hz35, ← hz05, sub_self, mul_zero, add_zero] at hd
    rcases mul_eq_zero.mp hd.symm with h | h
    · linarith
    · linarith
  have h0536_fac : ∀ i : Fin (wall_cell0536_t7_32_62 F).n,
      0 < ⟪(wall_cell0536_t7_32_62 F).fac i, x 3 - x 2⟫ ∨
        ⟪(wall_cell0536_t7_32_62 F).fac i, x 3 - x 2⟫ = 0 ∧
          0 < ⟪(wall_cell0536_t7_32_62 F).fac i, x 6 - x 2⟫ := by
    intro i; dsimp only [wall_cell0536_t7_32_62, cellWallOf] at i ⊢; fin_cases i
    · left; exact neg_N1_E0_pos F hu.1
    · left; exact a236_N3_E0 F
    · right; exact ⟨h40, a236_N4_E1 F⟩
  have : Nonempty (Fin (wall_cell0536_t7_32_62 F).n ⊕ Fin cell0536.k) := ⟨Sum.inr 0⟩
  have h0536E0 : (wall_cell0536_t7_32_62 F).E0 = x 3 - x 2 := rfl
  have h0536E1 : (wall_cell0536_t7_32_62 F).E1 = x 6 - x 2 := rfl
  have hfin4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  by_cases h05_E1 : ⟪x 0, x 6 - x 2⟫ < ⟪x 5, x 6 - x 2⟫
  · refine Or.inr ?_; intro hW
    by_cases h35_lt : ⟪x 3, x 6 - x 2⟫ < ⟪x 5, x 6 - x 2⟫
    · refine hW.1 1 2 (ht_segLet_of_germ_E0 _ _ _ (fun j => ?_))
      rcases j with i | j
      · rw [h0536E0, h0536E1]; exact h0536_fac i
      · rcases hfin4 j with rfl | rfl | rfl | rfl
        · change 0 < ⟪x 0 - x 6, x 3 - x 2⟫ ∨ ⟪x 0 - x 6, x 3 - x 2⟫ = 0 ∧ 0 < ⟪x 0 - x 6, x 6 - x 2⟫
          left; rw [inner_sub_left]; linarith
        · change 0 < ⟪x 3 - x 6, x 3 - x 2⟫ ∨ ⟪x 3 - x 6, x 3 - x 2⟫ = 0 ∧ 0 < ⟪x 3 - x 6, x 6 - x 2⟫
          left; rw [inner_sub_left]; linarith
        · change 0 < ⟪x 5 - x 3, x 3 - x 2⟫ ∨ ⟪x 5 - x 3, x 3 - x 2⟫ = 0 ∧ 0 < ⟪x 5 - x 3, x 6 - x 2⟫
          right; refine ⟨by rw [inner_sub_left]; linarith, by rw [inner_sub_left]; linarith⟩
        · change 0 < ⟪x 5 - x 0, x 3 - x 2⟫ ∨ ⟪x 5 - x 0, x 3 - x 2⟫ = 0 ∧ 0 < ⟪x 5 - x 0, x 6 - x 2⟫
          right; refine ⟨by rw [inner_sub_left]; linarith, by rw [inner_sub_left]; linarith⟩
    · have h53_E1 : ⟪x 5, x 6 - x 2⟫ < ⟪x 3, x 6 - x 2⟫ := lt_of_le_of_ne (le_of_not_gt h35_lt) h35_E1.symm
      refine hW.1 1 1 (ht_segLet_of_germ_E0 _ _ _ (fun j => ?_))
      rcases j with i | j
      · rw [h0536E0, h0536E1]; exact h0536_fac i
      · rcases hfin4 j with rfl | rfl | rfl | rfl
        · change 0 < ⟪x 0 - x 6, x 3 - x 2⟫ ∨ ⟪x 0 - x 6, x 3 - x 2⟫ = 0 ∧ 0 < ⟪x 0 - x 6, x 6 - x 2⟫
          left; rw [inner_sub_left]; linarith
        · change 0 < ⟪x 3 - x 6, x 3 - x 2⟫ ∨ ⟪x 3 - x 6, x 3 - x 2⟫ = 0 ∧ 0 < ⟪x 3 - x 6, x 6 - x 2⟫
          left; rw [inner_sub_left]; linarith
        · change 0 < ⟪x 3 - x 5, x 3 - x 2⟫ ∨ ⟪x 3 - x 5, x 3 - x 2⟫ = 0 ∧ 0 < ⟪x 3 - x 5, x 6 - x 2⟫
          right; refine ⟨by rw [inner_sub_left]; linarith, by rw [inner_sub_left]; linarith⟩
        · change 0 < ⟪x 5 - x 0, x 3 - x 2⟫ ∨ ⟪x 5 - x 0, x 3 - x 2⟫ = 0 ∧ 0 < ⟪x 5 - x 0, x 6 - x 2⟫
          right; refine ⟨by rw [inner_sub_left]; linarith, by rw [inner_sub_left]; linarith⟩
  · have h50_lt : ⟪x 5, x 6 - x 2⟫ < ⟪x 0, x 6 - x 2⟫ := lt_of_le_of_ne (le_of_not_gt h05_E1) h50_E1
    by_cases h35_lt : ⟪x 3, x 6 - x 2⟫ < ⟪x 5, x 6 - x 2⟫
    · refine Or.inr ?_; intro hW
      refine hW.1 1 3 (ht_segLet_of_germ_E0 _ _ _ (fun j => ?_))
      rcases j with i | j
      · rw [h0536E0, h0536E1]; exact h0536_fac i
      · rcases hfin4 j with rfl | rfl | rfl | rfl
        · change 0 < ⟪x 0 - x 6, x 3 - x 2⟫ ∨ ⟪x 0 - x 6, x 3 - x 2⟫ = 0 ∧ 0 < ⟪x 0 - x 6, x 6 - x 2⟫
          left; rw [inner_sub_left]; linarith
        · change 0 < ⟪x 3 - x 6, x 3 - x 2⟫ ∨ ⟪x 3 - x 6, x 3 - x 2⟫ = 0 ∧ 0 < ⟪x 3 - x 6, x 6 - x 2⟫
          left; rw [inner_sub_left]; linarith
        · change 0 < ⟪x 5 - x 3, x 3 - x 2⟫ ∨ ⟪x 5 - x 3, x 3 - x 2⟫ = 0 ∧ 0 < ⟪x 5 - x 3, x 6 - x 2⟫
          right; refine ⟨by rw [inner_sub_left]; linarith, by rw [inner_sub_left]; linarith⟩
        · change 0 < ⟪x 0 - x 5, x 3 - x 2⟫ ∨ ⟪x 0 - x 5, x 3 - x 2⟫ = 0 ∧ 0 < ⟪x 0 - x 5, x 6 - x 2⟫
          right; refine ⟨by rw [inner_sub_left]; linarith, by rw [inner_sub_left]; linarith⟩
    · have h53_E1 : ⟪x 5, x 6 - x 2⟫ < ⟪x 3, x 6 - x 2⟫ := lt_of_le_of_ne (le_of_not_gt h35_lt) h35_E1.symm
      exact ht_branch0_cellP_of_triplePt_lt F hC hu hP hcr h40 hz35 hz05 hz40 hz65 h50_lt

theorem ht_branch0_no_persist_all (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hu : OB1URes x F) (hP : C164EndShape x) (hcr : C164Crown06 x)
    (h40 : ⟪F.N 4, x 3 - x 2⟫ = 0) (hPT : ¬ Ob1u3PersistTie x F) :
    OB1CloseWallsX x F := by
  by_cases hnt : ⟪x 3, x 3 - x 2⟫ = ⟪x 5, x 3 - x 2⟫ ∧ ⟪x 0, x 3 - x 2⟫ = ⟪x 5, x 3 - x 2⟫
  · exact ht_branch0_triplePt F hC hu hP hcr h40 hPT hnt.1 hnt.2
  · exact Or.inr (ht_branch0_no_persist F hC hu hP (ht_K_nonpos_of_crown06 F hu.2.1 hcr) h40 hPT hnt)

private lemma ht_N7_x5_sub_x0_pos (F : S0xFac 9 s0x_S24 x) (hP : C164EndShape x)
    (ha3 : 0 < ⟪F.N 3, a2u x⟫) : 0 < ⟪F.N 7, x 5 - x 0⟫ := by
  have T := type24OfFac F
  obtain ⟨s, t, hs, hs1, ht, _, hdec⟩ := ob1u_decomp F hP
  have hh0 : 0 < Fibre236.h236 x 0 := h236_pos_of_fac F (v := 0) (by decide)
  have hh4 : 0 < Fibre236.h236 x 4 := h236_pos_of_fac F (v := 4) (by decide)
  have h40' : Fibre236.h236 x 4 < Fibre236.h236 x 0 := h236_lt_of_phi3u F ha3
  have e := Minimality.T24.OSpec.dw_aff F hdec 7
  rw [ob1u_f7_eq F 3, ob1u_f7_eq F 0, ob1u_f7_eq F 4, ob1u_f7_eq F 5, (Fibre236.h236_vals T).2.2.2.2] at e
  have hf1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have heq : F.f 7 (x 1) * (t * (Fibre236.h236 x 5 - Fibre236.h236 x 0) -
      ((s - 1) * Fibre236.h236 x 0 - s * Fibre236.h236 x 4)) = 0 := by linear_combination -e
  have hrel : t * (Fibre236.h236 x 5 - Fibre236.h236 x 0) =
      (s - 1) * Fibre236.h236 x 0 - s * Fibre236.h236 x 4 := by
    linarith [(mul_eq_zero.mp heq).resolve_left hf1.ne]
  have hneg : t * (Fibre236.h236 x 5 - Fibre236.h236 x 0) < 0 := by
    nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr hs1) hh0, mul_pos hs hh4]
  have h50_h : Fibre236.h236 x 5 < Fibre236.h236 x 0 := by
    rcases mul_neg_iff.mp hneg with h | h
    · linarith
    · exact absurd h.1 ht.not_gt
  obtain ⟨c, hc, hN7⟩ := ht_N7_eq_smul_eta F
  rw [hN7, real_inner_smul_left]
  change 0 < c * Fibre236.eta236 x (x 5 - x 0)
  rw [Fibre236.eta236_diff T 5 0]
  exact mul_pos hc (sub_pos.mpr h50_h)

private lemma ht_c0536_h_a1m0_pos (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hP : C164EndShape x)
    (ha3 : 0 < ⟪F.N 3, a2u x⟫) :
    0 < ⟪hForm (fun i => x (cell0536.r i)) (cellRimScalar cell0536 2 0 3 1 x) 1 0 ⟨3, by decide⟩,
      x 3 - x 2⟫ := by
  have T := type24OfFac F
  have hdet_ne : det24 x ≠ 0 := T.det_ne
  obtain ⟨s, t, hs, hs1, ht, _, hdec⟩ := ob1u_decomp F hP
  have ha3p : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hb3p : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hc3p : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hb43 : oblX2 x 4 < oblX2 x 3 := b4_lt_b3_of_phi3u F ha3
  have hc34 : oblX6 x 3 < oblX6 x 4 := hP.1
  have hrep3 := T.rep 3
  have hrep4 := T.rep 4
  have hrep5 := T.rep 5
  have hdet_e2 : Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = det24 x := by
    simp [det24, vol3, Split.det3]; ring
  have hdet_col : ∀ (a b c : ℝ) (u : ℝ³),
      u = a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1) →
      Split.det3 (x 0 - x 1) u (x 6 - x 1) = b * det24 x ∧
        Split.det3 (x 0 - x 1) (x 2 - x 1) u = c * det24 x := by
    intro a b c u hu
    rw [hu, ← hdet_e2]
    constructor <;> simp [Split.det3] <;> ring
  have h3_sub : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) +
      oblX6 x 3 • (x 6 - x 1) := by rw [hrep3]; abel
  have h4_sub : x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
      oblX6 x 4 • (x 6 - x 1) := by rw [hrep4]; abel
  have h5_sub : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) +
      oblX6 x 5 • (x 6 - x 1) := by rw [hrep5]; abel
  have hdec1 : x 3 - x 1 = (1 - s - t) • (x 0 - x 1) + s • (x 4 - x 1) + t • (x 5 - x 1) := by
    rw [show x 3 - x 1 = (x 3 - x 0) + (x 0 - x 1) by abel, hdec]
    have hx4 : x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) := by abel
    have hx5 : x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
    rw [hx4, hx5]; module
  have hdec_lin : x 3 - x 1 = ((1 - s - t) + s * oblX0 x 4 + t * oblX0 x 5) • (x 0 - x 1) +
      (s * oblX2 x 4 + t * oblX2 x 5) • (x 2 - x 1) +
      (s * oblX6 x 4 + t * oblX6 x 5) • (x 6 - x 1) := by
    rw [hdec1, h4_sub, h5_sub]; module
  have hb_dec : oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5 := by
    have h1 := (hdet_col _ _ _ _ h3_sub).1
    have h2 := (hdet_col _ _ _ _ hdec_lin).1
    have hmul : (oblX2 x 3 - (s * oblX2 x 4 + t * oblX2 x 5)) * det24 x = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdet_ne)
  have hc_dec : oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
    have h1 := (hdet_col _ _ _ _ h3_sub).2
    have h2 := (hdet_col _ _ _ _ hdec_lin).2
    have hmul : (oblX6 x 3 - (s * oblX6 x 4 + t * oblX6 x 5)) * det24 x = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdet_ne)
  have hbc_pos : 0 < oblX2 x 5 * oblX6 x 3 - oblX2 x 3 * oblX6 x 5 := by
    have htb : (1 - s) * oblX2 x 3 < t * oblX2 x 5 := by nlinarith
    have htc : t * oblX6 x 5 < (1 - s) * oblX6 x 3 := by nlinarith
    have h1 : (1 - s) * oblX2 x 3 * oblX6 x 3 < t * oblX2 x 5 * oblX6 x 3 :=
      mul_lt_mul_of_pos_right htb hc3p
    have h2 : t * oblX6 x 5 * oblX2 x 3 < (1 - s) * oblX6 x 3 * oblX2 x 3 :=
      mul_lt_mul_of_pos_right htc hb3p
    have hmul : 0 < t * (oblX2 x 5 * oblX6 x 3 - oblX2 x 3 * oblX6 x 5) := by linarith
    exact (mul_pos_iff.mp hmul).elim (fun h => h.2) (fun h => absurd h.1 ht.asymm)
  have hs_det : Split.det3 (x 5 - x 3) (x 0 - x 3) (x 1 - x 3) =
      (oblX2 x 5 * oblX6 x 3 - oblX2 x 3 * oblX6 x 5) * det24 x := by
    have hx53 : x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) := by abel
    have hx03 : x 0 - x 3 = (x 0 - x 1) - (x 3 - x 1) := by abel
    have hx13 : x 1 - x 3 = -(x 3 - x 1) := by abel
    rw [hx53, hx03, hx13, h5_sub, h3_sub, ← hdet_e2]
    simp [Split.det3]; ring
  have hdet_prod1 : 0 < det24 x * Split.det3 (x 5 - x 3) (x 0 - x 3) (x 1 - x 3) := by
    rw [hs_det]
    have hsq : 0 < det24 x * det24 x := mul_self_pos.mpr hdet_ne
    nlinarith
  have h362_det : Split.det3 (x 3 - x 2) (x 6 - x 2) (x 0 - x 2) =
      (oblX0 x 3 + oblX2 x 3 - 1 + oblX6 x 3) * det24 x := by
    have hx32 : x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
    have hx62 : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
    have hx02 : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
    rw [hx32, hx62, hx02, h3_sub, ← hdet_e2]
    simp [Split.det3]; ring
  have h362_pos : 0 < det24 x * Split.det3 (x 3 - x 2) (x 6 - x 2) (x 0 - x 2) := by
    rw [h362_det]
    have hsq : 0 < det24 x * det24 x := mul_self_pos.mpr hdet_ne
    have hw3 : 0 < omega3 x := hC.1
    rw [omega3] at hw3
    have hbc_gt1 : 0 < oblX2 x 3 + oblX6 x 3 - 1 := by
      have := mul_pos hw3 ha3p
      rwa [div_mul_cancel₀ _ ha3p.ne'] at this
    nlinarith
  have h73 : ⟪F.N 7, x 3 - x 2⟫ = 0 := by
    rw [← F.hN 7 (x 3) (x 2), F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_self]
  have h76 : ⟪F.N 7, x 6 - x 2⟫ = 0 := by
    rw [← F.hN 7 (x 6) (x 2), F.zero 7 6 (by decide), F.zero 7 2 (by decide), sub_self]
  have hcr7 : cross (cross (x 3 - x 2) (x 6 - x 2)) (F.N 7) = 0 := by
    have h1 : cross (F.N 7) (cross (x 3 - x 2) (x 6 - x 2)) = 0 := by
      rw [ht_cross_cross_eq, h76, h73, zero_smul, zero_smul, sub_self]
    have h2 : cross (cross (x 3 - x 2) (x 6 - x 2)) (F.N 7) =
        -cross (F.N 7) (cross (x 3 - x 2) (x 6 - x 2)) := by
      ext i; fin_cases i <;> simp [cross] <;> ring
    rw [h2, h1, neg_zero]
  have hsm7 := ht_cross_eq_zero_smul (F.N 7) (cross (x 3 - x 2) (x 6 - x 2)) (F.N 7) hcr7
  have h70 : ⟪F.N 7, x 0 - x 2⟫ < 0 := by
    rw [← F.hN 7 (x 0) (x 2), F.zero 7 2 (by decide), sub_zero]; exact F.neg 7 0 (by decide)
  have hN7_ne : F.N 7 ≠ 0 := by
    intro h0
    have hlt := h70
    rw [h0, inner_zero_left] at hlt
    exact lt_irrefl 0 hlt
  have hN7_sq : ⟪F.N 7, F.N 7⟫ ≠ 0 := (real_inner_self_pos.mpr hN7_ne).ne'
  set γ := ⟪F.N 7, cross (x 3 - x 2) (x 6 - x 2)⟫ / ⟪F.N 7, F.N 7⟫
  have hcr_eq : cross (x 3 - x 2) (x 6 - x 2) = γ • F.N 7 := by
    apply smul_right_injective ℝ³ hN7_sq
    calc ⟪F.N 7, F.N 7⟫ • cross (x 3 - x 2) (x 6 - x 2)
        = ⟪F.N 7, cross (x 3 - x 2) (x 6 - x 2)⟫ • F.N 7 := hsm7.symm
      _ = ⟪F.N 7, F.N 7⟫ • (γ • F.N 7) := by
          dsimp [γ]; rw [smul_smul, mul_div_cancel₀ _ hN7_sq]
  have hdet_dot : ∀ u : ℝ³, Split.det3 (x 3 - x 2) (x 6 - x 2) u = γ * ⟪F.N 7, u⟫ := by
    intro u
    have h1 : Split.det3 (x 3 - x 2) (x 6 - x 2) u = ⟪cross (x 3 - x 2) (x 6 - x 2), u⟫ := by
      simp [Split.det3, PiLp.inner_apply, Fin.sum_univ_three, cross]; ring
    rw [h1, hcr_eq, real_inner_smul_left]
  have h750 : 0 < ⟪F.N 7, x 5 - x 0⟫ := ht_N7_x5_sub_x0_pos F hP ha3
  have hdγ_neg : det24 x * γ < 0 := by
    have h1 : 0 < (det24 x * γ) * ⟪F.N 7, x 0 - x 2⟫ := by
      rw [mul_assoc, ← hdet_dot (x 0 - x 2)]; exact h362_pos
    exact (mul_pos_iff.mp h1).elim (fun h => absurd h.2 h70.not_gt) (fun h => h.1)
  have hdet_prod2 : 0 < -(det24 x * Split.det3 (x 3 - x 2) (x 6 - x 2) (x 5 - x 0)) := by
    rw [hdet_dot (x 5 - x 0), ← mul_assoc, neg_pos]
    exact mul_neg_of_neg_of_pos hdγ_neg h750
  have hprod : 0 < (det24 x * det24 x) *
      ((-Split.det3 (x 5 - x 3) (x 0 - x 3) (x 1 - x 3)) *
        Split.det3 (x 3 - x 2) (x 6 - x 2) (x 5 - x 0)) := by
    have hmul := mul_pos hdet_prod1 hdet_prod2
    linarith
  have hfinal : 0 < (-Split.det3 (x 5 - x 3) (x 0 - x 3) (x 1 - x 3)) *
      Split.det3 (x 3 - x 2) (x 6 - x 2) (x 5 - x 0) :=
    pos_of_mul_pos_right hprod (mul_self_pos.mpr hdet_ne).le
  have hs_val : cellRimScalar cell0536 2 0 3 1 x =
      -Split.det3 (x 5 - x 3) (x 0 - x 3) (x 1 - x 3) := rfl
  have hcross_eq : ⟪cross (x 5 - x 0) (x 3 - x 6), x 3 - x 2⟫ =
      Split.det3 (x 3 - x 2) (x 6 - x 2) (x 5 - x 0) := by
    simp [Split.det3, PiLp.inner_apply, Fin.sum_univ_three, cross]; ring
  have hr3 : cell0536.r 3 = 5 := rfl
  have hr0 : cell0536.r 0 = 0 := rfl
  have hr2 : cell0536.r (1 + 1) = 3 := rfl
  have hr1 : cell0536.r 1 = 6 := rfl
  dsimp only [hForm]
  rw [hr3, hr0, hr2, hr1, real_inner_smul_left, hs_val, hcross_eq]
  exact hfinal

theorem ht_branch0_persist_35_of_z6_lt_z0 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hu : OB1URes x F) (hP : C164EndShape x) (hcr : C164Crown06 x)
    (h40 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    (h35_E0 : ⟪x 3, x 3 - x 2⟫ = ⟪x 5, x 3 - x 2⟫)
    (h35_E1 : ⟪x 3, x 6 - x 2⟫ = ⟪x 5, x 6 - x 2⟫)
    (hz60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) :
    OB1CloseWallsX x F := by
  have ha0 : a236Seg x 0 = x 3 - x 2 := by simp [a236Seg]
  have hK : C164K x ≤ 0 := ht_K_nonpos_of_crown06 F hu.2.1 hcr
  have hz43 : ⟪x 4, x 3 - x 2⟫ ≤ ⟪x 3, x 3 - x 2⟫ := by
    obtain ⟨κ, hκ, hk⟩ := ht_kv_eq_smul_E0 F hC h40
    rw [ob1u_C164K_eq, hk, real_inner_smul_left, real_inner_comm, inner_sub_left] at hK
    by_contra h; push Not at h; linarith [mul_pos hκ (sub_pos.mpr h)]
  have hz05 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 5, x 3 - x 2⟫ := by
    obtain ⟨s, t, hs, _, ht, hst, hdec⟩ := ob1u_decomp F hP
    have hd := congrArg (fun y => ⟪y, x 3 - x 2⟫) hdec
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at hd
    have hmul : (s + t - 1) * (⟪x 0, x 3 - x 2⟫ - ⟪x 5, x 3 - x 2⟫) =
        s * (⟪x 4, x 3 - x 2⟫ - ⟪x 3, x 3 - x 2⟫) - (1 - s) * (⟪x 3, x 3 - x 2⟫ - ⟪x 5, x 3 - x 2⟫) := by
      linarith
    rw [h35_E0, sub_self, mul_zero, sub_zero] at hmul
    have hle : (s + t - 1) * (⟪x 0, x 3 - x 2⟫ - ⟪x 5, x 3 - x 2⟫) ≤ 0 := by
      rw [hmul]; exact mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr (by linarith [h35_E0, hz43]))
    by_contra h; push Not at h
    linarith [mul_pos (by linarith : 0 < s + t - 1) (sub_pos.mpr h)]
  have h0536_fac : ∀ i : Fin (wall_cell0536_t7_32_62 F).n,
      0 < ⟪(wall_cell0536_t7_32_62 F).fac i, x 3 - x 2⟫ ∨
        ⟪(wall_cell0536_t7_32_62 F).fac i, x 3 - x 2⟫ = 0 ∧
          0 < ⟪(wall_cell0536_t7_32_62 F).fac i, x 6 - x 2⟫ := by
    intro i; simpa [ha0] using ht_fac_c0536t7_E0 F hu.1 h40 i
  have h0536E0 : (wall_cell0536_t7_32_62 F).E0 = x 3 - x 2 := rfl
  have h0536E1 : (wall_cell0536_t7_32_62 F).E1 = x 6 - x 2 := rfl
  have h_a1m0 := ht_c0536_h_a1m0_pos F hC hP hu.2.1
  rcases eq_or_lt_of_le hz05 with hz05_eq | hz05_lt
  · have hz50_E1_ne : ⟪x 5, x 6 - x 2⟫ ≠ ⟪x 0, x 6 - x 2⟫ := by
      intro h50_E1
      obtain ⟨c35, _, hc35⟩ := ht_persistTie_smul_N7 F (by decide : (3 : Fin 7) ≠ 5) ⟨h35_E0, h35_E1⟩
      obtain ⟨c50, _, hc50⟩ := ht_persistTie_smul_N7 F (by decide : (5 : Fin 7) ≠ 0) ⟨hz05_eq.symm, h50_E1⟩
      obtain ⟨s, t, hs, _, _, _, hdec⟩ := ob1u_decomp F hP
      have h30_sm : x 3 - x 0 = (c35 + c50) • F.N 7 := by
        rw [show x 3 - x 0 = (x 3 - x 5) + (x 5 - x 0) by abel, hc35, hc50, add_smul]
      have h43_sm : s • (x 4 - x 3) = ((1 - s) * (c35 + c50) - t * c50) • F.N 7 := by
        have h1 : s • (x 4 - x 0) = (x 3 - x 0) - t • (x 5 - x 0) := by rw [hdec]; abel
        have h2 : s • (x 4 - x 3) = s • (x 4 - x 0) - s • (x 3 - x 0) := by module
        rw [h2, h1, h30_sm, hc50]; module
      have h763 : ⟪F.N 7, x 6 - x 3⟫ = 0 := by
        rw [← F.hN 7 (x 6) (x 3), F.zero 7 6 (by decide), F.zero 7 3 (by decide), sub_self]
      have hd := congrArg (fun y => ⟪y, x 6 - x 3⟫) h43_sm
      rw [real_inner_smul_left, real_inner_smul_left, h763, mul_zero] at hd
      have h63 : ⟪x 4 - x 3, x 6 - x 3⟫ = 0 := (mul_eq_zero.mp hd).resolve_left hs.ne'
      rw [real_inner_comm, inner_sub_left] at h63
      have h43_ne : x 4 - x 3 ≠ 0 :=
        sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (4 : Fin 7) ≠ 3))
      have hz34 : ⟪x 3, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ := by
        have hpos : 0 < ⟪x 4 - x 3, x 4 - x 3⟫ := real_inner_self_pos.mpr h43_ne
        rw [inner_sub_left] at hpos; linarith
      dsimp only [C164Crown06] at hcr
      have hlt : ⟪x 3, x 4 - x 3⟫ < ⟪x 6, x 4 - x 3⟫ :=
        lt_of_lt_of_le hz34 (le_trans (le_max_right _ _) (le_trans hcr (min_le_right _ _)))
      linarith
    by_cases h05_E1 : ⟪x 0, x 6 - x 2⟫ < ⟪x 5, x 6 - x 2⟫
    · refine Or.inr ?_; intro hW
      have : Nonempty (Fin (wall_cell0536_t7_32_62 F).n ⊕
          ({j : ZMod cell0536.k // j ≠ 1 ∧ j ≠ 1 + 1 ∧ j ≠ 0} ⊕
            {j : ZMod cell0536.k // j ≠ 0})) := ⟨Sum.inr (Sum.inr ⟨1, by decide⟩)⟩
      refine hW.2 1 0 (-1) (by decide) (by decide) (Or.inr rfl)
        (ht_segLet_of_germ_E0 _ _ _ (fun j => ?_))
      rcases j with i | j
      · rw [h0536E0, h0536E1]; exact h0536_fac i
      · rcases j with j | j
        · rcases j with ⟨j, hj⟩
          have hj3 : j = 3 := by revert j hj; decide
          subst hj3
          left
          dsimp only [wall_cell0536_t7_32_62, cellWallOf]
          exact h_a1m0
        · dsimp only [wall_cell0536_t7_32_62, cellWallOf]
          rw [Sum.elim_inr, Sum.elim_inr]
          rcases j with ⟨j, hj⟩
          have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 := by revert j hj; decide
          rcases hj_cases with rfl | rfl | rfl <;>
            dsimp only [dForm, cell0536]
          · split_ifs with h_if
            · exact absurd h_if (by decide)
            · rw [neg_one_smul, show Cell0234.c0536 (1 : ZMod cell0536.k) = 6 by decide,
                show Cell0234.c0536 (0 : ZMod cell0536.k) = 0 by decide]
              left; rw [inner_neg_left, inner_sub_left]; linarith
          · split_ifs with h_if
            · rw [neg_one_smul, show Cell0234.c0536 (0 : ZMod cell0536.k) = 0 by decide,
                show Cell0234.c0536 (2 : ZMod cell0536.k) = 3 by decide]
              right; refine ⟨by rw [inner_neg_left, inner_sub_left, hz05_eq, h35_E0, sub_self, neg_zero],
                by rw [inner_neg_left, inner_sub_left]; linarith⟩
            · exact absurd (by decide) h_if
          · split_ifs with h_if
            · rw [neg_one_smul, show Cell0234.c0536 (0 : ZMod cell0536.k) = 0 by decide,
                show Cell0234.c0536 (3 : ZMod cell0536.k) = 5 by decide]
              right; refine ⟨by rw [inner_neg_left, inner_sub_left, hz05_eq, sub_self, neg_zero],
                by rw [inner_neg_left, inner_sub_left]; linarith⟩
            · exact absurd (by decide) h_if
    · have h50_lt : ⟪x 5, x 6 - x 2⟫ < ⟪x 0, x 6 - x 2⟫ :=
        lt_of_le_of_ne (le_of_not_gt h05_E1) hz50_E1_ne
      have hz40 : ⟪x 4, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫ := by
        obtain ⟨s, _, _, _, _, _, hdec⟩ := ob1u_decomp F hP
        have hd := congrArg (fun y => ⟪y, x 3 - x 2⟫) hdec
        simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at hd
        rw [h35_E0, ← hz05_eq, sub_self, mul_zero, add_zero] at hd
        rcases mul_eq_zero.mp hd.symm with h | h
        · linarith
        · linarith
      exact ht_branch0_cellP_of_triplePt_lt F hC hu hP hcr h40 h35_E0 hz05_eq hz40 (by linarith) h50_lt
  · refine Or.inr ?_; intro hW
    have : Nonempty (Fin (wall_cell0536_t7_32_62 F).n ⊕
        ({j : ZMod cell0536.k // j ≠ 1 ∧ j ≠ 1 + 1 ∧ j ≠ 0} ⊕
          {j : ZMod cell0536.k // j ≠ 0})) := ⟨Sum.inr (Sum.inr ⟨1, by decide⟩)⟩
    refine hW.2 1 0 (-1) (by decide) (by decide) (Or.inr rfl)
      (ht_segLet_of_germ_E0 _ _ _ (fun j => ?_))
    rcases j with i | j
    · rw [h0536E0, h0536E1]; exact h0536_fac i
    · rcases j with j | j
      · rcases j with ⟨j, hj⟩
        have hj3 : j = 3 := by revert j hj; decide
        subst hj3
        left
        dsimp only [wall_cell0536_t7_32_62, cellWallOf]
        exact h_a1m0
      · dsimp only [wall_cell0536_t7_32_62, cellWallOf]
        rw [Sum.elim_inr, Sum.elim_inr]
        rcases j with ⟨j, hj⟩
        have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 := by revert j hj; decide
        rcases hj_cases with rfl | rfl | rfl <;>
          dsimp only [dForm, cell0536]
        · split_ifs with h_if
          · exact absurd h_if (by decide)
          · rw [neg_one_smul, show Cell0234.c0536 (1 : ZMod cell0536.k) = 6 by decide,
              show Cell0234.c0536 (0 : ZMod cell0536.k) = 0 by decide]
            left; rw [inner_neg_left, inner_sub_left]; linarith
        · split_ifs with h_if
          · rw [neg_one_smul, show Cell0234.c0536 (0 : ZMod cell0536.k) = 0 by decide,
              show Cell0234.c0536 (2 : ZMod cell0536.k) = 3 by decide]
            left; rw [inner_neg_left, inner_sub_left]; linarith
          · exact absurd (by decide) h_if
        · split_ifs with h_if
          · rw [neg_one_smul, show Cell0234.c0536 (0 : ZMod cell0536.k) = 0 by decide,
              show Cell0234.c0536 (3 : ZMod cell0536.k) = 5 by decide]
            left; rw [inner_neg_left, inner_sub_left]; linarith
          · exact absurd (by decide) h_if

private lemma ht_c0536_h_a3m1_pos (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hP : C164EndShape x) (ha3 : 0 < ⟪F.N 3, a2u x⟫) :
    0 < ⟪hForm (fun i => x (cell0536.r i))
        (cellRimScalar cell0536 2 0 3 1 x) 3 1 ⟨2, by decide⟩, x 3 - x 2⟫ := by
  have h1 := ht_c0536_h_a1m0_pos F hC hP ha3
  have heq : hForm (fun i => x (cell0536.r i)) (cellRimScalar cell0536 2 0 3 1 x) 3 1 ⟨2, by decide⟩ =
      hForm (fun i => x (cell0536.r i)) (cellRimScalar cell0536 2 0 3 1 x) 1 0 ⟨3, by decide⟩ := by
    dsimp only [hForm]
    rw [show cell0536.r 2 = 3 by decide, show cell0536.r 1 = 6 by decide,
        show cell0536.r (3 + 1) = 0 by decide, show cell0536.r 3 = 5 by decide,
        show cell0536.r 0 = 0 by decide, show cell0536.r (1 + 1) = 3 by decide]
    congr 1; ext i; fin_cases i <;> simp [cross] <;> ring
  rwa [heq]

theorem ht_branch0_persist_35_of_not_persist_06 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hu : OB1URes x F) (hP : C164EndShape x) (hcr : C164Crown06 x)
    (h40 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    (h35_E0 : ⟪x 3, x 3 - x 2⟫ = ⟪x 5, x 3 - x 2⟫)
    (h35_E1 : ⟪x 3, x 6 - x 2⟫ = ⟪x 5, x 6 - x 2⟫)
    (h06_np : ¬ (⟪x 0, x 3 - x 2⟫ = ⟪x 6, x 3 - x 2⟫ ∧ ⟪x 0, x 6 - x 2⟫ = ⟪x 6, x 6 - x 2⟫)) :
    OB1CloseWallsX x F := by
  by_cases hz60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫
  · exact ht_branch0_persist_35_of_z6_lt_z0 F hC hu hP hcr h40 h35_E0 h35_E1 hz60
  have hz06 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 6, x 3 - x 2⟫ := le_of_not_gt hz60
  have ha0 : a236Seg x 0 = x 3 - x 2 := by simp [a236Seg]
  have hK : C164K x ≤ 0 := ht_K_nonpos_of_crown06 F hu.2.1 hcr
  have hz43 : ⟪x 4, x 3 - x 2⟫ ≤ ⟪x 3, x 3 - x 2⟫ := by
    obtain ⟨κ, hκ, hk⟩ := ht_kv_eq_smul_E0 F hC h40
    rw [ob1u_C164K_eq, hk, real_inner_smul_left, real_inner_comm, inner_sub_left] at hK
    by_contra h; push Not at h; linarith [mul_pos hκ (sub_pos.mpr h)]
  have hz05 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 5, x 3 - x 2⟫ := by
    obtain ⟨s, t, hs, _, _, hst, hdec⟩ := ob1u_decomp F hP
    have hd := congrArg (fun y => ⟪y, x 3 - x 2⟫) hdec
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at hd
    have hmul : (s + t - 1) * (⟪x 0, x 3 - x 2⟫ - ⟪x 5, x 3 - x 2⟫) =
        s * (⟪x 4, x 3 - x 2⟫ - ⟪x 3, x 3 - x 2⟫) - (1 - s) * (⟪x 3, x 3 - x 2⟫ - ⟪x 5, x 3 - x 2⟫) := by
      linarith
    rw [h35_E0, sub_self, mul_zero, sub_zero] at hmul
    have hle : (s + t - 1) * (⟪x 0, x 3 - x 2⟫ - ⟪x 5, x 3 - x 2⟫) ≤ 0 := by
      rw [hmul]; exact mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr (by linarith [h35_E0, hz43]))
    by_contra h; push Not at h
    linarith [mul_pos (by linarith : 0 < s + t - 1) (sub_pos.mpr h)]
  have hz63 : ⟪x 6, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ := by
    by_contra h
    push Not at h
    exact ht_not_crown65_E0 F hC hP h40 hu.2.1
      (le_trans (max_le (by linarith) le_rfl) (le_min h (by linarith)))
  have h0536_fac : ∀ i : Fin (wall_cell0536_t7_32_62 F).n,
      0 < ⟪(wall_cell0536_t7_32_62 F).fac i, x 3 - x 2⟫ ∨
        ⟪(wall_cell0536_t7_32_62 F).fac i, x 3 - x 2⟫ = 0 ∧
          0 < ⟪(wall_cell0536_t7_32_62 F).fac i, x 6 - x 2⟫ := by
    intro i; simpa [ha0] using ht_fac_c0536t7_E0 F hu.1 h40 i
  have h0536E0 : (wall_cell0536_t7_32_62 F).E0 = x 3 - x 2 := rfl
  have h0536E1 : (wall_cell0536_t7_32_62 F).E1 = x 6 - x 2 := rfl
  have h_a1m0 := ht_c0536_h_a1m0_pos F hC hP hu.2.1
  have h_a3m1 := ht_c0536_h_a3m1_pos F hC hP hu.2.1
  rcases eq_or_lt_of_le hz06 with hz06_eq | hz06_lt
  · have h06_E1_ne : ⟪x 0, x 6 - x 2⟫ ≠ ⟪x 6, x 6 - x 2⟫ := fun h => h06_np ⟨hz06_eq, h⟩
    rcases lt_or_gt_of_ne h06_E1_ne with h06_E1 | h60_E1
    · refine Or.inr ?_; intro hW
      have : Nonempty (Fin (wall_cell0536_t7_32_62 F).n ⊕
          ({j : ZMod cell0536.k // j ≠ 3 ∧ j ≠ 3 + 1 ∧ j ≠ 1} ⊕
            {j : ZMod cell0536.k // j ≠ 1})) := ⟨Sum.inr (Sum.inr ⟨0, by decide⟩)⟩
      refine hW.2 3 1 1 (by decide) (by decide) (Or.inl rfl)
        (ht_segLet_of_germ_E0 _ _ _ (fun j => ?_))
      rcases j with i | j
      · rw [h0536E0, h0536E1]; exact h0536_fac i
      · rcases j with j | j
        · rcases j with ⟨j, hj⟩
          have hj2 : j = 2 := by revert j hj; decide
          subst hj2; left; dsimp only [wall_cell0536_t7_32_62, cellWallOf]; exact h_a3m1
        · dsimp only [wall_cell0536_t7_32_62, cellWallOf]; rw [Sum.elim_inr, Sum.elim_inr]
          rcases j with ⟨j, hj⟩
          have hj_cases : j = 0 ∨ j = 2 ∨ j = 3 := by revert j hj; decide
          rcases hj_cases with rfl | rfl | rfl <;> dsimp only [dForm, cell0536]
          · split_ifs with h_if
            · rw [one_smul, show Cell0234.c0536 (1 : ZMod cell0536.k) = 6 by decide,
                  show Cell0234.c0536 (0 : ZMod cell0536.k) = 0 by decide]
              right; refine ⟨by rw [inner_sub_left, hz06_eq, sub_self], by rw [inner_sub_left]; linarith⟩
            · exact absurd (by decide) h_if
          · split_ifs with h_if
            · exact absurd h_if (by decide)
            · rw [one_smul, show Cell0234.c0536 (2 : ZMod cell0536.k) = 3 by decide,
                  show Cell0234.c0536 (1 : ZMod cell0536.k) = 6 by decide]
              left; rw [inner_sub_left]; linarith
          · split_ifs with h_if
            · exact absurd h_if (by decide)
            · rw [one_smul, show Cell0234.c0536 (3 : ZMod cell0536.k) = 5 by decide,
                  show Cell0234.c0536 (1 : ZMod cell0536.k) = 6 by decide]
              left; rw [inner_sub_left]; linarith
    · refine Or.inr ?_; intro hW
      have : Nonempty (Fin (wall_cell0536_t7_32_62 F).n ⊕
          ({j : ZMod cell0536.k // j ≠ 1 ∧ j ≠ 1 + 1 ∧ j ≠ 0} ⊕
            {j : ZMod cell0536.k // j ≠ 0})) := ⟨Sum.inr (Sum.inr ⟨1, by decide⟩)⟩
      refine hW.2 1 0 (-1) (by decide) (by decide) (Or.inr rfl)
        (ht_segLet_of_germ_E0 _ _ _ (fun j => ?_))
      rcases j with i | j
      · rw [h0536E0, h0536E1]; exact h0536_fac i
      · rcases j with j | j
        · rcases j with ⟨j, hj⟩
          have hj3 : j = 3 := by revert j hj; decide
          subst hj3; left; dsimp only [wall_cell0536_t7_32_62, cellWallOf]; exact h_a1m0
        · dsimp only [wall_cell0536_t7_32_62, cellWallOf]; rw [Sum.elim_inr, Sum.elim_inr]
          rcases j with ⟨j, hj⟩
          have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 := by revert j hj; decide
          rcases hj_cases with rfl | rfl | rfl <;> dsimp only [dForm, cell0536]
          · split_ifs with h_if
            · exact absurd h_if (by decide)
            · rw [neg_one_smul, show Cell0234.c0536 (1 : ZMod cell0536.k) = 6 by decide,
                  show Cell0234.c0536 (0 : ZMod cell0536.k) = 0 by decide]
              right; refine ⟨by rw [inner_neg_left, inner_sub_left, hz06_eq, sub_self, neg_zero],
                by rw [inner_neg_left, inner_sub_left]; linarith⟩
          · split_ifs with h_if
            · rw [neg_one_smul, show Cell0234.c0536 (0 : ZMod cell0536.k) = 0 by decide,
                  show Cell0234.c0536 (2 : ZMod cell0536.k) = 3 by decide]
              left; rw [inner_neg_left, inner_sub_left]; linarith
            · exact absurd (by decide) h_if
          · split_ifs with h_if
            · rw [neg_one_smul, show Cell0234.c0536 (0 : ZMod cell0536.k) = 0 by decide,
                  show Cell0234.c0536 (3 : ZMod cell0536.k) = 5 by decide]
              left; rw [inner_neg_left, inner_sub_left]; linarith
            · exact absurd (by decide) h_if
  · refine Or.inr ?_; intro hW
    have : Nonempty (Fin (wall_cell0536_t7_32_62 F).n ⊕
        ({j : ZMod cell0536.k // j ≠ 3 ∧ j ≠ 3 + 1 ∧ j ≠ 1} ⊕
          {j : ZMod cell0536.k // j ≠ 1})) := ⟨Sum.inr (Sum.inr ⟨0, by decide⟩)⟩
    refine hW.2 3 1 1 (by decide) (by decide) (Or.inl rfl)
      (ht_segLet_of_germ_E0 _ _ _ (fun j => ?_))
    rcases j with i | j
    · rw [h0536E0, h0536E1]; exact h0536_fac i
    · rcases j with j | j
      · rcases j with ⟨j, hj⟩
        have hj2 : j = 2 := by revert j hj; decide
        subst hj2; left; dsimp only [wall_cell0536_t7_32_62, cellWallOf]; exact h_a3m1
      · dsimp only [wall_cell0536_t7_32_62, cellWallOf]; rw [Sum.elim_inr, Sum.elim_inr]
        rcases j with ⟨j, hj⟩
        have hj_cases : j = 0 ∨ j = 2 ∨ j = 3 := by revert j hj; decide
        rcases hj_cases with rfl | rfl | rfl <;> dsimp only [dForm, cell0536]
        · split_ifs with h_if
          · rw [one_smul, show Cell0234.c0536 (1 : ZMod cell0536.k) = 6 by decide,
                show Cell0234.c0536 (0 : ZMod cell0536.k) = 0 by decide]
            left; rw [inner_sub_left]; linarith
          · exact absurd (by decide) h_if
        · split_ifs with h_if
          · exact absurd h_if (by decide)
          · rw [one_smul, show Cell0234.c0536 (2 : ZMod cell0536.k) = 3 by decide,
                show Cell0234.c0536 (1 : ZMod cell0536.k) = 6 by decide]
            left; rw [inner_sub_left]; linarith
        · split_ifs with h_if
          · exact absurd h_if (by decide)
          · rw [one_smul, show Cell0234.c0536 (3 : ZMod cell0536.k) = 5 by decide,
                show Cell0234.c0536 (1 : ZMod cell0536.k) = 6 by decide]
            left; rw [inner_sub_left]; linarith

private lemma ht_N8_E0_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 8, x 3 - x 2⟫ := by
  rw [← F.hN 8 (x 3) (x 2), F.zero 8 3 (by decide), zero_sub, neg_pos]
  exact F.neg 8 2 (by decide)

/-! ## Branch 1: `0 < ⟪F.N 4, x 3 - x 2⟫`, `¬ Ob1u3E0Dist x`, `¬ F4TieHK x F` -/

private lemma ht_fac_Cp_t7_E0 (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (h4 : 0 < ⟪F.N 4, x 3 - x 2⟫) :
    ∀ i : Fin 4,
      0 < ⟪(wall_cellCp_t7_32_36 F).fac i, x 3 - x 2⟫ ∨
        ⟪(wall_cellCp_t7_32_36 F).fac i, x 3 - x 2⟫ = 0 ∧
          0 < ⟪(wall_cellCp_t7_32_36 F).fac i, x 3 - x 6⟫ := by
  intro i
  left
  dsimp only [wall_cellCp_t7_32_36, cellWallOf]
  fin_cases i <;> dsimp
  · rw [inner_neg_left, ← F.hN 0 (x 3) (x 2), F.zero 0 2 (by decide), sub_zero]
    exact neg_pos.mpr (F.neg 0 3 (by decide))
  · exact neg_N1_E0_pos F hb3
  · rw [inner_neg_left, ← F.hN 2 (x 3) (x 2), F.zero 2 2 (by decide), sub_zero]
    exact neg_pos.mpr (F.neg 2 3 (by decide))
  · exact h4

private lemma ht_fac_c0536t7_E0_pos (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (h4 : 0 < ⟪F.N 4, x 3 - x 2⟫) :
    ∀ i : Fin 3,
      0 < ⟪(wall_cell0536_t7_32_62 F).fac i, x 3 - x 2⟫ ∨
        ⟪(wall_cell0536_t7_32_62 F).fac i, x 3 - x 2⟫ = 0 ∧
          0 < ⟪(wall_cell0536_t7_32_62 F).fac i, x 6 - x 2⟫ := by
  intro i
  left
  dsimp only [wall_cell0536_t7_32_62, cellWallOf]
  fin_cases i <;> dsimp
  · exact neg_N1_E0_pos F hb3
  · exact a236_N3_E0 F
  · exact h4

private lemma ht_not_wallE_of_germ4 {F : S0xFac 9 s0x_S24 x} {c : Cell24}
    {W : CellWall F c} [Nonempty (Fin W.n)] {s : ℝ} (hc4 : c.k = 4)
    (hfac : ∀ i, 0 < ⟪W.fac i, W.E0⟫)
    (h01 : Ob1u3PairGerm (x (c.r 0)) (x (c.r 1)) W.E0 W.E1)
    (h12 : Ob1u3PairGerm (x (c.r 1)) (x (c.r 2)) W.E0 W.E1)
    (h23 : Ob1u3PairGerm (x (c.r 2)) (x (c.r 3)) W.E0 W.E1)
    (h30 : Ob1u3PairGerm (x (c.r 3)) (x (c.r 0)) W.E0 W.E1)
    (hnc02 : ⟪x (c.r 1), W.E0⟫ > ⟪x (c.r 0), W.E0⟫ ∨ ⟪x (c.r 3), W.E0⟫ > ⟪x (c.r 0), W.E0⟫ ∨
             ⟪x (c.r 1), W.E0⟫ > ⟪x (c.r 2), W.E0⟫ ∨ ⟪x (c.r 3), W.E0⟫ > ⟪x (c.r 2), W.E0⟫ ∨
             (⟪x (c.r 1), W.E0⟫ = ⟪x (c.r 0), W.E0⟫ ∧ ⟪x (c.r 1), W.E1⟫ > ⟪x (c.r 0), W.E1⟫) ∨
             (⟪x (c.r 3), W.E0⟫ = ⟪x (c.r 0), W.E0⟫ ∧ ⟪x (c.r 3), W.E1⟫ > ⟪x (c.r 0), W.E1⟫) ∨
             (⟪x (c.r 1), W.E0⟫ = ⟪x (c.r 2), W.E0⟫ ∧ ⟪x (c.r 1), W.E1⟫ > ⟪x (c.r 2), W.E1⟫) ∨
             (⟪x (c.r 3), W.E0⟫ = ⟪x (c.r 2), W.E0⟫ ∧ ⟪x (c.r 3), W.E1⟫ > ⟪x (c.r 2), W.E1⟫))
    (hnc13 : ⟪x (c.r 0), W.E0⟫ > ⟪x (c.r 1), W.E0⟫ ∨ ⟪x (c.r 2), W.E0⟫ > ⟪x (c.r 1), W.E0⟫ ∨
             ⟪x (c.r 0), W.E0⟫ > ⟪x (c.r 3), W.E0⟫ ∨ ⟪x (c.r 2), W.E0⟫ > ⟪x (c.r 3), W.E0⟫ ∨
             (⟪x (c.r 0), W.E0⟫ = ⟪x (c.r 1), W.E0⟫ ∧ ⟪x (c.r 0), W.E1⟫ > ⟪x (c.r 1), W.E1⟫) ∨
             (⟪x (c.r 2), W.E0⟫ = ⟪x (c.r 1), W.E0⟫ ∧ ⟪x (c.r 2), W.E1⟫ > ⟪x (c.r 1), W.E1⟫) ∨
             (⟪x (c.r 0), W.E0⟫ = ⟪x (c.r 3), W.E0⟫ ∧ ⟪x (c.r 0), W.E1⟫ > ⟪x (c.r 3), W.E1⟫) ∨
             (⟪x (c.r 2), W.E0⟫ = ⟪x (c.r 3), W.E0⟫ ∧ ⟪x (c.r 2), W.E1⟫ > ⟪x (c.r 3), W.E1⟫)) :
    ¬ WallE F c W s := by
  have hmk : ∀ a b : ℝ³, Ob1u3PairGerm a b W.E0 W.E1 →
      ∃ n : ℝ³, (0 < ⟪n, W.E0⟫ ∨ (⟪n, W.E0⟫ = 0 ∧ 0 < ⟪n, W.E1⟫)) ∧ (n = a - b ∨ n = b - a) := by
    intro a b hab
    rcases hab with h | ⟨heq, h1⟩
    · rcases lt_or_gt_of_ne h with h' | h'
      · exact ⟨b - a, Or.inl (by rw [inner_sub_left]; linarith), Or.inr rfl⟩
      · exact ⟨a - b, Or.inl (by rw [inner_sub_left]; linarith), Or.inl rfl⟩
    · rcases lt_or_gt_of_ne h1 with h' | h'
      · exact ⟨b - a, Or.inr ⟨by rw [inner_sub_left, heq, sub_self], by rw [inner_sub_left]; linarith⟩,
          Or.inr rfl⟩
      · exact ⟨a - b, Or.inr ⟨by rw [inner_sub_left, heq, sub_self], by rw [inner_sub_left]; linarith⟩,
          Or.inl rfl⟩
  obtain ⟨n01, hn01, h01_eq⟩ := hmk (x (c.r 0)) (x (c.r 1)) h01
  obtain ⟨n12, hn12, h12_eq⟩ := hmk (x (c.r 1)) (x (c.r 2)) h12
  obtain ⟨n23, hn23, h23_eq⟩ := hmk (x (c.r 2)) (x (c.r 3)) h23
  obtain ⟨n30, hn30, h30_eq⟩ := hmk (x (c.r 3)) (x (c.r 0)) h30
  obtain ⟨nc02, hnc02_g, hc02_eq⟩ : ∃ n : ℝ³,
      (0 < ⟪n, W.E0⟫ ∨ (⟪n, W.E0⟫ = 0 ∧ 0 < ⟪n, W.E1⟫)) ∧
        (n = x (c.r 1) - x (c.r 0) ∨ n = x (c.r 3) - x (c.r 0) ∨
         n = x (c.r 1) - x (c.r 2) ∨ n = x (c.r 3) - x (c.r 2)) := by
    rcases hnc02 with h | h | h | h | ⟨he, h1⟩ | ⟨he, h1⟩ | ⟨he, h1⟩ | ⟨he, h1⟩
    · exact ⟨_, Or.inl (by rw [inner_sub_left]; linarith), Or.inl rfl⟩
    · exact ⟨_, Or.inl (by rw [inner_sub_left]; linarith), Or.inr (Or.inl rfl)⟩
    · exact ⟨_, Or.inl (by rw [inner_sub_left]; linarith), Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨_, Or.inl (by rw [inner_sub_left]; linarith), Or.inr (Or.inr (Or.inr rfl))⟩
    · exact ⟨_, Or.inr ⟨by rw [inner_sub_left, he, sub_self], by rw [inner_sub_left]; linarith⟩, Or.inl rfl⟩
    · exact ⟨_, Or.inr ⟨by rw [inner_sub_left, he, sub_self], by rw [inner_sub_left]; linarith⟩, Or.inr (Or.inl rfl)⟩
    · exact ⟨_, Or.inr ⟨by rw [inner_sub_left, he, sub_self], by rw [inner_sub_left]; linarith⟩, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨_, Or.inr ⟨by rw [inner_sub_left, he, sub_self], by rw [inner_sub_left]; linarith⟩, Or.inr (Or.inr (Or.inr rfl))⟩
  obtain ⟨nc13, hnc13_g, hc13_eq⟩ : ∃ n : ℝ³,
      (0 < ⟪n, W.E0⟫ ∨ (⟪n, W.E0⟫ = 0 ∧ 0 < ⟪n, W.E1⟫)) ∧
        (n = x (c.r 0) - x (c.r 1) ∨ n = x (c.r 2) - x (c.r 1) ∨
         n = x (c.r 0) - x (c.r 3) ∨ n = x (c.r 2) - x (c.r 3)) := by
    rcases hnc13 with h | h | h | h | ⟨he, h1⟩ | ⟨he, h1⟩ | ⟨he, h1⟩ | ⟨he, h1⟩
    · exact ⟨_, Or.inl (by rw [inner_sub_left]; linarith), Or.inl rfl⟩
    · exact ⟨_, Or.inl (by rw [inner_sub_left]; linarith), Or.inr (Or.inl rfl)⟩
    · exact ⟨_, Or.inl (by rw [inner_sub_left]; linarith), Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨_, Or.inl (by rw [inner_sub_left]; linarith), Or.inr (Or.inr (Or.inr rfl))⟩
    · exact ⟨_, Or.inr ⟨by rw [inner_sub_left, he, sub_self], by rw [inner_sub_left]; linarith⟩, Or.inl rfl⟩
    · exact ⟨_, Or.inr ⟨by rw [inner_sub_left, he, sub_self], by rw [inner_sub_left]; linarith⟩, Or.inr (Or.inl rfl)⟩
    · exact ⟨_, Or.inr ⟨by rw [inner_sub_left, he, sub_self], by rw [inner_sub_left]; linarith⟩, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨_, Or.inr ⟨by rw [inner_sub_left, he, sub_self], by rw [inner_sub_left]; linarith⟩, Or.inr (Or.inr (Or.inr rfl))⟩
  -- Pick t0 > 0 small enough so all W.fac i and all 6 germ vectors are strictly positive at p(t0)
  have hex : ∀ v : ℝ³, (0 < ⟪v, W.E0⟫ ∨ (⟪v, W.E0⟫ = 0 ∧ 0 < ⟪v, W.E1⟫)) →
      ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t → t < e → 0 < ⟪v, (1 - t) • W.E0 + t • W.E1⟫ := by
    intro v hv
    rcases hv with h0 | ⟨h0, h1⟩
    · refine ⟨⟪v, W.E0⟫ / (|⟪v, W.E1 - W.E0⟫| + 1), div_pos h0 (by positivity), fun t ht0 hte => ?_⟩
      have hdiff : (1 - t) • W.E0 + t • W.E1 = W.E0 + t • (W.E1 - W.E0) := by module
      rw [hdiff, inner_add_right, real_inner_smul_right]
      have hbd : |t * ⟪v, W.E1 - W.E0⟫| < ⟪v, W.E0⟫ := by
        rw [abs_mul, abs_of_pos ht0]
        calc t * |⟪v, W.E1 - W.E0⟫|
            < (⟪v, W.E0⟫ / (|⟪v, W.E1 - W.E0⟫| + 1)) * (|⟪v, W.E1 - W.E0⟫| + 1) := by
              have h1 : 0 < |⟪v, W.E1 - W.E0⟫| + 1 := by positivity
              have h2 : t * |⟪v, W.E1 - W.E0⟫| ≤ t * (|⟪v, W.E1 - W.E0⟫| + 1) := by
                nlinarith [ht0.le]
              have h3 : t * (|⟪v, W.E1 - W.E0⟫| + 1) <
                  (⟪v, W.E0⟫ / (|⟪v, W.E1 - W.E0⟫| + 1)) * (|⟪v, W.E1 - W.E0⟫| + 1) :=
                mul_lt_mul_of_pos_right hte h1
              linarith
          _ = ⟪v, W.E0⟫ := by field_simp
      linarith [neg_abs_le (t * ⟪v, W.E1 - W.E0⟫)]
    · refine ⟨1, zero_lt_one, fun t ht0 _ => ?_⟩
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h0, mul_zero, zero_add]
      exact mul_pos ht0 h1
  choose ef hef_pos hef using fun i => hex (W.fac i) (Or.inl (hfac i))
  obtain ⟨e01, he01_pos, he01⟩ := hex n01 hn01
  obtain ⟨e12, he12_pos, he12⟩ := hex n12 hn12
  obtain ⟨e23, he23_pos, he23⟩ := hex n23 hn23
  obtain ⟨e30, he30_pos, he30⟩ := hex n30 hn30
  obtain ⟨ec02, hec02_pos, hec02⟩ := hex nc02 hnc02_g
  obtain ⟨ec13, hec13_pos, hec13⟩ := hex nc13 hnc13_g
  let e_fac := Finset.univ.inf' Finset.univ_nonempty ef
  have he_fac : 0 < e_fac := (Finset.lt_inf'_iff _).2 (fun i _ => hef_pos i)
  set t0 := min 1 (min e_fac (min e01 (min e12 (min e23 (min e30 (min ec02 ec13)))))) / 2
  have ht0_pos : 0 < t0 := by
    dsimp [t0]
    have hmin : 0 < min 1 (min e_fac (min e01 (min e12 (min e23 (min e30 (min ec02 ec13)))))) := by
      simp only [lt_min_iff]; exact ⟨zero_lt_one, he_fac, he01_pos, he12_pos, he23_pos, he30_pos, hec02_pos, hec13_pos⟩
    linarith
  have ht0_lt1 : t0 < 1 := by
    have : t0 ≤ 1 / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have hlt : ∀ a b : ℝ, 0 < b → t0 ≤ b / 2 → t0 < b := fun a b hb h => by linarith
  have hfac_t0 : ∀ i, 0 < ⟪W.fac i, (1 - t0) • W.E0 + t0 • W.E1⟫ := fun i =>
    hef i t0 ht0_pos (by
      have h1 : min 1 (min e_fac (min e01 (min e12 (min e23 (min e30 (min ec02 ec13)))))) ≤ ef i :=
        le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (Finset.inf'_le _ (Finset.mem_univ i)))
      have h2 : t0 ≤ ef i / 2 := div_le_div_of_nonneg_right h1 (by norm_num)
      linarith [hef_pos i])
  have hn01_t0 : 0 < ⟪n01, (1 - t0) • W.E0 + t0 • W.E1⟫ := he01 t0 ht0_pos (by
    have h1 : min 1 (min e_fac (min e01 (min e12 (min e23 (min e30 (min ec02 ec13)))))) ≤ e01 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 : t0 ≤ e01 / 2 := div_le_div_of_nonneg_right h1 (by norm_num)
    linarith)
  have hn12_t0 : 0 < ⟪n12, (1 - t0) • W.E0 + t0 • W.E1⟫ := he12 t0 ht0_pos (by
    have h1 : min 1 (min e_fac (min e01 (min e12 (min e23 (min e30 (min ec02 ec13)))))) ≤ e12 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h2 : t0 ≤ e12 / 2 := div_le_div_of_nonneg_right h1 (by norm_num)
    linarith)
  have hn23_t0 : 0 < ⟪n23, (1 - t0) • W.E0 + t0 • W.E1⟫ := he23 t0 ht0_pos (by
    have h1 : min 1 (min e_fac (min e01 (min e12 (min e23 (min e30 (min ec02 ec13)))))) ≤ e23 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    have h2 : t0 ≤ e23 / 2 := div_le_div_of_nonneg_right h1 (by norm_num)
    linarith)
  have hn30_t0 : 0 < ⟪n30, (1 - t0) • W.E0 + t0 • W.E1⟫ := he30 t0 ht0_pos (by
    have h1 : min 1 (min e_fac (min e01 (min e12 (min e23 (min e30 (min ec02 ec13)))))) ≤ e30 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
    have h2 : t0 ≤ e30 / 2 := div_le_div_of_nonneg_right h1 (by norm_num)
    linarith)
  have hc02_t0 : 0 < ⟪nc02, (1 - t0) • W.E0 + t0 • W.E1⟫ := hec02 t0 ht0_pos (by
    have h1 : min 1 (min e_fac (min e01 (min e12 (min e23 (min e30 (min ec02 ec13)))))) ≤ ec02 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))
    have h2 : t0 ≤ ec02 / 2 := div_le_div_of_nonneg_right h1 (by norm_num)
    linarith)
  have hc13_t0 : 0 < ⟪nc13, (1 - t0) • W.E0 + t0 • W.E1⟫ := hec13 t0 ht0_pos (by
    have h1 : min 1 (min e_fac (min e01 (min e12 (min e23 (min e30 (min ec02 ec13)))))) ≤ ec13 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))))
    have h2 : t0 ≤ ec13 / 2 := div_le_div_of_nonneg_right h1 (by norm_num)
    linarith)
  set p := (1 - t0) • W.E0 + t0 • W.E1
  have hne_of : ∀ {a b n : ℝ³}, (n = a - b ∨ n = b - a) → 0 < ⟪n, p⟫ → ⟪a, p⟫ ≠ ⟪b, p⟫ := by
    intro a b n hn hp h
    rcases hn with rfl | rfl <;> rw [inner_sub_left, h, sub_self] at hp <;> exact lt_irrefl 0 hp
  refine ob1u3_not_wallE_of_germ4 hc4 ht0_pos.le ht0_lt1 rfl (fun i => Or.inl (hfac_t0 i))
    (Or.inl (hne_of h01_eq hn01_t0)) (Or.inl (hne_of h12_eq hn12_t0))
    (Or.inl (hne_of h23_eq hn23_t0)) (Or.inl (hne_of h30_eq hn30_t0)) ?_ ?_
  · intro hle
    rcases hc02_eq with rfl | rfl | rfl | rfl <;> rw [inner_sub_left] at hc02_t0
    · linarith [le_max_left ⟪x (c.r 1), p⟫ ⟪x (c.r 3), p⟫, min_le_left ⟪x (c.r 0), p⟫ ⟪x (c.r 2), p⟫]
    · linarith [le_max_right ⟪x (c.r 1), p⟫ ⟪x (c.r 3), p⟫, min_le_left ⟪x (c.r 0), p⟫ ⟪x (c.r 2), p⟫]
    · linarith [le_max_left ⟪x (c.r 1), p⟫ ⟪x (c.r 3), p⟫, min_le_right ⟪x (c.r 0), p⟫ ⟪x (c.r 2), p⟫]
    · linarith [le_max_right ⟪x (c.r 1), p⟫ ⟪x (c.r 3), p⟫, min_le_right ⟪x (c.r 0), p⟫ ⟪x (c.r 2), p⟫]
  · intro hle
    rcases hc13_eq with rfl | rfl | rfl | rfl <;> rw [inner_sub_left] at hc13_t0
    · linarith [le_max_left ⟪x (c.r 0), p⟫ ⟪x (c.r 2), p⟫, min_le_left ⟪x (c.r 1), p⟫ ⟪x (c.r 3), p⟫]
    · linarith [le_max_right ⟪x (c.r 0), p⟫ ⟪x (c.r 2), p⟫, min_le_left ⟪x (c.r 1), p⟫ ⟪x (c.r 3), p⟫]
    · linarith [le_max_left ⟪x (c.r 0), p⟫ ⟪x (c.r 2), p⟫, min_le_right ⟪x (c.r 1), p⟫ ⟪x (c.r 3), p⟫]
    · linarith [le_max_right ⟪x (c.r 0), p⟫ ⟪x (c.r 2), p⟫, min_le_right ⟪x (c.r 1), p⟫ ⟪x (c.r 3), p⟫]

theorem ht_branch1_06_nonpersist (F : S0xFac 9 s0x_S24 x)
    (hu : OB1URes x F) (h4 : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (h06_eq : ⟪x 0, x 3 - x 2⟫ = ⟪x 6, x 3 - x 2⟫)
    (h06_ne : ⟪x 0, x 6 - x 2⟫ ≠ ⟪x 6, x 6 - x 2⟫)
    (h63_ne : ⟪x 6, x 3 - x 2⟫ ≠ ⟪x 3, x 3 - x 2⟫)
    (h35_ne : ⟪x 3, x 3 - x 2⟫ ≠ ⟪x 5, x 3 - x 2⟫)
    (h50_ne : ⟪x 5, x 3 - x 2⟫ ≠ ⟪x 0, x 3 - x 2⟫)
    (h52_ne : ⟪x 5, x 3 - x 2⟫ ≠ ⟪x 2, x 3 - x 2⟫) :
    OB1CloseWallsX x F := by
  have hfac0536 : ∀ i : Fin (wall_cell0536_t7_32_62 F).n,
      0 < ⟪(wall_cell0536_t7_32_62 F).fac i, (wall_cell0536_t7_32_62 F).E0⟫ := by
    intro i; dsimp only [wall_cell0536_t7_32_62, cellWallOf] at i ⊢; fin_cases i
    · exact neg_N1_E0_pos F hu.1
    · exact a236_N3_E0 F
    · exact h4
  have hfacCp : ∀ i : Fin (wall_cellCp_t7_32_36 F).n,
      0 < ⟪(wall_cellCp_t7_32_36 F).fac i, (wall_cellCp_t7_32_36 F).E0⟫ := by
    intro i; dsimp only [wall_cellCp_t7_32_36, cellWallOf] at i ⊢; fin_cases i <;> dsimp
    · rw [inner_neg_left, ← F.hN 0 (x 3) (x 2), F.zero 0 2 (by decide), sub_zero]
      exact neg_pos.mpr (F.neg 0 3 (by decide))
    · exact neg_N1_E0_pos F hu.1
    · rw [inner_neg_left, ← F.hN 2 (x 3) (x 2), F.zero 2 2 (by decide), sub_zero]
      exact neg_pos.mpr (F.neg 2 3 (by decide))
    · exact h4
  have hn0536 : Nonempty (Fin (wall_cell0536_t7_32_62 F).n) :=
    ⟨⟨0, by dsimp [wall_cell0536_t7_32_62, cellWallOf]; decide⟩⟩
  have hnCp : Nonempty (Fin (wall_cellCp_t7_32_36 F).n) :=
    ⟨⟨0, by dsimp [wall_cellCp_t7_32_36, cellWallOf]; decide⟩⟩
  by_cases h06_lt : ⟪x 0, x 6 - x 2⟫ < ⟪x 6, x 6 - x 2⟫
  · -- z0(E1) < z6(E1)
    by_cases h30_lt : ⟪x 3, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫ ∧ ⟪x 0, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫
    · -- z2 < z3 < z0 = z6 < z5 at E0: use cellCp_t7_32_36 (rim [0,5,2,6], E1 = x3 - x6, z6(E1) < z0(E1))
      have h32_ne : x 3 - x 2 ≠ 0 :=
        sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (3 : Fin 7) ≠ 2))
      have hz23 : ⟪x 2, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ := by
        have hpos : 0 < ⟪x 3 - x 2, x 3 - x 2⟫ := real_inner_self_pos.mpr h32_ne
        rw [inner_sub_left] at hpos; linarith
      have h60_Cp : ⟪x 6, x 3 - x 6⟫ < ⟪x 0, x 3 - x 6⟫ := by
        have h36 : x 3 - x 6 = (x 3 - x 2) - (x 6 - x 2) := by abel
        simp only [h36, inner_sub_right] at *; linarith
      refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))))))))))
      refine ht_not_wallE_of_germ4 (W := wall_cellCp_t7_32_36 F) (by decide) hfacCp
        (by dsimp [cellC', WallFoot.c0526, wall_cellCp_t7_32_36, cellWallOf]; exact Or.inl h50_ne.symm)
        (by dsimp [cellC', WallFoot.c0526, wall_cellCp_t7_32_36, cellWallOf]; exact Or.inl (by linarith))
        (by dsimp [cellC', WallFoot.c0526, wall_cellCp_t7_32_36, cellWallOf]; exact Or.inl (by linarith))
        (by dsimp [cellC', WallFoot.c0526, wall_cellCp_t7_32_36, cellWallOf]; exact Or.inr ⟨h06_eq.symm, h60_Cp.ne⟩)
        (by dsimp [cellC', WallFoot.c0526, wall_cellCp_t7_32_36, cellWallOf]; exact Or.inl h30_lt.2)
        (by dsimp [cellC', WallFoot.c0526, wall_cellCp_t7_32_36, cellWallOf]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h06_eq, h60_Cp⟩)))))))
    · -- Either z0 < z3 or z5 < z0: use cell0536_t7_32_62 (rim [0,6,3,5], z0(E1) < z6(E1))
      refine Or.inr (ht_not_wallE_of_germ4 (W := wall_cell0536_t7_32_62 F) (by decide) hfac0536
        (by dsimp [cell0536, Cell0234.c0536, wall_cell0536_t7_32_62, cellWallOf]; exact Or.inr ⟨h06_eq, h06_lt.ne⟩)
        (by dsimp [cell0536, Cell0234.c0536, wall_cell0536_t7_32_62, cellWallOf]; exact Or.inl h63_ne)
        (by dsimp [cell0536, Cell0234.c0536, wall_cell0536_t7_32_62, cellWallOf]; exact Or.inl h35_ne)
        (by dsimp [cell0536, Cell0234.c0536, wall_cell0536_t7_32_62, cellWallOf]; exact Or.inl h50_ne)
        (by dsimp [cell0536, Cell0234.c0536, wall_cell0536_t7_32_62, cellWallOf]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h06_eq.symm, h06_lt⟩)))))
        (by
          dsimp [cell0536, Cell0234.c0536, wall_cell0536_t7_32_62, cellWallOf]
          push Not at h30_lt
          rcases lt_or_gt_of_ne h63_ne with h63 | h36
          · exact Or.inr (Or.inl (by linarith))
          · exact Or.inr (Or.inr (Or.inl (lt_of_le_of_ne (h30_lt (by linarith)) h50_ne)))))
  · -- z6(E1) < z0(E1)
    have h60_lt : ⟪x 6, x 6 - x 2⟫ < ⟪x 0, x 6 - x 2⟫ := lt_of_le_of_ne (le_of_not_gt h06_lt) h06_ne.symm
    by_cases h50_lt : ⟪x 5, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫ ∧ ⟪x 6, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫
    · -- z5 < z0 = z6 < z3 at E0: use cellCp_t7_32_36 (rim [0,5,2,6], E1 = x3 - x6, z0(E1) < z6(E1))
      have h06_Cp : ⟪x 0, x 3 - x 6⟫ < ⟪x 6, x 3 - x 6⟫ := by
        have h36 : x 3 - x 6 = (x 3 - x 2) - (x 6 - x 2) := by abel
        simp only [h36, inner_sub_right] at *; linarith
      have hp26 : ¬ (⟪x 2, x 3 - x 2⟫ = ⟪x 6, x 3 - x 2⟫ ∧ ⟪x 2, x 6 - x 2⟫ = ⟪x 6, x 6 - x 2⟫) :=
        ht_no_persistTie_26 F
      have h26_germ : Ob1u3PairGerm (x 2) (x 6) (x 3 - x 2) (x 3 - x 6) := by
        by_cases h26 : ⟪x 2, x 3 - x 2⟫ = ⟪x 6, x 3 - x 2⟫
        · refine Or.inr ⟨h26, fun h => hp26 ⟨h26, ?_⟩⟩
          have h36 : x 3 - x 6 = (x 3 - x 2) - (x 6 - x 2) := by abel
          simp only [h36, inner_sub_right] at h h26 ⊢; linarith
        · exact Or.inl h26
      refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))))))))))
      refine ht_not_wallE_of_germ4 (W := wall_cellCp_t7_32_36 F) (by decide) hfacCp
        (by dsimp [cellC', WallFoot.c0526, wall_cellCp_t7_32_36, cellWallOf]; exact Or.inl h50_ne.symm)
        (by dsimp [cellC', WallFoot.c0526, wall_cellCp_t7_32_36, cellWallOf]; exact Or.inl h52_ne)
        (by dsimp [cellC', WallFoot.c0526, wall_cellCp_t7_32_36, cellWallOf]; exact h26_germ)
        (by dsimp [cellC', WallFoot.c0526, wall_cellCp_t7_32_36, cellWallOf]; exact Or.inr ⟨h06_eq.symm, h06_Cp.ne'⟩)
        (by
          dsimp [cellC', WallFoot.c0526, wall_cellCp_t7_32_36, cellWallOf]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h06_eq.symm, h06_Cp⟩))))))
        (by
          dsimp [cellC', WallFoot.c0526, wall_cellCp_t7_32_36, cellWallOf]
          exact Or.inl h50_lt.1)
    · -- Either z0 < z5 or z3 < z6: use cell0536_t7_32_62!
      refine Or.inr (ht_not_wallE_of_germ4 (W := wall_cell0536_t7_32_62 F) (by decide) hfac0536
        (by dsimp [cell0536, Cell0234.c0536, wall_cell0536_t7_32_62, cellWallOf]; exact Or.inr ⟨h06_eq, h60_lt.ne'⟩)
        (by dsimp [cell0536, Cell0234.c0536, wall_cell0536_t7_32_62, cellWallOf]; exact Or.inl h63_ne)
        (by dsimp [cell0536, Cell0234.c0536, wall_cell0536_t7_32_62, cellWallOf]; exact Or.inl h35_ne)
        (by dsimp [cell0536, Cell0234.c0536, wall_cell0536_t7_32_62, cellWallOf]; exact Or.inl h50_ne)
        (by
          dsimp [cell0536, Cell0234.c0536, wall_cell0536_t7_32_62, cellWallOf]
          push Not at h50_lt
          rcases lt_or_gt_of_ne h50_ne with h50 | h05
          · have h36 : ⟪x 3, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫ := lt_of_le_of_ne (h50_lt h50) h63_ne.symm
            exact Or.inr (Or.inr (Or.inl h36))
          · rcases lt_or_gt_of_ne h63_ne with h63 | h36
            · exact Or.inr (Or.inl h05)
            · exact Or.inr (Or.inr (Or.inl (by linarith))))
        (by
          dsimp [cell0536, Cell0234.c0536, wall_cell0536_t7_32_62, cellWallOf]
          push Not at h50_lt
          rcases lt_or_gt_of_ne h50_ne with h50 | h05
          · exact Or.inr (Or.inr (Or.inl h50))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h06_eq, h60_lt⟩))))))

private lemma ht_z5_lt_z0_at_w43 (F : S0xFac 9 s0x_S24 x) (hP : C164EndShape x)
    (hcr : C164Crown06 x) :
    ⟪x 5, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫ := by
  obtain ⟨s, t, hs, hs1, ht, _, hdec⟩ := ob1u_decomp F hP
  have h43_ne : x 4 - x 3 ≠ 0 :=
    sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (4 : Fin 7) ≠ 3))
  have hz34 : ⟪x 3, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ := by
    have hpos : 0 < ⟪x 4 - x 3, x 4 - x 3⟫ := real_inner_self_pos.mpr h43_ne
    rw [inner_sub_left] at hpos; linarith
  have hz40 : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 0, x 4 - x 3⟫ := by
    dsimp only [C164Crown06] at hcr
    exact le_trans (le_max_right _ _) (le_trans hcr (min_le_left _ _))
  have hid := congrArg (fun y => ⟪y, x 4 - x 3⟫) hdec
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at hid
  have h1 : ⟪x 4, x 4 - x 3⟫ - ⟪x 0, x 4 - x 3⟫ ≤ s * (⟪x 4, x 4 - x 3⟫ - ⟪x 0, x 4 - x 3⟫) := by
    nlinarith [hs1.le, sub_nonpos.mpr hz40]
  have hmul : t * (⟪x 5, x 4 - x 3⟫ - ⟪x 0, x 4 - x 3⟫) < 0 := by linarith [hz34, hz40]
  have hsub : ⟪x 5, x 4 - x 3⟫ - ⟪x 0, x 4 - x 3⟫ < 0 :=
    (mul_neg_iff.mp hmul).elim (fun h => h.2) (fun h => absurd h.1 ht.asymm)
  linarith

private lemma ht_z3_lt_z6_at_w43 (F : S0xFac 9 s0x_S24 x) (hcr : C164Crown06 x) :
    ⟪x 3, x 4 - x 3⟫ < ⟪x 6, x 4 - x 3⟫ := by
  have h43_ne : x 4 - x 3 ≠ 0 :=
    sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (4 : Fin 7) ≠ 3))
  have hz34 : ⟪x 3, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ := by
    have hpos : 0 < ⟪x 4 - x 3, x 4 - x 3⟫ := real_inner_self_pos.mpr h43_ne
    rw [inner_sub_left] at hpos; linarith
  dsimp only [C164Crown06] at hcr
  exact lt_of_lt_of_le hz34 (le_trans (le_max_right _ _) (le_trans hcr (min_le_right _ _)))

private lemma ht_not_segLet_of_both_le {k : ℕ} (P : Fin k → ℝ³) (j : Fin 4 ⊕ Fin k)
    (h0 : ⟪Sum.elim (a236Fac ht_ex_F) P j, ht_ex_x 3 - ht_ex_x 2⟫ ≤ 0)
    (h1 : ⟪Sum.elim (a236Fac ht_ex_F) P j, ht_ex_x 6 - ht_ex_x 2⟫ ≤ 0) :
    ¬ A236Piece ht_ex_F P := by
  intro hseg
  obtain ⟨l, hl0, hl1, hall⟩ := (segLet_iff _ _ _).1 hseg
  have hj := hall j
  change 0 < ⟪Sum.elim (a236Fac ht_ex_F) P j, a236Pt ht_ex_x (1 - l) l⟫ at hj
  rw [a236Pt, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hj
  have h1l : 0 ≤ 1 - l := by linarith
  linarith [mul_nonpos_of_nonneg_of_nonpos h1l h0, mul_nonpos_of_nonneg_of_nonpos hl0.le h1]

/-- **Non-vacuity witness for `OB1UF4TieX`:** `(ht_ex_x, ht_ex_F)` satisfies all 9 facets strict and
every hypothesis of `OB1UF4TieX` (with `0 < ⟪ht_ex_F.N 4, ht_ex_x 3 - ht_ex_x 2⟫` and the double
`(5, 0)` tie `⟪ht_ex_x 5, E0⟫ = ⟪ht_ex_x 0, E0⟫` and `⟪ht_ex_x 5, E1⟫ = ⟪ht_ex_x 0, E1⟫`). -/
theorem ht_witness :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧ H24K.SAT.OB1 x ∧ A236E x F ∧ OB1URes x F ∧
      C164EndShape x ∧ 0 ≤ ⟪F.N 4, x 3 - x 2⟫ ∧ ¬ F4TieHK x F ∧
      (⟪F.N 4, x 3 - x 2⟫ = 0 ∨ ¬ Ob1u3E0Dist x) := by
  refine ⟨ht_ex_x, ht_ex_F, ?_⟩
  have hdet : det24 ht_ex_x = 30 := by
    simp [det24, vol3, ht_ex_x]; norm_num
  have ha3 : oblX0 ht_ex_x 3 = 31/60 := by
    rw [oblX0, vol3, hdet]; simp [ht_ex_x]; norm_num
  have hb3 : oblX2 ht_ex_x 3 = 27/20 := by
    rw [oblX2, vol3, hdet]; simp [ht_ex_x]; norm_num
  have hc3 : oblX6 ht_ex_x 3 = 5/4 := by
    rw [oblX6, vol3, hdet]; simp [ht_ex_x]; norm_num
  have ha4 : oblX0 ht_ex_x 4 = 38635/74152 := by
    rw [oblX0, vol3, hdet]; simp [ht_ex_x]; norm_num
  have hb4 : oblX2 ht_ex_x 4 = 1/4 := by
    rw [oblX2, vol3, hdet]; simp [ht_ex_x]; norm_num
  have hc4 : oblX6 ht_ex_x 4 = 3/2 := by
    rw [oblX6, vol3, hdet]; simp [ht_ex_x]; norm_num
  have ha5 : oblX0 ht_ex_x 5 = 73/93 := by
    rw [oblX0, vol3, hdet]; simp [ht_ex_x]; norm_num
  have hb5 : oblX2 ht_ex_x 5 = 5/2 := by
    rw [oblX2, vol3, hdet]; simp [ht_ex_x]; norm_num
  have hc5 : oblX6 ht_ex_x 5 = 1/10 := by
    rw [oblX6, vol3, hdet]; simp [ht_ex_x]; norm_num
  have hw3 : omega3 ht_ex_x = 96/31 := by rw [omega3, ha3, hb3, hc3]; norm_num
  have hw4 : omega4 ht_ex_x = 75711/18538 := by rw [omega4, ha4, hb4, hc4]; norm_num
  have hw5 : omega5 ht_ex_x = 2125/93 := by rw [omega5, ha5, hb5, hc5]; norm_num
  have hD : 0 ≤ Delta24 ht_ex_x := by rw [Delta24, hw3, hw4, hw5]; norm_num
  have hCbar : CbarIn ht_ex_x :=
    ⟨by rw [hw3]; norm_num, by rw [hw4]; norm_num, by rw [hw5]; norm_num, hD⟩
  have hOB1 : H24K.SAT.OB1 ht_ex_x := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [ht_ex_x, PiLp.inner_apply, Fin.sum_univ_three]
  have ha2u : a2u ht_ex_x = !₂[6, 0, 480/31] := by
    rw [a2u, hw3]
    ext i; fin_cases i
    · simp [ht_ex_x]
    · simp [ht_ex_x]
    · simp [ht_ex_x]; norm_num
  have hN3 : 0 < ⟪ht_ex_F.N 3, a2u ht_ex_x⟫ := by
    rw [ha2u]
    simp [ht_ex_F, ht_ex_N, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hA236E : A236E ht_ex_x ht_ex_F := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply ht_not_segLet_of_both_le ![ht_ex_x 1 - ht_ex_x 0] (Sum.inr 0)
      · simp [ht_ex_x, PiLp.inner_apply, Fin.sum_univ_three]
      · simp [ht_ex_x, PiLp.inner_apply, Fin.sum_univ_three]
    · apply ht_not_segLet_of_both_le ![ht_ex_x 5 - ht_ex_x 0, ht_ex_x 6 - ht_ex_x 0] (Sum.inr 0)
      · simp [ht_ex_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
      · simp [ht_ex_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · apply ht_not_segLet_of_both_le ![ht_ex_x 5 - ht_ex_x 0, ht_ex_x 3 - ht_ex_x 0] (Sum.inr 0)
      · simp [ht_ex_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
      · simp [ht_ex_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · apply ht_not_segLet_of_both_le ![ht_ex_x 3 - ht_ex_x 6, ht_ex_x 5 - ht_ex_x 3] (Sum.inr 1)
      · simp [ht_ex_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
      · simp [ht_ex_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · apply ht_not_segLet_of_both_le ![ht_ex_x 6 - ht_ex_x 3, ht_ex_x 1 - ht_ex_x 6] (Sum.inr 1)
      · simp [ht_ex_x, PiLp.inner_apply, Fin.sum_univ_three]
      · simp [ht_ex_x, PiLp.inner_apply, Fin.sum_univ_three]
    · apply ht_not_segLet_of_both_le ![a236Q ht_ex_x, ht_ex_x 3 - ht_ex_x 0, ht_ex_x 6 - ht_ex_x 0]
        (Sum.inr 0)
      · simp only [Sum.elim_inr, Matrix.cons_val_zero]
        rw [inner_a236Q, hdet]; simp [Split.det3, ht_ex_x]; norm_num
      · simp only [Sum.elim_inr, Matrix.cons_val_zero]
        rw [inner_a236Q, hdet]; simp [Split.det3, ht_ex_x]; norm_num
  have h50_E0 : ⟪ht_ex_x 5, ht_ex_x 3 - ht_ex_x 2⟫ = ⟪ht_ex_x 0, ht_ex_x 3 - ht_ex_x 2⟫ := by
    simp [ht_ex_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have h50_E1 : ⟪ht_ex_x 5, ht_ex_x 6 - ht_ex_x 2⟫ = ⟪ht_ex_x 0, ht_ex_x 6 - ht_ex_x 2⟫ := by
    simp [ht_ex_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hb3' : 1 < oblX2 ht_ex_x 3 := by rw [hb3]; norm_num
  have hFaceU : FaceUCrownE0W ht_ex_x ht_ex_F := by
    refine ⟨⟨⟨(faceU_germs ht_ex_F hb3' hN3).resolve_left (not_not.mpr hA236E), ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · intro hcp
      have h50_u : ⟪ht_ex_x 5, a2u ht_ex_x⟫ = ⟪ht_ex_x 0, a2u ht_ex_x⟫ := by
        rw [ha2u]; simp [ht_ex_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
      exact hcp.2.2.2.1 h50_u.symm
    · rintro ⟨_, hcp⟩
      exact hcp.2.2.2.1 h50_E0.symm
    · rintro ⟨_, _, hcp⟩
      exact hcp.1 h50_E0
    · rintro ⟨h4neg, _⟩
      have h4pos : 0 < ⟪ht_ex_F.N 4, ht_ex_x 3 - ht_ex_x 2⟫ := by
        simp [ht_ex_F, ht_ex_N, ht_ex_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
      exact h4neg.not_ge h4pos.le
    · rintro ⟨h4le, _⟩
      have h4pos : 0 < ⟪ht_ex_F.N 4, ht_ex_x 3 - ht_ex_x 2⟫ := by
        simp [ht_ex_F, ht_ex_N, ht_ex_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
      exact h4le.not_gt h4pos
  refine ⟨hCbar, hOB1, hA236E, ⟨hb3', hN3, hFaceU⟩,
    ⟨by rw [hc3, hc4]; norm_num, by rw [ha3, ha4]; norm_num,
     by rw [ha3, hb3, hc3, ha4, hb4, hc4, hw5]; norm_num⟩,
    by simp [ht_ex_F, ht_ex_N, ht_ex_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num,
    fun hHK => hHK.2.2.2.2.2.2.2 h50_E1,
    Or.inr fun hD => hD.2.2.2.1 h50_E0⟩

/-! ## Task HT4: `(0, 6)` persistent tie on `sym24` twin (`A2.t7_32_62`) -/

private lemma ht_twin_A2t7_fac3_E0 (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪(Sym.sym24 F).N 3, (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 2⟫ := by
  simp only [Sym.sym24_N, Sym.sig24, Function.comp_apply, Sym.pi24_3, Sym.pi24_2]
  change 0 < ⟪F.N 3, x 3 - x 6⟫
  rw [← F.hN 3 (x 3) (x 6), F.zero 3 3 (by decide), zero_sub, neg_pos]
  exact F.neg 3 6 (by decide)

private lemma ht_twin_A2t7_fac1_E1 (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪(Sym.sym24 F).N 1, (x ∘ Sym.pi24) 6 - (x ∘ Sym.pi24) 2⟫ := by
  simp only [Sym.sym24_N, Sym.sig24, Function.comp_apply, Sym.pi24_6, Sym.pi24_2]
  change 0 < ⟪F.N 0, x 2 - x 6⟫
  rw [← F.hN 0 (x 2) (x 6), F.zero 0 2 (by decide), zero_sub, neg_pos]
  exact F.neg 0 6 (by decide)

private lemma ht_twin_A2t7_fac4_E1 (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪(Sym.sym24 F).N 4, (x ∘ Sym.pi24) 6 - (x ∘ Sym.pi24) 2⟫ := by
  simp only [Sym.sym24_N, Sym.sig24, Function.comp_apply, Sym.pi24_6, Sym.pi24_2]
  change 0 < ⟪F.N 2, x 2 - x 6⟫
  rw [← F.hN 2 (x 2) (x 6), F.zero 2 2 (by decide), zero_sub, neg_pos]
  exact F.neg 2 6 (by decide)

private lemma ht_twin_A2t7_fac4_wl0 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    0 < ⟪(Sym.sym24 F).N 4, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ := by
  simp only [Sym.sym24_N, Sym.sig24]
  change 0 < ⟪F.N 2, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫
  have h0 : ⟪F.N 2, x 0 - x 1⟫ = -F.f 2 (x 1) := by
    rw [← F.hN 2 (x 0) (x 1), F.zero 2 0 (by decide), zero_sub]
  have h2 : ⟪F.N 2, x 2 - x 1⟫ = -F.f 2 (x 1) := by
    rw [← F.hN 2 (x 2) (x 1), F.zero 2 2 (by decide), zero_sub]
  have hf1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  rw [inner_add_right, real_inner_smul_right, h0, h2]
  nlinarith [hC.1]

private lemma ht_twin_A2t7_z0_lt_z3_E0 (F : S0xFac 9 s0x_S24 x)
    (h06_E0 : ⟪x 0, x 3 - x 2⟫ = ⟪x 6, x 3 - x 2⟫)
    (h06_E1 : ⟪x 0, x 6 - x 2⟫ = ⟪x 6, x 6 - x 2⟫) :
    ⟪x 0, x 3 - x 6⟫ < ⟪x 3, x 3 - x 6⟫ := by
  have h36_ne : x 3 - x 6 ≠ 0 :=
    sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (3 : Fin 7) ≠ 6))
  have h06_36 : ⟪x 0, x 3 - x 6⟫ = ⟪x 6, x 3 - x 6⟫ := by
    rw [show x 3 - x 6 = (x 3 - x 2) - (x 6 - x 2) by abel,
      inner_sub_right (x 0), inner_sub_right (x 6), h06_E0, h06_E1]
  have hpos : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ := real_inner_self_pos.mpr h36_ne
  rw [inner_sub_left] at hpos
  linarith

private lemma ht_twin_A2t7_z4_lt_z3_E0 (F : S0xFac 9 s0x_S24 x) (hcr : C164Crown06 x) :
    ⟪x 4, x 3 - x 6⟫ < ⟪x 3, x 3 - x 6⟫ := by
  have h43_ne : x 4 - x 3 ≠ 0 :=
    sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (4 : Fin 7) ≠ 3))
  have hz46 : ⟪x 4 - x 6, x 4 - x 3⟫ ≤ 0 := by
    dsimp only [C164Crown06] at hcr
    have h := le_trans (le_max_right _ _) (le_trans hcr (min_le_right _ _))
    rw [inner_sub_left]; linarith
  have hpos : 0 < ⟪x 4 - x 3, x 4 - x 3⟫ := real_inner_self_pos.mpr h43_ne
  have hsplit : ⟪x 3 - x 4, x 3 - x 6⟫ = ⟪x 4 - x 3, x 4 - x 3⟫ - ⟪x 4 - x 6, x 4 - x 3⟫ := by
    rw [show x 3 - x 4 = -(x 4 - x 3) by abel, show x 3 - x 6 = (x 4 - x 6) - (x 4 - x 3) by abel,
      inner_neg_left, inner_sub_right, real_inner_comm (x 4 - x 3) (x 4 - x 6)]
    ring
  rw [inner_sub_left] at hsplit
  linarith

private lemma ht_p06_gram_eqs (F : S0xFac 9 s0x_S24 x)
    (h06_E0 : ⟪x 0, x 3 - x 2⟫ = ⟪x 6, x 3 - x 2⟫)
    (h06_E1 : ⟪x 0, x 6 - x 2⟫ = ⟪x 6, x 6 - x 2⟫) :
    ⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 6 - x 1, x 6 - x 1⟫ =
      ⟪x 0 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ ∧
    ⟪x 0 - x 1, x 0 - x 1⟫ =
      ⟪x 0 - x 1, x 6 - x 1⟫ + omega3 x * (⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫) := by
  have T := type24OfFac F
  have h06_36 : ⟪x 0 - x 6, x 3 - x 2⟫ = 0 := by rw [inner_sub_left, h06_E0, sub_self]
  have h06_62 : ⟪x 0 - x 6, x 6 - x 2⟫ = 0 := by rw [inner_sub_left, h06_E1, sub_self]
  have h62_eq : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  have h06_eq : x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) := by abel
  have hg : ⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 6 - x 1, x 6 - x 1⟫ =
      ⟪x 0 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ := by
    rw [h06_eq, h62_eq, inner_sub_left] at h06_62
    rw [inner_sub_right (x 0 - x 1), inner_sub_right (x 6 - x 1)] at h06_62
    have hcomm : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
    linarith
  have h32_eq : x 3 - x 2 = oblX0 x 3 • (x 0 - x 1) + (oblX2 x 3 - 1) • (x 2 - x 1) +
      oblX6 x 3 • (x 6 - x 1) := by
    have := T.rep 3
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, this]; module
  have hK_eq : ⟪(x 0 - x 1) - (x 6 - x 1), x 2 - x 1⟫ =
      ⟪(x 0 - x 1) - (x 6 - x 1), x 6 - x 1⟫ := by
    rw [← h06_eq, show x 2 - x 1 = (x 6 - x 1) - (x 6 - x 2) by abel, inner_sub_right, h06_62,
      sub_zero]
  have hw3 : oblX2 x 3 + oblX6 x 3 - 1 = omega3 x * oblX0 x 3 := by
    have := T.eq3; linarith
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have h00_eq : ⟪x 0 - x 1, x 0 - x 1⟫ =
      ⟪x 0 - x 1, x 6 - x 1⟫ + omega3 x * (⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫) := by
    rw [h06_eq, h32_eq] at h06_36
    simp only [inner_add_right, real_inner_smul_right] at h06_36
    rw [hK_eq] at h06_36
    have h1 : oblX0 x 3 * ⟪(x 0 - x 1) - (x 6 - x 1), x 0 - x 1⟫ +
        (oblX2 x 3 + oblX6 x 3 - 1) * ⟪(x 0 - x 1) - (x 6 - x 1), x 6 - x 1⟫ = 0 := by linarith
    rw [hw3] at h1
    have h2 : oblX0 x 3 * (⟪(x 0 - x 1) - (x 6 - x 1), x 0 - x 1⟫ +
        omega3 x * ⟪(x 0 - x 1) - (x 6 - x 1), x 6 - x 1⟫) = 0 := by linarith
    have h3 : ⟪(x 0 - x 1) - (x 6 - x 1), x 0 - x 1⟫ +
        omega3 x * ⟪(x 0 - x 1) - (x 6 - x 1), x 6 - x 1⟫ = 0 :=
      (mul_eq_zero.mp h2).resolve_left ha3.ne'
    have h4 : ⟪(x 0 - x 1) - (x 6 - x 1), x 0 - x 1⟫ =
        ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
      rw [inner_sub_left, real_inner_comm (x 6 - x 1) (x 0 - x 1)]
    have h5 : ⟪(x 0 - x 1) - (x 6 - x 1), x 6 - x 1⟫ =
        ⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 6 - x 1, x 6 - x 1⟫ := by
      rw [inner_sub_left]
    linear_combination h3 - h4 - omega3 x * h5
  exact ⟨hg, h00_eq⟩

private lemma ht_twin_A2t7_z0_le_z1_wl0 (hC : CbarIn x) (hO : H24K.SAT.OB1 x)
    (h06_E0 : ⟪x 0, x 3 - x 2⟫ = ⟪x 6, x 3 - x 2⟫)
    (h06_E1 : ⟪x 0, x 6 - x 2⟫ = ⟪x 6, x 6 - x 2⟫)
    (F : S0xFac 9 s0x_S24 x) :
    ⟪x 0 - x 1, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ ≤ 0 ∧
      ⟪x 0 - x 1, x 2 - x 6⟫ < 0 := by
  obtain ⟨hg, h00_eq⟩ := ht_p06_gram_eqs F h06_E0 h06_E1
  refine ⟨?_, ?_⟩
  · rw [inner_add_right, real_inner_smul_right]
    have hsum : ⟪x 0 - x 1, x 0 - x 1⟫ + omega3 x * ⟪x 0 - x 1, x 2 - x 1⟫ =
        ⟪x 0 - x 1, x 6 - x 1⟫ + omega3 x * ⟪x 2 - x 1, x 6 - x 1⟫ := by
      linear_combination h00_eq - omega3 x * hg
    rw [hsum]
    linarith [hO.2.1, mul_nonpos_of_nonneg_of_nonpos (by linarith [hC.1] : 0 ≤ omega3 x) hO.2.2]
  · have h66_pos : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.mpr
      (sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (6 : Fin 7) ≠ 1)))
    have hdiff : ⟪x 0 - x 1, x 2 - x 6⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 6 - x 1, x 6 - x 1⟫ := by
      rw [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, inner_sub_right]; linarith
    rw [hdiff]; linarith [hO.2.2]

private lemma ht_twin_A2t7_z1_lt_z2_wl0 (hC : CbarIn x) (hO : H24K.SAT.OB1 x)
    (h06_E0 : ⟪x 0, x 3 - x 2⟫ = ⟪x 6, x 3 - x 2⟫)
    (h06_E1 : ⟪x 0, x 6 - x 2⟫ = ⟪x 6, x 6 - x 2⟫)
    (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪x 2 - x 1, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ := by
  have T := type24OfFac F
  obtain ⟨hg, h00_eq⟩ := ht_p06_gram_eqs F h06_E0 h06_E1
  have h66_pos : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.mpr
    (sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (6 : Fin 7) ≠ 1)))
  have hg02_neg : ⟪x 0 - x 1, x 2 - x 1⟫ < 0 := by linarith [hO.2.1, hO.2.2]
  have hle : ⟪x 0 - x 1, x 0 - x 1⟫ ≤ omega3 x * (-⟪x 0 - x 1, x 2 - x 1⟫) := by
    have hdiff : omega3 x * (-⟪x 0 - x 1, x 2 - x 1⟫) - ⟪x 0 - x 1, x 0 - x 1⟫ =
        -omega3 x * ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
      linear_combination -h00_eq + omega3 x * hg
    have hnonneg : 0 ≤ -omega3 x * ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
      have : 0 ≤ (-omega3 x) * ⟪x 2 - x 1, x 6 - x 1⟫ :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith [hC.1]) hO.2.2
      linarith [hO.2.1]
    linarith
  have hli : ¬ ∃ c : ℝ, x 0 - x 1 = c • (x 2 - x 1) := by
    rintro ⟨c, hc⟩
    have hdet : det24 x ≠ 0 := T.det_ne
    have h0' : det24 x = 0 := by
      dsimp only [det24]
      rw [hc]
      simp only [vol3, PiLp.smul_apply, smul_eq_mul]; ring
    exact hdet h0'
  have h22_pos : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.mpr
    (sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (2 : Fin 7) ≠ 1)))
  have hcs : ⟪x 0 - x 1, x 2 - x 1⟫ ^ 2 < ⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 2 - x 1, x 2 - x 1⟫ := by
    set e0 := x 0 - x 1
    set e2 := x 2 - x 1
    set r := ⟪e0, e2⟫ / ⟪e2, e2⟫
    have hq : 0 < ⟪e0 - r • e2, e0 - r • e2⟫ :=
      real_inner_self_pos.mpr (fun h => hli ⟨r, sub_eq_zero.mp h⟩)
    have hq' : ⟪e0 - r • e2, e0 - r • e2⟫ =
        ⟪e0, e0⟫ - 2 * r * ⟪e0, e2⟫ + r ^ 2 * ⟪e2, e2⟫ := by
      rw [inner_sub_left e0 (r • e2), inner_sub_right e0 e0 (r • e2),
        inner_sub_right (r • e2) e0 (r • e2), real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, real_inner_comm e2 e0]
      ring
    have hmul : 0 < ⟪e2, e2⟫ * (⟪e0, e0⟫ - 2 * r * ⟪e0, e2⟫ + r ^ 2 * ⟪e2, e2⟫) :=
      mul_pos h22_pos (by linarith [hq, hq'])
    have hid : ⟪e2, e2⟫ * (⟪e0, e0⟫ - 2 * r * ⟪e0, e2⟫ + r ^ 2 * ⟪e2, e2⟫) =
        ⟪e0, e0⟫ * ⟪e2, e2⟫ - ⟪e0, e2⟫ ^ 2 := by
      dsimp only [r]; field_simp; ring
    linarith
  have hmul : ⟪x 0 - x 1, x 2 - x 1⟫ ^ 2 <
      omega3 x * (-⟪x 0 - x 1, x 2 - x 1⟫) * ⟪x 2 - x 1, x 2 - x 1⟫ :=
    lt_of_lt_of_le hcs (mul_le_mul_of_nonneg_right hle h22_pos.le)
  have hlt : 0 < (-⟪x 0 - x 1, x 2 - x 1⟫) *
      (⟪x 0 - x 1, x 2 - x 1⟫ + omega3 x * ⟪x 2 - x 1, x 2 - x 1⟫) := by nlinarith
  have hpos : 0 < ⟪x 0 - x 1, x 2 - x 1⟫ + omega3 x * ⟪x 2 - x 1, x 2 - x 1⟫ :=
    pos_of_mul_pos_right hlt (by linarith)
  rw [inner_add_right, real_inner_smul_right]
  simpa [real_inner_comm] using hpos

private lemma ht_segLet_of_interior_rise {ι : Type*} [Fintype ι] [Nonempty ι] (E0 E1 : ℝ³)
    (forms : ι → ℝ³) {l0 : ℝ} (hl0 : 0 ≤ l0) (hl1 : l0 < 1)
    (hg : ∀ i, 0 < ⟪forms i, (1 - l0) • E0 + l0 • E1⟫ ∨
      (⟪forms i, (1 - l0) • E0 + l0 • E1⟫ = 0 ∧ 0 < ⟪forms i, E1⟫)) :
    SegLet forms E0 E1 := by
  set w0 := (1 - l0) • E0 + l0 • E1
  obtain ⟨t0, ht0_pos, ht0_lt1, hall⟩ := (segLet_iff forms w0 E1).1 (ht_segLet_of_germ_E0 w0 E1 forms hg)
  set l' := (1 - t0) * l0 + t0
  have hl'0 : 0 < l' := by nlinarith
  have hl'1 : l' < 1 := by nlinarith
  refine (segLet_iff forms E0 E1).2 ⟨l', hl'0, hl'1, fun i => ?_⟩
  have heq : (1 - l') • E0 + l' • E1 = (1 - t0) • w0 + t0 • E1 := by
    dsimp only [l', w0]; module
  rw [heq]; exact hall i

private lemma ht_twin_closeX_of_not_A2t7 {y : Fin 7 → ℝ³} {G : S0xFac 9 s0x_S24 y}
    (h : ¬ WallE_cellA2_t7_32_62 y G) : OB1CloseWallsX y G :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (fun hK => h hK.1.1.1.1.1))))))))))))))))))))

private lemma ht_twin_A2t7_z04_ne (F : S0xFac 9 s0x_S24 x)
    (h06_E0 : ⟪x 0, x 3 - x 2⟫ = ⟪x 6, x 3 - x 2⟫)
    (h06_E1 : ⟪x 0, x 6 - x 2⟫ = ⟪x 6, x 6 - x 2⟫) :
    ⟪x 4 - x 0, x 3 - x 6⟫ ≠ 0 ∨ ⟪x 4 - x 0, x 2 - x 6⟫ ≠ 0 := by
  by_contra h
  push Not at h
  have h40_E0 : ⟪x 4, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫ := by
    have hsub : ⟪x 4 - x 0, x 3 - x 2⟫ = 0 := by
      rw [show x 3 - x 2 = (x 3 - x 6) - (x 2 - x 6) by abel, inner_sub_right, h.1, h.2, sub_zero]
    rw [inner_sub_left] at hsub; linarith
  have h40_E1 : ⟪x 4, x 6 - x 2⟫ = ⟪x 0, x 6 - x 2⟫ := by
    have hsub : ⟪x 4 - x 0, x 6 - x 2⟫ = 0 := by
      rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_right, h.2, neg_zero]
    rw [inner_sub_left] at hsub; linarith
  obtain ⟨t, -, ht⟩ := ht_persistTie_smul_N7 F (by decide : (4 : Fin 7) ≠ 0) ⟨h40_E0, h40_E1⟩
  obtain ⟨s, hs0, hs⟩ := ht_persistTie_smul_N7 F (by decide : (0 : Fin 7) ≠ 6) ⟨h06_E0, h06_E1⟩
  have h1_06 : ⟪F.N 1, x 0 - x 6⟫ = 0 := by
    rw [← F.hN 1 (x 0) (x 6), F.zero 1 0 (by decide), F.zero 1 6 (by decide), sub_self]
  have h1_N7 : ⟪F.N 1, F.N 7⟫ = 0 := by
    rw [hs, real_inner_smul_right] at h1_06
    exact (mul_eq_zero.mp h1_06).resolve_left hs0
  have h1_40 : ⟪F.N 1, x 4 - x 0⟫ < 0 := by
    rw [← F.hN 1 (x 4) (x 0), F.zero 1 0 (by decide), sub_zero]
    exact F.neg 1 4 (by decide)
  rw [ht, real_inner_smul_right, h1_N7, mul_zero] at h1_40
  exact lt_irrefl 0 h1_40

theorem ht_twin_not_wallE_A2_t7_of_c3_lt_one (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hO : H24K.SAT.OB1 x) (hcr : C164Crown06 x) (hc3 : oblX6 x 3 < 1)
    (h06_E0 : ⟪x 0, x 3 - x 2⟫ = ⟪x 6, x 3 - x 2⟫)
    (h06_E1 : ⟪x 0, x 6 - x 2⟫ = ⟪x 6, x 6 - x 2⟫) :
    OB1CloseWallsX (x ∘ Sym.pi24) (Sym.sym24 F) := by
  have hz04_ne := ht_twin_A2t7_z04_ne F h06_E0 h06_E1
  refine ht_twin_closeX_of_not_A2t7 ?_
  intro hW
  have T := type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have h1 : 0 < ⟪(Sym.sym24 F).N 1, (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 2⟫ := by
    simp only [Sym.sym24_N, Sym.sig24, Function.comp_apply, Sym.pi24_3, Sym.pi24_2]
    change 0 < ⟪F.N 0, x 3 - x 6⟫
    have hN0_e0 : ⟪F.N 0, x 0 - x 1⟫ = 0 := by
      rw [← F.hN 0 (x 0) (x 1), F.zero 0 0 (by decide), F.zero 0 1 (by decide), sub_self]
    have hN0_e2 : ⟪F.N 0, x 2 - x 1⟫ = 0 := by
      rw [← F.hN 0 (x 2) (x 1), F.zero 0 2 (by decide), F.zero 0 1 (by decide), sub_self]
    have hN0_e6 : ⟪F.N 0, x 6 - x 1⟫ < 0 := by
      rw [← F.hN 0 (x 6) (x 1), F.zero 0 1 (by decide), sub_zero]; exact F.neg 0 6 (by decide)
    have h36 : x 3 - x 6 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) +
        (oblX6 x 3 - 1) • (x 6 - x 1) := by
      have := T.rep 3
      rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, this]; module
    rw [h36, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, hN0_e0, hN0_e2, mul_zero, mul_zero, zero_add, zero_add]
    nlinarith
  have h3 := ht_twin_A2t7_fac3_E0 F
  have h4 : 0 < ⟪(Sym.sym24 F).N 4, (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 2⟫ := by
    simp only [Sym.sym24_N, Sym.sig24, Function.comp_apply, Sym.pi24_3, Sym.pi24_2]
    change 0 < ⟪F.N 2, x 3 - x 6⟫
    have hdec : x 3 - x 6 = oblX0 x 3 • ((x 0 - x 1) + omega3 x • (x 2 - x 1)) +
        (1 - oblX6 x 3) • (x 2 - x 6) := by
      have h3r := T.rep 3
      have hw3 : oblX2 x 3 = omega3 x * oblX0 x 3 + (1 - oblX6 x 3) := by linarith [T.eq3]
      rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, h3r, hw3]
      simp only [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel]
      module
    have h4w : 0 < ⟪F.N 2, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ := by
      simpa [Sym.sym24_N, Sym.sig24] using ht_twin_A2t7_fac4_wl0 F hC
    have h4e : 0 < ⟪F.N 2, x 2 - x 6⟫ := by
      simpa [Sym.sym24_N, Sym.sig24, Function.comp_apply, Sym.pi24_6, Sym.pi24_2] using
        ht_twin_A2t7_fac4_E1 F
    rw [hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    nlinarith
  have hz2 : 0 < ⟪x 2 - x 1, x 3 - x 6⟫ := by
    have hdec : x 3 - x 6 = oblX0 x 3 • ((x 0 - x 1) + omega3 x • (x 2 - x 1)) +
        (1 - oblX6 x 3) • (x 2 - x 6) := by
      have h3r := T.rep 3
      have hw3 : oblX2 x 3 = omega3 x * oblX0 x 3 + (1 - oblX6 x 3) := by linarith [T.eq3]
      rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, h3r, hw3]
      simp only [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel]
      module
    have hw := ht_twin_A2t7_z1_lt_z2_wl0 hC hO h06_E0 h06_E1 F
    have h22 : 0 < ⟪x 2 - x 1, x 2 - x 6⟫ := by
      have h22p : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.mpr
        (sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (2 : Fin 7) ≠ 1)))
      rw [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, inner_sub_right]
      linarith [hO.2.2]
    rw [hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    nlinarith
  have hz03 := ht_twin_A2t7_z0_lt_z3_E0 F h06_E0 h06_E1
  have hz43 := ht_twin_A2t7_z4_lt_z3_E0 F hcr
  have hz01 : ⟪x 0 - x 1, x 3 - x 6⟫ < 0 := by
    have hdec : x 3 - x 6 = oblX0 x 3 • ((x 0 - x 1) + omega3 x • (x 2 - x 1)) +
        (1 - oblX6 x 3) • (x 2 - x 6) := by
      have h3r := T.rep 3
      have hw3 : oblX2 x 3 = omega3 x * oblX0 x 3 + (1 - oblX6 x 3) := by linarith [T.eq3]
      rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, h3r, hw3]
      simp only [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel]
      module
    have hw := ht_twin_A2t7_z0_le_z1_wl0 hC hO h06_E0 h06_E1 F
    rw [hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    nlinarith
  have : Nonempty (Fin (wall_cellA2_t7_32_62 (Sym.sym24 F)).n ⊕ ZMod cellA2.k) :=
    ⟨Sum.inl ⟨0, by dsimp [wall_cellA2_t7_32_62, cellWallOf]; decide⟩⟩
  have hclose_with (i0 : ZMod cellA2.k) (L : ℕ)
      (h_j0 : 0 < ⟪rForm (fun i => (x ∘ Sym.pi24) (cellA2.r i)) i0 L 0, x 3 - x 6⟫ ∨
        (⟪rForm (fun i => (x ∘ Sym.pi24) (cellA2.r i)) i0 L 0, x 3 - x 6⟫ = 0 ∧
         0 < ⟪rForm (fun i => (x ∘ Sym.pi24) (cellA2.r i)) i0 L 0, x 2 - x 6⟫))
      (h_j2 : 0 < ⟪rForm (fun i => (x ∘ Sym.pi24) (cellA2.r i)) i0 L 2, x 3 - x 6⟫ ∨
        (⟪rForm (fun i => (x ∘ Sym.pi24) (cellA2.r i)) i0 L 2, x 3 - x 6⟫ = 0 ∧
         0 < ⟪rForm (fun i => (x ∘ Sym.pi24) (cellA2.r i)) i0 L 2, x 2 - x 6⟫))
      (h_j1 : (1 - i0).val < L) (h_j3 : ¬(3 - i0).val < L) (h_j4 : ¬(4 - i0).val < L) : False := by
    refine hW.1 i0 L (ht_segLet_of_germ_E0 _ _ _ (fun j => ?_))
    dsimp only [wall_cellA2_t7_32_62, cellWallOf] at j ⊢
    rcases j with i | j
    · left; fin_cases i
      · exact h1
      · exact h3
      · exact h4
    · have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by revert j; decide
      rcases hj_cases with rfl | rfl | rfl | rfl | rfl
      · simpa only [Sum.elim_inr, Function.comp_apply, Sym.pi24_3, Sym.pi24_2, Sym.pi24_6] using h_j0
      · left
        rw [Sum.elim_inr]; dsimp only [rForm]; rw [ite_eq_left h_j1]
        simp only [Function.comp_apply, show cellA2.r 1 = 5 by decide, show cellA2.r (1 + 1) = 3 by decide,
          Sym.pi24_5, Sym.pi24_3, Sym.pi24_2]
        rw [inner_sub_left]; linarith [hz43]
      · simpa only [Sum.elim_inr, Function.comp_apply, Sym.pi24_3, Sym.pi24_2, Sym.pi24_6] using h_j2
      · left
        rw [Sum.elim_inr]; dsimp only [rForm]; rw [ite_eq_right h_j3]
        simp only [Function.comp_apply, show cellA2.r 3 = 6 by decide, show cellA2.r (3 + 1) = 1 by decide,
          Sym.pi24_6, Sym.pi24_1, Sym.pi24_2]
        exact hz2
      · left
        rw [Sum.elim_inr]; dsimp only [rForm]; rw [ite_eq_right h_j4]
        simp only [Function.comp_apply, show cellA2.r 4 = 1 by decide, show cellA2.r (4 + 1) = 0 by decide,
          Sym.pi24_1, Sym.pi24_0, Sym.pi24_3, Sym.pi24_2]
        rw [inner_sub_left] at hz01 ⊢; linarith
  have h23_le : ⟪x 3 - x 2, x 3 - x 6⟫ ≤ 0 →
      ⟪x 2 - x 3, x 3 - x 6⟫ = 0 ∧ 0 < ⟪x 2 - x 3, x 2 - x 6⟫ ∨ 0 < ⟪x 2 - x 3, x 3 - x 6⟫ := by
    intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · right; rw [show x 2 - x 3 = -(x 3 - x 2) by abel, inner_neg_left]; linarith
    · left
      have h23_orth : ⟪x 2 - x 3, x 3 - x 6⟫ = 0 := by
        rw [show x 2 - x 3 = -(x 3 - x 2) by abel, inner_neg_left, heq, neg_zero]
      refine ⟨h23_orth, ?_⟩
      have h23_ne : x 2 - x 3 ≠ 0 :=
        sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (2 : Fin 7) ≠ 3))
      have h23_pos : 0 < ⟪x 2 - x 3, x 2 - x 3⟫ := real_inner_self_pos.mpr h23_ne
      rw [show x 2 - x 6 = (x 2 - x 3) + (x 3 - x 6) by abel, inner_add_right, h23_orth, add_zero]
      exact h23_pos
  have hrun (i0 : ZMod cellA2.k) (L23 L32 : ℕ)
      (hL23_0 : (0 - i0).val < L23 ↔ (0 - i0).val < L32)
      (h_j0 : 0 < ⟪rForm (fun i => (x ∘ Sym.pi24) (cellA2.r i)) i0 L23 0, x 3 - x 6⟫ ∨
        (⟪rForm (fun i => (x ∘ Sym.pi24) (cellA2.r i)) i0 L23 0, x 3 - x 6⟫ = 0 ∧
         0 < ⟪rForm (fun i => (x ∘ Sym.pi24) (cellA2.r i)) i0 L23 0, x 2 - x 6⟫))
      (h23_lt : ¬(2 - i0).val < L23) (h32_lt : (2 - i0).val < L32)
      (h1_23 : (1 - i0).val < L23) (h3_23 : ¬(3 - i0).val < L23) (h4_23 : ¬(4 - i0).val < L23)
      (h1_32 : (1 - i0).val < L32) (h3_32 : ¬(3 - i0).val < L32) (h4_32 : ¬(4 - i0).val < L32) : False := by
    by_cases h23 : 0 < ⟪x 3 - x 2, x 3 - x 6⟫
    · refine hclose_with i0 L23 h_j0 (Or.inl ?_) h1_23 h3_23 h4_23
      dsimp only [rForm]; rw [ite_eq_right h23_lt]
      simp only [Function.comp_apply, show cellA2.r 2 = 3 by decide, show cellA2.r (2 + 1) = 6 by decide,
        Sym.pi24_3, Sym.pi24_6]
      exact h23
    · have h_j0' : 0 < ⟪rForm (fun i => (x ∘ Sym.pi24) (cellA2.r i)) i0 L32 0, x 3 - x 6⟫ ∨
          (⟪rForm (fun i => (x ∘ Sym.pi24) (cellA2.r i)) i0 L32 0, x 3 - x 6⟫ = 0 ∧
           0 < ⟪rForm (fun i => (x ∘ Sym.pi24) (cellA2.r i)) i0 L32 0, x 2 - x 6⟫) := by
        simpa only [rForm, hL23_0] using h_j0
      refine hclose_with i0 L32 h_j0' ?_ h1_32 h3_32 h4_32
      dsimp only [rForm]; rw [ite_eq_left h32_lt]
      simp only [Function.comp_apply, show cellA2.r 2 = 3 by decide, show cellA2.r (2 + 1) = 6 by decide,
        Sym.pi24_3, Sym.pi24_6]
      rcases h23_le (not_lt.mp h23) with ⟨h0, hp⟩ | hp
      · exact Or.inr ⟨h0, hp⟩
      · exact Or.inl hp
  rcases lt_trichotomy ⟪x 4 - x 0, x 3 - x 6⟫ 0 with h04_lt | h04_eq | h04_gt
  · refine hrun 1 1 2 (by decide) (Or.inl ?_) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only [rForm]; rw [ite_eq_right (by decide)]
    simp only [Function.comp_apply, show cellA2.r 0 = 0 by decide, show cellA2.r (0 + 1) = 5 by decide,
      Sym.pi24_0, Sym.pi24_5]
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left]; linarith
  · have hE1_ne : ⟪x 4 - x 0, x 2 - x 6⟫ ≠ 0 := hz04_ne.resolve_left (not_not.mpr h04_eq)
    rcases lt_or_gt_of_ne hE1_ne with hE1_lt | hE1_gt
    · refine hrun 1 1 2 (by decide) (Or.inr ⟨?_, ?_⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · dsimp only [rForm]; rw [ite_eq_right (by decide)]
        simp only [Function.comp_apply, show cellA2.r 0 = 0 by decide, show cellA2.r (0 + 1) = 5 by decide,
          Sym.pi24_0, Sym.pi24_5]
        rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left, h04_eq, neg_zero]
      · dsimp only [rForm]; rw [ite_eq_right (by decide)]
        simp only [Function.comp_apply, show cellA2.r 0 = 0 by decide, show cellA2.r (0 + 1) = 5 by decide,
          Sym.pi24_0, Sym.pi24_5]
        rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left]; linarith
    · refine hrun 0 2 3 (by decide) (Or.inr ⟨?_, ?_⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · dsimp only [rForm]; rw [ite_eq_left (by decide)]
        simp only [Function.comp_apply, show cellA2.r 0 = 0 by decide, show cellA2.r (0 + 1) = 5 by decide,
          Sym.pi24_0, Sym.pi24_5]
        exact h04_eq
      · dsimp only [rForm]; rw [ite_eq_left (by decide)]
        simp only [Function.comp_apply, show cellA2.r 0 = 0 by decide, show cellA2.r (0 + 1) = 5 by decide,
          Sym.pi24_0, Sym.pi24_5]
        exact hE1_gt
  · refine hrun 0 2 3 (by decide) (Or.inl ?_) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only [rForm]; rw [ite_eq_left (by decide)]
    simp only [Function.comp_apply, show cellA2.r 0 = 0 by decide, show cellA2.r (0 + 1) = 5 by decide,
      Sym.pi24_0, Sym.pi24_5]
    exact h04_gt

private lemma ht_twin_A2t7_wl0_E1_span (F : S0xFac 9 s0x_S24 x) (v : ℝ³)
    (hw : ⟪v, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ = 0)
    (he : ⟪v, x 2 - x 6⟫ = 0) :
    ⟪v, x 3 - x 6⟫ = 0 := by
  have T := type24OfFac F
  have hdec : x 3 - x 6 = oblX0 x 3 • ((x 0 - x 1) + omega3 x • (x 2 - x 1)) +
      (1 - oblX6 x 3) • (x 2 - x 6) := by
    have h3r := T.rep 3
    have hw3 : oblX2 x 3 = omega3 x * oblX0 x 3 + (1 - oblX6 x 3) := by linarith [T.eq3]
    rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, h3r, hw3]
    simp only [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel]
    module
  rw [hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right, hw, he, mul_zero, mul_zero,
    add_zero]

private lemma ht_twin_A2t7_N3_wl0_pos (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hu : OB1URes x F) (hE : C164EndShape x) :
    0 < ⟪F.N 3, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ := by
  have T := type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hb3 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc3 : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hb43 : oblX2 x 4 < oblX2 x 3 := b4_lt_b3_of_phi3u F hu.2.1
  have hc34 : oblX6 x 3 < oblX6 x 4 := hE.1
  have ha34 : oblX0 x 3 < oblX0 x 4 := hE.2.1
  have hw3_pos : 0 < omega3 x := hC.1
  have hw3_eq : oblX2 x 3 = omega3 x * oblX0 x 3 + (1 - oblX6 x 3) := by linarith [T.eq3]
  have hw4_eq : oblX0 x 4 + oblX6 x 4 - 1 = omega4 x * oblX2 x 4 := by
    have := T.eq4; linarith
  have ha4c4_pos : 0 < oblX0 x 4 + oblX6 x 4 - 1 := by
    rw [hw4_eq]; exact mul_pos hC.2.1 hb4
  set s0 := -F.f 8 (x 0)
  set s1 := -F.f 8 (x 1)
  set s2 := -F.f 8 (x 2)
  have hs1 : 0 < s1 := neg_pos.mpr (F.neg 8 1 (by decide))
  have hs2 : 0 < s2 := neg_pos.mpr (F.neg 8 2 (by decide))
  have f83 : oblX0 x 3 * s0 + oblX2 x 3 * s2 = (1 + omega3 x) * oblX0 x 3 * s1 := by
    have ev := fac_eval F 8 3
    rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at ev
    dsimp only [s0, s1, s2]; linear_combination ev - F.f 8 (x 1) * hw3_eq
  have f84 : oblX0 x 4 * s0 + oblX2 x 4 * s2 = (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) * s1 := by
    have ev := fac_eval F 8 4
    rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at ev
    dsimp only [s0, s1, s2]; linear_combination ev
  have hw3a4 : oblX2 x 4 + oblX6 x 4 - 1 < omega3 x * oblX0 x 4 := by
    have hid : (oblX0 x 4 * oblX2 x 3 - oblX0 x 3 * oblX2 x 4) * s2 =
        oblX0 x 3 * (omega3 x * oblX0 x 4 - (oblX2 x 4 + oblX6 x 4 - 1)) * s1 := by
      linear_combination oblX0 x 4 * f83 - oblX0 x 3 * f84
    have hdet : 0 < oblX0 x 4 * oblX2 x 3 - oblX0 x 3 * oblX2 x 4 := by
      nlinarith [mul_pos (sub_pos.mpr ha34) hb3, mul_pos ha3 (sub_pos.mpr hb43)]
    have hpos : 0 < oblX0 x 3 * (omega3 x * oblX0 x 4 - (oblX2 x 4 + oblX6 x 4 - 1)) * s1 := by
      rw [← hid]; exact mul_pos hdet hs2
    nlinarith [mul_pos ha3 hs1]
  set q0 := -F.f 3 (x 1)
  set q2 := -F.f 3 (x 2)
  set q6 := -F.f 3 (x 6)
  have hq6 : 0 < q6 := neg_pos.mpr (F.neg 3 6 (by decide))
  have hn0 : ⟪F.N 3, x 0 - x 1⟫ = q0 := by
    rw [← F.hN 3 (x 0) (x 1), F.zero 3 0 (by decide), zero_sub]
  have hn2 : ⟪F.N 3, x 2 - x 1⟫ = q0 - q2 := by
    rw [← F.hN 3 (x 2) (x 1)]; dsimp only [q0, q2]; ring
  have hwl : ⟪F.N 3, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ = (1 + omega3 x) * q0 - omega3 x * q2 := by
    rw [inner_add_right, real_inner_smul_right, hn0, hn2]; ring
  have e33 : (1 + omega3 x) * oblX0 x 3 * q0 = oblX2 x 3 * q2 + oblX6 x 3 * q6 := by
    have ev := fac_eval F 3 3
    rw [F.zero 3 3 (by decide), F.zero 3 0 (by decide)] at ev
    dsimp only [q0, q2, q6]; linear_combination -ev + F.f 3 (x 1) * hw3_eq
  have e34 : (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) * q0 = oblX2 x 4 * q2 + oblX6 x 4 * q6 := by
    have ev := fac_eval F 3 4
    rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at ev
    dsimp only [q0, q2, q6]; linear_combination -ev
  set A := (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) * oblX2 x 3 - (1 + omega3 x) * oblX0 x 3 * oblX2 x 4
  have hA_eq : A = (oblX0 x 4 + oblX6 x 4 - 1) * oblX2 x 3 - (oblX0 x 3 + oblX6 x 3 - 1) * oblX2 x 4 := by
    dsimp only [A]; rw [hw3_eq]; ring
  have hA_pos : 0 < A := by
    rw [hA_eq]
    nlinarith [mul_pos ha4c4_pos (sub_pos.mpr hb43),
      mul_pos (by linarith : 0 < (oblX0 x 4 + oblX6 x 4 - 1) - (oblX0 x 3 + oblX6 x 3 - 1)) hb4]
  have hAq2 : A * q2 = ((1 + omega3 x) * oblX0 x 3 * oblX6 x 4 -
      (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) * oblX6 x 3) * q6 := by
    dsimp only [A]
    linear_combination -(oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) * e33 +
      ((1 + omega3 x) * oblX0 x 3) * e34
  have hwl_eq : oblX0 x 3 * ⟪F.N 3, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ =
      (1 - oblX6 x 3) * q2 + oblX6 x 3 * q6 := by
    rw [hwl]; linear_combination e33 + q2 * hw3_eq
  have hid : A * (oblX0 x 3 * ⟪F.N 3, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫) =
      oblX0 x 3 * ((1 + omega3 x) * (oblX6 x 4 - oblX6 x 3) +
        oblX6 x 3 * (omega3 x * oblX0 x 4 - (oblX2 x 4 + oblX6 x 4 - 1))) * q6 := by
    rw [hwl_eq, mul_add, mul_left_comm A (1 - oblX6 x 3) q2, hAq2]
    dsimp only [A]; rw [hw3_eq]; ring
  have h1 := mul_pos (by linarith : 0 < 1 + omega3 x) (sub_pos.mpr hc34)
  have h2 := mul_pos hc3 (sub_pos.mpr hw3a4)
  have hrhs_pos : 0 < oblX0 x 3 * ((1 + omega3 x) * (oblX6 x 4 - oblX6 x 3) +
      oblX6 x 3 * (omega3 x * oblX0 x 4 - (oblX2 x 4 + oblX6 x 4 - 1))) * q6 :=
    mul_pos (mul_pos ha3 (add_pos h1 h2)) hq6
  rw [← hid] at hrhs_pos
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hrhs_pos hA_pos.le) ha3.le

private lemma ht_twin_A2t7_z4_lt_z3_wl0 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hO : H24K.SAT.OB1 x) (hu : OB1URes x F) (hE : C164EndShape x)
    (h06_E0 : ⟪x 0, x 3 - x 2⟫ = ⟪x 6, x 3 - x 2⟫)
    (h06_E1 : ⟪x 0, x 6 - x 2⟫ = ⟪x 6, x 6 - x 2⟫) :
    ⟪x 4 - x 1, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ <
      ⟪x 3 - x 1, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ := by
  have T := type24OfFac F
  set wl0 := (x 0 - x 1) + omega3 x • (x 2 - x 1)
  have hz01 := (ht_twin_A2t7_z0_le_z1_wl0 hC hO h06_E0 h06_E1 F).1
  have hz12 := ht_twin_A2t7_z1_lt_z2_wl0 hC hO h06_E0 h06_E1 F
  have h06_wl0 : ⟪x 6 - x 1, wl0⟫ = ⟪x 0 - x 1, wl0⟫ := by
    have h06_36 : ⟪x 0 - x 6, x 3 - x 6⟫ = 0 := by
      rw [show x 3 - x 6 = (x 3 - x 2) - (x 6 - x 2) by abel, inner_sub_right,
        inner_sub_left, inner_sub_left, h06_E0, h06_E1, sub_self, sub_self, sub_self]
    have h06_26 : ⟪x 0 - x 6, x 2 - x 6⟫ = 0 := by
      rw [show x 2 - x 6 = -(x 6 - x 2) by abel, inner_neg_right, inner_sub_left, h06_E1, sub_self, neg_zero]
    have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
    have hdec : x 3 - x 6 = oblX0 x 3 • wl0 + (1 - oblX6 x 3) • (x 2 - x 6) := by
      have h3r := T.rep 3
      have hw3 : oblX2 x 3 = omega3 x * oblX0 x 3 + (1 - oblX6 x 3) := by linarith [T.eq3]
      rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, h3r, hw3]
      simp only [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel]
      dsimp only [wl0]; module
    rw [hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right, h06_26, mul_zero,
      add_zero] at h06_36
    have h06w : ⟪x 0 - x 6, wl0⟫ = 0 := (mul_eq_zero.mp h06_36).resolve_left ha3.ne'
    rw [show x 6 - x 1 = (x 0 - x 1) - (x 0 - x 6) by abel, inner_sub_left, h06w, sub_zero]
  have h43 : x 4 - x 3 = (oblX0 x 4 - oblX0 x 3) • (x 0 - x 1) +
      (oblX2 x 4 - oblX2 x 3) • (x 2 - x 1) + (oblX6 x 4 - oblX6 x 3) • (x 6 - x 1) := by
    have h3r := T.rep 3
    have h4r := T.rep 4
    rw [show x 4 - x 3 = (x 4 - x 1) - (x 3 - x 1) by abel, h4r, h3r]; module
  have h43_w : ⟪x 4 - x 3, wl0⟫ < 0 := by
    rw [h43, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, h06_wl0]
    have hb43 := b4_lt_b3_of_phi3u F hu.2.1
    nlinarith [hE.1, hE.2.1]
  rw [show x 4 - x 3 = (x 4 - x 1) - (x 3 - x 1) by abel, inner_sub_left] at h43_w
  linarith

theorem ht_twin_not_wallE_A2_t7_of_one_le_c3 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hO : H24K.SAT.OB1 x) (hu : OB1URes x F) (hE : C164EndShape x)
    (hc3 : 1 ≤ oblX6 x 3)
    (h06_E0 : ⟪x 0, x 3 - x 2⟫ = ⟪x 6, x 3 - x 2⟫)
    (h06_E1 : ⟪x 0, x 6 - x 2⟫ = ⟪x 6, x 6 - x 2⟫) :
    OB1CloseWallsX (x ∘ Sym.pi24) (Sym.sym24 F) := by
  have hN3_wl0 := ht_twin_A2t7_N3_wl0_pos F hC hu hE
  have hz43_wl0 := ht_twin_A2t7_z4_lt_z3_wl0 F hC hO hu hE h06_E0 h06_E1
  refine ht_twin_closeX_of_not_A2t7 ?_
  intro hW
  have T := type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hc3_pos : 0 < oblX6 x 3 := by linarith
  set l0 := (oblX6 x 3 - 1) / oblX6 x 3
  have hl0 : 0 ≤ l0 := div_nonneg (by linarith) hc3_pos.le
  have hl1 : l0 < 1 := by
    rw [div_lt_one hc3_pos]; linarith
  set wl0 := (x 0 - x 1) + omega3 x • (x 2 - x 1)
  have hw_eq : (1 - l0) • ((x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 2) +
      l0 • ((x ∘ Sym.pi24) 6 - (x ∘ Sym.pi24) 2) = (oblX0 x 3 / oblX6 x 3) • wl0 := by
    simp only [Function.comp_apply, Sym.pi24_3, Sym.pi24_2, Sym.pi24_6]
    have h3r := T.rep 3
    have hw3 : oblX2 x 3 = omega3 x * oblX0 x 3 + (1 - oblX6 x 3) := by linarith [T.eq3]
    have h1l0 : 1 - l0 = 1 / oblX6 x 3 := by dsimp [l0]; field_simp; ring
    rw [h1l0, show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel,
      show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, h3r, hw3]
    dsimp only [l0, wl0]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hscale : 0 < oblX0 x 3 / oblX6 x 3 := div_pos ha3 hc3_pos
  have hz01 := ht_twin_A2t7_z0_le_z1_wl0 hC hO h06_E0 h06_E1 F
  have hz12 := ht_twin_A2t7_z1_lt_z2_wl0 hC hO h06_E0 h06_E1 F
  have h1_E1 := ht_twin_A2t7_fac1_E1 F
  have h4_wl0 := ht_twin_A2t7_fac4_wl0 F hC
  have h1_0 : ⟪(Sym.sym24 F).N 1, (oblX0 x 3 / oblX6 x 3) • wl0⟫ = 0 := by
    simp only [Sym.sym24_N, Sym.sig24]
    change ⟪F.N 0, (oblX0 x 3 / oblX6 x 3) • wl0⟫ = 0
    have hN0_e0 : ⟪F.N 0, x 0 - x 1⟫ = 0 := by
      rw [← F.hN 0 (x 0) (x 1), F.zero 0 0 (by decide), F.zero 0 1 (by decide), sub_self]
    have hN0_e2 : ⟪F.N 0, x 2 - x 1⟫ = 0 := by
      rw [← F.hN 0 (x 2) (x 1), F.zero 0 2 (by decide), F.zero 0 1 (by decide), sub_self]
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, hN0_e0, hN0_e2,
      mul_zero, add_zero, mul_zero]
  have hclose_with (i0 : ZMod cellA2.k) (L : ℕ)
      (h_j0 : 0 < ⟪rForm (fun i => (x ∘ Sym.pi24) (cellA2.r i)) i0 L 0, wl0⟫ ∨
        (⟪rForm (fun i => (x ∘ Sym.pi24) (cellA2.r i)) i0 L 0, wl0⟫ = 0 ∧
         0 < ⟪rForm (fun i => (x ∘ Sym.pi24) (cellA2.r i)) i0 L 0, x 2 - x 6⟫))
      (h_j2 : 0 < ⟪rForm (fun i => (x ∘ Sym.pi24) (cellA2.r i)) i0 L 2, wl0⟫ ∨
        (⟪rForm (fun i => (x ∘ Sym.pi24) (cellA2.r i)) i0 L 2, wl0⟫ = 0 ∧
         0 < ⟪rForm (fun i => (x ∘ Sym.pi24) (cellA2.r i)) i0 L 2, x 2 - x 6⟫))
      (h_j1 : (1 - i0).val < L) (h_j3 : ¬(3 - i0).val < L) (h_j4 : ¬(4 - i0).val < L) : False := by
    refine hW.1 i0 L (ht_segLet_of_interior_rise _ _ _ hl0 hl1 (fun j => ?_))
    dsimp only [wall_cellA2_t7_32_62, cellWallOf] at j ⊢
    rw [hw_eq]
    rcases j with i | j
    · fin_cases i
      · right; exact ⟨h1_0, h1_E1⟩
      · left; simp only [Sym.sym24_N, Sym.sig24]
        rw [real_inner_smul_right]; exact mul_pos hscale hN3_wl0
      · left; rw [real_inner_smul_right]; exact mul_pos hscale h4_wl0
    · have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by revert j; decide
      rcases hj_cases with rfl | rfl | rfl | rfl | rfl
      · rw [Sum.elim_inr]
        rcases h_j0 with hp | ⟨h0, he⟩
        · left; rw [real_inner_smul_right]; exact mul_pos hscale hp
        · right; refine ⟨by rw [real_inner_smul_right, h0, mul_zero], ?_⟩
          simpa only [Function.comp_apply, Sym.pi24_6, Sym.pi24_2] using he
      · left
        rw [Sum.elim_inr]; dsimp only [rForm]; rw [ite_eq_left h_j1]
        simp only [Function.comp_apply, show cellA2.r 1 = 5 by decide, show cellA2.r (1 + 1) = 3 by decide,
          Sym.pi24_5, Sym.pi24_3]
        rw [show x 3 - x 4 = (x 3 - x 1) - (x 4 - x 1) by abel, real_inner_smul_right, inner_sub_left]
        exact mul_pos hscale (sub_pos.mpr hz43_wl0)
      · rw [Sum.elim_inr]
        rcases h_j2 with hp | ⟨h0, he⟩
        · left; rw [real_inner_smul_right]; exact mul_pos hscale hp
        · right; refine ⟨by rw [real_inner_smul_right, h0, mul_zero], ?_⟩
          simpa only [Function.comp_apply, Sym.pi24_6, Sym.pi24_2] using he
      · left
        rw [Sum.elim_inr]; dsimp only [rForm]; rw [ite_eq_right h_j3]
        simp only [Function.comp_apply, show cellA2.r 3 = 6 by decide, show cellA2.r (3 + 1) = 1 by decide,
          Sym.pi24_6, Sym.pi24_1]
        rw [real_inner_smul_right]; exact mul_pos hscale hz12
      · rw [Sum.elim_inr]; dsimp only [rForm]; rw [ite_eq_right h_j4]
        simp only [Function.comp_apply, show cellA2.r 4 = 1 by decide, show cellA2.r (4 + 1) = 0 by decide,
          Sym.pi24_1, Sym.pi24_0]
        rcases lt_or_eq_of_le hz01.1 with hlt0 | heq0
        · left
          rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left, real_inner_smul_right, ← mul_neg]
          exact mul_pos hscale (neg_pos.mpr hlt0)
        · right
          refine ⟨?_, ?_⟩
          · rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left, real_inner_smul_right, heq0,
              mul_zero, neg_zero]
          · simp only [Sym.pi24_6, Sym.pi24_2]
            rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]
            linarith [hz01.2]
  have hz23_ok : 0 < ⟪x 3 - x 2, wl0⟫ ∨ (⟪x 3 - x 2, wl0⟫ = 0 ∧ 0 < ⟪x 3 - x 2, x 2 - x 6⟫) ∨
      0 < ⟪x 2 - x 3, wl0⟫ ∨ (⟪x 2 - x 3, wl0⟫ = 0 ∧ 0 < ⟪x 2 - x 3, x 2 - x 6⟫) := by
    rcases lt_trichotomy ⟪x 3 - x 2, wl0⟫ 0 with hlt | heq | hgt
    · right; right; left; rw [show x 2 - x 3 = -(x 3 - x 2) by abel, inner_neg_left]; linarith
    · have hne : ⟪x 3 - x 2, x 2 - x 6⟫ ≠ 0 := by
        intro he
        have h36 := ht_twin_A2t7_wl0_E1_span F (x 3 - x 2) heq he
        have h23_ne : x 3 - x 2 ≠ 0 :=
          sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (3 : Fin 7) ≠ 2))
        have h23_pos : 0 < ⟪x 3 - x 2, x 3 - x 2⟫ := real_inner_self_pos.mpr h23_ne
        have hsplit : ⟪x 3 - x 2, x 3 - x 2⟫ = ⟪x 3 - x 2, x 3 - x 6⟫ - ⟪x 3 - x 2, x 2 - x 6⟫ := by
          rw [← inner_sub_right]; congr 1; abel
        rw [hsplit, h36, he, sub_zero] at h23_pos
        exact lt_irrefl 0 h23_pos
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · right; right; right
        refine ⟨by rw [show x 2 - x 3 = -(x 3 - x 2) by abel, inner_neg_left, heq, neg_zero], ?_⟩
        rw [show x 2 - x 3 = -(x 3 - x 2) by abel, inner_neg_left]; linarith
      · right; left; exact ⟨heq, hgt⟩
    · left; exact hgt
  have hrun (i0 : ZMod cellA2.k) (L23 L32 : ℕ)
      (hL23_0 : (0 - i0).val < L23 ↔ (0 - i0).val < L32)
      (h_j0 : 0 < ⟪rForm (fun i => (x ∘ Sym.pi24) (cellA2.r i)) i0 L23 0, wl0⟫ ∨
        (⟪rForm (fun i => (x ∘ Sym.pi24) (cellA2.r i)) i0 L23 0, wl0⟫ = 0 ∧
         0 < ⟪rForm (fun i => (x ∘ Sym.pi24) (cellA2.r i)) i0 L23 0, x 2 - x 6⟫))
      (h23_lt : ¬(2 - i0).val < L23) (h32_lt : (2 - i0).val < L32)
      (h1_23 : (1 - i0).val < L23) (h3_23 : ¬(3 - i0).val < L23) (h4_23 : ¬(4 - i0).val < L23)
      (h1_32 : (1 - i0).val < L32) (h3_32 : ¬(3 - i0).val < L32) (h4_32 : ¬(4 - i0).val < L32) : False := by
    have h_j0' : 0 < ⟪rForm (fun i => (x ∘ Sym.pi24) (cellA2.r i)) i0 L32 0, wl0⟫ ∨
        (⟪rForm (fun i => (x ∘ Sym.pi24) (cellA2.r i)) i0 L32 0, wl0⟫ = 0 ∧
         0 < ⟪rForm (fun i => (x ∘ Sym.pi24) (cellA2.r i)) i0 L32 0, x 2 - x 6⟫) := by
      simpa only [rForm, hL23_0] using h_j0
    rcases hz23_ok with h23_gt | h23_ge | h32_gt | h32_ge
    · refine hclose_with i0 L23 h_j0 ?_ h1_23 h3_23 h4_23
      dsimp only [rForm]; rw [ite_eq_right h23_lt]
      simp only [Function.comp_apply, show cellA2.r 2 = 3 by decide, show cellA2.r (2 + 1) = 6 by decide,
        Sym.pi24_3, Sym.pi24_6]; exact Or.inl h23_gt
    · refine hclose_with i0 L23 h_j0 ?_ h1_23 h3_23 h4_23
      dsimp only [rForm]; rw [ite_eq_right h23_lt]
      simp only [Function.comp_apply, show cellA2.r 2 = 3 by decide, show cellA2.r (2 + 1) = 6 by decide,
        Sym.pi24_3, Sym.pi24_6]; exact Or.inr h23_ge
    · refine hclose_with i0 L32 h_j0' ?_ h1_32 h3_32 h4_32
      dsimp only [rForm]; rw [ite_eq_left h32_lt]
      simp only [Function.comp_apply, show cellA2.r 2 = 3 by decide, show cellA2.r (2 + 1) = 6 by decide,
        Sym.pi24_3, Sym.pi24_6]; exact Or.inl h32_gt
    · refine hclose_with i0 L32 h_j0' ?_ h1_32 h3_32 h4_32
      dsimp only [rForm]; rw [ite_eq_left h32_lt]
      simp only [Function.comp_apply, show cellA2.r 2 = 3 by decide, show cellA2.r (2 + 1) = 6 by decide,
        Sym.pi24_3, Sym.pi24_6]; exact Or.inr h32_ge
  rcases lt_trichotomy ⟪x 4 - x 0, wl0⟫ 0 with h04_lt | h04_eq | h04_gt
  · refine hrun 1 1 2 (by decide) (Or.inl ?_) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only [rForm]; rw [ite_eq_right (by decide)]
    simp only [Function.comp_apply, show cellA2.r 0 = 0 by decide, show cellA2.r (0 + 1) = 5 by decide,
      Sym.pi24_0, Sym.pi24_5]
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left]; linarith
  · have hE1_ne : ⟪x 4 - x 0, x 2 - x 6⟫ ≠ 0 := by
      intro he
      have h36 := ht_twin_A2t7_wl0_E1_span F (x 4 - x 0) h04_eq he
      rcases ht_twin_A2t7_z04_ne F h06_E0 h06_E1 with h | h
      · exact h h36
      · exact h he
    rcases lt_or_gt_of_ne hE1_ne with hE1_lt | hE1_gt
    · refine hrun 1 1 2 (by decide) (Or.inr ⟨?_, ?_⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · dsimp only [rForm]; rw [ite_eq_right (by decide)]
        simp only [Function.comp_apply, show cellA2.r 0 = 0 by decide, show cellA2.r (0 + 1) = 5 by decide,
          Sym.pi24_0, Sym.pi24_5]
        rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left, h04_eq, neg_zero]
      · dsimp only [rForm]; rw [ite_eq_right (by decide)]
        simp only [Function.comp_apply, show cellA2.r 0 = 0 by decide, show cellA2.r (0 + 1) = 5 by decide,
          Sym.pi24_0, Sym.pi24_5]
        rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left]; linarith
    · refine hrun 0 2 3 (by decide) (Or.inr ⟨?_, ?_⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · dsimp only [rForm]; rw [ite_eq_left (by decide)]
        simp only [Function.comp_apply, show cellA2.r 0 = 0 by decide, show cellA2.r (0 + 1) = 5 by decide,
          Sym.pi24_0, Sym.pi24_5]; exact h04_eq
      · dsimp only [rForm]; rw [ite_eq_left (by decide)]
        simp only [Function.comp_apply, show cellA2.r 0 = 0 by decide, show cellA2.r (0 + 1) = 5 by decide,
          Sym.pi24_0, Sym.pi24_5]; exact hE1_gt
  · refine hrun 0 2 3 (by decide) (Or.inl ?_) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only [rForm]; rw [ite_eq_left (by decide)]
    simp only [Function.comp_apply, show cellA2.r 0 = 0 by decide, show cellA2.r (0 + 1) = 5 by decide,
      Sym.pi24_0, Sym.pi24_5]; exact h04_gt

/-- **Full `(0, 6)` persistent tie twin closer** (unifies `c3 < 1` and `1 ≤ c3` without extra hypotheses). -/
theorem ht_twin_closeX_of_persist_06 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hO : H24K.SAT.OB1 x) (hu : OB1URes x F) (hE : C164EndShape x) (hcr : C164Crown06 x)
    (h06_E0 : ⟪x 0, x 3 - x 2⟫ = ⟪x 6, x 3 - x 2⟫)
    (h06_E1 : ⟪x 0, x 6 - x 2⟫ = ⟪x 6, x 6 - x 2⟫) :
    OB1CloseWallsX (x ∘ Sym.pi24) (Sym.sym24 F) := by
  rcases lt_or_ge (oblX6 x 3) 1 with hc3 | hc3
  · exact ht_twin_not_wallE_A2_t7_of_c3_lt_one F hC hO hcr hc3 h06_E0 h06_E1
  · exact ht_twin_not_wallE_A2_t7_of_one_le_c3 F hC hO hu hE hc3 h06_E0 h06_E1

end Minimality.T24.Cell
