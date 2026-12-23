module

public import MathlibSubset
public import Minimality.Type24OffOB1K0Asm
public import Minimality.Type24OffOB1K0S4

/-!
# Type 24 `ResK0K` assembly leaf M2: the regime dichotomy (2026-12-02)

`k0_regime`: on `kJ = 0`, the S4 or S2 locus, `B3`, `B4` and `Delta_K ≤ 0`, the point is on chord 64 or 52, in Regime I
(`K0RegI F`) or in Regime III (`K0RegI (Sym.sym24 F)`).  With `t6 = ⟨x6 - x4, e45⟩`, `t2 = ⟨x2 - x4, e45⟩`, `L = ‖e45‖²`, `k0_K4` gives
`c6 t6 + a4 L = c2 t2` and `c6 t6 - c2 (t2 - L) = Delta_K L`.  S4: the locus gives `0 ≤ t6 ≤ L` or `0 ≤ t2 ≤ L` (by `c6 > c2` or not);
S2: per chord (62, 65, 42) `t6`, `t2` are fixed.  `Delta_K ≤ 0` is used on S4 only; `f3 x2 ≠ f3 x6` (S3 excluded) is not needed.
Proof by a Sonnet agent from the statement alone (calibration trial).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-! ### Helpers -/

def K0RegP (x : Fin 7 → ℝ³) (w : ℝ³) : Prop := ⟪w, x 4 - x 0⟫ = 0 ∧ ⟪w, x 5 - x 0⟫ = 0

private theorem k0reg_P_neg {x : Fin 7 → ℝ³} {w : ℝ³} (h : K0RegP x w) : K0RegP x (-w) := by
  unfold K0RegP at *; rw [inner_neg_left, inner_neg_left, h.1, h.2]; simp

private theorem k0reg_P_e {x : Fin 7 → ℝ³} {w : ℝ³} (h : K0RegP x w) : ⟪w, x 5 - x 4⟫ = 0 := by
  have : x 5 - x 4 = (x 5 - x 0) - (x 4 - x 0) := by abel
  rw [this, inner_sub_right, h.1, h.2]; simp

private theorem k0reg_in25 (x : Fin 7 → ℝ³) (v : Fin 7) :
    ⟪x v - x 5, x 4 - x 5⟫ = ‖x 5 - x 4‖ ^ 2 - ⟪x v - x 4, x 5 - x 4⟫ := by
  have e1 : x v - x 5 = (x v - x 4) - (x 5 - x 4) := by abel
  have e2 : x 4 - x 5 = -(x 5 - x 4) := by abel
  rw [e1, e2, inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq]; ring

private theorem k0reg_dec_inner {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (w : ℝ³) (P Q R : ℝ)
    (h : P • w = Q • (x 5 - x 4) + R • F.N 3) (v : ℝ³) :
    P * ⟪w, v⟫ = Q * ⟪x 5 - x 4, v⟫ + R * ⟪F.N 3, v⟫ := by
  have := congrArg (fun y => ⟪y, v⟫) h
  simp only [inner_add_left, real_inner_smul_left] at this
  linarith

private theorem k0reg_Nv (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 4 - x 0⟫ = 0 ∧ ⟪F.N 3, x 5 - x 0⟫ = 0 := by
  constructor
  · linarith [F.hN 3 (x 4) (x 0), F.zero 3 4 (by decide), F.zero 3 0 (by decide)]
  · linarith [F.hN 3 (x 5) (x 0), F.zero 3 5 (by decide), F.zero 3 0 (by decide)]

private theorem k0reg_pos (F : S0xFac 9 s0x_S24 x) :
    0 < ‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫ := by
  have hn0 : F.N 3 ≠ 0 := by
    intro h
    have h1 := F.hN 3 (x 6) (x 0)
    rw [h, inner_zero_left] at h1
    have := F.neg 3 6 (by decide)
    have := F.zero 3 0 (by decide)
    linarith
  exact mul_pos (pow_pos (norm_pos_iff.2 (k0p3_ne F 5 4 (by decide))) 2)
    (real_inner_self_pos.2 hn0)

private theorem k0reg_ch64 (F : S0xFac 9 s0x_S24 x) (hdec : K0DecK F)
    (h : ⟪x 6 - x 4, x 5 - x 4⟫ = 0) : K0Ch64 x := by
  have hp := k0reg_pos F
  obtain ⟨n4, n5⟩ := k0reg_Nv F
  have key := fun v => k0reg_dec_inner F (x 6 - x 4) _ _ _ hdec v
  have k4 := key (x 4 - x 0); have k5 := key (x 5 - x 0)
  rw [n4, h] at k4; rw [n5, h] at k5
  constructor
  · have : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) * ⟪x 6 - x 4, x 4 - x 0⟫ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hp.ne'
  · have : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) * ⟪x 6 - x 4, x 5 - x 0⟫ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hp.ne'

private theorem k0reg_ch52 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hdec : K0DecK F) (h : ⟪x 2 - x 4, x 5 - x 4⟫ = ‖x 5 - x 4‖ ^ 2) : K0Ch52 x := by
  have hp := k0reg_pos F
  obtain ⟨n4, n5⟩ := k0reg_Nv F
  have h2 := k0_dec2 F hkJ hdec
  have key := fun v => k0reg_dec_inner F (x 2 - x 4) _ _ _ h2 v
  have k4 := key (x 4 - x 0); have k5 := key (x 5 - x 0)
  rw [n4, h] at k4; rw [n5, h] at k5
  have e1 : x 2 - x 5 = (x 2 - x 4) - (x 5 - x 4) := by abel
  have i4 : ⟪x 5 - x 4, x 4 - x 0⟫ * 1 = ⟪x 5 - x 4, x 4 - x 0⟫ := mul_one _
  constructor
  · rw [e1, inner_sub_left]
    have : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) * (⟪x 2 - x 4, x 5 - x 0⟫ - ⟪x 5 - x 4, x 5 - x 0⟫) = 0 := by
      linear_combination k5
    exact (mul_eq_zero.1 this).resolve_left hp.ne'
  · rw [e1, inner_sub_left]
    have : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) * (⟪x 2 - x 4, x 4 - x 0⟫ - ⟪x 5 - x 4, x 4 - x 0⟫) = 0 := by
      linear_combination k4
    exact (mul_eq_zero.1 this).resolve_left hp.ne'

private theorem k0reg_symI (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hdec : K0DecK F) (h2 : ⟪x 6 - x 4, x 5 - x 4⟫ < 0)
    (h1 : ⟪x 2 - x 4, x 5 - x 4⟫ < ‖x 5 - x 4‖ ^ 2) : K0RegI (Sym.sym24 F) := by
  have hd2 := k0_dec2 F hkJ hdec
  unfold K0RegI K0DecK
  simp only [sym24_N, sym24_f, sig24_3, Function.comp_apply, pi24_2, pi24_4, pi24_5, pi24_6]
  have hn : ‖x 4 - x 5‖ = ‖x 5 - x 4‖ := norm_sub_rev _ _
  have i1 := k0reg_in25 x 2
  have i6 := k0reg_in25 x 6
  rw [hn, i1, i6]
  refine ⟨?_, by linarith, by linarith⟩
  have e2 : x 2 - x 5 = (x 2 - x 4) - (x 5 - x 4) := by abel
  have e3 : x 4 - x 5 = -(x 5 - x 4) := by abel
  rw [e2, e3, smul_sub, hd2]
  module

/-! ### Real-number cores -/

private theorem k0reg_num62 {a4 a5 c2 c6 L t6 t2 : ℝ} (ha4 : 0 < a4) (ha5 : 0 < a5) (hL : 0 < L)
    (hK : c6 * t6 + a4 * L = c2 * t2) (hR : c6 - c2 = a5 - a4) (h : t6 = t2) :
    (0 < t6 ∧ L < t2) ∨ (t6 < 0 ∧ t2 < L) := by
  subst h
  have e : (a4 - a5) * t6 = a4 * L := by linear_combination (-1) * hK + t6 * hR
  rcases lt_trichotomy a4 a5 with h | h | h
  · right
    have : t6 < 0 := by nlinarith [mul_pos ha4 hL]
    exact ⟨this, by linarith⟩
  · subst h; nlinarith [mul_pos ha4 hL]
  · left
    have h0 : 0 < t6 := by nlinarith [mul_pos ha4 hL]
    refine ⟨h0, ?_⟩
    nlinarith [mul_pos ha5 hL]

private theorem k0reg_num65 {a4 a5 c2 c6 L t6 t2 : ℝ} (ha5 : 0 < a5) (hL : 0 < L) (hc2 : 0 < c2)
    (hK : c6 * t6 + a4 * L = c2 * t2) (hR : c6 - c2 = a5 - a4) (h : t6 = L) :
    (0 < t6 ∧ L < t2) := by
  subst h
  refine ⟨hL, ?_⟩
  have : c2 * (t6 - t6) < c2 * (t2 - t6) := by nlinarith [mul_pos ha5 hL]
  nlinarith [mul_pos ha5 hL]

private theorem k0reg_num42 {a4 c2 c6 L t6 t2 : ℝ} (ha4 : 0 < a4) (hL : 0 < L) (hc6 : 0 < c6)
    (hK : c6 * t6 + a4 * L = c2 * t2) (h : t2 = 0) : (t6 < 0 ∧ t2 < L) := by
  subst h
  refine ⟨?_, hL⟩
  by_contra hh; push Not at hh
  nlinarith [mul_nonneg hc6.le hh, mul_pos ha4 hL]

private theorem k0reg_numS4a {c2 c6 DK L t6 t2 : ℝ} (hc2 : 0 < c2) (hc6 : 0 < c6) (hL : 0 < L)
    (hDK : DK ≤ 0) (h0 : 0 ≤ t6) (K4b : c6 * t6 - c2 * (t2 - L) = DK * L) :
    t6 = 0 ∨ (0 < t6 ∧ L < t2) := by
  rcases h0.eq_or_lt with h | h
  · exact Or.inl h.symm
  · right
    refine ⟨h, ?_⟩
    have : 0 < c2 * (t2 - L) := by nlinarith [mul_pos hc6 h, mul_nonneg (neg_nonneg.2 hDK) hL.le]
    have := (mul_pos_iff_of_pos_left hc2).1 this
    linarith

private theorem k0reg_numS4b {a4 c2 c6 DK L t6 t2 : ℝ} (hc2 : 0 < c2) (hc6 : 0 < c6) (hL : 0 < L)
    (hDK : DK ≤ 0) (hd : DK = c2 - a4) (K4a : c6 * t6 + a4 * L = c2 * t2) (h2 : t2 ≤ L) :
    t6 = 0 ∨ t2 = L ∨ (t6 < 0 ∧ t2 < L) := by
  have hle : t6 ≤ 0 := by
    by_contra hh; push Not at hh
    nlinarith [mul_pos hc6 hh, mul_nonneg (neg_nonneg.2 hDK) hL.le, mul_nonneg hc2.le (sub_nonneg.2 h2)]
  rcases hle.eq_or_lt with h | h
  · exact Or.inl h
  · rcases h2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨h, h'⟩)

/-! ### Assembly -/

def K0Nm (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 6 - x 4, x 5 - x 4⟫ = 0 ∨ ⟪x 2 - x 4, x 5 - x 4⟫ = ‖x 5 - x 4‖ ^ 2 ∨
  (0 < ⟪x 6 - x 4, x 5 - x 4⟫ ∧ ‖x 5 - x 4‖ ^ 2 < ⟪x 2 - x 4, x 5 - x 4⟫) ∨
  (⟪x 6 - x 4, x 5 - x 4⟫ < 0 ∧ ⟪x 2 - x 4, x 5 - x 4⟫ < ‖x 5 - x 4‖ ^ 2)

private theorem k0reg_finish (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hdec : K0DecK F) (hn : K0Nm x) :
    K0Ch64 x ∨ K0Ch52 x ∨ K0RegI F ∨ K0RegI (Sym.sym24 F) := by
  rcases hn with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (k0reg_ch64 F hdec h)
  · exact Or.inr (Or.inl (k0reg_ch52 F hkJ hdec h))
  · exact Or.inr (Or.inr (Or.inl ⟨hdec, h1, h2⟩))
  · exact Or.inr (Or.inr (Or.inr (k0reg_symI F hkJ hdec h1 h2)))

/-- Common numeric facts. -/
private theorem k0reg_facts (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) :
    0 < oblX0 x 4 ∧ 0 < oblX0 x 5 ∧ 0 < ‖x 5 - x 4‖ ^ 2 ∧ k0c6 x - k0c2 x = oblX0 x 5 - oblX0 x 4 ∧
    k0DK x = k0c2 x - oblX0 x 4 ∧
    k0c6 x * ⟪x 6 - x 4, x 5 - x 4⟫ + oblX0 x 4 * ‖x 5 - x 4‖ ^ 2 = k0c2 x * ⟪x 2 - x 4, x 5 - x 4⟫ ∧
    k0c6 x * ⟪x 6 - x 4, x 5 - x 4⟫ - k0c2 x * (⟪x 2 - x 4, x 5 - x 4⟫ - ‖x 5 - x 4‖ ^ 2) =
      k0DK x * ‖x 5 - x 4‖ ^ 2 := by
  have T := M4.type24OfFac F
  have hk := k0_Kaff_zero F hkJ
  have r2 := k0_R2 x
  obtain ⟨ka, kb⟩ := k0_K4 F hkJ
  rw [real_inner_self_eq_norm_sq] at ka kb
  refine ⟨T.X0_pos (v := 4) (by decide), T.X0_pos (v := 5) (by decide),
    pow_pos (norm_pos_iff.2 (k0p3_ne F 5 4 (by decide))) 2, by linarith, ?_, ka, kb⟩
  unfold k0DK k0c2; ring

private theorem k0reg_S2 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (b3 : 0 < k0c2 x) (b4 : 0 < k0c6 x) (hL : Q45S2LocusJ0_e5 x) :
    K0Ch64 x ∨ K0Ch52 x ∨ (K0DecK F ∧ K0Nm x) := by
  obtain ⟨ha4, ha5, hLp, hR, hD, K4a, K4b⟩ := k0reg_facts F hkJ
  have hL' : ∃ i j : ZMod 4, i ≠ j ∧ K0RegP x (quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j) := by
    unfold Q45S2LocusJ0_e5 at hL
    push Not at hL
    obtain ⟨i, j, hij, h1, h2⟩ := hL
    exact ⟨i, j, hij, h2, h1⟩
  obtain ⟨i, j, hij, hP⟩ := hL'
  have c64 : K0RegP x (x 6 - x 4) → K0Ch64 x ∨ K0Ch52 x ∨ (K0DecK F ∧ K0Nm x) := fun h => Or.inl h
  have c52 : K0RegP x (x 2 - x 5) → K0Ch64 x ∨ K0Ch52 x ∨ (K0DecK F ∧ K0Nm x) :=
    fun h => Or.inr (Or.inl ⟨h.2, h.1⟩)
  have c45 : K0RegP x (x 5 - x 4) → K0Ch64 x ∨ K0Ch52 x ∨ (K0DecK F ∧ K0Nm x) := by
    intro h
    exfalso
    have e := k0reg_P_e h
    rw [real_inner_self_eq_norm_sq] at e
    have : 0 < ‖x 5 - x 4‖ ^ 2 := hLp
    linarith
  have c62 : K0RegP x (x 6 - x 2) → K0Ch64 x ∨ K0Ch52 x ∨ (K0DecK F ∧ K0Nm x) := by
    intro h
    have hdec := k0p3_dec F (x 6 - x 2) (k0p3_ne F 6 2 (by decide)) h.1 h.2 (k0p3_det_62 hkJ)
    refine Or.inr (Or.inr ⟨hdec, ?_⟩)
    have e := k0reg_P_e h
    have e' : ⟪x 6 - x 4, x 5 - x 4⟫ = ⟪x 2 - x 4, x 5 - x 4⟫ := by
      have : x 6 - x 4 = (x 6 - x 2) + (x 2 - x 4) := by abel
      rw [this, inner_add_left, e]; ring
    rcases k0reg_num62 ha4 ha5 hLp K4a hR e' with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have c65 : K0RegP x (x 6 - x 5) → K0Ch64 x ∨ K0Ch52 x ∨ (K0DecK F ∧ K0Nm x) := by
    intro h
    have hdec := k0p3_dec F (x 6 - x 5) (k0p3_ne F 6 5 (by decide)) h.1 h.2 k0p3_det_65
    refine Or.inr (Or.inr ⟨hdec, ?_⟩)
    have e := k0reg_P_e h
    have e' : ⟪x 6 - x 4, x 5 - x 4⟫ = ‖x 5 - x 4‖ ^ 2 := by
      have : x 6 - x 4 = (x 6 - x 5) + (x 5 - x 4) := by abel
      rw [this, inner_add_left, e, real_inner_self_eq_norm_sq]; ring
    exact Or.inr (Or.inr (Or.inl (k0reg_num65 ha5 hLp b3 K4a hR e')))
  have c42 : K0RegP x (x 4 - x 2) → K0Ch64 x ∨ K0Ch52 x ∨ (K0DecK F ∧ K0Nm x) := by
    intro h
    have hdec := k0p3_dec F (x 4 - x 2) (k0p3_ne F 4 2 (by decide)) h.1 h.2 (k0p3_det_42 hkJ)
    refine Or.inr (Or.inr ⟨hdec, ?_⟩)
    have e := k0reg_P_e h
    have e' : ⟪x 2 - x 4, x 5 - x 4⟫ = 0 := by
      have : x 2 - x 4 = -(x 4 - x 2) := by abel
      rw [this, inner_neg_left, e]; simp
    exact Or.inr (Or.inr (Or.inr (k0reg_num42 ha4 hLp b4 K4a e')))
  have neg : ∀ a b : Fin 7, K0RegP x (x a - x b) → K0RegP x (x b - x a) := by
    intro a b h
    have := k0reg_P_neg h
    rwa [neg_sub] at this
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp [quad] at hP; first
    | exact c64 hP | exact c64 (neg 4 6 hP) | exact c52 hP | exact c52 (neg 5 2 hP)
    | exact c45 hP | exact c45 (neg 4 5 hP) | exact c62 hP | exact c62 (neg 2 6 hP)
    | exact c65 hP | exact c65 (neg 5 6 hP) | exact c42 hP | exact c42 (neg 2 4 hP))

private theorem k0reg_S4 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (b3 : 0 < k0c2 x) (b4 : 0 < k0c6 x) (hD0 : k0DK x ≤ 0) (hS : Q45S4LocusJ0 F) :
    K0DecK F ∧ K0Nm x := by
  obtain ⟨ha4, ha5, hLp, hR, hD, K4a, K4b⟩ := k0reg_facts F hkJ
  refine ⟨k0_decK_of_S4 F hkJ hS, ?_⟩
  have K3 := k0_K3 F hkJ
  have n6 := F.neg 3 6 (by decide)
  have n2 := F.neg 3 2 (by decide)
  unfold Q45S4LocusJ0 at hS
  by_cases hc : F.f 3 (x 2) < F.f 3 (x 6)
  · simp only [hc, ite_true, not_or, not_lt, ne_eq, not_not] at hS
    obtain ⟨-, h2, h3⟩ := hS
    rw [k0reg_in25] at h3
    have : k0c2 x < k0c6 x := by nlinarith
    rcases k0reg_numS4b b3 b4 hLp hD0 hD K4a (by linarith) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  · simp only [hc, ite_false, not_or, not_lt, ne_eq, not_not] at hS
    obtain ⟨-, h2, h3⟩ := hS
    rw [k0reg_in25] at h3
    rcases k0reg_numS4a b3 b4 hLp hD0 h2 K4b with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))

/-- M2 regime dichotomy on `Delta_K ≤ 0` (S3 excluded by `NoK0S3`). -/
theorem k0_regime (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hL : Q45S4LocusJ0 F ∨ Q45S2LocusJ0_e5 x) (hD : k0DK x ≤ 0) :
    K0Ch64 x ∨ K0Ch52 x ∨ K0RegI F ∨ K0RegI (Sym.sym24 F) := by
  have b3' : 0 < k0c2 x := b3
  have b4' : 0 < k0c6 x := b4
  rcases hL with hS | hS
  · obtain ⟨hdec, hn⟩ := k0reg_S4 F hkJ b3' b4' hD hS
    exact k0reg_finish F hkJ hdec hn
  · rcases k0reg_S2 F hkJ b3' b4' hS with h | h | ⟨hdec, hn⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact k0reg_finish F hkJ hdec hn

end Minimality.T24.OSpec
