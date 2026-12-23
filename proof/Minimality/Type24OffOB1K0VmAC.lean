module

public import MathlibSubset
public import Minimality.Type24OffOB1GLc
public import Minimality.Type24OffOB1K0RA4063

/-!
# Type24OffOB1K0VmAC

Right-angle chord-64 residue of ResK0K (K0OpenRAr): vm_bonus (t <= 1 and Delta_K <= 0 force f7 x0 < f7 x4, so the 4:063 cell 6-7+ is empty; Carbon A123 bonus theorem, A123 CHECK EXACT) and lexAny_of_vmAC (Carbon A123 view V_-AC(lambda_-AC) = lex(-e_A/A + lambda e_C/C, x3 - x4, x0 - x4), Lev.free frame, closes {a4 > 1, t >= 1, Delta_K < 0, f7 x0 < f7 x4, alpha_2/gamma_2 < (C/A)(1 - 1/a4)}; A123 CHECK: 1158 of 1160 region points, every step 1063 of 1063).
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

/-- `A = |x0 - x4|^2`. -/
noncomputable def vmA (x : Fin 7 → ℝ³) : ℝ := ⟪x 0 - x 4, x 0 - x 4⟫
/-- `B = |x3 - x4|^2`. -/
noncomputable def vmB (x : Fin 7 → ℝ³) : ℝ := ⟪x 3 - x 4, x 3 - x 4⟫
/-- `C = |x6 - x4|^2`. -/
noncomputable def vmC (x : Fin 7 → ℝ³) : ℝ := ⟪x 6 - x 4, x 6 - x 4⟫
/-- `alpha_2` = coordinate of `x2 - x4` along `e_A = x0 - x4` (orthogonal frame `e_A, e_B = x3 - x4, e_C = x6 - x4`). -/
noncomputable def vmAl (x : Fin 7 → ℝ³) : ℝ := ⟪x 2 - x 4, x 0 - x 4⟫ / vmA x
/-- `gamma_2` = coordinate of `x2 - x4` along `e_C = x6 - x4`. -/
noncomputable def vmGa (x : Fin 7 → ℝ³) : ℝ := ⟪x 2 - x 4, x 6 - x 4⟫ / vmC x
/-- `lambda_{-AC} = (alpha_2/gamma_2 + (C/A)(1 - 1/a4))/2`, with `a4 = oblX0 x 4`. -/
noncomputable def vmLam (x : Fin 7 → ℝ³) : ℝ :=
  (vmAl x / vmGa x + vmC x / vmA x * (1 - 1 / oblX0 x 4)) / 2
/-- The level-1 vector `-(1/A) e_A + (lambda/C) e_C` of `V_{-AC}`. -/
noncomputable def vmU (x : Fin 7 → ℝ³) : ℝ³ :=
  (-(1 / vmA x)) • (x 0 - x 4) + (vmLam x / vmC x) • (x 6 - x 4)
/-- The levels of `V_{-AC}`: `lex(vmU, +e_B, +e_A)`. -/
def vmL : Fin 3 → Lev := ![.free, .pair 3 4, .pair 0 4]
/-- The supplied frame vector of the `free` level. -/
noncomputable def vmFr (x : Fin 7 → ℝ³) : Fin 3 → ℝ³ := ![vmU x, 0, 0]
/-- The 4-cycle `2, 3, 4, 6`. -/
def vmRim : ZMod 4 → Fin 7 := ![2, 3, 4, 6]

theorem vm_ABC_pos (F : S0xFac 9 s0x_S24 x) : 0 < vmA x ∧ 0 < vmB x ∧ 0 < vmC x :=
  ⟨real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide)),
   real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide)),
   real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))⟩

theorem vm_orth {s t : ℝ} (hc : K0Ch64 x) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 6 - x 4, x 0 - x 4⟫ = 0 ∧ ⟪x 6 - x 4, x 3 - x 4⟫ = 0 := by
  have hc' : ⟪x 6 - x 4, x 4 - x 0⟫ = 0 ∧ ⟪x 6 - x 4, x 5 - x 0⟫ = 0 := hc
  have hCA : ⟪x 6 - x 4, x 0 - x 4⟫ = 0 := by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_right, hc'.1, neg_zero]
  have hCx5 : ⟪x 6 - x 4, x 5 - x 4⟫ = 0 := by
    rw [show x 5 - x 4 = (x 5 - x 0) + (x 0 - x 4) by abel, inner_add_right, hc'.2, hCA, add_zero]
  refine ⟨hCA, ?_⟩
  rw [v4063_vec1 hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right, hCA, hCx5]; ring

theorem vm_span (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (y : ℝ³) :
    y = (⟪y, x 0 - x 4⟫ / vmA x) • (x 0 - x 4) + (⟪y, x 3 - x 4⟫ / vmB x) • (x 3 - x 4) +
      (⟪y, x 6 - x 4⟫ / vmC x) • (x 6 - x 4) := by
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  have hBA : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hRA
  have hCA' : ⟪x 6 - x 4, x 0 - x 4⟫ = 0 := hCA
  have n0 : x 0 - x 4 ≠ 0 := sub_ne_zero_of_ne F (by decide)
  have n3 : x 3 - x 4 ≠ 0 := sub_ne_zero_of_ne F (by decide)
  have n6 : x 6 - x 4 ≠ 0 := sub_ne_zero_of_ne F (by decide)
  obtain ⟨p, q, r, hy⟩ := glc_orth3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) y n0 n3 n6 hRA hAC hBC
  have hya : ⟪y, x 0 - x 4⟫ = p * vmA x := by
    rw [hy, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hBA, hCA']; unfold vmA; ring
  have hyb : ⟪y, x 3 - x 4⟫ = q * vmB x := by
    rw [hy, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hRA, hCB]; unfold vmB; ring
  have hyc : ⟪y, x 6 - x 4⟫ = r * vmC x := by
    rw [hy, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hAC, hBC]; unfold vmC; ring
  rw [hya, hyb, hyc, mul_div_assoc, div_self hA.ne', mul_div_assoc, div_self hB.ne', mul_div_assoc,
    div_self hC.ne', mul_one, mul_one, mul_one]
  exact hy

/-- Facet differences expand along the orthogonal frame at `x4`. -/
theorem vm_expand (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (k : Fin 9) (v : Fin 7) :
    F.f k (x v) - F.f k (x 4) =
      (⟪x v - x 4, x 0 - x 4⟫ / vmA x) * (F.f k (x 0) - F.f k (x 4)) +
      (⟪x v - x 4, x 3 - x 4⟫ / vmB x) * (F.f k (x 3) - F.f k (x 4)) +
      (⟪x v - x 4, x 6 - x 4⟫ / vmC x) * (F.f k (x 6) - F.f k (x 4)) := by
  have e := congrArg (fun w => ⟪F.N k, w⟫) (vm_span F hc hRA hdec (x v - x 4))
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [F.inner_sub, F.inner_sub, F.inner_sub, F.inner_sub] at e
  exact e

theorem vm_a4_pos (F : S0xFac 9 s0x_S24 x) : 0 < oblX0 x 4 := by
  have e4 := fac_eval F 5 4
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e4
  have h0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have h4 : F.f 5 (x 4) < 0 := F.neg 5 4 (by decide)
  by_contra hn
  linarith only [mul_nonneg (not_lt.1 hn |>.trans_eq rfl |> neg_nonneg.2) (neg_nonneg.2 h0.le), e4,
    h4, h0]

theorem vm_a5_pos (F : S0xFac 9 s0x_S24 x) : 0 < oblX0 x 5 := by
  have e4 := fac_eval F 5 5
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e4
  have h0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have h4 : F.f 5 (x 5) < 0 := F.neg 5 5 (by decide)
  by_contra hn
  nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (neg_nonneg.2 h0.le)]

/-- `gamma_2 > 0` (facet 3). -/
theorem vm_gamma_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < vmGa x := by
  have e := vm_expand F hc hRA hdec 3 2
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide), F.zero 3 3 (by decide)] at e
  have h2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have h6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  obtain ⟨-, -, hC⟩ := vm_ABC_pos F
  have hg : vmGa x = ⟪x 2 - x 4, x 6 - x 4⟫ / vmC x := rfl
  rw [← hg] at e
  by_contra hn
  linarith only [mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (neg_nonneg.2 h6.le), e, h2, h6]

/-- `alpha_2 > 0` (facet 8). -/
theorem vm_alpha_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < vmAl x := by
  have e := vm_expand F hc hRA hdec 8 2
  rw [F.zero 8 4 (by decide), F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e
  have h2 : F.f 8 (x 2) < 0 := F.neg 8 2 (by decide)
  have h0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have hg : vmAl x = ⟪x 2 - x 4, x 0 - x 4⟫ / vmA x := rfl
  rw [← hg] at e
  by_contra hn
  linarith only [mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (neg_nonneg.2 h0.le), e, h2, h0]

/-- (1) Bonus lemma (cell `6-7+` of `4:063` is empty on `Delta_K <= 0`, `t <= 1`): `n_{A,7} < 0`, i.e.
`F.f 7 x0 < F.f 7 x4`. -/
theorem vm_bonus (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (ht1 : t ≤ 1)
    (hDK : k0DK x ≤ 0) : F.f 7 (x 0) < F.f 7 (x 4) := by
  have hga := vm_gamma_pos F hc hRA hdec
  have hal := vm_alpha_pos F hc hRA hdec
  have ha4 := vm_a4_pos F
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  -- beta
  have e4 := vm_expand F hc hRA hdec 4 2
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4
  have f4x3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  have f4x2 : F.f 4 (x 2) < 0 := F.neg 4 2 (by decide)
  have f4x5 : F.f 4 (x 5) < 0 := F.neg 4 5 (by decide)
  have hrel : F.f 4 (x 3) = t * F.f 4 (x 5) := by
    have h := congrArg (fun w => ⟪F.N 4, w⟫) (v4063_vec1 (x := x) hdec)
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide)] at h
    simp only [sub_zero] at h
    linarith only [h]
  -- beta = <x2-x4,e_B>/B
  set be := ⟪x 2 - x 4, x 3 - x 4⟫ / vmB x with hbe
  have e4' : F.f 4 (x 2) = be * F.f 4 (x 3) := by
    simp only [sub_zero, mul_zero, add_zero] at e4; linarith
  have S := k0_S48_4 F hkJ
  rw [F.inner_sub] at S
  have hS : F.f 4 (x 2) - F.f 4 (x 5) ≤ 0 := by
    have : oblX0 x 4 * (F.f 4 (x 2) - F.f 4 (x 5)) ≤ 0 := by
      rw [S]; linarith only [mul_nonneg (neg_nonneg.2 hDK) (neg_nonneg.2 f4x2.le), hDK, f4x2]
    by_contra hn
    linarith only [mul_pos ha4 (not_le.1 hn), this, ha4]
  have hb1 : 1 ≤ t * be := by
    by_contra hn
    have := not_le.1 hn
    nlinarith only [mul_pos ht (neg_pos.2 f4x3), hrel, ht, e4, hS, f4x3, hn]
  have hbe1 : 1 ≤ be := by nlinarith only [ht1, hb1, ht]
  -- facet 7
  have e7 := vm_expand F hc hRA hdec 7 2
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at e7
  have f7x4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have hal' : vmAl x = ⟪x 2 - x 4, x 0 - x 4⟫ / vmA x := rfl
  have hga' : vmGa x = ⟪x 2 - x 4, x 6 - x 4⟫ / vmC x := rfl
  rw [← hal', ← hga', ← hbe] at e7
  by_contra hn
  have hn' := not_lt.1 hn
  linarith only [mul_nonneg hal.le (sub_nonneg.2 hn'), mul_pos hga (neg_pos.2 f7x4),
    mul_nonneg (sub_nonneg.2 hbe1) (neg_pos.2 f7x4).le, e7, hal, hn', hga, f7x4, hbe1]

/-! ### The view `V_{-AC}`: facet signs -/

private theorem vm_pair_eq (F : S0xFac 9 s0x_S24 x) (N : ℝ³) :
    ⟪N, vmU x⟫ * (vmA x * vmC x) = -(vmC x) * ⟪N, x 0 - x 4⟫ + vmLam x * vmA x * ⟪N, x 6 - x 4⟫ := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  unfold vmU
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  field_simp

private theorem vm_neg_of (F : S0xFac 9 s0x_S24 x) {N : ℝ³}
    (h : -(vmC x) * ⟪N, x 0 - x 4⟫ + vmLam x * vmA x * ⟪N, x 6 - x 4⟫ < 0) : ⟪N, vmU x⟫ < 0 := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have e := vm_pair_eq F N
  by_contra hn
  linarith only [mul_nonneg (not_lt.1 hn) (mul_pos hA hC).le, h, e, hA, hC]

private theorem vm_pos_of (F : S0xFac 9 s0x_S24 x) {N : ℝ³}
    (h : 0 < -(vmC x) * ⟪N, x 0 - x 4⟫ + vmLam x * vmA x * ⟪N, x 6 - x 4⟫) : 0 < ⟪N, vmU x⟫ := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have e := vm_pair_eq F N
  by_contra hn
  linarith only [mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (mul_pos hA hC).le, h, e, hA, hC]

private theorem vm_lamC (F : S0xFac 9 s0x_S24 x) (h4 : 1 < oblX0 x 4)
    (hl1 : vmLam x * vmA x < vmC x * (1 - 1 / oblX0 x 4)) : vmLam x * vmA x < vmC x := by
  obtain ⟨-, -, hC⟩ := vm_ABC_pos F
  have : 0 < 1 / oblX0 x 4 := by positivity
  linarith only [mul_pos hC this, hl1, hC, this]

theorem vm_f0 (F : S0xFac 9 s0x_S24 x) (h4 : 1 < oblX0 x 4) (hl0 : 0 < vmLam x)
    (hl1 : vmLam x * vmA x < vmC x * (1 - 1 / oblX0 x 4)) : ⟪F.N 0, vmU x⟫ < 0 := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have hlC := vm_lamC F h4 hl1
  have e := fac_eval F 0 4
  rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e
  have c4 : F.f 0 (x 4) = oblX6 x 4 * F.f 0 (x 6) := by rw [e]; ring
  have f6 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have f4 : F.f 0 (x 4) < 0 := F.neg 0 4 (by decide)
  have hc4 : 0 < oblX6 x 4 := by
    by_contra hn; linarith only [mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (neg_nonneg.2 f6.le), e, f4, hn, f6]
  have ha : ⟪F.N 0, x 0 - x 4⟫ = -(F.f 0 (x 4)) := by rw [F.inner_sub, F.zero 0 0 (by decide)]; ring
  have hc : ⟪F.N 0, x 6 - x 4⟫ = F.f 0 (x 6) - F.f 0 (x 4) := F.inner_sub 0 6 4
  apply vm_neg_of F
  rw [ha, hc, c4]
  linarith only [mul_pos (mul_pos hc4 (sub_pos.2 hlC)) (neg_pos.2 f6),
    mul_pos (mul_pos hl0 hA) (neg_pos.2 f6), hc4, hlC, f6, hl0, hA]

private theorem vm_f1 (F : S0xFac 9 s0x_S24 x) (h4 : 1 < oblX0 x 4)
    (hl1 : vmLam x * vmA x < vmC x * (1 - 1 / oblX0 x 4)) : ⟪F.N 1, vmU x⟫ < 0 := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have hlC := vm_lamC F h4 hl1
  have f4 : F.f 1 (x 4) < 0 := F.neg 1 4 (by decide)
  have ha : ⟪F.N 1, x 0 - x 4⟫ = -(F.f 1 (x 4)) := by rw [F.inner_sub, F.zero 1 0 (by decide)]; ring
  have hc : ⟪F.N 1, x 6 - x 4⟫ = -(F.f 1 (x 4)) := by rw [F.inner_sub, F.zero 1 6 (by decide)]; ring
  apply vm_neg_of F
  rw [ha, hc]
  linarith only [mul_pos (sub_pos.2 hlC) (neg_pos.2 f4), hlC, f4]

private theorem vm_f2_g (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hDK : k0DK x ≤ 0) (hl0 : 0 < vmLam x) : ⟪F.N 2, vmU x⟫ < 0 := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have f4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have f6 : F.f 2 (x 6) < 0 := F.neg 2 6 (by decide)
  have ha : ⟪F.N 2, x 0 - x 4⟫ = -(F.f 2 (x 4)) := by rw [F.inner_sub, F.zero 2 0 (by decide)]; ring
  have S := k0_S48_2 F hkJ
  have hcn : ⟪F.N 2, x 6 - x 4⟫ ≤ 0 := by
    by_contra hn
    linarith only [mul_pos (vm_a5_pos F) (not_le.1 hn),
      mul_nonneg (neg_nonneg.2 hDK) (neg_pos.2 f6).le, S, hn, hDK, f6]
  apply vm_neg_of F
  rw [ha]
  linarith only [mul_pos hC (neg_pos.2 f4), mul_nonneg (mul_pos hl0 hA).le (neg_nonneg.2 hcn), hC,
    f4, hl0, hA, hcn]


private theorem vm_f3 (F : S0xFac 9 s0x_S24 x) (hl0 : 0 < vmLam x) : ⟪F.N 3, vmU x⟫ < 0 := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have f6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have ha : ⟪F.N 3, x 0 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 4 (by decide)]; ring
  have hc : ⟪F.N 3, x 6 - x 4⟫ = F.f 3 (x 6) := by rw [F.inner_sub, F.zero 3 4 (by decide)]; ring
  apply vm_neg_of F
  rw [ha, hc]
  linarith only [mul_pos (mul_pos hl0 hA) (neg_pos.2 f6), hl0, hA, f6]

private theorem vm_f5 (F : S0xFac 9 s0x_S24 x) (h4 : 1 < oblX0 x 4)
    (hl1 : vmLam x * vmA x < vmC x * (1 - 1 / oblX0 x 4)) : ⟪F.N 5, vmU x⟫ < 0 := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have e := fac_eval F 5 4
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
  have c4 : F.f 5 (x 4) = oblX0 x 4 * F.f 5 (x 0) := by rw [e]; ring
  have f0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have ha : ⟪F.N 5, x 0 - x 4⟫ = F.f 5 (x 0) - F.f 5 (x 4) := F.inner_sub 5 0 4
  have hc : ⟪F.N 5, x 6 - x 4⟫ = -(F.f 5 (x 4)) := by rw [F.inner_sub, F.zero 5 6 (by decide)]; ring
  have hp : oblX0 x 4 * (1 - 1 / oblX0 x 4) = oblX0 x 4 - 1 := by field_simp
  apply vm_neg_of F
  rw [ha, hc, c4]
  have key : -(vmC x) * (F.f 5 (x 0) - oblX0 x 4 * F.f 5 (x 0)) + vmLam x * vmA x * -(oblX0 x 4 * F.f 5 (x 0))
      = (-F.f 5 (x 0)) * oblX0 x 4 * (vmLam x * vmA x - vmC x * (1 - 1 / oblX0 x 4)) := by
    linear_combination (vmC x * (-F.f 5 (x 0))) * hp
  rw [key]
  exact mul_neg_of_pos_of_neg (mul_pos (neg_pos.2 f0) (by linarith)) (sub_neg.2 hl1)

private theorem vm_f6_g (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    {s t : ℝ} (hs : 0 < s) (ht1 : 1 ≤ t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hDK : k0DK x ≤ 0)
    (hstr : 1 < t ∨ k0DK x < 0) (hl0 : 0 < vmLam x) : ⟪F.N 6, vmU x⟫ < 0 := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have f6 : F.f 6 (x 6) < 0 := F.neg 6 6 (by decide)
  have f0 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  have S := k0_S48_6 F hkJ
  have hcn : ⟪F.N 6, x 6 - x 4⟫ ≤ 0 := by
    by_contra hn
    linarith only [mul_pos (vm_a5_pos F) (not_le.1 hn),
      mul_nonneg (neg_nonneg.2 hDK) (neg_pos.2 f6).le, S, hn, hDK, f6]
  have hv := v4063_vec5 (x := x) hdec
  have e3 : ⟪F.N 6, x 3 - x 5⟫ = 0 := by
    rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 5 (by decide)]; ring
  have e1 : ⟪F.N 6, x 0 - x 5⟫ = F.f 6 (x 0) := by
    rw [F.inner_sub, F.zero 6 5 (by decide)]; ring
  have e2 : ⟪F.N 6, x 4 - x 0⟫ = -⟪F.N 6, x 0 - x 4⟫ := by
    rw [← inner_neg_right, neg_sub]
  have e5 : ⟪F.N 6, x 3 - x 5⟫ = (1 - t) * ⟪F.N 6, x 0 - x 5⟫ + s * ⟪F.N 6, x 4 - x 0⟫ := by
    rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [e1, e3, e2] at e5
  have key : s * ⟪F.N 6, x 0 - x 4⟫ = (t - 1) * (-F.f 6 (x 0)) := by linear_combination e5
  have hge : 0 ≤ ⟪F.N 6, x 0 - x 4⟫ := by
    have : 0 ≤ s * ⟪F.N 6, x 0 - x 4⟫ := by
      rw [key]; exact mul_nonneg (sub_nonneg.2 ht1) (neg_nonneg.2 f0.le)
    by_contra hn
    linarith only [mul_pos hs (neg_pos.2 (not_le.1 hn)), this, hs]
  apply vm_neg_of F
  rcases hstr with h1 | h1
  · have hgt : 0 < ⟪F.N 6, x 0 - x 4⟫ := by
      have : 0 < s * ⟪F.N 6, x 0 - x 4⟫ := by
        rw [key]; exact mul_pos (sub_pos.2 h1) (neg_pos.2 f0)
      by_contra hn
      linarith only [mul_nonneg hs.le (neg_nonneg.2 (not_lt.1 hn)), this, hs]
    linarith only [mul_pos hC hgt, mul_nonneg (mul_pos hl0 hA).le (neg_nonneg.2 hcn), hC, hgt, hl0,
      hA, hcn]
  · have hcn' : ⟪F.N 6, x 6 - x 4⟫ < 0 := by
      by_contra hn
      linarith only [mul_nonneg (vm_a5_pos F).le (not_lt.1 hn),
        mul_pos (neg_pos.2 h1) (neg_pos.2 f6), S, hn, h1, f6]
    linarith only [mul_nonneg hC.le hge, mul_pos (mul_pos hl0 hA) (neg_pos.2 hcn'), hC, hge, hl0,
      hA, hcn']


private theorem vm_f7 (F : S0xFac 9 s0x_S24 x) (hl0 : 0 < vmLam x)
    (h7 : F.f 7 (x 0) < F.f 7 (x 4)) : 0 < ⟪F.N 7, vmU x⟫ := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have ha : ⟪F.N 7, x 0 - x 4⟫ = F.f 7 (x 0) - F.f 7 (x 4) := F.inner_sub 7 0 4
  have hc : ⟪F.N 7, x 6 - x 4⟫ = -(F.f 7 (x 4)) := by rw [F.inner_sub, F.zero 7 6 (by decide)]; ring
  apply vm_pos_of F
  rw [ha, hc]
  linarith only [mul_pos hC (sub_pos.2 h7), mul_pos (mul_pos hl0 hA) (neg_pos.2 f4), hC, h7, hl0,
    hA, f4]

theorem vm_f8 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 8, vmU x⟫ := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have f0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have ha : ⟪F.N 8, x 0 - x 4⟫ = F.f 8 (x 0) := by rw [F.inner_sub, F.zero 8 4 (by decide)]; ring
  have hc : ⟪F.N 8, x 6 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring
  apply vm_pos_of F
  rw [ha, hc]
  nlinarith [mul_pos hC (neg_pos.2 f0)]

private theorem vm_f4 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 4, vmU x⟫ = 0 := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have ha : ⟪F.N 4, x 0 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]; ring
  have hc : ⟪F.N 4, x 6 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 6 (by decide), F.zero 4 4 (by decide)]; ring
  have e := vm_pair_eq F (F.N 4)
  rw [ha, hc] at e
  have hAC : vmA x * vmC x ≠ 0 := (mul_pos hA hC).ne'
  have : ⟪F.N 4, vmU x⟫ * (vmA x * vmC x) = 0 := by rw [e]; ring
  exact (mul_eq_zero.1 this).resolve_right hAC

theorem vm_f4b (F : S0xFac 9 s0x_S24 x) : ⟪F.N 4, x 3 - x 4⟫ < 0 := by
  have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  rw [F.inner_sub, F.zero 4 4 (by decide)]; linarith

/-! ### rim -/

private theorem vm_lex_facts (F : S0xFac 9 s0x_S24 x)
    (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hl0 : 0 < vmLam x) (hlt : vmAl x / vmGa x < vmLam x) :
    LexLt3 (lexZ F vmL (vmFr x) 4) (lexZ F vmL (vmFr x) 3) ∧
    LexLt3 (lexZ F vmL (vmFr x) 3) (lexZ F vmL (vmFr x) 2) ∧
    LexLt3 (lexZ F vmL (vmFr x) 3) (lexZ F vmL (vmFr x) 6) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  have hga := vm_gamma_pos F hc hRA hdec
  have hBA : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hRA
  have hBC' : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  have hbu : ⟪x 3 - x 4, vmU x⟫ = 0 := by
    unfold vmU; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hBA, hBC']; ring
  have hcu : ⟪x 6 - x 4, vmU x⟫ = vmLam x := by
    unfold vmU; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hCA]
    have : ⟪x 6 - x 4, x 6 - x 4⟫ = vmC x := rfl
    rw [this]; field_simp; ring
  have hwu : 0 < ⟪x 2 - x 4, vmU x⟫ := by
    unfold vmU; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h1 : ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x := by
      unfold vmAl; field_simp
    have h2 : ⟪x 2 - x 4, x 6 - x 4⟫ = vmGa x * vmC x := by
      unfold vmGa; field_simp
    rw [h1, h2]
    have : vmAl x < vmLam x * vmGa x := by
      rwa [div_lt_iff₀ hga] at hlt
    have e : -(1 / vmA x) * (vmAl x * vmA x) + vmLam x / vmC x * (vmGa x * vmC x)
        = -vmAl x + vmLam x * vmGa x := by field_simp
    rw [e]; linarith
  have bb : ⟪x 3, x 3 - x 4⟫ - ⟪x 4, x 3 - x 4⟫ = vmB x := by rw [← inner_sub_left]; rfl
  have bu : ⟪x 3, vmU x⟫ - ⟪x 4, vmU x⟫ = 0 := by rw [← inner_sub_left]; exact hbu
  have wu : ⟪x 2, vmU x⟫ - ⟪x 3, vmU x⟫ = ⟪x 2 - x 4, vmU x⟫ := by
    have : ⟪x 2 - x 4, vmU x⟫ = ⟪x 2, vmU x⟫ - ⟪x 4, vmU x⟫ := inner_sub_left _ _ _
    linarith
  have cu : ⟪x 6, vmU x⟫ - ⟪x 3, vmU x⟫ = vmLam x := by
    have : ⟪x 6 - x 4, vmU x⟫ = ⟪x 6, vmU x⟫ - ⟪x 4, vmU x⟫ := inner_sub_left _ _ _
    linarith
  refine ⟨?_, ?_, ?_⟩
  · show LexLt3 (⟪x 4, vmU x⟫, ⟪x 4, x 3 - x 4⟫, ⟪x 4, x 0 - x 4⟫)
      (⟪x 3, vmU x⟫, ⟪x 3, x 3 - x 4⟫, ⟪x 3, x 0 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    right
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · show LexLt3 (⟪x 3, vmU x⟫, ⟪x 3, x 3 - x 4⟫, ⟪x 3, x 0 - x 4⟫)
      (⟪x 2, vmU x⟫, ⟪x 2, x 3 - x 4⟫, ⟪x 2, x 0 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    linarith
  · show LexLt3 (⟪x 3, vmU x⟫, ⟪x 3, x 3 - x 4⟫, ⟪x 3, x 0 - x 4⟫)
      (⟪x 6, vmU x⟫, ⟪x 6, x 3 - x 4⟫, ⟪x 6, x 0 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    linarith

/-- (2) `V_{-AC}(lambda_{-AC})` closes `{t >= 1, (C/A)(1 - 1/a4) > alpha_2/gamma_2, n_{A,7} < 0}`. -/
theorem lexAny_of_vmAC_g (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s)
    (h4 : 1 < oblX0 x 4) (ht1 : 1 ≤ t) (hDK : k0DK x ≤ 0)
    (hstr : 1 < t ∨ k0DK x < 0) (h7 : F.f 7 (x 0) < F.f 7 (x 4))
    (hreg : vmAl x / vmGa x < vmC x / vmA x * (1 - 1 / oblX0 x 4)) : Gen.LexAny F := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hal := vm_alpha_pos F hc hRA hdec
  have hga := vm_gamma_pos F hc hRA hdec
  have hK : 0 < vmC x / vmA x * (1 - 1 / oblX0 x 4) := by
    have : 0 < 1 / oblX0 x 4 := by positivity
    have : 1 / oblX0 x 4 < 1 := by rw [div_lt_one (by linarith)]; exact h4
    positivity
  have hr : 0 < vmAl x / vmGa x := div_pos hal hga
  have hl0 : 0 < vmLam x := by unfold vmLam; positivity
  have hlt : vmAl x / vmGa x < vmLam x := by unfold vmLam; linarith
  have hl1 : vmLam x * vmA x < vmC x * (1 - 1 / oblX0 x 4) := by
    have h : vmLam x < vmC x / vmA x * (1 - 1 / oblX0 x 4) := by unfold vmLam; linarith
    have e : vmC x / vmA x * (1 - 1 / oblX0 x 4) * vmA x = vmC x * (1 - 1 / oblX0 x 4) := by
      field_simp
    rw [← e]; exact mul_lt_mul_of_pos_right h hA
  obtain ⟨l43, l32, l36⟩ := vm_lex_facts F hc hRA hdec hl0 hlt
  have f4 := vm_f4 F
  have f4b := vm_f4b F
  refine lexAny_of_view F vmL (vmFr x) vmRim ({7, 8} : Finset (Fin 9)) ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 9))
    [(7, 0, .pos), (8, 0, .pos), (0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (3, 0, .neg), (5, 0, .neg),
      (6, 0, .neg), (4, 0, .zero)]
    ⟨vm_f7 F hl0 h7, vm_f8 F, vm_f0 F h4 hl0 hl1, vm_f1 F h4 hl1, vm_f2_g F hkJ hDK hl0, vm_f3 F hl0,
      vm_f5 F h4 hl1, vm_f6_g F hkJ hs ht1 hdec hDK hstr hl0, f4⟩
    [] trivial [(4, false)] ?_ [[(4, 3)], [(3, 2)], [(3, 6)]] ⟨l43, l32, l36⟩ (by decide)
  show LexPos3 (-⟪F.N 4, vmU x⟫) (-⟪F.N 4, x 3 - x 4⟫) (-⟪F.N 4, x 0 - x 4⟫)
  exact Or.inr ⟨by rw [f4]; ring, Or.inl (by linarith)⟩


theorem lexAny_of_vmAC (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s)
    (h4 : 1 < oblX0 x 4) (ht1 : 1 ≤ t) (hDK : k0DK x < 0) (h7 : F.f 7 (x 0) < F.f 7 (x 4))
    (hreg : vmAl x / vmGa x < vmC x / vmA x * (1 - 1 / oblX0 x 4)) : Gen.LexAny F :=
  lexAny_of_vmAC_g F hkJ hc hRA hdec hs h4 ht1 hDK.le (Or.inr hDK) h7 hreg

end Minimality.T24.OSpec
