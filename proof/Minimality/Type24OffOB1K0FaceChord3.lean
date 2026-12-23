module

public import Minimality.Type24OffOB1Res44

/-!
# Type24OffOB1K0FaceChord3

K0 facet-3 face-chord letters (type 24 off OB1, K0 residue): in the K0 frame e0 = x0 - x4, e3 = x3 - x4, e6 = x6 - x4 (pairwise orthogonal), the view u = e0 + (al / (2 be)) e3 with al = |e0|^2, be = |e3|^2 lies on facet 3's face circle; with the explicit window inequalities W123, W012, W016, W126, W7 (rim 0 1 2 3, k0fcG1_R1) or W7r, W026, W136 (rim 0 1 2 6 3, k0fcG1_R2) it is a FaceChordView, so Gen.AnyFaceChord F.  No regime hypothesis is used.  Sampled: R1 / R2 close 462 of 469 gap metrics of the G1 corner residue.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec

namespace Minimality.T24.K0fc

theorem k0fc_detU_coord (e0 e3 e6 : ℝ³) (ν A1 B1 C1 A2 B2 C2 : ℝ) :
    det3 (A1 • e0 + B1 • e3 + C1 • e6) (A2 • e0 + B2 • e3 + C2 • e6) (e0 + ν • e3) =
      det3 e0 e3 e6 * (B1 * C2 - C1 * B2 - ν * (A1 * C2 - C1 * A2)) := by
  simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private theorem k0fc_D0_sq (e0 e3 e6 : ℝ³) (h03 : ⟪e0, e3⟫ = 0) (h06 : ⟪e0, e6⟫ = 0) (h36 : ⟪e3, e6⟫ = 0) :
    det3 e0 e3 e6 ^ 2 = ⟪e0, e0⟫ * ⟪e3, e3⟫ * ⟪e6, e6⟫ := by
  have key : det3 e0 e3 e6 ^ 2 = ⟪e0, e0⟫ * ⟪e3, e3⟫ * ⟪e6, e6⟫ + 2 * ⟪e0, e3⟫ * ⟪e0, e6⟫ * ⟪e3, e6⟫
      - ⟪e0, e0⟫ * ⟪e3, e6⟫ ^ 2 - ⟪e3, e3⟫ * ⟪e0, e6⟫ ^ 2 - ⟪e6, e6⟫ * ⟪e0, e3⟫ ^ 2 := by
    simp only [det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    ring
  rw [key, h03, h06, h36]; ring

theorem k0fc_sum_expand (N X e0 e3 e6 : ℝ³) :
    det3 e0 e3 e6 * ⟪N, X⟫ = ⟪N, e0⟫ * ⟪cross e3 e6, X⟫ + ⟪N, e3⟫ * ⟪cross e6 e0, X⟫
      + ⟪N, e6⟫ * ⟪cross e0 e3, X⟫ := by
  simp only [det3_expand, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial]
  simp; ring

theorem k0fc_lagrange (a b c d : ℝ³) :
    ⟪cross a b, cross c d⟫ = ⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ := by
  simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp; ring

theorem k0fc_hoff_lem (N e0 e3 e6 : ℝ³) (h03 : ⟪e0, e3⟫ = 0) (h06 : ⟪e0, e6⟫ = 0) (h36 : ⟪e3, e6⟫ = 0)
    (hN0 : ⟪N, e0⟫ = 0) (hN3 : ⟪N, e3⟫ = 0) (hφ : ⟪N, e6⟫ ≠ 0)
    (hα : ⟪e0, e0⟫ ≠ 0) (hβ : ⟪e3, e3⟫ ≠ 0) (A B C : ℝ) (hAB : A + B ≠ 0) :
    ⟪N, cross (e0 - e3) (A • e0 + B • e3 + C • e6)⟫ ≠ 0 := by
  intro h0
  have h := k0fc_sum_expand N (cross (e0 - e3) (A • e0 + B • e3 + C • e6)) e0 e3 e6
  rw [h0, mul_zero, hN0, hN3, zero_mul, zero_mul, zero_add, zero_add] at h
  rw [k0fc_lagrange] at h
  have h30 : ⟪e3, e0⟫ = 0 := by rw [real_inner_comm]; exact h03
  have h60 : ⟪e6, e0⟫ = 0 := by rw [real_inner_comm]; exact h06
  have h63 : ⟪e6, e3⟫ = 0 := by rw [real_inner_comm]; exact h36
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right, h03, h06, h36, h30] at h
  have : ⟪N, e6⟫ * (⟪e0, e0⟫ * ⟪e3, e3⟫ * (A + B)) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact hφ h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact (mul_ne_zero hα hβ) h2
    · exact hAB h2

theorem k0fc_f_lin {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 7) (A B C : ℝ)
    (hv : x v - x 4 = A • (x 0 - x 4) + B • (x 3 - x 4) + C • (x 6 - x 4)) :
    F.f t (x v) - F.f t (x 4) = A * (F.f t (x 0) - F.f t (x 4)) + B * (F.f t (x 3) - F.f t (x 4))
      + C * (F.f t (x 6) - F.f t (x 4)) := by
  rw [← F.inner_sub t v 4, hv, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub, F.inner_sub]

def k0fc_cA (a1 a2 p : ℝ) : Fin 7 → ℝ := ![1, a1, a2, 0, 0, p, 0]
def k0fc_cB (b1 b2 q : ℝ) : Fin 7 → ℝ := ![0, b1, b2, 1, 0, q, 0]
def k0fc_cC (c1 g : ℝ) : Fin 7 → ℝ := ![0, c1, g, 0, 0, 0, 1]

theorem k0fc_hv_all {x : Fin 7 → ℝ³} (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4)) (i : Fin 7) :
    x i - x 4 = k0fc_cA a1 a2 p i • (x 0 - x 4) + k0fc_cB b1 b2 q i • (x 3 - x 4) + k0fc_cC c1 g i • (x 6 - x 4) := by
  fin_cases i
  · simp [k0fc_cA, k0fc_cB, k0fc_cC]
  · simpa [k0fc_cA, k0fc_cB, k0fc_cC] using hx1
  · simpa [k0fc_cA, k0fc_cB, k0fc_cC] using hx2
  · simp [k0fc_cA, k0fc_cB, k0fc_cC]
  · simp [k0fc_cA, k0fc_cB, k0fc_cC]
  · simpa [k0fc_cA, k0fc_cB, k0fc_cC] using hx5
  · simp [k0fc_cA, k0fc_cB, k0fc_cC]

theorem k0fc_tri_det {x : Fin 7 → ℝ³} (k0fc_cA k0fc_cB k0fc_cC : Fin 7 → ℝ)
    (hv : ∀ i, x i - x 4 = k0fc_cA i • (x 0 - x 4) + k0fc_cB i • (x 3 - x 4) + k0fc_cC i • (x 6 - x 4))
    (ν : ℝ) (p q s : Fin 7) :
    det3 (x q - x p) (x s - x p) ((x 0 - x 4) + ν • (x 3 - x 4)) =
      det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) *
        ((k0fc_cB q - k0fc_cB p) * (k0fc_cC s - k0fc_cC p) - (k0fc_cC q - k0fc_cC p) * (k0fc_cB s - k0fc_cB p)
          - ν * ((k0fc_cA q - k0fc_cA p) * (k0fc_cC s - k0fc_cC p) - (k0fc_cC q - k0fc_cC p) * (k0fc_cA s - k0fc_cA p))) := by
  have key : ∀ q p : Fin 7, x q - x p = (k0fc_cA q - k0fc_cA p) • (x 0 - x 4) + (k0fc_cB q - k0fc_cB p) • (x 3 - x 4)
      + (k0fc_cC q - k0fc_cC p) • (x 6 - x 4) := by
    intro q p
    rw [show x q - x p = (x q - x 4) - (x p - x 4) by abel, hv q, hv p]
    module
  rw [key q p, key s p, k0fc_detU_coord]

theorem k0fc_z4a : (0 : ZMod 4) + 1 = 1 := by decide
theorem k0fc_z4b : (1 : ZMod 4) + 1 = 2 := by decide
theorem k0fc_z4c : (2 : ZMod 4) + 1 = 3 := by decide
theorem k0fc_z4d : (3 : ZMod 4) + 1 = 0 := by decide
theorem k0fc_z4e : (0 : ZMod 4) - 1 = 3 := by decide
theorem k0fc_z4f : (1 : ZMod 4) - 1 = 0 := by decide
theorem k0fc_z4g : (2 : ZMod 4) - 1 = 1 := by decide
theorem k0fc_z4h : (3 : ZMod 4) - 1 = 2 := by decide
theorem k0fc_z5a : (0 : ZMod 5) + 1 = 1 := by decide
theorem k0fc_z5b : (1 : ZMod 5) + 1 = 2 := by decide
theorem k0fc_z5c : (2 : ZMod 5) + 1 = 3 := by decide
theorem k0fc_z5d : (3 : ZMod 5) + 1 = 4 := by decide
theorem k0fc_z5e : (4 : ZMod 5) + 1 = 0 := by decide
theorem k0fc_z5f : (0 : ZMod 5) - 1 = 4 := by decide
theorem k0fc_z5g : (1 : ZMod 5) - 1 = 0 := by decide
theorem k0fc_z5h : (2 : ZMod 5) - 1 = 1 := by decide
theorem k0fc_z5i : (3 : ZMod 5) - 1 = 2 := by decide
theorem k0fc_z5j : (4 : ZMod 5) - 1 = 3 := by decide

theorem k0fc_zcases4 (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
def k0fc_v4 (z0 z1 z2 z3 : ℝ) : ZMod 4 → ℝ := ![z0, z1, z2, z3]
def k0fc_v5 (z0 z1 z2 z3 z4 : ℝ) : ZMod 5 → ℝ := ![z0, z1, z2, z3, z4]
@[simp] theorem v4_0 (a b c d : ℝ) : k0fc_v4 a b c d 0 = a := rfl
@[simp] theorem v4_1 (a b c d : ℝ) : k0fc_v4 a b c d 1 = b := rfl
@[simp] theorem v4_2 (a b c d : ℝ) : k0fc_v4 a b c d 2 = c := rfl
@[simp] theorem v4_3 (a b c d : ℝ) : k0fc_v4 a b c d 3 = d := rfl
@[simp] theorem v5_0 (a b c d e : ℝ) : k0fc_v5 a b c d e 0 = a := rfl
@[simp] theorem v5_1 (a b c d e : ℝ) : k0fc_v5 a b c d e 1 = b := rfl
@[simp] theorem v5_2 (a b c d e : ℝ) : k0fc_v5 a b c d e 2 = c := rfl
@[simp] theorem v5_3 (a b c d e : ℝ) : k0fc_v5 a b c d e 3 = d := rfl
@[simp] theorem v5_4 (a b c d e : ℝ) : k0fc_v5 a b c d e 4 = e := rfl
theorem k0fc_z4m : (-1 : ZMod 4) = 3 := by decide
theorem k0fc_z5m : (-1 : ZMod 5) = 4 := by decide
attribute [local simp] k0fc_z4m k0fc_z5m k0fc_z4a k0fc_z4b k0fc_z4c k0fc_z4d k0fc_z4e k0fc_z4f k0fc_z4g k0fc_z4h k0fc_z5a k0fc_z5b k0fc_z5c k0fc_z5d k0fc_z5e k0fc_z5f k0fc_z5g k0fc_z5h k0fc_z5i k0fc_z5j

/-- `StrictUnimodal` of a 4-cycle with `z3 < z0 < z1`. -/
theorem k0fc_su4 (z0 z1 z2 z3 : ℝ) (h30 : z3 < z0) (h01 : z0 < z1) (h12 : z1 ≠ z2) (h23 : z2 ≠ z3) :
    StrictUnimodal (k0fc_v4 z0 z1 z2 z3) := by
  refine ⟨?_, ?_⟩
  · intro i; rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl
    · simp; exact h01.ne
    · simpa  using h12
    · simpa  using h23
    · simp; exact h30.ne
  · rw [Finset.card_eq_one]
    rcases lt_or_gt_of_ne h12 with h | h
    · refine ⟨2, ?_⟩
      ext i; rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;> simp (config := {decide := true}) <;> first | (constructor <;> linarith) | (intros; linarith)
    · refine ⟨1, ?_⟩
      ext i; rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;> simp (config := {decide := true}) <;> first | (constructor <;> linarith) | (intros; linarith)

theorem k0fc_inj4 (z0 z1 z2 z3 : ℝ) (h01 : z0 ≠ z1) (h02 : z0 ≠ z2) (h03 : z0 ≠ z3) (h12 : z1 ≠ z2)
    (h13 : z1 ≠ z3) (h23 : z2 ≠ z3) : Function.Injective (k0fc_v4 z0 z1 z2 z3) := by
  intro i j h
  rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;> rcases k0fc_zcases4 j with rfl | rfl | rfl | rfl <;> simp at h ⊢ <;> first | exact absurd h ‹_› | exact absurd h.symm ‹_›

theorem k0fc_mid_of (x4 x0 x3 xq : ℝ³) (A B C s δ ν : ℝ) (hC : C = 0) (x6 : ℝ³)
    (hq : xq - x4 = A • (x0 - x4) + B • (x3 - x4) + C • (x6 - x4)) (h1 : s + δ = A)
    (h2 : 1 - s + δ * ν = B) :
    xq = x3 + s • (x0 - x3) + δ • ((x0 - x4) + ν • (x3 - x4)) := by
  rw [hC, zero_smul, add_zero] at hq
  have e : xq = x4 + A • (x0 - x4) + B • (x3 - x4) := by rw [add_assoc, ← hq]; abel
  rw [e, ← h1, ← h2]; module

theorem k0fc_ne_of_facet {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i j : Fin 7)
    (hi : i ∈ s0x_S24 t) (hj : j ∉ s0x_S24 t) : x i ≠ x j := by
  intro h
  have h1 := F.neg t j hj
  have h2 := F.zero t i hi
  rw [h] at h2; linarith

theorem k0fc_pos_inner {v : ℝ³} (h : v ≠ 0) : 0 < ⟪v, v⟫ :=
  lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_ne_zero.mpr h))

theorem k0fc_dne {α c a b : ℝ} (hα : 0 < α) (h : a ≠ b) : c + α * a ≠ c + α * b := by
  intro e
  exact h (mul_left_cancel₀ hα.ne' (add_left_cancel e))

theorem k0fc_dlt {α c a b : ℝ} (hα : 0 < α) (h : a < b) : c + α * a < c + α * b := by
  nlinarith [mul_pos hα (sub_pos.mpr h)]

theorem k0fc_coefC {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (A B C : ℝ)
    (hv : x v - x 4 = A • (x 0 - x 4) + B • (x 3 - x 4) + C • (x 6 - x 4))
    (h : v ∉ s0x_S24 3) : 0 < C := by
  have := k0fc_f_lin F 3 v A B C hv
  rw [F.zero 3 0 (by decide), F.zero 3 3 (by decide), F.zero 3 4 (by decide)] at this
  have h1 := F.neg 3 v h
  have h2 := F.neg 3 6 (by decide)
  by_contra hC; push Not at hC
  nlinarith

theorem k0fc_coefA {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (A B C : ℝ)
    (hv : x v - x 4 = A • (x 0 - x 4) + B • (x 3 - x 4) + C • (x 6 - x 4))
    (h : v ∉ s0x_S24 8) : 0 < A := by
  have := k0fc_f_lin F 8 v A B C hv
  rw [F.zero 8 6 (by decide), F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at this
  have h1 := F.neg 8 v h
  have h2 := F.neg 8 0 (by decide)
  by_contra hC; push Not at hC
  nlinarith

theorem k0fc_coefB {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (A B C : ℝ)
    (hv : x v - x 4 = A • (x 0 - x 4) + B • (x 3 - x 4) + C • (x 6 - x 4))
    (h : v ∉ s0x_S24 4) : 0 < B := by
  have := k0fc_f_lin F 4 v A B C hv
  rw [F.zero 4 6 (by decide), F.zero 4 0 (by decide), F.zero 4 4 (by decide)] at this
  have h1 := F.neg 4 v h
  have h2 := F.neg 4 3 (by decide)
  by_contra hC; push Not at hC
  nlinarith

def k0fc_rimR1 : ZMod 4 → Fin 7 := ![0, 1, 2, 3]

/-- Facts shared by both letters. -/
theorem k0fc_frame_facts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) :
    0 < ⟪x 0 - x 4, x 0 - x 4⟫ ∧ 0 < ⟪x 3 - x 4, x 3 - x 4⟫ ∧
      det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ≠ 0 := by
  have hα := k0fc_pos_inner (sub_ne_zero.mpr (k0fc_ne_of_facet F 0 0 4 (by decide) (by decide)))
  have hβ := k0fc_pos_inner (sub_ne_zero.mpr (k0fc_ne_of_facet F 6 3 4 (by decide) (by decide)))
  have hγ := k0fc_pos_inner (sub_ne_zero.mpr (k0fc_ne_of_facet F 1 6 4 (by decide) (by decide)))
  refine ⟨hα, hβ, ?_⟩
  obtain ⟨h03, h06, h36⟩ := h3
  have h := k0fc_D0_sq _ _ _ h03 h06 h36
  intro h0
  rw [h0] at h
  have := mul_pos (mul_pos hα hβ) hγ
  nlinarith

end Minimality.T24.K0fc
