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

theorem k0fc_D0_sq (e0 e3 e6 : ℝ³) (h03 : ⟪e0, e3⟫ = 0) (h06 : ⟪e0, e6⟫ = 0) (h36 : ⟪e3, e6⟫ = 0) :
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
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right, h03, h06, h36, h30, h60,
    h63] at h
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

theorem k0fc_tri_pos {x : Fin 7 → ℝ³} (k0fc_cA k0fc_cB k0fc_cC : Fin 7 → ℝ)
    (hv : ∀ i, x i - x 4 = k0fc_cA i • (x 0 - x 4) + k0fc_cB i • (x 3 - x 4) + k0fc_cC i • (x 6 - x 4))
    (α β : ℝ) (hβ : 0 < β) (hD : det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ≠ 0) (p q s : Fin 7)
    (h : 2 * β * ((k0fc_cB q - k0fc_cB p) * (k0fc_cC s - k0fc_cC p) - (k0fc_cC q - k0fc_cC p) * (k0fc_cB s - k0fc_cB p))
      - α * ((k0fc_cA q - k0fc_cA p) * (k0fc_cC s - k0fc_cC p) - (k0fc_cC q - k0fc_cC p) * (k0fc_cA s - k0fc_cA p)) < 0) :
    0 < (-det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4)) *
      det3 (x q - x p) (x s - x p) ((x 0 - x 4) + (α / (2 * β)) • (x 3 - x 4)) := by
  rw [k0fc_tri_det k0fc_cA k0fc_cB k0fc_cC hv]
  set K0 := (k0fc_cB q - k0fc_cB p) * (k0fc_cC s - k0fc_cC p) - (k0fc_cC q - k0fc_cC p) * (k0fc_cB s - k0fc_cB p)
  set K1 := (k0fc_cA q - k0fc_cA p) * (k0fc_cC s - k0fc_cC p) - (k0fc_cC q - k0fc_cC p) * (k0fc_cA s - k0fc_cA p)
  set D := det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4)
  have hE : K0 - α / (2 * β) * K1 < 0 := by
    have : K0 - α / (2 * β) * K1 = (2 * β * K0 - α * K1) / (2 * β) := by field_simp
    rw [this]; exact div_neg_of_neg_of_pos h (by positivity)
  have hD2 : 0 < D * D := mul_self_pos.mpr hD
  nlinarith [mul_pos hD2 (neg_pos.mpr hE)]


theorem k0fc_depth_eq {x : Fin 7 → ℝ³} (k0fc_cA k0fc_cB k0fc_cC : Fin 7 → ℝ)
    (hv : ∀ i, x i - x 4 = k0fc_cA i • (x 0 - x 4) + k0fc_cB i • (x 3 - x 4) + k0fc_cC i • (x 6 - x 4))
    (h3 : K0Orth3 x) (hβ : 0 < ⟪x 3 - x 4, x 3 - x 4⟫) (q : Fin 7) :
    ⟪x q, (x 0 - x 4) + (⟪x 0 - x 4, x 0 - x 4⟫ / (2 * ⟪x 3 - x 4, x 3 - x 4⟫)) • (x 3 - x 4)⟫ =
      ⟪x 4, (x 0 - x 4) + (⟪x 0 - x 4, x 0 - x 4⟫ / (2 * ⟪x 3 - x 4, x 3 - x 4⟫)) • (x 3 - x 4)⟫
      + ⟪x 0 - x 4, x 0 - x 4⟫ * (k0fc_cA q + k0fc_cB q / 2) := by
  obtain ⟨h03, h06, h36⟩ := h3
  have h30 : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h03
  have h60 : ⟪x 6 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h06
  have h63 : ⟪x 6 - x 4, x 3 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h36
  have e1 : ⟪x q, (x 0 - x 4) + (⟪x 0 - x 4, x 0 - x 4⟫ / (2 * ⟪x 3 - x 4, x 3 - x 4⟫)) • (x 3 - x 4)⟫
      = ⟪x 4, (x 0 - x 4) + (⟪x 0 - x 4, x 0 - x 4⟫ / (2 * ⟪x 3 - x 4, x 3 - x 4⟫)) • (x 3 - x 4)⟫
      + ⟪x q - x 4, (x 0 - x 4) + (⟪x 0 - x 4, x 0 - x 4⟫ / (2 * ⟪x 3 - x 4, x 3 - x 4⟫)) • (x 3 - x 4)⟫ := by
    rw [← inner_add_left]; congr 1; abel
  rw [e1, hv q]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h03, h06,
    h36, h30, h60, h63]
  field_simp
  ring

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
theorem k0fc_zcases5 (i : ZMod 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i; decide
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

theorem k0fc_su5 (z0 z1 z2 z3 z4 : ℝ) (h40 : z4 < z0) (h01 : z0 < z1) (h34 : z3 < z4) (h12 : z1 ≠ z2)
    (h23 : z2 ≠ z3) :
    StrictUnimodal (k0fc_v5 z0 z1 z2 z3 z4) := by
  refine ⟨?_, ?_⟩
  · intro i; rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl
    · simp; exact h01.ne
    · simpa  using h12
    · simpa  using h23
    · simp; exact h34.ne
    · simp; exact h40.ne
  · rw [Finset.card_eq_one]
    rcases lt_or_gt_of_ne h12 with h | h
    · refine ⟨2, ?_⟩
      ext i; rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl <;> simp <;> first | (constructor <;> linarith) | (refine iff_of_false ?_ (by decide); rintro ⟨h1, h2⟩; linarith)
    · refine ⟨1, ?_⟩
      ext i; rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl <;> simp <;> first | (constructor <;> linarith) | (refine iff_of_false ?_ (by decide); rintro ⟨h1, h2⟩; linarith)

theorem k0fc_inj4 (z0 z1 z2 z3 : ℝ) (h01 : z0 ≠ z1) (h02 : z0 ≠ z2) (h03 : z0 ≠ z3) (h12 : z1 ≠ z2)
    (h13 : z1 ≠ z3) (h23 : z2 ≠ z3) : Function.Injective (k0fc_v4 z0 z1 z2 z3) := by
  intro i j h
  rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;> rcases k0fc_zcases4 j with rfl | rfl | rfl | rfl <;> simp at h ⊢ <;> first | exact absurd h ‹_› | exact absurd h.symm ‹_›

theorem k0fc_inj5 (z0 z1 z2 z3 z4 : ℝ) (h01 : z0 ≠ z1) (h02 : z0 ≠ z2) (h03 : z0 ≠ z3) (h04 : z0 ≠ z4)
    (h12 : z1 ≠ z2) (h13 : z1 ≠ z3) (h14 : z1 ≠ z4) (h23 : z2 ≠ z3) (h24 : z2 ≠ z4) (h34 : z3 ≠ z4) :
    Function.Injective (k0fc_v5 z0 z1 z2 z3 z4) := by
  intro i j h
  rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl <;> rcases k0fc_zcases5 j with rfl | rfl | rfl | rfl | rfl <;> simp at h ⊢ <;> first | exact absurd h ‹_› | exact absurd h.symm ‹_›

theorem k0fc_mid_of (x4 x0 x3 xq : ℝ³) (A B C s δ ν : ℝ) (hC : C = 0) (x6 : ℝ³)
    (hq : xq - x4 = A • (x0 - x4) + B • (x3 - x4) + C • (x6 - x4)) (h1 : s + δ = A)
    (h2 : 1 - s + δ * ν = B) :
    xq = x3 + s • (x0 - x3) + δ • ((x0 - x4) + ν • (x3 - x4)) := by
  rw [hC, zero_smul, add_zero] at hq
  have e : xq = x4 + A • (x0 - x4) + B • (x3 - x4) := by rw [add_assoc, ← hq]; abel
  rw [e, ← h1, ← h2]; module

theorem k0fc_pos_of2 {β E : ℝ} (hβ : 0 < β) (h : 0 < 2 * β * E) : 0 < E := by
  by_contra hE; push_neg at hE; nlinarith [mul_nonneg hβ.le (neg_nonneg.mpr hE)]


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
  by_contra hC; push_neg at hC
  nlinarith

theorem k0fc_coefA {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (A B C : ℝ)
    (hv : x v - x 4 = A • (x 0 - x 4) + B • (x 3 - x 4) + C • (x 6 - x 4))
    (h : v ∉ s0x_S24 8) : 0 < A := by
  have := k0fc_f_lin F 8 v A B C hv
  rw [F.zero 8 6 (by decide), F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at this
  have h1 := F.neg 8 v h
  have h2 := F.neg 8 0 (by decide)
  by_contra hC; push_neg at hC
  nlinarith

theorem k0fc_coefB {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (A B C : ℝ)
    (hv : x v - x 4 = A • (x 0 - x 4) + B • (x 3 - x 4) + C • (x 6 - x 4))
    (h : v ∉ s0x_S24 4) : 0 < B := by
  have := k0fc_f_lin F 4 v A B C hv
  rw [F.zero 4 6 (by decide), F.zero 4 0 (by decide), F.zero 4 4 (by decide)] at this
  have h1 := F.neg 4 v h
  have h2 := F.neg 4 3 (by decide)
  by_contra hC; push_neg at hC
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


theorem k0fc_mid_pair {x : Fin 7 → ℝ³} (a1 b1 c1 a2 b2 g p q α β : ℝ)
    (hv : ∀ i, x i - x 4 = k0fc_cA a1 a2 p i • (x 0 - x 4) + k0fc_cB b1 b2 q i • (x 3 - x 4)
      + k0fc_cC c1 g i • (x 6 - x 4)) (hβ : 0 < β) (hα : 0 < α) (hpq : 1 < p + q)
    (W5a : 2 * β * (q - 1) < α * p) (W5b : α * (p - 1) < 2 * β * q) :
    (∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧ x 4 = x 3 + s • (x 0 - x 3) +
        δ • ((x 0 - x 4) + (α / (2 * β)) • (x 3 - x 4))) ∧
    (∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧ x 5 = x 3 + s • (x 0 - x 3) +
        δ • ((x 0 - x 4) + (α / (2 * β)) • (x 3 - x 4))) := by
  obtain ⟨ν, hν⟩ : ∃ ν, ν = α / (2 * β) := ⟨_, rfl⟩
  rw [← hν]
  have hνpos : 0 < ν := by rw [hν]; positivity
  have hν2 : 2 * β * ν = α := by rw [hν]; field_simp
  have h1ν : 0 < 1 + ν := by linarith
  refine ⟨⟨1 / (1 + ν), -(1 / (1 + ν)), by positivity, ?_, ?_, ?_⟩,
    ⟨(1 + ν * p - q) / (1 + ν), (p + q - 1) / (1 + ν), ?_, ?_, ?_, ?_⟩⟩
  · rw [div_lt_one h1ν]; linarith
  · simp only [ne_eq, neg_eq_zero]; positivity
  · refine k0fc_mid_of (x 4) (x 0) (x 3) (x 4) _ _ _ _ _ ν (by simp [k0fc_cC]) (x 6) (hv 4) ?_ ?_
    · simp [k0fc_cA]
    · simp [k0fc_cB]; field_simp; ring
  · apply div_pos _ h1ν
    apply k0fc_pos_of2 hβ
    have e : 2 * β * (1 + ν * p - q) = 2 * β + α * p - 2 * β * q := by linear_combination p * hν2
    rw [e]; linarith
  · rw [div_lt_one h1ν]
    have : 0 < q - ν * (p - 1) := by
      apply k0fc_pos_of2 hβ
      have e : 2 * β * (q - ν * (p - 1)) = 2 * β * q - α * (p - 1) := by
        linear_combination (-(p - 1)) * hν2
      rw [e]; linarith
    linarith
  · exact div_ne_zero (by linarith) h1ν.ne'
  · refine k0fc_mid_of (x 4) (x 0) (x 3) (x 5) _ _ _ _ _ ν (by simp [k0fc_cC]) (x 6) (hv 5) ?_ ?_
    · simp [k0fc_cA]; field_simp; ring
    · simp [k0fc_cB]; field_simp; ring


set_option maxHeartbeats 1000000 in
theorem k0fcG1_R1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x)
    (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hpq : 1 < p + q)
    (hfar : c1 < g)
    (hD1 : 1 < a1 + b1 / 2)
    (hD2a : a2 + b2 / 2 ≠ a1 + b1 / 2) (hD2b : a2 + b2 / 2 ≠ 1) (hD2c : a2 + b2 / 2 ≠ 1 / 2)
    (hoff : a2 + b2 ≠ 1)
    (W016 : 2 * ⟪x 3 - x 4, x 3 - x 4⟫ * b1 < ⟪x 0 - x 4, x 0 - x 4⟫ * (a1 + c1 - 1))
    (W126 : 2 * ⟪x 3 - x 4, x 3 - x 4⟫ * ((1 - c1) * b2 + (g - 1) * b1) <
      ⟪x 0 - x 4, x 0 - x 4⟫ * ((1 - c1) * a2 + (g - 1) * a1))
    (W7 : ⟪x 0 - x 4, x 0 - x 4⟫ * a2 < 2 * ⟪x 3 - x 4, x 3 - x 4⟫ * (b2 + g - 1))
    (W5a : 2 * ⟪x 3 - x 4, x 3 - x 4⟫ * (q - 1) < ⟪x 0 - x 4, x 0 - x 4⟫ * p)
    (W5b : ⟪x 0 - x 4, x 0 - x 4⟫ * (p - 1) < 2 * ⟪x 3 - x 4, x 3 - x 4⟫ * q)
    (W012 : 0 < 2 * ⟪x 3 - x 4, x 3 - x 4⟫ * (c1 * b2 - g * b1) +
      ⟪x 0 - x 4, x 0 - x 4⟫ * (g * (a1 - 1) - c1 * (a2 - 1)))
    (W123 : 0 < 2 * ⟪x 3 - x 4, x 3 - x 4⟫ * (c1 * b2 + g - c1 - g * b1) +
      ⟪x 0 - x 4, x 0 - x 4⟫ * (g * a1 - c1 * a2)) :
    Gen.AnyFaceChord F := by
  refine ⟨3, ?_⟩
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  have h3' := h3
  obtain ⟨h03, h06, h36⟩ := h3
  have hv := k0fc_hv_all (x := x) a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have hx5' : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    rw [hx5]; simp
  have hc1 := k0fc_coefC F 1 a1 b1 c1 hx1 (by decide)
  have hg := k0fc_coefC F 2 a2 b2 g hx2 (by decide)
  have ha1 := k0fc_coefA F 1 a1 b1 c1 hx1 (by decide)
  have hb1 := k0fc_coefB F 1 a1 b1 c1 hx1 (by decide)
  have ha2 := k0fc_coefA F 2 a2 b2 g hx2 (by decide)
  have hb2 := k0fc_coefB F 2 a2 b2 g hx2 (by decide)
  have hp := k0fc_coefA F 5 p q 0 hx5' (by decide)
  have hq := k0fc_coefB F 5 p q 0 hx5' (by decide)
  have hφ := F.neg 3 6 (by decide)
  have hf1 : F.f 3 (x 1) = c1 * F.f 3 (x 6) := by
    have := k0fc_f_lin F 3 1 a1 b1 c1 hx1
    rw [F.zero 3 0 (by decide), F.zero 3 3 (by decide), F.zero 3 4 (by decide)] at this
    linarith
  have hf2 : F.f 3 (x 2) = g * F.f 3 (x 6) := by
    have := k0fc_f_lin F 3 2 a2 b2 g hx2
    rw [F.zero 3 0 (by decide), F.zero 3 3 (by decide), F.zero 3 4 (by decide)] at this
    linarith
  set α := ⟪x 0 - x 4, x 0 - x 4⟫ with hαd
  set β := ⟪x 3 - x 4, x 3 - x 4⟫ with hβd
  set u : ℝ³ := (x 0 - x 4) + (α / (2 * β)) • (x 3 - x 4) with hu
  have hN0 : ⟪F.N 3, x 0 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 4 (by decide)]; simp
  have hN3 : ⟪F.N 3, x 3 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 3 (by decide), F.zero 3 4 (by decide)]; simp
  have hN6 : ⟪F.N 3, x 6 - x 4⟫ = F.f 3 (x 6) := by
    rw [F.inner_sub, F.zero 3 4 (by decide)]; simp
  obtain ⟨c, hc⟩ : ∃ c, c = ⟪x 4, u⟫ := ⟨_, rfl⟩
  have dq : ∀ w : Fin 7, ⟪x w, u⟫ = c + α * (k0fc_cA a1 a2 p w + k0fc_cB b1 b2 q w / 2) := by
    intro w
    rw [hc]; exact k0fc_depth_eq _ _ _ hv h3' hβ w
  have d0 : ⟪x 0, u⟫ = c + α * 1 := by simpa [k0fc_cA, k0fc_cB] using dq 0
  have d1 : ⟪x 1, u⟫ = c + α * (a1 + b1 / 2) := by simpa [k0fc_cA, k0fc_cB] using dq 1
  have d2 : ⟪x 2, u⟫ = c + α * (a2 + b2 / 2) := by simpa [k0fc_cA, k0fc_cB] using dq 2
  have d3 : ⟪x 3, u⟫ = c + α * (1 / 2) := by simpa [k0fc_cA, k0fc_cB] using dq 3
  have key : ∀ P Q R : Fin 7,
      2 * β * ((k0fc_cB b1 b2 q Q - k0fc_cB b1 b2 q P) * (k0fc_cC c1 g R - k0fc_cC c1 g P)
        - (k0fc_cC c1 g Q - k0fc_cC c1 g P) * (k0fc_cB b1 b2 q R - k0fc_cB b1 b2 q P))
      - α * ((k0fc_cA a1 a2 p Q - k0fc_cA a1 a2 p P) * (k0fc_cC c1 g R - k0fc_cC c1 g P)
        - (k0fc_cC c1 g Q - k0fc_cC c1 g P) * (k0fc_cA a1 a2 p R - k0fc_cA a1 a2 p P)) < 0 →
      0 < (-det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4)) * det3 (x Q - x P) (x R - x P) u := by
    intro P Q R h
    exact k0fc_tri_pos _ _ _ hv α β hβ hD P Q R h
  have hfun : (fun i => ⟪x (k0fc_rimR1 i), u⟫) = k0fc_v4 (⟪x 0, u⟫) (⟪x 1, u⟫) (⟪x 2, u⟫) (⟪x 3, u⟫) := by
    funext i; rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;> rfl
  have hpr1 := mul_pos hα hc1
  have hpr2 := mul_pos hβ hc1
  have hpr3 := mul_pos hα hg
  have hpr4 := mul_pos hβ hg
  refine ⟨u, 4, inferInstance, k0fc_rimR1, 3, 2, -det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4), ?_, by decide,
    by decide, by decide, neg_ne_zero.mpr hD, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩
  · rw [hu, inner_add_right, real_inner_smul_right, hN0, hN3]; simp
  · intro i j h1 h2
    rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;> rcases k0fc_zcases4 j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl h1
      | exact absurd (by decide) h2
      | (refine key _ _ _ ?_; simp [k0fc_rimR1, k0fc_cA, k0fc_cB, k0fc_cC]; linarith)
  · intro q' hqS hqr i
    have h6 : q' = 6 := by
      fin_cases q' <;> first
        | rfl
        | exact absurd (by decide) hqS
        | exact (hqr 0 rfl).elim
        | exact (hqr 1 rfl).elim
        | exact (hqr 2 rfl).elim
        | exact (hqr 3 rfl).elim
    subst h6
    rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;>
      (refine key _ _ _ ?_; simp [k0fc_rimR1, k0fc_cA, k0fc_cB, k0fc_cC]; linarith)
  · intro q' hqS hqr
    have h45 : q' = 4 ∨ q' = 5 := by
      fin_cases q' <;> first
        | exact Or.inl rfl
        | exact Or.inr rfl
        | exact absurd hqS (by decide)
        | exact (hqr 0 rfl).elim
        | exact (hqr 1 rfl).elim
        | exact (hqr 2 rfl).elim
        | exact (hqr 3 rfl).elim
    obtain ⟨m4, m5⟩ := k0fc_mid_pair a1 b1 c1 a2 b2 g p q α β hv hβ hα hpq W5a W5b
    rcases h45 with rfl | rfl
    · exact m4
    · exact m5
  · rw [hfun]
    exact k0fc_inj4 _ _ _ _
      (by rw [d0, d1]; exact (k0fc_dlt hα (by linarith : (1 : ℝ) < a1 + b1 / 2)).ne)
      (by rw [d0, d2]; exact k0fc_dne hα (Ne.symm hD2b))
      (by rw [d0, d3]; exact (k0fc_dlt hα (by norm_num : (1 / 2 : ℝ) < 1)).ne')
      (by rw [d1, d2]; exact k0fc_dne hα (Ne.symm hD2a))
      (by rw [d1, d3]; exact (k0fc_dlt hα (by linarith : (1 / 2 : ℝ) < a1 + b1 / 2)).ne')
      (by rw [d2, d3]; exact k0fc_dne hα hD2c)
  · left
    show StrictUnimodal (fun i => ⟪x (k0fc_rimR1 i), u⟫)
    rw [hfun]
    exact k0fc_su4 _ _ _ _
      (by rw [d3, d0]; exact k0fc_dlt hα (by norm_num))
      (by rw [d0, d1]; exact k0fc_dlt hα (by linarith))
      (by rw [d1, d2]; exact k0fc_dne hα (Ne.symm hD2a))
      (by rw [d2, d3]; exact k0fc_dne hα hD2c)
  · intro m hmw hmS
    rcases k0fc_zcases4 m with rfl | rfl | rfl | rfl
    · exact absurd (by decide) hmS
    · show F.f 3 (x 2) < F.f 3 (x 1)
      rw [hf1, hf2]; nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hfar) hφ]
    · exact absurd rfl hmw
    · exact absurd (by decide) hmS
  · left
    show ⟪F.N 3, cross (x 0 - x 3) (x 2 - x 3)⟫ ≠ 0
    have e1 : x 0 - x 3 = (x 0 - x 4) - (x 3 - x 4) := by abel
    have e2 : x 2 - x 3 = a2 • (x 0 - x 4) + (b2 - 1) • (x 3 - x 4) + g • (x 6 - x 4) := by
      rw [show x 2 - x 3 = (x 2 - x 4) - (x 3 - x 4) by abel, hx2]; module
    rw [e1, e2]
    exact k0fc_hoff_lem _ _ _ _ h03 h06 h36 hN0 hN3 (by rw [hN6]; exact hφ.ne) hα.ne' hβ.ne' _ _ _
      (by intro h; apply hoff; linarith)


def k0fc_rimR2 : ZMod 5 → Fin 7 := ![0, 1, 2, 6, 3]

set_option maxHeartbeats 1000000 in
theorem k0fcG1_R2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x)
    (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hpq : 1 < p + q)
    (hfar : c1 < g) (hfar6 : 1 < g)
    (hD1 : 1 < a1 + b1 / 2)
    (hD2a : a2 + b2 / 2 ≠ a1 + b1 / 2) (hD2b : a2 + b2 / 2 ≠ 1) (hD2c : a2 + b2 / 2 ≠ 1 / 2)
    (hoff : a2 + b2 ≠ 1)
    (W016 : 2 * ⟪x 3 - x 4, x 3 - x 4⟫ * b1 < ⟪x 0 - x 4, x 0 - x 4⟫ * (a1 + c1 - 1))
    (W126 : 2 * ⟪x 3 - x 4, x 3 - x 4⟫ * ((1 - c1) * b2 + (g - 1) * b1) <
      ⟪x 0 - x 4, x 0 - x 4⟫ * ((1 - c1) * a2 + (g - 1) * a1))
    (W7r : 2 * ⟪x 3 - x 4, x 3 - x 4⟫ * (b2 + g - 1) < ⟪x 0 - x 4, x 0 - x 4⟫ * a2)
    (W026 : 2 * ⟪x 3 - x 4, x 3 - x 4⟫ * b2 < ⟪x 0 - x 4, x 0 - x 4⟫ * (a2 + g - 1))
    (W136 : 2 * ⟪x 3 - x 4, x 3 - x 4⟫ * (b1 + c1 - 1) < ⟪x 0 - x 4, x 0 - x 4⟫ * a1)
    (W5a : 2 * ⟪x 3 - x 4, x 3 - x 4⟫ * (q - 1) < ⟪x 0 - x 4, x 0 - x 4⟫ * p)
    (W5b : ⟪x 0 - x 4, x 0 - x 4⟫ * (p - 1) < 2 * ⟪x 3 - x 4, x 3 - x 4⟫ * q)
    (W012 : 0 < 2 * ⟪x 3 - x 4, x 3 - x 4⟫ * (c1 * b2 - g * b1) +
      ⟪x 0 - x 4, x 0 - x 4⟫ * (g * (a1 - 1) - c1 * (a2 - 1)))
    (W123 : 0 < 2 * ⟪x 3 - x 4, x 3 - x 4⟫ * (c1 * b2 + g - c1 - g * b1) +
      ⟪x 0 - x 4, x 0 - x 4⟫ * (g * a1 - c1 * a2)) :
    Gen.AnyFaceChord F := by
  refine ⟨3, ?_⟩
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  have h3' := h3
  obtain ⟨h03, h06, h36⟩ := h3
  have hv := k0fc_hv_all (x := x) a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have hx5' : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    rw [hx5]; simp
  have hc1 := k0fc_coefC F 1 a1 b1 c1 hx1 (by decide)
  have hg := k0fc_coefC F 2 a2 b2 g hx2 (by decide)
  have ha1 := k0fc_coefA F 1 a1 b1 c1 hx1 (by decide)
  have hb1 := k0fc_coefB F 1 a1 b1 c1 hx1 (by decide)
  have ha2 := k0fc_coefA F 2 a2 b2 g hx2 (by decide)
  have hb2 := k0fc_coefB F 2 a2 b2 g hx2 (by decide)
  have hp := k0fc_coefA F 5 p q 0 hx5' (by decide)
  have hq := k0fc_coefB F 5 p q 0 hx5' (by decide)
  have hφ := F.neg 3 6 (by decide)
  have hf1 : F.f 3 (x 1) = c1 * F.f 3 (x 6) := by
    have := k0fc_f_lin F 3 1 a1 b1 c1 hx1
    rw [F.zero 3 0 (by decide), F.zero 3 3 (by decide), F.zero 3 4 (by decide)] at this
    linarith
  have hf2 : F.f 3 (x 2) = g * F.f 3 (x 6) := by
    have := k0fc_f_lin F 3 2 a2 b2 g hx2
    rw [F.zero 3 0 (by decide), F.zero 3 3 (by decide), F.zero 3 4 (by decide)] at this
    linarith
  set α := ⟪x 0 - x 4, x 0 - x 4⟫ with hαd
  set β := ⟪x 3 - x 4, x 3 - x 4⟫ with hβd
  set u : ℝ³ := (x 0 - x 4) + (α / (2 * β)) • (x 3 - x 4) with hu
  have hN0 : ⟪F.N 3, x 0 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 4 (by decide)]; simp
  have hN3 : ⟪F.N 3, x 3 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 3 (by decide), F.zero 3 4 (by decide)]; simp
  have hN6 : ⟪F.N 3, x 6 - x 4⟫ = F.f 3 (x 6) := by
    rw [F.inner_sub, F.zero 3 4 (by decide)]; simp
  obtain ⟨c, hc⟩ : ∃ c, c = ⟪x 4, u⟫ := ⟨_, rfl⟩
  have dq : ∀ w : Fin 7, ⟪x w, u⟫ = c + α * (k0fc_cA a1 a2 p w + k0fc_cB b1 b2 q w / 2) := by
    intro w
    rw [hc]; exact k0fc_depth_eq _ _ _ hv h3' hβ w
  have d0 : ⟪x 0, u⟫ = c + α * 1 := by simpa [k0fc_cA, k0fc_cB] using dq 0
  have d1 : ⟪x 1, u⟫ = c + α * (a1 + b1 / 2) := by simpa [k0fc_cA, k0fc_cB] using dq 1
  have d2 : ⟪x 2, u⟫ = c + α * (a2 + b2 / 2) := by simpa [k0fc_cA, k0fc_cB] using dq 2
  have d3 : ⟪x 3, u⟫ = c + α * (1 / 2) := by simpa [k0fc_cA, k0fc_cB] using dq 3
  have d6 : ⟪x 6, u⟫ = c + α * 0 := by simpa [k0fc_cA, k0fc_cB] using dq 6
  have key : ∀ P Q R : Fin 7,
      2 * β * ((k0fc_cB b1 b2 q Q - k0fc_cB b1 b2 q P) * (k0fc_cC c1 g R - k0fc_cC c1 g P)
        - (k0fc_cC c1 g Q - k0fc_cC c1 g P) * (k0fc_cB b1 b2 q R - k0fc_cB b1 b2 q P))
      - α * ((k0fc_cA a1 a2 p Q - k0fc_cA a1 a2 p P) * (k0fc_cC c1 g R - k0fc_cC c1 g P)
        - (k0fc_cC c1 g Q - k0fc_cC c1 g P) * (k0fc_cA a1 a2 p R - k0fc_cA a1 a2 p P)) < 0 →
      0 < (-det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4)) * det3 (x Q - x P) (x R - x P) u := by
    intro P Q R h
    exact k0fc_tri_pos _ _ _ hv α β hβ hD P Q R h
  have hfun : (fun i => ⟪x (k0fc_rimR2 i), u⟫) =
      k0fc_v5 (⟪x 0, u⟫) (⟪x 1, u⟫) (⟪x 2, u⟫) (⟪x 6, u⟫) (⟪x 3, u⟫) := by
    funext i; rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hD2pos : 0 < a2 + b2 / 2 := by linarith
  have hpr1 := mul_pos hα hc1
  have hpr2 := mul_pos hβ hc1
  have hpr3 := mul_pos hα hg
  have hpr4 := mul_pos hβ hg
  have hpr5 := mul_pos hα ha2
  have hpr6 := mul_pos hβ ha2
  have hpr7 := mul_pos hα hb2
  have hpr8 := mul_pos hβ hb2
  have hpr9 := mul_pos hα ha1
  have hpr10 := mul_pos hβ ha1
  refine ⟨u, 5, inferInstance, k0fc_rimR2, 4, 2, -det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4), ?_, by decide,
    by decide, by decide, neg_ne_zero.mpr hD, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩
  · rw [hu, inner_add_right, real_inner_smul_right, hN0, hN3]; simp
  · intro i j h1 h2
    rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl <;> rcases k0fc_zcases5 j with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl h1
      | exact absurd (by decide) h2
      | (refine key _ _ _ ?_; simp [k0fc_rimR2, k0fc_cA, k0fc_cB, k0fc_cC]; linarith)
  · intro q' hqS hqr i
    exfalso
    fin_cases q' <;> first
      | exact absurd (by decide) hqS
      | exact (hqr 0 rfl).elim
      | exact (hqr 1 rfl).elim
      | exact (hqr 2 rfl).elim
      | exact (hqr 3 rfl).elim
  · intro q' hqS hqr
    have h45 : q' = 4 ∨ q' = 5 := by
      fin_cases q' <;> first
        | exact Or.inl rfl
        | exact Or.inr rfl
        | exact absurd hqS (by decide)
        | exact (hqr 0 rfl).elim
        | exact (hqr 1 rfl).elim
        | exact (hqr 2 rfl).elim
        | exact (hqr 3 rfl).elim
        | exact (hqr 4 rfl).elim
    obtain ⟨m4, m5⟩ := k0fc_mid_pair a1 b1 c1 a2 b2 g p q α β hv hβ hα hpq W5a W5b
    rcases h45 with rfl | rfl
    · exact m4
    · exact m5
  · rw [hfun]
    have hD2n : a2 + b2 / 2 ≠ 0 := hD2pos.ne'
    exact k0fc_inj5 _ _ _ _ _
      (by rw [d0, d1]; exact (k0fc_dlt hα (by linarith : (1 : ℝ) < a1 + b1 / 2)).ne)
      (by rw [d0, d2]; exact k0fc_dne hα (Ne.symm hD2b))
      (by rw [d0, d6]; exact (k0fc_dlt hα (by norm_num : (0 : ℝ) < 1)).ne')
      (by rw [d0, d3]; exact (k0fc_dlt hα (by norm_num : (1 / 2 : ℝ) < 1)).ne')
      (by rw [d1, d2]; exact k0fc_dne hα (Ne.symm hD2a))
      (by rw [d1, d6]; exact (k0fc_dlt hα (by linarith : (0 : ℝ) < a1 + b1 / 2)).ne')
      (by rw [d1, d3]; exact (k0fc_dlt hα (by linarith : (1 / 2 : ℝ) < a1 + b1 / 2)).ne')
      (by rw [d2, d6]; exact k0fc_dne hα hD2n)
      (by rw [d2, d3]; exact k0fc_dne hα hD2c)
      (by rw [d6, d3]; exact (k0fc_dlt hα (by norm_num : (0 : ℝ) < 1 / 2)).ne)
  · left
    show StrictUnimodal (fun i => ⟪x (k0fc_rimR2 i), u⟫)
    rw [hfun]
    have hD2n : a2 + b2 / 2 ≠ 0 := hD2pos.ne'
    exact k0fc_su5 _ _ _ _ _
      (by rw [d3, d0]; exact k0fc_dlt hα (by norm_num))
      (by rw [d0, d1]; exact k0fc_dlt hα (by linarith))
      (by rw [d6, d3]; exact k0fc_dlt hα (by norm_num))
      (by rw [d1, d2]; exact k0fc_dne hα (Ne.symm hD2a))
      (by rw [d2, d6]; exact k0fc_dne hα hD2n)
  · intro m hmw hmS
    rcases k0fc_zcases5 m with rfl | rfl | rfl | rfl | rfl
    · exact absurd (by decide) hmS
    · show F.f 3 (x 2) < F.f 3 (x 1)
      rw [hf1, hf2]; nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hfar) hφ]
    · exact absurd rfl hmw
    · show F.f 3 (x 2) < F.f 3 (x 6)
      rw [hf2]; nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hfar6) hφ]
    · exact absurd (by decide) hmS
  · left
    show ⟪F.N 3, cross (x 0 - x 3) (x 2 - x 3)⟫ ≠ 0
    have e1 : x 0 - x 3 = (x 0 - x 4) - (x 3 - x 4) := by abel
    have e2 : x 2 - x 3 = a2 • (x 0 - x 4) + (b2 - 1) • (x 3 - x 4) + g • (x 6 - x 4) := by
      rw [show x 2 - x 3 = (x 2 - x 4) - (x 3 - x 4) by abel, hx2]; module
    rw [e1, e2]
    exact k0fc_hoff_lem _ _ _ _ h03 h06 h36 hN0 hN3 (by rw [hN6]; exact hφ.ne) hα.ne' hβ.ne' _ _ _
      (by intro h; apply hoff; linarith)


end Minimality.T24.K0fc
