module

public import Minimality.Type24OffOB1K0G1Tie
public import Minimality.Type24OffOB1K0R4Window

/-!
# Type24OffOB1K0G1Face7

K0 G1 g = 1 residue: facet-7 face-chord letters k0g1_L36 (rim 0 5 3 6 1, chord 3-6, e > 0) and k0g1_L23 (rim 0 1 2 3 4, chord 2-3, e < 0) on the view (x5 - x4) + e (x6 - x3); identities k0g1_H61, k0g1_W1, k0g1_hoff36; small-e choice k0g1_small; assembly k0G1_g1_res with tie strata hT1..hT3 as hypotheses.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.T24.K0fc

namespace Minimality.T24.K0fc

attribute [local simp] k0fc_z5m k0fc_z5a k0fc_z5b k0fc_z5c k0fc_z5d k0fc_z5e k0fc_z5f k0fc_z5g k0fc_z5h k0fc_z5i k0fc_z5j

/-! ### Identities (spec targets 1) -/

/-- `F0_6 = mu * H61` at `g = 1`, `a2 = mu p`, `b2 = mu q`. -/
theorem k0g1_H61 (a1 b1 c1 a2 b2 g p q mu : ℝ) (h2a : a2 = mu * p) (h2b : b2 = mu * q) (hg : g = 1) :
    mu * (q * (a1 + c1 - 1) - b1 * p) = a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2 := by
  subst h2a h2b hg; ring

theorem k0g1_hoff36 {A B C p q : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C) (hp : 0 < p)
    (hwall : C * q ≤ A * p) : A * B * p + A * C * p ≠ B * C * q := by
  have e : A * B * p + A * C * p - B * C * q = A * C * p + B * (A * p - C * q) := by ring
  have h1 : 0 < A * C * p := by positivity
  have h2 : 0 ≤ B * (A * p - C * q) := mul_nonneg hB (by linarith)
  intro h; linarith

theorem k0g1f_oblX2 {x : Fin 7 → ℝ³} (hD : det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ≠ 0)
    (a1 b1 c1 a2 b2 g : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (v : Fin 7) (A B C : ℝ)
    (hv : x v - x 4 = A • (x 0 - x 4) + B • (x 3 - x 4) + C • (x 6 - x 4)) :
    oblX2 x v = k0ws_cd (1 - a1) (-b1) (-c1) (A - a1) (B - b1) (C - c1) (-a1) (-b1) (1 - c1) /
        k0ws_cd (1 - a1) (-b1) (-c1) (a2 - a1) (b2 - b1) (g - c1) (-a1) (-b1) (1 - c1) := by
  have hvx : x v - x 1 = (A - a1) • (x 0 - x 4) + (B - b1) • (x 3 - x 4) + (C - c1) • (x 6 - x 4) := by
    rw [show x v - x 1 = (x v - x 4) - (x 1 - x 4) by abel, hv, hx1]; module
  have h2 : x 2 - x 1 = (a2 - a1) • (x 0 - x 4) + (b2 - b1) • (x 3 - x 4) + (g - c1) • (x 6 - x 4) := by
    rw [show x 2 - x 1 = (x 2 - x 4) - (x 1 - x 4) by abel, hx2, hx1]; module
  have h6 : x 6 - x 1 = (-a1) • (x 0 - x 4) + (-b1) • (x 3 - x 4) + (1 - c1) • (x 6 - x 4) := by
    rw [show x 6 - x 1 = (x 6 - x 4) - (x 1 - x 4) by abel, hx1]; module
  have h0 : x 0 - x 1 = (1 - a1) • (x 0 - x 4) + (-b1) • (x 3 - x 4) + (-c1) • (x 6 - x 4) := by
    rw [show x 0 - x 1 = (x 0 - x 4) - (x 1 - x 4) by abel, hx1]; module
  simp only [oblX2, det24, k0ws_vol3]
  rw [hvx, h2, h6, h0, k0ws_det3_coord, k0ws_det3_coord, mul_div_mul_left _ _ hD]

theorem k0g1_W1_eq {x : Fin 7 → ℝ³} (hD : det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ≠ 0)
    {a1 b1 c1 p q mu : ℝ}
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = (mu * p) • (x 0 - x 4) + (mu * q) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4))
    (hmu : 0 < mu) (hH : 0 < q * (a1 + c1 - 1) - b1 * p) :
    oblX0 x 3 * (q * (a1 + c1 - 1) - b1 * p) = a1 * q - b1 * p - c1 * p + p ∧
    (oblX2 x 3 + oblX6 x 3 - 1) * (q * (a1 + c1 - 1) - b1 * p) = p * (b1 + c1) + q * (1 - a1) := by
  have hv3 : x 3 - x 4 = (0 : ℝ) • (x 0 - x 4) + (1 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    simp
  have o := k0ws_obl_gen hD a1 b1 c1 (mu * p) (mu * q) 1 hx1 hx2 3 0 1 0 hv3
  have o2 := k0g1f_oblX2 hD a1 b1 c1 (mu * p) (mu * q) 1 hx1 hx2 3 0 1 0 hv3
  have hden : k0ws_cd (1 - a1) (-b1) (-c1) (mu * p - a1) (mu * q - b1) (1 - c1) (-a1) (-b1) (1 - c1)
      = -(mu * (q * (a1 + c1 - 1) - b1 * p)) := by
    simp only [k0ws_cd]; ring
  have hden' : k0ws_cd (1 - a1) (-b1) (-c1) (mu * p - a1) (mu * q - b1) (1 - c1) (-a1) (-b1) (1 - c1) ≠ 0 := by
    rw [hden]; exact (neg_neg_of_pos (mul_pos hmu hH)).ne
  refine ⟨?_, ?_⟩
  · rw [o.1, div_mul_eq_mul_div, div_eq_iff hden']
    simp only [k0ws_cd]; ring
  · rw [o2, o.2, ← add_div, div_sub_one hden', div_mul_eq_mul_div, div_eq_iff hden']
    simp only [k0ws_cd]; ring

theorem k0g1_W1 {x : Fin 7 → ℝ³} (hD : det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ≠ 0)
    {a1 b1 c1 p q mu : ℝ}
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = (mu * p) • (x 0 - x 4) + (mu * q) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4))
    (hmu : 0 < mu) (hH : 0 < q * (a1 + c1 - 1) - b1 * p)
    (hK : 0 < a1 * q - b1 * p - c1 * p + p) (hom : 0 < omega3 x) :
    0 < p * (b1 + c1) + q * (1 - a1) := by
  obtain ⟨e0, e1⟩ := k0g1_W1_eq hD hx1 hx2 hmu hH
  have h0 : 0 < oblX0 x 3 := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.2 hc) hH.le]
  have h1 : 0 < oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3 at hom
    exact (div_pos_iff_of_pos_right h0).1 hom
  rw [← e1]; exact mul_pos h1 hH

/-! ### Shared facts -/

theorem k0g1f_facts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {a1 b1 c1 p q mu : ℝ}
    (h1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (h5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (h2 : x 2 - x 4 = mu • (x 5 - x 4) + (x 6 - x 4)) :
    0 < a1 ∧ 0 < b1 ∧ 0 < c1 ∧ 0 < p ∧ 0 < q ∧ 0 < mu ∧ 1 < p + q ∧
    0 < a1 * q - b1 * p - c1 * p + p ∧ 0 < a1 * q - b1 * p ∧ 0 < q * (a1 + c1 - 1) - b1 * p ∧
    F.f 7 (x 4) < 0 ∧ F.f 7 (x 0) < F.f 7 (x 4) ∧ F.f 7 (x 5) = F.f 7 (x 4) ∧
    p * F.f 7 (x 0) = F.f 7 (x 4) * (p + q) ∧
    p * (F.f 7 (x 1) - F.f 7 (x 0)) = -F.f 7 (x 4) * (p * (b1 + c1) + q * (1 - a1)) := by
  have hx2 : x 2 - x 4 = (mu * p) • (x 0 - x 4) + (mu * q) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4) := by
    rw [h2, h5]; module
  have hx5' : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    rw [h5]; simp
  obtain ⟨ha1, hb1, hc1, hma, hmb, -, hp, hq⟩ := k0vb_pos F a1 b1 c1 (mu * p) (mu * q) 1 p q h1 hx2 h5
  have hmu : 0 < mu := (mul_pos_iff_of_pos_right hp).1 hma
  obtain ⟨-, hF06, -, -, hF54, -, -⟩ := k0ws_fac F a1 b1 c1 (mu * p) (mu * q) 1 p q h1 hx2 h5
  have hpq : 1 < p + q := by
    have := k0fc_f_lin F 6 5 p q 0 hx5'
    rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at this
    have ha := F.neg 6 4 (by decide)
    have hb := F.neg 6 0 (by decide)
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.mpr ha.le) (sub_nonneg.mpr hc), mul_pos hp (neg_pos.mpr hb)]
  have hφ4 := F.neg 7 4 (by decide)
  have hl7 := k0fc_f_lin F 7 2 (mu * p) (mu * q) 1 hx2
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at hl7
  have hrel : p * F.f 7 (x 0) = F.f 7 (x 4) * (p + q) := by
    have : mu * (p * F.f 7 (x 0)) = mu * (F.f 7 (x 4) * (p + q)) := by linear_combination (-1) * hl7
    exact mul_left_cancel₀ hmu.ne' this
  have hf5 : F.f 7 (x 5) = F.f 7 (x 4) := by
    have := k0fc_f_lin F 7 5 p q 0 hx5'
    rw [F.zero 7 3 (by decide)] at this
    linarith
  have hφ04 : F.f 7 (x 0) < F.f 7 (x 4) := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos hq (neg_pos.2 hφ4), mul_nonneg hp.le (sub_nonneg.2 hc)]
  have hl1 := k0fc_f_lin F 7 1 a1 b1 c1 h1
  rw [F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at hl1
  have e1 : p * F.f 7 (x 1) = F.f 7 (x 4) * (a1 * q - b1 * p - c1 * p + p) := by
    linear_combination p * hl1 + a1 * hrel
  have hf1 : p * (F.f 7 (x 1) - F.f 7 (x 0)) = -F.f 7 (x 4) * (p * (b1 + c1) + q * (1 - a1)) := by
    linear_combination p * hl1 + (a1 - 1) * hrel
  have hK : 0 < a1 * q - b1 * p - c1 * p + p :=
    k0ws_key hp (F.neg 7 1 (by decide)) hφ4 (by rw [e1]; ring)
  have hKB : 0 < a1 * q - b1 * p := by
    have : 0 < mu * (a1 * q - b1 * p) := by linarith [hF54]
    exact (mul_pos_iff_of_pos_left hmu).1 this
  have hH : 0 < q * (a1 + c1 - 1) - b1 * p := by
    have := k0g1_H61 a1 b1 c1 (mu * p) (mu * q) 1 p q mu rfl rfl rfl
    have h' : 0 < mu * (q * (a1 + c1 - 1) - b1 * p) := by rw [this]; exact hF06
    exact (mul_pos_iff_of_pos_left hmu).1 h'
  exact ⟨ha1, hb1, hc1, hp, hq, hmu, hpq, hK, hKB, hH, hφ4, hφ04, hf5, hrel, hf1⟩

/-! ### Orientation, unimodality, hoff helpers -/

def k0g1f_W (cA cB cC : Fin 7 → ℝ) (U0 U1 U2 : ℝ) (P Q R : Fin 7) : ℝ :=
  ((cA Q - cA P) * (cB R - cB P) - (cB Q - cB P) * (cA R - cA P)) * U2
  - ((cA Q - cA P) * (cC R - cC P) - (cC Q - cC P) * (cA R - cA P)) * U1
  + ((cB Q - cB P) * (cC R - cC P) - (cC Q - cC P) * (cB R - cB P)) * U0

theorem k0g1f_tri {x : Fin 7 → ℝ³} (cA cB cC : Fin 7 → ℝ)
    (hv : ∀ i, x i - x 4 = cA i • (x 0 - x 4) + cB i • (x 3 - x 4) + cC i • (x 6 - x 4))
    (U0 U1 U2 : ℝ) (u : ℝ³)
    (hu : u = U0 • (x 0 - x 4) + U1 • (x 3 - x 4) + U2 • (x 6 - x 4)) (P Q R : Fin 7) :
    det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) * det3 (x Q - x P) (x R - x P) u =
      det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) * det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) *
        k0g1f_W cA cB cC U0 U1 U2 P Q R := by
  have key : ∀ q p : Fin 7, x q - x p = (cA q - cA p) • (x 0 - x 4) + (cB q - cB p) • (x 3 - x 4)
      + (cC q - cC p) • (x 6 - x 4) := by
    intro q p
    rw [show x q - x p = (x q - x 4) - (x p - x 4) by abel, hv q, hv p]
    module
  rw [key Q P, key R P, hu, k0r4m_det_u]
  unfold k0g1f_W; ring

theorem k0g1f_tri_pos {x : Fin 7 → ℝ³} (cA cB cC : Fin 7 → ℝ)
    (hv : ∀ i, x i - x 4 = cA i • (x 0 - x 4) + cB i • (x 3 - x 4) + cC i • (x 6 - x 4))
    (hD : det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ≠ 0)
    (U0 U1 U2 : ℝ) (u : ℝ³)
    (hu : u = U0 • (x 0 - x 4) + U1 • (x 3 - x 4) + U2 • (x 6 - x 4)) (P Q R : Fin 7)
    (h : 0 < k0g1f_W cA cB cC U0 U1 U2 P Q R) :
    0 < det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) * det3 (x Q - x P) (x R - x P) u := by
  rw [k0g1f_tri cA cB cC hv U0 U1 U2 u hu P Q R]
  exact mul_pos (mul_self_pos.mpr hD) h

theorem k0g1f_tri_neg {x : Fin 7 → ℝ³} (cA cB cC : Fin 7 → ℝ)
    (hv : ∀ i, x i - x 4 = cA i • (x 0 - x 4) + cB i • (x 3 - x 4) + cC i • (x 6 - x 4))
    (hD : det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ≠ 0)
    (U0 U1 U2 : ℝ) (u : ℝ³)
    (hu : u = U0 • (x 0 - x 4) + U1 • (x 3 - x 4) + U2 • (x 6 - x 4)) (P Q R : Fin 7)
    (h : k0g1f_W cA cB cC U0 U1 U2 P Q R < 0) :
    0 < -det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) * det3 (x Q - x P) (x R - x P) u := by
  rw [neg_mul, k0g1f_tri cA cB cC hv U0 U1 U2 u hu P Q R]
  have := mul_pos (mul_self_pos.mpr hD) (neg_pos.mpr h)
  linarith

theorem k0g1f_hoff_gen (N e0 e3 e6 : ℝ³) (h03 : ⟪e0, e3⟫ = 0) (h06 : ⟪e0, e6⟫ = 0)
    (h36 : ⟪e3, e6⟫ = 0) (u0 u1 u2 v0 v1 v2 : ℝ) :
    det3 e0 e3 e6 * ⟪N, cross (u0 • e0 + u1 • e3 + u2 • e6) (v0 • e0 + v1 • e3 + v2 • e6)⟫ =
      ⟪N, e0⟫ * (⟪e3, e3⟫ * ⟪e6, e6⟫) * (u1 * v2 - u2 * v1)
      + ⟪N, e3⟫ * (⟪e0, e0⟫ * ⟪e6, e6⟫) * (u2 * v0 - u0 * v2)
      + ⟪N, e6⟫ * (⟪e0, e0⟫ * ⟪e3, e3⟫) * (u0 * v1 - u1 * v0) := by
  rw [k0fc_sum_expand]
  have h30 : ⟪e3, e0⟫ = 0 := by rw [real_inner_comm]; exact h03
  have h60 : ⟪e6, e0⟫ = 0 := by rw [real_inner_comm]; exact h06
  have h63 : ⟪e6, e3⟫ = 0 := by rw [real_inner_comm]; exact h36
  rw [k0fc_lagrange, k0fc_lagrange, k0fc_lagrange]
  simp only [inner_add_right, real_inner_smul_right, h03, h06, h36, h30, h60, h63]
  ring

/-- Five-cycle strict unimodality, minimum at index 3. -/
theorem k0g1f_su5a (z0 z1 z2 z3 z4 : ℝ) (h32 : z3 < z2) (h21 : z2 < z1) (h34 : z3 < z4)
    (h30 : z3 < z0) (hv : z4 < z0 ∨ z1 < z0) (h01 : z0 ≠ z1) (h40 : z4 ≠ z0) :
    StrictUnimodal (k0fc_v5 z0 z1 z2 z3 z4) := by
  refine ⟨?_, ?_⟩
  · intro i; rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl
    · simpa using h01
    · simpa using h21.ne'
    · simpa using h32.ne'
    · simpa using h34.ne
    · simpa using h40
  · rw [Finset.card_eq_one]
    rcases lt_or_gt_of_ne h01 with a | a <;> rcases lt_or_gt_of_ne h40 with b | b
    · refine ⟨1, ?_⟩
      ext i; rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl <;> simp <;>
        first | (constructor <;> linarith) | (refine iff_of_false ?_ (by decide); rintro ⟨h1, h2⟩; linarith)
    · exfalso; rcases hv with h | h <;> linarith
    · refine ⟨0, ?_⟩
      ext i; rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl <;> simp <;>
        first | (constructor <;> linarith) | (refine iff_of_false ?_ (by decide); rintro ⟨h1, h2⟩; linarith)
    · refine ⟨4, ?_⟩
      ext i; rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl <;> simp <;>
        first | (constructor <;> linarith) | (refine iff_of_false ?_ (by decide); rintro ⟨h1, h2⟩; linarith)

/-- Five-cycle strict unimodality, minimum at index 4. -/
theorem k0g1f_su5b (z0 z1 z2 z3 z4 : ℝ) (h40 : z4 < z0) (h43 : z4 < z3) (h32 : z3 < z2)
    (hv : z0 < z1 ∨ z2 < z1) (h01 : z0 ≠ z1) (h12 : z1 ≠ z2) :
    StrictUnimodal (k0fc_v5 z0 z1 z2 z3 z4) := by
  refine ⟨?_, ?_⟩
  · intro i; rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl
    · simpa using h01
    · simpa using h12
    · simpa using h32.ne'
    · simpa using h43.ne'
    · simpa using h40.ne
  · rw [Finset.card_eq_one]
    rcases lt_or_gt_of_ne h01 with a | a <;> rcases lt_or_gt_of_ne h12 with b | b
    · refine ⟨2, ?_⟩
      ext i; rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl <;> simp <;>
        first | (constructor <;> linarith) | (refine iff_of_false ?_ (by decide); rintro ⟨h1, h2⟩; linarith)
    · refine ⟨1, ?_⟩
      ext i; rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl <;> simp <;>
        first | (constructor <;> linarith) | (refine iff_of_false ?_ (by decide); rintro ⟨h1, h2⟩; linarith)
    · exfalso; rcases hv with h | h <;> linarith
    · refine ⟨0, ?_⟩
      ext i; rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl <;> simp <;>
        first | (constructor <;> linarith) | (refine iff_of_false ?_ (by decide); rintro ⟨h1, h2⟩; linarith)

def k0g1f_rimA : ZMod 5 → Fin 7 := ![0, 5, 3, 6, 1]
def k0g1f_rimB : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]


set_option maxHeartbeats 1000000 in
theorem k0g1_L36 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x)
    {a1 b1 c1 p q mu e A B C : ℝ}
    (hA : ⟪x 0 - x 4, x 0 - x 4⟫ = A) (hB : ⟪x 3 - x 4, x 3 - x 4⟫ = B)
    (hC : ⟪x 6 - x 4, x 6 - x 4⟫ = C)
    (h1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (h5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (h2 : x 2 - x 4 = mu • (x 5 - x 4) + (x 6 - x 4))
    (he : 0 < e) (hme : mu * e < 1)
    (h051 : 0 < c1 * q + (-a1 * q + b1 * p - b1 + c1 * p - c1 + q) * e)
    (h531 : 0 < c1 * p + (a1 * q - a1 - b1 * p - c1 * p + p) * e)
    (h610 : 0 < q * (a1 + c1 - 1) - b1 * p + (1 - a1 - b1 - c1) * e)
    (h615 : 0 < a1 * q - b1 * p + (a1 * q - a1 - b1 * p - c1 * p + p) * e)
    (h614 : 0 < a1 * q - b1 * p - a1 * e)
    (h104 : 0 < c1 * q - (b1 + c1) * e)
    (hw : 0 < p * (b1 + c1) + q * (1 - a1))
    (hoff : A * B * p + A * C * p ≠ B * C * q)
    (hm0 : C * e < A * p) (hm1 : C * e < A * a1 * p + B * b1 * (q - e) + C * c1 * e)
    (hm3 : C * e < B * (q - e)) (h35 : B * (q - e) < A * p * p + B * q * (q - e))
    (huni : A * a1 * p + B * b1 * (q - e) + C * c1 * e < A * p ∨ A * p * p + B * q * (q - e) < A * p)
    (hD05 : A * p ≠ A * p * p + B * q * (q - e)) (hD03 : A * p ≠ B * (q - e))
    (hD01 : A * p ≠ A * a1 * p + B * b1 * (q - e) + C * c1 * e)
    (hD51 : A * p * p + B * q * (q - e) ≠ A * a1 * p + B * b1 * (q - e) + C * c1 * e)
    (hD31 : B * (q - e) ≠ A * a1 * p + B * b1 * (q - e) + C * c1 * e) :
    Gen.AnyFaceChord F := by
  refine ⟨7, ?_⟩
  obtain ⟨ha1, hb1, hc1, hp, hq, hmu, hpq, hK, hKB, hH, hφ4, hφ04, hf5, hrel, hf1⟩ :=
    k0g1f_facts F h1 h5 h2
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  have h3' := h3
  obtain ⟨h03, h06, h36⟩ := h3
  have hx2 : x 2 - x 4 = (mu * p) • (x 0 - x 4) + (mu * q) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4) := by
    rw [h2, h5]; module
  have hv := k0fc_hv_all (x := x) a1 b1 c1 (mu * p) (mu * q) 1 p q h1 hx2 h5
  obtain ⟨u, hu⟩ : ∃ u : ℝ³, u = (x 5 - x 4) + e • (x 6 - x 3) := ⟨_, rfl⟩
  have hu' : u = p • (x 0 - x 4) + (q - e) • (x 3 - x 4) + e • (x 6 - x 4) := by
    rw [hu, h5, show x 6 - x 3 = (x 6 - x 4) - (x 3 - x 4) by abel]; module
  have hN5 : ⟪F.N 7, x 5 - x 4⟫ = 0 := by rw [F.inner_sub, hf5]; ring
  have hN63 : ⟪F.N 7, x 6 - x 3⟫ = 0 := by
    rw [F.inner_sub, F.zero 7 6 (by decide), F.zero 7 3 (by decide)]; ring
  have hNu : ⟪F.N 7, u⟫ = 0 := by
    rw [hu, inner_add_right, real_inner_smul_right, hN5, hN63]; ring
  obtain ⟨c, hc⟩ : ∃ c, c = ⟪x 4, u⟫ := ⟨_, rfl⟩
  have dq : ∀ w : Fin 7, ⟪x w, u⟫ = c + A * k0fc_cA a1 (mu * p) p w * p
      + B * k0fc_cB b1 (mu * q) q w * (q - e) + C * k0fc_cC c1 1 w * e := by
    intro w; rw [hc, ← hA, ← hB, ← hC]; exact k0r4m_depth _ _ _ hv h3' _ _ _ u hu' w
  have d0 : ⟪x 0, u⟫ = c + A * p := by rw [dq 0]; simp [k0fc_cA, k0fc_cB, k0fc_cC] <;> ring
  have d5 : ⟪x 5, u⟫ = c + (A * p * p + B * q * (q - e)) := by
    rw [dq 5]; simp [k0fc_cA, k0fc_cB, k0fc_cC] <;> ring
  have d3 : ⟪x 3, u⟫ = c + B * (q - e) := by rw [dq 3]; simp [k0fc_cA, k0fc_cB, k0fc_cC] <;> ring
  have d6 : ⟪x 6, u⟫ = c + C * e := by rw [dq 6]; simp [k0fc_cA, k0fc_cB, k0fc_cC] <;> ring
  have d1 : ⟪x 1, u⟫ = c + (A * a1 * p + B * b1 * (q - e) + C * c1 * e) := by
    rw [dq 1]; simp [k0fc_cA, k0fc_cB, k0fc_cC] <;> ring
  have hfun : (fun i => ⟪x (k0g1f_rimA i), u⟫) =
      k0fc_v5 ⟪x 0, u⟫ ⟪x 5, u⟫ ⟪x 3, u⟫ ⟪x 6, u⟫ ⟪x 1, u⟫ := by
    funext i; rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl <;> rfl
  have key : ∀ P Q R : Fin 7,
      0 < k0g1f_W (k0fc_cA a1 (mu * p) p) (k0fc_cB b1 (mu * q) q) (k0fc_cC c1 1) p (q - e) e P Q R →
      0 < det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) * det3 (x Q - x P) (x R - x P) u :=
    fun P Q R h => k0g1f_tri_pos _ _ _ hv hD _ _ _ u hu' P Q R h
  have s1 : 0 < (p + q - 1) * e := mul_pos (by linarith) he
  have s2 : 0 < q * e := mul_pos hq he
  have s3 : 0 < p * e := mul_pos hp he
  have s4 : 0 < q + (p + q - 1) * e := by linarith
  have s5 : 0 < p + q := by linarith
  refine ⟨u, 5, inferInstance, k0g1f_rimA, 2, 0, det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4), hNu,
    by decide, by decide, by decide, hD, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩
  · intro i j hj1 hj2
    rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl <;>
      rcases k0fc_zcases5 j with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hj1
      | exact absurd (by decide) hj2
      | (refine key _ _ _ ?_
         simp [k0g1f_rimA, k0g1f_W, k0fc_cA, k0fc_cB, k0fc_cC]
         first | linarith | nlinarith)
  · intro q' hqS hqr i
    have h4 : q' = 4 := by
      fin_cases q' <;> first
        | rfl
        | exact absurd (by decide) hqS
        | exact (hqr 0 rfl).elim
        | exact (hqr 1 rfl).elim
        | exact (hqr 2 rfl).elim
        | exact (hqr 3 rfl).elim
        | exact (hqr 4 rfl).elim
    subst h4
    rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl <;>
      (refine key _ _ _ ?_
       simp [k0g1f_rimA, k0g1f_W, k0fc_cA, k0fc_cB, k0fc_cC]
       first | linarith | nlinarith)
  · intro q' hqS hqr
    have h2' : q' = 2 := by
      fin_cases q' <;> first
        | rfl
        | exact absurd hqS (by decide)
        | exact (hqr 0 rfl).elim
        | exact (hqr 1 rfl).elim
        | exact (hqr 2 rfl).elim
        | exact (hqr 3 rfl).elim
        | exact (hqr 4 rfl).elim
    subst h2'
    have e2 : k0g1f_rimA 2 = 3 := by decide
    have e3 : k0g1f_rimA (2 + 1) = 6 := by decide
    refine ⟨1 - mu * e, mu, by linarith, by nlinarith [mul_pos hmu he], hmu.ne', ?_⟩
    rw [e2, e3, hu]
    have hx2v : x 2 = x 4 + (mu • (x 5 - x 4) + (x 6 - x 4)) := by rw [← h2]; abel
    rw [hx2v]; module
  · rw [hfun, d0, d5, d3, d6, d1]
    refine k0fc_inj5 _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro hh <;>
      first
      | exact hD05 (by linarith)
      | exact hD03 (by linarith)
      | exact hD01 (by linarith)
      | exact hD51 (by linarith)
      | exact hD31 (by linarith)
      | linarith
      | nlinarith
  · left
    show StrictUnimodal (fun i => ⟪x (k0g1f_rimA i), u⟫)
    rw [hfun, d0, d5, d3, d6, d1]
    refine k0g1f_su5a _ _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) ?_
      (by intro hh; apply hD05; linarith) (by intro hh; apply hD01; linarith)
    rcases huni with h | h
    · left; linarith
    · right; linarith
  · intro m hmw hmS
    rcases k0fc_zcases5 m with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hmw
    · show F.f 7 (x 0) < F.f 7 (x 5)
      rw [hf5]; exact hφ04
    · exact absurd (by decide) hmS
    · exact absurd (by decide) hmS
    · show F.f 7 (x 0) < F.f 7 (x 1)
      by_contra hc'; push Not at hc'
      nlinarith [mul_pos (neg_pos.2 hφ4) hw, mul_nonneg hp.le (sub_nonneg.2 hc')]
  · left
    have e2 : k0g1f_rimA 2 = 3 := by decide
    have e3 : k0g1f_rimA (2 + 1) = 6 := by decide
    have e0 : k0g1f_rimA 0 = 0 := by decide
    show ⟪F.N 7, cross (x (k0g1f_rimA (2 + 1)) - x (k0g1f_rimA 2))
      (x (k0g1f_rimA 0) - x (k0g1f_rimA 2))⟫ ≠ 0
    rw [e2, e3, e0]
    have c1v : x 6 - x 3 = (0 : ℝ) • (x 0 - x 4) + (-1 : ℝ) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4) := by
      module
    have c2v : x 0 - x 3 = (1 : ℝ) • (x 0 - x 4) + (-1 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
      module
    rw [c1v, c2v]
    intro hX
    have hE := k0g1f_hoff_gen (F.N 7) _ _ _ h03 h06 h36 0 (-1) 1 1 (-1) 0
    rw [hX, mul_zero] at hE
    have n0 : ⟪F.N 7, x 0 - x 4⟫ = F.f 7 (x 0) - F.f 7 (x 4) := F.inner_sub 7 0 4
    have n3 : ⟪F.N 7, x 3 - x 4⟫ = 0 - F.f 7 (x 4) := by
      rw [F.inner_sub, F.zero 7 3 (by decide)]
    have n6 : ⟪F.N 7, x 6 - x 4⟫ = 0 - F.f 7 (x 4) := by
      rw [F.inner_sub, F.zero 7 6 (by decide)]
    rw [n0, n3, n6, hA, hB, hC] at hE
    have E : F.f 7 (x 4) * (B * C * q - A * B * p - A * C * p) = 0 := by
      linear_combination (-p) * hE - (B * C) * hrel
    rcases mul_eq_zero.1 E with h | h
    · exact hφ4.ne h
    · exact hoff (by linarith)

set_option maxHeartbeats 4000000 in
theorem k0g1_L23 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x)
    {a1 b1 c1 p q mu e A B C : ℝ}
    (hA : ⟪x 0 - x 4, x 0 - x 4⟫ = A) (hB : ⟪x 3 - x 4, x 3 - x 4⟫ = B)
    (hC : ⟪x 6 - x 4, x 6 - x 4⟫ = C)
    (h1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (h5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (h2 : x 2 - x 4 = mu • (x 5 - x 4) + (x 6 - x 4))
    (he : e < 0)
    (g012 : -(q * (a1 + c1 - 1) - b1 * p) +
      (a1 * mu * q + a1 - b1 * mu * p + b1 - c1 * mu * p + c1 - mu * q - 1) * e < 0)
    (g013 : -(c1 * (p + q)) + (a1 + b1 + c1 - 1) * e < 0)
    (g015 : -(c1 * q) + (a1 * q - b1 * p + b1 - c1 * p + c1 - q) * e < 0)
    (g124 : -(a1 * q - b1 * p) + (a1 * mu * q + a1 - b1 * mu * p - c1 * mu * p) * e < 0)
    (g125 : -(a1 * q - b1 * p) +
      (a1 * mu * q - a1 * q + a1 - b1 * mu * p + b1 * p - c1 * mu * p + c1 * p - p) * e < 0)
    (hw : 0 < p * (b1 + c1) + q * (1 - a1))
    (hoff : A * B * mu * p ^ 2 + A * B * mu * p * q - A * B * p - A * C * p + B * C * q ≠ 0 ∨
      ⟪x 0 - x 2, x 3 - x 2⟫ < 0 ∨ ⟪x 0 - x 3, x 2 - x 3⟫ < 0)
    (h1p : 0 < A * a1 * p + B * b1 * (q - e) + C * c1 * e)
    (h32 : B * (q - e) < A * (mu * p) * p + B * (mu * q) * (q - e) + C * e)
    (huni : A * p < A * a1 * p + B * b1 * (q - e) + C * c1 * e ∨
      A * (mu * p) * p + B * (mu * q) * (q - e) + C * e < A * a1 * p + B * b1 * (q - e) + C * c1 * e)
    (hD01 : A * p ≠ A * a1 * p + B * b1 * (q - e) + C * c1 * e)
    (hD02 : A * p ≠ A * (mu * p) * p + B * (mu * q) * (q - e) + C * e)
    (hD03 : A * p ≠ B * (q - e))
    (hD12 : A * a1 * p + B * b1 * (q - e) + C * c1 * e ≠
      A * (mu * p) * p + B * (mu * q) * (q - e) + C * e)
    (hD13 : A * a1 * p + B * b1 * (q - e) + C * c1 * e ≠ B * (q - e)) :
    Gen.AnyFaceChord F := by
  refine ⟨7, ?_⟩
  obtain ⟨ha1, hb1, hc1, hp, hq, hmu, hpq, hK, hKB, hH, hφ4, hφ04, hf5, hrel, hf1⟩ :=
    k0g1f_facts F h1 h5 h2
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  have hA' : 0 < A := hA ▸ hα
  have hB' : 0 < B := hB ▸ hβ
  have h3' := h3
  obtain ⟨h03, h06, h36⟩ := h3
  have hx2 : x 2 - x 4 = (mu * p) • (x 0 - x 4) + (mu * q) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4) := by
    rw [h2, h5]; module
  have hv := k0fc_hv_all (x := x) a1 b1 c1 (mu * p) (mu * q) 1 p q h1 hx2 h5
  obtain ⟨u, hu⟩ : ∃ u : ℝ³, u = (x 5 - x 4) + e • (x 6 - x 3) := ⟨_, rfl⟩
  have hu' : u = p • (x 0 - x 4) + (q - e) • (x 3 - x 4) + e • (x 6 - x 4) := by
    rw [hu, h5, show x 6 - x 3 = (x 6 - x 4) - (x 3 - x 4) by abel]; module
  have hN5 : ⟪F.N 7, x 5 - x 4⟫ = 0 := by rw [F.inner_sub, hf5]; ring
  have hN63 : ⟪F.N 7, x 6 - x 3⟫ = 0 := by
    rw [F.inner_sub, F.zero 7 6 (by decide), F.zero 7 3 (by decide)]; ring
  have hNu : ⟪F.N 7, u⟫ = 0 := by
    rw [hu, inner_add_right, real_inner_smul_right, hN5, hN63]; ring
  obtain ⟨c, hc⟩ : ∃ c, c = ⟪x 4, u⟫ := ⟨_, rfl⟩
  have dq : ∀ w : Fin 7, ⟪x w, u⟫ = c + A * k0fc_cA a1 (mu * p) p w * p
      + B * k0fc_cB b1 (mu * q) q w * (q - e) + C * k0fc_cC c1 1 w * e := by
    intro w; rw [hc, ← hA, ← hB, ← hC]; exact k0r4m_depth _ _ _ hv h3' _ _ _ u hu' w
  have d0 : ⟪x 0, u⟫ = c + A * p := by rw [dq 0]; simp [k0fc_cA, k0fc_cB, k0fc_cC] <;> ring
  have d2 : ⟪x 2, u⟫ = c + (A * (mu * p) * p + B * (mu * q) * (q - e) + C * e) := by
    rw [dq 2]; simp [k0fc_cA, k0fc_cB, k0fc_cC] <;> ring
  have d3 : ⟪x 3, u⟫ = c + B * (q - e) := by rw [dq 3]; simp [k0fc_cA, k0fc_cB, k0fc_cC] <;> ring
  have d4 : ⟪x 4, u⟫ = c := hc.symm
  have d1 : ⟪x 1, u⟫ = c + (A * a1 * p + B * b1 * (q - e) + C * c1 * e) := by
    rw [dq 1]; simp [k0fc_cA, k0fc_cB, k0fc_cC] <;> ring
  have hfun : (fun i => ⟪x (k0g1f_rimB i), u⟫) =
      k0fc_v5 ⟪x 0, u⟫ ⟪x 1, u⟫ ⟪x 2, u⟫ ⟪x 3, u⟫ ⟪x 4, u⟫ := by
    funext i; rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl <;> rfl
  have key : ∀ P Q R : Fin 7,
      k0g1f_W (k0fc_cA a1 (mu * p) p) (k0fc_cB b1 (mu * q) q) (k0fc_cC c1 1) p (q - e) e P Q R < 0 →
      0 < -det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) * det3 (x Q - x P) (x R - x P) u :=
    fun P Q R h => k0g1f_tri_neg _ _ _ hv hD _ _ _ u hu' P Q R h
  have hk : 0 < 1 - mu * e := by nlinarith [mul_pos hmu (neg_pos.2 he)]
  have pA : 0 < A * p := mul_pos hA' hp
  have pB : 0 < B * (q - e) := mul_pos hB' (by linarith)
  have n1 : -((a1 * q - b1 * p - c1 * p + p) * (1 - mu * e)) < 0 := neg_neg_of_pos (mul_pos hK hk)
  have n2 : -((p + q) * (1 - mu * e)) < 0 := neg_neg_of_pos (mul_pos (by linarith) hk)
  have n3 : -(p * (1 - mu * e)) < 0 := neg_neg_of_pos (mul_pos hp hk)
  have t1 : a1 * e - c1 * p < 0 := by nlinarith [mul_neg_of_pos_of_neg ha1 he, mul_pos hc1 hp]
  have t2 : -(c1 * q) + (b1 + c1) * e < 0 := by
    nlinarith [mul_neg_of_pos_of_neg (add_pos hb1 hc1) he, mul_pos hc1 hq]
  have t3 : (mu * q + 1) * e - q < 0 := by
    nlinarith [mul_neg_of_pos_of_neg (by positivity : 0 < mu * q + 1) he]
  have t4 : p * e < 0 := mul_neg_of_pos_of_neg hp he
  have t5 : q * e < 0 := mul_neg_of_pos_of_neg hq he
  refine ⟨u, 5, inferInstance, k0g1f_rimB, 2, 0, -det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4), hNu,
    by decide, by decide, by decide, neg_ne_zero.mpr hD, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩
  · intro i j hj1 hj2
    rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl <;>
      rcases k0fc_zcases5 j with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hj1
      | exact absurd (by decide) hj2
      | (refine key _ _ _ ?_
         simp [k0g1f_rimB, k0g1f_W, k0fc_cA, k0fc_cB, k0fc_cC]
         first | linarith | nlinarith)
  · intro q' hqS hqr i
    have h4 : q' = 5 := by
      fin_cases q' <;> first
        | rfl
        | exact absurd (by decide) hqS
        | exact (hqr 0 rfl).elim
        | exact (hqr 1 rfl).elim
        | exact (hqr 2 rfl).elim
        | exact (hqr 3 rfl).elim
        | exact (hqr 4 rfl).elim
    subst h4
    rcases k0fc_zcases5 i with rfl | rfl | rfl | rfl | rfl <;>
      (refine key _ _ _ ?_
       simp [k0g1f_rimB, k0g1f_W, k0fc_cA, k0fc_cB, k0fc_cC]
       first | linarith | nlinarith)
  · intro q' hqS hqr
    have h6' : q' = 6 := by
      fin_cases q' <;> first
        | rfl
        | exact absurd hqS (by decide)
        | exact (hqr 0 rfl).elim
        | exact (hqr 1 rfl).elim
        | exact (hqr 2 rfl).elim
        | exact (hqr 3 rfl).elim
        | exact (hqr 4 rfl).elim
    subst h6'
    have e2 : k0g1f_rimB 2 = 2 := by decide
    have e3 : k0g1f_rimB (2 + 1) = 3 := by decide
    have hk0 : (1 - mu * e) ≠ 0 := hk.ne'
    have hx2v : x 2 = x 4 + (mu • (x 5 - x 4) + (x 6 - x 4)) := by rw [← h2]; abel
    have keyv : (1 - mu * e) • x 6 = (1 - mu * e) • x 2 + (-(mu * e)) • (x 3 - x 2) + (-mu) • u := by
      rw [hu, hx2v]; module
    refine ⟨-(mu * e) / (1 - mu * e), -mu / (1 - mu * e), ?_, ?_, ?_, ?_⟩
    · exact div_pos (by have := mul_pos hmu (neg_pos.2 he); linarith) hk
    · rw [div_lt_one hk]; linarith
    · exact div_ne_zero (neg_ne_zero.2 hmu.ne') hk0
    · rw [e2, e3]
      apply smul_right_injective ℝ³ hk0
      simp only [smul_add, smul_smul]
      have h1' : (1 - mu * e) * (-(mu * e) / (1 - mu * e)) = -(mu * e) := by field_simp
      have h2' : (1 - mu * e) * (-mu / (1 - mu * e)) = -mu := by field_simp
      rw [h1', h2']
      exact keyv
  · rw [hfun, d0, d1, d2, d3, d4]
    refine k0fc_inj5 _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro hh <;>
      first
      | exact hD01 (by linarith)
      | exact hD02 (by linarith)
      | exact hD03 (by linarith)
      | exact hD12 (by linarith)
      | exact hD13 (by linarith)
      | linarith
      | nlinarith
  · left
    show StrictUnimodal (fun i => ⟪x (k0g1f_rimB i), u⟫)
    rw [hfun, d0, d1, d2, d3, d4]
    refine k0g1f_su5b _ _ _ _ _ (by linarith) (by linarith) (by linarith) ?_
      (by intro hh; apply hD01; linarith) (by intro hh; apply hD12; linarith)
    rcases huni with h | h
    · left; linarith
    · right; linarith
  · intro m hmw hmS
    rcases k0fc_zcases5 m with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hmw
    · show F.f 7 (x 0) < F.f 7 (x 1)
      by_contra hc'; push Not at hc'
      nlinarith [mul_pos (neg_pos.2 hφ4) hw, mul_nonneg hp.le (sub_nonneg.2 hc')]
    · exact absurd (by decide) hmS
    · exact absurd (by decide) hmS
    · show F.f 7 (x 0) < F.f 7 (x 4)
      exact hφ04
  · have e2 : k0g1f_rimB 2 = 2 := by decide
    have e3 : k0g1f_rimB (2 + 1) = 3 := by decide
    have e0 : k0g1f_rimB 0 = 0 := by decide
    show ⟪F.N 7, cross (x (k0g1f_rimB (2 + 1)) - x (k0g1f_rimB 2))
        (x (k0g1f_rimB 0) - x (k0g1f_rimB 2))⟫ ≠ 0 ∨
      ⟪x (k0g1f_rimB 0) - x (k0g1f_rimB 2), x (k0g1f_rimB (2 + 1)) - x (k0g1f_rimB 2)⟫ < 0 ∨
      ⟪x (k0g1f_rimB 0) - x (k0g1f_rimB (2 + 1)), x (k0g1f_rimB 2) - x (k0g1f_rimB (2 + 1))⟫ < 0
    rw [e2, e3, e0]
    rcases hoff with h | h | h
    · left
      have c1v : x 3 - x 2 = (-(mu * p)) • (x 0 - x 4) + (1 - mu * q) • (x 3 - x 4) +
          (-1 : ℝ) • (x 6 - x 4) := by
        rw [show x 3 - x 2 = (x 3 - x 4) - (x 2 - x 4) by abel, hx2]; module
      have c2v : x 0 - x 2 = (1 - mu * p) • (x 0 - x 4) + (-(mu * q)) • (x 3 - x 4) +
          (-1 : ℝ) • (x 6 - x 4) := by
        rw [show x 0 - x 2 = (x 0 - x 4) - (x 2 - x 4) by abel, hx2]; module
      rw [c1v, c2v]
      intro hX
      have hE := k0g1f_hoff_gen (F.N 7) _ _ _ h03 h06 h36 (-(mu * p)) (1 - mu * q) (-1)
        (1 - mu * p) (-(mu * q)) (-1)
      rw [hX, mul_zero] at hE
      have n0 : ⟪F.N 7, x 0 - x 4⟫ = F.f 7 (x 0) - F.f 7 (x 4) := F.inner_sub 7 0 4
      have n3' : ⟪F.N 7, x 3 - x 4⟫ = 0 - F.f 7 (x 4) := by
        rw [F.inner_sub, F.zero 7 3 (by decide)]
      have n6 : ⟪F.N 7, x 6 - x 4⟫ = 0 - F.f 7 (x 4) := by
        rw [F.inner_sub, F.zero 7 6 (by decide)]
      rw [n0, n3', n6, hA, hB, hC] at hE
      have E : F.f 7 (x 4) *
          (A * B * mu * p ^ 2 + A * B * mu * p * q - A * B * p - A * C * p + B * C * q) = 0 := by
        linear_combination p * hE - (B * C) * hrel
      rcases mul_eq_zero.1 E with h' | h'
      · exact hφ4.ne h'
      · exact h h'
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)


/-! ### Small-e choice -/

theorem k0g1f_posL (l : List (ℝ × ℝ)) (hl : ∀ cd ∈ l, 0 < cd.1 ∨ (cd.1 = 0 ∧ 0 < cd.2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ e : ℝ, 0 < e → e < ε → ∀ cd ∈ l, 0 < cd.1 + cd.2 * e := by
  induction l with
  | nil => exact ⟨1, one_pos, fun e _ _ cd hcd => absurd hcd (by simp)⟩
  | cons cd l ih =>
    obtain ⟨ε1, h1, hε1⟩ := ih (fun c hc => hl c (List.mem_cons_of_mem _ hc))
    have hcd := hl cd (List.mem_cons_self)
    obtain ⟨ε2, h2, hε2⟩ : ∃ ε2 : ℝ, 0 < ε2 ∧ ∀ e : ℝ, 0 < e → e < ε2 → 0 < cd.1 + cd.2 * e := by
      rcases hcd with h | ⟨h0, h1'⟩
      · refine ⟨cd.1 / (|cd.2| + 1), by positivity, fun e he0 he => ?_⟩
        have h3 : e * (|cd.2| + 1) < cd.1 := (lt_div_iff₀ (by positivity)).1 he
        have h4 := mul_le_mul_of_nonneg_right (neg_abs_le cd.2) he0.le
        nlinarith [mul_nonneg (abs_nonneg cd.2) he0.le]
      · exact ⟨1, one_pos, fun e he0 _ => by rw [h0]; simpa using mul_pos h1' he0⟩
    refine ⟨min ε1 ε2, lt_min h1 h2, fun e he0 he cd' hcd' => ?_⟩
    rcases List.mem_cons.1 hcd' with rfl | hm
    · exact hε2 e he0 (lt_of_lt_of_le he (min_le_right _ _))
    · exact hε1 e he0 (lt_of_lt_of_le he (min_le_left _ _)) cd' hm

/-- Small-parameter choice: finitely many affine forms `c0 + c1 e` that are positive at `e = 0`
(or have `c0 = 0 < c1`) stay positive on `(0, ε)`, and finitely many not identically zero ones can be
avoided. -/
theorem k0g1_small (l l2 : List (ℝ × ℝ))
    (hl : ∀ cd ∈ l, 0 < cd.1 ∨ (cd.1 = 0 ∧ 0 < cd.2))
    (hl2 : ∀ cd ∈ l2, cd.1 ≠ 0 ∨ cd.2 ≠ 0) :
    ∃ e : ℝ, 0 < e ∧ (∀ cd ∈ l, 0 < cd.1 + cd.2 * e) ∧ ∀ cd ∈ l2, cd.1 + cd.2 * e ≠ 0 := by
  obtain ⟨ε, hε, hp⟩ := k0g1f_posL l hl
  obtain ⟨m, hm1, hm2, hne⟩ := k0r4w_avoidL 0 ε hε l2 hl2
  exact ⟨m, hm1, hp m hm1 hm2, hne⟩

theorem k0g1f_choose36 {a1 b1 c1 p q mu A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (ha1 : 0 < a1) (hb1 : 0 < b1) (hc1 : 0 < c1) (hp : 0 < p) (hq : 0 < q) (hq1 : 1 < q)
    (hH : 0 < q * (a1 + c1 - 1) - b1 * p) (hKB : 0 < a1 * q - b1 * p)
    (hcase : 0 < A * p * (1 - a1) - B * b1 * q ∨
      (A * p * (1 - a1) - B * b1 * q = 0 ∧ C * c1 < B * b1)) (hmu : 0 < mu) :
    ∃ e : ℝ, 0 < e ∧ mu * e < 1 ∧
    0 < c1 * q + (-a1 * q + b1 * p - b1 + c1 * p - c1 + q) * e ∧
    0 < c1 * p + (a1 * q - a1 - b1 * p - c1 * p + p) * e ∧
    0 < q * (a1 + c1 - 1) - b1 * p + (1 - a1 - b1 - c1) * e ∧
    0 < a1 * q - b1 * p + (a1 * q - a1 - b1 * p - c1 * p + p) * e ∧
    0 < a1 * q - b1 * p - a1 * e ∧
    0 < c1 * q - (b1 + c1) * e ∧
    C * e < A * p ∧ C * e < A * a1 * p + B * b1 * (q - e) + C * c1 * e ∧
    C * e < B * (q - e) ∧ B * (q - e) < A * p * p + B * q * (q - e) ∧
    (A * a1 * p + B * b1 * (q - e) + C * c1 * e < A * p ∨ A * p * p + B * q * (q - e) < A * p) ∧
    A * p ≠ A * p * p + B * q * (q - e) ∧ A * p ≠ B * (q - e) ∧
    A * p ≠ A * a1 * p + B * b1 * (q - e) + C * c1 * e ∧
    A * p * p + B * q * (q - e) ≠ A * a1 * p + B * b1 * (q - e) + C * c1 * e ∧
    B * (q - e) ≠ A * a1 * p + B * b1 * (q - e) + C * c1 * e := by
  have hq1' : 0 < q - 1 := by linarith
  have pAp : 0 < A * p := mul_pos hA hp
  have pBq : 0 < B * q := mul_pos hB hq
  have p1 : 0 < c1 * q := mul_pos hc1 hq
  have p2 : 0 < c1 * p := mul_pos hc1 hp
  have p9 : 0 < A * a1 * p + B * b1 * q := by positivity
  have p11 : 0 < A * p * p + B * q * (q - 1) := add_pos (by positivity) (mul_pos pBq hq1')
  obtain ⟨e, he, hpos, hne⟩ := k0g1_small
    [(1, -mu), (c1 * q, -a1 * q + b1 * p - b1 + c1 * p - c1 + q),
     (c1 * p, a1 * q - a1 - b1 * p - c1 * p + p), (q * (a1 + c1 - 1) - b1 * p, 1 - a1 - b1 - c1),
     (a1 * q - b1 * p, a1 * q - a1 - b1 * p - c1 * p + p), (a1 * q - b1 * p, -a1),
     (c1 * q, -(b1 + c1)), (A * p, -C), (A * a1 * p + B * b1 * q, -(B * b1) + C * c1 - C),
     (B * q, -(B + C)), (A * p * p + B * q * (q - 1), -(B * (q - 1))),
     (A * p * (1 - a1) - B * b1 * q, B * b1 - C * c1)]
    [(A * p * (1 - p) - B * q * q, B * q), (A * p - B * q, B),
     (A * p * (1 - a1) - B * b1 * q, B * b1 - C * c1),
     (A * p * (p - a1) + B * q * (q - b1), B * b1 - B * q - C * c1),
     (B * q * (1 - b1) - A * a1 * p, B * (b1 - 1) - C * c1)]
    (by
      intro cd hcd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcd
      rcases hcd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl one_pos
      · exact Or.inl p1
      · exact Or.inl p2
      · exact Or.inl hH
      · exact Or.inl hKB
      · exact Or.inl hKB
      · exact Or.inl p1
      · exact Or.inl pAp
      · exact Or.inl p9
      · exact Or.inl pBq
      · exact Or.inl p11
      · rcases hcase with h | ⟨h0, h1⟩
        · exact Or.inl h
        · exact Or.inr ⟨h0, by show 0 < B * b1 - C * c1; linarith⟩)
    (by
      intro cd hcd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcd
      rcases hcd with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr pBq.ne'
      · exact Or.inr hB.ne'
      · rcases hcase with h | ⟨h0, h1⟩
        · exact Or.inl h.ne'
        · exact Or.inr (sub_pos.2 h1).ne'
      · by_contra hcon
        simp only [not_or, not_not] at hcon
        obtain ⟨h0, h1⟩ := hcon
        have h0' : A * p * (p - a1) + B * q * (q - b1) = 0 := h0
        have h1' : B * b1 - B * q - C * c1 = 0 := h1
        have hb : q < b1 := by
          by_contra hc'; push Not at hc'
          nlinarith [mul_pos hC hc1, mul_nonneg hB.le (sub_nonneg.2 hc')]
        have hap : p < a1 := by
          by_contra hc'; push Not at hc'
          nlinarith [mul_nonneg hq.le (sub_nonneg.2 hc'), mul_pos hp (sub_pos.2 hb)]
        nlinarith [mul_pos pAp (sub_pos.2 hap), mul_pos pBq (sub_pos.2 hb)]
      · by_contra hcon
        simp only [not_or, not_not] at hcon
        obtain ⟨h0, h1⟩ := hcon
        have h0' : B * q * (1 - b1) - A * a1 * p = 0 := h0
        have h1' : B * (b1 - 1) - C * c1 = 0 := h1
        have hb : 1 < b1 := by
          by_contra hc'; push Not at hc'
          nlinarith [mul_pos hC hc1, mul_nonneg hB.le (sub_nonneg.2 hc')]
        nlinarith [mul_pos pBq (sub_pos.2 hb), mul_pos (mul_pos hA ha1) hp])
  have q1 : 0 < 1 + -mu * e := hpos (1, -mu) (by simp)
  have q2 : 0 < c1 * q + (-a1 * q + b1 * p - b1 + c1 * p - c1 + q) * e :=
    hpos (c1 * q, -a1 * q + b1 * p - b1 + c1 * p - c1 + q) (by simp)
  have q3 : 0 < c1 * p + (a1 * q - a1 - b1 * p - c1 * p + p) * e :=
    hpos (c1 * p, a1 * q - a1 - b1 * p - c1 * p + p) (by simp)
  have q4 : 0 < q * (a1 + c1 - 1) - b1 * p + (1 - a1 - b1 - c1) * e :=
    hpos (q * (a1 + c1 - 1) - b1 * p, 1 - a1 - b1 - c1) (by simp)
  have q5 : 0 < a1 * q - b1 * p + (a1 * q - a1 - b1 * p - c1 * p + p) * e :=
    hpos (a1 * q - b1 * p, a1 * q - a1 - b1 * p - c1 * p + p) (by simp)
  have q6 : 0 < a1 * q - b1 * p + -a1 * e := hpos (a1 * q - b1 * p, -a1) (by simp)
  have q7 : 0 < c1 * q + -(b1 + c1) * e := hpos (c1 * q, -(b1 + c1)) (by simp)
  have q8 : 0 < A * p + -C * e := hpos (A * p, -C) (by simp)
  have q9 : 0 < A * a1 * p + B * b1 * q + (-(B * b1) + C * c1 - C) * e :=
    hpos (A * a1 * p + B * b1 * q, -(B * b1) + C * c1 - C) (by simp)
  have q10 : 0 < B * q + -(B + C) * e := hpos (B * q, -(B + C)) (by simp)
  have q11 : 0 < A * p * p + B * q * (q - 1) + -(B * (q - 1)) * e :=
    hpos (A * p * p + B * q * (q - 1), -(B * (q - 1))) (by simp)
  have q12 : 0 < A * p * (1 - a1) - B * b1 * q + (B * b1 - C * c1) * e :=
    hpos (A * p * (1 - a1) - B * b1 * q, B * b1 - C * c1) (by simp)
  have n1 : A * p * (1 - p) - B * q * q + B * q * e ≠ 0 :=
    hne (A * p * (1 - p) - B * q * q, B * q) (by simp)
  have n2 : A * p - B * q + B * e ≠ 0 := hne (A * p - B * q, B) (by simp)
  have n3 : A * p * (1 - a1) - B * b1 * q + (B * b1 - C * c1) * e ≠ 0 :=
    hne (A * p * (1 - a1) - B * b1 * q, B * b1 - C * c1) (by simp)
  have n4 : A * p * (p - a1) + B * q * (q - b1) + (B * b1 - B * q - C * c1) * e ≠ 0 :=
    hne (A * p * (p - a1) + B * q * (q - b1), B * b1 - B * q - C * c1) (by simp)
  have n5 : B * q * (1 - b1) - A * a1 * p + (B * (b1 - 1) - C * c1) * e ≠ 0 :=
    hne (B * q * (1 - b1) - A * a1 * p, B * (b1 - 1) - C * c1) (by simp)
  refine ⟨e, he, by linarith, q2, q3, q4, q5, by linarith, by linarith, by linarith, by linarith,
    by linarith, by nlinarith, Or.inl (by linarith), fun h => n1 (by linarith),
    fun h => n2 (by linarith), fun h => n3 (by linarith), fun h => n4 (by linarith),
    fun h => n5 (by linarith)⟩

theorem k0g1f_choose23 {a1 b1 c1 p q mu A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (ha1 : 0 < a1) (hb1 : 0 < b1) (hc1 : 0 < c1) (hp : 0 < p) (hq : 0 < q) (hq1 : 1 < q)
    (hmu1 : 1 ≤ mu) (hH : 0 < q * (a1 + c1 - 1) - b1 * p) (hKB : 0 < a1 * q - b1 * p)
    (hP : A * p * (1 - a1) - B * b1 * q < 0)
    (hT3a : A * p * (1 - mu * p) - B * mu * q * q ≠ 0 ∨ B * mu * q - C ≠ 0)
    (hT3b : A * a1 * p + B * b1 * q - A * mu * p * p - B * mu * q * q ≠ 0 ∨
      -(B * b1) + C * c1 + B * mu * q - C ≠ 0)
    (hT3c : A * a1 * p + B * q * (b1 - 1) ≠ 0 ∨ -(B * b1) + C * c1 + B ≠ 0) :
    ∃ e : ℝ, e < 0 ∧
    -(q * (a1 + c1 - 1) - b1 * p) +
      (a1 * mu * q + a1 - b1 * mu * p + b1 - c1 * mu * p + c1 - mu * q - 1) * e < 0 ∧
    -(c1 * (p + q)) + (a1 + b1 + c1 - 1) * e < 0 ∧
    -(c1 * q) + (a1 * q - b1 * p + b1 - c1 * p + c1 - q) * e < 0 ∧
    -(a1 * q - b1 * p) + (a1 * mu * q + a1 - b1 * mu * p - c1 * mu * p) * e < 0 ∧
    -(a1 * q - b1 * p) +
      (a1 * mu * q - a1 * q + a1 - b1 * mu * p + b1 * p - c1 * mu * p + c1 * p - p) * e < 0 ∧
    0 < A * a1 * p + B * b1 * (q - e) + C * c1 * e ∧
    B * (q - e) < A * (mu * p) * p + B * (mu * q) * (q - e) + C * e ∧
    (A * p < A * a1 * p + B * b1 * (q - e) + C * c1 * e ∨
      A * (mu * p) * p + B * (mu * q) * (q - e) + C * e < A * a1 * p + B * b1 * (q - e) + C * c1 * e) ∧
    A * p ≠ A * a1 * p + B * b1 * (q - e) + C * c1 * e ∧
    A * p ≠ A * (mu * p) * p + B * (mu * q) * (q - e) + C * e ∧
    A * p ≠ B * (q - e) ∧
    A * a1 * p + B * b1 * (q - e) + C * c1 * e ≠
      A * (mu * p) * p + B * (mu * q) * (q - e) + C * e ∧
    A * a1 * p + B * b1 * (q - e) + C * c1 * e ≠ B * (q - e) := by
  have hmq : 1 < mu * q := by nlinarith
  have hmq' : 0 < mu * q - 1 := by linarith
  have pBq : 0 < B * q := mul_pos hB hq
  have p1 : 0 < c1 * (p + q) := mul_pos hc1 (by linarith)
  have p2 : 0 < c1 * q := mul_pos hc1 hq
  have p6 : 0 < A * a1 * p + B * b1 * q := by positivity
  have p7 : 0 < A * mu * p * p + B * (mu * q - 1) * q := by
    have := mul_pos hB hmq'
    have := mul_pos this hq
    have : 0 < A * mu * p * p := by
      have : 0 < mu := by linarith
      positivity
    linarith
  obtain ⟨ε, hε, hpos, hne⟩ := k0g1_small
    [(q * (a1 + c1 - 1) - b1 * p,
      a1 * mu * q + a1 - b1 * mu * p + b1 - c1 * mu * p + c1 - mu * q - 1),
     (c1 * (p + q), a1 + b1 + c1 - 1), (c1 * q, a1 * q - b1 * p + b1 - c1 * p + c1 - q),
     (a1 * q - b1 * p, a1 * mu * q + a1 - b1 * mu * p - c1 * mu * p),
     (a1 * q - b1 * p, a1 * mu * q - a1 * q + a1 - b1 * mu * p + b1 * p - c1 * mu * p + c1 * p - p),
     (A * a1 * p + B * b1 * q, B * b1 - C * c1),
     (A * mu * p * p + B * (mu * q - 1) * q, B * (mu * q - 1) - C),
     (-(A * p * (1 - a1) - B * b1 * q), B * b1 - C * c1)]
    [(A * p * (1 - a1) - B * b1 * q, -(B * b1 - C * c1)),
     (A * p * (1 - mu * p) - B * mu * q * q, -(B * mu * q - C)),
     (A * p - B * q, -B),
     (A * a1 * p + B * b1 * q - A * mu * p * p - B * mu * q * q,
      -(-(B * b1) + C * c1 + B * mu * q - C)),
     (A * a1 * p + B * q * (b1 - 1), -(-(B * b1) + C * c1 + B))]
    (by
      intro cd hcd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcd
      rcases hcd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl hH
      · exact Or.inl p1
      · exact Or.inl p2
      · exact Or.inl hKB
      · exact Or.inl hKB
      · exact Or.inl p6
      · exact Or.inl p7
      · exact Or.inl (by linarith))
    (by
      intro cd hcd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcd
      rcases hcd with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl hP.ne
      · exact hT3a.imp id neg_ne_zero.2
      · exact Or.inr (neg_ne_zero.2 hB.ne')
      · exact hT3b.imp id neg_ne_zero.2
      · exact hT3c.imp id neg_ne_zero.2)
  have q1 : 0 < q * (a1 + c1 - 1) - b1 * p +
      (a1 * mu * q + a1 - b1 * mu * p + b1 - c1 * mu * p + c1 - mu * q - 1) * ε :=
    hpos (q * (a1 + c1 - 1) - b1 * p,
      a1 * mu * q + a1 - b1 * mu * p + b1 - c1 * mu * p + c1 - mu * q - 1) (by simp)
  have q2 : 0 < c1 * (p + q) + (a1 + b1 + c1 - 1) * ε :=
    hpos (c1 * (p + q), a1 + b1 + c1 - 1) (by simp)
  have q3 : 0 < c1 * q + (a1 * q - b1 * p + b1 - c1 * p + c1 - q) * ε :=
    hpos (c1 * q, a1 * q - b1 * p + b1 - c1 * p + c1 - q) (by simp)
  have q4 : 0 < a1 * q - b1 * p + (a1 * mu * q + a1 - b1 * mu * p - c1 * mu * p) * ε :=
    hpos (a1 * q - b1 * p, a1 * mu * q + a1 - b1 * mu * p - c1 * mu * p) (by simp)
  have q5 : 0 < a1 * q - b1 * p +
      (a1 * mu * q - a1 * q + a1 - b1 * mu * p + b1 * p - c1 * mu * p + c1 * p - p) * ε :=
    hpos (a1 * q - b1 * p,
      a1 * mu * q - a1 * q + a1 - b1 * mu * p + b1 * p - c1 * mu * p + c1 * p - p) (by simp)
  have q6 : 0 < A * a1 * p + B * b1 * q + (B * b1 - C * c1) * ε :=
    hpos (A * a1 * p + B * b1 * q, B * b1 - C * c1) (by simp)
  have q7 : 0 < A * mu * p * p + B * (mu * q - 1) * q + (B * (mu * q - 1) - C) * ε :=
    hpos (A * mu * p * p + B * (mu * q - 1) * q, B * (mu * q - 1) - C) (by simp)
  have q8 : 0 < -(A * p * (1 - a1) - B * b1 * q) + (B * b1 - C * c1) * ε :=
    hpos (-(A * p * (1 - a1) - B * b1 * q), B * b1 - C * c1) (by simp)
  have n1 : A * p * (1 - a1) - B * b1 * q + -(B * b1 - C * c1) * ε ≠ 0 :=
    hne (A * p * (1 - a1) - B * b1 * q, -(B * b1 - C * c1)) (by simp)
  have n2 : A * p * (1 - mu * p) - B * mu * q * q + -(B * mu * q - C) * ε ≠ 0 :=
    hne (A * p * (1 - mu * p) - B * mu * q * q, -(B * mu * q - C)) (by simp)
  have n3 : A * p - B * q + -B * ε ≠ 0 := hne (A * p - B * q, -B) (by simp)
  have n4 : A * a1 * p + B * b1 * q - A * mu * p * p - B * mu * q * q +
      -(-(B * b1) + C * c1 + B * mu * q - C) * ε ≠ 0 :=
    hne (A * a1 * p + B * b1 * q - A * mu * p * p - B * mu * q * q,
      -(-(B * b1) + C * c1 + B * mu * q - C)) (by simp)
  have n5 : A * a1 * p + B * q * (b1 - 1) + -(-(B * b1) + C * c1 + B) * ε ≠ 0 :=
    hne (A * a1 * p + B * q * (b1 - 1), -(-(B * b1) + C * c1 + B)) (by simp)
  refine ⟨-ε, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, Or.inl (by linarith), fun h => n1 (by linarith),
    fun h => n2 (by linarith), fun h => n3 (by linarith), fun h => n4 (by linarith),
    fun h => n5 (by linarith)⟩


/-! ### Assembly -/

/-- The `g = 1` residue of the K0 G1 tie: the facet-7 face chord letters `k0g1_L36` / `k0g1_L23` close
every point of the frame off the three tie strata `hT1`, `hT2`, `hT3` (here hypotheses).
With `A B C = vmA x, vmB x, vmC x` and `P01 = A p (1 - a1) - B b1 q = <x0 - x1, x5 - x4>`. -/
theorem k0G1_g1_res {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) (hs1 : s ≤ 1)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hDK : k0DK x ≤ 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hwall : vmC x * wKap7 x ≤ vmA x) (hg : vmGa x = 1)
    (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hom3 : 1 ≤ a1 → 0 < omega3 x)
    (hT1 : vmA x * p * (1 - a1) - vmB x * b1 * q ≠ 0 ∨ vmC x * c1 < vmB x * b1)
    (hT2 : vmA x * p * (1 - a1) - vmB x * b1 * q < 0 → ∀ mu : ℝ, a2 = mu * p → b2 = mu * q →
      (vmA x * vmB x * mu * p ^ 2 + vmA x * vmB x * mu * p * q - vmA x * vmB x * p -
        vmA x * vmC x * p + vmB x * vmC x * q ≠ 0 ∨
      ⟪x 0 - x 2, x 3 - x 2⟫ < 0 ∨ ⟪x 0 - x 3, x 2 - x 3⟫ < 0))
    (hT3 : vmA x * p * (1 - a1) - vmB x * b1 * q < 0 → ∀ mu : ℝ, a2 = mu * p → b2 = mu * q →
      ((vmA x * p * (1 - mu * p) - vmB x * mu * q * q ≠ 0 ∨ vmB x * mu * q - vmC x ≠ 0) ∧
      (vmA x * a1 * p + vmB x * b1 * q - vmA x * mu * p * p - vmB x * mu * q * q ≠ 0 ∨
        -(vmB x * b1) + vmC x * c1 + vmB x * mu * q - vmC x ≠ 0) ∧
      (vmA x * a1 * p + vmB x * q * (b1 - 1) ≠ 0 ∨ -(vmB x * b1) + vmC x * c1 + vmB x ≠ 0))) :
    Gen.AnyFaceChord F := by
  have h3 := k0Orth3_of_frame hc hRA hdec
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  obtain ⟨hAp, hBp, hCp⟩ := vm_ABC_pos F
  obtain ⟨hq1, hp1, hpq⟩ := k0ws_pq h3 hα hβ hx5 hdec hs ht ht1 hs1
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq'⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨mu, ha2, hb2⟩ := k0vb_mu_of_kJ F h3 a2 b2 g p q hx2 hx5 pp hkJ
  obtain ⟨hGa, hBe⟩ := k0vb_vm F h3 a2 b2 g hx2
  have hg1 : g = 1 := by rw [← hGa]; exact hg
  have h2 : x 2 - x 4 = mu • (x 5 - x 4) + (x 6 - x 4) := by
    rw [hx2, hx5, ha2, hb2, hg1]; module
  have hmu' : x 2 - x 4 = mu • (x 5 - x 4) + g • (x 6 - x 4) := by
    rw [hx2, hx5, ha2, hb2]; module
  have hx2' : x 2 - x 4 = (mu * p) • (x 0 - x 4) + (mu * q) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4) := by
    rw [hx2, ha2, hb2, hg1]
  have hDKe := k0_mu_DK F hmu'
  have hmu1 : 1 ≤ mu := by
    by_contra h; push Not at h
    nlinarith [mul_pos (sub_pos.2 h) hB3]
  obtain ⟨ha1, hb1, hc1, hp, hq, hmu, -, hK, hKB, hH, -⟩ := k0g1f_facts F hx1 hx5 h2
  have hw : 0 < p * (b1 + c1) + q * (1 - a1) := by
    by_cases ha : a1 < 1
    · nlinarith [mul_pos hp (add_pos hb1 hc1), mul_pos hq (sub_pos.2 ha)]
    · exact k0g1_W1 hD hx1 hx2' hmu hH hK (hom3 (not_lt.1 ha))
  have hAl := k0g1t_vmAl F h3 a2 b2 g hx2
  have hk7 : wKap7 x = q / p := by
    unfold wKap7
    rw [hBe, hGa, hAl, hb2, ha2, hg1, div_eq_div_iff (by positivity) hp.ne']
    ring
  have hwall' : vmC x * q ≤ vmA x * p := by
    rw [hk7, ← mul_div_assoc, div_le_iff₀ hp] at hwall
    exact hwall
  rcases lt_trichotomy (vmA x * p * (1 - a1) - vmB x * b1 * q) 0 with hP | hP | hP
  · -- P01 < 0: the letter L23 at small e < 0
    obtain ⟨hT3a, hT3b, hT3c⟩ := hT3 hP mu ha2 hb2
    obtain ⟨e, he, g012, g013, g015, g124, g125, h1p, h32, huni, hD01, hD02, hD03, hD12, hD13⟩ :=
      k0g1f_choose23 hAp hBp hCp ha1 hb1 hc1 hp hq hq1 hmu1 hH hKB hP hT3a hT3b hT3c
    exact k0g1_L23 F h3 (A := vmA x) (B := vmB x) (C := vmC x) rfl rfl rfl hx1 hx5 h2 he g012 g013
      g015 g124 g125 hw (hT2 hP mu ha2 hb2) h1p h32 huni hD01 hD02 hD03 hD12 hD13
  · have hlt : vmC x * c1 < vmB x * b1 := by
      rcases hT1 with h | h
      · exact absurd hP h
      · exact h
    obtain ⟨e, he, hme, h051, h531, h610, h615, h614, h104, hm0, hm1, hm3, h35, huni, hD05, hD03,
      hD01, hD51, hD31⟩ :=
      k0g1f_choose36 hAp hBp hCp ha1 hb1 hc1 hp hq hq1 hH hKB (Or.inr ⟨hP, hlt⟩) hmu
    exact k0g1_L36 F h3 (A := vmA x) (B := vmB x) (C := vmC x) rfl rfl rfl hx1 hx5 h2 he hme h051
      h531 h610 h615 h614 h104 hw (k0g1_hoff36 hAp hBp.le hCp hp hwall') hm0 hm1 hm3 h35 huni hD05
      hD03 hD01 hD51 hD31
  · obtain ⟨e, he, hme, h051, h531, h610, h615, h614, h104, hm0, hm1, hm3, h35, huni, hD05, hD03,
      hD01, hD51, hD31⟩ :=
      k0g1f_choose36 hAp hBp hCp ha1 hb1 hc1 hp hq hq1 hH hKB (Or.inl hP) hmu
    exact k0g1_L36 F h3 (A := vmA x) (B := vmB x) (C := vmC x) rfl rfl rfl hx1 hx5 h2 he hme h051
      h531 h610 h615 h614 h104 hw (k0g1_hoff36 hAp hBp.le hCp hp hwall') hm0 hm1 hm3 h35 huni hD05
      hD03 hD01 hD51 hD31

end Minimality.T24.K0fc
