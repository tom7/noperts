module

public import Minimality.Type24OB1VE8

/-!
# Type24OB1VE8T7B

OB1 VE8 T7b shape facts: v3 in the cones of (x4 - x3, x4 - x0) and (x3 - x5, x0 - x5), twin facet forms at x3 - x6, and the continuity step (HR-REVIEW-1201, OB1 VE8 T7B CERTIFICATE). (workflow lean-tiered: haiku 2/4; sonnet r1 PARTIAL -> 2/4; Haiku proved ve8_v3_cone, ve8_twin_piece_of_end).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.Fibre236
open Minimality.T24.TwoCone

-- from h_ve8_v3_cone_1.lean
theorem ve8_v3_cone_rep {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
  rw [(M4.type24OfFac F).rep v]; abel

theorem ve8_v3_cone_decomp (e0 e2 e6 W D4 D5 : ℝ³) (a4 b4 c4 a5 b5 c5 wa wb wc : ℝ)
    (hΔ : b4 * c5 - b5 * c4 ≠ 0) (hW : W = wa • e0 + wb • e2 + wc • e6)
    (hD4 : D4 = (a4 - 1) • e0 + b4 • e2 + c4 • e6)
    (hD5 : D5 = (a5 - 1) • e0 + b5 • e2 + c5 • e6) :
    ∃ X Y κ : ℝ, W = X • D4 + Y • D5 + κ • e0 := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X * (b4 * c5 - b5 * c4) = wb * c5 - b5 * wc :=
    ⟨(wb * c5 - b5 * wc) / (b4 * c5 - b5 * c4), div_mul_cancel₀ _ hΔ⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y * (b4 * c5 - b5 * c4) = b4 * wc - c4 * wb :=
    ⟨(b4 * wc - c4 * wb) / (b4 * c5 - b5 * c4), div_mul_cancel₀ _ hΔ⟩
  have k2' : (wb - (X * b4 + Y * b5)) * (b4 * c5 - b5 * c4) = 0 := by
    linear_combination (-b4) * hX - b5 * hY
  have k6' : (wc - (X * c4 + Y * c5)) * (b4 * c5 - b5 * c4) = 0 := by
    linear_combination (-c4) * hX - c5 * hY
  have k2 : wb = X * b4 + Y * b5 := by
    have := (mul_eq_zero.mp k2').resolve_right hΔ
    linarith
  have k6 : wc = X * c4 + Y * c5 := by
    have := (mul_eq_zero.mp k6').resolve_right hΔ
    linarith
  refine ⟨X, Y, wa - X * (a4 - 1) - Y * (a5 - 1), ?_⟩
  rw [hW, hD4, hD5]
  linear_combination (norm := module) k2 • e2 + k6 • e6

theorem ve8_v3_cone_N4_alg (α α3 γ3 δ3 γ4 s t ω a3 b3 c3 a4 b4 c4 a5 b5 c5 : ℝ)
    (hΔ : b4 * c5 - b5 * c4 ≠ 0)
    (ha : a3 = 1 + s * (a4 - 1) + t * (a5 - 1)) (hb : b3 = s * b4 + t * b5)
    (hc : c3 = s * c4 + t * c5) (hH : 1 + ω * a3 - b3 - c3 = 0)
    (hF4 : α3 * (1 - a4) + γ3 * b4 + δ3 * c4 = 0)
    (hF5 : α3 * (1 - a5) + γ3 * b5 + δ3 * c5 = 0)
    (hE4 : b4 * γ4 = α * (a4 + c4 - 1)) :
    b4 * ((-(α3 + γ3)) * (-α - γ4) - (δ3 - γ3) * (-α * (a3 + c3) + (b3 - 1) * γ4)) =
      -(α * a3 * (ω * (1 - a4) + b4 + c4) * (-(α3 + δ3))) := by
  have hγ : γ3 * (b4 * c5 - b5 * c4) = -α3 * (c5 * (1 - a4) - c4 * (1 - a5)) := by
    linear_combination c5 * hF4 - c4 * hF5
  have hδ : δ3 * (b4 * c5 - b5 * c4) = α3 * (b5 * (1 - a4) - b4 * (1 - a5)) := by
    linear_combination b4 * hF5 - b5 * hF4
  have hZ : (b4 * c5 - b5 * c4) * ((α3 + γ3) * b4 + (δ3 - γ3) * b4 * (a3 + c3)
      + ((α3 + γ3) - (δ3 - γ3) * (b3 - 1)) * (a4 + c4 - 1)
      - a3 * (ω * (1 - a4) + b4 + c4) * (α3 + δ3)) = 0 := by
    subst ha hb hc
    linear_combination
      (b4 - b4 * ((1 + s * (a4 - 1) + t * (a5 - 1)) + (s * c4 + t * c5))
        + (s * b4 + t * b5) * (a4 + c4 - 1)) * hγ
      + (b4 * ((1 + s * (a4 - 1) + t * (a5 - 1)) + (s * c4 + t * c5))
        - ((s * b4 + t * b5) - 1) * (a4 + c4 - 1)
        - (1 + s * (a4 - 1) + t * (a5 - 1)) * (ω * (1 - a4) + b4 + c4)) * hδ
      + (α3 * (-(1 - a4) * ((b4 * c5 - b5 * c4) + (b5 * (1 - a4) - b4 * (1 - a5))))) * hH
  have hW : (α3 + γ3) * b4 + (δ3 - γ3) * b4 * (a3 + c3)
      + ((α3 + γ3) - (δ3 - γ3) * (b3 - 1)) * (a4 + c4 - 1)
      - a3 * (ω * (1 - a4) + b4 + c4) * (α3 + δ3) = 0 := by
    rcases mul_eq_zero.mp hZ with h | h
    · exact absurd h hΔ
    · exact h
  linear_combination ((α3 + γ3) - (δ3 - γ3) * (b3 - 1)) * hE4 + α * hW

theorem ve8_v3_cone_N4 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0) (h4 : h236 x 4 < h236 x 0) : 0 < ⟪F.N 4, a2v3 x F⟫ := by
  have T := type24OfFac F
  obtain ⟨s, t, -, -, -, hA, hB, hC'⟩ := Minimality.T24.A7.lemmaM_coords F
  have h3 := faceV3_N3_E1 F hb3 hN3
  have hD := faceV3_v3_mul F h3 (F.N 4)
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hom : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := div_mul_cancel₀ _ ha3.ne'
  have hΔ : oblX2 x 4 * oblX6 x 5 - oblX2 x 5 * oblX6 x 4 ≠ 0 := by
    have := Minimality.T24.A1.D45_pos F
    intro h
    linarith
  have hF4 : F.f 3 (x 1) * (1 - oblX0 x 4) + (F.f 3 (x 2) - F.f 3 (x 1)) * oblX2 x 4
      + (F.f 3 (x 6) - F.f 3 (x 1)) * oblX6 x 4 = 0 := by
    have e := fac_eval F 3 4
    rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e
    linear_combination (-1 : ℝ) * e
  have hF5 : F.f 3 (x 1) * (1 - oblX0 x 5) + (F.f 3 (x 2) - F.f 3 (x 1)) * oblX2 x 5
      + (F.f 3 (x 6) - F.f 3 (x 1)) * oblX6 x 5 = 0 := by
    have e := fac_eval F 3 5
    rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e
    linear_combination (-1 : ℝ) * e
  have hE4 : oblX2 x 4 * (F.f 4 (x 2) - F.f 4 (x 1))
      = F.f 4 (x 1) * (oblX0 x 4 + oblX6 x 4 - 1) := by
    have e := fac_eval F 4 4
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e
    linear_combination (-1 : ℝ) * e
  have ha : oblX0 x 3 = 1 + s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by
    linear_combination hA
  have hb : oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5 := hB
  have hc : oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := hC'
  have hH : 1 + omega3 x * oblX0 x 3 - oblX2 x 3 - oblX6 x 3 = 0 := by
    linear_combination hom
  have P := ve8_v3_cone_N4_alg (F.f 4 (x 1)) (F.f 3 (x 1)) (F.f 3 (x 2) - F.f 3 (x 1))
    (F.f 3 (x 6) - F.f 3 (x 1)) (F.f 4 (x 2) - F.f 4 (x 1)) s t (omega3 x)
    (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
    (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) hΔ ha hb hc hH hF4 hF5 hE4
  have hp : ⟪F.N 3, x 3 - x 2⟫ = -F.f 3 (x 2) := by
    rw [← F.hN 3 (x 3) (x 2), F.zero 3 3 (by decide)]
    ring
  have hq : ⟪F.N 3, x 6 - x 2⟫ = F.f 3 (x 6) - F.f 3 (x 2) := (F.hN 3 (x 6) (x 2)).symm
  have hY1 : ⟪F.N 4, x 3 - x 2⟫ = -F.f 4 (x 1) * (oblX0 x 3 + oblX6 x 3)
      + (oblX2 x 3 - 1) * (F.f 4 (x 2) - F.f 4 (x 1)) := by
    rw [← F.hN 4 (x 3) (x 2)]
    have e := fac_eval F 4 3
    rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e
    linear_combination e
  have hY2 : ⟪F.N 4, x 6 - x 2⟫ = -F.f 4 (x 1) - (F.f 4 (x 2) - F.f 4 (x 1)) := by
    rw [← F.hN 4 (x 6) (x 2), F.zero 4 6 (by decide)]
    ring
  rw [hp, hq, hY1, hY2] at hD
  have key : oblX2 x 4 * (-F.f 3 (x 6)) * ⟪F.N 4, a2v3 x F⟫
      = (-F.f 4 (x 1) * oblX0 x 3 * (omega3 x * (1 - oblX0 x 4) + oblX2 x 4 + oblX6 x 4))
        * (-F.f 3 (x 6)) := by
    linear_combination oblX2 x 4 * hD + P
  have hα : 0 < -F.f 4 (x 1) := by linarith [F.neg 4 1 (by decide)]
  have hDpos : 0 < -F.f 3 (x 6) := by linarith [F.neg 3 6 (by decide)]
  have hD4 : 0 < omega3 x * (1 - oblX0 x 4) + oblX2 x 4 + oblX6 x 4 := by
    have e : h236 x 0 - h236 x 4 = omega3 x * (1 - oblX0 x 4) + oblX2 x 4 + oblX6 x 4 := by
      unfold h236
      rw [T.oblX0_zero', Type24.oblX2_zero, Type24.oblX6_zero]
      ring
    linarith
  have hR : 0 < (-F.f 4 (x 1) * oblX0 x 3 * (omega3 x * (1 - oblX0 x 4) + oblX2 x 4 + oblX6 x 4))
      * (-F.f 3 (x 6)) :=
    mul_pos (mul_pos (mul_pos hα ha3) hD4) hDpos
  have h1 : 0 < (oblX2 x 4 * (-F.f 3 (x 6))) * ⟪F.N 4, a2v3 x F⟫ := by
    rw [key]
    exact hR
  exact pos_of_mul_pos_right h1 (mul_pos hb4 hDpos).le


theorem ve8_v3_cone (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hb3 : 1 < oblX2 x 3)
    (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0) (h4 : h236 x 4 < h236 x 0) :
    ∃ β γ : ℝ, 0 < β ∧ 0 < γ ∧ a2v3 x F = β • (x 4 - x 3) + γ • (x 4 - x 0) := by
  obtain ⟨s, t, hs, ht, hd3, -, -, -⟩ := Minimality.T24.A7.lemmaM_coords F
  have h3 := faceV3_N3_E1 F hb3 hN3
  have hW3 := a2v3_N3 F h3
  have hN4W := ve8_v3_cone_N4 x F hb3 hN3 h4
  have hΔ : oblX2 x 4 * oblX6 x 5 - oblX2 x 5 * oblX6 x 4 ≠ 0 := by
    have := Minimality.T24.A1.D45_pos F
    intro h
    linarith
  have r3 := ve8_v3_cone_rep F 3
  have r4 := ve8_v3_cone_rep F 4
  have r5 := ve8_v3_cone_rep F 5
  have hWdec : a2v3 x F
      = ((1 - Minimality.T24.Cell.l3 F) * oblX0 x 3) • (x 0 - x 1)
        + ((1 - Minimality.T24.Cell.l3 F) * (oblX2 x 3 - 1) - Minimality.T24.Cell.l3 F) • (x 2 - x 1)
        + ((1 - Minimality.T24.Cell.l3 F) * oblX6 x 3 + Minimality.T24.Cell.l3 F) • (x 6 - x 1) := by
    unfold a2v3 a236Seg
    linear_combination (norm := module) (1 - Minimality.T24.Cell.l3 F) • r3
  have hD4 : x 4 - x 0 = (oblX0 x 4 - 1) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1)
      + oblX6 x 4 • (x 6 - x 1) := by
    linear_combination (norm := module) r4
  have hD5 : x 5 - x 0 = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1)
      + oblX6 x 5 • (x 6 - x 1) := by
    linear_combination (norm := module) r5
  obtain ⟨X, Y, κ, hdec⟩ := ve8_v3_cone_decomp (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)
    (a2v3 x F) (x 4 - x 0) (x 5 - x 0) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
    (oblX0 x 5) (oblX2 x 5) (oblX6 x 5)
    ((1 - Minimality.T24.Cell.l3 F) * oblX0 x 3)
    ((1 - Minimality.T24.Cell.l3 F) * (oblX2 x 3 - 1) - Minimality.T24.Cell.l3 F)
    ((1 - Minimality.T24.Cell.l3 F) * oblX6 x 3 + Minimality.T24.Cell.l3 F)
    hΔ hWdec hD4 hD5
  -- the residual multiple of x 0 - x 1 vanishes: pair with the face-3 normal
  have a1 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [← F.hN 3 (x 4) (x 0), F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have a2 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [← F.hN 3 (x 5) (x 0), F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  have a3 : ⟪F.N 3, x 0 - x 1⟫ = -F.f 3 (x 1) := by
    rw [← F.hN 3 (x 0) (x 1), F.zero 3 0 (by decide)]; ring
  have a4neg : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have hκ : κ = 0 := by
    rw [hdec] at hW3
    simp only [inner_add_right, real_inner_smul_right, a1, a2, a3] at hW3
    have h0 : κ * F.f 3 (x 1) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h | h
    · exact h
    · linarith
  have hdec' : a2v3 x F = X • (x 4 - x 0) + Y • (x 5 - x 0) := by
    rw [hdec, hκ, zero_smul, add_zero]
  -- Y < 0: pair with the face-4 normal
  have b1 : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
    rw [← F.hN 4 (x 4) (x 0), F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
  have b2 : ⟪F.N 4, x 5 - x 0⟫ = F.f 4 (x 5) := by
    rw [← F.hN 4 (x 5) (x 0), F.zero 4 0 (by decide)]; ring
  have b3 : F.f 4 (x 5) < 0 := F.neg 4 5 (by decide)
  have hY : Y < 0 := by
    have e := hN4W
    rw [hdec', inner_add_right, real_inner_smul_right, real_inner_smul_right, b1, b2] at e
    nlinarith
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = -Y / t := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = X - β * (1 - s) := ⟨_, rfl⟩
  have hβt : β * t = -Y := by
    rw [hβ]; exact div_mul_cancel₀ _ ht.ne'
  have hid : a2v3 x F = β • (x 4 - x 3) + γ • (x 4 - x 0) := by
    have hx43 : x 4 - x 3 = (1 - s) • (x 4 - x 0) - t • (x 5 - x 0) := by
      linear_combination (norm := module) (-1 : ℝ) • hd3
    rw [hdec', hx43, hγ]
    linear_combination (norm := module) hβt • (x 5 - x 0)
  refine ⟨β, γ, ?_, ?_, hid⟩
  · rw [hβ]; exact div_pos (by linarith) ht
  · -- pair with the face-8 normal: it kills x 4 - x 3
    have c1 : ⟪F.N 8, a2v3 x F⟫ = -F.f 8 (x 2) := by
      unfold a2v3 a236Seg
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        ← F.hN 8 (x 3) (x 2), ← F.hN 8 (x 6) (x 2), F.zero 8 3 (by decide),
        F.zero 8 6 (by decide)]
      ring
    have c2 : ⟪F.N 8, x 4 - x 3⟫ = 0 := by
      rw [← F.hN 8 (x 4) (x 3), F.zero 8 4 (by decide), F.zero 8 3 (by decide)]; ring
    have c3 : ⟪F.N 8, x 4 - x 0⟫ = -F.f 8 (x 0) := by
      rw [← F.hN 8 (x 4) (x 0), F.zero 8 4 (by decide)]; ring
    have c4 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
    have c5 : F.f 8 (x 2) < 0 := F.neg 8 2 (by decide)
    have e : ⟪F.N 8, a2v3 x F⟫ = β * ⟪F.N 8, x 4 - x 3⟫ + γ * ⟪F.N 8, x 4 - x 0⟫ := by
      rw [hid, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [c1, c2, c3] at e
    nlinarith

-- from h_ve8_twin_piece_of_end_1.lean
theorem ve8_twin_piece_of_end_segLet {ι : Type*} [Fintype ι] (n : ι → ℝ³) (E0 E1 : ℝ³)
    (h : ∀ i, 0 < ⟪n i, E0⟫) : SegLet n E0 E1 :=
  ⟨fun i => Or.inl (h i), fun i _ hi _ _ _ => absurd hi (not_le.mpr (h i))⟩

theorem ve8_twin_piece_of_end_E0 (x : Fin 7 → ℝ³) :
    (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 2 = x 3 - x 6 := rfl

theorem ve8_twin_piece_of_end (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) {k : ℕ} (P : Fin k → ℝ³)
    (h1 : 0 < ⟪(Sym.sym24 F).N 1, x 3 - x 6⟫) (h3 : 0 < ⟪(Sym.sym24 F).N 3, x 3 - x 6⟫)
    (h4 : 0 < ⟪(Sym.sym24 F).N 4, x 3 - x 6⟫) (h8 : 0 < ⟪(Sym.sym24 F).N 8, x 3 - x 6⟫)
    (hP : ∀ j, 0 < ⟪P j, x 3 - x 6⟫) : A236Piece (Sym.sym24 F) P := by
  have key : ∀ i : Fin 4 ⊕ Fin k,
      0 < ⟪Sum.elim (a236Fac (Sym.sym24 F)) P i, (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 2⟫ := by
    intro i
    rw [ve8_twin_piece_of_end_E0]
    rcases i with j | j
    · fin_cases j
      · exact h1
      · exact h3
      · exact h4
      · exact h8
    · exact hP j
  exact ve8_twin_piece_of_end_segLet _ _ _ key

end Minimality.T24.Cell
