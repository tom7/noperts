module

public import Minimality.Type24OB1UWire3
public import Minimality.Type24CorePieces17

/-!
# Type 24 on `OB1`, U side off the `c0164` end shape: the `A0.t2_20_50` view `ω₄ (x₂ - x₀) + (x₅ - x₀)`
(nopert229 notes/OB1-ASSEMBLY.md, section OB1UM)

On the exact off-shape adversary (9579 U residue samples) the single coordinate-only (Gram-free) view
`umA0w x = ω₄ (x₂ - x₀) + (x₅ - x₀)`, the point `l = 1/(1 + ω₄)` of `A0.t2_20_50`, certifies 8509 of the
8922 `c₃ ≥ c₄` sides.  Its facets `5` and `7` are positive whenever `a₅ < 1 + ω₄` (proved here), facet `8` is a
Gram-free sign (`um_A0w_N8`), the rim / apex certificate is the Gram-dependent content.  `OB1UMinusB1` and
`OB1UMinusB2` follow from two named Props split by `a₅` vs `1` (`OB1UMLo`, `OB1UMHi`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

/-! ## The view and its facets -/

/-- The `A0.t2_20_50` view at `l = 1/(1 + ω₄)`, scaled by `1 + ω₄`. -/
noncomputable def umA0w (x : Fin 7 → ℝ³) : ℝ³ := omega4 x • (x 2 - x 0) + (x 5 - x 0)

theorem um_t2W_c2 (h : 0 < omega4 x) :
    t2W x (1 / (1 + omega4 x)) = (1 / (1 + omega4 x)) • umA0w x := by
  have hne : (1 + omega4 x) ≠ 0 := by linarith
  unfold t2W umA0w
  rw [show (1 : ℝ) - 1 / (1 + omega4 x) = 1 / (1 + omega4 x) * omega4 x by field_simp; ring, mul_smul,
    smul_add]

/-- Facet `5` (`126`): `⟪N₅, umA0w⟫ = (1 + ω₄ - a₅)(-f₅(x₀))`. -/
theorem um_A0w_N5 (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 5, umA0w x⟫ = (1 + omega4 x - oblX0 x 5) * (-F.f 5 (x 0)) := by
  unfold umA0w
  rw [inner_add_right, real_inner_smul_right, ← F.hN 5 (x 2) (x 0), ← F.hN 5 (x 5) (x 0)]
  have e := fac_eval F 5 5
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
  rw [F.zero 5 2 (by decide)]
  linear_combination e

/-- Facet `7` (`236`): `a₃ ⟪N₇, umA0w⟫ = a₃ (-f₇(x₁)) ((1 + ω₄ - a₅)(1 + ω₃) + a₅ + b₅ + c₅ - 1)`. -/
theorem um_A0w_N7 (F : S0xFac 9 s0x_S24 x) :
    oblX0 x 3 * ⟪F.N 7, umA0w x⟫ = oblX0 x 3 * (-F.f 7 (x 1)) *
      ((1 + omega4 x - oblX0 x 5) * (1 + omega3 x) + oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1) := by
  have T := type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hw3 : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by unfold omega3; field_simp
  unfold umA0w
  rw [inner_add_right, real_inner_smul_right, ← F.hN 7 (x 2) (x 0), ← F.hN 7 (x 5) (x 0)]
  have e5 := fac_eval F 7 5
  have e3 := fac_eval F 7 3
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e5
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e3
  rw [F.zero 7 2 (by decide)]
  linear_combination oblX0 x 3 * e5 + (1 + omega4 x - oblX0 x 5) * e3 +
    (1 + omega4 x - oblX0 x 5) * F.f 7 (x 1) * hw3

theorem um_A0w_N5_pos (F : S0xFac 9 s0x_S24 x) (ha5 : oblX0 x 5 < 1 + omega4 x) :
    0 < ⟪F.N 5, umA0w x⟫ := by
  rw [um_A0w_N5]
  exact mul_pos (by linarith) (neg_pos.mpr (F.neg 5 0 (by decide)))

theorem um_A0w_N7_pos (F : S0xFac 9 s0x_S24 x) (h3 : 0 < omega3 x) (h4 : 0 < omega4 x)
    (ha5 : oblX0 x 5 < 1 + omega4 x) : 0 < ⟪F.N 7, umA0w x⟫ := by
  have T := type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hb5 : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hf1 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  have hco : 0 < (1 + omega4 x - oblX0 x 5) * (1 + omega3 x) + oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1 := by
    nlinarith [mul_pos (sub_pos.mpr ha5) h3]
  have h := um_A0w_N7 F
  have hp : 0 < oblX0 x 3 * ⟪F.N 7, umA0w x⟫ := by rw [h]; exact mul_pos (mul_pos ha3 hf1) hco
  exact pos_of_mul_pos_right hp ha3.le

/-- Facet `8` (`346`), Gram-free: `b₄ ⟪N₈, umA0w⟫ = (a₄ (b₅ + ω₄) + b₄ (1 + ω₄ - a₅))(-f₈(x₀))
- b₄ (ω₄ (1 + ω₄) + 1 + ω₄ b₅ - a₅ - c₅)(-f₈(x₁))`. -/
theorem um_A0w_N8 (F : S0xFac 9 s0x_S24 x) :
    oblX2 x 4 * ⟪F.N 8, umA0w x⟫ =
      (oblX0 x 4 * (oblX2 x 5 + omega4 x) + oblX2 x 4 * (1 + omega4 x - oblX0 x 5)) * (-F.f 8 (x 0)) -
        oblX2 x 4 * (omega4 x * (1 + omega4 x) + 1 + omega4 x * oblX2 x 5 - oblX0 x 5 - oblX6 x 5) *
          (-F.f 8 (x 1)) := by
  have T := type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hw : oblX2 x 4 * omega4 x = oblX0 x 4 + oblX6 x 4 - 1 := by unfold omega4; field_simp
  unfold umA0w
  rw [inner_add_right, real_inner_smul_right, ← F.hN 8 (x 2) (x 0), ← F.hN 8 (x 5) (x 0)]
  have e5 := fac_eval F 8 5
  have e4 := fac_eval F 8 4
  rw [F.zero 8 6 (by decide)] at e5
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  linear_combination oblX2 x 4 * e5 - (oblX2 x 5 + omega4 x) * e4 -
    (oblX2 x 5 + omega4 x) * F.f 8 (x 1) * hw

/-! ## The `A0.t2_20_50` interior closer at a general point and at `umA0w` -/

/-- The `cellA0` rim certificate (`rForm` order or apex system) at a view `w`. -/
def UmA0Cert (x : Fin 7 → ℝ³) (w : ℝ³) : Prop :=
  (∃ (i0 : ZMod cellA0.k) (L : ℕ),
      ∀ j : ZMod cellA0.k, 0 < ⟪rForm (fun i => x (cellA0.r i)) i0 L j, w⟫) ∨
    (∃ (a m : ZMod cellA0.k) (σ : ℝ), m ≠ a ∧ m ≠ a + 1 ∧ (σ = 1 ∨ σ = -1) ∧
      (∀ j, 0 < ⟪hForm (fun i => x (cellA0.r i)) (cellRimScalar cellA0 0 4 5 0 x) a m j, w⟫) ∧
      (∀ j, 0 < ⟪dForm (fun i => x (cellA0.r i)) a m σ j, w⟫))

theorem um_A0Cert_smul {w : ℝ³} {c : ℝ} (hc : 0 < c) (h : UmA0Cert x w) : UmA0Cert x (c • w) := by
  rcases h with ⟨i0, L, h⟩ | ⟨a, m, σ, h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨i0, L, fun j => by rw [real_inner_smul_right]; exact mul_pos hc (h j)⟩
  · exact Or.inr ⟨a, m, σ, h1, h2, h3, fun j => by rw [real_inner_smul_right]; exact mul_pos hc (h4 j),
      fun j => by rw [real_inner_smul_right]; exact mul_pos hc (h5 j)⟩

/-- Hypotheses of `not_wallE_A0_t2_of_interior` (Carbon A104's `A0t2IntHyp`, interior form). -/
def A0t2IntHyp (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ l : ℝ, 0 < l ∧ l < 1 ∧ 0 < ⟪F.N 5, t2W x l⟫ ∧ 0 < ⟪F.N 7, t2W x l⟫ ∧ 0 < ⟪-F.N 8, t2W x l⟫ ∧
    UmA0Cert x (t2W x l)

theorem um_not_wallE_A0_of_int (F : S0xFac 9 s0x_S24 x) (h : A0t2IntHyp x F) :
    ¬ WallE_cellA0_t2_20_50 x F := by
  obtain ⟨l, hl0, hl1, h5, h7, h8, hc⟩ := h
  exact not_wallE_A0_t2_of_interior F hl0 hl1 h5 h7 h8 hc

/-- The `A0.t2_20_50` certificate at the explicit view `umA0w` (`l = 1/(1 + ω₄)`): `a₅ < 1 + ω₄`, the facet-`8`
sign and the rim certificate. -/
def UmA0c2 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  oblX0 x 5 < 1 + omega4 x ∧ ⟪F.N 8, umA0w x⟫ < 0 ∧ UmA0Cert x (umA0w x)

/-- **The explicit `A0` closer:** at `l = 1/(1 + ω₄)` facets `5`, `7` are automatic. -/
theorem um_a0t2Int_of_c2 (F : S0xFac 9 s0x_S24 x) (h3 : 0 < omega3 x) (h4 : 0 < omega4 x)
    (h : UmA0c2 x F) : A0t2IntHyp x F := by
  obtain ⟨ha5, h8, hc⟩ := h
  have hk : 0 < 1 / (1 + omega4 x) := by positivity
  refine ⟨1 / (1 + omega4 x), hk, by rw [div_lt_one (by linarith)]; linarith, ?_, ?_, ?_, ?_⟩
  · rw [um_t2W_c2 h4, real_inner_smul_right]; exact mul_pos hk (um_A0w_N5_pos F ha5)
  · rw [um_t2W_c2 h4, real_inner_smul_right]; exact mul_pos hk (um_A0w_N7_pos F h3 h4 ha5)
  · rw [um_t2W_c2 h4, real_inner_smul_right, inner_neg_left]; exact mul_pos hk (by linarith)
  · rw [um_t2W_c2 h4]; exact um_A0Cert_smul hk hc

theorem um_UmA0c2_of_le (h4 : 0 < omega4 x) (ha5 : oblX0 x 5 ≤ 1) (F : S0xFac 9 s0x_S24 x)
    (h8 : ⟪F.N 8, umA0w x⟫ < 0) (hc : UmA0Cert x (umA0w x)) : UmA0c2 x F :=
  ⟨by linarith, h8, hc⟩

/-! ## Into the closer set -/

theorem um_closeX_of_A0 (F : S0xFac 9 s0x_S24 x) (h : ¬ WallE_cellA0_t2_20_50 x F) : OB1CloseWallsX x F :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))

theorem um_closeX_of_P5 (F : S0xFac 9 s0x_S24 x) (h : P5GermHyp x F) : OB1CloseWallsX x F :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (not_wallE_P_t5_of_p5Germ F h)))))

theorem um_closeX_of_B0 (F : S0xFac 9 s0x_S24 x) (h : B0t2IntHyp x F) : OB1CloseWallsX x F :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    (not_wallE_B0_t2_of_b0t2Int F h)))))))))

theorem um_closeX_of_c2 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (h : UmA0c2 x F) : OB1CloseWallsX x F :=
  um_closeX_of_A0 F (um_not_wallE_A0_of_int F (um_a0t2Int_of_c2 F hC.1 hC.2.1 h))

/-! ## The two named Props (split by `a₅` vs `1`) and the wiring -/

/-- **[OPEN] `a₅ ≤ 1`:** off the end shape the explicit `A0` view, a `P.t5_21_61` germ or a `B0.t2_20_50` interior
point certifies.  [SAMPLED: 0 counterexamples among 9120 exact off-shape U residue samples with `a₅ < 1` (B1 8786,
B2 334): `UmA0c2` 8374, the rest by `P5GermHyp` at `m46x` or an end point, or `B0t2IntHyp` at the window
midpoint.]
**FALSE** [EXACT, UMW 2026-11-28]: refuted by 2 fresh off-shape points with `a₅ < 1`, see `OB1UM4Lo`
(Type24OB1UM3). -/
def OB1UMLo : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1URes x F →
    ¬ C164EndShape x → oblX0 x 5 ≤ 1 → UmA0c2 x F ∨ P5GermHyp x F ∨ B0t2IntHyp x F

/-- **[OPEN] `a₅ > 1`:** the explicit `A0` view or an interior point of `B0.t2_20_50` or `A0.t2_20_50`.
[SAMPLED: 0 counterexamples among 459 samples with `a₅ > 1` (B1 136, B2 323): `UmA0c2` 193, `B0t2IntHyp` at the
window midpoint 264, two only at other interior points (one `A0`, one `B0`).]
**FALSE** [EXACT, UMW 2026-11-28]: refuted by 3 fresh off-shape points with `a₅ > 1`, see `OB1UM4Hi`
(Type24OB1UM3). -/
def OB1UMHi : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1URes x F →
    ¬ C164EndShape x → 1 < oblX0 x 5 → UmA0c2 x F ∨ B0t2IntHyp x F ∨ A0t2IntHyp x F

theorem um_closeX_of_parts (hL : OB1UMLo) (hH : OB1UMHi) (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hO : H24K.SAT.OB1 x) (hA : A236E x F) (hu : OB1URes x F) (hE : ¬ C164EndShape x) : OB1CloseWallsX x F := by
  rcases le_or_gt (oblX0 x 5) 1 with ha | ha
  · rcases hL x F hC hO hA hu hE ha with h | h | h
    exacts [um_closeX_of_c2 F hC h, um_closeX_of_P5 F h, um_closeX_of_B0 F h]
  · rcases hH x F hC hO hA hu hE ha with h | h | h
    exacts [um_closeX_of_c2 F hC h, um_closeX_of_B0 F h, um_closeX_of_A0 F (um_not_wallE_A0_of_int F h)]

theorem um_minusB1 (hL : OB1UMLo) (hH : OB1UMHi) : OB1UMinusB1 := by
  intro x F hC hO hA hu h34
  exact um_closeX_of_parts hL hH F hC hO hA hu (fun hS => absurd hS.1 (not_lt.mpr h34))

theorem um_minusB2 (hL : OB1UMLo) (hH : OB1UMHi) : OB1UMinusB2 := by
  intro x F hC hO hA hu _ ha
  exact um_closeX_of_parts hL hH F hC hO hA hu (fun hS => absurd hS.2.1 (not_lt.mpr ha))

/-- **The chain:** `OpenOB1` from `OB1UF4TieX`, `OB1UTieWR`, `OB1UMLo`, `OB1UMHi`, `OB1EEOpenEmpty`, `OB1VEClose`. -/
theorem um_openOB1_of_parts (hT : OB1UF4TieX) (hW : OB1UTieWR) (hL : OB1UMLo) (hH : OB1UMHi)
    (hEE : OB1EEOpenEmpty) (hVE : OB1VEClose) : OpenOB1 :=
  crw_openOB1_of_parts hT hW (um_minusB1 hL hH) (um_minusB2 hL hH) hEE hVE

end Minimality.T24.Cell
