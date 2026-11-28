module

public import Minimality.Type24OB1UM
public import Minimality.Type24CorePieces19

/-!
# Type 24 on `OB1`, U side off the `c0164` end shape: the `A0` certificate at `umA0w` from explicit letters
(nopert229 notes/OB1-ASSEMBLY.md, section OB1UM2)

`UmA0Cert x (umA0w x)` (Type24OB1UM) is an existential over `rForm` systems and apex systems.  On the exact
off-shape adversary (9579 U residue sides, ob1u3 run c3) it holds, at the facet-valid samples, exactly when one of three
explicit letter sets holds at `umA0w = ω₄ (x₂ - x₀) + (x₅ - x₀)` (0 mismatches):
- `Rim5OK` of the `cellA0` rim `(1, 2, 5, 3, 6)` (the `rForm` systems);
- apex `Y = (a 0, m 4, σ -1)` (base `1 → 2`, apex `6`): `z₁ < z₆ < z₂, z₃, z₅` and two Gram-free signs
  `Q₃ < 0`, `Q₅ < 0`, `Q_v = a_v c₅ + (1 - c_v)(a₅ - 1 - ω₄)`;
- apex `X = (a 3, m 0, σ 1)` (base `3 → 6`, apex `1`): `z₆ < z₁ < z₂, z₃, z₅`, `Q₃ < 0` and `QX₅ < 0`.
Here the height forms are `-det24² Q` (proved below); the depth letters are the Gram-dependent content.
`OB1UM2Lo`, `OB1UM2Hi` restate `OB1UMLo`, `OB1UMHi` with these letters in place of `UmA0Cert`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

/-! ## Frame data -/

theorem um2_cellA0_rimSign : cellRimScalar cellA0 0 4 5 0 x = -det24 x := by
  have h0' : cellA0.r 0 = 1 := rfl
  have h1' : cellA0.r (0 + 1) = 2 := rfl
  have h4' : cellA0.r 4 = 6 := rfl
  have hU : (5 : Fin 9) ∈ cellA0.U := by decide
  simp only [cellRimScalar, hU, ↓reduceIte, h0', h1', h4']
  have hsplit : Split.det3 (x 2 - x 1) (x 6 - x 1) (x 0 - x 1) =
      Minimality.det3 (x 2 - x 1) (x 6 - x 1) (x 0 - x 1) := by
    simp [Split.det3, Minimality.det3, cross, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have hfr := Minimality.T24.M4.det3_frame x 0 1 0 0 0 1 1 0 0
  simp only [zero_smul, one_smul, zero_add, add_zero] at hfr
  rw [hsplit, hfr]
  ring

theorem um2_frame (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
  have r := (type24OfFac F).rep v
  rw [r]; abel

theorem um2_w_frame (F : S0xFac 9 s0x_S24 x) :
    umA0w x = (oblX0 x 5 - 1 - omega4 x) • (x 0 - x 1) + (oblX2 x 5 + omega4 x) • (x 2 - x 1) +
      oblX6 x 5 • (x 6 - x 1) := by
  have h5 := um2_frame F 5
  unfold umA0w
  rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel,
    show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, h5]
  module

/-- The Gram-free height sign of the apex systems: `Q_v = a_v c₅ + (1 - c_v)(a₅ - 1 - ω₄)`. -/
noncomputable def um2Q (x : Fin 7 → ℝ³) (v : Fin 7) : ℝ :=
  oblX0 x v * oblX6 x 5 + (1 - oblX6 x v) * (oblX0 x 5 - 1 - omega4 x)

/-- The second height sign of apex `X`: `det(x₅ - x₁, x₆ - x₃, umA0w) / det24`. -/
noncomputable def um2QX5 (x : Fin 7 → ℝ³) : ℝ :=
  oblX0 x 5 * (-oblX2 x 3 * oblX6 x 5 - (1 - oblX6 x 3) * (oblX2 x 5 + omega4 x)) -
    oblX2 x 5 * (-oblX0 x 3 * oblX6 x 5 - (1 - oblX6 x 3) * (oblX0 x 5 - 1 - omega4 x)) +
    oblX6 x 5 * (-oblX0 x 3 * (oblX2 x 5 + omega4 x) + oblX2 x 3 * (oblX0 x 5 - 1 - omega4 x))

theorem um2_split_det3 (a b c : ℝ³) : Split.det3 a b c = Minimality.det3 a b c := by
  simp [Split.det3, Minimality.det3, cross, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-! ## Height forms at `umA0w` -/

/-- Apex `Y = (0, 4)`: the height form of rim position `2` (vertex `5`) is `-Q₅ det24²`. -/
theorem um2_hY5 (F : S0xFac 9 s0x_S24 x) :
    ⟪hForm (fun i => x (cellA0.r i)) (cellRimScalar cellA0 0 4 5 0 x) 0 4
        ⟨2, by decide, by decide, by decide⟩, umA0w x⟫ = -um2Q x 5 * (det24 x) ^ 2 := by
  have hr0 : cellA0.r 0 = 1 := rfl
  have hr1 : cellA0.r (0 + 1) = 2 := rfl
  have hr2 : cellA0.r 2 = 5 := rfl
  have hr4 : cellA0.r 4 = 6 := rfl
  have h56 : x 5 - x 6 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) +
      (oblX6 x 5 - 1) • (x 6 - x 1) := by
    rw [show x 5 - x 6 = (x 5 - x 1) - (x 6 - x 1) by abel, um2_frame F 5]; module
  have h21 : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by
    module
  simp only [hForm, real_inner_smul_left, ← Split.det3_eq_inner, um2_cellA0_rimSign, hr0, hr1, hr2, hr4]
  rw [um2_split_det3, h56, um2_w_frame F]
  nth_rw 2 [h21]
  rw [Minimality.T24.M4.det3_frame]
  unfold um2Q
  ring

/-- Apex `Y = (0, 4)`: the height form of rim position `3` (vertex `3`) is `-Q₃ det24²`. -/
theorem um2_hY3 (F : S0xFac 9 s0x_S24 x) :
    ⟪hForm (fun i => x (cellA0.r i)) (cellRimScalar cellA0 0 4 5 0 x) 0 4
        ⟨3, by decide, by decide, by decide⟩, umA0w x⟫ = -um2Q x 3 * (det24 x) ^ 2 := by
  have hr0 : cellA0.r 0 = 1 := rfl
  have hr1 : cellA0.r (0 + 1) = 2 := rfl
  have hr3 : cellA0.r 3 = 3 := rfl
  have hr4 : cellA0.r 4 = 6 := rfl
  have h36 : x 3 - x 6 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) +
      (oblX6 x 3 - 1) • (x 6 - x 1) := by
    rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, um2_frame F 3]; module
  have h21 : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by
    module
  simp only [hForm, real_inner_smul_left, ← Split.det3_eq_inner, um2_cellA0_rimSign, hr0, hr1, hr3, hr4]
  rw [um2_split_det3, h36, um2_w_frame F]
  nth_rw 2 [h21]
  rw [Minimality.T24.M4.det3_frame]
  unfold um2Q
  ring

/-- Apex `X = (3, 0)`: the height form of rim position `1` (vertex `2`) is `-Q₃ det24²`. -/
theorem um2_hX2 (F : S0xFac 9 s0x_S24 x) :
    ⟪hForm (fun i => x (cellA0.r i)) (cellRimScalar cellA0 0 4 5 0 x) 3 0
        ⟨1, by decide, by decide, by decide⟩, umA0w x⟫ = -um2Q x 3 * (det24 x) ^ 2 := by
  have hr0 : cellA0.r 0 = 1 := rfl
  have hr1 : cellA0.r 1 = 2 := rfl
  have hr3 : cellA0.r 3 = 3 := rfl
  have hr4 : cellA0.r (3 + 1) = 6 := rfl
  have h63 : x 6 - x 3 = (-oblX0 x 3) • (x 0 - x 1) + (-oblX2 x 3) • (x 2 - x 1) +
      (1 - oblX6 x 3) • (x 6 - x 1) := by
    rw [show x 6 - x 3 = (x 6 - x 1) - (x 3 - x 1) by abel, um2_frame F 3]; module
  have h21 : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by
    module
  simp only [hForm, real_inner_smul_left, ← Split.det3_eq_inner, um2_cellA0_rimSign, hr0, hr1, hr3, hr4]
  rw [um2_split_det3, h63, um2_w_frame F]
  nth_rw 1 [h21]
  rw [Minimality.T24.M4.det3_frame]
  unfold um2Q
  ring

/-- Apex `X = (3, 0)`: the height form of rim position `2` (vertex `5`) is `-QX₅ det24²`. -/
theorem um2_hX5 (F : S0xFac 9 s0x_S24 x) :
    ⟪hForm (fun i => x (cellA0.r i)) (cellRimScalar cellA0 0 4 5 0 x) 3 0
        ⟨2, by decide, by decide, by decide⟩, umA0w x⟫ = -um2QX5 x * (det24 x) ^ 2 := by
  have hr0 : cellA0.r 0 = 1 := rfl
  have hr2 : cellA0.r 2 = 5 := rfl
  have hr3 : cellA0.r 3 = 3 := rfl
  have hr4 : cellA0.r (3 + 1) = 6 := rfl
  have h63 : x 6 - x 3 = (-oblX0 x 3) • (x 0 - x 1) + (-oblX2 x 3) • (x 2 - x 1) +
      (1 - oblX6 x 3) • (x 6 - x 1) := by
    rw [show x 6 - x 3 = (x 6 - x 1) - (x 3 - x 1) by abel, um2_frame F 3]; module
  simp only [hForm, real_inner_smul_left, ← Split.det3_eq_inner, um2_cellA0_rimSign, hr0, hr2, hr3, hr4]
  rw [um2_split_det3, h63, um2_w_frame F, um2_frame F 5]
  rw [Minimality.T24.M4.det3_frame]
  unfold um2QX5
  ring

/-! ## The certificate from letters -/

/-- The `cellA0` rim at `w` crown-free: an `rForm` certificate. -/
theorem um2_cert_of_rim {w : ℝ³} (h : Rim5OK ⟪x 1, w⟫ ⟪x 2, w⟫ ⟪x 5, w⟫ ⟪x 3, w⟫ ⟪x 6, w⟫) :
    UmA0Cert x w := by
  obtain ⟨i0, L, hr⟩ := rForm5_of_rim5OK (X := fun i => x (cellA0.r i)) (w := w) h
  exact Or.inl ⟨i0, L, hr⟩

/-- **Apex `Y`:** `z₁ < z₆ < z₂, z₅, z₃` at `umA0w` and `Q₃, Q₅ < 0` give the certificate. -/
theorem um2_cert_Y (F : S0xFac 9 s0x_S24 x)
    (h16 : ⟪x 1, umA0w x⟫ < ⟪x 6, umA0w x⟫) (h62 : ⟪x 6, umA0w x⟫ < ⟪x 2, umA0w x⟫)
    (h65 : ⟪x 6, umA0w x⟫ < ⟪x 5, umA0w x⟫) (h63 : ⟪x 6, umA0w x⟫ < ⟪x 3, umA0w x⟫)
    (hQ3 : um2Q x 3 < 0) (hQ5 : um2Q x 5 < 0) : UmA0Cert x (umA0w x) := by
  have hd : 0 < (det24 x) ^ 2 := by have := (type24OfFac F).det_ne; positivity
  refine Or.inr ⟨0, 4, -1, by decide, by decide, Or.inr rfl, ?_, ?_⟩
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact absurd rfl hj.1
    · exact absurd rfl hj.2.1
    · exact (show 0 < -um2Q x 5 * (det24 x) ^ 2 by nlinarith).trans_eq (um2_hY5 F).symm
    · exact (show 0 < -um2Q x 3 * (det24 x) ^ 2 by nlinarith).trans_eq (um2_hY3 F).symm
    · exact absurd rfl hj.2.2
  · rintro ⟨j, hj⟩
    fin_cases j
    · change 0 < ⟪(-1 : ℝ) • (x 1 - x 6), umA0w x⟫
      rw [real_inner_smul_left, inner_sub_left]; linarith
    · change 0 < ⟪(-1 : ℝ) • (x 6 - x 2), umA0w x⟫
      rw [real_inner_smul_left, inner_sub_left]; linarith
    · change 0 < ⟪(-1 : ℝ) • (x 6 - x 5), umA0w x⟫
      rw [real_inner_smul_left, inner_sub_left]; linarith
    · change 0 < ⟪(-1 : ℝ) • (x 6 - x 3), umA0w x⟫
      rw [real_inner_smul_left, inner_sub_left]; linarith
    · exact absurd rfl hj

/-- **Apex `X`:** `z₆ < z₁ < z₂, z₅, z₃` at `umA0w` and `Q₃, QX₅ < 0` give the certificate. -/
theorem um2_cert_X (F : S0xFac 9 s0x_S24 x)
    (h61 : ⟪x 6, umA0w x⟫ < ⟪x 1, umA0w x⟫) (h12 : ⟪x 1, umA0w x⟫ < ⟪x 2, umA0w x⟫)
    (h15 : ⟪x 1, umA0w x⟫ < ⟪x 5, umA0w x⟫) (h13 : ⟪x 1, umA0w x⟫ < ⟪x 3, umA0w x⟫)
    (hQ3 : um2Q x 3 < 0) (hQX : um2QX5 x < 0) : UmA0Cert x (umA0w x) := by
  have hd : 0 < (det24 x) ^ 2 := by have := (type24OfFac F).det_ne; positivity
  refine Or.inr ⟨3, 0, 1, by decide, by decide, Or.inl rfl, ?_, ?_⟩
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact absurd rfl hj.2.2
    · exact (show 0 < -um2Q x 3 * (det24 x) ^ 2 by nlinarith).trans_eq (um2_hX2 F).symm
    · exact (show 0 < -um2QX5 x * (det24 x) ^ 2 by nlinarith).trans_eq (um2_hX5 F).symm
    · exact absurd rfl hj.1
    · exact absurd rfl hj.2.1
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact absurd rfl hj
    · change 0 < ⟪(1 : ℝ) • (x 2 - x 1), umA0w x⟫
      rw [real_inner_smul_left, inner_sub_left]; linarith
    · change 0 < ⟪(1 : ℝ) • (x 5 - x 1), umA0w x⟫
      rw [real_inner_smul_left, inner_sub_left]; linarith
    · change 0 < ⟪(1 : ℝ) • (x 3 - x 1), umA0w x⟫
      rw [real_inner_smul_left, inner_sub_left]; linarith
    · change 0 < ⟪(1 : ℝ) • (x 1 - x 6), umA0w x⟫
      rw [real_inner_smul_left, inner_sub_left]; linarith

/-- The explicit letters at `umA0w` (Gram-dependent depths plus Gram-free `Q` signs). -/
def UmA0Let (x : Fin 7 → ℝ³) : Prop :=
  Rim5OK ⟪x 1, umA0w x⟫ ⟪x 2, umA0w x⟫ ⟪x 5, umA0w x⟫ ⟪x 3, umA0w x⟫ ⟪x 6, umA0w x⟫ ∨
    (⟪x 1, umA0w x⟫ < ⟪x 6, umA0w x⟫ ∧ ⟪x 6, umA0w x⟫ < ⟪x 2, umA0w x⟫ ∧
      ⟪x 6, umA0w x⟫ < ⟪x 5, umA0w x⟫ ∧ ⟪x 6, umA0w x⟫ < ⟪x 3, umA0w x⟫ ∧ um2Q x 3 < 0 ∧ um2Q x 5 < 0) ∨
    (⟪x 6, umA0w x⟫ < ⟪x 1, umA0w x⟫ ∧ ⟪x 1, umA0w x⟫ < ⟪x 2, umA0w x⟫ ∧
      ⟪x 1, umA0w x⟫ < ⟪x 5, umA0w x⟫ ∧ ⟪x 1, umA0w x⟫ < ⟪x 3, umA0w x⟫ ∧ um2Q x 3 < 0 ∧ um2QX5 x < 0)

theorem um2_cert_of_let (F : S0xFac 9 s0x_S24 x) (h : UmA0Let x) : UmA0Cert x (umA0w x) := by
  rcases h with h | ⟨a, b, c, d, e, f⟩ | ⟨a, b, c, d, e, f⟩
  · exact um2_cert_of_rim h
  · exact um2_cert_Y F a b c d e f
  · exact um2_cert_X F a b c d e f

/-! ## The restated Props -/

/-- **[OPEN] `a₅ ≤ 1`**, letters form of `OB1UMLo`.  [SAMPLED: 0 counterexamples among 9120 exact off-shape U residue
samples with `a₅ < 1`; the first disjunct holds on 8374 (`Rim5OK` 3576, apex 4798).]
Restates `OB1UMLo`, which is **FALSE** (UMW 2026-11-28, `OB1UM4Lo` in Type24OB1UM3), so this is false too. -/
def OB1UM2Lo : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1URes x F →
    ¬ C164EndShape x → oblX0 x 5 ≤ 1 →
      (⟪F.N 8, umA0w x⟫ < 0 ∧ UmA0Let x) ∨ P5GermHyp x F ∨ B0t2IntHyp x F

/-- **[OPEN] `a₅ > 1`**, letters form of `OB1UMHi`.  [SAMPLED: 0 counterexamples among 459 samples; the first
disjunct holds on 193.]
Restates `OB1UMHi`, which is **FALSE** (UMW 2026-11-28, `OB1UM4Hi` in Type24OB1UM3), so this is false too. -/
def OB1UM2Hi : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1URes x F →
    ¬ C164EndShape x → 1 < oblX0 x 5 →
      (oblX0 x 5 < 1 + omega4 x ∧ ⟪F.N 8, umA0w x⟫ < 0 ∧ UmA0Let x) ∨ B0t2IntHyp x F ∨ A0t2IntHyp x F

theorem um2_lo (h : OB1UM2Lo) : OB1UMLo := by
  intro x F hC hO hA hu hE ha
  rcases h x F hC hO hA hu hE ha with ⟨h8, hl⟩ | hP | hB
  · exact Or.inl (um_UmA0c2_of_le hC.2.1 ha F h8 (um2_cert_of_let F hl))
  · exact Or.inr (Or.inl hP)
  · exact Or.inr (Or.inr hB)

theorem um2_hi (h : OB1UM2Hi) : OB1UMHi := by
  intro x F hC hO hA hu hE ha
  rcases h x F hC hO hA hu hE ha with ⟨h5, h8, hl⟩ | hB | hA0
  · exact Or.inl ⟨h5, h8, um2_cert_of_let F hl⟩
  · exact Or.inr (Or.inl hB)
  · exact Or.inr (Or.inr hA0)

/-- **[OPEN] `a₅ ≤ 1`, explicit views only** (no interior `B0` existential): the letters at `umA0w`, a `P.t5_21_61`
germ, or the `B0.t2_20_50` end germ at `x₅ - x₀` (Carbon A105 Thm 2.4 apex triad included in `ob1ee_B0Cert`).
[SAMPLED: 0 counterexamples among 9120 exact samples with `a₅ < 1`: letters 8374, `P5GermHyp` at the true facet-window
ends 8280, `B0EndGermEE` 2127.] -/
def OB1UM3Lo : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1URes x F →
    ¬ C164EndShape x → oblX0 x 5 ≤ 1 →
      (⟪F.N 8, umA0w x⟫ < 0 ∧ UmA0Let x) ∨ P5GermHyp x F ∨ B0EndGermEE x F

theorem um2_lo3 (h : OB1UM3Lo) : OB1UM2Lo := by
  intro x F hC hO hA hu hE ha
  rcases h x F hC hO hA hu hE ha with h1 | hP | hB
  · exact Or.inl h1
  · exact Or.inr (Or.inl hP)
  · exact Or.inr (Or.inr (b0t2IntHyp_of_endGermEE F hC hB))

/-- **The chain** with the letters forms. -/
theorem um2_openOB1_of_parts (hT : OB1UF4TieX) (hW : OB1UTieWR) (hL : OB1UM2Lo) (hH : OB1UM2Hi)
    (hEE : OB1EEOpenEmpty) (hVE : OB1VEClose) : OpenOB1 :=
  um_openOB1_of_parts hT hW (um2_lo hL) (um2_hi hH) hEE hVE

theorem um2_openOB1_of_parts3 (hT : OB1UF4TieX) (hW : OB1UTieWR) (hL : OB1UM3Lo) (hH : OB1UM2Hi)
    (hEE : OB1EEOpenEmpty) (hVE : OB1VEClose) : OpenOB1 :=
  um2_openOB1_of_parts hT hW (um2_lo3 hL) hH hEE hVE

end Minimality.T24.Cell
