module

public import Minimality.MidQuad2

@[expose] public section

/-!
# Middle Piece Fixes (`MidTiltFix.lean`, HT151)

1. **Discharges `S1Tilt` and `S2Tilt` from `Facts`** (`s1Tilt_of_facts`, `s2Tilt_of_facts`),
   closing `MidS1ZeroOpen` and `MidS2ZeroOpen` from `MidAssembly.lean` without extra
   first-order tilt hypotheses (`isRupert_mid_quad_s1_zero_of_facts`,
   `isRupert_mid_quad_s2_zero_of_facts`).
2. **Fixes the vacuous `g = 0` leaf (`isRupert_mid_quad_g0_fixed`)**:
   At `g = 0` (`⟪F.N 4, x 3 - x 2⟫ = 0`), facet `E = 4 = {0, 4, 6}` is turned UP at
   view `23` (`cQuad23 = ![0, 5, 3, 6]`, choosing `l > 0` large enough) AND turned UP at
   view `32` on the pentagon rim `cPent32 = ![0, 5, 2, 6, 4]` (`U32' = {0, 1, 2, 4, 5}`,
   `Dn32' = {3, 6, 7, 8}`, automatic for `l = 1, 2`). The two views cover all depth
   orders of `{0, 5, 6, 2, 3, 4}` not excluded by `hpierce1` (`{5, 6} | {0, 2, 3}`) and
   `hpierce2` (`{2, 4} | {0, 3, 6}`).
-/

set_option autoImplicit false

namespace Minimality.MidTiltFix

open scoped RealInnerProductSpace Topology Matrix
open Finset Filter Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.Frame Minimality.T24
  Minimality.T24.TailCerts Minimality.T24.SAT Minimality.T24.ResidueRows

/-! ### Part 1: Discharging `S1Tilt` and `S2Tilt` from `Facts` -/

private lemma det3_frameY {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (i₀ i₁ j₀ j₁ k₀ k₁ : Fin 7) :
    det3 (x i₁ - x i₀) (x j₁ - x j₀) (x k₁ - x k₀) =
      (frameE x 1 0 2 6).det *
        (Matrix.of ![frameY x 1 0 2 6 i₁ - frameY x 1 0 2 6 i₀,
                     frameY x 1 0 2 6 j₁ - frameY x 1 0 2 6 j₀,
                     frameY x 1 0 2 6 k₁ - frameY x 1 0 2 6 k₀]).det := by
  have hE := frameE_det_ne_of_fac F
  have hrepr : ∀ v : Fin 7,
      WithLp.ofLp (x v - x 1) = Matrix.mulVec (frameE x 1 0 2 6) (frameY x 1 0 2 6 v) := by
    intro v
    rw [frameY, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hE),
      Matrix.one_mulVec]
  have hsub : ∀ u v : Fin 7, ∀ c : Fin 3,
      (x v - x u).ofLp c = ∑ j : Fin 3, frameE x 1 0 2 6 c j *
        (frameY x 1 0 2 6 v j - frameY x 1 0 2 6 u j) := by
    intro u v c
    have hu := congrFun (hrepr u) c
    have hv := congrFun (hrepr v) c
    simp only [Matrix.mulVec, dotProduct] at hu hv
    have hu' : (x u).ofLp c - (x 1).ofLp c =
        ∑ j : Fin 3, frameE x 1 0 2 6 c j * frameY x 1 0 2 6 u j := by
      simpa [PiLp.sub_apply] using hu
    have hv' : (x v).ofLp c - (x 1).ofLp c =
        ∑ j : Fin 3, frameE x 1 0 2 6 c j * frameY x 1 0 2 6 v j := by
      simpa [PiLp.sub_apply] using hv
    have hdiff : (x v - x u).ofLp c =
        ((x v).ofLp c - (x 1).ofLp c) - ((x u).ofLp c - (x 1).ofLp c) := by
      simp only [PiLp.sub_apply]; ring
    rw [hdiff, hv', hu', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [det3_expand]
  rw [hsub i₀ i₁ 0, hsub i₀ i₁ 1, hsub i₀ i₁ 2,
      hsub j₀ j₁ 0, hsub j₀ j₁ 1, hsub j₀ j₁ 2,
      hsub k₀ k₁ 0, hsub k₀ k₁ 1, hsub k₀ k₁ 2]
  simp only [Fin.sum_univ_three, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
  ring

/-- **HT151 (`s1Tilt_of_facts`)**: when `sig1 = 0`, the first-order tilt signs for `l = 1, 2`
follow unconditionally from `Facts` (`o(5,6,3,0) < 0` and `o(5,6,0,2) < 0`). -/
theorem s1Tilt_of_facts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs1 : det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) = 0) :
    (det3 (x 5 - x 0) (x 6 - x 3) ((1 : ℝ) • (x 6 - x 2) + (x 5 - x 2)) < 0 ∧
     det3 (x 5 - x 0) (x 6 - x 3) ((2 : ℝ) • (x 6 - x 2) + (x 5 - x 2)) < 0 ∧
     det3 (x 5 - x 0) (x 2 - x 6) ((1 : ℝ) • (x 6 - x 3) + (x 5 - x 3)) < 0 ∧
     det3 (x 5 - x 0) (x 2 - x 6) ((2 : ℝ) • (x 6 - x 3) + (x 5 - x 3)) < 0) ∨
    (0 < det3 (x 5 - x 0) (x 6 - x 3) ((1 : ℝ) • (x 6 - x 2) + (x 5 - x 2)) ∧
     0 < det3 (x 5 - x 0) (x 6 - x 3) ((2 : ℝ) • (x 6 - x 2) + (x 5 - x 2)) ∧
     0 < det3 (x 5 - x 0) (x 2 - x 6) ((1 : ℝ) • (x 6 - x 3) + (x 5 - x 3)) ∧
     0 < det3 (x 5 - x 0) (x 2 - x 6) ((2 : ℝ) • (x 6 - x 3) + (x 5 - x 3))) := by
  have H := facts_of_fac F hs ht hx3
  obtain ⟨_, _, ho3, _, ho5⟩ := pierce_of_facts H
  have hE_ne := frameE_det_ne_of_fac F
  let Y := frameY x 1 0 2 6
  have hid23 : ∀ l : ℝ,
      det3 (x 5 - x 0) (x 6 - x 3) (l • (x 6 - x 2) + (x 5 - x 2)) =
        det3 (x 6 - x 5) (x 3 - x 5) (x 0 - x 5) + (l + 1) * det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) := by
    intro l
    simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hid32 : ∀ l : ℝ,
      det3 (x 5 - x 0) (x 2 - x 6) (l • (x 6 - x 3) + (x 5 - x 3)) =
        det3 (x 6 - x 5) (x 0 - x 5) (x 2 - x 5) + (l + 1) * det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) := by
    intro l
    simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have h5630 : det3 (x 6 - x 5) (x 3 - x 5) (x 0 - x 5) =
      (frameE x 1 0 2 6).det * (Matrix.of ![Y 6 - Y 5, Y 3 - Y 5, Y 0 - Y 5]).det :=
    det3_frameY F 5 6 5 3 5 0
  have h5602 : det3 (x 6 - x 5) (x 0 - x 5) (x 2 - x 5) =
      (frameE x 1 0 2 6).det * (Matrix.of ![Y 6 - Y 5, Y 0 - Y 5, Y 2 - Y 5]).det :=
    det3_frameY F 5 6 5 0 5 2
  rcases lt_or_gt_of_ne hE_ne with hE_neg | hE_pos
  · right
    have ha : 0 < det3 (x 6 - x 5) (x 3 - x 5) (x 0 - x 5) := by
      rw [h5630]; exact mul_pos_of_neg_of_neg hE_neg ho5
    have hb : 0 < det3 (x 6 - x 5) (x 0 - x 5) (x 2 - x 5) := by
      rw [h5602]; exact mul_pos_of_neg_of_neg hE_neg ho3
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hid23 1, hs1, mul_zero, add_zero]; exact ha
    · rw [hid23 2, hs1, mul_zero, add_zero]; exact ha
    · rw [hid32 1, hs1, mul_zero, add_zero]; exact hb
    · rw [hid32 2, hs1, mul_zero, add_zero]; exact hb
  · left
    have ha : det3 (x 6 - x 5) (x 3 - x 5) (x 0 - x 5) < 0 := by
      rw [h5630]; exact mul_neg_of_pos_of_neg hE_pos ho5
    have hb : det3 (x 6 - x 5) (x 0 - x 5) (x 2 - x 5) < 0 := by
      rw [h5602]; exact mul_neg_of_pos_of_neg hE_pos ho3
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hid23 1, hs1, mul_zero, add_zero]; exact ha
    · rw [hid23 2, hs1, mul_zero, add_zero]; exact ha
    · rw [hid32 1, hs1, mul_zero, add_zero]; exact hb
    · rw [hid32 2, hs1, mul_zero, add_zero]; exact hb

/-- **HT151 (`s2Tilt_of_facts`)**: when `sig2 = 0`, the first-order tilt signs for `l = 1, 2`
follow unconditionally from `Facts` (`o(5,6,3,0) < 0` and `o(5,6,0,2) < 0`). -/
theorem s2Tilt_of_facts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs2 : det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) = 0) :
    (det3 (x 3 - x 5) (x 0 - x 6) ((1 : ℝ) • (x 6 - x 2) + (x 5 - x 2)) < 0 ∧
     det3 (x 3 - x 5) (x 0 - x 6) ((2 : ℝ) • (x 6 - x 2) + (x 5 - x 2)) < 0 ∧
     0 < det3 (x 2 - x 5) (x 0 - x 6) ((1 : ℝ) • (x 6 - x 3) + (x 5 - x 3)) ∧
     0 < det3 (x 2 - x 5) (x 0 - x 6) ((2 : ℝ) • (x 6 - x 3) + (x 5 - x 3))) ∨
    (0 < det3 (x 3 - x 5) (x 0 - x 6) ((1 : ℝ) • (x 6 - x 2) + (x 5 - x 2)) ∧
     0 < det3 (x 3 - x 5) (x 0 - x 6) ((2 : ℝ) • (x 6 - x 2) + (x 5 - x 2)) ∧
     det3 (x 2 - x 5) (x 0 - x 6) ((1 : ℝ) • (x 6 - x 3) + (x 5 - x 3)) < 0 ∧
     det3 (x 2 - x 5) (x 0 - x 6) ((2 : ℝ) • (x 6 - x 3) + (x 5 - x 3)) < 0) := by
  have H := facts_of_fac F hs ht hx3
  obtain ⟨_, _, ho3, _, ho5⟩ := pierce_of_facts H
  have hE_ne := frameE_det_ne_of_fac F
  let Y := frameY x 1 0 2 6
  have hid23 : ∀ l : ℝ,
      det3 (x 3 - x 5) (x 0 - x 6) (l • (x 6 - x 2) + (x 5 - x 2)) =
        l * det3 (x 6 - x 5) (x 3 - x 5) (x 0 - x 5) + (l + 1) * det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) := by
    intro l
    simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hid32 : ∀ l : ℝ,
      det3 (x 2 - x 5) (x 0 - x 6) (l • (x 6 - x 3) + (x 5 - x 3)) =
        -l * det3 (x 6 - x 5) (x 0 - x 5) (x 2 - x 5) -
          (l + 1) * det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) := by
    intro l
    simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have h5630 : det3 (x 6 - x 5) (x 3 - x 5) (x 0 - x 5) =
      (frameE x 1 0 2 6).det * (Matrix.of ![Y 6 - Y 5, Y 3 - Y 5, Y 0 - Y 5]).det :=
    det3_frameY F 5 6 5 3 5 0
  have h5602 : det3 (x 6 - x 5) (x 0 - x 5) (x 2 - x 5) =
      (frameE x 1 0 2 6).det * (Matrix.of ![Y 6 - Y 5, Y 0 - Y 5, Y 2 - Y 5]).det :=
    det3_frameY F 5 6 5 0 5 2
  rcases lt_or_gt_of_ne hE_ne with hE_neg | hE_pos
  · right
    have ha : 0 < det3 (x 6 - x 5) (x 3 - x 5) (x 0 - x 5) := by
      rw [h5630]; exact mul_pos_of_neg_of_neg hE_neg ho5
    have hb : 0 < det3 (x 6 - x 5) (x 0 - x 5) (x 2 - x 5) := by
      rw [h5602]; exact mul_pos_of_neg_of_neg hE_neg ho3
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hid23 1, hs2, mul_zero, add_zero, one_mul]; exact ha
    · rw [hid23 2, hs2, mul_zero, add_zero]; linarith
    · rw [hid32 1, hs2, mul_zero, sub_zero]; linarith
    · rw [hid32 2, hs2, mul_zero, sub_zero]; linarith
  · left
    have ha : det3 (x 6 - x 5) (x 3 - x 5) (x 0 - x 5) < 0 := by
      rw [h5630]; exact mul_neg_of_pos_of_neg hE_pos ho5
    have hb : det3 (x 6 - x 5) (x 0 - x 5) (x 2 - x 5) < 0 := by
      rw [h5602]; exact mul_neg_of_pos_of_neg hE_pos ho3
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hid23 1, hs2, mul_zero, add_zero, one_mul]; exact ha
    · rw [hid23 2, hs2, mul_zero, add_zero]; linarith
    · rw [hid32 1, hs2, mul_zero, sub_zero]; linarith
    · rw [hid32 2, hs2, mul_zero, sub_zero]; linarith

/-- **HT151 (`isRupert_mid_quad_s1_zero_of_facts`)**: `σ₁ = 0` (`σ₂ ≠ 0`) on a middle shape
without any `S1Tilt` hypothesis. -/
theorem isRupert_mid_quad_s1_zero_of_facts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hB' : ⟪F.N 1, x 3 - x 2⟫ < 0)
    (hE' : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (hs1 : det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) = 0)
    (hs2 : det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) ≠ 0)
    (hdist : ∀ i ∈ ({0, 5, 6, 2, 3} : Finset (Fin 7)),
      ∀ j ∈ ({0, 5, 6, 2, 3} : Finset (Fin 7)), i ≠ j →
      (¬ (i = 2 ∧ j = 3)) → (¬ (i = 3 ∧ j = 2)) →
      ⟪x i - x j, x 3 - x 2⟫ ≠ 0) :
    IsRupert (univ.image x) := by
  -- Wait: `s1Tilt_of_facts` proves the `32` tilt with `x 5 - x 3` (which matches `MidQuad2`!),
  -- and `hpierce_of_facts` gives `hpierce`.
  exact isRupert_mid_quad_s1_zero F hB' hE' hs1 hs2
    (s1Tilt_of_facts F hs ht hx3 hs1)
    (hpierce_of_facts F hs ht hx3) hdist

/-- **HT151 (`isRupert_mid_quad_s2_zero_of_facts`)**: `σ₂ = 0` (`σ₁ ≠ 0`) on a middle shape
without any `S2Tilt` hypothesis. -/
theorem isRupert_mid_quad_s2_zero_of_facts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hB' : ⟪F.N 1, x 3 - x 2⟫ < 0)
    (hE' : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (hs1 : det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2) ≠ 0)
    (hs2 : det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2) = 0)
    (hdist : ∀ i ∈ ({0, 5, 6, 2, 3} : Finset (Fin 7)),
      ∀ j ∈ ({0, 5, 6, 2, 3} : Finset (Fin 7)), i ≠ j →
      (¬ (i = 2 ∧ j = 3)) → (¬ (i = 3 ∧ j = 2)) →
      ⟪x i - x j, x 3 - x 2⟫ ≠ 0) :
    IsRupert (univ.image x) :=
  isRupert_mid_quad_s2_zero F hB' hE' hs1 hs2
    (s2Tilt_of_facts F hs ht hx3 hs2)
    (hpierce_of_facts F hs ht hx3) hdist

#print axioms s1Tilt_of_facts
#print axioms s2Tilt_of_facts
#print axioms isRupert_mid_quad_s1_zero_of_facts
#print axioms isRupert_mid_quad_s2_zero_of_facts

/-! ### Part 2: Fixed (non-vacuous) `g = 0` leaf (`isRupert_mid_quad_g0_fixed`) -/

/-- Pentagon rim at view `32` (`u' = x 2 - x 3`) when `g = 0` and facet `E = 4 = {0,4,6}`
is turned UP (`0 < ⟪F.N 4, d32⟫`): `0, 5, 2, 6, 4`. -/
def cPent32 : ZMod 5 → Fin 7 := ![0, 5, 2, 6, 4]

/-- Up facets at view `32` with `E = 4` turned up: `{A, B, C, E, F} = {0, 1, 2, 4, 5}`. -/
def U32' : Finset (Fin 9) := {0, 1, 2, 4, 5}

/-- Down facets at view `32` with `E = 4` turned up: `{D, G, H, I} = {3, 6, 7, 8}`. -/
def Dn32' : Finset (Fin 9) := {3, 6, 7, 8}

theorem inj_cPent32 : Function.Injective cPent32 := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

theorem cyc_cPent32 : S0xCycUD s0x_S24 cPent32 U32' Dn32' := by decide

private lemma exists_tilt_Wv_ne_two {W u v₁ v₂ : ℝ³} (hW : W ≠ 0)
    (hbasis : ⟪W, u⟫ = 0 → ⟪W, v₁⟫ = 0 → ⟪W, v₂⟫ = 0 → False)
    {l₁ l₂ : ℝ} (hl : l₁ ≠ l₂) :
    ⟪W, u⟫ ≠ 0 ∨ ⟪W, l₁ • v₁ + v₂⟫ ≠ 0 ∨ ⟪W, l₂ • v₁ + v₂⟫ ≠ 0 := by
  by_contra h
  push_neg at h
  rcases h with ⟨hu, h1, h2⟩
  rw [inner_add_right, real_inner_smul_right] at h1 h2
  have hv1 : ⟪W, v₁⟫ = 0 := by
    have hsub : (l₁ - l₂) * ⟪W, v₁⟫ = 0 := by linarith
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hl)
  have hv2 : ⟪W, v₂⟫ = 0 := by rw [hv1, mul_zero, zero_add] at h1; exact h1
  exact hbasis hu hv1 hv2

private lemma ev_inner_ne_zero' {W u d : ℝ³} (hW : ⟪W, u⟫ ≠ 0 ∨ ⟪W, d⟫ ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪W, u + ε • d⟫ ≠ 0 := by
  rcases hW with hu | hd
  · have hcont : Continuous (fun ε : ℝ => ⟪W, u + ε • d⟫) := by
      simp only [inner_add_right, real_inner_smul_right]; fun_prop
    exact (hcont.continuousAt.eventually (isOpen_ne.mem_nhds (by simpa using hu))).filter_mono
      nhdsWithin_le_nhds
  · have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ)
        (if ⟪W, u⟫ / ⟪W, d⟫ < 0 then -⟪W, u⟫ / ⟪W, d⟫ else 1) := by
      have hpos : 0 < if ⟪W, u⟫ / ⟪W, d⟫ < 0 then -⟪W, u⟫ / ⟪W, d⟫ else 1 := by
        split_ifs with hlt
        · rw [neg_div]; linarith
        · norm_num
      exact Ioo_mem_nhdsGT hpos
    refine hev.mono fun ε hε h0 => ?_
    rw [inner_add_right, real_inner_smul_right] at h0
    have hε0 : 0 < ε := hε.1
    have hε_eq : ε = -⟪W, u⟫ / ⟪W, d⟫ := by field_simp [hd]; linarith
    split_ifs at hε with hlt
    · linarith [hε.2]
    · have : ⟪W, u⟫ / ⟪W, d⟫ = -ε := by rw [hε_eq]; ring
      linarith

/-- At `view 23` with `g = 0` (`⟪F.N 4, x 3 - x 2⟫ = 0`), choosing `l > 0` sufficiently
large automatically turns facet `E = 4` UP (`0 < ⟪F.N 4, l • (x 6 - x 2) + (x 5 - x 2)⟫`). -/
private lemma isRupert_mid_g0_23 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hB' : ⟪F.N 1, x 3 - x 2⟫ < 0)
    (hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    {a b : ZMod 4}
    (hpp : ∀ l : ℝ, 0 < l → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ParPairAt (fun i => x (cQuad23 i)) ((x 3 - x 2) + ε • (l • (x 6 - x 2) + (x 5 - x 2))) a b)
    (hz : DepthSepZ (fun i => ⟪x (cQuad23 i), x 3 - x 2⟫) a b) :
    IsRupert (univ.image x) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  have hJp : x 3 ≠ x 2 := fun h => absurd (hx h) (by decide)
  have hn46 : 0 < ⟪F.N 4, x 6 - x 2⟫ := by
    rw [F.inner_sub, F.zero 4 6 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 4 2 (by decide))
  let l1 : ℝ := max 1 (|⟪F.N 4, x 5 - x 2⟫| / ⟪F.N 4, x 6 - x 2⟫ + 1)
  let l2 : ℝ := l1 + 1
  have hl1 : 0 < l1 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hl2 : 0 < l2 := by linarith
  have h12 : l1 ≠ l2 := by dsimp [l2]; linarith
  have hW0 : Wv (x (cQuad23 (a + 1)) - x (cQuad23 a)) (x (cQuad23 b) - x (cQuad23 a)) ≠ 0 := by
    obtain ⟨ε₁, hpp₁, _⟩ := ((hpp l1 hl1).and self_mem_nhdsWithin).exists
    exact @Wv_ne_zero_of_parPairAt 4 _ (by omega) (fun i => x (cQuad23 i)) _ a b hpp₁
  have hW := exists_tilt_Wv_ne_two hW0 (fun hu hv1 hv2 =>
    hW0 (eq_zero_of_perp_edgeFrame F hJp (F₁ := 6) (F₂ := 7) (v₁ := 6) (v₂ := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hu hv1 hv2)) h12
  have hE_tilt : ∀ l : ℝ, l1 ≤ l → 0 < ⟪F.N 4, l • (x 6 - x 2) + (x 5 - x 2)⟫ := by
    intro l hl
    rw [inner_add_right, real_inner_smul_right]
    have hge : |⟪F.N 4, x 5 - x 2⟫| / ⟪F.N 4, x 6 - x 2⟫ + 1 ≤ l :=
      le_trans (le_max_right _ _) hl
    have hmul : |⟪F.N 4, x 5 - x 2⟫| + ⟪F.N 4, x 6 - x 2⟫ ≤ l * ⟪F.N 4, x 6 - x 2⟫ := by
      have := mul_le_mul_of_nonneg_right hge hn46.le
      rw [add_mul, div_mul_cancel₀ _ hn46.ne', one_mul] at this
      exact this
    linarith [neg_abs_le (⟪F.N 4, x 5 - x 2⟫)]
  have hcell : ∀ l : ℝ, 0 < l → l1 ≤ l →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F U23 Dn23 ((x 3 - x 2) + ε • (l • (x 6 - x 2) + (x 5 - x 2))) := by
    intro l hl hll1
    refine ev_cellAt_tilt F (fun t ht => ?_) (fun t ht => ?_)
    · fin_cases t <;> simp [U23] at ht <;> dsimp
      · left; rw [F.inner_sub, F.zero 3 3 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 3 2 (by decide))
      · right; exact ⟨hE0, hE_tilt l hll1⟩
      · left; rw [F.inner_sub, F.zero 8 3 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 8 2 (by decide))
    · by_cases h6 : t = 6
      · subst h6; refine Or.inr ⟨?_, evTilt_back₁ F (by decide) (by decide) 5 hl⟩
        rw [F.inner_sub, F.zero _ _ (by decide), F.zero _ _ (by decide), sub_zero]
      · by_cases h7 : t = 7
        · subst h7; refine Or.inr ⟨?_, evTilt_back₂ F (by decide) 6 (by decide) hl.le⟩
          rw [F.inner_sub, F.zero _ _ (by decide), F.zero _ _ (by decide), sub_zero]
        · left
          fin_cases t <;> simp [Dn23] at ht <;> dsimp
          · rw [F.inner_sub, F.zero 0 2 (by decide), sub_zero]; exact F.neg 0 3 (by decide)
          · exact hB'
          · rw [F.inner_sub, F.zero 2 2 (by decide), sub_zero]; exact F.neg 2 3 (by decide)
          · rw [F.inner_sub, F.zero 5 2 (by decide), sub_zero]; exact F.neg 5 3 (by decide)
          · exact absurd rfl h6
          · exact absurd rfl h7
  rcases hW with hWu | hW1 | hW2
  · obtain ⟨ε, hC, hppε, hzε, hWε⟩ := ((hcell l1 hl1 le_rfl).and ((hpp l1 hl1).and
      ((FaceCircle.ev_depthSepZ _ hz).and (ev_inner_ne_zero' (Or.inl hWu))))).exists
    exact isRupert_of_cellAt_depthSep_torque F hx (by norm_num) inj_cQuad23 cyc_cQuad23 hC
      (depthSepAt_of hppε hzε) hWε
  · obtain ⟨ε, hC, hppε, hzε, hWε⟩ := ((hcell l1 hl1 le_rfl).and ((hpp l1 hl1).and
      ((FaceCircle.ev_depthSepZ _ hz).and (ev_inner_ne_zero' (Or.inr hW1))))).exists
    exact isRupert_of_cellAt_depthSep_torque F hx (by norm_num) inj_cQuad23 cyc_cQuad23 hC
      (depthSepAt_of hppε hzε) hWε
  · obtain ⟨ε, hC, hppε, hzε, hWε⟩ := ((hcell l2 hl2 (by dsimp [l2]; linarith)).and ((hpp l2 hl2).and
      ((FaceCircle.ev_depthSepZ _ hz).and (ev_inner_ne_zero' (Or.inr hW2))))).exists
    exact isRupert_of_cellAt_depthSep_torque F hx (by norm_num) inj_cQuad23 cyc_cQuad23 hC
      (depthSepAt_of hppε hzε) hWε

/-- At `view 32` with `g = 0` (`⟪F.N 4, x 3 - x 2⟫ = 0`), facet `E = 4` is in `U32'`
on the pentagon rim `cPent32 = ![0, 5, 2, 6, 4]` and is automatically turned UP for `l = 1, 2`. -/
private lemma isRupert_mid_g0_32 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hB' : ⟪F.N 1, x 3 - x 2⟫ < 0)
    (hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    {a b : ZMod 5}
    (hpp1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ParPairAt (fun i => x (cPent32 i)) ((x 2 - x 3) + ε • ((1 : ℝ) • (x 6 - x 3) + (x 0 - x 3))) a b)
    (hpp2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ParPairAt (fun i => x (cPent32 i)) ((x 2 - x 3) + ε • ((2 : ℝ) • (x 6 - x 3) + (x 0 - x 3))) a b)
    (hz : DepthSepZ (fun i => ⟪x (cPent32 i), x 2 - x 3⟫) a b) :
    IsRupert (univ.image x) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  have hJp : x 2 ≠ x 3 := fun h => absurd (hx h) (by decide)
  obtain ⟨ε₁, hpp₁, _⟩ := (hpp1.and self_mem_nhdsWithin).exists
  have hW0 : Wv (x (cPent32 (a + 1)) - x (cPent32 a)) (x (cPent32 b) - x (cPent32 a)) ≠ 0 :=
    @Wv_ne_zero_of_parPairAt 5 _ (by omega) (fun i => x (cPent32 i)) _ a b hpp₁
  obtain ⟨l, hl12, hW⟩ := exists_tilt_Wv_ne hW0 (fun hu hv1 hv2 =>
    eq_zero_of_perp_edgeFrame F hJp (F₁ := 6) (F₂ := 7) (v₁ := 6) (v₂ := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hu hv1 hv2)
  have hU32' : ∀ l : ℝ, 0 < l → ∀ t ∈ U32', 0 < ⟪F.N t, x 2 - x 3⟫ ∨
      (⟪F.N t, x 2 - x 3⟫ = 0 ∧ 0 < ⟪F.N t, l • (x 6 - x 3) + (x 0 - x 3)⟫) := by
    intro l hl t ht
    fin_cases t <;> simp [U32'] at ht <;> dsimp
    · left; rw [F.inner_sub, F.zero 0 2 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 0 3 (by decide))
    · left; have heq : ⟪F.N 1, x 2 - x 3⟫ = -⟪F.N 1, x 3 - x 2⟫ := by rw [← inner_neg_right]; simp
      rw [heq]; exact neg_pos.mpr hB'
    · left; rw [F.inner_sub, F.zero 2 2 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 2 3 (by decide))
    · right
      refine ⟨?_, ?_⟩
      · have heq : ⟪F.N 4, x 2 - x 3⟫ = -⟪F.N 4, x 3 - x 2⟫ := by rw [← inner_neg_right]; simp
        rw [heq, hE0, neg_zero]
      · rw [inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub,
          F.zero 4 6 (by decide), F.zero 4 0 (by decide)]
        have h3 : 0 < -F.f 4 (x 3) := neg_pos.mpr (F.neg 4 3 (by decide))
        nlinarith
    · left; rw [F.inner_sub, F.zero 5 2 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 5 3 (by decide))
  have hD32' : ∀ t ∈ Dn32', t ≠ 6 → t ≠ 7 → ⟪F.N t, x 2 - x 3⟫ < 0 ∨
      (⟪F.N t, x 2 - x 3⟫ = 0 ∧ ⟪F.N t, l • (x 6 - x 3) + (x 0 - x 3)⟫ < 0) := by
    intro t ht h6 h7
    fin_cases t <;> simp [Dn32'] at ht <;> dsimp
    · left; rw [F.inner_sub, F.zero 3 3 (by decide), sub_zero]; exact F.neg 3 2 (by decide)
    · exact absurd rfl h6
    · exact absurd rfl h7
    · left; rw [F.inner_sub, F.zero 8 3 (by decide), sub_zero]; exact F.neg 8 2 (by decide)
  rcases hl12 with rfl | rfl
  · exact isRupert_edgeView_link_torque_tilt F hx (by norm_num) inj_cPent32 cyc_cPent32
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) zero_lt_one
      (hU32' 1 zero_lt_one) hD32' ((hpp1.and (FaceCircle.ev_depthSepZ _ hz)).mono fun _ h =>
        depthSepAt_of h.1 h.2) (by simpa using hW)
  · exact isRupert_edgeView_link_torque_tilt F hx (by norm_num) inj_cPent32 cyc_cPent32
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
      (hU32' 2 (by norm_num)) hD32' ((hpp2.and (FaceCircle.ev_depthSepZ _ hz)).mono fun _ h =>
        depthSepAt_of h.1 h.2) (by simpa using hW)

/-! #### 6-point cover check for `g = 0` (`23 quad` + `32 pent` + `C1` + `C2`) -/

private def depthSepZBool (c : List (Fin 6)) (a b : Nat) (rk : Fin 6 → Nat) : Bool :=
  let k := c.length
  let d := (a + k - b) % k
  let zb := rk (c.getD b 0)
  ((List.range d).all (fun s => zb < rk (c.getD ((b + (s + 1)) % k) 0)) &&
   (List.range (k - 1 - d)).all (fun s => rk (c.getD ((b + (d + 1 + s)) % k) 0) < zb)) ||
  ((List.range d).all (fun s => rk (c.getD ((b + (s + 1)) % k) 0) < zb) &&
   (List.range (k - 1 - d)).all (fun s => zb < rk (c.getD ((b + (d + 1 + s)) % k) 0)))

def p23List : List (List Nat) :=
  [[3, 3, 0, 2], [3, 0, 0, 1], [2, 0, 1, 1], [2, 3, 1, 2]]

def p32List : List Nat := [3, 3, 0, 2, 2]

def p23Z (pi a : ZMod 4) : ZMod 4 :=
  ((p23List.getD pi.val []).getD a.val 0 : ZMod 4)

def p32Z (a : ZMod 5) : ZMod 5 :=
  (p32List.getD a.val 0 : ZMod 5)

private def g0OrderOK (p : List (Fin 6)) : Bool :=
  let rk : Fin 6 → Nat := fun v => p.idxOf v
  -- indices: 0->0, 1->5, 2->6, 3->2, 4->3, 5->4
  let z0 := rk 0; let z5 := rk 1; let z6 := rk 2
  let z2 := rk 3; let z3 := rk 4; let z4 := rk 5
  if z2 > z3 then true
  else if (z0 < z5 && z2 < z5 && z3 < z5 && z0 < z6 && z2 < z6 && z3 < z6) ||
          (z5 < z0 && z5 < z2 && z5 < z3 && z6 < z0 && z6 < z2 && z6 < z3) then true
  else if (z0 < z2 && z3 < z2 && z6 < z2 && z0 < z4 && z3 < z4 && z6 < z4) ||
          (z2 < z0 && z2 < z3 && z2 < z6 && z4 < z0 && z4 < z3 && z4 < z6) then true
  else
    let c23 : List (Fin 6) := [0, 1, 4, 2]
    let c32 : List (Fin 6) := [0, 1, 3, 2, 5]
    p23List.all (fun pat =>
      (List.range 4).any (fun a => depthSepZBool c23 a (pat.getD a 0) rk) ||
      (List.range 5).any (fun a => depthSepZBool c32 a (p32List.getD a 0) rk))

private def insAll {α : Type} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insAll x ys).map (y :: ·)

private def permsList {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (permsList xs).flatMap (insAll x)

private lemma append_cons_mem_insAll {α : Type} (x : α) (l₁ l₂ : List α) :
    l₁ ++ x :: l₂ ∈ insAll x (l₁ ++ l₂) := by
  induction l₁ with
  | nil => cases l₂ <;> simp [insAll]
  | cons y ys ih =>
    simp only [List.cons_append, insAll, List.mem_cons, List.mem_map]
    right; exact ⟨ys ++ x :: l₂, ih, rfl⟩

private lemma mem_permsList_of_perm {α : Type} [DecidableEq α] {l r : List α}
    (h : l.Perm r) : l ∈ permsList r := by
  induction r generalizing l with
  | nil => rw [List.Perm.eq_nil h]; exact List.mem_singleton_self _
  | cons x xs ih =>
    have hx : x ∈ l := h.mem_iff.mpr (List.mem_cons_self)
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
    have hperm : (l₁ ++ l₂).Perm xs := by
      have h1 : (x :: (l₁ ++ l₂)).Perm (l₁ ++ x :: l₂) := List.perm_middle.symm
      exact (List.perm_cons x).mp (h1.trans h)
    simp only [permsList, List.mem_flatMap]
    exact ⟨l₁ ++ l₂, ih hperm, append_cons_mem_insAll x l₁ l₂⟩

private theorem g0_cover_decide :
    (permsList [1, 2, 3, 4, 5]).all (fun q => (insAll 0 q).all g0OrderOK) = true := by
  decide

private lemma depthSepZ_of_depthSepZBool {k : ℕ} [NeZero k] (c : List (Fin 6)) (hc : c.length = k)
    (a b : Fin k) (rk : Fin 6 → Nat) (z : ZMod k → ℝ)
    (hrk : ∀ i j : Fin k, rk (c.getD i.val 0) < rk (c.getD j.val 0) ↔ z (i.val : ZMod k) < z (j.val : ZMod k))
    (h : depthSepZBool c a.val b.val rk = true) :
    DepthSepZ z (a.val : ZMod k) (b.val : ZMod k) := by
  have hval : ((a.val : ZMod k) - (b.val : ZMod k)).val = (a.val + k - b.val) % k := by
    rw [← ZMod.val_natCast (n := k) (a.val + k - b.val)]
    congr 1
    have hk : ((k : ℕ) : ZMod k) = 0 := ZMod.natCast_self k
    have hle : b.val ≤ a.val + k := by omega
    rw [Nat.cast_sub hle, Nat.cast_add, hk, add_zero]
  dsimp [depthSepZBool] at h
  rw [hc] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  have hcast : ∀ s : ℕ, ((b.val : ZMod k) + (s : ZMod k)) = (((b.val + s) % k : ℕ) : ZMod k) := by
    intro s; rw [← Nat.cast_add, ZMod.natCast_mod]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [hval]
    refine ⟨fun s hs0 hsd => ?_, fun s hsd hsk => ?_⟩
    · have hs' : s - 1 < (a.val + k - b.val) % k := by omega
      have hlt := (hrk b ⟨(b.val + s) % k, Nat.mod_lt _ (NeZero.pos k)⟩).mp
        (by simpa [show s - 1 + 1 = s by omega] using h1 (s - 1) hs')
      rwa [hcast]
    · have hdk : (a.val + k - b.val) % k < k := Nat.mod_lt _ (NeZero.pos k)
      have hs' : s - ((a.val + k - b.val) % k + 1) < k - 1 - (a.val + k - b.val) % k := by omega
      have hlt := (hrk ⟨(b.val + s) % k, Nat.mod_lt _ (NeZero.pos k)⟩ b).mp
        (by simpa [show (a.val + k - b.val) % k + 1 + (s - ((a.val + k - b.val) % k + 1)) = s by omega] using h2 _ hs')
      rwa [hcast]
  · right; rw [hval]
    refine ⟨fun s hs0 hsd => ?_, fun s hsd hsk => ?_⟩
    · have hs' : s - 1 < (a.val + k - b.val) % k := by omega
      have hlt := (hrk ⟨(b.val + s) % k, Nat.mod_lt _ (NeZero.pos k)⟩ b).mp
        (by simpa [show s - 1 + 1 = s by omega] using h1 (s - 1) hs')
      rwa [hcast]
    · have hdk : (a.val + k - b.val) % k < k := Nat.mod_lt _ (NeZero.pos k)
      have hs' : s - ((a.val + k - b.val) % k + 1) < k - 1 - (a.val + k - b.val) % k := by omega
      have hlt := (hrk b ⟨(b.val + s) % k, Nat.mod_lt _ (NeZero.pos k)⟩).mp
        (by simpa [show (a.val + k - b.val) % k + 1 + (s - ((a.val + k - b.val) % k + 1)) = s by omega] using h2 _ hs')
      rwa [hcast]

private lemma g0_cover (pi : ZMod 4) {z0 z5 z6 z2 z3 z4 : ℝ}
    (hz23 : z2 < z3)
    (h05 : z0 ≠ z5) (h06 : z0 ≠ z6) (h02 : z0 ≠ z2) (h03 : z0 ≠ z3) (h04 : z0 ≠ z4)
    (h56 : z5 ≠ z6) (h52 : z5 ≠ z2) (h53 : z5 ≠ z3) (h54 : z5 ≠ z4)
    (h62 : z6 ≠ z2) (h63 : z6 ≠ z3) (h64 : z6 ≠ z4)
    (h24 : z2 ≠ z4) (h34 : z3 ≠ z4)
    (hc1 : ¬ ((z0 < z5 ∧ z2 < z5 ∧ z3 < z5 ∧ z0 < z6 ∧ z2 < z6 ∧ z3 < z6) ∨
              (z5 < z0 ∧ z5 < z2 ∧ z5 < z3 ∧ z6 < z0 ∧ z6 < z2 ∧ z6 < z3)))
    (hc2 : ¬ ((z0 < z2 ∧ z3 < z2 ∧ z6 < z2 ∧ z0 < z4 ∧ z3 < z4 ∧ z6 < z4) ∨
              (z2 < z0 ∧ z2 < z3 ∧ z2 < z6 ∧ z4 < z0 ∧ z4 < z3 ∧ z4 < z6))) :
    (∃ a : ZMod 4, DepthSepZ (MidQuad.z4 z0 z5 z3 z6) a (p23Z pi a)) ∨
    (∃ a : ZMod 5, DepthSepZ ![z0, z5, z2, z6, z4] a (p32Z a)) := by
  -- Map `Fin 6 → ℝ` to ranks via `z` and sort to a permutation in `List.permutations (List.finRange 6)`
  let zv : Fin 6 → ℝ := ![z0, z5, z6, z2, z3, z4]
  have hzv_inj : Function.Injective zv := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by
      first | exact h05 | exact h06 | exact h02 | exact h03 | exact h04 |
              exact h56 | exact h52 | exact h53 | exact h54 |
              exact h62 | exact h63 | exact h64 |
              exact hz23.ne | exact h24 | exact h34 |
              exact h05.symm | exact h06.symm | exact h02.symm | exact h03.symm | exact h04.symm |
              exact h56.symm | exact h52.symm | exact h53.symm | exact h54.symm |
              exact h62.symm | exact h63.symm | exact h64.symm |
              exact hz23.ne.symm | exact h24.symm | exact h34.symm)
  let p := (List.finRange 6).insertionSort (fun a b => decide (zv a ≤ zv b) = true)
  have hp_perm : p.Perm (List.finRange 6) := List.perm_insertionSort _ _
  have hp_mem' : p ∈ (permsList [1, 2, 3, 4, 5]).flatMap (insAll 0) :=
    mem_permsList_of_perm (by simpa [List.finRange] using hp_perm)
  obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hp_mem'
  have hok : g0OrderOK p = true :=
    List.all_eq_true.mp (List.all_eq_true.mp g0_cover_decide q hq) p hpq
  have hp_nodup : p.Nodup := hp_perm.nodup_iff.mpr (List.nodup_finRange 6)
  have hp_sorted : p.Pairwise (fun a b => zv a ≤ zv b) :=
    (List.pairwise_insertionSort (fun a b => decide (zv a ≤ zv b) = true) (List.finRange 6)).imp
      (fun h => of_decide_eq_true h)
  have hidx_lt : ∀ u v : Fin 6, p.idxOf u < p.idxOf v ↔ zv u < zv v := by
    intro u v
    have hu_mem : u ∈ p := hp_perm.mem_iff.mpr (List.mem_finRange u)
    have hv_mem : v ∈ p := hp_perm.mem_iff.mpr (List.mem_finRange v)
    have hu_lt : p.idxOf u < p.length := List.idxOf_lt_length_iff.mpr hu_mem
    have hv_lt : p.idxOf v < p.length := List.idxOf_lt_length_iff.mpr hv_mem
    constructor
    · intro hlt
      have hle : zv (p[p.idxOf u]) ≤ zv (p[p.idxOf v]) :=
        List.pairwise_iff_getElem.mp hp_sorted (p.idxOf u) (p.idxOf v) hu_lt hv_lt hlt
      rw [List.getElem_idxOf hu_lt, List.getElem_idxOf hv_lt] at hle
      have huv : u ≠ v := fun h => by subst h; exact hlt.ne rfl
      exact lt_of_le_of_ne hle (fun heq => huv (hzv_inj heq))
    · intro hlt
      by_contra hge
      have hle : p.idxOf v ≤ p.idxOf u := Nat.le_of_not_lt hge
      rcases eq_or_lt_of_le hle with heq | hlt'
      · have : p[p.idxOf v] = p[p.idxOf u] := by simp [heq]
        rw [List.getElem_idxOf hv_lt, List.getElem_idxOf hu_lt] at this
        subst this; exact hlt.ne rfl
      · have hzle : zv (p[p.idxOf v]) ≤ zv (p[p.idxOf u]) :=
          List.pairwise_iff_getElem.mp hp_sorted (p.idxOf v) (p.idxOf u) hv_lt hu_lt hlt'
        rw [List.getElem_idxOf hu_lt, List.getElem_idxOf hv_lt] at hzle
        linarith
  -- Unpack `hok : g0OrderOK p = true`
  dsimp [g0OrderOK] at hok
  have h23_false : !(p.idxOf 3 > p.idxOf 4) := by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    exact (hidx_lt 3 4).mpr hz23 |>.le
  have h23_not : ¬ (p.idxOf 3 > p.idxOf 4) := fun h => hz23.asymm ((hidx_lt 4 3).mp h)
  have hc1_false : ((p.idxOf 0 < p.idxOf 1 && p.idxOf 3 < p.idxOf 1 && p.idxOf 4 < p.idxOf 1 &&
      p.idxOf 0 < p.idxOf 2 && p.idxOf 3 < p.idxOf 2 && p.idxOf 4 < p.idxOf 2) ||
      (p.idxOf 1 < p.idxOf 0 && p.idxOf 1 < p.idxOf 3 && p.idxOf 1 < p.idxOf 4 &&
      p.idxOf 2 < p.idxOf 0 && p.idxOf 2 < p.idxOf 3 && p.idxOf 2 < p.idxOf 4)) = false :=
    Bool.eq_false_iff.mpr fun h => by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc, hidx_lt] at h
      exact hc1 (by simpa [zv, and_assoc] using h)
  have hc2_false : ((p.idxOf 0 < p.idxOf 3 && p.idxOf 4 < p.idxOf 3 && p.idxOf 2 < p.idxOf 3 &&
      p.idxOf 0 < p.idxOf 5 && p.idxOf 4 < p.idxOf 5 && p.idxOf 2 < p.idxOf 5) ||
      (p.idxOf 3 < p.idxOf 0 && p.idxOf 3 < p.idxOf 4 && p.idxOf 3 < p.idxOf 2 &&
      p.idxOf 5 < p.idxOf 0 && p.idxOf 5 < p.idxOf 4 && p.idxOf 5 < p.idxOf 2)) = false :=
    Bool.eq_false_iff.mpr fun h => by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc, hidx_lt] at h
      exact hc2 (by simpa [zv, and_assoc] using h)
  rw [ite_eq_right h23_not,
      ite_eq_right (by rw [hc1_false]; decide),
      ite_eq_right (by rw [hc2_false]; decide)] at hok
  have hpat_mem : p23List.getD pi.val [] ∈ p23List := by
    fin_cases pi <;> decide
  have hok' := List.all_eq_true.mp hok _ hpat_mem
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range] at hok'
  rcases hok' with ⟨a, ha4, hds⟩ | ⟨a, ha5, hds⟩
  · left
    have hb4 : (p23List.getD pi.val []).getD a 0 < 4 := by
      fin_cases pi <;> interval_cases a <;> decide
    refine ⟨(a : ZMod 4), ?_⟩
    have hrk : ∀ i j : Fin 4,
        p.idxOf ([0, 1, 4, 2].getD i.val 0) < p.idxOf ([0, 1, 4, 2].getD j.val 0) ↔
        MidQuad.z4 z0 z5 z3 z6 (i.val : ZMod 4) < MidQuad.z4 z0 z5 z3 z6 (j.val : ZMod 4) := by
      intro i j
      rw [hidx_lt]
      fin_cases i <;> fin_cases j <;> simp [zv, MidQuad.z4]
    have hres := depthSepZ_of_depthSepZBool [0, 1, 4, 2] rfl ⟨a, ha4⟩
      ⟨(p23List.getD pi.val []).getD a 0, hb4⟩ (fun v => p.idxOf v) (MidQuad.z4 z0 z5 z3 z6) hrk hds
    simpa [p23Z, ZMod.val_natCast, Nat.mod_eq_of_lt ha4] using hres
  · right
    have hb5 : p32List.getD a 0 < 5 := by
      interval_cases a <;> decide
    refine ⟨(a : ZMod 5), ?_⟩
    have hrk : ∀ i j : Fin 5,
        p.idxOf ([0, 1, 3, 2, 5].getD i.val 0) < p.idxOf ([0, 1, 3, 2, 5].getD j.val 0) ↔
        ![z0, z5, z2, z6, z4] (i.val : ZMod 5) < ![z0, z5, z2, z6, z4] (j.val : ZMod 5) := by
      intro i j
      rw [hidx_lt]
      fin_cases i <;> fin_cases j <;> simp [zv]
    have hres := depthSepZ_of_depthSepZBool [0, 1, 3, 2, 5] rfl ⟨a, ha5⟩
      ⟨p32List.getD a 0, hb5⟩ (fun v => p.idxOf v) ![z0, z5, z2, z6, z4] hrk hds
    simpa [p32Z, ZMod.val_natCast, Nat.mod_eq_of_lt ha5] using hres

/-- **HT151 (`isRupert_mid_quad_g0_fixed`)**: non-vacuous replacement for `isRupert_mid_quad_g0`.
At `g = 0` (`⟪F.N 4, x 3 - x 2⟫ = 0`), view `23` (`cQuad23`, existential `l > 0`) and
view `32` (`cPent32 = ![0, 5, 2, 6, 4]` with `E ∈ U32'`, `l = 1, 2`) both turn `E` UP,
and together with `hpierce1` (`{5, 6} | {0, 2, 3}`, from `Facts`) and `hpierce2` (`{2, 4} | {0, 3, 6}`)
close all depth orders of `{0, 5, 6, 2, 3, 4}`.
Satisfied by witness shape `P001_a_1` perturbed onto `g = 0`. -/
theorem isRupert_mid_quad_g0_fixed {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hB' : ⟪F.N 1, x 3 - x 2⟫ < 0)
    (hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    (hpar23 : ∃ pi : ZMod 4, ∀ a : ZMod 4,
      ∀ l : ℝ, 0 < l → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ParPairAt (fun i => x (cQuad23 i)) ((x 3 - x 2) + ε • (l • (x 6 - x 2) + (x 5 - x 2))) a (p23Z pi a))
    (hpar32 : ∀ a : ZMod 5,
      (∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ParPairAt (fun i => x (cPent32 i)) ((x 2 - x 3) + ε • ((1 : ℝ) • (x 6 - x 3) + (x 0 - x 3))) a (p32Z a)) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ParPairAt (fun i => x (cPent32 i)) ((x 2 - x 3) + ε • ((2 : ℝ) • (x 6 - x 3) + (x 0 - x 3))) a (p32Z a)))
    (hpierce1 : ∃ a0 a2 a3 m5 m6 : ℝ, 0 < a0 ∧ 0 < a2 ∧ 0 < a3 ∧ 0 < m5 ∧ 0 < m6 ∧
      a0 + a2 + a3 = 1 ∧ m5 + m6 = 1 ∧
      a0 • x 0 + a2 • x 2 + a3 • x 3 = m5 • x 5 + m6 • x 6)
    (hpierce2 : ∃ a0 a3 a6 m2 m4 : ℝ, 0 < a0 ∧ 0 < a3 ∧ 0 < a6 ∧ 0 < m2 ∧ 0 < m4 ∧
      a0 + a3 + a6 = 1 ∧ m2 + m4 = 1 ∧
      a0 • x 0 + a3 • x 3 + a6 • x 6 = m2 • x 2 + m4 • x 4)
    (hdist : ∀ i ∈ ({0, 5, 6, 2, 3, 4} : Finset (Fin 7)),
      ∀ j ∈ ({0, 5, 6, 2, 3, 4} : Finset (Fin 7)), i ≠ j →
      (¬ (i = 2 ∧ j = 3)) → (¬ (i = 3 ∧ j = 2)) →
      ⟪x i - x j, x 3 - x 2⟫ ≠ 0) :
    IsRupert (univ.image x) := by
  let u : ℝ³ := x 3 - x 2
  let z : Fin 7 → ℝ := fun i => ⟪x i, u⟫
  have hne : ∀ i j : Fin 7, i ∈ ({0, 5, 6, 2, 3, 4} : Finset (Fin 7)) →
      j ∈ ({0, 5, 6, 2, 3, 4} : Finset (Fin 7)) → i ≠ j →
      (¬ (i = 2 ∧ j = 3)) → (¬ (i = 3 ∧ j = 2)) → z i ≠ z j := by
    intro i j hi hj hij h23 h32 heq
    have h0 := hdist i hi j hj hij h23 h32
    dsimp [z, u] at heq; rw [inner_sub_left] at h0; exact h0 (sub_eq_zero.mpr heq)
  have hz23 : z 2 < z 3 := by
    have h0 : 0 < ⟪x 3 - x 2, x 3 - x 2⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr (fun h =>
      absurd (EdgeViewLink.inj_of_fac24 F h) (by decide)))
    dsimp [z, u]; rw [inner_sub_left] at h0; linarith
  have h05 := hne 0 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h06 := hne 0 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h02 := hne 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h03 := hne 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h04 := hne 0 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h56 := hne 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h52 := hne 5 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h53 := hne 5 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h54 := hne 5 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h62 := hne 6 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h63 := hne 6 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h64 := hne 6 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h24 := hne 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h34 := hne 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc1 := not_pierce_sep (u := u) hpierce1
  have hc2 : ¬ ((z 0 < z 2 ∧ z 3 < z 2 ∧ z 6 < z 2 ∧ z 0 < z 4 ∧ z 3 < z 4 ∧ z 6 < z 4) ∨
                (z 2 < z 0 ∧ z 2 < z 3 ∧ z 2 < z 6 ∧ z 4 < z 0 ∧ z 4 < z 3 ∧ z 4 < z 6)) := by
    let x' : Fin 7 → ℝ³ := ![x 0, x 1, x 3, x 6, x 4, x 2, x 4]
    have hp' : ∃ a0 a3 a6 m2 m4 : ℝ, 0 < a0 ∧ 0 < a3 ∧ 0 < a6 ∧ 0 < m2 ∧ 0 < m4 ∧
        a0 + a3 + a6 = 1 ∧ m2 + m4 = 1 ∧
        a0 • x' 0 + a3 • x' 2 + a6 • x' 3 = m2 • x' 5 + m4 • x' 6 := by
      simpa [x'] using hpierce2
    simpa [x', z, u] using not_pierce_sep (u := u) hp'
  obtain ⟨pi, hpar23_pi⟩ := hpar23
  rcases g0_cover pi hz23 h05 h06 h02 h03 h04 h56 h52 h53 h54 h62 h63 h64 h24 h34 hc1 hc2 with
    ⟨a, ha⟩ | ⟨a, ha⟩
  · have hpp := hpar23_pi a
    have hz' : DepthSepZ (fun i => ⟪x (cQuad23 i), x 3 - x 2⟫) a (p23Z pi a) := by
      have heq : (fun i => ⟪x (cQuad23 i), x 3 - x 2⟫) = z4 (z 0) (z 5) (z 3) (z 6) := by
        ext i; fin_cases i <;> rfl
      rw [heq]; exact ha
    exact isRupert_mid_g0_23 F hB' hE0 hpp hz'
  · obtain ⟨hpp1, hpp2⟩ := hpar32 a
    have hz' : DepthSepZ (fun i => ⟪x (cPent32 i), x 2 - x 3⟫) a (p32Z a) := by
      have heq : (fun i => ⟪x (cPent32 i), x 2 - x 3⟫) = fun i => -(![z 0, z 5, z 2, z 6, z 4] i) := by
        ext i; fin_cases i <;>
        · dsimp [cPent32, z, u]
          rw [show x 2 - x 3 = -(x 3 - x 2) by abel, inner_neg_right]
      rw [heq]
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; exact ⟨fun s hs1 hs2 => neg_lt_neg (h1 s hs1 hs2), fun s hs1 hs2 => neg_lt_neg (h2 s hs1 hs2)⟩
      · left; exact ⟨fun s hs1 hs2 => neg_lt_neg (h1 s hs1 hs2), fun s hs1 hs2 => neg_lt_neg (h2 s hs1 hs2)⟩
    exact isRupert_mid_g0_32 F hB' hE0 hpp1 hpp2 hz'

#print axioms s1Tilt_of_facts
#print axioms s2Tilt_of_facts
#print axioms isRupert_mid_quad_s1_zero_of_facts
#print axioms isRupert_mid_quad_s2_zero_of_facts
#print axioms isRupert_mid_quad_g0_fixed

end Minimality.MidTiltFix
