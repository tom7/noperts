module

public import Minimality.CircleH
public import Minimality.GenQuad

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.CircleA4Rim

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.LexCell

/-- 4-rim `0-4-3-2`. -/
def cA_4rim : ZMod 4 → Fin 7 := ![0, 4, 3, 2]

/-- Circle A view `vA x lam = -(x 0 - x 1) - lam • (x 2 - x 1)`. -/
def vA (x : Fin 7 → ℝ³) (lam : ℝ) : ℝ³ :=
  -(x 0 - x 1) - lam • (x 2 - x 1)

private theorem cA_star_inj : Function.Injective cA_4rim := by decide
private theorem cA_star_cyc :
    S0xCycUD s0x_S24 cA_4rim {0, 1, 4, 5, 7, 8} {2, 3, 6} := by decide +kernel

private theorem robUniLex_fst {k : ℕ} {z w u : ZMod k → ℝ} (hz : RobUni z) :
    RobUniLex (fun i => (z i, w i, u i)) := by
  intro B b c d hb hbc hcd hd
  have h := hz B b c d hb hbc hcd hd
  simp only [LexLt3, LexPos3, sub_pos]
  by_contra hn
  simp only [not_or] at hn
  exact h ⟨not_lt.mp hn.1.1, not_lt.mp hn.2.1.1, not_lt.mp hn.2.2.1.1, not_lt.mp hn.2.2.2.1⟩

/-- Facet `0 = {0, 1, 2}` vanishes on `vA x lam`, and tilt `x 1 - x 6` has `0 < ⟪F.N 0, x 1 - x 6⟫`. -/
theorem circleA_n0_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (lam : ℝ) :
    ⟪F.N 0, vA x lam⟫ = 0 := by
  have n0_01 : ⟪F.N 0, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide), F.zero 0 1 (by decide), sub_zero]
  have n0_21 : ⟪F.N 0, x 2 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 1 (by decide), sub_zero]
  simp only [vA, inner_sub_right, inner_neg_right, real_inner_smul_right, n0_01, n0_21,
    neg_zero, mul_zero, sub_zero]

private theorem n0_tilt_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 0, x 1 - x 6⟫ := by
  rw [F.inner_sub, F.zero 0 1 (by decide), zero_sub, neg_pos]
  exact F.neg 0 6 (by decide)

/-- Automatic facet signs on Circle A for `0 < lam`: `N1 > 0`, `N2 < 0`, `N5 > 0`. -/
theorem circleA_auto_signs {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {lam : ℝ} (hlam : 0 < lam) :
    0 < ⟪F.N 1, vA x lam⟫ ∧ ⟪F.N 2, vA x lam⟫ < 0 ∧ 0 < ⟪F.N 5, vA x lam⟫ := by
  have n1_01 : ⟪F.N 1, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 1 0 (by decide), F.zero 1 1 (by decide), sub_zero]
  have n1_21 : ⟪F.N 1, x 2 - x 1⟫ = F.f 1 (x 2) := by
    rw [F.inner_sub, F.zero 1 1 (by decide), sub_zero]
  have n2_01 : ⟪F.N 2, x 0 - x 1⟫ = -F.f 2 (x 1) := by
    rw [F.inner_sub, F.zero 2 0 (by decide), zero_sub]
  have n2_21 : ⟪F.N 2, x 2 - x 1⟫ = -F.f 2 (x 1) := by
    rw [F.inner_sub, F.zero 2 2 (by decide), zero_sub]
  have n5_01 : ⟪F.N 5, x 0 - x 1⟫ = F.f 5 (x 0) := by
    rw [F.inner_sub, F.zero 5 1 (by decide), sub_zero]
  have n5_21 : ⟪F.N 5, x 2 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · simp only [vA, inner_sub_right, inner_neg_right, real_inner_smul_right, n1_01, n1_21,
      neg_zero, zero_sub]
    rw [← mul_neg]
    exact mul_pos hlam (neg_pos.2 (F.neg 1 2 (by decide)))
  · have h2 : ⟪F.N 2, vA x lam⟫ = -(1 + lam) * (-F.f 2 (x 1)) := by
      simp only [vA, inner_sub_right, inner_neg_right, real_inner_smul_right, n2_01, n2_21]
      ring
    rw [h2]
    exact mul_neg_of_neg_of_pos (by linarith) (neg_pos.2 (F.neg 2 1 (by decide)))
  · simp only [vA, inner_sub_right, inner_neg_right, real_inner_smul_right, n5_01, n5_21,
      mul_zero, sub_zero, neg_pos]
    exact F.neg 5 0 (by decide)

/-- Circle A 4-rim (`0-4-3-2`) closer at `vA x lam` (`0 < lam`) with `N4, N7, N8 > 0`, `N3, N6 < 0`,
and `RobUni` depths along `0-4-3-2`. -/
theorem lexAny_of_circleA_4rim {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {lam : ℝ}
    (hlam : 0 < lam)
    (h3 : ⟪F.N 3, vA x lam⟫ < 0)
    (h4 : 0 < ⟪F.N 4, vA x lam⟫)
    (h6 : ⟪F.N 6, vA x lam⟫ < 0)
    (h7 : 0 < ⟪F.N 7, vA x lam⟫)
    (h8 : 0 < ⟪F.N 8, vA x lam⟫)
    (hU : RobUni (fun i => ⟪x (cA_4rim i), vA x lam⟫)) :
    Minimality.Gen.LexAny F := by
  obtain ⟨h1, h2, h5⟩ := circleA_auto_signs F hlam
  have h0 := circleA_n0_zero F lam
  have ht := n0_tilt_pos F
  refine ⟨4, inferInstance, cA_4rim, {0, 1, 4, 5, 7, 8}, {2, 3, 6}, vA x lam, x 1 - x 6, 0,
    by norm_num, cA_star_inj, cA_star_cyc, ?_, ?_, robUniLex_fst hU⟩
  · intro t htU
    fin_cases t <;> simp at htU ⊢
    · exact Or.inr ⟨h0, Or.inl ht⟩
    · exact Or.inl h1
    · exact Or.inl h4
    · exact Or.inl h5
    · exact Or.inl h7
    · exact Or.inl h8
  · intro t htD
    fin_cases t <;> simp at htD ⊢
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)

/-- Under ONLY `⟪x 0 - x 1, x 2 - x 1⟫ = 0` (diagonal-Gram `g01 = 0`; `g02 = 0` and `g12 = 0`
are not needed), at `lam = ‖x 0 - x 1‖² / ‖x 2 - x 1‖²`, vertices `x 0` and `x 2` have equal depth
along `vA x lam`. -/
theorem circleA_eq_depth_of_g01_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hg01 : ⟪x 0 - x 1, x 2 - x 1⟫ = 0) :
    let lam := ⟪x 0 - x 1, x 0 - x 1⟫ / ⟪x 2 - x 1, x 2 - x 1⟫
    0 < lam ∧ ⟪x 0, vA x lam⟫ = ⟪x 2, vA x lam⟫ := by
  have h01_ne : x 0 - x 1 ≠ 0 := by
    intro h
    have h5 := F.neg 5 0 (by decide)
    have : ⟪F.N 5, x 0 - x 1⟫ = 0 := by rw [h, inner_zero_right]
    rw [F.inner_sub, F.zero 5 1 (by decide), sub_zero] at this
    linarith
  have h21_ne : x 2 - x 1 ≠ 0 := by
    intro h
    have h1 := F.neg 1 2 (by decide)
    have : ⟪F.N 1, x 2 - x 1⟫ = 0 := by rw [h, inner_zero_right]
    rw [F.inner_sub, F.zero 1 1 (by decide), sub_zero] at this
    linarith
  have g00 : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 h01_ne
  have g11 : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 h21_ne
  have hg01_sym : ⟪x 2 - x 1, x 0 - x 1⟫ = 0 := by rw [real_inner_comm, hg01]
  set lam := ⟪x 0 - x 1, x 0 - x 1⟫ / ⟪x 2 - x 1, x 2 - x 1⟫
  refine ⟨div_pos g00 g11, ?_⟩
  have hsub : ⟪x 0 - x 1, vA x lam⟫ = ⟪x 2 - x 1, vA x lam⟫ := by
    simp only [vA, inner_sub_right, inner_neg_right, real_inner_smul_right, hg01, hg01_sym,
      mul_zero, sub_zero, neg_zero, zero_sub]
    dsimp [lam]
    field_simp [g11.ne']
    rw [← inner_sub_right, ← inner_sub_right]
  rw [inner_sub_left, inner_sub_left] at hsub
  linarith


end Minimality.CircleA4Rim