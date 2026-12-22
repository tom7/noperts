module

public import Minimality.Type24WDCell
public import Minimality.Type24WCOrder
public import Minimality.SameView

/-!
# Hidden-`2` cone `T_2` (`cA2 = ![0, 5, 3, 6, 1]`, `cB2 = ![0, 5, 3, 4, 6, 1]`, Carbon A85)

* `FS2` (`uT2_four_facets`, `cA2_cellAt_iff`, `cB2_cellAt_iff`, `CA2CertAt`, `CB2CertAt`, the
  `cA2_lexAny_of_z0_lt` (Lemma Z) / `uT2_depth_signs` results): the `T_2 = {0, 2, 5, 6, 7}` cone around vertex `2`.
  The per-certificate Edge-Plane arrows and the `TwoConeResidue_FS2` chain were deleted
  (11-27 pass 2); the named residue now goes through the cells (`Type24CellWall`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.DeepC

namespace Minimality.T24.TwoCone

/-! ## `T_2` cone cells `cA2 = ![0, 5, 3, 6, 1]` and `cB2 = ![0, 5, 3, 4, 6, 1]` -/

/-- Rim `cA2 = ![0, 5, 3, 6, 1]` (`3.5.0.1.6` reversed, hiding `2` and `4`). -/
def cA2 : ZMod 5 → Fin 7 := ![0, 5, 3, 6, 1]

/-- Rim `cB2 = ![0, 5, 3, 4, 6, 1]` (`3.5.0.1.6.4` reversed, hiding `2`). -/
def cB2 : ZMod 6 → Fin 7 := ![0, 5, 3, 4, 6, 1]

theorem cA2_inj : Function.Injective cA2 := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

theorem cB2_inj : Function.Injective cB2 := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- Up facets `{1, 3, 4, 8}` of `cA2`. -/
def U_A2 : Finset (Fin 9) := {1, 3, 4, 8}

/-- Down facets `{0, 2, 5, 6, 7}` (`T_2`) of `cA2`. -/
def D_A2 : Finset (Fin 9) := {0, 2, 5, 6, 7}

/-- Up facets `{1, 3, 4}` of `cB2`. -/
def U_B2 : Finset (Fin 9) := {1, 3, 4}

theorem cA2_cyc : S0xCycUD s0x_S24 cA2 U_A2 D_A2 := by
  decide

/-! ## Task FX: Lemma Z (`cA2` unimodal when `z₀ < z₁`) and Corollary Z1 -/

private theorem cA2_frontDiag_aux {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {w : ℝ³}
    (hcell : CellAt F U_A2 D_A2 w) {v : Fin 7} (hv : v = 6 ∨ v = 1) :
    ¬ (max ⟪x 0, w⟫ ⟪x 3, w⟫ ≤ min ⟪x 5, w⟫ ⟪x v, w⟫) := by
  have hw3 : 0 < ⟪F.N 3, w⟫ := hcell.1 3 (by decide)
  have hw0 : w ≠ 0 := by
    intro h; rw [h, inner_zero_right] at hw3; exact lt_irrefl 0 hw3
  have hfv : F.f 3 (x v) < 0 := by
    rcases hv with rfl | rfl <;> exact F.neg 3 _ (by decide)
  have hfront : FrontDiag (x 0) (x 3) (x 5) (x v) w := by
    have hrim_cases := LexEP.strictRimN_of_openCell (by norm_num) F cA2_inj cA2_cyc hcell
    have get_det : (∀ i j : ZMod 5, j ≠ i → j ≠ i + 1 →
        0 < det3 (x (cA2 (i + 1)) - x (cA2 i)) (x (cA2 j) - x (cA2 i)) w) ∨
        (∀ i j : ZMod 5, j ≠ i → j ≠ i + 1 →
        0 < det3 (x (cA2 i) - x (cA2 (i + 1))) (x (cA2 j) - x (cA2 (i + 1))) w) := by
      rcases hrim_cases with hccw | hcw
      · left; intro i j h1 h2
        rw [← Split.det3_eq_minimality]
        exact hccw (cA2 j) i (fun e => h1 (cA2_inj e)) (fun e => h2 (cA2_inj e))
      · right; intro i j h1 h2
        have h := hcw (cA2 j) (-i - 1)
          (fun e => by have hj := cA2_inj e; apply h2; linear_combination hj)
          (fun e => by have hj := cA2_inj e; apply h1; linear_combination hj)
        have hc1 : cA2 (-(-i - 1 + 1)) = cA2 i := by congr 1; ring
        have hc0 : cA2 (-(-i - 1)) = cA2 (i + 1) := by congr 1; ring
        change 0 < Split.det3 (x (cA2 (-(-i - 1 + 1))) - x (cA2 (-(-i - 1))))
          (x (cA2 j) - x (cA2 (-(-i - 1)))) w at h
        rw [hc1, hc0, Split.det3_eq_minimality] at h
        exact h
    have build_fd : ∀ (v1 v2 : Fin 7) (hv12 : (v1 = 5 ∧ v2 = v) ∨ (v1 = v ∧ v2 = 5))
        (q1 : 0 < det3 (x v1 - x 0) (x 3 - x 0) w)
        (q2 : 0 < det3 (x 3 - x v1) (x v2 - x v1) w)
        (q3 : 0 < det3 (x v2 - x 3) (x 0 - x 3) w)
        (q4 : 0 < det3 (x 0 - x v2) (x v1 - x v2) w), FrontDiag (x 0) (x 3) (x 5) (x v) w := by
      intro v1 v2 hv12 q1 q2 q3 q4
      have hsm : SegMeet (x 0) (x 3) (x v1) (x v2) w := by
        refine segMeet_of_sides ?_ ?_
        · have i1 : det3 (x 3 - x 0) (x v1 - x 0) w = -det3 (x v1 - x 0) (x 3 - x 0) w := by
            simp only [det3_expand, PiLp.sub_apply]; ring
          have i2 : det3 (x 3 - x 0) (x v2 - x 0) w = det3 (x v2 - x 3) (x 0 - x 3) w := by
            simp only [det3_expand, PiLp.sub_apply]; ring
          rw [i1, i2]; nlinarith
        · have i3 : det3 (x v2 - x v1) (x 0 - x v1) w = det3 (x 0 - x v2) (x v1 - x v2) w := by
            simp only [det3_expand, PiLp.sub_apply]; ring
          have i4 : det3 (x v2 - x v1) (x 3 - x v1) w = -det3 (x 3 - x v1) (x v2 - x v1) w := by
            simp only [det3_expand, PiLp.sub_apply]; ring
          rw [i3, i4]; nlinarith
      obtain ⟨s, t, μ, hs0, hs1, ht0, ht1, he⟩ := hsm
      have ht_pos : 0 < t := by
        refine lt_of_le_of_ne ht0 (fun ht => ?_)
        rw [← ht, zero_smul, add_zero] at he
        have hdet0 : det3 (x 3 - x 0) (x v1 - x 0) w = 0 := by
          have : x v1 - x 0 = s • (x 3 - x 0) + μ • w := by rw [← he]; abel
          rw [this]
          simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have : det3 (x v1 - x 0) (x 3 - x 0) w = 0 := by
          have : det3 (x v1 - x 0) (x 3 - x 0) w = -det3 (x 3 - x 0) (x v1 - x 0) w := by
            simp only [det3_expand, PiLp.sub_apply]; ring
          linarith
        linarith
      have hhe : (x v1 - x 0) + t • (x v2 - x v1) - s • (x 3 - x 0) = μ • w := by
        rw [← he]; abel
      have hfn := congrArg (fun z => ⟪F.N 3, z⟫) hhe
      rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, ← F.hN 3 (x v1) (x 0), ← F.hN 3 (x v2) (x v1),
        ← F.hN 3 (x 3) (x 0), F.zero 3 0 (by decide), F.zero 3 3 (by decide)] at hfn
      simp only [sub_zero, mul_zero] at hfn
      have hμ : μ < 0 := by
        rcases hv12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [F.zero 3 5 (by decide), sub_zero, zero_add] at hfn
          have hprod : μ * ⟪F.N 3, w⟫ < 0 := by nlinarith [mul_pos ht_pos (neg_pos.mpr hfv)]
          by_contra hge; push Not at hge
          exact absurd hprod (not_lt.mpr (mul_nonneg hge hw3.le))
        · have ht_lt : t < 1 := by
            refine lt_of_le_of_ne ht1 (fun ht => ?_)
            rw [ht, one_smul] at he
            have h53 : x 5 - x 3 = (s - 1) • (x 3 - x 0) + μ • w := by
              calc x 5 - x 3 = (x v1 + (x 5 - x v1) - (x 0 + s • (x 3 - x 0))) +
                  (x 0 + s • (x 3 - x 0) - x 3) := by abel
                _ = μ • w + (s - 1) • (x 3 - x 0) := by rw [he]; module
                _ = (s - 1) • (x 3 - x 0) + μ • w := by abel
            have hdet53 : det3 (x 5 - x 3) (x 0 - x 3) w = 0 := by
              rw [h53]
              simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              ring
            linarith
          rw [F.zero 3 5 (by decide), zero_sub] at hfn
          have hprod : μ * ⟪F.N 3, w⟫ < 0 := by
            nlinarith [mul_pos (sub_pos.mpr ht_lt) (neg_pos.mpr hfv)]
          by_contra hge; push Not at hge
          exact absurd hprod (not_lt.mpr (mul_nonneg hge hw3.le))
      have hfd : FrontDiag (x 0) (x 3) (x v1) (x v2) w :=
        ⟨s, t, -μ, hs0, hs1, ht0, ht1, by linarith, by rw [neg_smul, ← he]; abel⟩
      rcases hv12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hfd
      · exact hfd.swap_e
    have cyc_det : ∀ a b c : ℝ³, det3 (b - a) (c - a) w = det3 (c - b) (a - b) w := fun a b c => by
      simp only [det3_expand, PiLp.sub_apply]; ring
    rcases get_det with hccw | hcw
    · rcases hv with rfl | rfl
      · refine build_fd 5 6 (Or.inl ⟨rfl, rfl⟩)
          (hccw 0 2 (by decide) (by decide)) (hccw 1 3 (by decide) (by decide))
          (hccw 2 0 (by decide) (by decide)) ?_
        rw [cyc_det]; exact hccw 0 3 (by decide) (by decide)
      · refine build_fd 5 1 (Or.inl ⟨rfl, rfl⟩)
          (hccw 0 2 (by decide) (by decide)) (hccw 1 4 (by decide) (by decide))
          ?_ (hccw 4 1 (by decide) (by decide))
        rw [cyc_det]; exact hccw 4 2 (by decide) (by decide)
    · rcases hv with rfl | rfl
      · refine build_fd 6 5 (Or.inr ⟨rfl, rfl⟩) ?_ (hcw 2 1 (by decide) (by decide))
          (hcw 1 0 (by decide) (by decide)) (hcw 0 3 (by decide) (by decide))
        rw [cyc_det]; exact hcw 2 0 (by decide) (by decide)
      · refine build_fd 1 5 (Or.inr ⟨rfl, rfl⟩) (hcw 4 2 (by decide) (by decide))
          ?_ (hcw 1 0 (by decide) (by decide)) (hcw 0 4 (by decide) (by decide))
        rw [cyc_det]; exact hcw 1 4 (by decide) (by decide)
  exact hfront.not_back hw0

end Minimality.T24.TwoCone
