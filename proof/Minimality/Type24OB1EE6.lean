module

public import Minimality.Type24OB1Frontier2

/-!
# Type 24 on `OB1`: E/E pairs with `σ ≥ 1` close by the `A0.t2_20_50` rim letters (nopert229 OB1-ASSEMBLY.md, OB1EE6)

`OB1EE5PShapePair` asked on the P side of a P/M E/E pair for `σ < 1` or the wall `A0.t2_20_50`, `a₃ < a₄` when `σ > 1`
and `a₅ < a₃` when `τ > 1`.  Here the `σ ≥ 1` part is sharpened to explicit depth letters: the `A0` rim `1.2.5.3.6` at
`x₅ - x₀` with `z₁ < z₂`, `z₃ < z₅`, `z₆ < z₃`, `z₁ < z₆` (`ee6_A0Rim`) is unimodal (`ee6_rForm_of_rim`, ties at
`z₂ = z₅` broken at `x₂ - x₀`), so with facet `8` negative at `x₅ - x₀` (`σ > 1`, `ee5_N8_x5_neg`) or zero there and
negative at `x₂ - x₀` (`σ = 1`) the wall `A0.t2_20_50` closes (`ee6_not_wallE_A0`).  Then `a₃ < a₄` is NOT needed for
`σ > 1`: the `A0` wall closes the side in both branches of the rim letters (`ee6_pSide_of_rim`).

Two of the four letters are proved from residue letters: `z₁ < z₆` from the `cp_wL` crown letter `z₀ < z₅`
(`ee6_z16_of_WL`) and `z₁ < z₆ < z₂` from it plus the `FaceE0High` letter `z₅ ≤ z₀` at `x₃ - x₂` (`ee6_z12_of_WL`).
The other two (`z₃ < z₅`, `z₆ < z₃`) are implied at fixed shape (exact Farkas LP, nopert229 OB1EE6) by `z₁ ≤ z₀`,
`z₃ ≤ z₀` at `x₃ - x₂` and the same crown letter; no general proof yet.

`OB1EE3PMRim` is FALSE [EXACT, Carbon A109 `q109_ee_no_pmrim`, refereed in nopert229 OB1EE6]: there `P5At3`,
`B0EndGermEE` (P side) and `B0At46` (M side) all fail; the M side is closed by `A0.t2_20_50`.  `OB1EE6PMRim` widens it by
the `A0.t2_20_50` wall on either side (free: `OB1EE5Close` already allows it).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

/-! ## The `A0` rim at `x₅ - x₀` -/

/-- **The `A0` rim letters at `E₁ = x₅ - x₀`** (rim `1.2.5.3.6`): `z₁ < z₂`, `z₃ < z₅`, `z₆ < z₃`, `z₁ < z₆`. -/
def ee6_A0Rim (x : Fin 7 → ℝ³) : Prop :=
  0 < ⟪x 2 - x 1, x 5 - x 0⟫ ∧ 0 < ⟪x 5 - x 3, x 5 - x 0⟫ ∧ 0 < ⟪x 3 - x 6, x 5 - x 0⟫ ∧
    0 < ⟪x 6 - x 1, x 5 - x 0⟫

/-- **The `A0` rim letters give an `rForm` germ at `x₅ - x₀`** (system `(0, 2)` if `z₂ < z₅`, `(0, 1)` if `z₅ < z₂`,
a tie broken at `x₂ - x₀`; a double tie would force `x₅ = x₂`). -/
theorem ee6_rForm_of_rim (hne : x 5 ≠ x 2) (h : ee6_A0Rim x) :
    ∃ (i0 : ZMod cellA0.k) (L : ℕ),
      GermAtE1 (rForm (fun i => x (cellA0.r i)) i0 L) (x 2 - x 0) (x 5 - x 0) := by
  obtain ⟨h12, h35, h63, h16⟩ := h
  have e0 : rForm (fun i => x (cellA0.r i)) (0 : ZMod cellA0.k) 2 (0 : ZMod cellA0.k) = x 2 - x 1 := rfl
  have e1 : rForm (fun i => x (cellA0.r i)) (0 : ZMod cellA0.k) 2 (1 : ZMod cellA0.k) = x 5 - x 2 := rfl
  have e2 : rForm (fun i => x (cellA0.r i)) (0 : ZMod cellA0.k) 2 (2 : ZMod cellA0.k) = x 5 - x 3 := rfl
  have e3 : rForm (fun i => x (cellA0.r i)) (0 : ZMod cellA0.k) 2 (3 : ZMod cellA0.k) = x 3 - x 6 := rfl
  have e4 : rForm (fun i => x (cellA0.r i)) (0 : ZMod cellA0.k) 2 (4 : ZMod cellA0.k) = x 6 - x 1 := rfl
  have f0 : rForm (fun i => x (cellA0.r i)) (0 : ZMod cellA0.k) 1 (0 : ZMod cellA0.k) = x 2 - x 1 := rfl
  have f1 : rForm (fun i => x (cellA0.r i)) (0 : ZMod cellA0.k) 1 (1 : ZMod cellA0.k) = x 2 - x 5 := rfl
  have f2 : rForm (fun i => x (cellA0.r i)) (0 : ZMod cellA0.k) 1 (2 : ZMod cellA0.k) = x 5 - x 3 := rfl
  have f3 : rForm (fun i => x (cellA0.r i)) (0 : ZMod cellA0.k) 1 (3 : ZMod cellA0.k) = x 3 - x 6 := rfl
  have f4 : rForm (fun i => x (cellA0.r i)) (0 : ZMod cellA0.k) 1 (4 : ZMod cellA0.k) = x 6 - x 1 := rfl
  have hn : ∀ v : ℝ³, ⟪-v, x 5 - x 0⟫ = -⟪v, x 5 - x 0⟫ := fun v => inner_neg_left v _
  have hm : x 2 - x 5 = -(x 5 - x 2) := (neg_sub _ _).symm
  -- the system `(0, 2)` (edge `2 → 5` increasing) given the edge `2 → 5` germ
  have s2 : (0 < ⟪x 5 - x 2, x 5 - x 0⟫ ∨ (⟪x 5 - x 2, x 5 - x 0⟫ = 0 ∧ 0 < ⟪x 5 - x 2, x 2 - x 0⟫)) →
      GermAtE1 (rForm (fun i => x (cellA0.r i)) (0 : ZMod cellA0.k) 2) (x 2 - x 0) (x 5 - x 0) := by
    intro g j
    obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by revert j; decide
    · exact Or.inl (by rw [e0]; exact h12)
    · rw [e1]; exact g
    · exact Or.inl (by rw [e2]; exact h35)
    · exact Or.inl (by rw [e3]; exact h63)
    · exact Or.inl (by rw [e4]; exact h16)
  have s1 : (0 < ⟪x 2 - x 5, x 5 - x 0⟫ ∨ (⟪x 2 - x 5, x 5 - x 0⟫ = 0 ∧ 0 < ⟪x 2 - x 5, x 2 - x 0⟫)) →
      GermAtE1 (rForm (fun i => x (cellA0.r i)) (0 : ZMod cellA0.k) 1) (x 2 - x 0) (x 5 - x 0) := by
    intro g j
    obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by revert j; decide
    · exact Or.inl (by rw [f0]; exact h12)
    · rw [f1]; exact g
    · exact Or.inl (by rw [f2]; exact h35)
    · exact Or.inl (by rw [f3]; exact h63)
    · exact Or.inl (by rw [f4]; exact h16)
  have n1 : ⟪x 2 - x 5, x 5 - x 0⟫ = -⟪x 5 - x 2, x 5 - x 0⟫ := by rw [hm, hn]
  have n0 : ⟪x 2 - x 5, x 2 - x 0⟫ = -⟪x 5 - x 2, x 2 - x 0⟫ := by rw [hm, inner_neg_left]
  rcases lt_trichotomy ⟪x 5 - x 2, x 5 - x 0⟫ 0 with a | a | a
  · exact ⟨0, 1, s1 (Or.inl (by rw [n1]; linarith))⟩
  · rcases lt_trichotomy ⟪x 5 - x 2, x 2 - x 0⟫ 0 with b | b | b
    · exact ⟨0, 1, s1 (Or.inr ⟨by rw [n1, a]; ring, by rw [n0]; linarith⟩)⟩
    · exfalso
      have hsq : ⟪x 5 - x 2, x 5 - x 2⟫ = 0 := by
        have hs : x 5 - x 2 = (x 5 - x 0) - (x 2 - x 0) := by abel
        have : ⟪x 5 - x 2, x 5 - x 2⟫ = ⟪x 5 - x 2, x 5 - x 0⟫ - ⟪x 5 - x 2, x 2 - x 0⟫ := by
          rw [← inner_sub_right, ← hs]
        rw [this, a, b, sub_zero]
      exact hne (sub_eq_zero.1 (inner_self_eq_zero.1 hsq))
    · exact ⟨0, 2, s2 (Or.inr ⟨a, b⟩)⟩
  · exact ⟨0, 2, s2 (Or.inl a)⟩

/-- Facets `5`, `7` of `A0.t2_20_50` at `E₁ = x₅ - x₀` (copy of the private `fac57_E1_x5_x0`, Type24CorePieces6). -/
theorem ee6_fac57 (F : S0xFac 9 s0x_S24 x) (hω3 : 0 < omega3 x) (ha5 : oblX0 x 5 ≤ 1) :
    (0 < ⟪F.N 5, x 5 - x 0⟫ ∨ (⟪F.N 5, x 5 - x 0⟫ = 0 ∧ 0 < ⟪F.N 5, x 2 - x 0⟫)) ∧
    0 < ⟪F.N 7, x 5 - x 0⟫ := by
  have T := type24OfFac F
  refine ⟨?_, ?_⟩
  · have e5 := fac_eval F 5 5
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e5
    have hmul : ⟪F.N 5, x 5 - x 0⟫ = (1 - oblX0 x 5) * (-F.f 5 (x 0)) := by
      rw [← F.hN 5 (x 5) (x 0)]; linarith
    have hf0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    rcases lt_or_eq_of_le ha5 with hlt | heq
    · left; rw [hmul]; exact mul_pos (sub_pos.mpr hlt) (neg_pos.mpr hf0)
    · right
      have h0 : ⟪F.N 5, x 5 - x 0⟫ = 0 := by rw [hmul, heq]; ring
      have he0 : 0 < ⟪F.N 5, x 2 - x 0⟫ := by
        rw [← F.hN 5 (x 2) (x 0), F.zero 5 2 (by decide)]; linarith
      exact ⟨h0, he0⟩
  · have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
    have hb5 : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
    have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
    have e3 := fac_eval F 7 3
    have e5 := fac_eval F 7 5
    rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e3
    rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e5
    have heq3 := T.eq3
    have hmul : oblX0 x 3 * ⟪F.N 7, x 5 - x 0⟫ =
        (oblX0 x 3 * (omega3 x * (1 - oblX0 x 5) + oblX2 x 5 + oblX6 x 5)) *
          (-F.f 7 (x 1)) := by
      rw [← F.hN 7 (x 5) (x 0)]
      linear_combination oblX0 x 3 * e5 - (oblX0 x 5 - 1) * e3 +
        (oblX0 x 5 - 1) * F.f 7 (x 1) * heq3
    have hf1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
    have hcoef : 0 < omega3 x * (1 - oblX0 x 5) + oblX2 x 5 + oblX6 x 5 := by
      nlinarith
    have hpos : 0 < oblX0 x 3 * ⟪F.N 7, x 5 - x 0⟫ := by
      rw [hmul]; exact mul_pos (mul_pos ha3 hcoef) (neg_pos.mpr hf1)
    exact pos_of_mul_pos_right hpos ha3.le

/-- **`A0.t2_20_50` closes a side with `σ ≥ 1`** (`CbarIn`, `a₅ ≤ 1`, `τ > 0`) given the `A0` rim letters, and for
`σ = 1` facet `8` negative at `x₂ - x₀` (then facet `8` vanishes at `x₅ - x₀`, the germ breaks the tie at `x₂ - x₀`). -/
theorem ee6_not_wallE_A0 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (ha5 : oblX0 x 5 ≤ 1) {σ τ : ℝ}
    (hσ : 1 ≤ σ) (hτ : 0 < τ) (hdec : x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0)) (hR : ee6_A0Rim x)
    (h1 : σ = 1 → ⟪F.N 8, x 2 - x 0⟫ < 0) : ¬ WallE_cellA0_t2_20_50 x F := by
  have hr := ee6_rForm_of_rim (fun e => by simpa using (type24OfFac F).inj.ne (by decide : (5 : Fin 7) ≠ 2) e) hR
  rcases lt_or_eq_of_le hσ with s | s
  · exact ee5_not_wallE_A0_of_sigma F hC ha5 s hτ hdec hr
  · obtain ⟨h5, h7⟩ := ee6_fac57 F hC.1 ha5
    obtain ⟨hl, -⟩ := fac8_x5_x0_of_0345 F hdec
    rw [← s, sub_self, zero_mul] at hl
    have h80 : ⟪F.N 8, x 5 - x 0⟫ = 0 := (mul_eq_zero.1 hl).resolve_left hτ.ne'
    have h82 := h1 s.symm
    have hfac : GermAtE1 (wall_cellA0_t2_20_50 F).fac (wall_cellA0_t2_20_50 F).E0
        (wall_cellA0_t2_20_50 F).E1 := by
      intro i; fin_cases i
      · exact h5
      · exact Or.inl h7
      · refine Or.inr ⟨?_, ?_⟩
        · change ⟪-F.N 8, x 5 - x 0⟫ = 0
          rw [inner_neg_left, h80, neg_zero]
        · change 0 < ⟪-F.N 8, x 2 - x 0⟫
          rw [inner_neg_left]; linarith
    exact not_wallE_of_germ_E1 F cellA0 (wall_cellA0_t2_20_50 F) _ hfac (Or.inl hr)

/-! ## Two of the rim letters from residue letters -/

/-- `x₅ - x₀` in the corner frame. -/
theorem ee6_x5_x0 (F : S0xFac 9 s0x_S24 x) :
    x 5 - x 0 = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
  have h : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [(type24OfFac F).rep 5]; abel
  calc x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
    _ = _ := by rw [h]; module

/-- On `OB1` with `a₅ < 1`, `x₅ - x₀` is obtuse to `x₀ - x₁`. -/
theorem ee6_w_e0_neg (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) (ha5 : oblX0 x 5 < 1) :
    ⟪x 5 - x 0, x 0 - x 1⟫ < 0 := by
  have T := type24OfFac F
  have hb5 : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hne : x 0 - x 1 ≠ 0 := sub_ne_zero.2 (T.inj.ne (by decide))
  have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 hne
  obtain ⟨o1, o2, -⟩ := hO
  rw [ee6_x5_x0 F, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_comm (x 0 - x 1) (x 2 - x 1), real_inner_comm (x 0 - x 1) (x 6 - x 1)]
  nlinarith

/-- **`z₁ < z₆` at `x₅ - x₀` from the `cp_wL` crown letter `z₀ < z₅`** (`OB1`, `ω₃ > 0`, `a₅ < 1`):
`⟪w, cp_wL⟫ = ⟪w, x₀ - x₁⟫ + ω₃ ⟪w, x₆ - x₁⟫` with the first term negative. -/
theorem ee6_z16_of_WL (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) (hω3 : 0 < omega3 x) (ha5 : oblX0 x 5 < 1)
    (hW : ⟪x 0, cp_wL x⟫ < ⟪x 5, cp_wL x⟫) : 0 < ⟪x 6 - x 1, x 5 - x 0⟫ := by
  have h0 := ee6_w_e0_neg F hO ha5
  have hw : ⟪x 5 - x 0, cp_wL x⟫ = ⟪x 5 - x 0, x 0 - x 1⟫ + omega3 x * ⟪x 5 - x 0, x 6 - x 1⟫ := by
    rw [cp_wL, inner_add_right, real_inner_smul_right]
  have hp : 0 < ⟪x 5 - x 0, cp_wL x⟫ := by rw [inner_sub_left]; linarith
  rw [real_inner_comm]
  by_contra hc; push Not at hc
  nlinarith

/-- **`z₆ < z₂` (so `z₁ < z₂`) at `x₅ - x₀`** from the `cp_wL` crown letter `z₀ < z₅` and the `FaceE0High` letter
`z₅ ≤ z₀` at `E₀ = x₃ - x₂` (`b₃ ≤ 1`): `(1 - b₃)(z₂ - z₆) ≥ a₃ ⟪w, cp_wL⟫ > 0`. -/
theorem ee6_z12_of_WL (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) (hω3 : 0 < omega3 x) (ha5 : oblX0 x 5 < 1)
    (hb3 : oblX2 x 3 ≤ 1) (hW : ⟪x 0, cp_wL x⟫ < ⟪x 5, cp_wL x⟫) (hE : ⟪x 5 - x 0, x 3 - x 2⟫ ≤ 0) :
    ⟪x 6 - x 1, x 5 - x 0⟫ < ⟪x 2 - x 1, x 5 - x 0⟫ ∧ 0 < ⟪x 2 - x 1, x 5 - x 0⟫ := by
  have T := type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have h6 := ee6_z16_of_WL F hO hω3 ha5 hW
  have h0 := ee6_w_e0_neg F hO ha5
  have hw : ⟪x 5 - x 0, cp_wL x⟫ = ⟪x 5 - x 0, x 0 - x 1⟫ + omega3 x * ⟪x 5 - x 0, x 6 - x 1⟫ := by
    rw [cp_wL, inner_add_right, real_inner_smul_right]
  have hp : 0 < ⟪x 5 - x 0, cp_wL x⟫ := by rw [inner_sub_left]; linarith
  have h3 : x 3 - x 2 = oblX0 x 3 • (x 0 - x 1) + (oblX2 x 3 - 1) • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    have h : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
      rw [T.rep 3]; abel
    calc x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
      _ = _ := by rw [h]; module
  have heq3 := T.eq3
  have hc3 : oblX6 x 3 = omega3 x * oblX0 x 3 + 1 - oblX2 x 3 := by linarith
  have hE' : oblX0 x 3 * ⟪x 5 - x 0, x 0 - x 1⟫ + (oblX2 x 3 - 1) * ⟪x 5 - x 0, x 2 - x 1⟫ +
      oblX6 x 3 * ⟪x 5 - x 0, x 6 - x 1⟫ ≤ 0 := by
    rw [h3, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right] at hE
    exact hE
  rw [real_inner_comm] at h6
  rw [hc3] at hE'
  have hq : 0 < ⟪x 5 - x 0, x 0 - x 1⟫ + omega3 x * ⟪x 5 - x 0, x 6 - x 1⟫ := by rw [← hw]; exact hp
  have hm := mul_pos ha3 hq
  have key : 0 < (1 - oblX2 x 3) * (⟪x 5 - x 0, x 2 - x 1⟫ - ⟪x 5 - x 0, x 6 - x 1⟫) := by nlinarith
  have hb : 0 < 1 - oblX2 x 3 := by
    rcases lt_or_eq_of_le hb3 with b | b
    · linarith
    · rw [b, sub_self, zero_mul] at key; exact absurd key (lt_irrefl 0)
  have hd : 0 < ⟪x 5 - x 0, x 2 - x 1⟫ - ⟪x 5 - x 0, x 6 - x 1⟫ := pos_of_mul_pos_right key hb.le
  rw [real_inner_comm (x 5 - x 0) (x 6 - x 1), real_inner_comm (x 5 - x 0) (x 2 - x 1)]
  exact ⟨by linarith, by linarith⟩

/-! ## The replacement of `OB1EE5PShapePair` -/

/-- **The P-side letters of OB1EE6**: for the `0345` decomposition: if `σ ≥ 1`, the `A0` rim letters at `x₅ - x₀` and
(only for `σ = 1`) facet `8` negative at `x₂ - x₀`; if `τ > 1`, `a₅ < a₃`. -/
def ee6_PSide (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∀ σ τ : ℝ, x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0) →
    (1 ≤ σ → ee6_A0Rim x ∧ (σ = 1 → ⟪F.N 8, x 2 - x 0⟫ < 0)) ∧ (1 < τ → oblX0 x 5 < oblX0 x 3)

/-- **P-side reduction (OB1EE6):** on a P side (`CbarIn`, `a₅ < 1 < a₄`) with `ee6_PSide`, the rim letters give
`P5At3`, `B0EndGermEE` or the `A0.t2_20_50` wall; for `σ ≥ 1` the wall closes in both rim branches. -/
theorem ee6_pSide_of_rim (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (ha5 : oblX0 x 5 < 1) (ha4 : 1 < oblX0 x 4)
    (hS : ee6_PSide x F) (hR : ob1ee3_PRim x F) :
    P5At3 x F ∨ B0EndGermEE x F ∨ ¬ WallE_cellA0_t2_20_50 x F := by
  obtain ⟨σ, τ, hσ0, hτ, -, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  obtain ⟨hA, h53⟩ := hS σ τ hdec
  rcases le_or_gt 1 σ with s | s
  · obtain ⟨r, h1⟩ := hA s
    exact Or.inr (Or.inr (ee6_not_wallE_A0 F hC ha5.le s hτ hdec r h1))
  have h34 : oblX0 x 3 < oblX0 x 4 := ee5_a3_lt_a4 F ha5 ha4 s.le hτ hdec
  have h35 : oblX0 x 5 < oblX0 x 3 := by
    rcases le_or_gt τ 1 with t | t
    · exact ee5_a5_lt_a3 F ha5 ha4 hσ0 t hdec
    · exact h53 t
  rcases hR with h | h
  · have hω := ee4_omega45 hC
    obtain ⟨hl0, hl1, hd, h2, h4⟩ := ob1ee3_P5fac F hC.2.1 hω ha5 ha4
    exact Or.inl ⟨hl0, hl1, hd, h2, h4, (ee4_N6_w3_iff F hC ha5 ha4).2 h35, (ee4_N8_w3_iff F hC ha5 ha4).2 h34, h⟩
  · exact Or.inr (Or.inl (ob1ee3_endGerm_of_cert F ha5.le hτ s hdec h))

/-- **[OPEN, SAMPLED; replaces `OB1EE5PShapePair`]** on a P/M E/E pair the P side has `ee6_PSide` (both orientations).
Evidence (nopert229 OB1EE6): all 17725 pool P sides have `σ, τ < 1` (vacuous); the 3211 exact `σ > 1` pocket P sides
(q106 + OB1EE5 g1 / g23 / g4) have the four rim letters strictly, facet `8 < 0` at `x₂ - x₀`, `τ < 1`; at fixed shape the
four letters are implied by OB1, PD and three residue letters (exact Farkas LP, 3211 / 3211). -/
def OB1EE6PSigma : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1ERes x F → OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) →
    (oblX0 x 5 < 1 → 1 < oblX0 x 4 → ee6_PSide x F) ∧
    (oblX0 x 4 < 1 → 1 < oblX0 x 5 → ee6_PSide (x ∘ Sym.pi24) (Sym.sym24 F))

/-- **[OPEN, SAMPLED; `OB1EE3PMRim` widened by the `A0.t2_20_50` wall on either side]** on a P/M E/E pair: the P
side has its rim letters, or the M side has `B0At46`, or `A0.t2_20_50` closes one of the two sides.  `OB1EE3PMRim` itself
is FALSE [EXACT: Carbon A109 `q109_ee_no_pmrim`, nopert229 data/hard/holekit/q109_ee.lines], where only the last
alternative (M side) holds among these. -/
def OB1EE6PMRim : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1ERes x F → OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) →
    (oblX0 x 5 < 1 → 1 < oblX0 x 4 → ob1ee3_PRim x F ∨ B0At46 (x ∘ Sym.pi24) (Sym.sym24 F) ∨
      ¬ WallE_cellA0_t2_20_50 x F ∨ ¬ WallE_cellA0_t2_20_50 (x ∘ Sym.pi24) (Sym.sym24 F)) ∧
    (oblX0 x 4 < 1 → 1 < oblX0 x 5 → ob1ee3_PRim (x ∘ Sym.pi24) (Sym.sym24 F) ∨ B0At46 x F ∨
      ¬ WallE_cellA0_t2_20_50 (x ∘ Sym.pi24) (Sym.sym24 F) ∨ ¬ WallE_cellA0_t2_20_50 x F)

theorem ee6_pmRim_of_ee3 (h : OB1EE3PMRim) : OB1EE6PMRim := fun x F hC hO hA hA' r r' =>
  ⟨fun h5 h4 => ((h x F hC hO hA hA' r r').1 h5 h4).imp_right Or.inl,
    fun h4 h5 => ((h x F hC hO hA hA' r r').2 h4 h5).imp_right Or.inl⟩

/-- **Class split (OB1EE6):** `OB1EE3Rest`, `OB1EE6PSigma` and `OB1EE6PMRim` give `OB1EE5Close`. -/
theorem ob1ee5Close_of_ee6 (hE : OB1EE3Rest) (hS : OB1EE6PSigma) (hR : OB1EE6PMRim) : OB1EE5Close := by
  intro x F hC hO1 hA hA' r r'
  have hC' : CbarIn (x ∘ Sym.pi24) := (Sym.cbarIn_comp_pi24 x).2 hC
  have o4 : oblX0 (x ∘ Sym.pi24) 4 = oblX0 x 5 := by rw [Sym.oblX0_comp_pi24]; simp
  have o5 : oblX0 (x ∘ Sym.pi24) 5 = oblX0 x 4 := by rw [Sym.oblX0_comp_pi24]; simp
  by_cases hP : oblX0 x 5 < 1 ∧ 1 < oblX0 x 4
  · obtain ⟨h5, h4⟩ := hP
    rcases (hR x F hC hO1 hA hA' r r').1 h5 h4 with g | g | g | g
    · rcases ee6_pSide_of_rim F hC h5 h4 ((hS x F hC hO1 hA hA' r r').1 h5 h4) g with p | p | p
      · exact Or.inl (Or.inl (Or.inr (Or.inr p)))
      · exact Or.inl (Or.inl (Or.inr (Or.inl p)))
      · exact Or.inl (Or.inr p)
    · exact Or.inr (Or.inl (Or.inl g))
    · exact Or.inl (Or.inr g)
    · exact Or.inr (Or.inr g)
  by_cases hM : oblX0 x 4 < 1 ∧ 1 < oblX0 x 5
  · obtain ⟨h4, h5⟩ := hM
    have h5' : oblX0 (x ∘ Sym.pi24) 5 < 1 := by rw [o5]; exact h4
    have h4' : 1 < oblX0 (x ∘ Sym.pi24) 4 := by rw [o4]; exact h5
    rcases (hR x F hC hO1 hA hA' r r').2 h4 h5 with g | g | g | g
    · rcases ee6_pSide_of_rim _ hC' h5' h4' ((hS x F hC hO1 hA hA' r r').2 h4 h5) g with p | p | p
      · exact Or.inr (Or.inl (Or.inr (Or.inr p)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl p)))
      · exact Or.inr (Or.inr p)
    · exact Or.inl (Or.inl (Or.inl g))
    · exact Or.inr (Or.inr g)
    · exact Or.inl (Or.inr g)
  exact (hE x F hC hO1 hA hA' r r' hP hM).imp Or.inl Or.inl

/-- **The OB1 frontier (OB1EE6):** `frontier3_openOB1` with `OB1EE6PSigma` in place of `OB1EE5PShapePair` and the
widened `OB1EE6PMRim` in place of the FALSE `OB1EE3PMRim`: ten open Props. -/
theorem ee6_frontier_openOB1 (hT : OB1UF4TieX) (hW : OB1UTieWR) (hM1 : OB1UMinusB1) (hM2 : OB1UMinusB2)
    (hE : OB1EE3Rest) (hS : OB1EE6PSigma) (hR : OB1EE6PMRim) (hVF : OB1VE4Fac) (hVB : OB1VE5RimB2)
    (hVT : OB1VE4Tie) : OpenOB1 :=
  ee5_openOB1_of_parts0536 hT hW hM1 hM2 (ob1EEOpenEmptyW_of_ee5Close (ob1ee5Close_of_ee6 hE hS hR))
    (ve4_0536_of_parts hVF (ve5_rim_of_B2 hVB) hVT)

end Minimality.T24.Cell
