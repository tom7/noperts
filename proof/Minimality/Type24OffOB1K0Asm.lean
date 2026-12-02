module

public import Minimality.Type24OffOB1Res28
public import Minimality.Type24OffOB1K0S4
public import Minimality.Type24OffOB1IJ64C

/-!
# Type 24 `ResK0K` assembly: named pieces and the first leaves (2026-12-02)

Plan: nopert229 notes/RISK-OFFOB1-1201.md, "RESK0K ASSEMBLY PLAN (2026-12-02)".  Named pieces: `K0DecK` (the K0 decomposition),
`K0RegI` (Regime I; Regime III is `K0RegI (Sym.sym24 F)`), the S2 chords `K0Ch64` ... `K0Ch42`, the open remainder `K0OpenRA`
(right-angle chords 64 / 52), interim remainders `K0CornerI`, `K0TieI`.  Leaves: M1 `k0_s2_chord`, M3 `k0_decK_sym`,
M4 `k0DK_comp_pi24` (proofs by a Haiku agent).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-! ### Named pieces -/

/-- The K0 decomposition of `x6 - x4` along `e45 = x5 - x4` and `N3` (hypothesis `hdecK` of the landed closers). -/
def K0DecK {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
    (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3

/-- Regime I: decomposition, `th6 > 0`, `th2 > 1` (unnormalised).  Regime III := `K0RegI (sym24 F)`. -/
def K0RegI {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  K0DecK F ∧ 0 < ⟪x 6 - x 4, x 5 - x 4⟫ ∧ ‖x 5 - x 4‖ ^ 2 < ⟪x 2 - x 4, x 5 - x 4⟫

/-- Chords of `Q45S2LocusJ0_e5` (orientation as in the landed lemmas / `j64_tie_right`). -/
def K0Ch64 (x : Fin 7 → ℝ³) : Prop := ⟪x 6 - x 4, x 4 - x 0⟫ = 0 ∧ ⟪x 6 - x 4, x 5 - x 0⟫ = 0
def K0Ch52 (x : Fin 7 → ℝ³) : Prop := ⟪x 2 - x 5, x 5 - x 0⟫ = 0 ∧ ⟪x 2 - x 5, x 4 - x 0⟫ = 0
def K0Ch62 (x : Fin 7 → ℝ³) : Prop := ⟪x 6 - x 2, x 4 - x 0⟫ = 0 ∧ ⟪x 6 - x 2, x 5 - x 0⟫ = 0
def K0Ch65 (x : Fin 7 → ℝ³) : Prop := ⟪x 6 - x 5, x 4 - x 0⟫ = 0 ∧ ⟪x 6 - x 5, x 5 - x 0⟫ = 0
def K0Ch42 (x : Fin 7 → ℝ³) : Prop := ⟪x 4 - x 2, x 4 - x 0⟫ = 0 ∧ ⟪x 4 - x 2, x 5 - x 0⟫ = 0

/-- **The open remainder** of `ResK0K` (OPEN): `kJ = 0` and a right-angle chord 64 or 52. -/
def K0OpenRA (x : Fin 7 → ℝ³) : Prop :=
  det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 ∧
    ((K0Ch64 x ∧ ⟪x 0 - x 4, x 3 - x 4⟫ = 0) ∨ (K0Ch52 x ∧ ⟪x 0 - x 5, x 3 - x 5⟫ = 0))

/-- Interim remainders while the A121 leaves are pending: the corner and the tie in the Regime I frame. -/
def K0CornerI {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  K0RegI F ∧ k0DK x < 0 ∧ oblX6 x 4 ≤ 1 ∧ oblX2 x 5 ≤ 1 ∧
    (⟪x 5, x 5 - x 4⟫ < ⟪x 0, x 5 - x 4⟫ ∨ ⟪x 5, x 5 - x 4⟫ < ⟪x 3, x 5 - x 4⟫)
def K0TieI {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  K0RegI F ∧ k0DK x = 0 ∧ t < 1 ∧ ⟪x 5, x 5 - x 4⟫ < ⟪x 3, x 5 - x 4⟫

/-! ### Leaves -/


theorem k0_swap_inner (a b c : ℝ³) (h : ⟪a - b, c⟫ = 0) : ⟪b - a, c⟫ = 0 := by
  rw [← neg_sub, inner_neg_left, h, neg_zero]

theorem k0_chord45_false (F : S0xFac 9 s0x_S24 x) (h1 : ⟪x 4 - x 5, x 5 - x 0⟫ = 0)
    (h2 : ⟪x 4 - x 5, x 4 - x 0⟫ = 0) : False := by
  have hne := k0p3_ne F 4 5 (by decide)
  have h3 : ⟪x 4 - x 5, x 4 - x 5⟫ = ⟪x 4 - x 5, x 4 - x 0⟫ - ⟪x 4 - x 5, x 5 - x 0⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [h1, h2, sub_zero] at h3
  exact hne (inner_self_eq_zero.mp h3)

theorem k0_s2_chord (F : S0xFac 9 s0x_S24 x) (h : Q45S2LocusJ0_e5 x) :
    K0Ch64 x ∨ K0Ch52 x ∨ K0Ch62 x ∨ K0Ch65 x ∨ K0Ch42 x := by
  unfold Q45S2LocusJ0_e5 at h
  push Not at h
  obtain ⟨i, j, hij, h1, h2⟩ := h
  fin_cases i <;> fin_cases j <;> simp [quad] at hij h1 h2 <;>
    first
    | exact absurd rfl hij
    | exact (k0_chord45_false F h1 h2).elim
    | exact (k0_chord45_false F (k0_swap_inner _ _ _ h1) (k0_swap_inner _ _ _ h2)).elim
    | exact Or.inl ⟨by first | assumption | exact k0_swap_inner _ _ _ (by assumption),
                    by first | assumption | exact k0_swap_inner _ _ _ (by assumption)⟩
    | exact Or.inr (Or.inl ⟨by first | assumption | exact k0_swap_inner _ _ _ (by assumption),
                    by first | assumption | exact k0_swap_inner _ _ _ (by assumption)⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by first | assumption | exact k0_swap_inner _ _ _ (by assumption),
                    by first | assumption | exact k0_swap_inner _ _ _ (by assumption)⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by first | assumption | exact k0_swap_inner _ _ _ (by assumption),
                    by first | assumption | exact k0_swap_inner _ _ _ (by assumption)⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by first | assumption | exact k0_swap_inner _ _ _ (by assumption),
                    by first | assumption | exact k0_swap_inner _ _ _ (by assumption)⟩)))

/-- M3 mirror of the decomposition. -/
theorem k0_decK_sym (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h : K0DecK F) : K0DecK (Sym.sym24 F) := by
  have hd := k0_dec2 F hkJ h
  have hn : ‖x 4 - x 5‖ = ‖x 5 - x 4‖ := norm_sub_rev _ _
  have ha : x 4 - x 5 = -(x 5 - x 4) := by abel
  have hb : x 2 - x 5 = (x 2 - x 4) - (x 5 - x 4) := by abel
  have hT : ⟪(x 2 - x 4) - (x 5 - x 4), -(x 5 - x 4)⟫ =
      -⟪x 2 - x 4, x 5 - x 4⟫ + ‖x 5 - x 4‖ ^ 2 := by
    rw [inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq]; ring
  unfold K0DecK
  simp only [Function.comp_apply, Sym.pi24_4, Sym.pi24_5, Sym.pi24_6,
    Sym.sym24_N, Sym.sym24_f, Sym.sig24_3]
  rw [hn, ha, hb, hT]
  linear_combination (norm := module) hd

/-- M4 `Delta_K` is pi24-invariant on `K0`. -/
theorem k0DK_comp_pi24 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) :
    k0DK (x ∘ Sym.pi24) = k0DK x := by
  rw [k0_R1' F hkJ]
  unfold k0DK
  simp only [Sym.oblX0_comp_pi24, Sym.oblX2_comp_pi24, Sym.pi24_4, Sym.pi24_5]

end Minimality.T24.OSpec
