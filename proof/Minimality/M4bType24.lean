module

public import Minimality.M4Type24

/-!
# Type 24 — V31, V30, Diagonal Corollary, and E05-P5 (Task CB)

Formalizes the referee-verified lemmas from `A7-REFEREE.md`:
- `v31_bound` (V31) and `v30_bound` (V30), including gap fixes G1 (all three
  violating quadruples in the 5-rim) and G2 (the exact `b5 z3 + (b3 - b5) z0 - b3 z5` identity).
- `diag_of_bc_zero` (when `⟪x 2 - x 1, x 6 - x 1⟫ = 0`, `¬ LexAny F` forces
  `⟪x 0 - x 1, x 2 - x 1⟫ = 0 ∧ ⟪x 0 - x 1, x 6 - x 1⟫ = 0`).
- `splitAny24_E05P5` and `isRupert_of_E05P5` (the `a5 > 1`, `σ < 1` leaf on rim
  `![0, 4, 6, 2, 5]`, pivot `5`, edge `26`, tilt `x 6 - x 1`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter
open scoped Topology

namespace Minimality.T24.A7

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.M4

/-! ### A0: Definitions, `D45 > 0`, Lemma M coordinates, and facet-value equivalences -/

noncomputable def D45 (x : Fin 7 → ℝ³) : ℝ :=
  oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5

noncomputable def nB (x : Fin 7 → ℝ³) : ℝ :=
  oblX6 x 4 * (1 - oblX0 x 5) - oblX6 x 5 * (1 - oblX0 x 4)

noncomputable def nC (x : Fin 7 → ℝ³) : ℝ :=
  oblX2 x 5 * (1 - oblX0 x 4) - oblX2 x 4 * (1 - oblX0 x 5)

noncomputable def Lam5 (x : Fin 7 → ℝ³) : ℝ :=
  oblX2 x 5 + oblX6 x 5 + omega3 x * (1 - oblX0 x 5)

noncomputable def R46 (x : Fin 7 → ℝ³) : ℝ :=
  -(oblX2 x 5 + oblX6 x 5) * oblX0 x 4 + (1 - oblX0 x 5) * (1 - oblX2 x 4 - oblX6 x 4)

noncomputable def R04 (x : Fin 7 → ℝ³) : ℝ :=
  (oblX2 x 5 + oblX6 x 5) * (oblX0 x 4 - 1) + (1 - oblX0 x 5) * (oblX2 x 4 + oblX6 x 4)

noncomputable def v31 (x : Fin 7 → ℝ³) : ℝ³ :=
  -nC x • (x 0 - x 1) + D45 x • (x 6 - x 1)

theorem d45_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < D45 x := by
  have T := type24OfFac F
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have f3_1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have f3_2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have f3_0 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  have f3_4 : F.f 3 (x 4) = 0 := F.zero 3 4 (by decide)
  have f3_5 : F.f 3 (x 5) = 0 := F.zero 3 5 (by decide)
  have ev4 := fac_eval F 3 4
  have ev5 := fac_eval F 3 5
  rw [f3_4, f3_0] at ev4
  rw [f3_5, f3_0] at ev5
  set α := -F.f 3 (x 1)
  set β := F.f 3 (x 2) - F.f 3 (x 1)
  set γ := F.f 3 (x 6) - F.f 3 (x 1)
  have hα : 0 < α := by linarith
  have h4 : α * (oblX0 x 4 - 1) + β * oblX2 x 4 + γ * oblX6 x 4 = 0 := by
    dsimp [α, β, γ]; linarith
  have h5 : α * (oblX0 x 5 - 1) + β * oblX2 x 5 + γ * oblX6 x 5 = 0 := by
    dsimp [α, β, γ]; linarith
  have h025_4 : oblX0 x 4 + oblX2 x 4 - omega5 x * oblX6 x 4 < 1 := by
    have hneg : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
    have h1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
    have h0 : F.f 2 (x 0) = 0 := F.zero 2 0 (by decide)
    have h2 : F.f 2 (x 2) = 0 := F.zero 2 2 (by decide)
    have h5' : F.f 2 (x 5) = 0 := F.zero 2 5 (by decide)
    have ev24 := fac_eval F 2 4
    have ev25 := fac_eval F 2 5
    rw [h0, h2] at ev24
    rw [h5', h0, h2] at ev25
    have h6_eq : F.f 2 (x 6) - F.f 2 (x 1) = F.f 2 (x 1) * omega5 x := by
      have := eq5 F
      have hc5' : oblX6 x 5 ≠ 0 := hc5.ne'
      have h1' : F.f 2 (x 1) * (1 - oblX0 x 5 - oblX2 x 5) +
          oblX6 x 5 * (F.f 2 (x 6) - F.f 2 (x 1)) = 0 := by
        linear_combination -ev25
      have h2' : oblX6 x 5 * ((F.f 2 (x 6) - F.f 2 (x 1)) - F.f 2 (x 1) * omega5 x) = 0 := by
        linear_combination h1' + F.f 2 (x 1) * this
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2').resolve_left hc5')
    have e24 : (-F.f 2 (x 1)) * (oblX0 x 4 + oblX2 x 4 - omega5 x * oblX6 x 4 - 1) = F.f 2 (x 4) := by
      rw [ev24, h6_eq]; ring
    have hpos1 : 0 < -F.f 2 (x 1) := by linarith
    nlinarith
  have e_comb : (α - β) * D45 x +
      α * oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 - omega5 x * oblX6 x 4 - 1) = 0 := by
    have := eq5 F
    dsimp [D45]
    linear_combination oblX6 x 5 * h4 - oblX6 x 4 * h5 + α * oblX6 x 4 * this
  have hαβ : α - β = -F.f 3 (x 2) := by dsimp [α, β]; ring
  have hαβ_pos : 0 < α - β := by rw [hαβ]; linarith
  have hrhs_pos : 0 < -α * oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 - omega5 x * oblX6 x 4 - 1) := by
    have : α * oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 - omega5 x * oblX6 x 4 - 1) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hα hc5) (by linarith)
    linarith
  nlinarith

theorem lemmaM_coords {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
      x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧
      oblX0 x 3 - 1 = s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) ∧
      oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5 ∧
      oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
  have T := type24OfFac F
  obtain ⟨s, t, hs, ht, -, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have hx0 : x 0 - x 0 = 0 := sub_self _
  have hrep : ∀ v : Fin 7, x v - x 0 =
      (oblX0 x v - 1) • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
    intro v
    have hv := T.rep v
    calc x v - x 0 = (x v - x 1) - (x 0 - x 1) := by abel
      _ = (oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1)) -
          (x 0 - x 1) := by rw [hv]; abel
      _ = (oblX0 x v - 1) • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
          module
  have hdec1 : (oblX0 x 3 - 1) • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) =
      (s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) • (x 0 - x 1) +
      (s * oblX2 x 4 + t * oblX2 x 5) • (x 2 - x 1) +
      (s * oblX6 x 4 + t * oblX6 x 5) • (x 6 - x 1) := by
    calc _ = x 3 - x 0 := (hrep 3).symm
      _ = s • (x 4 - x 0) + t • (x 5 - x 0) := hdec
      _ = s • ((oblX0 x 4 - 1) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1)) +
          t • ((oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1)) := by
            rw [hrep 4, hrep 5]
      _ = _ := by module
  have hd := T.det_ne
  have ha3 : oblX0 x 3 - 1 = s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by
    have h := congrArg (fun w => det3 w (x 2 - x 1) (x 6 - x 1)) hdec1
    have hL : det3 ((oblX0 x 3 - 1) • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) +
        oblX6 x 3 • (x 6 - x 1)) (x 2 - x 1) (x 6 - x 1) = (oblX0 x 3 - 1) * det24 x := by
      simpa using M4.det3_frame x (oblX0 x 3 - 1) (oblX2 x 3) (oblX6 x 3) 0 1 0 0 0 1
    have hR : det3 ((s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) • (x 0 - x 1) +
        (s * oblX2 x 4 + t * oblX2 x 5) • (x 2 - x 1) +
        (s * oblX6 x 4 + t * oblX6 x 5) • (x 6 - x 1)) (x 2 - x 1) (x 6 - x 1) =
        (s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) * det24 x := by
      simpa using M4.det3_frame x (s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1))
        (s * oblX2 x 4 + t * oblX2 x 5) (s * oblX6 x 4 + t * oblX6 x 5) 0 1 0 0 0 1
    rw [hL, hR] at h
    exact mul_right_cancel₀ hd h
  have hb3 : oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5 := by
    have h := congrArg (fun w => det3 (x 0 - x 1) w (x 6 - x 1)) hdec1
    have hL : det3 (x 0 - x 1) ((oblX0 x 3 - 1) • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) +
        oblX6 x 3 • (x 6 - x 1)) (x 6 - x 1) = oblX2 x 3 * det24 x := by
      simpa using M4.det3_frame x 1 0 0 (oblX0 x 3 - 1) (oblX2 x 3) (oblX6 x 3) 0 0 1
    have hR : det3 (x 0 - x 1) ((s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) • (x 0 - x 1) +
        (s * oblX2 x 4 + t * oblX2 x 5) • (x 2 - x 1) +
        (s * oblX6 x 4 + t * oblX6 x 5) • (x 6 - x 1)) (x 6 - x 1) =
        (s * oblX2 x 4 + t * oblX2 x 5) * det24 x := by
      simpa using M4.det3_frame x 1 0 0 (s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1))
        (s * oblX2 x 4 + t * oblX2 x 5) (s * oblX6 x 4 + t * oblX6 x 5) 0 0 1
    rw [hL, hR] at h
    exact mul_right_cancel₀ hd h
  have hc3 : oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
    have h := congrArg (fun w => det3 (x 0 - x 1) (x 2 - x 1) w) hdec1
    have hL : det3 (x 0 - x 1) (x 2 - x 1) ((oblX0 x 3 - 1) • (x 0 - x 1) +
        oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1)) = oblX6 x 3 * det24 x := by
      simpa using M4.det3_frame x 1 0 0 0 1 0 (oblX0 x 3 - 1) (oblX2 x 3) (oblX6 x 3)
    have hR : det3 (x 0 - x 1) (x 2 - x 1) ((s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) • (x 0 - x 1) +
        (s * oblX2 x 4 + t * oblX2 x 5) • (x 2 - x 1) +
        (s * oblX6 x 4 + t * oblX6 x 5) • (x 6 - x 1)) =
        (s * oblX6 x 4 + t * oblX6 x 5) * det24 x := by
      simpa using M4.det3_frame x 1 0 0 0 1 0 (s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1))
        (s * oblX2 x 4 + t * oblX2 x 5) (s * oblX6 x 4 + t * oblX6 x 5)
    rw [hL, hR] at h
    exact mul_right_cancel₀ hd h
  exact ⟨s, t, hs, ht, hdec, ha3, hb3, hc3⟩

theorem fac3_lin {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    (-F.f 3 (x 1)) * nC x = (F.f 3 (x 6) - F.f 3 (x 1)) * D45 x ∧
    (-F.f 3 (x 1)) * nB x = (F.f 3 (x 2) - F.f 3 (x 1)) * D45 x := by
  have f3_0 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  have f3_4 : F.f 3 (x 4) = 0 := F.zero 3 4 (by decide)
  have f3_5 : F.f 3 (x 5) = 0 := F.zero 3 5 (by decide)
  have ev4 := fac_eval F 3 4
  have ev5 := fac_eval F 3 5
  rw [f3_4, f3_0] at ev4
  rw [f3_5, f3_0] at ev5
  dsimp [nC, nB, D45]
  constructor
  · linear_combination oblX2 x 5 * ev4 - oblX2 x 4 * ev5
  · linear_combination oblX6 x 4 * ev5 - oblX6 x 5 * ev4

theorem nC_pos_iff {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < nC x ↔ F.f 3 (x 1) < F.f 3 (x 6) := by
  have h1 : 0 < -F.f 3 (x 1) := by linarith [F.neg 3 1 (by decide)]
  have hD : 0 < D45 x := d45_pos F
  have hlin := (fac3_lin F).1
  constructor
  · intro h
    have : 0 < (F.f 3 (x 6) - F.f 3 (x 1)) * D45 x := by
      rw [← hlin]; exact mul_pos h1 h
    nlinarith
  · intro h
    have : 0 < (-F.f 3 (x 1)) * nC x := by
      rw [hlin]; exact mul_pos (sub_pos.mpr h) hD
    nlinarith

theorem nB_pos_iff {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < nB x ↔ F.f 3 (x 1) < F.f 3 (x 2) := by
  have h1 : 0 < -F.f 3 (x 1) := by linarith [F.neg 3 1 (by decide)]
  have hD : 0 < D45 x := d45_pos F
  have hlin := (fac3_lin F).2
  constructor
  · intro h
    have : 0 < (F.f 3 (x 2) - F.f 3 (x 1)) * D45 x := by
      rw [← hlin]; exact mul_pos h1 h
    nlinarith
  · intro h
    have : 0 < (-F.f 3 (x 1)) * nB x := by
      rw [hlin]; exact mul_pos (sub_pos.mpr h) hD
    nlinarith

/-! ### V1–V6: Theorem V31 -/

/-! ### V7: Theorem V30 (twin of V31) and Diagonal Corollary -/

/-! ### P1–P4: Leaf E05-P5 (`a5 > 1`, `σ < 1`, rim `0 4 6 2 5`, pivot `5`, edge `26`) -/

theorem rows_P5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    det3 (x 4 - x 0) (x 2 - x 6) (x 5 - x 0) = det24 x * R04 x ∧
    det3 (x 6 - x 4) (x 2 - x 6) (x 5 - x 0) = det24 x * R46 x ∧
    det3 (x 5 - x 2) (x 2 - x 6) (x 5 - x 0) =
      det24 x * (oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1) ∧
    det3 (x 0 - x 5) (x 2 - x 6) (x 6 - x 1) = det24 x * (1 - oblX0 x 5) := by
  have T := type24OfFac F
  have hrep : ∀ v : Fin 7, x v - x 1 =
      oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
    intro v; rw [T.rep v]; abel
  have hw : x 5 - x 0 = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) +
      oblX6 x 5 • (x 6 - x 1) := by
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, hrep 5]; module
  have h26 : x 2 - x 6 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (-1 : ℝ) • (x 6 - x 1) := by
    module
  have h40 : x 4 - x 0 = (oblX0 x 4 - 1) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
      oblX6 x 4 • (x 6 - x 1) := by
    rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, hrep 4]; module
  have h64 : x 6 - x 4 = (-oblX0 x 4) • (x 0 - x 1) + (-oblX2 x 4) • (x 2 - x 1) +
      (1 - oblX6 x 4) • (x 6 - x 1) := by
    rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, hrep 4]; module
  have h52 : x 5 - x 2 = oblX0 x 5 • (x 0 - x 1) + (oblX2 x 5 - 1) • (x 2 - x 1) +
      oblX6 x 5 • (x 6 - x 1) := by
    rw [show x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) by abel, hrep 5]; module
  have h05 : x 0 - x 5 = (1 - oblX0 x 5) • (x 0 - x 1) + (-oblX2 x 5) • (x 2 - x 1) +
      (-oblX6 x 5) • (x 6 - x 1) := by
    rw [show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel, hrep 5]; module
  have h61 : x 6 - x 1 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) := by module
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_lhs => arg 1; rw [h40]
    conv_lhs => arg 2; rw [h26]
    conv_lhs => arg 3; rw [hw]
    rw [M4.det3_frame x (oblX0 x 4 - 1) (oblX2 x 4) (oblX6 x 4) 0 1 (-1)
      (oblX0 x 5 - 1) (oblX2 x 5) (oblX6 x 5)]
    dsimp [R04]; ring
  · conv_lhs => arg 1; rw [h64]
    conv_lhs => arg 2; rw [h26]
    conv_lhs => arg 3; rw [hw]
    rw [M4.det3_frame x (-oblX0 x 4) (-oblX2 x 4) (1 - oblX6 x 4) 0 1 (-1)
      (oblX0 x 5 - 1) (oblX2 x 5) (oblX6 x 5)]
    dsimp [R46]; ring
  · conv_lhs => arg 1; rw [h52]
    conv_lhs => arg 2; rw [h26]
    conv_lhs => arg 3; rw [hw]
    rw [M4.det3_frame x (oblX0 x 5) (oblX2 x 5 - 1) (oblX6 x 5) 0 1 (-1)
      (oblX0 x 5 - 1) (oblX2 x 5) (oblX6 x 5)]
    ring
  · conv_lhs => arg 1; rw [h05]
    conv_lhs => arg 2; rw [h26]
    conv_lhs => arg 3; rw [h61]
    rw [M4.det3_frame x (1 - oblX0 x 5) (-oblX2 x 5) (-oblX6 x 5) 0 1 (-1) 0 0 1]
    ring

private theorem det3_P5_tie_row (x : Fin 7 → ℝ³) (ε : ℝ) :
    det3 (x 0 - x 5) (x 2 - x 6) ((x 5 - x 0) + ε • (x 6 - x 1)) =
      ε * det3 (x 0 - x 5) (x 2 - x 6) (x 6 - x 1) := by
  simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem hev_neg_aux (x : Fin 7 → ℝ³) (w05 d1 u a b : ℝ³)
    (hu : ⟪u, w05⟫ < 0) (hdet0 : det24 x * det3 a b w05 < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < det24 x * (⟪u, w05 + ε • d1⟫ * det3 a b (w05 + ε • d1)) := by
  have hc1 : Continuous fun ε : ℝ => ⟪u, w05 + ε • d1⟫ := by fun_prop
  have hc2 : Continuous fun ε : ℝ => det24 x * det3 a b (w05 + ε • d1) := by
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪u, w05 + ε • d1⟫ < 0 :=
    (hc1.continuousAt.eventually (gt_mem_nhds (by simpa only [zero_smul, add_zero] using hu))).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), det24 x * det3 a b (w05 + ε • d1) < 0 :=
    (hc2.continuousAt.eventually (gt_mem_nhds (by simpa only [zero_smul, add_zero] using hdet0))).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1, h2] with ε hε1 hε2
  have := mul_pos_of_neg_of_neg hε1 hε2; linarith

private theorem hev_pos_aux (x : Fin 7 → ℝ³) (w05 d1 u a b : ℝ³)
    (hu : 0 < ⟪u, w05⟫) (hdet0 : 0 < det24 x * det3 a b w05) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < det24 x * (⟪u, w05 + ε • d1⟫ * det3 a b (w05 + ε • d1)) := by
  have hc1 : Continuous fun ε : ℝ => ⟪u, w05 + ε • d1⟫ := by fun_prop
  have hc2 : Continuous fun ε : ℝ => det24 x * det3 a b (w05 + ε • d1) := by
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪u, w05 + ε • d1⟫ :=
    (hc1.continuousAt.eventually (lt_mem_nhds (by simpa only [zero_smul, add_zero] using hu))).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < det24 x * det3 a b (w05 + ε • d1) :=
    (hc2.continuousAt.eventually (lt_mem_nhds (by simpa only [zero_smul, add_zero] using hdet0))).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1, h2] with ε hε1 hε2
  have := mul_pos hε1 hε2; linarith

end Minimality.T24.A7
