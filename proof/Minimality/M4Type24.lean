module

public import Minimality.RCell24
public import Minimality.Type24
public import Minimality.RDispatch24
public import Minimality.SameView
public import Minimality.LexCell
public import Minimality.SplitLeaf
public import Minimality.RimFromSigns
public import Minimality.Cell0234
public import Minimality.OctaTools
public import Minimality.FrontDiag

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter
open scoped Topology

namespace Minimality.T24.M4

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split

/-! ### L0: Frame bridge from `S0xFac 9 s0x_S24 x` to `Type24 x` -/

noncomputable def face16OfFac {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (t : Fin 9) {S : Finset (Fin 7)} (hS : S = s0x_S24 t) : Face16 x S where
  f := F.f t
  N := F.N t
  hN := F.hN t
  zero := fun i hi => F.zero t i (hS ▸ hi)
  neg := fun i hi => F.neg t i (hS ▸ hi)

/-- Build `Type24 x` from `F : S0xFac 9 s0x_S24 x` (facets `0, 1, 5, 7, 4, 2`). -/
noncomputable def type24OfFac {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Type24 x where
  t012 := face16OfFac F 0 (by decide)
  t016 := face16OfFac F 1 (by decide)
  t126 := face16OfFac F 5 (by decide)
  t236 := face16OfFac F 7 (by decide)
  t046 := face16OfFac F 4 (by decide)
  t025 := face16OfFac F 2 (by decide)

theorem fac_eval {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 7) :
    F.f t (x v) = F.f t (x 1) + oblX0 x v * (F.f t (x 0) - F.f t (x 1)) +
      oblX2 x v * (F.f t (x 2) - F.f t (x 1)) + oblX6 x v * (F.f t (x 6) - F.f t (x 1)) := by
  have T := type24OfFac F
  have hrep := T.rep v
  have h1 : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) +
      oblX6 x v • (x 6 - x 1) := by
    rw [hrep]; abel
  have e := congrArg (fun w => ⟪F.N t, w⟫) h1
  rw [← F.hN t (x v) (x 1), inner_add_right, inner_add_right,
    inner_smul_right, inner_smul_right, inner_smul_right,
    ← F.hN t (x 0) (x 1), ← F.hN t (x 2) (x 1), ← F.hN t (x 6) (x 1)] at e
  linarith

theorem inner_rep {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (u : ℝ³) :
    ⟪x v - x 1, u⟫ = oblX0 x v * ⟪x 0 - x 1, u⟫ + oblX2 x v * ⟪x 2 - x 1, u⟫ +
      oblX6 x v * ⟪x 6 - x 1, u⟫ := by
  have T := type24OfFac F
  have h1 : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) +
      oblX6 x v • (x 6 - x 1) := by
    rw [T.rep v]; abel
  rw [h1, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left]

theorem eq3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    oblX2 x 3 + oblX6 x 3 - omega3 x * oblX0 x 3 = 1 := by
  have T := type24OfFac F
  have ha : oblX0 x 3 ≠ 0 := (T.X0_pos (v := 3) (by decide)).ne'
  simp only [omega3]
  field_simp [ha]
  ring

theorem eq4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    oblX0 x 4 + oblX6 x 4 - 1 = omega4 x * oblX2 x 4 := by
  have T := type24OfFac F
  have hb : oblX2 x 4 ≠ 0 := (T.X2_pos (v := 4) (by decide)).ne'
  simp only [omega4]
  field_simp [hb]

theorem eq5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    oblX0 x 5 + oblX2 x 5 - 1 = omega5 x * oblX6 x 5 := by
  have T := type24OfFac F
  have hc : oblX6 x 5 ≠ 0 := (T.X6_pos (v := 5) (by decide)).ne'
  simp only [omega5]
  field_simp [hc]

theorem det3_frame (x : Fin 7 → ℝ³) (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℝ) :
    det3 (a0 • (x 0 - x 1) + a1 • (x 2 - x 1) + a2 • (x 6 - x 1))
         (b0 • (x 0 - x 1) + b1 • (x 2 - x 1) + b2 • (x 6 - x 1))
         (c0 • (x 0 - x 1) + c1 • (x 2 - x 1) + c2 • (x 6 - x 1)) =
      (a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)) *
        det24 x := by
  simpa [det24] using det3_comb (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) a0 a1 a2 b0 b1 b2 c0 c1 c2

/-! ### L1: Cross product positivity `0 < c3 * b5 - c5 * b3` -/

theorem cross35_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < oblX6 x 3 * oblX2 x 5 - oblX6 x 5 * oblX2 x 3 := by
  have T := type24OfFac F
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  -- `F.f 3` vanishes on `0, 3, 4, 5` and is negative on `1, 2, 6`.
  have f3_1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have f3_2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have f3_6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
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
  -- Eliminate `α`: `α * F025(y4) = ...` where `F025(y4) < 0` since `4 ∉ {0, 2, 5}`.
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
  have hD45 : 0 < oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5 := by
    have e_comb : (α - β) * (oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5) +
        α * oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 - omega5 x * oblX6 x 4 - 1) = 0 := by
      have := eq5 F
      linear_combination oblX6 x 5 * h4 - oblX6 x 4 * h5 + α * oblX6 x 4 * this
    have hαβ : α - β = -F.f 3 (x 2) := by dsimp [α, β]; ring
    have hαβ_pos : 0 < α - β := by rw [hαβ]; linarith
    have hrhs_pos : 0 < -α * oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 - omega5 x * oblX6 x 4 - 1) := by
      have : α * oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 - omega5 x * oblX6 x 4 - 1) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hα hc5) (by linarith)
      linarith
    nlinarith
  -- Now use Lemma M (`lemmaM_quad_decomp`) to express `(b3, c3)` as `s (b4, c4) + t (b5, c5)`!
  obtain ⟨s, t, hs, -, -, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have hdec1 : x 3 - x 1 = (1 - s - t) • (x 0 - x 1) + s • (x 4 - x 1) + t • (x 5 - x 1) := by
    have : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hdec
    calc x 3 - x 1 = (x 0 - x 1) + (x 3 - x 0) := by abel
      _ = (x 0 - x 1) + (s • (x 4 - x 0) + t • (x 5 - x 0)) := by rw [this]
      _ = (1 - s - t) • (x 0 - x 1) + s • (x 4 - x 1) + t • (x 5 - x 1) := by
          rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) from by abel,
              show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) from by abel]
          module
  -- Extract `oblX2` and `oblX6` by linearity of `vol3`:
  have hb3 : oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5 := by
    have hd := T.det_ne
    simp only [oblX2]
    have hv : vol3 (x 0 - x 1) (x 3 - x 1) (x 6 - x 1) =
        s * vol3 (x 0 - x 1) (x 4 - x 1) (x 6 - x 1) +
        t * vol3 (x 0 - x 1) (x 5 - x 1) (x 6 - x 1) := by
      rw [hdec1]
      simp only [vol3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hv]; ring
  have hc3 : oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
    simp only [oblX6]
    have hv : vol3 (x 0 - x 1) (x 2 - x 1) (x 3 - x 1) =
        s * vol3 (x 0 - x 1) (x 2 - x 1) (x 4 - x 1) +
        t * vol3 (x 0 - x 1) (x 2 - x 1) (x 5 - x 1) := by
      rw [hdec1]
      simp only [vol3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hv]; ring
  have hid : oblX6 x 3 * oblX2 x 5 - oblX6 x 5 * oblX2 x 3 =
      s * (oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5) := by
    rw [hb3, hc3]; ring
  rw [hid]
  exact mul_pos hs hD45

/-! ### L2: Nine facet signs at `w02 = x 2 - x 0` -/

/-! ### L3: Convexity / pencil inequalities at `w02` (gap G3 fix) -/

/-! ### L4: Eight `det3` row formulas on `![1, 2, 5, 3, 6]` at `w02 = x 2 - x 0` -/

/-! ### L5: Generic lex-triple `SplitAny24` packing lemma -/

/-! ### L6: Leaf packers at `w02` -/

/-! ### L7: ZMod 5 `RobUniLex` lemmas (including gap G1 fix) -/

/-! ### L8: `w02` dichotomy -/

/-! ### L9: U-Q4 bound at `u07 = (x 0 - x 1) + omega3 x • (x 2 - x 1)` -/

/-! ### L10: `m4half` (Steps 1–3) and `isRupert_of_m4half` -/

end Minimality.T24.M4

