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

theorem w02_facings {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h346 : F.f 8 (x 2) < F.f 8 (x 0)) :
    ⟪F.N 0, x 2 - x 0⟫ = 0 ∧ ⟪F.N 1, x 2 - x 0⟫ < 0 ∧ ⟪F.N 2, x 2 - x 0⟫ = 0 ∧
    ⟪F.N 3, x 2 - x 0⟫ < 0 ∧ ⟪F.N 4, x 2 - x 0⟫ < 0 ∧ 0 < ⟪F.N 5, x 2 - x 0⟫ ∧
    0 < ⟪F.N 6, x 2 - x 0⟫ ∧ 0 < ⟪F.N 7, x 2 - x 0⟫ ∧ ⟪F.N 8, x 2 - x 0⟫ < 0 := by
  have hf : ∀ t : Fin 9, ⟪F.N t, x 2 - x 0⟫ = F.f t (x 2) - F.f t (x 0) :=
    fun t => (F.hN t (x 2) (x 0)).symm
  simp only [hf]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [F.zero 0 2 (by decide), F.zero 0 0 (by decide), sub_self]
  · rw [F.zero 1 0 (by decide), sub_zero]; exact F.neg 1 2 (by decide)
  · rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide), sub_self]
  · rw [F.zero 3 0 (by decide), sub_zero]; exact F.neg 3 2 (by decide)
  · rw [F.zero 4 0 (by decide), sub_zero]; exact F.neg 4 2 (by decide)
  · rw [F.zero 5 2 (by decide), zero_sub, neg_pos]; exact F.neg 5 0 (by decide)
  · rw [F.zero 6 2 (by decide), zero_sub, neg_pos]; exact F.neg 6 0 (by decide)
  · rw [F.zero 7 2 (by decide), zero_sub, neg_pos]; exact F.neg 7 0 (by decide)
  · linarith

/-! ### L3: Convexity / pencil inequalities at `w02` (gap G3 fix) -/

/-! ### L4: Eight `det3` row formulas on `![1, 2, 5, 3, 6]` at `w02 = x 2 - x 0` -/

/-! ### L5: Generic lex-triple `SplitAny24` packing lemma -/

/-! ### L6: Leaf packers at `w02` -/

private theorem hfac_R1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h346 : F.f 8 (x 2) < F.f 8 (x 0)) (d2 : ℝ³) :
    let pat : Fin 9 → Bool := fun t => decide (t = 5 ∨ t = 6 ∨ t = 7)
    let dm : ℝ³ := x 5 + x 1 - 2 • x 2
    ∀ t : Fin 9,
      LexPos3 (if pat t then ⟪F.N t, x 2 - x 0⟫ else -⟪F.N t, x 2 - x 0⟫)
              (if pat t then ⟪F.N t, dm⟫ else -⟪F.N t, dm⟫)
              (if pat t then ⟪F.N t, d2⟫ else -⟪F.N t, d2⟫) := by
  have hw := w02_facings F h346
  intro pat dm t
  fin_cases t <;> simp [pat]
  · refine Or.inr ⟨by linarith [hw.1], Or.inl ?_⟩
    dsimp [dm]
    have e : -⟪F.N 0, x 5 + x 1 - 2 • x 2⟫ =
        -(⟪F.N 0, x 5 - x 2⟫ + ⟪F.N 0, x 1 - x 2⟫) := by
      simp only [inner_sub_right, inner_add_right, two_smul]; ring
    rw [e, ← F.hN 0 (x 5) (x 2), ← F.hN 0 (x 1) (x 2),
      F.zero 0 2 (by decide), F.zero 0 1 (by decide), sub_zero, sub_self, add_zero]
    linarith [F.neg 0 5 (by decide)]
  · exact Or.inl (by linarith [hw.2.1])
  · refine Or.inr ⟨by linarith [hw.2.2.1], Or.inl ?_⟩
    dsimp [dm]
    have e : -⟪F.N 2, x 5 + x 1 - 2 • x 2⟫ =
        -(⟪F.N 2, x 5 - x 2⟫ + ⟪F.N 2, x 1 - x 2⟫) := by
      simp only [inner_sub_right, inner_add_right, two_smul]; ring
    rw [e, ← F.hN 2 (x 5) (x 2), ← F.hN 2 (x 1) (x 2),
      F.zero 2 2 (by decide), F.zero 2 5 (by decide), sub_self, sub_zero, zero_add]
    linarith [F.neg 2 1 (by decide)]
  · exact Or.inl (by linarith [hw.2.2.2.1])
  · exact Or.inl (by linarith [hw.2.2.2.2.1])
  · exact Or.inl hw.2.2.2.2.2.1
  · exact Or.inl hw.2.2.2.2.2.2.1
  · exact Or.inl hw.2.2.2.2.2.2.2.1
  · exact Or.inl (by linarith [hw.2.2.2.2.2.2.2.2])

/-! ### L7: ZMod 5 `RobUniLex` lemmas (including gap G1 fix) -/

/-! ### L8: `w02` dichotomy -/

/-! ### L9: U-Q4 bound at `u07 = (x 0 - x 1) + omega3 x • (x 2 - x 1)` -/

theorem weak_shadow_of_frontDiag {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (c : ZMod 4 → Fin 7) (hc : Function.Injective c)
    (U Dn : Finset (Fin 9)) (hcyc : S0xCycUD s0x_S24 c U Dn)
    (u d1 d2 : ℝ³)
    (hU : ∀ t ∈ U, LexPos3 ⟪F.N t, u⟫ ⟪F.N t, d1⟫ ⟪F.N t, d2⟫)
    (hD : ∀ t ∈ Dn, LexPos3 (-⟪F.N t, u⟫) (-⟪F.N t, d1⟫) (-⟪F.N t, d2⟫))
    (hdiag : FrontDiag (x (c 1)) (x (c 3)) (x (c 0)) (x (c 2)) u)
    {i j : ZMod 4} (hij : (j, i) ∈ Minimality.RimCell.diagPairs)
    (hL : ¬ LexAny F) :
    0 ≤ ⟪x (c i) - x (c j), u⟫ := by
  by_contra hcon
  push Not at hcon
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at hcon; exact lt_irrefl _ hcon
  obtain ⟨s, t, γ, hs0, hs1, ht0, ht1, hγ0, hdiag_vec⟩ := hdiag
  have hdiag_pos : 0 < (1 - s) * (1 - t) * (⟪x (c 1), u⟫ - ⟪x (c 0), u⟫) +
      (1 - s) * t * (⟪x (c 1), u⟫ - ⟪x (c 2), u⟫) +
      s * (1 - t) * (⟪x (c 3), u⟫ - ⟪x (c 0), u⟫) +
      s * t * (⟪x (c 3), u⟫ - ⟪x (c 2), u⟫) := by
    have hinner := congrArg (fun w => ⟪w, u⟫) hdiag_vec
    have hrhs : 0 < ⟪γ • u, u⟫ := by
      rw [real_inner_smul_left]
      exact mul_pos hγ0 (real_inner_self_pos.mpr hu_ne)
    rw [← hinner] at hrhs
    have hlhs : ⟪(x (c 1) + s • (x (c 3) - x (c 1))) -
        (x (c 0) + t • (x (c 2) - x (c 0))), u⟫ =
        (1 - s) * (1 - t) * (⟪x (c 1), u⟫ - ⟪x (c 0), u⟫) +
        (1 - s) * t * (⟪x (c 1), u⟫ - ⟪x (c 2), u⟫) +
        s * (1 - t) * (⟪x (c 3), u⟫ - ⟪x (c 0), u⟫) +
        s * t * (⟪x (c 3), u⟫ - ⟪x (c 2), u⟫) := by
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left]; ring
    linarith
  have hex_pos : ∃ q ∈ Minimality.RimCell.diagPairs,
      LexLt3 (⟪x (c q.1), u⟫, ⟪x (c q.1), d1⟫, ⟪x (c q.1), d2⟫)
             (⟪x (c q.2), u⟫, ⟪x (c q.2), d1⟫, ⟪x (c q.2), d2⟫) := by
    by_contra hno
    push Not at hno
    have h01 : ⟪x (c 1), u⟫ - ⟪x (c 0), u⟫ ≤ 0 := by
      by_contra h; push Not at h
      exact hno (0, 1) (by decide) (Or.inl (by dsimp only; linarith))
    have h21 : ⟪x (c 1), u⟫ - ⟪x (c 2), u⟫ ≤ 0 := by
      by_contra h; push Not at h
      exact hno (2, 1) (by decide) (Or.inl (by dsimp only; linarith))
    have h03 : ⟪x (c 3), u⟫ - ⟪x (c 0), u⟫ ≤ 0 := by
      by_contra h; push Not at h
      exact hno (0, 3) (by decide) (Or.inl (by dsimp only; linarith))
    have h23 : ⟪x (c 3), u⟫ - ⟪x (c 2), u⟫ ≤ 0 := by
      by_contra h; push Not at h
      exact hno (2, 3) (by decide) (Or.inl (by dsimp only; linarith))
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr ht1),
      mul_nonneg (sub_nonneg.mpr hs1) ht0, mul_nonneg hs0 (sub_nonneg.mpr ht1), mul_nonneg hs0 ht0]
  have hex_neg : ∃ p ∈ Minimality.RimCell.diagPairs,
      LexLt3 (⟪x (c p.2), u⟫, ⟪x (c p.2), d1⟫, ⟪x (c p.2), d2⟫)
             (⟪x (c p.1), u⟫, ⟪x (c p.1), d1⟫, ⟪x (c p.1), d2⟫) := by
    refine ⟨(j, i), hij, Or.inl ?_⟩
    dsimp only
    rw [← sub_pos, ← inner_sub_left, show x (c j) - x (c i) = -(x (c i) - x (c j)) from by abel,
      inner_neg_left]
    linarith
  apply hL
  exact ⟨4, inferInstance, c, U, Dn, u, d1, d2, by decide, hc, hcyc, hU, hD,
    robUniLex_four_of_mixed hex_pos hex_neg⟩

theorem u07_facings {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hC : CbarIn x) (hc3 : oblX6 x 3 < 1) :
    let u07 : ℝ³ := (x 0 - x 1) + omega3 x • (x 2 - x 1)
    (∀ t ∈ ({2, 3, 7, 8} : Finset (Fin 9)), LexPos3 ⟪F.N t, u07⟫ ⟪F.N t, x 6 - x 1⟫ 0) ∧
    (∀ t ∈ ({0, 4, 5} : Finset (Fin 9)), LexPos3 (-⟪F.N t, u07⟫) (-⟪F.N t, x 6 - x 1⟫) (-0)) := by
  have T := type24OfFac F
  have hom3 : 0 < omega3 x := hC.1
  have hom4 : 0 < omega4 x := hC.2.1
  have hom34 : 1 < omega3 x * omega4 x :=
    Minimality.omega_prod_gt_one hC.1 hC.2.1 hC.2.2.1 hC.2.2.2
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hc3_pos : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  let u07 : ℝ³ := (x 0 - x 1) + omega3 x • (x 2 - x 1)
  have hu0 : ⟪F.N 0, u07⟫ = 0 := by
    dsimp [u07]
    rw [inner_add_right, inner_smul_right, ← F.hN 0 (x 0) (x 1), ← F.hN 0 (x 2) (x 1),
      F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)]
    ring
  have hu7 : ⟪F.N 7, u07⟫ = 0 := by
    have ev := fac_eval F 7 3
    rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev
    have e3 := eq3 F
    have hprod : oblX0 x 3 * ⟪F.N 7, u07⟫ = 0 := by
      dsimp [u07]
      rw [inner_add_right, inner_smul_right, ← F.hN 7 (x 0) (x 1), ← F.hN 7 (x 2) (x 1),
        F.zero 7 2 (by decide)]
      linear_combination -ev + F.f 7 (x 1) * e3
    exact (mul_eq_zero.mp hprod).resolve_left ha3.ne'
  have hu2 : 0 < ⟪F.N 2, u07⟫ := by
    dsimp [u07]
    rw [inner_add_right, inner_smul_right, ← F.hN 2 (x 0) (x 1), ← F.hN 2 (x 2) (x 1),
      F.zero 2 0 (by decide), F.zero 2 2 (by decide)]
    have : 0 < -F.f 2 (x 1) := by linarith [F.neg 2 1 (by decide)]
    nlinarith
  have hu3 : 0 < ⟪F.N 3, u07⟫ := by
    have ev := fac_eval F 3 3
    rw [F.zero 3 3 (by decide), F.zero 3 0 (by decide)] at ev
    have e3 := eq3 F
    have hprod : oblX0 x 3 * ⟪F.N 3, u07⟫ =
        (oblX6 x 3 - 1) * F.f 3 (x 2) - oblX6 x 3 * F.f 3 (x 6) := by
      dsimp [u07]
      rw [inner_add_right, inner_smul_right, ← F.hN 3 (x 0) (x 1), ← F.hN 3 (x 2) (x 1),
        F.zero 3 0 (by decide)]
      linear_combination -ev + (F.f 3 (x 1) - F.f 3 (x 2)) * e3
    have hpos : 0 < (oblX6 x 3 - 1) * F.f 3 (x 2) - oblX6 x 3 * F.f 3 (x 6) := by
      have h32 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
      have h36 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
      nlinarith
    rw [← hprod] at hpos
    exact pos_of_mul_pos_right hpos ha3.le
  have hu8 : 0 < ⟪F.N 8, u07⟫ := by
    have ev := fac_eval F 8 3
    rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at ev
    have e3 := eq3 F
    have hprod : oblX0 x 3 * ⟪F.N 8, u07⟫ = (oblX6 x 3 - 1) * F.f 8 (x 2) := by
      dsimp [u07]
      rw [inner_add_right, inner_smul_right, ← F.hN 8 (x 0) (x 1), ← F.hN 8 (x 2) (x 1)]
      linear_combination -ev + (F.f 8 (x 1) - F.f 8 (x 2)) * e3
    have hpos : 0 < (oblX6 x 3 - 1) * F.f 8 (x 2) :=
      mul_pos_of_neg_of_neg (by linarith) (F.neg 8 2 (by decide))
    rw [← hprod] at hpos
    exact pos_of_mul_pos_right hpos ha3.le
  have hu4 : ⟪F.N 4, u07⟫ < 0 := by
    have ev := fac_eval F 4 4
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev
    have e4 := eq4 F
    have hprod : oblX2 x 4 * ⟪F.N 4, u07⟫ =
        oblX2 x 4 * F.f 4 (x 1) * (omega3 x * omega4 x - 1) := by
      dsimp [u07]
      rw [inner_add_right, inner_smul_right, ← F.hN 4 (x 0) (x 1), ← F.hN 4 (x 2) (x 1),
        F.zero 4 0 (by decide)]
      linear_combination -omega3 x * ev + omega3 x * F.f 4 (x 1) * e4
    have hneg : oblX2 x 4 * F.f 4 (x 1) * (omega3 x * omega4 x - 1) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hb4 (F.neg 4 1 (by decide))) (by linarith)
    rw [← hprod] at hneg
    by_contra h; push Not at h
    nlinarith [mul_nonneg hb4.le h]
  have hu5 : ⟪F.N 5, u07⟫ < 0 := by
    dsimp [u07]
    rw [inner_add_right, inner_smul_right, ← F.hN 5 (x 0) (x 1), ← F.hN 5 (x 2) (x 1),
      F.zero 5 1 (by decide), F.zero 5 2 (by decide), sub_zero, sub_self, mul_zero, add_zero]
    exact F.neg 5 0 (by decide)
  constructor
  · intro tf ht
    fin_cases tf <;> dsimp only at ht ⊢ <;> (try exact absurd ht (by decide))
    · exact Or.inl (show 0 < ⟪F.N ⟨2, by decide⟩, u07⟫ from hu2)
    · exact Or.inl (show 0 < ⟪F.N ⟨3, by decide⟩, u07⟫ from hu3)
    · refine Or.inr ⟨show ⟪F.N ⟨7, by decide⟩, u07⟫ = 0 from hu7, Or.inl ?_⟩
      change 0 < ⟪F.N 7, x 6 - x 1⟫
      rw [← F.hN 7 (x 6) (x 1), F.zero 7 6 (by decide), zero_sub, neg_pos]
      exact F.neg 7 1 (by decide)
    · exact Or.inl (show 0 < ⟪F.N ⟨8, by decide⟩, u07⟫ from hu8)
  · intro tf ht
    fin_cases tf <;> dsimp only at ht ⊢ <;> (try exact absurd ht (by decide))
    · refine Or.inr ⟨by linarith [show ⟪F.N ⟨0, by decide⟩, u07⟫ = 0 from hu0], Or.inl ?_⟩
      change 0 < -⟪F.N 0, x 6 - x 1⟫
      rw [← F.hN 0 (x 6) (x 1), F.zero 0 1 (by decide), sub_zero, neg_pos]
      exact F.neg 0 6 (by decide)
    · exact Or.inl (by linarith [show ⟪F.N ⟨4, by decide⟩, u07⟫ < 0 from hu4])
    · exact Or.inl (by linarith [show ⟪F.N ⟨5, by decide⟩, u07⟫ < 0 from hu5])

theorem u07_frontDiag {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    FrontDiag (x 2) (x 4) (x 0) (x 6) ((x 0 - x 1) + omega3 x • (x 2 - x 1)) := by
  have T := type24OfFac F
  have hom3 : 0 < omega3 x := hC.1
  have hom4 : 0 < omega4 x := hC.2.1
  have hom34 : 1 < omega3 x * omega4 x :=
    Minimality.omega_prod_gt_one hC.1 hC.2.1 hC.2.2.1 hC.2.2.2
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hc3_pos : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  set den : ℝ := (1 + omega3 x) + oblX2 x 4 * (omega3 x * omega4 x - 1)
  have hden_pos : 0 < den := by
    dsimp [den]; nlinarith [mul_pos hb4 (show 0 < omega3 x * omega4 x - 1 by linarith)]
  set s : ℝ := (1 + omega3 x) / den
  set t : ℝ := s * oblX6 x 4
  set γ : ℝ := oblX2 x 4 * (1 + omega4 x) / den
  have hs0 : 0 < s := div_pos (by linarith) hden_pos
  have hs1 : s < 1 := by
    rw [div_lt_one hden_pos]
    dsimp [den]; nlinarith [mul_pos hb4 (show 0 < omega3 x * omega4 x - 1 by linarith)]
  have ht0 : 0 < t := mul_pos hs0 hc4
  have ht1 : t < 1 := by
    have h236_4 : oblX2 x 4 + oblX6 x 4 - omega3 x * oblX0 x 4 < 1 := by
      have ev := fac_eval F 7 4
      rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev
      have e3 := eq3 F
      have h70 : F.f 7 (x 0) - F.f 7 (x 1) = omega3 x * F.f 7 (x 1) := by
        have ev3 := fac_eval F 7 3
        rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev3
        have : oblX0 x 3 * ((F.f 7 (x 0) - F.f 7 (x 1)) - omega3 x * F.f 7 (x 1)) = 0 := by
          linear_combination -ev3 + F.f 7 (x 1) * e3
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha3.ne')
      have h71 : 0 < -F.f 7 (x 1) := by linarith [F.neg 7 1 (by decide)]
      have hprod : (-F.f 7 (x 1)) * (oblX2 x 4 + oblX6 x 4 - omega3 x * oblX0 x 4 - 1) = F.f 7 (x 4) := by
        rw [ev, h70]; ring
      nlinarith [F.neg 7 4 (by decide)]
    have hlt_den : (1 + omega3 x) * oblX6 x 4 < den := by
      have := eq4 F
      dsimp [den]
      nlinarith
    dsimp [t, s]
    rw [div_mul_eq_mul_div, div_lt_one hden_pos]
    exact hlt_den
  have hγ0 : 0 < γ := div_pos (mul_pos hb4 (by linarith)) hden_pos
  refine ⟨s, t, γ, hs0.le, hs1.le, ht0.le, ht1.le, hγ0, ?_⟩
  have hrep4 : x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
      oblX6 x 4 • (x 6 - x 1) := by rw [T.rep 4]; abel
  have hshift : (x 2 + s • (x 4 - x 2)) - (x 0 + t • (x 6 - x 0)) =
      (1 - s) • (x 2 - x 1) + s • (x 4 - x 1) - (1 - t) • (x 0 - x 1) - t • (x 6 - x 1) := by
    simp only [sub_smul, one_smul, smul_sub]; abel
  rw [hshift, hrep4]
  have e4 := eq4 F
  have hden_ne : den ≠ 0 := hden_pos.ne'
  have c0 : s * oblX0 x 4 - (1 - t) = γ := by
    dsimp [s, t, γ]
    field_simp [hden_ne]
    dsimp [den]
    linear_combination (1 + omega3 x) * e4
  have c2 : (1 - s) + s * oblX2 x 4 = γ * omega3 x := by
    dsimp [s, γ]
    field_simp [hden_ne]
    dsimp [den]; ring
  have c6 : s * oblX6 x 4 - t = 0 := by dsimp [t]; ring
  calc (1 - s) • (x 2 - x 1) +
        s • (oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1)) -
        (1 - t) • (x 0 - x 1) - t • (x 6 - x 1)
      = (s * oblX0 x 4 - (1 - t)) • (x 0 - x 1) + ((1 - s) + s * oblX2 x 4) • (x 2 - x 1) +
        (s * oblX6 x 4 - t) • (x 6 - x 1) := by
        simp only [smul_add, smul_smul, add_smul, sub_smul]; abel
    _ = γ • (x 0 - x 1) + (γ * omega3 x) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by
        rw [c0, c2, c6]
    _ = γ • ((x 0 - x 1) + omega3 x • (x 2 - x 1)) := by
        simp only [zero_smul, add_zero, smul_add, smul_smul]

/-! ### L10: `m4half` (Steps 1–3) and `isRupert_of_m4half` -/

end Minimality.T24.M4

