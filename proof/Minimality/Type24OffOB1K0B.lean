module

public import Minimality.Type24OffOB1K0
public import Minimality.Type24ViewGen

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the corners OSPEC27 left (job OSPEC30)

nopert229 notes/OPENSPECIAL-STRATEGY.md section 2r.

* **The `t > 1` letter of the K0 view is not needed** (`k0RU4_of_affT`).  On `kJ = 0` the plane identity
  `x 6 = ν x 2 + λ x 4 + μ x 5` has `λ a4 + μ a5 = 0` (`k0AffW_of`), so the `236` condition `a4 (t - 1) < t a5` of the
  K0 view is `t λ + (t - 1) μ > 0` (`K0AffT`).  Then for every linear depth

    `λ (s + t - 1) (z0 - z4) + λ (z3 - z2) + (t λ + (t - 1) μ) (z2 - z5) + (t - 1) (z6 - z2) = 0`,

  and `z4 < z0` gives `3 < 2`, `2 < 5` or `6 < 2` (`lex_comb4`).  With the acute angle `0 4 3` and `t > 1`, `4 < 5`
  holds (at level 1 `⟪x 5 - x 4, x 0 - x 4⟫ = |e4|² - ⟪e4, e5⟫`, and if that is `≤ 0` then `⟪e4, e5⟫ > 0` and the
  identity `⟪x 5 - x 3, x 0 - x 4⟫ = s |e4|² + (t - 1) ⟪e4, e5⟫` (`k0_z35_id`) gives `3 < 5`), so `lex_conv` gives
  `6 < 4`, `6 < 2` or `5 < 2`, and with `5 < 2` the new identity leaves `3 < 2` or `6 < 2`: the rim `2 3 4 6` is
  `RobUniLex`.  So the K0 view is a lex cell from the acute angle `0 4 3` and its `236` condition alone, for every
  `t` (`k0ViewOK_of_acute2`, mirror `k0ViewOK_sym_of_acute2`), and the K0 residue is the obtuse corner (`K0Res2`).
* **The obtuse corner of `bsCondSym_of_s1` is empty** (`bs1_h20_of`): on `s = 1` and `TBs1`, `6` below `3` along
  `e5` forces `2` below `0` along `e5`, for `a5 ≥ 1`.  Proof: project along `x 2 - x 6` (both `⟪·, e5⟫` and the
  face `236` are constant on it); in the oblique frame `⟪x v - x 1, e5⟫ = a_v l0 + (b_v + c_v) m`, the face `236`
  is `a γ0 + (b + c) γ1 ≤ γ1` (`γ0 < γ1`), `s = 1` and `x 4` below `236` give `f236 (x 5) > f236 (x 0)`, and the
  three signs are incompatible with `m ≤ l0` (a 2 x 2 elimination).  Mirror on `t = 1`: `bs1_h60_of`.  So
  `Bs1Res` reduces to `Bs1Res2` (one sign per tie).

* **The diagonal views** `(x 0 - x 3, x 4 - x 5, ±N3)` on `kJ = 0` off the double wall (`lexAny_of_diagA` /
  `lexAny_of_diagB`, through `Type24ViewGen.lexAny_of_view`): on the obtuse corner `3 < 4, 5 < 0` along the diagonal
  (`diag_sides_of_obtuse`); `126` is up (`diag_n5`), `4, 5` are lex comparable (`diag_45`), and the convex quad
  `2 5 4 6` of the plane `kJ = 0` (`diag_conv`, both forms of `lex_conv`) leaves one letter per rim: view A
  (`0345` up, rim `2 5 3 4 6`) needs the lower of `4, 5` below its other quad neighbour, view B (`0345` down, rim
  `2 5 0 4 6`) the higher above it.  Residue letter `K0DiagRes`: both fail, i.e. the quad's lowest and highest
  points along `x 0 - x 3` are `2` and `6`.

Residue: `Q45ResWR6` (= `Q45ResWR3` and `K0Res2`, `Bs1Res2` at a decomposition and `K0DiagRes`), **`OpenSpecialR6`**
(equivalent to `OpenSpecialR3`, `openSpecialR6_iff_R3`) and its chains.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section K0B
open Minimality.LexCell

/-! ### Lex helpers -/

theorem not_lexPos3_zero : ¬ LexPos3 0 0 0 := by
  rintro (h | ⟨_, h | ⟨_, h⟩⟩) <;> exact lt_irrefl _ h

theorem lexLt3_asymm' {p q : ℝ × ℝ × ℝ} (h1 : LexLt3 p q) (h2 : LexLt3 q p) : False :=
  lt_asymm ((Minimality.T24.A15.lexLt3_iff _ _).1 h1) ((Minimality.T24.A15.lexLt3_iff _ _).1 h2)

/-- **A positive combination with a lex-positive term**: if `k0 P + k1 X + k2 Y + k3 W = 0` componentwise
(`k0, k1, k2, k3 > 0`) and `P` is lex positive, one of `X`, `Y`, `W` is lex negative. -/
theorem lex_comb4 {P1 P2 P3 X1 X2 X3 Y1 Y2 Y3 W1 W2 W3 k0 k1 k2 k3 : ℝ} (h0 : 0 < k0) (h1 : 0 < k1)
    (h2 : 0 < k2) (h3 : 0 < k3) (e1 : k0 * P1 + k1 * X1 + k2 * Y1 + k3 * W1 = 0)
    (e2 : k0 * P2 + k1 * X2 + k2 * Y2 + k3 * W2 = 0) (e3 : k0 * P3 + k1 * X3 + k2 * Y3 + k3 * W3 = 0)
    (hP : LexPos3 P1 P2 P3) :
    LexPos3 (-X1) (-X2) (-X3) ∨ LexPos3 (-Y1) (-Y2) (-Y3) ∨ LexPos3 (-W1) (-W2) (-W3) := by
  by_contra hc
  simp only [not_or] at hc
  obtain ⟨hX, hY, hW⟩ := hc
  have NX := lexNN3_congr (neg_neg X1) (neg_neg X2) (neg_neg X3) (lexNN3_of_not hX)
  have NY := lexNN3_congr (neg_neg Y1) (neg_neg Y2) (neg_neg Y3) (lexNN3_of_not hY)
  have NW := lexNN3_congr (neg_neg W1) (neg_neg W2) (neg_neg W3) (lexNN3_of_not hW)
  have S := lexPos3_add_nn (lexPos3_mul h0 hP)
    (lexNN3_add (lexNN3_mul h1 NX) (lexNN3_add (lexNN3_mul h2 NY) (lexNN3_mul h3 NW)))
  exact not_lexPos3_zero (lexPos3_congr (by linarith) (by linarith) (by linarith) S)

/-! ### The plane identity with its weight relation -/

/-- The plane identity with the weight relation `λ a4 + μ a5 = 0` (the proof of `k0Aff_of`). -/
theorem k0AffW_of (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : 0 < oblX0 x 4) (h5 : 0 < oblX0 x 5) (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) :
    ∃ nu la mu : ℝ, 0 < nu ∧ 0 < la ∧ mu < 0 ∧ nu + la + mu = 1 ∧ x 6 = nu • x 2 + la • x 4 + mu • x 5 ∧
      la * oblX0 x 4 + mu * oblX0 x 5 = 0 := by
  have T := M4.type24OfFac F
  have hk := kJ_obl F hkJ
  set a4 := oblX0 x 4; set a5 := oblX0 x 5; set p4 := oblX2 x 4; set p5 := oblX2 x 5
  set c4 := oblX6 x 4; set c5 := oblX6 x 5
  set D := a5 * c4 - a4 * c5 with hDdef
  have hD : D ≠ 0 := b4.ne'
  have num : a4 * p5 - a5 * p4 + a5 - a4 = D := by rw [hDdef]; linear_combination -hk
  have s1 : (a4 * p5 - a5 * p4) / D + a5 / D + -a4 / D = 1 := by
    rw [show (a4 * p5 - a5 * p4) / D + a5 / D + -a4 / D = (a4 * p5 - a5 * p4 + a5 - a4) / D by ring, num,
      div_self hD]
  refine ⟨(a4 * p5 - a5 * p4) / D, a5 / D, -a4 / D, div_pos b3 b4, div_pos h5 b4,
    div_neg_of_neg_of_pos (by linarith) b4, s1, ?_, by ring⟩
  · have key : ((a4 * p5 - a5 * p4) / D) • x 2 + (a5 / D) • x 4 + (-a4 / D) • x 5 =
        ((a4 * p5 - a5 * p4) / D + a5 / D + -a4 / D) • x 1 + (a5 / D * a4 + -a4 / D * a5) • (x 0 - x 1) +
        ((a4 * p5 - a5 * p4) / D + a5 / D * p4 + -a4 / D * p5) • (x 2 - x 1) +
        (a5 / D * c4 + -a4 / D * c5) • (x 6 - x 1) := by
      rw [T.rep 4, T.rep 5]; module
    have s2 : a5 / D * a4 + -a4 / D * a5 = 0 := by ring
    have s3 : (a4 * p5 - a5 * p4) / D + a5 / D * p4 + -a4 / D * p5 = 0 := by field_simp; ring
    have s4 : a5 / D * c4 + -a4 / D * c5 = 1 := by
      rw [show a5 / D * c4 + -a4 / D * c5 = (a5 * c4 - a4 * c5) / D by ring, ← hDdef, div_self hD]
    rw [key, s1, s2, s3, s4]; module

/-- The plane identity at the decomposition `t`, with the `236` weight `t λ + (t - 1) μ > 0`. -/
def K0AffT (x : Fin 7 → ℝ³) (t : ℝ) : Prop :=
  ∃ nu la mu : ℝ, 0 < nu ∧ 0 < la ∧ mu < 0 ∧ nu + la + mu = 1 ∧ x 6 = nu • x 2 + la • x 4 + mu • x 5 ∧
    0 < t * la + (t - 1) * mu

/-- **The `236` condition of the K0 view is the weight sign**: `a4 (t - 1) < t a5` gives `K0AffT x t`. -/
theorem k0AffT_of (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : 0 < oblX0 x 4) (h5 : 0 < oblX0 x 5) (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) {t : ℝ}
    (h7 : oblX0 x 4 * (t - 1) < t * oblX0 x 5) : K0AffT x t := by
  obtain ⟨nu, la, mu, hnu, hla, hmu, hs, e, hw⟩ := k0AffW_of F hkJ h4 h5 b3 b4
  refine ⟨nu, la, mu, hnu, hla, hmu, hs, e, ?_⟩
  have k : oblX0 x 4 * (t * la + (t - 1) * mu) = -mu * (t * oblX0 x 5 - oblX0 x 4 * (t - 1)) := by
    linear_combination t * hw
  have : 0 < oblX0 x 4 * (t * la + (t - 1) * mu) := by
    rw [k]; exact mul_pos (by linarith) (by linarith)
  exact pos_of_mul_pos_right this h4.le

/-- **The mirror weight sign**: `a5 (s - 1) < s a4` gives `K0AffT (x ∘ π24) s`. -/
theorem k0AffT_sym_of (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : 0 < oblX0 x 4) (h5 : 0 < oblX0 x 5) (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) {s : ℝ}
    (h7 : oblX0 x 5 * (s - 1) < s * oblX0 x 4) : K0AffT (x ∘ Sym.pi24) s := by
  obtain ⟨nu, la, mu, hnu, hla, hmu, hs, e, hw⟩ := k0AffW_of F hkJ h4 h5 b3 b4
  have hn : nu ≠ 0 := hnu.ne'
  refine ⟨1 / nu, -mu / nu, -la / nu, by positivity, div_pos (by linarith) hnu,
    div_neg_of_neg_of_pos (by linarith) hnu, ?_, ?_, ?_⟩
  · field_simp; linarith
  · simp only [Function.comp_apply, Sym.pi24_2, Sym.pi24_4, Sym.pi24_5, Sym.pi24_6]
    rw [e, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    field_simp
    module
  · have k : oblX0 x 5 * (s * (-mu / nu) + (s - 1) * (-la / nu)) =
        la / nu * (s * oblX0 x 4 - oblX0 x 5 * (s - 1)) := by
      linear_combination (-s / nu) * hw
    have : 0 < oblX0 x 5 * (s * (-mu / nu) + (s - 1) * (-la / nu)) := by
      rw [k]; exact mul_pos (div_pos hla hnu) (by linarith)
    exact pos_of_mul_pos_right this h5.le

/-! ### The K0 rim for `t > 1` without the `3`-below-`5` letter -/

/-- **The identity of the `t > 1` letter**: `⟪x 5 - x 3, x 0 - x 4⟫ = s |e4|² + (t - 1) ⟪e4, e5⟫`. -/
theorem k0_z35_id {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 5 - x 3, x 0 - x 4⟫ =
      s * ⟪x 4 - x 0, x 4 - x 0⟫ + (t - 1) * ⟪x 4 - x 0, x 5 - x 0⟫ := by
  have e1 : x 5 - x 3 = (1 - t) • (x 5 - x 0) - s • (x 4 - x 0) := by
    rw [show x 5 - x 3 = (x 5 - x 0) - (x 3 - x 0) by abel, hdec]; module
  have e2 : x 0 - x 4 = -(x 4 - x 0) := (neg_sub _ _).symm
  rw [e1, e2, inner_neg_right, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm (x 4 - x 0) (x 5 - x 0)]
  ring

/-- **The K0 rim `2 3 4 6` for `t > 1`** from the plane identity with the `236` weight and the acute angle `0 4 3`
(no condition on `3` versus `5`). -/
theorem k0RU4_of_affT (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hA : K0AffT x t) (hs0 : 0 < s) (ht : 1 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h43 : 0 < ⟪x 0 - x 4, x 3 - x 4⟫) :
    RobUniLex (k0Z F rimK4) := by
  obtain ⟨nu, la, mu, hnu, hla, hmu, hs, e, hw⟩ := hA
  set u := x 0 - x 4
  set w := x 0 - x 5
  set n := F.N 3
  have hE : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.2 (bs1_e4_ne F)
  have L43 : LexLt3 (⟪x 4, u⟫, ⟪x 4, w⟫, ⟪x 4, n⟫) (⟪x 3, u⟫, ⟪x 3, w⟫, ⟪x 3, n⟫) := by
    refine Or.inl ?_
    have : ⟪x 3, u⟫ - ⟪x 4, u⟫ = ⟪u, x 3 - x 4⟫ := by rw [← inner_sub_left, real_inner_comm]
    show 0 < ⟪x 3, u⟫ - ⟪x 4, u⟫
    rw [this]; exact h43
  -- `4` below `5` at level 1, or through `3`
  have L45 : LexLt3 (⟪x 4, u⟫, ⟪x 4, w⟫, ⟪x 4, n⟫) (⟪x 5, u⟫, ⟪x 5, w⟫, ⟪x 5, n⟫) := by
    have e45 : ⟪x 5, u⟫ - ⟪x 4, u⟫ = ⟪x 4 - x 0, x 4 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ := by
      rw [← inner_sub_left, show x 5 - x 4 = (x 5 - x 0) - (x 4 - x 0) by abel,
        show u = -(x 4 - x 0) from (neg_sub _ _).symm, inner_neg_right, inner_sub_left,
        real_inner_comm (x 4 - x 0) (x 5 - x 0)]
      ring
    by_cases hc : 0 < ⟪x 5, u⟫ - ⟪x 4, u⟫
    · exact Or.inl hc
    · have h35 : 0 < ⟪x 5 - x 3, u⟫ := by
        rw [k0_z35_id hdec]
        have : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ := by linarith
        nlinarith
      refine lexLt3_trans' L43 (Or.inl ?_)
      show 0 < ⟪x 5, u⟫ - ⟪x 3, u⟫
      rw [← inner_sub_left]; exact h35
  have hv : ∀ v : ℝ³, ⟪x 6, v⟫ = nu * ⟪x 2, v⟫ + la * ⟪x 4, v⟫ + mu * ⟪x 5, v⟫ := by
    intro v; rw [e, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
  have h3v : ∀ v : ℝ³, ⟪x 3, v⟫ = ⟪x 0, v⟫ + s * (⟪x 4, v⟫ - ⟪x 0, v⟫) + t * (⟪x 5, v⟫ - ⟪x 0, v⟫) := by
    intro v
    have := congrArg (fun y => ⟪y, v⟫) hdec
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at this
    linarith
  have C := lex_conv hnu hla hmu hs (hv u) (hv w) (hv n) L45
  -- the new identity
  have idv : ∀ v : ℝ³, la * (s + t - 1) * (⟪x 0, v⟫ - ⟪x 4, v⟫) + la * (⟪x 3, v⟫ - ⟪x 2, v⟫) +
      (t * la + (t - 1) * mu) * (⟪x 2, v⟫ - ⟪x 5, v⟫) + (t - 1) * (⟪x 6, v⟫ - ⟪x 2, v⟫) = 0 := by
    intro v
    rw [hv v, h3v v]
    linear_combination (t - 1) * ⟪x 2, v⟫ * hs
  have P0 : LexPos3 (⟪x 0, u⟫ - ⟪x 4, u⟫) (⟪x 0, w⟫ - ⟪x 4, w⟫) (⟪x 0, n⟫ - ⟪x 4, n⟫) := by
    refine Or.inl ?_
    rw [← inner_sub_left, show u = x 0 - x 4 from rfl]
    exact real_inner_self_pos.2 (by rw [← neg_sub]; exact neg_ne_zero.2 (bs1_e4_ne F))
  have D := lex_comb4 (mul_pos hla (by linarith)) hla hw (by linarith) (idv u) (idv w) (idv n) P0
  refine robUniLex_four_of_mixed ⟨(2, 1), by decide, L43⟩ ?_
  rcases C with C | C | C
  · exact ⟨(2, 3), by decide, C⟩
  · exact ⟨(0, 3), by decide, C⟩
  · rcases D with D | D | D
    · have D' : LexLt3 (⟪x 3, u⟫, ⟪x 3, w⟫, ⟪x 3, n⟫) (⟪x 2, u⟫, ⟪x 2, w⟫, ⟪x 2, n⟫) :=
        lexPos3_congr (by ring) (by ring) (by ring) D
      exact ⟨(0, 1), by decide, D'⟩
    · have D' : LexLt3 (⟪x 2, u⟫, ⟪x 2, w⟫, ⟪x 2, n⟫) (⟪x 5, u⟫, ⟪x 5, w⟫, ⟪x 5, n⟫) :=
        lexPos3_congr (by ring) (by ring) (by ring) D
      exact (lexLt3_asymm' (p := (⟪x 5, u⟫, ⟪x 5, w⟫, ⟪x 5, n⟫)) (q := (⟪x 2, u⟫, ⟪x 2, w⟫, ⟪x 2, n⟫)) C D').elim
    · have D' : LexLt3 (⟪x 6, u⟫, ⟪x 6, w⟫, ⟪x 6, n⟫) (⟪x 2, u⟫, ⟪x 2, w⟫, ⟪x 2, n⟫) :=
        lexPos3_congr (by ring) (by ring) (by ring) D
      exact ⟨(0, 3), by decide, D'⟩

/-- **The K0 view from the acute angle `0 4 3` alone** (every `t`; the `t > 1` letter of `k0ViewOK_of_acute` is
dropped). -/
theorem k0ViewOK_of_acute2 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : 1 < oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h7 : oblX0 x 4 * (t - 1) < t * oblX0 x 5) (h43 : 0 < ⟪x 0 - x 4, x 3 - x 4⟫) : K0ViewOK F := by
  rcases le_or_gt t 1 with ht | ht
  · exact k0ViewOK_of_acute F hkJ h4 h5 b3 b4 hs0 ht0 hst hdec h7 h43 (fun h => absurd h (not_lt.2 ht))
  · exact k0ViewOK_of F hkJ h4 h5 hs0 ht0 hdec h7 ⟨fun h => absurd h (not_le.2 ht), fun _ =>
      k0RU4_of_affT F (k0AffT_of F hkJ (by linarith) (by linarith) b3 b4 h7) hs0 ht hdec h43⟩

/-- **The mirror**: the K0 view of `π24 x` from the acute angle `0 5 3` alone. -/
theorem k0ViewOK_sym_of_acute2 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h5 : 1 < oblX0 x 5) (h4 : 1 ≤ oblX0 x 4) (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h7 : oblX0 x 5 * (s - 1) < s * oblX0 x 4) (h53 : 0 < ⟪x 0 - x 5, x 3 - x 5⟫) :
    K0ViewOK (Sym.sym24 F) := by
  rcases le_or_gt s 1 with hs | hs
  · exact k0ViewOK_sym_of_acute F hkJ h5 h4 b3 b4 hs0 ht0 hst hdec h7 h53 (fun h => absurd h (not_lt.2 hs))
  · have hdec' : (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 0 =
        t • ((x ∘ Sym.pi24) 4 - (x ∘ Sym.pi24) 0) + s • ((x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0) := by
      simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
      rw [hdec]; abel
    have g53 : 0 < ⟪(x ∘ Sym.pi24) 0 - (x ∘ Sym.pi24) 4, (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 4⟫ := by
      simpa only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4] using h53
    exact k0ViewOK_sym_of F hkJ h5 h4 hs0 ht0 hdec h7 ⟨fun h => absurd h (not_le.2 hs), fun _ =>
      k0RU4_of_affT (Sym.sym24 F) (k0AffT_sym_of F hkJ (by linarith) (by linarith) b3 b4 h7) ht0 hs hdec' g53⟩

/-- What a residue point satisfies on `kJ = 0`: per K0 view off its wall and with its `236` condition, the angle
`0 4 3` (mirror `0 5 3`) is obtuse or right.  (`K0Res` without its `t > 1` / `s > 1` letters.) -/
def K0Res2 (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 →
    (1 < oblX0 x 4 → oblX0 x 4 * (t - 1) < t * oblX0 x 5 → ⟪x 0 - x 4, x 3 - x 4⟫ ≤ 0) ∧
    (1 < oblX0 x 5 → oblX0 x 5 * (s - 1) < s * oblX0 x 4 → ⟪x 0 - x 5, x 3 - x 5⟫ ≤ 0)

/-- **Off both K0 views the angles `0 4 3`, `0 5 3` are not acute** (where the views apply). -/
theorem k0Res2_of (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hK : ¬ K0ViewOK F)
    (hKs : ¬ K0ViewOK (Sym.sym24 F)) : K0Res2 x s t := by
  intro hkJ
  constructor
  · intro ha h7
    by_contra hc
    exact hK (k0ViewOK_of_acute2 F hkJ ha h5 b3 b4 hs0 ht0 hst hdec h7 (lt_of_not_ge hc))
  · intro ha h7
    by_contra hc
    exact hKs (k0ViewOK_sym_of_acute2 F hkJ ha h4 b3 b4 hs0 ht0 hst hdec h7 (lt_of_not_ge hc))

/-! ### The obtuse corner of the Bs views on `s = 1` / `t = 1` is empty -/

/-- Inner products in the oblique frame at `1`. -/
theorem rep_inner (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (w : ℝ³) :
    ⟪x v - x 1, w⟫ = oblX0 x v * ⟪x 0 - x 1, w⟫ + oblX2 x v * ⟪x 2 - x 1, w⟫ + oblX6 x v * ⟪x 6 - x 1, w⟫ := by
  have h := (M4.type24OfFac F).rep v
  have e : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
    conv_lhs => rw [h]
    abel
  rw [e, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]

/-- The core 2 x 2 elimination: the depth `⟪·, e⟫` with `⟪x 2 - x 1, e⟫ = ⟪x 6 - x 1, e⟫ = m`, the face `236`
values `γ0 = ⟪N, x 0 - x 1⟫ < γ1 = ⟪N, x 2 - x 1⟫` (`γ1 > 0`), a vertex `3` of `236` (`a3 γ0 + q3 γ1 = γ1`, `a3 > 0`)
below `x 6` along `e`, and a vertex `B` (`aB ≥ 1`) with `f236 (x B) > f236 (x 0)` and `e` pointing from `0` to
`B`: then `m > l0`. -/
theorem bs1_core {a3 q3 aB qB l0 m g0 g1 : ℝ} (ha3 : 0 < a3) (haB : 1 ≤ aB) (hg1 : 0 < g1) (hg01 : g0 < g1)
    (h3 : a3 * g0 + q3 * g1 = g1) (hK : 0 < (aB - 1) * g0 + qB * g1)
    (h36 : a3 * l0 + q3 * m - m < 0) (hB : 0 < aB * l0 + qB * m - l0) : 0 < m - l0 := by
  by_contra hle
  push Not at hle
  -- `γ1 l0 - γ0 m < 0`
  have P1 : g1 * l0 - g0 * m < 0 := by
    have k : g1 * (a3 * l0 + q3 * m - m) = a3 * (g1 * l0 - g0 * m) := by linear_combination m * h3
    have : a3 * (g1 * l0 - g0 * m) < 0 := by rw [← k]; exact mul_neg_of_pos_of_neg hg1 h36
    by_contra hc; push Not at hc; nlinarith
  -- `m K' > 0`, so `m > 0`
  have hm : 0 < m := by
    have k : m * ((aB - 1) * g0 + qB * g1) = (aB - 1) * (g0 * m - g1 * l0) + g1 * (aB * l0 + qB * m - l0) := by
      ring
    have : 0 < m * ((aB - 1) * g0 + qB * g1) := by
      rw [k]; have := mul_nonneg (sub_nonneg.2 haB) (by linarith : (0:ℝ) ≤ g0 * m - g1 * l0)
      nlinarith [mul_pos hg1 hB]
    exact pos_of_mul_pos_left this hK.le
  nlinarith [mul_pos (sub_pos.2 hg01) hm, mul_nonneg hg1.le (sub_nonneg.2 hle)]

/-- **The obtuse corner of `bsCondSym_of_s1` is empty**: on `s = 1` and `TBs1`, `6` below `3` along `e5` forces
`2` below `0` along `e5` (for `a5 ≥ 1`; no angle condition). -/
theorem bs1_h20_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : s = 1) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusBs1 x)
    (h36 : ⟪x 3 - x 6, x 5 - x 0⟫ < 0) (h5 : 1 ≤ oblX0 x 5) : 0 < ⟪x 2 - x 0, x 5 - x 0⟫ := by
  have T := M4.type24OfFac F
  set e := x 5 - x 0 with he
  set N := F.N 7
  have hf1 := F.neg 7 1 (by decide)
  have hf0 := F.neg 7 0 (by decide)
  have hf4 := F.neg 7 4 (by decide)
  have z2 := F.zero 7 2 (by decide)
  have z3 := F.zero 7 3 (by decide)
  have z6 := F.zero 7 6 (by decide)
  have j : ∀ i k : Fin 7, ⟪x i - x k, N⟫ = F.f 7 (x i) - F.f 7 (x k) := fun i k => by
    rw [real_inner_comm]; exact F.inner_sub 7 i k
  have r3N := rep_inner F 3 N
  have r5N := rep_inner F 5 N
  rw [j, j, j, j, z2, z3, z6] at r3N
  rw [j, j, j, j, z2, z6] at r5N
  have dN : ⟪x 3 - x 0, N⟫ = ⟪x 4 - x 0, N⟫ + t * ⟪x 5 - x 0, N⟫ := by
    rw [hdec, hs, one_smul, inner_add_left, real_inner_smul_left]
  rw [j, j, j, z3] at dN
  have hK0 : 0 < t * (F.f 7 (x 5) - F.f 7 (x 0)) := by linarith
  have hK : 0 < F.f 7 (x 5) - F.f 7 (x 0) := pos_of_mul_pos_right hK0 ht0.le
  have r3e := rep_inner F 3 e
  have r5e := rep_inner F 5 e
  have hm6 : ⟪x 6 - x 1, e⟫ = ⟪x 2 - x 1, e⟫ := by
    unfold Q45TieLocusBs1 at hT; rw [inner_sub_left, inner_sub_left, hT]
  have hE : 0 < ⟪e, e⟫ := real_inner_self_pos.2 (bs1_e5_ne F)
  have eE : ⟪e, e⟫ = ⟪x 5 - x 1, e⟫ - ⟪x 0 - x 1, e⟫ := by
    rw [← inner_sub_left]; congr 1; rw [he]; abel
  have e36 : ⟪x 3 - x 6, e⟫ = ⟪x 3 - x 1, e⟫ - ⟪x 6 - x 1, e⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have e20 : ⟪x 2 - x 0, e⟫ = ⟪x 2 - x 1, e⟫ - ⟪x 0 - x 1, e⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  rw [e20]
  have ha3 := T.X0_pos (v := 3) (by decide)
  rw [hm6] at r3e r5e
  refine bs1_core (q3 := oblX2 x 3 + oblX6 x 3) (qB := oblX2 x 5 + oblX6 x 5)
    (g0 := F.f 7 (x 0) - F.f 7 (x 1)) (g1 := 0 - F.f 7 (x 1)) ha3 h5 (by linarith) (by linarith) ?_ ?_ ?_ ?_
  · linear_combination -r3N
  · have k : (oblX0 x 5 - 1) * (F.f 7 (x 0) - F.f 7 (x 1)) + (oblX2 x 5 + oblX6 x 5) * (0 - F.f 7 (x 1)) =
        F.f 7 (x 5) - F.f 7 (x 0) := by linear_combination -r5N
    rw [k]; exact hK
  · rw [e36, hm6] at h36; linarith
  · linarith

/-- **The mirror: the obtuse corner of `bsCond_of_t1` is empty**: on `t = 1` and `TCt1`, `2` below `3` along `e4`
forces `6` below `0` along `e4` (for `a4 ≥ 1`). -/
theorem bs1_h60_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs0 : 0 < s) (ht : t = 1)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusCt1 x)
    (h32 : ⟪x 3 - x 2, x 4 - x 0⟫ < 0) (h4 : 1 ≤ oblX0 x 4) : 0 < ⟪x 6 - x 0, x 4 - x 0⟫ := by
  have T := M4.type24OfFac F
  set e := x 4 - x 0 with he
  set N := F.N 7
  have hf1 := F.neg 7 1 (by decide)
  have hf0 := F.neg 7 0 (by decide)
  have z2 := F.zero 7 2 (by decide)
  have z3 := F.zero 7 3 (by decide)
  have z6 := F.zero 7 6 (by decide)
  have j : ∀ i k : Fin 7, ⟪x i - x k, N⟫ = F.f 7 (x i) - F.f 7 (x k) := fun i k => by
    rw [real_inner_comm]; exact F.inner_sub 7 i k
  have r3N := rep_inner F 3 N
  have r5N := rep_inner F 4 N
  rw [j, j, j, j, z2, z3, z6] at r3N
  rw [j, j, j, j, z2, z6] at r5N
  have dN : ⟪x 3 - x 0, N⟫ = s * ⟪x 4 - x 0, N⟫ + ⟪x 5 - x 0, N⟫ := by
    rw [hdec, ht, one_smul, inner_add_left, real_inner_smul_left]
  rw [j, j, j, z3] at dN
  have hf5 := F.neg 7 5 (by decide)
  have hK0 : 0 < s * (F.f 7 (x 4) - F.f 7 (x 0)) := by linarith
  have hK : 0 < F.f 7 (x 4) - F.f 7 (x 0) := pos_of_mul_pos_right hK0 hs0.le
  have r3e := rep_inner F 3 e
  have r5e := rep_inner F 4 e
  have hm6 : ⟪x 6 - x 1, e⟫ = ⟪x 2 - x 1, e⟫ := by
    unfold Q45TieLocusCt1 at hT; rw [inner_sub_left, inner_sub_left, hT]
  have hE : 0 < ⟪e, e⟫ := real_inner_self_pos.2 (bs1_e4_ne F)
  have eE : ⟪e, e⟫ = ⟪x 4 - x 1, e⟫ - ⟪x 0 - x 1, e⟫ := by
    rw [← inner_sub_left]; congr 1; rw [he]; abel
  have e36 : ⟪x 3 - x 2, e⟫ = ⟪x 3 - x 1, e⟫ - ⟪x 2 - x 1, e⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have e20 : ⟪x 6 - x 0, e⟫ = ⟪x 6 - x 1, e⟫ - ⟪x 0 - x 1, e⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  rw [e20, hm6]
  have ha3 := T.X0_pos (v := 3) (by decide)
  rw [hm6] at r3e r5e
  refine bs1_core (q3 := oblX2 x 3 + oblX6 x 3) (qB := oblX2 x 4 + oblX6 x 4)
    (g0 := F.f 7 (x 0) - F.f 7 (x 1)) (g1 := 0 - F.f 7 (x 1)) ha3 h4 (by linarith) (by linarith) ?_ ?_ ?_ ?_
  · linear_combination -r3N
  · have k : (oblX0 x 4 - 1) * (F.f 7 (x 0) - F.f 7 (x 1)) + (oblX2 x 4 + oblX6 x 4) * (0 - F.f 7 (x 1)) =
        F.f 7 (x 4) - F.f 7 (x 0) := by linear_combination -r5N
    rw [k]; exact hK
  · rw [e36] at h32; linarith
  · linarith

/-- What a residue point satisfies on the ties `TBs1` (`s = 1`) and `TCt1` (`t = 1`) with `126` up: `6` not below
`3` along `e5` (mirror: `2` not below `3` along `e4`).  (`Bs1Res` without its obtuse corner, which is empty.) -/
def Bs1Res2 (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  (s = 1 → Q45TieLocusBs1 x → (1 < oblX0 x 5 ∨ (oblX0 x 5 = 1 ∧ oblX0 x 4 = 1)) →
    0 ≤ ⟪x 3 - x 6, x 5 - x 0⟫) ∧
  (t = 1 → Q45TieLocusCt1 x → (1 < oblX0 x 4 ∨ (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1)) →
    0 ≤ ⟪x 3 - x 2, x 4 - x 0⟫)

/-- **Off the lex cells the tie letters hold** (`bsCondSym_of_s1` with `bs1_h20_of`, `bsCond_of_t1` with
`bs1_h60_of`). -/
theorem bs1Res2_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hL : ¬ Gen.LexAny F) : Bs1Res2 x s t := by
  constructor
  · intro hs hT ha
    by_contra hc
    push Not at hc
    have h5 : 1 ≤ oblX0 x 5 := by rcases ha with h | h; exacts [h.le, h.1.ge]
    have h20 := bs1_h20_of F hs ht0 hdec hT hc h5
    exact hL (lexAny_of_bsView_sym F (bsViewOK_sym_of F hs0 ht0 hdec (bsCondSym_of_s1 F hs ht0 hdec hc h20 ha)))
  · intro ht hT ha
    by_contra hc
    push Not at hc
    have h4 : 1 ≤ oblX0 x 4 := by rcases ha with h | h; exacts [h.le, h.1.ge]
    have h60 := bs1_h60_of F hs0 ht hdec hT hc h4
    exact hL (lexAny_of_bsView F (bsViewOK_of F hs0 ht0 hdec (bsCond_of_t1 F hs0 ht hdec hc h60 ha)))


/-! ### The diagonal views `(x 0 - x 3, x 4 - x 5, ±N3)` on `kJ = 0` (the obtuse corner) -/

/-- Rim `2 5 0 4 6` (facets `012 016 025 046 126` up, `0345 235 236 346` down). -/
def rimDg : ZMod 5 → Fin 7 := ![2, 5, 0, 4, 6]
def UDg : Finset (Fin 9) := {0, 1, 2, 4, 5}
def DnDg : Finset (Fin 9) := {3, 6, 7, 8}

/-- `126` is up along the diagonal `x 0 - x 3` off the double wall. -/
theorem diag_n5 (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (ha : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : 0 < ⟪F.N 5, x 0 - x 3⟫ := by
  have j : ∀ v : Fin 7, ⟪x v - x 1, F.N 5⟫ = oblX0 x v * ⟪x 0 - x 1, F.N 5⟫ := by
    intro v
    rw [rep_inner F v (F.N 5), real_inner_comm (F.N 5) (x 2 - x 1), real_inner_comm (F.N 5) (x 6 - x 1), F.inner_sub 5 2 1,
      F.inner_sub 5 6 1, F.zero 5 2 (by decide), F.zero 5 6 (by decide), F.zero 5 1 (by decide)]
    ring
  have g : ⟪x 0 - x 1, F.N 5⟫ < 0 := by
    rw [real_inner_comm, F.inner_sub 5 0 1, F.zero 5 1 (by decide)]; linarith [F.neg 5 0 (by decide)]
  have d : ⟪x 3 - x 0, F.N 5⟫ = s * ⟪x 4 - x 0, F.N 5⟫ + t * ⟪x 5 - x 0, F.N 5⟫ := by
    rw [hdec, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have sub : ∀ v : Fin 7, ⟪x v - x 0, F.N 5⟫ = ⟪x v - x 1, F.N 5⟫ - ⟪x 0 - x 1, F.N 5⟫ := by
    intro v; rw [← inner_sub_left]; congr 1; abel
  rw [sub 3, sub 4, sub 5, j 3, j 4, j 5] at d
  have e : ⟪F.N 5, x 0 - x 3⟫ = -(⟪x 3 - x 1, F.N 5⟫ - ⟪x 0 - x 1, F.N 5⟫) := by
    have : x 0 - x 3 = -((x 3 - x 1) - (x 0 - x 1)) := by abel
    rw [this, inner_neg_right, inner_sub_right, real_inner_comm (x 3 - x 1) (F.N 5),
      real_inner_comm (x 0 - x 1) (F.N 5)]
  rw [e, j 3]
  have hp : 0 < s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by
    rcases ha with ha | ha
    · nlinarith [mul_nonneg ht0.le (sub_nonneg.2 h5)]
    · nlinarith [mul_nonneg hs0.le (sub_nonneg.2 h4)]
  have k : -(oblX0 x 3 * ⟪x 0 - x 1, F.N 5⟫ - ⟪x 0 - x 1, F.N 5⟫) =
      (s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) * -⟪x 0 - x 1, F.N 5⟫ := by linear_combination -d
  rw [k]; exact mul_pos hp (neg_pos.2 g)

/-- The lex order of `4` and `5` in the diagonal views: level 1, then `|x 4 - x 5|² > 0`. -/
theorem diag_45 (F : S0xFac 9 s0x_S24 x) (n : ℝ³) :
    (⟪x 4 - x 5, x 0 - x 3⟫ < 0 →
      LexLt3 (⟪x 4, x 0 - x 3⟫, ⟪x 4, x 4 - x 5⟫, ⟪x 4, n⟫) (⟪x 5, x 0 - x 3⟫, ⟪x 5, x 4 - x 5⟫, ⟪x 5, n⟫)) ∧
    (0 ≤ ⟪x 4 - x 5, x 0 - x 3⟫ →
      LexLt3 (⟪x 5, x 0 - x 3⟫, ⟪x 5, x 4 - x 5⟫, ⟪x 5, n⟫) (⟪x 4, x 0 - x 3⟫, ⟪x 4, x 4 - x 5⟫, ⟪x 4, n⟫)) := by
  have e1 : ⟪x 4, x 0 - x 3⟫ - ⟪x 5, x 0 - x 3⟫ = ⟪x 4 - x 5, x 0 - x 3⟫ := (inner_sub_left _ _ _).symm
  have e2 : ⟪x 4, x 4 - x 5⟫ - ⟪x 5, x 4 - x 5⟫ = ⟪x 4 - x 5, x 4 - x 5⟫ := (inner_sub_left _ _ _).symm
  have h45 : x 4 - x 5 ≠ 0 := sub_ne_zero.2 (fun h => by
    have := (M4.type24OfFac F).inj h; exact absurd this (by decide))
  have hp := real_inner_self_pos.2 h45
  constructor
  · intro h; exact Or.inl (by show 0 < ⟪x 5, x 0 - x 3⟫ - ⟪x 4, x 0 - x 3⟫; linarith)
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl (by show 0 < ⟪x 4, x 0 - x 3⟫ - ⟪x 5, x 0 - x 3⟫; linarith)
    · exact Or.inr ⟨by show ⟪x 4, x 0 - x 3⟫ - ⟪x 5, x 0 - x 3⟫ = 0; linarith,
        Or.inl (by show 0 < ⟪x 4, x 4 - x 5⟫ - ⟪x 5, x 4 - x 5⟫; linarith)⟩

/-- The plane identity's convexity in both forms, for the depth triple of a view. -/
theorem diag_conv (hA : K0Aff x) (u d n : ℝ³) :
    (LexLt3 (⟪x 4, u⟫, ⟪x 4, d⟫, ⟪x 4, n⟫) (⟪x 5, u⟫, ⟪x 5, d⟫, ⟪x 5, n⟫) →
      LexLt3 (⟪x 6, u⟫, ⟪x 6, d⟫, ⟪x 6, n⟫) (⟪x 4, u⟫, ⟪x 4, d⟫, ⟪x 4, n⟫) ∨
      LexLt3 (⟪x 6, u⟫, ⟪x 6, d⟫, ⟪x 6, n⟫) (⟪x 2, u⟫, ⟪x 2, d⟫, ⟪x 2, n⟫) ∨
      LexLt3 (⟪x 5, u⟫, ⟪x 5, d⟫, ⟪x 5, n⟫) (⟪x 2, u⟫, ⟪x 2, d⟫, ⟪x 2, n⟫)) ∧
    (LexLt3 (⟪x 5, u⟫, ⟪x 5, d⟫, ⟪x 5, n⟫) (⟪x 4, u⟫, ⟪x 4, d⟫, ⟪x 4, n⟫) →
      LexLt3 (⟪x 2, u⟫, ⟪x 2, d⟫, ⟪x 2, n⟫) (⟪x 5, u⟫, ⟪x 5, d⟫, ⟪x 5, n⟫) ∨
      LexLt3 (⟪x 2, u⟫, ⟪x 2, d⟫, ⟪x 2, n⟫) (⟪x 6, u⟫, ⟪x 6, d⟫, ⟪x 6, n⟫) ∨
      LexLt3 (⟪x 4, u⟫, ⟪x 4, d⟫, ⟪x 4, n⟫) (⟪x 6, u⟫, ⟪x 6, d⟫, ⟪x 6, n⟫)) := by
  have hv : ∀ (y : Fin 7 → ℝ³) (nu la mu : ℝ) (a b c r : Fin 7), y r = nu • y a + la • y b + mu • y c →
      ∀ v : ℝ³, ⟪y r, v⟫ = nu * ⟪y a, v⟫ + la * ⟪y b, v⟫ + mu * ⟪y c, v⟫ := by
    intro y nu la mu a b c r e v
    rw [e, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  constructor
  · obtain ⟨nu, la, mu, hnu, hla, hmu, hs, e⟩ := hA
    intro h
    exact lex_conv hnu hla hmu hs (hv x _ _ _ 2 4 5 6 e u) (hv x _ _ _ 2 4 5 6 e d) (hv x _ _ _ 2 4 5 6 e n) h
  · obtain ⟨nu, la, mu, hnu, hla, hmu, hs, e⟩ := k0Aff_sym hA
    simp only [Function.comp_apply, Sym.pi24_2, Sym.pi24_4, Sym.pi24_5, Sym.pi24_6] at e
    intro h
    exact lex_conv hnu hla hmu hs (hv x _ _ _ 6 5 4 2 e u) (hv x _ _ _ 6 5 4 2 e d) (hv x _ _ _ 6 5 4 2 e n) h

/-- Level-1 strict comparison along `x 0 - x 3` gives the lex comparison. -/
theorem diag_lt (a b : Fin 7) (d n : ℝ³) (h : 0 < ⟪x b - x a, x 0 - x 3⟫) :
    LexLt3 (⟪x a, x 0 - x 3⟫, ⟪x a, d⟫, ⟪x a, n⟫) (⟪x b, x 0 - x 3⟫, ⟪x b, d⟫, ⟪x b, n⟫) :=
  Or.inl (by show 0 < ⟪x b, x 0 - x 3⟫ - ⟪x a, x 0 - x 3⟫; rw [← inner_sub_left]; exact h)

/-- **The diagonal view A** `(x 0 - x 3, x 4 - x 5, N3)` (`0345` up, rim `2 5 3 4 6`): on `kJ = 0` off the double
wall, with `3` below `4` and `5` along the diagonal `x 0 - x 3` (automatic when both angles `0 4 3`, `0 5 3` are
not acute) and the lower of `4, 5` below its other quad neighbour (`6` resp. `2`), the view is a lex cell. -/
theorem lexAny_of_diagA (F : S0xFac 9 s0x_S24 x) (hA : K0Aff x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (ha : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h34 : 0 < ⟪x 4 - x 3, x 0 - x 3⟫) (h35 : 0 < ⟪x 5 - x 3, x 0 - x 3⟫)
    (hL : (⟪x 4 - x 5, x 0 - x 3⟫ < 0 → 0 < ⟪x 6 - x 4, x 0 - x 3⟫) ∧
      (0 ≤ ⟪x 4 - x 5, x 0 - x 3⟫ → 0 < ⟪x 2 - x 5, x 0 - x 3⟫)) : Gen.LexAny F := by
  have f5 := diag_n5 F h4 h5 ha hs0 ht0 hdec
  have Q := diag_45 F (F.N 3)
  have C := diag_conv hA (x 0 - x 3) (x 4 - x 5) (F.N 3)
  have l34 := diag_lt 3 4 (x 4 - x 5) (F.N 3) h34
  have l35 := diag_lt 3 5 (x 4 - x 5) (F.N 3) h35
  rcases lt_or_ge ⟪x 4 - x 5, x 0 - x 3⟫ 0 with hd | hd
  · have q := Q.1 hd
    have l46 := diag_lt 4 6 (x 4 - x 5) (F.N 3) (hL.1 hd)
    exact Minimality.T24.ViewGen.lexAny_of_view F ![.pair 0 3, .pair 4 5, .nrm 3 true] ![0, 0, 0] rimK5 UK5 DnK5
      [(5, 0, .pos)] f5 [] trivial [] trivial
      [[(3, 4)], [(3, 5)], [(4, 5)], [(4, 6)], [(6, 4), (6, 2), (5, 2)]] ⟨l34, l35, q, l46, C.1 q⟩ (by decide)
  · have q := Q.2 hd
    have l52 := diag_lt 5 2 (x 4 - x 5) (F.N 3) (hL.2 hd)
    exact Minimality.T24.ViewGen.lexAny_of_view F ![.pair 0 3, .pair 4 5, .nrm 3 true] ![0, 0, 0] rimK5 UK5 DnK5
      [(5, 0, .pos)] f5 [] trivial [] trivial
      [[(3, 4)], [(3, 5)], [(5, 4)], [(5, 2)], [(2, 5), (2, 6), (4, 6)]] ⟨l34, l35, q, l52, C.2 q⟩ (by decide)

/-- **The diagonal view B** `(x 0 - x 3, x 4 - x 5, -N3)` (`0345` down, rim `2 5 0 4 6`): with `4` and `5` below `0`
along the diagonal and the higher of `4, 5` above its other quad neighbour, the view is a lex cell. -/
theorem lexAny_of_diagB (F : S0xFac 9 s0x_S24 x) (hA : K0Aff x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (ha : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h04 : 0 < ⟪x 0 - x 4, x 0 - x 3⟫) (h05 : 0 < ⟪x 0 - x 5, x 0 - x 3⟫)
    (hL : (0 ≤ ⟪x 4 - x 5, x 0 - x 3⟫ → 0 < ⟪x 4 - x 6, x 0 - x 3⟫) ∧
      (⟪x 4 - x 5, x 0 - x 3⟫ < 0 → 0 < ⟪x 5 - x 2, x 0 - x 3⟫)) : Gen.LexAny F := by
  have f5 := diag_n5 F h4 h5 ha hs0 ht0 hdec
  have Q := diag_45 F (-F.N 3)
  have C := diag_conv hA (x 0 - x 3) (x 4 - x 5) (-F.N 3)
  have l40 := diag_lt 4 0 (x 4 - x 5) (-F.N 3) h04
  have l50 := diag_lt 5 0 (x 4 - x 5) (-F.N 3) h05
  rcases lt_or_ge ⟪x 4 - x 5, x 0 - x 3⟫ 0 with hd | hd
  · have q := Q.1 hd
    have l25 := diag_lt 2 5 (x 4 - x 5) (-F.N 3) (hL.2 hd)
    exact Minimality.T24.ViewGen.lexAny_of_view F ![.pair 0 3, .pair 4 5, .nrm 3 false] ![0, 0, 0] rimDg UDg DnDg
      [(5, 0, .pos)] f5 [] trivial [] trivial
      [[(4, 0)], [(5, 0)], [(4, 5)], [(2, 5)], [(6, 4), (6, 2), (5, 2)]] ⟨l40, l50, q, l25, C.1 q⟩ (by decide)
  · have q := Q.2 hd
    have l64 := diag_lt 6 4 (x 4 - x 5) (-F.N 3) (hL.1 hd)
    exact Minimality.T24.ViewGen.lexAny_of_view F ![.pair 0 3, .pair 4 5, .nrm 3 false] ![0, 0, 0] rimDg UDg DnDg
      [(5, 0, .pos)] f5 [] trivial [] trivial
      [[(4, 0)], [(5, 0)], [(5, 4)], [(6, 4)], [(2, 5), (2, 6), (4, 6)]] ⟨l40, l50, q, l64, C.2 q⟩ (by decide)

/-- On the obtuse corner the side conditions of both diagonal views hold: an angle `0 4 3` that is not acute puts
`4` strictly between `3` and `0` along the diagonal `x 0 - x 3`. -/
theorem diag_sides_of_obtuse (F : S0xFac 9 s0x_S24 x) (a : Fin 7) (ha3 : a ≠ 3) (ha0 : a ≠ 0)
    (h : ⟪x 0 - x a, x 3 - x a⟫ ≤ 0) : 0 < ⟪x a - x 3, x 0 - x 3⟫ ∧ 0 < ⟪x 0 - x a, x 0 - x 3⟫ := by
  have inj := (M4.type24OfFac F).inj
  have n3 : x a - x 3 ≠ 0 := sub_ne_zero.2 (fun e => ha3 (inj e))
  have n0 : x 0 - x a ≠ 0 := sub_ne_zero.2 (fun e => ha0 (inj e).symm)
  have p3 := real_inner_self_pos.2 n3
  have p0 := real_inner_self_pos.2 n0
  have e1 : ⟪x a - x 3, x 0 - x 3⟫ = ⟪x a - x 3, x a - x 3⟫ - ⟪x 0 - x a, x 3 - x a⟫ := by
    rw [show x 0 - x 3 = (x 0 - x a) + (x a - x 3) by abel, inner_add_right,
      show x 3 - x a = -(x a - x 3) by abel, inner_neg_right, real_inner_comm (x 0 - x a)]; ring
  have e2 : ⟪x 0 - x a, x 0 - x 3⟫ = ⟪x 0 - x a, x 0 - x a⟫ - ⟪x 0 - x a, x 3 - x a⟫ := by
    rw [show x 0 - x 3 = (x 0 - x a) - (x 3 - x a) by abel, inner_sub_right]
  exact ⟨by rw [e1]; linarith, by rw [e2]; linarith⟩

/-- What a residue point satisfies on `kJ = 0` off the double wall: per diagonal view whose side condition holds,
its quad letter fails (the lower, resp. higher, of `4, 5` along `x 0 - x 3` is not beyond its other quad
neighbour). -/
def K0DiagRes (x : Fin 7 → ℝ³) : Prop :=
  det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 → (1 < oblX0 x 4 ∨ 1 < oblX0 x 5) →
    (0 < ⟪x 4 - x 3, x 0 - x 3⟫ → 0 < ⟪x 5 - x 3, x 0 - x 3⟫ →
      (⟪x 4 - x 5, x 0 - x 3⟫ < 0 ∧ ⟪x 6 - x 4, x 0 - x 3⟫ ≤ 0) ∨
      (0 ≤ ⟪x 4 - x 5, x 0 - x 3⟫ ∧ ⟪x 2 - x 5, x 0 - x 3⟫ ≤ 0)) ∧
    (0 < ⟪x 0 - x 4, x 0 - x 3⟫ → 0 < ⟪x 0 - x 5, x 0 - x 3⟫ →
      (0 ≤ ⟪x 4 - x 5, x 0 - x 3⟫ ∧ ⟪x 4 - x 6, x 0 - x 3⟫ ≤ 0) ∨
      (⟪x 4 - x 5, x 0 - x 3⟫ < 0 ∧ ⟪x 5 - x 2, x 0 - x 3⟫ ≤ 0))

/-- **Off the lex cells the diagonal letters fail** (`lexAny_of_diagA`, `lexAny_of_diagB`). -/
theorem k0DiagRes_of (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hL : ¬ Gen.LexAny F) : K0DiagRes x := by
  intro hkJ ha
  have hA := k0Aff_of F hkJ (by linarith) (by linarith) b3 b4
  constructor
  · intro h34 h35
    by_contra hc
    push Not at hc
    exact hL (lexAny_of_diagA F hA h4 h5 ha hs0 ht0 hdec h34 h35 hc)
  · intro h04 h05
    by_contra hc
    push Not at hc
    exact hL (lexAny_of_diagB F hA h4 h5 ha hs0 ht0 hdec h04 h05 hc)

/-! ### The residue -/

/-- `Q45ResWR3` with the K0 obtuse corner (`K0Res2`), the one-sign tie letters (`Bs1Res2`) at a decomposition and
the diagonal letters (`K0DiagRes`). -/
def Q45ResWR6 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR3 F ∧ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧
    K0Res2 x s t ∧ Bs1Res2 x s t ∧ K0DiagRes x

/-- **`Q45ResWR3 ⊆ Q45ResWR6`** off the lex cells, under the frame signs. -/
theorem q45ResWR6_of_R3 {F : S0xFac 9 s0x_S24 x} (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) (hL : ¬ Gen.LexAny F) (h : Q45ResWR3 F) :
    Q45ResWR6 F := by
  obtain ⟨s, t, hs, ht, hst, hd, -⟩ := h.2
  exact ⟨h, s, t, hs, ht, hst, hd, k0Res2_of F h4 h5 b3 b4 hs ht hst hd (fun hK => hL (lexAny_of_k0View F hK))
    (fun hK => hL (lexAny_of_k0View_sym F hK)), bs1Res2_of F hs ht hd hL, k0DiagRes_of F h4 h5 b3 b4 hs ht hd hL⟩

/-- [OPEN] **The special piece after OSPEC30, Rupert form**: `OpenSpecialR3` with `Q45ResWR6` in place of
`Q45ResWR3` (equivalent to it: `openSpecialR6_iff_R3`). -/
def OpenSpecialR6 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR6 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR6 ↔ OpenSpecialR3` (`q45ResWR6_of_R3` with `¬ LexAny` from `HoleFull`). -/
theorem openSpecialR6_iff_R3 : OpenSpecialR6 ↔ OpenSpecialR3 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR6_of_R3 h4 h5 b3 b4 hF.1.2.2.2.1 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR6 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R6 (h : OpenSpecialR6) : OpenSpecialQU :=
  openSpecialQU_of_R3 (openSpecialR6_iff_R3.1 h)

/-- [PROVED] Generic + special (after OSPEC30) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R6 (h1 : OpenOB1) (h2 : OpenSpecialR6) : Open24Rupert :=
  open24Rupert_of_split_R3 h1 (openSpecialR6_iff_R3.1 h2)

end K0B

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR6` (OSPEC30). -/
theorem open24Rupert_of_cellCoverEmpty28_R6 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR6) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R3 hN (OSpec.openSpecialR6_iff_R3.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR6`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R6 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR6) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R3 hN (OSpec.openSpecialR6_iff_R3.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR6`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R6 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR6) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R3 hN (OSpec.openSpecialR6_iff_R3.1 hS)

end Minimality.T24.Cell
