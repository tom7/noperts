module

public import Minimality.A70
public import Minimality.R16Lex
public import Minimality.ChainTails3

@[expose] public section

set_option autoImplicit false

/-!
# A71: the four-rim lex closer `0-1-2-5` (Astra A70 sec. 3b), general Gram metric

Frame `x1 = 0`, `A = x0 - x1`, `B = x2 - x1`, `C = x6 - x1`.  Lex levels `b = C - J6 B`, `d1 = B - A`, `0`;
rim `0-1-2-5`, up facets `{1,3,4,5,6,7,8}`, down facets `{0,2}`.
-/

namespace Minimality.A71

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66

variable {x : Fin 7 → ℝ³}

/-- **(1) The core closer.**  Any view `(b, d1, 0)` with the stated facet rows and the two strict depth
comparisons `z2 < z1`, `z5 < z0` (at level `b`) gives `LexAny`. -/
theorem lex0125_rows (F : S0xFac 9 s0x_S24 x) (b d1 : ℝ³)
    (n0 : ⟪F.N 0, b⟫ < 0) (n1 : 0 < ⟪F.N 1, b⟫) (n2 : ⟪F.N 2, b⟫ < 0) (n3 : 0 < ⟪F.N 3, b⟫)
    (n4 : 0 < ⟪F.N 4, b⟫) (n7 : 0 < ⟪F.N 7, b⟫) (n8 : 0 < ⟪F.N 8, b⟫)
    (n5 : ⟪F.N 5, b⟫ = 0) (n5' : 0 < ⟪F.N 5, d1⟫) (n6 : ⟪F.N 6, b⟫ = 0) (n6' : 0 < ⟪F.N 6, d1⟫)
    (z21 : ⟪x 2 - x 1, b⟫ < 0) (z50 : ⟪x 5 - x 0, b⟫ < 0) : Gen.LexAny F := by
  refine ⟨4, inferInstance, (![0, 1, 2, 5] : ZMod 4 → Fin 7), {1, 3, 4, 5, 6, 7, 8}, {0, 2},
    b, d1, 0, by decide,
    (by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)),
    (by unfold S0xCycUD; decide), ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl n1
    · exact Or.inl n3
    · exact Or.inl n4
    · exact Or.inr ⟨n5, Or.inl n5'⟩
    · exact Or.inr ⟨n6, Or.inl n6'⟩
    · exact Or.inl n7
    · exact Or.inl n8
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
  · rw [inner_sub_left] at z21 z50
    refine robUniLex_four_of_mixed ?_ ?_
    · exact ⟨((2 : ZMod 4), (1 : ZMod 4)), by decide,
        Or.inl (by dsimp only [Matrix.cons_val]; linarith)⟩
    · exact ⟨((0 : ZMod 4), (3 : ZMod 4)), by decide,
        Or.inl (by dsimp only [Matrix.cons_val]; linarith)⟩

/-- Inner products of facet normals with `C - J B`, in facet values. -/
theorem inner_Cb (F : S0xFac 9 s0x_S24 x) (J : ℝ) (t : Fin 9) :
    ⟪F.N t, (x 6 - x 1) - J • (x 2 - x 1)⟫ =
      (F.f t (x 6) - F.f t (x 1)) - J * (F.f t (x 2) - F.f t (x 1)) := by
  rw [inner_sub_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

/-- **(2) The closer in Astra's condition (5).**  `J6 = ⟪N6, C⟫ / ⟪N6, B⟫` (as `hJ`), `0 < J6 < 1`,
`V - U J6 > 0` (as `hn3`), `H < J6 E`. -/
theorem lex0125 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) {J : ℝ}
    (hJ : ⟪F.N 6, x 6 - x 1⟫ = J * ⟪F.N 6, x 2 - x 1⟫) (hJ0 : 0 < J) (hJ1 : J < 1)
    (hn3 : 0 < ⟪F.N 3, (x 6 - x 1) - J • (x 2 - x 1)⟫)
    (hHE : ⟪x 5 - x 0, x 6 - x 1⟫ < J * ⟪x 5 - x 0, x 2 - x 1⟫) : Gen.LexAny F := by
  have hO := hCR.1
  have hω5 : 0 < omega5 x := (Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR).2.2.1
  have hn2 := Minimality.R16Lex.n2_tilt F hω5
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hB : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr (hinj.ne (show (2 : Fin 7) ≠ 1 by decide)))
  have hJ' := hJ
  simp only [F.inner_sub] at hJ' hn2
  have e := fun t => inner_Cb F J t
  refine lex0125_rows F ((x 6 - x 1) - J • (x 2 - x 1)) (x 2 - x 1 - (x 0 - x 1)) ?_ ?_ ?_ hn3 ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e, F.zero 0 1 (by decide), F.zero 0 2 (by decide)]; linarith [F.neg 0 6 (by decide)]
  · rw [e, F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
    nlinarith [mul_pos hJ0 (neg_pos.2 (F.neg 1 2 (by decide)))]
  · rw [e, F.zero 2 2 (by decide)]
    nlinarith [mul_pos hJ0 (neg_pos.2 (F.neg 2 1 (by decide)))]
  · rw [e, F.zero 4 6 (by decide)]
    nlinarith [mul_pos (sub_pos.2 hJ1) (neg_pos.2 (F.neg 4 1 (by decide))),
      mul_pos hJ0 (neg_pos.2 (F.neg 4 2 (by decide)))]
  · rw [e, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
    nlinarith [mul_pos (sub_pos.2 hJ1) (neg_pos.2 (F.neg 7 1 (by decide)))]
  · rw [e, F.zero 8 6 (by decide)]
    nlinarith [mul_pos (sub_pos.2 hJ1) (neg_pos.2 (F.neg 8 1 (by decide))),
      mul_pos hJ0 (neg_pos.2 (F.neg 8 2 (by decide))),
      mul_pos hJ0 (neg_pos.2 (F.neg 8 1 (by decide)))]
  · rw [e, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]; ring
  · rw [inner_sub_right, F.inner_sub, F.inner_sub, F.zero 5 1 (by decide), F.zero 5 2 (by decide)]
    linarith [F.neg 5 0 (by decide)]
  · rw [e]; linarith
  · rw [inner_sub_right, F.inner_sub, F.inner_sub, F.zero 6 2 (by decide)]
    linarith [F.neg 6 0 (by decide)]
  · rw [inner_sub_right, real_inner_smul_right]
    nlinarith [hO.2.2, mul_pos hJ0 hB]
  · rw [inner_sub_right, real_inner_smul_right]
    linarith

/-- The `P5` identity `P5 = r (H - J6 E) - p (F + I6 E)`, `F = -N·A`, `N = x5 - x0`; `I6, J6` the facet-6
(`235`) coordinates, `(p, q, r)` the `(A, B, C)` coordinates of `x3 - x1`. -/
theorem p5_identity (F : S0xFac 9 s0x_S24 x) {I J : ℝ}
    (hI : ⟪F.N 6, x 0 - x 1⟫ = I * ⟪F.N 6, x 2 - x 1⟫)
    (hJ : ⟪F.N 6, x 6 - x 1⟫ = J * ⟪F.N 6, x 2 - x 1⟫) :
    ⟪x 5 - x 0, x 3 - x 2⟫ =
      oblX6 x 3 * (⟪x 5 - x 0, x 6 - x 1⟫ - J * ⟪x 5 - x 0, x 2 - x 1⟫)
        - oblX0 x 3 * (-⟪x 5 - x 0, x 0 - x 1⟫ + I * ⟪x 5 - x 0, x 2 - x 1⟫) := by
  have hk : 0 < ⟪F.N 6, x 2 - x 1⟫ := by
    rw [F.inner_sub, F.zero 6 2 (by decide)]; linarith [F.neg 6 1 (by decide)]
  have hq : oblX0 x 3 * I + oblX6 x 3 * J = 1 - oblX2 x 3 := by
    have e3 := Minimality.R16Lex.fac_rep F 6 3
    have e4 : ⟪F.N 6, x 3 - x 1⟫ = ⟪F.N 6, x 2 - x 1⟫ := by
      rw [F.inner_sub, F.inner_sub, F.zero 6 3 (by decide), F.zero 6 2 (by decide)]
    rw [e4, hI, hJ] at e3
    have h0 : (oblX0 x 3 * I + oblX6 x 3 * J - (1 - oblX2 x 3)) * ⟪F.N 6, x 2 - x 1⟫ = 0 := by
      linear_combination -e3
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · exact absurd h hk.ne'
  have hx3 : x 3 - x 2 = oblX0 x 3 • (x 0 - x 1) + (oblX2 x 3 - 1) • (x 2 - x 1) +
      oblX6 x 3 • (x 6 - x 1) := by
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, coord_eq F 3]; module
  rw [hx3, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right]
  linear_combination ⟪x 5 - x 0, x 2 - x 1⟫ * hq

/-- **(3) The P5 route.**  `P5 ≤ 0` and `F + I6 E < 0` give `H < J6 E`, hence `LexAny`. -/
theorem lex0125_P5 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) {I J : ℝ}
    (hI : ⟪F.N 6, x 0 - x 1⟫ = I * ⟪F.N 6, x 2 - x 1⟫)
    (hJ : ⟪F.N 6, x 6 - x 1⟫ = J * ⟪F.N 6, x 2 - x 1⟫) (hJ0 : 0 < J) (hJ1 : J < 1)
    (hn3 : 0 < ⟪F.N 3, (x 6 - x 1) - J • (x 2 - x 1)⟫)
    (hP5 : ⟪x 5 - x 0, x 3 - x 2⟫ ≤ 0)
    (hF : -⟪x 5 - x 0, x 0 - x 1⟫ + I * ⟪x 5 - x 0, x 2 - x 1⟫ < 0) : Gen.LexAny F := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hr : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have e := p5_identity F hI hJ
  refine lex0125 F hCR hJ hJ0 hJ1 hn3 ?_
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg hr.le (sub_nonneg.2 hc), mul_pos hp (neg_pos.2 hF)]

/-- **(4) The `pi24` reflection** (`B <-> C`, `x2 <-> x6`, `x4 <-> x5`, facets `0 1`, `2 4`, `6 8` swapped):
facet 6 becomes facet 8, `J6 = ⟪N8, B⟫ / ⟪N8, C⟫`. -/
theorem lex0125_refl (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hCR' : CoreRestDomain (x ∘ Sym.pi24) (Sym.sym24 F) s t) {J : ℝ}
    (hJ : ⟪F.N 8, x 2 - x 1⟫ = J * ⟪F.N 8, x 6 - x 1⟫) (hJ0 : 0 < J) (hJ1 : J < 1)
    (hn3 : 0 < ⟪F.N 3, (x 2 - x 1) - J • (x 6 - x 1)⟫)
    (hHE : ⟪x 4 - x 0, x 2 - x 1⟫ < J * ⟪x 4 - x 0, x 6 - x 1⟫) : Gen.LexAny F := by
  refine Sym.lexAny_sym F (lex0125 (Sym.sym24 F) hCR' (J := J) ?_ hJ0 hJ1 ?_ ?_)
  · simpa [Sym.sig24, Sym.pi24] using hJ
  · simpa [Sym.sig24, Sym.pi24] using hn3
  · simpa [Sym.pi24] using hHE

end Minimality.A71
