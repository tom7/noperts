module

public import Minimality.TailFacetTieW63A

@[expose] public section

/-!
# s696: the `z0 = z2` (Z) stratum of the `r = 1` facet tie (REPORT688, L688a / L688b)

* `l7 F = ⟪N7, u⟫ • d - ⟪N7, d⟫ • u` (`u = x2 - x0`, `d = x4 - x0`), `Wexpr = ⟪u, l7⟫`.
* `w_view_Z` (L688a): `Wexpr < 0` closes by the lex view `(x3 - x6, l7, u)`, rim 0-2-6-4.
* `l7_view_Z` (L688b): `Wexpr ≥ 0`, `⟪N1, l7⟫ < 0`, `1 ≤ t` close by the lex view `(-l7, u, x3 - x6)`,
  rim 0-6-3-5.  No cone representation is needed: `⟪d, l7⟫ > 0` follows from `Wexpr ≥ 0`,
  `⟪N7, d⟫ ≥ 0` and strict Cauchy-Schwarz for `u, d`.
* `TailFacetTieW63Open''''`, `W63Open'''_of`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace
open Finset

namespace Minimality.TailFacetTieZ

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.M4 Minimality.T24.A7 Minimality.T24.A10
  Minimality.T24.A8 Minimality.T24.Q24 Minimality.T24 Minimality.T24.A15 Minimality.T24.A20
  Minimality.TailFacetTieWeak

variable {x : Fin 7 → ℝ³}

/-- `l7 = ⟪N7, x2 - x0⟫ • (x4 - x0) - ⟪N7, x4 - x0⟫ • (x2 - x0)`; `⟪N7, l7⟫ = 0`. -/
noncomputable def l7 (F : S0xFac 9 s0x_S24 x) : ℝ³ :=
  ⟪F.N 7, x 2 - x 0⟫ • (x 4 - x 0) - ⟪F.N 7, x 4 - x 0⟫ • (x 2 - x 0)

theorem inner_l7 (F : S0xFac 9 s0x_S24 x) (y : ℝ³) :
    ⟪y, l7 F⟫ = ⟪F.N 7, x 2 - x 0⟫ * ⟪y, x 4 - x 0⟫ - ⟪F.N 7, x 4 - x 0⟫ * ⟪y, x 2 - x 0⟫ := by
  unfold l7; rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]

/-- Facet values along `l7`. -/
theorem fac_l7 (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    ⟪F.N k, l7 F⟫ = (F.f 7 (x 2) - F.f 7 (x 0)) * (F.f k (x 4) - F.f k (x 0))
      - (F.f 7 (x 4) - F.f 7 (x 0)) * (F.f k (x 2) - F.f k (x 0)) := by
  rw [inner_l7]; simp only [S0xFac.inner_sub]

/-- `⟪N8, l7⟫ > 0` when `⟪N7, x4 - x0⟫ ≥ 0`. -/
theorem n8_l7 (F : S0xFac 9 s0x_S24 x) (h7 : 0 ≤ ⟪F.N 7, x 4 - x 0⟫) : 0 < ⟪F.N 8, l7 F⟫ := by
  rw [fac_l7, F.zero 7 2 (by decide), F.zero 8 4 (by decide)]
  rw [F.inner_sub] at h7
  have a := F.neg 7 0 (by decide); have b := F.neg 7 4 (by decide)
  have c := F.neg 8 0 (by decide); have e := F.neg 8 2 (by decide)
  nlinarith [mul_pos (neg_pos.2 b) (neg_pos.2 c), mul_nonneg h7 (neg_nonneg.2 e.le)]

theorem n0_l7 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 0, l7 F⟫ < 0 := by
  rw [fac_l7, F.zero 7 2 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)]
  have a := F.neg 7 0 (by decide); have b := F.neg 0 4 (by decide)
  nlinarith [mul_pos (neg_pos.2 a) (neg_pos.2 b)]

theorem n7_l7 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 7, l7 F⟫ = 0 := by
  rw [inner_l7]; ring

theorem n7_u (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 7, x 2 - x 0⟫ := by
  rw [F.inner_sub, F.zero 7 2 (by decide)]; linarith [F.neg 7 0 (by decide)]

/-- On `c3 = 1` and `z0 = z2` (at `w = x3 - x6`): `z6 < z0` (`|w|² = (p + q)(z0 - z1)`, `z6 ≤ z1`). -/
theorem z6_lt_z0 (F : S0xFac 9 s0x_S24 x) (hc3 : oblX6 x 3 = 1)
    (h16 : ⟪x 6, x 3 - x 6⟫ ≤ ⟪x 1, x 3 - x 6⟫) (h02 : ⟪x 0, x 3 - x 6⟫ = ⟪x 2, x 3 - x 6⟫) :
    ⟪x 6, x 3 - x 6⟫ < ⟪x 0, x 3 - x 6⟫ := by
  have T := type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hb3 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hw : x 3 - x 6 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) := by
    have e3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) +
        oblX6 x 3 • (x 6 - x 1) := by rw [T.rep 3]; abel
    have : x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) := by abel
    rw [this, e3, hc3, one_smul]; abel
  have hWW : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr fun h => absurd (T.inj h) (by decide))
  have key : ⟪oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1), x 3 - x 6⟫ =
      oblX0 x 3 * (⟪x 0, x 3 - x 6⟫ - ⟪x 1, x 3 - x 6⟫) +
        oblX2 x 3 * (⟪x 2, x 3 - x 6⟫ - ⟪x 1, x 3 - x 6⟫) := by
    simp only [inner_add_left, real_inner_smul_left, inner_sub_left]
  rw [← hw, ← h02] at key
  by_contra hn
  push Not at hn
  have h1 : ⟪x 0, x 3 - x 6⟫ - ⟪x 1, x 3 - x 6⟫ ≤ 0 := by linarith
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ha3.le h1, mul_nonpos_of_nonneg_of_nonpos hb3.le h1]

/-- **L688a `w_view_Z`.**  `r = 1`, `z6 ≤ z1`, `z0 = z2` at `w = x3 - x6`, `⟪N7, x4 - x0⟫ ≥ 0` and
`Wexpr = ⟪x2 - x0, l7⟫ < 0`: the lex view `(w, l7, x2 - x0)` is a cell with rim 0-2-6-4. -/
theorem w_view_Z (F : S0xFac 9 s0x_S24 x) (h0 : ⟪F.N 0, x 3 - x 6⟫ = 0)
    (h16 : ⟪x 6, x 3 - x 6⟫ ≤ ⟪x 1, x 3 - x 6⟫) (h02 : ⟪x 0, x 3 - x 6⟫ = ⟪x 2, x 3 - x 6⟫)
    (h7 : 0 ≤ ⟪F.N 7, x 4 - x 0⟫) (hW : ⟪x 2 - x 0, l7 F⟫ < 0) : Gen.LexAny F := by
  have hc3 := Minimality.TailTies.obl_eq_one_of_N0 F h0
  have hfac := w63_facings_c3eq1 F hc3
  have z6 := z6_lt_z0 F hc3 h16 h02
  have f0 := n0_l7 F
  have f7 := n7_l7 F
  have f8 := n8_l7 F h7
  have f7u := n7_u F
  have hW' : ⟪x 2, l7 F⟫ < ⟪x 0, l7 F⟫ := by rw [inner_sub_left] at hW; linarith
  have hA : Minimality.GenQuad.LexClause (x 2) (x 4) (x 0) (x 6) (x 3 - x 6) (l7 F) (x 2 - x 0) :=
    Or.inr (Or.inl (Or.inl (by simp only; linarith)))
  have hB : Minimality.GenQuad.LexClause (x 0) (x 6) (x 2) (x 4) (x 3 - x 6) (l7 F) (x 2 - x 0) :=
    Or.inl (Or.inr ⟨by simp only; linarith, Or.inl (by simp only; linarith)⟩)
  exact closeW_k4 F cw_0264_inj cycw_0264 (x 3 - x 6) (l7 F) (x 2 - x 0)
    (fun k hk => by
      fin_cases k <;> simp at hk
      · exact Or.inl hfac.2.2.1
      · exact Or.inl hfac.2.2.2.1
      · exact Or.inl hfac.2.2.2.2.2.2.1
      · exact Or.inr ⟨hfac.2.2.2.2.2.2.2.1, Or.inr ⟨f7, f7u⟩⟩
      · exact Or.inr ⟨hfac.2.2.2.2.2.2.2.2, Or.inl f8⟩)
    (fun k hk => by
      fin_cases k <;> simp at hk
      · exact Or.inr ⟨neg_eq_zero.mpr hfac.1, Or.inl (neg_pos.mpr f0)⟩
      · exact Or.inl (neg_pos.mpr hfac.2.1)
      · exact Or.inl (neg_pos.mpr hfac.2.2.2.2.1)
      · exact Or.inl (neg_pos.mpr hfac.2.2.2.2.2.1))
    hA hB

/-! ### L688b: the L7 view `(-l7, x2 - x0, x3 - x6)`, rim 0-6-3-5 -/

def cL0635 : ZMod 4 → Fin 7 := ![0, 6, 3, 5]

theorem cL0635_inj : Function.Injective cL0635 := by decide

theorem cycL0635 : S0xCycUD s0x_S24 cL0635 {1, 2, 6, 7} {3, 4, 8} := by decide

/-- `c (p + q) (x6 - x0) = (p + q) d + K u - (a + b + c - 1) w` on `c3 = 1` (oblique coordinates). -/
theorem decomp6 (F : S0xFac 9 s0x_S24 x) (hc3 : oblX6 x 3 = 1) :
    (oblX6 x 4 * (oblX0 x 3 + oblX2 x 3)) • (x 6 - x 0) =
      (oblX0 x 3 + oblX2 x 3) • (x 4 - x 0) +
      (oblX2 x 3 * (oblX0 x 4 + oblX6 x 4 - 1) - oblX2 x 4 * oblX0 x 3) • (x 2 - x 0) -
      (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) • (x 3 - x 6) := by
  have T := type24OfFac F
  have e3 := T.rep 3
  have e4 := T.rep 4
  rw [hc3] at e3
  rw [e3, e4]
  module

/-- `x6 - x0 ≡ α u + β d` modulo `w`, with `α, β > 0` (stratum Z, `z6 < z0`). -/
theorem decomp6_pos (F : S0xFac 9 s0x_S24 x) (hc3 : oblX6 x 3 = 1)
    (h02 : ⟪x 0, x 3 - x 6⟫ = ⟪x 2, x 3 - x 6⟫) (h04 : ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫)
    (z6 : ⟪x 6, x 3 - x 6⟫ < ⟪x 0, x 3 - x 6⟫) :
    ∃ κ α β γ : ℝ, 0 < κ ∧ 0 < α ∧ 0 < β ∧
      κ • (x 6 - x 0) = β • (x 4 - x 0) + α • (x 2 - x 0) - γ • (x 3 - x 6) := by
  have T := type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hb3 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have E := decomp6 F hc3
  set κ := oblX6 x 4 * (oblX0 x 3 + oblX2 x 3) with hκ
  set β := oblX0 x 3 + oblX2 x 3 with hβ
  set α := oblX2 x 3 * (oblX0 x 4 + oblX6 x 4 - 1) - oblX2 x 4 * oblX0 x 3 with hα
  set γ := oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1 with hγ
  have hκp : 0 < κ := mul_pos hc4 (by linarith)
  refine ⟨κ, α, β, γ, hκp, ?_, by linarith, E⟩
  have hWW : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr fun h => absurd (T.inj h) (by decide))
  -- pair with w: κ (z6 - z0) = -γ |w|²
  have Ew := congrArg (fun v => ⟪v, x 3 - x 6⟫) E
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at Ew
  rw [← h04, ← h02] at Ew
  have hWW' : 0 < ⟪x 3, x 3 - x 6⟫ - ⟪x 6, x 3 - x 6⟫ := by rw [← inner_sub_left]; exact hWW
  have key : κ * (⟪x 6, x 3 - x 6⟫ - ⟪x 0, x 3 - x 6⟫) =
      -γ * (⟪x 3, x 3 - x 6⟫ - ⟪x 6, x 3 - x 6⟫) := by linear_combination Ew
  have hg : 0 < γ := by
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg (neg_nonneg.2 hn) hWW'.le, mul_pos hκp (sub_pos.2 z6)]
  -- pair with N4: 0 = α f4(x2) - γ f4(x3)
  have E4 := congrArg (fun v => ⟪F.N 4, v⟫) E
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right] at E4
  simp only [← inner_sub_right, S0xFac.inner_sub] at E4
  rw [F.zero 4 6 (by decide), F.zero 4 0 (by decide), F.zero 4 4 (by decide)] at E4
  have a2 := F.neg 4 2 (by decide); have a3 := F.neg 4 3 (by decide)
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg (neg_nonneg.2 hn) (neg_nonneg.2 a2.le), mul_pos hg (neg_pos.2 a3)]

/-- `⟪d, l7⟫ > 0` from `Wexpr ≥ 0`, `⟪N7, d⟫ ≥ 0` and strict Cauchy-Schwarz (`⟪N0, u⟫ = 0 ≠ ⟪N0, d⟫`). -/
theorem d_l7_pos (F : S0xFac 9 s0x_S24 x) (h7 : 0 ≤ ⟪F.N 7, x 4 - x 0⟫)
    (hW : 0 ≤ ⟪x 2 - x 0, l7 F⟫) : 0 < ⟪x 4 - x 0, l7 F⟫ := by
  have T := type24OfFac F
  have nu := n7_u F
  rw [inner_l7] at hW ⊢
  set u := x 2 - x 0 with hu
  set d := x 4 - x 0 with hd
  have hD2 : 0 < ⟪u, u⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr fun h => absurd (T.inj h) (by decide))
  have hE4 : 0 < ⟪d, d⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr fun h => absurd (T.inj h) (by decide))
  have hdu : ⟪d, u⟫ = ⟪u, d⟫ := real_inner_comm _ _
  -- strict Cauchy-Schwarz
  have hN0u : ⟪F.N 0, u⟫ = 0 := by
    rw [hu, F.inner_sub, F.zero 0 2 (by decide), F.zero 0 0 (by decide)]; ring
  have hN0d : ⟪F.N 0, d⟫ < 0 := by
    rw [hd, F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 4 (by decide)]
  have hy : ⟪u, u⟫ • d - ⟪u, d⟫ • u ≠ 0 := by
    intro h0
    have := congrArg (fun v => ⟪F.N 0, v⟫) h0
    simp only [inner_sub_right, real_inner_smul_right, hN0u, inner_zero_right] at this
    nlinarith [mul_pos hD2 (neg_pos.2 hN0d)]
  have hyy := real_inner_self_pos.mpr hy
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hdu] at hyy
  have hCS : 0 < ⟪u, u⟫ * ⟪d, d⟫ - ⟪u, d⟫ ^ 2 :=
    pos_of_mul_pos_right (a := ⟪u, u⟫) (by nlinarith [hyy]) hD2.le
  rw [hdu]
  rcases le_or_gt ⟪u, d⟫ 0 with hD4 | hD4
  · nlinarith [mul_pos nu hE4, mul_nonneg h7 (neg_nonneg.2 hD4)]
  · have key : ⟪u, u⟫ * (⟪F.N 7, u⟫ * ⟪d, d⟫ - ⟪F.N 7, d⟫ * ⟪u, d⟫) =
        ⟪F.N 7, u⟫ * (⟪u, u⟫ * ⟪d, d⟫ - ⟪u, d⟫ ^ 2) +
          ⟪u, d⟫ * (⟪F.N 7, u⟫ * ⟪u, d⟫ - ⟪F.N 7, d⟫ * ⟪u, u⟫) := by ring
    have : 0 < ⟪u, u⟫ * (⟪F.N 7, u⟫ * ⟪d, d⟫ - ⟪F.N 7, d⟫ * ⟪u, d⟫) := by
      rw [key]; nlinarith [mul_pos nu hCS, mul_nonneg hD4.le hW]
    exact pos_of_mul_pos_right this hD2.le

/-- **L688b `l7_view_Z`.**  Stratum Z (`r = 1`, `z0 = z2 = z4` at `w = x3 - x6`, `z6 ≤ z1`),
`⟪N7, x4 - x0⟫ ≥ 0`, `Wexpr ≥ 0`, `⟪N1, l7⟫ < 0`, `1 ≤ t`: the lex view `(-l7, x2 - x0, w)` is a cell
with rim 0-6-3-5. -/
theorem l7_view_Z_gen (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hdep : 1 ≤ t ∨ (1 - t) * ⟪x 6 - x 0, l7 F⟫ < s * ⟪x 4 - x 0, l7 F⟫)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h0 : ⟪F.N 0, x 3 - x 6⟫ = 0)
    (h16 : ⟪x 6, x 3 - x 6⟫ ≤ ⟪x 1, x 3 - x 6⟫) (h02 : ⟪x 0, x 3 - x 6⟫ = ⟪x 2, x 3 - x 6⟫)
    (h04 : ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫)
    (h7 : 0 ≤ ⟪F.N 7, x 4 - x 0⟫) (hW : 0 ≤ ⟪x 2 - x 0, l7 F⟫) (hN1 : ⟪F.N 1, l7 F⟫ < 0) :
    Gen.LexAny F := by
  rw [inner_sub_left, inner_sub_left] at hdep
  have hc3 := Minimality.TailTies.obl_eq_one_of_N0 F h0
  have z6 := z6_lt_z0 F hc3 h16 h02
  have hDl := d_l7_pos F h7 hW
  obtain ⟨κ, α, β, γ, hκ, hα, hβ, E⟩ := decomp6_pos F hc3 h02 h04 z6
  -- level-0 depths along l7 (point depths `⟪x i, l7⟫`)
  have hwl : ⟪x 3, l7 F⟫ = ⟪x 6, l7 F⟫ := by
    have a : ⟪x 3 - x 6, x 4 - x 0⟫ = 0 := by
      rw [real_inner_comm, inner_sub_left, ← h04]; ring
    have b : ⟪x 3 - x 6, x 2 - x 0⟫ = 0 := by
      rw [real_inner_comm, inner_sub_left, ← h02]; ring
    have c : ⟪x 3 - x 6, l7 F⟫ = 0 := by rw [inner_l7, a, b]; ring
    rw [inner_sub_left] at c; linarith
  rw [inner_sub_left] at hDl hW
  have El := congrArg (fun v => ⟪v, l7 F⟫) E
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at El
  rw [hwl, sub_self, mul_zero, sub_zero] at El
  have hZ6 : 0 < ⟪x 6, l7 F⟫ - ⟪x 0, l7 F⟫ := by
    have : 0 < κ * (⟪x 6, l7 F⟫ - ⟪x 0, l7 F⟫) := by
      rw [El]; nlinarith [mul_pos hβ hDl, mul_nonneg hα.le hW]
    exact pos_of_mul_pos_right this hκ.le
  have Eq := congrArg (fun v => ⟪v, l7 F⟫) hq
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at Eq
  have h35 : 0 < ⟪x 3, l7 F⟫ - ⟪x 5, l7 F⟫ := by
    have key : t * (⟪x 3, l7 F⟫ - ⟪x 5, l7 F⟫) =
        (t - 1) * (⟪x 6, l7 F⟫ - ⟪x 0, l7 F⟫) + s * (⟪x 4, l7 F⟫ - ⟪x 0, l7 F⟫) := by
      linear_combination Eq + (t - 1) * hwl
    have hpos : 0 < t * (⟪x 3, l7 F⟫ - ⟪x 5, l7 F⟫) := by
      rw [key]
      rcases hdep with ht1 | hd
      · nlinarith [mul_nonneg (sub_nonneg.2 ht1) hZ6.le, mul_pos hs hDl]
      · linarith
    exact pos_of_mul_pos_right hpos ht.le
  -- facet values along hq
  have hk : ∀ k : Fin 9, F.f k (x 3) - F.f k (x 0) =
      s * (F.f k (x 4) - F.f k (x 0)) + t * (F.f k (x 5) - F.f k (x 0)) := by
    intro k
    have := congrArg (fun v => ⟪F.N k, v⟫) hq
    simp only [inner_add_right, real_inner_smul_right, S0xFac.inner_sub] at this
    exact this
  have n7d : 0 ≤ F.f 7 (x 4) - F.f 7 (x 0) := by rw [← F.inner_sub]; exact h7
  have f7 := n7_l7 F
  have f7u := n7_u F
  have f8 := n8_l7 F h7
  have f2 : ⟪F.N 2, l7 F⟫ < 0 := by
    rw [fac_l7, F.zero 7 2 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)]
    nlinarith [mul_pos (neg_pos.2 (F.neg 7 0 (by decide))) (neg_pos.2 (F.neg 2 4 (by decide)))]
  have f6 : ⟪F.N 6, l7 F⟫ < 0 := by
    have h6 := hk 6
    have h7' := hk 7
    rw [F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at h6
    rw [F.zero 7 3 (by decide)] at h7'
    rw [fac_l7, F.zero 7 2 (by decide), F.zero 6 2 (by decide)]
    have key : s * ((0 - F.f 7 (x 0)) * (F.f 6 (x 4) - F.f 6 (x 0)) -
        (F.f 7 (x 4) - F.f 7 (x 0)) * (0 - F.f 6 (x 0))) =
        -(t * (F.f 7 (x 5) * F.f 6 (x 0))) := by
      linear_combination (F.f 7 (x 0)) * h6 - F.f 6 (x 0) * h7'
    have hp : 0 < t * (F.f 7 (x 5) * F.f 6 (x 0)) :=
      mul_pos ht (mul_pos_of_neg_of_neg (F.neg 7 5 (by decide)) (F.neg 6 0 (by decide)))
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg hs.le hn]
  have f34 : ∀ k : Fin 9, k = 3 ∨ k = 4 →
      LexPos3 (-⟪F.N k, -l7 F⟫) (-⟪F.N k, x 2 - x 0⟫) (-⟪F.N k, x 3 - x 6⟫) := by
    intro k hk'
    have z0 : F.f k (x 0) = 0 := by rcases hk' with rfl | rfl <;> exact F.zero _ 0 (by decide)
    have z4 : F.f k (x 4) = 0 := by rcases hk' with rfl | rfl <;> exact F.zero _ 4 (by decide)
    have n2 : F.f k (x 2) < 0 := by rcases hk' with rfl | rfl <;> exact F.neg _ 2 (by decide)
    rw [inner_neg_right, neg_neg, fac_l7, F.inner_sub, z0, z4, F.zero 7 2 (by decide)]
    rcases n7d.lt_or_eq with h | h
    · left; nlinarith [mul_pos h (neg_pos.2 n2)]
    · right; refine ⟨by rw [← h]; ring, Or.inl (by linarith)⟩
  have hA : Minimality.GenQuad.LexClause (x 6) (x 5) (x 0) (x 3) (-l7 F) (x 2 - x 0) (x 3 - x 6) := by
    refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    show 0 < ⟪x 5, -l7 F⟫ - ⟪x 3, -l7 F⟫
    rw [inner_neg_right, inner_neg_right]; linarith
  have hB : Minimality.GenQuad.LexClause (x 0) (x 3) (x 6) (x 5) (-l7 F) (x 2 - x 0) (x 3 - x 6) := by
    refine Or.inl (Or.inl ?_)
    show 0 < ⟪x 0, -l7 F⟫ - ⟪x 6, -l7 F⟫
    rw [inner_neg_right, inner_neg_right]; linarith
  have g1 : 0 < ⟪F.N 1, -l7 F⟫ := by rw [inner_neg_right]; linarith
  have g2 : 0 < ⟪F.N 2, -l7 F⟫ := by rw [inner_neg_right]; linarith
  have g6 : 0 < ⟪F.N 6, -l7 F⟫ := by rw [inner_neg_right]; linarith
  have g7 : ⟪F.N 7, -l7 F⟫ = 0 := by rw [inner_neg_right, f7, neg_zero]
  have g8 : 0 < -⟪F.N 8, -l7 F⟫ := by rw [inner_neg_right, neg_neg]; exact f8
  exact closeW_k4 F cL0635_inj cycL0635 (-l7 F) (x 2 - x 0) (x 3 - x 6)
    (fun k hk => by
      fin_cases k <;> simp at hk
      · exact Or.inl g1
      · exact Or.inl g2
      · exact Or.inl g6
      · exact Or.inr ⟨g7, Or.inl f7u⟩)
    (fun k hk => by
      fin_cases k <;> simp at hk
      · exact f34 3 (Or.inl rfl)
      · exact f34 4 (Or.inr rfl)
      · exact Or.inl g8)
    hA hB

/-- **L688b `l7_view_Z`** (`1 ≤ t` form of `l7_view_Z_gen`). -/
theorem l7_view_Z (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht1 : 1 ≤ t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h0 : ⟪F.N 0, x 3 - x 6⟫ = 0)
    (h16 : ⟪x 6, x 3 - x 6⟫ ≤ ⟪x 1, x 3 - x 6⟫) (h02 : ⟪x 0, x 3 - x 6⟫ = ⟪x 2, x 3 - x 6⟫)
    (h04 : ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫)
    (h7 : 0 ≤ ⟪F.N 7, x 4 - x 0⟫) (hW : 0 ≤ ⟪x 2 - x 0, l7 F⟫) (hN1 : ⟪F.N 1, l7 F⟫ < 0) :
    Gen.LexAny F :=
  l7_view_Z_gen F hs (by linarith) (Or.inl ht1) hq h0 h16 h02 h04 h7 hW hN1

/-! ### The reduced Prop -/

/-- `TailFacetTieW63Open'''` with its `z0 = z2` disjunct cut to what `w_view_Z` / `l7_view_Z` leave:
`Wexpr ≥ 0` and (`⟪N1, v7⟫ ≤ 0`, or `t < 1` with `z5 ≤ z3` along `v7 = -l7`, i.e.
`s ⟪d, l7⟫ ≤ (1 - t) ⟪x6 - x0, l7⟫`). -/
def TailFacetTieW63Open'''' : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    Minimality.T24.Corner.CoreRestDomain x F s t → Minimality.TailSplit.Tail x →
    ⟪F.N 0, x 3 - x 6⟫ = 0 →
    ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫ → ⟪x 1, x 3 - x 6⟫ ≤ ⟪x 0, x 3 - x 6⟫ →
    ⟪x 0, x 3 - x 6⟫ ≤ ⟪x 2, x 3 - x 6⟫ →
    (¬ ∃ d1 : ℝ³, ⟪F.N 0, d1⟫ < 0 ∧ 0 < ⟪F.N 8, d1⟫ ∧ ⟪x 4 - x 0, d1⟫ < 0 ∧
        (0 < ⟪F.N 7, d1⟫ ∨ ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫)) →
    ((⟪x 0, x 3 - x 6⟫ = ⟪x 2, x 3 - x 6⟫ ∧ 0 ≤ ⟪x 2 - x 0, l7 F⟫ ∧
        (0 ≤ ⟪F.N 1, l7 F⟫ ∨
          (t < 1 ∧ s * ⟪x 4 - x 0, l7 F⟫ ≤ (1 - t) * ⟪x 6 - x 0, l7 F⟫))) ∨ F.f 0 (x 6) ≤ F.f 0 (x 4) ∨
      (∃ be : ℝ, 0 ≤ be ∧ x 4 - x 0 = be • F.N 8 ∧
        (F.f 0 (x 6) ≤ F.f 0 (x 4) ∨ ⟪x 0, x 3 - x 6⟫ = ⟪x 2, x 3 - x 6⟫)) ∨
      ⟪F.N 7, x 4 - x 0⟫ = 0 ∨
      ⟪F.N 5, x 4 - x 0⟫ = 0 ∨ ⟪F.N 6, x 4 - x 0⟫ = 0 ∨
      (0 < ⟪F.N 6, x 4 - x 0⟫ ∧ F.f 8 (x 5) < F.f 8 (x 2))) →
      IsRupert (univ.image x)

theorem W63Open'''_of (h : TailFacetTieW63Open'''') :
    Minimality.TailFacetTieW63A.TailFacetTieW63Open''' := by
  intro x F s t hdom hT h0 h04 h10 h02 hns hX
  have hnl : ¬ Gen.LexAny F := hdom.2.1.1.2.2.2.1
  have hno : ¬ Minimality.T24.Z0.FacetCellF F := hdom.2.1.1.2.1
  have hc3 := Minimality.TailTies.obl_eq_one_of_N0 F h0
  have h16 := h16_of_ob1 F hdom.1 hc3
  have hdom0 := hdom
  obtain ⟨_, _, _, _, hs, ht, hq, _⟩ := hdom
  have h7 := Minimality.TailFacetTieE04.n7_nonneg F hs ht hq hno h0
  refine h x F s t hdom0 hT h0 h04 h10 h02 hns ?_
  rcases hX with hz | hX'
  · left
    have hW : 0 ≤ ⟪x 2 - x 0, l7 F⟫ := by
      by_contra hn; push Not at hn; exact hnl (w_view_Z F h0 h16 hz h7 hn)
    refine ⟨hz, hW, ?_⟩
    by_contra hn
    push Not at hn
    obtain ⟨hn1, hn2⟩ := hn
    refine hnl (l7_view_Z_gen F hs ht ?_ hq h0 h16 hz h04 h7 hW hn1)
    by_cases ht1 : 1 ≤ t
    · exact Or.inl ht1
    · exact Or.inr (hn2 (lt_of_not_ge ht1))
  · exact Or.inr hX'

end Minimality.TailFacetTieZ
