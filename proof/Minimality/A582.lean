module

public import Minimality.LCCell
public import Minimality.R16Lex
public import Minimality.HEnd

/-!
# A582: the `LC016` foot-view letter on the R16 tie residue (rims `0-6-3-5` and `0-6-3-2-5`)

Referee of Carbon A582 (w727/a582t).  View `WvC = (u', 0, v')` (`u' = g22 + h02`, `v' = g00 + h02`), facet `016`
edge-on, chord `0-6`, apex `1`.
* `lc016_0635`: `235` down at `WvC` (and `025`, `236` down, `0345`, `346` up) gives the 4-rim `0-6-3-5`; three
  distinct depths close (any 3-cycle is unimodal).
* `lc016_06325`: `235` up gives the 5-rim `0-6-3-2-5`; closes when `z2 < z3`, `z2 < z5`, `z5 < z6` (`h016(5) < 1`).
* Facet signs: `0345` up from `<N3, x6 - x1> ≥ 0`; `346` up from `<N8, x0 - x1> ≥ 0` (on R16: `R16Lex.n8_up`);
  `025` down iff `u' < ω5 v'`, `236` down iff `v' < ω3 u'`; `u', v' > 0` from `OB1`.
Census (w727/a582t, 137 exact slice points: tie, R16, G10DU incl. BoxR1a, hole rows, Cell 1, z5 ≥ max (z2, z3),
σ6 < 0, ¬ Res635): `LC016` (either rim) closes 127; the 10 others have `235` up at `WvC`, `h016(5) ≥ 1`, `e < 1`.
`Ax.m` (`Cell1E2V.e2v_fail'` rows at `x4 - x0`, NOT a module) holds on 135; the 2 others fail `z2 < z5` (both
closed by `LC016`).  No sampled point fails both.  Carbon's `e ≥ 1` is false on 18 of the 137.
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.A582

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Kenobi Minimality.T24.HC
  Minimality.Cell2LC Minimality.LCCell Minimality.H24K.SAT Minimality.FootView126 Minimality.LC126Red

variable {x : Fin 7 → ℝ³}

/-! ### `u', v' > 0` from `OB1` -/

theorem vv_pos (F : S0xFac 9 s0x_S24 x) (h : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0) : 0 < Vv x := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h01 : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have hp := real_inner_self_pos.mpr h01
  have e : x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) := by abel
  rw [Vv, e, inner_sub_right]
  linarith

theorem uu_pos (F : S0xFac 9 s0x_S24 x) (h : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0) : 0 < Uu x := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h61 : x 6 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have hp := real_inner_self_pos.mpr h61
  have e : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
  rw [Uu, e, inner_sub_right, real_inner_comm (x 0 - x 1) (x 6 - x 1)]
  linarith

/-! ### Facet signs at `WvC` -/

/-- `346` up at `WvC` from `<N8, x0 - x1> ≥ 0` (`6 ∈ 346`, `1 ∉ 346`). -/
theorem n8_WvC (F : S0xFac 9 s0x_S24 x) (hu : 0 < Uu x) (hv : 0 < Vv x)
    (h : 0 ≤ ⟪F.N 8, x 0 - x 1⟫) : 0 < ⟪F.N 8, WvC x⟫ := by
  have e := F.inner_sub 8 0 1
  have hneg := F.neg 8 1 (by decide)
  have h' : 0 ≤ F.f 8 (x 0) - F.f 8 (x 1) := by rw [← e]; exact h
  rw [inner_WvC, F.zero 8 6 (by decide)]
  nlinarith [mul_nonneg hu.le h', mul_pos hv (neg_pos.2 hneg)]

/-- `0345` up at `WvC` from `<N3, x6 - x1> ≥ 0` (`0 ∈ 0345`, `1 ∉ 0345`). -/
theorem n3_WvC (F : S0xFac 9 s0x_S24 x) (hu : 0 < Uu x) (hv : 0 < Vv x)
    (h : 0 ≤ ⟪F.N 3, x 6 - x 1⟫) : 0 < ⟪F.N 3, WvC x⟫ := by
  have e := F.inner_sub 3 6 1
  have hneg := F.neg 3 1 (by decide)
  have h' : 0 ≤ F.f 3 (x 6) - F.f 3 (x 1) := by rw [← e]; exact h
  rw [inner_WvC, F.zero 3 0 (by decide)]
  nlinarith [mul_nonneg hv.le h', mul_pos hu (neg_pos.2 hneg)]

/-- `025` down at `WvC` iff `u' < ω5 v'` (the reverse of `LCCell.lcFacet2_pos`). -/
theorem lcFacet2_neg (F : S0xFac 9 s0x_S24 x) (hL : Uu x < omega5 x * Vv x) :
    ⟪F.N 2, WvC x⟫ < 0 := by
  have T := Minimality.T24.M4.type24OfFac F
  have hc := T.X6_pos (v := 5) (by decide)
  have e5 := T.eq5
  have e := lcFval F 2 5
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e
  have hP := F.neg 2 1 (by decide)
  have key : oblX6 x 5 * (F.f 2 (x 6) - F.f 2 (x 1)) = oblX6 x 5 * (omega5 x * F.f 2 (x 1)) := by
    linear_combination (-1 : ℝ) * e + F.f 2 (x 1) * e5
  have hHP := mul_left_cancel₀ hc.ne' key
  rw [inner_WvC, F.zero 2 0 (by decide), hHP]
  have ee : Uu x * (0 - F.f 2 (x 1)) + Vv x * (omega5 x * F.f 2 (x 1)) =
      (-F.f 2 (x 1)) * (Uu x - omega5 x * Vv x) := by ring
  rw [ee]
  exact mul_neg_of_pos_of_neg (neg_pos.2 hP) (by linarith)

/-! ### Depth comparisons at the foot view -/

theorem depth_lt (hu : 0 < Uu x) (hv : 0 < Vv x) {s t : Fin 7} (h : ⟪x s - x t, WvC x⟫ < 0) :
    ⟪x s, footVec (x 0) (x 6) (x 1)⟫ < ⟪x t, footVec (x 0) (x 6) (x 1)⟫ := by
  have hκ : 0 < (Uu x + Vv x)⁻¹ := inv_pos.2 (by linarith)
  have := depth_smul (Uu x + Vv x)⁻¹ (WvC x) (x s) (x t)
  rw [← footVec_eq_smul x hu hv] at this
  have : (Uu x + Vv x)⁻¹ * ⟪x s - x t, WvC x⟫ < 0 := mul_neg_of_pos_of_neg hκ h
  linarith

theorem depth_ne (hu : 0 < Uu x) (hv : 0 < Vv x) {s t : Fin 7} (h : ⟪x s - x t, WvC x⟫ ≠ 0) :
    ⟪x s, footVec (x 0) (x 6) (x 1)⟫ ≠ ⟪x t, footVec (x 0) (x 6) (x 1)⟫ := by
  have hκ : 0 < (Uu x + Vv x)⁻¹ := inv_pos.2 (by linarith)
  intro hst
  have := depth_smul (Uu x + Vv x)⁻¹ (WvC x) (x s) (x t)
  rw [← footVec_eq_smul x hu hv, hst, sub_self] at this
  rcases mul_eq_zero.1 this.symm with h' | h'
  · exact hκ.ne' h'
  · exact h h'

/-! ### The 4-rim `0 - 6 - 3 - 5` (`235` down) -/

/-- The rim `0 - 6 - 3 - 5`. -/
def r0635 : ZMod 4 → Fin 7 := ![0, 6, 3, 5]

theorem r0635_inj : Function.Injective r0635 := by decide

theorem r0635_path : S0xPathUD s0x_S24 r0635 {3, 8} {2, 6, 7} := by
  unfold S0xPathUD; decide

/-- **`LC016` as the 4-rim `0 - 6 - 3 - 5`.**  Facets `0345`, `346` up, `025`, `235`, `236` down at `WvC`, and
the depths of `x6, x3, x5` distinct. -/
theorem lc016_0635 (F : S0xFac 9 s0x_S24 x) (hu : 0 < Uu x) (hv : 0 < Vv x)
    (h2 : ⟪F.N 2, WvC x⟫ < 0) (h3 : 0 < ⟪F.N 3, WvC x⟫) (h6 : ⟪F.N 6, WvC x⟫ < 0)
    (h7 : ⟪F.N 7, WvC x⟫ < 0) (h8 : 0 < ⟪F.N 8, WvC x⟫)
    (hd63 : ⟪x 3 - x 6, WvC x⟫ ≠ 0) (hd53 : ⟪x 5 - x 3, WvC x⟫ ≠ 0)
    (hd56 : ⟪x 5 - x 6, WvC x⟫ ≠ 0) : LCTriAny F := by
  have hfoot := footVec_eq_smul x hu hv
  have hκ : 0 < (Uu x + Vv x)⁻¹ := inv_pos.2 (by linarith)
  have cell : CellAt F {3, 8} {2, 6, 7} (WvC x) := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact h3
      · exact h8
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact h2
      · exact h6
      · exact h7
  have cell' : CellAt F {3, 8} {2, 6, 7} (footVec (x 0) (x 6) (x 1)) := by
    rw [hfoot]; exact cellAt_smul cell hκ
  have n63 := depth_ne hu hv hd63
  have n53 := depth_ne hu hv hd53
  have n56 := depth_ne hu hv hd56
  have hdist : Function.Injective
      (skipAt (m := 3) (fun i => ⟪x (r0635 i), footVec (x 0) (x 6) (x 1)⟫) 0) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd hij n63 | exact absurd hij.symm n63
      | exact absurd hij n53 | exact absurd hij.symm n53
      | exact absurd hij n56 | exact absurd hij.symm n56
  exact ⟨1, 0, 6, 1, by decide, by decide, by decide,
    lcRows_of_cell_four F (f := 1) (by decide) (by decide) (by decide) r0635 r0635_inj rfl rfl
      (by decide) r0635_path cell' (hfac_of_tri F (by decide)) hdist⟩

/-! ### The 5-rim `0 - 6 - 3 - 2 - 5` (`235` up) -/

/-- The rim `0 - 6 - 3 - 2 - 5`. -/
def r06325 : ZMod 5 → Fin 7 := ![0, 6, 3, 2, 5]

theorem r06325_inj : Function.Injective r06325 := by decide

theorem r06325_path : S0xPathUD s0x_S24 r06325 {3, 6, 8} {2, 7} := by
  unfold S0xPathUD; decide

/-- **`LC016` as the 5-rim `0 - 6 - 3 - 2 - 5`.**  Facets `0345`, `235`, `346` up, `025`, `236` down at `WvC`;
depths `z2 < z3`, `z2 < z5`, `z5 < z6` (`h016(5) < 1`) and `z3 ∉ {z5, z6}`. -/
theorem lc016_06325 (F : S0xFac 9 s0x_S24 x) (hu : 0 < Uu x) (hv : 0 < Vv x)
    (h2 : ⟪F.N 2, WvC x⟫ < 0) (h3 : 0 < ⟪F.N 3, WvC x⟫) (h6 : 0 < ⟪F.N 6, WvC x⟫)
    (h7 : ⟪F.N 7, WvC x⟫ < 0) (h8 : 0 < ⟪F.N 8, WvC x⟫)
    (h23 : ⟪x 2 - x 3, WvC x⟫ < 0) (h25 : ⟪x 2 - x 5, WvC x⟫ < 0) (h56 : ⟪x 5 - x 6, WvC x⟫ < 0)
    (hd63 : ⟪x 3 - x 6, WvC x⟫ ≠ 0) (hd53 : ⟪x 5 - x 3, WvC x⟫ ≠ 0) : LCTriAny F := by
  have hfoot := footVec_eq_smul x hu hv
  have hκ : 0 < (Uu x + Vv x)⁻¹ := inv_pos.2 (by linarith)
  have cell : CellAt F {3, 6, 8} {2, 7} (WvC x) := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact h3
      · exact h6
      · exact h8
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact h2
      · exact h7
  have cell' : CellAt F {3, 6, 8} {2, 7} (footVec (x 0) (x 6) (x 1)) := by
    rw [hfoot]; exact cellAt_smul cell hκ
  have l23 := depth_lt hu hv h23
  have l25 := depth_lt hu hv h25
  have l56 := depth_lt hu hv h56
  have n63 := depth_ne hu hv hd63
  have n53 := depth_ne hu hv hd53
  have n23 := ne_of_lt l23
  have n25 := ne_of_lt l25
  have n56 := ne_of_lt l56
  have n26 := ne_of_lt (lt_trans l25 l56)
  have hinj : Function.Injective
      (skipAt (m := 4) (fun i => ⟪x (r06325 i), footVec (x 0) (x 6) (x 1)⟫) 0) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd hij n63 | exact absurd hij.symm n63
      | exact absurd hij n53 | exact absurd hij.symm n53
      | exact absurd hij n23 | exact absurd hij.symm n23
      | exact absurd hij n25 | exact absurd hij.symm n25
      | exact absurd hij n56 | exact absurd hij.symm n56
      | exact absurd hij n26 | exact absurd hij.symm n26
  have hU : IsCyclicUnimodal
      (skipAt (m := 4) (fun i => ⟪x (r06325 i), footVec (x 0) (x 6) (x 1)⟫) 0) :=
    uni4_B hinj l23 (Or.inl l56)
  exact ⟨1, 0, 6, 1, by decide, by decide, by decide,
    lcRows_of_cell F (f := 1) (by decide) (by decide) (by decide) (N := 4) (by norm_num) r06325
      r06325_inj rfl rfl (by decide) r06325_path cell' (hfac_of_tri F (by decide)) hU⟩

/-! ### Consumer form on the R16 tie slice -/

/-- **`LC016` on the R16 slice.**  `OB1`, `r ≤ 1`, `R16` (only its `346`-down-at-`V126` bit), `0345` with
`<N3, x6 - x1> ≥ 0`, `025` / `236` down (`u' < ω5 v'`, `v' < ω3 u'`), and either `235` down with distinct depths
of `x6, x3, x5`, or `235` up with `z2 < z3`, `z2 < z5 < z6` and `z3 ∉ {z5, z6}` (all at `WvC`).  The two
`235` cases are Carbon A582's; the residual (`235` up, `z5 ≥ z6`) is NOT covered. -/
theorem lc016_r16 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hr : oblX6 x 3 ≤ 1)
    (h8 : ⟪F.N 8, V126 x⟫ < 0) (h3 : 0 ≤ ⟪F.N 3, x 6 - x 1⟫)
    (h2 : Uu x < omega5 x * Vv x) (h7 : Vv x < Uu x * omega3 x)
    (hcase : (⟪F.N 6, WvC x⟫ < 0 ∧ ⟪x 3 - x 6, WvC x⟫ ≠ 0 ∧ ⟪x 5 - x 3, WvC x⟫ ≠ 0 ∧
        ⟪x 5 - x 6, WvC x⟫ ≠ 0) ∨
      (0 < ⟪F.N 6, WvC x⟫ ∧ ⟪x 2 - x 3, WvC x⟫ < 0 ∧ ⟪x 2 - x 5, WvC x⟫ < 0 ∧
        ⟪x 5 - x 6, WvC x⟫ < 0 ∧ ⟪x 3 - x 6, WvC x⟫ ≠ 0 ∧ ⟪x 5 - x 3, WvC x⟫ ≠ 0)) :
    LCTriAny F := by
  have hu := uu_pos F hO.2.1
  have hv := vv_pos F hO.2.1
  obtain ⟨hA, hB, -, -⟩ := v126_pos_of_ob1 F hO
  have n8 := n8_WvC F hu hv (R16Lex.n8_up F hA hB.le hr h8).2.le
  have n3 := n3_WvC F hu hv h3
  have n2 := lcFacet2_neg F h2
  have n7 := lcFacet7_neg F h7
  rcases hcase with ⟨h6, a, b, c⟩ | ⟨h6, a, b, c, d, e⟩
  · exact lc016_0635 F hu hv n2 n3 h6 n7 n8 a b c
  · exact lc016_06325 F hu hv n2 n3 h6 n7 n8 a b c d e

end Minimality.A582
