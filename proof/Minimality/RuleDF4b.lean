module

public import Minimality.RuleDF4
public import Minimality.LetterRuleAB
public import Minimality.L8T3
public import Minimality.ZModLemmas

@[expose] public section

/-!
# RuleDF4b: Carbon A439 PART A (Rule D on facet 4 for every catalogue pattern of f4(4,6,0))

Lean sign throughout (`m = footVec = foot - apex`; Carbon's `m` is `-m`, every Carbon height order flips).
`m0 = footVec (x 4) (x 6) (x 0)`, `m6 = footVec (x 0) (x 4) (x 6)`, `V = footVec (x 0) (x 6) (x 4)` (Carbon `m4 = -V`).
Frame: `x 3 - x 0 = s (x 4 - x 0) + t (x 5 - x 0)`; `0 < t` and `1 < s + t` follow from the facets (`t_pos`, `st_gt_one`).

* `id_z5z3_460` ([ID-Z5-Z3-M4], A421, Lean sign): `t (z5 - z3) = (1 - t)(z3 - z6) - (s + t - 1)|m0|^2` at `m0`.
* `z6_lt_z3_of_460`: `t <= 1`, `z3 < z5` at `m0` give `z6 < z3`.
* `fail046_strict`: f4(0,4,6) with `N0, N2, N6 > 0` and all six heights of `0(=4), 3, 2, 1` distinct fails only
  with `z3 < z0` and `z3 < z2` at `m6`; `z52_of_fail046`: then also `z5 < z2` when `t <= 1`.
* `z52_of_fail460_pp` (case ii, file sign `N5, N6 > 0`, 6-rim 4-6-1-2-5-3) and `z52_of_fail460_mp` (case iii,
  `N5 < 0 < N6`, 5-rim 4-6-2-5-3): failure gives `z5 <= z2` at `m0` when `t <= 1`.
* `rule_d_f4_i'`, `rule_d_f4_ii`, `rule_d_f4_iii`, `rule_d_f4_all`: AltSum on facet 4 against `x2 - x3` resp.
  `x2 - x5` gives `LCRows F 4 4 6 0 ∨ LCRows F 4 0 4 6`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.RuleDF4b

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Z0 Minimality.RimCell
  Minimality.G11bT3Letter Minimality.G11bT3Small Minimality.G12CellLetters Minimality.G13Letter635
  Minimality.LongestEdge Minimality.OffBandT2Signs Minimality.RuleDF4

/-! ### 1. Pure 5-cycle lemma -/

theorem sk5 (z : ZMod 6 → ℝ) :
    skipAt z 0 0 = z 1 ∧ skipAt z 0 1 = z 2 ∧ skipAt z 0 2 = z 3 ∧ skipAt z 0 3 = z 4 ∧
      skipAt z 0 4 = z 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (unfold skipAt; congr 1)

/-- The 5-cycle `z1 .. z5` (skip of a 6-cycle at 0) is unimodal when it is injective, `z3 < z4`,
`z2 < z3 ∨ z2 < z1` and `z5 < z4 → z1 < z5`. -/
theorem uni5_core (z : ZMod 6 → ℝ)
    (d12 : z 1 ≠ z 2) (d13 : z 1 ≠ z 3) (d14 : z 1 ≠ z 4) (d15 : z 1 ≠ z 5) (d23 : z 2 ≠ z 3)
    (d24 : z 2 ≠ z 4) (d25 : z 2 ≠ z 5) (d35 : z 3 ≠ z 5) (d45 : z 4 ≠ z 5)
    (h34 : z 3 < z 4) (cs : z 2 < z 3 ∨ z 2 < z 1) (hid : z 5 < z 4 → z 1 < z 5) :
    IsCyclicUnimodal (skipAt z 0) := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := sk5 z
  obtain ⟨a0, a1, a2, a3, a4⟩ := zmod5_add_one
  obtain ⟨b0, b1, b2, b3, b4⟩ := zmod5_sub_one
  have d34 : z 3 ≠ z 4 := h34.ne
  have hinj : Function.Injective (skipAt z 0) := by
    intro i j h
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      simp only [e0, e1, e2, e3, e4] at h <;>
      first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
  have hid' : (z 5 < z 4 ∧ z 1 < z 5) ∨ z 4 ≤ z 5 := by
    by_cases h : z 5 < z 4
    · exact Or.inl ⟨h, hid h⟩
    · exact Or.inr (not_lt.1 h)
  refine isCyclicUnimodal_of_atMostOne (by norm_num) hinj fun i j hi hj => ?_
  rcases cs with c | c <;> rcases hid' with ⟨g1, g2⟩ | g <;>
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    simp only [a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, e0, e1, e2, e3, e4] at hi hj <;>
    first | rfl | (exfalso; linarith [hi.1, hi.2, hj.1, hj.2])

/-- Instance of `uni5_core` (the monotone 5-cycle `1, 2, 3, 4, 5`). -/
example : IsCyclicUnimodal (skipAt (![0, 1, 2, 3, 4, 5] : ZMod 6 → ℝ) 0) :=
  uni5_core _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (fun h => by norm_num at h)

/-! ### 2. Frame facts -/

variable {x : Fin 7 → ℝ³}

theorem t_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : 0 < t := by
  have e := congrArg (fun v => ⟪F.N 4, v⟫) hx
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [F.inner_sub, F.inner_sub, F.inner_sub, F.zero 4 0 (by decide), F.zero 4 4 (by decide)] at e
  have n3 := F.neg 4 3 (by decide)
  have n5 := F.neg 4 5 (by decide)
  nlinarith

theorem st_gt_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : 1 < s + t := by
  have ht := t_pos F hx
  have e := congrArg (fun v => ⟪F.N 8, v⟫) hx
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [F.inner_sub, F.inner_sub, F.inner_sub, F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at e
  have n0 := F.neg 8 0 (by decide)
  have n5 := F.neg 8 5 (by decide)
  have h : (s + t - 1) * F.f 8 (x 0) = t * F.f 8 (x 5) := by linear_combination e
  by_contra hc; push Not at hc
  nlinarith [mul_pos ht (neg_pos.2 n5), mul_nonneg (sub_nonneg.2 hc) (neg_pos.2 n0).le]

/-! ### 3. [ID-Z5-Z3-M4] at `m0` -/

/-- **[ID-Z5-Z3-M4]** (A421), Lean sign: `t (z5 - z3) = (1 - t)(z3 - z6) - (s + t - 1) |m0|^2`.
(Carbon sign `z' = -z`: `t (z5' - z3') = (1 - t)(z3' - z4') + (s + t - 1)|m0|^2`, as stated in A439.) -/
theorem id_z5z3_460 {s t : ℝ} (hx : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h0 : 0 < footLam (x 4) (x 6) (x 0)) :
    t * (⟪x 5, footVec (x 4) (x 6) (x 0)⟫ - ⟪x 3, footVec (x 4) (x 6) (x 0)⟫) =
      (1 - t) * (⟪x 3, footVec (x 4) (x 6) (x 0)⟫ - ⟪x 6, footVec (x 4) (x 6) (x 0)⟫) -
        (s + t - 1) * ⟪footVec (x 4) (x 6) (x 0), footVec (x 4) (x 6) (x 0)⟫ := by
  have e := congrArg (fun v => ⟪v, footVec (x 4) (x 6) (x 0)⟫) hx
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at e
  have h46 := Minimality.Apex0Letters.z4_eq_z6 h0
  have h0' := Minimality.Apex0Letters.z0_eq_460 h0
  linear_combination (-1 : ℝ) * e + (-s) * h46 + (s + t - 1) * h0'

theorem z6_lt_z3_of_460 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht1 : t ≤ 1)
    (h0 : 0 < footLam (x 4) (x 6) (x 0))
    (h : ⟪x 3, footVec (x 4) (x 6) (x 0)⟫ < ⟪x 5, footVec (x 4) (x 6) (x 0)⟫) :
    ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ < ⟪x 3, footVec (x 4) (x 6) (x 0)⟫ := by
  have E := id_z5z3_460 hx h0
  have ht0 := t_pos F hx
  have hst := st_gt_one F hx
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hc),
    mul_nonneg (sub_nonneg.2 hst.le) (real_inner_self_nonneg (x := footVec (x 4) (x 6) (x 0))),
    mul_pos ht0 (sub_pos.2 h)]

/-! ### 4. f4(4,6,0), cases (ii) and (iii): failure gives `z5 <= z2` at `m0` -/

/-- Case (ii) (file sign `N5, N6 > 0`; Carbon `(-,-,-)`, down {5,6,7,8}, 6-rim 4-6-1-2-5-3). -/
theorem z52_of_fail460_pp (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h01 : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0) (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0) {s t : ℝ}
    (hx : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht1 : t ≤ 1)
    (h0 : 0 < footLam (x 4) (x 6) (x 0)) (h1 : footLam (x 4) (x 6) (x 0) < 1)
    (n5 : 0 < ⟪F.N 5, footVec (x 4) (x 6) (x 0)⟫) (n6 : 0 < ⟪F.N 6, footVec (x 4) (x 6) (x 0)⟫)
    (d61 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 1, footVec (x 4) (x 6) (x 0)⟫)
    (d62 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫)
    (d65 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 5, footVec (x 4) (x 6) (x 0)⟫)
    (d63 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (d12 : ⟪x 1, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫)
    (d15 : ⟪x 1, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 5, footVec (x 4) (x 6) (x 0)⟫)
    (d13 : ⟪x 1, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (d23 : ⟪x 2, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (d53 : ⟪x 5, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (hfail : ¬ LCRows F 4 4 6 0) :
    ⟪x 5, footVec (x 4) (x 6) (x 0)⟫ ≤ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫ := by
  by_contra hlt; push Not at hlt
  have cs := cs5rim_46123 F h01 h02 h0.le h1.le n5.le
  have hid := z6_lt_z3_of_460 F hx ht1 h0
  set m := footVec (x 4) (x 6) (x 0) with hm
  apply hfail
  refine Minimality.Apex0Letters.lcRows_f4_460 F hFC h0 h1 (Or.inr (Or.inr (Or.inr ⟨n5, n6, ?_⟩)))
  exact uni5_core _ d61 d62 d65 d63 d12 d15 d13 d23 d53 hlt cs hid

/-- Case (iii) (file sign `N5 < 0 < N6`; Carbon `(+,-,-)`, down {6,7,8}, 5-rim 4-6-2-5-3).  No OB1 needed. -/
theorem z52_of_fail460_mp (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F) {s t : ℝ}
    (hx : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht1 : t ≤ 1)
    (h0 : 0 < footLam (x 4) (x 6) (x 0)) (h1 : footLam (x 4) (x 6) (x 0) < 1)
    (n5 : ⟪F.N 5, footVec (x 4) (x 6) (x 0)⟫ < 0) (n6 : 0 < ⟪F.N 6, footVec (x 4) (x 6) (x 0)⟫)
    (d62 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫)
    (d65 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 5, footVec (x 4) (x 6) (x 0)⟫)
    (d63 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (d23 : ⟪x 2, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (d53 : ⟪x 5, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (hfail : ¬ LCRows F 4 4 6 0) :
    ⟪x 5, footVec (x 4) (x 6) (x 0)⟫ ≤ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫ := by
  by_contra hlt; push Not at hlt
  have hid := z6_lt_z3_of_460 F hx ht1 h0
  set m := footVec (x 4) (x 6) (x 0) with hm
  apply hfail
  refine Minimality.Apex0Letters.lcRows_f4_460 F hFC h0 h1 (Or.inr (Or.inl ⟨n5, n6, ?_⟩))
  refine uni4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show ⟪x 6, m⟫ ≠ ⟪x 2, m⟫; exact d62
  · show ⟪x 6, m⟫ ≠ ⟪x 5, m⟫; exact d65
  · show ⟪x 6, m⟫ ≠ ⟪x 3, m⟫; exact d63
  · show ⟪x 2, m⟫ ≠ ⟪x 5, m⟫; exact hlt.ne
  · show ⟪x 2, m⟫ ≠ ⟪x 3, m⟫; exact d23
  · show ⟪x 5, m⟫ ≠ ⟪x 3, m⟫; exact d53
  · show ⟪x 6, m⟫ < ⟪x 2, m⟫ ∨ ⟪x 6, m⟫ < ⟪x 3, m⟫ ∨ ⟪x 5, m⟫ < ⟪x 2, m⟫ ∨ ⟪x 5, m⟫ < ⟪x 3, m⟫
    by_cases h : ⟪x 3, m⟫ < ⟪x 5, m⟫
    · exact Or.inr (Or.inl (hid h))
    · exact Or.inr (Or.inr (Or.inr (lt_of_le_of_ne (not_lt.1 h) d53)))
  · show ⟪x 2, m⟫ < ⟪x 6, m⟫ ∨ ⟪x 3, m⟫ < ⟪x 6, m⟫ ∨ ⟪x 2, m⟫ < ⟪x 5, m⟫ ∨ ⟪x 3, m⟫ < ⟪x 5, m⟫
    exact Or.inr (Or.inr (Or.inl hlt))

/-! ### 5. f4(0,4,6): failure is strict at `m6` -/

/-- f4(0,4,6) with `N0, N2, N6 > 0` (Carbon down {0,2,3,6}) and the six heights of `0(=4), 3, 2, 1` distinct fails only
with `z3 < z0` and `z3 < z2` at `m6` (Lean sign; Carbon: `z3' > max(z0', z2')`). -/
theorem fail046_strict (F : S0xFac 9 s0x_S24 x)
    (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0) (h12 : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (k0 : 0 < footLam (x 0) (x 4) (x 6)) (k1 : footLam (x 0) (x 4) (x 6) < 1)
    (m0 : 0 < ⟪F.N 0, footVec (x 0) (x 4) (x 6)⟫) (m2 : 0 < ⟪F.N 2, footVec (x 0) (x 4) (x 6)⟫)
    (m6 : 0 < ⟪F.N 6, footVec (x 0) (x 4) (x 6)⟫)
    (e03 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 3, footVec (x 0) (x 4) (x 6)⟫)
    (e02 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 2, footVec (x 0) (x 4) (x 6)⟫)
    (e01 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 6)⟫)
    (e32 : ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 2, footVec (x 0) (x 4) (x 6)⟫)
    (e31 : ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 6)⟫)
    (e21 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 6)⟫)
    (hfail : ¬ LCRows F 4 0 4 6) :
    ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ < ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ∧ ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ < ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ := by
  by_contra hlt
  have cs := cs5rim_046_123 F h02 h12 k0.le k1.le m0.le
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have tie := footVec_tie (C := x 6) (hinj.ne (show (0 : Fin 7) ≠ 4 by decide))
  set m := footVec (x 0) (x 4) (x 6) with hm
  apply hfail
  refine lcRows_f4_046_uni F k0 k1 m0 m2 m6 ?_
  refine uni4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show ⟪x 4, m⟫ ≠ ⟪x 3, m⟫; rw [← tie]; exact e03
  · show ⟪x 4, m⟫ ≠ ⟪x 2, m⟫; rw [← tie]; exact e02
  · show ⟪x 4, m⟫ ≠ ⟪x 1, m⟫; rw [← tie]; exact e01
  · show ⟪x 3, m⟫ ≠ ⟪x 2, m⟫; exact e32
  · show ⟪x 3, m⟫ ≠ ⟪x 1, m⟫; exact e31
  · show ⟪x 2, m⟫ ≠ ⟪x 1, m⟫; exact e21
  · show ⟪x 4, m⟫ < ⟪x 3, m⟫ ∨ ⟪x 4, m⟫ < ⟪x 1, m⟫ ∨ ⟪x 2, m⟫ < ⟪x 3, m⟫ ∨ ⟪x 2, m⟫ < ⟪x 1, m⟫
    rw [← tie]
    by_cases h : ⟪x 3, m⟫ < ⟪x 0, m⟫
    · have h2 : ¬ ⟪x 3, m⟫ < ⟪x 2, m⟫ := fun h2 => hlt ⟨h, h2⟩
      exact Or.inr (Or.inr (Or.inl (lt_of_le_of_ne (not_lt.1 h2) e32.symm)))
    · exact Or.inl (lt_of_le_of_ne (not_lt.1 h) e03)
  · show ⟪x 3, m⟫ < ⟪x 4, m⟫ ∨ ⟪x 1, m⟫ < ⟪x 4, m⟫ ∨ ⟪x 3, m⟫ < ⟪x 2, m⟫ ∨ ⟪x 1, m⟫ < ⟪x 2, m⟫
    rw [← tie]
    rcases cs with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

/-- With `t <= 1`, the quad facet 3 (`z3 - z0 = t (z5 - z0)` at `m6`, since `z4 = z0`) turns `z3 < z0` into
`z5 <= z3`; hence `z5 < z2` at `m6`. -/
theorem z52_of_fail046 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht1 : t ≤ 1)
    (h30 : ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ < ⟪x 0, footVec (x 0) (x 4) (x 6)⟫) (h32 : ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ < ⟪x 2, footVec (x 0) (x 4) (x 6)⟫) :
    ⟪x 5, footVec (x 0) (x 4) (x 6)⟫ < ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ := by
  have ht0 := t_pos F hx
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have tie := footVec_tie (C := x 6) (hinj.ne (show (0 : Fin 7) ≠ 4 by decide))
  have e := congrArg (fun v => ⟪v, footVec (x 0) (x 4) (x 6)⟫) hx
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at e
  rw [← tie, sub_self, mul_zero, zero_add] at e
  have h50 : ⟪x 5, footVec (x 0) (x 4) (x 6)⟫ < ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg ht0.le (sub_nonneg.2 hc)]
  nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 h50.le)]

/-! ### 6. AltSum on facet 4 against `x i - x j` -/

theorem altsum_f4_ij (F : S0xFac 9 s0x_S24 x) (i j : Fin 7)
    (a0 : ⟪x j, footVec (x 4) (x 6) (x 0)⟫ ≤ ⟪x i, footVec (x 4) (x 6) (x 0)⟫)
    (a6 : ⟪x j, footVec (x 0) (x 4) (x 6)⟫ ≤ ⟪x i, footVec (x 0) (x 4) (x 6)⟫)
    (a4 : ⟪x j, footVec (x 0) (x 6) (x 4)⟫ ≤ ⟪x i, footVec (x 0) (x 6) (x 4)⟫) :
    ⟪x j, footVec (x 4) (x 6) (x 0)⟫ = ⟪x i, footVec (x 4) (x 6) (x 0)⟫ ∧
    ⟪x j, footVec (x 0) (x 4) (x 6)⟫ = ⟪x i, footVec (x 0) (x 4) (x 6)⟫ ∧
    ⟪x j, footVec (x 0) (x 6) (x 4)⟫ = ⟪x i, footVec (x 0) (x 6) (x 4)⟫ := by
  have hT := triInd460 F
  have hs := Minimality.AltSum.altitude_sum hT (x i - x j)
  have hinj := Minimality.H24.SAT.inj_of_fac F
  rw [footVec_swap (x 6) (x 0) (x 4) (hinj.ne (by decide))] at hs
  have p1 : 0 < ⟪footVec (x 4) (x 6) (x 0), footVec (x 4) (x 6) (x 0)⟫ :=
    real_inner_self_pos.2 hT.footVec_ne
  have p2 : 0 < ⟪footVec (x 0) (x 6) (x 4), footVec (x 0) (x 6) (x 4)⟫ := by
    have := real_inner_self_pos.2 hT.cyc.footVec_ne
    rwa [footVec_swap (x 6) (x 0) (x 4) (hinj.ne (by decide))] at this
  have p3 : 0 < ⟪footVec (x 0) (x 4) (x 6), footVec (x 0) (x 4) (x 6)⟫ :=
    real_inner_self_pos.2 hT.cyc2.footVec_ne
  simp only [inner_sub_left] at hs
  have q1 := div_nonneg (sub_nonneg.2 a0) p1.le
  have q2 := div_nonneg (sub_nonneg.2 a4) p2.le
  have q3 := div_nonneg (sub_nonneg.2 a6) p3.le
  have r1 : (⟪x i, footVec (x 4) (x 6) (x 0)⟫ - ⟪x j, footVec (x 4) (x 6) (x 0)⟫) / ⟪footVec (x 4) (x 6) (x 0), footVec (x 4) (x 6) (x 0)⟫ = 0 := by linarith
  have r2 : (⟪x i, footVec (x 0) (x 6) (x 4)⟫ - ⟪x j, footVec (x 0) (x 6) (x 4)⟫) / ⟪footVec (x 0) (x 6) (x 4), footVec (x 0) (x 6) (x 4)⟫ = 0 := by linarith
  have r3 : (⟪x i, footVec (x 0) (x 4) (x 6)⟫ - ⟪x j, footVec (x 0) (x 4) (x 6)⟫) / ⟪footVec (x 0) (x 4) (x 6), footVec (x 0) (x 4) (x 6)⟫ = 0 := by linarith
  rw [div_eq_zero_iff] at r1 r2 r3
  refine ⟨?_, ?_, ?_⟩
  · rcases r1 with h | h; linarith; linarith
  · rcases r3 with h | h; linarith; linarith
  · rcases r2 with h | h; linarith; linarith

/-! ### 7. Rule D on facet 4, all three catalogue patterns -/

/-- Case (i) (`rule_d_f4` without `hstr`): the sixth distinctness `e32` at `m6` makes the m6 failure strict. -/
theorem rule_d_f4_i' (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F) (hOB : OB1 x)
    (l0 : 0 < footLam (x 4) (x 6) (x 0)) (l1 : footLam (x 4) (x 6) (x 0) < 1)
    (n5 : 0 < ⟪F.N 5, footVec (x 4) (x 6) (x 0)⟫) (n6 : ⟪F.N 6, footVec (x 4) (x 6) (x 0)⟫ < 0)
    (d61 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 1, footVec (x 4) (x 6) (x 0)⟫)
    (d62 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫)
    (d63 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (d12 : ⟪x 1, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫)
    (d13 : ⟪x 1, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (k0 : 0 < footLam (x 0) (x 4) (x 6)) (k1 : footLam (x 0) (x 4) (x 6) < 1)
    (m0 : 0 < ⟪F.N 0, footVec (x 0) (x 4) (x 6)⟫) (m2 : 0 < ⟪F.N 2, footVec (x 0) (x 4) (x 6)⟫)
    (m6 : 0 < ⟪F.N 6, footVec (x 0) (x 4) (x 6)⟫)
    (e03 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 3, footVec (x 0) (x 4) (x 6)⟫)
    (e02 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 2, footVec (x 0) (x 4) (x 6)⟫)
    (e01 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 6)⟫)
    (e32 : ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 2, footVec (x 0) (x 4) (x 6)⟫)
    (e31 : ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 6)⟫)
    (e21 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 6)⟫)
    (hV3 : ⟪x 3, footVec (x 0) (x 6) (x 4)⟫ ≤ ⟪x 2, footVec (x 0) (x 6) (x 4)⟫) :
    LCRows F 4 4 6 0 ∨ LCRows F 4 0 4 6 := by
  obtain ⟨h01, h02, h12⟩ := hOB
  by_contra hc; push Not at hc
  obtain ⟨f0, f6⟩ := hc
  have a0 := z32_of_fail460 F hFC h01 h02 l0 l1 n5 n6 d61 d62 d63 d12 d13 f0
  have a6 := (fail046_strict F h02 h12 k0 k1 m0 m2 m6 e03 e02 e01 e32 e31 e21 f6).2
  exact absurd (altsum_f4_ij F 2 3 a0 a6.le hV3).2.1 a6.ne

/-- **Case (ii)** (A439): file sign `N5, N6 > 0` at `m0` (6-rim 4-6-1-2-5-3), `t <= 1`. -/
theorem rule_d_f4_ii (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F) (hOB : OB1 x) {s t : ℝ}
    (hx : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht1 : t ≤ 1)
    (l0 : 0 < footLam (x 4) (x 6) (x 0)) (l1 : footLam (x 4) (x 6) (x 0) < 1)
    (n5 : 0 < ⟪F.N 5, footVec (x 4) (x 6) (x 0)⟫) (n6 : 0 < ⟪F.N 6, footVec (x 4) (x 6) (x 0)⟫)
    (d61 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 1, footVec (x 4) (x 6) (x 0)⟫)
    (d62 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫)
    (d65 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 5, footVec (x 4) (x 6) (x 0)⟫)
    (d63 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (d12 : ⟪x 1, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫)
    (d15 : ⟪x 1, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 5, footVec (x 4) (x 6) (x 0)⟫)
    (d13 : ⟪x 1, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (d23 : ⟪x 2, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (d53 : ⟪x 5, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (k0 : 0 < footLam (x 0) (x 4) (x 6)) (k1 : footLam (x 0) (x 4) (x 6) < 1)
    (m0 : 0 < ⟪F.N 0, footVec (x 0) (x 4) (x 6)⟫) (m2 : 0 < ⟪F.N 2, footVec (x 0) (x 4) (x 6)⟫)
    (m6 : 0 < ⟪F.N 6, footVec (x 0) (x 4) (x 6)⟫)
    (e03 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 3, footVec (x 0) (x 4) (x 6)⟫)
    (e02 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 2, footVec (x 0) (x 4) (x 6)⟫)
    (e01 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 6)⟫)
    (e32 : ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 2, footVec (x 0) (x 4) (x 6)⟫)
    (e31 : ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 6)⟫)
    (e21 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 6)⟫)
    (hV5 : ⟪x 5, footVec (x 0) (x 6) (x 4)⟫ ≤ ⟪x 2, footVec (x 0) (x 6) (x 4)⟫) :
    LCRows F 4 4 6 0 ∨ LCRows F 4 0 4 6 := by
  obtain ⟨h01, h02, h12⟩ := hOB
  by_contra hc; push Not at hc
  obtain ⟨f0, f6⟩ := hc
  have a0 := z52_of_fail460_pp F hFC h01 h02 hx ht1 l0 l1 n5 n6 d61 d62 d65 d63 d12 d15 d13 d23 d53 f0
  obtain ⟨b30, b32⟩ := fail046_strict F h02 h12 k0 k1 m0 m2 m6 e03 e02 e01 e32 e31 e21 f6
  have a6 := z52_of_fail046 F hx ht1 b30 b32
  exact absurd (altsum_f4_ij F 2 5 a0 a6.le hV5).2.1 a6.ne

/-- **Case (iii)** (A439): file sign `N5 < 0 < N6` at `m0` (5-rim 4-6-2-5-3), `t <= 1`.  Only `g02, g12` of OB1. -/
theorem rule_d_f4_iii (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0) (h12 : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0) {s t : ℝ}
    (hx : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht1 : t ≤ 1)
    (l0 : 0 < footLam (x 4) (x 6) (x 0)) (l1 : footLam (x 4) (x 6) (x 0) < 1)
    (n5 : ⟪F.N 5, footVec (x 4) (x 6) (x 0)⟫ < 0) (n6 : 0 < ⟪F.N 6, footVec (x 4) (x 6) (x 0)⟫)
    (d62 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫)
    (d65 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 5, footVec (x 4) (x 6) (x 0)⟫)
    (d63 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (d23 : ⟪x 2, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (d53 : ⟪x 5, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (k0 : 0 < footLam (x 0) (x 4) (x 6)) (k1 : footLam (x 0) (x 4) (x 6) < 1)
    (m0 : 0 < ⟪F.N 0, footVec (x 0) (x 4) (x 6)⟫) (m2 : 0 < ⟪F.N 2, footVec (x 0) (x 4) (x 6)⟫)
    (m6 : 0 < ⟪F.N 6, footVec (x 0) (x 4) (x 6)⟫)
    (e03 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 3, footVec (x 0) (x 4) (x 6)⟫)
    (e02 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 2, footVec (x 0) (x 4) (x 6)⟫)
    (e01 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 6)⟫)
    (e32 : ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 2, footVec (x 0) (x 4) (x 6)⟫)
    (e31 : ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 6)⟫)
    (e21 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 6)⟫)
    (hV5 : ⟪x 5, footVec (x 0) (x 6) (x 4)⟫ ≤ ⟪x 2, footVec (x 0) (x 6) (x 4)⟫) :
    LCRows F 4 4 6 0 ∨ LCRows F 4 0 4 6 := by
  by_contra hc; push Not at hc
  obtain ⟨f0, f6⟩ := hc
  have a0 := z52_of_fail460_mp F hFC hx ht1 l0 l1 n5 n6 d62 d65 d63 d23 d53 f0
  obtain ⟨b30, b32⟩ := fail046_strict F h02 h12 k0 k1 m0 m2 m6 e03 e02 e01 e32 e31 e21 f6
  have a6 := z52_of_fail046 F hx ht1 b30 b32
  exact absurd (altsum_f4_ij F 2 5 a0 a6.le hV5).2.1 a6.ne

/-- **Rule D on facet 4, all catalogue patterns** (A439 PART A): strict signs `N5, N6 ≠ 0` at `m0`; the pattern
`N5, N6 < 0` is excluded by `cat_f4_460` (Rule B); the other three are cases (i)-(iii). -/
theorem rule_d_f4_all (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F) (hOB : OB1 x) {s t : ℝ}
    (hx : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht1 : t ≤ 1)
    (l0 : 0 < footLam (x 4) (x 6) (x 0)) (l1 : footLam (x 4) (x 6) (x 0) < 1)
    (n5 : ⟪F.N 5, footVec (x 4) (x 6) (x 0)⟫ ≠ 0) (n6 : ⟪F.N 6, footVec (x 4) (x 6) (x 0)⟫ ≠ 0)
    (d61 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 1, footVec (x 4) (x 6) (x 0)⟫)
    (d62 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫)
    (d65 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 5, footVec (x 4) (x 6) (x 0)⟫)
    (d63 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (d12 : ⟪x 1, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫)
    (d15 : ⟪x 1, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 5, footVec (x 4) (x 6) (x 0)⟫)
    (d13 : ⟪x 1, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (d23 : ⟪x 2, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (d53 : ⟪x 5, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (k0 : 0 < footLam (x 0) (x 4) (x 6)) (k1 : footLam (x 0) (x 4) (x 6) < 1)
    (m0 : 0 < ⟪F.N 0, footVec (x 0) (x 4) (x 6)⟫) (m2 : 0 < ⟪F.N 2, footVec (x 0) (x 4) (x 6)⟫)
    (m6 : 0 < ⟪F.N 6, footVec (x 0) (x 4) (x 6)⟫)
    (e03 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 3, footVec (x 0) (x 4) (x 6)⟫)
    (e02 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 2, footVec (x 0) (x 4) (x 6)⟫)
    (e01 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 6)⟫)
    (e32 : ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 2, footVec (x 0) (x 4) (x 6)⟫)
    (e31 : ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 6)⟫)
    (e21 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 6)⟫)
    (hV3 : ⟪x 3, footVec (x 0) (x 6) (x 4)⟫ ≤ ⟪x 2, footVec (x 0) (x 6) (x 4)⟫) (hV5 : ⟪x 5, footVec (x 0) (x 6) (x 4)⟫ ≤ ⟪x 2, footVec (x 0) (x 6) (x 4)⟫) :
    LCRows F 4 4 6 0 ∨ LCRows F 4 0 4 6 := by
  by_contra hc; push Not at hc
  obtain ⟨f0, f6⟩ := hc
  have hOB' := hOB
  obtain ⟨h01, h02, h12⟩ := hOB'
  have cat := Minimality.LetterRuleAB.cat_f4_460 F hFC l0 l1 d62 d63 d23 f0
  have fin : LCRows F 4 4 6 0 ∨ LCRows F 4 0 4 6 := by
    rcases lt_or_gt_of_ne n5 with p5 | p5
    · have c6 : Minimality.LetterRuleAB.cdot F 6 4 6 0 ≤ 0 :=
        cat.2.resolve_left (not_le.2 (by unfold Minimality.LetterRuleAB.cdot; linarith))
      unfold Minimality.LetterRuleAB.cdot at c6
      exact rule_d_f4_iii F hFC h02 h12 hx ht1 l0 l1 p5 (lt_of_le_of_ne (by linarith) n6.symm)
        d62 d65 d63 d23 d53 k0 k1 m0 m2 m6 e03 e02 e01 e32 e31 e21 hV5
    · rcases lt_or_gt_of_ne n6 with p6 | p6
      · exact rule_d_f4_i' F hFC hOB l0 l1 p5 p6 d61 d62 d63 d12 d13 k0 k1 m0 m2 m6
          e03 e02 e01 e32 e31 e21 hV3
      · exact rule_d_f4_ii F hFC hOB hx ht1 l0 l1 p5 p6 d61 d62 d65 d63 d12 d15 d13 d23 d53
          k0 k1 m0 m2 m6 e03 e02 e01 e32 e31 e21 hV5
  rcases fin with h | h
  · exact f0 h
  · exact f6 h

end Minimality.RuleDF4b
