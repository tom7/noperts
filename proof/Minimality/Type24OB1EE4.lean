module

public import Minimality.Type24OB1EE3
public import Minimality.Type24OffOB1T234N

/-!
# Type 24 on `OB1`: the G-free letters of the P side of an E/E pair (nopert229 notes/OB1-ASSEMBLY.md, OB1EE4)

`OB1EE3PShapeP` (Type24OB1EE3) asks for four G-free letters on a P side (`a₅ < 1 < a₄`): `ω₄ ω₅ > 1`, facets `6`
and `8` positive at `w(l₃)`, and `σ < 1`.  Here:

- `ω₄ ω₅ > 1` holds on `CbarIn` (`ee4_omega45`);
- facets `6`, `8` at `w(l₃)` are the shape letters `a₅ < a₃` and `a₃ < a₄` (`ee4_N6_w3_iff`, `ee4_N8_w3_iff`):
  `w(l₃)` spans the `a = 0` line of the plane `0345`, and `235`, `346` cut that plane along the edges `35`, `34`;
- `σ < 1` and even `a₃ < a₄` are FALSE one-sided [EXACT, nopert229 OB1EE4]: 221 exact P sides with the whole
  one-sided E residue (`CbarIn`, `OB1`, `A236E`, `OB1ERes`, `a₅ < 1 < a₄`) have `σ ∈ (1, 1.5]`, 13 of them `a₃ > a₄`,
  so `OB1EE3PShapeP` is FALSE (all 221 are closed by the `A0.t2_20_50` wall; their M twins are not E residue).

Restatement: `ee4_pShape_of_st` (`0 ≤ σ < 1`, `0 < τ < 1` give `ob1ee3_PShape`) and the PAIR Prop `OB1EE4PShapePair`
(`σ, τ < 1` on the P side of a P/M E/E pair) [OPEN, SAMPLED]; `ob1ee2Close_of_ee4 : OB1EE3Rest → OB1EE4PShapePair →
OB1EE3PMRim → OB1EE2Close`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

/-! ## `ω₄ ω₅ > 1` -/

/-- **`ω₄ ω₅ > 1` on `CbarIn`** (`Δ` is symmetric in the three `ω`). -/
theorem ee4_omega45 (hC : CbarIn x) : 1 < omega4 x * omega5 x := by
  obtain ⟨h3, h4, h5, hΔ⟩ := hC
  refine omega_prod_gt_one h4 h5 h3 ?_
  have := hΔ; unfold Delta24 at this; linarith [this]

/-! ## A determinant lemma: three vectors in a plane -/

/-- **Three vectors killed by one covector `n` (`n₀ ≠ 0`) are dependent**, so the `3 × 3` matrix of the values of
any three covectors `f, g, h` on them has determinant `0`.  Plain real algebra (cofactors of the first column). -/
theorem ee4_det3 {n0 n1 n2 u0 u1 u2 v0 v1 v2 w0 w1 w2 f0 f1 f2 g0 g1 g2 h0 h1 h2 : ℝ} (hn : n0 ≠ 0)
    (hu : n0 * u0 + n1 * u1 + n2 * u2 = 0) (hv : n0 * v0 + n1 * v1 + n2 * v2 = 0)
    (hw : n0 * w0 + n1 * w1 + n2 * w2 = 0) :
    (f0 * u0 + f1 * u1 + f2 * u2) * ((g0 * v0 + g1 * v1 + g2 * v2) * (h0 * w0 + h1 * w1 + h2 * w2) -
        (g0 * w0 + g1 * w1 + g2 * w2) * (h0 * v0 + h1 * v1 + h2 * v2)) -
      (f0 * v0 + f1 * v1 + f2 * v2) * ((g0 * u0 + g1 * u1 + g2 * u2) * (h0 * w0 + h1 * w1 + h2 * w2) -
        (g0 * w0 + g1 * w1 + g2 * w2) * (h0 * u0 + h1 * u1 + h2 * u2)) +
      (f0 * w0 + f1 * w1 + f2 * w2) * ((g0 * u0 + g1 * u1 + g2 * u2) * (h0 * v0 + h1 * v1 + h2 * v2) -
        (g0 * v0 + g1 * v1 + g2 * v2) * (h0 * u0 + h1 * u1 + h2 * u2)) = 0 := by
  have hV : n0 * (u0 * (v1 * w2 - v2 * w1) - v0 * (u1 * w2 - u2 * w1) + w0 * (u1 * v2 - u2 * v1)) = 0 := by
    linear_combination (v1 * w2 - v2 * w1) * hu - (u1 * w2 - u2 * w1) * hv + (u1 * v2 - u2 * v1) * hw
  have hV' : u0 * (v1 * w2 - v2 * w1) - v0 * (u1 * w2 - u2 * w1) + w0 * (u1 * v2 - u2 * v1) = 0 :=
    (mul_eq_zero.mp hV).resolve_left hn
  linear_combination (f0 * (g1 * h2 - g2 * h1) - f1 * (g0 * h2 - g2 * h0) + f2 * (g0 * h1 - g1 * h0)) * hV'

/-- A form on a vertex difference in the oblique frame at `1`. -/
theorem ee4_inner_diff (F : S0xFac 9 s0x_S24 x) (N : ℝ³) (p q : Fin 7) :
    ⟪N, x p - x q⟫ = ⟪N, x 0 - x 1⟫ * (oblX0 x p - oblX0 x q) + ⟪N, x 2 - x 1⟫ * (oblX2 x p - oblX2 x q) +
      ⟪N, x 6 - x 1⟫ * (oblX6 x p - oblX6 x q) := by
  have e : x p - x q = (x p - x 1) - (x q - x 1) := by abel
  rw [e, inner_sub_right, real_inner_comm (x p - x 1) N, real_inner_comm (x q - x 1) N, inner_rep F p,
    inner_rep F q, real_inner_comm N (x 0 - x 1), real_inner_comm N (x 2 - x 1), real_inner_comm N (x 6 - x 1)]
  ring

/-- A form on `w(l₃)` in the same frame (no `x₀ - x₁` part). -/
theorem ee4_inner_w3 (F : S0xFac 9 s0x_S24 x) (N : ℝ³) :
    ⟪N, ob1ee2_w3 F⟫ = ⟪N, x 0 - x 1⟫ * 0 + ⟪N, x 2 - x 1⟫ * (1 - ob1ee2_l3 F) +
      ⟪N, x 6 - x 1⟫ * ob1ee2_l3 F := by
  rw [ob1ee3_w3_inner F N]; ring

/-- **The plane identity at `w(l₃)` for a facet through an edge `3 v` of `0345`.**  For `t` a facet through `x₃`
and `x_v` (`v ∈ {4, 5}`) and `s` a facet through `x₀` and `x_v` but not `x₃`, the vectors `x_v - x₃`, `w(l₃)` and
`x₀ - x₃` lie in the plane of `0345`, and the determinant of the forms `N₅` (facet `126`), `N_s`, `N_t` on them is
`f₅(x₀) ((a_v - a₃) ⟪N_s, w⟫ f_t(x₀) + (a_v - 1) f_s(x₃) ⟪N_t, w⟫) = 0`. -/
theorem ee4_edge_identity (F : S0xFac 9 s0x_S24 x) (hd : ⟪F.N 3, x 2 - x 6⟫ ≠ 0) (v : Fin 7) (s t : Fin 9)
    (h3v : F.f 3 (x v) = 0) (h3t : F.f t (x 3) = 0) (hvt : F.f t (x v) = 0) (h0s : F.f s (x 0) = 0)
    (hvs : F.f s (x v) = 0) :
    (oblX0 x v - oblX0 x 3) * ⟪F.N s, ob1ee2_w3 F⟫ * F.f t (x 0) +
      (oblX0 x v - 1) * F.f s (x 3) * ⟪F.N t, ob1ee2_w3 F⟫ = 0 := by
  have hP3 : ⟪F.N 3, x 0 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 3 0 1, F.zero 3 0 (by decide)]
    linarith [F.neg 3 1 (by decide)]
  -- the three vectors are killed by `N₃`
  have k3u := ee4_inner_diff F (F.N 3) v 3
  rw [F.inner_sub 3 v 3, h3v, F.zero 3 3 (by decide), sub_zero] at k3u
  have k3w := ee4_inner_w3 F (F.N 3)
  rw [ob1ee2_N3_w3 F hd] at k3w
  have k3d := ee4_inner_diff F (F.N 3) 0 3
  rw [F.inner_sub 3 0 3, F.zero 3 0 (by decide), F.zero 3 3 (by decide), sub_zero] at k3d
  have D := ee4_det3 (f0 := ⟪F.N 5, x 0 - x 1⟫) (f1 := ⟪F.N 5, x 2 - x 1⟫) (f2 := ⟪F.N 5, x 6 - x 1⟫)
    (g0 := ⟪F.N s, x 0 - x 1⟫) (g1 := ⟪F.N s, x 2 - x 1⟫) (g2 := ⟪F.N s, x 6 - x 1⟫)
    (h0 := ⟪F.N t, x 0 - x 1⟫) (h1 := ⟪F.N t, x 2 - x 1⟫) (h2 := ⟪F.N t, x 6 - x 1⟫)
    (u0 := oblX0 x v - oblX0 x 3) (u1 := oblX2 x v - oblX2 x 3) (u2 := oblX6 x v - oblX6 x 3)
    (v0 := 0) (v1 := 1 - ob1ee2_l3 F) (v2 := ob1ee2_l3 F)
    (w0 := oblX0 x 0 - oblX0 x 3) (w1 := oblX2 x 0 - oblX2 x 3) (w2 := oblX6 x 0 - oblX6 x 3)
    (n1 := ⟪F.N 3, x 2 - x 1⟫) (n2 := ⟪F.N 3, x 6 - x 1⟫) hP3
    (by linear_combination -k3u) (by linear_combination -k3w) (by linear_combination -k3d)
  rw [← ee4_inner_diff F (F.N 5) v 3, ← ee4_inner_diff F (F.N 5) 0 3, ← ee4_inner_diff F (F.N s) v 3,
    ← ee4_inner_diff F (F.N s) 0 3, ← ee4_inner_diff F (F.N t) v 3, ← ee4_inner_diff F (F.N t) 0 3,
    ← ee4_inner_w3 F (F.N 5), ← ee4_inner_w3 F (F.N s), ← ee4_inner_w3 F (F.N t)] at D
  -- the entries
  have e5w : ⟪F.N 5, ob1ee2_w3 F⟫ = 0 := by
    rw [ob1ee3_w3_inner, F.inner_sub 5 2 1, F.inner_sub 5 6 1, F.zero 5 1 (by decide), F.zero 5 2 (by decide),
      F.zero 5 6 (by decide)]
    ring
  have e5u : ⟪F.N 5, x v - x 3⟫ = (oblX0 x v - oblX0 x 3) * F.f 5 (x 0) := by
    rw [F.inner_sub 5 v 3, OSpec.bs_f5_obl F v, OSpec.bs_f5_obl F 3]; ring
  have e5d : ⟪F.N 5, x 0 - x 3⟫ = (1 - oblX0 x 3) * F.f 5 (x 0) := by
    rw [F.inner_sub 5 0 3, OSpec.bs_f5_obl F 3]; ring
  have esu : ⟪F.N s, x v - x 3⟫ = -F.f s (x 3) := by rw [F.inner_sub s v 3, hvs]; ring
  have esd : ⟪F.N s, x 0 - x 3⟫ = -F.f s (x 3) := by rw [F.inner_sub s 0 3, h0s]; ring
  have etu : ⟪F.N t, x v - x 3⟫ = 0 := by rw [F.inner_sub t v 3, hvt, h3t]; ring
  have etd : ⟪F.N t, x 0 - x 3⟫ = F.f t (x 0) := by rw [F.inner_sub t 0 3, h3t]; ring
  rw [e5w, e5u, e5d, esu, esd, etu, etd] at D
  have h50 : F.f 5 (x 0) ≠ 0 := (F.neg 5 0 (by decide)).ne
  have : F.f 5 (x 0) * ((oblX0 x v - oblX0 x 3) * ⟪F.N s, ob1ee2_w3 F⟫ * F.f t (x 0) +
      (oblX0 x v - 1) * F.f s (x 3) * ⟪F.N t, ob1ee2_w3 F⟫) = 0 := by linear_combination D
  exact (mul_eq_zero.mp this).resolve_left h50

/-! ## Facets `6` and `8` at `w(l₃)` on a P side -/

/-- **Facet `8` (`346`) at `w(l₃)` on a P side is the shape letter `a₃ < a₄`** (`CbarIn`, `a₅ < 1 < a₄`): the edge
identity with `s = 4` (`046`), `t = 8`, `v = 4` reads `(a₄ - a₃) ⟪N₄, w⟫ f₈(x₀) = (a₄ - 1)(-f₄(x₃)) ⟪N₈, w⟫`,
and `⟪N₄, w⟫ < 0` (`ob1ee3_P5fac`), `f₈(x₀) < 0`, `-f₄(x₃) > 0`. -/
theorem ee4_N8_w3_iff (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (ha5 : oblX0 x 5 < 1) (ha4 : 1 < oblX0 x 4) :
    0 < ⟪F.N 8, ob1ee2_w3 F⟫ ↔ oblX0 x 3 < oblX0 x 4 := by
  obtain ⟨-, -, hd, -, h4⟩ := ob1ee3_P5fac F hC.2.1 (ee4_omega45 hC) ha5 ha4
  have E := ee4_edge_identity F hd.ne' 4 4 8 (F.zero 3 4 (by decide)) (F.zero 8 3 (by decide))
    (F.zero 8 4 (by decide)) (F.zero 4 0 (by decide)) (F.zero 4 4 (by decide))
  have h80 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have h43 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  rw [inner_neg_left] at h4
  have hP : 0 < -⟪F.N 4, ob1ee2_w3 F⟫ * -F.f 8 (x 0) := mul_pos h4 (by linarith)
  have hQ : 0 < (oblX0 x 4 - 1) * -F.f 4 (x 3) := mul_pos (by linarith) (by linarith)
  have key : (oblX0 x 4 - oblX0 x 3) * (-⟪F.N 4, ob1ee2_w3 F⟫ * -F.f 8 (x 0)) =
      (oblX0 x 4 - 1) * -F.f 4 (x 3) * ⟪F.N 8, ob1ee2_w3 F⟫ := by linear_combination E
  constructor
  · intro h
    have : 0 < (oblX0 x 4 - oblX0 x 3) * (-⟪F.N 4, ob1ee2_w3 F⟫ * -F.f 8 (x 0)) := by
      rw [key]; exact mul_pos hQ h
    linarith [pos_of_mul_pos_left this hP.le]
  · intro h
    have : 0 < (oblX0 x 4 - 1) * -F.f 4 (x 3) * ⟪F.N 8, ob1ee2_w3 F⟫ := by
      rw [← key]; exact mul_pos (by linarith) hP
    exact pos_of_mul_pos_right this hQ.le

/-- **Facet `6` (`235`) at `w(l₃)` on a P side is the shape letter `a₅ < a₃`**: the edge identity with `s = 2`
(`025`), `t = 6`, `v = 5` reads `(a₅ - a₃) ⟪N₂, w⟫ f₆(x₀) = (1 - a₅) f₂(x₃) ⟪N₆, w⟫`, with `⟪N₂, w⟫ < 0`,
`f₆(x₀) < 0`, `f₂(x₃) < 0`. -/
theorem ee4_N6_w3_iff (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (ha5 : oblX0 x 5 < 1) (ha4 : 1 < oblX0 x 4) :
    0 < ⟪F.N 6, ob1ee2_w3 F⟫ ↔ oblX0 x 5 < oblX0 x 3 := by
  obtain ⟨-, -, hd, h2, -⟩ := ob1ee3_P5fac F hC.2.1 (ee4_omega45 hC) ha5 ha4
  have E := ee4_edge_identity F hd.ne' 5 2 6 (F.zero 3 5 (by decide)) (F.zero 6 3 (by decide))
    (F.zero 6 5 (by decide)) (F.zero 2 0 (by decide)) (F.zero 2 5 (by decide))
  have h60 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  have h23 : F.f 2 (x 3) < 0 := F.neg 2 3 (by decide)
  rw [inner_neg_left] at h2
  have hP : 0 < -⟪F.N 2, ob1ee2_w3 F⟫ * -F.f 6 (x 0) := mul_pos h2 (by linarith)
  have hQ : 0 < (1 - oblX0 x 5) * -F.f 2 (x 3) := mul_pos (by linarith) (by linarith)
  have key : (oblX0 x 3 - oblX0 x 5) * (-⟪F.N 2, ob1ee2_w3 F⟫ * -F.f 6 (x 0)) =
      (1 - oblX0 x 5) * -F.f 2 (x 3) * ⟪F.N 6, ob1ee2_w3 F⟫ := by linear_combination -E
  constructor
  · intro h
    have : 0 < (oblX0 x 3 - oblX0 x 5) * (-⟪F.N 2, ob1ee2_w3 F⟫ * -F.f 6 (x 0)) := by
      rw [key]; exact mul_pos hQ h
    linarith [pos_of_mul_pos_left this hP.le]
  · intro h
    have : 0 < (1 - oblX0 x 5) * -F.f 2 (x 3) * ⟪F.N 6, ob1ee2_w3 F⟫ := by
      rw [← key]; exact mul_pos (by linarith) hP
    exact pos_of_mul_pos_right this hQ.le

/-- **`σ, τ < 1` give the shape letters** (`x₃ - x₀ = σ (x₄ - x₀) + τ (x₅ - x₀)`, `a₃ = 1 + σ (a₄ - 1) + τ (a₅ -
1)`): `σ < 1`, `τ > 0` give `a₃ < a₄`; `τ < 1`, `σ ≥ 0` give `a₅ < a₃` (P side). -/
theorem ee4_a3_of_st (F : S0xFac 9 s0x_S24 x) (ha5 : oblX0 x 5 < 1) (ha4 : 1 < oblX0 x 4) {σ τ : ℝ}
    (hdec : x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0)) :
    (σ < 1 → 0 < τ → oblX0 x 3 < oblX0 x 4) ∧ (τ < 1 → 0 ≤ σ → oblX0 x 5 < oblX0 x 3) := by
  have h := OSpec.obl3_a F hdec
  refine ⟨fun hs ht => ?_, fun ht hs => ?_⟩
  · have : oblX0 x 3 - oblX0 x 4 = (σ - 1) * (oblX0 x 4 - 1) + τ * (oblX0 x 5 - 1) := by rw [h]; ring
    nlinarith
  · have : oblX0 x 3 - oblX0 x 5 = (1 - τ) * (1 - oblX0 x 5) + σ * (oblX0 x 4 - 1) := by rw [h]; ring
    nlinarith

/-! ## The P-side shape letters from `σ, τ < 1`, and the restated pair Prop -/

/-- **`σ, τ < 1` give the G-free P letters `ob1ee3_PShape`** (P side, `CbarIn`, a decomposition
`x₃ - x₀ = σ (x₄ - x₀) + τ (x₅ - x₀)` with `0 ≤ σ < 1`, `0 < τ < 1`). -/
theorem ee4_pShape_of_st (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (ha5 : oblX0 x 5 < 1)
    (ha4 : 1 < oblX0 x 4) {σ τ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ < 1) (hτ0 : 0 < τ) (hτ : τ < 1)
    (hdec : x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0)) : ob1ee3_PShape x F := by
  obtain ⟨h8, h6⟩ := ee4_a3_of_st F ha5 ha4 hdec
  exact ⟨ee4_omega45 hC, (ee4_N6_w3_iff F hC ha5 ha4).2 (h6 hτ hσ0), (ee4_N8_w3_iff F hC ha5 ha4).2 (h8 hσ hτ0),
    σ, τ, hτ0, hσ, hdec⟩

/-- The decomposition letters of a side: `x₃ - x₀ = σ (x₄ - x₀) + τ (x₅ - x₀)` with `0 ≤ σ < 1`, `0 < τ < 1`. -/
def ee4_ST (x : Fin 7 → ℝ³) : Prop :=
  ∃ σ τ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ 0 < τ ∧ τ < 1 ∧ x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0)

/-- **[FALSE, EXACT: Carbon A106 Thm 1.1, refereed in nopert229 OB1EE5 (data/hard/holekit/q106_ee.lines): an exact
rational E/E pair with `σ = 6/5`, `τ = 19/20` on the P side; 397 exact E/E pairs around it, all with `σ ≈ 1.2`;
replaced by `OB1EE5PShapePair` (Type24OB1EE5, `ee5_frontier_openOB1`).  Before: `σ, τ ∈ [0.538, 0.979]` on all
36958 sides of the 14561 + 3918 OB1EE2 / ADV61 exact E/E pair lines]** on a P/M E/E pair the P side has `ee4_ST` (both
orientations).  The ONE-SIDED form (P side residue
only, i.e. `OB1EE3PShapeP`) is FALSE: 221 exact P sides with `σ ∈ (1, 1.5]`, 13 of them also with `a₃ > a₄`
(facet `8` negative at `w(l₃)`, `ee4_N8_w3_iff`), all closed by the `A0.t2_20_50` wall; in every exact `σ`-push of
a P side the M twin left its residue (nopert229 OB1EE4). -/
def OB1EE4PShapePair : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1ERes x F → OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) →
    (oblX0 x 5 < 1 → 1 < oblX0 x 4 → ee4_ST x) ∧ (oblX0 x 4 < 1 → 1 < oblX0 x 5 → ee4_ST (x ∘ Sym.pi24))

/-- **Class split (restated):** `OB1EE3Rest`, the pair Prop `OB1EE4PShapePair` and `OB1EE3PMRim` give
`OB1EE2Close`. -/
theorem ob1ee2Close_of_ee4 (hE : OB1EE3Rest) (hS : OB1EE4PShapePair) (hR : OB1EE3PMRim) : OB1EE2Close := by
  intro x F hC hO1 hA hA' r r'
  have hC' : CbarIn (x ∘ Sym.pi24) := (Sym.cbarIn_comp_pi24 x).2 hC
  have o4 : oblX0 (x ∘ Sym.pi24) 4 = oblX0 x 5 := by rw [Sym.oblX0_comp_pi24]; simp
  have o5 : oblX0 (x ∘ Sym.pi24) 5 = oblX0 x 4 := by rw [Sym.oblX0_comp_pi24]; simp
  by_cases hP : oblX0 x 5 < 1 ∧ 1 < oblX0 x 4
  · obtain ⟨h5, h4⟩ := hP
    obtain ⟨σ, τ, hσ0, hσ, hτ0, hτ, hdec⟩ := (hS x F hC hO1 hA hA' r r').1 h5 h4
    rcases (hR x F hC hO1 hA hA' r r').1 h5 h4 with g | g
    · rcases ob1ee3_pSide_of_rim F hC h5 h4 (ee4_pShape_of_st F hC h5 h4 hσ0 hσ hτ0 hτ hdec) g with p | p
      · exact Or.inl (Or.inr (Or.inr p))
      · exact Or.inl (Or.inr (Or.inl p))
    · exact Or.inr (Or.inl g)
  by_cases hM : oblX0 x 4 < 1 ∧ 1 < oblX0 x 5
  · obtain ⟨h4, h5⟩ := hM
    have h5' : oblX0 (x ∘ Sym.pi24) 5 < 1 := by rw [o5]; exact h4
    have h4' : 1 < oblX0 (x ∘ Sym.pi24) 4 := by rw [o4]; exact h5
    obtain ⟨σ, τ, hσ0, hσ, hτ0, hτ, hdec⟩ := (hS x F hC hO1 hA hA' r r').2 h4 h5
    rcases (hR x F hC hO1 hA hA' r r').2 h4 h5 with g | g
    · rcases ob1ee3_pSide_of_rim _ hC' h5' h4' (ee4_pShape_of_st _ hC' h5' h4' hσ0 hσ hτ0 hτ hdec) g with p | p
      · exact Or.inr (Or.inr (Or.inr p))
      · exact Or.inr (Or.inr (Or.inl p))
    · exact Or.inl (Or.inl g)
  exact hE x F hC hO1 hA hA' r r' hP hM

/-- **Chain:** `OB1EE3Rest`, `OB1EE4PShapePair`, `OB1EE3PMRim` give `OB1EEOpenEmpty`. -/
theorem ob1EEOpenEmpty_of_ee4 (hE : OB1EE3Rest) (hS : OB1EE4PShapePair) (hR : OB1EE3PMRim) : OB1EEOpenEmpty :=
  ob1EEOpenEmpty_of_ee2Close (ob1ee2Close_of_ee4 hE hS hR)

end Minimality.T24.Cell
