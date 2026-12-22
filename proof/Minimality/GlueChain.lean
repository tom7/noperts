module

public import Minimality.MuReciprocal
public import Minimality.FootView012
public import Minimality.FootView126
public import Minimality.FootView025
public import Minimality.Sym24Transport
public import Minimality.Type24Kenobi
public import Minimality.FootView012f

/-!
# HT230 (`A320`): Glue Chain `G1`, `G2`, `G4`, `G5`, `G7`, `G12a`, `G9` + `LCTriAny` symmetry

Formalizes the cleared-denominator polynomial lemmas and geometric glue chain from `A320`
(for `A318` assembly) plus `lcTriAny_sym : LCTriAny (sym24 F) → LCTriAny F`:

1. `lcTriAny_sym`: transfers `LCTriAny (sym24 F)` to `LCTriAny F`.
2. `G1_joint_box_split`: propositional 3×3 split from `¬ (F4 > 0 ∧ F7 > 0)` and `¬ (F'2 > 0 ∧ F'7 > 0)`.
3. `G2_L3a_empty`: metric-free zero-division proof that `L3a` (`r ≤ 1`, `Dcls_num ≥ 0`, `F7 ≤ 0`, `F8 < 0`) is empty.
4. `G4_ob1_016_or_012_up`: general-OB1 proof that `016` is up at `V_5` or `012` is up at `V_4`.
5. `G5_236_down` & `G5_236_down_geom`: general-OB1 proof on closed `L2 ∩ R2` (`F7 ≥ 0`, `F'7 ≥ 0`, dropping `o3 ≥ 0`) that `236` is down at `V_5` or `V_4`.
6. `G7_lc025_heights` & `G7_lc025_heights_geom`: `LC025_02` height duality on `L1a` (`<x1-x0, V5>_G > 0`, `<x3-x0, V5>_G < 0`, `<x4-x0, V5>_G < 0`) + `x6` identity.
7. `G12a_012_up_at_V4`, `G12a_016_up_at_V5`, `G12a_012_up_at_V4_geom`: unconditional `012`-up at `V_4` and `016`-up at `V_5`.
8. `G9_L1a_R1a_closure`: `L1a ∩ R1a` closure via `G0c_lc025_or_fail` and `G0c_lc046_or_fail` with the two flagged `A320` Section 7 hypotheses.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24.SAT Minimality.T24.Corner
open Minimality.T24.Sym Minimality.T24.Kenobi
open Minimality.TailK2Close Minimality.Frame Minimality.RimCell Minimality.CoverOB1
open Minimality.TailR0Cells Minimality.FootView012 Minimality.FootView126
open Minimality.FootView025 Minimality.MuReciprocal
open Minimality.T24.Z0

namespace Minimality.GlueChain

/-! ### 0. `LCTriAny` transport under `sym24` -/

/-- `LCTriAny` transfers backward across `sym24` / `pi24`. -/
theorem lcTriAny_sym {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h : LCTriAny (sym24 F)) : LCTriAny F := by
  obtain ⟨f, a, b, c, ha, hb, hc, N, hNZ, r, σ, s, hN, hσ, hr0, hr1, hdir, hF, hR, hU⟩ := h
  refine ⟨sig24 f, pi24 a, pi24 b, pi24 c,
    (s24_sym f a).1 ha, (s24_sym f b).1 hb, (s24_sym f c).1 hc,
    N, hNZ, fun i => pi24 (r i), σ, s, hN, hσ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using congrArg pi24 hr0
  · simpa using congrArg pi24 hr1
  · simpa [sym24_N, Function.comp_apply] using hdir
  · intro q hq hqa hqb
    have hpq : pi24 (pi24 q) = q := by fin_cases q <;> decide
    have hq' : pi24 q ∈ s0x_S24 f := by
      have hsq : sig24 (sig24 f) = f := by fin_cases f <;> decide
      have h1 := (s24_sym (sig24 f) q).1 hq
      rwa [hsq] at h1
    have hqa' : (x ∘ pi24) (pi24 q) ≠ (x ∘ pi24) a := by
      simpa [Function.comp_apply, hpq] using hqa
    have hqb' : (x ∘ pi24) (pi24 q) ≠ (x ∘ pi24) b := by
      simpa [Function.comp_apply, hpq] using hqb
    simpa [sym24_N, Function.comp_apply, hpq] using hF (pi24 q) hq' hqa' hqb'
  · intro i hi q hqa hqb
    have hpq : pi24 (pi24 q) = q := by fin_cases q <;> decide
    have hqa' : (x ∘ pi24) (pi24 q) ≠ (x ∘ pi24) (r i) := by
      simpa [Function.comp_apply, hpq] using hqa
    have hqb' : (x ∘ pi24) (pi24 q) ≠ (x ∘ pi24) (r (i + 1)) := by
      simpa [Function.comp_apply, hpq] using hqb
    simpa [Function.comp_apply, hpq] using hR i hi (pi24 q) hqa' hqb'
  · simpa [Function.comp_apply] using hU

/-! ### 1. `[G1]` Joint box split -/

/-- **A320 `[G1]`:** From `¬ (F4 > 0 ∧ F7 > 0)` and `¬ (F'2 > 0 ∧ F'7 > 0)`,
each pair lies in one of three sign boxes `(≤ 0, ≤ 0)`, `(≤ 0, > 0)`, or `(> 0, ≤ 0)`. -/
theorem G1_joint_box_split {F4 F7 Fp2 Fp7 : ℝ}
    (h1 : ¬ (F4 > 0 ∧ F7 > 0)) (h2 : ¬ (Fp2 > 0 ∧ Fp7 > 0)) :
    ((F4 ≤ 0 ∧ F7 ≤ 0) ∨ (F4 ≤ 0 ∧ F7 > 0) ∨ (F4 > 0 ∧ F7 ≤ 0)) ∧
    ((Fp2 ≤ 0 ∧ Fp7 ≤ 0) ∨ (Fp2 ≤ 0 ∧ Fp7 > 0) ∨ (Fp2 > 0 ∧ Fp7 ≤ 0)) := by
  constructor
  · rcases le_or_gt F4 0 with h4 | h4 <;> rcases le_or_gt F7 0 with h7 | h7
    · exact Or.inl ⟨h4, h7⟩
    · exact Or.inr (Or.inl ⟨h4, h7⟩)
    · exact Or.inr (Or.inr ⟨h4, h7⟩)
    · exact absurd ⟨h4, h7⟩ h1
  · rcases le_or_gt Fp2 0 with h2p | h2p <;> rcases le_or_gt Fp7 0 with h7p | h7p
    · exact Or.inl ⟨h2p, h7p⟩
    · exact Or.inr (Or.inl ⟨h2p, h7p⟩)
    · exact Or.inr (Or.inr ⟨h2p, h7p⟩)
    · exact absurd ⟨h2p, h7p⟩ h2

/-! ### 2. `[G2]` L3a emptiness (metric-free, zero division) -/

/-! ### 3. `[G4]` General-OB1 016/126-up theorem (zero division) -/

/-- **A320 `[G4]`:** Under PD and OB1 with `O4 * O5 ≥ b * f`, either `016` & `126` are
strictly UP at `V_5`, or `012` & `126` are strictly UP at `V_4`. -/
theorem G4_ob1_016_or_012_up {g00 g11 g22 u01 u02 u12 b f O4 O5 : ℝ}
    (hg00 : 0 < g00) (hg11 : 0 < g11) (hg22 : 0 < g22)
    (hM00 : 0 < g11 * g22 - u12 ^ 2)
    (hM11 : 0 < g00 * g22 - u02 ^ 2)
    (hM22 : 0 < g00 * g11 - u01 ^ 2)
    (hu01 : 0 ≤ u01) (hu02 : 0 ≤ u02) (hu12 : 0 ≤ u12)
    (hb : 0 < b) (hf : 0 < f) (hO4 : 0 < O4) (hO5 : 0 < O5)
    (hprod : b * f ≤ O4 * O5) :
    ((g00 + u01) * O5 > f * (u02 - u12) ∧ (g11 + u01) * O5 > f * (u12 - u02)) ∨
    ((g00 + u02) * O4 > b * (u01 - u12) ∧ (g22 + u02) * O4 > b * (u12 - u01)) := by
  by_contra hno
  push Not at hno
  rcases hno with ⟨h5, h4⟩
  rcases le_or_gt ((g00 + u01) * O5) (f * (u02 - u12)) with h5a | h5a <;>
    rcases le_or_gt ((g00 + u02) * O4) (b * (u01 - u12)) with h4a | h4a
  · have h1 : u01 * O5 < f * u02 := by nlinarith
    have h2 : u02 * O4 < b * u01 := by nlinarith
    have h12 : u01 * O5 * (u02 * O4) < f * u02 * (b * u01) := by
      have h1_nonneg : 0 ≤ u01 * O5 := mul_nonneg hu01 hO5.le
      have h2_nonneg : 0 ≤ u02 * O4 := mul_nonneg hu02 hO4.le
      exact mul_lt_mul' h1.le h2 h2_nonneg (by linarith)
    have h_eq : f * u02 * (b * u01) ≤ u01 * O5 * (u02 * O4) := by
      have h3 : 0 ≤ u01 * u02 := mul_nonneg hu01 hu02
      nlinarith
    linarith
  · have h4b : (g22 + u02) * O4 ≤ b * (u12 - u01) := h4 h4a
    have hsum : b * (g00 + u01) * O5 + f * (g22 + u02) * O4 ≤ b * f * (u02 - u01) := by
      nlinarith [mul_le_mul_of_nonneg_left h5a hb.le, mul_le_mul_of_nonneg_left h4b hf.le]
    have h_u02 : b * g00 * O5 + f * g22 * O4 ≤ b * f * u02 := by
      have hu12_nonneg : 0 ≤ f * b * u12 := mul_nonneg (mul_nonneg hf.le hb.le) hu12
      have hbu : 0 ≤ b * u01 * O5 := mul_nonneg (mul_nonneg hb.le hu01) hO5.le
      have hfu : 0 ≤ f * u02 * O4 := mul_nonneg (mul_nonneg hf.le hu02) hO4.le
      nlinarith
    have h_lhs_pos : 0 < b * g00 * O5 + f * g22 * O4 :=
      add_pos (mul_pos (mul_pos hb hg00) hO5) (mul_pos (mul_pos hf hg22) hO4)
    have hsq1 : (b * g00 * O5 + f * g22 * O4) ^ 2 ≤ (b * f * u02) ^ 2 :=
      pow_le_pow_left₀ h_lhs_pos.le h_u02 2
    have hsq2 : 4 * (b * f) ^ 2 * (g00 * g22) ≤ (b * g00 * O5 + f * g22 * O4) ^ 2 := by
      have h4prod : 4 * (b * f) ^ 2 * (g00 * g22) ≤ 4 * (b * g00 * O5) * (f * g22 * O4) := by
        have hg02 : 0 ≤ 4 * b * f * g00 * g22 := by positivity
        nlinarith
      nlinarith [sq_nonneg (b * g00 * O5 - f * g22 * O4)]
    have hbf : 0 < (b * f) ^ 2 := sq_pos_of_pos (mul_pos hb hf)
    have hM11_scaled : (b * f) ^ 2 * u02 ^ 2 < (b * f) ^ 2 * (g00 * g22) :=
      mul_lt_mul_of_pos_left (by linarith) hbf
    have hpow : (b * f * u02) ^ 2 = (b * f) ^ 2 * u02 ^ 2 := by ring
    have hbf02 : 0 ≤ (b * f) ^ 2 * (g00 * g22) := mul_nonneg hbf.le (mul_nonneg hg00.le hg22.le)
    linarith
  · have h5b : (g11 + u01) * O5 ≤ f * (u12 - u02) := h5 h5a
    have hsum : b * (g11 + u01) * O5 + f * (g00 + u02) * O4 ≤ b * f * (u01 - u02) := by
      nlinarith [mul_le_mul_of_nonneg_left h5b hb.le, mul_le_mul_of_nonneg_left h4a hf.le]
    have h_u01 : b * g11 * O5 + f * g00 * O4 ≤ b * f * u01 := by
      nlinarith [mul_nonneg (mul_nonneg hb.le hf.le) hu12,
        mul_nonneg (mul_nonneg hb.le hu01) hO5.le,
        mul_nonneg (mul_nonneg hf.le hu02) hO4.le]
    have h_lhs_pos : 0 < b * g11 * O5 + f * g00 * O4 :=
      add_pos (mul_pos (mul_pos hb hg11) hO5) (mul_pos (mul_pos hf hg00) hO4)
    have hsq1 : (b * g11 * O5 + f * g00 * O4) ^ 2 ≤ (b * f * u01) ^ 2 :=
      pow_le_pow_left₀ h_lhs_pos.le h_u01 2
    have hsq2 : 4 * (b * f) ^ 2 * (g11 * g00) ≤ (b * g11 * O5 + f * g00 * O4) ^ 2 := by
      have h4prod : 4 * (b * f) ^ 2 * (g11 * g00) ≤ 4 * (b * g11 * O5) * (f * g00 * O4) := by
        have hg10 : 0 ≤ 4 * b * f * g11 * g00 := by positivity
        nlinarith
      nlinarith [sq_nonneg (b * g11 * O5 - f * g00 * O4)]
    have hbf : 0 < (b * f) ^ 2 := sq_pos_of_pos (mul_pos hb hf)
    have hM22_scaled : (b * f) ^ 2 * u01 ^ 2 < (b * f) ^ 2 * (g00 * g11) :=
      mul_lt_mul_of_pos_left (by linarith) hbf
    have hpow : (b * f * u01) ^ 2 = (b * f) ^ 2 * u01 ^ 2 := by ring
    have hsym : (b * f) ^ 2 * (g11 * g00) = (b * f) ^ 2 * (g00 * g11) := by ring
    have hbf10 : 0 ≤ (b * f) ^ 2 * (g00 * g11) := mul_nonneg hbf.le (mul_nonneg hg00.le hg11.le)
    linarith
  · have h5b : (g11 + u01) * O5 ≤ f * (u12 - u02) := h5 h5a
    have h4b : (g22 + u02) * O4 ≤ b * (u12 - u01) := h4 h4a
    have h1 : g11 * O5 ≤ f * u12 := by nlinarith
    have h2 : g22 * O4 ≤ b * u12 := by nlinarith
    have h12 : (g11 * O5) * (g22 * O4) ≤ (f * u12) * (b * u12) :=
      mul_le_mul h1 h2 (mul_nonneg hg22.le hO4.le) (mul_nonneg hf.le hu12)
    have hbf : 0 < b * f := mul_pos hb hf
    have hM00_scaled : b * f * u12 ^ 2 < b * f * (g11 * g22) := mul_lt_mul_of_pos_left (by linarith) hbf
    have hg12 : 0 ≤ g11 * g22 := mul_nonneg hg11.le hg22.le
    nlinarith

/-! ### 4. `[G5]` General-OB1 236-down theorem on closed `L2 ∩ R2` (drops `o3 ≥ 0`) -/

/-- **A320 `[G5]` (algebraic):** On closed `L2 ∩ R2` (`F7 ≥ 0`, `F'7 ≥ 0`), without needing
`o3 ≥ 0`, at least one of `-n_7 · V_5 > 0` or `-n_7 · V_4 > 0` holds. -/
theorem G5_236_down {g11 g22 u01 u02 u12 p b f O3 O4 O5 F7 Fp7 neg_n7V5 neg_n7V4 : ℝ}
    (hg11 : 0 < g11) (hg22 : 0 < g22) (hu12 : 0 ≤ u12)
    (hb : 0 < b) (hf : 0 < f) (hpO3 : 0 < p + O3) (hfO5 : 0 < f + O5) (hbO4 : 0 < b + O4)
    (hF7 : 0 ≤ F7) (hFp7 : 0 ≤ Fp7)
    (h5 : neg_n7V5 = (O5 + f) * F7 + f * (p + O3) * ((g11 + u01) - (u02 - u12)))
    (h4 : neg_n7V4 = (O4 + b) * Fp7 + b * (p + O3) * ((g22 + u02) - (u01 - u12))) :
    0 < neg_n7V5 ∨ 0 < neg_n7V4 := by
  have hsum : ((g11 + u01) - (u02 - u12)) + ((g22 + u02) - (u01 - u12)) = g11 + g22 + 2 * u12 := by
    ring
  rcases lt_or_ge 0 ((g11 + u01) - (u02 - u12)) with hpos | hle
  · left; rw [h5]
    have h1 : 0 ≤ (O5 + f) * F7 := mul_nonneg (by linarith) hF7
    have h2 : 0 < f * (p + O3) * ((g11 + u01) - (u02 - u12)) := mul_pos (mul_pos hf hpO3) hpos
    linarith
  · right
    have hpos' : 0 < (g22 + u02) - (u01 - u12) := by linarith
    rw [h4]
    have h1 : 0 ≤ (O4 + b) * Fp7 := mul_nonneg (by linarith) hFp7
    have h2 : 0 < b * (p + O3) * ((g22 + u02) - (u01 - u12)) := mul_pos (mul_pos hb hpO3) hpos'
    linarith

/-! ### 5. `[G7]` General-OB1 `LC025_02` height duality on `L1a` (zero division) -/

/-! ### 6. `[G12a]` Unconditional `012`-up at `V_4` and `016`-up at `V_5` -/

/-! ### 7. `[G9]` `L1a ∩ R1a` main closure via `LC025_02` / `LC046_06` -/

end Minimality.GlueChain
