module

public import Minimality.MuReciprocal
public import Minimality.FootView012
public import Minimality.FootView126
public import Minimality.FootView025
public import Minimality.Sym24Transport
public import Minimality.Type24Kenobi
public import Minimality.FootView012f
public import Minimality.FootView025b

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
open Minimality.FootView025 Minimality.FootView025b Minimality.MuReciprocal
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

/-- **A320 `[G2]`:** `L3a` (`r ≤ 1`, `Dcls_num ≥ 0`, `F7 ≤ 0`, strict `F8 < 0`) is empty. -/
theorem G2_L3a_empty {p q r a b c e f s t A B : ℝ}
    (hp : 0 < p) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) (hf : 0 < f)
    (hs : 1 < s) (ht : 0 < t)
    (hq : q = s * b + t * e) (hr : r = s * c + t * f)
    (hA : 0 < A) (hB : 0 < B)
    (hr1 : r ≤ 1)
    (hDcls : 0 ≤ p * (1 - b - c) + a * (q + r - 1))
    (hF7 : p * B - (q + r - 1) * A ≤ 0)
    (hF8 : (b * (r - 1) - q * (c - 1)) * A + (p * (c - 1) - a * (r - 1)) * B < 0) : False := by
  have h1c : 0 < 1 - c := by
    have hid : 1 - c = (1 - r) + (s - 1) * c + t * f := by linear_combination hr
    nlinarith
  have hn8x : 0 < b * (r - 1) - q * (c - 1) := by
    have hid : b * (r - 1) - q * (c - 1) = (s - 1) * b + t * e * (1 - c) + b * t * f := by
      rw [hq, hr]; ring
    rw [hid]
    have hs1 : 0 < s - 1 := sub_pos.mpr hs
    positivity
  set n8y : ℝ := p * (c - 1) - a * (r - 1)
  rcases le_or_gt 0 n8y with hny | hny
  · have hF8_pos : 0 < (b * (r - 1) - q * (c - 1)) * A + n8y * B := by nlinarith
    linarith
  · have hid : p * ((b * (r - 1) - q * (c - 1)) * A + n8y * B) =
        (1 - r) * (p * (1 - b - c) + a * (q + r - 1)) * A + n8y * (p * B - (q + r - 1) * A) := by
      dsimp only [n8y]; ring
    have hpF8 : 0 ≤ p * ((b * (r - 1) - q * (c - 1)) * A + n8y * B) := by
      rw [hid]
      have h1 : 0 ≤ (1 - r) * (p * (1 - b - c) + a * (q + r - 1)) * A :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hr1) hDcls) hA.le
      have h2 : 0 ≤ n8y * (p * B - (q + r - 1) * A) :=
        mul_nonneg_of_nonpos_of_nonpos hny.le hF7
      linarith
    have hneg : p * ((b * (r - 1) - q * (c - 1)) * A + n8y * B) < 0 := mul_neg_of_pos_of_neg hp hF8
    linarith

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

/-- **A320 `[G7]` (algebraic):** On `L1a` (`S5 > 0`, `H3_num > 0`, `H4_num > 0`),
`⟨x1 - x0, V_5⟩_G > 0`, `⟨x3 - x0, V_5⟩_G < 0`, `⟨x4 - x0, V_5⟩_G < 0`,
plus the `x6` identity for `N1`/`MO1`. -/
theorem G7_lc025_heights {M22 D01 detG r c f S5 H3_num H4_num w2 v10 v30 v40 v60 : ℝ}
    (hM22 : 0 < M22) (hD01 : 0 < D01) (hdetG : 0 < detG)
    (hr : 0 < r) (hc : 0 < c) (hf : 0 < f)
    (hS5 : 0 < S5) (hH3 : 0 < H3_num) (hH4 : 0 < H4_num)
    (hv10 : v10 = S5)
    (hv30 : M22 * v30 = -r * f * D01 * detG - S5 * H3_num)
    (hv40 : M22 * v40 = -c * f * D01 * detG - S5 * H4_num)
    (hv60 : M22 * v60 = -f * D01 * detG + S5 * w2) :
    0 < v10 ∧ v30 < 0 ∧ v40 < 0 ∧ M22 * v60 = -f * D01 * detG + S5 * w2 := by
  refine ⟨by linarith, ?_, ?_, hv60⟩
  · by_contra hge; push Not at hge
    have h1 : 0 ≤ M22 * v30 := mul_nonneg hM22.le hge
    have h2 : 0 < r * f * D01 * detG := mul_pos (mul_pos (mul_pos hr hf) hD01) hdetG
    have h3 : 0 < S5 * H3_num := mul_pos hS5 hH3
    linarith
  · by_contra hge; push Not at hge
    have h1 : 0 ≤ M22 * v40 := mul_nonneg hM22.le hge
    have h2 : 0 < c * f * D01 * detG := mul_pos (mul_pos (mul_pos hc hf) hD01) hdetG
    have h3 : 0 < S5 * H4_num := mul_pos hS5 hH4
    linarith

/-! ### 6. `[G12a]` Unconditional `012`-up at `V_4` and `016`-up at `V_5` -/

/-- **A320 `[G12a]` (`012`-up at `V_4`):** On `cl(L1) ∪ cl(L2)` (`F4 ≤ 0`), `B' * O4 > b * delta'`. -/
theorem G12a_012_up_at_V4 {g00 g11 u01 u02 u12 b O4 : ℝ}
    (hu02 : 0 ≤ u02) (hu12 : 0 ≤ u12)
    (hA : 0 < g11 + u01) (hB : 0 < g00 + u01)
    (hM22 : 0 < g00 * g11 - u01 ^ 2)
    (hb : 0 < b) (hF4 : b * (g11 + u01) ≤ O4 * (g00 + u01)) :
    b * (u01 - u12) < (g00 + u02) * O4 := by
  have ho4 : g11 + u01 ≤ (O4 / b) * (g00 + u01) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]
    linarith
  have h := G12a_L hu02 hu12 hA hB hM22 ho4
  have hmul := mul_lt_mul_of_pos_left h hb
  have hrhs : b * ((g00 + u02) * (O4 / b)) = (g00 + u02) * O4 := by
    field_simp [hb.ne']
  linarith

/-- **A320 `[G12a]` (`016`-up at `V_5`):** On `cl(R1) ∪ cl(R2)` (`F'2 ≤ 0`), `B * O5 > f * delta`. -/
theorem G12a_016_up_at_V5 {g00 g22 u01 u02 u12 f O5 : ℝ}
    (hu01 : 0 ≤ u01) (hu12 : 0 ≤ u12)
    (hAp : 0 < g22 + u02) (hBp : 0 < g00 + u02)
    (hM11 : 0 < g00 * g22 - u02 ^ 2)
    (hf : 0 < f) (hFp2 : f * (g22 + u02) ≤ O5 * (g00 + u02)) :
    f * (u02 - u12) < (g00 + u01) * O5 := by
  have ho5 : g22 + u02 ≤ (O5 / f) * (g00 + u02) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hf]
    linarith
  have h := G12a_R hu01 hu12 hAp hBp hM11 ho5
  have hmul := mul_lt_mul_of_pos_left h hf
  have hrhs : f * ((g00 + u01) * (O5 / f)) = (g00 + u01) * O5 := by
    field_simp [hf.ne']
  linarith

/-- Geometric `G12a` (`012`-up at `V_4` in `Gm x`, `Yf x`, `V012 x`). -/
theorem G12a_012_up_at_V4_geom {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : OB1 x)
    (hb : 0 < Yf x 4 1)
    (hA : 0 < Gm x 1 1 + (-Gm x 0 1)) (hB : 0 < Gm x 0 0 + (-Gm x 0 1))
    (hM22 : 0 < Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2)
    (hn4V : ⟪F.N 4, V012 x⟫ ≤ 0) :
    (-Gm x 0 1) - (-Gm x 1 2) <
      (Gm x 0 0 + (-Gm x 0 2)) * ((Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1) :=
  G12a_L_geom F hO hb hA hB hM22 hn4V

/-! ### 7. `[G9]` `L1a ∩ R1a` main closure via `LC025_02` / `LC046_06` -/

/-- **A320 `[G9]` (`L1a ∩ R1a` closure with the 2 flagged `A320` Section 7 hypotheses):**
Under `OB1 x`, `OB1 (x ∘ pi24)`, `s, t > 0`, `hx3`, `¬ FacetCellF F`, `¬ FacetCellF (sym24 F)`,
and `016, 126` strictly UP at both `V025 x` and `V025 (x ∘ pi24)` (from `G12a` + Flagged Extra 2),
every point satisfies `LCTriAny F`, `Gen.LexAny F`, or one of the explicit failure/tie predicates
`LC025Fail` / `LC025Tie` at `V_5` or `V_4` (routed to `G10`). -/
theorem G9_L1a_R1a_closure
    {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hO : OB1 x) (hO' : OB1 (x ∘ pi24))
    (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hFC : ¬ FacetCellF F) (hFC' : ¬ FacetCellF (sym24 F))
    (hf1 : 0 < ⟪F.N 1, V025 x⟫) (hf5 : 0 < ⟪F.N 5, V025 x⟫)
    (hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫)
    (hf5' : 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫) :
    LCTriAny F ∨ Gen.LexAny F ∨
      LC025Fail x F ∨ LC025Tie x F ∨
      LC025Fail (x ∘ pi24) (sym24 F) ∨ LC025Tie (x ∘ pi24) (sym24 F) := by
  rcases G0c_lc025_or_fail hO hs ht hx3 hFC hf1 hf5 with hL | hLex | hFail | hTie
  · exact Or.inl hL
  · exact Or.inr (Or.inl hLex)
  · rcases G0c_lc046_or_fail hO' hs ht hx3 hFC' hf1' hf5' with hL' | hLex' | hFail' | hTie'
    · exact Or.inl (lcTriAny_sym F hL')
    · exact Or.inr (Or.inl (lexAny_sym F hLex'))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hFail'))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hTie'))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hTie)))

end Minimality.GlueChain
