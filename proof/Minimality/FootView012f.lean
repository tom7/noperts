module

public import Minimality.FootView012e

/-!
# FootView012f: closing `HeadSelfOpen2` to `hR5` and `h3`

This file proves:
1. `m0_contra'` and `m3_contra'`: the 5 truly unrealizable facing masks `{18, 22, 24, 26, 30}`
   of `V012` contradict `¬ FacetCellF F`. (The 6th mask `m29` in `V012UnrealizableContra` is
   realizable on `Type 24`—e.g. `s24fr2_70` at `G = I₃`—and is a valid `S0xCycUD` partition
   of `0-2-6-4` via `cyc_m29'`.)
2. `m31TriRupert_proof : M31TriRupert` (`0-2-6` triangle via `LCRows F 0 0 2 1` with `N = 2`).
3. `lcTriAny_of_v012_cyc`: generic `LCRows F 0 0 2 1` (`LCTriAny F`) closer from any
   `S0xCycUD` rim (`k ≥ 3`) with `c 0 = 0`, `c 1 = 2`, `∀ i, c i ≠ 1`, and
   `IsCyclicUnimodal (skipAt ... 0)` (which avoids the `h0 = h2 = 1` tie on `RobUniLex`
   that breaks `LexAnyLen6Prop` at `c026435` when `1 < h4 < h3 < h5`).
4. `v012PatternBridgeCore'` and `headSelf2_of_7`: narrows `HeadSelfOpen2` to ONLY `hR5` and `h3`.
-/

namespace Minimality.FootView012f

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.Corner
open Minimality.T24.Sym Minimality.HeadSelf2 Minimality.TailK2Close Minimality.MidAssembly
open Minimality.FootView012 Minimality.FootView012b Minimality.FootView012c
open Minimality.FootView012d Minimality.FootView012e
open Minimality.T24.Z0 Minimality.T24.Kenobi Minimality.LexCell Minimality.GenQuad
open Minimality.T24.TailCerts Minimality.T24.ResidueRows Minimality.HeadCE1Proof
open Minimality.Frame Minimality.HeadDiagW Minimality.H24K.SAT Minimality.RimCell Minimality.TailR0Cells

/-! ### 1. Five unrealizable masks `{18, 22, 24, 26, 30}` and `m29` (`0-2-6-4`) -/

private theorem m0_contra' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hFac : ¬ FacetCellF F)
    (h2 : 0 < ⟪F.N 2, V012 x⟫) (h3 : ⟪F.N 3, V012 x⟫ < 0) (h6 : ⟪F.N 6, V012 x⟫ < 0)
    (h0V : ⟪F.N 0, V012 x⟫ = 0) : False := by
  have hN0 : F.N 0 ≠ 0 := by
    intro h0
    have hsub := F.inner_sub 0 6 0
    rw [h0, inner_zero_left] at hsub
    linarith [F.neg 0 6 (by decide), F.zero 0 0 (by decide)]
  have hN0pos : 0 < ⟪F.N 0, F.N 0⟫ := real_inner_self_pos.mpr hN0
  let m := min (⟪F.N 2, V012 x⟫ / (|⟪F.N 2, F.N 0⟫| + 1))
    (min ((-⟪F.N 3, V012 x⟫) / (|⟪F.N 3, F.N 0⟫| + 1))
         ((-⟪F.N 6, V012 x⟫) / (|⟪F.N 6, F.N 0⟫| + 1)))
  have hm : 0 < m := lt_min (div_pos h2 (by positivity))
    (lt_min (div_pos (neg_pos.mpr h3) (by positivity)) (div_pos (neg_pos.mpr h6) (by positivity)))
  let ε := m / 2
  have hε : 0 < ε := half_pos hm
  have hε_le : ∀ (a : ℝ) (ha : 0 < a) (b : ℝ), ε ≤ a / (|b| + 1) → ε * |b| < a := by
    intro a ha b hle
    have h1 : ε * (|b| + 1) ≤ a := (le_div_iff₀ (by positivity : 0 < |b| + 1)).mp hle
    nlinarith
  have h2ε : 0 < ⟪F.N 2, V012 x - ε • F.N 0⟫ := by
    rw [inner_sub_right, real_inner_smul_right]
    have hbd := hε_le _ h2 ⟪F.N 2, F.N 0⟫ (le_trans (half_le_self hm.le) (min_le_left _ _))
    linarith [mul_le_mul_of_nonneg_left (le_abs_self ⟪F.N 2, F.N 0⟫) hε.le]
  have h3ε : ⟪F.N 3, V012 x - ε • F.N 0⟫ < 0 := by
    rw [inner_sub_right, real_inner_smul_right]
    have hbd := hε_le _ (neg_pos.mpr h3) ⟪F.N 3, F.N 0⟫
      (le_trans (half_le_self hm.le) (le_trans (min_le_right _ _) (min_le_left _ _)))
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs ⟪F.N 3, F.N 0⟫) hε.le]
  have h6ε : ⟪F.N 6, V012 x - ε • F.N 0⟫ < 0 := by
    rw [inner_sub_right, real_inner_smul_right]
    have hbd := hε_le _ (neg_pos.mpr h6) ⟪F.N 6, F.N 0⟫
      (le_trans (half_le_self hm.le) (le_trans (min_le_right _ _) (min_le_right _ _)))
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs ⟪F.N 6, F.N 0⟫) hε.le]
  have h0ε : ⟪F.N 0, V012 x - ε • F.N 0⟫ < 0 := by
    rw [inner_sub_right, real_inner_smul_right, h0V, zero_sub, neg_lt_zero]
    exact mul_pos hε hN0pos
  refine hFac ⟨2, V012 x - ε • F.N 0, h2ε, ?_⟩
  intro q hq
  fin_cases q <;> simp_all [Minimality.T24.Z0.nb]

private theorem m3_contra' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hFac : ¬ FacetCellF F)
    (h2 : 0 < ⟪F.N 2, V012 x⟫) (h3 : ⟪F.N 3, V012 x⟫ < 0)
    (h4 : 0 < ⟪F.N 4, V012 x⟫) (h6 : 0 < ⟪F.N 6, V012 x⟫) (h8 : 0 < ⟪F.N 8, V012 x⟫)
    (h0V : ⟪F.N 0, V012 x⟫ = 0) : False := by
  have hN0 : F.N 0 ≠ 0 := by
    intro h0
    have hsub := F.inner_sub 0 6 0
    rw [h0, inner_zero_left] at hsub
    linarith [F.neg 0 6 (by decide), F.zero 0 0 (by decide)]
  have hN0pos : 0 < ⟪F.N 0, F.N 0⟫ := real_inner_self_pos.mpr hN0
  let m := min (⟪F.N 2, V012 x⟫ / (|⟪F.N 2, F.N 0⟫| + 1))
    (min ((-⟪F.N 3, V012 x⟫) / (|⟪F.N 3, F.N 0⟫| + 1))
    (min (⟪F.N 4, V012 x⟫ / (|⟪F.N 4, F.N 0⟫| + 1))
    (min (⟪F.N 6, V012 x⟫ / (|⟪F.N 6, F.N 0⟫| + 1))
         (⟪F.N 8, V012 x⟫ / (|⟪F.N 8, F.N 0⟫| + 1)))))
  have hm : 0 < m := lt_min (div_pos h2 (by positivity))
    (lt_min (div_pos (neg_pos.mpr h3) (by positivity))
    (lt_min (div_pos h4 (by positivity)) (lt_min (div_pos h6 (by positivity)) (div_pos h8 (by positivity)))))
  let ε := m / 2
  have hε : 0 < ε := half_pos hm
  have hε_le : ∀ (a : ℝ) (ha : 0 < a) (b : ℝ), ε ≤ a / (|b| + 1) → ε * |b| < a := by
    intro a ha b hle
    have h1 : ε * (|b| + 1) ≤ a := (le_div_iff₀ (by positivity : 0 < |b| + 1)).mp hle
    nlinarith
  let u := -V012 x - ε • F.N 0
  have h3u : 0 < ⟪F.N 3, u⟫ := by
    simp only [u, inner_sub_right, inner_neg_right, real_inner_smul_right]
    have hbd := hε_le _ (neg_pos.mpr h3) ⟪F.N 3, F.N 0⟫
      (le_trans (half_le_self hm.le) (le_trans (min_le_right _ _) (min_le_left _ _)))
    linarith [mul_le_mul_of_nonneg_left (le_abs_self ⟪F.N 3, F.N 0⟫) hε.le]
  have h0u : ⟪F.N 0, u⟫ < 0 := by
    simp only [u, inner_sub_right, inner_neg_right, real_inner_smul_right, h0V, neg_zero, zero_sub]
    linarith [mul_pos hε hN0pos]
  have h2u : ⟪F.N 2, u⟫ < 0 := by
    simp only [u, inner_sub_right, inner_neg_right, real_inner_smul_right]
    have hbd := hε_le _ h2 ⟪F.N 2, F.N 0⟫ (le_trans (half_le_self hm.le) (min_le_left _ _))
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs ⟪F.N 2, F.N 0⟫) hε.le]
  have h4u : ⟪F.N 4, u⟫ < 0 := by
    simp only [u, inner_sub_right, inner_neg_right, real_inner_smul_right]
    have hbd := hε_le _ h4 ⟪F.N 4, F.N 0⟫
      (le_trans (half_le_self hm.le) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs ⟪F.N 4, F.N 0⟫) hε.le]
  have h6u : ⟪F.N 6, u⟫ < 0 := by
    simp only [u, inner_sub_right, inner_neg_right, real_inner_smul_right]
    have hbd := hε_le _ h6 ⟪F.N 6, F.N 0⟫
      (le_trans (half_le_self hm.le) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs ⟪F.N 6, F.N 0⟫) hε.le]
  have h8u : ⟪F.N 8, u⟫ < 0 := by
    simp only [u, inner_sub_right, inner_neg_right, real_inner_smul_right]
    have hbd := hε_le _ h8 ⟪F.N 8, F.N 0⟫
      (le_trans (half_le_self hm.le) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))))
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs ⟪F.N 8, F.N 0⟫) hε.le]
  refine hFac ⟨3, u, h3u, ?_⟩
  intro q hq
  fin_cases q <;> simp_all [Minimality.T24.Z0.nb]

/-! ### 2. `det3` edge transport and `lcTriAny_of_v012_cyc` -/

private theorem det3_smul_right (a b c : ℝ³) (r : ℝ) :
    det3 a b (r • c) = r * det3 a b c := by
  simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring

private theorem det3_perp_identity (e nU nD v1 v2 : ℝ³)
    (hU : ⟪nU, e⟫ = 0) (hD : ⟪nD, e⟫ = 0) :
    ⟪e, e⟫ * (⟪nU, v1⟫ * ⟪nD, v2⟫ - ⟪nD, v1⟫ * ⟪nU, v2⟫) =
      det3 e nU nD * det3 e v1 v2 := by
  simp only [det3_expand, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_three] at hU hD ⊢
  linear_combination
    ((e.ofLp 0 * v2.ofLp 0 + e.ofLp 1 * v2.ofLp 1 + e.ofLp 2 * v2.ofLp 2) *
      (nU.ofLp 0 * v1.ofLp 0 + nU.ofLp 1 * v1.ofLp 1 + nU.ofLp 2 * v1.ofLp 2) -
     (e.ofLp 0 * v1.ofLp 0 + e.ofLp 1 * v1.ofLp 1 + e.ofLp 2 * v1.ofLp 2) *
      (nU.ofLp 0 * v2.ofLp 0 + nU.ofLp 1 * v2.ofLp 1 + nU.ofLp 2 * v2.ofLp 2)) * hD -
    ((e.ofLp 0 * v2.ofLp 0 + e.ofLp 1 * v2.ofLp 1 + e.ofLp 2 * v2.ofLp 2) *
      (nD.ofLp 0 * v1.ofLp 0 + nD.ofLp 1 * v1.ofLp 1 + nD.ofLp 2 * v1.ofLp 2) -
     (e.ofLp 0 * v1.ofLp 0 + e.ofLp 1 * v1.ofLp 1 + e.ofLp 2 * v1.ofLp 2) *
      (nD.ofLp 0 * v2.ofLp 0 + nD.ofLp 1 * v2.ofLp 1 + nD.ofLp 2 * v2.ofLp 2)) * hU

private theorem mul_pos_of_sq_mul_pos {a b : ℝ} (h : 0 < a ^ 2 * b) : 0 < b := by
  by_contra hb
  have : a ^ 2 * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) (not_lt.mp hb)
  linarith

private theorem det3_edge_same_sign' (e nU nD q1 q2 u : ℝ³)
    (he : e ≠ 0) (hUe : ⟪nU, e⟫ = 0) (hDe : ⟪nD, e⟫ = 0)
    (hUu : 0 < ⟪nU, u⟫) (hDu : ⟪nD, u⟫ < 0)
    (hq1U : ⟪nU, q1⟫ ≤ 0) (hq1D : ⟪nD, q1⟫ ≤ 0) (hq1 : ⟪nU, q1⟫ < 0 ∨ ⟪nD, q1⟫ < 0)
    (hq2U : ⟪nU, q2⟫ ≤ 0) (hq2D : ⟪nD, q2⟫ ≤ 0) (hq2 : ⟪nU, q2⟫ < 0 ∨ ⟪nD, q2⟫ < 0) :
    0 < det3 e q1 u * det3 e q2 u := by
  have hee : 0 < ⟪e, e⟫ := real_inner_self_pos.mpr he
  have pos1 : 0 < ⟪nU, q1⟫ * ⟪nD, u⟫ - ⟪nD, q1⟫ * ⟪nU, u⟫ := by
    rcases hq1 with h1 | h1
    · have := mul_pos_of_neg_of_neg h1 hDu
      have := mul_nonpos_of_nonpos_of_nonneg hq1D hUu.le
      linarith
    · have := mul_nonneg_of_nonpos_of_nonpos hq1U hDu.le
      have := mul_neg_of_neg_of_pos h1 hUu
      linarith
  have pos2 : 0 < ⟪nU, q2⟫ * ⟪nD, u⟫ - ⟪nD, q2⟫ * ⟪nU, u⟫ := by
    rcases hq2 with h2 | h2
    · have := mul_pos_of_neg_of_neg h2 hDu
      have := mul_nonpos_of_nonpos_of_nonneg hq2D hUu.le
      linarith
    · have := mul_nonneg_of_nonpos_of_nonpos hq2U hDu.le
      have := mul_neg_of_neg_of_pos h2 hUu
      linarith
  have id1 := det3_perp_identity e nU nD q1 u hUe hDe
  have id2 := det3_perp_identity e nU nD q2 u hUe hDe
  refine mul_pos_of_sq_mul_pos (a := det3 e nU nD) ?_
  have h12 : (det3 e nU nD * det3 e q1 u) * (det3 e nU nD * det3 e q2 u) =
      (det3 e nU nD) ^ 2 * (det3 e q1 u * det3 e q2 u) := by ring
  rw [← h12, ← id1, ← id2]
  exact mul_pos (mul_pos hee pos1) (mul_pos hee pos2)

private theorem isCyclicUnimodal_two {z : ZMod 2 → ℝ} (hinj : Function.Injective z) :
    IsCyclicUnimodal z := by
  refine ⟨hinj, Finset.card_eq_one.mpr ?_⟩
  rcases lt_or_gt_of_ne (fun h : z 0 = z 1 => absurd (hinj h) (by decide)) with h01 | h10
  · refine ⟨1, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          show z (1 - 1) < z 1 from h01, show z (1 + 1) < z 1 from h01⟩, ?_⟩⟩
    intro i hi
    rw [Finset.mem_filter] at hi
    fin_cases i
    · exact absurd hi.2.1 (by simp only [zero_sub]; exact not_lt_of_gt h01)
    · rfl
  · refine ⟨0, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          show z (0 - 1) < z 0 from h10, show z (0 + 1) < z 0 from h10⟩, ?_⟩⟩
    intro i hi
    rw [Finset.mem_filter] at hi
    fin_cases i
    · rfl
    · exact absurd hi.2.1 (by simp only [show (1 : ZMod 2) - 1 = 0 from rfl]; exact not_lt_of_gt h10)

private def AltQuad' (a b c d : ℝ) : Prop :=
  (a < b ∧ c < b ∧ c < d ∧ a < d) ∨ (b < a ∧ b < c ∧ d < c ∧ d < a)

private theorem isCyclicUnimodal_four_of_no_alt {z : ZMod 4 → ℝ} (hinj : Function.Injective z)
    (hno : ¬ AltQuad' (z 0) (z 1) (z 2) (z 3)) :
    IsCyclicUnimodal z := by
  refine ⟨hinj, Finset.card_eq_one.mpr ?_⟩
  obtain ⟨imax, -, himax⟩ := Finset.univ.exists_max_image z Finset.univ_nonempty
  have hpeak : ∀ i : ZMod 4, (∀ j, z j ≤ z i) → z (i - 1) < z i ∧ z (i + 1) < z i := by
    intro i hi
    exact ⟨lt_of_le_of_ne (hi (i - 1)) (fun h => absurd (hinj h) (fun h' =>
             absurd (show (1 : ZMod 4) = 0 by linear_combination -h') (by decide))),
           lt_of_le_of_ne (hi (i + 1)) (fun h => absurd (hinj h) (fun h' =>
             absurd (show (1 : ZMod 4) = 0 by linear_combination h') (by decide)))⟩
  have himax' : ∀ j, z j ≤ z imax := fun j => himax j (Finset.mem_univ j)
  refine ⟨imax, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpeak imax himax'⟩, ?_⟩⟩
  intro j hj
  rw [Finset.mem_filter] at hj
  rcases hj with ⟨-, hj1, hj2⟩
  by_contra hne
  have hpk := hpeak imax himax'
  have hi_cases : imax = 0 ∨ imax = 1 ∨ imax = 2 ∨ imax = 3 := by
    fin_cases imax <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
    fin_cases j <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))
  have h0m : (0 - 1 : ZMod 4) = 3 := by decide
  have h0p : (0 + 1 : ZMod 4) = 1 := by decide
  have h1m : (1 - 1 : ZMod 4) = 0 := by decide
  have h1p : (1 + 1 : ZMod 4) = 2 := by decide
  have h2m : (2 - 1 : ZMod 4) = 1 := by decide
  have h2p : (2 + 1 : ZMod 4) = 3 := by decide
  have h3m : (3 - 1 : ZMod 4) = 2 := by decide
  have h3p : (3 + 1 : ZMod 4) = 0 := by decide
  rcases hi_cases with rfl | rfl | rfl | rfl <;>
  rcases hj_cases with rfl | rfl | rfl | rfl
  all_goals
    first
    | exact absurd rfl hne
    | (exfalso
       simp only [h0m, h0p, h1m, h1p, h2m, h2p, h3m, h3p] at hj1 hj2 hpk
       first
       | linarith
       | (apply hno; left; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
       | (apply hno; right; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith))

private theorem isCyclicUnimodal_five_of_no_alt {z : ZMod 5 → ℝ} (hinj : Function.Injective z)
    (h0123 : ¬ AltQuad' (z 0) (z 1) (z 2) (z 3))
    (h0124 : ¬ AltQuad' (z 0) (z 1) (z 2) (z 4))
    (h0134 : ¬ AltQuad' (z 0) (z 1) (z 3) (z 4))
    (h0234 : ¬ AltQuad' (z 0) (z 2) (z 3) (z 4))
    (h1234 : ¬ AltQuad' (z 1) (z 2) (z 3) (z 4)) :
    IsCyclicUnimodal z := by
  refine ⟨hinj, Finset.card_eq_one.mpr ?_⟩
  obtain ⟨imax, -, himax⟩ := Finset.univ.exists_max_image z Finset.univ_nonempty
  have hpeak : ∀ i : ZMod 5, (∀ j, z j ≤ z i) → z (i - 1) < z i ∧ z (i + 1) < z i := by
    intro i hi
    exact ⟨lt_of_le_of_ne (hi (i - 1)) (fun h => absurd (hinj h) (fun h' =>
             absurd (show (1 : ZMod 5) = 0 by linear_combination -h') (by decide))),
           lt_of_le_of_ne (hi (i + 1)) (fun h => absurd (hinj h) (fun h' =>
             absurd (show (1 : ZMod 5) = 0 by linear_combination h') (by decide)))⟩
  have himax' : ∀ j, z j ≤ z imax := fun j => himax j (Finset.mem_univ j)
  have hlt : ∀ k : ZMod 5, k ≠ imax → z k < z imax :=
    fun k hk => lt_of_le_of_ne (himax' k) (fun h => hk (hinj h))
  refine ⟨imax, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpeak imax himax'⟩, ?_⟩⟩
  intro j hj
  rw [Finset.mem_filter] at hj
  rcases hj with ⟨-, hj1, hj2⟩
  by_contra hne
  have hpk := hpeak imax himax'
  have hi_cases : imax = 0 ∨ imax = 1 ∨ imax = 2 ∨ imax = 3 ∨ imax = 4 := by
    fin_cases imax <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
    fin_cases j <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have h0m : (0 - 1 : ZMod 5) = 4 := by decide
  have h0p : (0 + 1 : ZMod 5) = 1 := by decide
  have h1m : (1 - 1 : ZMod 5) = 0 := by decide
  have h1p : (1 + 1 : ZMod 5) = 2 := by decide
  have h2m : (2 - 1 : ZMod 5) = 1 := by decide
  have h2p : (2 + 1 : ZMod 5) = 3 := by decide
  have h3m : (3 - 1 : ZMod 5) = 2 := by decide
  have h3p : (3 + 1 : ZMod 5) = 4 := by decide
  have h4m : (4 - 1 : ZMod 5) = 3 := by decide
  have h4p : (4 + 1 : ZMod 5) = 0 := by decide
  rcases hi_cases with rfl | rfl | rfl | rfl | rfl <;>
  rcases hj_cases with rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | exact absurd rfl hne
    | (exfalso
       have hlt0 : ∀ k : ZMod 5, k ≠ _ → z k < z _ := hlt
       have hm0 := himax' 0; have hm1 := himax' 1; have hm2 := himax' 2; have hm3 := himax' 3; have hm4 := himax' 4
       have hlt_a := fun hk => hlt 0 hk
       have hlt_b := fun hk => hlt 1 hk
       have hlt_c := fun hk => hlt 2 hk
       have hlt_d := fun hk => hlt 3 hk
       have hlt_e := fun hk => hlt 4 hk
       try have ha' := hlt_a (by decide)
       try have hb' := hlt_b (by decide)
       try have hc' := hlt_c (by decide)
       try have hd' := hlt_d (by decide)
       try have he' := hlt_e (by decide)
       simp only [h0m, h0p, h1m, h1p, h2m, h2p, h3m, h3p, h4m, h4p] at hj1 hj2 hpk
       first
       | linarith
       | (apply h0123; left; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
       | (apply h0123; right; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
       | (apply h0124; left; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
       | (apply h0124; right; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
       | (apply h0134; left; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
       | (apply h0134; right; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
       | (apply h0234; left; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
       | (apply h0234; right; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
       | (apply h1234; left; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
       | (apply h1234; right; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith))

private theorem det3_edge_same_sign_of_cyc {N : ℕ} (hN : 2 ≤ N) {x : Fin 7 → ℝ³}
    (F : S0xFac 9 s0x_S24 x)
    {c : ZMod (N + 1) → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V012 x⟫)
    (hD : ∀ t ∈ Dn, t ≠ 0 → ⟪F.N t, V012 x⟫ < 0)
    (i : ZMod (N + 1)) (hi0 : ∀ t ∈ Dn, c i ∈ s0x_S24 t → c (i + 1) ∈ s0x_S24 t → t ≠ 0)
    (q1 q2 : Fin 7) (hq1a : q1 ≠ c i) (hq1b : q1 ≠ c (i + 1))
    (hq2a : q2 ≠ c i) (hq2b : q2 ≠ c (i + 1)) :
    0 < det3 (x (c (i + 1)) - x (c i)) (x q1 - x (c i)) (V012 x) *
        det3 (x (c (i + 1)) - x (c i)) (x q2 - x (c i)) (V012 x) := by
  haveI : NeZero (N + 1) := ⟨Nat.succ_ne_zero N⟩
  obtain ⟨tU, htU, tD, htD, hciU, hciD, hci1U, hci1D, hsep⟩ := hcyc i
  have htD0 : tD ≠ 0 := hi0 tD htD hciD hci1D
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h10 : (1 : ZMod (N + 1)) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    have h1 : (1 : ZMod (N + 1)) = ((1 : ℕ) : ZMod (N + 1)) := by norm_num
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval
    exact one_ne_zero hval
  have hne : x (c (i + 1)) - x (c i) ≠ 0 :=
    sub_ne_zero.mpr (fun h => h10 (by simpa [add_eq_left] using hc (hx h)))
  have hUe : ⟪F.N tU, x (c (i + 1)) - x (c i)⟫ = 0 := by
    rw [F.inner_sub, F.zero tU _ hci1U, F.zero tU _ hciU, sub_self]
  have hDe : ⟪F.N tD, x (c (i + 1)) - x (c i)⟫ = 0 := by
    rw [F.inner_sub, F.zero tD _ hci1D, F.zero tD _ hciD, sub_self]
  have hq_le : ∀ q, ⟪F.N tU, x q - x (c i)⟫ ≤ 0 ∧ ⟪F.N tD, x q - x (c i)⟫ ≤ 0 := by
    intro q
    constructor
    · rw [F.inner_sub, F.zero tU _ hciU, sub_zero]
      by_cases h : q ∈ s0x_S24 tU
      · rw [F.zero tU q h]
      · exact (F.neg tU q h).le
    · rw [F.inner_sub, F.zero tD _ hciD, sub_zero]
      by_cases h : q ∈ s0x_S24 tD
      · rw [F.zero tD q h]
      · exact (F.neg tD q h).le
  have hq_lt : ∀ q, q ≠ c i → q ≠ c (i + 1) →
      ⟪F.N tU, x q - x (c i)⟫ < 0 ∨ ⟪F.N tD, x q - x (c i)⟫ < 0 := by
    intro q hqa hqb
    rcases hsep q hqa hqb with h | h
    · exact Or.inl (by rw [F.inner_sub, F.zero tU _ hciU, sub_zero]; exact F.neg tU q h)
    · exact Or.inr (by rw [F.inner_sub, F.zero tD _ hciD, sub_zero]; exact F.neg tD q h)
  exact det3_edge_same_sign' (x (c (i + 1)) - x (c i)) (F.N tU) (F.N tD)
    (x q1 - x (c i)) (x q2 - x (c i)) (V012 x)
    hne hUe hDe (hU tU htU) (hD tD htD htD0)
    (hq_le q1).1 (hq_le q1).2 (hq_lt q1 hq1a hq1b)
    (hq_le q2).1 (hq_le q2).2 (hq_lt q2 hq2a hq2b)

private theorem footVec_021_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hM : 0 < M22_012 x) :
    let m := footVec (x 0) (x 2) (x 1)
    m = (⟪m, m⟫ / M22_012 x) • V012 x ∧ m ≠ 0 ∧ 0 < ⟪m, m⟫ / M22_012 x := by
  have hMne := hM.ne'
  have hVeq := V012_eq x
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h02ne_pt : x 0 ≠ x 2 := fun h => absurd (hx h) (by decide)
  have h20ne : x 2 - x 0 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hx h) (by decide))
  have h01 : ⟪x 0 - x 1, V012 x⟫ = M22_012 x := by
    have h0 := (h012_026 F hMne).1
    rw [h012_eq_def, div_eq_iff hMne] at h0
    linarith
  have h21 : ⟪x 2 - x 1, V012 x⟫ = M22_012 x := by
    have h2 := (h012_026 F hMne).2.1
    rw [h012_eq_def, div_eq_iff hMne] at h2
    linarith
  have h02V : ⟪x 2 - x 0, V012 x⟫ = 0 := by
    rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) from by abel, inner_sub_left, h21, h01, sub_self]
  let m := footVec (x 0) (x 2) (x 1)
  have hm_perp02 : ⟪x 2 - x 0, m⟫ = 0 := by
    rw [show x 2 - x 0 = -(x 0 - x 2) from by abel, inner_neg_left, neg_eq_zero, inner_sub_left, sub_eq_zero]
    exact footVec_tie h02ne_pt
  have hm_01 : ⟪x 0 - x 1, m⟫ = ⟪m, m⟫ := by
    have hm_sub : x 0 - x 1 = m + footLam (x 0) (x 2) (x 1) • (x 0 - x 2) := by
      have hfe := footVec_eq (x 0) (x 2) (x 1)
      change m = (x 0 - x 1) - footLam (x 0) (x 2) (x 1) • (x 0 - x 2) at hfe
      rw [hfe]; abel
    have h02m : ⟪x 0 - x 2, m⟫ = 0 := by
      rw [show x 0 - x 2 = -(x 2 - x 0) from by abel, inner_neg_left, hm_perp02, neg_zero]
    rw [hm_sub, inner_add_left, real_inner_smul_left, h02m, mul_zero, add_zero]
  have hm_eq : m = (⟪m, m⟫ / M22_012 x) • V012 x := by
    let κ := ⟪m, m⟫ / M22_012 x
    let w := m - κ • V012 x
    have hw_02 : ⟪x 2 - x 0, w⟫ = 0 := by
      simp only [w, inner_sub_right, real_inner_smul_right, hm_perp02, h02V, mul_zero, sub_zero]
    have hw_01 : ⟪x 0 - x 1, w⟫ = 0 := by
      simp only [w, inner_sub_right, real_inner_smul_right, hm_01, h01, κ]
      field_simp [hMne]; ring
    have hw_V : ⟪V012 x, w⟫ = 0 := by
      have h21w : ⟪x 2 - x 1, w⟫ = 0 := by
        rw [show x 2 - x 1 = (x 2 - x 0) + (x 0 - x 1) from by abel, inner_add_left, hw_02, hw_01, add_zero]
      rw [hVeq, inner_add_left, real_inner_smul_left, real_inner_smul_left, hw_01, h21w]
      ring
    have hw_m : ⟪m, w⟫ = 0 := by
      have hfe := footVec_eq (x 0) (x 2) (x 1)
      change m = (x 0 - x 1) - footLam (x 0) (x 2) (x 1) • (x 0 - x 2) at hfe
      have h02w : ⟪x 0 - x 2, w⟫ = 0 := by
        rw [show x 0 - x 2 = -(x 2 - x 0) from by abel, inner_neg_left, hw_02, neg_zero]
      rw [hfe, inner_sub_left, real_inner_smul_left, hw_01, h02w, mul_zero, sub_zero]
    have hw0 : ⟪w, w⟫ = 0 := by
      rw [show w = m - κ • V012 x from rfl, inner_sub_left, real_inner_smul_left, hw_V, hw_m, mul_zero, sub_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hw0)
  have hm0 : m ≠ 0 := by
    intro h0
    have : ∃ c : ℝ, x 0 - x 1 = c • (x 0 - x 2) := by
      have hfe := footVec_eq (x 0) (x 2) (x 1)
      change m = (x 0 - x 1) - footLam (x 0) (x 2) (x 1) • (x 0 - x 2) at hfe
      rw [h0] at hfe
      exact ⟨footLam (x 0) (x 2) (x 1), sub_eq_zero.mp hfe.symm⟩
    obtain ⟨c, hc⟩ := this
    have h1 := congrArg (fun v => ⟪v, V012 x⟫) hc
    have h02V' : ⟪x 0 - x 2, V012 x⟫ = 0 := by
      rw [show x 0 - x 2 = -(x 2 - x 0) from by abel, inner_neg_left, h02V, neg_zero]
    simp only [real_inner_smul_left, h02V', mul_zero] at h1
    linarith
  exact ⟨hm_eq, hm0, div_pos (real_inner_self_pos.mpr hm0) hM⟩

private theorem inner_m_lt_iff {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hM : 0 < M22_012 x) (u v : Fin 7) :
    ⟪x u, footVec (x 0) (x 2) (x 1)⟫ < ⟪x v, footVec (x 0) (x 2) (x 1)⟫ ↔ h012 x u < h012 x v := by
  obtain ⟨hm_eq, _, hκ⟩ := footVec_021_eq F hM
  have hm_lt : ⟪x u, footVec (x 0) (x 2) (x 1)⟫ < ⟪x v, footVec (x 0) (x 2) (x 1)⟫ ↔
      ⟪x u, V012 x⟫ < ⟪x v, V012 x⟫ := by
    rw [hm_eq, real_inner_smul_right, real_inner_smul_right]
    constructor <;> intro h <;> nlinarith
  rw [hm_lt, h012_eq_def, h012_eq_def, div_lt_div_iff_of_pos_right hM]
  simp only [inner_sub_left]; constructor <;> intro h <;> linarith

private theorem inner_m_eq_iff {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hM : 0 < M22_012 x) (u v : Fin 7) :
    ⟪x u, footVec (x 0) (x 2) (x 1)⟫ = ⟪x v, footVec (x 0) (x 2) (x 1)⟫ ↔ h012 x u = h012 x v := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact absurd ((inner_m_lt_iff F hM u v).mpr h1) (by rw [h]; exact lt_irrefl _)
    · exact absurd ((inner_m_lt_iff F hM v u).mpr h1) (by rw [h]; exact lt_irrefl _)
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact absurd ((inner_m_lt_iff F hM u v).mp h1) (by rw [h]; exact lt_irrefl _)
    · exact absurd ((inner_m_lt_iff F hM v u).mp h1) (by rw [h]; exact lt_irrefl _)

private theorem lcTriAny_of_v012_cyc {N : ℕ} (hN : 2 ≤ N) [NeZero N]
    {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hM : 0 < M22_012 x)
    {c : ZMod (N + 1) → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 0) (hc1 : c 1 = 2) (hc_no1 : ∀ i, c i ≠ 1)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V012 x⟫)
    (hD : ∀ t ∈ Dn, t ≠ 0 → ⟪F.N t, V012 x⟫ < 0)
    (h0V : ⟪F.N 0, V012 x⟫ = 0)
    (hUni : IsCyclicUnimodal (skipAt (m := N) (fun i => ⟪x (c i), footVec (x 0) (x 2) (x 1)⟫) 0)) :
    LCTriAny F := by
  haveI : NeZero (N + 1) := ⟨Nat.succ_ne_zero N⟩
  refine lcTriAny_of_012_02 F ?_
  obtain ⟨hm_eq, hm0, hκ⟩ := footVec_021_eq F hM
  let m := footVec (x 0) (x 2) (x 1)
  have hMne := hM.ne'
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h10 : (1 : ZMod (N + 1)) ≠ 0 := by
    intro h; have hval := congrArg ZMod.val h
    have h1 : (1 : ZMod (N + 1)) = ((1 : ℕ) : ZMod (N + 1)) := by norm_num
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval; exact one_ne_zero hval
  have h20 : (2 : ZMod (N + 1)) ≠ 0 := by
    intro h; have hval := congrArg ZMod.val h
    have h2 : (2 : ZMod (N + 1)) = ((2 : ℕ) : ZMod (N + 1)) := by norm_num
    rw [h2, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval; exact two_ne_zero hval
  have h21 : (2 : ZMod (N + 1)) ≠ 1 := by
    intro h; exact h10 (by linear_combination h)
  have hi0 : ∀ i : ZMod (N + 1), i ≠ 0 → ∀ t ∈ Dn, c i ∈ s0x_S24 t → c (i + 1) ∈ s0x_S24 t → t ≠ 0 := by
    intro i hi t _ hci hci1 ht0
    subst ht0
    change c i ∈ ({0, 1, 2} : Finset (Fin 7)) at hci
    change c (i + 1) ∈ ({0, 1, 2} : Finset (Fin 7)) at hci1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hci hci1
    rcases hci with h0 | h1 | h2
    · exact hi (hc (h0.trans hc0.symm))
    · exact hc_no1 i h1
    · have hi1 : i = 1 := hc (h2.trans hc1.symm)
      subst hi1
      have h12' : (1 : ZMod (N + 1)) + 1 = 2 := by ring
      rw [h12'] at hci1
      rcases hci1 with h0' | h1' | h2'
      · exact h20 (hc (h0'.trans hc0.symm))
      · exact hc_no1 2 h1'
      · exact h21 (hc (h2'.trans hc1.symm))
  have hN0 : F.N 0 ≠ 0 := by
    intro h0
    have hsub := F.inner_sub 0 6 0
    rw [h0, inner_zero_left] at hsub
    linarith [F.neg 0 6 (by decide), F.zero 0 0 (by decide)]
  have hVeq := V012_eq x
  have h20ne : x 2 - x 0 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hx h) (by decide))
  have h01 : ⟪x 0 - x 1, V012 x⟫ = M22_012 x := by
    have h0 := (h012_026 F hMne).1
    rw [h012_eq_def, div_eq_iff hMne] at h0; linarith
  have h21' : ⟪x 2 - x 1, V012 x⟫ = M22_012 x := by
    have h2 := (h012_026 F hMne).2.1
    rw [h012_eq_def, div_eq_iff hMne] at h2; linarith
  have h02V : ⟪x 2 - x 0, V012 x⟫ = 0 := by
    rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) from by abel, inner_sub_left, h21', h01, sub_self]
  have h10V : ⟪x 1 - x 0, V012 x⟫ = -M22_012 x := by
    rw [show x 1 - x 0 = -(x 0 - x 1) from by abel, inner_neg_left, h01]
  -- Choose `s ∈ {1, -1}` for `hF`
  have hs_ne : det3 (x 2 - x 0) (x 1 - x 0) (F.N 0) ≠ 0 := by
    intro h0
    have h2 := det3_perp_identity (x 2 - x 0) (F.N 0) (V012 x) (x 1 - x 0) (F.N 0)
      (by rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 0 (by decide), sub_self])
      (by rw [real_inner_comm]; exact h02V)
    rw [h0, mul_zero] at h2
    have h10N0 : ⟪F.N 0, x 1 - x 0⟫ = 0 := by
      rw [F.inner_sub, F.zero 0 1 (by decide), F.zero 0 0 (by decide), sub_self]
    have h10V' : ⟪V012 x, x 1 - x 0⟫ = -M22_012 x := by rw [real_inner_comm]; exact h10V
    rw [h10N0, zero_mul, h10V', zero_sub] at h2
    have hpos : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ * (M22_012 x * ⟪F.N 0, F.N 0⟫) :=
      mul_pos (real_inner_self_pos.mpr h20ne) (mul_pos hM (real_inner_self_pos.mpr hN0))
    linarith
  let s : ℝ := if 0 < det3 (x 2 - x 0) (x 1 - x 0) (F.N 0) then 1 else -1
  have hs_pos : 0 < s * det3 (x 2 - x 0) (x 1 - x 0) (F.N 0) := by
    by_cases h : 0 < det3 (x 2 - x 0) (x 1 - x 0) (F.N 0)
    · simp [s, h]
    · simp [s, h]; exact lt_of_le_of_ne (not_lt.mp h) hs_ne
  -- Choose `σ ∈ {1, -1}` from `det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m`
  have hc2_0 : c 2 ∉ s0x_S24 0 := by
    change c 2 ∉ ({0, 1, 2} : Finset (Fin 7))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => h20 (hc (h.trans hc0.symm)), hc_no1 2, fun h => h21 (hc (h.trans hc1.symm))⟩
  have hVne : V012 x ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at h10V; linarith [hM]
  have hc20_det_ne : det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V012 x) ≠ 0 := by
    intro h0
    have hid := det3_perp_identity (x 2 - x 0) (F.N 0) (V012 x) (x (c 2) - x 0) (V012 x)
      (by rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 0 (by decide), sub_self])
      (by rw [real_inner_comm]; exact h02V)
    have hN0_c2 : ⟪F.N 0, x (c 2) - x 0⟫ < 0 := by
      rw [F.inner_sub, F.zero 0 0 (by decide), sub_zero]; exact F.neg 0 _ hc2_0
    have heq : det3 (x 2 - x 0) (x (c 2) - x 0) (V012 x) =
        det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V012 x) := by
      rw [hc0, hc1]; simp only [det3_expand, PiLp.sub_apply]; ring
    rw [heq, h0, mul_zero, h0V, mul_zero, sub_zero] at hid
    have hneg : ⟪x 2 - x 0, x 2 - x 0⟫ * (⟪F.N 0, x (c 2) - x 0⟫ * ⟪V012 x, V012 x⟫) < 0 :=
      mul_neg_of_pos_of_neg (real_inner_self_pos.mpr h20ne)
        (mul_neg_of_neg_of_pos hN0_c2 (real_inner_self_pos.mpr hVne))
    linarith
  have hc20_m_ne : det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m ≠ 0 := by
    have e : det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m =
        (⟪m, m⟫ / M22_012 x) * det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V012 x) := by
      dsimp only [m]; conv_lhs => rw [hm_eq, det3_smul_right]
    rw [e]; exact mul_ne_zero hκ.ne' hc20_det_ne
  let σ : ℝ := if 0 < det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by
    by_cases h : 0 < det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m <;> simp [σ, h]
  have hσ_pos : 0 < σ * det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m := by
    by_cases h : 0 < det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m
    · simp [σ, h]
    · simp [σ, h]; exact lt_of_le_of_ne (not_lt.mp h) hc20_m_ne
  refine ⟨N, inferInstance, c, σ, s, hN, hσ, hc0, hc1, ?_, ?_, ?_, hUni⟩
  · -- `hdir : 0 < σ * det3 (F.N 0) (x 2 - x 0) m`
    have hid := det3_perp_identity (x 2 - x 0) (F.N 0) (V012 x) (x (c 2) - x 0) (V012 x)
      (by rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 0 (by decide), sub_self])
      (by rw [real_inner_comm]; exact h02V)
    have hN0_c2 : ⟪F.N 0, x (c 2) - x 0⟫ < 0 := by
      rw [F.inner_sub, F.zero 0 0 (by decide), sub_zero]; exact F.neg 0 _ hc2_0
    rw [h0V, mul_zero, sub_zero] at hid
    have hlhs : ⟪x 2 - x 0, x 2 - x 0⟫ * (⟪F.N 0, x (c 2) - x 0⟫ * ⟪V012 x, V012 x⟫) < 0 :=
      mul_neg_of_pos_of_neg (real_inner_self_pos.mpr h20ne)
        (mul_neg_of_neg_of_pos hN0_c2 (real_inner_self_pos.mpr hVne))
    have hrhs : det3 (x 2 - x 0) (F.N 0) (V012 x) * det3 (x 2 - x 0) (x (c 2) - x 0) (V012 x) =
        -(det3 (F.N 0) (x 2 - x 0) (V012 x) * det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V012 x)) := by
      rw [hc0, hc1]; simp only [det3_expand, PiLp.sub_apply]; ring
    have hsame_V : 0 < det3 (F.N 0) (x 2 - x 0) (V012 x) *
        det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V012 x) := by linarith
    have hsame_m : 0 < det3 (F.N 0) (x 2 - x 0) m *
        det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m := by
      have e1 : det3 (F.N 0) (x 2 - x 0) m =
          (⟪m, m⟫ / M22_012 x) * det3 (F.N 0) (x 2 - x 0) (V012 x) := by
        dsimp only [m]; conv_lhs => rw [hm_eq, det3_smul_right]
      have e2 : det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m =
          (⟪m, m⟫ / M22_012 x) * det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V012 x) := by
        dsimp only [m]; conv_lhs => rw [hm_eq, det3_smul_right]
      rw [e1, e2]
      have : ((⟪m, m⟫ / M22_012 x) * det3 (F.N 0) (x 2 - x 0) (V012 x)) *
          ((⟪m, m⟫ / M22_012 x) * det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V012 x)) =
          (⟪m, m⟫ / M22_012 x) ^ 2 * (det3 (F.N 0) (x 2 - x 0) (V012 x) *
            det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V012 x)) := by ring
      rw [this]; exact mul_pos (pow_pos hκ 2) hsame_V
    refine mul_pos_of_sq_mul_pos (a := det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m) ?_
    nlinarith [mul_pos hσ_pos hsame_m,
      show (σ * det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m) *
          (det3 (F.N 0) (x 2 - x 0) m * det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m) =
        (det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m) ^ 2 * (σ * det3 (F.N 0) (x 2 - x 0) m) from by ring]
  · -- `hF`
    intro q hq hq0 hq2
    change q ∈ ({0, 1, 2} : Finset (Fin 7)) at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact absurd rfl hq0
    · exact hs_pos
    · exact absurd rfl hq2
  · -- `hR`: propagate `σ` from `i = 1` to `1, ..., N`
    have hstep : ∀ i : ZMod (N + 1), i ≠ 0 →
        0 < σ * det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) m →
        ∀ q : Fin 7, x q ≠ x (c i) → x q ≠ x (c (i + 1)) →
          0 < σ * det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) m := by
      intro i hi hbase q hq1 hq2
      have hqi : q ≠ c i := fun h => hq1 (by rw [h])
      have hqi1 : q ≠ c (i + 1) := fun h => hq2 (by rw [h])
      have him1 : c (i - 1) ≠ c i := fun h => h10 (by have := hc h; linear_combination -this)
      have him1' : c (i - 1) ≠ c (i + 1) := fun h => h20 (by have := hc h; linear_combination -this)
      have hsame_V := det3_edge_same_sign_of_cyc hN F hc hcyc hU hD i (hi0 i hi)
        q (c (i - 1)) hqi hqi1 him1 him1'
      have hsame_m : 0 < det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) m *
          det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) m := by
        have e1 : det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) m =
            (⟪m, m⟫ / M22_012 x) * det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (V012 x) := by
          dsimp only [m]; conv_lhs => rw [hm_eq, det3_smul_right]
        have e2 : det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) m =
            (⟪m, m⟫ / M22_012 x) * det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) (V012 x) := by
          dsimp only [m]; conv_lhs => rw [hm_eq, det3_smul_right]
        rw [e1, e2]
        have : ((⟪m, m⟫ / M22_012 x) * det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (V012 x)) *
            ((⟪m, m⟫ / M22_012 x) * det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) (V012 x)) =
            (⟪m, m⟫ / M22_012 x) ^ 2 * (det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (V012 x) *
              det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) (V012 x)) := by ring
        rw [this]; exact mul_pos (pow_pos hκ 2) hsame_V
      have hne0 : det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) m ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hbase; exact lt_irrefl _ hbase
      exact mul_pos_of_sq_mul_pos (a := det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) m)
        (by nlinarith [mul_pos hbase hsame_m,
          show (σ * det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) m) *
              (det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) m *
                det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) m) =
            (det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) m) ^ 2 *
              (σ * det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) m) from by ring])
    have hnat : ∀ n : ℕ, 1 ≤ n → n ≤ N →
        0 < σ * det3 (x (c ((n : ZMod (N + 1)) + 1)) - x (c (n : ZMod (N + 1))))
          (x (c ((n : ZMod (N + 1)) - 1)) - x (c (n : ZMod (N + 1)))) m := by
      intro n hn1 hnN
      induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0
          simp only [Nat.cast_zero, zero_add, zero_sub, Nat.cast_one,
            show (1 : ZMod (N + 1)) + 1 = 2 from by ring,
            show (1 : ZMod (N + 1)) - 1 = 0 from by ring]
          exact hσ_pos
        · have hk1 : 1 ≤ k := by omega
          have hkN : k ≤ N := by omega
          have ihk := ih hk1 hkN
          have hk_ne : (k : ZMod (N + 1)) ≠ 0 := by
            intro h
            have hval := congrArg ZMod.val h
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval
            exact hk0 hval
          have hk2_ne_k : x (c ((k : ZMod (N + 1)) + 2)) ≠ x (c (k : ZMod (N + 1))) :=
            fun h => h20 (by have := hc (hx h); linear_combination this)
          have hk2_ne_k1 : x (c ((k : ZMod (N + 1)) + 2)) ≠ x (c ((k : ZMod (N + 1)) + 1)) :=
            fun h => h10 (by have := hc (hx h); linear_combination this)
          have hnxt := hstep (k : ZMod (N + 1)) hk_ne ihk (c ((k : ZMod (N + 1)) + 2)) hk2_ne_k hk2_ne_k1
          have heq_det : det3 (x (c ((k : ZMod (N + 1)) + 1)) - x (c (k : ZMod (N + 1))))
              (x (c ((k : ZMod (N + 1)) + 2)) - x (c (k : ZMod (N + 1)))) m =
              det3 (x (c (((k + 1 : ℕ) : ZMod (N + 1)) + 1)) - x (c ((k + 1 : ℕ) : ZMod (N + 1))))
                (x (c (((k + 1 : ℕ) : ZMod (N + 1)) - 1)) - x (c ((k + 1 : ℕ) : ZMod (N + 1)))) m := by
            simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
            rw [show (k : ZMod (N + 1)) + 1 + 1 = (k : ZMod (N + 1)) + 2 from by ring]
            simp only [det3_expand, PiLp.sub_apply]; ring
          rwa [← heq_det]
    intro i hi q hq1 hq2
    have hval1 : 1 ≤ i.val := by
      by_contra h
      have h0 : i.val = 0 := by omega
      exact hi (by rw [← ZMod.natCast_zmod_val i, h0, Nat.cast_zero])
    have hvalN : i.val ≤ N := Nat.le_of_lt_succ (ZMod.val_lt i)
    have hbase := hnat i.val hval1 hvalN
    rw [ZMod.natCast_zmod_val] at hbase
    exact hstep i hi hbase q hq1 hq2

/-! ### 3. `m31TriRupert_proof`, `v012PatternBridgeCore'`, and `headSelf2_of_7` -/

private def c026'' : ZMod 3 → Fin 7 := ![0, 2, 6]
private theorem inj_c026'' : Function.Injective c026'' := by decide
private theorem cyc_m31'' : S0xCycUD s0x_S24 c026'' {2, 3, 4, 6, 7, 8} {0, 1, 5} := by decide

/-- Proof of `m31` (`0-2-6` triangle via `LCRows F 0 0 2 1` with `N = 2`). -/
public theorem m31TriRupert_proof {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x)
    (h3 : 0 < ⟪F.N 3, V012 x⟫) (h4 : 0 < ⟪F.N 4, V012 x⟫)
    (h6 : 0 < ⟪F.N 6, V012 x⟫) (h7 : 0 < ⟪F.N 7, V012 x⟫)
    (h8 : 0 < ⟪F.N 8, V012 x⟫) : LCTriAny F := by
  obtain ⟨hA, hB, hM22, hmu⟩ := v012_pos_of_ob1 F hO
  have hMne : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact hM22.ne'
  have hMpos : 0 < M22_012 x := by rw [M22_012_eq]; exact hM22
  have hVeq := V012_eq x
  have h0V : ⟪F.N 0, V012 x⟫ = 0 := by
    rw [hVeq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub, F.zero 0 0 (by decide), F.zero 0 1 (by decide),
      F.inner_sub, F.zero 0 2 (by decide), F.zero 0 1 (by decide)]
    ring
  have h1V : ⟪F.N 1, V012 x⟫ < 0 := by
    rw [hVeq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub, F.zero 1 0 (by decide), F.zero 1 1 (by decide),
      F.inner_sub, F.zero 1 1 (by decide), sub_self, sub_zero, mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg hB (F.neg 1 2 (by decide))
  have h5V : ⟪F.N 5, V012 x⟫ < 0 := by
    rw [hVeq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub, F.zero 5 1 (by decide), sub_zero,
      F.inner_sub, F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_self, mul_zero, add_zero]
    exact mul_neg_of_pos_of_neg hA (F.neg 5 0 (by decide))
  have h26_lt : h012 x 6 < h012 x 2 := by
    obtain ⟨_, h2eq, h6eq⟩ := h012_026 F hMne
    rw [h2eq, h6eq, mu012_eq]; linarith
  refine lcTriAny_of_v012_cyc (N := 2) (by norm_num) F hMpos inj_c026'' cyc_m31'' rfl rfl
    (fun i => by fin_cases i <;> decide)
    (fun t ht => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hVeq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          F.inner_sub, F.zero 2 0 (by decide), zero_sub,
          F.inner_sub, F.zero 2 2 (by decide), zero_sub]
        have hneg := F.neg 2 1 (by decide)
        linarith [mul_neg_of_pos_of_neg hA hneg, mul_neg_of_pos_of_neg hB hneg]
      · exact h3
      · exact h4
      · exact h6
      · exact h7
      · exact h8)
    (fun t ht ht0 => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact absurd rfl ht0
      · exact h1V
      · exact h5V)
    h0V
    (isCyclicUnimodal_two (fun i j hij => by
      fin_cases i <;> fin_cases j <;> try rfl
      all_goals
        exfalso
        simp only [skipAt, Fin.succAbove, c026'', Fin.val_zero, Fin.val_one, Nat.cast_zero,
          Nat.cast_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons] at hij
        have h26m : ⟪x 6, footVec (x 0) (x 2) (x 1)⟫ < ⟪x 2, footVec (x 0) (x 2) (x 1)⟫ :=
          (inner_m_lt_iff F hMpos 6 2).mpr h26_lt
        rw [inner_m_eq_iff F hMpos] at hij
        first | exact h26_lt.ne hij | exact h26_lt.ne hij.symm))

private def c0234''   : ZMod 4 → Fin 7 := ![0, 2, 3, 4]
private def c0235''   : ZMod 4 → Fin 7 := ![0, 2, 3, 5]
private def c0236''   : ZMod 4 → Fin 7 := ![0, 2, 3, 6]
private def c0264''   : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
private def c02346''  : ZMod 5 → Fin 7 := ![0, 2, 3, 4, 6]
private def c02364''  : ZMod 5 → Fin 7 := ![0, 2, 3, 6, 4]
private def c02534''  : ZMod 5 → Fin 7 := ![0, 2, 5, 3, 4]
private def c02536''  : ZMod 5 → Fin 7 := ![0, 2, 5, 3, 6]
private def c02634''  : ZMod 5 → Fin 7 := ![0, 2, 6, 3, 4]
private def c02635''  : ZMod 5 → Fin 7 := ![0, 2, 6, 3, 5]
private def c025346'' : ZMod 6 → Fin 7 := ![0, 2, 5, 3, 4, 6]
private def c025364'' : ZMod 6 → Fin 7 := ![0, 2, 5, 3, 6, 4]
private def c026435'' : ZMod 6 → Fin 7 := ![0, 2, 6, 4, 3, 5]

private theorem inj_c0234''   : Function.Injective c0234''   := by decide
private theorem inj_c0235''   : Function.Injective c0235''   := by decide
private theorem inj_c0236''   : Function.Injective c0236''   := by decide
private theorem inj_c0264''   : Function.Injective c0264''   := by decide
private theorem inj_c02346''  : Function.Injective c02346''  := by decide
private theorem inj_c02364''  : Function.Injective c02364''  := by decide
private theorem inj_c02534''  : Function.Injective c02534''  := by decide
private theorem inj_c02536''  : Function.Injective c02536''  := by decide
private theorem inj_c02634''  : Function.Injective c02634''  := by decide
private theorem inj_c02635''  : Function.Injective c02635''  := by decide
private theorem inj_c025346'' : Function.Injective c025346'' := by decide
private theorem inj_c025364'' : Function.Injective c025364'' := by decide
private theorem inj_c026435'' : Function.Injective c026435'' := by decide

private theorem cyc_m1''  : S0xCycUD s0x_S24 c02534''  {2, 3}          {0, 1, 4, 5, 6, 7, 8} := by decide
private theorem cyc_m3''  : S0xCycUD s0x_S24 c025346'' {2, 3, 4}       {0, 1, 5, 6, 7, 8}    := by decide
private theorem cyc_m4''  : S0xCycUD s0x_S24 c0235''   {2, 6}          {0, 1, 3, 4, 5, 7, 8} := by decide
private theorem cyc_m5''  : S0xCycUD s0x_S24 c0234''   {2, 3, 6}       {0, 1, 4, 5, 7, 8}    := by decide
private theorem cyc_m7''  : S0xCycUD s0x_S24 c02346''  {2, 3, 4, 6}    {0, 1, 5, 7, 8}       := by decide
private theorem cyc_m12'' : S0xCycUD s0x_S24 c02635''  {2, 6, 7}       {0, 1, 3, 4, 5, 8}    := by decide
private theorem cyc_m13'' : S0xCycUD s0x_S24 c02634''  {2, 3, 6, 7}    {0, 1, 4, 5, 8}       := by decide
private theorem cyc_m17'' : S0xCycUD s0x_S24 c025364'' {2, 3, 8}       {0, 1, 4, 5, 6, 7}    := by decide
private theorem cyc_m19'' : S0xCycUD s0x_S24 c02536''  {2, 3, 4, 8}    {0, 1, 5, 6, 7}       := by decide
private theorem cyc_m21'' : S0xCycUD s0x_S24 c02364''  {2, 3, 6, 8}    {0, 1, 4, 5, 7}       := by decide
private theorem cyc_m23'' : S0xCycUD s0x_S24 c0236''   {2, 3, 4, 6, 8} {0, 1, 5, 7}          := by decide
private theorem cyc_m25'' : S0xCycUD s0x_S24 c0264''   {2, 3, 7, 8}    {0, 1, 4, 5, 6}       := by decide
private theorem cyc_m28'' : S0xCycUD s0x_S24 c026435'' {2, 6, 7, 8}    {0, 1, 3, 4, 5}       := by decide
private theorem cyc_m29'' : S0xCycUD s0x_S24 c0264''   {2, 3, 6, 7, 8} {0, 1, 4, 5}          := by decide

private theorem skipAt3_inj {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hM : 0 < M22_012 x)
    {c : ZMod 4 → Fin 7} (h12 : h012 x (c 1) ≠ h012 x (c 2))
    (h13 : h012 x (c 1) ≠ h012 x (c 3)) (h23 : h012 x (c 2) ≠ h012 x (c 3)) :
    Function.Injective (skipAt (m := 3) (fun i => ⟪x (c i), footVec (x 0) (x 2) (x 1)⟫) 0) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    simp only [skipAt, Fin.succAbove, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hij
    rw [inner_m_eq_iff F hM] at hij
    first | exact h12 hij | exact h12 hij.symm | exact h13 hij | exact h13 hij.symm
          | exact h23 hij | exact h23 hij.symm

private theorem skipAt4_inj {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hM : 0 < M22_012 x)
    {c : ZMod 5 → Fin 7}
    (hinj : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → h012 x (c i) ≠ h012 x (c j)) :
    Function.Injective (skipAt (m := 4) (fun i => ⟪x (c i), footVec (x 0) (x 2) (x 1)⟫) 0) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    simp only [skipAt, Fin.succAbove, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hij
    rw [inner_m_eq_iff F hM] at hij
    exact hinj _ _ (by decide) (by decide) (by decide) hij

private theorem skipAt5_inj {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hM : 0 < M22_012 x)
    {c : ZMod 6 → Fin 7}
    (hinj : ∀ i j : Fin 6, i ≠ 0 → j ≠ 0 → i ≠ j → h012 x (c i) ≠ h012 x (c j)) :
    Function.Injective (skipAt (m := 5) (fun i => ⟪x (c i), footVec (x 0) (x 2) (x 1)⟫) 0) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    simp only [skipAt, Fin.succAbove, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hij
    rw [inner_m_eq_iff F hM] at hij
    exact hinj _ _ (by decide) (by decide) (by decide) hij

private theorem not_altQuad_m {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hM : 0 < M22_012 x)
    {a b c d : Fin 7} (hno : ¬ AltQuad' (h012 x a) (h012 x b) (h012 x c) (h012 x d)) :
    ¬ AltQuad' ⟪x a, footVec (x 0) (x 2) (x 1)⟫ ⟪x b, footVec (x 0) (x 2) (x 1)⟫
               ⟪x c, footVec (x 0) (x 2) (x 1)⟫ ⟪x d, footVec (x 0) (x 2) (x 1)⟫ := by
  rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
  · rw [inner_m_lt_iff F hM] at h1 h2 h3 h4
    exact hno (Or.inl ⟨h1, h2, h3, h4⟩)
  · rw [inner_m_lt_iff F hM] at h1 h2 h3 h4
    exact hno (Or.inr ⟨h1, h2, h3, h4⟩)

private theorem altQuad_2564_imp_2364' {h2 h3 h4 h5 h6 s t : ℝ}
    (h2eq : h2 = 1) (h6le : h6 ≤ 0) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hL : h3 - h2 = s * (h4 - h2) + t * (h5 - h2))
    (h : AltQuad' h2 h5 h6 h4) :
    AltQuad' h2 h3 h6 h4 := by
  rcases h with ⟨h25, _, _, h24⟩ | ⟨h52, h56, h46, h42⟩
  · have h23 : h2 < h3 := by nlinarith
    exact Or.inl ⟨h23, by linarith, by linarith, h24⟩
  · have h36 : h3 < h6 := by
      have h6lt : h6 - 1 < 0 := by linarith
      have : s * (h4 - 1) + t * (h5 - 1) < (s + t) * (h6 - 1) := by nlinarith
      nlinarith
    exact Or.inr ⟨by linarith, h36, h46, h42⟩

private theorem not_facetCell_of_v012' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hfc : ¬ Minimality.T24.Z0.FacetCellF F) (t : Fin 9) (u : ℝ³)
    (ht : 0 < ⟪F.N t, u⟫) (hnb : ∀ s ∈ Minimality.T24.Z0.nb t, ⟪F.N s, u⟫ < 0) : False :=
  hfc ⟨t, u, ht, hnb⟩

private theorem run4_contra {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hMpos : 0 < M22_012 x) (hLT : ¬ LCTriAny F) (h0V : ⟪F.N 0, V012 x⟫ = 0)
    (hne23456 : ∀ a ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)),
      ∀ b ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), a ≠ b → h012 x a ≠ h012 x b)
    {c : ZMod 4 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 0) (hc1 : c 1 = 2) (hno1 : ∀ i, c i ≠ 1)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V012 x⟫)
    (hD : ∀ t ∈ Dn, t ≠ 0 → ⟪F.N t, V012 x⟫ < 0)
    (hmem : ∀ i : ZMod 4, i ≠ 0 → c i ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7))) :
    False := by
  apply hLT
  refine lcTriAny_of_v012_cyc (N := 3) (by norm_num) F hMpos hc hcyc hc0 hc1 hno1 hU hD h0V ?_
  refine isCyclicUnimodal_three _ (skipAt3_inj F hMpos
    (hne23456 _ (hmem 1 (by decide)) _ (hmem 2 (by decide)) (fun h => absurd (hc h) (by decide)))
    (hne23456 _ (hmem 1 (by decide)) _ (hmem 3 (by decide)) (fun h => absurd (hc h) (by decide)))
    (hne23456 _ (hmem 2 (by decide)) _ (hmem 3 (by decide)) (fun h => absurd (hc h) (by decide))))

private theorem run5_contra {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hMpos : 0 < M22_012 x) (hLT : ¬ LCTriAny F) (h0V : ⟪F.N 0, V012 x⟫ = 0)
    (hne23456 : ∀ a ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)),
      ∀ b ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), a ≠ b → h012 x a ≠ h012 x b)
    {c : ZMod 5 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 0) (hc1 : c 1 = 2) (hno1 : ∀ i, c i ≠ 1)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V012 x⟫)
    (hD : ∀ t ∈ Dn, t ≠ 0 → ⟪F.N t, V012 x⟫ < 0)
    (hmem : ∀ i : ZMod 5, i ≠ 0 → c i ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)))
    (hno : ¬ AltQuad' (h012 x (c 1)) (h012 x (c 2)) (h012 x (c 3)) (h012 x (c 4))) :
    False := by
  apply hLT
  refine lcTriAny_of_v012_cyc (N := 4) (by norm_num) F hMpos hc hcyc hc0 hc1 hno1 hU hD h0V ?_
  refine isCyclicUnimodal_four_of_no_alt
    (skipAt4_inj F hMpos fun i j hi hj hij =>
      hne23456 _ (hmem i (by fin_cases i <;> first | exact absurd rfl hi | (intro h'; exact absurd (congrArg (ZMod.val : ZMod 5 → ℕ) h') (by decide))))
               _ (hmem j (by fin_cases j <;> first | exact absurd rfl hj | (intro h'; exact absurd (congrArg (ZMod.val : ZMod 5 → ℕ) h') (by decide))))
        (fun h => absurd (hc h) (by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (intro h'; exact absurd (congrArg (ZMod.val : ZMod 5 → ℕ) h') (by decide))))) ?_
  change ¬ AltQuad' ⟪x (c 1), footVec (x 0) (x 2) (x 1)⟫ ⟪x (c 2), footVec (x 0) (x 2) (x 1)⟫
    ⟪x (c 3), footVec (x 0) (x 2) (x 1)⟫ ⟪x (c 4), footVec (x 0) (x 2) (x 1)⟫
  exact not_altQuad_m F hMpos hno

private theorem run6_contra {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hMpos : 0 < M22_012 x) (hLT : ¬ LCTriAny F) (h0V : ⟪F.N 0, V012 x⟫ = 0)
    (hne23456 : ∀ a ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)),
      ∀ b ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), a ≠ b → h012 x a ≠ h012 x b)
    {c : ZMod 6 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 0) (hc1 : c 1 = 2) (hno1 : ∀ i, c i ≠ 1)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V012 x⟫)
    (hD : ∀ t ∈ Dn, t ≠ 0 → ⟪F.N t, V012 x⟫ < 0)
    (hmem : ∀ i : ZMod 6, i ≠ 0 → c i ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)))
    (h1234 : ¬ AltQuad' (h012 x (c 1)) (h012 x (c 2)) (h012 x (c 3)) (h012 x (c 4)))
    (h1235 : ¬ AltQuad' (h012 x (c 1)) (h012 x (c 2)) (h012 x (c 3)) (h012 x (c 5)))
    (h1245 : ¬ AltQuad' (h012 x (c 1)) (h012 x (c 2)) (h012 x (c 4)) (h012 x (c 5)))
    (h1345 : ¬ AltQuad' (h012 x (c 1)) (h012 x (c 3)) (h012 x (c 4)) (h012 x (c 5)))
    (h2345 : ¬ AltQuad' (h012 x (c 2)) (h012 x (c 3)) (h012 x (c 4)) (h012 x (c 5))) :
    False := by
  apply hLT
  refine lcTriAny_of_v012_cyc (N := 5) (by norm_num) F hMpos hc hcyc hc0 hc1 hno1 hU hD h0V ?_
  refine isCyclicUnimodal_five_of_no_alt
    (skipAt5_inj F hMpos fun i j hi hj hij =>
      hne23456 _ (hmem i (by fin_cases i <;> first | exact absurd rfl hi | (intro h'; exact absurd (congrArg (ZMod.val : ZMod 6 → ℕ) h') (by decide))))
               _ (hmem j (by fin_cases j <;> first | exact absurd rfl hj | (intro h'; exact absurd (congrArg (ZMod.val : ZMod 6 → ℕ) h') (by decide))))
        (fun h => absurd (hc h) (by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (intro h'; exact absurd (congrArg (ZMod.val : ZMod 6 → ℕ) h') (by decide)))))
    (by change ¬ AltQuad' ⟪x (c 1), footVec (x 0) (x 2) (x 1)⟫ ⟪x (c 2), footVec (x 0) (x 2) (x 1)⟫ ⟪x (c 3), footVec (x 0) (x 2) (x 1)⟫ ⟪x (c 4), footVec (x 0) (x 2) (x 1)⟫; exact not_altQuad_m F hMpos h1234)
    (by change ¬ AltQuad' ⟪x (c 1), footVec (x 0) (x 2) (x 1)⟫ ⟪x (c 2), footVec (x 0) (x 2) (x 1)⟫ ⟪x (c 3), footVec (x 0) (x 2) (x 1)⟫ ⟪x (c 5), footVec (x 0) (x 2) (x 1)⟫; exact not_altQuad_m F hMpos h1235)
    (by change ¬ AltQuad' ⟪x (c 1), footVec (x 0) (x 2) (x 1)⟫ ⟪x (c 2), footVec (x 0) (x 2) (x 1)⟫ ⟪x (c 4), footVec (x 0) (x 2) (x 1)⟫ ⟪x (c 5), footVec (x 0) (x 2) (x 1)⟫; exact not_altQuad_m F hMpos h1245)
    (by change ¬ AltQuad' ⟪x (c 1), footVec (x 0) (x 2) (x 1)⟫ ⟪x (c 3), footVec (x 0) (x 2) (x 1)⟫ ⟪x (c 4), footVec (x 0) (x 2) (x 1)⟫ ⟪x (c 5), footVec (x 0) (x 2) (x 1)⟫; exact not_altQuad_m F hMpos h1345)
    (by change ¬ AltQuad' ⟪x (c 2), footVec (x 0) (x 2) (x 1)⟫ ⟪x (c 3), footVec (x 0) (x 2) (x 1)⟫ ⟪x (c 4), footVec (x 0) (x 2) (x 1)⟫ ⟪x (c 5), footVec (x 0) (x 2) (x 1)⟫; exact not_altQuad_m F hMpos h2345)

/-- Unconditional `v012PatternBridgeCore'` with no `V012UnrealizableContra`, `M31TriRupert`,
or `LexAnyLen6Prop` hypotheses. -/
public theorem v012PatternBridgeCore'
    {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hO : Minimality.H24K.SAT.OB1 x) (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hLT : ¬ LCTriAny F) (_hL : ¬ Gen.LexAny F)
    (hFC : ¬ Minimality.T24.Z0.FacetCellF F) (hT : ¬ LC012Tie x F) :
    LC012Fail x F := by
  have H : Minimality.T24.ResidueRows.Facts (Yf x) s t :=
    Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3
  have hst : 1 < s + t := sub_pos.mp H.hst
  obtain ⟨hA, hB, hM22, hmu⟩ := v012_pos_of_ob1 F hO
  have hMne : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact hM22.ne'
  have hMpos : 0 < M22_012 x := by rw [M22_012_eq]; exact hM22
  have hL_eq : h012 x 3 - h012 x 2 = s * (h012 x 4 - h012 x 2) + t * (h012 x 5 - h012 x 2) :=
    h012_L F hMne hx3
  obtain ⟨h0eq, h2eq, h6eq⟩ := h012_026 F hMne
  have h6le : h012 x 6 ≤ 0 := by rw [h6eq, mu012_eq]; linarith
  have hVeq := V012_eq x
  have h0V : ⟪F.N 0, V012 x⟫ = 0 := by
    rw [hVeq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub, F.zero 0 0 (by decide), F.zero 0 1 (by decide),
      F.inner_sub, F.zero 0 2 (by decide), F.zero 0 1 (by decide)]
    ring
  have h1V : ⟪F.N 1, V012 x⟫ < 0 := by
    rw [hVeq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub, F.zero 1 0 (by decide), F.zero 1 1 (by decide),
      F.inner_sub, F.zero 1 1 (by decide), sub_self, sub_zero, mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg hB (F.neg 1 2 (by decide))
  have h5V : ⟪F.N 5, V012 x⟫ < 0 := by
    rw [hVeq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub, F.zero 5 1 (by decide), sub_zero,
      F.inner_sub, F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_self, mul_zero, add_zero]
    exact mul_neg_of_pos_of_neg hA (F.neg 5 0 (by decide))
  have h2V : 0 < ⟪F.N 2, V012 x⟫ := by
    rw [hVeq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub, F.zero 2 0 (by decide), zero_sub,
      F.inner_sub, F.zero 2 2 (by decide), zero_sub]
    have hneg := F.neg 2 1 (by decide)
    linarith [mul_neg_of_pos_of_neg hA hneg, mul_neg_of_pos_of_neg hB hneg]
  have hT' := hT
  rw [lc012Tie_iff x F] at hT'
  push Not at hT'
  obtain ⟨hf3ne, hf4ne, hf6ne, hf7ne, hf8ne, hne23456⟩ := hT'
  have hno_2534 : ¬ AltQuad' (h012 x 2) (h012 x 5) (h012 x 3) (h012 x 4) := by
    rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩) <;>
    rcases le_total (h012 x 4) (h012 x 5) with h45 | h54 <;> nlinarith
  rw [lc012Fail_iff x F]
  -- 32-case split on `(f3, f4, f6, f7, f8)`
  rcases lt_or_gt_of_ne hf3ne with hf3 | hf3 <;>
  rcases lt_or_gt_of_ne hf4ne with hf4 | hf4 <;>
  rcases lt_or_gt_of_ne hf6ne with hf6 | hf6 <;>
  rcases lt_or_gt_of_ne hf7ne with hf7 | hf7 <;>
  rcases lt_or_gt_of_ne hf8ne with hf8 | hf8
  · exact absurd (m0_contra' F hFC h2V hf3 hf6 h0V) id -- m0
  · exact absurd (m0_contra' F hFC h2V hf3 hf6 h0V) id -- m16
  · exact absurd (m0_contra' F hFC h2V hf3 hf6 h0V) id -- m8
  · exact absurd (m0_contra' F hFC h2V hf3 hf6 h0V) id -- m24
  · exfalso; exact run4_contra F hMpos hLT h0V hne23456 inj_c0235'' cyc_m4'' rfl rfl
      (by intro i; fin_cases i <;> decide)
      (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h2V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
      (fun q hq hq0 => by fin_cases q <;> dsimp only at hq hq0 ⊢ <;> first | exact absurd rfl hq0 | exact absurd hq (by decide) | exact h1V | exact h5V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
      (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) -- m4
  · exact absurd (not_facetCell_of_v012' F hFC 8 (V012 x) hf8
      (by intro q hq; fin_cases q <;> dsimp only at hq ⊢ <;> first | exact absurd hq (by decide) | exact h1V | exact h5V | exact hf3 | exact hf4 | exact hf6 | exact hf7)) id -- m20
  · -- m12: c02635
    by_cases hA : AltQuad' (h012 x 2) (h012 x 6) (h012 x 3) (h012 x 5)
    · exact Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, hA⟩)
    · exfalso; exact run5_contra F hMpos hLT h0V hne23456 inj_c02635'' cyc_m12'' rfl rfl
        (by intro i; fin_cases i <;> decide)
        (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h2V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
        (fun q hq hq0 => by fin_cases q <;> dsimp only at hq hq0 ⊢ <;> first | exact absurd rfl hq0 | exact absurd hq (by decide) | exact h1V | exact h5V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
        (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) hA
  · -- m28: c026435
    by_cases h1 : AltQuad' (h012 x 2) (h012 x 5) (h012 x 3) (h012 x 4)
    · exact absurd h1 hno_2534
    · by_cases h2 : AltQuad' (h012 x 2) (h012 x 5) (h012 x 3) (h012 x 6)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf3, hf4, hf6, hf7, hf8, Or.inr (Or.inl h2)⟩))))))
      · by_cases h3 : AltQuad' (h012 x 2) (h012 x 5) (h012 x 4) (h012 x 6)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf3, hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inl h3))⟩))))))
        · by_cases h4 : AltQuad' (h012 x 2) (h012 x 3) (h012 x 4) (h012 x 6)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf3, hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩))))))
          · by_cases h5 : AltQuad' (h012 x 5) (h012 x 3) (h012 x 4) (h012 x 6)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf3, hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩))))))
            · exfalso; exact run6_contra F hMpos hLT h0V hne23456 inj_c026435'' cyc_m28'' rfl rfl
                (by intro i; fin_cases i <;> decide)
                (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h2V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
                (fun q hq hq0 => by fin_cases q <;> dsimp only at hq hq0 ⊢ <;> first | exact absurd rfl hq0 | exact absurd hq (by decide) | exact h1V | exact h5V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
                (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide)
                (by change ¬ AltQuad' (h012 x 2) (h012 x 6) (h012 x 4) (h012 x 3)
                    rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩) <;> [exact h4 (Or.inl ⟨d, c, b, a⟩); exact h4 (Or.inr ⟨d, c, b, a⟩)])
                (by change ¬ AltQuad' (h012 x 2) (h012 x 6) (h012 x 4) (h012 x 5)
                    rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩) <;> [exact h3 (Or.inl ⟨d, c, b, a⟩); exact h3 (Or.inr ⟨d, c, b, a⟩)])
                (by change ¬ AltQuad' (h012 x 2) (h012 x 6) (h012 x 3) (h012 x 5)
                    rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩) <;> [exact h2 (Or.inl ⟨d, c, b, a⟩); exact h2 (Or.inr ⟨d, c, b, a⟩)])
                (by change ¬ AltQuad' (h012 x 2) (h012 x 4) (h012 x 3) (h012 x 5)
                    rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩) <;> [exact h1 (Or.inl ⟨d, c, b, a⟩); exact h1 (Or.inr ⟨d, c, b, a⟩)])
                (by change ¬ AltQuad' (h012 x 6) (h012 x 4) (h012 x 3) (h012 x 5)
                    rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩) <;> [exact h5 (Or.inr ⟨c, b, a, d⟩); exact h5 (Or.inl ⟨c, b, a, d⟩)])
  · exact absurd (not_facetCell_of_v012' F hFC 4 (V012 x) hf4
      (by intro q hq; fin_cases q <;> dsimp only at hq ⊢ <;> first | exact absurd hq (by decide) | exact h1V | exact h5V | exact hf3 | exact hf6 | exact hf7 | exact hf8)) id -- m2
  · exact absurd (m0_contra' F hFC h2V hf3 hf6 h0V) id -- m18
  · exact absurd (not_facetCell_of_v012' F hFC 4 (V012 x) hf4
      (by intro q hq; fin_cases q <;> dsimp only at hq ⊢ <;> first | exact absurd hq (by decide) | exact h1V | exact h5V | exact hf3 | exact hf6 | exact hf7 | exact hf8)) id -- m10
  · exact absurd (m0_contra' F hFC h2V hf3 hf6 h0V) id -- m26
  · exact absurd (not_facetCell_of_v012' F hFC 4 (V012 x) hf4
      (by intro q hq; fin_cases q <;> dsimp only at hq ⊢ <;> first | exact absurd hq (by decide) | exact h1V | exact h5V | exact hf3 | exact hf6 | exact hf7 | exact hf8)) id -- m6
  · exact absurd (m3_contra' F hFC h2V hf3 hf4 hf6 hf8 h0V) id -- m22
  · exact absurd (not_facetCell_of_v012' F hFC 4 (V012 x) hf4
      (by intro q hq; fin_cases q <;> dsimp only at hq ⊢ <;> first | exact absurd hq (by decide) | exact h1V | exact h5V | exact hf3 | exact hf6 | exact hf7 | exact hf8)) id -- m14
  · exact absurd (m3_contra' F hFC h2V hf3 hf4 hf6 hf8 h0V) id -- m30
  · exfalso; exact run5_contra F hMpos hLT h0V hne23456 inj_c02534'' cyc_m1'' rfl rfl
      (by intro i; fin_cases i <;> decide)
      (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h2V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
      (fun q hq hq0 => by fin_cases q <;> dsimp only at hq hq0 ⊢ <;> first | exact absurd rfl hq0 | exact absurd hq (by decide) | exact h1V | exact h5V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
      (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) hno_2534 -- m1
  · -- m17: c025364
    by_cases h1 : AltQuad' (h012 x 5) (h012 x 3) (h012 x 6) (h012 x 4)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, Or.inl h1⟩)))))
    · by_cases h2 : AltQuad' (h012 x 2) (h012 x 5) (h012 x 3) (h012 x 6)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, Or.inr (Or.inl h2)⟩)))))
      · by_cases h3 : AltQuad' (h012 x 2) (h012 x 3) (h012 x 6) (h012 x 4)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, Or.inr (Or.inr h3)⟩)))))
        · exfalso; exact run6_contra F hMpos hLT h0V hne23456 inj_c025364'' cyc_m17'' rfl rfl
            (by intro i; fin_cases i <;> decide)
            (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h2V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
            (fun q hq hq0 => by fin_cases q <;> dsimp only at hq hq0 ⊢ <;> first | exact absurd rfl hq0 | exact absurd hq (by decide) | exact h1V | exact h5V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
            (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide)
            (by simpa [c025364''] using h2)
            (by simpa [c025364''] using hno_2534)
            (by simpa [c025364''] using fun h => h3 (altQuad_2564_imp_2364' h2eq h6le hs ht hst hL_eq h))
            (by simpa [c025364''] using h3)
            (by simpa [c025364''] using h1)
  · exact absurd (not_facetCell_of_v012' F hFC 7 (V012 x) hf7
      (by intro q hq; fin_cases q <;> dsimp only at hq ⊢ <;> first | exact absurd hq (by decide) | exact h1V | exact h5V | exact hf3 | exact hf4 | exact hf6 | exact hf8)) id -- m9
  · exfalso; exact run4_contra F hMpos hLT h0V hne23456 inj_c0264'' cyc_m25'' rfl rfl
      (by intro i; fin_cases i <;> decide)
      (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h2V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
      (fun q hq hq0 => by fin_cases q <;> dsimp only at hq hq0 ⊢ <;> first | exact absurd rfl hq0 | exact absurd hq (by decide) | exact h1V | exact h5V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
      (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) -- m25
  · exfalso; exact run4_contra F hMpos hLT h0V hne23456 inj_c0234'' cyc_m5'' rfl rfl
      (by intro i; fin_cases i <;> decide)
      (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h2V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
      (fun q hq hq0 => by fin_cases q <;> dsimp only at hq hq0 ⊢ <;> first | exact absurd rfl hq0 | exact absurd hq (by decide) | exact h1V | exact h5V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
      (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) -- m5
  · -- m21: c02364
    by_cases hA : AltQuad' (h012 x 2) (h012 x 3) (h012 x 6) (h012 x 4)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, hA⟩))))
    · exfalso; exact run5_contra F hMpos hLT h0V hne23456 inj_c02364'' cyc_m21'' rfl rfl
        (by intro i; fin_cases i <;> decide)
        (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h2V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
        (fun q hq hq0 => by fin_cases q <;> dsimp only at hq hq0 ⊢ <;> first | exact absurd rfl hq0 | exact absurd hq (by decide) | exact h1V | exact h5V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
        (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) hA
  · -- m13: c02634
    by_cases hA : AltQuad' (h012 x 2) (h012 x 6) (h012 x 3) (h012 x 4)
    · exact Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, hA⟩))
    · exfalso; exact run5_contra F hMpos hLT h0V hne23456 inj_c02634'' cyc_m13'' rfl rfl
        (by intro i; fin_cases i <;> decide)
        (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h2V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
        (fun q hq hq0 => by fin_cases q <;> dsimp only at hq hq0 ⊢ <;> first | exact absurd rfl hq0 | exact absurd hq (by decide) | exact h1V | exact h5V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
        (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) hA
  · exfalso; exact run4_contra F hMpos hLT h0V hne23456 inj_c0264'' cyc_m29'' rfl rfl
      (by intro i; fin_cases i <;> decide)
      (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h2V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
      (fun q hq hq0 => by fin_cases q <;> dsimp only at hq hq0 ⊢ <;> first | exact absurd rfl hq0 | exact absurd hq (by decide) | exact h1V | exact h5V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
      (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) -- m29 (realizable!)
  · -- m3: c025346
    by_cases h1 : AltQuad' (h012 x 2) (h012 x 5) (h012 x 3) (h012 x 6)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, Or.inr (Or.inl h1)⟩))))))
    · by_cases h2' : AltQuad' (h012 x 2) (h012 x 5) (h012 x 4) (h012 x 6)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inl h2'))⟩))))))
      · by_cases h2 : AltQuad' (h012 x 2) (h012 x 3) (h012 x 4) (h012 x 6)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inr (Or.inl h2)))⟩))))))
        · by_cases h3 : AltQuad' (h012 x 5) (h012 x 3) (h012 x 4) (h012 x 6)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inr (Or.inr h3)))⟩))))))
          · exfalso; exact run6_contra F hMpos hLT h0V hne23456 inj_c025346'' cyc_m3'' rfl rfl
              (by intro i; fin_cases i <;> decide)
              (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h2V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
              (fun q hq hq0 => by fin_cases q <;> dsimp only at hq hq0 ⊢ <;> first | exact absurd rfl hq0 | exact absurd hq (by decide) | exact h1V | exact h5V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
              (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide)
              hno_2534 h1 h2' h2 h3
  · -- m19: c02536
    by_cases hA : AltQuad' (h012 x 2) (h012 x 5) (h012 x 3) (h012 x 6)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, hA⟩)))
    · exfalso; exact run5_contra F hMpos hLT h0V hne23456 inj_c02536'' cyc_m19'' rfl rfl
        (by intro i; fin_cases i <;> decide)
        (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h2V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
        (fun q hq hq0 => by fin_cases q <;> dsimp only at hq hq0 ⊢ <;> first | exact absurd rfl hq0 | exact absurd hq (by decide) | exact h1V | exact h5V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
        (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) hA
  · exact absurd (not_facetCell_of_v012' F hFC 7 (V012 x) hf7
      (by intro q hq; fin_cases q <;> dsimp only at hq ⊢ <;> first | exact absurd hq (by decide) | exact h1V | exact h5V | exact hf3 | exact hf4 | exact hf6 | exact hf8)) id -- m11
  · exact absurd (not_facetCell_of_v012' F hFC 6 (-V012 x) (by rw [inner_neg_right]; exact neg_pos.mpr hf6)
      (by intro q hq; fin_cases q <;> dsimp only at hq ⊢ <;> first | exact absurd hq (by decide) | (rw [inner_neg_right, neg_lt_zero]; first | exact h2V | exact hf3 | exact hf4 | exact hf7 | exact hf8))) id -- m27
  · -- m7: c02346
    by_cases hA : AltQuad' (h012 x 2) (h012 x 3) (h012 x 4) (h012 x 6)
    · exact Or.inl ⟨hf3, hf4, hf6, hf7, hf8, hA⟩
    · exfalso; exact run5_contra F hMpos hLT h0V hne23456 inj_c02346'' cyc_m7'' rfl rfl
        (by intro i; fin_cases i <;> decide)
        (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h2V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
        (fun q hq hq0 => by fin_cases q <;> dsimp only at hq hq0 ⊢ <;> first | exact absurd rfl hq0 | exact absurd hq (by decide) | exact h1V | exact h5V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
        (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) hA
  · exfalso; exact run4_contra F hMpos hLT h0V hne23456 inj_c0236'' cyc_m23'' rfl rfl
      (by intro i; fin_cases i <;> decide)
      (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h2V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
      (fun q hq hq0 => by fin_cases q <;> dsimp only at hq hq0 ⊢ <;> first | exact absurd rfl hq0 | exact absurd hq (by decide) | exact h1V | exact h5V | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
      (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) -- m23
  · exact absurd (not_facetCell_of_v012' F hFC 8 (-V012 x) (by rw [inner_neg_right]; exact neg_pos.mpr hf8)
      (by intro q hq; fin_cases q <;> dsimp only at hq ⊢ <;> first | exact absurd hq (by decide) | (rw [inner_neg_right, neg_lt_zero]; first | exact h2V | exact hf3 | exact hf4 | exact hf6 | exact hf7))) id -- m15
  · exact absurd (m31TriRupert_proof F hO hf3 hf4 hf6 hf7 hf8) hLT -- m31

private theorem yf_pi24_42' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Yf (x ∘ pi24) 4 2 = Yf x 5 1 := by
  have hE := frameE_det_ne_of_fac F
  have hE' := frameE_det_ne_of_fac (sym24 F)
  have h4 := frame_eq (x ∘ pi24) 1 0 2 6 hE' 4
  have h5 := frame_eq x 1 0 2 6 hE 5
  have hemb : emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 4) =
      emb (frameE x 1 0 2 6) (Yf x 5) := by
    have h4x : (x ∘ pi24) 4 = x 5 := rfl
    have h1x : (x ∘ pi24) 1 = x 1 := rfl
    rw [h4x, h1x] at h4
    have : x 1 + emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 4) =
        x 1 + emb (frameE x 1 0 2 6) (Yf x 5) := h4.symm.trans h5
    exact add_left_cancel this
  have hmul : (frameE (x ∘ pi24) 1 0 2 6) *ᵥ Yf (x ∘ pi24) 4 =
      (frameE x 1 0 2 6) *ᵥ Yf x 5 := congrArg WithLp.ofLp hemb
  let z : Fin 3 → ℝ := ![Yf (x ∘ pi24) 4 0, Yf (x ∘ pi24) 4 2, Yf (x ∘ pi24) 4 1]
  have hz : (frameE x 1 0 2 6) *ᵥ z = (frameE (x ∘ pi24) 1 0 2 6) *ᵥ Yf (x ∘ pi24) 4 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply,
      Function.comp_apply, pi24, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
  have hEz : (frameE x 1 0 2 6) *ᵥ z = (frameE x 1 0 2 6) *ᵥ Yf x 5 := hz.trans hmul
  have hzy : z = Yf x 5 := by
    have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hE
    have hinv := congrArg ((frameE x 1 0 2 6)⁻¹ *ᵥ ·) hEz
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hinv
  exact congrFun hzy 1

private theorem yf_pi24_51' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Yf (x ∘ pi24) 5 1 = Yf x 4 2 := by
  have hcc : (x ∘ pi24) ∘ pi24 = x := by
    funext i; simp [Function.comp_apply, pi24_pi24]
  have h := yf_pi24_42' (sym24 F)
  rw [hcc] at h
  exact h.symm

private theorem head_lc012Fail_imp_exc2_no_hts' (hV : V012EqProp)
    {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hO : OB1 x) (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : b3 x ≤ 1) (hb24 : b3 (x ∘ pi24) ≤ 1)
    (hc : 1 ≤ Yf x 4 2) (he : 1 ≤ Yf x 5 1)
    (hFail : LC012Fail x F) : HeadCE1Exc2 x F := by
  have H : Minimality.T24.ResidueRows.Facts (Yf x) s t :=
    Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3
  have hst : 1 < s + t := sub_pos.mp H.hst
  have hq1 : Yf x 3 1 ≤ 1 := by simpa [b3_eq_yf31] using hb
  have hr1 : Yf x 3 2 ≤ 1 := by rwa [← b3_pi24_eq_yf32 F]
  obtain ⟨hs1, ht1, _hb1, hf1, _hDcls, _hn62⟩ := head_ce_bounds H hs ht hst hq1 hr1 hc he
  obtain ⟨_hA, _hB, hM22, hmu_nn⟩ := v012_pos_of_ob1 F hO
  have hMne : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact hM22.ne'
  have hmu : 0 ≤ mu012 x := by rw [mu012_eq]; exact hmu_nn
  obtain ⟨_h0eq, h2eq, h6eq⟩ := h012_026 F hMne
  have hL : h012 x 3 - h012 x 2 = s * (h012 x 4 - h012 x 2) + t * (h012 x 5 - h012 x 2) :=
    h012_L F hMne hx3
  have hr_eq : Yf x 3 2 = s * Yf x 4 2 + t * Yf x 5 2 := by
    have h := congr_fun H.hx3 2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
      Matrix.cons_val] at h
    linarith
  have hrf : Yf x 5 2 < Yf x 3 2 := by
    have hsc : s ≤ s * Yf x 4 2 := le_mul_of_one_le_right hs.le hc
    have htf : Yf x 5 2 * (1 - t) < 1 - t := mul_lt_of_lt_one_left (by linarith) hf1
    linarith
  have hcf : Yf x 5 2 < Yf x 4 2 := lt_of_lt_of_le hrf (le_trans hr1 hc)
  have hrc : Yf x 3 2 ≤ Yf x 4 2 := le_trans hr1 hc
  have hde_pos : 0 < Yf x 5 0 + Yf x 5 1 := add_pos H.p50 H.p51
  have hpq_pos : 0 < Yf x 3 0 + Yf x 3 1 := add_pos H.p30 H.p31
  obtain ⟨h65', h63'⟩ := lemma2_H1 hf1 hr1 hmu hde_pos hpq_pos
  have h62 : h012 x 6 < h012 x 2 := by rw [h6eq, h2eq]; linarith
  have h63 : h012 x 6 < h012 x 3 := by rw [h6eq, h012_eq F hMne 3]; exact h63'
  have h65 : h012 x 6 < h012 x 5 := by rw [h6eq, h012_eq F hMne 5]; exact h65'
  let o5 := (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2
  have ho5 : Yf x 5 0 + Yf x 5 1 - 1 = o5 * Yf x 5 2 := by
    dsimp [o5]; field_simp [H.p52.ne']
  have hfg : F.f 2 (x 6) - F.f 2 (x 1) = -(o5 * (-F.f 2 (x 1))) := by
    have ev5 := fac_eval_Yf F 2 5
    have z20 := F.zero 2 0 (by decide)
    have z22 := F.zero 2 2 (by decide)
    have z25 := F.zero 2 5 (by decide)
    rw [z25, z20, z22] at ev5
    apply mul_left_cancel₀ H.p52.ne'
    linear_combination -ev5 - (-F.f 2 (x 1)) * ho5
  have hl025_3 : Yf x 3 0 + Yf x 3 1 - 1 < o5 * Yf x 3 2 := by
    have ev3 := fac_eval_Yf F 2 3
    have z20 := F.zero 2 0 (by decide)
    have z22 := F.zero 2 2 (by decide)
    have n21 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
    have n23 : F.f 2 (x 3) < 0 := F.neg 2 3 (by decide)
    rw [z20, z22, hfg] at ev3
    have heq : (-F.f 2 (x 1)) * (Yf x 3 0 + Yf x 3 1 - 1) - (-F.f 2 (x 1)) * (o5 * Yf x 3 2) =
        F.f 2 (x 3) := by
      linear_combination -ev3
    have hmul : (-F.f 2 (x 1)) * (Yf x 3 0 + Yf x 3 1 - 1) < (-F.f 2 (x 1)) * (o5 * Yf x 3 2) := by
      linarith
    exact lt_of_mul_lt_mul_left hmul (by linarith)
  have hl025_4 : Yf x 4 0 + Yf x 4 1 - 1 < o5 * Yf x 4 2 := by
    have ev4 := fac_eval_Yf F 2 4
    have z20 := F.zero 2 0 (by decide)
    have z22 := F.zero 2 2 (by decide)
    have n21 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
    have n24 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
    rw [z20, z22, hfg] at ev4
    have heq : (-F.f 2 (x 1)) * (Yf x 4 0 + Yf x 4 1 - 1) - (-F.f 2 (x 1)) * (o5 * Yf x 4 2) =
        F.f 2 (x 4) := by
      linear_combination -ev4
    have hmul : (-F.f 2 (x 1)) * (Yf x 4 0 + Yf x 4 1 - 1) < (-F.f 2 (x 1)) * (o5 * Yf x 4 2) := by
      linarith
    exact lt_of_mul_lt_mul_left hmul (by linarith)
  have hLo5 : (Yf x 3 0 + Yf x 3 1 - Yf x 3 2 * o5) - 1 =
      s * (Yf x 4 0 + Yf x 4 1 - Yf x 4 2 * o5 - 1) := by
    have hx0 : Yf x 3 0 = 1 + s * (Yf x 4 0 - 1) + t * (Yf x 5 0 - 1) := by
      have h := congr_fun H.hx3 0
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
        Matrix.cons_val_zero] at h
      linarith
    have hx1 : Yf x 3 1 = s * Yf x 4 1 + t * Yf x 5 1 := by
      have h := congr_fun H.hx3 1
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
        Matrix.cons_val_one, Matrix.cons_val_zero] at h
      linarith
    rw [hx0, hx1, hr_eq]
    have : Yf x 5 0 + Yf x 5 1 - Yf x 5 2 * o5 - 1 = 0 := by linarith
    linear_combination t * this
  have hH2 : h012 x 5 ≤ h012 x 2 →
      h012 x 4 < h012 x 3 ∧ h012 x 3 < h012 x 5 ∧ h012 x 5 ≤ 1 := by
    intro h52
    rw [h2eq, h012_eq F hMne 5] at h52
    rw [h012_eq F hMne 4, h012_eq F hMne 3, h012_eq F hMne 5]
    exact lemma2_H2 h52 ho5 H.p52 hl025_3 hl025_4 hrf hcf hrc hs1 hLo5
  have hL1 : 0 < ⟪F.N 7, V012 x⟫ → 0 ≤ ⟪F.N 8, V012 x⟫ :=
    v012Lemma1Facing_no_hts hV hO hs ht hx3 hb hb24 hc he
  exact headCE1_exc2_of_fail hs hs1 ht hst hL h62 h63 h65
    (fun h => (hH2 h).2.1) (fun h => lt_trans (hH2 h).1 (hH2 h).2.1) (fun h => (hH2 h).1)
    hL1 hFail

/-- Final narrowing `headSelf2_of_7`: `HeadSelfOpen2` from ONLY `hR5` and `h3`. -/
public theorem headSelf2_of_7
    (hR5 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      CoreRestDomain x F s t → b3 x ≤ 1 → b3 (x ∘ pi24) ≤ 1 → t ≤ s →
      1 ≤ Yf x 4 2 → 1 ≤ Yf x 5 1 →
      (HeadCE1Exc2 x F ∨ LC012Tie x F) →
      (HeadCE1Exc2 (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F)) →
      IsRupert (univ.image x))
    (h3 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      CoreRestDomain x F s t → b3 x ≤ 1 → b3 (x ∘ pi24) ≤ 1 → t ≤ s →
      (Yf x 4 2 < 1 ∨ Yf x 5 1 < 1) → IsRupert (univ.image x)) :
    HeadSelfOpen2 := by
  intro x F s t hCR hb hb24 hts
  by_cases hc : Yf x 4 2 < 1
  · exact h3 x F s t hCR hb hb24 hts (Or.inl hc)
  · by_cases he : Yf x 5 1 < 1
    · exact h3 x F s t hCR hb hb24 hts (Or.inr he)
    · have hc1 : 1 ≤ Yf x 4 2 := le_of_not_gt hc
      have he1 : 1 ≤ Yf x 5 1 := le_of_not_gt he
      by_cases hL : Gen.LexAny F
      · exact Gen.lexAny_isRupert F (Minimality.H24.SAT.inj_of_fac F) hL
      · have hE0 : HeadCE1Exc2 x F ∨ LC012Tie x F := by
          by_cases hT : LC012Tie x F
          · exact Or.inr hT
          · exact Or.inl (head_lc012Fail_imp_exc2_no_hts' v012Eq hCR.1
              hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1 hb hb24 hc1 he1
              (v012PatternBridgeCore' hCR.1
                hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1 hCR.2.2.1 hL hCR.2.1.1.2.1 hT))
        by_cases hLT' : LCTriAny (sym24 F)
        · exact isRupert_of_comp_pi24 (Minimality.T24.Kenobi.isRupert_of_LCTriAny (sym24 F) hLT')
        · by_cases hL' : Gen.LexAny (sym24 F)
          · exact isRupert_of_comp_pi24 (Gen.lexAny_isRupert (sym24 F) (Minimality.H24.SAT.inj_of_fac (sym24 F)) hL')
          · by_cases hFC' : Minimality.T24.Z0.FacetCellF (sym24 F)
            · refine isRupert_of_comp_pi24 ?_
              obtain ⟨tf, uf, htf, hnb⟩ := hFC'
              let fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ := fun i =>
                { toFun := fun v => (sym24 F).f i v
                  linear := (innerSL ℝ ((sym24 F).N i)).toLinearMap
                  map_vadd' := fun p v => by
                    have h1 := (sym24 F).hN i (v +ᵥ p) p
                    simp only [vadd_eq_add, add_sub_cancel_right] at h1
                    change (sym24 F).f i (v + p) = ⟪(sym24 F).N i, v⟫ + (sym24 F).f i p
                    linarith }
              refine Minimality.T24.Z0.isRupert_of_facetCell24 fs
                (fun i j => ⟨(sym24 F).zero i j, (sym24 F).neg i j⟩)
                ⟨tf, uf, htf, hnb⟩
            · have hE1 : HeadCE1Exc2 (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F) := by
                by_cases hT' : LC012Tie (x ∘ pi24) (sym24 F)
                · exact Or.inr hT'
                · have hO' : Minimality.H24K.SAT.OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hCR.1
                  have hx3' : (x ∘ pi24) 3 - (x ∘ pi24) 0 =
                      t • ((x ∘ pi24) 4 - (x ∘ pi24) 0) + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
                    simpa [pi24, add_comm] using hCR.2.2.2.2.2.2.1
                  have hcc : (x ∘ pi24) ∘ pi24 = x := by
                    funext i; simp [Function.comp_apply, pi24_pi24]
                  have hb' : b3 ((x ∘ pi24) ∘ pi24) ≤ 1 := by rw [hcc]; exact hb
                  have hc' : 1 ≤ Yf (x ∘ pi24) 4 2 := by rw [yf_pi24_42' F]; exact he1
                  have he' : 1 ≤ Yf (x ∘ pi24) 5 1 := by rw [yf_pi24_51' F]; exact hc1
                  have hFail' := v012PatternBridgeCore' hO'
                    hCR.2.2.2.2.2.1 hCR.2.2.2.2.1 hx3' hLT' hL' hFC' hT'
                  exact Or.inl (head_lc012Fail_imp_exc2_no_hts' v012Eq hO' hCR.2.2.2.2.2.1 hCR.2.2.2.2.1
                    hx3' hb24 hb' hc' he' hFail')
              exact hR5 x F s t hCR hb hb24 hts hc1 he1 hE0 hE1

end Minimality.FootView012f
