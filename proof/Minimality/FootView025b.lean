module

public import Minimality.FootView012f

/-!
# FootView025b: `LC025_05` (`LCRows F 2 0 5 2`) — A317 Section 2 & A318 `[G0d]`

Proves:
1. `V025b := footVec (x 0) (x 5) (x 2)`, `Den025b`, `h025b` (`h025b 2 = 0`, `h025b 0 = h025b 5 = 1`,
   `h025b_L : h025b 3 - 1 = s * (h025b 4 - 1)`), and `v025b_fixed_05`
   (`0 < ⟪F.N 3, V025b x⟫`, `⟪F.N 2, V025b x⟫ = 0`, `0 < Den025b x`).
2. `lcTriAny_of_v025b_cyc`: generic `LCRows F 2 0 5 2` (`LCTriAny F`) closer from any
   `S0xCycUD` rim (`N ≥ 2`) with `c 0 = 0`, `c 1 = 5`, `∀ i, c i ≠ 2`, and
   `IsCyclicUnimodal (skipAt ... 0)`.
3. All 13 realizable rims of `LC025_05` (`r0534`..`r053264`) and A317's certificates
   (`I4`, `I3`) killing all 3/3 unrealizable masks.
4. `G0d_lc025b_or_fail` and `G0d_lc046b_or_fail` (via `pi24` / `sym24`).
-/

@[expose] public section

namespace Minimality.FootView025b

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT
open Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Sym Minimality.T24.Z0
open Minimality.T24.TailCerts Minimality.T24.ResidueRows Minimality.Frame Minimality.RimCell
open Minimality.TailK2Close Minimality.TailR0Cells Minimality.FootView012
open Minimality.CoverOB1 Minimality.FootView012b Minimality.FootView012f

/-! ### 1. `V025b`, `Den025b`, `h025b`, and `h025b_L` -/

noncomputable def V025b (x : Fin 7 → ℝ³) : ℝ³ := footVec (x 0) (x 5) (x 2)

noncomputable def Den025b (x : Fin 7 → ℝ³) : ℝ := ⟪x 0 - x 2, V025b x⟫

noncomputable def h025b (x : Fin 7 → ℝ³) (i : Fin 7) : ℝ :=
  ⟪x i - x 2, V025b x⟫ / Den025b x

private theorem v025b_perp_50 (x : Fin 7 → ℝ³) :
    ⟪x 5 - x 0, V025b x⟫ = 0 := by
  have h50 : x 0 ≠ x 5 → ⟪x 0, V025b x⟫ = ⟪x 5, V025b x⟫ := fun hne => footVec_tie hne
  by_cases h : x 0 = x 5
  · simp [h]
  · rw [inner_sub_left, h50 h, sub_self]

theorem v025b_fixed_05 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 3, V025b x⟫ ∧ ⟪F.N 2, V025b x⟫ = 0 ∧ 0 < Den025b x := by
  have hN3_05 : ⟪F.N 3, x 0 - x 5⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 5 (by decide), sub_self]
  have hN3_02 : 0 < ⟪F.N 3, x 0 - x 2⟫ := by
    rw [F.inner_sub, F.zero 3 0 (by decide), zero_sub]
    exact neg_pos.mpr (F.neg 3 2 (by decide))
  have hN3V : ⟪F.N 3, V025b x⟫ = ⟪F.N 3, x 0 - x 2⟫ := by
    rw [V025b, footVec_eq, inner_sub_right, real_inner_smul_right, hN3_05, mul_zero, sub_zero]
  have hN3_pos : 0 < ⟪F.N 3, V025b x⟫ := by rw [hN3V]; exact hN3_02
  have hN2_05 : ⟪F.N 2, x 0 - x 5⟫ = 0 := by
    rw [F.inner_sub, F.zero 2 0 (by decide), F.zero 2 5 (by decide), sub_self]
  have hN2_02 : ⟪F.N 2, x 0 - x 2⟫ = 0 := by
    rw [F.inner_sub, F.zero 2 0 (by decide), F.zero 2 2 (by decide), sub_self]
  have hN2V : ⟪F.N 2, V025b x⟫ = 0 := by
    rw [V025b, footVec_eq, inner_sub_right, real_inner_smul_right, hN2_02, hN2_05, mul_zero, sub_zero]
  have hVne : V025b x ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at hN3_pos; exact lt_irrefl _ hN3_pos
  have hDen : Den025b x = ⟪V025b x, V025b x⟫ := by
    have h05V : ⟪x 0 - x 5, V025b x⟫ = 0 := by
      rw [show x 0 - x 5 = -(x 5 - x 0) from by abel, inner_neg_left, v025b_perp_50, neg_zero]
    calc Den025b x = ⟪x 0 - x 2, V025b x⟫ := rfl
      _ = ⟪V025b x + footLam (x 0) (x 5) (x 2) • (x 0 - x 5), V025b x⟫ := by
          rw [show V025b x = x 0 - x 2 - footLam (x 0) (x 5) (x 2) • (x 0 - x 5) from footVec_eq _ _ _]
          abel_nf
      _ = ⟪V025b x, V025b x⟫ := by rw [inner_add_left, real_inner_smul_left, h05V, mul_zero, add_zero]
  have hD_pos : 0 < Den025b x := by
    rw [hDen]; exact real_inner_self_pos.mpr hVne
  exact ⟨hN3_pos, hN2V, hD_pos⟩

theorem h025b_205 {x : Fin 7 → ℝ³} (hD : Den025b x ≠ 0) :
    h025b x 2 = 0 ∧ h025b x 0 = 1 ∧ h025b x 5 = 1 := by
  refine ⟨by simp [h025b], by simp [h025b, Den025b]; exact hD, ?_⟩
  rw [h025b, show x 5 - x 2 = (x 5 - x 0) + (x 0 - x 2) from by abel,
    inner_add_left, v025b_perp_50 x, zero_add]
  change Den025b x / Den025b x = 1; exact div_self hD

theorem h025b_L {x : Fin 7 → ℝ³} {s t : ℝ} (hD : Den025b x ≠ 0)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    h025b x 3 - 1 = s * (h025b x 4 - 1) := by
  have hsub : ∀ i : Fin 7, h025b x i - 1 = ⟪x i - x 0, V025b x⟫ / Den025b x := by
    intro i
    rw [h025b, show x i - x 2 = (x i - x 0) + (x 0 - x 2) from by abel, inner_add_left]
    change (⟪x i - x 0, V025b x⟫ + Den025b x) / Den025b x - 1 = ⟪x i - x 0, V025b x⟫ / Den025b x
    field_simp [hD]; ring
  rw [hsub 3, hsub 4, hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    v025b_perp_50 x, mul_zero, add_zero]
  ring

/-! ### 2. `lcTriAny_of_v025b_cyc` (`LCRows F 2 0 5 2`) -/

private theorem isCyclicUnimodal_pos_aff {m : ℕ} [NeZero m]
    (f : ZMod m → ℝ) (α β : ℝ) (hα : 0 < α)
    (hf : IsCyclicUnimodal f) :
    IsCyclicUnimodal (fun i => α * f i + β) := by
  refine ⟨fun i j hij => hf.1 (mul_left_cancel₀ hα.ne' (by linarith)), ?_⟩
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hf.2
  rw [Finset.eq_singleton_iff_unique_mem] at hi0
  rcases hi0 with ⟨hi0_mem, hi0_uniq⟩
  rw [Finset.mem_filter] at hi0_mem
  rcases hi0_mem with ⟨-, hprev, hnext⟩
  exact Finset.card_eq_one.mpr ⟨i0, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by nlinarith, by nlinarith⟩, fun j hj => by
        rw [Finset.mem_filter] at hj
        exact hi0_uniq j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by nlinarith, by nlinarith⟩)⟩⟩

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
  by_contra hle; push Not at hle
  have : a ^ 2 * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hle
  linarith

private theorem det3_smul_right' (a b c : ℝ³) (r : ℝ) :
    det3 a b (r • c) = r * det3 a b c := by
  simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring

private theorem det3_perp_identity' (e nU nD v1 v2 : ℝ³)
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

private theorem det3_edge_same_sign_of_cyc_025b
    {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {c : ZMod (N + 1) → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V025b x⟫)
    (hD_fac : ∀ t ∈ Dn, t ≠ 2 → ⟪F.N t, V025b x⟫ < 0)
    (i : ZMod (N + 1)) (hi0 : ∀ t ∈ Dn, c i ∈ s0x_S24 t → c (i + 1) ∈ s0x_S24 t → t ≠ 2)
    (q1 q2 : Fin 7) (hq1a : q1 ≠ c i) (hq1b : q1 ≠ c (i + 1))
    (hq2a : q2 ≠ c i) (hq2b : q2 ≠ c (i + 1)) :
    0 < det3 (x (c (i + 1)) - x (c i)) (x q1 - x (c i)) (V025b x) *
        det3 (x (c (i + 1)) - x (c i)) (x q2 - x (c i)) (V025b x) := by
  haveI : NeZero (N + 1) := ⟨Nat.succ_ne_zero N⟩
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h10 : (1 : ZMod (N + 1)) ≠ 0 := by
    intro h
    have hd := congr_arg ZMod.val h
    have h1 : (1 : ZMod (N + 1)) = ((1 : ℕ) : ZMod (N + 1)) := by norm_num
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hd
    omega
  have hci_ne : c (i + 1) ≠ c i := fun h => h10 (by have := hc h; linear_combination this)
  have he : x (c (i + 1)) - x (c i) ≠ 0 := sub_ne_zero.mpr (fun h => hci_ne (hx h))
  obtain ⟨tU, htU, tD, htD, hiU, hiD, hi1U, hi1D, hsep⟩ := hcyc i
  have htU_pos : 0 < ⟪F.N tU, V025b x⟫ := hU tU htU
  have htD_neg : ⟪F.N tD, V025b x⟫ < 0 := hD_fac tD htD (hi0 tD htD hiD hi1D)
  have hUe : ⟪F.N tU, x (c (i + 1)) - x (c i)⟫ = 0 := by
    rw [F.inner_sub, F.zero tU (c (i + 1)) hi1U, F.zero tU (c i) hiU, sub_self]
  have hDe : ⟪F.N tD, x (c (i + 1)) - x (c i)⟫ = 0 := by
    rw [F.inner_sub, F.zero tD (c (i + 1)) hi1D, F.zero tD (c i) hiD, sub_self]
  have hq_le : ∀ q : Fin 7, ⟪F.N tU, x q - x (c i)⟫ ≤ 0 ∧ ⟪F.N tD, x q - x (c i)⟫ ≤ 0 := fun q => by
    constructor
    · rw [F.inner_sub, F.zero tU (c i) hiU, sub_zero]
      by_cases h : q ∈ s0x_S24 tU
      · rw [F.zero tU q h]
      · exact (F.neg tU q h).le
    · rw [F.inner_sub, F.zero tD (c i) hiD, sub_zero]
      by_cases h : q ∈ s0x_S24 tD
      · rw [F.zero tD q h]
      · exact (F.neg tD q h).le
  have hq_lt : ∀ q : Fin 7, q ≠ c i → q ≠ c (i + 1) →
      ⟪F.N tU, x q - x (c i)⟫ < 0 ∨ ⟪F.N tD, x q - x (c i)⟫ < 0 := fun q hqa hqb => by
    rcases hsep q hqa hqb with h | h
    · exact Or.inl (by rw [F.inner_sub, F.zero tU (c i) hiU, sub_zero]; exact F.neg tU q h)
    · exact Or.inr (by rw [F.inner_sub, F.zero tD (c i) hiD, sub_zero]; exact F.neg tD q h)
  have h1 := det3_perp_identity' (x (c (i + 1)) - x (c i)) (F.N tU) (F.N tD)
    (x q1 - x (c i)) (V025b x) hUe hDe
  have h2 := det3_perp_identity' (x (c (i + 1)) - x (c i)) (F.N tU) (F.N tD)
    (x q2 - x (c i)) (V025b x) hUe hDe
  have hprod1 : 0 < det3 (x (c (i + 1)) - x (c i)) (F.N tU) (F.N tD) *
      det3 (x (c (i + 1)) - x (c i)) (x q1 - x (c i)) (V025b x) := by
    rw [← h1]
    have hA : 0 < ⟪x (c (i + 1)) - x (c i), x (c (i + 1)) - x (c i)⟫ :=
      real_inner_self_pos.mpr he
    have hB : ⟪F.N tU, x q1 - x (c i)⟫ * ⟪F.N tD, V025b x⟫ -
        ⟪F.N tD, x q1 - x (c i)⟫ * ⟪F.N tU, V025b x⟫ > 0 := by
      rcases hq_lt q1 hq1a hq1b with hU1 | hD1
      · have ha := mul_pos_of_neg_of_neg hU1 htD_neg
        have hb := mul_nonpos_of_nonpos_of_nonneg (hq_le q1).2 htU_pos.le
        linarith
      · have ha := mul_nonneg_of_nonpos_of_nonpos (hq_le q1).1 htD_neg.le
        have hb := mul_neg_of_neg_of_pos hD1 htU_pos
        linarith
    exact mul_pos hA hB
  have hprod2 : 0 < det3 (x (c (i + 1)) - x (c i)) (F.N tU) (F.N tD) *
      det3 (x (c (i + 1)) - x (c i)) (x q2 - x (c i)) (V025b x) := by
    rw [← h2]
    have hA : 0 < ⟪x (c (i + 1)) - x (c i), x (c (i + 1)) - x (c i)⟫ :=
      real_inner_self_pos.mpr he
    have hB : ⟪F.N tU, x q2 - x (c i)⟫ * ⟪F.N tD, V025b x⟫ -
        ⟪F.N tD, x q2 - x (c i)⟫ * ⟪F.N tU, V025b x⟫ > 0 := by
      rcases hq_lt q2 hq2a hq2b with hU2 | hD2
      · have ha := mul_pos_of_neg_of_neg hU2 htD_neg
        have hb := mul_nonpos_of_nonpos_of_nonneg (hq_le q2).2 htU_pos.le
        linarith
      · have ha := mul_nonneg_of_nonpos_of_nonpos (hq_le q2).1 htD_neg.le
        have hb := mul_neg_of_neg_of_pos hD2 htU_pos
        linarith
    exact mul_pos hA hB
  have hsq : (det3 (x (c (i + 1)) - x (c i)) (F.N tU) (F.N tD)) ^ 2 *
      (det3 (x (c (i + 1)) - x (c i)) (x q1 - x (c i)) (V025b x) *
       det3 (x (c (i + 1)) - x (c i)) (x q2 - x (c i)) (V025b x)) > 0 := by
    have : (det3 (x (c (i + 1)) - x (c i)) (F.N tU) (F.N tD)) ^ 2 *
        (det3 (x (c (i + 1)) - x (c i)) (x q1 - x (c i)) (V025b x) *
         det3 (x (c (i + 1)) - x (c i)) (x q2 - x (c i)) (V025b x)) =
        (det3 (x (c (i + 1)) - x (c i)) (F.N tU) (F.N tD) *
          det3 (x (c (i + 1)) - x (c i)) (x q1 - x (c i)) (V025b x)) *
        (det3 (x (c (i + 1)) - x (c i)) (F.N tU) (F.N tD) *
          det3 (x (c (i + 1)) - x (c i)) (x q2 - x (c i)) (V025b x)) := by ring
    rw [this]; exact mul_pos hprod1 hprod2
  have hne0 : det3 (x (c (i + 1)) - x (c i)) (F.N tU) (F.N tD) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hprod1; exact lt_irrefl _ hprod1
  exact pos_of_mul_pos_right hsq (sq_nonneg _)

/-- Generic `LCRows F 2 0 5 2` (`LCTriAny F`) closer from any `S0xCycUD` rim (`N ≥ 2`, `k ≥ 3`)
with `c 0 = 0`, `c 1 = 5`, `∀ i, c i ≠ 2`, and `IsCyclicUnimodal (skipAt (fun i => h025b x (c i)) 0)`. -/
theorem lcTriAny_of_v025b_cyc
    {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {c : ZMod (N + 1) → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 0) (hc1 : c 1 = 5) (hc_no2 : ∀ i, c i ≠ 2)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V025b x⟫)
    (hD_fac : ∀ t ∈ Dn, t ≠ 2 → ⟪F.N t, V025b x⟫ < 0)
    (hUni : IsCyclicUnimodal (skipAt (fun i => h025b x (c i)) 0)) :
    LCTriAny F := by
  refine ⟨2, 0, 5, 2, by decide, by decide, by decide, ?_⟩
  haveI : NeZero (N + 1) := ⟨Nat.succ_ne_zero N⟩
  obtain ⟨_, hN2, hD⟩ := v025b_fixed_05 F
  let m := footVec (x 0) (x 5) (x 2)
  have hm_eq : m = V025b x := rfl
  have hUni_m : IsCyclicUnimodal (skipAt (fun i => ⟪x (c i), m⟫) 0) := by
    have heq : skipAt (fun i => ⟪x (c i), m⟫) 0 =
        fun j => Den025b x * skipAt (fun i => h025b x (c i)) 0 j + ⟪x 2, m⟫ := by
      ext j
      simp only [skipAt]
      dsimp only [m]
      rw [show footVec (x 0) (x 5) (x 2) = V025b x from rfl, h025b]
      have hDne : Den025b x ≠ 0 := hD.ne'
      simp_rw [inner_sub_left]; field_simp [hDne]; ring
    rw [heq]
    exact isCyclicUnimodal_pos_aff _ (Den025b x) ⟪x 2, m⟫ hD hUni
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h10 : (1 : ZMod (N + 1)) ≠ 0 := by
    intro h; have hd := congr_arg ZMod.val h
    have h1 : (1 : ZMod (N + 1)) = ((1 : ℕ) : ZMod (N + 1)) := by norm_num
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hd; omega
  have h20 : (2 : ZMod (N + 1)) ≠ 0 := by
    intro h; have hd := congr_arg ZMod.val h
    have h2 : (2 : ZMod (N + 1)) = ((2 : ℕ) : ZMod (N + 1)) := by norm_num
    rw [h2, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hd; omega
  have h21 : (2 : ZMod (N + 1)) ≠ 1 := by
    intro h
    have : (1 : ZMod (N + 1)) = 0 := by linear_combination h
    exact h10 this
  have hi0 : ∀ i : ZMod (N + 1), i ≠ 0 → ∀ t ∈ Dn, c i ∈ s0x_S24 t → c (i + 1) ∈ s0x_S24 t → t ≠ 2 := by
    intro i hi t _ hci hci1 ht; subst ht
    change c i ∈ ({0, 2, 5} : Finset (Fin 7)) at hci
    change c (i + 1) ∈ ({0, 2, 5} : Finset (Fin 7)) at hci1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hci hci1
    rcases hci with h0 | h2 | h5
    · exact hi (hc (h0.trans hc0.symm))
    · exact hc_no2 i h2
    · have hi1 : i = 1 := hc (h5.trans hc1.symm)
      subst hi1
      have h12' : (1 : ZMod (N + 1)) + 1 = 2 := by ring
      rw [h12'] at hci1
      rcases hci1 with h0' | h2' | h5'
      · exact h20 (hc (h0'.trans hc0.symm))
      · exact hc_no2 2 h2'
      · exact h21 (hc (h5'.trans hc1.symm))
  have hN2_ne : F.N 2 ≠ 0 := by
    intro h0; have hsub := F.inner_sub 2 1 0; rw [h0, inner_zero_left] at hsub
    linarith [F.neg 2 1 (by decide), F.zero 2 0 (by decide)]
  have h50ne : x 5 - x 0 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hx h) (by decide))
  have h02V : ⟪x 0 - x 2, V025b x⟫ = Den025b x := rfl
  have h52V : ⟪x 5 - x 2, V025b x⟫ = Den025b x := by
    rw [show x 5 - x 2 = (x 5 - x 0) + (x 0 - x 2) from by abel, inner_add_left,
      v025b_perp_50 x, zero_add, h02V]
  have h50V : ⟪x 5 - x 0, V025b x⟫ = 0 := v025b_perp_50 x
  have h20V : ⟪x 2 - x 0, V025b x⟫ = -Den025b x := by
    rw [show x 2 - x 0 = -(x 0 - x 2) from by abel, inner_neg_left, h02V]
  have hs_ne : det3 (x 5 - x 0) (x 2 - x 0) (F.N 2) ≠ 0 := by
    intro h0
    have h2 := det3_perp_identity' (x 5 - x 0) (F.N 2) (V025b x) (x 2 - x 0) (F.N 2)
      (by rw [F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide), sub_self])
      (by rw [real_inner_comm]; exact h50V)
    rw [h0, mul_zero] at h2
    have h20N2 : ⟪F.N 2, x 2 - x 0⟫ = 0 := by
      rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide), sub_self]
    have h20V' : ⟪V025b x, x 2 - x 0⟫ = -Den025b x := by rw [real_inner_comm]; exact h20V
    rw [h20N2, zero_mul, h20V', zero_sub] at h2
    have hpos : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ * (Den025b x * ⟪F.N 2, F.N 2⟫) :=
      mul_pos (real_inner_self_pos.mpr h50ne) (mul_pos hD (real_inner_self_pos.mpr hN2_ne))
    linarith
  let s : ℝ := if 0 < det3 (x 5 - x 0) (x 2 - x 0) (F.N 2) then 1 else -1
  have hs_pos : 0 < s * det3 (x 5 - x 0) (x 2 - x 0) (F.N 2) := by
    by_cases h : 0 < det3 (x 5 - x 0) (x 2 - x 0) (F.N 2)
    · simp [s, h]
    · simp [s, h]; exact lt_of_le_of_ne (not_lt.mp h) hs_ne
  have hc2_2 : c 2 ∉ s0x_S24 2 := by
    change c 2 ∉ ({0, 2, 5} : Finset (Fin 7))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => h20 (hc (h.trans hc0.symm)), hc_no2 2, fun h => h21 (hc (h.trans hc1.symm))⟩
  have hVne : V025b x ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at h20V; linarith [hD]
  have hc20_det_ne : det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V025b x) ≠ 0 := by
    intro h0
    have hid := det3_perp_identity' (x 5 - x 0) (F.N 2) (V025b x) (x (c 2) - x 0) (V025b x)
      (by rw [F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide), sub_self])
      (by rw [real_inner_comm]; exact h50V)
    have hN2_c2 : ⟪F.N 2, x (c 2) - x 0⟫ < 0 := by
      rw [F.inner_sub, F.zero 2 0 (by decide), sub_zero]; exact F.neg 2 _ hc2_2
    have heq : det3 (x 5 - x 0) (x (c 2) - x 0) (V025b x) =
        det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V025b x) := by
      rw [hc0, hc1]; simp only [det3_expand, PiLp.sub_apply]; ring
    rw [heq, h0, mul_zero, hN2, mul_zero, sub_zero] at hid
    have hneg : ⟪x 5 - x 0, x 5 - x 0⟫ * (⟪F.N 2, x (c 2) - x 0⟫ * ⟪V025b x, V025b x⟫) < 0 :=
      mul_neg_of_pos_of_neg (real_inner_self_pos.mpr h50ne)
        (mul_neg_of_neg_of_pos hN2_c2 (real_inner_self_pos.mpr hVne))
    linarith
  let σ : ℝ := if 0 < det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by
    by_cases h : 0 < det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m <;> simp [σ, h]
  have hσ_pos : 0 < σ * det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m := by
    by_cases h : 0 < det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m
    · simp [σ, h]
    · simp [σ, h]; exact lt_of_le_of_ne (not_lt.mp h) hc20_det_ne
  refine ⟨N, inferInstance, c, σ, s, hN, hσ, hc0, hc1, ?_, ?_, ?_, hUni_m⟩
  · have hid := det3_perp_identity (x 5 - x 0) (F.N 2) (V025b x) (x (c 2) - x 0) (V025b x)
      (by rw [F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide), sub_self])
      (by rw [real_inner_comm]; exact h50V)
    have hN2_c2 : ⟪F.N 2, x (c 2) - x 0⟫ < 0 := by
      rw [F.inner_sub, F.zero 2 0 (by decide), sub_zero]; exact F.neg 2 _ hc2_2
    rw [hN2, mul_zero, sub_zero] at hid
    have hlhs : ⟪x 5 - x 0, x 5 - x 0⟫ * (⟪F.N 2, x (c 2) - x 0⟫ * ⟪V025b x, V025b x⟫) < 0 :=
      mul_neg_of_pos_of_neg (real_inner_self_pos.mpr h50ne)
        (mul_neg_of_neg_of_pos hN2_c2 (real_inner_self_pos.mpr hVne))
    have hrhs : det3 (x 5 - x 0) (F.N 2) (V025b x) *
        det3 (x 5 - x 0) (x (c 2) - x 0) (V025b x) =
        -(det3 (F.N 2) (x 5 - x 0) (V025b x) *
          det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V025b x)) := by
      rw [hc0, hc1]; simp only [det3_expand, PiLp.sub_apply]; ring
    rw [← hm_eq] at hid hlhs hrhs
    have hsame_m : 0 < det3 (F.N 2) (x 5 - x 0) m *
        det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m := by linarith
    refine mul_pos_of_sq_mul_pos (a := det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m) ?_
    nlinarith [mul_pos hσ_pos hsame_m,
      show (σ * det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m) *
          (det3 (F.N 2) (x 5 - x 0) m * det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m) =
        (det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m) ^ 2 *
          (σ * det3 (F.N 2) (x 5 - x 0) m) from by ring]
  · intro q hq hq0 hq5
    change q ∈ ({0, 2, 5} : Finset (Fin 7)) at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact absurd rfl hq0
    · exact hs_pos
    · exact absurd rfl hq5
  · have hstep : ∀ i : ZMod (N + 1), i ≠ 0 →
        0 < σ * det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) m →
        ∀ q : Fin 7, x q ≠ x (c i) → x q ≠ x (c (i + 1)) →
          0 < σ * det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) m := by
      intro i hi hbase q hq1 hq2
      have hqi : q ≠ c i := fun h => hq1 (by rw [h])
      have hqi1 : q ≠ c (i + 1) := fun h => hq2 (by rw [h])
      have him1 : c (i - 1) ≠ c i := fun h => h10 (by have := hc h; linear_combination -this)
      have him1' : c (i - 1) ≠ c (i + 1) := fun h => h20 (by have := hc h; linear_combination -this)
      have hsame_m := det3_edge_same_sign_of_cyc_025b hN F hc hcyc hU hD_fac i (hi0 i hi)
        q (c (i - 1)) hqi hqi1 him1 him1'
      rw [← hm_eq] at hsame_m
      have hne0 : det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) m ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hbase; exact lt_irrefl _ hbase
      refine mul_pos_of_sq_mul_pos
        (a := det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) m) ?_
      nlinarith [mul_pos hbase hsame_m,
        show (σ * det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) m) *
            (det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) m *
              det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) m) =
          (det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) m) ^ 2 *
            (σ * det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) m) from by ring]
    have hnat : ∀ n : ℕ, 1 ≤ n → n ≤ N →
        0 < σ * det3 (x (c ((n : ZMod (N + 1)) + 1)) - x (c (n : ZMod (N + 1))))
          (x (c ((n : ZMod (N + 1)) - 1)) - x (c (n : ZMod (N + 1)))) m := by
      intro n hn1 hnN
      induction n with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le hn1 with hk | hk
        · have hk0 : k = 0 := by omega
          subst hk0
          have h1c : ((0 + 1 : ℕ) : ZMod (N + 1)) = 1 := by simp
          rw [h1c, show (1 : ZMod (N + 1)) + 1 = 2 from by ring,
            show (1 : ZMod (N + 1)) - 1 = 0 from by ring]
          exact hσ_pos
        · have hk1 : 1 ≤ k := by omega
          have hkN : k ≤ N := by omega
          have ihk := ih hk1 hkN
          have hk_ne : (k : ZMod (N + 1)) ≠ 0 := by
            intro h0; have := congrArg ZMod.val h0
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at this; omega
          have hk2_ne_k : x (c ((k : ZMod (N + 1)) + 2)) ≠ x (c (k : ZMod (N + 1))) := by
            intro h; apply h20; have := hc (hx h); linear_combination this
          have hk2_ne_k1 : x (c ((k : ZMod (N + 1)) + 2)) ≠ x (c ((k : ZMod (N + 1)) + 1)) := by
            intro h; apply h10; have := hc (hx h); linear_combination this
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
      by_contra h; have h0 : i.val = 0 := by omega
      exact hi (by rw [← ZMod.natCast_zmod_val i, h0, Nat.cast_zero])
    have hvalN : i.val ≤ N := Nat.le_of_lt_succ (ZMod.val_lt i)
    have hbase := hnat i.val hval1 hvalN
    rw [ZMod.natCast_zmod_val] at hbase
    exact hstep i hi hbase q hq1 hq2

/-! ### 3. The 13 realizable rims of `LC025_05` and A317's `I4`, `I3` certificates -/

private def r0534   : ZMod 4 → Fin 7 := ![0, 5, 3, 4]
private def r0536   : ZMod 4 → Fin 7 := ![0, 5, 3, 6]
private def r0526   : ZMod 4 → Fin 7 := ![0, 5, 2, 6]
private def r05234  : ZMod 5 → Fin 7 := ![0, 5, 2, 3, 4]
private def r05364  : ZMod 5 → Fin 7 := ![0, 5, 3, 6, 4]
private def r05346  : ZMod 5 → Fin 7 := ![0, 5, 3, 4, 6]
private def r05236  : ZMod 5 → Fin 7 := ![0, 5, 2, 3, 6]
private def r05264  : ZMod 5 → Fin 7 := ![0, 5, 2, 6, 4]
private def r05326  : ZMod 5 → Fin 7 := ![0, 5, 3, 2, 6]
private def r052364 : ZMod 6 → Fin 7 := ![0, 5, 2, 3, 6, 4]
private def r052346 : ZMod 6 → Fin 7 := ![0, 5, 2, 3, 4, 6]
private def r052634 : ZMod 6 → Fin 7 := ![0, 5, 2, 6, 3, 4]
private def r053264 : ZMod 6 → Fin 7 := ![0, 5, 3, 2, 6, 4]

private theorem inj_r0534   : Function.Injective r0534   := by decide
private theorem inj_r0536   : Function.Injective r0536   := by decide
private theorem inj_r0526   : Function.Injective r0526   := by decide
private theorem inj_r05234  : Function.Injective r05234  := by decide
private theorem inj_r05364  : Function.Injective r05364  := by decide
private theorem inj_r05346  : Function.Injective r05346  := by decide
private theorem inj_r05236  : Function.Injective r05236  := by decide
private theorem inj_r05264  : Function.Injective r05264  := by decide
private theorem inj_r05326  : Function.Injective r05326  := by decide
private theorem inj_r052364 : Function.Injective r052364 := by decide
private theorem inj_r052346 : Function.Injective r052346 := by decide
private theorem inj_r052634 : Function.Injective r052634 := by decide
private theorem inj_r053264 : Function.Injective r053264 := by decide

private theorem cyc_r1  : S0xCycUD s0x_S24 r0534   {3}             {0, 1, 2, 4, 5, 6, 7, 8} := by decide
private theorem cyc_r2  : S0xCycUD s0x_S24 r0536   {3, 4, 8}       {0, 1, 2, 5, 6, 7}       := by decide
private theorem cyc_r3  : S0xCycUD s0x_S24 r0526   {3, 4, 6, 7, 8} {0, 1, 2, 5}             := by decide
private theorem cyc_r4  : S0xCycUD s0x_S24 r05234  {3, 6}          {0, 1, 2, 4, 5, 7, 8}    := by decide
private theorem cyc_r5  : S0xCycUD s0x_S24 r05364  {3, 8}          {0, 1, 2, 4, 5, 6, 7}    := by decide
private theorem cyc_r6  : S0xCycUD s0x_S24 r05346  {3, 4}          {0, 1, 2, 5, 6, 7, 8}    := by decide
private theorem cyc_r7  : S0xCycUD s0x_S24 r05236  {3, 4, 6, 8}    {0, 1, 2, 5, 7}          := by decide
private theorem cyc_r8  : S0xCycUD s0x_S24 r05264  {3, 6, 7, 8}    {0, 1, 2, 4, 5}          := by decide
private theorem cyc_r9  : S0xCycUD s0x_S24 r05326  {3, 4, 7, 8}    {0, 1, 2, 5, 6}          := by decide
private theorem cyc_r10 : S0xCycUD s0x_S24 r052364 {3, 6, 8}       {0, 1, 2, 4, 5, 7}       := by decide
private theorem cyc_r11 : S0xCycUD s0x_S24 r052346 {3, 4, 6}       {0, 1, 2, 5, 7, 8}       := by decide
private theorem cyc_r12 : S0xCycUD s0x_S24 r052634 {3, 6, 7}       {0, 1, 2, 4, 5, 8}       := by decide
private theorem cyc_r13 : S0xCycUD s0x_S24 r053264 {3, 7, 8}       {0, 1, 2, 4, 5, 6}       := by decide

/-- **A317 `I4` certificate for `LC025_05`**: kills `(D, D, U, D)` and `(U, D, U, D)`. -/
private theorem i4_025b_contra {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hf7 : 0 < ⟪F.N 7, V025b x⟫) (hf3 : 0 ≤ ⟪F.N 3, V025b x⟫)
    (hf6 : ⟪F.N 6, V025b x⟫ ≤ 0) (hf8 : ⟪F.N 8, V025b x⟫ ≤ 0) : False := by
  have h85 : 0 < -⟪F.N 8, x 5 - x 3⟫ := by
    rw [F.inner_sub, F.zero 8 3 (by decide), sub_zero]; exact neg_pos.mpr (F.neg 8 5 (by decide))
  have h64 : 0 < -⟪F.N 6, x 4 - x 3⟫ := by
    rw [F.inner_sub, F.zero 6 3 (by decide), sub_zero]; exact neg_pos.mpr (F.neg 6 4 (by decide))
  have h75 : 0 < -⟪F.N 7, x 5 - x 3⟫ := by
    rw [F.inner_sub, F.zero 7 3 (by decide), sub_zero]; exact neg_pos.mpr (F.neg 7 5 (by decide))
  have h74 : 0 < -⟪F.N 7, x 4 - x 3⟫ := by
    rw [F.inner_sub, F.zero 7 3 (by decide), sub_zero]; exact neg_pos.mpr (F.neg 7 4 (by decide))
  have h82 : 0 < -⟪F.N 8, x 2 - x 3⟫ := by
    rw [F.inner_sub, F.zero 8 3 (by decide), sub_zero]; exact neg_pos.mpr (F.neg 8 2 (by decide))
  have h32 : 0 < -⟪F.N 3, x 2 - x 3⟫ := by
    rw [F.inner_sub, F.zero 3 3 (by decide), sub_zero]; exact neg_pos.mpr (F.neg 3 2 (by decide))
  let α7 := (-⟪F.N 8, x 5 - x 3⟫) * (-⟪F.N 6, x 4 - x 3⟫)
  let β8 := (-⟪F.N 7, x 5 - x 3⟫) * (-⟪F.N 6, x 4 - x 3⟫)
  let β6 := (-⟪F.N 8, x 5 - x 3⟫) * (-⟪F.N 7, x 4 - x 3⟫)
  let α3 := β8 * (-⟪F.N 8, x 2 - x 3⟫) / (-⟪F.N 3, x 2 - x 3⟫)
  have hα7 : 0 < α7 := mul_pos h85 h64
  have hβ8 : 0 < β8 := mul_pos h75 h64
  have hβ6 : 0 < β6 := mul_pos h85 h74
  have hα3 : 0 < α3 := div_pos (mul_pos hβ8 h82) h32
  let W : ℝ³ := α3 • F.N 3 + α7 • F.N 7 - β6 • F.N 6 - β8 • F.N 8
  have hW5 : ⟪W, x 5 - x 3⟫ = 0 := by
    have z35 : ⟪F.N 3, x 5 - x 3⟫ = 0 := by rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 3 (by decide), sub_self]
    have z65 : ⟪F.N 6, x 5 - x 3⟫ = 0 := by rw [F.inner_sub, F.zero 6 5 (by decide), F.zero 6 3 (by decide), sub_self]
    simp only [W, inner_sub_left, inner_add_left, real_inner_smul_left, z35, z65, mul_zero, zero_add, sub_zero]
    dsimp only [α7, β8]; ring
  have hW4 : ⟪W, x 4 - x 3⟫ = 0 := by
    have z34 : ⟪F.N 3, x 4 - x 3⟫ = 0 := by rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 3 (by decide), sub_self]
    have z84 : ⟪F.N 8, x 4 - x 3⟫ = 0 := by rw [F.inner_sub, F.zero 8 4 (by decide), F.zero 8 3 (by decide), sub_self]
    simp only [W, inner_sub_left, inner_add_left, real_inner_smul_left, z34, z84, mul_zero, zero_add, sub_zero]
    dsimp only [α7, β6]; ring
  have hW2 : ⟪W, x 2 - x 3⟫ = 0 := by
    have z62 : ⟪F.N 6, x 2 - x 3⟫ = 0 := by rw [F.inner_sub, F.zero 6 2 (by decide), F.zero 6 3 (by decide), sub_self]
    have z72 : ⟪F.N 7, x 2 - x 3⟫ = 0 := by rw [F.inner_sub, F.zero 7 2 (by decide), F.zero 7 3 (by decide), sub_self]
    simp only [W, inner_sub_left, inner_add_left, real_inner_smul_left, z62, z72, mul_zero, add_zero, sub_zero]
    dsimp only [α3]
    have h32nz : ⟪F.N 3, x 2 - x 3⟫ ≠ 0 := by linarith
    field_simp [h32nz]; ring
  have hW0 : W = 0 := by
    have hdet : det3 (x 5 - x 3) (x 4 - x 3) (x 2 - x 3) ≠ 0 := by
      have hid := det3_perp_identity' (x 5 - x 3) (F.N 3) (F.N 6) (x 4 - x 3) (x 2 - x 3)
        (by rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 3 (by decide), sub_self])
        (by rw [F.inner_sub, F.zero 6 5 (by decide), F.zero 6 3 (by decide), sub_self])
      have z34 : ⟪F.N 3, x 4 - x 3⟫ = 0 := by rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 3 (by decide), sub_self]
      have z62 : ⟪F.N 6, x 2 - x 3⟫ = 0 := by rw [F.inner_sub, F.zero 6 2 (by decide), F.zero 6 3 (by decide), sub_self]
      rw [z34, zero_mul, zero_sub] at hid
      intro h0; rw [h0, mul_zero] at hid
      have h53ne : x 5 - x 3 ≠ 0 := sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide))
      have hpos : 0 < ⟪x 5 - x 3, x 5 - x 3⟫ * ((-⟪F.N 6, x 4 - x 3⟫) * (-⟪F.N 3, x 2 - x 3⟫)) :=
        mul_pos (real_inner_self_pos.mpr h53ne) (mul_pos h64 h32)
      linarith
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![WithLp.ofLp (x 5 - x 3), WithLp.ofLp (x 4 - x 3), WithLp.ofLp (x 2 - x 3)]
    have hMdet : M.det ≠ 0 := by
      rw [show M.det = det3 (x 5 - x 3) (x 4 - x 3) (x 2 - x 3) from by
        simp [M, det3_expand, Matrix.det_fin_three]; ring]; exact hdet
    have hMW : M *ᵥ (WithLp.ofLp W) = 0 := by
      ext i; fin_cases i
      · simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_three, real_inner_comm] using hW5
      · simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_three, real_inner_comm] using hW4
      · simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_three, real_inner_comm] using hW2
    have hu := isUnit_iff_ne_zero.2 hMdet
    have hinv := congrArg (M⁻¹ *ᵥ ·) hMW
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact congrArg (WithLp.toLp 2) hinv
  have hW_pos : 0 < ⟪W, V025b x⟫ := by
    simp only [W, inner_sub_left, inner_add_left, real_inner_smul_left]
    nlinarith [mul_nonneg hα3.le hf3, mul_pos hα7 hf7, mul_nonpos_of_nonneg_of_nonpos hβ6.le hf6,
      mul_nonpos_of_nonneg_of_nonpos hβ8.le hf8]
  rw [hW0, inner_zero_left] at hW_pos
  exact lt_irrefl _ hW_pos

/-- **A317 `I3` certificate for `LC025_05`**: kills `(U, U, U, D)` (`1 D, 5 D, 4 U, 7 U, 8 D`). -/
private theorem i3_025b_contra {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (H : Facts (Yf x) s t)
    (hf1 : ⟪F.N 1, V025b x⟫ < 0) (hf5 : ⟪F.N 5, V025b x⟫ < 0)
    (hf4 : 0 ≤ ⟪F.N 4, V025b x⟫) (hf7 : 0 ≤ ⟪F.N 7, V025b x⟫) (hf8 : ⟪F.N 8, V025b x⟫ ≤ 0) : False := by
  let a := Yf x 4 0; let b := Yf x 4 1; let c := Yf x 4 2
  let p := Yf x 3 0; let q := Yf x 3 1; let r := Yf x 3 2
  have hqa_bp : 0 < q * a - b * p := by
    have he1 := H.e1
    simp only [H.hY1, H.hY6] at he1
    dsimp only [a, b, c, p, q, r] at *
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at he1
    linarith
  have h1V : 0 < ⟪F.N 1, -V025b x⟫ := by rw [inner_neg_right]; exact neg_pos.mpr hf1
  have h5V : 0 < ⟪F.N 5, -V025b x⟫ := by rw [inner_neg_right]; exact neg_pos.mpr hf5
  have h4V : ⟪F.N 4, -V025b x⟫ ≤ 0 := by rw [inner_neg_right]; exact neg_nonpos.mpr hf4
  have h7V : ⟪F.N 7, -V025b x⟫ ≤ 0 := by rw [inner_neg_right]; exact neg_nonpos.mpr hf7
  have h8V : 0 ≤ ⟪F.N 8, -V025b x⟫ := by rw [inner_neg_right]; exact neg_nonneg.mpr hf8
  have h12 : 0 < -F.f 1 (x 2) := neg_pos.mpr (F.neg 1 2 (by decide))
  have h50 : 0 < -F.f 5 (x 0) := neg_pos.mpr (F.neg 5 0 (by decide))
  have h42 : 0 < -F.f 4 (x 2) := neg_pos.mpr (F.neg 4 2 (by decide))
  have h45 : 0 < -F.f 4 (x 5) := neg_pos.mpr (F.neg 4 5 (by decide))
  have h70 : 0 < -F.f 7 (x 0) := neg_pos.mpr (F.neg 7 0 (by decide))
  have h71 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  have h80 : 0 < -F.f 8 (x 0) := neg_pos.mpr (F.neg 8 0 (by decide))
  have h81 : 0 < -F.f 8 (x 1) := neg_pos.mpr (F.neg 8 1 (by decide))
  have h82 : 0 < -F.f 8 (x 2) := neg_pos.mpr (F.neg 8 2 (by decide))
  have h85 : 0 < -F.f 8 (x 5) := neg_pos.mpr (F.neg 8 5 (by decide))
  have ev73 := fac_eval_Yf F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev73
  have h73' : p * (-F.f 7 (x 0)) = (p + q + r - 1) * (-F.f 7 (x 1)) := by
    dsimp only [p, q, r]; linear_combination ev73
  have ev83 := fac_eval_Yf F 8 3
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at ev83
  have h83' : p * (-F.f 8 (x 0)) + q * (-F.f 8 (x 2)) = (p + q + r - 1) * (-F.f 8 (x 1)) := by
    dsimp only [p, q, r]; linear_combination ev83
  have ev84 := fac_eval_Yf F 8 4
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at ev84
  have h84' : a * (-F.f 8 (x 0)) + b * (-F.f 8 (x 2)) = (a + b + c - 1) * (-F.f 8 (x 1)) := by
    dsimp only [a, b, c]; linear_combination ev84
  have hpqr_pos : 0 < p + q + r - 1 := by
    have hpos : 0 < (p + q + r - 1) * (-F.f 7 (x 1)) := by rw [← h73']; exact mul_pos H.p30 h70
    exact (mul_pos_iff.mp hpos).resolve_right (fun ⟨h, _⟩ => by linarith) |>.1
  have habc_pos : 0 < a + b + c - 1 := by
    have hpos : 0 < (a + b + c - 1) * (-F.f 8 (x 1)) := by
      rw [← h84']; exact add_pos (mul_pos H.p40 h80) (mul_pos H.p41 h82)
    exact (mul_pos_iff.mp hpos).resolve_right (fun ⟨h, _⟩ => by linarith) |>.1
  -- Express `-V025b x` in `frameE x 1 0 2 6` coords `![-U0, -U2, -U6]`
  have hE := frameE_det_ne_of_fac F
  let u : Fin 3 → ℝ := (frameE x 1 0 2 6)⁻¹ *ᵥ WithLp.ofLp (-V025b x)
  let U0 := -(u 0); let U2 := -(u 1); let U6 := -(u 2)
  have hV_emb : -V025b x = emb (frameE x 1 0 2 6) ![-U0, -U2, -U6] := by
    have hu_eq : ![-U0, -U2, -U6] = u := by ext i; fin_cases i <;> simp [U0, U2, U6]
    rw [hu_eq]
    apply WithLp.ofLp_injective
    simp only [emb, WithLp.ofLp_toLp]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hE), Matrix.one_mulVec]
  have hN1U : ⟪F.N 1, -V025b x⟫ = (-F.f 1 (x 2)) * U2 := by
    rw [hV_emb, emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 1 0 1, F.zero 1 0 (by decide), F.zero 1 1 (by decide), sub_self,
      F.inner_sub 1 2 1, F.zero 1 1 (by decide), sub_zero,
      F.inner_sub 1 6 1, F.zero 1 6 (by decide), F.zero 1 1 (by decide), sub_self]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hN5U : ⟪F.N 5, -V025b x⟫ = (-F.f 5 (x 0)) * U0 := by
    rw [hV_emb, emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 5 0 1, F.zero 5 1 (by decide), sub_zero,
      F.inner_sub 5 2 1, F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_self,
      F.inner_sub 5 6 1, F.zero 5 6 (by decide), F.zero 5 1 (by decide), sub_self]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hU2 : 0 < U2 := by
    rw [hN1U] at h1V; exact (mul_pos_iff.mp h1V).resolve_right (fun ⟨h, _⟩ => by linarith) |>.2
  have ev44 := fac_eval_Yf F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev44
  have hf42 : b * ⟪F.N 4, x 2 - x 1⟫ = (1 - a - c) * (-F.f 4 (x 1)) := by
    rw [F.inner_sub]; dsimp only [a, b, c]; linear_combination -ev44
  have hf70 : p * ⟪F.N 7, x 0 - x 1⟫ = (1 - q - r) * (-F.f 7 (x 1)) := by
    rw [F.inner_sub]; dsimp only [p, q, r]; linear_combination -ev73
  have hN4U : b * ⟪F.N 4, -V025b x⟫ = (-F.f 4 (x 1)) * (b * (-U0) + (1 - a - c) * (-U2) + b * (-U6)) := by
    rw [hV_emb, emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 4 0 1, F.zero 4 0 (by decide), zero_sub,
      F.inner_sub 4 6 1, F.zero 4 6 (by decide), zero_sub]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (-U2) * hf42
  have hN7U : p * ⟪F.N 7, -V025b x⟫ = (-F.f 7 (x 1)) * ((1 - q - r) * (-U0) + p * (-U2) + p * (-U6)) := by
    rw [hV_emb, emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 7 2 1, F.zero 7 2 (by decide), zero_sub,
      F.inner_sub 7 6 1, F.zero 7 6 (by decide), zero_sub]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (-U0) * hf70
  have hN8U : ⟪F.N 8, -V025b x⟫ =
      (-U0) * ((-F.f 8 (x 1)) - (-F.f 8 (x 0))) +
      (-U2) * ((-F.f 8 (x 1)) - (-F.f 8 (x 2))) +
      (-U6) * (-F.f 8 (x 1)) := by
    rw [hV_emb, emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 8 0 1, F.inner_sub 8 2 1, F.inner_sub 8 6 1, F.zero 8 6 (by decide), zero_sub]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have h4_1 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have hid48 : (-F.f 4 (x 1)) * (b * ⟪F.N 8, -V025b x⟫) - (-F.f 8 (x 1)) * (b * ⟪F.N 4, -V025b x⟫) =
      (-F.f 4 (x 1)) * (-F.f 8 (x 0)) * (b * U0 - a * U2) := by
    rw [hN8U, hN4U]; linear_combination (-F.f 4 (x 1)) * U2 * h84'
  have hid78 : (-F.f 7 (x 1)) * (p * ⟪F.N 8, -V025b x⟫) - (-F.f 8 (x 1)) * (p * ⟪F.N 7, -V025b x⟫) =
      (-F.f 7 (x 1)) * (-F.f 8 (x 2)) * (p * U2 - q * U0) := by
    rw [hN8U, hN7U]; linear_combination (-F.f 7 (x 1)) * U0 * h83'
  have haU2_le_bU0 : a * U2 ≤ b * U0 := by
    have t1 : 0 ≤ (-F.f 4 (x 1)) * (b * ⟪F.N 8, -V025b x⟫) :=
      mul_nonneg h4_1.le (mul_nonneg H.p41.le h8V)
    have t2 : (-F.f 8 (x 1)) * (b * ⟪F.N 4, -V025b x⟫) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h81.le (mul_nonpos_of_nonneg_of_nonpos H.p41.le h4V)
    have h1 : 0 ≤ (-F.f 4 (x 1)) * (b * ⟪F.N 8, -V025b x⟫) - (-F.f 8 (x 1)) * (b * ⟪F.N 4, -V025b x⟫) :=
      by linarith only [t1, t2]
    rw [hid48] at h1
    by_contra hlt; push Not at hlt
    have hneg : (-F.f 4 (x 1)) * (-F.f 8 (x 0)) * (b * U0 - a * U2) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos h4_1 h80) (sub_neg.mpr hlt)
    linarith only [h1, hneg]
  have hqU0_le_pU2 : q * U0 ≤ p * U2 := by
    have t1 : 0 ≤ (-F.f 7 (x 1)) * (p * ⟪F.N 8, -V025b x⟫) :=
      mul_nonneg h71.le (mul_nonneg H.p30.le h8V)
    have t2 : (-F.f 8 (x 1)) * (p * ⟪F.N 7, -V025b x⟫) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h81.le (mul_nonpos_of_nonneg_of_nonpos H.p30.le h7V)
    have h1 : 0 ≤ (-F.f 7 (x 1)) * (p * ⟪F.N 8, -V025b x⟫) - (-F.f 8 (x 1)) * (p * ⟪F.N 7, -V025b x⟫) :=
      by linarith only [t1, t2]
    rw [hid78] at h1
    by_contra hlt; push Not at hlt
    have hneg : (-F.f 7 (x 1)) * (-F.f 8 (x 2)) * (p * U2 - q * U0) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos h71 h82) (sub_neg.mpr hlt)
    linarith only [h1, hneg]
  have hm1 : q * (a * U2) ≤ q * (b * U0) := mul_le_mul_of_nonneg_left haU2_le_bU0 H.p31.le
  have hm2 : b * (q * U0) ≤ b * (p * U2) := mul_le_mul_of_nonneg_left hqU0_le_pU2 H.p41.le
  have hqa_le_bp : q * a * U2 ≤ b * p * U2 := by linarith only [hm1, hm2]
  have hpos : 0 < (q * a - b * p) * U2 := mul_pos hqa_bp hU2
  linarith only [hqa_le_bp, hpos]

/-! ### 4. `LC025bTie`, `LC025bFail`, `G0d_lc025b_or_fail`, and `G0d_lc046b_or_fail` -/

def LC025bTie (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 4, V025b x⟫ = 0 ∨ ⟪F.N 6, V025b x⟫ = 0 ∨ ⟪F.N 7, V025b x⟫ = 0 ∨
  ⟪F.N 8, V025b x⟫ = 0 ∨
  ∃ i ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), ∃ j ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)),
    i ≠ j ∧ h025b x i = h025b x j

abbrev AltQuad025b (a b c d : ℝ) : Prop :=
  (b < a ∧ b < c ∧ d < a ∧ d < c) ∨ (a < b ∧ a < d ∧ c < b ∧ c < d)

private theorem altQuad025b_rot {a b c d : ℝ} (h : AltQuad025b a b c d) : AltQuad025b b c d a := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inr ⟨h2, h1, h4, h3⟩
  · exact Or.inl ⟨h3, h4, h1, h2⟩

def LC025bFail (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  let h := h025b x
  let V := V025b x
  -- #4: 0-5-2-3-4 (D,U,D,D)
  (⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ ⟪F.N 7, V⟫ < 0 ∧ ⟪F.N 8, V⟫ < 0 ∧
    AltQuad025b (h 5) (h 2) (h 3) (h 4)) ∨
  -- #5: 0-5-3-6-4 (D,D,D,U)
  (⟪F.N 4, V⟫ < 0 ∧ ⟪F.N 6, V⟫ < 0 ∧ ⟪F.N 7, V⟫ < 0 ∧ 0 < ⟪F.N 8, V⟫ ∧
    AltQuad025b (h 5) (h 3) (h 6) (h 4)) ∨
  -- #6: 0-5-3-4-6 (U,D,D,D)
  (0 < ⟪F.N 4, V⟫ ∧ ⟪F.N 6, V⟫ < 0 ∧ ⟪F.N 7, V⟫ < 0 ∧ ⟪F.N 8, V⟫ < 0 ∧
    AltQuad025b (h 5) (h 3) (h 4) (h 6)) ∨
  -- #7: 0-5-2-3-6 (U,U,D,U)
  (0 < ⟪F.N 4, V⟫ ∧ 0 < ⟪F.N 6, V⟫ ∧ ⟪F.N 7, V⟫ < 0 ∧ 0 < ⟪F.N 8, V⟫ ∧
    AltQuad025b (h 5) (h 2) (h 3) (h 6)) ∨
  -- #8: 0-5-2-6-4 (D,U,U,U)
  (⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ 0 < ⟪F.N 7, V⟫ ∧ 0 < ⟪F.N 8, V⟫ ∧
    AltQuad025b (h 5) (h 2) (h 6) (h 4)) ∨
  -- #9: 0-5-3-2-6 (U,D,U,U)
  (0 < ⟪F.N 4, V⟫ ∧ ⟪F.N 6, V⟫ < 0 ∧ 0 < ⟪F.N 7, V⟫ ∧ 0 < ⟪F.N 8, V⟫ ∧
    AltQuad025b (h 5) (h 3) (h 2) (h 6)) ∨
  -- #10: 0-5-2-3-6-4 (D,U,D,U)
  (⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ ⟪F.N 7, V⟫ < 0 ∧ 0 < ⟪F.N 8, V⟫ ∧
    (AltQuad025b (h 5) (h 2) (h 3) (h 6) ∨ AltQuad025b (h 5) (h 2) (h 3) (h 4) ∨
     AltQuad025b (h 5) (h 2) (h 6) (h 4) ∨ AltQuad025b (h 5) (h 3) (h 6) (h 4) ∨
     AltQuad025b (h 2) (h 3) (h 6) (h 4))) ∨
  -- #11: 0-5-2-3-4-6 (U,U,D,D)
  (0 < ⟪F.N 4, V⟫ ∧ 0 < ⟪F.N 6, V⟫ ∧ ⟪F.N 7, V⟫ < 0 ∧ ⟪F.N 8, V⟫ < 0 ∧
    (AltQuad025b (h 5) (h 2) (h 3) (h 4) ∨ AltQuad025b (h 5) (h 2) (h 3) (h 6) ∨
     AltQuad025b (h 5) (h 2) (h 4) (h 6) ∨ AltQuad025b (h 5) (h 3) (h 4) (h 6) ∨
     AltQuad025b (h 2) (h 3) (h 4) (h 6))) ∨
  -- #12: 0-5-2-6-3-4 (D,U,U,D)
  (⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ 0 < ⟪F.N 7, V⟫ ∧ ⟪F.N 8, V⟫ < 0 ∧
    (AltQuad025b (h 5) (h 2) (h 6) (h 3) ∨ AltQuad025b (h 5) (h 2) (h 6) (h 4) ∨
     AltQuad025b (h 5) (h 2) (h 3) (h 4) ∨ AltQuad025b (h 5) (h 6) (h 3) (h 4) ∨
     AltQuad025b (h 2) (h 6) (h 3) (h 4))) ∨
  -- #13: 0-5-3-2-6-4 (D,D,U,U)
  (⟪F.N 4, V⟫ < 0 ∧ ⟪F.N 6, V⟫ < 0 ∧ 0 < ⟪F.N 7, V⟫ ∧ 0 < ⟪F.N 8, V⟫ ∧
    (AltQuad025b (h 5) (h 3) (h 2) (h 6) ∨ AltQuad025b (h 5) (h 3) (h 2) (h 4) ∨
     AltQuad025b (h 5) (h 3) (h 6) (h 4) ∨ AltQuad025b (h 5) (h 2) (h 6) (h 4) ∨
     AltQuad025b (h 3) (h 2) (h 6) (h 4)))

private theorem lexAny_of_v025b_clauses {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {c : ZMod k → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V025b x⟫)
    (hD_fac : ∀ t ∈ Dn, t ≠ 2 → ⟪F.N t, V025b x⟫ < 0)
    (h2V : ⟪F.N 2, V025b x⟫ = 0)
    (d2 : ℝ³)
    (hLex : ∀ (B : ZMod k) (b' c' d' : ℕ), 0 < b' → b' < c' → c' < d' → d' < k →
      Minimality.GenQuad.LexClause (x (c (B + b'))) (x (c (B + d'))) (x (c B)) (x (c (B + c')))
        (V025b x) (-F.N 2) d2) :
    Gen.LexAny F := by
  have hN2 : F.N 2 ≠ 0 := by
    intro h0; have hsub := F.inner_sub 2 1 0; rw [h0, inner_zero_left] at hsub
    linarith [F.neg 2 1 (by decide), F.zero 2 0 (by decide)]
  refine Minimality.GenQuad.lexAny_of_clauses F hk hc hcyc (V025b x) (-F.N 2) d2
    (fun t ht => Or.inl (hU t ht))
    (fun t ht => by
      by_cases ht2 : t = 2
      · subst ht2
        refine Or.inr ⟨by rw [h2V, neg_zero], Or.inl ?_⟩
        simp only [inner_neg_right, neg_neg]
        exact real_inner_self_pos.mpr hN2
      · exact Or.inl (by linarith [hD_fac t ht ht2]))
    hLex

private theorem lexClause_of_v025b_strict {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hD : 0 < Den025b x) {p q r s : Fin 7} (d2 : ℝ³)
    (h : ¬ (h025b x p ≤ h025b x r ∧ h025b x p ≤ h025b x s ∧ h025b x q ≤ h025b x r ∧ h025b x q ≤ h025b x s)) :
    Minimality.GenQuad.LexClause (x p) (x q) (x r) (x s) (V025b x) (-F.N 2) d2 := by
  refine Minimality.GenQuad.lexClause_of_notM ?_
  intro ⟨h1, h2, h3, h4⟩
  apply h
  have hle : ∀ a b, ⟪x a, V025b x⟫ ≤ ⟪x b, V025b x⟫ → h025b x a ≤ h025b x b := by
    intro a b hab
    have hsub : ⟪x a - x 2, V025b x⟫ ≤ ⟪x b - x 2, V025b x⟫ := by
      rw [inner_sub_left, inner_sub_left]; linarith
    exact div_le_div_of_nonneg_right hsub hD.le
  exact ⟨hle _ _ h1, hle _ _ h2, hle _ _ h3, hle _ _ h4⟩

private theorem lexClause_of_quad025b_ne {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hD : 0 < Den025b x) {p q r s : Fin 7} (d2 : ℝ³)
    (hpr : h025b x p ≠ h025b x r) (hps : h025b x p ≠ h025b x s)
    (hqr : h025b x q ≠ h025b x r) (hqs : h025b x q ≠ h025b x s)
    (hno : ¬ AltQuad025b (h025b x r) (h025b x p) (h025b x s) (h025b x q)) :
    Minimality.GenQuad.LexClause (x p) (x q) (x r) (x s) (V025b x) (-F.N 2) d2 := by
  refine lexClause_of_v025b_strict F hD d2 ?_
  rintro ⟨h1, h2, h3, h4⟩
  exact hno (Or.inl ⟨lt_of_le_of_ne h1 hpr, lt_of_le_of_ne h2 hps, lt_of_le_of_ne h3 hqr, lt_of_le_of_ne h4 hqs⟩)

private theorem lexLt3_0_5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Minimality.LexCell.LexLt3 (⟪x 5, V025b x⟫, ⟪x 5, -F.N 2⟫, ⟪x 5, x 0 - x 5⟫)
               (⟪x 0, V025b x⟫, ⟪x 0, -F.N 2⟫, ⟪x 0, x 0 - x 5⟫) := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h50 : x 0 - x 5 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hx h) (by decide))
  refine Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩
  · have := v025b_perp_50 x; rw [inner_sub_left] at this; linarith
  · have hsub : ⟪x 5 - x 0, -F.N 2⟫ = 0 := by
      rw [real_inner_comm, inner_neg_left, F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide), sub_self, neg_zero]
    rw [inner_sub_left] at hsub; linarith
  · have := real_inner_self_pos.mpr h50
    rw [inner_sub_left] at this; linarith

private theorem lexLt3_5_0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Minimality.LexCell.LexLt3 (⟪x 0, V025b x⟫, ⟪x 0, -F.N 2⟫, ⟪x 0, x 5 - x 0⟫)
               (⟪x 5, V025b x⟫, ⟪x 5, -F.N 2⟫, ⟪x 5, x 5 - x 0⟫) := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h50 : x 5 - x 0 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hx h) (by decide))
  refine Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩
  · have := v025b_perp_50 x; rw [inner_sub_left] at this; linarith
  · have hsub : ⟪x 5 - x 0, -F.N 2⟫ = 0 := by
      rw [real_inner_comm, inner_neg_left, F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide), sub_self, neg_zero]
    rw [inner_sub_left] at hsub; linarith
  · have := real_inner_self_pos.mpr h50
    rw [inner_sub_left] at this; linarith

private theorem run4_025b {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hD : 0 < Den025b x) (hN2 : ⟪F.N 2, V025b x⟫ = 0)
    (hL : ¬ Gen.LexAny F)
    (hne : ∀ a ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)),
      ∀ b ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), a ≠ b → h025b x a ≠ h025b x b)
    {c : ZMod 4 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 0) (hc1 : c 1 = 5)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V025b x⟫)
    (hD_fac : ∀ t ∈ Dn, t ≠ 2 → ⟪F.N t, V025b x⟫ < 0)
    (hmem : ∀ i : ZMod 4, i ≠ 0 → c i ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7))) : False := by
  apply hL
  have h205 := h025b_205 hD.ne'
  have hne2 : h025b x (c 2) ≠ 1 := by
    rw [← h205.2.2]; exact hne _ (hmem 2 (by decide)) _ (by decide) (fun h => absurd (hc (h.trans hc1.symm)) (by decide))
  rcases lt_or_gt_of_ne hne2 with h2lt | h2gt
  · refine lexAny_of_v025b_clauses (by decide) F hc hcyc hU hD_fac hN2 (x 0 - x 5) ?_
    intro B b' c' d' hb hc' hd hdk
    have hb1 : b' = 1 ∧ c' = 2 ∧ d' = 3 := by omega
    rcases hb1 with ⟨rfl, rfl, rfl⟩
    rcases (show B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 by fin_cases B <;> tauto) with rfl | rfl | rfl | rfl <;>
      simp only [Nat.cast_one, Nat.cast_ofNat, zero_add, add_zero,
        show (1 : ZMod 4) + 1 = 2 from by decide, show (1 : ZMod 4) + 2 = 3 from by decide,
        show (1 : ZMod 4) + 3 = 0 from by decide, show (2 : ZMod 4) + 1 = 3 from by decide,
        show (2 : ZMod 4) + 2 = 0 from by decide, show (2 : ZMod 4) + 3 = 1 from by decide,
        show (3 : ZMod 4) + 1 = 0 from by decide, show (3 : ZMod 4) + 2 = 1 from by decide,
        show (3 : ZMod 4) + 3 = 2 from by decide]
    · refine lexClause_of_v025b_strict F hD _ ?_
      rintro ⟨h1, h2, h3, h4⟩; simp only [hc0, hc1, h205.2.1, h205.2.2] at h1 h2 h3 h4; linarith
    · exact Or.inr (Or.inr (Or.inl (by simpa [hc0, hc1] using lexLt3_0_5 F)))
    · refine lexClause_of_v025b_strict F hD _ ?_
      rintro ⟨h1, h2, h3, h4⟩; simp only [hc0, hc1, h205.2.1, h205.2.2] at h1 h2 h3 h4; linarith
    · exact Or.inr (Or.inl (by simpa [hc0, hc1] using lexLt3_0_5 F))
  · refine lexAny_of_v025b_clauses (by decide) F hc hcyc hU hD_fac hN2 (x 5 - x 0) ?_
    intro B b' c' d' hb hc' hd hdk
    have hb1 : b' = 1 ∧ c' = 2 ∧ d' = 3 := by omega
    rcases hb1 with ⟨rfl, rfl, rfl⟩
    rcases (show B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 by fin_cases B <;> tauto) with rfl | rfl | rfl | rfl <;>
      simp only [Nat.cast_one, Nat.cast_ofNat, zero_add, add_zero,
        show (1 : ZMod 4) + 1 = 2 from by decide, show (1 : ZMod 4) + 2 = 3 from by decide,
        show (1 : ZMod 4) + 3 = 0 from by decide, show (2 : ZMod 4) + 1 = 3 from by decide,
        show (2 : ZMod 4) + 2 = 0 from by decide, show (2 : ZMod 4) + 3 = 1 from by decide,
        show (3 : ZMod 4) + 1 = 0 from by decide, show (3 : ZMod 4) + 2 = 1 from by decide,
        show (3 : ZMod 4) + 3 = 2 from by decide]
    · exact Or.inl (by simpa [hc0, hc1] using lexLt3_5_0 F)
    · refine lexClause_of_v025b_strict F hD _ ?_
      rintro ⟨h1, h2, h3, h4⟩; simp only [hc0, hc1, h205.2.1, h205.2.2] at h1 h2 h3 h4; linarith
    · exact Or.inr (Or.inr (Or.inr (by simpa [hc0, hc1] using lexLt3_5_0 F)))
    · refine lexClause_of_v025b_strict F hD _ ?_
      rintro ⟨h1, h2, h3, h4⟩; simp only [hc0, hc1, h205.2.1, h205.2.2] at h1 h2 h3 h4; linarith

set_option maxHeartbeats 2000000 in
private theorem run5_025b {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hD : 0 < Den025b x) (hN2 : ⟪F.N 2, V025b x⟫ = 0)
    (hL : ¬ Gen.LexAny F)
    (hne : ∀ a ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)),
      ∀ b ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), a ≠ b → h025b x a ≠ h025b x b)
    {c : ZMod 5 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 0) (hc1 : c 1 = 5)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V025b x⟫)
    (hD_fac : ∀ t ∈ Dn, t ≠ 2 → ⟪F.N t, V025b x⟫ < 0)
    (hmem : ∀ i : ZMod 5, i ≠ 0 → c i ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)))
    (hno : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 2)) (h025b x (c 3)) (h025b x (c 4))) : False := by
  apply hL
  have h205 := h025b_205 hD.ne'
  have hne2 : h025b x (c 2) ≠ 1 := by
    rw [← h205.2.2]; exact hne _ (hmem 2 (by decide)) _ (by decide) (fun h => absurd (hc (h.trans hc1.symm)) (by decide))
  have hne_i : ∀ i j : ZMod 5, i ≠ 0 → j ≠ 0 → i ≠ j → h025b x (c i) ≠ h025b x (c j) :=
    fun i j hi hj hij => hne _ (hmem i hi) _ (hmem j hj) (fun h => hij (hc h))
  have h12 : 1 ≠ h025b x (c 2) := hne2.symm
  have h13 : 1 ≠ h025b x (c 3) := by rw [← h205.2.2, ← hc1]; exact hne_i 1 3 (by decide) (by decide) (by decide)
  have h14 : 1 ≠ h025b x (c 4) := by rw [← h205.2.2, ← hc1]; exact hne_i 1 4 (by decide) (by decide) (by decide)
  have h23 : h025b x (c 2) ≠ h025b x (c 3) := hne_i 2 3 (by decide) (by decide) (by decide)
  have h24 : h025b x (c 2) ≠ h025b x (c 4) := hne_i 2 4 (by decide) (by decide) (by decide)
  have h34 : h025b x (c 3) ≠ h025b x (c 4) := hne_i 3 4 (by decide) (by decide) (by decide)
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm
  have h32 := h23.symm; have h42 := h24.symm; have h43 := h34.symm
  have hlt05 : Minimality.LexCell.LexLt3
      (⟪x (c 1), V025b x⟫, ⟪x (c 1), -F.N 2⟫, ⟪x (c 1), x 0 - x 5⟫)
      (⟪x (c 0), V025b x⟫, ⟪x (c 0), -F.N 2⟫, ⟪x (c 0), x 0 - x 5⟫) := by
    rw [hc0, hc1]; exact lexLt3_0_5 F
  have hlt50 : Minimality.LexCell.LexLt3
      (⟪x (c 0), V025b x⟫, ⟪x (c 0), -F.N 2⟫, ⟪x (c 0), x 5 - x 0⟫)
      (⟪x (c 1), V025b x⟫, ⟪x (c 1), -F.N 2⟫, ⟪x (c 1), x 5 - x 0⟫) := by
    rw [hc0, hc1]; exact lexLt3_5_0 F
  rcases lt_or_gt_of_ne hne2 with h2lt | h2gt
  · refine lexAny_of_v025b_clauses (by decide) F hc hcyc hU hD_fac hN2 (x 0 - x 5) ?_
    intro B b' c' d' hb hc' hd hdk
    have hb_ub : b' ≤ 4 := by omega
    have hc_lb : 2 ≤ c' := by omega
    have hc_ub : c' ≤ 4 := by omega
    have hd_lb : 3 ≤ d' := by omega
    have hd_ub : d' ≤ 4 := by omega
    rcases (show B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 by fin_cases B <;> tauto) with
      rfl | rfl | rfl | rfl | rfl <;>
    interval_cases b' <;> interval_cases c' <;> interval_cases d' <;>
      (simp only [Nat.cast_one, Nat.cast_ofNat, zero_add,
         show (1 : ZMod 5) + 1 = 2 from by decide, show (1 : ZMod 5) + 2 = 3 from by decide,
         show (1 : ZMod 5) + 3 = 4 from by decide, show (1 : ZMod 5) + 4 = 0 from by decide,
         show (2 : ZMod 5) + 1 = 3 from by decide, show (2 : ZMod 5) + 2 = 4 from by decide,
         show (2 : ZMod 5) + 3 = 0 from by decide, show (2 : ZMod 5) + 4 = 1 from by decide,
         show (3 : ZMod 5) + 1 = 4 from by decide, show (3 : ZMod 5) + 2 = 0 from by decide,
         show (3 : ZMod 5) + 3 = 1 from by decide, show (3 : ZMod 5) + 4 = 2 from by decide,
         show (4 : ZMod 5) + 1 = 0 from by decide, show (4 : ZMod 5) + 2 = 1 from by decide,
         show (4 : ZMod 5) + 3 = 2 from by decide, show (4 : ZMod 5) + 4 = 3 from by decide]
       first
       | exact Or.inl hlt05
       | exact Or.inr (Or.inl hlt05)
       | exact Or.inr (Or.inr (Or.inl hlt05))
       | exact Or.inr (Or.inr (Or.inr hlt05))
       | (refine lexClause_of_v025b_strict F hD _ ?_
          rintro ⟨h1, h2, h3, h4⟩; simp only [hc0, hc1, h205.2.1, h205.2.2] at h1 h2 h3 h4 hno
          first
          | linarith
          | exact hno (Or.inl ⟨by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption)⟩)))
  · refine lexAny_of_v025b_clauses (by decide) F hc hcyc hU hD_fac hN2 (x 5 - x 0) ?_
    intro B b' c' d' hb hc' hd hdk
    have hb_ub : b' ≤ 4 := by omega
    have hc_lb : 2 ≤ c' := by omega
    have hc_ub : c' ≤ 4 := by omega
    have hd_lb : 3 ≤ d' := by omega
    have hd_ub : d' ≤ 4 := by omega
    rcases (show B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 by fin_cases B <;> tauto) with
      rfl | rfl | rfl | rfl | rfl <;>
    interval_cases b' <;> interval_cases c' <;> interval_cases d' <;>
      (simp only [Nat.cast_one, Nat.cast_ofNat, zero_add,
         show (1 : ZMod 5) + 1 = 2 from by decide, show (1 : ZMod 5) + 2 = 3 from by decide,
         show (1 : ZMod 5) + 3 = 4 from by decide, show (1 : ZMod 5) + 4 = 0 from by decide,
         show (2 : ZMod 5) + 1 = 3 from by decide, show (2 : ZMod 5) + 2 = 4 from by decide,
         show (2 : ZMod 5) + 3 = 0 from by decide, show (2 : ZMod 5) + 4 = 1 from by decide,
         show (3 : ZMod 5) + 1 = 4 from by decide, show (3 : ZMod 5) + 2 = 0 from by decide,
         show (3 : ZMod 5) + 3 = 1 from by decide, show (3 : ZMod 5) + 4 = 2 from by decide,
         show (4 : ZMod 5) + 1 = 0 from by decide, show (4 : ZMod 5) + 2 = 1 from by decide,
         show (4 : ZMod 5) + 3 = 2 from by decide, show (4 : ZMod 5) + 4 = 3 from by decide]
       first
       | exact Or.inl hlt50
       | exact Or.inr (Or.inl hlt50)
       | exact Or.inr (Or.inr (Or.inl hlt50))
       | exact Or.inr (Or.inr (Or.inr hlt50))
       | (refine lexClause_of_v025b_strict F hD _ ?_
          rintro ⟨h1, h2, h3, h4⟩; simp only [hc0, hc1, h205.2.1, h205.2.2] at h1 h2 h3 h4 hno
          first
          | linarith
          | exact hno (Or.inr ⟨by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt⟩)))

set_option maxHeartbeats 2000000 in
private theorem run6_025b_lt_half {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hD : 0 < Den025b x) (hN2 : ⟪F.N 2, V025b x⟫ = 0)
    {c : ZMod 6 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 0) (hc1 : c 1 = 5)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V025b x⟫)
    (hD_fac : ∀ t ∈ Dn, t ≠ 2 → ⟪F.N t, V025b x⟫ < 0)
    (h12 : 1 ≠ h025b x (c 2)) (h13 : 1 ≠ h025b x (c 3)) (h14 : 1 ≠ h025b x (c 4)) (h15 : 1 ≠ h025b x (c 5))
    (h23 : h025b x (c 2) ≠ h025b x (c 3)) (h24 : h025b x (c 2) ≠ h025b x (c 4)) (h25 : h025b x (c 2) ≠ h025b x (c 5))
    (h34 : h025b x (c 3) ≠ h025b x (c 4)) (h35 : h025b x (c 3) ≠ h025b x (c 5)) (h45 : h025b x (c 4) ≠ h025b x (c 5))
    (h2lt : h025b x (c 2) < 1)
    (h1234 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 2)) (h025b x (c 3)) (h025b x (c 4)))
    (h1235 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 2)) (h025b x (c 3)) (h025b x (c 5)))
    (h1245 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 2)) (h025b x (c 4)) (h025b x (c 5)))
    (h1345 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 3)) (h025b x (c 4)) (h025b x (c 5)))
    (h2345 : ¬ AltQuad025b (h025b x (c 2)) (h025b x (c 3)) (h025b x (c 4)) (h025b x (c 5)))
    (B : ZMod 6) (hB : B = 0 ∨ B = 1 ∨ B = 2)
    (b' c' d' : ℕ) (hb : 0 < b') (hc' : b' < c') (hd : c' < d') (hdk : d' < 6) :
    Minimality.GenQuad.LexClause (x (c (B + b'))) (x (c (B + d'))) (x (c B)) (x (c (B + c')))
      (V025b x) (-F.N 2) (x 0 - x 5) := by
  have h205 := h025b_205 hD.ne'
  have hlt05 : Minimality.LexCell.LexLt3
      (⟪x (c 1), V025b x⟫, ⟪x (c 1), -F.N 2⟫, ⟪x (c 1), x 0 - x 5⟫)
      (⟪x (c 0), V025b x⟫, ⟪x (c 0), -F.N 2⟫, ⟪x (c 0), x 0 - x 5⟫) := by
    rw [hc0, hc1]; exact lexLt3_0_5 F
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm; have h51 := h15.symm
  have h32 := h23.symm; have h42 := h24.symm; have h52 := h25.symm
  have h43 := h34.symm; have h53 := h35.symm; have h54 := h45.symm
  have hb_ub : b' ≤ 5 := by omega
  have hc_lb : 2 ≤ c' := by omega
  have hc_ub : c' ≤ 5 := by omega
  have hd_lb : 3 ≤ d' := by omega
  have hd_ub : d' ≤ 5 := by omega
  rcases hB with rfl | rfl | rfl <;>
  interval_cases b' <;> interval_cases c' <;> interval_cases d' <;>
    (simp only [Nat.cast_one, Nat.cast_ofNat, zero_add,
       show (1 : ZMod 6) + 1 = 2 from by decide, show (1 : ZMod 6) + 2 = 3 from by decide,
       show (1 : ZMod 6) + 3 = 4 from by decide, show (1 : ZMod 6) + 4 = 5 from by decide,
       show (1 : ZMod 6) + 5 = 0 from by decide,
       show (2 : ZMod 6) + 1 = 3 from by decide, show (2 : ZMod 6) + 2 = 4 from by decide,
       show (2 : ZMod 6) + 3 = 5 from by decide, show (2 : ZMod 6) + 4 = 0 from by decide,
       show (2 : ZMod 6) + 5 = 1 from by decide,
       show (3 : ZMod 6) + 1 = 4 from by decide, show (3 : ZMod 6) + 2 = 5 from by decide,
       show (3 : ZMod 6) + 3 = 0 from by decide, show (3 : ZMod 6) + 4 = 1 from by decide,
       show (3 : ZMod 6) + 5 = 2 from by decide,
       show (4 : ZMod 6) + 1 = 5 from by decide, show (4 : ZMod 6) + 2 = 0 from by decide,
       show (4 : ZMod 6) + 3 = 1 from by decide, show (4 : ZMod 6) + 4 = 2 from by decide,
       show (4 : ZMod 6) + 5 = 3 from by decide,
       show (5 : ZMod 6) + 1 = 0 from by decide, show (5 : ZMod 6) + 2 = 1 from by decide,
       show (5 : ZMod 6) + 3 = 2 from by decide, show (5 : ZMod 6) + 4 = 3 from by decide,
       show (5 : ZMod 6) + 5 = 4 from by decide]
     first
     | exact Or.inl hlt05
     | exact Or.inr (Or.inl hlt05)
     | exact Or.inr (Or.inr (Or.inl hlt05))
     | exact Or.inr (Or.inr (Or.inr hlt05))
     | (refine lexClause_of_v025b_strict F hD _ ?_
        rintro ⟨h1, h2, h3, h4⟩
        simp only [hc0, hc1, h205.2.1, h205.2.2] at h1 h2 h3 h4 h1234 h1235 h1245 h1345 h2345
        first
        | linarith
        | exact h1234 (Or.inl ⟨by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption)⟩)
        | exact h1235 (Or.inl ⟨by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption)⟩)
        | exact h1245 (Or.inl ⟨by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption)⟩)
        | exact h1345 (Or.inl ⟨lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption)⟩)
        | exact h1345 (Or.inr ⟨lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption)⟩)
        | exact h2345 (Or.inl ⟨lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption)⟩)
        | exact h2345 (Or.inr ⟨lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption)⟩)))

set_option maxHeartbeats 2000000 in
private theorem run6_025b_lt_half2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hD : 0 < Den025b x) (hN2 : ⟪F.N 2, V025b x⟫ = 0)
    {c : ZMod 6 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 0) (hc1 : c 1 = 5)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V025b x⟫)
    (hD_fac : ∀ t ∈ Dn, t ≠ 2 → ⟪F.N t, V025b x⟫ < 0)
    (h12 : 1 ≠ h025b x (c 2)) (h13 : 1 ≠ h025b x (c 3)) (h14 : 1 ≠ h025b x (c 4)) (h15 : 1 ≠ h025b x (c 5))
    (h23 : h025b x (c 2) ≠ h025b x (c 3)) (h24 : h025b x (c 2) ≠ h025b x (c 4)) (h25 : h025b x (c 2) ≠ h025b x (c 5))
    (h34 : h025b x (c 3) ≠ h025b x (c 4)) (h35 : h025b x (c 3) ≠ h025b x (c 5)) (h45 : h025b x (c 4) ≠ h025b x (c 5))
    (h2lt : h025b x (c 2) < 1)
    (h1234 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 2)) (h025b x (c 3)) (h025b x (c 4)))
    (h1235 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 2)) (h025b x (c 3)) (h025b x (c 5)))
    (h1245 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 2)) (h025b x (c 4)) (h025b x (c 5)))
    (h1345 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 3)) (h025b x (c 4)) (h025b x (c 5)))
    (h2345 : ¬ AltQuad025b (h025b x (c 2)) (h025b x (c 3)) (h025b x (c 4)) (h025b x (c 5)))
    (B : ZMod 6) (hB : B = 3 ∨ B = 4 ∨ B = 5)
    (b' c' d' : ℕ) (hb : 0 < b') (hc' : b' < c') (hd : c' < d') (hdk : d' < 6) :
    Minimality.GenQuad.LexClause (x (c (B + b'))) (x (c (B + d'))) (x (c B)) (x (c (B + c')))
      (V025b x) (-F.N 2) (x 0 - x 5) := by
  have h205 := h025b_205 hD.ne'
  have hlt05 : Minimality.LexCell.LexLt3
      (⟪x (c 1), V025b x⟫, ⟪x (c 1), -F.N 2⟫, ⟪x (c 1), x 0 - x 5⟫)
      (⟪x (c 0), V025b x⟫, ⟪x (c 0), -F.N 2⟫, ⟪x (c 0), x 0 - x 5⟫) := by
    rw [hc0, hc1]; exact lexLt3_0_5 F
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm; have h51 := h15.symm
  have h32 := h23.symm; have h42 := h24.symm; have h52 := h25.symm
  have h43 := h34.symm; have h53 := h35.symm; have h54 := h45.symm
  have hb_ub : b' ≤ 5 := by omega
  have hc_lb : 2 ≤ c' := by omega
  have hc_ub : c' ≤ 5 := by omega
  have hd_lb : 3 ≤ d' := by omega
  have hd_ub : d' ≤ 5 := by omega
  rcases hB with rfl | rfl | rfl <;>
  interval_cases b' <;> interval_cases c' <;> interval_cases d' <;>
    (simp only [Nat.cast_one, Nat.cast_ofNat, zero_add,
       show (1 : ZMod 6) + 1 = 2 from by decide, show (1 : ZMod 6) + 2 = 3 from by decide,
       show (1 : ZMod 6) + 3 = 4 from by decide, show (1 : ZMod 6) + 4 = 5 from by decide,
       show (1 : ZMod 6) + 5 = 0 from by decide,
       show (2 : ZMod 6) + 1 = 3 from by decide, show (2 : ZMod 6) + 2 = 4 from by decide,
       show (2 : ZMod 6) + 3 = 5 from by decide, show (2 : ZMod 6) + 4 = 0 from by decide,
       show (2 : ZMod 6) + 5 = 1 from by decide,
       show (3 : ZMod 6) + 1 = 4 from by decide, show (3 : ZMod 6) + 2 = 5 from by decide,
       show (3 : ZMod 6) + 3 = 0 from by decide, show (3 : ZMod 6) + 4 = 1 from by decide,
       show (3 : ZMod 6) + 5 = 2 from by decide,
       show (4 : ZMod 6) + 1 = 5 from by decide, show (4 : ZMod 6) + 2 = 0 from by decide,
       show (4 : ZMod 6) + 3 = 1 from by decide, show (4 : ZMod 6) + 4 = 2 from by decide,
       show (4 : ZMod 6) + 5 = 3 from by decide,
       show (5 : ZMod 6) + 1 = 0 from by decide, show (5 : ZMod 6) + 2 = 1 from by decide,
       show (5 : ZMod 6) + 3 = 2 from by decide, show (5 : ZMod 6) + 4 = 3 from by decide,
       show (5 : ZMod 6) + 5 = 4 from by decide]
     first
     | exact Or.inl hlt05
     | exact Or.inr (Or.inl hlt05)
     | exact Or.inr (Or.inr (Or.inl hlt05))
     | exact Or.inr (Or.inr (Or.inr hlt05))
     | (refine lexClause_of_v025b_strict F hD _ ?_
        rintro ⟨h1, h2, h3, h4⟩
        simp only [hc0, hc1, h205.2.1, h205.2.2] at h1 h2 h3 h4 h1234 h1235 h1245 h1345 h2345
        first
        | linarith
        | exact h1234 (Or.inl ⟨by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption)⟩)
        | exact h1235 (Or.inl ⟨by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption)⟩)
        | exact h1245 (Or.inl ⟨by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption)⟩)
        | exact h1345 (Or.inl ⟨lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption)⟩)
        | exact h1345 (Or.inr ⟨lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption)⟩)
        | exact h2345 (Or.inl ⟨lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption)⟩)
        | exact h2345 (Or.inr ⟨lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption)⟩)))

set_option maxHeartbeats 4000000 in
private theorem run6_025b_lt {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hD : 0 < Den025b x) (hN2 : ⟪F.N 2, V025b x⟫ = 0)
    (hL : ¬ Gen.LexAny F)
    {c : ZMod 6 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 0) (hc1 : c 1 = 5)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V025b x⟫)
    (hD_fac : ∀ t ∈ Dn, t ≠ 2 → ⟪F.N t, V025b x⟫ < 0)
    (h12 : 1 ≠ h025b x (c 2)) (h13 : 1 ≠ h025b x (c 3)) (h14 : 1 ≠ h025b x (c 4)) (h15 : 1 ≠ h025b x (c 5))
    (h23 : h025b x (c 2) ≠ h025b x (c 3)) (h24 : h025b x (c 2) ≠ h025b x (c 4)) (h25 : h025b x (c 2) ≠ h025b x (c 5))
    (h34 : h025b x (c 3) ≠ h025b x (c 4)) (h35 : h025b x (c 3) ≠ h025b x (c 5)) (h45 : h025b x (c 4) ≠ h025b x (c 5))
    (h2lt : h025b x (c 2) < 1)
    (h1234 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 2)) (h025b x (c 3)) (h025b x (c 4)))
    (h1235 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 2)) (h025b x (c 3)) (h025b x (c 5)))
    (h1245 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 2)) (h025b x (c 4)) (h025b x (c 5)))
    (h1345 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 3)) (h025b x (c 4)) (h025b x (c 5)))
    (h2345 : ¬ AltQuad025b (h025b x (c 2)) (h025b x (c 3)) (h025b x (c 4)) (h025b x (c 5))) : False := by
  apply hL
  refine lexAny_of_v025b_clauses (by decide) F hc hcyc hU hD_fac hN2 (x 0 - x 5) ?_
  intro B b' c' d' hb hc' hd hdk
  fin_cases B
  · exact run6_025b_lt_half F hD hN2 hc hcyc hc0 hc1 hU hD_fac h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 h2lt h1234 h1235 h1245 h1345 h2345 0 (Or.inl rfl) b' c' d' hb hc' hd hdk
  · exact run6_025b_lt_half F hD hN2 hc hcyc hc0 hc1 hU hD_fac h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 h2lt h1234 h1235 h1245 h1345 h2345 1 (Or.inr (Or.inl rfl)) b' c' d' hb hc' hd hdk
  · exact run6_025b_lt_half F hD hN2 hc hcyc hc0 hc1 hU hD_fac h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 h2lt h1234 h1235 h1245 h1345 h2345 2 (Or.inr (Or.inr rfl)) b' c' d' hb hc' hd hdk
  · exact run6_025b_lt_half2 F hD hN2 hc hcyc hc0 hc1 hU hD_fac h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 h2lt h1234 h1235 h1245 h1345 h2345 3 (Or.inl rfl) b' c' d' hb hc' hd hdk
  · exact run6_025b_lt_half2 F hD hN2 hc hcyc hc0 hc1 hU hD_fac h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 h2lt h1234 h1235 h1245 h1345 h2345 4 (Or.inr (Or.inl rfl)) b' c' d' hb hc' hd hdk
  · exact run6_025b_lt_half2 F hD hN2 hc hcyc hc0 hc1 hU hD_fac h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 h2lt h1234 h1235 h1245 h1345 h2345 5 (Or.inr (Or.inr rfl)) b' c' d' hb hc' hd hdk

set_option maxHeartbeats 2000000 in
private theorem run6_025b_gt_half {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hD : 0 < Den025b x) (hN2 : ⟪F.N 2, V025b x⟫ = 0)
    {c : ZMod 6 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 0) (hc1 : c 1 = 5)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V025b x⟫)
    (hD_fac : ∀ t ∈ Dn, t ≠ 2 → ⟪F.N t, V025b x⟫ < 0)
    (h12 : 1 ≠ h025b x (c 2)) (h13 : 1 ≠ h025b x (c 3)) (h14 : 1 ≠ h025b x (c 4)) (h15 : 1 ≠ h025b x (c 5))
    (h23 : h025b x (c 2) ≠ h025b x (c 3)) (h24 : h025b x (c 2) ≠ h025b x (c 4)) (h25 : h025b x (c 2) ≠ h025b x (c 5))
    (h34 : h025b x (c 3) ≠ h025b x (c 4)) (h35 : h025b x (c 3) ≠ h025b x (c 5)) (h45 : h025b x (c 4) ≠ h025b x (c 5))
    (h2gt : 1 < h025b x (c 2))
    (h1234 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 2)) (h025b x (c 3)) (h025b x (c 4)))
    (h1235 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 2)) (h025b x (c 3)) (h025b x (c 5)))
    (h1245 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 2)) (h025b x (c 4)) (h025b x (c 5)))
    (h1345 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 3)) (h025b x (c 4)) (h025b x (c 5)))
    (h2345 : ¬ AltQuad025b (h025b x (c 2)) (h025b x (c 3)) (h025b x (c 4)) (h025b x (c 5)))
    (B : ZMod 6) (hB : B = 0 ∨ B = 1 ∨ B = 2)
    (b' c' d' : ℕ) (hb : 0 < b') (hc' : b' < c') (hd : c' < d') (hdk : d' < 6) :
    Minimality.GenQuad.LexClause (x (c (B + b'))) (x (c (B + d'))) (x (c B)) (x (c (B + c')))
      (V025b x) (-F.N 2) (x 5 - x 0) := by
  have h205 := h025b_205 hD.ne'
  have hlt50 : Minimality.LexCell.LexLt3
      (⟪x (c 0), V025b x⟫, ⟪x (c 0), -F.N 2⟫, ⟪x (c 0), x 5 - x 0⟫)
      (⟪x (c 1), V025b x⟫, ⟪x (c 1), -F.N 2⟫, ⟪x (c 1), x 5 - x 0⟫) := by
    rw [hc0, hc1]; exact lexLt3_5_0 F
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm; have h51 := h15.symm
  have h32 := h23.symm; have h42 := h24.symm; have h52 := h25.symm
  have h43 := h34.symm; have h53 := h35.symm; have h54 := h45.symm
  have hb_ub : b' ≤ 5 := by omega
  have hc_lb : 2 ≤ c' := by omega
  have hc_ub : c' ≤ 5 := by omega
  have hd_lb : 3 ≤ d' := by omega
  have hd_ub : d' ≤ 5 := by omega
  rcases hB with rfl | rfl | rfl <;>
  interval_cases b' <;> interval_cases c' <;> interval_cases d' <;>
    (simp only [Nat.cast_one, Nat.cast_ofNat, zero_add,
       show (1 : ZMod 6) + 1 = 2 from by decide, show (1 : ZMod 6) + 2 = 3 from by decide,
       show (1 : ZMod 6) + 3 = 4 from by decide, show (1 : ZMod 6) + 4 = 5 from by decide,
       show (1 : ZMod 6) + 5 = 0 from by decide,
       show (2 : ZMod 6) + 1 = 3 from by decide, show (2 : ZMod 6) + 2 = 4 from by decide,
       show (2 : ZMod 6) + 3 = 5 from by decide, show (2 : ZMod 6) + 4 = 0 from by decide,
       show (2 : ZMod 6) + 5 = 1 from by decide,
       show (3 : ZMod 6) + 1 = 4 from by decide, show (3 : ZMod 6) + 2 = 5 from by decide,
       show (3 : ZMod 6) + 3 = 0 from by decide, show (3 : ZMod 6) + 4 = 1 from by decide,
       show (3 : ZMod 6) + 5 = 2 from by decide,
       show (4 : ZMod 6) + 1 = 5 from by decide, show (4 : ZMod 6) + 2 = 0 from by decide,
       show (4 : ZMod 6) + 3 = 1 from by decide, show (4 : ZMod 6) + 4 = 2 from by decide,
       show (4 : ZMod 6) + 5 = 3 from by decide,
       show (5 : ZMod 6) + 1 = 0 from by decide, show (5 : ZMod 6) + 2 = 1 from by decide,
       show (5 : ZMod 6) + 3 = 2 from by decide, show (5 : ZMod 6) + 4 = 3 from by decide,
       show (5 : ZMod 6) + 5 = 4 from by decide]
     first
     | exact Or.inl hlt50
     | exact Or.inr (Or.inl hlt50)
     | exact Or.inr (Or.inr (Or.inl hlt50))
     | exact Or.inr (Or.inr (Or.inr hlt50))
     | (refine lexClause_of_v025b_strict F hD _ ?_
        rintro ⟨h1, h2, h3, h4⟩
        simp only [hc0, hc1, h205.2.1, h205.2.2] at h1 h2 h3 h4 h1234 h1235 h1245 h1345 h2345
        first
        | linarith
        | exact h1234 (Or.inr ⟨by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt⟩)
        | exact h1235 (Or.inr ⟨by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt⟩)
        | exact h1245 (Or.inr ⟨by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt⟩)
        | exact h1345 (Or.inr ⟨lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption)⟩)
        | exact h1345 (Or.inl ⟨lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption)⟩)
        | exact h2345 (Or.inr ⟨lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption)⟩)
        | exact h2345 (Or.inl ⟨lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption)⟩)))

set_option maxHeartbeats 2000000 in
private theorem run6_025b_gt_half2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hD : 0 < Den025b x) (hN2 : ⟪F.N 2, V025b x⟫ = 0)
    {c : ZMod 6 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 0) (hc1 : c 1 = 5)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V025b x⟫)
    (hD_fac : ∀ t ∈ Dn, t ≠ 2 → ⟪F.N t, V025b x⟫ < 0)
    (h12 : 1 ≠ h025b x (c 2)) (h13 : 1 ≠ h025b x (c 3)) (h14 : 1 ≠ h025b x (c 4)) (h15 : 1 ≠ h025b x (c 5))
    (h23 : h025b x (c 2) ≠ h025b x (c 3)) (h24 : h025b x (c 2) ≠ h025b x (c 4)) (h25 : h025b x (c 2) ≠ h025b x (c 5))
    (h34 : h025b x (c 3) ≠ h025b x (c 4)) (h35 : h025b x (c 3) ≠ h025b x (c 5)) (h45 : h025b x (c 4) ≠ h025b x (c 5))
    (h2gt : 1 < h025b x (c 2))
    (h1234 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 2)) (h025b x (c 3)) (h025b x (c 4)))
    (h1235 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 2)) (h025b x (c 3)) (h025b x (c 5)))
    (h1245 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 2)) (h025b x (c 4)) (h025b x (c 5)))
    (h1345 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 3)) (h025b x (c 4)) (h025b x (c 5)))
    (h2345 : ¬ AltQuad025b (h025b x (c 2)) (h025b x (c 3)) (h025b x (c 4)) (h025b x (c 5)))
    (B : ZMod 6) (hB : B = 3 ∨ B = 4 ∨ B = 5)
    (b' c' d' : ℕ) (hb : 0 < b') (hc' : b' < c') (hd : c' < d') (hdk : d' < 6) :
    Minimality.GenQuad.LexClause (x (c (B + b'))) (x (c (B + d'))) (x (c B)) (x (c (B + c')))
      (V025b x) (-F.N 2) (x 5 - x 0) := by
  have h205 := h025b_205 hD.ne'
  have hlt50 : Minimality.LexCell.LexLt3
      (⟪x (c 0), V025b x⟫, ⟪x (c 0), -F.N 2⟫, ⟪x (c 0), x 5 - x 0⟫)
      (⟪x (c 1), V025b x⟫, ⟪x (c 1), -F.N 2⟫, ⟪x (c 1), x 5 - x 0⟫) := by
    rw [hc0, hc1]; exact lexLt3_5_0 F
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm; have h51 := h15.symm
  have h32 := h23.symm; have h42 := h24.symm; have h52 := h25.symm
  have h43 := h34.symm; have h53 := h35.symm; have h54 := h45.symm
  have hb_ub : b' ≤ 5 := by omega
  have hc_lb : 2 ≤ c' := by omega
  have hc_ub : c' ≤ 5 := by omega
  have hd_lb : 3 ≤ d' := by omega
  have hd_ub : d' ≤ 5 := by omega
  rcases hB with rfl | rfl | rfl <;>
  interval_cases b' <;> interval_cases c' <;> interval_cases d' <;>
    (simp only [Nat.cast_one, Nat.cast_ofNat, zero_add,
       show (1 : ZMod 6) + 1 = 2 from by decide, show (1 : ZMod 6) + 2 = 3 from by decide,
       show (1 : ZMod 6) + 3 = 4 from by decide, show (1 : ZMod 6) + 4 = 5 from by decide,
       show (1 : ZMod 6) + 5 = 0 from by decide,
       show (2 : ZMod 6) + 1 = 3 from by decide, show (2 : ZMod 6) + 2 = 4 from by decide,
       show (2 : ZMod 6) + 3 = 5 from by decide, show (2 : ZMod 6) + 4 = 0 from by decide,
       show (2 : ZMod 6) + 5 = 1 from by decide,
       show (3 : ZMod 6) + 1 = 4 from by decide, show (3 : ZMod 6) + 2 = 5 from by decide,
       show (3 : ZMod 6) + 3 = 0 from by decide, show (3 : ZMod 6) + 4 = 1 from by decide,
       show (3 : ZMod 6) + 5 = 2 from by decide,
       show (4 : ZMod 6) + 1 = 5 from by decide, show (4 : ZMod 6) + 2 = 0 from by decide,
       show (4 : ZMod 6) + 3 = 1 from by decide, show (4 : ZMod 6) + 4 = 2 from by decide,
       show (4 : ZMod 6) + 5 = 3 from by decide,
       show (5 : ZMod 6) + 1 = 0 from by decide, show (5 : ZMod 6) + 2 = 1 from by decide,
       show (5 : ZMod 6) + 3 = 2 from by decide, show (5 : ZMod 6) + 4 = 3 from by decide,
       show (5 : ZMod 6) + 5 = 4 from by decide]
     first
     | exact Or.inl hlt50
     | exact Or.inr (Or.inl hlt50)
     | exact Or.inr (Or.inr (Or.inl hlt50))
     | exact Or.inr (Or.inr (Or.inr hlt50))
     | (refine lexClause_of_v025b_strict F hD _ ?_
        rintro ⟨h1, h2, h3, h4⟩
        simp only [hc0, hc1, h205.2.1, h205.2.2] at h1 h2 h3 h4 h1234 h1235 h1245 h1345 h2345
        first
        | linarith
        | exact h1234 (Or.inr ⟨by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt⟩)
        | exact h1235 (Or.inr ⟨by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt⟩)
        | exact h1245 (Or.inr ⟨by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt⟩)
        | exact h1345 (Or.inr ⟨lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption)⟩)
        | exact h1345 (Or.inl ⟨lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption)⟩)
        | exact h2345 (Or.inr ⟨lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption)⟩)
        | exact h2345 (Or.inl ⟨lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption)⟩)))

set_option maxHeartbeats 4000000 in
private theorem run6_025b_gt {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hD : 0 < Den025b x) (hN2 : ⟪F.N 2, V025b x⟫ = 0)
    (hL : ¬ Gen.LexAny F)
    {c : ZMod 6 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 0) (hc1 : c 1 = 5)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V025b x⟫)
    (hD_fac : ∀ t ∈ Dn, t ≠ 2 → ⟪F.N t, V025b x⟫ < 0)
    (h12 : 1 ≠ h025b x (c 2)) (h13 : 1 ≠ h025b x (c 3)) (h14 : 1 ≠ h025b x (c 4)) (h15 : 1 ≠ h025b x (c 5))
    (h23 : h025b x (c 2) ≠ h025b x (c 3)) (h24 : h025b x (c 2) ≠ h025b x (c 4)) (h25 : h025b x (c 2) ≠ h025b x (c 5))
    (h34 : h025b x (c 3) ≠ h025b x (c 4)) (h35 : h025b x (c 3) ≠ h025b x (c 5)) (h45 : h025b x (c 4) ≠ h025b x (c 5))
    (h2gt : 1 < h025b x (c 2))
    (h1234 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 2)) (h025b x (c 3)) (h025b x (c 4)))
    (h1235 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 2)) (h025b x (c 3)) (h025b x (c 5)))
    (h1245 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 2)) (h025b x (c 4)) (h025b x (c 5)))
    (h1345 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 3)) (h025b x (c 4)) (h025b x (c 5)))
    (h2345 : ¬ AltQuad025b (h025b x (c 2)) (h025b x (c 3)) (h025b x (c 4)) (h025b x (c 5))) : False := by
  apply hL
  refine lexAny_of_v025b_clauses (by decide) F hc hcyc hU hD_fac hN2 (x 5 - x 0) ?_
  intro B b' c' d' hb hc' hd hdk
  fin_cases B
  · exact run6_025b_gt_half F hD hN2 hc hcyc hc0 hc1 hU hD_fac h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 h2gt h1234 h1235 h1245 h1345 h2345 0 (Or.inl rfl) b' c' d' hb hc' hd hdk
  · exact run6_025b_gt_half F hD hN2 hc hcyc hc0 hc1 hU hD_fac h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 h2gt h1234 h1235 h1245 h1345 h2345 1 (Or.inr (Or.inl rfl)) b' c' d' hb hc' hd hdk
  · exact run6_025b_gt_half F hD hN2 hc hcyc hc0 hc1 hU hD_fac h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 h2gt h1234 h1235 h1245 h1345 h2345 2 (Or.inr (Or.inr rfl)) b' c' d' hb hc' hd hdk
  · exact run6_025b_gt_half2 F hD hN2 hc hcyc hc0 hc1 hU hD_fac h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 h2gt h1234 h1235 h1245 h1345 h2345 3 (Or.inl rfl) b' c' d' hb hc' hd hdk
  · exact run6_025b_gt_half2 F hD hN2 hc hcyc hc0 hc1 hU hD_fac h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 h2gt h1234 h1235 h1245 h1345 h2345 4 (Or.inr (Or.inl rfl)) b' c' d' hb hc' hd hdk
  · exact run6_025b_gt_half2 F hD hN2 hc hcyc hc0 hc1 hU hD_fac h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 h2gt h1234 h1235 h1245 h1345 h2345 5 (Or.inr (Or.inr rfl)) b' c' d' hb hc' hd hdk

private theorem run6_025b {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hD : 0 < Den025b x) (hN2 : ⟪F.N 2, V025b x⟫ = 0)
    (hL : ¬ Gen.LexAny F)
    (hne : ∀ a ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)),
      ∀ b ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), a ≠ b → h025b x a ≠ h025b x b)
    {c : ZMod 6 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 0) (hc1 : c 1 = 5)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V025b x⟫)
    (hD_fac : ∀ t ∈ Dn, t ≠ 2 → ⟪F.N t, V025b x⟫ < 0)
    (hmem : ∀ i : ZMod 6, i ≠ 0 → c i ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)))
    (h1234 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 2)) (h025b x (c 3)) (h025b x (c 4)))
    (h1235 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 2)) (h025b x (c 3)) (h025b x (c 5)))
    (h1245 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 2)) (h025b x (c 4)) (h025b x (c 5)))
    (h1345 : ¬ AltQuad025b (h025b x (c 1)) (h025b x (c 3)) (h025b x (c 4)) (h025b x (c 5)))
    (h2345 : ¬ AltQuad025b (h025b x (c 2)) (h025b x (c 3)) (h025b x (c 4)) (h025b x (c 5))) : False := by
  have h205 := h025b_205 hD.ne'
  have hne2 : h025b x (c 2) ≠ 1 := by
    rw [← h205.2.2]; exact hne _ (hmem 2 (by decide)) _ (by decide) (fun h => absurd (hc (h.trans hc1.symm)) (by decide))
  have hne_i : ∀ i j : ZMod 6, i ≠ 0 → j ≠ 0 → i ≠ j → h025b x (c i) ≠ h025b x (c j) :=
    fun i j hi hj hij => hne _ (hmem i hi) _ (hmem j hj) (fun h => hij (hc h))
  have h12 : 1 ≠ h025b x (c 2) := hne2.symm
  have h13 : 1 ≠ h025b x (c 3) := by rw [← h205.2.2, ← hc1]; exact hne_i 1 3 (by decide) (by decide) (by decide)
  have h14 : 1 ≠ h025b x (c 4) := by rw [← h205.2.2, ← hc1]; exact hne_i 1 4 (by decide) (by decide) (by decide)
  have h15 : 1 ≠ h025b x (c 5) := by rw [← h205.2.2, ← hc1]; exact hne_i 1 5 (by decide) (by decide) (by decide)
  have h23 : h025b x (c 2) ≠ h025b x (c 3) := hne_i 2 3 (by decide) (by decide) (by decide)
  have h24 : h025b x (c 2) ≠ h025b x (c 4) := hne_i 2 4 (by decide) (by decide) (by decide)
  have h25 : h025b x (c 2) ≠ h025b x (c 5) := hne_i 2 5 (by decide) (by decide) (by decide)
  have h34 : h025b x (c 3) ≠ h025b x (c 4) := hne_i 3 4 (by decide) (by decide) (by decide)
  have h35 : h025b x (c 3) ≠ h025b x (c 5) := hne_i 3 5 (by decide) (by decide) (by decide)
  have h45 : h025b x (c 4) ≠ h025b x (c 5) := hne_i 4 5 (by decide) (by decide) (by decide)
  rcases lt_or_gt_of_ne hne2 with h2lt | h2gt
  · exact run6_025b_lt F hD hN2 hL hc hcyc hc0 hc1 hU hD_fac h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 h2lt h1234 h1235 h1245 h1345 h2345
  · exact run6_025b_gt F hD hN2 hL hc hcyc hc0 hc1 hU hD_fac h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 h2gt h1234 h1235 h1245 h1345 h2345

/-- **A318 `[G0d]` (`LC025_05`):**
Under `s, t > 0`, `hx3`, and `012, 016, 126` strictly DOWN (`⟪F.N 0, V025b x⟫ < 0`, `⟪F.N 1, V025b x⟫ < 0`,
`⟪F.N 5, V025b x⟫ < 0`), every point satisfies `LCTriAny F ∨ Gen.LexAny F ∨ LC025bFail x F ∨ LC025bTie x F`. -/
theorem G0d_lc025b_or_fail
    {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hf0 : ⟪F.N 0, V025b x⟫ < 0) (hf1 : ⟪F.N 1, V025b x⟫ < 0) (hf5 : ⟪F.N 5, V025b x⟫ < 0) :
    LCTriAny F ∨ Gen.LexAny F ∨ LC025bFail x F ∨ LC025bTie x F := by
  by_cases hLT : LCTriAny F
  · exact Or.inl hLT
  · by_cases hL : Gen.LexAny F
    · exact Or.inr (Or.inl hL)
    · by_cases hTie : LC025bTie x F
      · exact Or.inr (Or.inr (Or.inr hTie))
      · have H := facts_of_fac F hs ht hx3
        obtain ⟨h3V, h2V, hD⟩ := v025b_fixed_05 F
        have hnot0 : ∀ p ∈ ({4, 6, 7, 8} : Finset (Fin 9)), ⟪F.N p, V025b x⟫ ≠ 0 := by
          intro p hp h0
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          apply hTie
          rcases hp with rfl | rfl | rfl | rfl
          · exact Or.inl h0
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr (Or.inl h0))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h0)))
        have hne : ∀ a ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)),
            ∀ b ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), a ≠ b → h025b x a ≠ h025b x b :=
          fun a ha b hb hab heq => hTie (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, hab, heq⟩))))
        rcases lt_or_gt_of_ne (hnot0 4 (by decide)) with hf4 | hf4 <;>
        rcases lt_or_gt_of_ne (hnot0 6 (by decide)) with hf6 | hf6 <;>
        rcases lt_or_gt_of_ne (hnot0 7 (by decide)) with hf7 | hf7 <;>
        rcases lt_or_gt_of_ne (hnot0 8 (by decide)) with hf8 | hf8
        · exfalso; exact run4_025b F hD h2V hL hne inj_r0534 cyc_r1 rfl rfl
            (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h3V)
            (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf0 | exact hf1 | exact hf4 | exact hf5 | exact hf6 | exact hf7 | exact hf8)
            (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide)
        · by_cases hA1 : AltQuad025b (h025b x 5) (h025b x 3) (h025b x 6) (h025b x 4)
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨hf4, hf6, hf7, hf8, hA1⟩))))
          · exfalso; exact run5_025b F hD h2V hL hne inj_r05364 cyc_r5 rfl rfl
              (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h3V | exact hf8)
              (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf0 | exact hf1 | exact hf4 | exact hf5 | exact hf6 | exact hf7)
              (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) hA1
        · exfalso; exact i4_025b_contra F hf7 h3V.le hf6.le hf8.le
        · by_cases h1 : AltQuad025b (h025b x 5) (h025b x 3) (h025b x 2) (h025b x 6)
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf4, hf6, hf7, hf8, Or.inl h1⟩)))))))))))
          · by_cases h2 : AltQuad025b (h025b x 5) (h025b x 3) (h025b x 2) (h025b x 4)
            · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf4, hf6, hf7, hf8, Or.inr (Or.inl h2)⟩)))))))))))
            · by_cases h3 : AltQuad025b (h025b x 5) (h025b x 3) (h025b x 6) (h025b x 4)
              · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inl h3))⟩)))))))))))
              · by_cases h4 : AltQuad025b (h025b x 5) (h025b x 2) (h025b x 6) (h025b x 4)
                · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩)))))))))))
                · by_cases h5 : AltQuad025b (h025b x 3) (h025b x 2) (h025b x 6) (h025b x 4)
                  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩)))))))))))
                  · exfalso; exact run6_025b F hD h2V hL hne inj_r053264 cyc_r13 rfl rfl
                      (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h3V | exact hf7 | exact hf8)
                      (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf0 | exact hf1 | exact hf4 | exact hf5 | exact hf6)
                      (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide)
                      (by simpa [r053264] using h1) (by simpa [r053264] using h2) (by simpa [r053264] using h3)
                      (by simpa [r053264] using h4) (by simpa [r053264] using h5)
        · by_cases hA1 : AltQuad025b (h025b x 5) (h025b x 2) (h025b x 3) (h025b x 4)
          · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hf4, hf6, hf7, hf8, hA1⟩)))
          · exfalso; exact run5_025b F hD h2V hL hne inj_r05234 cyc_r4 rfl rfl
              (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h3V | exact hf6)
              (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf0 | exact hf1 | exact hf4 | exact hf5 | exact hf7 | exact hf8)
              (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) hA1
        · by_cases h1 : AltQuad025b (h025b x 5) (h025b x 2) (h025b x 3) (h025b x 6)
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf4, hf6, hf7, hf8, Or.inl h1⟩)))))))))
          · by_cases h2 : AltQuad025b (h025b x 5) (h025b x 2) (h025b x 3) (h025b x 4)
            · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf4, hf6, hf7, hf8, Or.inr (Or.inl h2)⟩)))))))))
            · by_cases h3 : AltQuad025b (h025b x 5) (h025b x 2) (h025b x 6) (h025b x 4)
              · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inl h3))⟩)))))))))
              · by_cases h4 : AltQuad025b (h025b x 5) (h025b x 3) (h025b x 6) (h025b x 4)
                · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩)))))))))
                · by_cases h5 : AltQuad025b (h025b x 2) (h025b x 3) (h025b x 6) (h025b x 4)
                  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩)))))))))
                  · exfalso; exact run6_025b F hD h2V hL hne inj_r052364 cyc_r10 rfl rfl
                      (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h3V | exact hf6 | exact hf8)
                      (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf0 | exact hf1 | exact hf4 | exact hf5 | exact hf7)
                      (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide)
                      (by simpa [r052364] using h1) (by simpa [r052364] using h2) (by simpa [r052364] using h3)
                      (by simpa [r052364] using h4) (by simpa [r052364] using h5)
        · by_cases h1 : AltQuad025b (h025b x 5) (h025b x 2) (h025b x 6) (h025b x 3)
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf4, hf6, hf7, hf8, Or.inl h1⟩)))))))))))
          · by_cases h2 : AltQuad025b (h025b x 5) (h025b x 2) (h025b x 6) (h025b x 4)
            · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf4, hf6, hf7, hf8, Or.inr (Or.inl h2)⟩)))))))))))
            · by_cases h3 : AltQuad025b (h025b x 5) (h025b x 2) (h025b x 3) (h025b x 4)
              · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inl h3))⟩)))))))))))
              · by_cases h4 : AltQuad025b (h025b x 5) (h025b x 6) (h025b x 3) (h025b x 4)
                · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩)))))))))))
                · by_cases h5 : AltQuad025b (h025b x 2) (h025b x 6) (h025b x 3) (h025b x 4)
                  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩)))))))))))
                  · exfalso; exact run6_025b F hD h2V hL hne inj_r052634 cyc_r12 rfl rfl
                      (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h3V | exact hf6 | exact hf7)
                      (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf0 | exact hf1 | exact hf4 | exact hf5 | exact hf8)
                      (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide)
                      (by simpa [r052634] using h1) (by simpa [r052634] using h2) (by simpa [r052634] using h3)
                      (by simpa [r052634] using h4) (by simpa [r052634] using h5)
        · by_cases hA1 : AltQuad025b (h025b x 5) (h025b x 2) (h025b x 6) (h025b x 4)
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf4, hf6, hf7, hf8, hA1⟩)))))))
          · exfalso; exact run5_025b F hD h2V hL hne inj_r05264 cyc_r8 rfl rfl
              (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h3V | exact hf6 | exact hf7 | exact hf8)
              (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf0 | exact hf1 | exact hf4 | exact hf5)
              (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) hA1
        · by_cases hA1 : AltQuad025b (h025b x 5) (h025b x 3) (h025b x 4) (h025b x 6)
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨hf4, hf6, hf7, hf8, hA1⟩)))))
          · exfalso; exact run5_025b F hD h2V hL hne inj_r05346 cyc_r6 rfl rfl
              (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h3V | exact hf4)
              (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf0 | exact hf1 | exact hf5 | exact hf6 | exact hf7 | exact hf8)
              (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) hA1
        · exfalso; exact run4_025b F hD h2V hL hne inj_r0536 cyc_r2 rfl rfl
            (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h3V | exact hf4 | exact hf8)
            (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf0 | exact hf1 | exact hf5 | exact hf6 | exact hf7)
            (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide)
        · exfalso; exact i4_025b_contra F hf7 h3V.le hf6.le hf8.le
        · by_cases hA1 : AltQuad025b (h025b x 5) (h025b x 3) (h025b x 2) (h025b x 6)
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf4, hf6, hf7, hf8, hA1⟩))))))))
          · exfalso; exact run5_025b F hD h2V hL hne inj_r05326 cyc_r9 rfl rfl
              (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h3V | exact hf4 | exact hf7 | exact hf8)
              (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf0 | exact hf1 | exact hf5 | exact hf6)
              (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) hA1
        · by_cases h1 : AltQuad025b (h025b x 5) (h025b x 2) (h025b x 3) (h025b x 4)
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf4, hf6, hf7, hf8, Or.inl h1⟩))))))))))
          · by_cases h2 : AltQuad025b (h025b x 5) (h025b x 2) (h025b x 3) (h025b x 6)
            · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf4, hf6, hf7, hf8, Or.inr (Or.inl h2)⟩))))))))))
            · by_cases h3 : AltQuad025b (h025b x 5) (h025b x 2) (h025b x 4) (h025b x 6)
              · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inl h3))⟩))))))))))
              · by_cases h4 : AltQuad025b (h025b x 5) (h025b x 3) (h025b x 4) (h025b x 6)
                · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩))))))))))
                · by_cases h5 : AltQuad025b (h025b x 2) (h025b x 3) (h025b x 4) (h025b x 6)
                  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩))))))))))
                  · exfalso; exact run6_025b F hD h2V hL hne inj_r052346 cyc_r11 rfl rfl
                      (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h3V | exact hf4 | exact hf6)
                      (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf0 | exact hf1 | exact hf5 | exact hf7 | exact hf8)
                      (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide)
                      (by simpa [r052346] using h1) (by simpa [r052346] using h2) (by simpa [r052346] using h3)
                      (by simpa [r052346] using h4) (by simpa [r052346] using h5)
        · by_cases hA1 : AltQuad025b (h025b x 5) (h025b x 2) (h025b x 3) (h025b x 6)
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf4, hf6, hf7, hf8, hA1⟩))))))
          · exfalso; exact run5_025b F hD h2V hL hne inj_r05236 cyc_r7 rfl rfl
              (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h3V | exact hf4 | exact hf6 | exact hf8)
              (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf0 | exact hf1 | exact hf5 | exact hf7)
              (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) hA1
        · exfalso; exact i3_025b_contra F H hf1 hf5 hf4.le hf7.le hf8.le
        · exfalso; exact run4_025b F hD h2V hL hne inj_r0526 cyc_r3 rfl rfl
            (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h3V | exact hf4 | exact hf6 | exact hf7 | exact hf8)
            (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf0 | exact hf1 | exact hf5)
            (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide)

/-- **A318 `[G0d]` mirror (`LC046_06` via `pi24` / `sym24`):** -/
theorem G0d_lc046b_or_fail
    {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hf0 : ⟪(sym24 F).N 0, V025b (x ∘ pi24)⟫ < 0)
    (hf1 : ⟪(sym24 F).N 1, V025b (x ∘ pi24)⟫ < 0)
    (hf5 : ⟪(sym24 F).N 5, V025b (x ∘ pi24)⟫ < 0) :
    LCTriAny (sym24 F) ∨ Gen.LexAny (sym24 F) ∨ LC025bFail (x ∘ pi24) (sym24 F) ∨ LC025bTie (x ∘ pi24) (sym24 F) := by
  have hx3' : (x ∘ pi24) 3 - (x ∘ pi24) 0 = t • ((x ∘ pi24) 4 - (x ∘ pi24) 0) + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
    simp only [Function.comp_apply, pi24_3, pi24_0, pi24_4, pi24_5]; rw [hx3]; abel
  exact G0d_lc025b_or_fail ht hs hx3' hf0 hf1 hf5

end Minimality.FootView025b
