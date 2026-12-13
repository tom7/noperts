module

public import Minimality.FootView012f

/-!
# FootView126: `LC126_26` (`LCRows F 5 2 6 1`) + `lc012_or_fail_core`

Proves:
1. `V126`, `mu126`, `h126` (`h''_i = Yf_i1 + Yf_i2 - Yf_i0 * mu''`, `h''_2 = h''_6 = 1`,
   `h''_0 = -mu'' ≤ 0`), and `v126_pos_of_ob1`.
2. `lcTriAny_of_v126_cyc`: generic `LCRows F 5 2 6 1` (`LCTriAny F`) closer from any
   `S0xCycUD` rim (`k ≥ 3`) with `c 0 = 2`, `c 1 = 6`, `∀ i, c i ≠ 1`, and
   `IsCyclicUnimodal (skipAt ... 0)`.
3. All 16 realizable rims of `LC126_26` (`c260`..`c263405`) and A314's 4 ring identities
   `C1`–`C4` killing all 16/16 unrealizable masks (zero `FacetCellF` needed).
4. `lc126_or_fail_core`: `OB1 x → 0 < s → 0 < t → hx3 → LCTriAny F ∨ LC126Fail x F ∨ LC126Tie x F`.
5. `lc012_or_fail_core`: `OB1 x → 0 < s → 0 < t → hx3 → ¬ FacetCellF F → LCTriAny F ∨ Gen.LexAny F ∨ LC012Fail x F ∨ LC012Tie x F`.
-/

@[expose] public section

namespace Minimality.FootView126

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT
open Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Sym Minimality.T24.Z0
open Minimality.T24.TailCerts Minimality.T24.ResidueRows Minimality.Frame Minimality.RimCell
open Minimality.TailK2Close Minimality.TailR0Cells Minimality.FootView012
open Minimality.CoverOB1 Minimality.FootView012b Minimality.FootView012f

/-! ### 1. `V126`, `M00_126`, `mu126`, `h126` -/

noncomputable def A126 (x : Fin 7 → ℝ³) : ℝ := Gm x 2 2 - Gm x 1 2
noncomputable def B126 (x : Fin 7 → ℝ³) : ℝ := Gm x 1 1 - Gm x 1 2
noncomputable def M00_126 (x : Fin 7 → ℝ³) : ℝ := Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2
noncomputable def mu126 (x : Fin 7 → ℝ³) : ℝ :=
  (A126 x * (-Gm x 0 1) + B126 x * (-Gm x 0 2)) / M00_126 x

noncomputable def V126 (x : Fin 7 → ℝ³) : ℝ³ :=
  A126 x • (x 2 - x 1) + B126 x • (x 6 - x 1)

noncomputable def h126 (x : Fin 7 → ℝ³) (i : Fin 7) : ℝ :=
  ⟪x i - x 1, V126 x⟫ / M00_126 x

theorem v126_pos_of_ob1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    0 < A126 x ∧ 0 < B126 x ∧ 0 < M00_126 x ∧ 0 ≤ mu126 x := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h21 : x 2 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h61 : x 6 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have hg11 : 0 < Gm x 1 1 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr h21
  have hg22 : 0 < Gm x 2 2 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr h61
  have hg01 : Gm x 0 1 ≤ 0 := by simpa [Gm, frameGram] using hO.1
  have hg02 : Gm x 0 2 ≤ 0 := by simpa [Gm, frameGram] using hO.2.1
  have hg12 : Gm x 1 2 ≤ 0 := by simpa [Gm, frameGram] using hO.2.2
  have hA : 0 < A126 x := by unfold A126; linarith
  have hB : 0 < B126 x := by unfold B126; linarith
  have hM00 : 0 < M00_126 x := by
    have hli : ¬ ∃ c : ℝ, x 6 - x 1 = c • (x 2 - x 1) := by
      rintro ⟨c, hc⟩
      have hdet : (frameE x 1 0 2 6).det =
          Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := frame_det x 1 0 2 6
      apply frameE_det_ne_of_fac F
      rw [hdet, hc]
      simp only [Minimality.Split.det3, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.smul_apply, smul_eq_mul]
      ring
    let u := x 2 - x 1
    let v := x 6 - x 1
    let w := ⟪u, u⟫ • v - ⟪u, v⟫ • u
    have hw : w ≠ 0 := by
      intro h0
      apply hli
      refine ⟨⟪u, v⟫ / ⟪u, u⟫, ?_⟩
      have h1 : ⟪u, u⟫ • v = ⟪u, v⟫ • u := sub_eq_zero.mp h0
      have hne : ⟪u, u⟫ ≠ 0 := (real_inner_self_pos.mpr h21).ne'
      have h2 := congrArg (fun z : ℝ³ => (⟪u, u⟫⁻¹) • z) h1
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
      simpa [div_eq_inv_mul] using h2
    have hww : 0 < ⟪w, w⟫ := real_inner_self_pos.mpr hw
    have hid : ⟪w, w⟫ = ⟪u, u⟫ * (⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2) := by
      simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm u v]
      ring
    have hpos : 0 < ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 := by
      rw [hid] at hww
      exact (mul_pos_iff_of_pos_left (real_inner_self_pos.mpr h21)).mp hww
    simpa [M00_126, Gm, frameGram, u, v] using hpos
  have hmu : 0 ≤ mu126 x := by
    unfold mu126
    exact div_nonneg (by nlinarith) hM00.le
  exact ⟨hA, hB, hM00, hmu⟩

theorem h126_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hM : M00_126 x ≠ 0) (i : Fin 7) :
    h126 x i = (Yf x i 1 + Yf x i 2) - Yf x i 0 * mu126 x := by
  have hE := frameE_det_ne_of_fac F
  have hi : x i - x 1 = emb (frameE x 1 0 2 6) (Yf x i) := by
    rw [sub_eq_iff_eq_add']
    exact frame_eq x 1 0 2 6 hE i
  have hV : V126 x = emb (frameE x 1 0 2 6) ![0, A126 x, B126 x] := by
    rw [V126, emb_frameE_eq]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hG : (frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6 = Gm x := by
    ext a b
    simp [Gm, frameGram, Matrix.mul_apply, Fin.sum_univ_three, frameE, PiLp.inner_apply]
    ring
  rw [h126, hi, hV, inner_emb, hG]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hs01 : Gm x 1 0 = Gm x 0 1 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 1) 0).symm
  have hs02 : Gm x 2 0 = Gm x 0 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 0).symm
  have hs12 : Gm x 2 1 = Gm x 1 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
  rw [hs01, hs02, hs12]
  unfold mu126 A126 B126 M00_126 at *
  have hM' : Gm x 2 2 * Gm x 1 1 - Gm x 1 2 ^ 2 ≠ 0 := by rw [mul_comm]; exact hM
  field_simp [hM, hM']
  ring

theorem h126_260 {x : Fin 7 → ℝ³} (_F : S0xFac 9 s0x_S24 x) (hM : M00_126 x ≠ 0) :
    h126 x 2 = 1 ∧ h126 x 6 = 1 ∧ h126 x 0 = -mu126 x := by
  have h2 : h126 x 2 = 1 := by
    rw [h126, V126, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have g11 : ⟪x 2 - x 1, x 2 - x 1⟫ = Gm x 1 1 := by simp [Gm, frameGram]
    have g12 : ⟪x 2 - x 1, x 6 - x 1⟫ = Gm x 1 2 := by simp [Gm, frameGram]
    rw [g11, g12, div_eq_one_iff_eq hM]; unfold A126 B126 M00_126; ring
  have h6 : h126 x 6 = 1 := by
    rw [h126, V126, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have g21 : ⟪x 6 - x 1, x 2 - x 1⟫ = Gm x 1 2 := by simp [Gm, frameGram, real_inner_comm]
    have g22 : ⟪x 6 - x 1, x 6 - x 1⟫ = Gm x 2 2 := by simp [Gm, frameGram]
    rw [g21, g22, div_eq_one_iff_eq hM]; unfold A126 B126 M00_126; ring
  have h0 : h126 x 0 = -mu126 x := by
    rw [h126, V126, mu126, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have g01 : ⟪x 0 - x 1, x 2 - x 1⟫ = Gm x 0 1 := by simp [Gm, frameGram]
    have g02 : ⟪x 0 - x 1, x 6 - x 1⟫ = Gm x 0 2 := by simp [Gm, frameGram]
    rw [g01, g02]; ring
  exact ⟨h2, h6, h0⟩

theorem h126_L {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hM : M00_126 x ≠ 0)
    {s t : ℝ} (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    h126 x 3 - h126 x 2 = s * (h126 x 4 - h126 x 2) + t * (h126 x 5 - h126 x 2) +
      (s + t - 1) * (mu126 x + 1) := by
  have hdot := congrArg (fun v => ⟪v, V126 x⟫) hx3
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at hdot
  have heq : ∀ i, ⟪x i - x 1, V126 x⟫ = M00_126 x * h126 x i := fun i => by
    unfold h126; field_simp [hM]
  have hdiff : ∀ i j, ⟪x i, V126 x⟫ - ⟪x j, V126 x⟫ = M00_126 x * (h126 x i - h126 x j) := fun i j => by
    have := heq i; have := heq j
    rw [inner_sub_left] at *; linarith
  rw [hdiff 3 0, hdiff 4 0, hdiff 5 0] at hdot
  have h02 := h126_260 F hM
  have hmul : M00_126 x * ((h126 x 3 - h126 x 2) -
      (s * (h126 x 4 - h126 x 2) + t * (h126 x 5 - h126 x 2) + (s + t - 1) * (mu126 x + 1))) = 0 := by
    rw [h02.2.2] at hdot
    rw [h02.1]
    linear_combination hdot
  have := (mul_eq_zero.mp hmul).resolve_left hM
  linarith

/-! ### 2. `det3` transport & `lcTriAny_of_v126_cyc` (`LCRows F 5 2 6 1`) -/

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
  have h12 : (det3 e nU nD * det3 e q1 u) *
      (det3 e nU nD * det3 e q2 u) =
      (det3 e nU nD) ^ 2 *
      (det3 e q1 u * det3 e q2 u) := by ring
  rw [← h12, ← id1, ← id2]
  exact mul_pos (mul_pos hee pos1) (mul_pos hee pos2)

private theorem isCyclicUnimodal_two {z : ZMod 2 → ℝ} (hinj : Function.Injective z) :
    IsCyclicUnimodal z := by
  refine ⟨hinj, Finset.card_eq_one.mpr ?_⟩
  rcases lt_or_gt_of_ne (fun h : z 0 = z 1 => absurd (hinj h) (by decide)) with h01 | h10
  · refine ⟨1, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          show z (1 - 1) < z 1 from h01, show z (1 + 1) < z 1 from h01⟩, ?_⟩⟩
    intro i hi; rw [Finset.mem_filter] at hi; fin_cases i
    · exact absurd hi.2.1 (by simp only [zero_sub]; exact not_lt_of_gt h01)
    · rfl
  · refine ⟨0, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          show z (0 - 1) < z 0 from h10, show z (0 + 1) < z 0 from h10⟩, ?_⟩⟩
    intro i hi; rw [Finset.mem_filter] at hi; fin_cases i
    · rfl
    · exact absurd hi.2.1 (by simp only [show (1 : ZMod 2) - 1 = 0 from rfl]; exact not_lt_of_gt h10)

def AltQuad126 (a b c d : ℝ) : Prop :=
  (a < b ∧ c < b ∧ c < d ∧ a < d) ∨ (b < a ∧ b < c ∧ d < c ∧ d < a)

private theorem isCyclicUnimodal_four_of_no_alt {z : ZMod 4 → ℝ} (hinj : Function.Injective z)
    (hno : ¬ AltQuad126 (z 0) (z 1) (z 2) (z 3)) :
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
  intro j hj; rw [Finset.mem_filter] at hj; rcases hj with ⟨-, hj1, hj2⟩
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
  rcases hi_cases with rfl | rfl | rfl | rfl <;> rcases hj_cases with rfl | rfl | rfl | rfl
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
    (h0123 : ¬ AltQuad126 (z 0) (z 1) (z 2) (z 3))
    (h0124 : ¬ AltQuad126 (z 0) (z 1) (z 2) (z 4))
    (h0134 : ¬ AltQuad126 (z 0) (z 1) (z 3) (z 4))
    (h0234 : ¬ AltQuad126 (z 0) (z 2) (z 3) (z 4))
    (h1234 : ¬ AltQuad126 (z 1) (z 2) (z 3) (z 4)) :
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
  intro j hj; rw [Finset.mem_filter] at hj; rcases hj with ⟨-, hj1, hj2⟩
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
  rcases hi_cases with rfl | rfl | rfl | rfl | rfl <;> rcases hj_cases with rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | exact absurd rfl hne
    | (exfalso
       try have ha' := hlt 0 (by decide)
       try have hb' := hlt 1 (by decide)
       try have hc' := hlt 2 (by decide)
       try have hd' := hlt 3 (by decide)
       try have he' := hlt 4 (by decide)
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

private theorem det3_edge_same_sign_of_cyc_126 {N : ℕ} (hN : 2 ≤ N) {x : Fin 7 → ℝ³}
    (F : S0xFac 9 s0x_S24 x)
    {c : ZMod (N + 1) → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V126 x⟫)
    (hD : ∀ t ∈ Dn, t ≠ 5 → ⟪F.N t, V126 x⟫ < 0)
    (i : ZMod (N + 1)) (hi0 : ∀ t ∈ Dn, c i ∈ s0x_S24 t → c (i + 1) ∈ s0x_S24 t → t ≠ 5)
    (q1 q2 : Fin 7) (hq1a : q1 ≠ c i) (hq1b : q1 ≠ c (i + 1))
    (hq2a : q2 ≠ c i) (hq2b : q2 ≠ c (i + 1)) :
    0 < det3 (x (c (i + 1)) - x (c i)) (x q1 - x (c i)) (V126 x) *
        det3 (x (c (i + 1)) - x (c i)) (x q2 - x (c i)) (V126 x) := by
  haveI : NeZero (N + 1) := ⟨Nat.succ_ne_zero N⟩
  obtain ⟨tU, htU, tD, htD, hciU, hciD, hci1U, hci1D, hsep⟩ := hcyc i
  have htD5 : tD ≠ 5 := hi0 tD htD hciD hci1D
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h10 : (1 : ZMod (N + 1)) ≠ 0 := by
    intro h; have hval := congrArg ZMod.val h
    have h1 : (1 : ZMod (N + 1)) = ((1 : ℕ) : ZMod (N + 1)) := by norm_num
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval; exact one_ne_zero hval
  have hne : x (c (i + 1)) - x (c i) ≠ 0 :=
    sub_ne_zero.mpr (fun h => h10 (by simpa [add_eq_left] using hc (hx h)))
  have hUe : ⟪F.N tU, x (c (i + 1)) - x (c i)⟫ = 0 := by
    rw [F.inner_sub, F.zero tU _ hci1U, F.zero tU _ hciU, sub_self]
  have hDe : ⟪F.N tD, x (c (i + 1)) - x (c i)⟫ = 0 := by
    rw [F.inner_sub, F.zero tD _ hci1D, F.zero tD _ hciD, sub_self]
  have hq_le : ∀ q, ⟪F.N tU, x q - x (c i)⟫ ≤ 0 ∧ ⟪F.N tD, x q - x (c i)⟫ ≤ 0 := fun q => by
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
      ⟪F.N tU, x q - x (c i)⟫ < 0 ∨ ⟪F.N tD, x q - x (c i)⟫ < 0 := fun q hqa hqb => by
    rcases hsep q hqa hqb with h | h
    · exact Or.inl (by rw [F.inner_sub, F.zero tU _ hciU, sub_zero]; exact F.neg tU q h)
    · exact Or.inr (by rw [F.inner_sub, F.zero tD _ hciD, sub_zero]; exact F.neg tD q h)
  exact det3_edge_same_sign' (x (c (i + 1)) - x (c i)) (F.N tU) (F.N tD)
    (x q1 - x (c i)) (x q2 - x (c i)) (V126 x)
    hne hUe hDe (hU tU htU) (hD tD htD htD5)
    (hq_le q1).1 (hq_le q1).2 (hq_lt q1 hq1a hq1b)
    (hq_le q2).1 (hq_le q2).2 (hq_lt q2 hq2a hq2b)

private theorem footVec_261_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hM : 0 < M00_126 x) :
    let m := footVec (x 2) (x 6) (x 1)
    m = (⟪m, m⟫ / M00_126 x) • V126 x ∧ m ≠ 0 ∧ 0 < ⟪m, m⟫ / M00_126 x := by
  have hMne := hM.ne'
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h26ne_pt : x 2 ≠ x 6 := fun h => absurd (hx h) (by decide)
  have h21 : ⟪x 2 - x 1, V126 x⟫ = M00_126 x := by
    have h2 := (h126_260 F hMne).1
    rw [h126, div_eq_iff hMne] at h2; linarith
  have h61 : ⟪x 6 - x 1, V126 x⟫ = M00_126 x := by
    have h6 := (h126_260 F hMne).2.1
    rw [h126, div_eq_iff hMne] at h6; linarith
  have h62V : ⟪x 6 - x 2, V126 x⟫ = 0 := by
    rw [show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) from by abel, inner_sub_left, h61, h21, sub_self]
  let m := footVec (x 2) (x 6) (x 1)
  have hm_perp26 : ⟪x 6 - x 2, m⟫ = 0 := by
    rw [show x 6 - x 2 = -(x 2 - x 6) from by abel, inner_neg_left, neg_eq_zero, inner_sub_left, sub_eq_zero]
    exact footVec_tie h26ne_pt
  have hm_21 : ⟪x 2 - x 1, m⟫ = ⟪m, m⟫ := by
    have hm_sub : x 2 - x 1 = m + footLam (x 2) (x 6) (x 1) • (x 2 - x 6) := by
      have hfe := footVec_eq (x 2) (x 6) (x 1)
      change m = (x 2 - x 1) - footLam (x 2) (x 6) (x 1) • (x 2 - x 6) at hfe
      rw [hfe]; abel
    have h26m : ⟪x 2 - x 6, m⟫ = 0 := by
      rw [show x 2 - x 6 = -(x 6 - x 2) from by abel, inner_neg_left, hm_perp26, neg_zero]
    rw [hm_sub, inner_add_left, real_inner_smul_left, h26m, mul_zero, add_zero]
  have hm_eq : m = (⟪m, m⟫ / M00_126 x) • V126 x := by
    let κ := ⟪m, m⟫ / M00_126 x
    let w := m - κ • V126 x
    have hw_62 : ⟪x 6 - x 2, w⟫ = 0 := by
      simp only [w, inner_sub_right, real_inner_smul_right, hm_perp26, h62V, mul_zero, sub_zero]
    have hw_21 : ⟪x 2 - x 1, w⟫ = 0 := by
      simp only [w, inner_sub_right, real_inner_smul_right, hm_21, h21, κ]
      field_simp [hMne]; ring
    have hw_V : ⟪V126 x, w⟫ = 0 := by
      have h61w : ⟪x 6 - x 1, w⟫ = 0 := by
        rw [show x 6 - x 1 = (x 6 - x 2) + (x 2 - x 1) from by abel, inner_add_left, hw_62, hw_21, add_zero]
      unfold V126
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hw_21, h61w]
      ring
    have hw_m : ⟪m, w⟫ = 0 := by
      have hfe := footVec_eq (x 2) (x 6) (x 1)
      change m = (x 2 - x 1) - footLam (x 2) (x 6) (x 1) • (x 2 - x 6) at hfe
      have h26w : ⟪x 2 - x 6, w⟫ = 0 := by
        rw [show x 2 - x 6 = -(x 6 - x 2) from by abel, inner_neg_left, hw_62, neg_zero]
      rw [hfe, inner_sub_left, real_inner_smul_left, hw_21, h26w, mul_zero, sub_zero]
    have hw0 : ⟪w, w⟫ = 0 := by
      rw [show w = m - κ • V126 x from rfl, inner_sub_left, real_inner_smul_left, hw_V, hw_m, mul_zero, sub_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hw0)
  have hm0 : m ≠ 0 := by
    intro h0
    have : ∃ c : ℝ, x 2 - x 1 = c • (x 2 - x 6) := by
      have hfe := footVec_eq (x 2) (x 6) (x 1)
      change m = (x 2 - x 1) - footLam (x 2) (x 6) (x 1) • (x 2 - x 6) at hfe
      rw [h0] at hfe
      exact ⟨footLam (x 2) (x 6) (x 1), sub_eq_zero.mp hfe.symm⟩
    obtain ⟨c, hc⟩ := this
    have h1 := congrArg (fun v => ⟪v, V126 x⟫) hc
    have h26V' : ⟪x 2 - x 6, V126 x⟫ = 0 := by
      rw [show x 2 - x 6 = -(x 6 - x 2) from by abel, inner_neg_left, h62V, neg_zero]
    simp only [real_inner_smul_left, h26V', mul_zero] at h1
    linarith
  exact ⟨hm_eq, hm0, div_pos (real_inner_self_pos.mpr hm0) hM⟩

private theorem inner_m126_lt_iff {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hM : 0 < M00_126 x) (u v : Fin 7) :
    ⟪x u, footVec (x 2) (x 6) (x 1)⟫ < ⟪x v, footVec (x 2) (x 6) (x 1)⟫ ↔ h126 x u < h126 x v := by
  obtain ⟨hm_eq, _, hκ⟩ := footVec_261_eq F hM
  have hm_lt : ⟪x u, footVec (x 2) (x 6) (x 1)⟫ < ⟪x v, footVec (x 2) (x 6) (x 1)⟫ ↔
      ⟪x u, V126 x⟫ < ⟪x v, V126 x⟫ := by
    rw [hm_eq, real_inner_smul_right, real_inner_smul_right]
    constructor <;> intro h <;> nlinarith
  rw [hm_lt, h126, h126, div_lt_div_iff_of_pos_right hM]
  simp only [inner_sub_left]; constructor <;> intro h <;> linarith

private theorem inner_m126_eq_iff {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hM : 0 < M00_126 x) (u v : Fin 7) :
    ⟪x u, footVec (x 2) (x 6) (x 1)⟫ = ⟪x v, footVec (x 2) (x 6) (x 1)⟫ ↔ h126 x u = h126 x v := by
  constructor
  · intro h; by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact absurd ((inner_m126_lt_iff F hM u v).mpr h1) (by rw [h]; exact lt_irrefl _)
    · exact absurd ((inner_m126_lt_iff F hM v u).mpr h1) (by rw [h]; exact lt_irrefl _)
  · intro h; by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact absurd ((inner_m126_lt_iff F hM u v).mp h1) (by rw [h]; exact lt_irrefl _)
    · exact absurd ((inner_m126_lt_iff F hM v u).mp h1) (by rw [h]; exact lt_irrefl _)

/-- Generic `LCRows F 5 2 6 1` (`LCTriAny F`) closer from any `S0xCycUD` rim (`k ≥ 3`)
with `c 0 = 2`, `c 1 = 6`, `∀ i, c i ≠ 1`, and `IsCyclicUnimodal (skipAt ... 0)`. -/
theorem lcTriAny_of_v126_cyc {N : ℕ} (hN : 2 ≤ N) [NeZero N]
    {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hM : 0 < M00_126 x)
    {c : ZMod (N + 1) → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 2) (hc1 : c 1 = 6) (hc_no1 : ∀ i, c i ≠ 1)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V126 x⟫)
    (hD : ∀ t ∈ Dn, t ≠ 5 → ⟪F.N t, V126 x⟫ < 0)
    (h5V : ⟪F.N 5, V126 x⟫ = 0)
    (hUni : IsCyclicUnimodal (skipAt (m := N) (fun i => ⟪x (c i), footVec (x 2) (x 6) (x 1)⟫) 0)) :
    LCTriAny F := by
  haveI : NeZero (N + 1) := ⟨Nat.succ_ne_zero N⟩
  refine ⟨5, 2, 6, 1, by decide, by decide, by decide, ?_⟩
  obtain ⟨hm_eq, hm0, hκ⟩ := footVec_261_eq F hM
  let m := footVec (x 2) (x 6) (x 1)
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
  have h21 : (2 : ZMod (N + 1)) ≠ 1 := by intro h; exact h10 (by linear_combination h)
  have hi0 : ∀ i : ZMod (N + 1), i ≠ 0 → ∀ t ∈ Dn, c i ∈ s0x_S24 t → c (i + 1) ∈ s0x_S24 t → t ≠ 5 := by
    intro i hi t _ hci hci1 ht5
    subst ht5
    change c i ∈ ({1, 2, 6} : Finset (Fin 7)) at hci
    change c (i + 1) ∈ ({1, 2, 6} : Finset (Fin 7)) at hci1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hci hci1
    rcases hci with h1 | h0 | h2
    · exact hc_no1 i h1
    · exact hi (hc (h0.trans hc0.symm))
    · have hi1 : i = 1 := hc (h2.trans hc1.symm)
      subst hi1
      have h12' : (1 : ZMod (N + 1)) + 1 = 2 := by ring
      rw [h12'] at hci1
      rcases hci1 with h1' | h0' | h2'
      · exact hc_no1 2 h1'
      · exact h20 (hc (h0'.trans hc0.symm))
      · exact h21 (hc (h2'.trans hc1.symm))
  have hN5 : F.N 5 ≠ 0 := by
    intro h0
    have hsub := F.inner_sub 5 0 1
    rw [h0, inner_zero_left] at hsub
    linarith [F.neg 5 0 (by decide), F.zero 5 1 (by decide)]
  have h62ne : x 6 - x 2 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hx h) (by decide))
  have h21' : ⟪x 2 - x 1, V126 x⟫ = M00_126 x := by
    have h2 := (h126_260 F hMne).1; rw [h126, div_eq_iff hMne] at h2; linarith
  have h61' : ⟪x 6 - x 1, V126 x⟫ = M00_126 x := by
    have h6 := (h126_260 F hMne).2.1; rw [h126, div_eq_iff hMne] at h6; linarith
  have h62V : ⟪x 6 - x 2, V126 x⟫ = 0 := by
    rw [show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) from by abel, inner_sub_left, h61', h21', sub_self]
  have h12V : ⟪x 1 - x 2, V126 x⟫ = -M00_126 x := by
    rw [show x 1 - x 2 = -(x 2 - x 1) from by abel, inner_neg_left, h21']
  have hs_ne : det3 (x 6 - x 2) (x 1 - x 2) (F.N 5) ≠ 0 := by
    intro h0
    have h2 := det3_perp_identity (x 6 - x 2) (F.N 5) (V126 x) (x 1 - x 2) (F.N 5)
      (by rw [F.inner_sub, F.zero 5 6 (by decide), F.zero 5 2 (by decide), sub_self])
      (by rw [real_inner_comm]; exact h62V)
    rw [h0, mul_zero] at h2
    have h12N5 : ⟪F.N 5, x 1 - x 2⟫ = 0 := by
      rw [F.inner_sub, F.zero 5 1 (by decide), F.zero 5 2 (by decide), sub_self]
    have h12V' : ⟪V126 x, x 1 - x 2⟫ = -M00_126 x := by rw [real_inner_comm]; exact h12V
    rw [h12N5, zero_mul, h12V', zero_sub] at h2
    have hpos : 0 < ⟪x 6 - x 2, x 6 - x 2⟫ * (M00_126 x * ⟪F.N 5, F.N 5⟫) :=
      mul_pos (real_inner_self_pos.mpr h62ne) (mul_pos hM (real_inner_self_pos.mpr hN5))
    linarith
  let s : ℝ := if 0 < det3 (x 6 - x 2) (x 1 - x 2) (F.N 5) then 1 else -1
  have hs_pos : 0 < s * det3 (x 6 - x 2) (x 1 - x 2) (F.N 5) := by
    by_cases h : 0 < det3 (x 6 - x 2) (x 1 - x 2) (F.N 5)
    · simp [s, h]
    · simp [s, h]; exact lt_of_le_of_ne (not_lt.mp h) hs_ne
  have hc2_5 : c 2 ∉ s0x_S24 5 := by
    change c 2 ∉ ({1, 2, 6} : Finset (Fin 7))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hc_no1 2, fun h => h20 (hc (h.trans hc0.symm)), fun h => h21 (hc (h.trans hc1.symm))⟩
  have hVne : V126 x ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at h12V; linarith [hM]
  have hc20_det_ne : det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V126 x) ≠ 0 := by
    intro h0
    have hid := det3_perp_identity (x 6 - x 2) (F.N 5) (V126 x) (x (c 2) - x 2) (V126 x)
      (by rw [F.inner_sub, F.zero 5 6 (by decide), F.zero 5 2 (by decide), sub_self])
      (by rw [real_inner_comm]; exact h62V)
    have hN5_c2 : ⟪F.N 5, x (c 2) - x 2⟫ < 0 := by
      rw [F.inner_sub, F.zero 5 2 (by decide), sub_zero]; exact F.neg 5 _ hc2_5
    have heq : det3 (x 6 - x 2) (x (c 2) - x 2) (V126 x) =
        det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V126 x) := by
      rw [hc0, hc1]; simp only [det3_expand, PiLp.sub_apply]; ring
    rw [heq, h0, mul_zero, h5V, mul_zero, sub_zero] at hid
    have hneg : ⟪x 6 - x 2, x 6 - x 2⟫ * (⟪F.N 5, x (c 2) - x 2⟫ * ⟪V126 x, V126 x⟫) < 0 :=
      mul_neg_of_pos_of_neg (real_inner_self_pos.mpr h62ne)
        (mul_neg_of_neg_of_pos hN5_c2 (real_inner_self_pos.mpr hVne))
    linarith
  have hc20_m_ne : det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m ≠ 0 := by
    have e : det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m =
        (⟪m, m⟫ / M00_126 x) * det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V126 x) := by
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
  · have hid := det3_perp_identity (x 6 - x 2) (F.N 5) (V126 x) (x (c 2) - x 2) (V126 x)
      (by rw [F.inner_sub, F.zero 5 6 (by decide), F.zero 5 2 (by decide), sub_self])
      (by rw [real_inner_comm]; exact h62V)
    have hN5_c2 : ⟪F.N 5, x (c 2) - x 2⟫ < 0 := by
      rw [F.inner_sub, F.zero 5 2 (by decide), sub_zero]; exact F.neg 5 _ hc2_5
    rw [h5V, mul_zero, sub_zero] at hid
    have hlhs : ⟪x 6 - x 2, x 6 - x 2⟫ * (⟪F.N 5, x (c 2) - x 2⟫ * ⟪V126 x, V126 x⟫) < 0 :=
      mul_neg_of_pos_of_neg (real_inner_self_pos.mpr h62ne)
        (mul_neg_of_neg_of_pos hN5_c2 (real_inner_self_pos.mpr hVne))
    have hrhs : det3 (x 6 - x 2) (F.N 5) (V126 x) *
        det3 (x 6 - x 2) (x (c 2) - x 2) (V126 x) =
        -(det3 (F.N 5) (x 6 - x 2) (V126 x) *
          det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V126 x)) := by
      rw [hc0, hc1]; simp only [det3_expand, PiLp.sub_apply]; ring
    have hsame_V : 0 < det3 (F.N 5) (x 6 - x 2) (V126 x) *
        det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V126 x) := by linarith
    have hsame_m : 0 < det3 (F.N 5) (x 6 - x 2) m *
        det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m := by
      have e1 : det3 (F.N 5) (x 6 - x 2) m =
          (⟪m, m⟫ / M00_126 x) * det3 (F.N 5) (x 6 - x 2) (V126 x) := by
        dsimp only [m]; conv_lhs => rw [hm_eq, det3_smul_right]
      have e2 : det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m =
          (⟪m, m⟫ / M00_126 x) * det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V126 x) := by
        dsimp only [m]; conv_lhs => rw [hm_eq, det3_smul_right]
      rw [e1, e2]
      have : ((⟪m, m⟫ / M00_126 x) * det3 (F.N 5) (x 6 - x 2) (V126 x)) *
          ((⟪m, m⟫ / M00_126 x) * det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V126 x)) =
          (⟪m, m⟫ / M00_126 x) ^ 2 * (det3 (F.N 5) (x 6 - x 2) (V126 x) *
            det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V126 x)) := by ring
      rw [this]; exact mul_pos (pow_pos hκ 2) hsame_V
    refine mul_pos_of_sq_mul_pos (a := det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m) ?_
    nlinarith [mul_pos hσ_pos hsame_m,
      show (σ * det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m) *
          (det3 (F.N 5) (x 6 - x 2) m *
            det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m) =
        (det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m) ^ 2 *
          (σ * det3 (F.N 5) (x 6 - x 2) m) from by ring]
  · intro q hq hq2 hq6
    change q ∈ ({1, 2, 6} : Finset (Fin 7)) at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact hs_pos
    · exact absurd rfl hq2
    · exact absurd rfl hq6
  · have hstep : ∀ i : ZMod (N + 1), i ≠ 0 →
        0 < σ * det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) m →
        ∀ q : Fin 7, x q ≠ x (c i) → x q ≠ x (c (i + 1)) →
          0 < σ * det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) m := by
      intro i hi hbase q hq1 hq2
      have hqi : q ≠ c i := fun h => hq1 (by rw [h])
      have hqi1 : q ≠ c (i + 1) := fun h => hq2 (by rw [h])
      have him1 : c (i - 1) ≠ c i := fun h => h10 (by have := hc h; linear_combination -this)
      have him1' : c (i - 1) ≠ c (i + 1) := fun h => h20 (by have := hc h; linear_combination -this)
      have hsame_V := det3_edge_same_sign_of_cyc_126 hN F hc hcyc hU hD i (hi0 i hi)
        q (c (i - 1)) hqi hqi1 him1 him1'
      have hsame_m : 0 < det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) m *
          det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) m := by
        have e1 : det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) m =
            (⟪m, m⟫ / M00_126 x) * det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (V126 x) := by
          dsimp only [m]; conv_lhs => rw [hm_eq, det3_smul_right]
        have e2 : det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) m =
            (⟪m, m⟫ / M00_126 x) * det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) (V126 x) := by
          dsimp only [m]; conv_lhs => rw [hm_eq, det3_smul_right]
        rw [e1, e2]
        have : ((⟪m, m⟫ / M00_126 x) * det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (V126 x)) *
            ((⟪m, m⟫ / M00_126 x) * det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) (V126 x)) =
            (⟪m, m⟫ / M00_126 x) ^ 2 * (det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (V126 x) *
              det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) (V126 x)) := by ring
        rw [this]; exact mul_pos (pow_pos hκ 2) hsame_V
      have hne0 : det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) m ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hbase; exact lt_irrefl _ hbase
      exact mul_pos_of_sq_mul_pos
        (a := det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) m)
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
            intro h; have hval := congrArg ZMod.val h
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval; exact hk0 hval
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
      by_contra h; have h0 : i.val = 0 := by omega
      exact hi (by rw [← ZMod.natCast_zmod_val i, h0, Nat.cast_zero])
    have hvalN : i.val ≤ N := Nat.le_of_lt_succ (ZMod.val_lt i)
    have hbase := hnat i.val hval1 hvalN
    rw [ZMod.natCast_zmod_val] at hbase
    exact hstep i hi hbase q hq1 hq2

/-! ### 3. The 16 realizable rims of `LC126_26` and A314's 4 ring identities `C1`–`C4` -/

private def r260    : ZMod 3 → Fin 7 := ![2, 6, 0]
private def r263    : ZMod 3 → Fin 7 := ![2, 6, 3]
private def r2643   : ZMod 4 → Fin 7 := ![2, 6, 4, 3]
private def r2635   : ZMod 4 → Fin 7 := ![2, 6, 3, 5]
private def r2640   : ZMod 4 → Fin 7 := ![2, 6, 4, 0]
private def r2605   : ZMod 4 → Fin 7 := ![2, 6, 0, 5]
private def r26435  : ZMod 5 → Fin 7 := ![2, 6, 4, 3, 5]
private def r26405  : ZMod 5 → Fin 7 := ![2, 6, 4, 0, 5]
private def r26043  : ZMod 5 → Fin 7 := ![2, 6, 0, 4, 3]
private def r26350  : ZMod 5 → Fin 7 := ![2, 6, 3, 5, 0]
private def r26340  : ZMod 5 → Fin 7 := ![2, 6, 3, 4, 0]
private def r26053  : ZMod 5 → Fin 7 := ![2, 6, 0, 5, 3]
private def r260435 : ZMod 6 → Fin 7 := ![2, 6, 0, 4, 3, 5]
private def r264350 : ZMod 6 → Fin 7 := ![2, 6, 4, 3, 5, 0]
private def r264053 : ZMod 6 → Fin 7 := ![2, 6, 4, 0, 5, 3]
private def r263405 : ZMod 6 → Fin 7 := ![2, 6, 3, 4, 0, 5]

private theorem inj_r260    : Function.Injective r260    := by decide
private theorem inj_r263    : Function.Injective r263    := by decide
private theorem inj_r2643   : Function.Injective r2643   := by decide
private theorem inj_r2635   : Function.Injective r2635   := by decide
private theorem inj_r2640   : Function.Injective r2640   := by decide
private theorem inj_r2605   : Function.Injective r2605   := by decide
private theorem inj_r26435  : Function.Injective r26435  := by decide
private theorem inj_r26405  : Function.Injective r26405  := by decide
private theorem inj_r26043  : Function.Injective r26043  := by decide
private theorem inj_r26350  : Function.Injective r26350  := by decide
private theorem inj_r26340  : Function.Injective r26340  := by decide
private theorem inj_r26053  : Function.Injective r26053  := by decide
private theorem inj_r260435 : Function.Injective r260435 := by decide
private theorem inj_r264350 : Function.Injective r264350 := by decide
private theorem inj_r264053 : Function.Injective r264053 := by decide
private theorem inj_r263405 : Function.Injective r263405 := by decide

private theorem cyc_r1  : S0xCycUD s0x_S24 r260    {2, 3, 4, 6, 7, 8} {0, 1, 5}                := by decide
private theorem cyc_r2  : S0xCycUD s0x_S24 r263    {7}                {0, 1, 2, 3, 4, 5, 6, 8} := by decide
private theorem cyc_r3  : S0xCycUD s0x_S24 r2643   {7, 8}             {0, 1, 2, 3, 4, 5, 6}    := by decide
private theorem cyc_r4  : S0xCycUD s0x_S24 r2635   {6, 7}             {0, 1, 2, 3, 4, 5, 8}    := by decide
private theorem cyc_r5  : S0xCycUD s0x_S24 r2640   {2, 3, 6, 7, 8}    {0, 1, 4, 5}             := by decide
private theorem cyc_r6  : S0xCycUD s0x_S24 r2605   {3, 4, 6, 7, 8}    {0, 1, 2, 5}             := by decide
private theorem cyc_r7  : S0xCycUD s0x_S24 r26435  {6, 7, 8}          {0, 1, 2, 3, 4, 5}       := by decide
private theorem cyc_r8  : S0xCycUD s0x_S24 r26405  {3, 6, 7, 8}       {0, 1, 2, 4, 5}          := by decide
private theorem cyc_r9  : S0xCycUD s0x_S24 r26043  {4, 7, 8}          {0, 1, 2, 3, 5, 6}       := by decide
private theorem cyc_r10 : S0xCycUD s0x_S24 r26350  {2, 6, 7}          {0, 1, 3, 4, 5, 8}       := by decide
private theorem cyc_r11 : S0xCycUD s0x_S24 r26340  {2, 3, 6, 7}       {0, 1, 4, 5, 8}          := by decide
private theorem cyc_r12 : S0xCycUD s0x_S24 r26053  {3, 4, 7, 8}       {0, 1, 2, 5, 6}          := by decide
private theorem cyc_r13 : S0xCycUD s0x_S24 r260435 {4, 6, 7, 8}       {0, 1, 2, 3, 5}          := by decide
private theorem cyc_r14 : S0xCycUD s0x_S24 r264350 {2, 6, 7, 8}       {0, 1, 3, 4, 5}          := by decide
private theorem cyc_r15 : S0xCycUD s0x_S24 r264053 {3, 7, 8}          {0, 1, 2, 4, 5, 6}       := by decide
private theorem cyc_r16 : S0xCycUD s0x_S24 r263405 {3, 6, 7}          {0, 1, 2, 4, 5, 8}       := by decide

private theorem skipAt3_inj_126 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hM : 0 < M00_126 x)
    {c : ZMod 4 → Fin 7} (h12 : h126 x (c 1) ≠ h126 x (c 2))
    (h13 : h126 x (c 1) ≠ h126 x (c 3)) (h23 : h126 x (c 2) ≠ h126 x (c 3)) :
    Function.Injective (skipAt (m := 3) (fun i => ⟪x (c i), footVec (x 2) (x 6) (x 1)⟫) 0) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    simp only [skipAt, Fin.succAbove, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hij
    rw [inner_m126_eq_iff F hM] at hij
    first | exact h12 hij | exact h12 hij.symm | exact h13 hij | exact h13 hij.symm
          | exact h23 hij | exact h23 hij.symm

private theorem skipAt4_inj_126 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hM : 0 < M00_126 x)
    {c : ZMod 5 → Fin 7}
    (hinj : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → h126 x (c i) ≠ h126 x (c j)) :
    Function.Injective (skipAt (m := 4) (fun i => ⟪x (c i), footVec (x 2) (x 6) (x 1)⟫) 0) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    simp only [skipAt, Fin.succAbove, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hij
    rw [inner_m126_eq_iff F hM] at hij
    exact hinj _ _ (by decide) (by decide) (by decide) hij

private theorem skipAt5_inj_126 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hM : 0 < M00_126 x)
    {c : ZMod 6 → Fin 7}
    (hinj : ∀ i j : Fin 6, i ≠ 0 → j ≠ 0 → i ≠ j → h126 x (c i) ≠ h126 x (c j)) :
    Function.Injective (skipAt (m := 5) (fun i => ⟪x (c i), footVec (x 2) (x 6) (x 1)⟫) 0) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    simp only [skipAt, Fin.succAbove, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hij
    rw [inner_m126_eq_iff F hM] at hij
    exact hinj _ _ (by decide) (by decide) (by decide) hij

private theorem not_altQuad_m126 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hM : 0 < M00_126 x)
    {a b c d : Fin 7} (hno : ¬ AltQuad126 (h126 x a) (h126 x b) (h126 x c) (h126 x d)) :
    ¬ AltQuad126 ⟪x a, footVec (x 2) (x 6) (x 1)⟫ ⟪x b, footVec (x 2) (x 6) (x 1)⟫
                 ⟪x c, footVec (x 2) (x 6) (x 1)⟫ ⟪x d, footVec (x 2) (x 6) (x 1)⟫ := by
  rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
  · rw [inner_m126_lt_iff F hM] at h1 h2 h3 h4; exact hno (Or.inl ⟨h1, h2, h3, h4⟩)
  · rw [inner_m126_lt_iff F hM] at h1 h2 h3 h4; exact hno (Or.inr ⟨h1, h2, h3, h4⟩)

/-! #### A314 Identities C1, C2, C3 (I4), C4 -/

private theorem c1_126_contra {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (H : Facts (Yf x) s t) (hA : 0 < A126 x) (hB : 0 < B126 x)
    (hf2 : 0 ≤ ⟪F.N 2, V126 x⟫) (hf6 : ⟪F.N 6, V126 x⟫ ≤ 0) : False := by
  have k2 : 0 < -F.f 2 (x 1) := neg_pos.mpr (F.neg 2 1 (by decide))
  have k6 : 0 < -F.f 6 (x 1) := neg_pos.mpr (F.neg 6 1 (by decide))
  let W : ℝ³ := (-F.f 6 (x 1)) • F.N 2 - (-F.f 2 (x 1)) • F.N 6
  have hW21 : ⟪W, x 2 - x 1⟫ = 0 := by
    simp only [W, inner_sub_left, real_inner_smul_left, F.inner_sub,
      F.zero 2 2 (by decide), F.zero 6 2 (by decide), zero_sub]; ring
  have hW52 : ⟪W, x 5 - x 2⟫ = 0 := by
    simp only [W, inner_sub_left, real_inner_smul_left, F.inner_sub,
      F.zero 2 5 (by decide), F.zero 2 2 (by decide),
      F.zero 6 5 (by decide), F.zero 6 2 (by decide), sub_self]; ring
  have hW01 : 0 < ⟪W, x 0 - x 1⟫ := by
    have h02 : ⟪W, x 0 - x 2⟫ = -((-F.f 2 (x 1)) * F.f 6 (x 0)) := by
      simp only [W, inner_sub_left, real_inner_smul_left, F.inner_sub,
        F.zero 2 0 (by decide), F.zero 2 2 (by decide), F.zero 6 2 (by decide), sub_self, sub_zero]
      ring
    have hsub : x 0 - x 1 = (x 0 - x 2) + (x 2 - x 1) := by abel
    rw [hsub, inner_add_right, hW21, add_zero, h02]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg k2 (F.neg 6 0 (by decide)))
  have hW51 : ⟪W, x 5 - x 1⟫ = 0 := by
    have hsub : x 5 - x 1 = (x 5 - x 2) + (x 2 - x 1) := by abel
    rw [hsub, inner_add_right, hW52, hW21, add_zero]
  have hW5_eq : Yf x 5 0 * ⟪W, x 0 - x 1⟫ + Yf x 5 2 * ⟪W, x 6 - x 1⟫ = 0 := by
    have hE := frameE_det_ne_of_fac F
    have h5 : x 5 - x 1 = emb (frameE x 1 0 2 6) (Yf x 5) := by
      rw [sub_eq_iff_eq_add']; exact frame_eq x 1 0 2 6 hE 5
    have hdot := congrArg (fun v => ⟪W, v⟫) h5
    rw [hW51, emb_frameE_eq, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, hW21, mul_zero, add_zero] at hdot
    linarith
  have hW61 : ⟪W, x 6 - x 1⟫ < 0 := by nlinarith [H.p50, H.p52]
  have hW61_eq : ⟪W, x 6 - x 1⟫ =
      (-F.f 6 (x 1)) * ⟪F.N 2, x 6 - x 1⟫ - (-F.f 2 (x 1)) * ⟪F.N 6, x 6 - x 1⟫ := by
    simp only [W, inner_sub_left, real_inner_smul_left]
  have hN2V : ⟪F.N 2, V126 x⟫ =
      A126 x * (-F.f 2 (x 1)) + B126 x * ⟪F.N 2, x 6 - x 1⟫ := by
    unfold V126; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub, F.zero 2 2 (by decide), zero_sub]
  have hN6V : ⟪F.N 6, V126 x⟫ =
      A126 x * (-F.f 6 (x 1)) + B126 x * ⟪F.N 6, x 6 - x 1⟫ := by
    unfold V126; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub, F.zero 6 2 (by decide), zero_sub]
  nlinarith

private theorem c2_126_contra {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (H : Facts (Yf x) s t) (hA : 0 < A126 x) (hB : 0 < B126 x)
    (hf4 : 0 ≤ ⟪F.N 4, V126 x⟫) (hf8 : ⟪F.N 8, V126 x⟫ ≤ 0) : False := by
  have k4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have k8 : 0 < -F.f 8 (x 1) := neg_pos.mpr (F.neg 8 1 (by decide))
  let W : ℝ³ := (-F.f 8 (x 1)) • F.N 4 - (-F.f 4 (x 1)) • F.N 8
  have hW61 : ⟪W, x 6 - x 1⟫ = 0 := by
    simp only [W, inner_sub_left, real_inner_smul_left, F.inner_sub,
      F.zero 4 6 (by decide), F.zero 8 6 (by decide), zero_sub]; ring
  have hW46 : ⟪W, x 4 - x 6⟫ = 0 := by
    simp only [W, inner_sub_left, real_inner_smul_left, F.inner_sub,
      F.zero 4 4 (by decide), F.zero 4 6 (by decide),
      F.zero 8 4 (by decide), F.zero 8 6 (by decide), sub_self]; ring
  have hW01 : 0 < ⟪W, x 0 - x 1⟫ := by
    have h06 : ⟪W, x 0 - x 6⟫ = -((-F.f 4 (x 1)) * F.f 8 (x 0)) := by
      simp only [W, inner_sub_left, real_inner_smul_left, F.inner_sub,
        F.zero 4 0 (by decide), F.zero 4 6 (by decide), F.zero 8 6 (by decide), sub_self, sub_zero]
      ring
    have hsub : x 0 - x 1 = (x 0 - x 6) + (x 6 - x 1) := by abel
    rw [hsub, inner_add_right, hW61, add_zero, h06]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg k4 (F.neg 8 0 (by decide)))
  have hW41 : ⟪W, x 4 - x 1⟫ = 0 := by
    have hsub : x 4 - x 1 = (x 4 - x 6) + (x 6 - x 1) := by abel
    rw [hsub, inner_add_right, hW46, hW61, add_zero]
  have hW4_eq : Yf x 4 0 * ⟪W, x 0 - x 1⟫ + Yf x 4 1 * ⟪W, x 2 - x 1⟫ = 0 := by
    have hE := frameE_det_ne_of_fac F
    have h4 : x 4 - x 1 = emb (frameE x 1 0 2 6) (Yf x 4) := by
      rw [sub_eq_iff_eq_add']; exact frame_eq x 1 0 2 6 hE 4
    have hdot := congrArg (fun v => ⟪W, v⟫) h4
    rw [hW41, emb_frameE_eq, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, hW61, mul_zero, add_zero] at hdot
    linarith
  have hW21 : ⟪W, x 2 - x 1⟫ < 0 := by nlinarith [H.p40, H.p41]
  have hW21_eq : ⟪W, x 2 - x 1⟫ =
      (-F.f 8 (x 1)) * ⟪F.N 4, x 2 - x 1⟫ - (-F.f 4 (x 1)) * ⟪F.N 8, x 2 - x 1⟫ := by
    simp only [W, inner_sub_left, real_inner_smul_left]
  have hN4V : ⟪F.N 4, V126 x⟫ =
      A126 x * ⟪F.N 4, x 2 - x 1⟫ + B126 x * (-F.f 4 (x 1)) := by
    unfold V126; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 4 6 1, F.zero 4 6 (by decide), zero_sub]
  have hN8V : ⟪F.N 8, V126 x⟫ =
      A126 x * ⟪F.N 8, x 2 - x 1⟫ + B126 x * (-F.f 8 (x 1)) := by
    unfold V126; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 8 6 1, F.zero 8 6 (by decide), zero_sub]
  nlinarith

private theorem c3_126_contra {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hf7 : 0 < ⟪F.N 7, V126 x⟫)
    (hf3 : 0 ≤ ⟪F.N 3, V126 x⟫)
    (hf6 : ⟪F.N 6, V126 x⟫ ≤ 0) (hf8 : ⟪F.N 8, V126 x⟫ ≤ 0) : False := by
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
    have h32nz : ⟪F.N 3, x 2 - x 3⟫ ≠ 0 := by linarith
    dsimp only [α3]; field_simp [h32nz]; ring
  -- Since `⟪W, x 5 - x 3⟫ = 0`, `⟪W, x 4 - x 3⟫ = 0`, `⟪W, x 2 - x 3⟫ = 0` and `det3 ≠ 0`, `W = 0`:
  have hW_zero : W = 0 := by
    have hdet : det3 (x 5 - x 3) (x 4 - x 3) (x 2 - x 3) ≠ 0 := by
      have hid := det3_perp_identity (x 5 - x 3) (F.N 3) (F.N 6) (x 4 - x 3) (x 2 - x 3)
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
    -- Linear system `M *ᵥ W = 0` with `M.det = det3 ≠ 0`:
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![WithLp.ofLp (x 5 - x 3), WithLp.ofLp (x 4 - x 3), WithLp.ofLp (x 2 - x 3)]
    have hMdet : M.det ≠ 0 := by
      rw [show M.det = det3 (x 5 - x 3) (x 4 - x 3) (x 2 - x 3) from by
        simp [M, det3_expand, Matrix.det_fin_three]; ring]
      exact hdet
    have hMW : M *ᵥ (WithLp.ofLp W) = 0 := by
      ext i; fin_cases i
      · simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_three, real_inner_comm] using hW5
      · simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_three, real_inner_comm] using hW4
      · simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_three, real_inner_comm] using hW2
    have hWlp : WithLp.ofLp W = 0 := by
      have hu := isUnit_iff_ne_zero.2 hMdet
      have hinv := congrArg (M⁻¹ *ᵥ ·) hMW
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hinv
    exact congrArg (WithLp.toLp 2) hWlp
  have hWV : ⟪W, V126 x⟫ = 0 := by rw [hW_zero, inner_zero_left]
  simp only [W, inner_sub_left, inner_add_left, real_inner_smul_left] at hWV
  nlinarith

private theorem c4_126_contra {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (H : Facts (Yf x) s t) (hA : 0 < A126 x) (hB : 0 < B126 x)
    (hf2 : 0 < ⟪F.N 2, V126 x⟫) (hf4 : 0 < ⟪F.N 4, V126 x⟫)
    (hf3 : ⟪F.N 3, V126 x⟫ ≤ 0) : False := by
  let a := Yf x 4 0; let b := Yf x 4 1; let c := Yf x 4 2
  let d := Yf x 5 0; let e := Yf x 5 1; let f := Yf x 5 2
  have hec_fb : 0 < e * c - f * b := by
    have ha1 := H.a1
    simp only [H.hY0, H.hY1] at ha1
    rw [show (![0, 0, 0] : Fin 3 → ℝ) - ![1, 0, 0] = ![-1, 0, 0] from by
      ext i; fin_cases i <;> norm_num] at ha1
    dsimp only [a, b, c, d, e, f] at *
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at ha1
    linarith
  have hk2 : 0 < -F.f 2 (x 1) := neg_pos.mpr (F.neg 2 1 (by decide))
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have hk3 : 0 < -F.f 3 (x 1) := neg_pos.mpr (F.neg 3 1 (by decide))
  have hu3 : 0 < -F.f 3 (x 2) := neg_pos.mpr (F.neg 3 2 (by decide))
  have hv3 : 0 < -F.f 3 (x 6) := neg_pos.mpr (F.neg 3 6 (by decide))
  have hev2 : f * ⟪F.N 2, V126 x⟫ = (-F.f 2 (x 1)) * (f * A126 x + (1 - d - e) * B126 x) := by
    have ev25 := fac_eval_Yf F 2 5
    rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev25
    have hf26 : f * ⟪F.N 2, x 6 - x 1⟫ = (1 - d - e) * (-F.f 2 (x 1)) := by
      rw [F.inner_sub]; dsimp only [d, e, f]; linear_combination -ev25
    unfold V126; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub, F.zero 2 2 (by decide), zero_sub]
    linear_combination B126 x * hf26
  have hev4 : b * ⟪F.N 4, V126 x⟫ = (-F.f 4 (x 1)) * ((1 - a - c) * A126 x + b * B126 x) := by
    have ev44 := fac_eval_Yf F 4 4
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev44
    have hf42 : b * ⟪F.N 4, x 2 - x 1⟫ = (1 - a - c) * (-F.f 4 (x 1)) := by
      rw [F.inner_sub]; dsimp only [a, b, c]; linear_combination -ev44
    unfold V126; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 4 6 1, F.zero 4 6 (by decide), zero_sub]
    linear_combination A126 x * hf42
  have hev34 : b * (-F.f 3 (x 2)) + c * (-F.f 3 (x 6)) = (a + b + c - 1) * (-F.f 3 (x 1)) := by
    have ev34 := fac_eval_Yf F 3 4
    rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at ev34
    dsimp only [a, b, c]; linear_combination ev34
  have hev35 : e * (-F.f 3 (x 2)) + f * (-F.f 3 (x 6)) = (d + e + f - 1) * (-F.f 3 (x 1)) := by
    have ev35 := fac_eval_Yf F 3 5
    rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at ev35
    dsimp only [d, e, f]; linear_combination ev35
  have hN3V : ⟪F.N 3, V126 x⟫ =
      A126 x * ((-F.f 3 (x 1)) - (-F.f 3 (x 2))) + B126 x * ((-F.f 3 (x 1)) - (-F.f 3 (x 6))) := by
    unfold V126; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub, F.inner_sub]; ring
  have hf_ineq : 0 < f * A126 x + (1 - d - e) * B126 x := by
    have hmul : 0 < f * ⟪F.N 2, V126 x⟫ := mul_pos H.p52 hf2
    rw [hev2] at hmul
    exact (mul_pos_iff_of_pos_left hk2).mp hmul
  have hb_ineq : 0 < (1 - a - c) * A126 x + b * B126 x := by
    have hmul : 0 < b * ⟪F.N 4, V126 x⟫ := mul_pos H.p41 hf4
    rw [hev4] at hmul
    exact (mul_pos_iff_of_pos_left hk4).mp hmul
  have hf_le : f * (A126 x * (-F.f 3 (x 1)) + B126 x * ((-F.f 3 (x 1)) - (-F.f 3 (x 6)))) ≤
      f * (A126 x * (-F.f 3 (x 2))) := by
    have : f * (A126 x * (-F.f 3 (x 1)) + B126 x * ((-F.f 3 (x 1)) - (-F.f 3 (x 6)))) -
        f * (A126 x * (-F.f 3 (x 2))) = f * ⟪F.N 3, V126 x⟫ := by rw [hN3V]; ring
    nlinarith [mul_nonpos_of_nonneg_of_nonpos H.p52.le hf3]
  have hf_gt : e * (-F.f 3 (x 2)) * B126 x <
      f * (A126 x * (-F.f 3 (x 1)) + B126 x * ((-F.f 3 (x 1)) - (-F.f 3 (x 6)))) := by
    have : f * (A126 x * (-F.f 3 (x 1)) + B126 x * ((-F.f 3 (x 1)) - (-F.f 3 (x 6)))) -
        e * (-F.f 3 (x 2)) * B126 x =
        (-F.f 3 (x 1)) * (f * A126 x + (1 - d - e) * B126 x) := by
      linear_combination -B126 x * hev35
    nlinarith [mul_pos hk3 hf_ineq]
  have hfA_gt : e * B126 x < f * A126 x := by
    have : (-F.f 3 (x 2)) * (e * B126 x) < (-F.f 3 (x 2)) * (f * A126 x) := by linarith
    exact lt_of_mul_lt_mul_left this hu3.le
  have hb_le : b * (A126 x * ((-F.f 3 (x 1)) - (-F.f 3 (x 2))) + B126 x * (-F.f 3 (x 1))) ≤
      b * (B126 x * (-F.f 3 (x 6))) := by
    have : b * (A126 x * ((-F.f 3 (x 1)) - (-F.f 3 (x 2))) + B126 x * (-F.f 3 (x 1))) -
        b * (B126 x * (-F.f 3 (x 6))) = b * ⟪F.N 3, V126 x⟫ := by rw [hN3V]; ring
    nlinarith [mul_nonpos_of_nonneg_of_nonpos H.p41.le hf3]
  have hb_gt : c * (-F.f 3 (x 6)) * A126 x <
      b * (A126 x * ((-F.f 3 (x 1)) - (-F.f 3 (x 2))) + B126 x * (-F.f 3 (x 1))) := by
    have : b * (A126 x * ((-F.f 3 (x 1)) - (-F.f 3 (x 2))) + B126 x * (-F.f 3 (x 1))) -
        c * (-F.f 3 (x 6)) * A126 x =
        (-F.f 3 (x 1)) * ((1 - a - c) * A126 x + b * B126 x) := by
      linear_combination -A126 x * hev34
    nlinarith [mul_pos hk3 hb_ineq]
  have hbB_gt : c * A126 x < b * B126 x := by
    have : (-F.f 3 (x 6)) * (c * A126 x) < (-F.f 3 (x 6)) * (b * B126 x) := by linarith
    exact lt_of_mul_lt_mul_left this hv3.le
  have hprod : (e * B126 x) * (c * A126 x) < (f * A126 x) * (b * B126 x) :=
    mul_lt_mul hfA_gt hbB_gt.le (mul_pos H.p42 hA) (mul_pos H.p52 hA).le
  have : 0 < (e * c - f * b) * (A126 x * B126 x) := mul_pos hec_fb (mul_pos hA hB)
  linarith

/-! ### 4. `LC126Tie`, `LC126Fail`, `lc126_or_fail_core`, and `lc012_or_fail_core` -/

def LC126Tie (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 2, V126 x⟫ = 0 ∨ ⟪F.N 3, V126 x⟫ = 0 ∨ ⟪F.N 4, V126 x⟫ = 0 ∨
  ⟪F.N 6, V126 x⟫ = 0 ∨ ⟪F.N 8, V126 x⟫ = 0 ∨
  ∃ a ∈ ({0, 3, 4, 5, 6} : Finset (Fin 7)),
    ∃ b ∈ ({0, 3, 4, 5, 6} : Finset (Fin 7)), a ≠ b ∧ h126 x a = h126 x b

def LC126Fail (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  let h := h126 x
  let V := V126 x
  -- #7: 2-6-4-3-5 (D,D,D,U,U)
  (⟪F.N 2, V⟫ < 0 ∧ ⟪F.N 3, V⟫ < 0 ∧ ⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ 0 < ⟪F.N 8, V⟫ ∧
    AltQuad126 (h 6) (h 4) (h 3) (h 5)) ∨
  -- #8: 2-6-4-0-5 (D,U,D,U,U)
  (⟪F.N 2, V⟫ < 0 ∧ 0 < ⟪F.N 3, V⟫ ∧ ⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ 0 < ⟪F.N 8, V⟫ ∧
    AltQuad126 (h 6) (h 4) (h 0) (h 5)) ∨
  -- #9: 2-6-0-4-3 (D,D,U,D,U)
  (⟪F.N 2, V⟫ < 0 ∧ ⟪F.N 3, V⟫ < 0 ∧ 0 < ⟪F.N 4, V⟫ ∧ ⟪F.N 6, V⟫ < 0 ∧ 0 < ⟪F.N 8, V⟫ ∧
    AltQuad126 (h 6) (h 0) (h 4) (h 3)) ∨
  -- #10: 2-6-3-5-0 (U,D,D,U,D)
  (0 < ⟪F.N 2, V⟫ ∧ ⟪F.N 3, V⟫ < 0 ∧ ⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ ⟪F.N 8, V⟫ < 0 ∧
    AltQuad126 (h 6) (h 3) (h 5) (h 0)) ∨
  -- #11: 2-6-3-4-0 (U,U,D,U,D)
  (0 < ⟪F.N 2, V⟫ ∧ 0 < ⟪F.N 3, V⟫ ∧ ⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ ⟪F.N 8, V⟫ < 0 ∧
    AltQuad126 (h 6) (h 3) (h 4) (h 0)) ∨
  -- #12: 2-6-0-5-3 (D,U,U,D,U)
  (⟪F.N 2, V⟫ < 0 ∧ 0 < ⟪F.N 3, V⟫ ∧ 0 < ⟪F.N 4, V⟫ ∧ ⟪F.N 6, V⟫ < 0 ∧ 0 < ⟪F.N 8, V⟫ ∧
    AltQuad126 (h 6) (h 0) (h 5) (h 3)) ∨
  -- #13: 2-6-0-4-3-5 (D,D,U,U,U)
  (⟪F.N 2, V⟫ < 0 ∧ ⟪F.N 3, V⟫ < 0 ∧ 0 < ⟪F.N 4, V⟫ ∧ 0 < ⟪F.N 6, V⟫ ∧ 0 < ⟪F.N 8, V⟫ ∧
    (AltQuad126 (h 6) (h 0) (h 4) (h 3) ∨ AltQuad126 (h 6) (h 0) (h 4) (h 5) ∨
     AltQuad126 (h 6) (h 0) (h 3) (h 5) ∨ AltQuad126 (h 6) (h 4) (h 3) (h 5) ∨
     AltQuad126 (h 0) (h 4) (h 3) (h 5))) ∨
  -- #14: 2-6-4-3-5-0 (U,D,D,U,U)
  (0 < ⟪F.N 2, V⟫ ∧ ⟪F.N 3, V⟫ < 0 ∧ ⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ 0 < ⟪F.N 8, V⟫ ∧
    (AltQuad126 (h 6) (h 4) (h 3) (h 5) ∨ AltQuad126 (h 6) (h 4) (h 3) (h 0) ∨
     AltQuad126 (h 6) (h 4) (h 5) (h 0) ∨ AltQuad126 (h 6) (h 3) (h 5) (h 0) ∨
     AltQuad126 (h 4) (h 3) (h 5) (h 0))) ∨
  -- #15: 2-6-4-0-5-3 (D,U,D,D,U)
  (⟪F.N 2, V⟫ < 0 ∧ 0 < ⟪F.N 3, V⟫ ∧ ⟪F.N 4, V⟫ < 0 ∧ ⟪F.N 6, V⟫ < 0 ∧ 0 < ⟪F.N 8, V⟫ ∧
    (AltQuad126 (h 6) (h 4) (h 0) (h 5) ∨ AltQuad126 (h 6) (h 4) (h 0) (h 3) ∨
     AltQuad126 (h 6) (h 4) (h 5) (h 3) ∨ AltQuad126 (h 6) (h 0) (h 5) (h 3) ∨
     AltQuad126 (h 4) (h 0) (h 5) (h 3))) ∨
  -- #16: 2-6-3-4-0-5 (D,U,D,U,D)
  (⟪F.N 2, V⟫ < 0 ∧ 0 < ⟪F.N 3, V⟫ ∧ ⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ ⟪F.N 8, V⟫ < 0 ∧
    (AltQuad126 (h 6) (h 3) (h 4) (h 0) ∨ AltQuad126 (h 6) (h 3) (h 4) (h 5) ∨
     AltQuad126 (h 6) (h 3) (h 0) (h 5) ∨ AltQuad126 (h 6) (h 4) (h 0) (h 5) ∨
     AltQuad126 (h 3) (h 4) (h 0) (h 5)))

private theorem run3_126 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hMpos : 0 < M00_126 x) (hLT : ¬ LCTriAny F) (h5V : ⟪F.N 5, V126 x⟫ = 0)
    (hne : ∀ a ∈ ({0, 3, 4, 5, 6} : Finset (Fin 7)),
      ∀ b ∈ ({0, 3, 4, 5, 6} : Finset (Fin 7)), a ≠ b → h126 x a ≠ h126 x b)
    {c : ZMod 3 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 2) (hc1 : c 1 = 6) (hno1 : ∀ i, c i ≠ 1)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V126 x⟫)
    (hD : ∀ t ∈ Dn, t ≠ 5 → ⟪F.N t, V126 x⟫ < 0)
    (hmem : ∀ i : ZMod 3, i ≠ 0 → c i ∈ ({0, 3, 4, 5, 6} : Finset (Fin 7))) : False := by
  apply hLT
  refine lcTriAny_of_v126_cyc (N := 2) (by norm_num) F hMpos hc hcyc hc0 hc1 hno1 hU hD h5V ?_
  refine isCyclicUnimodal_two (fun i j hij => by
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso
      simp only [skipAt, Fin.succAbove, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at hij
      rw [inner_m126_eq_iff F hMpos] at hij
      exact hne _ (hmem _ (by decide)) _ (hmem _ (by decide)) (fun h => absurd (hc h) (by decide)) hij)

private theorem run4_126 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hMpos : 0 < M00_126 x) (hLT : ¬ LCTriAny F) (h5V : ⟪F.N 5, V126 x⟫ = 0)
    (hne : ∀ a ∈ ({0, 3, 4, 5, 6} : Finset (Fin 7)),
      ∀ b ∈ ({0, 3, 4, 5, 6} : Finset (Fin 7)), a ≠ b → h126 x a ≠ h126 x b)
    {c : ZMod 4 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 2) (hc1 : c 1 = 6) (hno1 : ∀ i, c i ≠ 1)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V126 x⟫)
    (hD : ∀ t ∈ Dn, t ≠ 5 → ⟪F.N t, V126 x⟫ < 0)
    (hmem : ∀ i : ZMod 4, i ≠ 0 → c i ∈ ({0, 3, 4, 5, 6} : Finset (Fin 7))) : False := by
  apply hLT
  refine lcTriAny_of_v126_cyc (N := 3) (by norm_num) F hMpos hc hcyc hc0 hc1 hno1 hU hD h5V ?_
  refine isCyclicUnimodal_three _ (skipAt3_inj_126 F hMpos
    (hne _ (hmem 1 (by decide)) _ (hmem 2 (by decide)) (fun h => absurd (hc h) (by decide)))
    (hne _ (hmem 1 (by decide)) _ (hmem 3 (by decide)) (fun h => absurd (hc h) (by decide)))
    (hne _ (hmem 2 (by decide)) _ (hmem 3 (by decide)) (fun h => absurd (hc h) (by decide))))

private theorem run5_126 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hMpos : 0 < M00_126 x) (hLT : ¬ LCTriAny F) (h5V : ⟪F.N 5, V126 x⟫ = 0)
    (hne : ∀ a ∈ ({0, 3, 4, 5, 6} : Finset (Fin 7)),
      ∀ b ∈ ({0, 3, 4, 5, 6} : Finset (Fin 7)), a ≠ b → h126 x a ≠ h126 x b)
    {c : ZMod 5 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 2) (hc1 : c 1 = 6) (hno1 : ∀ i, c i ≠ 1)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V126 x⟫)
    (hD : ∀ t ∈ Dn, t ≠ 5 → ⟪F.N t, V126 x⟫ < 0)
    (hmem : ∀ i : ZMod 5, i ≠ 0 → c i ∈ ({0, 3, 4, 5, 6} : Finset (Fin 7)))
    (hno : ¬ AltQuad126 (h126 x (c 1)) (h126 x (c 2)) (h126 x (c 3)) (h126 x (c 4))) : False := by
  apply hLT
  refine lcTriAny_of_v126_cyc (N := 4) (by norm_num) F hMpos hc hcyc hc0 hc1 hno1 hU hD h5V ?_
  refine isCyclicUnimodal_four_of_no_alt
    (skipAt4_inj_126 F hMpos fun i j hi hj hij =>
      hne _ (hmem i (by fin_cases i <;> first | exact absurd rfl hi | (intro h'; exact absurd (congrArg (ZMod.val : ZMod 5 → ℕ) h') (by decide))))
          _ (hmem j (by fin_cases j <;> first | exact absurd rfl hj | (intro h'; exact absurd (congrArg (ZMod.val : ZMod 5 → ℕ) h') (by decide))))
        (fun h => absurd (hc h) (by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (intro h'; exact absurd (congrArg (ZMod.val : ZMod 5 → ℕ) h') (by decide))))) ?_
  change ¬ AltQuad126 ⟪x (c 1), footVec (x 2) (x 6) (x 1)⟫ ⟪x (c 2), footVec (x 2) (x 6) (x 1)⟫
    ⟪x (c 3), footVec (x 2) (x 6) (x 1)⟫ ⟪x (c 4), footVec (x 2) (x 6) (x 1)⟫
  exact not_altQuad_m126 F hMpos hno

private theorem run6_126 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hMpos : 0 < M00_126 x) (hLT : ¬ LCTriAny F) (h5V : ⟪F.N 5, V126 x⟫ = 0)
    (hne : ∀ a ∈ ({0, 3, 4, 5, 6} : Finset (Fin 7)),
      ∀ b ∈ ({0, 3, 4, 5, 6} : Finset (Fin 7)), a ≠ b → h126 x a ≠ h126 x b)
    {c : ZMod 6 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 2) (hc1 : c 1 = 6) (hno1 : ∀ i, c i ≠ 1)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V126 x⟫)
    (hD : ∀ t ∈ Dn, t ≠ 5 → ⟪F.N t, V126 x⟫ < 0)
    (hmem : ∀ i : ZMod 6, i ≠ 0 → c i ∈ ({0, 3, 4, 5, 6} : Finset (Fin 7)))
    (h1234 : ¬ AltQuad126 (h126 x (c 1)) (h126 x (c 2)) (h126 x (c 3)) (h126 x (c 4)))
    (h1235 : ¬ AltQuad126 (h126 x (c 1)) (h126 x (c 2)) (h126 x (c 3)) (h126 x (c 5)))
    (h1245 : ¬ AltQuad126 (h126 x (c 1)) (h126 x (c 2)) (h126 x (c 4)) (h126 x (c 5)))
    (h1345 : ¬ AltQuad126 (h126 x (c 1)) (h126 x (c 3)) (h126 x (c 4)) (h126 x (c 5)))
    (h2345 : ¬ AltQuad126 (h126 x (c 2)) (h126 x (c 3)) (h126 x (c 4)) (h126 x (c 5))) : False := by
  apply hLT
  refine lcTriAny_of_v126_cyc (N := 5) (by norm_num) F hMpos hc hcyc hc0 hc1 hno1 hU hD h5V ?_
  refine isCyclicUnimodal_five_of_no_alt
    (skipAt5_inj_126 F hMpos fun i j hi hj hij =>
      hne _ (hmem i (by fin_cases i <;> first | exact absurd rfl hi | (intro h'; exact absurd (congrArg (ZMod.val : ZMod 6 → ℕ) h') (by decide))))
          _ (hmem j (by fin_cases j <;> first | exact absurd rfl hj | (intro h'; exact absurd (congrArg (ZMod.val : ZMod 6 → ℕ) h') (by decide))))
        (fun h => absurd (hc h) (by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (intro h'; exact absurd (congrArg (ZMod.val : ZMod 6 → ℕ) h') (by decide)))))
    (by change ¬ AltQuad126 ⟪x (c 1), footVec (x 2) (x 6) (x 1)⟫ ⟪x (c 2), footVec (x 2) (x 6) (x 1)⟫ ⟪x (c 3), footVec (x 2) (x 6) (x 1)⟫ ⟪x (c 4), footVec (x 2) (x 6) (x 1)⟫; exact not_altQuad_m126 F hMpos h1234)
    (by change ¬ AltQuad126 ⟪x (c 1), footVec (x 2) (x 6) (x 1)⟫ ⟪x (c 2), footVec (x 2) (x 6) (x 1)⟫ ⟪x (c 3), footVec (x 2) (x 6) (x 1)⟫ ⟪x (c 5), footVec (x 2) (x 6) (x 1)⟫; exact not_altQuad_m126 F hMpos h1235)
    (by change ¬ AltQuad126 ⟪x (c 1), footVec (x 2) (x 6) (x 1)⟫ ⟪x (c 2), footVec (x 2) (x 6) (x 1)⟫ ⟪x (c 4), footVec (x 2) (x 6) (x 1)⟫ ⟪x (c 5), footVec (x 2) (x 6) (x 1)⟫; exact not_altQuad_m126 F hMpos h1245)
    (by change ¬ AltQuad126 ⟪x (c 1), footVec (x 2) (x 6) (x 1)⟫ ⟪x (c 3), footVec (x 2) (x 6) (x 1)⟫ ⟪x (c 4), footVec (x 2) (x 6) (x 1)⟫ ⟪x (c 5), footVec (x 2) (x 6) (x 1)⟫; exact not_altQuad_m126 F hMpos h1345)
    (by change ¬ AltQuad126 ⟪x (c 2), footVec (x 2) (x 6) (x 1)⟫ ⟪x (c 3), footVec (x 2) (x 6) (x 1)⟫ ⟪x (c 4), footVec (x 2) (x 6) (x 1)⟫ ⟪x (c 5), footVec (x 2) (x 6) (x 1)⟫; exact not_altQuad_m126 F hMpos h2345)

/-- **HT228 (`LC126_26` core bridge):**
Every `[OB1]` + `[ChamR]` (`s, t > 0`) point either closes by `LC126_26` (`LCTriAny F`),
hits `LC126Fail x F` (explicit 10 failing rims `#7`–`#16`), or hits `LC126Tie x F`.
(Zero `FacetCellF` or `Gen.LexAny` needed.) -/
theorem lc126_or_fail_core
    {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hO : OB1 x) (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    LCTriAny F ∨ LC126Fail x F ∨ LC126Tie x F := by
  by_cases hLT : LCTriAny F
  · exact Or.inl hLT
  · by_cases hT : LC126Tie x F
    · exact Or.inr (Or.inr hT)
    · right; left
      have H : Facts (Yf x) s t := facts_of_fac F hs ht hx3
      obtain ⟨hA, hB, hMpos, _hmu⟩ := v126_pos_of_ob1 F hO
      have h5V : ⟪F.N 5, V126 x⟫ = 0 := by
        unfold V126; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          F.inner_sub, F.zero 5 2 (by decide), F.zero 5 1 (by decide),
          F.inner_sub, F.zero 5 6 (by decide), F.zero 5 1 (by decide)]
        ring
      have h0V : ⟪F.N 0, V126 x⟫ < 0 := by
        unfold V126; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          F.inner_sub, F.zero 0 2 (by decide), F.zero 0 1 (by decide), sub_self, mul_zero, zero_add,
          F.inner_sub, F.zero 0 1 (by decide), sub_zero]
        exact mul_neg_of_pos_of_neg hB (F.neg 0 6 (by decide))
      have h1V : ⟪F.N 1, V126 x⟫ < 0 := by
        unfold V126; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          F.inner_sub, F.zero 1 1 (by decide), sub_zero,
          F.inner_sub, F.zero 1 6 (by decide), F.zero 1 1 (by decide), sub_self, mul_zero, add_zero]
        exact mul_neg_of_pos_of_neg hA (F.neg 1 2 (by decide))
      have h7V : 0 < ⟪F.N 7, V126 x⟫ := by
        unfold V126; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          F.inner_sub, F.zero 7 2 (by decide), zero_sub,
          F.inner_sub, F.zero 7 6 (by decide), zero_sub]
        have hneg := F.neg 7 1 (by decide)
        linarith [mul_neg_of_pos_of_neg hA hneg, mul_neg_of_pos_of_neg hB hneg]
      have hT' := hT
      unfold LC126Tie at hT'; push Not at hT'
      obtain ⟨hf2ne, hf3ne, hf4ne, hf6ne, hf8ne, hne⟩ := hT'
      -- 32-case split on `(f2, f3, f4, f6, f8)`
      rcases lt_or_gt_of_ne hf2ne with hf2 | hf2 <;>
      rcases lt_or_gt_of_ne hf3ne with hf3 | hf3 <;>
      rcases lt_or_gt_of_ne hf4ne with hf4 | hf4 <;>
      rcases lt_or_gt_of_ne hf6ne with hf6 | hf6 <;>
      rcases lt_or_gt_of_ne hf8ne with hf8 | hf8
      · exfalso; exact run3_126 F hMpos hLT h5V hne inj_r263 cyc_r2 rfl rfl (by intro i; fin_cases i <;> decide)
          (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h7V)
          (fun q hq hq5 => by fin_cases q <;> dsimp only at hq hq5 <;> first | exact absurd rfl hq5 | exact absurd hq (by decide) | exact h0V | exact h1V | exact hf2 | exact hf3 | exact hf4 | exact hf6 | exact hf8)
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) -- #2 (D,D,D,D,D)
      · exfalso; exact run4_126 F hMpos hLT h5V hne inj_r2643 cyc_r3 rfl rfl (by intro i; fin_cases i <;> decide)
          (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h7V | exact hf8)
          (fun q hq hq5 => by fin_cases q <;> dsimp only at hq hq5 <;> first | exact absurd rfl hq5 | exact absurd hq (by decide) | exact h0V | exact h1V | exact hf2 | exact hf3 | exact hf4 | exact hf6)
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) -- #3 (D,D,D,D,U)
      · exfalso; exact run4_126 F hMpos hLT h5V hne inj_r2635 cyc_r4 rfl rfl (by intro i; fin_cases i <;> decide)
          (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h7V | exact hf6)
          (fun q hq hq5 => by fin_cases q <;> dsimp only at hq hq5 <;> first | exact absurd rfl hq5 | exact absurd hq (by decide) | exact h0V | exact h1V | exact hf2 | exact hf3 | exact hf4 | exact hf8)
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) -- #4 (D,D,D,U,D)
      · by_cases hA1 : AltQuad126 (h126 x 6) (h126 x 4) (h126 x 3) (h126 x 5)
        · exact Or.inl ⟨hf2, hf3, hf4, hf6, hf8, hA1⟩
        · exfalso; exact run5_126 F hMpos hLT h5V hne inj_r26435 cyc_r7 rfl rfl (by intro i; fin_cases i <;> decide)
            (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h7V | exact hf6 | exact hf8)
            (fun q hq hq5 => by fin_cases q <;> dsimp only at hq hq5 <;> first | exact absurd rfl hq5 | exact absurd hq (by decide) | exact h0V | exact h1V | exact hf2 | exact hf3 | exact hf4)
            (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) hA1 -- #7 (D,D,D,U,U)
      · exfalso; exact c2_126_contra F H hA hB hf4.le hf8.le -- (D,D,U,D,D)
      · by_cases hA1 : AltQuad126 (h126 x 6) (h126 x 0) (h126 x 4) (h126 x 3)
        · exact Or.inr (Or.inr (Or.inl ⟨hf2, hf3, hf4, hf6, hf8, hA1⟩))
        · exfalso; exact run5_126 F hMpos hLT h5V hne inj_r26043 cyc_r9 rfl rfl (by intro i; fin_cases i <;> decide)
            (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h7V | exact hf4 | exact hf8)
            (fun q hq hq5 => by fin_cases q <;> dsimp only at hq hq5 <;> first | exact absurd rfl hq5 | exact absurd hq (by decide) | exact h0V | exact h1V | exact hf2 | exact hf3 | exact hf6)
            (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) hA1 -- #9 (D,D,U,D,U)
      · exfalso; exact c2_126_contra F H hA hB hf4.le hf8.le -- (D,D,U,U,D)
      · by_cases h1 : AltQuad126 (h126 x 6) (h126 x 0) (h126 x 4) (h126 x 3)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf2, hf3, hf4, hf6, hf8, Or.inl h1⟩))))))
        · by_cases h2 : AltQuad126 (h126 x 6) (h126 x 0) (h126 x 4) (h126 x 5)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf2, hf3, hf4, hf6, hf8, Or.inr (Or.inl h2)⟩))))))
          · by_cases h3 : AltQuad126 (h126 x 6) (h126 x 0) (h126 x 3) (h126 x 5)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf2, hf3, hf4, hf6, hf8, Or.inr (Or.inr (Or.inl h3))⟩))))))
            · by_cases h4 : AltQuad126 (h126 x 6) (h126 x 4) (h126 x 3) (h126 x 5)
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf2, hf3, hf4, hf6, hf8, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩))))))
              · by_cases h5 : AltQuad126 (h126 x 0) (h126 x 4) (h126 x 3) (h126 x 5)
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf2, hf3, hf4, hf6, hf8, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩))))))
                · exfalso; exact run6_126 F hMpos hLT h5V hne inj_r260435 cyc_r13 rfl rfl (by intro i; fin_cases i <;> decide)
                    (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h7V | exact hf4 | exact hf6 | exact hf8)
                    (fun q hq hq5 => by fin_cases q <;> dsimp only at hq hq5 <;> first | exact absurd rfl hq5 | exact absurd hq (by decide) | exact h0V | exact h1V | exact hf2 | exact hf3)
                    (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide)
                    (by simpa [r260435] using h1) (by simpa [r260435] using h2) (by simpa [r260435] using h3)
                    (by simpa [r260435] using h4) (by simpa [r260435] using h5) -- #13 (D,D,U,U,U)
      · exfalso; exact c3_126_contra F h7V hf3.le hf6.le hf8.le -- (D,U,D,D,D)
      · by_cases h1 : AltQuad126 (h126 x 6) (h126 x 4) (h126 x 0) (h126 x 5)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf2, hf3, hf4, hf6, hf8, Or.inl h1⟩))))))))
        · by_cases h2 : AltQuad126 (h126 x 6) (h126 x 4) (h126 x 0) (h126 x 3)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf2, hf3, hf4, hf6, hf8, Or.inr (Or.inl h2)⟩))))))))
          · by_cases h3 : AltQuad126 (h126 x 6) (h126 x 4) (h126 x 5) (h126 x 3)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf2, hf3, hf4, hf6, hf8, Or.inr (Or.inr (Or.inl h3))⟩))))))))
            · by_cases h4 : AltQuad126 (h126 x 6) (h126 x 0) (h126 x 5) (h126 x 3)
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf2, hf3, hf4, hf6, hf8, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩))))))))
              · by_cases h5 : AltQuad126 (h126 x 4) (h126 x 0) (h126 x 5) (h126 x 3)
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf2, hf3, hf4, hf6, hf8, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩))))))))
                · exfalso; exact run6_126 F hMpos hLT h5V hne inj_r264053 cyc_r15 rfl rfl (by intro i; fin_cases i <;> decide)
                    (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h7V | exact hf3 | exact hf8)
                    (fun q hq hq5 => by fin_cases q <;> dsimp only at hq hq5 <;> first | exact absurd rfl hq5 | exact absurd hq (by decide) | exact h0V | exact h1V | exact hf2 | exact hf4 | exact hf6)
                    (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide)
                    (by simpa [r264053] using h1) (by simpa [r264053] using h2) (by simpa [r264053] using h3)
                    (by simpa [r264053] using h4) (by simpa [r264053] using h5) -- #15 (D,U,D,D,U)
      · by_cases h1 : AltQuad126 (h126 x 6) (h126 x 3) (h126 x 4) (h126 x 0)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf2, hf3, hf4, hf6, hf8, Or.inl h1⟩))))))))
        · by_cases h2 : AltQuad126 (h126 x 6) (h126 x 3) (h126 x 4) (h126 x 5)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf2, hf3, hf4, hf6, hf8, Or.inr (Or.inl h2)⟩))))))))
          · by_cases h3 : AltQuad126 (h126 x 6) (h126 x 3) (h126 x 0) (h126 x 5)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf2, hf3, hf4, hf6, hf8, Or.inr (Or.inr (Or.inl h3))⟩))))))))
            · by_cases h4 : AltQuad126 (h126 x 6) (h126 x 4) (h126 x 0) (h126 x 5)
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf2, hf3, hf4, hf6, hf8, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩))))))))
              · by_cases h5 : AltQuad126 (h126 x 3) (h126 x 4) (h126 x 0) (h126 x 5)
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf2, hf3, hf4, hf6, hf8, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩))))))))
                · exfalso; exact run6_126 F hMpos hLT h5V hne inj_r263405 cyc_r16 rfl rfl (by intro i; fin_cases i <;> decide)
                    (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h7V | exact hf3 | exact hf6)
                    (fun q hq hq5 => by fin_cases q <;> dsimp only at hq hq5 <;> first | exact absurd rfl hq5 | exact absurd hq (by decide) | exact h0V | exact h1V | exact hf2 | exact hf4 | exact hf8)
                    (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide)
                    (by simpa [r263405] using h1) (by simpa [r263405] using h2) (by simpa [r263405] using h3)
                    (by simpa [r263405] using h4) (by simpa [r263405] using h5) -- #16 (D,U,D,U,D)
      · by_cases hA1 : AltQuad126 (h126 x 6) (h126 x 4) (h126 x 0) (h126 x 5)
        · exact Or.inr (Or.inl ⟨hf2, hf3, hf4, hf6, hf8, hA1⟩)
        · exfalso; exact run5_126 F hMpos hLT h5V hne inj_r26405 cyc_r8 rfl rfl (by intro i; fin_cases i <;> decide)
            (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h7V | exact hf3 | exact hf6 | exact hf8)
            (fun q hq hq5 => by fin_cases q <;> dsimp only at hq hq5 <;> first | exact absurd rfl hq5 | exact absurd hq (by decide) | exact h0V | exact h1V | exact hf2 | exact hf4)
            (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) hA1 -- #8 (D,U,D,U,U)
      · exfalso; exact c2_126_contra F H hA hB hf4.le hf8.le -- (D,U,U,D,D)
      · by_cases hA1 : AltQuad126 (h126 x 6) (h126 x 0) (h126 x 5) (h126 x 3)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf2, hf3, hf4, hf6, hf8, hA1⟩)))))
        · exfalso; exact run5_126 F hMpos hLT h5V hne inj_r26053 cyc_r12 rfl rfl (by intro i; fin_cases i <;> decide)
            (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h7V | exact hf3 | exact hf4 | exact hf8)
            (fun q hq hq5 => by fin_cases q <;> dsimp only at hq hq5 <;> first | exact absurd rfl hq5 | exact absurd hq (by decide) | exact h0V | exact h1V | exact hf2 | exact hf6)
            (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) hA1 -- #12 (D,U,U,D,U)
      · exfalso; exact c2_126_contra F H hA hB hf4.le hf8.le -- (D,U,U,U,D)
      · exfalso; exact run4_126 F hMpos hLT h5V hne inj_r2605 cyc_r6 rfl rfl (by intro i; fin_cases i <;> decide)
          (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h7V | exact hf3 | exact hf4 | exact hf6 | exact hf8)
          (fun q hq hq5 => by fin_cases q <;> dsimp only at hq hq5 <;> first | exact absurd rfl hq5 | exact absurd hq (by decide) | exact h0V | exact h1V | exact hf2)
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) -- #6 (D,U,U,U,U)
      · exfalso; exact c1_126_contra F H hA hB hf2.le hf6.le -- (U,D,D,D,D)
      · exfalso; exact c1_126_contra F H hA hB hf2.le hf6.le -- (U,D,D,D,U)
      · by_cases hA1 : AltQuad126 (h126 x 6) (h126 x 3) (h126 x 5) (h126 x 0)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hf2, hf3, hf4, hf6, hf8, hA1⟩)))
        · exfalso; exact run5_126 F hMpos hLT h5V hne inj_r26350 cyc_r10 rfl rfl (by intro i; fin_cases i <;> decide)
            (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h7V | exact hf2 | exact hf6)
            (fun q hq hq5 => by fin_cases q <;> dsimp only at hq hq5 <;> first | exact absurd rfl hq5 | exact absurd hq (by decide) | exact h0V | exact h1V | exact hf3 | exact hf4 | exact hf8)
            (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) hA1 -- #10 (U,D,D,U,D)
      · by_cases h1 : AltQuad126 (h126 x 6) (h126 x 4) (h126 x 3) (h126 x 5)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf2, hf3, hf4, hf6, hf8, Or.inl h1⟩)))))))
        · by_cases h2 : AltQuad126 (h126 x 6) (h126 x 4) (h126 x 3) (h126 x 0)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf2, hf3, hf4, hf6, hf8, Or.inr (Or.inl h2)⟩)))))))
          · by_cases h3 : AltQuad126 (h126 x 6) (h126 x 4) (h126 x 5) (h126 x 0)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf2, hf3, hf4, hf6, hf8, Or.inr (Or.inr (Or.inl h3))⟩)))))))
            · by_cases h4 : AltQuad126 (h126 x 6) (h126 x 3) (h126 x 5) (h126 x 0)
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf2, hf3, hf4, hf6, hf8, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩)))))))
              · by_cases h5 : AltQuad126 (h126 x 4) (h126 x 3) (h126 x 5) (h126 x 0)
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf2, hf3, hf4, hf6, hf8, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩)))))))
                · exfalso; exact run6_126 F hMpos hLT h5V hne inj_r264350 cyc_r14 rfl rfl (by intro i; fin_cases i <;> decide)
                    (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h7V | exact hf2 | exact hf6 | exact hf8)
                    (fun q hq hq5 => by fin_cases q <;> dsimp only at hq hq5 <;> first | exact absurd rfl hq5 | exact absurd hq (by decide) | exact h0V | exact h1V | exact hf3 | exact hf4)
                    (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide)
                    (by simpa [r264350] using h1) (by simpa [r264350] using h2) (by simpa [r264350] using h3)
                    (by simpa [r264350] using h4) (by simpa [r264350] using h5) -- #14 (U,D,D,U,U)
      · exfalso; exact c1_126_contra F H hA hB hf2.le hf6.le -- (U,D,U,D,D)
      · exfalso; exact c1_126_contra F H hA hB hf2.le hf6.le -- (U,D,U,D,U)
      · exfalso; exact c2_126_contra F H hA hB hf4.le hf8.le -- (U,D,U,U,D)
      · exfalso; exact c4_126_contra F H hA hB hf2 hf4 hf3.le -- (U,D,U,U,U)
      · exfalso; exact c1_126_contra F H hA hB hf2.le hf6.le -- (U,U,D,D,D)
      · exfalso; exact c1_126_contra F H hA hB hf2.le hf6.le -- (U,U,D,D,U)
      · by_cases hA1 : AltQuad126 (h126 x 6) (h126 x 3) (h126 x 4) (h126 x 0)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf2, hf3, hf4, hf6, hf8, hA1⟩))))
        · exfalso; exact run5_126 F hMpos hLT h5V hne inj_r26340 cyc_r11 rfl rfl (by intro i; fin_cases i <;> decide)
            (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h7V | exact hf2 | exact hf3 | exact hf6)
            (fun q hq hq5 => by fin_cases q <;> dsimp only at hq hq5 <;> first | exact absurd rfl hq5 | exact absurd hq (by decide) | exact h0V | exact h1V | exact hf4 | exact hf8)
            (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) hA1 -- #11 (U,U,D,U,D)
      · exfalso; exact run4_126 F hMpos hLT h5V hne inj_r2640 cyc_r5 rfl rfl (by intro i; fin_cases i <;> decide)
          (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h7V | exact hf2 | exact hf3 | exact hf6 | exact hf8)
          (fun q hq hq5 => by fin_cases q <;> dsimp only at hq hq5 <;> first | exact absurd rfl hq5 | exact absurd hq (by decide) | exact h0V | exact h1V | exact hf4)
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) -- #5 (U,U,D,U,U)
      · exfalso; exact c1_126_contra F H hA hB hf2.le hf6.le -- (U,U,U,D,D)
      · exfalso; exact c1_126_contra F H hA hB hf2.le hf6.le -- (U,U,U,D,U)
      · exfalso; exact c2_126_contra F H hA hB hf4.le hf8.le -- (U,U,U,U,D)
      · exfalso; exact run3_126 F hMpos hLT h5V hne inj_r260 cyc_r1 rfl rfl (by intro i; fin_cases i <;> decide)
          (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h7V | exact hf2 | exact hf3 | exact hf4 | exact hf6 | exact hf8)
          (fun q hq hq5 => by fin_cases q <;> dsimp only at hq hq5 <;> first | exact absurd rfl hq5 | exact absurd hq (by decide) | exact h0V | exact h1V)
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) -- #1 (U,U,U,U,U)

/-- **HT228 part (c) (`LC012_02` on all of `CoreRestDomain`):**
Every `[OB1]`, `[ChamR]` (`s, t > 0`), `¬ FacetCellF F` point satisfies
`LCTriAny F ∨ Gen.LexAny F ∨ LC012Fail x F ∨ LC012Tie x F`. -/
theorem lc012_or_fail_core
    {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hO : OB1 x) (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hFC : ¬ FacetCellF F) :
    LCTriAny F ∨ Gen.LexAny F ∨ LC012Fail x F ∨ LC012Tie x F := by
  by_cases hLT : LCTriAny F
  · exact Or.inl hLT
  · by_cases hL : Gen.LexAny F
    · exact Or.inr (Or.inl hL)
    · by_cases hT : LC012Tie x F
      · exact Or.inr (Or.inr (Or.inr hT))
      · exact Or.inr (Or.inr (Or.inl (v012PatternBridgeCore' hO hs ht hx3 hLT hL hFC hT)))

end Minimality.FootView126
