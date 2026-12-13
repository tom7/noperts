module

public import Minimality.FootView012f

/-!
# FootView025: `LC025_02` (`LCRows F 2 0 2 5`) — A317 Section 1 & A318 `[G0c]`

Proves:
1. `V025`, `Den025`, `h025` (`h025 5 = 0`, `h025 0 = h025 2 = 1`, `h025_L5 : h025 3 - 1 = s * (h025 4 - 1) - t`),
   and `v025_fixed_02` (`0 < ⟪F.N 0, V025 x⟫`, `⟪F.N 2, V025 x⟫ = 0`, `0 < Den025 x`).
2. `lcTriAny_of_v025_cyc`: generic `LCRows F 2 0 2 5` (`LCTriAny F`) closer from any
   `S0xCycUD` rim (`k ≥ 3`) with `c 0 = 0`, `c 1 = 2`, `∀ i, c i ≠ 5`, and
   `IsCyclicUnimodal (skipAt ... 0)`.
3. All 15 realizable rims of `LC025_02` (`r025`..`r025364`) and A317's certificates
   (`C4`, `V5_2`, `I3`, `I4`, `¬ FacetCellF`) killing all 17/17 unrealizable masks.
4. `G0c_lc025_or_fail`: `OB1 x → 0 < s → 0 < t → hx3 → ¬ FacetCellF F → 0 < ⟪F.N 1, V025 x⟫ → 0 < ⟪F.N 5, V025 x⟫ → LCTriAny F ∨ LC025Fail x F ∨ LC025Tie x F`.
-/

@[expose] public section

namespace Minimality.FootView025

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT
open Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Sym Minimality.T24.Z0
open Minimality.T24.TailCerts Minimality.T24.ResidueRows Minimality.Frame Minimality.RimCell
open Minimality.TailK2Close Minimality.TailR0Cells Minimality.FootView012
open Minimality.CoverOB1 Minimality.FootView012b Minimality.FootView012f

/-! ### 1. `V025`, `Den025`, `h025`, and `L5` -/

noncomputable def A025 (x : Fin 7 → ℝ³) : ℝ := Gm x 1 1 - Gm x 0 1
noncomputable def B025 (x : Fin 7 → ℝ³) : ℝ := Gm x 0 0 - Gm x 0 1
noncomputable def o5_of (x : Fin 7 → ℝ³) : ℝ := (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2
noncomputable def delta012 (x : Fin 7 → ℝ³) : ℝ := (-Gm x 0 2) - (-Gm x 1 2)

noncomputable def V025 (x : Fin 7 → ℝ³) : ℝ³ :=
  emb (frameE x 1 0 2 6)
    ![-(Yf x 5 2 * (A025 x * o5_of x + delta012 x)),
      -(Yf x 5 2 * (B025 x * o5_of x - delta012 x)),
      -(Yf x 5 2 * (A025 x + B025 x))]

noncomputable def Den025 (x : Fin 7 → ℝ³) : ℝ := ⟪x 0 - x 5, V025 x⟫

noncomputable def h025 (x : Fin 7 → ℝ³) (i : Fin 7) : ℝ :=
  ⟪x i - x 5, V025 x⟫ / Den025 x

private theorem v025_perp_20 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪x 2 - x 0, V025 x⟫ = 0 := by
  have _hE := frameE_det_ne_of_fac F
  have h20 : x 2 - x 0 = emb (frameE x 1 0 2 6) ![-1, 1, 0] := by
    have h2 : x 2 - x 1 = emb (frameE x 1 0 2 6) ![0, 1, 0] := by
      rw [emb_frameE_eq]; simp
    have h0 : x 0 - x 1 = emb (frameE x 1 0 2 6) ![1, 0, 0] := by
      rw [emb_frameE_eq]; simp
    rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) from by abel, h2, h0, emb_frameE_eq, emb_frameE_eq,
      emb_frameE_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_smul, one_smul,
      zero_smul, add_zero, zero_add]
    abel
  have hG : (frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6 = Gm x := by
    ext a b; simp [Gm, frameGram, Matrix.mul_apply, Fin.sum_univ_three, frameE, PiLp.inner_apply]; ring
  rw [h20, V025, inner_emb, hG]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hs01 : Gm x 1 0 = Gm x 0 1 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 1) 0).symm
  have hs02 : Gm x 2 0 = Gm x 0 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 0).symm
  have hs12 : Gm x 2 1 = Gm x 1 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
  rw [hs01, hs02, hs12]
  unfold A025 B025 delta012
  ring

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

private theorem v025_footVec_smul {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hN0 : 0 < ⟪F.N 0, V025 x⟫) (hN2 : ⟪F.N 2, V025 x⟫ = 0) :
    ∃ κ : ℝ, 0 < κ ∧ footVec (x 0) (x 2) (x 5) = κ • V025 x := by
  have h20 : ⟪x 2 - x 0, V025 x⟫ = 0 := v025_perp_20 F
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h02ne_pt : x 0 ≠ x 2 := fun h => absurd (hx h) (by decide)
  have h20ne : x 2 - x 0 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have hli : ¬ ∃ c : ℝ, x 0 - x 5 = c • (x 0 - x 2) := by
    rintro ⟨c, hc⟩
    have h05 : 0 < ⟪F.N 0, x 0 - x 5⟫ := by
      rw [F.inner_sub, F.zero 0 0 (by decide), zero_sub, neg_pos]; exact F.neg 0 5 (by decide)
    have h02 : ⟪F.N 0, x 0 - x 2⟫ = 0 := by
      rw [F.inner_sub, F.zero 0 0 (by decide), F.zero 0 2 (by decide), sub_self]
    rw [hc, real_inner_smul_right, h02, mul_zero] at h05
    exact lt_irrefl 0 h05
  let m := footVec (x 0) (x 2) (x 5)
  have hm20 : ⟪x 2 - x 0, m⟫ = 0 := by
    rw [show x 2 - x 0 = -(x 0 - x 2) from by abel, inner_neg_left, neg_eq_zero, inner_sub_left, sub_eq_zero]
    exact footVec_tie h02ne_pt
  have hmN2 : ⟪F.N 2, m⟫ = 0 := by
    have hm_sub : x 0 - x 5 = m + footLam (x 0) (x 2) (x 5) • (x 0 - x 2) := by
      have hfe := footVec_eq (x 0) (x 2) (x 5)
      change m = (x 0 - x 5) - footLam (x 0) (x 2) (x 5) • (x 0 - x 2) at hfe
      rw [hfe]; abel
    have h205 : ⟪F.N 2, x 0 - x 5⟫ = 0 := by
      rw [F.inner_sub, F.zero 2 0 (by decide), F.zero 2 5 (by decide), sub_self]
    have h202 : ⟪F.N 2, x 0 - x 2⟫ = 0 := by
      rw [F.inner_sub, F.zero 2 0 (by decide), F.zero 2 2 (by decide), sub_self]
    have hdot := congrArg (fun v => ⟪F.N 2, v⟫) hm_sub
    rw [inner_add_right, real_inner_smul_right, h205, h202, mul_zero, add_zero] at hdot
    exact hdot.symm
  have hm0 : m ≠ 0 := by
    intro h0; apply hli
    refine ⟨footLam (x 0) (x 2) (x 5), ?_⟩
    have hfe := footVec_eq (x 0) (x 2) (x 5)
    change m = (x 0 - x 5) - footLam (x 0) (x 2) (x 5) • (x 0 - x 2) at hfe
    rw [h0] at hfe; exact sub_eq_zero.mp hfe.symm
  have hmN0 : 0 < ⟪F.N 0, m⟫ := by
    have hm_sub : x 0 - x 5 = m + footLam (x 0) (x 2) (x 5) • (x 0 - x 2) := by
      have hfe := footVec_eq (x 0) (x 2) (x 5)
      change m = (x 0 - x 5) - footLam (x 0) (x 2) (x 5) • (x 0 - x 2) at hfe
      rw [hfe]; abel
    have h05 : 0 < ⟪F.N 0, x 0 - x 5⟫ := by
      rw [F.inner_sub, F.zero 0 0 (by decide), zero_sub, neg_pos]; exact F.neg 0 5 (by decide)
    have h02 : ⟪F.N 0, x 0 - x 2⟫ = 0 := by
      rw [F.inner_sub, F.zero 0 0 (by decide), F.zero 0 2 (by decide), sub_self]
    have hdot := congrArg (fun v => ⟪F.N 0, v⟫) hm_sub
    rw [inner_add_right, real_inner_smul_right, h02, mul_zero, add_zero] at hdot
    linarith
  let w := ⟪m, m⟫ • V025 x - ⟪m, V025 x⟫ • m
  have hw_m : ⟪m, w⟫ = 0 := by
    dsimp only [w]; rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring
  have hw_20 : ⟪x 2 - x 0, w⟫ = 0 := by
    dsimp only [w]; rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      h20, hm20]; ring
  have hw_N2 : ⟪F.N 2, w⟫ = 0 := by
    dsimp only [w]; rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hN2, hmN2]; ring
  have hdet_ne : det3 (x 2 - x 0) m (F.N 2) ≠ 0 := by
    intro h0
    have hN2_ne : F.N 2 ≠ 0 := by
      intro hz
      have h10 : ⟪F.N 2, x 1 - x 0⟫ < 0 := by
        rw [F.inner_sub, F.zero 2 0 (by decide), sub_zero]; exact F.neg 2 1 (by decide)
      rw [hz, inner_zero_left] at h10; exact lt_irrefl 0 h10
    have hid := det3_perp_identity' (x 2 - x 0) m (F.N 2) m (F.N 2)
      (by rw [real_inner_comm]; exact hm20)
      (by rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide), sub_self])
    rw [h0, mul_zero, hmN2, zero_mul, sub_zero] at hid
    have hpos : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ * (⟪m, m⟫ * ⟪F.N 2, F.N 2⟫) :=
      mul_pos (real_inner_self_pos.mpr h20ne) (mul_pos (real_inner_self_pos.mpr hm0) (real_inner_self_pos.mpr hN2_ne))
    linarith
  have hw_zero : w = 0 := by
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![WithLp.ofLp (x 2 - x 0), WithLp.ofLp m, WithLp.ofLp (F.N 2)]
    have hMdet : M.det ≠ 0 := by
      rw [show M.det = det3 (x 2 - x 0) m (F.N 2) from by
        simp [M, det3_expand, Matrix.det_fin_three]; ring]; exact hdet_ne
    have hMW : M *ᵥ (WithLp.ofLp w) = 0 := by
      rw [real_inner_comm] at hw_20 hw_m hw_N2
      ext i; fin_cases i
      · simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_three] using hw_20
      · simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_three] using hw_m
      · simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_three] using hw_N2
    have hu := isUnit_iff_ne_zero.2 hMdet
    have hinv := congrArg (M⁻¹ *ᵥ ·) hMW
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact congrArg (WithLp.toLp 2) hinv
  have hV_eq : ⟪m, m⟫ • V025 x = ⟪m, V025 x⟫ • m := sub_eq_zero.mp hw_zero
  have hmV_pos : 0 < ⟪m, V025 x⟫ := by
    have hdot := congrArg (fun v => ⟪F.N 0, v⟫) hV_eq
    rw [real_inner_smul_right, real_inner_smul_right] at hdot
    have hpos : 0 < ⟪m, m⟫ * ⟪F.N 0, V025 x⟫ := mul_pos (real_inner_self_pos.mpr hm0) hN0
    rw [hdot] at hpos
    exact (mul_pos_iff.mp hpos).resolve_right (fun ⟨h, _⟩ => by linarith) |>.1
  refine ⟨⟪m, m⟫ / ⟪m, V025 x⟫, div_pos (real_inner_self_pos.mpr hm0) hmV_pos, ?_⟩
  have hne : ⟪m, V025 x⟫ ≠ 0 := hmV_pos.ne'
  have h2 := congrArg (fun z : ℝ³ => (⟪m, V025 x⟫⁻¹) • z) hV_eq
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
  rw [div_eq_inv_mul]
  exact h2.symm

theorem v025_fixed_02 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : OB1 x)
    {s t : ℝ} (H : Facts (Yf x) s t) :
    0 < ⟪F.N 0, V025 x⟫ ∧ ⟪F.N 2, V025 x⟫ = 0 ∧ 0 < Den025 x := by
  have hv := v012_pos_of_ob1 F hO
  have hA : 0 < A025 x := hv.1
  have hB : 0 < B025 x := hv.2.1
  have hf : 0 < Yf x 5 2 := H.p52
  have hk0 : 0 < -F.f 0 (x 6) := neg_pos.mpr (F.neg 0 6 (by decide))
  have hN0 : ⟪F.N 0, V025 x⟫ = (-F.f 0 (x 6)) * (Yf x 5 2 * (A025 x + B025 x)) := by
    rw [V025, emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 0 0 1, F.zero 0 0 (by decide), F.zero 0 1 (by decide), sub_self,
      F.inner_sub 0 2 1, F.zero 0 2 (by decide), F.zero 0 1 (by decide), sub_self,
      F.inner_sub 0 6 1, F.zero 0 1 (by decide), sub_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hN0_pos : 0 < ⟪F.N 0, V025 x⟫ := by
    rw [hN0]; exact mul_pos hk0 (mul_pos hf (add_pos hA hB))
  have ev25 := fac_eval_Yf F 2 5
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev25
  have h26 : Yf x 5 2 * ⟪F.N 2, x 6 - x 1⟫ = (1 - Yf x 5 0 - Yf x 5 1) * (-F.f 2 (x 1)) := by
    rw [F.inner_sub]; linear_combination -ev25
  have hfnz : Yf x 5 2 ≠ 0 := hf.ne'
  have h26' : ⟪F.N 2, x 6 - x 1⟫ = -o5_of x * (-F.f 2 (x 1)) := by
    rw [o5_of]; field_simp [hfnz]; linear_combination h26
  have hN2 : ⟪F.N 2, V025 x⟫ = 0 := by
    rw [V025, emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 2 0 1, F.zero 2 0 (by decide), zero_sub,
      F.inner_sub 2 2 1, F.zero 2 2 (by decide), zero_sub, h26']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  obtain ⟨κ, hκ, hm_eq⟩ := v025_footVec_smul F hN0_pos hN2
  have hDen : 0 < Den025 x := by
    have hm_sub : x 0 - x 5 = footVec (x 0) (x 2) (x 5) + footLam (x 0) (x 2) (x 5) • (x 0 - x 2) := by
      have hfe := footVec_eq (x 0) (x 2) (x 5)
      change footVec (x 0) (x 2) (x 5) = (x 0 - x 5) - footLam (x 0) (x 2) (x 5) • (x 0 - x 2) at hfe
      rw [hfe]; abel
    have hm_ne : footVec (x 0) (x 2) (x 5) ≠ 0 := by
      intro h0; rw [h0] at hm_eq
      have h0V : V025 x ≠ 0 := by intro hz; rw [hz, inner_zero_right] at hN0_pos; exact lt_irrefl 0 hN0_pos
      have := congrArg (fun v => ⟪v, V025 x⟫) hm_eq
      rw [inner_zero_left, real_inner_smul_left] at this
      have := (mul_eq_zero.mp this.symm).resolve_left hκ.ne'
      exact h0V (inner_self_eq_zero.mp this)
    have hm_50 : 0 < ⟪x 0 - x 5, footVec (x 0) (x 2) (x 5)⟫ := by
      have h02 : ⟪x 0 - x 2, footVec (x 0) (x 2) (x 5)⟫ = 0 := by
        rw [inner_sub_left, sub_eq_zero]
        exact footVec_tie (fun h => absurd ((Minimality.H24.SAT.inj_of_fac F) h) (by decide))
      have hdot := congrArg (fun v => ⟪v, footVec (x 0) (x 2) (x 5)⟫) hm_sub
      rw [inner_add_left, real_inner_smul_left, h02, mul_zero, add_zero] at hdot
      rw [hdot]; exact real_inner_self_pos.mpr hm_ne
    have hm_50' : 0 < κ * Den025 x := by
      rw [Den025, ← real_inner_smul_right, ← hm_eq]; exact hm_50
    exact (mul_pos_iff.mp hm_50').resolve_right (fun ⟨h, _⟩ => by linarith) |>.2
  exact ⟨hN0_pos, hN2, hDen⟩

theorem h025_502 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hD : Den025 x ≠ 0) :
    h025 x 5 = 0 ∧ h025 x 0 = 1 ∧ h025 x 2 = 1 := by
  refine ⟨by simp [h025], by rw [h025]; exact div_self hD, ?_⟩
  rw [h025, show x 2 - x 5 = (x 2 - x 0) + (x 0 - x 5) from by abel,
    inner_add_left, v025_perp_20 F, zero_add]
  exact div_self hD

theorem h025_L5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hD : Den025 x ≠ 0)
    {s t : ℝ} (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    h025 x 3 - 1 = s * (h025 x 4 - 1) - t := by
  have hdot := congrArg (fun v => ⟪v, V025 x⟫) hx3
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at hdot
  have heq : ∀ i, ⟪x i - x 5, V025 x⟫ = Den025 x * h025 x i := fun i => by
    unfold h025; field_simp [hD]
  have hdiff : ∀ i j, ⟪x i, V025 x⟫ - ⟪x j, V025 x⟫ = Den025 x * (h025 x i - h025 x j) := fun i j => by
    have := heq i; have := heq j; rw [inner_sub_left] at *; linarith
  rw [hdiff 3 0, hdiff 4 0, hdiff 5 0] at hdot
  have h502 := h025_502 F hD
  have hmul : Den025 x * ((h025 x 3 - 1) - (s * (h025 x 4 - 1) - t)) = 0 := by
    rw [h502.1, h502.2.1] at hdot
    linear_combination hdot
  have := (mul_eq_zero.mp hmul).resolve_left hD
  linarith

/-! ### 2. `lcTriAny_of_v025_cyc` (`LCRows F 2 0 2 5`) -/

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

private theorem edge_det3_opp_sign_of_U_D {e nU nD q1 q2 u : ℝ³}
    (hU : ⟪nU, e⟫ = 0) (hD : ⟪nD, e⟫ = 0)
    (he : e ≠ 0) (hu : ⟪u, e⟫ = 0)
    (hUq1 : ⟪nU, q1⟫ < 0) (hDq2 : ⟪nD, q2⟫ < 0)
    (hUu : 0 < ⟪nU, u⟫) (hDu : ⟪nD, u⟫ < 0)
    (hDq1 : ⟪nD, q1⟫ ≤ 0) (hUq2 : ⟪nU, q2⟫ ≤ 0) :
    0 < det3 e q1 u * det3 e q2 u := by
  have hee : 0 < ⟪e, e⟫ := real_inner_self_pos.mpr he
  have h1 : ⟪e, e⟫ * (⟪nU, q1⟫ * ⟪nD, u⟫ - ⟪nD, q1⟫ * ⟪nU, u⟫) =
      det3 e nU nD * det3 e q1 u := det3_perp_identity e nU nD q1 u hU hD
  have h2 : ⟪e, e⟫ * (⟪nU, q2⟫ * ⟪nD, u⟫ - ⟪nD, q2⟫ * ⟪nU, u⟫) =
      det3 e nU nD * det3 e q2 u := det3_perp_identity e nU nD q2 u hU hD
  have hlhs1 : 0 < ⟪e, e⟫ * (⟪nU, q1⟫ * ⟪nD, u⟫ - ⟪nD, q1⟫ * ⟪nU, u⟫) :=
    mul_pos hee (by nlinarith)
  have hlhs2 : 0 < ⟪e, e⟫ * (⟪nU, q2⟫ * ⟪nD, u⟫ - ⟪nD, q2⟫ * ⟪nU, u⟫) :=
    mul_pos hee (by nlinarith)
  have hprod : 0 < (det3 e nU nD) ^ 2 * (det3 e q1 u * det3 e q2 u) := by
    have : (det3 e nU nD * det3 e q1 u) * (det3 e nU nD * det3 e q2 u) =
        (det3 e nU nD) ^ 2 * (det3 e q1 u * det3 e q2 u) := by ring
    rw [← this]; exact mul_pos (by rw [← h1]; exact hlhs1) (by rw [← h2]; exact hlhs2)
  by_contra hle; push Not at hle
  have hle' : (det3 e nU nD) ^ 2 * (det3 e q1 u * det3 e q2 u) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle
  linarith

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

private theorem mul_pos_of_sq_mul_pos {a b : ℝ} (h : 0 < a ^ 2 * b) : 0 < b := by
  by_contra hle; push Not at hle
  have : a ^ 2 * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hle
  linarith

private theorem det3_edge_same_sign' (e nU nD q1 q2 u : ℝ³)
    (he : e ≠ 0) (hUe : ⟪nU, e⟫ = 0) (hDe : ⟪nD, e⟫ = 0)
    (hUu : 0 < ⟪nU, u⟫) (hDu : ⟪nD, u⟫ < 0)
    (hq1U : ⟪nU, q1⟫ ≤ 0) (hq1D : ⟪nD, q1⟫ ≤ 0) (hq1_lt : ⟪nU, q1⟫ < 0 ∨ ⟪nD, q1⟫ < 0)
    (hq2U : ⟪nU, q2⟫ ≤ 0) (hq2D : ⟪nD, q2⟫ ≤ 0) (hq2_lt : ⟪nU, q2⟫ < 0 ∨ ⟪nD, q2⟫ < 0) :
    0 < det3 e q1 u * det3 e q2 u := by
  have hee : 0 < ⟪e, e⟫ := real_inner_self_pos.mpr he
  have pos1 : 0 < ⟪nU, q1⟫ * ⟪nD, u⟫ - ⟪nD, q1⟫ * ⟪nU, u⟫ := by
    rcases hq1_lt with h | h <;> nlinarith
  have pos2 : 0 < ⟪nU, q2⟫ * ⟪nD, u⟫ - ⟪nD, q2⟫ * ⟪nU, u⟫ := by
    rcases hq2_lt with h | h <;> nlinarith
  have id1 := det3_perp_identity e nU nD q1 u hUe hDe
  have id2 := det3_perp_identity e nU nD q2 u hUe hDe
  refine mul_pos_of_sq_mul_pos (a := det3 e nU nD) ?_
  have h12 : (det3 e nU nD * det3 e q1 u) * (det3 e nU nD * det3 e q2 u) =
      (det3 e nU nD) ^ 2 * (det3 e q1 u * det3 e q2 u) := by ring
  rw [← h12, ← id1, ← id2]
  exact mul_pos (mul_pos hee pos1) (mul_pos hee pos2)

private theorem det3_edge_same_sign_of_cyc_025 {N : ℕ} (hN : 2 ≤ N) {x : Fin 7 → ℝ³}
    (F : S0xFac 9 s0x_S24 x)
    {c : ZMod (N + 1) → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V025 x⟫)
    (hD : ∀ t ∈ Dn, t ≠ 2 → ⟪F.N t, V025 x⟫ < 0)
    (i : ZMod (N + 1)) (hi0 : ∀ t ∈ Dn, c i ∈ s0x_S24 t → c (i + 1) ∈ s0x_S24 t → t ≠ 2)
    (q1 q2 : Fin 7) (hq1a : q1 ≠ c i) (hq1b : q1 ≠ c (i + 1))
    (hq2a : q2 ≠ c i) (hq2b : q2 ≠ c (i + 1)) :
    0 < det3 (x (c (i + 1)) - x (c i)) (x q1 - x (c i)) (V025 x) *
        det3 (x (c (i + 1)) - x (c i)) (x q2 - x (c i)) (V025 x) := by
  haveI : NeZero (N + 1) := ⟨Nat.succ_ne_zero N⟩
  obtain ⟨tU, htU, tD, htD, hciU, hciD, hci1U, hci1D, hsep⟩ := hcyc i
  have htD2 : tD ≠ 2 := hi0 tD htD hciD hci1D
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
    (x q1 - x (c i)) (x q2 - x (c i)) (V025 x)
    hne hUe hDe (hU tU htU) (hD tD htD htD2)
    (hq_le q1).1 (hq_le q1).2 (hq_lt q1 hq1a hq1b)
    (hq_le q2).1 (hq_le q2).2 (hq_lt q2 hq2a hq2b)

/-- Generic `LCRows F 2 0 2 5` (`LCTriAny F`) closer from any `S0xCycUD` rim (`N ≥ 2`, `k ≥ 3`)
with `c 0 = 0`, `c 1 = 2`, `∀ i, c i ≠ 5`, and `IsCyclicUnimodal (skipAt (fun i => h025 x (c i)) 0)`. -/
theorem lcTriAny_of_v025_cyc
    {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hD : 0 < Den025 x) (hN0 : 0 < ⟪F.N 0, V025 x⟫) (hN2 : ⟪F.N 2, V025 x⟫ = 0)
    {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {c : ZMod (N + 1) → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 0) (hc1 : c 1 = 2) (hc_no5 : ∀ i, c i ≠ 5)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V025 x⟫)
    (hD_fac : ∀ t ∈ Dn, t ≠ 2 → ⟪F.N t, V025 x⟫ < 0)
    (hUni : IsCyclicUnimodal (skipAt (fun i => h025 x (c i)) 0)) :
    LCTriAny F := by
  refine ⟨2, 0, 2, 5, by decide, by decide, by decide, ?_⟩
  haveI : NeZero (N + 1) := ⟨Nat.succ_ne_zero N⟩
  obtain ⟨κ, hκ, hm_eq⟩ := v025_footVec_smul F hN0 hN2
  let m := footVec (x 0) (x 2) (x 5)
  have hUni_m : IsCyclicUnimodal (skipAt (fun i => ⟪x (c i), m⟫) 0) := by
    have heq : skipAt (fun i => ⟪x (c i), m⟫) 0 =
        fun j => (κ * Den025 x) * skipAt (fun i => h025 x (c i)) 0 j + ⟪x 5, m⟫ := by
      ext j
      simp only [skipAt]
      have hm5 : ⟪x 5, m⟫ = κ * ⟪x 5, V025 x⟫ := by dsimp only [m]; rw [hm_eq, real_inner_smul_right]
      have hmi : ∀ i : ZMod (N + 1), ⟪x (c i), m⟫ = κ * ⟪x (c i), V025 x⟫ := fun i => by
        dsimp only [m]; rw [hm_eq, real_inner_smul_right]
      rw [hmi, hm5, h025]
      have hDne : Den025 x ≠ 0 := hD.ne'
      have hsub : ∀ i : ZMod (N + 1), ⟪x (c i) - x 5, V025 x⟫ = ⟪x (c i), V025 x⟫ - ⟪x 5, V025 x⟫ :=
        fun i => inner_sub_left _ _ _
      rw [hsub]; field_simp [hDne]; ring
    rw [heq]
    exact isCyclicUnimodal_pos_aff _ (κ * Den025 x) ⟪x 5, m⟫ (mul_pos hκ hD) hUni
  have hDne : Den025 x ≠ 0 := hD.ne'
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h10 : (1 : ZMod (N + 1)) ≠ 0 := by
    intro h; have hval := congrArg ZMod.val h
    have h1 : (1 : ZMod (N + 1)) = ((1 : ℕ) : ZMod (N + 1)) := by norm_num
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval; exact one_ne_zero hval
  have h20 : (2 : ZMod (N + 1)) ≠ 0 := by
    intro h; have hval := congrArg ZMod.val h
    have h2 : (2 : ZMod (N + 1)) = ((2 : ℕ) : ZMod (N + 1)) := by norm_num
    rw [h2, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval; exact absurd hval (by decide)
  have h21 : (2 : ZMod (N + 1)) ≠ 1 := by
    intro h; have hval := congrArg ZMod.val h
    have h1 : (1 : ZMod (N + 1)) = ((1 : ℕ) : ZMod (N + 1)) := by norm_num
    have h2 : (2 : ZMod (N + 1)) = ((2 : ℕ) : ZMod (N + 1)) := by norm_num
    rw [h1, h2, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hval
    exact absurd hval (by decide)
  have hi0 : ∀ i : ZMod (N + 1), i ≠ 0 → ∀ t ∈ Dn, c i ∈ s0x_S24 t → c (i + 1) ∈ s0x_S24 t → t ≠ 2 := by
    intro i hi t _ hci hci1 ht; subst ht
    change c i ∈ ({0, 2, 5} : Finset (Fin 7)) at hci
    change c (i + 1) ∈ ({0, 2, 5} : Finset (Fin 7)) at hci1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hci hci1
    rcases hci with h0 | h2 | h5
    · exact hi (hc (h0.trans hc0.symm))
    · have hi1 : i = 1 := hc (h2.trans hc1.symm)
      subst hi1
      have h12' : (1 : ZMod (N + 1)) + 1 = 2 := by ring
      rw [h12'] at hci1
      rcases hci1 with h0' | h2' | h5'
      · exact h20 (hc (h0'.trans hc0.symm))
      · exact h21 (hc (h2'.trans hc1.symm))
      · exact hc_no5 2 h5'
    · exact hc_no5 i h5
  have hN2_ne : F.N 2 ≠ 0 := by
    intro h0; have hsub := F.inner_sub 2 1 0; rw [h0, inner_zero_left] at hsub
    linarith [F.neg 2 1 (by decide), F.zero 2 0 (by decide)]
  have h20ne : x 2 - x 0 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hx h) (by decide))
  have h05V : ⟪x 0 - x 5, V025 x⟫ = Den025 x := rfl
  have h25V : ⟪x 2 - x 5, V025 x⟫ = Den025 x := by
    rw [show x 2 - x 5 = (x 2 - x 0) + (x 0 - x 5) from by abel, inner_add_left,
      v025_perp_20 F, zero_add, h05V]
  have h20V : ⟪x 2 - x 0, V025 x⟫ = 0 := v025_perp_20 F
  have h50V : ⟪x 5 - x 0, V025 x⟫ = -Den025 x := by
    rw [show x 5 - x 0 = -(x 0 - x 5) from by abel, inner_neg_left, h05V]
  have hs_ne : det3 (x 2 - x 0) (x 5 - x 0) (F.N 2) ≠ 0 := by
    intro h0
    have h2 := det3_perp_identity (x 2 - x 0) (F.N 2) (V025 x) (x 5 - x 0) (F.N 2)
      (by rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide), sub_self])
      (by rw [real_inner_comm]; exact h20V)
    rw [h0, mul_zero] at h2
    have h50N2 : ⟪F.N 2, x 5 - x 0⟫ = 0 := by
      rw [F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide), sub_self]
    have h50V' : ⟪V025 x, x 5 - x 0⟫ = -Den025 x := by rw [real_inner_comm]; exact h50V
    rw [h50N2, zero_mul, h50V', zero_sub] at h2
    have hpos : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ * (Den025 x * ⟪F.N 2, F.N 2⟫) :=
      mul_pos (real_inner_self_pos.mpr h20ne) (mul_pos hD (real_inner_self_pos.mpr hN2_ne))
    linarith
  let s : ℝ := if 0 < det3 (x 2 - x 0) (x 5 - x 0) (F.N 2) then 1 else -1
  have hs_pos : 0 < s * det3 (x 2 - x 0) (x 5 - x 0) (F.N 2) := by
    by_cases h : 0 < det3 (x 2 - x 0) (x 5 - x 0) (F.N 2)
    · simp [s, h]
    · simp [s, h]; exact lt_of_le_of_ne (not_lt.mp h) hs_ne
  have hc2_2 : c 2 ∉ s0x_S24 2 := by
    change c 2 ∉ ({0, 2, 5} : Finset (Fin 7))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => h20 (hc (h.trans hc0.symm)), fun h => h21 (hc (h.trans hc1.symm)), hc_no5 2⟩
  have hVne : V025 x ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at h50V; linarith [hD]
  have hc20_det_ne : det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V025 x) ≠ 0 := by
    intro h0
    have hid := det3_perp_identity (x 2 - x 0) (F.N 2) (V025 x) (x (c 2) - x 0) (V025 x)
      (by rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide), sub_self])
      (by rw [real_inner_comm]; exact h20V)
    have hN2_c2 : ⟪F.N 2, x (c 2) - x 0⟫ < 0 := by
      rw [F.inner_sub, F.zero 2 0 (by decide), sub_zero]; exact F.neg 2 _ hc2_2
    have heq : det3 (x 2 - x 0) (x (c 2) - x 0) (V025 x) =
        det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V025 x) := by
      rw [hc0, hc1]; simp only [det3_expand, PiLp.sub_apply]; ring
    rw [heq, h0, mul_zero, hN2, mul_zero, sub_zero] at hid
    have hneg : ⟪x 2 - x 0, x 2 - x 0⟫ * (⟪F.N 2, x (c 2) - x 0⟫ * ⟪V025 x, V025 x⟫) < 0 :=
      mul_neg_of_pos_of_neg (real_inner_self_pos.mpr h20ne)
        (mul_neg_of_neg_of_pos hN2_c2 (real_inner_self_pos.mpr hVne))
    linarith
  have hc20_m_ne : det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m ≠ 0 := by
    have e : det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m =
        κ * det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V025 x) := by
      dsimp only [m]; rw [hm_eq, det3_smul_right]
    rw [e]; exact mul_ne_zero hκ.ne' hc20_det_ne
  let σ : ℝ := if 0 < det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by
    by_cases h : 0 < det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m <;> simp [σ, h]
  have hσ_pos : 0 < σ * det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m := by
    by_cases h : 0 < det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m
    · simp [σ, h]
    · simp [σ, h]; exact lt_of_le_of_ne (not_lt.mp h) hc20_m_ne
  refine ⟨N, inferInstance, c, σ, s, hN, hσ, hc0, hc1, ?_, ?_, ?_, hUni_m⟩
  · have hid := det3_perp_identity (x 2 - x 0) (F.N 2) (V025 x) (x (c 2) - x 0) (V025 x)
      (by rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide), sub_self])
      (by rw [real_inner_comm]; exact h20V)
    have hN2_c2 : ⟪F.N 2, x (c 2) - x 0⟫ < 0 := by
      rw [F.inner_sub, F.zero 2 0 (by decide), sub_zero]; exact F.neg 2 _ hc2_2
    rw [hN2, mul_zero, sub_zero] at hid
    have hlhs : ⟪x 2 - x 0, x 2 - x 0⟫ * (⟪F.N 2, x (c 2) - x 0⟫ * ⟪V025 x, V025 x⟫) < 0 :=
      mul_neg_of_pos_of_neg (real_inner_self_pos.mpr h20ne)
        (mul_neg_of_neg_of_pos hN2_c2 (real_inner_self_pos.mpr hVne))
    have hrhs : det3 (x 2 - x 0) (F.N 2) (V025 x) *
        det3 (x 2 - x 0) (x (c 2) - x 0) (V025 x) =
        -(det3 (F.N 2) (x 2 - x 0) (V025 x) *
          det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V025 x)) := by
      rw [hc0, hc1]; simp only [det3_expand, PiLp.sub_apply]; ring
    have hsame_V : 0 < det3 (F.N 2) (x 2 - x 0) (V025 x) *
        det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V025 x) := by linarith
    have hsame_m : 0 < det3 (F.N 2) (x 2 - x 0) m *
        det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m := by
      have e1 : det3 (F.N 2) (x 2 - x 0) m = κ * det3 (F.N 2) (x 2 - x 0) (V025 x) := by
        dsimp only [m]; rw [hm_eq, det3_smul_right]
      have e2 : det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m =
          κ * det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V025 x) := by
        dsimp only [m]; rw [hm_eq, det3_smul_right]
      rw [e1, e2]
      have : (κ * det3 (F.N 2) (x 2 - x 0) (V025 x)) *
          (κ * det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V025 x)) =
          κ ^ 2 * (det3 (F.N 2) (x 2 - x 0) (V025 x) *
            det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) (V025 x)) := by ring
      rw [this]; exact mul_pos (sq_pos_of_pos hκ) hsame_V
    refine mul_pos_of_sq_mul_pos (a := det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m) ?_
    nlinarith [mul_pos hσ_pos hsame_m,
      show (σ * det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m) *
          (det3 (F.N 2) (x 2 - x 0) m * det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m) =
        (det3 (x (c 2) - x (c 1)) (x (c 0) - x (c 1)) m) ^ 2 *
          (σ * det3 (F.N 2) (x 2 - x 0) m) from by ring]
  · intro q hq hq0 hq2
    change q ∈ ({0, 2, 5} : Finset (Fin 7)) at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact absurd rfl hq0
    · exact absurd rfl hq2
    · exact hs_pos
  · have hstep : ∀ i : ZMod (N + 1), i ≠ 0 →
        0 < σ * det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) m →
        ∀ q : Fin 7, x q ≠ x (c i) → x q ≠ x (c (i + 1)) →
          0 < σ * det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) m := by
      intro i hi hbase q hq1 hq2
      have hqi : q ≠ c i := fun h => hq1 (by rw [h])
      have hqi1 : q ≠ c (i + 1) := fun h => hq2 (by rw [h])
      have him1 : c (i - 1) ≠ c i := fun h => h10 (by have := hc h; linear_combination -this)
      have him1' : c (i - 1) ≠ c (i + 1) := fun h => h20 (by have := hc h; linear_combination -this)
      have hsame_V := det3_edge_same_sign_of_cyc_025 hN F hc hcyc hU hD_fac i (hi0 i hi)
        q (c (i - 1)) hqi hqi1 him1 him1'
      have hsame_m : 0 < det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) m *
          det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) m := by
        have e1 : det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) m =
            κ * det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (V025 x) := by
          dsimp only [m]; rw [hm_eq, det3_smul_right]
        have e2 : det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) m =
            κ * det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) (V025 x) := by
          dsimp only [m]; rw [hm_eq, det3_smul_right]
        rw [e1, e2]
        have : (κ * det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (V025 x)) *
            (κ * det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) (V025 x)) =
            κ ^ 2 * (det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (V025 x) *
              det3 (x (c (i + 1)) - x (c i)) (x (c (i - 1)) - x (c i)) (V025 x)) := by ring
        rw [this]; exact mul_pos (sq_pos_of_pos hκ) hsame_V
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

/-! ### 3. The 15 realizable rims of `LC025_02` and A317 certificates -/

private def r025     : ZMod 3 → Fin 7 := ![0, 2, 5]
private def r026     : ZMod 3 → Fin 7 := ![0, 2, 6]
private def r0234    : ZMod 4 → Fin 7 := ![0, 2, 3, 4]
private def r0235    : ZMod 4 → Fin 7 := ![0, 2, 3, 5]
private def r0236    : ZMod 4 → Fin 7 := ![0, 2, 3, 6]
private def r0264    : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
private def r02534   : ZMod 5 → Fin 7 := ![0, 2, 5, 3, 4]
private def r02536   : ZMod 5 → Fin 7 := ![0, 2, 5, 3, 6]
private def r02635   : ZMod 5 → Fin 7 := ![0, 2, 6, 3, 5]
private def r02346   : ZMod 5 → Fin 7 := ![0, 2, 3, 4, 6]
private def r02634   : ZMod 5 → Fin 7 := ![0, 2, 6, 3, 4]
private def r02364   : ZMod 5 → Fin 7 := ![0, 2, 3, 6, 4]
private def r025346  : ZMod 6 → Fin 7 := ![0, 2, 5, 3, 4, 6]
private def r026435  : ZMod 6 → Fin 7 := ![0, 2, 6, 4, 3, 5]
private def r025364  : ZMod 6 → Fin 7 := ![0, 2, 5, 3, 6, 4]

private theorem inj_r025     : Function.Injective r025     := by decide
private theorem inj_r026     : Function.Injective r026     := by decide
private theorem inj_r0234    : Function.Injective r0234    := by decide
private theorem inj_r0235    : Function.Injective r0235    := by decide
private theorem inj_r0236    : Function.Injective r0236    := by decide
private theorem inj_r0264    : Function.Injective r0264    := by decide
private theorem inj_r02534   : Function.Injective r02534   := by decide
private theorem inj_r02536   : Function.Injective r02536   := by decide
private theorem inj_r02635   : Function.Injective r02635   := by decide
private theorem inj_r02346   : Function.Injective r02346   := by decide
private theorem inj_r02634   : Function.Injective r02634   := by decide
private theorem inj_r02364   : Function.Injective r02364   := by decide
private theorem inj_r025346  : Function.Injective r025346  := by decide
private theorem inj_r026435  : Function.Injective r026435  := by decide
private theorem inj_r025364  : Function.Injective r025364  := by decide

private theorem cyc_r1  : S0xCycUD s0x_S24 r025     {0, 1, 3, 4, 5, 6, 7, 8} {2}                := by decide
private theorem cyc_r2  : S0xCycUD s0x_S24 r026     {0, 1, 5}                {2, 3, 4, 6, 7, 8} := by decide
private theorem cyc_r3  : S0xCycUD s0x_S24 r0234    {0, 1, 4, 5, 7, 8}       {2, 3, 6}          := by decide
private theorem cyc_r4  : S0xCycUD s0x_S24 r0235    {0, 1, 3, 4, 5, 7, 8}    {2, 6}             := by decide
private theorem cyc_r5  : S0xCycUD s0x_S24 r0236    {0, 1, 5, 7}             {2, 3, 4, 6, 8}    := by decide
private theorem cyc_r6  : S0xCycUD s0x_S24 r0264    {0, 1, 4, 5}             {2, 3, 6, 7, 8}    := by decide
private theorem cyc_r7  : S0xCycUD s0x_S24 r02534   {0, 1, 4, 5, 6, 7, 8}    {2, 3}             := by decide
private theorem cyc_r8  : S0xCycUD s0x_S24 r02536   {0, 1, 5, 6, 7}          {2, 3, 4, 8}       := by decide
private theorem cyc_r9  : S0xCycUD s0x_S24 r02635   {0, 1, 3, 4, 5, 8}       {2, 6, 7}          := by decide
private theorem cyc_r10 : S0xCycUD s0x_S24 r02346   {0, 1, 5, 7, 8}          {2, 3, 4, 6}       := by decide
private theorem cyc_r11 : S0xCycUD s0x_S24 r02634   {0, 1, 4, 5, 8}          {2, 3, 6, 7}       := by decide
private theorem cyc_r12 : S0xCycUD s0x_S24 r02364   {0, 1, 4, 5, 7}          {2, 3, 6, 8}       := by decide
private theorem cyc_r13 : S0xCycUD s0x_S24 r025346  {0, 1, 5, 6, 7, 8}       {2, 3, 4}          := by decide
private theorem cyc_r14 : S0xCycUD s0x_S24 r026435  {0, 1, 3, 4, 5}          {2, 6, 7, 8}       := by decide
private theorem cyc_r15 : S0xCycUD s0x_S24 r025364  {0, 1, 4, 5, 6, 7}       {2, 3, 8}          := by decide

def AltQuad025 (a b c d : ℝ) : Prop :=
  (a < b ∧ c < b ∧ c < d ∧ a < d) ∨ (b < a ∧ b < c ∧ d < c ∧ d < a)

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

/-- **A317 `C4` certificate for `LC025_02`**: kills all 8 masks with `(0345 U, 046 D)` when `012, 016 U`. -/
private theorem c4_025_contra {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (H : Facts (Yf x) s t)
    (hf0 : 0 < ⟪F.N 0, V025 x⟫) (hf1 : 0 < ⟪F.N 1, V025 x⟫)
    (hf3 : 0 ≤ ⟪F.N 3, V025 x⟫) (hf4 : ⟪F.N 4, V025 x⟫ ≤ 0) : False := by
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
  have hk3 : 0 < -F.f 3 (x 1) := neg_pos.mpr (F.neg 3 1 (by decide))
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have hk0 : 0 < -F.f 0 (x 6) := neg_pos.mpr (F.neg 0 6 (by decide))
  have hk1 : 0 < -F.f 1 (x 2) := neg_pos.mpr (F.neg 1 2 (by decide))
  -- n_3 · (x0 - x1, x2 - x1, x6 - x1) in terms of f3(x1), f3(x2), f3(x6):
  have hev34 : b * (-F.f 3 (x 2)) + c * (-F.f 3 (x 6)) = (a + b + c - 1) * (-F.f 3 (x 1)) := by
    have ev34 := fac_eval_Yf F 3 4
    rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at ev34
    dsimp only [a, b, c]; linear_combination ev34
  have hev35 : e * (-F.f 3 (x 2)) + f * (-F.f 3 (x 6)) = (d + e + f - 1) * (-F.f 3 (x 1)) := by
    have ev35 := fac_eval_Yf F 3 5
    rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at ev35
    dsimp only [d, e, f]; linear_combination ev35
  have hu3 : 0 < -F.f 3 (x 2) := neg_pos.mpr (F.neg 3 2 (by decide))
  have hv3 : 0 < -F.f 3 (x 6) := neg_pos.mpr (F.neg 3 6 (by decide))
  have ha_ineq : 0 < d + e + f - 1 := by
    have : (d + e + f - 1) * (-F.f 3 (x 1)) = e * (-F.f 3 (x 2)) + f * (-F.f 3 (x 6)) := hev35.symm
    have hpos : 0 < (d + e + f - 1) * (-F.f 3 (x 1)) := by
      rw [this]; exact add_pos (mul_pos H.p51 hu3) (mul_pos H.p52 hv3)
    exact (mul_pos_iff.mp hpos).resolve_right (fun ⟨h, _⟩ => by linarith) |>.1
  have hb_ineq : 0 < a + b + c - 1 := by
    have : (a + b + c - 1) * (-F.f 3 (x 1)) = b * (-F.f 3 (x 2)) + c * (-F.f 3 (x 6)) := hev34.symm
    have hpos : 0 < (a + b + c - 1) * (-F.f 3 (x 1)) := by
      rw [this]; exact add_pos (mul_pos H.p41 hu3) (mul_pos H.p42 hv3)
    exact (mul_pos_iff.mp hpos).resolve_right (fun ⟨h, _⟩ => by linarith) |>.1
  -- Direct ring identity in ℝ³: take W := c3 • F.N 3 - c4 • F.N 4 - c0 • F.N 0 - c1 • F.N 1 = 0!
  -- Actually even simpler: evaluate F.N 0, F.N 1, F.N 3, F.N 4 at V025 via x0-x1, x2-x1, x6-x1?
  -- No! Using W = α0 • F.N 0 + α1 • F.N 1 + α3 • F.N 3 - α4 • F.N 4 = 0 is completely coordinate-free!
  --Wait: check values on (x0 - x1), (x2 - x1), (x6 - x1):
  -- F.N 0 on (0-1, 2-1, 6-1) = (k0, k0, -n0_61) -> wait: F.zero 0 0, 0 2, and F.neg 0 6!
  -- F.N 1 on (0-1, 2-1, 6-1) = (k1, -n1_21, k1) -> F.zero 1 0, 1 6, and F.neg 1 2!
  -- F.N 4 on (0-1, 2-1, 6-1) = (k4, k4*(1-a-c)/b, k4)!
  -- And F.N 3 on (0-1, 2-1, 6-1) = (k3, F.f 3 (x 2) - F.f 3 (x 1), F.f 3 (x 6) - F.f 3 (x 1))!
  -- Wait: F.N 3 at (x5 - x0) = 0, (x4 - x0) = 0! So in C4, we just evaluate W at (x 4 - x 1, x 5 - x 1, x 0 - x 1)?
  -- Look: at (x 4 - x 0): F.N 3 = 0, F.N 4 = 0! Wait: F.N 0 (x 4 - x 0) < 0, F.N 1 (x 4 - x 0) < 0!
  -- No, look at C4 in A314: C4 is literally 3-vector W = 0 on basis {x0 - x1, x2 - x1, x6 - x1} (or {x0, x2, x6} - x1)!
  -- Let's check: on x 0 - x 1: F.N 0 = k0, F.N 1 = k1, F.N 4 = k4, F.N 3 = k3.
  -- On x 4 - x 0: F.N 3 = 0, F.N 4 = 0! Wait: F.N 2 (x 4 - x 0) < 0? No, 2 is edge-on!
  -- So W involves F.N 2 as well! That's why we include `F.N 2`:
  -- Let's check Case (a) and Case (b) of A317 C4 on {x 0 - x 1, x 2 - x 1, x 6 - x 1}:
  have ev44 := fac_eval_Yf F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev44
  have hf42 : b * ⟪F.N 4, x 2 - x 1⟫ = (1 - a - c) * (-F.f 4 (x 1)) := by
    rw [F.inner_sub]; dsimp only [a, b, c]; linear_combination -ev44
  have hV_eq_emb : V025 x = emb (frameE x 1 0 2 6)
      ![-(Yf x 5 2 * (A025 x * o5_of x + delta012 x)),
        -(Yf x 5 2 * (B025 x * o5_of x - delta012 x)),
        -(Yf x 5 2 * (A025 x + B025 x))] := rfl
  have hN3_2 : ⟪F.N 3, x 2 - x 1⟫ = (-F.f 3 (x 1)) - (-F.f 3 (x 2)) := by
    rw [F.inner_sub]; ring
  have hN3_6 : ⟪F.N 3, x 6 - x 1⟫ = (-F.f 3 (x 1)) - (-F.f 3 (x 6)) := by
    rw [F.inner_sub]; ring
  have hN3V : ⟪F.N 3, V025 x⟫ =
      (-(Yf x 5 2 * (A025 x * o5_of x + delta012 x))) * (-F.f 3 (x 1)) +
      (-(Yf x 5 2 * (B025 x * o5_of x - delta012 x))) * ((-F.f 3 (x 1)) - (-F.f 3 (x 2))) +
      (-(Yf x 5 2 * (A025 x + B025 x))) * ((-F.f 3 (x 1)) - (-F.f 3 (x 6))) := by
    rw [hV_eq_emb, emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 3 0 1, F.zero 3 0 (by decide), zero_sub, hN3_2, hN3_6]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hN4V : b * ⟪F.N 4, V025 x⟫ = (-F.f 4 (x 1)) *
      (b * (-(Yf x 5 2 * (A025 x * o5_of x + delta012 x))) +
       (1 - a - c) * (-(Yf x 5 2 * (B025 x * o5_of x - delta012 x))) +
       b * (-(Yf x 5 2 * (A025 x + B025 x)))) := by
    rw [hV_eq_emb, emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 4 0 1, F.zero 4 0 (by decide), zero_sub,
      F.inner_sub 4 6 1, F.zero 4 6 (by decide), zero_sub]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (-(Yf x 5 2 * (B025 x * o5_of x - delta012 x))) * hf42
  have hN0V : ⟪F.N 0, V025 x⟫ = (-F.f 0 (x 6)) * (Yf x 5 2 * (A025 x + B025 x)) := by
    rw [hV_eq_emb, emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 0 0 1, F.zero 0 0 (by decide), F.zero 0 1 (by decide), sub_self,
      F.inner_sub 0 2 1, F.zero 0 2 (by decide), F.zero 0 1 (by decide), sub_self,
      F.inner_sub 0 6 1, F.zero 0 1 (by decide), sub_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hN1V : ⟪F.N 1, V025 x⟫ = (-F.f 1 (x 2)) * (Yf x 5 2 * (B025 x * o5_of x - delta012 x)) := by
    rw [hV_eq_emb, emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 1 0 1, F.zero 1 0 (by decide), F.zero 1 1 (by decide), sub_self,
      F.inner_sub 1 2 1, F.zero 1 1 (by decide), sub_zero,
      F.inner_sub 1 6 1, F.zero 1 6 (by decide), F.zero 1 1 (by decide), sub_self]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  -- From hf0 > 0, hf1 > 0: let Z := Yf x 5 2 * (A025 x + B025 x) > 0 and Y := Yf x 5 2 * (B025 x * o5_of x - delta012 x) > 0.
  -- Notice from hN3V and hN4V, the X := Yf x 5 2 * (A025 x * o5_of x + delta012 x) term cancels with o5_of!
  -- Wait: X + Y - o5_of * Z = 0 by definition of o5_of!
  have hXYZ : (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) +
      (Yf x 5 2 * (B025 x * o5_of x - delta012 x)) -
      o5_of x * (Yf x 5 2 * (A025 x + B025 x)) = 0 := by ring
  have ho5_eq : f * o5_of x = d + e - 1 := by
    rw [o5_of]; dsimp only [d, e, f]; field_simp [H.p52.ne']
  have hZ : 0 < Yf x 5 2 * (A025 x + B025 x) := by
    rw [hN0V] at hf0
    exact (mul_pos_iff.mp hf0).resolve_right (fun ⟨h, _⟩ => by linarith) |>.2
  have hY : 0 < Yf x 5 2 * (B025 x * o5_of x - delta012 x) := by
    rw [hN1V] at hf1
    exact (mul_pos_iff.mp hf1).resolve_right (fun ⟨h, _⟩ => by linarith) |>.2
  dsimp only [a, b, c, d, e, f] at *
  have hsub1 : Yf x 5 2 * (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) +
      Yf x 5 2 * (Yf x 5 2 * (B025 x * o5_of x - delta012 x)) +
      Yf x 5 2 * (Yf x 5 2 * (A025 x + B025 x)) =
      (Yf x 5 0 + Yf x 5 1 + Yf x 5 2 - 1) * (Yf x 5 2 * (A025 x + B025 x)) := by
    linear_combination (Yf x 5 2 * (A025 x + B025 x)) * ho5_eq
  have hN3_f : Yf x 5 2 * ⟪F.N 3, V025 x⟫ =
      (Yf x 5 2 * (Yf x 5 2 * (B025 x * o5_of x - delta012 x)) - Yf x 5 1 * (Yf x 5 2 * (A025 x + B025 x))) *
        (-F.f 3 (x 2)) := by
    rw [hN3V]
    linear_combination (Yf x 5 2 * (A025 x + B025 x)) * hev35 - (-F.f 3 (x 1)) * hsub1
  have hN4_fb : Yf x 5 2 * Yf x 4 1 * ⟪F.N 4, V025 x⟫ = (-F.f 4 (x 1)) *
      (Yf x 5 2 * (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1) * (Yf x 5 2 * (B025 x * o5_of x - delta012 x)) -
       Yf x 4 1 * (Yf x 5 0 + Yf x 5 1 + Yf x 5 2 - 1) * (Yf x 5 2 * (A025 x + B025 x))) := by
    have : Yf x 5 2 * Yf x 4 1 * ⟪F.N 4, V025 x⟫ = Yf x 5 2 * (Yf x 4 1 * ⟪F.N 4, V025 x⟫) := by ring
    rw [this, hN4V]
    linear_combination (-F.f 4 (x 1)) * (-Yf x 4 1 * hsub1)
  have heZ_le_fY : e * (Yf x 5 2 * (A025 x + B025 x)) ≤
      f * (Yf x 5 2 * (B025 x * o5_of x - delta012 x)) := by
    have h1 : 0 ≤ f * ⟪F.N 3, V025 x⟫ := mul_nonneg H.p52.le hf3
    rw [hN3_f] at h1
    by_contra hlt; push Not at hlt
    linarith [mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hu3]
  have hfY_le_bZ : f * (a + b + c - 1) * (Yf x 5 2 * (B025 x * o5_of x - delta012 x)) ≤
      b * (d + e + f - 1) * (Yf x 5 2 * (A025 x + B025 x)) := by
    have h1 : f * b * ⟪F.N 4, V025 x⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_pos H.p52 H.p41).le hf4
    rw [hN4_fb] at h1
    by_contra hlt; push Not at hlt
    linarith [mul_pos hk4 (sub_pos.mpr hlt)]
  have hlt_coeff : b * (d + e + f - 1) < e * (a + b + c - 1) := by
    have hid : (e * (a + b + c - 1) - b * (d + e + f - 1)) * (-F.f 3 (x 1)) =
        (e * c - f * b) * (-F.f 3 (x 6)) := by
      dsimp only [a, b, c, d, e, f]
      linear_combination b * hev35 - e * hev34
    have hpos : 0 < (e * (a + b + c - 1) - b * (d + e + f - 1)) * (-F.f 3 (x 1)) := by
      rw [hid]; exact mul_pos hec_fb hv3
    by_contra hle; push Not at hle
    have : (e * (a + b + c - 1) - b * (d + e + f - 1)) * (-F.f 3 (x 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hk3.le
    linarith
  have h1 : e * (a + b + c - 1) * (Yf x 5 2 * (A025 x + B025 x)) ≤
      f * (a + b + c - 1) * (Yf x 5 2 * (B025 x * o5_of x - delta012 x)) := by
    nlinarith only [heZ_le_fY, hb_ineq]
  have h2 : e * (a + b + c - 1) * (Yf x 5 2 * (A025 x + B025 x)) ≤
      b * (d + e + f - 1) * (Yf x 5 2 * (A025 x + B025 x)) := le_trans h1 hfY_le_bZ
  have h3 : b * (d + e + f - 1) * (Yf x 5 2 * (A025 x + B025 x)) <
      e * (a + b + c - 1) * (Yf x 5 2 * (A025 x + B025 x)) :=
    mul_lt_mul_of_pos_right hlt_coeff hZ
  linarith only [h2, h3]

/-- **A317 `V5_2` certificate for `LC025_02`**: kills all 8 masks with `(235 U, 236 D)` when `012, 126 U`. -/
private theorem v5_2_025_contra {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (H : Facts (Yf x) s t)
    (hf0 : 0 < ⟪F.N 0, V025 x⟫) (hf5 : 0 < ⟪F.N 5, V025 x⟫)
    (hf6 : 0 ≤ ⟪F.N 6, V025 x⟫) (hf7 : ⟪F.N 7, V025 x⟫ ≤ 0) : False := by
  let p := Yf x 3 0; let q := Yf x 3 1; let r := Yf x 3 2
  let d := Yf x 5 0; let e := Yf x 5 1; let f := Yf x 5 2
  have hrd_pf : 0 < r * d - p * f := by
    have hf1 := H.f1
    simp only [H.hY1, H.hY2] at hf1
    dsimp only [p, q, r, d, e, f] at *
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hf1
    linarith
  have hk0 : 0 < -F.f 0 (x 6) := neg_pos.mpr (F.neg 0 6 (by decide))
  have hk5 : 0 < -F.f 5 (x 0) := neg_pos.mpr (F.neg 5 0 (by decide))
  have hu6 : 0 < -F.f 6 (x 0) := neg_pos.mpr (F.neg 6 0 (by decide))
  have hv6 : 0 < -F.f 6 (x 1) := neg_pos.mpr (F.neg 6 1 (by decide))
  -- Expand F.N 6 and F.N 7 at x 3, x 5 in Yf coords:
  -- Note `x i - x 1 = emb E (Yf x i)`, so `x i - x 2 = emb E (Yf x i - ![0, 1, 0])`:
  -- Wait: F.zero 6 2, F.zero 6 3, F.zero 6 5; F.zero 7 2, F.zero 7 3, F.zero 7 6!
  have ev63 := fac_eval_Yf F 6 3
  rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at ev63
  have hev63 : p * (-F.f 6 (x 0)) + (1 - p - q - r) * (-F.f 6 (x 1)) + r * (-F.f 6 (x 6)) = 0 := by
    dsimp only [p, q, r]; linear_combination ev63
  -- Better: use `x 0 - x 2, x 1 - x 2, x 6 - x 2`!
  -- Wait: `x i - x 2 = (x i - x 1) - (x 2 - x 1)`!
  -- `⟪F.N 6, x 0 - x 1⟫ = -F.f 6 (x 1) - (-F.f 6 (x 0))`, `⟪F.N 6, x 2 - x 1⟫ = -F.f 6 (x 1) - (-F.f 6 (x 2))`, `⟪F.N 6, x 6 - x 1⟫ = -F.f 6 (x 1) - (-F.f 6 (x 6))`!
  -- And `x 3 - x 2 = p • (x 0 - x 1) + (q - 1) • (x 2 - x 1) + r • (x 6 - x 1)` -> dot with F.N 6 (which vanishes at 3 and 2):
  -- Wait: `fac_eval_Yf F 6 3` gives `0 - F.f 6 (x 1) = p*(F.f 6 (x 0) - F.f 6 (x 1)) + q*(F.f 6 (x 2) - F.f 6 (x 1)) + r*(F.f 6 (x 6) - F.f 6 (x 1))`!
  -- Rearrange in terms of `k6 := -F.f 6 (x 2) > 0`, `u6 := -F.f 6 (x 0) > 0`, `v6 := -F.f 6 (x 1) > 0`, `w6 := -F.f 6 (x 6) > 0`:
  -- Wait: F.N 6 at `x 0 - x 2` is `F.f 6 (x 0) - F.f 6 (x 2) = k6 - u6`, at `x 1 - x 2` is `k6 - v6`, at `x 6 - x 2` is `k6 - w6`.
  -- Actually `⟪F.N 6, x 0 - x 1⟫ = v6 - u6`, `⟪F.N 6, x 2 - x 1⟫ = v6 - k6`, `⟪F.N 6, x 6 - x 1⟫ = v6 - w6`!
  -- Wait: `x 5 - x 2 = d*(x 0 - x 2) + (e - 1)*(x 1 - x 2) + ...`? Let's use `fac_eval_Yf F 6 5` and `fac_eval_Yf F 7 5`, `fac_eval_Yf F 7 3`!
  have ev65 := fac_eval_Yf F 6 5
  rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at ev65
  -- Notice `p*(v6 - u6) + q*(v6 - k6) + r*(v6 - w6) = v6` => `p*u6 + r*w6 + (1 - p - q - r)*v6 = q*k6`? No:
  -- `p*u6 + q*k6 + r*w6 = (p + q + r - 1)*v6`! Wait: `x 1` is behind `235` (`v6 > 0`), `x 0` is behind `235` (`u6 > 0`), `x 6` is behind `235` (`w6 > 0`)!
  -- Let's check: `ev63` is `0 - F.f 6 (x 1) = p*(F.f 6 (x 0) - F.f 6 (x 1)) + q*(F.f 6 (x 2) - F.f 6 (x 1)) + r*(F.f 6 (x 6) - F.f 6 (x 1))`.
  -- With `F.f 6 (x 2) = 0`, that is: `v6 = p*(v6 - u6) + q*v6 + r*(v6 - w6)`, i.e. `p*u6 + r*w6 = (p + q + r - 1)*v6`!
  -- And `ev65` with `F.f 6 (x 2) = 0, F.f 6 (x 5) = 0` is: `d*u6 + f*w6 = (d + e + f - 1)*v6`!
  have hw6 : 0 < -F.f 6 (x 6) := neg_pos.mpr (F.neg 6 6 (by decide))
  have h63' : p * (-F.f 6 (x 0)) + r * (-F.f 6 (x 6)) = (p + q + r - 1) * (-F.f 6 (x 1)) := by
    dsimp only [p, q, r]; linear_combination ev63
  have h65' : d * (-F.f 6 (x 0)) + f * (-F.f 6 (x 6)) = (d + e + f - 1) * (-F.f 6 (x 1)) := by
    dsimp only [d, e, f]; linear_combination ev65
  have hpqr_pos : 0 < p + q + r - 1 := by
    have hpos : 0 < (p + q + r - 1) * (-F.f 6 (x 1)) := by
      rw [← h63']; exact add_pos (mul_pos H.p30 hu6) (mul_pos H.p32 hw6)
    exact (mul_pos_iff.mp hpos).resolve_right (fun ⟨h, _⟩ => by linarith) |>.1
  have hdef_pos : 0 < d + e + f - 1 := by
    have hpos : 0 < (d + e + f - 1) * (-F.f 6 (x 1)) := by
      rw [← h65']; exact add_pos (mul_pos H.p50 hu6) (mul_pos H.p52 hw6)
    exact (mul_pos_iff.mp hpos).resolve_right (fun ⟨h, _⟩ => by linarith) |>.1
  -- For F.N 7 (236): F.zero 7 2, F.zero 7 3, F.zero 7 6!
  -- `fac_eval_Yf F 7 3`: `0 - F.f 7 (x 1) = p*(F.f 7 (x 0) - F.f 7 (x 1)) + q*(0 - F.f 7 (x 1)) + r*(0 - F.f 7 (x 1))`
  -- => `p * (-F.f 7 (x 0)) = (p + q + r - 1) * (-F.f 7 (x 1))`!
  have ev73 := fac_eval_Yf F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev73
  have hv7 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  have h73' : p * (-F.f 7 (x 0)) = (p + q + r - 1) * (-F.f 7 (x 1)) := by
    dsimp only [p, q, r]; linear_combination ev73
  -- Now expand `⟪F.N 6, V025 x⟫` and `⟪F.N 7, V025 x⟫` using `V025 = emb E ![-X, -Y, -Z]` and `X + Y = o5 * Z`!
  -- Let `X := Yf x 5 2 * (A025 x * o5_of x + delta012 x)`, `Y := Yf x 5 2 * (B025 x * o5_of x - delta012 x)`, `Z := Yf x 5 2 * (A025 x + B025 x)`.
  have ho5_eq : f * o5_of x = d + e - 1 := by
    rw [o5_of]; dsimp only [d, e, f]; field_simp [H.p52.ne']
  have hN0V : ⟪F.N 0, V025 x⟫ = (-F.f 0 (x 6)) * (Yf x 5 2 * (A025 x + B025 x)) := by
    rw [V025, emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 0 0 1, F.zero 0 0 (by decide), F.zero 0 1 (by decide), sub_self,
      F.inner_sub 0 2 1, F.zero 0 2 (by decide), F.zero 0 1 (by decide), sub_self,
      F.inner_sub 0 6 1, F.zero 0 1 (by decide), sub_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hN5V : ⟪F.N 5, V025 x⟫ = (-F.f 5 (x 0)) * (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) := by
    rw [V025, emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 5 0 1, F.zero 5 1 (by decide), sub_zero,
      F.inner_sub 5 2 1, F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_self,
      F.inner_sub 5 6 1, F.zero 5 6 (by decide), F.zero 5 1 (by decide), sub_self]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hZ : 0 < Yf x 5 2 * (A025 x + B025 x) := by
    rw [hN0V] at hf0; exact (mul_pos_iff.mp hf0).resolve_right (fun ⟨h, _⟩ => by linarith) |>.2
  have _hX : 0 < Yf x 5 2 * (A025 x * o5_of x + delta012 x) := by
    rw [hN5V] at hf5; exact (mul_pos_iff.mp hf5).resolve_right (fun ⟨h, _⟩ => by linarith) |>.2
  have hN6V : ⟪F.N 6, V025 x⟫ =
      (-(Yf x 5 2 * (A025 x * o5_of x + delta012 x))) * ((-F.f 6 (x 1)) - (-F.f 6 (x 0))) +
      (-(Yf x 5 2 * (B025 x * o5_of x - delta012 x))) * (-F.f 6 (x 1)) +
      (-(Yf x 5 2 * (A025 x + B025 x))) * ((-F.f 6 (x 1)) - (-F.f 6 (x 6))) := by
    rw [V025, emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 6 0 1, F.inner_sub 6 2 1, F.zero 6 2 (by decide), zero_sub, F.inner_sub 6 6 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hN7V : ⟪F.N 7, V025 x⟫ =
      (-(Yf x 5 2 * (A025 x * o5_of x + delta012 x))) * ((-F.f 7 (x 1)) - (-F.f 7 (x 0))) +
      (-(Yf x 5 2 * (B025 x * o5_of x - delta012 x))) * (-F.f 7 (x 1)) +
      (-(Yf x 5 2 * (A025 x + B025 x))) * (-F.f 7 (x 1)) := by
    rw [V025, emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 7 0 1, F.inner_sub 7 2 1, F.zero 7 2 (by decide), zero_sub,
      F.inner_sub 7 6 1, F.zero 7 6 (by decide), zero_sub]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hN6_f : f * ⟪F.N 6, V025 x⟫ =
      (f * (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) - d * (Yf x 5 2 * (A025 x + B025 x))) * (-F.f 6 (x 0)) := by
    rw [hN6V]
    have ho : Yf x 5 2 * o5_of x = d + e - 1 := ho5_eq
    dsimp only [d, e, f] at *
    linear_combination (Yf x 5 2 * (A025 x + B025 x)) * h65' -
      (-F.f 6 (x 1)) * (Yf x 5 2 * (A025 x + B025 x)) * ho
  have hN7_fp : f * p * ⟪F.N 7, V025 x⟫ = (-F.f 7 (x 1)) *
      (f * (p + q + r - 1) * (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) -
       p * (d + e + f - 1) * (Yf x 5 2 * (A025 x + B025 x))) := by
    have : f * p * ⟪F.N 7, V025 x⟫ = f * (p * ⟪F.N 7, V025 x⟫) := by ring
    rw [this, hN7V]
    have ho : Yf x 5 2 * o5_of x = d + e - 1 := ho5_eq
    dsimp only [p, q, r, d, e, f] at *
    linear_combination f * (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) * h73' -
      p * (-F.f 7 (x 1)) * (Yf x 5 2 * (A025 x + B025 x)) * ho
  have hdZ_le_fX : d * (Yf x 5 2 * (A025 x + B025 x)) ≤ f * (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) := by
    have h1 : 0 ≤ (f * (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) - d * (Yf x 5 2 * (A025 x + B025 x))) * (-F.f 6 (x 0)) := by
      rw [← hN6_f]; exact mul_nonneg H.p52.le hf6
    have h2 : 0 ≤ f * (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) - d * (Yf x 5 2 * (A025 x + B025 x)) :=
      (mul_nonneg_iff.mp h1).resolve_right (fun ⟨_, h⟩ => by linarith) |>.1
    linarith only [h2]
  have hfX_le_pZ : f * (p + q + r - 1) * (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) ≤
      p * (d + e + f - 1) * (Yf x 5 2 * (A025 x + B025 x)) := by
    have h1 : (-F.f 7 (x 1)) * (f * (p + q + r - 1) * (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) -
        p * (d + e + f - 1) * (Yf x 5 2 * (A025 x + B025 x))) ≤ 0 := by
      rw [← hN7_fp]; exact mul_nonpos_of_nonneg_of_nonpos (mul_pos H.p52 H.p30).le hf7
    have h2 : f * (p + q + r - 1) * (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) -
        p * (d + e + f - 1) * (Yf x 5 2 * (A025 x + B025 x)) ≤ 0 := by
      by_contra hc; push Not at hc
      have : 0 < (-F.f 7 (x 1)) * (f * (p + q + r - 1) * (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) -
          p * (d + e + f - 1) * (Yf x 5 2 * (A025 x + B025 x))) := mul_pos hv7 hc
      linarith only [h1, this]
    linarith only [h2]
  have hd_le_p : d * (p + q + r - 1) * (Yf x 5 2 * (A025 x + B025 x)) ≤
      p * (d + e + f - 1) * (Yf x 5 2 * (A025 x + B025 x)) := by
    have hm := mul_le_mul_of_nonneg_left hdZ_le_fX hpqr_pos.le
    linarith only [hm, hfX_le_pZ]
  have hid_dp : (r * d - p * f) * (-F.f 6 (x 6)) = (d * (p + q + r - 1) - p * (d + e + f - 1)) * (-F.f 6 (x 1)) := by
    linear_combination d * h63' - p * h65'
  have hpos_dp : 0 < (d * (p + q + r - 1) - p * (d + e + f - 1)) * (-F.f 6 (x 1)) := by
    rw [← hid_dp]; exact mul_pos hrd_pf hw6
  have hp_lt_d : p * (d + e + f - 1) < d * (p + q + r - 1) := by
    by_contra hle; push Not at hle
    have : (d * (p + q + r - 1) - p * (d + e + f - 1)) * (-F.f 6 (x 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hv6.le
    linarith only [hpos_dp, this]
  have hpos_Z : 0 < (d * (p + q + r - 1) - p * (d + e + f - 1)) * (Yf x 5 2 * (A025 x + B025 x)) :=
    mul_pos (sub_pos.mpr hp_lt_d) hZ
  linarith only [hd_le_p, hpos_Z]

/-- **A314/A317 `I3` certificate for `LC025_02`**: kills `(D, D, D, D, U)` when `016, 126 U`. -/
private theorem i3_025_contra {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (H : Facts (Yf x) s t)
    (hf1 : 0 < ⟪F.N 1, V025 x⟫) (hf5 : 0 < ⟪F.N 5, V025 x⟫)
    (hf4 : ⟪F.N 4, V025 x⟫ ≤ 0) (hf7 : ⟪F.N 7, V025 x⟫ ≤ 0) (hf8 : 0 ≤ ⟪F.N 8, V025 x⟫) : False := by
  let a := Yf x 4 0; let b := Yf x 4 1; let c := Yf x 4 2
  let p := Yf x 3 0; let q := Yf x 3 1; let r := Yf x 3 2
  have hqa_bp : 0 < q * a - b * p := by
    have he1 := H.e1
    simp only [H.hY1, H.hY6] at he1
    dsimp only [a, b, c, p, q, r] at *
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at he1
    linarith
  have h8_0 : 0 < -F.f 8 (x 0) := neg_pos.mpr (F.neg 8 0 (by decide))
  have h8_1 : 0 < -F.f 8 (x 1) := neg_pos.mpr (F.neg 8 1 (by decide))
  have h8_2 : 0 < -F.f 8 (x 2) := neg_pos.mpr (F.neg 8 2 (by decide))
  have h4_1 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have h7_1 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  have hk1 : 0 < -F.f 1 (x 2) := neg_pos.mpr (F.neg 1 2 (by decide))
  have hk5 : 0 < -F.f 5 (x 0) := neg_pos.mpr (F.neg 5 0 (by decide))
  have hN1V : ⟪F.N 1, V025 x⟫ = (-F.f 1 (x 2)) * (Yf x 5 2 * (B025 x * o5_of x - delta012 x)) := by
    rw [V025, emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 1 0 1, F.zero 1 0 (by decide), F.zero 1 1 (by decide), sub_self,
      F.inner_sub 1 2 1, F.zero 1 1 (by decide), sub_zero,
      F.inner_sub 1 6 1, F.zero 1 6 (by decide), F.zero 1 1 (by decide), sub_self]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hN5V : ⟪F.N 5, V025 x⟫ = (-F.f 5 (x 0)) * (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) := by
    rw [V025, emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 5 0 1, F.zero 5 1 (by decide), sub_zero,
      F.inner_sub 5 2 1, F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_self,
      F.inner_sub 5 6 1, F.zero 5 6 (by decide), F.zero 5 1 (by decide), sub_self]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hY : 0 < Yf x 5 2 * (B025 x * o5_of x - delta012 x) := by
    rw [hN1V] at hf1; exact (mul_pos_iff.mp hf1).resolve_right (fun ⟨h, _⟩ => by linarith) |>.2
  have _hX : 0 < Yf x 5 2 * (A025 x * o5_of x + delta012 x) := by
    rw [hN5V] at hf5; exact (mul_pos_iff.mp hf5).resolve_right (fun ⟨h, _⟩ => by linarith) |>.2
  have ev44 := fac_eval_Yf F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev44
  have hf42 : b * ⟪F.N 4, x 2 - x 1⟫ = (1 - a - c) * (-F.f 4 (x 1)) := by
    rw [F.inner_sub]; dsimp only [a, b, c]; linear_combination -ev44
  have ev73 := fac_eval_Yf F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev73
  have hf70 : p * ⟪F.N 7, x 0 - x 1⟫ = (1 - q - r) * (-F.f 7 (x 1)) := by
    rw [F.inner_sub]; dsimp only [p, q, r]; linear_combination -ev73
  have ev84 := fac_eval_Yf F 8 4
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at ev84
  have hev84 : a * (-F.f 8 (x 0)) + b * (-F.f 8 (x 2)) = (a + b + c - 1) * (-F.f 8 (x 1)) := by
    dsimp only [a, b, c]; linear_combination ev84
  have ev83 := fac_eval_Yf F 8 3
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at ev83
  have hev83 : p * (-F.f 8 (x 0)) + q * (-F.f 8 (x 2)) = (p + q + r - 1) * (-F.f 8 (x 1)) := by
    dsimp only [p, q, r]; linear_combination ev83
  have hN4V : b * ⟪F.N 4, V025 x⟫ = (-F.f 4 (x 1)) *
      (b * (-(Yf x 5 2 * (A025 x * o5_of x + delta012 x))) +
       (1 - a - c) * (-(Yf x 5 2 * (B025 x * o5_of x - delta012 x))) +
       b * (-(Yf x 5 2 * (A025 x + B025 x)))) := by
    rw [V025, emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 4 0 1, F.zero 4 0 (by decide), zero_sub,
      F.inner_sub 4 6 1, F.zero 4 6 (by decide), zero_sub]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (-(Yf x 5 2 * (B025 x * o5_of x - delta012 x))) * hf42
  have hN7V : p * ⟪F.N 7, V025 x⟫ = (-F.f 7 (x 1)) *
      ((1 - q - r) * (-(Yf x 5 2 * (A025 x * o5_of x + delta012 x))) +
       p * (-(Yf x 5 2 * (B025 x * o5_of x - delta012 x))) +
       p * (-(Yf x 5 2 * (A025 x + B025 x)))) := by
    rw [V025, emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 7 2 1, F.zero 7 2 (by decide), zero_sub,
      F.inner_sub 7 6 1, F.zero 7 6 (by decide), zero_sub]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (-(Yf x 5 2 * (A025 x * o5_of x + delta012 x))) * hf70
  have hN8V : ⟪F.N 8, V025 x⟫ =
      (-(Yf x 5 2 * (A025 x * o5_of x + delta012 x))) * ((-F.f 8 (x 1)) - (-F.f 8 (x 0))) +
      (-(Yf x 5 2 * (B025 x * o5_of x - delta012 x))) * ((-F.f 8 (x 1)) - (-F.f 8 (x 2))) +
      (-(Yf x 5 2 * (A025 x + B025 x))) * (-F.f 8 (x 1)) := by
    rw [V025, emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 8 0 1, F.inner_sub 8 2 1, F.inner_sub 8 6 1, F.zero 8 6 (by decide), zero_sub]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hid48 : (-F.f 4 (x 1)) * (b * ⟪F.N 8, V025 x⟫) - (-F.f 8 (x 1)) * (b * ⟪F.N 4, V025 x⟫) =
      (-F.f 4 (x 1)) * (-F.f 8 (x 0)) *
        (b * (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) -
         a * (Yf x 5 2 * (B025 x * o5_of x - delta012 x))) := by
    rw [hN8V, hN4V]; linear_combination (-F.f 4 (x 1)) * (Yf x 5 2 * (B025 x * o5_of x - delta012 x)) * hev84
  have hid78 : (-F.f 7 (x 1)) * (p * ⟪F.N 8, V025 x⟫) - (-F.f 8 (x 1)) * (p * ⟪F.N 7, V025 x⟫) =
      (-F.f 7 (x 1)) * (-F.f 8 (x 2)) *
        (p * (Yf x 5 2 * (B025 x * o5_of x - delta012 x)) -
         q * (Yf x 5 2 * (A025 x * o5_of x + delta012 x))) := by
    rw [hN8V, hN7V]; linear_combination (-F.f 7 (x 1)) * (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) * hev83
  have haY_le_bX : a * (Yf x 5 2 * (B025 x * o5_of x - delta012 x)) ≤
      b * (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) := by
    have t1 : 0 ≤ (-F.f 4 (x 1)) * (b * ⟪F.N 8, V025 x⟫) :=
      mul_nonneg h4_1.le (mul_nonneg H.p41.le hf8)
    have t2 : (-F.f 8 (x 1)) * (b * ⟪F.N 4, V025 x⟫) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h8_1.le (mul_nonpos_of_nonneg_of_nonpos H.p41.le hf4)
    have h1 : 0 ≤ (-F.f 4 (x 1)) * (b * ⟪F.N 8, V025 x⟫) - (-F.f 8 (x 1)) * (b * ⟪F.N 4, V025 x⟫) :=
      by linarith only [t1, t2]
    rw [hid48] at h1
    by_contra hlt; push Not at hlt
    have hneg : (-F.f 4 (x 1)) * (-F.f 8 (x 0)) *
        (b * (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) -
         a * (Yf x 5 2 * (B025 x * o5_of x - delta012 x))) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos h4_1 h8_0) (sub_neg.mpr hlt)
    linarith only [h1, hneg]
  have hqX_le_pY : q * (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) ≤
      p * (Yf x 5 2 * (B025 x * o5_of x - delta012 x)) := by
    have t1 : 0 ≤ (-F.f 7 (x 1)) * (p * ⟪F.N 8, V025 x⟫) :=
      mul_nonneg h7_1.le (mul_nonneg H.p30.le hf8)
    have t2 : (-F.f 8 (x 1)) * (p * ⟪F.N 7, V025 x⟫) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h8_1.le (mul_nonpos_of_nonneg_of_nonpos H.p30.le hf7)
    have h1 : 0 ≤ (-F.f 7 (x 1)) * (p * ⟪F.N 8, V025 x⟫) - (-F.f 8 (x 1)) * (p * ⟪F.N 7, V025 x⟫) :=
      by linarith only [t1, t2]
    rw [hid78] at h1
    by_contra hlt; push Not at hlt
    have hneg : (-F.f 7 (x 1)) * (-F.f 8 (x 2)) *
        (p * (Yf x 5 2 * (B025 x * o5_of x - delta012 x)) -
         q * (Yf x 5 2 * (A025 x * o5_of x + delta012 x))) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos h7_1 h8_2) (sub_neg.mpr hlt)
    linarith only [h1, hneg]
  have hm1 : q * (a * (Yf x 5 2 * (B025 x * o5_of x - delta012 x))) ≤
      q * (b * (Yf x 5 2 * (A025 x * o5_of x + delta012 x))) :=
    mul_le_mul_of_nonneg_left haY_le_bX H.p31.le
  have hm2 : b * (q * (Yf x 5 2 * (A025 x * o5_of x + delta012 x))) ≤
      b * (p * (Yf x 5 2 * (B025 x * o5_of x - delta012 x))) :=
    mul_le_mul_of_nonneg_left hqX_le_pY H.p41.le
  have hqa_le_bp : q * a * (Yf x 5 2 * (B025 x * o5_of x - delta012 x)) ≤
      b * p * (Yf x 5 2 * (B025 x * o5_of x - delta012 x)) := by linarith only [hm1, hm2]
  have hpos : 0 < (q * a - b * p) * (Yf x 5 2 * (B025 x * o5_of x - delta012 x)) := mul_pos hqa_bp hY
  linarith only [hqa_le_bp, hpos]

/-- **A314 `I4` certificate for `LC025_02`**: kills `(U, U, D, U, D)` (`0345 ≥ 0, 235 ≤ 0, 236 > 0, 346 ≤ 0`). -/
private theorem i4_025_contra {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hf7 : 0 < ⟪F.N 7, V025 x⟫) (hf3 : 0 ≤ ⟪F.N 3, V025 x⟫)
    (hf6 : ⟪F.N 6, V025 x⟫ ≤ 0) (hf8 : ⟪F.N 8, V025 x⟫ ≤ 0) : False := by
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
  have hWV : ⟪W, V025 x⟫ = 0 := by rw [hW_zero, inner_zero_left]
  simp only [W, inner_sub_left, inner_add_left, real_inner_smul_left] at hWV
  nlinarith

/-- **17th mask `(U, U, U, U, D)`**: contradicts `¬ FacetCellF F` at facet `8 (346)`. -/
private theorem m31_025_contra {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hFC : ¬ FacetCellF F)
    (hf0 : 0 < ⟪F.N 0, V025 x⟫) (hf1 : 0 < ⟪F.N 1, V025 x⟫)
    (hf2 : ⟪F.N 2, V025 x⟫ = 0) (hf3 : 0 < ⟪F.N 3, V025 x⟫)
    (hf4 : 0 < ⟪F.N 4, V025 x⟫) (hf5 : 0 < ⟪F.N 5, V025 x⟫)
    (hf6 : 0 < ⟪F.N 6, V025 x⟫) (hf7 : 0 < ⟪F.N 7, V025 x⟫)
    (hf8 : ⟪F.N 8, V025 x⟫ < 0) : False := by
  apply hFC
  let M : ℝ := 1 + |⟪F.N 0, x 1 - x 0⟫| + |⟪F.N 1, x 1 - x 0⟫| + |⟪F.N 3, x 1 - x 0⟫| +
    |⟪F.N 4, x 1 - x 0⟫| + |⟪F.N 5, x 1 - x 0⟫| + |⟪F.N 6, x 1 - x 0⟫| +
    |⟪F.N 7, x 1 - x 0⟫| + |⟪F.N 8, x 1 - x 0⟫|
  have hM : 0 < M := by positivity
  let mmin : ℝ := min (min (min ⟪F.N 0, V025 x⟫ ⟪F.N 1, V025 x⟫) (min ⟪F.N 3, V025 x⟫ ⟪F.N 4, V025 x⟫))
    (min (min ⟪F.N 5, V025 x⟫ ⟪F.N 6, V025 x⟫) (min ⟪F.N 7, V025 x⟫ (-⟪F.N 8, V025 x⟫)))
  have hmmin : 0 < mmin := by
    simp only [mmin, lt_min_iff]; exact ⟨⟨⟨hf0, hf1⟩, ⟨hf3, hf4⟩⟩, ⟨⟨hf5, hf6⟩, ⟨hf7, neg_pos.mpr hf8⟩⟩⟩
  let ε : ℝ := mmin / (2 * M)
  have hε : 0 < ε := div_pos hmmin (by positivity)
  have h21 : ⟪F.N 2, x 1 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 2 0 (by decide), sub_zero]; exact F.neg 2 1 (by decide)
  refine ⟨8, -V025 x + ε • (x 1 - x 0), ?_, ?_⟩
  · have hle : ε * |⟪F.N 8, x 1 - x 0⟫| ≤ mmin / 2 := by
      have : |⟪F.N 8, x 1 - x 0⟫| ≤ M := by
        dsimp only [M]; linarith [abs_nonneg ⟪F.N 0, x 1 - x 0⟫, abs_nonneg ⟪F.N 1, x 1 - x 0⟫,
          abs_nonneg ⟪F.N 3, x 1 - x 0⟫, abs_nonneg ⟪F.N 4, x 1 - x 0⟫, abs_nonneg ⟪F.N 5, x 1 - x 0⟫,
          abs_nonneg ⟪F.N 6, x 1 - x 0⟫, abs_nonneg ⟪F.N 7, x 1 - x 0⟫]
      calc ε * |⟪F.N 8, x 1 - x 0⟫| ≤ ε * M := mul_le_mul_of_nonneg_left this hε.le
        _ = mmin / 2 := by dsimp only [ε]; field_simp [hM.ne']
    have hmle : mmin ≤ -⟪F.N 8, V025 x⟫ := by
      simp only [mmin]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    rw [inner_add_right, inner_neg_right, real_inner_smul_right]
    linarith [neg_le_abs ⟪F.N 8, x 1 - x 0⟫, mul_le_mul_of_nonneg_left (neg_le_abs ⟪F.N 8, x 1 - x 0⟫) hε.le]
  · intro s hs
    have hs8 : s ≠ 8 := fun h => by subst h; exact absurd hs (by decide)
    rw [inner_add_right, inner_neg_right, real_inner_smul_right]
    by_cases hs2 : s = 2
    · subst hs2; rw [hf2, neg_zero, zero_add]; exact mul_neg_of_pos_of_neg hε h21
    · have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 := by
        fin_cases s <;> decide
      have hM_s : |⟪F.N s, x 1 - x 0⟫| ≤ M := by
        rcases hs_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hs2 | exact absurd rfl hs8 |
          (dsimp only [M]; linarith [abs_nonneg ⟪F.N 0, x 1 - x 0⟫, abs_nonneg ⟪F.N 1, x 1 - x 0⟫,
            abs_nonneg ⟪F.N 3, x 1 - x 0⟫, abs_nonneg ⟪F.N 4, x 1 - x 0⟫, abs_nonneg ⟪F.N 5, x 1 - x 0⟫,
            abs_nonneg ⟪F.N 6, x 1 - x 0⟫, abs_nonneg ⟪F.N 7, x 1 - x 0⟫, abs_nonneg ⟪F.N 8, x 1 - x 0⟫])
      have hle : ε * |⟪F.N s, x 1 - x 0⟫| ≤ mmin / 2 := by
        calc ε * |⟪F.N s, x 1 - x 0⟫| ≤ ε * M := mul_le_mul_of_nonneg_left hM_s hε.le
          _ = mmin / 2 := by dsimp only [ε]; field_simp [hM.ne']
      have hmle : mmin ≤ ⟪F.N s, V025 x⟫ := by
        rcases hs_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hs2 | exact absurd rfl hs8 |
          (simp only [mmin]; first
            | exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
            | exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
            | exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
            | exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
            | exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
            | exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
            | exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      linarith [le_abs_self ⟪F.N s, x 1 - x 0⟫, mul_le_mul_of_nonneg_left (le_abs_self ⟪F.N s, x 1 - x 0⟫) hε.le]

/-- **1st mask `(U, U, U, U, U)` (`0-2-5`)**: contradicts `¬ FacetCellF F` at facet `2 (025)`. -/
private theorem r025_facetCell_contra {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hFC : ¬ FacetCellF F)
    (hf0 : 0 < ⟪F.N 0, V025 x⟫) (hf1 : 0 < ⟪F.N 1, V025 x⟫)
    (hf2 : ⟪F.N 2, V025 x⟫ = 0) (hf3 : 0 < ⟪F.N 3, V025 x⟫)
    (hf4 : 0 < ⟪F.N 4, V025 x⟫) (hf5 : 0 < ⟪F.N 5, V025 x⟫)
    (hf6 : 0 < ⟪F.N 6, V025 x⟫) (hf7 : 0 < ⟪F.N 7, V025 x⟫)
    (hf8 : 0 < ⟪F.N 8, V025 x⟫) : False := by
  apply hFC
  let M : ℝ := 1 + |⟪F.N 0, x 0 - x 1⟫| + |⟪F.N 1, x 0 - x 1⟫| + |⟪F.N 3, x 0 - x 1⟫| +
    |⟪F.N 4, x 0 - x 1⟫| + |⟪F.N 5, x 0 - x 1⟫| + |⟪F.N 6, x 0 - x 1⟫| +
    |⟪F.N 7, x 0 - x 1⟫| + |⟪F.N 8, x 0 - x 1⟫|
  have hM : 0 < M := by positivity
  let mmin : ℝ := min (min (min ⟪F.N 0, V025 x⟫ ⟪F.N 1, V025 x⟫) (min ⟪F.N 3, V025 x⟫ ⟪F.N 4, V025 x⟫))
    (min (min ⟪F.N 5, V025 x⟫ ⟪F.N 6, V025 x⟫) (min ⟪F.N 7, V025 x⟫ ⟪F.N 8, V025 x⟫))
  have hmmin : 0 < mmin := by
    simp only [mmin, lt_min_iff]; exact ⟨⟨⟨hf0, hf1⟩, ⟨hf3, hf4⟩⟩, ⟨⟨hf5, hf6⟩, ⟨hf7, hf8⟩⟩⟩
  let ε : ℝ := mmin / (2 * M)
  have hε : 0 < ε := div_pos hmmin (by positivity)
  have h201 : 0 < ⟪F.N 2, x 0 - x 1⟫ := by
    rw [F.inner_sub, F.zero 2 0 (by decide), zero_sub]
    exact neg_pos.mpr (F.neg 2 1 (by decide))
  refine ⟨2, -V025 x + ε • (x 0 - x 1), ?_, ?_⟩
  · rw [inner_add_right, inner_neg_right, real_inner_smul_right, hf2, neg_zero, zero_add]
    exact mul_pos hε h201
  · intro s hs
    have hs2 : s ≠ 2 := fun h => by subst h; exact absurd hs (by decide)
    have hle : ε * |⟪F.N s, x 0 - x 1⟫| ≤ mmin / 2 := by
      have : |⟪F.N s, x 0 - x 1⟫| ≤ M := by
        dsimp only [M]
        rcases (show s = 0 ∨ s = 1 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 by
          fin_cases s <;> simp_all) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          linarith [abs_nonneg ⟪F.N 0, x 0 - x 1⟫, abs_nonneg ⟪F.N 1, x 0 - x 1⟫,
            abs_nonneg ⟪F.N 3, x 0 - x 1⟫, abs_nonneg ⟪F.N 4, x 0 - x 1⟫,
            abs_nonneg ⟪F.N 5, x 0 - x 1⟫, abs_nonneg ⟪F.N 6, x 0 - x 1⟫,
            abs_nonneg ⟪F.N 7, x 0 - x 1⟫, abs_nonneg ⟪F.N 8, x 0 - x 1⟫]
      calc ε * |⟪F.N s, x 0 - x 1⟫| ≤ ε * M := mul_le_mul_of_nonneg_left this hε.le
        _ = mmin / 2 := by dsimp only [ε]; field_simp [hM.ne']
    have hmle : mmin ≤ ⟪F.N s, V025 x⟫ := by
      simp only [mmin]
      rcases (show s = 0 ∨ s = 1 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 by
        fin_cases s <;> simp_all) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
      · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
      · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    rw [inner_add_right, inner_neg_right, real_inner_smul_right]
    linarith [le_abs_self ⟪F.N s, x 0 - x 1⟫, mul_le_mul_of_nonneg_left (le_abs_self ⟪F.N s, x 0 - x 1⟫) hε.le]

private theorem lexAny_of_v025_clauses {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {c : ZMod k → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V025 x⟫)
    (hD_fac : ∀ t ∈ Dn, t ≠ 2 → ⟪F.N t, V025 x⟫ < 0)
    (h2V : ⟪F.N 2, V025 x⟫ = 0)
    (d2 : ℝ³)
    (hLex : ∀ (B : ZMod k) (b' c' d' : ℕ), 0 < b' → b' < c' → c' < d' → d' < k →
      Minimality.GenQuad.LexClause (x (c (B + b'))) (x (c (B + d'))) (x (c B)) (x (c (B + c')))
        (V025 x) (-F.N 2) d2) :
    Gen.LexAny F := by
  have hN2 : F.N 2 ≠ 0 := by
    intro h0; have hsub := F.inner_sub 2 1 0; rw [h0, inner_zero_left] at hsub
    linarith [F.neg 2 1 (by decide), F.zero 2 0 (by decide)]
  refine Minimality.GenQuad.lexAny_of_clauses F hk hc hcyc (V025 x) (-F.N 2) d2
    (fun t ht => Or.inl (hU t ht))
    (fun t ht => by
      by_cases ht2 : t = 2
      · subst ht2
        refine Or.inr ⟨by rw [h2V, neg_zero], Or.inl ?_⟩
        simp only [inner_neg_right, neg_neg]
        exact real_inner_self_pos.mpr hN2
      · exact Or.inl (by linarith [hD_fac t ht ht2]))
    hLex

private theorem lexClause_of_v025_strict {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hD : 0 < Den025 x) {p q r s : Fin 7} (d2 : ℝ³)
    (h : ¬ (h025 x p ≤ h025 x r ∧ h025 x p ≤ h025 x s ∧ h025 x q ≤ h025 x r ∧ h025 x q ≤ h025 x s)) :
    Minimality.GenQuad.LexClause (x p) (x q) (x r) (x s) (V025 x) (-F.N 2) d2 := by
  refine Minimality.GenQuad.lexClause_of_notM ?_
  intro ⟨h1, h2, h3, h4⟩
  apply h
  have hle : ∀ a b, ⟪x a, V025 x⟫ ≤ ⟪x b, V025 x⟫ → h025 x a ≤ h025 x b := by
    intro a b hab
    have hsub : ⟪x a - x 5, V025 x⟫ ≤ ⟪x b - x 5, V025 x⟫ := by
      rw [inner_sub_left, inner_sub_left]; linarith
    exact div_le_div_of_nonneg_right hsub hD.le
  exact ⟨hle _ _ h1, hle _ _ h2, hle _ _ h3, hle _ _ h4⟩

private theorem lexLt3_0_2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Minimality.LexCell.LexLt3 (⟪x 2, V025 x⟫, ⟪x 2, -F.N 2⟫, ⟪x 2, x 0 - x 2⟫)
               (⟪x 0, V025 x⟫, ⟪x 0, -F.N 2⟫, ⟪x 0, x 0 - x 2⟫) := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h20 : x 0 - x 2 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hx h) (by decide))
  refine Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩
  · have := v025_perp_20 F; rw [inner_sub_left] at this; linarith
  · have hsub : ⟪x 2 - x 0, -F.N 2⟫ = 0 := by
      rw [real_inner_comm, inner_neg_left, F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide), sub_self, neg_zero]
    rw [inner_sub_left] at hsub; linarith
  · have := real_inner_self_pos.mpr h20
    rw [inner_sub_left] at this; linarith

private theorem lexLt3_2_0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Minimality.LexCell.LexLt3 (⟪x 0, V025 x⟫, ⟪x 0, -F.N 2⟫, ⟪x 0, x 2 - x 0⟫)
               (⟪x 2, V025 x⟫, ⟪x 2, -F.N 2⟫, ⟪x 2, x 2 - x 0⟫) := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h20 : x 2 - x 0 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hx h) (by decide))
  refine Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩
  · have := v025_perp_20 F; rw [inner_sub_left] at this; linarith
  · have hsub : ⟪x 2 - x 0, -F.N 2⟫ = 0 := by
      rw [real_inner_comm, inner_neg_left, F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide), sub_self, neg_zero]
    rw [inner_sub_left] at hsub; linarith
  · have := real_inner_self_pos.mpr h20
    rw [inner_sub_left] at this; linarith

/-! ### 4. `LC025Tie`, `LC025Fail`, `G0c_lc025_or_fail`, and `G0c_lc046_or_fail` -/

def LC025Tie (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 3, V025 x⟫ = 0 ∨ ⟪F.N 4, V025 x⟫ = 0 ∨ ⟪F.N 6, V025 x⟫ = 0 ∨
  ⟪F.N 7, V025 x⟫ = 0 ∨ ⟪F.N 8, V025 x⟫ = 0 ∨
  ∃ i ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), ∃ j ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)),
    i ≠ j ∧ h025 x i = h025 x j

def LC025Fail (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  let h := h025 x
  let V := V025 x
  -- #8: 0-2-5-3-6 (D,D,U,U,D)
  (⟪F.N 3, V⟫ < 0 ∧ ⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ 0 < ⟪F.N 7, V⟫ ∧ ⟪F.N 8, V⟫ < 0 ∧
    AltQuad025 (h 2) (h 5) (h 3) (h 6)) ∨
  -- #9: 0-2-6-3-5 (U,U,D,D,U)
  (0 < ⟪F.N 3, V⟫ ∧ 0 < ⟪F.N 4, V⟫ ∧ ⟪F.N 6, V⟫ < 0 ∧ ⟪F.N 7, V⟫ < 0 ∧ 0 < ⟪F.N 8, V⟫ ∧
    AltQuad025 (h 2) (h 6) (h 3) (h 5)) ∨
  -- #10: 0-2-3-4-6 (D,D,D,U,U)
  (⟪F.N 3, V⟫ < 0 ∧ ⟪F.N 4, V⟫ < 0 ∧ ⟪F.N 6, V⟫ < 0 ∧ 0 < ⟪F.N 7, V⟫ ∧ 0 < ⟪F.N 8, V⟫ ∧
    AltQuad025 (h 2) (h 3) (h 4) (h 6)) ∨
  -- #11: 0-2-6-3-4 (D,U,D,D,U)
  (⟪F.N 3, V⟫ < 0 ∧ 0 < ⟪F.N 4, V⟫ ∧ ⟪F.N 6, V⟫ < 0 ∧ ⟪F.N 7, V⟫ < 0 ∧ 0 < ⟪F.N 8, V⟫ ∧
    AltQuad025 (h 2) (h 6) (h 3) (h 4)) ∨
  -- #12: 0-2-3-6-4 (D,U,D,U,D)
  (⟪F.N 3, V⟫ < 0 ∧ 0 < ⟪F.N 4, V⟫ ∧ ⟪F.N 6, V⟫ < 0 ∧ 0 < ⟪F.N 7, V⟫ ∧ ⟪F.N 8, V⟫ < 0 ∧
    AltQuad025 (h 2) (h 3) (h 6) (h 4)) ∨
  -- #13: 0-2-5-3-4-6 (D,D,U,U,U)
  (⟪F.N 3, V⟫ < 0 ∧ ⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ 0 < ⟪F.N 7, V⟫ ∧ 0 < ⟪F.N 8, V⟫ ∧
    (AltQuad025 (h 2) (h 5) (h 3) (h 6) ∨ AltQuad025 (h 2) (h 3) (h 4) (h 6) ∨
     AltQuad025 (h 2) (h 5) (h 4) (h 6) ∨ AltQuad025 (h 5) (h 3) (h 4) (h 6) ∨
     AltQuad025 (h 2) (h 5) (h 3) (h 4))) ∨
  -- #14: 0-2-6-4-3-5 (U,U,D,D,D)
  (0 < ⟪F.N 3, V⟫ ∧ 0 < ⟪F.N 4, V⟫ ∧ ⟪F.N 6, V⟫ < 0 ∧ ⟪F.N 7, V⟫ < 0 ∧ ⟪F.N 8, V⟫ < 0 ∧
    (AltQuad025 (h 2) (h 6) (h 4) (h 5) ∨ AltQuad025 (h 2) (h 4) (h 3) (h 5) ∨
     AltQuad025 (h 2) (h 6) (h 3) (h 5) ∨ AltQuad025 (h 6) (h 4) (h 3) (h 5) ∨
     AltQuad025 (h 2) (h 6) (h 4) (h 3))) ∨
  -- #15: 0-2-5-3-6-4 (D,U,U,U,D)
  (⟪F.N 3, V⟫ < 0 ∧ 0 < ⟪F.N 4, V⟫ ∧ 0 < ⟪F.N 6, V⟫ ∧ 0 < ⟪F.N 7, V⟫ ∧ ⟪F.N 8, V⟫ < 0 ∧
    (AltQuad025 (h 2) (h 5) (h 3) (h 6) ∨ AltQuad025 (h 2) (h 3) (h 6) (h 4) ∨
     AltQuad025 (h 2) (h 5) (h 6) (h 4) ∨ AltQuad025 (h 5) (h 3) (h 6) (h 4) ∨
     AltQuad025 (h 2) (h 5) (h 3) (h 4))) ∨
  -- #7: 0-2-5-3-4 (D,U,U,U,U)
  (⟪F.N 3, V⟫ < 0 ∧ 0 < ⟪F.N 4, V⟫ ∧ 0 < ⟪F.N 6, V⟫ ∧ 0 < ⟪F.N 7, V⟫ ∧ 0 < ⟪F.N 8, V⟫ ∧
    AltQuad025 (h 2) (h 5) (h 3) (h 4))

private theorem skipAt3_inj_025 {x : Fin 7 → ℝ³}
    {c : ZMod 4 → Fin 7} (h12 : h025 x (c 1) ≠ h025 x (c 2))
    (h13 : h025 x (c 1) ≠ h025 x (c 3)) (h23 : h025 x (c 2) ≠ h025 x (c 3)) :
    Function.Injective (skipAt (fun i => h025 x (c i)) 0) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    simp [skipAt, Fin.succAbove] at hij
    first | exact h12 hij | exact h12 hij.symm | exact h13 hij | exact h13 hij.symm
          | exact h23 hij | exact h23 hij.symm

private theorem skipAt4_inj_025 {x : Fin 7 → ℝ³}
    {c : ZMod 5 → Fin 7}
    (h12 : h025 x (c 1) ≠ h025 x (c 2)) (h13 : h025 x (c 1) ≠ h025 x (c 3))
    (h14 : h025 x (c 1) ≠ h025 x (c 4)) (h23 : h025 x (c 2) ≠ h025 x (c 3))
    (h24 : h025 x (c 2) ≠ h025 x (c 4)) (h34 : h025 x (c 3) ≠ h025 x (c 4)) :
    Function.Injective (skipAt (fun i => h025 x (c i)) 0) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    simp [skipAt, Fin.succAbove] at hij
    first | exact h12 hij | exact h12 hij.symm | exact h13 hij | exact h13 hij.symm
          | exact h14 hij | exact h14 hij.symm | exact h23 hij | exact h23 hij.symm
          | exact h24 hij | exact h24 hij.symm | exact h34 hij | exact h34 hij.symm

private theorem skipAt5_inj_025 {x : Fin 7 → ℝ³}
    {c : ZMod 6 → Fin 7}
    (hne : ∀ a ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)),
      ∀ b ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), a ≠ b → h025 x a ≠ h025 x b)
    (hc : Function.Injective c)
    (hmem : ∀ i : ZMod 6, i ≠ 0 → c i ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7))) :
    Function.Injective (skipAt (fun i => h025 x (c i)) 0) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    simp [skipAt] at hij
    exact hne _ (hmem _ (by decide)) _ (hmem _ (by decide)) (fun h => absurd (hc h) (by decide)) hij

private theorem run3_025 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hD : 0 < Den025 x) (hN0 : 0 < ⟪F.N 0, V025 x⟫) (hN2 : ⟪F.N 2, V025 x⟫ = 0)
    (hLT : ¬ LCTriAny F)
    (hne : ∀ a ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)),
      ∀ b ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), a ≠ b → h025 x a ≠ h025 x b)
    {c : ZMod 3 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 0) (hc1 : c 1 = 2) (hc_no5 : ∀ i, c i ≠ 5)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V025 x⟫)
    (hD_fac : ∀ t ∈ Dn, t ≠ 2 → ⟪F.N t, V025 x⟫ < 0)
    (h1 : c 1 ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)))
    (h2 : c 2 ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7))) : False := by
  apply hLT
  refine lcTriAny_of_v025_cyc F hD hN0 hN2 (by decide) hc hcyc hc0 hc1 hc_no5 hU hD_fac ?_
  apply isCyclicUnimodal_two
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    simp only [skipAt] at hij
    have hij' : h025 x (c 1) = h025 x (c 2) := by
      have h1_eq : (0 : ZMod 3) + 1 + ↑(Fin.val (0 : Fin 2)) = (1 : ZMod 3) := by decide
      have h2_eq : (0 : ZMod 3) + 1 + ↑(Fin.val (1 : Fin 2)) = (2 : ZMod 3) := by decide
      try rw [h1_eq] at hij
      try rw [h2_eq] at hij
      first | exact hij | exact hij.symm
    exact hne _ h1 _ h2 (fun h => absurd (hc h) (by decide)) hij'

private theorem run4_025 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hD : 0 < Den025 x) (hN2 : ⟪F.N 2, V025 x⟫ = 0)
    (hL : ¬ Gen.LexAny F)
    (hne : ∀ a ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)),
      ∀ b ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), a ≠ b → h025 x a ≠ h025 x b)
    {c : ZMod 4 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 0) (hc1 : c 1 = 2)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V025 x⟫)
    (hD_fac : ∀ t ∈ Dn, t ≠ 2 → ⟪F.N t, V025 x⟫ < 0)
    (hmem : ∀ i : ZMod 4, i ≠ 0 → c i ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7))) : False := by
  apply hL
  have h502 := h025_502 F hD.ne'
  have hne2 : h025 x (c 2) ≠ 1 := by
    rw [← h502.2.2]; exact hne _ (hmem 2 (by decide)) _ (by decide) (fun h => absurd (hc (h.trans hc1.symm)) (by decide))
  rcases lt_or_gt_of_ne hne2 with h2lt | h2gt
  · refine lexAny_of_v025_clauses (by decide) F hc hcyc hU hD_fac hN2 (x 0 - x 2) ?_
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
    · refine lexClause_of_v025_strict F hD _ ?_
      rintro ⟨h1, h2, h3, h4⟩; simp only [hc0, hc1, h502.2.1, h502.2.2] at h1 h2 h3 h4; linarith
    · exact Or.inr (Or.inr (Or.inl (by simpa [hc0, hc1] using lexLt3_0_2 F)))
    · refine lexClause_of_v025_strict F hD _ ?_
      rintro ⟨h1, h2, h3, h4⟩; simp only [hc0, hc1, h502.2.1, h502.2.2] at h1 h2 h3 h4; linarith
    · exact Or.inr (Or.inl (by simpa [hc0, hc1] using lexLt3_0_2 F))
  · refine lexAny_of_v025_clauses (by decide) F hc hcyc hU hD_fac hN2 (x 2 - x 0) ?_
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
    · exact Or.inl (by simpa [hc0, hc1] using lexLt3_2_0 F)
    · refine lexClause_of_v025_strict F hD _ ?_
      rintro ⟨h1, h2, h3, h4⟩; simp only [hc0, hc1, h502.2.1, h502.2.2] at h1 h2 h3 h4; linarith
    · exact Or.inr (Or.inr (Or.inr (by simpa [hc0, hc1] using lexLt3_2_0 F)))
    · refine lexClause_of_v025_strict F hD _ ?_
      rintro ⟨h1, h2, h3, h4⟩; simp only [hc0, hc1, h502.2.1, h502.2.2] at h1 h2 h3 h4; linarith

private theorem altQuad025_rot {a b c d : ℝ} (h : AltQuad025 a b c d) : AltQuad025 b c d a := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inr ⟨h2, h3, h4, h1⟩
  · exact Or.inl ⟨h2, h3, h4, h1⟩

private theorem lexClause_of_quad025_ne {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hD : 0 < Den025 x) {p q r s : Fin 7} (d2 : ℝ³)
    (hpr : h025 x p ≠ h025 x r) (hps : h025 x p ≠ h025 x s)
    (hqr : h025 x q ≠ h025 x r) (hqs : h025 x q ≠ h025 x s)
    (hno : ¬ AltQuad025 (h025 x r) (h025 x p) (h025 x s) (h025 x q)) :
    Minimality.GenQuad.LexClause (x p) (x q) (x r) (x s) (V025 x) (-F.N 2) d2 := by
  refine lexClause_of_v025_strict F hD d2 ?_
  rintro ⟨h1, h2, h3, h4⟩
  exact hno (Or.inr ⟨lt_of_le_of_ne h1 hpr, lt_of_le_of_ne h2 hps, lt_of_le_of_ne h4 hqs, lt_of_le_of_ne h3 hqr⟩)

private theorem run5_025 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hD : 0 < Den025 x) (hN2 : ⟪F.N 2, V025 x⟫ = 0)
    (hL : ¬ Gen.LexAny F)
    (hne : ∀ a ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)),
      ∀ b ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), a ≠ b → h025 x a ≠ h025 x b)
    {c : ZMod 5 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 0) (hc1 : c 1 = 2)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V025 x⟫)
    (hD_fac : ∀ t ∈ Dn, t ≠ 2 → ⟪F.N t, V025 x⟫ < 0)
    (hmem : ∀ i : ZMod 5, i ≠ 0 → c i ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)))
    (hno : ¬ AltQuad025 (h025 x (c 1)) (h025 x (c 2)) (h025 x (c 3)) (h025 x (c 4))) : False := by
  apply hL
  have h502 := h025_502 F hD.ne'
  have hne2 : h025 x (c 2) ≠ 1 := by
    rw [← h502.2.2]; exact hne _ (hmem 2 (by decide)) _ (by decide) (fun h => absurd (hc (h.trans hc1.symm)) (by decide))
  have hne_i : ∀ i j : ZMod 5, i ≠ 0 → j ≠ 0 → i ≠ j → h025 x (c i) ≠ h025 x (c j) :=
    fun i j hi hj hij => hne _ (hmem i hi) _ (hmem j hj) (fun h => hij (hc h))
  have h12 : 1 ≠ h025 x (c 2) := hne2.symm
  have h13 : 1 ≠ h025 x (c 3) := by rw [← h502.2.2, ← hc1]; exact hne_i 1 3 (by decide) (by decide) (by decide)
  have h14 : 1 ≠ h025 x (c 4) := by rw [← h502.2.2, ← hc1]; exact hne_i 1 4 (by decide) (by decide) (by decide)
  have h23 : h025 x (c 2) ≠ h025 x (c 3) := hne_i 2 3 (by decide) (by decide) (by decide)
  have h24 : h025 x (c 2) ≠ h025 x (c 4) := hne_i 2 4 (by decide) (by decide) (by decide)
  have h34 : h025 x (c 3) ≠ h025 x (c 4) := hne_i 3 4 (by decide) (by decide) (by decide)
  have hlt02 : Minimality.LexCell.LexLt3
      (⟪x (c 1), V025 x⟫, ⟪x (c 1), -F.N 2⟫, ⟪x (c 1), x 0 - x 2⟫)
      (⟪x (c 0), V025 x⟫, ⟪x (c 0), -F.N 2⟫, ⟪x (c 0), x 0 - x 2⟫) := by
    rw [hc0, hc1]; exact lexLt3_0_2 F
  have hlt20 : Minimality.LexCell.LexLt3
      (⟪x (c 0), V025 x⟫, ⟪x (c 0), -F.N 2⟫, ⟪x (c 0), x 2 - x 0⟫)
      (⟪x (c 1), V025 x⟫, ⟪x (c 1), -F.N 2⟫, ⟪x (c 1), x 2 - x 0⟫) := by
    rw [hc0, hc1]; exact lexLt3_2_0 F
  rcases lt_or_gt_of_ne hne2 with h2lt | h2gt
  · refine lexAny_of_v025_clauses (by decide) F hc hcyc hU hD_fac hN2 (x 0 - x 2) ?_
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
       | exact Or.inl hlt02
       | exact Or.inr (Or.inl hlt02)
       | exact Or.inr (Or.inr (Or.inl hlt02))
       | exact Or.inr (Or.inr (Or.inr hlt02))
       | (refine lexClause_of_v025_strict F hD _ ?_
          rintro ⟨h1, h2, h3, h4⟩; simp only [hc0, hc1, h502.2.1, h502.2.2] at h1 h2 h3 h4 hno
          first
          | linarith
          | exact hno (Or.inr ⟨
              lt_of_le_of_ne (by linarith) (by first | exact h12 | exact h12.symm | exact h13 | exact h13.symm | exact h14 | exact h14.symm | exact h23 | exact h23.symm | exact h24 | exact h24.symm | exact h34 | exact h34.symm),
              lt_of_le_of_ne (by linarith) (by first | exact h12 | exact h12.symm | exact h13 | exact h13.symm | exact h14 | exact h14.symm | exact h23 | exact h23.symm | exact h24 | exact h24.symm | exact h34 | exact h34.symm),
              lt_of_le_of_ne (by linarith) (by first | exact h12 | exact h12.symm | exact h13 | exact h13.symm | exact h14 | exact h14.symm | exact h23 | exact h23.symm | exact h24 | exact h24.symm | exact h34 | exact h34.symm),
              lt_of_le_of_ne (by linarith) (by first | exact h12 | exact h12.symm | exact h13 | exact h13.symm | exact h14 | exact h14.symm | exact h23 | exact h23.symm | exact h24 | exact h24.symm | exact h34 | exact h34.symm)⟩)))
  · refine lexAny_of_v025_clauses (by decide) F hc hcyc hU hD_fac hN2 (x 2 - x 0) ?_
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
       | exact Or.inl hlt20
       | exact Or.inr (Or.inl hlt20)
       | exact Or.inr (Or.inr (Or.inl hlt20))
       | exact Or.inr (Or.inr (Or.inr hlt20))
       | (refine lexClause_of_v025_strict F hD _ ?_
          rintro ⟨h1, h2, h3, h4⟩; simp only [hc0, hc1, h502.2.1, h502.2.2] at h1 h2 h3 h4 hno
          first
          | linarith
          | exact hno (Or.inl ⟨
              lt_of_le_of_ne (by linarith) (by first | exact h12 | exact h12.symm | exact h13 | exact h13.symm | exact h14 | exact h14.symm | exact h23 | exact h23.symm | exact h24 | exact h24.symm | exact h34 | exact h34.symm),
              lt_of_le_of_ne (by linarith) (by first | exact h12 | exact h12.symm | exact h13 | exact h13.symm | exact h14 | exact h14.symm | exact h23 | exact h23.symm | exact h24 | exact h24.symm | exact h34 | exact h34.symm),
              lt_of_le_of_ne (by linarith) (by first | exact h12 | exact h12.symm | exact h13 | exact h13.symm | exact h14 | exact h14.symm | exact h23 | exact h23.symm | exact h24 | exact h24.symm | exact h34 | exact h34.symm),
              lt_of_le_of_ne (by linarith) (by first | exact h12 | exact h12.symm | exact h13 | exact h13.symm | exact h14 | exact h14.symm | exact h23 | exact h23.symm | exact h24 | exact h24.symm | exact h34 | exact h34.symm)⟩)))

set_option maxHeartbeats 800000 in
private theorem run6_025_lt {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hD : 0 < Den025 x) (hN2 : ⟪F.N 2, V025 x⟫ = 0)
    (hL : ¬ Gen.LexAny F)
    {c : ZMod 6 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 0) (hc1 : c 1 = 2)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V025 x⟫)
    (hD_fac : ∀ t ∈ Dn, t ≠ 2 → ⟪F.N t, V025 x⟫ < 0)
    (h12 : 1 ≠ h025 x (c 2)) (h13 : 1 ≠ h025 x (c 3)) (h14 : 1 ≠ h025 x (c 4)) (h15 : 1 ≠ h025 x (c 5))
    (h23 : h025 x (c 2) ≠ h025 x (c 3)) (h24 : h025 x (c 2) ≠ h025 x (c 4)) (h25 : h025 x (c 2) ≠ h025 x (c 5))
    (h34 : h025 x (c 3) ≠ h025 x (c 4)) (h35 : h025 x (c 3) ≠ h025 x (c 5)) (h45 : h025 x (c 4) ≠ h025 x (c 5))
    (h2lt : h025 x (c 2) < 1)
    (h1234 : ¬ AltQuad025 (h025 x (c 1)) (h025 x (c 2)) (h025 x (c 3)) (h025 x (c 4)))
    (h1235 : ¬ AltQuad025 (h025 x (c 1)) (h025 x (c 2)) (h025 x (c 3)) (h025 x (c 5)))
    (h1245 : ¬ AltQuad025 (h025 x (c 1)) (h025 x (c 2)) (h025 x (c 4)) (h025 x (c 5)))
    (h1345 : ¬ AltQuad025 (h025 x (c 1)) (h025 x (c 3)) (h025 x (c 4)) (h025 x (c 5)))
    (h2345 : ¬ AltQuad025 (h025 x (c 2)) (h025 x (c 3)) (h025 x (c 4)) (h025 x (c 5))) : False := by
  apply hL
  have h502 := h025_502 F hD.ne'
  have hlt02 : Minimality.LexCell.LexLt3
      (⟪x (c 1), V025 x⟫, ⟪x (c 1), -F.N 2⟫, ⟪x (c 1), x 0 - x 2⟫)
      (⟪x (c 0), V025 x⟫, ⟪x (c 0), -F.N 2⟫, ⟪x (c 0), x 0 - x 2⟫) := by
    rw [hc0, hc1]; exact lexLt3_0_2 F
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm; have h51 := h15.symm
  have h32 := h23.symm; have h42 := h24.symm; have h52 := h25.symm
  have h43 := h34.symm; have h53 := h35.symm; have h54 := h45.symm
  refine lexAny_of_v025_clauses (by decide) F hc hcyc hU hD_fac hN2 (x 0 - x 2) ?_
  intro B b' c' d' hb hc' hd hdk
  have hb_ub : b' ≤ 5 := by omega
  have hc_lb : 2 ≤ c' := by omega
  have hc_ub : c' ≤ 5 := by omega
  have hd_lb : 3 ≤ d' := by omega
  have hd_ub : d' ≤ 5 := by omega
  rcases (show B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 ∨ B = 5 by fin_cases B <;> tauto) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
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
     | exact Or.inl hlt02
     | exact Or.inr (Or.inl hlt02)
     | exact Or.inr (Or.inr (Or.inl hlt02))
     | exact Or.inr (Or.inr (Or.inr hlt02))
     | (refine lexClause_of_v025_strict F hD _ ?_
        rintro ⟨h1, h2, h3, h4⟩
        simp only [hc0, hc1, h502.2.1, h502.2.2] at h1 h2 h3 h4 h1234 h1235 h1245 h1345 h2345
        first
        | linarith
        | exact h1234 (Or.inr ⟨by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption)⟩)
        | exact h1235 (Or.inr ⟨by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption)⟩)
        | exact h1245 (Or.inr ⟨by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption), by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact h2lt.trans_le (by assumption)⟩)
        | exact h1345 (Or.inr ⟨lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption)⟩)
        | exact h1345 (Or.inl ⟨lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption)⟩)
        | exact h2345 (Or.inr ⟨lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption)⟩)
        | exact h2345 (Or.inl ⟨lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption)⟩)))

set_option maxHeartbeats 800000 in
private theorem run6_025_gt {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hD : 0 < Den025 x) (hN2 : ⟪F.N 2, V025 x⟫ = 0)
    (hL : ¬ Gen.LexAny F)
    {c : ZMod 6 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 0) (hc1 : c 1 = 2)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V025 x⟫)
    (hD_fac : ∀ t ∈ Dn, t ≠ 2 → ⟪F.N t, V025 x⟫ < 0)
    (h12 : 1 ≠ h025 x (c 2)) (h13 : 1 ≠ h025 x (c 3)) (h14 : 1 ≠ h025 x (c 4)) (h15 : 1 ≠ h025 x (c 5))
    (h23 : h025 x (c 2) ≠ h025 x (c 3)) (h24 : h025 x (c 2) ≠ h025 x (c 4)) (h25 : h025 x (c 2) ≠ h025 x (c 5))
    (h34 : h025 x (c 3) ≠ h025 x (c 4)) (h35 : h025 x (c 3) ≠ h025 x (c 5)) (h45 : h025 x (c 4) ≠ h025 x (c 5))
    (h2gt : 1 < h025 x (c 2))
    (h1234 : ¬ AltQuad025 (h025 x (c 1)) (h025 x (c 2)) (h025 x (c 3)) (h025 x (c 4)))
    (h1235 : ¬ AltQuad025 (h025 x (c 1)) (h025 x (c 2)) (h025 x (c 3)) (h025 x (c 5)))
    (h1245 : ¬ AltQuad025 (h025 x (c 1)) (h025 x (c 2)) (h025 x (c 4)) (h025 x (c 5)))
    (h1345 : ¬ AltQuad025 (h025 x (c 1)) (h025 x (c 3)) (h025 x (c 4)) (h025 x (c 5)))
    (h2345 : ¬ AltQuad025 (h025 x (c 2)) (h025 x (c 3)) (h025 x (c 4)) (h025 x (c 5))) : False := by
  apply hL
  have h502 := h025_502 F hD.ne'
  have hlt20 : Minimality.LexCell.LexLt3
      (⟪x (c 0), V025 x⟫, ⟪x (c 0), -F.N 2⟫, ⟪x (c 0), x 2 - x 0⟫)
      (⟪x (c 1), V025 x⟫, ⟪x (c 1), -F.N 2⟫, ⟪x (c 1), x 2 - x 0⟫) := by
    rw [hc0, hc1]; exact lexLt3_2_0 F
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm; have h51 := h15.symm
  have h32 := h23.symm; have h42 := h24.symm; have h52 := h25.symm
  have h43 := h34.symm; have h53 := h35.symm; have h54 := h45.symm
  refine lexAny_of_v025_clauses (by decide) F hc hcyc hU hD_fac hN2 (x 2 - x 0) ?_
  intro B b' c' d' hb hc' hd hdk
  have hb_ub : b' ≤ 5 := by omega
  have hc_lb : 2 ≤ c' := by omega
  have hc_ub : c' ≤ 5 := by omega
  have hd_lb : 3 ≤ d' := by omega
  have hd_ub : d' ≤ 5 := by omega
  rcases (show B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 ∨ B = 5 by fin_cases B <;> tauto) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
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
     | exact Or.inl hlt20
     | exact Or.inr (Or.inl hlt20)
     | exact Or.inr (Or.inr (Or.inl hlt20))
     | exact Or.inr (Or.inr (Or.inr hlt20))
     | (refine lexClause_of_v025_strict F hD _ ?_
        rintro ⟨h1, h2, h3, h4⟩
        simp only [hc0, hc1, h502.2.1, h502.2.2] at h1 h2 h3 h4 h1234 h1235 h1245 h1345 h2345
        first
        | linarith
        | exact h1234 (Or.inl ⟨by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt⟩)
        | exact h1235 (Or.inl ⟨by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt⟩)
        | exact h1245 (Or.inl ⟨by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt, by first | exact lt_of_le_of_ne (by assumption) (by assumption) | exact lt_of_le_of_lt (by assumption) h2gt⟩)
        | exact h1345 (Or.inl ⟨lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption)⟩)
        | exact h1345 (Or.inr ⟨lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption)⟩)
        | exact h2345 (Or.inl ⟨lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption)⟩)
        | exact h2345 (Or.inr ⟨lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption), lt_of_le_of_ne (by assumption) (by assumption)⟩)))

private theorem run6_025 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hD : 0 < Den025 x) (hN2 : ⟪F.N 2, V025 x⟫ = 0)
    (hL : ¬ Gen.LexAny F)
    (hne : ∀ a ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)),
      ∀ b ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), a ≠ b → h025 x a ≠ h025 x b)
    {c : ZMod 6 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 0) (hc1 : c 1 = 2)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V025 x⟫)
    (hD_fac : ∀ t ∈ Dn, t ≠ 2 → ⟪F.N t, V025 x⟫ < 0)
    (hmem : ∀ i : ZMod 6, i ≠ 0 → c i ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)))
    (h1234 : ¬ AltQuad025 (h025 x (c 1)) (h025 x (c 2)) (h025 x (c 3)) (h025 x (c 4)))
    (h1235 : ¬ AltQuad025 (h025 x (c 1)) (h025 x (c 2)) (h025 x (c 3)) (h025 x (c 5)))
    (h1245 : ¬ AltQuad025 (h025 x (c 1)) (h025 x (c 2)) (h025 x (c 4)) (h025 x (c 5)))
    (h1345 : ¬ AltQuad025 (h025 x (c 1)) (h025 x (c 3)) (h025 x (c 4)) (h025 x (c 5)))
    (h2345 : ¬ AltQuad025 (h025 x (c 2)) (h025 x (c 3)) (h025 x (c 4)) (h025 x (c 5))) : False := by
  have h502 := h025_502 F hD.ne'
  have hne2 : h025 x (c 2) ≠ 1 := by
    rw [← h502.2.2]; exact hne _ (hmem 2 (by decide)) _ (by decide) (fun h => absurd (hc (h.trans hc1.symm)) (by decide))
  have hne_i : ∀ i j : ZMod 6, i ≠ 0 → j ≠ 0 → i ≠ j → h025 x (c i) ≠ h025 x (c j) :=
    fun i j hi hj hij => hne _ (hmem i hi) _ (hmem j hj) (fun h => hij (hc h))
  have h12 : 1 ≠ h025 x (c 2) := hne2.symm
  have h13 : 1 ≠ h025 x (c 3) := by rw [← h502.2.2, ← hc1]; exact hne_i 1 3 (by decide) (by decide) (by decide)
  have h14 : 1 ≠ h025 x (c 4) := by rw [← h502.2.2, ← hc1]; exact hne_i 1 4 (by decide) (by decide) (by decide)
  have h15 : 1 ≠ h025 x (c 5) := by rw [← h502.2.2, ← hc1]; exact hne_i 1 5 (by decide) (by decide) (by decide)
  have h23 : h025 x (c 2) ≠ h025 x (c 3) := hne_i 2 3 (by decide) (by decide) (by decide)
  have h24 : h025 x (c 2) ≠ h025 x (c 4) := hne_i 2 4 (by decide) (by decide) (by decide)
  have h25 : h025 x (c 2) ≠ h025 x (c 5) := hne_i 2 5 (by decide) (by decide) (by decide)
  have h34 : h025 x (c 3) ≠ h025 x (c 4) := hne_i 3 4 (by decide) (by decide) (by decide)
  have h35 : h025 x (c 3) ≠ h025 x (c 5) := hne_i 3 5 (by decide) (by decide) (by decide)
  have h45 : h025 x (c 4) ≠ h025 x (c 5) := hne_i 4 5 (by decide) (by decide) (by decide)
  rcases lt_or_gt_of_ne hne2 with h2lt | h2gt
  · exact run6_025_lt F hD hN2 hL hc hcyc hc0 hc1 hU hD_fac h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 h2lt h1234 h1235 h1245 h1345 h2345
  · exact run6_025_gt F hD hN2 hL hc hcyc hc0 hc1 hU hD_fac h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 h2gt h1234 h1235 h1245 h1345 h2345

/-- **A318 `[G0c]` (`LC025_02`):**
Under `OB1 x`, `s, t > 0`, `hx3`, `¬ FacetCellF F`, and `016, 126` strictly UP (`0 < ⟪F.N 1, V025 x⟫` and
`0 < ⟪F.N 5, V025 x⟫`), every point satisfies `LCTriAny F ∨ LC025Fail x F ∨ LC025Tie x F`. -/
theorem G0c_lc025_or_fail
    {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hO : OB1 x) (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hFC : ¬ FacetCellF F)
    (hf1 : 0 < ⟪F.N 1, V025 x⟫) (hf5 : 0 < ⟪F.N 5, V025 x⟫) :
    LCTriAny F ∨ Gen.LexAny F ∨ LC025Fail x F ∨ LC025Tie x F := by
  by_cases hLT : LCTriAny F
  · exact Or.inl hLT
  · by_cases hL : Gen.LexAny F
    · exact Or.inr (Or.inl hL)
    · by_cases hTie : LC025Tie x F
      · exact Or.inr (Or.inr (Or.inr hTie))
      have H := facts_of_fac F hs ht hx3
      obtain ⟨h0V, h2V, hD⟩ := v025_fixed_02 F hO H
      have hDne : Den025 x ≠ 0 := hD.ne'
      have h502 := h025_502 F hDne
      have _hL5 := h025_L5 F hDne hx3
      have hnot0 : ∀ p ∈ ({3, 4, 6, 7, 8} : Finset (Fin 9)), ⟪F.N p, V025 x⟫ ≠ 0 := by
        intro p hp h0
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        apply hTie
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl h0
        · exact Or.inr (Or.inl h0)
        · exact Or.inr (Or.inr (Or.inl h0))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h0)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0))))
      have hne : ∀ a ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)),
          ∀ b ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), a ≠ b → h025 x a ≠ h025 x b :=
        fun a ha b hb hab heq => hTie (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, hab, heq⟩)))))
      rcases lt_or_gt_of_ne (hnot0 3 (by decide)) with hf3 | hf3 <;>
      rcases lt_or_gt_of_ne (hnot0 4 (by decide)) with hf4 | hf4 <;>
      rcases lt_or_gt_of_ne (hnot0 6 (by decide)) with hf6 | hf6 <;>
      rcases lt_or_gt_of_ne (hnot0 7 (by decide)) with hf7 | hf7 <;>
      rcases lt_or_gt_of_ne (hnot0 8 (by decide)) with hf8 | hf8
      · exfalso; exact run3_025 F hD h0V h2V hLT hne inj_r026 cyc_r2 rfl rfl (by intro i; fin_cases i <;> decide)
          (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h0V | exact hf1 | exact hf5)
          (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf3 | exact hf4 | exact hf6 | exact hf7 | exact hf8)
          (by decide) (by decide)
      · exfalso; exact i3_025_contra F H hf1 hf5 hf4.le hf7.le hf8.le
      · exfalso; exact run4_025 F hD h2V hL hne inj_r0236 cyc_r5 rfl rfl
          (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h0V | exact hf1 | exact hf5 | exact hf7)
          (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf3 | exact hf4 | exact hf6 | exact hf8)
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide)
      · by_cases hA1 : AltQuad025 (h025 x 2) (h025 x 3) (h025 x 4) (h025 x 6)
        · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, hA1⟩)))))
        · exfalso; exact run5_025 F hD h2V hL hne inj_r02346 cyc_r10 rfl rfl
            (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h0V | exact hf1 | exact hf5 | exact hf7 | exact hf8)
            (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf3 | exact hf4 | exact hf6)
            (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) hA1
      · exfalso; exact v5_2_025_contra F H h0V hf5 hf6.le hf7.le
      · exfalso; exact v5_2_025_contra F H h0V hf5 hf6.le hf7.le
      · by_cases hA1 : AltQuad025 (h025 x 2) (h025 x 5) (h025 x 3) (h025 x 6)
        · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, hA1⟩)))
        · exfalso; exact run5_025 F hD h2V hL hne inj_r02536 cyc_r8 rfl rfl
            (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h0V | exact hf1 | exact hf5 | exact hf6 | exact hf7)
            (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf3 | exact hf4 | exact hf8)
            (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) hA1
      · by_cases h1 : AltQuad025 (h025 x 2) (h025 x 5) (h025 x 3) (h025 x 6)
        · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, Or.inl h1⟩))))))))
        · by_cases h2 : AltQuad025 (h025 x 2) (h025 x 3) (h025 x 4) (h025 x 6)
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, Or.inr (Or.inl h2)⟩))))))))
          · by_cases h3 : AltQuad025 (h025 x 2) (h025 x 5) (h025 x 4) (h025 x 6)
            · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inl h3))⟩))))))))
            · by_cases h4 : AltQuad025 (h025 x 5) (h025 x 3) (h025 x 4) (h025 x 6)
              · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩))))))))
              · by_cases h0 : AltQuad025 (h025 x 2) (h025 x 5) (h025 x 3) (h025 x 4)
                · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inr (Or.inr h0)))⟩))))))))
                · exfalso; exact run6_025 F hD h2V hL hne inj_r025346 cyc_r13 rfl rfl
                    (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h0V | exact hf1 | exact hf5 | exact hf6 | exact hf7 | exact hf8)
                    (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf3 | exact hf4)
                    (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide)
                    (by simpa [r025346] using h0) (by simpa [r025346] using h1) (by simpa [r025346] using h3)
                    (by simpa [r025346] using h2) (by simpa [r025346] using h4)
      · exfalso; exact run4_025 F hD h2V hL hne inj_r0264 cyc_r6 rfl rfl
          (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h0V | exact hf1 | exact hf4 | exact hf5)
          (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf3 | exact hf6 | exact hf7 | exact hf8)
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide)
      · by_cases hA1 : AltQuad025 (h025 x 2) (h025 x 6) (h025 x 3) (h025 x 4)
        · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, hA1⟩))))))
        · exfalso; exact run5_025 F hD h2V hL hne inj_r02634 cyc_r11 rfl rfl
            (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h0V | exact hf1 | exact hf4 | exact hf5 | exact hf8)
            (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf3 | exact hf6 | exact hf7)
            (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) hA1
      · by_cases hA1 : AltQuad025 (h025 x 2) (h025 x 3) (h025 x 6) (h025 x 4)
        · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, hA1⟩)))))))
        · exfalso; exact run5_025 F hD h2V hL hne inj_r02364 cyc_r12 rfl rfl
            (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h0V | exact hf1 | exact hf4 | exact hf5 | exact hf7)
            (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf3 | exact hf6 | exact hf8)
            (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) hA1
      · exfalso; exact run4_025 F hD h2V hL hne inj_r0234 cyc_r3 rfl rfl
          (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h0V | exact hf1 | exact hf4 | exact hf5 | exact hf7 | exact hf8)
          (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf3 | exact hf6)
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide)
      · exfalso; exact v5_2_025_contra F H h0V hf5 hf6.le hf7.le
      · exfalso; exact v5_2_025_contra F H h0V hf5 hf6.le hf7.le
      · by_cases h1 : AltQuad025 (h025 x 2) (h025 x 5) (h025 x 3) (h025 x 6)
        · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, Or.inl h1⟩))))))))))
        · by_cases h2 : AltQuad025 (h025 x 2) (h025 x 3) (h025 x 6) (h025 x 4)
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, Or.inr (Or.inl h2)⟩))))))))))
          · by_cases h3 : AltQuad025 (h025 x 2) (h025 x 5) (h025 x 6) (h025 x 4)
            · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inl h3))⟩))))))))))
            · by_cases h4 : AltQuad025 (h025 x 5) (h025 x 3) (h025 x 6) (h025 x 4)
              · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩))))))))))
              · by_cases h0 : AltQuad025 (h025 x 2) (h025 x 5) (h025 x 3) (h025 x 4)
                · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inr (Or.inr h0)))⟩))))))))))
                · exfalso; exact run6_025 F hD h2V hL hne inj_r025364 cyc_r15 rfl rfl
                    (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h0V | exact hf1 | exact hf4 | exact hf5 | exact hf6 | exact hf7)
                    (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf3 | exact hf8)
                    (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide)
                    (by simpa [r025364] using h1) (by simpa [r025364] using h0) (by simpa [r025364] using h3)
                    (by simpa [r025364] using h2) (by simpa [r025364] using h4)
      · by_cases h0 : AltQuad025 (h025 x 2) (h025 x 5) (h025 x 3) (h025 x 4)
        · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf3, hf4, hf6, hf7, hf8, h0⟩))))))))))
        · exfalso; exact run5_025 F hD h2V hL hne inj_r02534 cyc_r7 rfl rfl
            (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h0V | exact hf1 | exact hf4 | exact hf5 | exact hf6 | exact hf7 | exact hf8)
            (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf3)
            (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) h0
      · exfalso; exact c4_025_contra F H h0V hf1 hf3.le hf4.le
      · exfalso; exact c4_025_contra F H h0V hf1 hf3.le hf4.le
      · exfalso; exact c4_025_contra F H h0V hf1 hf3.le hf4.le
      · exfalso; exact c4_025_contra F H h0V hf1 hf3.le hf4.le
      · exfalso; exact c4_025_contra F H h0V hf1 hf3.le hf4.le
      · exfalso; exact c4_025_contra F H h0V hf1 hf3.le hf4.le
      · exfalso; exact c4_025_contra F H h0V hf1 hf3.le hf4.le
      · exfalso; exact c4_025_contra F H h0V hf1 hf3.le hf4.le
      · by_cases h1 : AltQuad025 (h025 x 2) (h025 x 6) (h025 x 4) (h025 x 5)
        · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, Or.inl h1⟩)))))))))
        · by_cases h2 : AltQuad025 (h025 x 2) (h025 x 4) (h025 x 3) (h025 x 5)
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, Or.inr (Or.inl h2)⟩)))))))))
          · by_cases h3 : AltQuad025 (h025 x 2) (h025 x 6) (h025 x 3) (h025 x 5)
            · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inl h3))⟩)))))))))
            · by_cases h4 : AltQuad025 (h025 x 6) (h025 x 4) (h025 x 3) (h025 x 5)
              · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩)))))))))
              · by_cases h0 : AltQuad025 (h025 x 2) (h025 x 6) (h025 x 4) (h025 x 3)
                · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, Or.inr (Or.inr (Or.inr (Or.inr h0)))⟩)))))))))
                · exfalso; exact run6_025 F hD h2V hL hne inj_r026435 cyc_r14 rfl rfl
                    (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h0V | exact hf1 | exact hf3 | exact hf4 | exact hf5)
                    (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf6 | exact hf7 | exact hf8)
                    (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide)
                    (by simpa [r026435] using h0) (by simpa [r026435] using h1) (by simpa [r026435] using h3)
                    (by simpa [r026435] using h2) (by simpa [r026435] using h4)
      · by_cases hA1 : AltQuad025 (h025 x 2) (h025 x 6) (h025 x 3) (h025 x 5)
        · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨hf3, hf4, hf6, hf7, hf8, hA1⟩))))
        · exfalso; exact run5_025 F hD h2V hL hne inj_r02635 cyc_r9 rfl rfl
            (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h0V | exact hf1 | exact hf3 | exact hf4 | exact hf5 | exact hf8)
            (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf6 | exact hf7)
            (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide) hA1
      · exfalso; exact i4_025_contra F hf7 hf3.le hf6.le hf8.le
      · exfalso; exact run4_025 F hD h2V hL hne inj_r0235 cyc_r4 rfl rfl
          (fun q hq => by fin_cases q <;> first | exact absurd hq (by decide) | exact h0V | exact hf1 | exact hf3 | exact hf4 | exact hf5 | exact hf7 | exact hf8)
          (fun q hq hq2 => by fin_cases q <;> dsimp only at hq hq2 <;> first | exact absurd rfl hq2 | exact absurd hq (by decide) | exact hf6)
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | decide)
      · exfalso; exact v5_2_025_contra F H h0V hf5 hf6.le hf7.le
      · exfalso; exact v5_2_025_contra F H h0V hf5 hf6.le hf7.le
      · exfalso; exact m31_025_contra F hFC h0V hf1 h2V hf3 hf4 hf5 hf6 hf7 hf8
      · exfalso; exact r025_facetCell_contra F hFC h0V hf1 h2V hf3 hf4 hf5 hf6 hf7 hf8

/-- **A318 `[G0c]` mirror (`LC046_06` via `pi24` / `sym24`):** -/
theorem G0c_lc046_or_fail
    {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hO : OB1 (x ∘ pi24)) (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hFC : ¬ FacetCellF (sym24 F))
    (hf1 : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫)
    (hf5 : 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫) :
    LCTriAny (sym24 F) ∨ Gen.LexAny (sym24 F) ∨ LC025Fail (x ∘ pi24) (sym24 F) ∨ LC025Tie (x ∘ pi24) (sym24 F) := by
  have hx3' : (x ∘ pi24) 3 - (x ∘ pi24) 0 = t • ((x ∘ pi24) 4 - (x ∘ pi24) 0) + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
    simp only [Function.comp_apply, pi24_3, pi24_0, pi24_4, pi24_5]; rw [hx3]; abel
  exact G0c_lc025_or_fail hO ht hs hx3' hFC hf1 hf5

end Minimality.FootView025





