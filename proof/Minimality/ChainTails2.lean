module

public import Minimality.ChainTails

/-!
# HT234 (`A323`): `G9a` Glue Elimination (`coreRest_of_tails'`) and `ChainTailG13` (`G13.1-G13.4`)

Imports `Minimality.ChainTails` (leaving `Minimality.lean` and existing files untouched):
1. Proves `A323` `G9a (a)` and `G9a (b)` geometrically (`g9a_126_up_at_V5`, `g9a_126_up_at_V4`,
   `g9a_quad_DD`), showing `ChainGlueG9_126_N5up` holds verbatim on `LC126` Quad `(D, D)` and
   restructures `coreRest_of_tails'` so ONLY tail `Prop`s remain (`ChainTailG10DU`, `ChainTailG11`,
   `ChainTailG12`, `ChainTailG13`), with zero glue `Prop`s.
2. Formalizes `A323` Sec. 2 (`G13.1`, `G13.2`, `G13.4`) for `ChainTailG13` and splits off the
   remaining small-`o_i` / `S''3 ≥ 0` sliver as `ChainTailG13_rem`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24.SAT Minimality.T24.Corner
open Minimality.T24.Sym Minimality.T24.Kenobi Minimality.T24.Z0
open Minimality.T24.ChamberAssembly
open Minimality.Frame Minimality.CoverOB1 Minimality.TailK2Close
open Minimality.FootView012 Minimality.FootView012b
open Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain
open Minimality.ChainAssembly Minimality.ChainTails

namespace Minimality.ChainTails2

/-! ### 0. Local `O3, O4, O5 > 0` and `pi24` helpers -/

private theorem O4_pos' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : Minimality.T24.CbarIn x)
    (hb : 0 < Yf x 4 1) : 0 < Yf x 4 0 + Yf x 4 2 - 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 4
  have h0 : Yf x 4 0 = oblX0 x 4 := by simp [Yf, hob]
  have h1 : Yf x 4 1 = oblX2 x 4 := by simp [Yf, hob]
  have h2 : Yf x 4 2 = oblX6 x 4 := by simp [Yf, hob]
  have ho4 : 0 < (Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1 := by
    rw [h0, h1, h2]; exact hC.2.1
  exact (div_pos_iff.mp ho4).resolve_right (fun ⟨_, h⟩ => by linarith) |>.1

private theorem O5_pos' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : Minimality.T24.CbarIn x)
    (hf : 0 < Yf x 5 2) : 0 < Yf x 5 0 + Yf x 5 1 - 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 5
  have h0 : Yf x 5 0 = oblX0 x 5 := by simp [Yf, hob]
  have h1 : Yf x 5 1 = oblX2 x 5 := by simp [Yf, hob]
  have h2 : Yf x 5 2 = oblX6 x 5 := by simp [Yf, hob]
  have ho5 : 0 < (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 := by
    rw [h0, h1, h2]; exact hC.2.2.1
  exact (div_pos_iff.mp ho5).resolve_right (fun ⟨_, h⟩ => by linarith) |>.1

private theorem O3_pos' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : Minimality.T24.CbarIn x)
    (hp : 0 < Yf x 3 0) : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 3
  have h0 : Yf x 3 0 = oblX0 x 3 := by simp [Yf, hob]
  have h1 : Yf x 3 1 = oblX2 x 3 := by simp [Yf, hob]
  have h2 : Yf x 3 2 = oblX6 x 3 := by simp [Yf, hob]
  have ho3 : 0 < (Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0 := by
    rw [h0, h1, h2]; exact hC.1
  exact (div_pos_iff.mp ho3).resolve_right (fun ⟨_, h⟩ => by linarith) |>.1

private theorem yf_pi24_swap' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (u v : Fin 7)
    (huv : (x ∘ pi24) u = x v) :
    Yf (x ∘ pi24) u 0 = Yf x v 0 ∧ Yf (x ∘ pi24) u 1 = Yf x v 2 ∧
    Yf (x ∘ pi24) u 2 = Yf x v 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hE' := Minimality.T24.TailCerts.frameE_det_ne_of_fac (sym24 F)
  have hu' := Minimality.Frame.frame_eq (x ∘ pi24) 1 0 2 6 hE' u
  have hv := Minimality.Frame.frame_eq x 1 0 2 6 hE v
  have hemb : Minimality.RimCell.emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) u) =
      Minimality.RimCell.emb (frameE x 1 0 2 6) (Yf x v) := by
    have h1x : (x ∘ pi24) 1 = x 1 := rfl
    rw [huv, h1x] at hu'
    exact add_left_cancel (hu'.symm.trans hv)
  have hmul : Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) u) =
      Matrix.mulVec (frameE x 1 0 2 6) (Yf x v) := congrArg WithLp.ofLp hemb
  let z : Fin 3 → ℝ := ![Yf (x ∘ pi24) u 0, Yf (x ∘ pi24) u 2, Yf (x ∘ pi24) u 1]
  have hz : Matrix.mulVec (frameE x 1 0 2 6) z =
      Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) u) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply,
      Function.comp_apply, pi24, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
  have hzu : z = Yf x v := by
    have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hE
    have hinv := congrArg (Matrix.mulVec (frameE x 1 0 2 6)⁻¹) (hz.trans hmul)
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hinv
  exact ⟨congrFun hzu 0, congrFun hzu 2, congrFun hzu 1⟩

/-! ### 1. `A323` `G9a (a), (b)` and glue-free `coreRest_of_tails'` -/

/-- **A323 `[G9a (a)]` (`F''2 ≤ 0 → 126` strictly UP at `V_5`):**
Under `OB1 x`, `CbarIn x`, `0 < Yf x 5 2`, and `⟪F.N 2, V126 x⟫ ≤ 0`, `0 < ⟪F.N 5, V025 x⟫`. -/
public theorem g9a_126_up_at_V5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : OB1 x) (hC : Minimality.T24.CbarIn x) (hf : 0 < Yf x 5 2)
    (hFpp2 : ⟪F.N 2, V126 x⟫ ≤ 0) : 0 < ⟪F.N 5, V025 x⟫ := by
  obtain ⟨hA, _hB, _hM22, _hmu⟩ := v012_pos_of_ob1 F hO
  obtain ⟨hApp, hBpp, hM00, _hmu126⟩ := v126_pos_of_ob1 F hO
  have hO5 := O5_pos' F hC hf
  have hfnz : Yf x 5 2 ≠ 0 := hf.ne'
  have ho5 : o5_of x = (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 := by rw [o5_of]
  have hk2 : 0 < -F.f 2 (x 1) := neg_pos.mpr (F.neg 2 1 (by decide))
  have ev25 : F.f 2 (x 5) - F.f 2 (x 1) =
      Yf x 5 0 * (F.f 2 (x 0) - F.f 2 (x 1)) + Yf x 5 1 * (F.f 2 (x 2) - F.f 2 (x 1)) +
        Yf x 5 2 * (F.f 2 (x 6) - F.f 2 (x 1)) := by
    have h5 := Minimality.Frame.frame_eq x 1 0 2 6 (Minimality.T24.TailCerts.frameE_det_ne_of_fac F) 5
    have hsub : x 5 - x 1 =
        Yf x 5 0 • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) + Yf x 5 2 • (x 6 - x 1) := by
      rw [sub_eq_iff_eq_add']; simpa [Yf, Minimality.TailR0Cells.emb_frameE_eq] using h5
    have hdot := congrArg (fun v => ⟪F.N 2, v⟫) hsub
    simpa [F.inner_sub, inner_add_right, real_inner_smul_right] using hdot
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev25
  have h26 : ⟪F.N 2, x 6 - x 1⟫ = (-(Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2) * (-F.f 2 (x 1)) := by
    rw [F.inner_sub]; field_simp [hfnz]; linear_combination -ev25
  have hV126_2 : ⟪F.N 2, V126 x⟫ = ((-F.f 2 (x 1)) / Yf x 5 2) *
      (Yf x 5 2 * A126 x - (Yf x 5 0 + Yf x 5 1 - 1) * B126 x) := by
    rw [V126, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 2 2 1, F.zero 2 2 (by decide), zero_sub, h26]
    field_simp [hfnz]; ring
  have hFpp2_alg : Yf x 5 2 * A126 x - (Yf x 5 0 + Yf x 5 1 - 1) * B126 x ≤ 0 := by
    rw [hV126_2] at hFpp2
    by_contra hgt; push Not at hgt
    exact absurd (mul_pos (div_pos hk2 hf) hgt) hFpp2.not_gt
  have hu01 : 0 ≤ -Gm x 0 1 := by simpa [Gm, frameGram] using neg_nonneg.mpr hO.1
  have hu02 : 0 ≤ -Gm x 0 2 := by simpa [Gm, frameGram] using neg_nonneg.mpr hO.2.1
  have hid : B126 x * (A025 x * (Yf x 5 0 + Yf x 5 1 - 1) + Yf x 5 2 * delta012 x) =
      A025 x * (-(Yf x 5 2 * A126 x - (Yf x 5 0 + Yf x 5 1 - 1) * B126 x)) +
      Yf x 5 2 * (M00_126 x + (-Gm x 0 1) * A126 x + (-Gm x 0 2) * B126 x) := by
    dsimp only [A025, delta012, A126, B126, M00_126]; ring
  have hrhs_pos : 0 < A025 x * (-(Yf x 5 2 * A126 x - (Yf x 5 0 + Yf x 5 1 - 1) * B126 x)) +
      Yf x 5 2 * (M00_126 x + (-Gm x 0 1) * A126 x + (-Gm x 0 2) * B126 x) := by
    have h1 : 0 ≤ A025 x * (-(Yf x 5 2 * A126 x - (Yf x 5 0 + Yf x 5 1 - 1) * B126 x)) :=
      mul_nonneg hA.le (neg_nonneg.mpr hFpp2_alg)
    have h2 : 0 < Yf x 5 2 * (M00_126 x + (-Gm x 0 1) * A126 x + (-Gm x 0 2) * B126 x) :=
      mul_pos hf (add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg hM00 (mul_nonneg hu01 hApp.le)) (mul_nonneg hu02 hBpp.le))
    linarith
  have hsum_pos : 0 < A025 x * (Yf x 5 0 + Yf x 5 1 - 1) + Yf x 5 2 * delta012 x := by
    rw [← hid] at hrhs_pos
    exact (mul_pos_iff.mp hrhs_pos).resolve_right (fun ⟨h, _⟩ => by linarith) |>.2
  have hN5 : ⟪F.N 5, V025 x⟫ = (-F.f 5 (x 0)) * (A025 x * (Yf x 5 0 + Yf x 5 1 - 1) + Yf x 5 2 * delta012 x) := by
    rw [V025, Minimality.TailR0Cells.emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 5 0 1, F.zero 5 1 (by decide), sub_zero,
      F.inner_sub 5 2 1, F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_self,
      F.inner_sub 5 6 1, F.zero 5 6 (by decide), F.zero 5 1 (by decide), sub_self, ho5]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hfnz]; ring
  rw [hN5]
  exact mul_pos (neg_pos.mpr (F.neg 5 0 (by decide))) hsum_pos

/-- **A323 `[G9a (b)]` (`F''4 ≤ 0 → 126` strictly UP at `V_4`):**
Mirror of `g9a_126_up_at_V5` via `pi24`. -/
public theorem g9a_126_up_at_V4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : OB1 x) (hC : Minimality.T24.CbarIn x) (hb : 0 < Yf x 4 1)
    (hFpp4 : ⟪F.N 4, V126 x⟫ ≤ 0) : 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ := by
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hC' : Minimality.T24.CbarIn (x ∘ pi24) := by
    have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
    have hE' := Minimality.T24.TailCerts.frameE_det_ne_of_fac (sym24 F)
    obtain ⟨hy30, hy31, hy32⟩ := yf_pi24_swap' F 3 3 rfl
    obtain ⟨hy40, hy41, hy42⟩ := yf_pi24_swap' F 4 5 rfl
    obtain ⟨hy50, hy51, hy52⟩ := yf_pi24_swap' F 5 4 rfl
    have hob3 := Minimality.T24.TailCerts.frameY_eq_obl hE 3
    have hob4 := Minimality.T24.TailCerts.frameY_eq_obl hE 4
    have hob5 := Minimality.T24.TailCerts.frameY_eq_obl hE 5
    have hob3' := Minimality.T24.TailCerts.frameY_eq_obl hE' 3
    have hob4' := Minimality.T24.TailCerts.frameY_eq_obl hE' 4
    have hob5' := Minimality.T24.TailCerts.frameY_eq_obl hE' 5
    have ho3' : Minimality.omega3 (x ∘ pi24) = Minimality.omega3 x := by
      simp only [Minimality.omega3]
      have h1 : (Yf (x ∘ pi24) 3 1 + Yf (x ∘ pi24) 3 2 - 1) / Yf (x ∘ pi24) 3 0 =
          (oblX2 (x ∘ pi24) 3 + oblX6 (x ∘ pi24) 3 - 1) / oblX0 (x ∘ pi24) 3 := by simp [Yf, hob3']
      have h2 : (Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0 =
          (oblX2 x 3 + oblX6 x 3 - 1) / oblX0 x 3 := by simp [Yf, hob3]
      rw [← h1, ← h2, hy30, hy31, hy32]; ring
    have ho4' : Minimality.omega4 (x ∘ pi24) = Minimality.omega5 x := by
      simp only [Minimality.omega4, Minimality.omega5]
      have h1 : (Yf (x ∘ pi24) 4 0 + Yf (x ∘ pi24) 4 2 - 1) / Yf (x ∘ pi24) 4 1 =
          (oblX0 (x ∘ pi24) 4 + oblX6 (x ∘ pi24) 4 - 1) / oblX2 (x ∘ pi24) 4 := by simp [Yf, hob4']
      have h2 : (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 =
          (oblX0 x 5 + oblX2 x 5 - 1) / oblX6 x 5 := by simp [Yf, hob5]
      rw [← h1, ← h2, hy40, hy41, hy42]
    have ho5' : Minimality.omega5 (x ∘ pi24) = Minimality.omega4 x := by
      simp only [Minimality.omega5, Minimality.omega4]
      have h1 : (Yf (x ∘ pi24) 5 0 + Yf (x ∘ pi24) 5 1 - 1) / Yf (x ∘ pi24) 5 2 =
          (oblX0 (x ∘ pi24) 5 + oblX2 (x ∘ pi24) 5 - 1) / oblX6 (x ∘ pi24) 5 := by simp [Yf, hob5']
      have h2 : (Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1 =
          (oblX0 x 4 + oblX6 x 4 - 1) / oblX2 x 4 := by simp [Yf, hob4]
      rw [← h1, ← h2, hy50, hy51, hy52]
    refine ⟨by rw [ho3']; exact hC.1, by rw [ho4']; exact hC.2.2.1,
      by rw [ho5']; exact hC.2.1, ?_⟩
    have hD : Minimality.Delta24 (x ∘ pi24) = Minimality.Delta24 x := by
      simp only [Minimality.Delta24, ho3', ho4', ho5']; ring
    rw [hD]; exact hC.2.2.2
  obtain ⟨_, _, hy52⟩ := yf_pi24_swap' F 5 4 rfl
  have hV126' : V126 (x ∘ pi24) = V126 x := by
    have hg11 : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := by simp [Gm, frameGram, pi24]
    have hg22 : Gm (x ∘ pi24) 2 2 = Gm x 1 1 := by simp [Gm, frameGram, pi24]
    have hg12 : Gm (x ∘ pi24) 1 2 = Gm x 1 2 := by simp [Gm, frameGram, pi24, real_inner_comm]
    have hA' : A126 (x ∘ pi24) = B126 x := by dsimp only [A126, B126]; rw [hg22, hg12]
    have hB' : B126 (x ∘ pi24) = A126 x := by dsimp only [A126, B126]; rw [hg11, hg12]
    dsimp only [V126]; rw [hA', hB']
    change B126 x • (x 6 - x 1) + A126 x • (x 2 - x 1) = A126 x • (x 2 - x 1) + B126 x • (x 6 - x 1)
    abel
  have hsym2 : (sym24 F).N 2 = F.N 4 := rfl
  refine g9a_126_up_at_V5 (sym24 F) hO' hC' (by rw [hy52]; exact hb) ?_
  rw [hsym2, hV126']; exact hFpp4

/-- **A323 `[G9a]` on `LC126` Quad `(D, D)` (`F''2 ≤ 0 ∧ F''4 ≤ 0`):**
Both `126` facings (`V_5` and `V_4`) are unconditionally strictly UP. -/
public theorem g9a_quad_DD {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : OB1 x) (hC : Minimality.T24.CbarIn x) (hb : 0 < Yf x 4 1) (hf : 0 < Yf x 5 2)
    (hFpp2 : ⟪F.N 2, V126 x⟫ ≤ 0) (hFpp4 : ⟪F.N 4, V126 x⟫ ≤ 0) :
    0 < ⟪F.N 5, V025 x⟫ ∧ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ :=
  ⟨g9a_126_up_at_V5 F hO hC hf hFpp2, g9a_126_up_at_V4 F hO hC hb hFpp4⟩

/-- **One-sided `G10` tail (`ChainTailG10DU`):**
Replaces both `ChainGlueG9_126_N5up_negDelta` and `ChainTailG10`:
on `CoreRestDomain ∩ BoxL1a ∩ BoxR1a` with `LC126Fail ∨ LC126Tie`,
- in `F''2 ≤ 0` (`025` D/tie at `V''`), `G9a (a)` + `G12a` fire `LC025_02`, leaving only `LC025Fail ∨ LC025Tie`;
- in `F''4 ≤ 0` (`046` D/tie at `V''`), `G9a (b)` + `G12a` fire `LC046_06`, leaving only `LC046Fail ∨ LC046Tie`;
- or `LC126Tie` in `(U, U)` (`0 < F''2 ∧ 0 < F''4`). -/
@[expose] public def ChainTailG10DU : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    BoxL1a x F → BoxR1a x F →
    (LC126Fail x F ∨ LC126Tie x F) →
    ((⟪F.N 2, V126 x⟫ ≤ 0 ∧ (LC025Fail x F ∨ LC025Tie x F)) ∨
     (⟪F.N 4, V126 x⟫ ≤ 0 ∧ (LC025Fail (x ∘ pi24) (sym24 F) ∨ LC025Tie (x ∘ pi24) (sym24 F))) ∨
     (0 < ⟪F.N 2, V126 x⟫ ∧ 0 < ⟪F.N 4, V126 x⟫)) →
    False

/-- **Glue-free assembly `coreRest_of_tails'`:**
Proves `CoreRest` from ONLY tail `Prop`s (`ChainTailG10DU`, `ChainTailG11`, `ChainTailG12`,
`ChainTailG13`), eliminating `ChainGlueG9_126_N5up` via `G9a (a), (b)` and `G12a`. -/
public theorem coreRest_of_tails'
    (hG10DU : ChainTailG10DU) (hG11 : ChainTailG11)
    (hG12 : ChainTailG12) (hG13 : ChainTailG13) :
    CoreRest := by
  intro x F hO hH hL hF s t hs ht hx3 hCarved
  have hCR : CoreRestDomain x F s t := ⟨hO, hH, hL, hF, hs, ht, hx3, hCarved⟩
  by_cases hLex : Gen.LexAny F
  · exact Gen.lexAny_isRupert F (Minimality.H24.SAT.inj_of_fac F) hLex
  · by_cases hLex' : Gen.LexAny (sym24 F)
    · exact Gen.lexAny_isRupert F (Minimality.H24.SAT.inj_of_fac F) (lexAny_sym F hLex')
    · by_cases hFC' : FacetCellF (sym24 F)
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
        exact isRupert_of_facetCell24 fs
          (fun i j => ⟨(sym24 F).zero i j, (sym24 F).neg i j⟩) ⟨tf, uf, htf, hnb⟩
      · exfalso
        have hC := hH.1.1
        have hFC : ¬ FacetCellF F := hH.1.2.1
        have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
        have hx3' : (x ∘ pi24) 3 - (x ∘ pi24) 0 =
            t • ((x ∘ pi24) 4 - (x ∘ pi24) 0) + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
          simp only [Function.comp_apply, pi24]
          change x 3 - x 0 = t • (x 5 - x 0) + s • (x 4 - x 0)
          rw [hx3]; abel
        have hFail012 : LC012Fail x F ∨ LC012Tie x F := by
          rcases lc012_or_fail_core hO hs ht hx3 hFC with h1 | h1 | h1 | h1
          · exact absurd h1 hL
          · exact absurd h1 hLex
          · exact Or.inl h1
          · exact Or.inr h1
        have hFail012' : LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F) := by
          rcases lc012_or_fail_core hO' ht hs hx3' hFC' with h1 | h1 | h1 | h1
          · exact absurd (lcTriAny_sym F h1) hL
          · exact absurd h1 hLex'
          · exact Or.inl h1
          · exact Or.inr h1
        have hFail126 : LC126Fail x F ∨ LC126Tie x F := by
          rcases lc126_or_fail_core hO hs ht hx3 with h1 | h1 | h1
          · exact absurd h1 hL
          · exact Or.inl h1
          · exact Or.inr h1
        obtain ⟨hUU, hUU'⟩ := chainGlueG0a_of_not_fc' hCR hFC'
        obtain ⟨hBoxL, hBoxR⟩ := G1_joint_box_split hUU hUU'
        rcases hBoxL with hL1 | hL2 | hL3
        · rcases hBoxR with hR1 | hR2 | hR3
          · by_cases ha : 1 < Yf x 4 0 + Yf x 4 1 ∧ 1 < Yf x 3 0 + Yf x 3 1
            · by_cases ha' : 1 < Yf (x ∘ pi24) 4 0 + Yf (x ∘ pi24) 4 1 ∧
                  1 < Yf (x ∘ pi24) 3 0 + Yf (x ∘ pi24) 3 1
              · have hL1a : BoxL1a x F := ⟨hL1, ha⟩
                have hR1a : BoxR1a x F := ⟨hR1, ha'⟩
                have H := Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3
                have H' := Minimality.T24.ResidueRows.facts_of_fac (sym24 F) ht hs hx3'
                have hpi : (x ∘ pi24) ∘ pi24 = x := by ext i; fin_cases i <;> rfl
                have hsym4 : (sym24 (sym24 F)).N 4 = F.N 4 := rfl
                rcases le_or_gt ⟪F.N 2, V126 x⟫ 0 with h2le | h2gt
                · have hf1 : 0 < ⟪F.N 1, V025 x⟫ := g9_016_up F hO hO' H.p52 hR1a.1.1
                  have hf5 : 0 < ⟪F.N 5, V025 x⟫ := g9a_126_up_at_V5 F hO hC H.p52 h2le
                  have hFail025 : LC025Fail x F ∨ LC025Tie x F := by
                    rcases G0c_lc025_or_fail hO hs ht hx3 hFC hf1 hf5 with h1 | h1 | h1 | h1
                    · exact absurd h1 hL
                    · exact absurd h1 hLex
                    · exact Or.inl h1
                    · exact Or.inr h1
                  exact hG10DU x F s t hCR hL1a hR1a hFail126 (Or.inl ⟨h2le, hFail025⟩)
                · rcases le_or_gt ⟪F.N 4, V126 x⟫ 0 with h4le | h4gt
                  · have hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ :=
                      g9_016_up (sym24 F) hO' (by rw [hpi]; exact hO) H'.p52 (by rw [hsym4, hpi]; exact hL1a.1.1)
                    have hf5' : 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ := g9a_126_up_at_V4 F hO hC H.p41 h4le
                    have hFail046 : LC025Fail (x ∘ pi24) (sym24 F) ∨ LC025Tie (x ∘ pi24) (sym24 F) := by
                      rcases G0c_lc046_or_fail hO' hs ht hx3 hFC' hf1' hf5' with h1 | h1 | h1 | h1
                      · exact absurd (lcTriAny_sym F h1) hL
                      · exact absurd h1 hLex'
                      · exact Or.inl h1
                      · exact Or.inr h1
                    exact hG10DU x F s t hCR hL1a hR1a hFail126 (Or.inr (Or.inl ⟨h4le, hFail046⟩))
                  · exact hG10DU x F s t hCR hL1a hR1a hFail126 (Or.inr (Or.inr ⟨h2gt, h4gt⟩))
              · exact hG13 x F s t hCR (Or.inr (Or.inr (Or.inr ⟨hR1, ha'⟩))) hFail012 hFail012' hFail126
            · exact hG13 x F s t hCR (Or.inr (Or.inr (Or.inl ⟨hL1, ha⟩))) hFail012 hFail012' hFail126
          · exact hG12 x F s t hCR (Or.inl ⟨hL1, hR2⟩) hFail126
          · exact hG13 x F s t hCR (Or.inr (Or.inl hR3)) hFail012 hFail012' hFail126
        · rcases hBoxR with hR1 | hR2 | hR3
          · exact hG12 x F s t hCR (Or.inr ⟨hL2, hR1⟩) hFail126
          · exact hG11 x F s t hCR hL2 hR2 hFail126
          · exact hG13 x F s t hCR (Or.inr (Or.inl hR3)) hFail012 hFail012' hFail126
        · exact hG13 x F s t hCR (Or.inl hL3) hFail012 hFail012' hFail126

/-! ### 2. `ChainTailG13` (`A323` Sec. 2: `G13.1`, `G13.2`, `G13.4`) -/

/-- **A323 `[G13.1]` (`BoxL1b` kills `1 < min(h3, h4)`):**
Under `OB1 x`, `0 < c, r`, and `a + b ≤ 1 ∨ p + q ≤ 1`, `H3_num > 0 ∧ H4_num > 0` is impossible. -/
public theorem g13_1_boxL1b {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : OB1 x)
    (hc : 0 < Yf x 4 2) (hr : 0 < Yf x 3 2)
    (h1b : Yf x 4 0 + Yf x 4 1 ≤ 1 ∨ Yf x 3 0 + Yf x 3 1 ≤ 1) :
    let mu_num := (Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2)
    let H3_num := M22_012 x * (Yf x 3 0 + Yf x 3 1 - 1) - Yf x 3 2 * mu_num
    let H4_num := M22_012 x * (Yf x 4 0 + Yf x 4 1 - 1) - Yf x 4 2 * mu_num
    ¬ (0 < H3_num ∧ 0 < H4_num) := by
  intro mu_num H3_num H4_num ⟨h3pos, h4pos⟩
  obtain ⟨hA, hB, hM22, _⟩ := v012_pos_of_ob1 F hO
  have hu02 : 0 ≤ -Gm x 0 2 := by simpa [Gm, frameGram] using neg_nonneg.mpr hO.2.1
  have hu12 : 0 ≤ -Gm x 1 2 := by simpa [Gm, frameGram] using neg_nonneg.mpr hO.2.2
  have hmu_nonneg : 0 ≤ mu_num := add_nonneg (mul_nonneg hA.le hu02) (mul_nonneg hB.le hu12)
  have hM22' : 0 < M22_012 x := by rw [M22_012_eq]; exact hM22
  rcases h1b with hab | hpq
  · have h1 : M22_012 x * (Yf x 4 0 + Yf x 4 1 - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hM22'.le (by linarith)
    have h2 : 0 ≤ Yf x 4 2 * mu_num := mul_nonneg hc.le hmu_nonneg
    dsimp only [H4_num] at h4pos; linarith
  · have h1 : M22_012 x * (Yf x 3 0 + Yf x 3 1 - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hM22'.le (by linarith)
    have h2 : 0 ≤ Yf x 3 2 * mu_num := mul_nonneg hr.le hmu_nonneg
    dsimp only [H3_num] at h3pos; linarith

/-- **A323 `[G13.2]` (`BoxL3` with `S5 ≥ 0` forces `1 < s`):**
From `H3_num - H4_num = (s - 1)*H4_num + t*S5`, `H3_num < H4_num < 0`, `0 < t`, `0 ≤ S5`,
we get `1 < s`. -/
public theorem g13_2_boxL3 {s t H3_num H4_num S5 : ℝ} (ht : 0 < t)
    (hid : H3_num - H4_num = (s - 1) * H4_num + t * S5)
    (h34 : H3_num < H4_num) (h4neg : H4_num < 0) (hS5 : 0 ≤ S5) : 1 < s := by
  have hlt : (s - 1) * H4_num < 0 := by nlinarith
  nlinarith

/-- **A323 `[G13.4]` (`R-III` cleared-denominator bound from `MuReciprocal`):**
When `S5 < 0`, `S'4 < 0`, and `S''3 < 0` (`mu > o5, mu' > o4, mu'' > o3`),
`O3*O4*O5 < O3*b*f + O4*p*f + O5*p*b + 2*p*b*f`. -/
public theorem g13_4_r3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : OB1 x) (hC : Minimality.T24.CbarIn x)
    (hp : 0 < Yf x 3 0) (hb : 0 < Yf x 4 1) (hf : 0 < Yf x 5 2)
    (hS5 : (Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2) * (Yf x 5 0 + Yf x 5 1 - 1) <
      Yf x 5 2 * ((Gm x 1 1 + (-Gm x 0 1)) * (-Gm x 0 2) + (Gm x 0 0 + (-Gm x 0 1)) * (-Gm x 1 2)))
    (hS4' : (Gm x 0 0 * Gm x 2 2 - (-Gm x 0 2) ^ 2) * (Yf x 4 0 + Yf x 4 2 - 1) <
      Yf x 4 1 * ((Gm x 2 2 + (-Gm x 0 2)) * (-Gm x 0 1) + (Gm x 0 0 + (-Gm x 0 2)) * (-Gm x 1 2)))
    (hS3'' : (Gm x 1 1 * Gm x 2 2 - (-Gm x 1 2) ^ 2) * (Yf x 3 1 + Yf x 3 2 - 1) <
      Yf x 3 0 * ((Gm x 2 2 + (-Gm x 1 2)) * (-Gm x 0 1) + (Gm x 1 1 + (-Gm x 1 2)) * (-Gm x 0 2))) :
    let O3 := Yf x 3 1 + Yf x 3 2 - 1
    let O4 := Yf x 4 0 + Yf x 4 2 - 1
    let O5 := Yf x 5 0 + Yf x 5 1 - 1
    let p := Yf x 3 0
    let b := Yf x 4 1
    let f := Yf x 5 2
    O3 * O4 * O5 < O3 * b * f + O4 * p * f + O5 * p * b + 2 * p * b * f := by
  intro O3 O4 O5 p b f
  have hO3 := O3_pos' F hC hp
  have hO4 := O4_pos' F hC hb
  have hO5 := O5_pos' F hC hf
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  obtain ⟨hA, hB, hM22, _⟩ := v012_pos_of_ob1 F hO
  obtain ⟨hApp, hBpp, hM00, _⟩ := v126_pos_of_ob1 F hO
  obtain ⟨hAp, hBp, hM11, _⟩ := v012_pos_of_ob1 (sym24 F) hO'
  have hg11 : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := by simp [Gm, frameGram, pi24]
  have hg01 : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := by simp [Gm, frameGram, pi24]
  have hg00 : Gm (x ∘ pi24) 0 0 = Gm x 0 0 := by simp [Gm, frameGram, pi24]
  have hM11pos : 0 < Gm x 0 0 * Gm x 2 2 - (-Gm x 0 2) ^ 2 := by
    rw [← hg00, ← hg11, ← hg01]; linarith
  have hM00pos : 0 < Gm x 1 1 * Gm x 2 2 - (-Gm x 1 2) ^ 2 := by
    dsimp only [M00_126] at hM00; linarith
  have hM22pos : 0 < Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2 := by linarith
  have hmu : (O5 / f) < ((Gm x 1 1 + (-Gm x 0 1)) * (-Gm x 0 2) + (Gm x 0 0 + (-Gm x 0 1)) * (-Gm x 1 2)) /
      (Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2) := by
    rw [div_lt_div_iff₀ hf hM22pos]; linarith
  have hmup : (O4 / b) < ((Gm x 2 2 + (-Gm x 0 2)) * (-Gm x 0 1) + (Gm x 0 0 + (-Gm x 0 2)) * (-Gm x 1 2)) /
      (Gm x 0 0 * Gm x 2 2 - (-Gm x 0 2) ^ 2) := by
    rw [div_lt_div_iff₀ hb hM11pos]; linarith
  have hmupp : (O3 / p) < ((Gm x 2 2 + (-Gm x 1 2)) * (-Gm x 0 1) + (Gm x 1 1 + (-Gm x 1 2)) * (-Gm x 0 2)) /
      (Gm x 1 1 * Gm x 2 2 - (-Gm x 1 2) ^ 2) := by
    rw [div_lt_div_iff₀ hp hM00pos]; linarith
  have hg00_pos : 0 < Gm x 0 0 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr
      (sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hg11_pos : 0 < Gm x 1 1 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr
      (sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hg22_pos : 0 < Gm x 2 2 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr
      (sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hu01 : 0 ≤ -Gm x 0 1 := by simpa [Gm, frameGram] using neg_nonneg.mpr hO.1
  have hu02 : 0 ≤ -Gm x 0 2 := by simpa [Gm, frameGram] using neg_nonneg.mpr hO.2.1
  have hu12 : 0 ≤ -Gm x 1 2 := by simpa [Gm, frameGram] using neg_nonneg.mpr hO.2.2
  have hdet : 0 < Minimality.MuReciprocal.detG3 (Gm x 0 0) (Gm x 1 1) (Gm x 2 2)
      (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) := by
    have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
    have hG : Matrix.transpose (frameE x 1 0 2 6) * frameE x 1 0 2 6 = Gm x := by
      ext a b'; simp [Gm, frameGram, Matrix.mul_apply, Fin.sum_univ_three, frameE, PiLp.inner_apply]; ring
    have hdet_pos : 0 < (Gm x).det := by
      rw [← hG, Matrix.det_mul, Matrix.det_transpose]
      exact mul_self_pos.mpr hE
    have hs10 : Gm x 1 0 = Gm x 0 1 := by
      simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 1) 0).symm
    have hs20 : Gm x 2 0 = Gm x 0 2 := by
      simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 0).symm
    have hs21 : Gm x 2 1 = Gm x 1 2 := by
      simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
    have hdet_eq : Minimality.MuReciprocal.detG3 (Gm x 0 0) (Gm x 1 1) (Gm x 2 2)
        (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) = (Gm x).det := by
      rw [Matrix.det_fin_three, hs10, hs20, hs21]
      dsimp only [Minimality.MuReciprocal.detG3]; ring
    rw [hdet_eq]; exact hdet_pos
  have hsum := Minimality.MuReciprocal.mu_reciprocal_sum hg00_pos hg11_pos hg22_pos
    hu01 hu02 hu12 hM00pos hM11pos hM22pos hdet
  -- Directly compare 1/(o + 1) > 1/(mu + 1)
  have hmu_rec : 1 < 1 / (O3 / p + 1) + 1 / (O4 / b + 1) + 1 / (O5 / f + 1) := by
    have ha : 1 / (((Gm x 1 1 + (-Gm x 0 1)) * (-Gm x 0 2) + (Gm x 0 0 + (-Gm x 0 1)) * (-Gm x 1 2)) /
        (Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2) + 1) < 1 / (O5 / f + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hb' : 1 / (((Gm x 2 2 + (-Gm x 0 2)) * (-Gm x 0 1) + (Gm x 0 0 + (-Gm x 0 2)) * (-Gm x 1 2)) /
        (Gm x 0 0 * Gm x 2 2 - (-Gm x 0 2) ^ 2) + 1) < 1 / (O4 / b + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hc' : 1 / (((Gm x 2 2 + (-Gm x 1 2)) * (-Gm x 0 1) + (Gm x 1 1 + (-Gm x 1 2)) * (-Gm x 0 2)) /
        (Gm x 1 1 * Gm x 2 2 - (-Gm x 1 2) ^ 2) + 1) < 1 / (O3 / p + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  have hden : 0 < (O3 + p) * (O4 + b) * (O5 + f) :=
    mul_pos (mul_pos (add_pos hO3 hp) (add_pos hO4 hb)) (add_pos hO5 hf)
  have hcleared : 1 < p / (O3 + p) + b / (O4 + b) + f / (O5 + f) := by
    have e3 : 1 / (O3 / p + 1) = p / (O3 + p) := by
      rw [div_add_one hp.ne', one_div_div]
    have e4 : 1 / (O4 / b + 1) = b / (O4 + b) := by
      rw [div_add_one hb.ne', one_div_div]
    have e5 : 1 / (O5 / f + 1) = f / (O5 + f) := by
      rw [div_add_one hf.ne', one_div_div]
    linarith
  have hmul := mul_lt_mul_of_pos_right hcleared hden
  have h1 : (p / (O3 + p) + b / (O4 + b) + f / (O5 + f)) * ((O3 + p) * (O4 + b) * (O5 + f)) =
      p * (O4 + b) * (O5 + f) + b * (O3 + p) * (O5 + f) + f * (O3 + p) * (O4 + b) := by
    have hp' : O3 + p ≠ 0 := (add_pos hO3 hp).ne'
    have hb' : O4 + b ≠ 0 := (add_pos hO4 hb).ne'
    have hf' : O5 + f ≠ 0 := (add_pos hO5 hf).ne'
    rw [add_mul, add_mul]
    have t1 : p / (O3 + p) * ((O3 + p) * (O4 + b) * (O5 + f)) = p * (O4 + b) * (O5 + f) := by
      field_simp [hp']
    have t2 : b / (O4 + b) * ((O3 + p) * (O4 + b) * (O5 + f)) = b * (O3 + p) * (O5 + f) := by
      field_simp [hb']
    have t3 : f / (O5 + f) * ((O3 + p) * (O4 + b) * (O5 + f)) = f * (O3 + p) * (O4 + b) := by
      field_simp [hf']
    rw [t1, t2, t3]
  rw [one_mul, h1] at hmul
  have hlin : O3 * O4 * O5 < O3 * b * f + O4 * p * f + O5 * p * b + 2 * p * b * f := by
    linarith [hmul, show (p * (O4 + b) * (O5 + f) + b * (O3 + p) * (O5 + f) + f * (O3 + p) * (O4 + b)) -
      ((O3 + p) * (O4 + b) * (O5 + f)) =
      (O3 * b * f + O4 * p * f + O5 * p * b + 2 * p * b * f) - O3 * O4 * O5 by ring]
  exact hlin

/-- Remaining small-`o_i` / `S''3 ≥ 0` sliver of `ChainTailG13`. -/
@[expose] public def ChainTailG13_rem : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    (BoxL3 x F ∨ BoxR3 x F ∨ BoxL1b x F ∨ BoxR1b x F) →
    (LC012Fail x F ∨ LC012Tie x F) →
    (LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F)) →
    (LC126Fail x F ∨ LC126Tie x F) → False

public theorem chainTailG13_of_rem (hrem : ChainTailG13_rem) : ChainTailG13 := hrem

end Minimality.ChainTails2