module

public import Minimality.ChainAssembly

/-!
# HT233 (`A321` / `A322`): Tail & Glue Reductions in `ChainTails.lean`

Imports `Minimality.ChainAssembly` (leaving `Minimality.lean` and existing files untouched)
and reduces the `v50` open-statement pieces:
1. `ChainTailG11` (`A322` Sec. 1): proves `n4_V025_eq`, `g11_n4_V025_neg_of_lt`
   (`O4 * O5 < b * f → ⟪F.N 4, V025 x⟫ < 0`), `g11_236_down` (`G5_236_down` in geometric form),
   `unit_cube_p_lt_one` (`A321` Sec. 1(A)), and `chainTailG11_of_G11b`.
2. `ChainTailG12` (`A322` Sec. 2): proves `pi24` symmetry reduction to `BoxL1 ∧ BoxR2`,
   `g12a_236_down_at_V4` (`A' > delta' → 236` strictly DOWN at `V_4`),
   `g12b_126_up_at_V4` (`A' ≤ delta' → 126` strictly UP at `V_4`), and `chainTailG12_of_rem`.
3. `ChainGlueG9_126_N5up` (`A320` Flagged Extra 2): proves `0 ≤ delta012 x → 0 < ⟪F.N 5, V025 x⟫`
   and splits off the strict negative-`delta` sliver as `ChainGlueG9_126_N5up_negDelta`.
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
open Minimality.ChainAssembly

namespace Minimality.ChainTails

/-! ### 0. Common `O3, O4, O5 > 0` and `V025` inner-product identities -/

private theorem O4_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : Minimality.T24.CbarIn x)
    (hb : 0 < Yf x 4 1) : 0 < Yf x 4 0 + Yf x 4 2 - 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 4
  have h0 : Yf x 4 0 = oblX0 x 4 := by simp [Yf, hob]
  have h1 : Yf x 4 1 = oblX2 x 4 := by simp [Yf, hob]
  have h2 : Yf x 4 2 = oblX6 x 4 := by simp [Yf, hob]
  have ho4 : 0 < (Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1 := by
    rw [h0, h1, h2]; exact hC.2.1
  exact (div_pos_iff.mp ho4).resolve_right (fun ⟨_, h⟩ => by linarith) |>.1

private theorem O5_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : Minimality.T24.CbarIn x)
    (hf : 0 < Yf x 5 2) : 0 < Yf x 5 0 + Yf x 5 1 - 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 5
  have h0 : Yf x 5 0 = oblX0 x 5 := by simp [Yf, hob]
  have h1 : Yf x 5 1 = oblX2 x 5 := by simp [Yf, hob]
  have h2 : Yf x 5 2 = oblX6 x 5 := by simp [Yf, hob]
  have ho5 : 0 < (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 := by
    rw [h0, h1, h2]; exact hC.2.2.1
  exact (div_pos_iff.mp ho5).resolve_right (fun ⟨_, h⟩ => by linarith) |>.1

private theorem O3_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : Minimality.T24.CbarIn x)
    (hp : 0 < Yf x 3 0) : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 3
  have h0 : Yf x 3 0 = oblX0 x 3 := by simp [Yf, hob]
  have h1 : Yf x 3 1 = oblX2 x 3 := by simp [Yf, hob]
  have h2 : Yf x 3 2 = oblX6 x 3 := by simp [Yf, hob]
  have ho3 : 0 < (Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0 := by
    rw [h0, h1, h2]; exact hC.1
  exact (div_pos_iff.mp ho3).resolve_right (fun ⟨_, h⟩ => by linarith) |>.1

private theorem yf_pi24_swap {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (u v : Fin 7)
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

/-- **A322 Sec. 1 identity for `F.N 4` at `V025 x`:**
`⟪F.N 4, V025 x⟫ = -((-F.f 4 (x 1)) / Yf x 4 1) * (A*b*(O5+f) + B*(b*f - O4*O5) + (b+O4)*f*δ)`. -/
public theorem n4_V025_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hb : 0 < Yf x 4 1) (hf : 0 < Yf x 5 2) :
    let b := Yf x 4 1
    let f := Yf x 5 2
    let O4 := Yf x 4 0 + Yf x 4 2 - 1
    let O5 := Yf x 5 0 + Yf x 5 1 - 1
    ⟪F.N 4, V025 x⟫ = -((-F.f 4 (x 1)) / b) *
      (A025 x * b * (O5 + f) + B025 x * (b * f - O4 * O5) + (b + O4) * f * delta012 x) := by
  intro b f O4 O5
  have ev44 : F.f 4 (x 4) - F.f 4 (x 1) =
      Yf x 4 0 * (F.f 4 (x 0) - F.f 4 (x 1)) + Yf x 4 1 * (F.f 4 (x 2) - F.f 4 (x 1)) +
        Yf x 4 2 * (F.f 4 (x 6) - F.f 4 (x 1)) := by
    have h4 := Minimality.Frame.frame_eq x 1 0 2 6 (Minimality.T24.TailCerts.frameE_det_ne_of_fac F) 4
    have hsub : x 4 - x 1 =
        Yf x 4 0 • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + Yf x 4 2 • (x 6 - x 1) := by
      rw [sub_eq_iff_eq_add']; simpa [Yf, Minimality.TailR0Cells.emb_frameE_eq] using h4
    have hdot := congrArg (fun v => ⟪F.N 4, v⟫) hsub
    simpa [F.inner_sub, inner_add_right, real_inner_smul_right] using hdot
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev44
  have h42 : b * ⟪F.N 4, x 2 - x 1⟫ = -O4 * (-F.f 4 (x 1)) := by
    rw [F.inner_sub]; dsimp only [b, O4]; linear_combination -ev44
  have hbnz : b ≠ 0 := hb.ne'
  have hfnz : f ≠ 0 := hf.ne'
  have ho5 : o5_of x = O5 / f := by dsimp only [f, O5]; rw [o5_of]
  have h42' : ⟪F.N 4, x 2 - x 1⟫ = (-O4 / b) * (-F.f 4 (x 1)) := by
    field_simp [hbnz]; linear_combination h42
  rw [V025, Minimality.TailR0Cells.emb_frameE_eq, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub 4 0 1, F.zero 4 0 (by decide), zero_sub,
    F.inner_sub 4 6 1, F.zero 4 6 (by decide), zero_sub, h42', ho5]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hbnz, hfnz]
  ring

/-- Exact geometric identity for `⟪F.N 7, V025 x⟫` (`A320` `[G5]`):
`⟪F.N 7, V025 x⟫ = -((-F.f 7 (x 1)) / p) * ((O5 + f) * F7_scaled + f * (p + O3) * (A025 x - delta012 x))`
where `F7_scaled = (p / (-F.f 7 (x 1))) * ⟪F.N 7, V012 x⟫`. -/
private theorem n7_V025_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hp : 0 < Yf x 3 0) (hf : 0 < Yf x 5 2) :
    let p := Yf x 3 0
    let f := Yf x 5 2
    let O3 := Yf x 3 1 + Yf x 3 2 - 1
    let O5 := Yf x 5 0 + Yf x 5 1 - 1
    let F7 := (p / (-F.f 7 (x 1))) * ⟪F.N 7, V012 x⟫
    ⟪F.N 7, V025 x⟫ = -((-F.f 7 (x 1)) / p) *
      ((O5 + f) * F7 + f * (p + O3) * (A025 x - delta012 x)) := by
  intro p f O3 O5 F7
  have ev73 : F.f 7 (x 3) - F.f 7 (x 1) =
      Yf x 3 0 * (F.f 7 (x 0) - F.f 7 (x 1)) + Yf x 3 1 * (F.f 7 (x 2) - F.f 7 (x 1)) +
        Yf x 3 2 * (F.f 7 (x 6) - F.f 7 (x 1)) := by
    have h3 := Minimality.Frame.frame_eq x 1 0 2 6 (Minimality.T24.TailCerts.frameE_det_ne_of_fac F) 3
    have hsub : x 3 - x 1 =
        Yf x 3 0 • (x 0 - x 1) + Yf x 3 1 • (x 2 - x 1) + Yf x 3 2 • (x 6 - x 1) := by
      rw [sub_eq_iff_eq_add']; simpa [Yf, Minimality.TailR0Cells.emb_frameE_eq] using h3
    have hdot := congrArg (fun v => ⟪F.N 7, v⟫) hsub
    simpa [F.inner_sub, inner_add_right, real_inner_smul_right] using hdot
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev73
  have h70 : p * ⟪F.N 7, x 0 - x 1⟫ = -O3 * (-F.f 7 (x 1)) := by
    rw [F.inner_sub]; dsimp only [p, O3]; linear_combination -ev73
  have hpnz : p ≠ 0 := hp.ne'
  have hfnz : f ≠ 0 := hf.ne'
  have ho5 : o5_of x = O5 / f := by dsimp only [f, O5]; rw [o5_of]
  have h70' : ⟪F.N 7, x 0 - x 1⟫ = (-O3 / p) * (-F.f 7 (x 1)) := by
    field_simp [hpnz]; linear_combination h70
  have hV_eq : F7 = p * B025 x - O3 * A025 x := by
    dsimp only [F7, A025, B025]
    rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 7 2 1, F.zero 7 2 (by decide), zero_sub, h70']
    have hk7 : F.f 7 (x 1) ≠ 0 := (F.neg 7 1 (by decide)).ne
    change (p / (-F.f 7 (x 1))) * ((Gm x 1 1 - Gm x 0 1) * ((-O3 / p) * (-F.f 7 (x 1))) +
      (Gm x 0 0 - Gm x 0 1) * (-F.f 7 (x 1))) =
      p * (Gm x 0 0 - Gm x 0 1) - O3 * (Gm x 1 1 - Gm x 0 1)
    field_simp [hpnz, hk7]
    ring
  rw [V025, Minimality.TailR0Cells.emb_frameE_eq, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub 7 2 1, F.zero 7 2 (by decide), zero_sub,
    F.inner_sub 7 6 1, F.zero 7 6 (by decide), zero_sub, h70', ho5, hV_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  dsimp only [A025, B025, delta012]
  field_simp [hpnz, hfnz]
  ring

/-! ### 1. `ChainTailG11` (`A322` Sec. 1 + `A321` Sec. 1(A)) -/

/-- **A322 Sec. 1:** When `O4 * O5 < b * f` and `0 ≤ delta012 x` under `OB1 x`,
`046` (`F.N 4`) is strictly DOWN at `V025 x`. -/
public theorem g11_n4_V025_neg_of_lt {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : OB1 x) (hC : Minimality.T24.CbarIn x)
    (hb : 0 < Yf x 4 1) (hf : 0 < Yf x 5 2) (hdel : 0 ≤ delta012 x)
    (hlt : (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) < Yf x 4 1 * Yf x 5 2) :
    ⟪F.N 4, V025 x⟫ < 0 := by
  obtain ⟨hA, hB, _hM22, _hmu⟩ := v012_pos_of_ob1 F hO
  have hO4 := O4_pos F hC hb
  have hO5 := O5_pos F hC hf
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  rw [n4_V025_eq F hb hf]
  have h1 : 0 < A025 x * Yf x 4 1 * ((Yf x 5 0 + Yf x 5 1 - 1) + Yf x 5 2) :=
    mul_pos (mul_pos hA hb) (add_pos hO5 hf)
  have h2 : 0 < B025 x * (Yf x 4 1 * Yf x 5 2 - (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1)) :=
    mul_pos hB (sub_pos.mpr hlt)
  have h3 : 0 ≤ (Yf x 4 1 + (Yf x 4 0 + Yf x 4 2 - 1)) * Yf x 5 2 * delta012 x :=
    mul_nonneg (mul_nonneg (add_pos hb hO4).le hf.le) hdel
  have hpos : 0 < A025 x * Yf x 4 1 * ((Yf x 5 0 + Yf x 5 1 - 1) + Yf x 5 2) +
      B025 x * (Yf x 4 1 * Yf x 5 2 - (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1)) +
      (Yf x 4 1 + (Yf x 4 0 + Yf x 4 2 - 1)) * Yf x 5 2 * delta012 x := by linarith
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hk4 hb)) hpos

/-- **A320 / A322 `[G5]` (geometric):** On `CoreRestDomain ∩ BoxL2 ∩ BoxR2`,
`236` is strictly DOWN at `V025 x` or at `V025 (x ∘ pi24)`. -/
public theorem g11_236_down {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hL2 : BoxL2 x F) (hR2 : BoxR2 x F) :
    ⟪F.N 7, V025 x⟫ < 0 ∨ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 := by
  have hO := hCR.1
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hs := hCR.2.2.2.2.1
  have ht := hCR.2.2.2.2.2.1
  have hx3 := hCR.2.2.2.2.2.2.1
  have H := Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3
  have hp : 0 < Yf x 3 0 := H.p30
  have hb : 0 < Yf x 4 1 := H.p41
  have hf : 0 < Yf x 5 2 := H.p52
  have hO3 := O3_pos F hCR.2.1.1.1 hp
  have hO4 := O4_pos F hCR.2.1.1.1 hb
  have hO5 := O5_pos F hCR.2.1.1.1 hf
  have hx3' : (x ∘ pi24) 3 - (x ∘ pi24) 0 =
      t • ((x ∘ pi24) 4 - (x ∘ pi24) 0) + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
    simp only [Function.comp_apply, pi24]
    change x 3 - x 0 = t • (x 5 - x 0) + s • (x 4 - x 0)
    rw [hx3]; abel
  have H' := Minimality.T24.ResidueRows.facts_of_fac (sym24 F) ht hs hx3'
  have hk7 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  have hk7' : 0 < -(sym24 F).f 7 ((x ∘ pi24) 1) := neg_pos.mpr ((sym24 F).neg 7 1 (by decide))
  have hg11 : 0 < Gm x 1 1 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr
      (sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hg22 : 0 < Gm x 2 2 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr
      (sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hu12 : 0 ≤ -Gm x 1 2 := by
    simpa [Gm, frameGram] using neg_nonneg.mpr hO.2.2
  -- Mirror identities between (x ∘ pi24, sym24 F) and x
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hE' := Minimality.T24.TailCerts.frameE_det_ne_of_fac (sym24 F)
  have hy3 : Yf (x ∘ pi24) 3 0 = Yf x 3 0 ∧ Yf (x ∘ pi24) 3 1 = Yf x 3 2 ∧
      Yf (x ∘ pi24) 3 2 = Yf x 3 1 := by
    have h3p := Minimality.Frame.frame_eq (x ∘ pi24) 1 0 2 6 hE' 3
    have h3 := Minimality.Frame.frame_eq x 1 0 2 6 hE 3
    have hemb : Minimality.RimCell.emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 3) =
        Minimality.RimCell.emb (frameE x 1 0 2 6) (Yf x 3) := by
      have h3x : (x ∘ pi24) 3 = x 3 := rfl
      have h1x : (x ∘ pi24) 1 = x 1 := rfl
      rw [h3x, h1x] at h3p
      exact add_left_cancel (h3p.symm.trans h3)
    have hmul : Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 3) =
        Matrix.mulVec (frameE x 1 0 2 6) (Yf x 3) := congrArg WithLp.ofLp hemb
    let z : Fin 3 → ℝ := ![Yf (x ∘ pi24) 3 0, Yf (x ∘ pi24) 3 2, Yf (x ∘ pi24) 3 1]
    have hz : Matrix.mulVec (frameE x 1 0 2 6) z =
        Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 3) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply,
        Function.comp_apply, pi24, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
    have hzu : z = Yf x 3 := by
      have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hE
      have hinv := congrArg (Matrix.mulVec (frameE x 1 0 2 6)⁻¹) (hz.trans hmul)
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hinv
    exact ⟨congrFun hzu 0, congrFun hzu 2, congrFun hzu 1⟩
  have hy4 : Yf (x ∘ pi24) 4 0 = Yf x 5 0 ∧ Yf (x ∘ pi24) 4 1 = Yf x 5 2 ∧
      Yf (x ∘ pi24) 4 2 = Yf x 5 1 := by
    have h4p := Minimality.Frame.frame_eq (x ∘ pi24) 1 0 2 6 hE' 4
    have h5 := Minimality.Frame.frame_eq x 1 0 2 6 hE 5
    have hemb : Minimality.RimCell.emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 4) =
        Minimality.RimCell.emb (frameE x 1 0 2 6) (Yf x 5) := by
      have h4x : (x ∘ pi24) 4 = x 5 := rfl
      have h1x : (x ∘ pi24) 1 = x 1 := rfl
      rw [h4x, h1x] at h4p
      exact add_left_cancel (h4p.symm.trans h5)
    have hmul : Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 4) =
        Matrix.mulVec (frameE x 1 0 2 6) (Yf x 5) := congrArg WithLp.ofLp hemb
    let z : Fin 3 → ℝ := ![Yf (x ∘ pi24) 4 0, Yf (x ∘ pi24) 4 2, Yf (x ∘ pi24) 4 1]
    have hz : Matrix.mulVec (frameE x 1 0 2 6) z =
        Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 4) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply,
        Function.comp_apply, pi24, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
    have hzu : z = Yf x 5 := by
      have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hE
      have hinv := congrArg (Matrix.mulVec (frameE x 1 0 2 6)⁻¹) (hz.trans hmul)
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hinv
    exact ⟨congrFun hzu 0, congrFun hzu 2, congrFun hzu 1⟩
  have hy5 : Yf (x ∘ pi24) 5 0 = Yf x 4 0 ∧ Yf (x ∘ pi24) 5 1 = Yf x 4 2 ∧
      Yf (x ∘ pi24) 5 2 = Yf x 4 1 := by
    have h5p := Minimality.Frame.frame_eq (x ∘ pi24) 1 0 2 6 hE' 5
    have h4 := Minimality.Frame.frame_eq x 1 0 2 6 hE 4
    have hemb : Minimality.RimCell.emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 5) =
        Minimality.RimCell.emb (frameE x 1 0 2 6) (Yf x 4) := by
      have h5x : (x ∘ pi24) 5 = x 4 := rfl
      have h1x : (x ∘ pi24) 1 = x 1 := rfl
      rw [h5x, h1x] at h5p
      exact add_left_cancel (h5p.symm.trans h4)
    have hmul : Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 5) =
        Matrix.mulVec (frameE x 1 0 2 6) (Yf x 4) := congrArg WithLp.ofLp hemb
    let z : Fin 3 → ℝ := ![Yf (x ∘ pi24) 5 0, Yf (x ∘ pi24) 5 2, Yf (x ∘ pi24) 5 1]
    have hz : Matrix.mulVec (frameE x 1 0 2 6) z =
        Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 5) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply,
        Function.comp_apply, pi24, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
    have hzu : z = Yf x 4 := by
      have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hE
      have hinv := congrArg (Matrix.mulVec (frameE x 1 0 2 6)⁻¹) (hz.trans hmul)
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hinv
    exact ⟨congrFun hzu 0, congrFun hzu 2, congrFun hzu 1⟩
  have hg01 : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := by simp [Gm, frameGram, pi24]
  have hg02 : Gm (x ∘ pi24) 0 2 = Gm x 0 1 := by simp [Gm, frameGram, pi24]
  have hg11p : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := by simp [Gm, frameGram, pi24]
  have hg12 : Gm (x ∘ pi24) 1 2 = Gm x 1 2 := by simp [Gm, frameGram, pi24, real_inner_comm]
  have h5_eq := n7_V025_eq F hp hf
  have h4_eq := n7_V025_eq (sym24 F) H'.p30 H'.p52
  rw [hy3.1, hy3.2.1, hy3.2.2, hy5.1, hy5.2.1, hy5.2.2] at h4_eq
  have hA025p : A025 (x ∘ pi24) = Gm x 2 2 + (-Gm x 0 2) := by
    dsimp only [A025]; rw [hg11p, hg01]; ring
  have hdelp : delta012 (x ∘ pi24) = (-Gm x 0 1) - (-Gm x 1 2) := by
    dsimp only [delta012]; rw [hg02, hg12]
  have hF7 : 0 ≤ (Yf x 3 0 / (-F.f 7 (x 1))) * ⟪F.N 7, V012 x⟫ :=
    mul_nonneg (div_pos hp hk7).le hL2.2.le
  have hFp7 : 0 ≤ (Yf x 3 0 / (-(sym24 F).f 7 ((x ∘ pi24) 1))) * ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫ :=
    mul_nonneg (div_pos hp hk7').le hR2.2.le
  have hG5 := G5_236_down hg11 hg22 hu12 hb hf (add_pos hp hO3) (add_pos hf hO5) (add_pos hb hO4)
    hF7 hFp7
    (neg_n7V5 := ((Yf x 5 0 + Yf x 5 1 - 1) + Yf x 5 2) *
      ((Yf x 3 0 / (-F.f 7 (x 1))) * ⟪F.N 7, V012 x⟫) +
      Yf x 5 2 * (Yf x 3 0 + (Yf x 3 1 + Yf x 3 2 - 1)) *
        ((Gm x 1 1 + (-Gm x 0 1)) - ((-Gm x 0 2) - (-Gm x 1 2))))
    (neg_n7V4 := ((Yf x 4 0 + Yf x 4 2 - 1) + Yf x 4 1) *
      ((Yf x 3 0 / (-(sym24 F).f 7 ((x ∘ pi24) 1))) * ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫) +
      Yf x 4 1 * (Yf x 3 0 + (Yf x 3 1 + Yf x 3 2 - 1)) *
        ((Gm x 2 2 + (-Gm x 0 2)) - ((-Gm x 0 1) - (-Gm x 1 2))))
    rfl rfl
  rcases hG5 with h5 | h4
  · left
    rw [h5_eq]
    have hA_eq : A025 x - delta012 x = (Gm x 1 1 + (-Gm x 0 1)) - ((-Gm x 0 2) - (-Gm x 1 2)) := by
      dsimp only [A025, delta012]; ring
    rw [hA_eq]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hk7 hp)) h5
  · right
    rw [h4_eq, hA025p, hdelp]
    have hadd : Yf x 4 0 + Yf x 4 2 - 1 + Yf x 4 1 = Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1 := by ring
    have hO3sym : Yf x 3 2 + Yf x 3 1 - 1 = Yf x 3 1 + Yf x 3 2 - 1 := by ring
    rw [← hO3sym] at h4
    have hpos : 0 < (Yf x 4 0 + Yf x 4 2 - 1 + Yf x 4 1) *
        (Yf x 3 0 / -(sym24 F).f 7 ((x ∘ pi24) 1) * ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫) +
        Yf x 4 1 * (Yf x 3 0 + (Yf x 3 2 + Yf x 3 1 - 1)) *
        (Gm x 2 2 + -Gm x 0 2 - (-Gm x 0 1 - -Gm x 1 2)) := h4
    have hpos' : 0 < ((Yf x 4 0 + Yf x 4 2 - 1) + Yf x 4 1) *
        ((Yf x 3 0 / (-(sym24 F).f 7 ((x ∘ pi24) 1))) * ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫) +
        Yf x 4 1 * (Yf x 3 0 + (Yf x 3 2 + Yf x 3 1 - 1)) *
        ((Gm x 2 2 + (-Gm x 0 2)) - ((-Gm x 0 1) - (-Gm x 1 2))) := hpos
    have hpos'' : 0 < ((Yf x 4 0 + Yf x 4 2 - 1) + Yf x 4 1) *
        ((Yf x 3 0 / (-(sym24 F).f 7 ((x ∘ pi24) 1))) * ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫) +
        Yf x 4 1 * (Yf x 3 0 + (Yf x 3 2 + Yf x 3 1 - 1)) *
        (Gm x 2 2 + (-Gm x 0 2) - ((-Gm x 0 1) - (-Gm x 1 2))) := hpos'
    have heq' : (Yf x 4 0 + Yf x 4 2 - 1 + Yf x 4 1) = (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1) := by ring
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hk7' hp)) (by linarith)

/-- **A321 Sec. 1(A) Unit-Cube Exclusion (3-line coordinate bound):**
If `a + b < 1` and `d + f < 1` (`0 < b, f` and `0 < s, t`) on `[Quad]`, then `p < 1` automatically. -/
public theorem unit_cube_p_lt_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (_hb : 0 < Yf x 4 1) (_hf : 0 < Yf x 5 2)
    (hab : Yf x 4 0 + Yf x 4 1 < 1) (hdf : Yf x 5 0 + Yf x 5 2 < 1) :
    Yf x 3 0 < 1 := by
  have ha : Yf x 4 0 < 1 := by linarith
  have hd : Yf x 5 0 < 1 := by linarith
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have h3 := Minimality.Frame.frame_eq x 1 0 2 6 hE 3
  have h4 := Minimality.Frame.frame_eq x 1 0 2 6 hE 4
  have h5 := Minimality.Frame.frame_eq x 1 0 2 6 hE 5
  have hemb : Minimality.RimCell.emb (frameE x 1 0 2 6) (Yf x 3) =
      Minimality.RimCell.emb (frameE x 1 0 2 6)
        ((1 - s - t) • ![1, 0, 0] + s • Yf x 4 + t • Yf x 5) := by
    have hsub : x 3 - x 1 =
        (1 - s - t) • (x 0 - x 1) + s • (x 4 - x 1) + t • (x 5 - x 1) := by
      have hx3' : x 3 - x 1 = (x 0 - x 1) + (x 3 - x 0) := by abel
      rw [hx3', hx3]; module
    have h0 : x 0 - x 1 = Minimality.RimCell.emb (frameE x 1 0 2 6) ![1, 0, 0] := by
      rw [Minimality.TailR0Cells.emb_frameE_eq]; simp
    have h3' : x 3 - x 1 = Minimality.RimCell.emb (frameE x 1 0 2 6) (Yf x 3) := by
      rw [sub_eq_iff_eq_add']; simpa [Yf, Minimality.TailR0Cells.emb_frameE_eq] using h3
    have h4' : x 4 - x 1 = Minimality.RimCell.emb (frameE x 1 0 2 6) (Yf x 4) := by
      rw [sub_eq_iff_eq_add']; simpa [Yf, Minimality.TailR0Cells.emb_frameE_eq] using h4
    have h5' : x 5 - x 1 = Minimality.RimCell.emb (frameE x 1 0 2 6) (Yf x 5) := by
      rw [sub_eq_iff_eq_add']; simpa [Yf, Minimality.TailR0Cells.emb_frameE_eq] using h5
    rw [← h3', hsub, h0, h4', h5', Minimality.TailR0Cells.emb_frameE_eq,
      Minimality.TailR0Cells.emb_frameE_eq, Minimality.TailR0Cells.emb_frameE_eq,
      Minimality.TailR0Cells.emb_frameE_eq]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hmul : Matrix.mulVec (frameE x 1 0 2 6) (Yf x 3) =
      Matrix.mulVec (frameE x 1 0 2 6)
        ((1 - s - t) • ![1, 0, 0] + s • Yf x 4 + t • Yf x 5) := congrArg WithLp.ofLp hemb
  have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hE
  have hinv := congrArg (Matrix.mulVec (frameE x 1 0 2 6)⁻¹) hmul
  have hvec : Yf x 3 = (1 - s - t) • ![1, 0, 0] + s • Yf x 4 + t • Yf x 5 := by
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hinv
  have hp_eq : Yf x 3 0 = 1 + s * (Yf x 4 0 - 1) + t * (Yf x 5 0 - 1) := by
    have h0 := congrFun hvec 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0
    linarith
  nlinarith

/-- Residual `ChainTailG11b` (Case `(11b)` `H_5(x6) > 1 ∨ H_4(x2) > 1` and the `O4*O5 < b*f`
`Quad (D,U)/(U,D)` residual when `G4` and `G5` hit opposite views). -/
@[expose] public def ChainTailG11b : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    BoxL2 x F → BoxR2 x F →
    (LC126Fail x F ∨ LC126Tie x F) →
    (⟪F.N 7, V025 x⟫ < 0 ∨ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0) →
    False

public theorem chainTailG11_of_G11b (h11b : ChainTailG11b) : ChainTailG11 := by
  intro x F s t hCR hL2 hR2 hFail126
  exact h11b x F s t hCR hL2 hR2 hFail126 (g11_236_down hCR hL2 hR2)

/-! ### 2. `ChainTailG12` (`A322` Sec. 2) -/

/-- **A322 Sec. 2 Case `(12a)` (`A' > delta'`):**
On `CoreRestDomain ∩ BoxR2` with `delta' < A'`, `236` is strictly DOWN at `V_4` (`V025 (x ∘ pi24)`). -/
public theorem g12a_236_down_at_V4 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hR2 : BoxR2 x F)
    (hAp_gt : (-Gm x 0 1) - (-Gm x 1 2) < Gm x 2 2 + (-Gm x 0 2)) :
    ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 := by
  have hs := hCR.2.2.2.2.1
  have ht := hCR.2.2.2.2.2.1
  have hx3 := hCR.2.2.2.2.2.2.1
  have hx3' : (x ∘ pi24) 3 - (x ∘ pi24) 0 =
      t • ((x ∘ pi24) 4 - (x ∘ pi24) 0) + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
    simp only [Function.comp_apply, pi24]
    change x 3 - x 0 = t • (x 5 - x 0) + s • (x 4 - x 0)
    rw [hx3]; abel
  have H' := Minimality.T24.ResidueRows.facts_of_fac (sym24 F) ht hs hx3'
  have hp' := H'.p30
  have hf' := H'.p52
  have hO3' : 0 < Yf (x ∘ pi24) 3 1 + Yf (x ∘ pi24) 3 2 - 1 := by
    have hO3 := O3_pos F hCR.2.1.1.1 (Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3).p30
    obtain ⟨_, h31, h32⟩ := yf_pi24_swap F 3 3 rfl
    rw [h31, h32]; linarith
  have hO5' : 0 < Yf (x ∘ pi24) 5 0 + Yf (x ∘ pi24) 5 1 - 1 := by
    have hO4 := O4_pos F hCR.2.1.1.1 (Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3).p41
    obtain ⟨h50, h51, _⟩ := yf_pi24_swap F 5 4 rfl
    rw [h50, h51]; exact hO4
  have hk7' : 0 < -(sym24 F).f 7 ((x ∘ pi24) 1) := neg_pos.mpr ((sym24 F).neg 7 1 (by decide))
  have hg01 : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := by simp [Gm, frameGram, pi24]
  have hg02 : Gm (x ∘ pi24) 0 2 = Gm x 0 1 := by simp [Gm, frameGram, pi24]
  have hg11p : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := by simp [Gm, frameGram, pi24]
  have hg12 : Gm (x ∘ pi24) 1 2 = Gm x 1 2 := by simp [Gm, frameGram, pi24, real_inner_comm]
  have hA_diff : 0 < A025 (x ∘ pi24) - delta012 (x ∘ pi24) := by
    dsimp only [A025, delta012]
    rw [hg11p, hg01, hg02, hg12]
    linarith
  rw [n7_V025_eq (sym24 F) hp' hf']
  have hF7' : 0 ≤ (Yf (x ∘ pi24) 3 0 / -(sym24 F).f 7 ((x ∘ pi24) 1)) * ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫ :=
    mul_nonneg (div_pos hp' hk7').le hR2.2.le
  have h1 : 0 ≤ (Yf (x ∘ pi24) 5 0 + Yf (x ∘ pi24) 5 1 - 1 + Yf (x ∘ pi24) 5 2) *
      ((Yf (x ∘ pi24) 3 0 / -(sym24 F).f 7 ((x ∘ pi24) 1)) * ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫) :=
    mul_nonneg (add_pos hO5' hf').le hF7'
  have h2 : 0 < Yf (x ∘ pi24) 5 2 * (Yf (x ∘ pi24) 3 0 + (Yf (x ∘ pi24) 3 1 + Yf (x ∘ pi24) 3 2 - 1)) *
      (A025 (x ∘ pi24) - delta012 (x ∘ pi24)) :=
    mul_pos (mul_pos hf' (add_pos hp' hO3')) hA_diff
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hk7' hp')) (by linarith)

/-- **A322 Sec. 2 Case `(12b)` (`A' ≤ delta'`):**
When `A' ≤ delta'`, `126` (`(sym24 F).N 5`) is strictly UP at `V_4` (`V025 (x ∘ pi24)`). -/
public theorem g12b_126_up_at_V4 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t)
    (hAp_le : Gm x 2 2 + (-Gm x 0 2) ≤ (-Gm x 0 1) - (-Gm x 1 2)) :
    0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ := by
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hCR.1
  have hs := hCR.2.2.2.2.1
  have ht := hCR.2.2.2.2.2.1
  have hx3 := hCR.2.2.2.2.2.2.1
  have hx3' : (x ∘ pi24) 3 - (x ∘ pi24) 0 =
      t • ((x ∘ pi24) 4 - (x ∘ pi24) 0) + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
    simp only [Function.comp_apply, pi24]
    change x 3 - x 0 = t • (x 5 - x 0) + s • (x 4 - x 0)
    rw [hx3]; abel
  have H' := Minimality.T24.ResidueRows.facts_of_fac (sym24 F) ht hs hx3'
  have hf' := H'.p52
  have hO5' : 0 < Yf (x ∘ pi24) 5 0 + Yf (x ∘ pi24) 5 1 - 1 := by
    have hO4 := O4_pos F hCR.2.1.1.1 (Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3).p41
    obtain ⟨h50, h51, _⟩ := yf_pi24_swap F 5 4 rfl
    rw [h50, h51]; exact hO4
  have ho5' : 0 < o5_of (x ∘ pi24) := by rw [o5_of]; exact div_pos hO5' hf'
  obtain ⟨hA', _, _, _⟩ := v012_pos_of_ob1 (sym24 F) hO'
  have hg01 : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := by simp [Gm, frameGram, pi24]
  have hg02 : Gm (x ∘ pi24) 0 2 = Gm x 0 1 := by simp [Gm, frameGram, pi24]
  have hg11p : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := by simp [Gm, frameGram, pi24]
  have hg12 : Gm (x ∘ pi24) 1 2 = Gm x 1 2 := by simp [Gm, frameGram, pi24, real_inner_comm]
  have hA'_pos : 0 < Gm x 2 2 + (-Gm x 0 2) := by
    have : A025 (x ∘ pi24) = Gm x 2 2 + (-Gm x 0 2) := by dsimp only [A025]; rw [hg11p, hg01]; ring
    linarith
  have hdelp_pos : 0 < delta012 (x ∘ pi24) := by
    dsimp only [delta012]; rw [hg02, hg12]; linarith
  have hN5 : ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ =
      (-(sym24 F).f 5 ((x ∘ pi24) 0)) *
        (Yf (x ∘ pi24) 5 2 * (A025 (x ∘ pi24) * o5_of (x ∘ pi24) + delta012 (x ∘ pi24))) := by
    rw [V025, Minimality.TailR0Cells.emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      (sym24 F).inner_sub 5 0 1, (sym24 F).zero 5 1 (by decide), sub_zero,
      (sym24 F).inner_sub 5 2 1, (sym24 F).zero 5 2 (by decide), (sym24 F).zero 5 1 (by decide), sub_self,
      (sym24 F).inner_sub 5 6 1, (sym24 F).zero 5 6 (by decide), (sym24 F).zero 5 1 (by decide), sub_self]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hN5]
  exact mul_pos (neg_pos.mpr ((sym24 F).neg 5 0 (by decide)))
    (mul_pos hf' (add_pos (mul_pos hA' ho5') hdelp_pos))

/-- **A322 Sec. 2 Case `(12a)` on `BoxL2 ∧ BoxR1` (`A > delta`):**
On `CoreRestDomain ∩ BoxL2` with `delta < A`, `236` is strictly DOWN at `V_5` (`V025 x`). -/
public theorem g12a_236_down_at_V5 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hL2 : BoxL2 x F)
    (hA_gt : (-Gm x 0 2) - (-Gm x 1 2) < Gm x 1 1 + (-Gm x 0 1)) :
    ⟪F.N 7, V025 x⟫ < 0 := by
  have hs := hCR.2.2.2.2.1
  have ht := hCR.2.2.2.2.2.1
  have hx3 := hCR.2.2.2.2.2.2.1
  have H := Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3
  have hp := H.p30
  have hf := H.p52
  have hO3 := O3_pos F hCR.2.1.1.1 hp
  have hO5 := O5_pos F hCR.2.1.1.1 hf
  have hk7 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  have hA_diff : 0 < A025 x - delta012 x := by
    dsimp only [A025, delta012]; linarith
  rw [n7_V025_eq F hp hf]
  have hF7 : 0 ≤ (Yf x 3 0 / -F.f 7 (x 1)) * ⟪F.N 7, V012 x⟫ :=
    mul_nonneg (div_pos hp hk7).le hL2.2.le
  have h1 : 0 ≤ (Yf x 5 0 + Yf x 5 1 - 1 + Yf x 5 2) *
      ((Yf x 3 0 / -F.f 7 (x 1)) * ⟪F.N 7, V012 x⟫) :=
    mul_nonneg (add_pos hO5 hf).le hF7
  have h2 : 0 < Yf x 5 2 * (Yf x 3 0 + (Yf x 3 1 + Yf x 3 2 - 1)) * (A025 x - delta012 x) :=
    mul_pos (mul_pos hf (add_pos hp hO3)) hA_diff
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hk7 hp)) (by linarith)

/-- Residual `ChainTailG12_12a`: Case `(12a)` (`A' > delta'` on `BoxL1 ∧ BoxR2`, or `A > delta` on
`BoxL2 ∧ BoxR1`), where `236` is strictly DOWN at `V_4` (resp. `V_5`). -/
@[expose] public def ChainTailG12_12a : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    (LC126Fail x F ∨ LC126Tie x F) →
    ((BoxL1 x F ∧ BoxR2 x F ∧ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0) ∨
     (BoxL2 x F ∧ BoxR1 x F ∧ ⟪F.N 7, V025 x⟫ < 0)) → False

/-- Residual `ChainTailG12_12b`: Case `(12b)` (`A' ≤ delta'` on `BoxL1 ∧ BoxR2`, or `A ≤ delta` on
`BoxL2 ∧ BoxR1`), where `126` is strictly UP at `V_4` (resp. `V_5`). -/
@[expose] public def ChainTailG12_12b : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    (LC126Fail x F ∨ LC126Tie x F) →
    ((BoxL1 x F ∧ BoxR2 x F ∧ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫) ∨
     (BoxL2 x F ∧ BoxR1 x F ∧ 0 < ⟪F.N 5, V025 x⟫)) → False

public theorem chainTailG12_of_split (h12a : ChainTailG12_12a) (h12b : ChainTailG12_12b) :
    ChainTailG12 := by
  intro x F s t hCR hBox hFail126
  rcases hBox with ⟨hL1, hR2⟩ | ⟨hL2, hR1⟩
  · rcases lt_or_ge ((-Gm x 0 1) - (-Gm x 1 2)) (Gm x 2 2 + (-Gm x 0 2)) with hlt | hle
    · exact h12a x F s t hCR hFail126 (Or.inl ⟨hL1, hR2, g12a_236_down_at_V4 hCR hR2 hlt⟩)
    · exact h12b x F s t hCR hFail126 (Or.inl ⟨hL1, hR2, g12b_126_up_at_V4 hCR hle⟩)
  · rcases lt_or_ge ((-Gm x 0 2) - (-Gm x 1 2)) (Gm x 1 1 + (-Gm x 0 1)) with hlt | hle
    · exact h12a x F s t hCR hFail126 (Or.inr ⟨hL2, hR1, g12a_236_down_at_V5 hCR hL2 hlt⟩)
    · have hO := hCR.1
      obtain ⟨hA, _, _, _⟩ := v012_pos_of_ob1 F hO
      have hdel_nonneg : 0 ≤ delta012 x := by
        dsimp only [delta012]
        have hA_pos : 0 < Gm x 1 1 + (-Gm x 0 1) := by linarith
        linarith
      have H := Minimality.T24.ResidueRows.facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
      have hN5 : 0 < ⟪F.N 5, V025 x⟫ := by
        obtain ⟨hA', _, _, _⟩ := v012_pos_of_ob1 F hO
        have hO5 := O5_pos F hCR.2.1.1.1 H.p52
        have ho5 : 0 < o5_of x := by rw [o5_of]; exact div_pos hO5 H.p52
        have hN5eq : ⟪F.N 5, V025 x⟫ = (-F.f 5 (x 0)) * (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) := by
          rw [V025, Minimality.TailR0Cells.emb_frameE_eq, inner_add_right, inner_add_right,
            real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
            F.inner_sub 5 0 1, F.zero 5 1 (by decide), sub_zero,
            F.inner_sub 5 2 1, F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_self,
            F.inner_sub 5 6 1, F.zero 5 6 (by decide), F.zero 5 1 (by decide), sub_self]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring
        have hA'_pos : 0 < A025 x := hA'
        rw [hN5eq]
        exact mul_pos (neg_pos.mpr (F.neg 5 0 (by decide)))
          (mul_pos H.p52 (by linarith [mul_pos hA'_pos ho5]))
      exact h12b x F s t hCR hFail126 (Or.inr ⟨hL2, hR1, hN5⟩)

/-! ### 3. `ChainGlueG9_126_N5up` (`A320` Flagged Extra 2) -/

/-- When `0 ≤ delta012 x` (`u12 ≤ u02`) under `OB1 x` and `0 < Yf x 5 2`,
`126` (`F.N 5`) is unconditionally strictly UP at `V025 x`. -/
public theorem n5_V025_pos_of_delta_nonneg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : OB1 x) (hO5 : 0 < Yf x 5 0 + Yf x 5 1 - 1) (hf : 0 < Yf x 5 2) (hdel : 0 ≤ delta012 x) :
    0 < ⟪F.N 5, V025 x⟫ := by
  obtain ⟨hA, _, _, _⟩ := v012_pos_of_ob1 F hO
  have ho5 : 0 < o5_of x := by rw [o5_of]; exact div_pos hO5 hf
  have hN5 : ⟪F.N 5, V025 x⟫ = (-F.f 5 (x 0)) * (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) := by
    rw [V025, Minimality.TailR0Cells.emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 5 0 1, F.zero 5 1 (by decide), sub_zero,
      F.inner_sub 5 2 1, F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_self,
      F.inner_sub 5 6 1, F.zero 5 6 (by decide), F.zero 5 1 (by decide), sub_self]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hA_pos : 0 < A025 x := hA
  rw [hN5]
  exact mul_pos (neg_pos.mpr (F.neg 5 0 (by decide)))
    (mul_pos hf (by linarith [mul_pos hA_pos ho5]))

/-- Strict negative-`delta` sliver of `ChainGlueG9_126_N5up` (`A320` Flagged Extra 2):
requires `A * O5 > f * (-δ)` when `delta012 x < 0` (`u02 < u12`), and `A' * O4 > b * (-δ')`
when `delta012 (x ∘ pi24) < 0` (`u01 < u12`). -/
@[expose] public def ChainGlueG9_126_N5up_negDelta : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    BoxL1a x F → BoxR1a x F →
    (LC126Fail x F ∨ LC126Tie x F) →
    (delta012 x < 0 → 0 < ⟪F.N 5, V025 x⟫) ∧
    (delta012 (x ∘ pi24) < 0 → 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫)

public theorem chainGlueG9_126_N5up_of_negDelta (hneg : ChainGlueG9_126_N5up_negDelta) :
    ChainGlueG9_126_N5up := by
  intro x F s t hCR hL1a hR1a hFail126
  have hO := hCR.1
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hs := hCR.2.2.2.2.1
  have ht := hCR.2.2.2.2.2.1
  have hx3 := hCR.2.2.2.2.2.2.1
  have H := Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3
  have hx3' : (x ∘ pi24) 3 - (x ∘ pi24) 0 =
      t • ((x ∘ pi24) 4 - (x ∘ pi24) 0) + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
    simp only [Function.comp_apply, pi24]
    change x 3 - x 0 = t • (x 5 - x 0) + s • (x 4 - x 0)
    rw [hx3]; abel
  have H' := Minimality.T24.ResidueRows.facts_of_fac (sym24 F) ht hs hx3'
  have hO5 := O5_pos F hCR.2.1.1.1 H.p52
  have hO5' : 0 < Yf (x ∘ pi24) 5 0 + Yf (x ∘ pi24) 5 1 - 1 := by
    have hO4 := O4_pos F hCR.2.1.1.1 H.p41
    obtain ⟨h50, h51, _⟩ := yf_pi24_swap F 5 4 rfl
    rw [h50, h51]; exact hO4
  obtain ⟨hn1, hn2⟩ := hneg x F s t hCR hL1a hR1a hFail126
  refine ⟨?_, ?_⟩
  · rcases lt_or_ge (delta012 x) 0 with hlt | hge
    · exact hn1 hlt
    · exact n5_V025_pos_of_delta_nonneg F hO hO5 H.p52 hge
  · rcases lt_or_ge (delta012 (x ∘ pi24)) 0 with hlt | hge
    · exact hn2 hlt
    · exact n5_V025_pos_of_delta_nonneg (sym24 F) hO' hO5' H'.p52 hge

end Minimality.ChainTails
