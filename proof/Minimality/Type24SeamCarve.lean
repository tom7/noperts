module

public import Minimality.Type24CornerOpen
public import Minimality.MidG0SeamS
public import Minimality.MidG0SeamT1H
public import Minimality.SeamGeView32
public import Minimality.SeamRoute11T

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.T24.SeamCarve

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.Frame
  Minimality.MidAssembly Minimality.MidG0 Minimality.MidG0Seam Minimality.MidG0SeamR
  Minimality.MidG0SeamS Minimality.MidG0SeamT1 Minimality.MidG0SeamT1B
  Minimality.T24.Corner Minimality.SeamGeBase Minimality.SeamView32Frame
  Minimality.SeamRoute2 Minimality.SeamRoute11T

/-! ### 1. Carve-out definitions and `CoreRest` split -/

/-- The whole Type-24 seam (`g = 0`, `1 < b3`, any `c` vs `r`). -/
def SeamC (x : Fin 7 → ℝ³) : Prop :=
  gdet x = 0 ∧ 1 < frameY x 1 0 2 6 3 1

/-- `CornerOpen` off the seam `SeamC`. -/
def CornerOpenOffSeam : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ DiagGram x → ¬ SeamC x → CornerFree x

/-- `T3Open` off the seam `SeamC`. -/
def T3OpenOffSeam : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → DiagGram x → ¬ SeamC x → RCell.SplitAny24 F

/-- `IsRupert` on the seam `SeamC` inside `CoreRestDomain`. -/
def SeamCRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → SeamC x → IsRupert (univ.image x)

theorem cornerOpenOffSeam_of_cornerOpen (h : CornerOpen) : CornerOpenOffSeam :=
  fun x F s t hdom hD _ => h x F s t hdom hD

theorem t3OffSeam_of_t3Open (h : T3Open) : T3OpenOffSeam :=
  fun x F s t hdom hD _ => h x F s t hdom hD

/-- **`CoreRest` from `SeamCRupert`, `CornerOpenOffSeam`, and `T3OpenOffSeam`.** -/
theorem coreRest_of_seamC (h0 : SeamCRupert) (h1 : CornerOpenOffSeam) (h2 : T3OpenOffSeam) :
    Minimality.T24.ChamberAssembly.CoreRest := by
  intro x F hO hH hL hF s t hs ht hx3 hCarved
  have hdom : CoreRestDomain x F s t := ⟨hO, hH, hL, hF, hs, ht, hx3, hCarved⟩
  by_cases hS : SeamC x
  · exact h0 x F s t hdom hS
  · by_cases hD : DiagGram x
    · exact RCell.splitAny24_isRupert F (h2 x F s t hdom hD hS)
    · rcases h1 x F s t hdom hD hS with ⟨p, _, v₁, v₂, σ, τ, hcert⟩
      exact Minimality.FrameMotionRows.isRupert_of_frameLexTilt_fac24 F
        (frameY x 1 0 2 6 p.2 - frameY x 1 0 2 6 p.1) v₁ v₂ σ τ hcert

/-! ### 2. Exact `γ = -(t - 1) * Dv` identity on `g = 0` (Addendum 2a / REPORT394) -/

/-- On `g = 0`, `det3 (x 3 - x 2) (x 5 - x 2) (x 6 - x 0) = -(t - 1) * Dv x`. -/
theorem gamma_eq_neg_t_sub_one_Dv {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hg : gdet x = 0) :
    det3 (x 3 - x 2) (x 5 - x 2) (x 6 - x 0) = -(t - 1) * Dv x := by
  have hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0 := mid_hE0 F hg
  have hG1 := G1_expand (x := x) hx3
  have hG2 := inner_G2 F hx3 hE0
  have hsw1 : det3 (x 4 - x 0) (x 6 - x 0) (x 2 - x 0) =
      -det3 (x 4 - x 0) (x 2 - x 0) (x 6 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hsw2 : det3 (x 4 - x 0) (x 6 - x 0) (x 5 - x 0) =
      -det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hG2' : det3 (x 4 - x 0) (x 2 - x 0) (x 6 - x 0) =
      t * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) := by
    rw [hsw1, hsw2] at hG2; linarith
  have hDv : Dv x = s * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) -
      det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 0) := by
    have hc : ∀ i, x 3 i = x 0 i + s * (x 4 i - x 0 i) + t * (x 5 i - x 0 i) := fun i => by
      have := congrArg (fun v : ℝ³ => v i) hx3
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
      linarith
    simp only [Dv, det3_expand, PiLp.sub_apply, hc]; ring
  rw [hG1, hG2', hDv]
  ring

/-- On `g = 0` with `h5`, `ha5`, `ha56`, `⟪F.N 6, x 6 - x 0⟫ < 0` implies `1 < t`. -/
theorem t_gt_one_of_gamma_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (hγ : ⟪F.N 6, x 6 - x 0⟫ < 0) : 1 < t := by
  obtain ⟨B, A, C, hB, hA0, _⟩ := seam_base0 F hs ht hx3 hg
  have hinj := EdgeViewLink.inj_of_fac24 F
  have ht_ge : 1 ≤ t := seam_t_ge_one C hA0 hs (hinj.ne (by decide)) h5 ha5 ha56
  rcases eq_or_lt_of_le ht_ge with rfl | ht1
  · exfalso
    have hid := gamma_eq_neg_t_sub_one_Dv F hx3 hg
    simp only [sub_self, neg_zero, zero_mul] at hid
    have hdp := det_perp' (x 3 - x 2) (x 5 - x 2) (x 6 - x 0) (F.N 6)
      (perp24 F 6 3 2 (by decide) (by decide)) (perp24 F 6 5 2 (by decide) (by decide))
    rw [hid, zero_mul] at hdp
    rcases mul_eq_zero.1 hdp.symm with hdet0 | hγ0
    · have hN7_32 : ⟪F.N 7, x 3 - x 2⟫ = 0 := by
        have h1 : F.f 7 (x 3) - F.f 7 (x 2) = ⟪F.N 7, x 3 - x 2⟫ := F.hN 7 (x 3) (x 2)
        have hz3 : F.f 7 (x 3) = 0 := F.zero 7 3 (by decide)
        have hz2 : F.f 7 (x 2) = 0 := F.zero 7 2 (by decide)
        linarith
      have hN7_52 : ⟪F.N 7, x 5 - x 2⟫ < 0 := by
        have h1 : F.f 7 (x 5) - F.f 7 (x 2) = ⟪F.N 7, x 5 - x 2⟫ := F.hN 7 (x 5) (x 2)
        have hz2 : F.f 7 (x 2) = 0 := F.zero 7 2 (by decide)
        have hn5 : F.f 7 (x 5) < 0 := F.neg 7 5 (by decide)
        linarith
      have hcross0 : cross (x 3 - x 2) (x 5 - x 2) = 0 := by
        have hdp2 := det_perp' (x 3 - x 2) (x 5 - x 2) (cross (x 3 - x 2) (x 5 - x 2)) (F.N 6)
          (perp24 F 6 3 2 (by decide) (by decide)) (perp24 F 6 5 2 (by decide) (by decide))
        rw [hdet0, zero_mul] at hdp2
        have hn0 : ⟪F.N 6, F.N 6⟫ ≠ 0 := (nn24 F 6).ne'
        have hd0 : det3 (x 3 - x 2) (x 5 - x 2) (cross (x 3 - x 2) (x 5 - x 2)) = 0 :=
          (mul_eq_zero.1 hdp2).resolve_right hn0
        have hsq : ⟪cross (x 3 - x 2) (x 5 - x 2), cross (x 3 - x 2) (x 5 - x 2)⟫ = 0 := by
          simpa [det3] using hd0
        exact inner_self_eq_zero.1 hsq
      have hlin : ⟪x 3 - x 2, x 3 - x 2⟫ • (x 5 - x 2) -
          ⟪x 3 - x 2, x 5 - x 2⟫ • (x 3 - x 2) = 0 := by
        have h0 := congrArg (fun v : ℝ³ => v 0) hcross0
        have h1 := congrArg (fun v : ℝ³ => v 1) hcross0
        have h2 := congrArg (fun v : ℝ³ => v 2) hcross0
        simp only [cross, PiLp.zero_apply, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, WithLp.ofLp_sub, Pi.sub_apply] at h0 h1 h2
        have e0 : (⟪x 3 - x 2, x 3 - x 2⟫ • (x 5 - x 2) -
            ⟪x 3 - x 2, x 5 - x 2⟫ • (x 3 - x 2)) 0 = 0 := by
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
          linear_combination ((x 3).ofLp 2 - (x 2).ofLp 2) * h1 - ((x 3).ofLp 1 - (x 2).ofLp 1) * h2
        have e1 : (⟪x 3 - x 2, x 3 - x 2⟫ • (x 5 - x 2) -
            ⟪x 3 - x 2, x 5 - x 2⟫ • (x 3 - x 2)) 1 = 0 := by
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
          linear_combination ((x 3).ofLp 0 - (x 2).ofLp 0) * h2 - ((x 3).ofLp 2 - (x 2).ofLp 2) * h0
        have e2 : (⟪x 3 - x 2, x 3 - x 2⟫ • (x 5 - x 2) -
            ⟪x 3 - x 2, x 5 - x 2⟫ • (x 3 - x 2)) 2 = 0 := by
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
          linear_combination ((x 3).ofLp 1 - (x 2).ofLp 1) * h0 - ((x 3).ofLp 0 - (x 2).ofLp 0) * h1
        ext i
        fin_cases i
        · exact e0
        · exact e1
        · exact e2
      have hpair : ⟪x 3 - x 2, x 3 - x 2⟫ * ⟪F.N 7, x 5 - x 2⟫ = 0 := by
        have := congrArg (fun v : ℝ³ => ⟪F.N 7, v⟫) hlin
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hN7_32,
          mul_zero, sub_zero, inner_zero_right] at this
        exact this
      rcases mul_eq_zero.1 hpair with hu0 | hv0
      · have h32 : x 3 - x 2 = 0 := inner_self_eq_zero.1 hu0
        exact absurd (hinj (sub_eq_zero.1 h32)) (by decide)
      · exact hN7_52.ne hv0
    · exact hγ.ne hγ0
  · exact ht1

/-! ### 3. Named seam gaps and `seamCRupert_of_gaps` -/

/-- Gap: `0 ≤ K1 x` on the seam `SeamC` (any `c` vs `r`, including `S3 = {K1 = 0}`). -/
def SeamK1Ge : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → SeamC x → 0 ≤ K1 x → IsRupert (univ.image x)

/-- Gap (G2): `c < r` with `s ≤ 1` on the seam `SeamC`. -/
def SeamLe1 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → SeamC x →
    frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2 → s ≤ 1 → IsRupert (univ.image x)

/-- Gap (`t = 1` in `MidG0SeamR6'`): `γ = 0` with `h21` (`⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫`). -/
def SeamT1R6 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    MidShape x F s t → gdet x = 0 →
    ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫ →
    ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫ →
    ⟪F.N 6, x 6 - x 0⟫ = 0 →
    ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ →
    IsRupert (univ.image x)

/-- **`SeamCRupert` from `seam_route11''`, `isRupert_seamGe32_K1`, `gamma_eq_neg_t_sub_one_Dv`,
and the three named gaps `SeamK1Ge`, `SeamLe1`, `SeamT1R6`.** -/
theorem seamCRupert_of_gaps (hK1Ge : SeamK1Ge) (hLe1 : SeamLe1) (hT1R6 : SeamT1R6) :
    SeamCRupert := by
  intro x F s t hdom hSeam
  have hM : MidShape x F s t := ⟨hdom, hSeam.2⟩
  have hg : gdet x = 0 := hSeam.1
  refine isRupert_mid_g0 (oS := midG0Seam_of (midG0SeamR_of (midG0SeamR6_of_S ?_)
    (midG0SeamRG0_of (midG0SeamRT1_of_H midG0SeamRT1H_proof))) midG0SeamT056) hM hg
  intro x' F' s' t' hM' hg' h5 h60 hγ _ ha5 ha56 _ h40 h21 h43 h40' _ hS
  obtain ⟨hdom', _⟩ := id hM'
  obtain ⟨_, _, _, _, hs', ht', hx3', _⟩ := id hdom'
  have hSeam' : SeamC x' := ⟨hg', hM'.2⟩
  by_cases hK1 : K1 x' < 0
  swap
  · exact hK1Ge x' F' s' t' hdom' hSeam' (not_lt.1 hK1)
  · rcases eq_or_lt_of_le hγ with hγ0 | hγ_neg
    · exact hT1R6 x' F' s' t' hM' hg' h5 h60 hγ0 h21
    · have ht1 : 1 < t' := t_gt_one_of_gamma_neg F' hs' ht' hx3' hg' h5 ha5 ha56 hγ_neg
      by_cases hcr : frameY x' 1 0 2 6 4 2 < frameY x' 1 0 2 6 3 2
      · by_cases hs1 : 1 < s'
        · exact seam_route11'' x' F' s' t' hM' hg' h5 h60 ha5 ha56 h43 h40' hs1 ht1 hS hK1
        · exact hLe1 x' F' s' t' hdom' hSeam' hcr (not_lt.1 hs1)
      · exact isRupert_seamGe32_K1 F' hs' ht1 hx3' hg' h5 h60 h40 hK1

/-! ### 4. Satisfiability smoke check -/

/-- Re-export algebraic satisfiability for the `c ≥ r` seam lemma (`f62_ge_alg`). -/
theorem sat_seamGe32_alg : ∃ A B s g11 g12 : ℝ, 0 < B ∧ 0 < A - B ∧ 0 < 1 - s * B ∧ 0 < g12 ∧
    0 ≤ B * g11 - A * g12 ∧ 0 < (1 - s * B) * g11 - (1 - s * A) * g12 :=
  SeamGeView32.sat395_alg

end Minimality.T24.SeamCarve
