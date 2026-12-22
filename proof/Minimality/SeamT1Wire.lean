module

public import Minimality.SeamT1NegS
public import Minimality.SeamT1Pos
public import Minimality.Type24SeamCarve
public import Minimality.SeamUniform
public import Minimality.MidG0SeamS
public import Minimality.MidG0SeamT1H
public import Minimality.Type24CornerOpen
public import Minimality.Type24HoleStatement

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.SeamT1Wire

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame
  Minimality.T24.M4 Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute
  Minimality.SeamRoute2 Minimality.T24.ResidueRows Minimality.TailFlipFacet Minimality.SeamRoute3
  Minimality.SeamRoute4 Minimality.Seam311 Minimality.Seam316 Minimality.T24.A1
  Minimality.Seam321 Minimality.Seam333 Minimality.Seam336 Minimality.SeamRoute5
  Minimality.SeamRoute6 Minimality.Seam341 Minimality.Seam353 Minimality.Seam356
  Minimality.Seam330 Minimality.Seam337 Minimality.Seam358 Minimality.SeamGeCert
  Minimality.SeamGeBase Minimality.SeamView32 Minimality.SeamView32Frame
  Minimality.SeamView32One Minimality.SeamGeView32 Minimality.SeamUniform Minimality.SeamAFull
  Minimality.SeamT1Neg Minimality.SeamT1Pos Minimality.SeamT1NegS
  Minimality.T24.SeamCarve Minimality.T24.Corner Minimality.T24.Stmt Minimality.MidG0SeamT1
  Minimality.MidG0SeamT1B

/-! ### Helpers -/

theorem Dv_neg (x : Fin 7 → ℝ³) : Dv (fun i => -x i) = -Dv x := by
  simp only [Dv, det3_expand, PiLp.sub_apply, PiLp.neg_apply]; ring

theorem Dv_ne {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : Dv x ≠ 0 := by
  rcases lt_or_gt_of_ne (Minimality.SeamGeView32.Delta_ne' F) with hneg | hpos
  · have hx3' : (fun i => -x i) 3 - (fun i => -x i) 0 =
        s • ((fun i => -x i) 4 - (fun i => -x i) 0) + t • ((fun i => -x i) 5 - (fun i => -x i) 0) := by
      show -x 3 - -x 0 = s • (-x 4 - -x 0) + t • (-x 5 - -x 0)
      linear_combination (norm := module) -hx3
    have := Dv_pos_free (facNeg F) hs ht hx3' (by rw [Delta_neg']; linarith)
    rw [Dv_neg] at this; intro h; rw [h] at this; simp at this
  · exact (Dv_pos_free F hs ht hx3 hpos).ne'

theorem alg3 (a0 a1 a2 v0 v1 v2 w0 w1 w2 d e : ℝ) (c0 : d * a0 = e * v0) (c1 : d * a1 = e * v1)
    (c2 : d * a2 = e * v2) :
    d * ((a1 * v2 - a2 * v1) * w0 + (a2 * v0 - a0 * v2) * w1 + (a0 * v1 - a1 * v0) * w2) = 0 := by
  linear_combination (v1 * w2 - v2 * w1) * c0 + (v2 * w0 - v0 * w2) * c1 + (v0 * w1 - v1 * w0) * c2

theorem coord_unique {x : Fin 7 → ℝ³} (hD : Dv x ≠ 0) {B A B' A' s t : ℝ}
    (C : Coord x B A s t) (C' : Coord x B' A' s t) : B = B' ∧ A = A' := by
  have e : (B - B') • (x 3 - x 2) = (A - A') • (x 0 - x 6) := by
    have h1 := C.h4; have h2 := C'.h4
    linear_combination (norm := module) h2 - h1
  have c : ∀ k : Fin 3, (B - B') * (x 3 - x 2) k = (A - A') * (x 0 - x 6) k := fun k => by
    have := congrArg (fun v : ℝ³ => v k) e
    simpa using this
  have c0 := c 0; have c1 := c 1; have c2 := c 2
  simp only [PiLp.sub_apply] at c0 c1 c2
  have hB : (B - B') * Dv x = 0 := by
    simp only [Dv, det3_expand, PiLp.sub_apply]
    exact alg3 _ _ _ _ _ _ _ _ _ _ _ c0 c1 c2
  have hB0 : B = B' := by
    have := (mul_eq_zero.1 hB).resolve_right hD; linarith
  refine ⟨hB0, ?_⟩
  subst hB0
  have hv : (A - A') • (x 0 - x 6) = 0 := by rw [← e]; simp
  have hv' := (smul_eq_zero.1 hv)
  rcases hv' with h | h
  · linarith
  · exfalso; apply hD
    unfold Dv; rw [h]; simp [det3_expand]

/-- `t = 1` from `⟪N6, x6 - x0⟫ = 0`. -/
theorem t_eq_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (hγ : ⟪F.N 6, x 6 - x 0⟫ = 0) : t = 1 := by
  have hid := gamma_eq_neg_t_sub_one_Dv F hx3 hg
  have hdp := det_perp' (x 3 - x 2) (x 5 - x 2) (x 6 - x 0) (F.N 6)
    (perp24 F 6 3 2 (by decide) (by decide)) (perp24 F 6 5 2 (by decide) (by decide))
  rw [hγ, mul_zero, hid] at hdp
  have hn0 : ⟪F.N 6, F.N 6⟫ ≠ 0 := (nn24 F 6).ne'
  have h0 : -(t - 1) * Dv x = 0 := (mul_eq_zero.1 hdp).resolve_right hn0
  have := (mul_eq_zero.1 h0).resolve_right (Dv_ne F hs ht hx3)
  linarith

/-! ### (1) the full-binder gap -/

/-- All binders of `MidG0SeamR6'` at `γ = 0` (as passed by `seamCRupert_of_gaps`). -/
structure T1Ctx (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  hM : MidShape x F s t
  hg : gdet x = 0
  h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫
  h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫
  hγ : ⟪F.N 6, x 6 - x 0⟫ = 0
  hN4 : 0 ≤ ⟪F.N 4, x 5 - x 2⟫
  ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0
  ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0
  h30 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 3, x 3 - x 2⟫
  h40 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫
  h21 : ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫
  h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫
  h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫
  h1 : 1 < frameY x 1 0 2 6 5 0
  hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2))

/-- Seam gap `t = 1` with every binder available at `γ = 0`. -/
def SeamT1R6' : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), T1Ctx x F s t → IsRupert (univ.image x)

theorem seamCRupert_of_T1' (hT1R6 : SeamT1R6') : SeamCRupert := by
  intro x F s t hdom hSeam
  have hM : MidShape x F s t := ⟨hdom, hSeam.2⟩
  have hg : gdet x = 0 := hSeam.1
  refine isRupert_mid_g0 (oS := midG0Seam_of (midG0SeamR_of (midG0SeamR6_of_S ?_)
    (midG0SeamRG0_of (midG0SeamRT1_of_H midG0SeamRT1H_proof))) midG0SeamT056) hM hg
  intro x' F' s' t' hM' hg' h5 h60 hγ hN4 ha5 ha56 h30 h40 h21 h43 h40' h1 hS
  obtain ⟨_, _, _, _, hs', ht', hx3', _⟩ := id hM'.1
  rcases eq_or_lt_of_le hγ with hγ0 | hγ_neg
  · exact hT1R6 x' F' s' t' ⟨hM', hg', h5, h60, hγ0, hN4, ha5, ha56, h30, h40, h21, h43, h40', h1, hS⟩
  · have ht1 : 1 < t' := t_gt_one_of_gamma_neg F' hs' ht' hx3' hg' h5 ha5 ha56 hγ_neg
    exact Minimality.SeamUniform.isRupert_seam_uniform F' hs' ht1 hx3' hg' h5 h60

theorem coreRest_of_T1' (hT1R6 : SeamT1R6') (h1 : CornerOpenOffSeam) (h2 : T3OpenOffSeam) :
    Minimality.T24.ChamberAssembly.CoreRest :=
  coreRest_of_seamC (seamCRupert_of_T1' hT1R6) h1 h2

/-! ### (2) the four residue Props -/

def SeamT1KappaZero : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), T1Ctx x F s t →
    (∀ B A : ℝ, Coord x B A s t → 1 - A - s * B = 0) → IsRupert (univ.image x)

def SeamT1SOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), T1Ctx x F s t → s = 1 →
    (∀ B A : ℝ, Coord x B A s t → 1 - A - s * B < 0) → IsRupert (univ.image x)

def SeamT1GeNeg : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), T1Ctx x F s t → s < 1 →
    ¬ (frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2) →
    (∀ B A : ℝ, Coord x B A s t → 1 - A - s * B < 0) → IsRupert (univ.image x)

def SeamT1AeqB : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), T1Ctx x F s t → s < 1 →
    frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2 →
    (∀ B A : ℝ, Coord x B A s t → 1 - A - s * B < 0) →
    (∀ B A : ℝ, Coord x B A s t → A = B) → IsRupert (univ.image x)

/-! ### (3) assembly -/

theorem pos_any {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : t = 1) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (hκ : ∀ B A : ℝ, Coord x B A s t → 0 < 1 - A - s * B) :
    IsRupert (Finset.univ.image x) := by
  rcases lt_or_gt_of_ne (Minimality.SeamGeView32.Delta_ne' F) with hneg | hpos
  · refine isRupert_neg _ ?_
    let x' : Fin 7 → ℝ³ := fun i => -x i
    have himg : (Finset.univ.image x).image Neg.neg = Finset.univ.image x' := by
      ext v; simp [x']
    rw [himg]
    have hY : frameY x' 1 0 2 6 = frameY x 1 0 2 6 := fY_neg (frameE_det_ne F)
    refine isRupert_seam_t1_kappa_pos (facNeg F) hs ht ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [x']; linear_combination (norm := module) -hx3
    · unfold gdet; rw [hY]; exact hg
    · rw [show x' = fun i => -x i from rfl, Delta_neg']; linarith
    · simp only [x', i1']; exact h60
    · simp only [x', i1']; exact h5
    · intro B A C; exact hκ B A (coord_neg C)
  · exact isRupert_seam_t1_kappa_pos F hs ht hx3 hg hpos h60 h5 hκ

theorem seamT1R6'_of_res (h0 : SeamT1KappaZero) (h1 : SeamT1SOne) (h2 : SeamT1GeNeg)
    (h3 : SeamT1AeqB) : SeamT1R6' := by
  intro x F s t ctx
  obtain ⟨_, _, _, _, hs, ht0, hx3, _⟩ := id ctx.hM.1
  have ht : t = 1 := t_eq_one F hs ht0 hx3 ctx.hg ctx.hγ
  obtain ⟨B0, A0, C0, hB0, hA0, hA1⟩ := seam_base0 F hs ht0 hx3 ctx.hg
  have hDv := Dv_ne F hs ht0 hx3
  have U : ∀ {B A : ℝ}, Coord x B A s t → B = B0 ∧ A = A0 := fun C => coord_unique hDv C C0
  have key : ∀ (P : ℝ → ℝ → Prop), P B0 A0 → ∀ B A : ℝ, Coord x B A s t → P B A := by
    intro P hP B A C; obtain ⟨rfl, rfl⟩ := U C; exact hP
  rcases lt_trichotomy 0 (1 - A0 - s * B0) with hk | hk | hk
  · exact pos_any F hs ht hx3 ctx.hg ctx.h60 ctx.h5
      (key (fun B A => 0 < 1 - A - s * B) hk)
  · exact h0 x F s t ctx (key (fun B A => 1 - A - s * B = 0) hk.symm)
  · have hκ := key (fun B A => 1 - A - s * B < 0) hk
    rcases lt_trichotomy s 1 with hs1 | hs1 | hs1
    · by_cases hcr : frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2
      · rcases lt_trichotomy A0 B0 with hab | hab | hab
        · exact isRupert_seam_t1_s_lt_one_AltB' F hs hs1 ht hx3 ctx.hg ctx.h5 ctx.ha5 ctx.ha56
            ctx.h40 ctx.h40' hκ (key (fun B A => A < B) hab) hcr ctx.hS
        · exact h3 x F s t ctx hs1 hcr hκ (key (fun B A => A = B) hab)
        · exact isRupert_seam_t1_s_lt_one_AgtB' F hs hs1 ht hx3 ctx.hg ctx.h5 ctx.ha5 ctx.ha56
            ctx.h40 ctx.h40' hκ (key (fun B A => B < A) hab) hcr ctx.hS
      · exact h2 x F s t ctx hs1 hcr hκ
    · exact h1 x F s t ctx hs1 hκ
    · exact isRupert_seam_t1_s_gt_one F hs1 ht hx3 ctx.hg ctx.h5 ctx.ha5 ctx.ha56 ctx.h40
        ctx.h40' ctx.h43 hκ ctx.hS

/-! ### (4) core and wire -/

theorem coreRest_of_T1res (h0 : SeamT1KappaZero) (h1 : SeamT1SOne) (h2 : SeamT1GeNeg)
    (h3 : SeamT1AeqB) (hc : CornerOpenOffSeam) (ht : T3OpenOffSeam) :
    Minimality.T24.ChamberAssembly.CoreRest :=
  coreRest_of_T1' (seamT1R6'_of_res h0 h1 h2 h3) hc ht

theorem not_hole24_of_open3 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : (SeamT1KappaZero ∧ SeamT1SOne ∧ SeamT1GeNeg ∧ SeamT1AeqB) ∧
      CornerOpenOffSeam ∧ T3OpenOffSeam)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False :=
  main_of_open24Rupert
    (Minimality.T24.ChamberAssembly.open24Rupert_of_coreRest
      (coreRest_of_T1res hopen.1.1 hopen.1.2.1 hopen.1.2.2.1 hopen.1.2.2.2 hopen.2.1 hopen.2.2))
    hN hH

end Minimality.SeamT1Wire
