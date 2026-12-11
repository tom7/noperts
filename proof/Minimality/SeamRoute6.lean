module

public import Minimality.SeamRoute5
public import Minimality.SeamView53Lits
public import Minimality.SeamStarB
public import Minimality.SeamF3B
public import Minimality.SeamRowC05264V
public import Minimality.SeamRowC12346

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace Minimality.SeamRoute6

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

/-! ### Landed-row hypotheses (frame inequalities only) -/

/-- Hypotheses of the landed S225 row (`s225_of_true_seam_all`) beyond the seam hypotheses. -/
def S225Hyp (Y : Fin 7 → Fin 3 → ℝ) (t : ℝ) : Prop :=
  Y 3 0 ≤ Y 5 0 ∧ (Y 3 0 < Y 5 0 ∨ 1 < t) ∧
  -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det ≤
      (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det ∧
  0 ≤ Minimality.SeamRowC05264.MM Y ∧
  Minimality.SeamRowC05264.MM Y ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det

/-- Hypotheses of the landed C12346 row (`c12346_of_not_rupert`) beyond `Facts`. -/
def C12Hyp (Y : Fin 7 → Fin 3 → ℝ) : Prop :=
  0 < Y 4 0 + Y 4 2 - 1 ∧ Minimality.SeamRowC12346.Fk Y 0 < Minimality.SeamRowC12346.Fk Y 1 ∧
  Y 5 2 < Y 3 2 ∧
  Minimality.SeamRowC12346.Fk Y 4 < Y 4 2 * Minimality.SeamRowC12346.Fk Y 6 ∧
  0 < (Y 4 2 - Y 3 2) * Minimality.SeamRowC12346.Fk Y 6
      + Minimality.SeamRowC12346.Fk Y 4 * (Y 3 2 - 1) ∧
  0 < (Y 4 2 - Y 3 2) * Minimality.SeamRowC12346.Fk Y 1 + Y 3 2 * Minimality.SeamRowC12346.Fk Y 4 ∧
  Y 3 0 * (Y 4 1 - 1) ≤ Y 4 0 * (Y 3 1 - 1)

/-! ### Task 1: bridges from the landed rows to the frame Gram forms -/

theorem det_pos_of_Delta {x : Fin 7 → ℝ³} (hD : 0 < Delta x) : 0 < (frameE x 1 0 2 6).det := by
  rw [Minimality.Frame.frame_det]
  have h : Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = Delta x := by
    simp [Delta, det3, Minimality.Split.det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring
  rw [h]; exact hD

theorem notRupert_frame {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hnotR : ¬ IsRupert (univ.image x)) :
    ¬ IsRupert ((univ.image (frameY x 1 0 2 6)).image (emb (frameE x 1 0 2 6))) := by
  intro h
  apply hnotR
  have h2 := Noperts.Pipeline.isRupert_image_add (x 1) _ h
  rwa [← Minimality.Frame.frame_image x 1 0 2 6 (frameE_det_ne F)] at h2

/-- Gram form of the frame: `(E^T E sigma) . rho = <sum sigma_j e_j, sum rho_i e_i>`. -/
theorem gram_form (x : Fin 7 → ℝ³) (σ ρ : Fin 3 → ℝ) :
    ((frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6) *ᵥ σ ⬝ᵥ ρ =
      ⟪σ 0 • (x 0 - x 1) + σ 1 • (x 2 - x 1) + σ 2 • (x 6 - x 1),
        ρ 0 • (x 0 - x 1) + ρ 1 • (x 2 - x 1) + ρ 2 • (x 6 - x 1)⟫ := by
  have g : ∀ a b : Fin 3, ((frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6) a b =
      ⟪x (![0, 2, 6] a) - x 1, x (![0, 2, 6] b) - x 1⟫ := fun a b => Minimality.Frame.frame_gram x 1 0 2 6 a b
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, g]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  have c : ⟪x 2 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ := real_inner_comm _ _
  have c' : ⟪x 6 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have c'' : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  simp [c, c', c'']
  ring

/-- The landed S225 row gives `S225Gram x` (under the seam hypotheses, the row's own hypotheses, and
`not Rupert`). -/
theorem s225Gram_of_rows {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (hd : 1 < frameY x 1 0 2 6 5 0) (hb : 1 < b3 x)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t) (hnf : ¬ Minimality.T24.Z0.FacetCellF F)
    (hR : S225Hyp (frameY x 1 0 2 6) t) (hD : 0 < Delta x)
    (hnotR : ¬ IsRupert (univ.image x)) : S225Gram x := by
  obtain ⟨hdp, hdt, hS1, hM0, hM1⟩ := hR
  have := Minimality.SeamRowC05264V.s225_of_true_seam_all F hs ht hx3 hg hd hb hS hQ hnf hdp hdt
    hS1 hM0 hM1 (frameE x 1 0 2 6) (det_pos_of_Delta hD) (notRupert_frame F hnotR)
  unfold S225Gram
  rw [← gram_form]
  exact this

/-- The landed C12346 row gives `hC12` (with `F0 = F_0`, `F1 = F_1` of the row). -/
theorem c12_of_rows {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hR : C12Hyp (frameY x 1 0 2 6)) (hD : 0 < Delta x)
    (hnotR : ¬ IsRupert (univ.image x)) :
    0 ≤ -Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 1 * ⟪x 0 - x 1, x 6 - x 1⟫
      + (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 1
          - Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 0) * ⟪x 2 - x 1, x 6 - x 1⟫ := by
  obtain ⟨hA4, S1, S2, S3, S4, S5, S6⟩ := hR
  have := Minimality.SeamRowC12346.c12346_of_not_rupert (facts_of_fac F hs ht hx3) hA4 S1 S2 S3 S4 S5 S6
    (frameE x 1 0 2 6) (det_pos_of_Delta hD) (notRupert_frame F hnotR)
  have e := gram_form x ![0, 0, -1] (Minimality.SeamRowC12346.rho12346 (frameY x 1 0 2 6))
  rw [e] at this
  simp only [Minimality.SeamRowC12346.rho12346, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue] at this
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_zero_left, inner_zero_right, smul_zero] at this
  have c' : ⟪x 6 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have c'' : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  simp [c', c''] at this
  linarith

/-! ### Literal bundles -/

/-- Certificate literals for one 64 / 63 fact via the `F3` certificate (rows S225, C12346). -/
def F3Alt64 (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  S225Hyp (frameY x 1 0 2 6) t ∧ C12Hyp (frameY x 1 0 2 6) ∧
  ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    F3Lits (D53 x s t β α) (p2T (D53 x s t β α) ((D53 x s t β α).dl * β)
      ((D53 x s t β α).dl * (1 - α)) 0) (f3RsX x)
      (zC12 (D53 x s t β α) (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 0)
        (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 1))

def F3Alt63 (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  S225Hyp (frameY x 1 0 2 6) t ∧ C12Hyp (frameY x 1 0 2 6) ∧
  ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    F3Lits (D53 x s t β α) (p2T (D53 x s t β α) ((D53 x s t β α).dl * (s * β))
      ((D53 x s t β α).dl * (1 - s * α)) ((D53 x s t β α).dl * t)) (f3RsX x)
      (zC12 (D53 x s t β α) (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 0)
        (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 1))

/-- The A266 (C12) literals for `z2 < z0` at view 34. -/
def C12Lits (D : P1Data) (F0 F1 : ℝ) : Prop :=
  C12Pos D F0 F1 ∧ 0 < sKf D ∧ 0 < sKe D ∧ 0 < sa1 D ∧ y6det D (zC12 D F0 F1) ≠ 0 ∧
    D.c3 ≠ 0 ∧ 0 ≤ y6O D (zC12 D F0 F1) ∧ 0 ≤ y6C D (zC12 D F0 F1) ∧
    0 ≤ y6mha D (zC12 D F0 F1) ∧ 0 < y6mH D (zC12 D F0 F1)

/-- Case B, new route: `S*` for 2<3, 2<4, 1<6; `S*` or `F3` for 6<4 and 6<3. -/
structure SeamLitsB6 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  fF53 : 0 < ⟪F.N 5, x 3 - x 5⟫
  hdl : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    (D53 x s t β α).dl < (D53 x s t β α).d0
  s23 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    StarLits (D53 x s t β α) (p2T (D53 x s t β α) (D53 x s t β α).dl 0 0)
  s24 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    StarLits (D53 x s t β α) (p2T (D53 x s t β α) ((D53 x s t β α).dl * (1 + (1 - s) * β))
      ((D53 x s t β α).dl * ((s - 1) * α)) ((D53 x s t β α).dl * (-t)))
  s16 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    StarLits (D53 x s t β α) (p2T (D53 x s t β α) (D53 x s t β α).e (D53 x s t β α).L2
      (-(D53 x s t β α).q1))
  s64 : (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      StarLits (D53 x s t β α) (p2T (D53 x s t β α) ((D53 x s t β α).dl * β)
        ((D53 x s t β α).dl * (1 - α)) 0)) ∨ F3Alt64 x s t
  s63 : (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      StarLits (D53 x s t β α) (p2T (D53 x s t β α) ((D53 x s t β α).dl * (s * β))
        ((D53 x s t β α).dl * (1 - s * α)) ((D53 x s t β α).dl * t))) ∨ F3Alt63 x s t

/-- Case A': `z26` as in `SeamLitsA5`; `z20` gains the A266 (C12) alternative. -/
structure SeamLitsA6 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  z26 :
    (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → (D53 x s t β α).Lits) ∨
    (⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ ∧
      ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → H21Lits (D53 x s t β α)) ∨
    (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      PcLits (D53 x s t β α) (p1T (D53 x s t β α)))
  z20 :
    (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      (D53 x s t β α).Lits ∧ (D53 x s t β α).dl ≤ (D53 x s t β α).m43) ∨
    (⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ ∧
      ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
        H21Lits (D53 x s t β α) ∧ (D53 x s t β α).dl ≤ h21m43 (D53 x s t β α)) ∨
    (⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ ∧
      ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
        X5Lits (D53 x s t β α)
          ⟨-((s - 1) * β ^ 2), -((s - 1) * α ^ 2), t, 2 * (s - 1) * α * β, (t - s + 1) * α⟩) ∨
    (⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ ∧
      (∀ β α : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → (s - 1) * β < 1) ∧
      ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
        X5Lits (D53 x s t β α)
          ⟨-((s - 1) * β * (1 - (s - 1) * β)), (s - 1) ^ 2 * α ^ 2, t ^ 2,
            -((s - 1) * α * (2 * (s - 1) * β - 1)), -(2 * t * (s - 1) * α)⟩) ∨
    (⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ ∧ C12Hyp (frameY x 1 0 2 6) ∧
      ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
        C12Lits (D53 x s t β α) (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 0)
          (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 1))

/-! ### Task 2: case B route -/

theorem caseB_route {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hO : Minimality.H24K.SAT.OB1 x) (hnf : ¬ Minimality.T24.Z0.FacetCellF F) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb : 1 < b3 x)
    (hg : gdet x = 0) (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s) (hD : 0 < Delta x)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫) (L : SeamLitsB6 x F s t) :
    IsRupert (univ.image x) := by
  have hs : 0 < s := by linarith
  have hK1 : K1 x < 0 := K1_neg F hs1 ht hx3 hd hQ
  obtain ⟨ht1, pc1, pc2⟩ := case_derived F hs1 ht hx3 hb hg hnf hD hd L.hdl
  have pc0 := pc0_of F hx3 hs ht1 hD hK1
  have f23 := Minimality.Seam333.star_f23 F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hB L.s23
  have f24 := Minimality.Seam333.star_f24 F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hB L.s24
  have f16 := Minimality.Seam333.star_f16 F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hB L.s16
  by_contra hnotR
  have f64 : 0 < ⟪x 4 - x 6, x 3 - x 5⟫ := by
    rcases L.s64 with h | ⟨hR, hC, h⟩
    · exact Minimality.Seam333.star_f64 F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hB h
    · exact Minimality.Seam336.f3_f64 F hO hs1 hx3 hb hg h5 h60 h43 h40' hB
        (s225Gram_of_rows F hs ht hx3 hg hd hb hS hQ hnf hR hD hnotR)
        (c12_of_rows F hs ht hx3 hC hD hnotR) h
  have f63 : 0 < ⟪x 3 - x 6, x 3 - x 5⟫ := by
    rcases L.s63 with h | ⟨hR, hC, h⟩
    · exact Minimality.Seam333.star_f63 F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hB h
    · exact Minimality.Seam336.f3_f63 F hO hs1 hx3 hb hg h5 h60 h43 h40' hB
        (s225Gram_of_rows F hs ht hx3 hg hd hb hS hQ hnf hR hD hnotR)
        (c12_of_rows F hs ht hx3 hC hD hnotR) h
  exact hnotR (Minimality.Seam337.isRupert_seam53c F hs ht1.le hx3 hg hd.le hD (fA53_of F hx3 hs ht1)
    (fB53_of F hx3 hs ht1) (fE53_of F hx3 ht1) L.fF53 pc0 pc1 pc2 f16 f23 f24 f63 f64)

/-! ### Task 3: the positively oriented route and seam_route6 -/

theorem seam_core6 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hO : Minimality.H24K.SAT.OB1 x) (hnf : ¬ Minimality.T24.Z0.FacetCellF F) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb : 1 < b3 x)
    (hg : gdet x = 0) (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s)
    (hD : 0 < Delta x)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (LA : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → ⟪x 2, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ →
      SeamLitsA6 x F s t)
    (LB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫ → SeamLitsB6 x F s t)
    (LC : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫ →
      SeamLitsC5 x F s t) :
    IsRupert (univ.image x) := by
  have hs : 0 < s := by linarith
  have hK1 : K1 x < 0 := K1_neg F hs1 ht hx3 hd hQ
  have fA53 := fA53_of F hx3 hs
  have fB53 := fB53_of F hx3 hs
  have fE53 := fE53_of F hx3
  by_cases hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫
  · exact caseB_route F hO hnf ht hx3 hb hg h5 h60 ha5 h43 h40' hd hs1 hD hS hQ hB (LB hB)
  · push Not at hB
    by_cases hC : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫
    · have L := LC hB hC
      obtain ⟨ht1, pc1, pc2⟩ := case_derived F hs1 ht hx3 hb hg hnf hD hd
        (fun α β hq => (L.p2a α β hq).2.1)
      have pc0 := pc0_of F hx3 hs ht1 hD hK1
      have z64 := seam53_z6_lt_z4_Cp F hO hs1 hx3 hb hg h5 h60 ha5 h43 L.h21 h40' hC L.p2a
      have z63 := seam53_z6_lt_z3_Cp F hO hs1 hx3 hb hg h5 h60 ha5 h43 L.h21 h40' hC L.p2b
      have z16 := seam53_z1_lt_z6_Cp F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hC L.p3
      have z26 := seam53_z2_lt_z6_Cp F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hC hd L.p4
      refine isRupert_seam53 F (fA53 ht1) (fB53 ht1) (fE53 ht1) L.fF53 pc0 pc1 pc2 ?_ ?_ ?_ ?_
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
    · push Not at hC
      have L := LA hB hC
      have z50 := seam34_z5_lt_z0' F hs ht hx3 hb hg h5 h60 ha5 ha56 h40'
      have z56 := seam34_z5_lt_z6' F hs ht hx3 hb hg h5 h60 ha5 ha56 h40' h43
      have z26 : ⟪x 2, x 4 - x 3⟫ < ⟪x 6, x 4 - x 3⟫ := by
        rcases L.z26 with h | ⟨h21, h⟩ | h
        · exact seam34_z2_lt_z6 F hO hs1 ht hx3 hb hg h5 h60 ha5 h43 hd h
        · exact seam34_z2_lt_z6_h21 F hO hs1 ht hx3 hb hg h5 h60 ha5 h43 h21 hd h
        · exact seam34_z2_lt_z6_c F hO hs1 hx3 hb hg h5 h60 ha5 ha56 hB.le h
      by_contra hnotR
      have z20 : ⟪x 2, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫ := by
        rcases L.z20 with h | ⟨h21, h⟩ | ⟨h21, h⟩ | ⟨h21, hc, h⟩ | ⟨h21, hCH, h⟩
        · exact seam34_z2_lt_z0 F hO hs1 ht hx3 hb hg h5 h60 ha5 h43 hd h
        · exact seam34_z2_lt_z0_h21 F hO hs1 ht hx3 hb hg h5 h60 ha5 h43 h21 hd h
        · exact seam34_z2_lt_z0_Bc F hO hs1 hx3 hb hg h5 h60 ha5 h21 h40' hB.le h
        · exact seam34_z2_lt_z0_Cc F hO hs1 hx3 hb hg h5 h60 ha5 h21 h40' hC.le hc h
        · exact Minimality.Seam321.seam34_z2_lt_z0_C12 F hO hx3 hb hg h5 h60 ha5 h21 h40'
            (c12_of_rows F hs ht hx3 hCH hD hnotR) h
      refine hnotR (isRupert_seam34 F (fA34_of F hx3 hs1 ht) (fB34_of F hx3 hs1 ht) (fC34_of F hx3 hs1)
        (fF34_of F hs1 ht hx3 hS) (pa0_of F hx3 hs1 ht hD hK1) (pa1_of F hx3 hs1 hD hK1)
        (pa2_of F hx3 hs1 ht hD hK1) (pb0_of F hx3 hs1 hD) (pb1_of F hx3 hs1 hD)
        (pb2_of F hx3 hs1 hD hK1) ?_ ?_ ?_ ?_ ?_ ?_)
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith

/-! ### Point reflection (copies of the private lemmas of `SeamRoute5`) -/

private theorem frameY_neg_eq' {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) :
    frameY (fun i => -x i) 1 0 2 6 = frameY x 1 0 2 6 := by
  have hE' : frameE (fun i => -x i) 1 0 2 6 = -frameE x 1 0 2 6 := by
    ext i c; simp [frameE]; ring
  have hinv : (-frameE x 1 0 2 6)⁻¹ = -(frameE x 1 0 2 6)⁻¹ :=
    Matrix.inv_eq_left_inv (by
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE))
  ext i j
  dsimp [frameY]
  have hx_eq : -(x i).ofLp - -(x 1).ofLp = -((x i).ofLp - (x 1).ofLp) := by abel
  rw [hE', hinv, hx_eq, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]

private theorem Delta_neg (x : Fin 7 → ℝ³) : Delta (fun i => -x i) = -Delta x := by
  simp [Delta, det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring

private theorem Delta_ne {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Delta x ≠ 0 := by
  have T := type24OfFac F
  have h : Delta x = det24 x := by
    simp [Delta, det24, vol3, det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring
  rw [h]; exact T.det_ne

private theorem i1 (a b c : ℝ³) : ⟪-a, -b - -c⟫ = ⟪a, b - c⟫ := by
  simp only [inner_sub_right, inner_neg_left, inner_neg_right]; ring

private theorem i2 (a b c d : ℝ³) : ⟪-a - -b, -c - -d⟫ = ⟪a - b, c - d⟫ := by
  simp only [inner_sub_right, inner_sub_left, inner_neg_left, inner_neg_right]; ring

private theorem q45_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (h : Minimality.T24.Q45.Q45HalfHyp (facNeg F) s t) : Minimality.T24.Q45.Q45HalfHyp F s t := by
  have hd1 : det3 (-x 5 - -x 6) (-x 2 - -x 6) (-x 4 - -x 6) =
      -det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) := by
    simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring
  have hd2 : det3 (-x 0 - -x 1) (-x 2 - -x 1) (-x 6 - -x 1) =
      -det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
    simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring
  have hi : ∀ u v : ℝ³, ⟪-F.N 5, -u - -v⟫ = ⟪F.N 5, u - v⟫ := fun u v => i1 _ _ _
  unfold Minimality.T24.Q45.Q45HalfHyp at h ⊢
  dsimp [facNeg] at h
  rw [hd1, hd2] at h
  simp only [hi, neg_mul_neg, neg_eq_zero] at h
  exact h

/-- **The seam route, version 6**: `seam_route5` with the case-B route `caseB_route`
(`S*` / `F3` literals through view 53) and the A266 (C12) alternative for `z2 < z0`. -/
theorem seam_route6 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hM : MidShape x F s t) (hg : gdet x = 0) (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (LA : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → ⟪x 2, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ →
      SeamLitsA6 x F s t)
    (LB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫ → SeamLitsB6 x F s t)
    (LC : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫ →
      SeamLitsC5 x F s t) :
    IsRupert (univ.image x) := by
  obtain ⟨⟨hO, hH, _, _, _, ht, hx3, _⟩, hb⟩ := hM
  have hnf : ¬ Minimality.T24.Z0.FacetCellF F := hH.1.2.1
  rcases lt_or_gt_of_ne (Delta_ne F) with hneg | hpos
  swap
  · exact seam_core6 x F s t hO hnf ht hx3 hb hg h5 h60 ha5 ha56 h43 h40' hd hs1 hpos hS hQ
      LA LB LC
  refine isRupert_neg _ ?_
  let x' : Fin 7 → ℝ³ := fun i => -x i
  have himg : (univ.image x).image Neg.neg = univ.image x' := by ext v; simp [x']
  rw [himg]
  have hY : frameY x' 1 0 2 6 = frameY x 1 0 2 6 := frameY_neg_eq' (frameE_det_ne F)
  have e53 : ∀ β α : ℝ, D53 x' s t β α = D53 x s t β α := by
    intro β α; unfold D53; rw [hY]
  have hq_of : ∀ α β : ℝ, x' 4 - x' 0 = α • (x' 6 - x' 0) + β • (x' 3 - x' 2) →
      x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) := by
    intro α β hq
    simp only [x'] at hq
    linear_combination (norm := module) -hq
  have tr : ∀ P : ℝ → ℝ → P1Data → Prop,
      (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → P α β (D53 x s t β α)) →
      ∀ α β : ℝ, x' 4 - x' 0 = α • (x' 6 - x' 0) + β • (x' 3 - x' 2) → P α β (D53 x' s t β α) := by
    intro P h α β hq
    rw [e53]; exact h α β (hq_of α β hq)
  have h21tr : ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ → ⟪x' 2, x' 0 - x' 6⟫ ≤ ⟪x' 1, x' 0 - x' 6⟫ := by
    intro h; simp only [x', i1]; exact h
  have hFn : ¬ Minimality.T24.Z0.FacetCellF (facNeg F) := by
    rintro ⟨k, u, hu, hn⟩
    apply hnf
    refine ⟨k, -u, ?_, ?_⟩
    · simpa [facNeg, inner_neg_left, inner_neg_right] using hu
    · intro s' hs'
      simpa [facNeg, inner_neg_left, inner_neg_right] using hn s' hs'
  have hRs : f3RsX x' = f3RsX x := by simp only [f3RsX, yF, hY]
  have a64 : F3Alt64 x s t → F3Alt64 x' s t := by
    rintro ⟨h1, h2, h3⟩
    refine ⟨by rw [hY]; exact h1, by rw [hY]; exact h2, ?_⟩
    rw [hRs, hY]
    exact tr (fun α β D => F3Lits D (p2T D (D.dl * β) (D.dl * (1 - α)) 0) (f3RsX x)
      (zC12 D (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 0)
        (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 1))) h3
  have a63 : F3Alt63 x s t → F3Alt63 x' s t := by
    rintro ⟨h1, h2, h3⟩
    refine ⟨by rw [hY]; exact h1, by rw [hY]; exact h2, ?_⟩
    rw [hRs, hY]
    exact tr (fun α β D => F3Lits D (p2T D (D.dl * (s * β)) (D.dl * (1 - s * α)) (D.dl * t))
      (f3RsX x) (zC12 D (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 0)
        (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 1))) h3
  refine seam_core6 x' (facNeg F) s t ?_ hFn ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨a, b, c⟩ := hO
    refine ⟨?_, ?_, ?_⟩ <;> simp only [x', i2] <;> assumption
  · simp only [x']; linear_combination (norm := module) -hx3
  · unfold b3; rw [hY]; exact hb
  · unfold gdet; rw [hY]; exact hg
  · simp only [x', i1, i2] at h5 ⊢; exact h5
  · simp only [x', i1, i2] at h60 ⊢; exact h60
  · simp only [x', i1, i2] at ha5 ⊢; exact ha5
  · simp only [x', i1, i2] at ha56 ⊢; exact ha56
  · simp only [x', i1, i2] at h43 ⊢; exact h43
  · simp only [x', i1, i2] at h40' ⊢; exact h40'
  · rw [hY]; exact hd
  · exact hs1
  · rw [show x' = fun i => -x i from rfl, Delta_neg]; linarith
  · rw [hY]; exact hS
  · intro h; exact hQ (q45_neg F s t h)
  · intro h1 h2
    have h1' : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ := by
      simp only [x', i1, i2] at h1; exact h1
    have h2' : ⟪x 2, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ := by
      simp only [x', i1, i2] at h2; exact h2
    have L := LA h1' h2'
    refine ⟨?_, ?_⟩
    · rcases L.z26 with h | ⟨h21, h⟩ | h
      · exact Or.inl (tr (fun _ _ D => D.Lits) h)
      · exact Or.inr (Or.inl ⟨h21tr h21, tr (fun _ _ D => H21Lits D) h⟩)
      · exact Or.inr (Or.inr (tr (fun _ _ D => PcLits D (p1T D)) h))
    · rcases L.z20 with h | ⟨h21, h⟩ | ⟨h21, h⟩ | ⟨h21, hc, h⟩ | ⟨h21, hCH, h⟩
      · exact Or.inl (tr (fun _ _ D => D.Lits ∧ D.dl ≤ D.m43) h)
      · exact Or.inr (Or.inl ⟨h21tr h21, tr (fun _ _ D => H21Lits D ∧ D.dl ≤ h21m43 D) h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h21tr h21, tr (fun α β D => X5Lits D
          ⟨-((s - 1) * β ^ 2), -((s - 1) * α ^ 2), t, 2 * (s - 1) * α * β, (t - s + 1) * α⟩) h⟩))
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h21tr h21, fun β α hq => hc β α (hq_of α β hq), ?_⟩)))
        exact tr (fun α β D => X5Lits D
          ⟨-((s - 1) * β * (1 - (s - 1) * β)), (s - 1) ^ 2 * α ^ 2, t ^ 2,
            -((s - 1) * α * (2 * (s - 1) * β - 1)), -(2 * t * (s - 1) * α)⟩) h
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨h21tr h21, by rw [hY]; exact hCH, ?_⟩)))
        rw [hY]
        exact tr (fun _ _ D => C12Lits D (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 0)
          (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 1)) h
  · intro h
    have h' : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫ := by
      simp only [x', i1, i2] at h; exact h
    have L := LB h'
    refine ⟨?_, tr (fun _ _ D => D.dl < D.d0) L.hdl,
      tr (fun _ _ D => StarLits D (p2T D D.dl 0 0)) L.s23,
      tr (fun _ _ D => StarLits D (p2T D (D.dl * (1 + (1 - s) * D.β)) (D.dl * ((s - 1) * D.α))
        (D.dl * (-t)))) L.s24,
      tr (fun _ _ D => StarLits D (p2T D D.e D.L2 (-D.q1))) L.s16, ?_, ?_⟩
    · have := L.fF53
      simp only [facNeg, x', i1]; exact this
    · rcases L.s64 with h | h
      · exact Or.inl (tr (fun α β D => StarLits D (p2T D (D.dl * β) (D.dl * (1 - α)) 0)) h)
      · exact Or.inr (a64 h)
    · rcases L.s63 with h | h
      · exact Or.inl (tr (fun α β D => StarLits D (p2T D (D.dl * (s * β)) (D.dl * (1 - s * α))
          (D.dl * t))) h)
      · exact Or.inr (a63 h)
  · intro h1 h2
    have h1' : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ := by
      simp only [x', i1, i2] at h1; exact h1
    have h2' : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫ := by
      simp only [x', i1, i2] at h2; exact h2
    have L := LC h1' h2'
    refine ⟨?_, h21tr L.h21, ?_, ?_, ?_, ?_⟩
    · have := L.fF53
      simp only [facNeg, x', i1]; exact this
    · exact tr (fun α β D => CpLits D (p2T D β (1 - α) 0)) L.p2a
    · exact tr (fun α β D => CpLits D (p2T D (s * β) (1 - s * α) t)) L.p2b
    · exact tr (fun _ _ D => C4Lits D (p2T D D.e D.L2 (-D.q1))) L.p3
    · exact tr (fun _ _ D => C4Lits D (p2T D D.c6 (D.d5 - D.d0) (-D.d0))) L.p4

/-! ### Task 4: satisfiability at exact shapes (frame form; `fF53`, `hdl` is a frame literal) -/

/-- `SeamLitsB6` frame literals, `S*` alternatives, shape s208seamR6P104_007146 (as `SeamStarB`). -/
example :
    let p : ℝ := 1081006427758255930499147 / 1281631307612250000000000
    let q : ℝ := 4237710756026568670064723 / 1281631307612250000000000
    let r : ℝ := 3016839046593027550891367 / 366180373603500000000000
    let a : ℝ := 406469 / 500000
    let b : ℝ := 1013021 / 500000
    let c : ℝ := 8164863 / 1000000
    let d : ℝ := 1016157 / 1000000
    let e : ℝ := 650597 / 1000000
    let f : ℝ := 15337 / 1000000
    let s : ℝ := 502687 / 500000
    let t : ℝ := 10003843000000 / 5126525230449
    let β : ℝ := 2563262615224500000 / 2918083088518716463
    let α : ℝ := 2707875314221000000 / 2918083088518716463
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    (let D := ofFrame p q r d e f s t β α
     D.dl < D.d0 ∧
     StarLits D (p2T D D.dl 0 0) ∧
     StarLits D (p2T D (D.dl * (1 + (1 - s) * β)) (D.dl * ((s - 1) * α)) (D.dl * (-t))) ∧
     StarLits D (p2T D D.e D.L2 (-D.q1)) ∧
     StarLits D (p2T D (D.dl * (s * β)) (D.dl * (1 - s * α)) (D.dl * t)) ∧
     StarLits D (p2T D (D.dl * β) (D.dl * (1 - α)) 0)) := by
  intro p q r a b c d e f s t β α
  simp only [StarLits, stNn, stDn, stmB, stma, stm43, stm60, stn, stc0, stc1, sth0, sth1, stm0, stm1,
    p2T, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23,
    sdf, sL1, spr, sKe, sKf, skB, sa1, p, q, r, a, b, c, d, e, f, s, t, β, α]
  norm_num

set_option maxHeartbeats 4000000 in
/-- `F3Alt64`/`F3Alt63` frame literals (`F3Lits` at the `F0 = -c3`, `F1 = d r - f p` instance), shape s208seamR6C105_011597. -/
example :
    let p : ℝ := 11106911176203679301161 / 11133758901300000000000
    let q : ℝ := 9177558808447635430639 / 2226751780260000000000
    let r : ℝ := 7677632447837352222233 / 1590536985900000000000
    let a : ℝ := 958703 / 1000000
    let b : ℝ := 472697 / 200000
    let c : ℝ := 4451513 / 1000000
    let d : ℝ := 1005477 / 1000000
    let e : ℝ := 210349 / 1000000
    let f : ℝ := 10171 / 1000000
    let s : ℝ := 106699 / 100000
    let t : ℝ := 846712625000 / 111337589013
    let β : ℝ := 11133758901300000 / 14704571910098087
    let α : ℝ := 11714165882375000 / 14704571910098087
    let F1 : ℝ := d * r - f * p
    let D := ofFrame p q r d e f s t β α
    let F0 : ℝ := -D.c3
    let DD : ℝ := d * (q + r - 1) + p * (1 - e - f)
    let σ0 : ℝ := a * (d + e + f - 1)
    let σ1 : ℝ := (d + e - 1) * (b + c - 1) - a * f
    let σ2 : ℝ := f * (a + b + c - 1)
    let Rs := f3Rs p q r d e f σ0 σ1 σ2 0 (DD - F1) F1
    let Rc := zC12 D F0 F1
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f ∧ p < d ∧ F0 < F1) ∧
    (F3Lits D (p2T D (D.dl * β) (D.dl * (1 - α)) 0) Rs Rc ∧
     F3Lits D (p2T D (D.dl * (s * β)) (D.dl * (1 - s * α)) (D.dl * t)) Rs Rc) := by
  intro p q r a b c d e f s t β α F1 D F0 DD σ0 σ1 σ2 Rs Rc
  simp only [F3Lits, f3Δ, f3nS, f3nC, f3mB, f3m43, f3m60, f3mS, f3mC, f3h33, f3h23, f3c1, f3c2,
    f3c3, f3Rs, fh1, fh2, fh3, zC12, p2T, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0,
    sdf, sL1, spr, Rs, Rc, D, F0, F1, DD, σ0, σ1, σ2, p, q, r, a, b, c, d, e, f, s, t, β, α]
  norm_num

/-- `C12Lits` (A266 alternative of `z20`), shape T6 s208seamR6P9001_000428. -/
example : -- T6 s208seamR6P9001_000428
    let p : ℝ := 2022656533576886831079 / 1858990410290000000000
    let q : ℝ := 2364770792627473192949 / 1858990410290000000000
    let r : ℝ := 26166647976208339565301 / 4647476025725000000000
    let a : ℝ := 126913 / 200000
    let b : ℝ := 20803 / 200000
    let c : ℝ := 1466947 / 500000
    let d : ℝ := 275041 / 250000
    let e : ℝ := 121089 / 500000
    let f : ℝ := 518277 / 1000000
    let s : ℝ := 53627 / 50000
    let t : ℝ := 2672474000000 / 557697123087
    let β : ℝ := 9294952051450000 / 24312857873262183
    let α : ℝ := 6332683961600000 / 8104285957754061
    let F0 : ℝ := 477566497699767 / 390625000000000
    let F1 : ℝ := 52333726406931402498283964313 / 9294952051450000000000000000
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    (let D := ofFrame p q r d e f s t β α; C12Pos D F0 F1 ∧ 0 < sKf D ∧ 0 < sKe D ∧ 0 < sa1 D ∧ y6det D (zC12 D F0 F1) ≠ 0 ∧ D.c3 ≠ 0 ∧ 0 ≤ y6O D (zC12 D F0 F1) ∧ 0 ≤ y6C D (zC12 D F0 F1) ∧ 0 ≤ y6mha D (zC12 D F0 F1) ∧ 0 < y6mH D (zC12 D F0 F1)) := by
  intro p q r a b c d e f s t β α F0 F1
  simp only [C12Pos, B7Lits, Y6Lits, zC12, y6det, y6O, y6C, y6mha, y6mH, y6m21, y6kO, y6kC, y6AO, y6AC, y6phi, b7mB, b7mha, b7M22, b7M23, b7H23s, b7m43a, b7m43b, b7m60a, b7m60b, b7m21a, b7DP, x5kap, x5W, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, sdf, sL1, spr, sKe, sKf, skB, sa1, cpC11, p, q, r, d, e, f, s, t, β, α, F0, F1]
  norm_num

end Minimality.SeamRoute6
