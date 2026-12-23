module

public import Minimality.Type24OffOB1B1TX2c

/-!
# Type 24 off-`OB1`, B1T: the `S3 ∩ S7` corner views (job B1T-CORNER-LEAN)

nopert229 notes/B1TX2-SPEC.md, sections 10-11.  On `S3` (`f3 x2 = f3 x6`):
* `b1tx2dg_faceChordView`: for `f3 x1 < f3 x6`, the view `u = x4 - x5` in the plane of facet `0345` (rim `0 3 6 1`, far
  vertex `1`); named SAMPLED letters `B1TX2DGLet` (sg0, sg1, sg5, distinctness, hoff) and `B1TX2DGDepth` (M1, M2, M5);
  `sg7` is derived (`b1tx2dg_sg7`);
* `b1tx2dg_viewC`: for `f3 x6 < f3 x1`, view C with rim `6 1 0 5 3`, the DepthSep branch under the named `B1TX2CSep`;
* `b1tx2dg_dispatch`: either class gives `Gen.AnyFaceChord F` (not yet wired into the `B1TX2Leftover` dispatch).
-/

@[expose] public section


open scoped RealInnerProductSpace
open Finset Filter Topology Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT
  Minimality.T24.Q45 Minimality.T24.Mer Minimality.T24.Sym

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- The diagonal view `u = x4 - x5` in the plane of facet `0345`. -/
noncomputable def b1tx2dgU (x : Fin 7 → ℝ³) : ℝ³ := x 4 - x 5

private theorem b1tx2dg_mid4 (x0 x3 x4 x5 : ℝ³) (s t : ℝ)
    (hd : x3 - x0 = s • (x4 - x0) + t • (x5 - x0)) (hst : 0 < s + t) :
    x4 = x0 + (1 / (s + t)) • (x3 - x0) + (t / (s + t)) • (x4 - x5) := by
  rw [hd]; match_scalars <;> field_simp <;> ring

private theorem b1tx2dg_mid5 (x0 x3 x4 x5 : ℝ³) (s t : ℝ)
    (hd : x3 - x0 = s • (x4 - x0) + t • (x5 - x0)) (hst : 0 < s + t) :
    x5 = x0 + (1 / (s + t)) • (x3 - x0) + (-s / (s + t)) • (x4 - x5) := by
  rw [hd]; match_scalars <;> field_simp <;> ring

/-- `s + t > 1` (convexity of the quad `0 4 3 5`, from facet `346`). -/
private theorem b1tx2dg_st (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : 1 < s + t := by
  have h := congrArg (fun v => ⟪F.N 8, v⟫) hd
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub, F.zero 8 3 (by decide),
    F.zero 8 4 (by decide)] at h
  have n0 := F.neg 8 0 (by decide)
  have n5 := F.neg 8 5 (by decide)
  have ht := sp4_t_pos F hd
  by_contra hc
  push Not at hc
  linarith only [mul_pos ht (neg_pos.mpr n5),
    mul_nonneg (sub_nonneg.mpr hc) (neg_nonneg.mpr n0.le), h, ht, n5, hc, n0]

/-- **Engine, rim `0 3 6 1`, far vertex `1`.**  At a view `u` in the plane of `0345` with the facet signs of
`u = x4 - x5` and strict unimodal depth data `z0 < z1`, `z3 < z6`. -/
theorem b1tx2dg_fcv (F : S0xFac 9 s0x_S24 x) (u : ℝ³) (hN3 : ⟪F.N 3, u⟫ = 0)
    (hN1 : 0 < ⟪F.N 1, u⟫) (hN0 : ⟪F.N 0, u⟫ < 0) (hN5 : ⟪F.N 5, u⟫ < 0) (hN7 : ⟪F.N 7, u⟫ < 0)
    (hN8 : 0 < ⟪F.N 8, u⟫) (hN4 : 0 < ⟪F.N 4, u⟫)
    (hmid : ∀ q ∈ s0x_S24 3, q ≠ 0 → q ≠ 3 → ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧
      x q = x 0 + s • (x 3 - x 0) + δ • u)
    (m1 : ⟪x 0, u⟫ < ⟪x 1, u⟫) (m2 : ⟪x 3, u⟫ < ⟪x 6, u⟫)
    (h03 : ⟪x 0, u⟫ ≠ ⟪x 3, u⟫) (h13 : ⟪x 1, u⟫ ≠ ⟪x 3, u⟫) (h16 : ⟪x 1, u⟫ ≠ ⟪x 6, u⟫)
    (h06 : ⟪x 0, u⟫ ≠ ⟪x 6, u⟫)
    (hf : F.f 3 (x 1) < F.f 3 (x 6))
    (hfar : ⟪F.N 3, cross (x 3 - x 0) (x 1 - x 0)⟫ ≠ 0) : FaceChordView F 3 := by
  have r0 : r25zRim6 0 = 0 := rfl
  have r1 : r25zRim6 1 = 3 := rfl
  have r2 : r25zRim6 2 = 6 := rfl
  have r3 : r25zRim6 3 = 1 := rfl
  have a01 : (0 : ZMod 4) + 1 = 1 := rfl
  have a12 : (1 : ZMod 4) + 1 = 2 := rfl
  have a23 : (2 : ZMod 4) + 1 = 3 := rfl
  have a30 : (3 : ZMod 4) + 1 = 0 := rfl
  refine faceChordView_of_rimCert_cr (k := 4) (by norm_num) F 3 u r25zRim6 0
    r25zTn6 r25zTp6 r25zSp6 r25z_cert6 hN3 ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hN7, hN8⟩
    · exact ⟨hN5, hN1⟩
    · exact ⟨hN0, hN1⟩
  · rw [a01, r0, r1]; exact sp4_cross_ne F u hN4 hN8
  · intro q hq hqr
    rw [a01, r0, r1]
    exact hmid q hq (fun h => hqr 0 (by rw [r0]; exact h)) (fun h => hqr 1 (by rw [r1]; exact h))
  · intro i j hij
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl
    all_goals simp only [r0, r1, r2, r3] at hij ⊢
    all_goals first | (exfalso; linarith only [hij, m1, m2]) | (exfalso; apply h03; linarith only [hij, m1, m2]) |
      (exfalso; apply h13; linarith only [hij]) | (exfalso; apply h16; linarith only [hij]) | (exfalso; apply h06; linarith only [hij])
  · refine Or.inl (strictUnimodal_four_of_adj _ ?_ ?_ ?_)
    · intro i
      rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> simp only [a01, a12, a23, a30, r0, r1, r2, r3]
      · exact h03
      · exact m2.ne
      · exact h16.symm
      · exact m1.ne'
    · exact Or.inr (Or.inl (by simp only [r0, r3]; exact m1))
    · exact Or.inr (Or.inr (Or.inl (by simp only [r1, r2]; exact m2)))
  · rw [a01, r0, r1]
    refine ⟨3, by rw [r3]; decide, ?_, Or.inl ?_⟩
    · intro m hm hmT
      rcases zmod4_cases m with rfl | rfl | rfl | rfl
      · exact absurd (by decide) hmT
      · exact absurd (by decide) hmT
      · rw [r3, r2]; exact hf
      · exact absurd rfl hm
    · rw [r3]; exact hfar

/-- **`sg7` derived**: on `S3` (`f3 x2 = f3 x6`) with `c < |e5|^2` (`z5 < z0` along `u = x4 - x5`),
`<N7, x4 - x5> < 0`. -/
theorem b1tx2dg_sg7 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hnH : ¬ HlexB1 x)
    (hT : Q45TieLocusB1 x) (hS3 : F.f 3 (x 2) = F.f 3 (x 6))
    (hcP : ⟪x 4 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫) : ⟪F.N 7, b1tx2dgU x⟫ < 0 := by
  obtain ⟨b6, hb6, h⟩ := b1tx2_e5dec F
  have n32 := F.neg 3 2 (by decide)
  have hr : F.f 3 (x 6) / F.f 3 (x 2) = 1 := by rw [← hS3]; exact div_self n32.ne
  rw [hr] at h
  set q := -b6 * (F.f 2 (x 6) / F.f 2 (x 4)) with hq
  have h' : x 5 - x 0 = b6 • (x 6 - x 2) + q • (x 4 - x 0) := by
    rw [h]; module
  have hs := sp4_s_pos F hd
  have ht := sp4_t_pos F hd
  have hc := sp4_c_pos F hnH
  have e5v := b1tx2_e5 hT
  have hP : ⟪x 5 - x 0, x 5 - x 0⟫ = q * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    have := congrArg (fun v => ⟪x 5 - x 0, v⟫) h'
    simp only [inner_add_right, real_inner_smul_right, e5v] at this
    have hc2 : ⟪x 5 - x 0, x 4 - x 0⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ := real_inner_comm _ _
    rw [this, hc2]; ring
  have hq1 : 1 < q := by
    by_contra hc'
    push Not at hc'
    linarith only [mul_le_mul_of_nonneg_right hc' hc.le, hcP, hP, hc', hc]
  have n7 : ⟪F.N 7, x 6 - x 2⟫ = 0 := by
    rw [F.inner_sub, F.zero 7 6 (by decide), F.zero 7 2 (by decide)]; ring
  have hB : ⟪F.N 7, x 5 - x 0⟫ = q * ⟪F.N 7, x 4 - x 0⟫ := by
    rw [h']; simp only [inner_add_right, real_inner_smul_right, n7]; ring
  have n70 := F.neg 7 0 (by decide)
  have h3 : ⟪F.N 7, x 3 - x 0⟫ = -F.f 7 (x 0) := by
    rw [F.inner_sub, F.zero 7 3 (by decide)]; ring
  have h3' : ⟪F.N 7, x 3 - x 0⟫ = s * ⟪F.N 7, x 4 - x 0⟫ + t * ⟪F.N 7, x 5 - x 0⟫ := by
    rw [hd]; simp only [inner_add_right, real_inner_smul_right]
  have hA : 0 < ⟪F.N 7, x 4 - x 0⟫ := by
    have : (s + t * q) * ⟪F.N 7, x 4 - x 0⟫ = -F.f 7 (x 0) := by rw [← h3, h3', hB]; ring
    have hpos : 0 < s + t * q := by nlinarith only [hs, ht, hq1]
    by_contra hc'
    push Not at hc'
    linarith only [mul_nonneg hpos.le (neg_nonneg.mpr hc'), n70, this, hpos, hc']
  have : ⟪F.N 7, b1tx2dgU x⟫ = ⟪F.N 7, x 4 - x 0⟫ - ⟪F.N 7, x 5 - x 0⟫ := by
    unfold b1tx2dgU; rw [← inner_sub_right]; congr 1; abel
  rw [this, hB]; nlinarith only [hcP, hA, hc, hP]

/-- The affine and tie letters of the diagonal view `u = x4 - x5` on `0345` (spec 11.2 `B1TX2DGLet`).
SAMPLED: the facet signs `sg0 = -`, `sg1 = +`, `sg5 = -` hold 158 / 158 on the class `not Z1D, f3 x1 < f3 x6`
of `S3 /\ S7` (spec 11.1; `sg5` is equivalent to `f3 x1 < f3 x6` on `S3`, SAMPLED 38524 / 38524); the four depth
ties and `hoff` are generic non-coincidences (no tie samples). -/
def B1TX2DGLet {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 0, b1tx2dgU x⟫ < 0 ∧ 0 < ⟪F.N 1, b1tx2dgU x⟫ ∧ ⟪F.N 5, b1tx2dgU x⟫ < 0 ∧
  ⟪x 0, b1tx2dgU x⟫ ≠ ⟪x 3, b1tx2dgU x⟫ ∧ ⟪x 1, b1tx2dgU x⟫ ≠ ⟪x 3, b1tx2dgU x⟫ ∧
  ⟪x 1, b1tx2dgU x⟫ ≠ ⟪x 6, b1tx2dgU x⟫ ∧ ⟪x 0, b1tx2dgU x⟫ ≠ ⟪x 6, b1tx2dgU x⟫ ∧
  ⟪F.N 3, cross (x 3 - x 0) (x 1 - x 0)⟫ ≠ 0

/-- The metric depth letters of `u = x4 - x5`: `M1 : z0 < z1`, `M2 : z3 < z6`, `M5 : c < |e5|^2` (`z5 < z0`).
SAMPLED: each holds on 158 / 158 points of the class `not Z1D, f3 x1 < f3 x6` of `S3 /\ S7`, and each negation is
INFEASIBLE per point by an exact gfarkas certificate (spec 11.1; the multipliers depend on the affine position,
so they are NOT general identities; no hand proof exists). -/
def B1TX2DGDepth {x : Fin 7 → ℝ³} (_F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 0, b1tx2dgU x⟫ < ⟪x 1, b1tx2dgU x⟫ ∧ ⟪x 3, b1tx2dgU x⟫ < ⟪x 6, b1tx2dgU x⟫ ∧
  ⟪x 4 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫

/-- **B1T-DG** (spec 11.2): the facet-`0345` face chord at the diagonal view `u = x4 - x5` (rim `0 3 6 1`,
chord `0 -> 3`, far vertex `1`), on `S3` with `f3 x1 < f3 x6`. -/
theorem b1tx2dg_faceChordView (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hnH : ¬ HlexB1 x)
    (hT : Q45TieLocusB1 x) (hS3 : F.f 3 (x 2) = F.f 3 (x 6))
    (hC : F.f 3 (x 1) < F.f 3 (x 6)) (hL : B1TX2DGLet F) (hD : B1TX2DGDepth F) :
    FaceChordView F 3 := by
  obtain ⟨hN0, hN1, hN5, h03, h13, h16, h06, hoff⟩ := hL
  obtain ⟨m1, m2, hcP⟩ := hD
  have hs := sp4_s_pos F hd
  have ht := sp4_t_pos F hd
  have hst := b1tx2dg_st F hd
  have hN7 := b1tx2dg_sg7 F hd hnH hT hS3 hcP
  have hN3 : ⟪F.N 3, b1tx2dgU x⟫ = 0 := by
    unfold b1tx2dgU
    rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 5 (by decide)]; ring
  have hN4 : 0 < ⟪F.N 4, b1tx2dgU x⟫ := by
    unfold b1tx2dgU
    rw [F.inner_sub, F.zero 4 4 (by decide)]; linarith [F.neg 4 5 (by decide)]
  have hN8 : 0 < ⟪F.N 8, b1tx2dgU x⟫ := by
    unfold b1tx2dgU
    rw [F.inner_sub, F.zero 8 4 (by decide)]; linarith [F.neg 8 5 (by decide)]
  have hpos : 0 < s + t := by linarith
  have hmid : ∀ q ∈ s0x_S24 3, q ≠ 0 → q ≠ 3 → ∃ s' δ : ℝ, 0 < s' ∧ s' < 1 ∧ δ ≠ 0 ∧
      x q = x 0 + s' • (x 3 - x 0) + δ • b1tx2dgU x := by
    intro q hq hq0 hq3
    have hq' : q = 4 ∨ q = 5 := by revert q; decide
    rcases hq' with rfl | rfl
    · exact ⟨_, _, by positivity, (div_lt_one hpos).mpr hst, (div_pos ht hpos).ne',
        b1tx2dg_mid4 (x 0) (x 3) (x 4) (x 5) s t hd hpos⟩
    · exact ⟨_, _, by positivity, (div_lt_one hpos).mpr hst,
        (div_neg_of_neg_of_pos (neg_neg_of_pos hs) hpos).ne,
        b1tx2dg_mid5 (x 0) (x 3) (x 4) (x 5) s t hd hpos⟩
  exact b1tx2dg_fcv F _ hN3 hN1 hN0 hN5 hN7 hN8 hN4 hmid m1 m2 h03 h13 h16 h06 hC hoff


/-- The special-position letters of view C (spec 9.5 `B1TX2FC5Let`) without the gate clause and with the foot
letter of the `C` view for every minimiser (independent of `Z1D`). -/
def B1TX2CLet {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 1 - x 0, x 6 - x 2⟫ ≠ 0 ∧ ⟪x 1 - x 3, x 6 - x 2⟫ ≠ 0 ∧ ⟪x 1 - x 6, x 6 - x 2⟫ ≠ 0 ∧
  ⟪x 6 - x 3, x 6 - x 2⟫ ≠ 0 ∧ ⟪x 6 - x 0, x 6 - x 2⟫ ≠ 0 ∧ ⟪x 2 - x 1, x 6 - x 2⟫ ≠ 0 ∧
  ⟪x 2 - x 0, x 6 - x 2⟫ ≠ 0 ∧ ⟪x 2 - x 3, x 6 - x 2⟫ ≠ 0 ∧ ⟪x 2 - x 6, x 4 - x 0⟫ ≠ 0 ∧
  (∃ w ∈ ({0, 3, 5} : Finset (Fin 7)),
    ∀ m ∈ ({0, 3, 5} : Finset (Fin 7)), m ≠ w → F.f 5 (x w) < F.f 5 (x m)) ∧
  (∀ w ∈ ({0, 3, 5} : Finset (Fin 7)),
    (∀ m ∈ ({0, 3, 5} : Finset (Fin 7)), m ≠ w → F.f 5 (x w) < F.f 5 (x m)) → b1tx2fc5FootC F w)

/-- The DepthSep letter of view C on the class `Z1D, f3 x1 > f3 x6` when `z1 < z0` at `u0` (the minimum at `1`):
`z1 < z3 < z6` at `u0` and the far vertex `3` strictly below `0`, `5` in `f5`.  SAMPLED: 50 / 50 of the 195
points of the class with `z1 < z0` (spec 11.3: two maxima {6, 0}, two minima {1, 5}; far vertex 3 on 195 / 195).
Not derived. -/
def B1TX2CSep {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 1 - x 0, x 6 - x 2⟫ < 0 →
    ⟪x 1 - x 3, x 6 - x 2⟫ < 0 ∧ ⟪x 3 - x 6, x 6 - x 2⟫ < 0 ∧
    F.f 5 (x 3) < F.f 5 (x 0) ∧ F.f 5 (x 3) < F.f 5 (x 5)

set_option maxHeartbeats 1000000 in
/-- View C (`b1tx2dg_viewC`) with its letters as separate hypotheses (the unused letters `t21, t20, t23` dropped);
the foot letter is required only for the (some) minimiser `hex` of `f5` on `{0, 3, 5}`. -/
theorem b1tx2dg_viewC_core (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) (hnH : ¬ HlexB1 x)
    (hT : Q45TieLocusB1 x) (hX2 : F.f 3 (x 2) ≤ F.f 3 (x 6))
    (l10 : ⟪x 1 - x 0, x 6 - x 2⟫ ≠ 0) (l13 : ⟪x 1 - x 3, x 6 - x 2⟫ ≠ 0)
    (l16 : ⟪x 1 - x 6, x 6 - x 2⟫ ≠ 0) (l63 : ⟪x 6 - x 3, x 6 - x 2⟫ ≠ 0)
    (l60 : ⟪x 6 - x 0, x 6 - x 2⟫ ≠ 0) (lx2 : ⟪x 2 - x 6, x 4 - x 0⟫ ≠ 0)
    (hex : ∃ w ∈ ({0, 3, 5} : Finset (Fin 7)),
      ∀ m ∈ ({0, 3, 5} : Finset (Fin 7)), m ≠ w → F.f 5 (x w) < F.f 5 (x m))
    (hfoot : ∀ w ∈ ({0, 3, 5} : Finset (Fin 7)),
      (∀ m ∈ ({0, 3, 5} : Finset (Fin 7)), m ≠ w → F.f 5 (x w) < F.f 5 (x m)) → b1tx2fc5FootC F w)
    (hC : F.f 3 (x 6) < F.f 3 (x 1)) (hSep : B1TX2CSep F) : FaceChordView F 5 := by
  have hA35 := b1tx2fc5_hA35 F hd hnH hT lx2
  have h1c := b1tx2fc5_h1c F hnH hT
  have hZ1 := b1tx2_Z1w F hd hs1 hnH hT hX2
  have l65 := b1tx2fc5_tie5 hT 6 l60
  have l15 := b1tx2fc5_tie5 hT 1 l10
  have fN7 := b1tx2fc5_N7 F
  obtain ⟨_, _, _, _, _, _, _, _, _, fN7a, _, _⟩ := b1tx2_facets' F hX2
  have hS3' : 0 < 1 * (F.f 3 (x 1) - F.f 3 (x 6)) ∨ F.f 3 (x 2) < F.f 3 (x 6) :=
    Or.inl (by linarith)
  have hev := b1tx2fc5_ev F 1 hX2 hS3' hA35
  have hA30' : 0 < ⟪x 3 - x 0, x 6 - x 2⟫ := by
    have : x 3 - x 0 = (x 3 - x 5) + (x 5 - x 0) := by abel
    rw [this, inner_add_left, b1tx2_e5 hT]; linarith
  have hA30 := hA30'.ne'
  obtain ⟨_, hfin⟩ := (show ∀ᶠ μ in 𝓝[>] (0 : ℝ), FaceChordView F 5 from by
    filter_upwards [hev, b1tx2fc5_ev_pair x 1 1 0 l10, b1tx2fc5_ev_pair x 1 1 3 l13,
      b1tx2fc5_ev_pair x 1 1 6 l16, b1tx2fc5_ev_pair x 1 6 3 l63,
      b1tx2fc5_ev_pair x 1 6 0 l60,
      b1tx2fc5_ev_pair x 1 1 5 l15, b1tx2fc5_ev_pair x 1 6 5 l65,
      b1tx2fc5_ev_pair x 1 3 0 hA30] with μ hq p10 p13 p16 p63 p60 p15
      p65 p30
    obtain ⟨⟨hμ0, hμ1⟩, hN0, hN1, hN2, hN3, hN4, hN5, hN6, hN8, hz35⟩ := hq
    set u := b1tx2fc5U x (1 * μ) with hu
    have hN7 : ⟪F.N 7, u⟫ < 0 := by
      rw [hu, b1tx2fc5_inner', fN7a]; nlinarith only [fN7, hμ0]
    have hz50 : ⟪x 5, u⟫ < ⟪x 0, u⟫ := by
      have := b1tx2fc5_z50 hT (1 * μ)
      rw [inner_sub_left] at this
      nlinarith only [this, h1c, hμ0]
    have hz35' : ⟪x 5, u⟫ < ⟪x 3, u⟫ := by
      rw [inner_sub_left] at hz35; linarith
    have n10 := b1tx2fc5_ne l10 p10.1 p10.2
    have n13 := b1tx2fc5_ne l13 p13.1 p13.2
    have n16 := b1tx2fc5_ne l16 p16.1 p16.2
    have n63 := b1tx2fc5_ne l63 p63.1 p63.2
    have n60 := b1tx2fc5_ne l60 p60.1 p60.2
    have n15 := b1tx2fc5_ne l15 p15.1 p15.2
    have n65 := b1tx2fc5_ne l65 p65.1 p65.2
    have z03 : ⟪x 0, u⟫ < ⟪x 3, u⟫ := p30.2 hA30'
    have r0 : b1tx2fc5RimC 0 = 6 := rfl
    have r1 : b1tx2fc5RimC 1 = 1 := rfl
    have r2 : b1tx2fc5RimC 2 = 0 := rfl
    have r3 : b1tx2fc5RimC 3 = 5 := rfl
    have r4 : b1tx2fc5RimC 4 = 3 := rfl
    have a01 : (0 : ZMod 5) + 1 = 1 := rfl
    have c5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    have hinj : Function.Injective fun i : ZMod 5 => ⟪x (b1tx2fc5RimC i), u⟫ := by
      intro i j hij
      simp only at hij
      rcases c5 i with rfl | rfl | rfl | rfl | rfl <;> rcases c5 j with rfl | rfl | rfl | rfl | rfl
      all_goals simp only [r0, r1, r2, r3, r4] at hij
      all_goals first | rfl | (exfalso; linarith only [hz50, hij, z03]) | exact absurd hij n10 | exact absurd hij.symm n10 |
        exact absurd hij n13 | exact absurd hij.symm n13 | exact absurd hij n16 |
        exact absurd hij.symm n16 | exact absurd hij n63 | exact absurd hij.symm n63 |
        exact absurd hij n60 | exact absurd hij.symm n60 | exact absurd hij n15 |
        exact absurd hij.symm n15 | exact absurd hij n65 | exact absurd hij.symm n65
    have hcr : cross u (x (b1tx2fc5RimC (0 + 1)) - x (b1tx2fc5RimC 0)) ≠ 0 := by
      rw [a01, r0, r1]
      exact cross_ne_zero_of_facet_signs F u 7 0 6 1 (by decide) (by decide) (by decide)
        (by decide) (mul_pos_of_neg_of_neg hN7 hN0)
    have hz : UniOrSep (fun i : ZMod 5 => x (b1tx2fc5RimC i)) u := by
      rcases le_or_gt 0 ⟪x 1 - x 0, x 6 - x 2⟫ with hG' | hneg
      · have z01 : ⟪x 0, u⟫ < ⟪x 1, u⟫ := p10.2 (lt_of_le_of_ne hG' (Ne.symm l10))
        have hZ : ⟪x 1, u⟫ < ⟪x 6, u⟫ ∨ ⟪x 3, u⟫ < ⟪x 6, u⟫ := by
          rcases hZ1 with h | h | h
          · exact absurd h (not_lt.mpr hG')
          · exact Or.inl (p16.1 h)
          · refine Or.inr (p63.2 ?_)
            rw [← neg_sub, inner_neg_left]; linarith
        exact Or.inl (b1tx2fc5_su5C _ hz50 hz35' z01 n16.symm n63.symm hZ)
      · obtain ⟨s13, s36, w30, w35⟩ := hSep hneg
        have z13 : ⟪x 1, u⟫ < ⟪x 3, u⟫ := p13.1 s13
        have z36 : ⟪x 3, u⟫ < ⟪x 6, u⟫ := p63.2 (by rw [← neg_sub, inner_neg_left]; linarith)
        have hN50 : F.N 5 ≠ 0 := by
          intro h0
          have h1 := F.neg 5 0 (by decide)
          have h2 := F.zero 5 1 (by decide)
          have h3 := F.hN 5 (x 0) (x 1)
          rw [h0, inner_zero_left] at h3
          linarith
        obtain ⟨κ, hκ, hκe⟩ := Minimality.RimFromSigns.det3_edgeOn_facet F 5 6 1 (by decide) (by decide) u hN5 (by
          rw [a01, r0, r1] at hcr; exact hcr) hN50
        refine Or.inr ⟨0, 4, ?_, Or.inl ⟨?_, ?_⟩⟩
        · intro j hj
          have e1 : ∀ y : ℝ³, det3 (x (b1tx2fc5RimC (0 + 1)) - x (b1tx2fc5RimC 0))
              (y - x (b1tx2fc5RimC 4)) u = κ * F.f 5 y - κ * F.f 5 (x 3) := by
            intro y
            have := hκe y; have h2 := hκe (x 3)
            rw [a01, r0, r1, r4]
            have hlin : det3 (x 1 - x 6) (y - x 3) u =
                det3 (x 1 - x 6) (y - x 6) u - det3 (x 1 - x 6) (x 3 - x 6) u := by
              simp only [det3_expand, PiLp.sub_apply]; ring
            rw [hlin, this, h2]
          have e2 : det3 (x (b1tx2fc5RimC (0 + 1)) - x (b1tx2fc5RimC 0))
              (x (b1tx2fc5RimC 4) - x (b1tx2fc5RimC 0)) u = κ * F.f 5 (x 3) := by
            have := hκe (x 3)
            rw [a01, r0, r1, r4]; exact this
          have n3 : F.f 5 (x 3) < 0 := F.neg 5 3 (by decide)
          rw [e1, e2]
          have hκ2 : 0 < κ ^ 2 := sq_pos_of_ne_zero hκ
          have key : 0 < F.f 5 (x (b1tx2fc5RimC j)) - F.f 5 (x 3) := by
            rcases c5 j with rfl | rfl | rfl | rfl | rfl
            · rw [r0, F.zero 5 6 (by decide)]; linarith
            · rw [r1, F.zero 5 1 (by decide)]; linarith
            · rw [r2]; linarith [F.neg 5 0 (by decide)]
            · rw [r3]; linarith
            · exact absurd rfl hj
          have : (κ * F.f 5 (x (b1tx2fc5RimC j)) - κ * F.f 5 (x 3)) * (κ * F.f 5 (x 3)) =
              κ ^ 2 * ((F.f 5 (x (b1tx2fc5RimC j)) - F.f 5 (x 3)) * F.f 5 (x 3)) := by ring
          rw [this]
          exact mul_neg_of_pos_of_neg hκ2 (mul_neg_of_pos_of_neg key n3)
        · intro s h1 h2
          have hv : ((0 : ZMod 5) - 4).val = 1 := by decide
          rw [hv] at h2
          have : s = 1 := by omega
          subst this
          have : b1tx2fc5RimC (4 + ((1 : ℕ) : ZMod 5)) = 6 := by decide
          show ⟪x (b1tx2fc5RimC 4), u⟫ < ⟪x (b1tx2fc5RimC (4 + ((1 : ℕ) : ZMod 5))), u⟫
          rw [this, r4]; exact z36
        · intro s h1 h2
          have hv : ((0 : ZMod 5) - 4).val = 1 := by decide
          rw [hv] at h1
          have : s = 2 ∨ s = 3 ∨ s = 4 := by omega
          rcases this with rfl | rfl | rfl
          · have : b1tx2fc5RimC (4 + ((2 : ℕ) : ZMod 5)) = 1 := by decide
            show ⟪x (b1tx2fc5RimC (4 + ((2 : ℕ) : ZMod 5))), u⟫ < ⟪x (b1tx2fc5RimC 4), u⟫
            rw [this, r4]; exact z13
          · have : b1tx2fc5RimC (4 + ((3 : ℕ) : ZMod 5)) = 0 := by decide
            show ⟪x (b1tx2fc5RimC (4 + ((3 : ℕ) : ZMod 5))), u⟫ < ⟪x (b1tx2fc5RimC 4), u⟫
            rw [this, r4]; exact z03
          · have : b1tx2fc5RimC (4 + ((4 : ℕ) : ZMod 5)) = 5 := by decide
            show ⟪x (b1tx2fc5RimC (4 + ((4 : ℕ) : ZMod 5))), u⟫ < ⟪x (b1tx2fc5RimC 4), u⟫
            rw [this, r4]; exact hz35'
    refine faceChordView_of_rimCert_cr (k := 5) (by norm_num) F 5 u b1tx2fc5RimC 0 b1tx2fc5TnC
      b1tx2fc5TpC b1tx2fc5SpC b1tx2fc5_certC hN5 ?_ hcr ?_ hinj hz ?_
    · intro i hi
      rcases c5 i with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hi
      · exact ⟨hN0, hN1⟩
      · exact ⟨hN2, hN3⟩
      · exact ⟨hN6, hN3⟩
      · exact ⟨hN7, hN8⟩
    · intro q hq hqr
      rw [a01, r0, r1]
      fin_cases q <;> first
        | exact absurd hq (by decide)
        | exact absurd rfl (hqr 0)
        | exact absurd rfl (hqr 1)
        | exact ⟨μ, -1, hμ0, hμ1, by norm_num, b1tx2fc5_midC μ⟩
    · obtain ⟨w0, hw0, hmin⟩ := hex
      have hft := hfoot w0 hw0 hmin
      simp only [mem_insert, mem_singleton] at hw0
      rcases hw0 with rfl | rfl | rfl
      · refine ⟨2, by rw [r2]; decide, fun m hm hmS => ?_, ?_⟩
        · fin_cases m <;> first | exact absurd hmS (by decide) | exact absurd rfl hm |
            exact hmin 3 (by simp) (by decide) | exact hmin 5 (by simp) (by decide)
        · rw [a01, r0, r1, r2]; exact hft
      · refine ⟨4, by rw [r4]; decide, fun m hm hmS => ?_, ?_⟩
        · fin_cases m <;> first | exact absurd hmS (by decide) | exact absurd rfl hm |
            exact hmin 0 (by simp) (by decide) | exact hmin 5 (by simp) (by decide)
        · rw [a01, r0, r1, r4]; exact hft
      · refine ⟨3, by rw [r3]; decide, fun m hm hmS => ?_, ?_⟩
        · fin_cases m <;> first | exact absurd hmS (by decide) | exact absurd rfl hm |
            exact hmin 0 (by simp) (by decide) | exact hmin 3 (by simp) (by decide)
        · rw [a01, r0, r1, r3]; exact hft).exists
  exact hfin

set_option maxHeartbeats 1000000 in
/-- **View C for `f3 x1 > f3 x6`** (with or without `Z1D`): the C view with its standard rim `6 1 0 5 3`;
strictly unimodal when `z0 < z1` at `u0`, else depth-separated (chord `6 -> 1`, far vertex `3`) under the named
letter `B1TX2CSep`.  The gate clause of `B1TX2FC5Let` is replaced by `hC`. -/
theorem b1tx2dg_viewC (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) (hnH : ¬ HlexB1 x)
    (hT : Q45TieLocusB1 x) (hX2 : F.f 3 (x 2) ≤ F.f 3 (x 6)) (hL : B1TX2CLet F)
    (hC : F.f 3 (x 6) < F.f 3 (x 1)) (hSep : B1TX2CSep F) : FaceChordView F 5 := by
  obtain ⟨l10, l13, l16, l63, l60, _, _, _, lx2, hex, hfoot⟩ := hL
  exact b1tx2dg_viewC_core F hd hs1 hnH hT hX2 l10 l13 l16 l63 l60 lx2 hex hfoot hC hSep

/-- **Dispatcher for the gate-false part of the `S3` corner**: `f3 x1 < f3 x6` goes to the diagonal view
(facet `0345`), `f3 x6 < f3 x1` to view C (facet `126`), each under its named letters. -/
theorem b1tx2dg_dispatch (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) (hnH : ¬ HlexB1 x)
    (hT : Q45TieLocusB1 x) (hS3 : F.f 3 (x 2) = F.f 3 (x 6))
    (h : (F.f 3 (x 1) < F.f 3 (x 6) ∧ B1TX2DGLet F ∧ B1TX2DGDepth F) ∨
      (F.f 3 (x 6) < F.f 3 (x 1) ∧ B1TX2CLet F ∧ B1TX2CSep F)) : Gen.AnyFaceChord F := by
  rcases h with ⟨hC, hL, hD⟩ | ⟨hC, hL, hS⟩
  · exact ⟨3, b1tx2dg_faceChordView F hd hnH hT hS3 hC hL hD⟩
  · exact ⟨5, b1tx2dg_viewC F hd hs1 hnH hT hS3.le hL hC hS⟩

end Minimality.T24.OSpec
