module

public import MathlibSubset
public import Minimality.Type24OffOB1R25bbD6
import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Type 24 off-`OB1`, R25bb, `Q < 0`: the explicit witness `u0 + eps (x2 - x6)` for the A7 arc (job R25BB-A7W)

nopert229 notes/R25BBL-SPEC.md, section 23.  On R25bb with `Q < 0` the view
`u(eps) = (1 - alpha - eps) (x6 - x2) - beta (x3 - x2)` (`alpha`, `beta` the coordinates of `x4 - x5` in the
orthogonal frame `x0 - x5`, `x3 - x5`) lies on the circle of facet `236`, and for small `eps > 0` carries the weak A7
letters (`R25bbLetAt_A7w`): the same facet signs as `R25bbLetAt_A7`, but the depth order `z0 < z2`, `z0 < z6` is replaced
by `z5 < z0`, `z5 < z2`, `z0 < z6 or z2 < z6` and three non-ties.
* `r25bbl_fcv_A7w_at` (`FaceChordView F 7` from the weak letters), `r25bbl_A7w_anchor`, `r25bbl_A7w_fcv`.
Named hypotheses: `hA7` (the intrinsic form of `t > t_A7`), `h02 h06 h26` (non-ties are not forced) and `hoff`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Topology
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Sym
open Minimality.RimFromSigns Minimality.T24.Q45

namespace Minimality.T24.OSpec
open Minimality.T24.Mer

variable {x : Fin 7 → ℝ³}

/-- Coordinate of `x4 - x5` along `x0 - x5`. -/
noncomputable def r25bbl_alpha (x : Fin 7 → ℝ³) : ℝ := ⟪x 4 - x 5, x 0 - x 5⟫ / ⟪x 0 - x 5, x 0 - x 5⟫

/-- Coordinate of `x4 - x5` along `x3 - x5`. -/
noncomputable def r25bbl_beta (x : Fin 7 → ℝ³) : ℝ := ⟪x 4 - x 5, x 3 - x 5⟫ / ⟪x 3 - x 5, x 3 - x 5⟫

/-- The witness direction `u0 + eps (x2 - x6)`, in the plane of `236`. -/
noncomputable def r25bbl_uA7 (x : Fin 7 → ℝ³) (eps : ℝ) : ℝ³ :=
  (1 - r25bbl_alpha x - eps) • (x 6 - x 2) - r25bbl_beta x • (x 3 - x 2)

/-- Weak A7 letters at a view `u` (T = 236). -/
def R25bbLetAt_A7w (F : S0xFac 9 s0x_S24 x) (u : ℝ³) : Prop :=
  ⟪F.N 4, u⟫ < 0 ∧ ⟪F.N 6, u⟫ < 0 ∧ ⟪F.N 8, u⟫ < 0 ∧ 0 < ⟪F.N 2, u⟫ ∧ ⟪F.N 3, u⟫ < 0 ∧
  0 < ⟪F.N 1, u⟫ ∧ ⟪F.N 5, u⟫ ≠ 0 ∧
  ⟪x 5, u⟫ < ⟪x 0, u⟫ ∧ ⟪x 5, u⟫ < ⟪x 2, u⟫ ∧ (⟪x 0, u⟫ < ⟪x 6, u⟫ ∨ ⟪x 2, u⟫ < ⟪x 6, u⟫) ∧
  ⟪x 0, u⟫ ≠ ⟪x 2, u⟫ ∧ ⟪x 0, u⟫ ≠ ⟪x 6, u⟫ ∧ ⟪x 2, u⟫ ≠ ⟪x 6, u⟫ ∧
  F.f 7 (x 0) < F.f 7 (x 5) ∧ r25bbl_hoff F 7 6 2 0

theorem r25bbl_fcv_A7w_at (F : S0xFac 9 s0x_S24 x) (u : ℝ³) (hnu : ⟪F.N 7, u⟫ = 0)
    (hL : R25bbLetAt_A7w F u) : FaceChordView F 7 := by
  obtain ⟨h4, h6, h8, h2, h3, h1, h5, d50, d52, hw, d02, d06, d26, hf, hoff⟩ := hL
  have d56 : ⟪x 5, u⟫ < ⟪x 6, u⟫ := by rcases hw with h | h <;> linarith
  have dp : 0 < ⟪F.N 8, u⟫ * ⟪F.N 6, u⟫ := mul_pos_of_neg_of_neg h8 h6
  have hmid := (chord_middle_iff_facet_signs F u 7 8 6 6 2 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hnu).2 dp
  have e0 : rimA7 0 = 0 := rfl
  have e1 : rimA7 1 = 6 := rfl
  have e2 : rimA7 2 = 2 := rfl
  have e3 : rimA7 3 = 5 := rfl
  have hinj : Function.Injective fun i : ZMod 4 => ⟪x (rimA7 i), u⟫ := by
    intro i j hij
    simp only at hij
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; simp only [e0, e1, e2, e3] at hij; first | linarith | exact d02 hij | exact d02 hij.symm | exact d06 hij | exact d06 hij.symm | exact d26 hij | exact d26 hij.symm)
  refine faceChordView_of_rimCert (k := 4) (by norm_num) F 7 u rimA7 1 tnA7 tpA7 spA7 cert_A7 hnu ?_
    h5 ?_ hinj (Or.inl ?_) ?_
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact ⟨h4, h1⟩
    · exact absurd rfl hi
    · exact ⟨h6, h2⟩
    · exact ⟨h3, h2⟩
  · intro q hq hqr
    have hq1 : q = 3 := by
      fin_cases q <;> first | rfl | exact absurd hq (by decide) | exact (hqr 1 rfl).elim | exact (hqr 2 rfl).elim
    subst hq1
    exact hmid
  · rcases lt_or_gt_of_ne d06 with h06 | h06 <;> rcases lt_or_gt_of_ne d26 with h26 | h26
    · -- z0 < z6, z2 < z6
      refine r25bbl_su4 hinj ⟨1, ?_, ?_, Or.inl ?_⟩
      · show ⟪x 0, u⟫ < ⟪x 6, u⟫
        exact h06
      · show ⟪x 2, u⟫ < ⟪x 6, u⟫
        exact h26
      · show ⟪x 5, u⟫ < ⟪x 2, u⟫
        exact d52
    · -- z0 < z6 < z2
      refine r25bbl_su4 hinj ⟨2, ?_, ?_, Or.inr ?_⟩
      · show ⟪x 6, u⟫ < ⟪x 2, u⟫
        exact h26
      · show ⟪x 5, u⟫ < ⟪x 2, u⟫
        exact d52
      · show ⟪x 0, u⟫ < ⟪x 6, u⟫
        exact h06
    · -- z6 < z0, z2 < z6
      refine r25bbl_su4 hinj ⟨0, ?_, ?_, Or.inl ?_⟩
      · show ⟪x 5, u⟫ < ⟪x 0, u⟫
        exact d50
      · show ⟪x 6, u⟫ < ⟪x 0, u⟫
        exact h06
      · show ⟪x 2, u⟫ < ⟪x 6, u⟫
        exact h26
    · exfalso
      rcases hw with h | h <;> linarith
  · refine ⟨0, by decide, fun m hm hmr => ?_, hoff⟩
    fin_cases m <;> first | exact absurd rfl hm | exact absurd hmr (by decide) | exact hf

/-- Eventually nonzero: `⟪y, u(eps)⟫ ≠ 0` for small `eps > 0` unless `y` is orthogonal to the plane of `236`. -/
theorem r25bbl_ev_ne_uA7 (x : Fin 7 → ℝ³) (y : ℝ³) (hβ : 0 < r25bbl_beta x)
    (h : ¬(⟪y, x 3 - x 2⟫ = 0 ∧ ⟪y, x 6 - x 2⟫ = 0)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪y, r25bbl_uA7 x ε⟫ ≠ 0 := by
  have key : ∀ ε : ℝ, ⟪y, r25bbl_uA7 x ε⟫ =
      ((1 - r25bbl_alpha x) * ⟪y, x 6 - x 2⟫ - r25bbl_beta x * ⟪y, x 3 - x 2⟫) + ε * (-⟪y, x 6 - x 2⟫) := by
    intro ε; simp only [r25bbl_uA7, inner_sub_right, real_inner_smul_right]; ring
  by_cases hP : (1 - r25bbl_alpha x) * ⟪y, x 6 - x 2⟫ - r25bbl_beta x * ⟪y, x 3 - x 2⟫ = 0
  · have h6 : ⟪y, x 6 - x 2⟫ ≠ 0 := by
      intro h6
      apply h
      refine ⟨?_, h6⟩
      rw [h6, mul_zero, zero_sub, neg_eq_zero] at hP
      rcases mul_eq_zero.mp hP with h0 | h0
      · exact absurd h0 hβ.ne'
      · exact h0
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := hε
    rw [key, hP, zero_add]
    exact mul_ne_zero hε.ne' (neg_ne_zero.mpr h6)
  · have hc : Continuous fun ε : ℝ => ((1 - r25bbl_alpha x) * ⟪y, x 6 - x 2⟫ -
        r25bbl_beta x * ⟪y, x 3 - x 2⟫) + ε * (-⟪y, x 6 - x 2⟫) := by fun_prop
    have := (hc.continuousAt (x := 0)).eventually_ne (y := 0) (by simpa using hP)
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun ε hε => by rw [key]; exact hε

set_option maxHeartbeats 3200000 in
/-- **A7 witness anchor** (R25bb, `Q < 0`): for small `eps > 0` the weak A7 letters hold at `u(eps)`. -/
private theorem r25bbl_A7w_anchor (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : ⟪x 3 - x 4, x 3 - x 5⟫ < 0)
    (hA7 : 0 < ⟪x 6 - x 0, r25bbl_uA7 x 0⟫ ∨ 0 < ⟪x 6 - x 2, r25bbl_uA7 x 0⟫)
    (h02 : ¬(⟪x 0 - x 2, x 3 - x 2⟫ = 0 ∧ ⟪x 0 - x 2, x 6 - x 2⟫ = 0))
    (h06 : ¬(⟪x 0 - x 6, x 3 - x 2⟫ = 0 ∧ ⟪x 0 - x 6, x 6 - x 2⟫ = 0))
    (h26 : ¬(⟪x 2 - x 6, x 3 - x 2⟫ = 0 ∧ ⟪x 2 - x 6, x 6 - x 2⟫ = 0))
    (hoff : r25bbl_hoff F 7 6 2 0) :
    ∃ eps : ℝ, 0 < eps ∧ ⟪F.N 7, r25bbl_uA7 x eps⟫ = 0 ∧ R25bbLetAt_A7w F (r25bbl_uA7 x eps) := by
  obtain ⟨s, t, r, c2, c6, c8, hs, ht, hst, hdec, hρ, e25, hc2, hc6, hc8, q2, q6, q8, hQC, E1, E2, hA, hB⟩ :=
    r25bbl_base F h4 h5 hra hb he hr5
  obtain ⟨v1, v2⟩ := offbb_vert F h4 h5
  obtain ⟨c4, c3, hc4, hc3, q4, q3⟩ := r25bbd6_N4_N3 F h4 h5 hra
  have ne := fun {a b : Fin 7} (h : a ≠ b) => ViewGen.sub_ne_zero_of_ne F h
  have hC : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ := by
    by_contra hc; push Not at hc
    linarith only [mul_nonneg (neg_nonneg.mpr hc) (show (0:ℝ) ≤ s + t - 1 by linarith only [hst]), hQC, hQ]
  have hs1 : s < 1 := by
    by_contra hc; push Not at hc
    linarith only [mul_nonneg (sub_nonneg.mpr hc) hA.le, mul_pos ht hC, E1]
  have ht1 : t < 1 := by
    by_contra hc; push Not at hc
    linarith only [mul_nonneg (sub_nonneg.mpr hc) hB.le, mul_pos hs hC, E2]
  -- orthogonal frame a = x0 - x5, b = x3 - x5, c = x6 - x4
  have hab : ⟪x 0 - x 5, x 3 - x 5⟫ = 0 := hr5
  have hba : ⟪x 3 - x 5, x 0 - x 5⟫ = 0 := by rw [real_inner_comm]; exact hr5
  have h5' : ⟪x 5 - x 0, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h5
  have hac : ⟪x 0 - x 5, x 6 - x 4⟫ = 0 := by
    rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_left, h5', neg_zero]
  have hca : ⟪x 6 - x 4, x 0 - x 5⟫ = 0 := by rw [real_inner_comm]; exact hac
  have hbc : ⟪x 3 - x 5, x 6 - x 4⟫ = 0 := v2
  have hcb : ⟪x 6 - x 4, x 3 - x 5⟫ = 0 := by rw [real_inner_comm]; exact v2
  have haa : 0 < ⟪x 0 - x 5, x 0 - x 5⟫ := real_inner_self_pos.mpr (ne (by decide : (0 : Fin 7) ≠ 5))
  have hbb : 0 < ⟪x 3 - x 5, x 3 - x 5⟫ := real_inner_self_pos.mpr (ne (by decide : (3 : Fin 7) ≠ 5))
  have hcc : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ := real_inner_self_pos.mpr (ne (by decide : (6 : Fin 7) ≠ 4))
  -- x4 - x5 = alpha a + beta b
  have h3 : x 3 = x 0 + (s • (x 4 - x 0) + t • (x 5 - x 0)) := by rw [← hdec]; abel
  have hs4 : s • (x 4 - x 5) = (s + t - 1) • (x 0 - x 5) + (x 3 - x 5) := by rw [h3]; module
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = s⁻¹ := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (s + t - 1) * β := ⟨_, rfl⟩
  have hsβ : s * β = 1 := by rw [hβ]; exact mul_inv_cancel₀ hs.ne'
  have hd : x 4 - x 5 = α • (x 0 - x 5) + β • (x 3 - x 5) := by
    calc x 4 - x 5 = β • (s • (x 4 - x 5)) := by rw [smul_smul, mul_comm, hsβ, one_smul]
      _ = α • (x 0 - x 5) + β • (x 3 - x 5) := by rw [hs4, hα]; module
  have halpha : r25bbl_alpha x = α := by
    unfold r25bbl_alpha
    rw [hd, inner_add_left, real_inner_smul_left, real_inner_smul_left, hba, mul_zero, add_zero]
    field_simp
  have hbeta : r25bbl_beta x = β := by
    unfold r25bbl_beta
    rw [hd, inner_add_left, real_inner_smul_left, real_inner_smul_left, hab, mul_zero, zero_add]
    field_simp
  have hβ0 : 0 < β := by rw [hβ]; exact inv_pos.mpr hs
  have hβ1 : 1 < β := by linarith only [mul_pos hβ0 (sub_pos.mpr hs1), hsβ]
  have hα0 : 0 < α := by rw [hα]; exact mul_pos (by linarith) hβ0
  have hα1' : 1 - α = (1 - t) * β := by rw [hα]; linear_combination (-1 : ℝ) * hsβ
  have hα1 : 0 < 1 - α := by rw [hα1']; exact mul_pos (by linarith) hβ0
  have hκ : 0 < (1 - α) * (1 - (1 + r)) + β * (1 + r) := by
    rcases le_or_gt r 0 with hr | hr
    · linarith only [mul_nonneg hα1.le (neg_nonneg.mpr hr), mul_pos hβ0 hρ]
    · linarith only [mul_pos hα0 hr, mul_pos (sub_pos.mpr hβ1) hρ]
  -- vector identities
  have hv62 : x 6 - x 2 = (1 - (1 + r)) • (x 6 - x 4) + α • (x 0 - x 5) + β • (x 3 - x 5) := by
    rw [show x 6 - x 2 = (x 6 - x 4) + (x 4 - x 5) - (x 2 - x 5) by abel, hd, e25]; module
  have hv32 : x 3 - x 2 = (x 3 - x 5) - (1 + r) • (x 6 - x 4) := by
    rw [show x 3 - x 2 = (x 3 - x 5) - (x 2 - x 5) by abel, e25]
  have hv06 : x 0 - x 6 = (1 - α) • (x 0 - x 5) - β • (x 3 - x 5) - (x 6 - x 4) := by
    rw [show x 0 - x 6 = (x 0 - x 5) - (x 6 - x 4) - (x 4 - x 5) by abel, hd]; module
  have hv26 : x 2 - x 6 = -((1 - (1 + r)) • (x 6 - x 4) + α • (x 0 - x 5) + β • (x 3 - x 5)) := by
    rw [← hv62]; abel
  have hu : ∀ ε : ℝ, r25bbl_uA7 x ε = ((1 - α - ε) * α) • (x 0 - x 5) + (-(α + ε) * β) • (x 3 - x 5) +
      ((1 - α - ε) * (1 - (1 + r)) + β * (1 + r)) • (x 6 - x 4) := by
    intro ε; unfold r25bbl_uA7; rw [halpha, hbeta, hv62, hv32]; module
  have hu1 : ∀ ε : ℝ, r25bbl_uA7 x ε = α • (x 0 - x 6) +
      (((1 - α) * (1 - (1 + r)) + β * (1 + r)) + α) • (x 6 - x 4) + ε • (x 2 - x 6) := by
    intro ε; rw [hu ε, hv06, hv26]; module
  have ia : ∀ ε : ℝ, ⟪x 0 - x 5, r25bbl_uA7 x ε⟫ = ((1 - α - ε) * α) * ⟪x 0 - x 5, x 0 - x 5⟫ := by
    intro ε; rw [hu ε]; simp only [inner_add_right, real_inner_smul_right, hab, hac]; ring
  have ib : ∀ ε : ℝ, ⟪x 3 - x 5, r25bbl_uA7 x ε⟫ = (-(α + ε) * β) * ⟪x 3 - x 5, x 3 - x 5⟫ := by
    intro ε; rw [hu ε]; simp only [inner_add_right, real_inner_smul_right, hba, hbc]; ring
  have ic : ∀ ε : ℝ, ⟪x 6 - x 4, r25bbl_uA7 x ε⟫ =
      ((1 - α - ε) * (1 - (1 + r)) + β * (1 + r)) * ⟪x 6 - x 4, x 6 - x 4⟫ := by
    intro ε; rw [hu ε]; simp only [inner_add_right, real_inner_smul_right, hca, hcb]; ring
  have hNu : ∀ (T : Fin 9) (ε : ℝ), ⟪F.N T, r25bbl_uA7 x ε⟫ =
      (1 - α - ε) * (F.f T (x 6) - F.f T (x 2)) - β * (F.f T (x 3) - F.f T (x 2)) := by
    intro T ε
    unfold r25bbl_uA7
    rw [halpha, hbeta, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub T 6 2, F.inner_sub T 3 2]
  have hlin : ∀ (y : ℝ³) (ε : ℝ), ⟪y, r25bbl_uA7 x ε⟫ = ⟪y, r25bbl_uA7 x 0⟫ + ε * ⟪y, x 2 - x 6⟫ := by
    intro y ε
    simp only [r25bbl_uA7, inner_sub_right, real_inner_smul_right]; ring
  -- facet values
  have fz : ∀ T : Fin 9, ∀ q : Fin 7, q ∈ s0x_S24 T → F.f T (x q) = 0 := fun T q h => F.zero T q h
  have fn : ∀ T : Fin 9, ∀ q : Fin 7, q ∉ s0x_S24 T → F.f T (x q) < 0 := fun T q h => F.neg T q h
  have f4_25 : F.f 4 (x 2) = F.f 4 (x 5) := by
    have h := F.hN 4 (x 2) (x 5)
    rw [e25, real_inner_smul_right, ← F.hN 4 (x 6) (x 4), fz 4 6 (by decide), fz 4 4 (by decide)] at h
    linarith
  have f4_3 : F.f 4 (x 3) = t * F.f 4 (x 5) := by
    have h := F.hN 4 (x 3) (x 0)
    rw [hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right, ← F.hN 4 (x 4) (x 0),
      ← F.hN 4 (x 5) (x 0), fz 4 0 (by decide), fz 4 4 (by decide)] at h
    linarith
  have r7 : F.f 7 (x 5) = (1 + r) * F.f 7 (x 4) := by
    have h := F.hN 7 (x 2) (x 5)
    rw [e25, real_inner_smul_right, ← F.hN 7 (x 6) (x 4), fz 7 2 (by decide), fz 7 6 (by decide)] at h
    linarith
  have f7_3 : F.f 7 (x 3) - F.f 7 (x 0) = s * (F.f 7 (x 4) - F.f 7 (x 0)) + t * (F.f 7 (x 5) - F.f 7 (x 0)) := by
    have h := F.hN 7 (x 3) (x 0)
    rw [hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right, ← F.hN 7 (x 4) (x 0),
      ← F.hN 7 (x 5) (x 0)] at h
    exact h
  have hs1' : s < 1 := hs1
  have hf7 : F.f 7 (x 0) < F.f 7 (x 5) := by
    have n0 := fn 7 0 (by decide)
    have n4 := fn 7 4 (by decide)
    rw [fz 7 3 (by decide), r7] at f7_3
    have e : (s + t - 1) * ((1 + r) * F.f 7 (x 4) - F.f 7 (x 0)) = -F.f 7 (x 4) * (s + (1 - s) * (1 + r)) := by
      linear_combination (-1 : ℝ) * f7_3
    have hp : 0 < s + (1 - s) * (1 + r) := by linarith only [mul_pos (sub_pos.mpr hs1') hρ, hs]
    have h2 : 0 < -F.f 7 (x 4) * (s + (1 - s) * (1 + r)) := mul_pos (by linarith) hp
    by_contra hc; push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ s + t - 1 by linarith)
      (show (1 + r) * F.f 7 (x 4) - F.f 7 (x 0) ≤ 0 by linarith)
    linarith
  -- eventualities
  have hβ' : 0 < r25bbl_beta x := by rw [hbeta]; exact hβ0
  have evA : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 - α :=
    (eventually_lt_nhds hα1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < 1 - α).filter_mono nhdsWithin_le_nhds
  have evC := eventually_pos_affine
    (A := (1 - α) * (1 - (1 + r)) + β * (1 + r)) (B := -(1 - (1 + r))) (Or.inl hκ)
  have hκα : 0 < ((1 - α) * (1 - (1 + r)) + β * (1 + r)) + α := by linarith
  have hN1P : 0 < -((((1 - α) * (1 - (1 + r)) + β * (1 + r)) + α) * F.f 1 (x 4)) := by
    have := mul_pos hκα (neg_pos.mpr (fn 1 4 (by decide)))
    linarith
  have evN1 := eventually_pos_affine
    (A := -((((1 - α) * (1 - (1 + r)) + β * (1 + r)) + α) * F.f 1 (x 4))) (B := F.f 1 (x 2))
    (Or.inl hN1P)
  have evw : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪x 0, r25bbl_uA7 x ε⟫ < ⟪x 6, r25bbl_uA7 x ε⟫ ∨
      ⟪x 2, r25bbl_uA7 x ε⟫ < ⟪x 6, r25bbl_uA7 x ε⟫ := by
    rcases hA7 with h | h
    · filter_upwards [eventually_pos_affine (A := ⟪x 6 - x 0, r25bbl_uA7 x 0⟫) (B := ⟪x 6 - x 0, x 2 - x 6⟫)
        (Or.inl h)] with ε hε
      rw [← hlin, inner_sub_left] at hε
      exact Or.inl (by linarith)
    · filter_upwards [eventually_pos_affine (A := ⟪x 6 - x 2, r25bbl_uA7 x 0⟫) (B := ⟪x 6 - x 2, x 2 - x 6⟫)
        (Or.inl h)] with ε hε
      rw [← hlin, inner_sub_left] at hε
      exact Or.inr (by linarith)
  have ne02 := r25bbl_ev_ne_uA7 x _ hβ' h02
  have ne06 := r25bbl_ev_ne_uA7 x _ hβ' h06
  have ne26 := r25bbl_ev_ne_uA7 x _ hβ' h26
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ⟪F.N 7, r25bbl_uA7 x ε⟫ = 0 ∧
      R25bbLetAt_A7w F (r25bbl_uA7 x ε) := by
    filter_upwards [evA, evC, evN1, evw, ne02, ne06, ne26, self_mem_nhdsWithin] with
      ε eA eC eN1 ew n02 n06 n26 hε
    have hε : 0 < ε := hε
    have hCε : 0 < (1 - α - ε) * (1 - (1 + r)) + β * (1 + r) := by linarith
    have hAε : 0 < 1 - α - ε := by linarith
    have hN7 : ⟪F.N 7, r25bbl_uA7 x ε⟫ = 0 := by
      rw [hNu, fz 7 6 (by decide), fz 7 2 (by decide), fz 7 3 (by decide)]; ring
    have e4 : ⟪F.N 4, r25bbl_uA7 x ε⟫ < 0 := by
      have : ⟪F.N 4, r25bbl_uA7 x ε⟫ = ε * F.f 4 (x 5) := by
        rw [hNu, fz 4 6 (by decide), f4_25, f4_3, hα]
        linear_combination (F.f 4 (x 5)) * hsβ
      rw [this]; exact mul_neg_of_pos_of_neg hε (fn 4 5 (by decide))
    have e6 : ⟪F.N 6, r25bbl_uA7 x ε⟫ < 0 := by
      rw [hNu, fz 6 2 (by decide), fz 6 3 (by decide)]
      linarith only [mul_neg_of_pos_of_neg hAε (fn 6 6 (by decide))]
    have e8 : ⟪F.N 8, r25bbl_uA7 x ε⟫ < 0 := by
      rw [hNu, fz 8 6 (by decide), fz 8 3 (by decide)]
      linarith only [mul_pos (neg_pos.mpr (fn 8 2 (by decide))) (show 0 < β - 1 + α + ε by linarith only [hβ1, hα0, hε])]
    have e2 : 0 < ⟪F.N 2, r25bbl_uA7 x ε⟫ := by
      rw [q2, show x 5 - x 3 = -(x 3 - x 5) by abel, inner_neg_right, real_inner_comm, ib]
      have : 0 < (α + ε) * β * ⟪x 3 - x 5, x 3 - x 5⟫ := by positivity
      linarith only [mul_pos hc2 this]
    have e3 : ⟪F.N 3, r25bbl_uA7 x ε⟫ < 0 := by
      rw [q3, real_inner_comm, ic]
      have : 0 < ((1 - α - ε) * (1 - (1 + r)) + β * (1 + r)) * ⟪x 6 - x 4, x 6 - x 4⟫ := by positivity
      linarith only [mul_pos hc3 this]
    have e1 : 0 < ⟪F.N 1, r25bbl_uA7 x ε⟫ := by
      rw [hu1 ε, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, F.inner_sub 1 0 6, F.inner_sub 1 6 4, F.inner_sub 1 2 6,
        fz 1 0 (by decide), fz 1 6 (by decide)]
      linarith only [eN1]
    have e5 : ⟪F.N 5, r25bbl_uA7 x ε⟫ ≠ 0 := by
      rw [hNu, fz 5 6 (by decide), fz 5 2 (by decide)]
      have := mul_pos hβ0 (neg_pos.mpr (fn 5 3 (by decide)))
      intro h; linarith only [h, this]
    have d50 : ⟪x 5, r25bbl_uA7 x ε⟫ < ⟪x 0, r25bbl_uA7 x ε⟫ := by
      rw [← sub_pos, ← inner_sub_left, ia]
      positivity
    have d52 : ⟪x 5, r25bbl_uA7 x ε⟫ < ⟪x 2, r25bbl_uA7 x ε⟫ := by
      rw [← sub_pos, ← inner_sub_left, e25, real_inner_smul_left, ic]
      positivity
    have d02 : ⟪x 0, r25bbl_uA7 x ε⟫ ≠ ⟪x 2, r25bbl_uA7 x ε⟫ := fun h =>
      n02 (by rw [inner_sub_left, h, sub_self])
    have d06 : ⟪x 0, r25bbl_uA7 x ε⟫ ≠ ⟪x 6, r25bbl_uA7 x ε⟫ := fun h =>
      n06 (by rw [inner_sub_left, h, sub_self])
    have d26 : ⟪x 2, r25bbl_uA7 x ε⟫ ≠ ⟪x 6, r25bbl_uA7 x ε⟫ := fun h =>
      n26 (by rw [inner_sub_left, h, sub_self])
    exact ⟨hε, hN7, e4, e6, e8, e2, e3, e1, e5, d50, d52, ew, d02, d06, d26, hf7, hoff⟩
  obtain ⟨ε, hε⟩ := hev.exists
  exact ⟨ε, hε⟩

/-- The A7 witness gives a `FaceChordView` on facet 236. -/
theorem r25bbl_A7w_fcv (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : ⟪x 3 - x 4, x 3 - x 5⟫ < 0)
    (hA7 : 0 < ⟪x 6 - x 0, r25bbl_uA7 x 0⟫ ∨ 0 < ⟪x 6 - x 2, r25bbl_uA7 x 0⟫)
    (h02 : ¬(⟪x 0 - x 2, x 3 - x 2⟫ = 0 ∧ ⟪x 0 - x 2, x 6 - x 2⟫ = 0))
    (h06 : ¬(⟪x 0 - x 6, x 3 - x 2⟫ = 0 ∧ ⟪x 0 - x 6, x 6 - x 2⟫ = 0))
    (h26 : ¬(⟪x 2 - x 6, x 3 - x 2⟫ = 0 ∧ ⟪x 2 - x 6, x 6 - x 2⟫ = 0))
    (hoff : r25bbl_hoff F 7 6 2 0) : FaceChordView F 7 := by
  obtain ⟨ε, -, hnu, hL⟩ := r25bbl_A7w_anchor F h4 h5 hra hb he hr5 hQ hA7 h02 h06 h26 hoff
  exact r25bbl_fcv_A7w_at F _ hnu hL

end Minimality.T24.OSpec
