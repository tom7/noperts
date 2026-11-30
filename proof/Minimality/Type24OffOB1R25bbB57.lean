module

public import Minimality.Type24OffOB1R25bbQ0
public import Minimality.Type24OffOB1R25bbL2

/-!
# Type 24 off-`OB1`: R25bb anchor views B5 / B7 and the dispatcher (job R25BB-B57)

nopert229 notes/R25BBL-SPEC.md, sections 9-10 (identities of B7's letters corrected in section 13.2).
* `r25bbl_B5_anchor`, `r25bbl_fcv_B5_at`: facet 012 at `u = (x2 - x0) + eps (x1 - x0)` for `Q > 0` (rim 1 2 5 3 6);
* `r25bbl_B7_anchor`, `r25bbl_fcv_B7_at`: facet 236 at `u7 + eps (x3 - x6)` for `Q < 0` (rim 0 2 6 4);
* `r25bb_close`: R25bb literals and the named anchor letters on each side of `Q` give `IsRupert` (`Q = 0` by ParBox).
Named hypotheses still SAMPLED: B5 `L31`, `L36`, depth distinctness, rim shape, `hoff`; B7 `L24`, `L20 ∨ L26`, distinctness, `hoff`.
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

/-- Small-eps persistence of a strict depth inequality along `u0 + eps e`. -/
theorem r25bbl_ev_lt (a b u0 e : ℝ³) (h : ⟪a, u0⟫ < ⟪b, u0⟫) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪a, u0 + ε • e⟫ < ⟪b, u0 + ε • e⟫ := by
  filter_upwards [eventually_pos_affine (A := ⟪b, u0⟫ - ⟪a, u0⟫) (B := ⟪b, e⟫ - ⟪a, e⟫)
    (Or.inl (by linarith))] with t ht
  simp only [inner_add_right, real_inner_smul_right]; linarith

theorem r25bbl_ev_ne (a b u0 e : ℝ³) (h : ⟪a, u0⟫ ≠ ⟪b, u0⟫) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪a, u0 + ε • e⟫ ≠ ⟪b, u0 + ε • e⟫ := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [r25bbl_ev_lt a b u0 e h] with t ht using ht.ne
  · filter_upwards [r25bbl_ev_lt b a u0 e h] with t ht using ht.ne'

/-- `StrictUnimodal` of a 5-cycle `z0 .. z4` with valley `z2 < z3 < z4`, `z3 < z1`, `z3 < z0`
and no double peak among `z0 z1 z4`. -/
theorem r25bbl_su5 (z : ZMod 5 → ℝ) (h23 : z 2 < z 3) (h34 : z 3 < z 4) (h31 : z 3 < z 1)
    (n01 : z 0 ≠ z 1) (n04 : z 0 ≠ z 4)
    (hno : ¬ (z 0 < z 1 ∧ z 0 < z 4)) : StrictUnimodal z := by
  have c1 : (0 : ZMod 5) - 1 = 4 := by decide
  have c2 : (1 : ZMod 5) - 1 = 0 := by decide
  have c3 : (2 : ZMod 5) - 1 = 1 := by decide
  have c4 : (3 : ZMod 5) - 1 = 2 := by decide
  have c5 : (4 : ZMod 5) - 1 = 3 := by decide
  have d1 : (0 : ZMod 5) + 1 = 1 := by decide
  have d2 : (1 : ZMod 5) + 1 = 2 := by decide
  have d3 : (2 : ZMod 5) + 1 = 3 := by decide
  have d4 : (3 : ZMod 5) + 1 = 4 := by decide
  have d5 : (4 : ZMod 5) + 1 = 0 := by decide
  have key : ∀ p : ZMod 5, (∀ i : ZMod 5, (z (i - 1) < z i ∧ z (i + 1) < z i) ↔ i = p) →
      (univ.filter fun i : ZMod 5 => z (i - 1) < z i ∧ z (i + 1) < z i).card = 1 := by
    intro p hp
    rw [Finset.card_eq_one]
    refine ⟨p, ?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact hp i
  refine ⟨fun i => ?_, ?_⟩
  · rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [d1, d2, d3, d4, d5] <;> intro h <;>
      first | linarith | exact n01 h | exact n04 h.symm
  · rcases lt_or_gt_of_ne n01 with h01 | h01 <;> rcases lt_or_gt_of_ne n04 with h04 | h04
    · exact absurd ⟨h01, h04⟩ hno
    · refine key 1 fun i => ?_
      rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
        simp only [c1, c2, c3, c4, c5, d1, d2, d3, d4, d5] <;>
        first
        | exact ⟨fun _ => by decide, fun _ => ⟨by linarith, by linarith⟩⟩
        | exact ⟨fun ⟨a, b⟩ => by exfalso; linarith, fun h => absurd h (by decide)⟩
    · refine key 4 fun i => ?_
      rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
        simp only [c1, c2, c3, c4, c5, d1, d2, d3, d4, d5] <;>
        first
        | exact ⟨fun _ => by decide, fun _ => ⟨by linarith, by linarith⟩⟩
        | exact ⟨fun ⟨a, b⟩ => by exfalso; linarith, fun h => absurd h (by decide)⟩
    · refine key 0 fun i => ?_
      rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
        simp only [c1, c2, c3, c4, c5, d1, d2, d3, d4, d5] <;>
        first
        | exact ⟨fun _ => by decide, fun _ => ⟨by linarith, by linarith⟩⟩
        | exact ⟨fun ⟨a, b⟩ => by exfalso; linarith, fun h => absurd h (by decide)⟩

/-! ### B5: facet 012 circle, anchor `x2 - x0`, Q > 0 -/

set_option maxHeartbeats 800000 in
/-- Data of R25bb with `Q > 0` used by the B5 anchor. -/
theorem r25bbl_B5_data (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : 0 < ⟪x 3 - x 4, x 3 - x 5⟫) :
    0 < ⟪x 2 - x 3, x 2 - x 0⟫ ∧ ⟪F.N 8, x 2 - x 0⟫ < 0 ∧
      (∃ c2 : ℝ, 0 < c2 ∧ ∀ y, ⟪F.N 2, y⟫ = c2 * ⟪y, x 5 - x 3⟫) ∧
      F.f 0 (x 3) < F.f 0 (x 5) ∧ F.f 0 (x 3) < F.f 0 (x 6) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  have ne := fun {a b : Fin 7} (h : a ≠ b) => ViewGen.sub_ne_zero_of_ne F h
  obtain ⟨v1, v2⟩ := offbb_vert F h4 h5
  obtain ⟨r, hr⟩ := Minimality.T24.OSpec.offv_bb_par F h4 h5 hra hb he
  have e25 : x 2 - x 5 = (1 + r) • (x 6 - x 4) := by
    rw [add_smul, one_smul, ← hr]; abel
  have o4_30 : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hra
  have o4_06 : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left, real_inner_comm, h4, neg_zero]
  have o4_03 : ⟪x 0 - x 4, x 3 - x 4⟫ = 0 := hra
  have o4_36 : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := v1
  have o5_32 : ⟪x 3 - x 5, x 2 - x 5⟫ = 0 := by rw [e25, real_inner_smul_right, v2, mul_zero]
  have o5_02 : ⟪x 0 - x 5, x 2 - x 5⟫ = 0 := by
    rw [e25, real_inner_smul_right, show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_left,
      real_inner_comm, h5, neg_zero, mul_zero]
  have o5_30 : ⟪x 3 - x 5, x 0 - x 5⟫ = 0 := by rw [real_inner_comm]; exact hr5
  obtain ⟨n8, p8⟩ := Minimality.CSLCorner.edge_par F hx 4 0 3 6 8 (by decide) (by decide) o4_06 o4_03 o4_36
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨n2, p2⟩ := Minimality.CSLCorner.edge_par F hx 5 3 0 2 2 (by decide) (by decide) o5_32 o5_30 o5_02
    (by decide) (by decide) (by decide) (by decide)
  have pos : ∀ a b : Fin 7, a ≠ b → 0 < ⟪x a - x b, x a - x b⟫ := fun a b h =>
    real_inner_self_pos.mpr (ne h)
  obtain ⟨c8, hc8, q8⟩ := r25bbl_par_pos n8 (pos 0 4 (by decide)) p8
  obtain ⟨c2, hc2, q2⟩ := r25bbl_par_pos n2 (pos 3 5 (by decide)) p2
  obtain ⟨s, t, hs, ht, hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  set g8 := x 4 - x 0 with hg8
  set g6 := x 5 - x 0 with hg6
  have v43 : x 4 - x 3 = (1 - s) • g8 + (-t) • g6 := by
    rw [show x 4 - x 3 = (x 4 - x 0) - (x 3 - x 0) by abel, hdec]; module
  have v53 : x 5 - x 3 = (-s) • g8 + (1 - t) • g6 := by
    rw [show x 5 - x 3 = (x 5 - x 0) - (x 3 - x 0) by abel, hdec]; module
  have hA : 0 < ⟪g8, g8⟫ := real_inner_self_pos.mpr (ne (by decide : (4 : Fin 7) ≠ 0))
  have hB : 0 < ⟪g6, g6⟫ := real_inner_self_pos.mpr (ne (by decide : (5 : Fin 7) ≠ 0))
  have E1 : (1 - s) * ⟪g8, g8⟫ - t * ⟪g8, g6⟫ = 0 := by
    have : ⟪x 0 - x 4, x 3 - x 4⟫ = ⟪(-1 : ℝ) • g8 + (0 : ℝ) • g6, (-(1 - s)) • g8 + t • g6⟫ := by
      congr 1
      · rw [hg8]; module
      · rw [show x 3 - x 4 = -(x 4 - x 3) by abel, v43]; module
    rw [this, r25bbl_inner_comb2] at hra
    linarith
  have E2 : (1 - t) * ⟪g6, g6⟫ - s * ⟪g8, g6⟫ = 0 := by
    have : ⟪x 0 - x 5, x 3 - x 5⟫ = ⟪(0 : ℝ) • g8 + (-1 : ℝ) • g6, s • g8 + (-(1 - t)) • g6⟫ := by
      congr 1
      · rw [hg6]; module
      · rw [show x 3 - x 5 = -(x 5 - x 3) by abel, v53]; module
    rw [this, r25bbl_inner_comb2] at hr5
    linarith
  have hQe : ⟪x 3 - x 4, x 3 - x 5⟫ = ⟪(-(1 - s)) • g8 + t • g6, s • g8 + (-(1 - t)) • g6⟫ := by
    congr 1
    · rw [show x 3 - x 4 = -(x 4 - x 3) by abel, v43]; module
    · rw [show x 3 - x 5 = -(x 5 - x 3) by abel, v53]; module
  have hQC : ⟪x 3 - x 4, x 3 - x 5⟫ = ⟪g8, g6⟫ * (1 - s - t) := by
    rw [hQe, r25bbl_inner_comb2]
    linear_combination (-s) * E1 + (-t) * E2
  have hC : ⟪g8, g6⟫ < 0 := by
    by_contra hc; push_neg at hc
    nlinarith [mul_nonneg hc (show (0:ℝ) ≤ s + t - 1 by linarith)]
  have hs1 : 1 < s := by
    by_contra hc; push_neg at hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hA.le, mul_pos ht (neg_pos.mpr hC)]
  have ht1 : 1 < t := by
    by_contra hc; push_neg at hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hB.le, mul_pos hs (neg_pos.mpr hC)]
  -- 1 + r > 0 from facet 3
  have hρ : 0 < 1 + r := by
    have a1 : ⟪F.N 3, x 2 - x 5⟫ = F.f 3 (x 2) := by
      rw [F.inner_sub, F.zero 3 5 (by decide)]; ring
    have a2 : ⟪F.N 3, x 6 - x 4⟫ = F.f 3 (x 6) := by
      rw [F.inner_sub, F.zero 3 4 (by decide)]; ring
    have b1 := F.neg 3 2 (by decide)
    have b2 := F.neg 3 6 (by decide)
    rw [e25, real_inner_smul_right, a2] at a1
    by_contra hc; push_neg at hc
    have hh := mul_nonneg (neg_nonneg.mpr hc) (neg_nonneg.mpr b2.le)
    linarith [hh, a1, b1]
  refine ⟨?_, ?_, ⟨c2, hc2, fun y => ?_⟩, ?_, ?_⟩
  · -- <x2-x3, x2-x0> = |x2-x5|^2
    have hb' : ⟪x 2 - x 5, x 5 - x 0⟫ = 0 := by rw [inner_sub_left]; linarith
    have h25 : 0 < ⟪x 2 - x 5, x 2 - x 5⟫ := real_inner_self_pos.mpr (ne (by decide))
    have o5_35 : ⟪x 5 - x 3, x 5 - x 0⟫ = 0 := by
      rw [show x 5 - x 3 = -(x 3 - x 5) by abel, show x 5 - x 0 = -(x 0 - x 5) by abel, inner_neg_left,
        inner_neg_right, neg_neg, real_inner_comm]; exact hr5
    have o5_23 : ⟪x 5 - x 3, x 2 - x 5⟫ = 0 := by
      rw [show x 5 - x 3 = -(x 3 - x 5) by abel, inner_neg_left, o5_32, neg_zero]
    have : ⟪x 2 - x 3, x 2 - x 0⟫ = ⟪x 2 - x 5, x 2 - x 5⟫ := by
      rw [show x 2 - x 3 = (x 2 - x 5) + (x 5 - x 3) by abel, show x 2 - x 0 = (x 2 - x 5) + (x 5 - x 0) by abel]
      simp only [inner_add_left, inner_add_right]
      rw [hb', o5_35, o5_23]; ring
    rw [this]; exact h25
  · -- N8
    have : ⟪F.N 8, x 2 - x 0⟫ = c8 * ⟪g8, g6⟫ := by
      rw [q8, show x 0 - x 4 = -g8 by rw [hg8]; abel, inner_neg_right,
        show x 2 - x 0 = (x 2 - x 5) + g6 by rw [hg6]; abel, inner_add_left, he, zero_add, real_inner_comm]
      ring
    rw [this]; exact mul_neg_of_pos_of_neg hc8 hC
  · rw [q2 y, show x 3 - x 5 = -(x 5 - x 3) by abel, inner_neg_right]; ring
  · -- f0 x3 < f0 x5
    have z0 : F.f 0 (x 0) = 0 := F.zero 0 0 (by decide)
    have z2 : F.f 0 (x 2) = 0 := F.zero 0 2 (by decide)
    have n4 := F.neg 0 4 (by decide)
    have n5 := F.neg 0 5 (by decide)
    have e3 : F.f 0 (x 3) = s * F.f 0 (x 4) + t * F.f 0 (x 5) := by
      have h := F.hN 0 (x 3) (x 0)
      rw [hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right, ← F.hN 0 (x 4) (x 0),
        ← F.hN 0 (x 5) (x 0), z0] at h
      linarith
    nlinarith [mul_pos (sub_pos.mpr hs1) (neg_pos.mpr n4), mul_pos (sub_pos.mpr ht1) (neg_pos.mpr n5)]
  · have z0 : F.f 0 (x 0) = 0 := F.zero 0 0 (by decide)
    have z2 : F.f 0 (x 2) = 0 := F.zero 0 2 (by decide)
    have n4 := F.neg 0 4 (by decide)
    have n5 := F.neg 0 5 (by decide)
    have e3 : F.f 0 (x 3) = s * F.f 0 (x 4) + t * F.f 0 (x 5) := by
      have h := F.hN 0 (x 3) (x 0)
      rw [hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right, ← F.hN 0 (x 4) (x 0),
        ← F.hN 0 (x 5) (x 0), z0] at h
      linarith
    have w1 : (1 + r) * ⟪F.N 0, x 6 - x 4⟫ = -F.f 0 (x 5) := by
      have h := F.hN 0 (x 2) (x 5)
      rw [e25, real_inner_smul_right] at h
      linarith
    have w2 : F.f 0 (x 6) - F.f 0 (x 4) = ⟪F.N 0, x 6 - x 4⟫ := (F.hN 0 _ _)
    have w3 : 0 < ⟪F.N 0, x 6 - x 4⟫ := by
      by_contra hc; push_neg at hc
      nlinarith [mul_nonneg hρ.le (neg_nonneg.mpr hc)]
    nlinarith [mul_pos (sub_pos.mpr hs1) (neg_pos.mpr n4), mul_pos ht (neg_pos.mpr n5)]

/-- The B5 anchor view `u(eps) = (x2 - x0) + eps (x1 - x0)`. -/
noncomputable def r25bbl_uB5 (x : Fin 7 → ℝ³) (eps : ℝ) : ℝ³ := (x 2 - x 0) + eps • (x 1 - x 0)

def rimB5 : ZMod 5 → Fin 7 := ![1, 2, 5, 3, 6]
def tnB5 : ZMod 5 → Fin 9 := ![5, 2, 3, 8, 1]
def tpB5 : ZMod 5 → Fin 9 := ![5, 6, 6, 7, 5]
def spB5 : ZMod 5 → Fin 9 := ![1, 0, 2, 3, 4]

set_option synthInstance.maxSize 1024 in
theorem cert_B5 : Minimality.T24.Mer.RimCert 0 rimB5 0 tnB5 tpB5 spB5 := by decide

/-- B5 letters at a view `u` (T = 012, rim 1 2 5 3 6, chord 1-2). -/
def R25bbLetAt_B5 (F : S0xFac 9 s0x_S24 x) (u : ℝ³) : Prop :=
  ⟪F.N 1, u⟫ < 0 ∧ ⟪F.N 2, u⟫ < 0 ∧ ⟪F.N 3, u⟫ < 0 ∧ 0 < ⟪F.N 5, u⟫ ∧ 0 < ⟪F.N 6, u⟫ ∧
  0 < ⟪F.N 7, u⟫ ∧ ⟪F.N 8, u⟫ < 0 ∧
  ⟪x 5, u⟫ < ⟪x 3, u⟫ ∧ ⟪x 3, u⟫ < ⟪x 1, u⟫ ∧ ⟪x 3, u⟫ < ⟪x 2, u⟫ ∧ ⟪x 3, u⟫ < ⟪x 6, u⟫ ∧
  Function.Injective (fun i : ZMod 5 => ⟪x (rimB5 i), u⟫) ∧ UniOrSep (fun i : ZMod 5 => x (rimB5 i)) u ∧
  F.f 0 (x 3) < F.f 0 (x 5) ∧ F.f 0 (x 3) < F.f 0 (x 6) ∧ r25bbl_hoff F 0 1 2 3

theorem r25bbl_fcv_B5_at (F : S0xFac 9 s0x_S24 x) (u : ℝ³) (hnu : ⟪F.N 0, u⟫ = 0)
    (hL : R25bbLetAt_B5 F u) : FaceChordView F 0 := by
  obtain ⟨h1, h2, h3, h5, h6, h7, h8, d53, d31, d32, d36, hinj, hz, hf5, hf6, hoff⟩ := hL
  have dp : 0 < ⟪F.N 1, u⟫ * ⟪F.N 2, u⟫ := mul_pos_of_neg_of_neg h1 h2
  have hmid := (chord_middle_iff_facet_signs F u 0 1 2 1 2 0 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hnu).2 dp
  refine faceChordView_of_rimCert (k := 5) (by norm_num) F 0 u rimB5 0 tnB5 tpB5 spB5 cert_B5 hnu ?_
    h5.ne' ?_ hinj hz ?_
  · intro i hi
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨h2, h6⟩
    · exact ⟨h3, h6⟩
    · exact ⟨h8, h7⟩
    · exact ⟨h1, h5⟩
  · intro q hq hqr
    have hq1 : q = 0 := by
      fin_cases q <;> first | rfl | exact absurd hq (by decide) | exact (hqr 0 rfl).elim | exact (hqr 1 rfl).elim
    subst hq1
    exact hmid
  · refine ⟨3, by decide, fun m hm hmr => ?_, hoff⟩
    fin_cases m <;> first | exact absurd rfl hm | exact absurd hmr (by decide) | exact hf5 | exact hf6

theorem r25bbl_inj5 (z : ZMod 5 → ℝ) (h23 : z 2 < z 3) (h34 : z 3 < z 4) (h31 : z 3 < z 1)
    (h30 : z 3 < z 0) (n01 : z 0 ≠ z 1) (n04 : z 0 ≠ z 4) (n14 : z 1 ≠ z 4) :
    Function.Injective z := by
  intro i j hij
  rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    first
      | rfl
      | (exfalso; linarith)
      | (exfalso; exact n01 hij)
      | (exfalso; exact n01 hij.symm)
      | (exfalso; exact n04 hij)
      | (exfalso; exact n04 hij.symm)
      | (exfalso; exact n14 hij)
      | (exfalso; exact n14 hij.symm)

set_option maxHeartbeats 1600000 in
/-- **B5 anchor** (R25bb, `Q > 0`): for small `eps > 0` all letters of `R25bbLetAt_B5` hold at
`u(eps) = (x2 - x0) + eps (x1 - x0)`, from the two metric letters `L31`, `L36` (SAMPLED), the genericity
of the three depths `1, 2, 6` at the anchor, the rim shape `hU` and `hoff`. -/
theorem r25bbl_B5_anchor (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : 0 < ⟪x 3 - x 4, x 3 - x 5⟫)
    (L31 : 0 < ⟪x 1 - x 3, x 2 - x 0⟫) (L36 : 0 < ⟪x 6 - x 3, x 2 - x 0⟫)
    (d12 : ⟪x 1, x 2 - x 0⟫ ≠ ⟪x 2, x 2 - x 0⟫) (d16 : ⟪x 1, x 2 - x 0⟫ ≠ ⟪x 6, x 2 - x 0⟫)
    (d26 : ⟪x 2, x 2 - x 0⟫ ≠ ⟪x 6, x 2 - x 0⟫)
    (hU : ¬(⟪x 1, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫ ∧ ⟪x 1, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫) ∨
      ∃ a c : ZMod 5, DepthSepAt (fun i => x (rimB5 i)) (x 2 - x 0) a c)
    (hoff : r25bbl_hoff F 0 1 2 3) :
    ∃ eps : ℝ, 0 < eps ∧ ⟪F.N 0, r25bbl_uB5 x eps⟫ = 0 ∧ R25bbLetAt_B5 F (r25bbl_uB5 x eps) := by
  obtain ⟨D1, D2, ⟨c2, hc2, q2⟩, hf5, hf6⟩ := r25bbl_B5_data F h4 h5 hra hb he hr5 hQ
  have lin : ∀ (y : ℝ³) (eps : ℝ), ⟪y, r25bbl_uB5 x eps⟫ = ⟪y, x 2 - x 0⟫ + eps * ⟪y, x 1 - x 0⟫ := by
    intro y eps
    simp only [r25bbl_uB5, inner_add_right, real_inner_smul_right]
  have hl : ∀ (T : Fin 9) (eps : ℝ), ⟪F.N T, r25bbl_uB5 x eps⟫ =
      (F.f T (x 2) - F.f T (x 0)) + eps * (F.f T (x 1) - F.f T (x 0)) := by
    intro T eps
    rw [lin, F.inner_sub, F.inner_sub]
  have E6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪(0 : ℝ³), (x 2 - x 0) + ε • (x 1 - x 0)⟫ <
      ⟪F.N 6, (x 2 - x 0) + ε • (x 1 - x 0)⟫ := by
    refine r25bbl_ev_lt _ _ _ _ ?_
    rw [F.inner_sub, F.zero 6 2 (by decide), inner_zero_left]
    have := F.neg 6 0 (by decide); linarith
  have E7 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪(0 : ℝ³), (x 2 - x 0) + ε • (x 1 - x 0)⟫ <
      ⟪F.N 7, (x 2 - x 0) + ε • (x 1 - x 0)⟫ := by
    refine r25bbl_ev_lt _ _ _ _ ?_
    rw [F.inner_sub, F.zero 7 2 (by decide), inner_zero_left]
    have := F.neg 7 0 (by decide); linarith
  have E8 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪F.N 8, (x 2 - x 0) + ε • (x 1 - x 0)⟫ <
      ⟪(0 : ℝ³), (x 2 - x 0) + ε • (x 1 - x 0)⟫ := by
    refine r25bbl_ev_lt _ _ _ _ ?_
    rw [inner_zero_left]; exact D2
  have E31 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪x 3, (x 2 - x 0) + ε • (x 1 - x 0)⟫ <
      ⟪x 1, (x 2 - x 0) + ε • (x 1 - x 0)⟫ := by
    refine r25bbl_ev_lt _ _ _ _ ?_
    rw [← sub_pos, ← inner_sub_left]; exact L31
  have E32 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪x 3, (x 2 - x 0) + ε • (x 1 - x 0)⟫ <
      ⟪x 2, (x 2 - x 0) + ε • (x 1 - x 0)⟫ := by
    refine r25bbl_ev_lt _ _ _ _ ?_
    rw [← sub_pos, ← inner_sub_left]; exact D1
  have E36 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪x 3, (x 2 - x 0) + ε • (x 1 - x 0)⟫ <
      ⟪x 6, (x 2 - x 0) + ε • (x 1 - x 0)⟫ := by
    refine r25bbl_ev_lt _ _ _ _ ?_
    rw [← sub_pos, ← inner_sub_left]; exact L36
  have N12 := r25bbl_ev_ne _ _ (x 2 - x 0) (x 1 - x 0) d12
  have N16 := r25bbl_ev_ne _ _ (x 2 - x 0) (x 1 - x 0) d16
  have N26 := r25bbl_ev_ne _ _ (x 2 - x 0) (x 1 - x 0) d26
  have EU : ∀ᶠ ε in 𝓝[>] (0 : ℝ), UniOrSep (fun i => x (rimB5 i)) ((x 2 - x 0) + ε • (x 1 - x 0)) ∨
      ¬(⟪x 1, (x 2 - x 0) + ε • (x 1 - x 0)⟫ < ⟪x 2, (x 2 - x 0) + ε • (x 1 - x 0)⟫ ∧
        ⟪x 1, (x 2 - x 0) + ε • (x 1 - x 0)⟫ < ⟪x 6, (x 2 - x 0) + ε • (x 1 - x 0)⟫) := by
    rcases hU with hU | ⟨a, c, hac⟩
    · have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ¬(⟪x 1, (x 2 - x 0) + ε • (x 1 - x 0)⟫ <
          ⟪x 2, (x 2 - x 0) + ε • (x 1 - x 0)⟫ ∧
        ⟪x 1, (x 2 - x 0) + ε • (x 1 - x 0)⟫ < ⟪x 6, (x 2 - x 0) + ε • (x 1 - x 0)⟫) := by
        by_cases h12 : ⟪x 2, x 2 - x 0⟫ < ⟪x 1, x 2 - x 0⟫
        · filter_upwards [r25bbl_ev_lt _ _ (x 2 - x 0) (x 1 - x 0) h12] with t ht hc
          linarith [hc.1]
        · have h16 : ⟪x 6, x 2 - x 0⟫ < ⟪x 1, x 2 - x 0⟫ := by
            by_contra h16
            exact hU ⟨lt_of_le_of_ne (not_lt.mp h12) d12, lt_of_le_of_ne (not_lt.mp h16) d16⟩
          filter_upwards [r25bbl_ev_lt _ _ (x 2 - x 0) (x 1 - x 0) h16] with t ht hc
          linarith [hc.2]
      exact this.mono fun _ h => Or.inr h
    · filter_upwards [eventually_depthSepAt (e := x 1 - x 0) hac] with t ht
      exact Or.inl (Or.inr ⟨a, c, ht⟩)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ⟪F.N 0, r25bbl_uB5 x ε⟫ = 0 ∧ R25bbLetAt_B5 F (r25bbl_uB5 x ε) := by
    filter_upwards [E6, E7, E8, E31, E32, E36, N12, N16, N26, EU, self_mem_nhdsWithin] with
      ε e6 e7 e8 e31 e32 e36 n12 n16 n26 eu hε
    have hε : 0 < ε := hε
    have e6' : 0 < ⟪F.N 6, r25bbl_uB5 x ε⟫ := by rw [inner_zero_left] at e6; exact e6
    have e7' : 0 < ⟪F.N 7, r25bbl_uB5 x ε⟫ := by rw [inner_zero_left] at e7; exact e7
    have e8' : ⟪F.N 8, r25bbl_uB5 x ε⟫ < 0 := by rw [inner_zero_left] at e8; exact e8
    have e31' : ⟪x 3, r25bbl_uB5 x ε⟫ < ⟪x 1, r25bbl_uB5 x ε⟫ := e31
    have e32' : ⟪x 3, r25bbl_uB5 x ε⟫ < ⟪x 2, r25bbl_uB5 x ε⟫ := e32
    have e36' : ⟪x 3, r25bbl_uB5 x ε⟫ < ⟪x 6, r25bbl_uB5 x ε⟫ := e36
    have n12' : ⟪x 1, r25bbl_uB5 x ε⟫ ≠ ⟪x 2, r25bbl_uB5 x ε⟫ := n12
    have n16' : ⟪x 1, r25bbl_uB5 x ε⟫ ≠ ⟪x 6, r25bbl_uB5 x ε⟫ := n16
    have n26' : ⟪x 2, r25bbl_uB5 x ε⟫ ≠ ⟪x 6, r25bbl_uB5 x ε⟫ := n26
    have hN0 : ⟪F.N 0, r25bbl_uB5 x ε⟫ = 0 := by
      rw [hl, F.zero 0 2 (by decide), F.zero 0 0 (by decide), F.zero 0 1 (by decide)]; ring
    have hN1 : ⟪F.N 1, r25bbl_uB5 x ε⟫ < 0 := by
      have := F.neg 1 2 (by decide)
      rw [hl, F.zero 1 0 (by decide), F.zero 1 1 (by decide)]; nlinarith
    have hN2 : ⟪F.N 2, r25bbl_uB5 x ε⟫ < 0 := by
      have := F.neg 2 1 (by decide)
      rw [hl, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]; nlinarith
    have hN3 : ⟪F.N 3, r25bbl_uB5 x ε⟫ < 0 := by
      have a := F.neg 3 1 (by decide)
      have b := F.neg 3 2 (by decide)
      rw [hl, F.zero 3 0 (by decide)]; nlinarith
    have hN5 : 0 < ⟪F.N 5, r25bbl_uB5 x ε⟫ := by
      have := F.neg 5 0 (by decide)
      rw [hl, F.zero 5 1 (by decide), F.zero 5 2 (by decide)]; nlinarith
    have hz53 : ⟪x 5, r25bbl_uB5 x ε⟫ < ⟪x 3, r25bbl_uB5 x ε⟫ := by
      have h := q2 (r25bbl_uB5 x ε)
      have h2 : ⟪r25bbl_uB5 x ε, x 5 - x 3⟫ = ⟪x 5 - x 3, r25bbl_uB5 x ε⟫ := real_inner_comm _ _
      rw [h2] at h
      have h' : ⟪x 5 - x 3, r25bbl_uB5 x ε⟫ < 0 := by
        by_contra hc; push_neg at hc
        nlinarith [mul_nonneg hc2.le hc]
      rw [inner_sub_left] at h'; linarith
    refine ⟨hε, hN0, hN1, hN2, hN3, hN5, e6', e7', e8', hz53, e31', e32', e36', ?_, ?_, hf5, hf6, hoff⟩
    · exact r25bbl_inj5 (fun i : ZMod 5 => ⟪x (rimB5 i), r25bbl_uB5 x ε⟫) hz53 e36' e32' e31' n12' n16' n26'
    · rcases eu with eu | eu
      · exact eu
      · exact Or.inl (r25bbl_su5 (fun i : ZMod 5 => ⟪x (rimB5 i), r25bbl_uB5 x ε⟫) hz53 e36' e32'
          n12' n16' eu)
  obtain ⟨ε, hε⟩ := hev.exists
  exact ⟨ε, hε⟩

/-! ### B7: facet 236 circle, anchor `u7`, Q < 0 -/

set_option maxHeartbeats 1600000 in
/-- Base data of R25bb (any sign of `Q`): quad decomposition, the vertical ratio `1 + r > 0`, the three
facet normals parallel to base edges. -/
theorem r25bbl_base (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0) :
    ∃ s t r c2 c6 c8 : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧
      0 < 1 + r ∧ x 2 - x 5 = (1 + r) • (x 6 - x 4) ∧ 0 < c2 ∧ 0 < c6 ∧ 0 < c8 ∧
      (∀ y, ⟪F.N 2, y⟫ = c2 * ⟪y, x 5 - x 3⟫) ∧ (∀ y, ⟪F.N 6, y⟫ = c6 * ⟪y, x 5 - x 0⟫) ∧
      (∀ y, ⟪F.N 8, y⟫ = c8 * ⟪y, x 4 - x 0⟫) ∧
      ⟪x 3 - x 4, x 3 - x 5⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ * (1 - s - t) ∧
      (1 - s) * ⟪x 4 - x 0, x 4 - x 0⟫ = t * ⟪x 4 - x 0, x 5 - x 0⟫ ∧
      (1 - t) * ⟪x 5 - x 0, x 5 - x 0⟫ = s * ⟪x 4 - x 0, x 5 - x 0⟫ ∧
      0 < ⟪x 4 - x 0, x 4 - x 0⟫ ∧ 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := by
  have hx := EdgeViewLink.inj_of_fac24 F
  have ne := fun {a b : Fin 7} (h : a ≠ b) => ViewGen.sub_ne_zero_of_ne F h
  obtain ⟨v1, v2⟩ := offbb_vert F h4 h5
  obtain ⟨r, hr⟩ := Minimality.T24.OSpec.offv_bb_par F h4 h5 hra hb he
  have e25 : x 2 - x 5 = (1 + r) • (x 6 - x 4) := by
    rw [add_smul, one_smul, ← hr]; abel
  have o4_06 : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left, real_inner_comm, h4, neg_zero]
  have o4_03 : ⟪x 0 - x 4, x 3 - x 4⟫ = 0 := hra
  have o4_36 : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := v1
  have o5_32 : ⟪x 3 - x 5, x 2 - x 5⟫ = 0 := by rw [e25, real_inner_smul_right, v2, mul_zero]
  have o5_02 : ⟪x 0 - x 5, x 2 - x 5⟫ = 0 := by
    rw [e25, real_inner_smul_right, show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_left,
      real_inner_comm, h5, neg_zero, mul_zero]
  have o5_03 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0 := hr5
  have o5_30 : ⟪x 3 - x 5, x 0 - x 5⟫ = 0 := by rw [real_inner_comm]; exact hr5
  obtain ⟨n8, p8⟩ := Minimality.CSLCorner.edge_par F hx 4 0 3 6 8 (by decide) (by decide) o4_06 o4_03 o4_36
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨n2, p2⟩ := Minimality.CSLCorner.edge_par F hx 5 3 0 2 2 (by decide) (by decide) o5_32 o5_30 o5_02
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨n6, p6⟩ := Minimality.CSLCorner.edge_par F hx 5 0 3 2 6 (by decide) (by decide) o5_02 o5_03 o5_32
    (by decide) (by decide) (by decide) (by decide)
  have pos : ∀ a b : Fin 7, a ≠ b → 0 < ⟪x a - x b, x a - x b⟫ := fun a b h =>
    real_inner_self_pos.mpr (ne h)
  obtain ⟨c8, hc8, q8⟩ := r25bbl_par_pos n8 (pos 0 4 (by decide)) p8
  obtain ⟨c2, hc2, q2⟩ := r25bbl_par_pos n2 (pos 3 5 (by decide)) p2
  obtain ⟨c6, hc6, q6⟩ := r25bbl_par_pos n6 (pos 0 5 (by decide)) p6
  obtain ⟨s, t, hs, ht, hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  set g8 := x 4 - x 0 with hg8
  set g6 := x 5 - x 0 with hg6
  have v43 : x 4 - x 3 = (1 - s) • g8 + (-t) • g6 := by
    rw [show x 4 - x 3 = (x 4 - x 0) - (x 3 - x 0) by abel, hdec]; module
  have v53 : x 5 - x 3 = (-s) • g8 + (1 - t) • g6 := by
    rw [show x 5 - x 3 = (x 5 - x 0) - (x 3 - x 0) by abel, hdec]; module
  have hA : 0 < ⟪g8, g8⟫ := real_inner_self_pos.mpr (ne (by decide : (4 : Fin 7) ≠ 0))
  have hB : 0 < ⟪g6, g6⟫ := real_inner_self_pos.mpr (ne (by decide : (5 : Fin 7) ≠ 0))
  have E1 : (1 - s) * ⟪g8, g8⟫ - t * ⟪g8, g6⟫ = 0 := by
    have : ⟪x 0 - x 4, x 3 - x 4⟫ = ⟪(-1 : ℝ) • g8 + (0 : ℝ) • g6, (-(1 - s)) • g8 + t • g6⟫ := by
      congr 1
      · rw [hg8]; module
      · rw [show x 3 - x 4 = -(x 4 - x 3) by abel, v43]; module
    rw [this, r25bbl_inner_comb2] at hra
    linarith
  have E2 : (1 - t) * ⟪g6, g6⟫ - s * ⟪g8, g6⟫ = 0 := by
    have : ⟪x 0 - x 5, x 3 - x 5⟫ = ⟪(0 : ℝ) • g8 + (-1 : ℝ) • g6, s • g8 + (-(1 - t)) • g6⟫ := by
      congr 1
      · rw [hg6]; module
      · rw [show x 3 - x 5 = -(x 5 - x 3) by abel, v53]; module
    rw [this, r25bbl_inner_comb2] at hr5
    linarith
  have hQe : ⟪x 3 - x 4, x 3 - x 5⟫ = ⟪(-(1 - s)) • g8 + t • g6, s • g8 + (-(1 - t)) • g6⟫ := by
    congr 1
    · rw [show x 3 - x 4 = -(x 4 - x 3) by abel, v43]; module
    · rw [show x 3 - x 5 = -(x 5 - x 3) by abel, v53]; module
  have hQC : ⟪x 3 - x 4, x 3 - x 5⟫ = ⟪g8, g6⟫ * (1 - s - t) := by
    rw [hQe, r25bbl_inner_comb2]
    linear_combination (-s) * E1 + (-t) * E2
  have hρ : 0 < 1 + r := by
    have a1 : ⟪F.N 3, x 2 - x 5⟫ = F.f 3 (x 2) := by
      rw [F.inner_sub, F.zero 3 5 (by decide)]; ring
    have a2 : ⟪F.N 3, x 6 - x 4⟫ = F.f 3 (x 6) := by
      rw [F.inner_sub, F.zero 3 4 (by decide)]; ring
    have b1 := F.neg 3 2 (by decide)
    have b2 := F.neg 3 6 (by decide)
    rw [e25, real_inner_smul_right, a2] at a1
    by_contra hc; push_neg at hc
    have hh := mul_nonneg (neg_nonneg.mpr hc) (neg_nonneg.mpr b2.le)
    linarith [hh, a1, b1]
  refine ⟨s, t, r, c2, c6, c8, hs, ht, hst, hdec, hρ, e25, hc2, hc6, hc8, fun y => ?_, fun y => ?_,
    fun y => ?_, hQC, by linarith, by linarith, hA, hB⟩
  · rw [q2 y, show x 3 - x 5 = -(x 5 - x 3) by abel, inner_neg_right]; ring
  · rw [q6 y, show x 0 - x 5 = -g6 by rw [hg6]; abel, inner_neg_right]; ring
  · rw [q8 y, show x 0 - x 4 = -g8 by rw [hg8]; abel, inner_neg_right]; ring

/-- The B7 anchor vector `u7 = F4 (x2 - x0) - F0 (x6 - x4)` (`F0 = -f_236(x0)`, `F4 = -f_236(x4)`). -/
noncomputable def r25bbl_w7 (F : S0xFac 9 s0x_S24 x) : ℝ³ :=
  (-F.f 7 (x 4)) • (x 2 - x 0) - (-F.f 7 (x 0)) • (x 6 - x 4)

/-- The B7 view `u7 + eps (x3 - x6)`. -/
noncomputable def r25bbl_uB7 (F : S0xFac 9 s0x_S24 x) (eps : ℝ) : ℝ³ := r25bbl_w7 F + eps • (x 3 - x 6)

theorem r25bbl_w7_inner (F : S0xFac 9 s0x_S24 x) (y : ℝ³) :
    ⟪y, r25bbl_w7 F⟫ = (-F.f 7 (x 4)) * ⟪y, x 2 - x 0⟫ - (-F.f 7 (x 0)) * ⟪y, x 6 - x 4⟫ := by
  simp only [r25bbl_w7, inner_sub_right, real_inner_smul_right]

set_option maxHeartbeats 3200000 in
/-- Derived signs at the B7 anchor (`Q < 0`). -/
theorem r25bbl_B7_data (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : ⟪x 3 - x 4, x 3 - x 5⟫ < 0) :
    ⟪F.N 0, r25bbl_w7 F⟫ < 0 ∧ ⟪F.N 1, r25bbl_w7 F⟫ < 0 ∧ ⟪F.N 2, r25bbl_w7 F⟫ = 0 ∧
      0 < ⟪F.N 2, x 3 - x 6⟫ ∧ 0 < ⟪F.N 3, r25bbl_w7 F⟫ ∧ ⟪F.N 4, r25bbl_w7 F⟫ < 0 ∧
      ⟪F.N 5, r25bbl_w7 F⟫ < 0 ∧ 0 < ⟪F.N 6, r25bbl_w7 F⟫ ∧ 0 < ⟪F.N 8, r25bbl_w7 F⟫ ∧
      ⟪F.N 7, r25bbl_w7 F⟫ = 0 ∧ ⟪F.N 7, x 3 - x 6⟫ = 0 ∧
      ⟪x 0, r25bbl_w7 F⟫ < ⟪x 4, r25bbl_w7 F⟫ ∧ ⟪x 6 - x 4, r25bbl_w7 F⟫ < 0 ∧
      ⟪x 6 - x 4, x 3 - x 6⟫ < 0 ∧ F.f 7 (x 0) < F.f 7 (x 4) := by
  obtain ⟨s, t, r, c2, c6, c8, hs, ht, hst, hdec, hρ, e25, hc2, hc6, hc8, q2, q6, q8, hQC, E1, E2, hA, hB⟩ :=
    r25bbl_base F h4 h5 hra hb he hr5
  obtain ⟨v1, v2⟩ := offbb_vert F h4 h5
  have ne := fun {a b : Fin 7} (h : a ≠ b) => ViewGen.sub_ne_zero_of_ne F h
  have ha : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ := real_inner_self_pos.mpr (ne (by decide))
  -- signs of C, s, t
  have hC : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ := by
    by_contra hc; push_neg at hc
    nlinarith [mul_nonneg (neg_nonneg.mpr hc) (show (0:ℝ) ≤ s + t - 1 by linarith)]
  have hs1 : s < 1 := by
    by_contra hc; push_neg at hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hA.le, mul_pos ht hC]
  have ht1 : t < 1 := by
    by_contra hc; push_neg at hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hB.le, mul_pos hs hC]
  obtain ⟨F0, hF0d⟩ : ∃ F0 : ℝ, F0 = -F.f 7 (x 0) := ⟨_, rfl⟩
  obtain ⟨F4, hF4d⟩ : ∃ F4 : ℝ, F4 = -F.f 7 (x 4) := ⟨_, rfl⟩
  have hF0 : 0 < F0 := by have := F.neg 7 0 (by decide); rw [hF0d]; linarith
  have hF4 : 0 < F4 := by have := F.neg 7 4 (by decide); rw [hF4d]; linarith
  have hw' : ∀ y, ⟪y, r25bbl_w7 F⟫ = F4 * ⟪y, x 2 - x 0⟫ - F0 * ⟪y, x 6 - x 4⟫ := by
    intro y; rw [r25bbl_w7_inner, hF0d, hF4d]
  -- inner products
  have h5c : ⟪x 5 - x 0, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h5
  have iv : ⟪x 2 - x 0, x 6 - x 4⟫ = (1 + r) * ⟪x 6 - x 4, x 6 - x 4⟫ := by
    rw [show x 2 - x 0 = (1 + r) • (x 6 - x 4) + (x 5 - x 0) by rw [← e25]; abel, inner_add_left,
      real_inner_smul_left, h5c, add_zero]
  have i8 : ⟪x 2 - x 0, x 4 - x 0⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [show x 2 - x 0 = (x 2 - x 5) + (x 5 - x 0) by abel, inner_add_left, he, zero_add, real_inner_comm]
  have i6 : ⟪x 2 - x 0, x 5 - x 0⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [show x 2 - x 0 = (x 2 - x 5) + (x 5 - x 0) by abel, inner_add_left]
    have : ⟪x 2 - x 5, x 5 - x 0⟫ = 0 := by rw [inner_sub_left]; linarith
    rw [this, zero_add]
  have iv8 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0 := h4
  have iv8c : ⟪x 4 - x 0, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h4
  have i8c : ⟪x 4 - x 0, x 2 - x 0⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ := by rw [real_inner_comm, i8]
  have ivc : ⟪x 6 - x 4, x 2 - x 0⟫ = (1 + r) * ⟪x 6 - x 4, x 6 - x 4⟫ := by rw [real_inner_comm, iv]
  have iv5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0 := h5
  have v53 : ⟪x 6 - x 4, x 5 - x 3⟫ = 0 := by
    rw [show x 5 - x 3 = -(x 3 - x 5) by abel, inner_neg_right, real_inner_comm, v2, neg_zero]
  have i20_53 : ⟪x 2 - x 0, x 5 - x 3⟫ = 0 := by
    rw [show x 2 - x 0 = (1 + r) • (x 6 - x 4) + (x 5 - x 0) by rw [← e25]; abel, inner_add_left,
      real_inner_smul_left, v53, mul_zero, zero_add,
      show x 5 - x 3 = -(x 3 - x 5) by abel, show x 5 - x 0 = -(x 0 - x 5) by abel, inner_neg_neg]
    exact hr5
  have i36_v : ⟪x 6 - x 4, x 3 - x 6⟫ = -⟪x 6 - x 4, x 6 - x 4⟫ := by
    rw [show x 3 - x 6 = (x 3 - x 4) - (x 6 - x 4) by abel, inner_sub_right, real_inner_comm, v1]; ring
  have i36_53 : ⟪x 3 - x 6, x 5 - x 3⟫ = -⟪x 3 - x 4, x 3 - x 5⟫ := by
    rw [show x 3 - x 6 = (x 3 - x 4) - (x 6 - x 4) by abel, inner_sub_left, v53, sub_zero, show x 5 - x 3 = -(x 3 - x 5) by abel, inner_neg_right]
  -- f7 relations
  have z7_2 : F.f 7 (x 2) = 0 := F.zero 7 2 (by decide)
  have z7_3 : F.f 7 (x 3) = 0 := F.zero 7 3 (by decide)
  have z7_6 : F.f 7 (x 6) = 0 := F.zero 7 6 (by decide)
  have r7 : F.f 7 (x 5) = (1 + r) * F.f 7 (x 4) := by
    have h := F.hN 7 (x 2) (x 5)
    rw [e25, real_inner_smul_right, ← F.hN 7 (x 6) (x 4), z7_2, z7_6] at h
    linarith
  have EF : F0 * (s + t - 1) = s * F4 + t * (1 + r) * F4 := by
    have h := F.hN 7 (x 3) (x 0)
    rw [hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right, ← F.hN 7 (x 4) (x 0),
      ← F.hN 7 (x 5) (x 0)] at h
    rw [hF0d, hF4d]
    linear_combination (-1 : ℝ) * h + z7_3 - t * r7
  have hσ : 0 < s + t - 1 := by linarith
  have hF50 : F4 * (1 + r) < F0 := by
    have e : (s + t - 1) * (F0 - (1 + r) * F4) = F4 * (s + (1 - s) * (1 + r)) := by
      linear_combination (1 + 0 * r) * EF
    by_contra hc; push_neg at hc
    have := mul_nonpos_of_nonneg_of_nonpos hσ.le (show F0 - (1 + r) * F4 ≤ 0 by linarith)
    have h2 : 0 < F4 * (s + (1 - s) * (1 + r)) := by positivity
    linarith
  have hF04 : F4 < F0 := by
    have e : (s + t - 1) * (F0 - F4) = F4 * (t * (1 + r) + (1 - t)) := by
      linear_combination (1 + 0 * r) * EF
    by_contra hc; push_neg at hc
    have := mul_nonpos_of_nonneg_of_nonpos hσ.le (show F0 - F4 ≤ 0 by linarith)
    have h2 : 0 < F4 * (t * (1 + r) + (1 - t)) := by
      have : 0 < t * (1 + r) + (1 - t) := by nlinarith [mul_pos ht hρ]
      positivity
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- N0
    have z0 : F.f 0 (x 0) = 0 := F.zero 0 0 (by decide)
    have z2 : F.f 0 (x 2) = 0 := F.zero 0 2 (by decide)
    have n5 := F.neg 0 5 (by decide)
    have h := F.hN 0 (x 2) (x 5)
    rw [e25, real_inner_smul_right, z2] at h
    have w3 : 0 < ⟪F.N 0, x 6 - x 4⟫ := by
      by_contra hc; push_neg at hc
      nlinarith [mul_nonneg hρ.le (neg_nonneg.mpr hc)]
    rw [hw', F.inner_sub 0 2 0, z0, z2]
    nlinarith [mul_pos hF0 w3]
  · -- N1
    have z0 : F.f 1 (x 0) = 0 := F.zero 1 0 (by decide)
    have z6 : F.f 1 (x 6) = 0 := F.zero 1 6 (by decide)
    have n2 := F.neg 1 2 (by decide)
    have n4 := F.neg 1 4 (by decide)
    rw [hw', F.inner_sub 1 2 0, F.inner_sub 1 6 4, z0, z6]
    nlinarith [mul_pos hF4 (neg_pos.mpr n2), mul_pos hF0 (neg_pos.mpr n4)]
  · -- N2 = 0
    rw [hw', q2, q2, i20_53, v53]; ring
  · -- N2 on x3 - x6
    rw [q2, i36_53]; exact mul_pos hc2 (by linarith)
  · -- N3
    have z0 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
    have z4 : F.f 3 (x 4) = 0 := F.zero 3 4 (by decide)
    have z5 : F.f 3 (x 5) = 0 := F.zero 3 5 (by decide)
    have n6 := F.neg 3 6 (by decide)
    have h := F.hN 3 (x 2) (x 5)
    rw [e25, real_inner_smul_right, ← F.hN 3 (x 6) (x 4), z5, z4] at h
    rw [hw', F.inner_sub 3 2 0, F.inner_sub 3 6 4, z0, z4]
    nlinarith [mul_pos (neg_pos.mpr n6) (sub_pos.mpr hF50)]
  · -- N4
    have z0 : F.f 4 (x 0) = 0 := F.zero 4 0 (by decide)
    have z4 : F.f 4 (x 4) = 0 := F.zero 4 4 (by decide)
    have z6 : F.f 4 (x 6) = 0 := F.zero 4 6 (by decide)
    have n2 := F.neg 4 2 (by decide)
    rw [hw', F.inner_sub 4 2 0, F.inner_sub 4 6 4, z0, z4, z6]
    nlinarith [mul_pos hF4 (neg_pos.mpr n2)]
  · -- N5
    have z2 : F.f 5 (x 2) = 0 := F.zero 5 2 (by decide)
    have z6 : F.f 5 (x 6) = 0 := F.zero 5 6 (by decide)
    have n3 := F.neg 5 3 (by decide)
    have p5 : F.f 5 (x 5) = (1 + r) * F.f 5 (x 4) := by
      have h := F.hN 5 (x 2) (x 5)
      rw [e25, real_inner_smul_right, ← F.hN 5 (x 6) (x 4), z2, z6] at h
      linarith
    have Ep : F.f 5 (x 3) - F.f 5 (x 0) = s * (F.f 5 (x 4) - F.f 5 (x 0)) + t * (F.f 5 (x 5) - F.f 5 (x 0)) := by
      have h := F.hN 5 (x 3) (x 0)
      rw [hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right, ← F.hN 5 (x 4) (x 0),
        ← F.hN 5 (x 5) (x 0)] at h
      exact h
    rw [hw', F.inner_sub 5 2 0, F.inner_sub 5 6 4, z2, z6]
    have key2 : (s + t - 1) * (F4 * (0 - F.f 5 (x 0)) - F0 * (0 - F.f 5 (x 4))) = F4 * F.f 5 (x 3) := by
      rw [p5] at Ep
      linear_combination (F.f 5 (x 4)) * EF - F4 * Ep
    have : F4 * F.f 5 (x 3) < 0 := mul_neg_of_pos_of_neg hF4 n3
    by_contra hc; push_neg at hc
    have := mul_nonneg hσ.le hc
    linarith
  · -- N6
    rw [hw', q6, q6, iv5, i6]
    nlinarith [mul_pos (mul_pos hc6 hF4) hB]
  · -- N8
    rw [hw', q8, q8, iv8, i8]
    nlinarith [mul_pos (mul_pos hc8 hF4) hC]
  · -- N7 = 0
    rw [hw', F.inner_sub 7 2 0, F.inner_sub 7 6 4, z7_2, z7_6]
    rw [hF0d, hF4d]; ring
  · -- N7 on x3 - x6
    rw [F.inner_sub 7 3 6, z7_3, z7_6]; ring
  · -- 0 < 4
    rw [← sub_pos, ← inner_sub_left, hw', i8c, iv8c]
    nlinarith [mul_pos hF4 hC]
  · -- v . w < 0
    rw [hw', ivc]
    nlinarith [mul_pos ha (sub_pos.mpr hF50)]
  · rw [i36_v]; linarith
  · linarith

def rimB7 : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
def tnB7 : ZMod 4 → Fin 9 := ![0, 5, 4, 4]
def tpB7 : ZMod 4 → Fin 9 := ![2, 2, 8, 3]
def spB7 : ZMod 4 → Fin 9 := ![1, 0, 1, 8]

set_option synthInstance.maxSize 1024 in
theorem cert_B7 : Minimality.T24.Mer.RimCert 7 rimB7 1 tnB7 tpB7 spB7 := by decide

/-- B7 letters at a view `u` (T = 236, rim 0 2 6 4, chord 2-6). -/
def R25bbLetAt_B7 (F : S0xFac 9 s0x_S24 x) (u : ℝ³) : Prop :=
  ⟪F.N 0, u⟫ < 0 ∧ ⟪F.N 1, u⟫ < 0 ∧ 0 < ⟪F.N 2, u⟫ ∧ 0 < ⟪F.N 3, u⟫ ∧ ⟪F.N 4, u⟫ < 0 ∧
  ⟪F.N 5, u⟫ < 0 ∧ 0 < ⟪F.N 6, u⟫ ∧ 0 < ⟪F.N 8, u⟫ ∧
  ⟪x 0, u⟫ < ⟪x 4, u⟫ ∧ ⟪x 2, u⟫ < ⟪x 4, u⟫ ∧ (⟪x 2, u⟫ < ⟪x 0, u⟫ ∨ ⟪x 2, u⟫ < ⟪x 6, u⟫) ∧
  ⟪x 0, u⟫ ≠ ⟪x 2, u⟫ ∧ ⟪x 0, u⟫ ≠ ⟪x 6, u⟫ ∧ ⟪x 2, u⟫ ≠ ⟪x 6, u⟫ ∧
  ⟪x 6, u⟫ < ⟪x 4, u⟫ ∧ F.f 7 (x 0) < F.f 7 (x 4) ∧ r25bbl_hoff F 7 2 6 0

theorem r25bbl_fcv_B7_at (F : S0xFac 9 s0x_S24 x) (u : ℝ³) (hnu : ⟪F.N 7, u⟫ = 0)
    (hL : R25bbLetAt_B7 F u) : FaceChordView F 7 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h8, d04, d24, hd, d02, d06, d26, d64, hf, hoff⟩ := hL
  have dp : 0 < ⟪F.N 6, u⟫ * ⟪F.N 8, u⟫ := mul_pos h6 h8
  have hmid := (chord_middle_iff_facet_signs F u 7 6 8 2 6 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hnu).2 dp
  have hinj : Function.Injective fun i : ZMod 4 => ⟪x (rimB7 i), u⟫ := by
    intro i j hij
    simp only at hij
    have e0 : rimB7 0 = 0 := rfl
    have e1 : rimB7 1 = 2 := rfl
    have e2 : rimB7 2 = 6 := rfl
    have e3 : rimB7 3 = 4 := rfl
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      (simp only [e0, e1, e2, e3] at hij ⊢) <;>
      first
        | rfl
        | (exfalso; linarith)
        | (exfalso; exact d02 hij)
        | (exfalso; exact d02 hij.symm)
        | (exfalso; exact d06 hij)
        | (exfalso; exact d06 hij.symm)
        | (exfalso; exact d26 hij)
        | (exfalso; exact d26 hij.symm)
  refine faceChordView_of_rimCert (k := 4) (by norm_num) F 7 u rimB7 1 tnB7 tpB7 spB7 cert_B7 hnu ?_
    h5.ne ?_ hinj (Or.inl ?_) ?_
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact ⟨h0, h2⟩
    · exact absurd rfl hi
    · exact ⟨h4, h8⟩
    · exact ⟨h4, h3⟩
  · intro q hq hqr
    have hq1 : q = 3 := by
      fin_cases q <;> first | rfl | exact absurd hq (by decide) | exact (hqr 0 rfl).elim | exact (hqr 1 rfl).elim | exact (hqr 2 rfl).elim | exact (hqr 3 rfl).elim
    subst hq1
    exact hmid
  · refine r25bbl_su4 hinj ⟨3, ?_, ?_, ?_⟩
    · show ⟪x 6, u⟫ < ⟪x 4, u⟫
      exact d64
    · show ⟪x 0, u⟫ < ⟪x 4, u⟫
      exact d04
    · rcases hd with hd | hd
      · exact Or.inl hd
      · exact Or.inr hd
  · refine ⟨0, by decide, fun m hm hmr => ?_, hoff⟩
    fin_cases m <;> first | exact absurd rfl hm | exact absurd hmr (by decide) | exact hf

set_option maxHeartbeats 1600000 in
/-- **B7 anchor** (R25bb, `Q < 0`): for small `eps > 0` all letters of `R25bbLetAt_B7` hold at
`u7 + eps (x3 - x6)`, from the named SAMPLED depth letters at `u7`: `L24`, `L20 or L26` and the
genericity of the three depths `0, 2, 6`, plus `hoff`. -/
theorem r25bbl_B7_anchor (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : ⟪x 3 - x 4, x 3 - x 5⟫ < 0)
    (L24 : ⟪x 2, r25bbl_w7 F⟫ < ⟪x 4, r25bbl_w7 F⟫)
    (L20 : ⟪x 2, r25bbl_w7 F⟫ < ⟪x 0, r25bbl_w7 F⟫ ∨ ⟪x 2, r25bbl_w7 F⟫ < ⟪x 6, r25bbl_w7 F⟫)
    (d02 : ⟪x 0, r25bbl_w7 F⟫ ≠ ⟪x 2, r25bbl_w7 F⟫) (d06 : ⟪x 0, r25bbl_w7 F⟫ ≠ ⟪x 6, r25bbl_w7 F⟫)
    (d26 : ⟪x 2, r25bbl_w7 F⟫ ≠ ⟪x 6, r25bbl_w7 F⟫)
    (hoff : r25bbl_hoff F 7 2 6 0) :
    ∃ eps : ℝ, 0 < eps ∧ ⟪F.N 7, r25bbl_uB7 F eps⟫ = 0 ∧ R25bbLetAt_B7 F (r25bbl_uB7 F eps) := by
  obtain ⟨n0, n1, n2, m2, n3, n4, n5, n6, n8, n7, m7, z04, vw, ve, hf⟩ :=
    r25bbl_B7_data F h4 h5 hra hb he hr5 hQ
  have lin : ∀ (y : ℝ³) (eps : ℝ), ⟪y, r25bbl_uB7 F eps⟫ = ⟪y, r25bbl_w7 F⟫ + eps * ⟪y, x 3 - x 6⟫ := by
    intro y eps
    simp only [r25bbl_uB7, inner_add_right, real_inner_smul_right]
  have ev := fun (a b : ℝ³) (h : ⟪a, r25bbl_w7 F⟫ < ⟪b, r25bbl_w7 F⟫) =>
    r25bbl_ev_lt a b (r25bbl_w7 F) (x 3 - x 6) h
  have E0 := ev (F.N 0) 0 (by rw [inner_zero_left]; exact n0)
  have E1 := ev (F.N 1) 0 (by rw [inner_zero_left]; exact n1)
  have E3 := ev 0 (F.N 3) (by rw [inner_zero_left]; exact n3)
  have E4 := ev (F.N 4) 0 (by rw [inner_zero_left]; exact n4)
  have E5 := ev (F.N 5) 0 (by rw [inner_zero_left]; exact n5)
  have E6 := ev 0 (F.N 6) (by rw [inner_zero_left]; exact n6)
  have E8 := ev 0 (F.N 8) (by rw [inner_zero_left]; exact n8)
  have E04 := ev _ _ z04
  have E24 := ev _ _ L24
  have E20 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪x 2, (r25bbl_w7 F) + ε • (x 3 - x 6)⟫ < ⟪x 0, (r25bbl_w7 F) + ε • (x 3 - x 6)⟫ ∨
      ⟪x 2, (r25bbl_w7 F) + ε • (x 3 - x 6)⟫ < ⟪x 6, (r25bbl_w7 F) + ε • (x 3 - x 6)⟫ := by
    rcases L20 with h | h
    · filter_upwards [ev _ _ h] with t ht using Or.inl ht
    · filter_upwards [ev _ _ h] with t ht using Or.inr ht
  have N02 := r25bbl_ev_ne _ _ (r25bbl_w7 F) (x 3 - x 6) d02
  have N06 := r25bbl_ev_ne _ _ (r25bbl_w7 F) (x 3 - x 6) d06
  have N26 := r25bbl_ev_ne _ _ (r25bbl_w7 F) (x 3 - x 6) d26
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ⟪F.N 7, r25bbl_uB7 F ε⟫ = 0 ∧ R25bbLetAt_B7 F (r25bbl_uB7 F ε) := by
    filter_upwards [E0, E1, E3, E4, E5, E6, E8, E04, E24, E20, N02, N06, N26, self_mem_nhdsWithin] with
      ε e0 e1 e3 e4 e5 e6 e8 e04 e24 e20 m02 m06 m26 hε
    have hε : 0 < ε := hε
    have e0' : ⟪F.N 0, r25bbl_uB7 F ε⟫ < 0 := by rw [inner_zero_left] at e0; exact e0
    have e1' : ⟪F.N 1, r25bbl_uB7 F ε⟫ < 0 := by rw [inner_zero_left] at e1; exact e1
    have e3' : 0 < ⟪F.N 3, r25bbl_uB7 F ε⟫ := by rw [inner_zero_left] at e3; exact e3
    have e4' : ⟪F.N 4, r25bbl_uB7 F ε⟫ < 0 := by rw [inner_zero_left] at e4; exact e4
    have e5' : ⟪F.N 5, r25bbl_uB7 F ε⟫ < 0 := by rw [inner_zero_left] at e5; exact e5
    have e6' : 0 < ⟪F.N 6, r25bbl_uB7 F ε⟫ := by rw [inner_zero_left] at e6; exact e6
    have e8' : 0 < ⟪F.N 8, r25bbl_uB7 F ε⟫ := by rw [inner_zero_left] at e8; exact e8
    have hN7 : ⟪F.N 7, r25bbl_uB7 F ε⟫ = 0 := by rw [lin, n7, m7]; ring
    have hN2 : 0 < ⟪F.N 2, r25bbl_uB7 F ε⟫ := by rw [lin, n2]; nlinarith
    have hz64 : ⟪x 6, r25bbl_uB7 F ε⟫ < ⟪x 4, r25bbl_uB7 F ε⟫ := by
      rw [← sub_pos, ← inner_sub_left, ← neg_sub, inner_neg_left, lin]
      nlinarith
    exact ⟨hε, hN7, e0', e1', hN2, e3', e4', e5', e6', e8', e04, e24, e20, m02, m06, m26, hz64, hf, hoff⟩
  obtain ⟨ε, hε⟩ := hev.exists
  exact ⟨ε, hε⟩

/-- **R25bb closer.**  On the R25bb literals, `Q > 0` is closed by the B5 cell (facet 012) and `Q < 0` by the
B7 cell (facet 236) from the named SAMPLED letters, `Q = 0` by the box corner (`r25bb_q0_box`). -/
theorem r25bb_close (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (P5 : 0 < ⟪x 3 - x 4, x 3 - x 5⟫ →
      0 < ⟪x 1 - x 3, x 2 - x 0⟫ ∧ 0 < ⟪x 6 - x 3, x 2 - x 0⟫ ∧
      ⟪x 1, x 2 - x 0⟫ ≠ ⟪x 2, x 2 - x 0⟫ ∧ ⟪x 1, x 2 - x 0⟫ ≠ ⟪x 6, x 2 - x 0⟫ ∧
      ⟪x 2, x 2 - x 0⟫ ≠ ⟪x 6, x 2 - x 0⟫ ∧
      (¬(⟪x 1, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫ ∧ ⟪x 1, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫) ∨
        ∃ a c : ZMod 5, DepthSepAt (fun i => x (rimB5 i)) (x 2 - x 0) a c) ∧
      r25bbl_hoff F 0 1 2 3)
    (P7 : ⟪x 3 - x 4, x 3 - x 5⟫ < 0 →
      ⟪x 2, r25bbl_w7 F⟫ < ⟪x 4, r25bbl_w7 F⟫ ∧
      (⟪x 2, r25bbl_w7 F⟫ < ⟪x 0, r25bbl_w7 F⟫ ∨ ⟪x 2, r25bbl_w7 F⟫ < ⟪x 6, r25bbl_w7 F⟫) ∧
      ⟪x 0, r25bbl_w7 F⟫ ≠ ⟪x 2, r25bbl_w7 F⟫ ∧ ⟪x 0, r25bbl_w7 F⟫ ≠ ⟪x 6, r25bbl_w7 F⟫ ∧
      ⟪x 2, r25bbl_w7 F⟫ ≠ ⟪x 6, r25bbl_w7 F⟫ ∧ r25bbl_hoff F 7 2 6 0) :
    IsRupert (univ.image x) := by
  refine r25bb_q0_or F h4 h5 hra hb he hr5 (fun hQ => ?_) (fun hQ => ?_)
  · obtain ⟨L31, L36, d12, d16, d26, hU, hoff⟩ := P5 hQ
    obtain ⟨ε, -, hnu, hL⟩ := r25bbl_B5_anchor F h4 h5 hra hb he hr5 hQ L31 L36 d12 d16 d26 hU hoff
    exact isRupert_of_faceChordView F (r25bbl_fcv_B5_at F _ hnu hL)
  · obtain ⟨L24, L20, d02, d06, d26, hoff⟩ := P7 hQ
    obtain ⟨ε, -, hnu, hL⟩ := r25bbl_B7_anchor F h4 h5 hra hb he hr5 hQ L24 L20 d02 d06 d26 hoff
    exact isRupert_of_faceChordView F (r25bbl_fcv_B7_at F _ hnu hL)

end Minimality.T24.OSpec
