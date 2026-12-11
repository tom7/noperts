module

public import Minimality.NoCell24
public import Minimality.Q45

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Seam Corollaries (HT182b, Carbon A274)

1. **(b1) `L2 < 0`**: from `L2 C ≤ L1 C` (`NoCellIneqs C`) and the ring identity
   `C.e * L1 C + C.f * L2 C = -(C.d - 1) * L0 C`, under `1 < C.d`, `0 ≤ C.e`, `0 ≤ C.f`,
   `0 < L0 C`. On `S0xFac`, `0 < C.e` and `0 < C.f` are automatic.
2. **(b2) `¬ Q45HalfHyp F s t → p ≤ d`**: in the three cases of Carbon A274 part 1
   (`t ≤ 1 ∧ a ≤ 1`; `1 < t ∧ 0 < MM`; `MM < 0 ∧ 1 < s`), in the frame `Y = frameY x 1 0 2 6`.
-/

namespace Minimality.SeamCorollaries

open scoped RealInnerProductSpace Matrix
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Z0
  Minimality.T24.ResidueRows Minimality.T24.TailCerts Minimality.Frame
  Minimality.NoCell24 Minimality.T24.Q45

/-! ### (b1) `L2 < 0` -/

/-- `L0 C = e * r - f * (q - 1)`. -/
def L0 (C : Cfg) : ℝ := C.e * C.r - C.f * (C.q - 1)

/-- Carbon A274 ring identity: `e * L1 + f * L2 = -(d - 1) * L0`. -/
theorem e_L1_add_f_L2 (C : Cfg) :
    C.e * L1 C + C.f * L2 C = -(C.d - 1) * L0 C := by
  simp only [L1, L2, L0, Cfg.p, Cfg.q, Cfg.r]
  ring

/-- **(b1) Exact hypothesis form:** `L2 C < 0` from `L2 C ≤ L1 C`, `1 < C.d`, `0 ≤ C.e`, `0 ≤ C.f`,
`0 < L0 C`. -/
theorem L2_neg_of_le {C : Cfg} (hL : L2 C ≤ L1 C) (hd : 1 < C.d) (he : 0 ≤ C.e) (hf : 0 ≤ C.f)
    (hL0 : 0 < L0 C) : L2 C < 0 := by
  by_contra h
  have hL2 : 0 ≤ L2 C := not_lt.1 h
  have hL1 : 0 ≤ L1 C := hL2.trans hL
  have hsum : 0 ≤ C.e * L1 C + C.f * L2 C := add_nonneg (mul_nonneg he hL1) (mul_nonneg hf hL2)
  rw [e_L1_add_f_L2] at hsum
  have hneg : -(C.d - 1) * L0 C < 0 := mul_neg_of_neg_of_pos (by linarith) hL0
  linarith

/-- On `S0xFac`, `0 < C.e` and `0 < C.f` are automatic from `Facts`. -/
theorem e_pos_of_facts {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    0 < (cfgY Y s t).e := H.p51

theorem f_pos_of_facts {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    0 < (cfgY Y s t).f := H.p52

/-- **(b1) `S0xFac` / `NoCellIneqs` form:** `L2 < 0` from `¬ FacetCellF F`, `1 < d`, `0 < L0`. -/
theorem L2_neg_of_not_facetCell {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h : ¬ FacetCellF F)
    (hd : 1 < (cfgY (frameY x 1 0 2 6) s t).d)
    (hL0 : 0 < L0 (cfgY (frameY x 1 0 2 6) s t)) :
    L2 (cfgY (frameY x 1 0 2 6) s t) < 0 := by
  have hnc := noCellIneqs_frameY F hs ht hx3 h
  have H := facts_of_fac F hs ht hx3
  exact L2_neg_of_le hnc.2.2.2.2.2.1 hd (e_pos_of_facts H).le (f_pos_of_facts H).le hL0

/-- Satisfiability for (b1): `S369` point satisfies `NoCellIneqs`, `1 < d`, `0 ≤ e`, `0 ≤ f`,
`0 < L0`, and `L2 < 0`. -/
example :
    let C : Cfg := ⟨9/4, 1, 9/4, 7/4, 2, 3/2, 7/4, 3/2⟩
    NoCellIneqs C ∧ 1 < C.d ∧ 0 ≤ C.e ∧ 0 ≤ C.f ∧ 0 < L0 C ∧ L2 C < 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [NfH, NfI, NfC, Nf, Pt_0, Pt_1, Pt_2, Pt_3, Pt_4, Pt_5, Pt_6,
      NoCell24.V3.det, NoCell24.V3.cross, NoCell24.V3.sub, NoCell24.V3.smul, L0, L1, L2, L1p, L2p, Cfg.p, Cfg.q, Cfg.r]

/-! ### (b2) `¬ Q45HalfHyp F s t → p ≤ d` -/

/-- `MM = det3(x5 - x6, x2 - x6, x4 - x6)` in frame coordinates. -/
def MMframe (C : Cfg) : ℝ :=
  C.d * (C.b + C.c - 1) + C.a * (1 - C.e - C.f)

lemma det3_lincomb (e0 e1 e2 : ℝ³) (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℝ) :
    det3 (a0 • e0 + a1 • e1 + a2 • e2)
         (b0 • e0 + b1 • e1 + b2 • e2)
         (c0 • e0 + c1 • e1 + c2 • e2) =
      (a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)) *
        det3 e0 e1 e2 := by
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three,
    WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    RCLike.inner_apply, conj_trivial, Fin.isValue]
  ring

lemma frame_sub_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    x v - x 1 =
      frameY x 1 0 2 6 v 0 • (x 0 - x 1) +
      frameY x 1 0 2 6 v 1 • (x 2 - x 1) +
      frameY x 1 0 2 6 v 2 • (x 6 - x 1) := by
  have hE := frameE_det_ne_of_fac F
  have hv := congrArg WithLp.ofLp (frame_eq (x := x) 1 0 2 6 hE v)
  simp only [WithLp.ofLp_add, Minimality.RimCell.emb] at hv
  apply WithLp.ofLp_injective
  rw [WithLp.ofLp_sub, hv]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub]
  ext k
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE] <;> ring

lemma det3_frame_ne {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 := by
  have hE := frameE_det_ne_of_fac F
  have hdet : (frameE x 1 0 2 6).det = det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
    simp only [frameE, det3, cross, PiLp.inner_apply, Fin.sum_univ_three, Matrix.det_fin_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial, Fin.isValue]
    ring
  rw [← hdet]; exact hE

lemma det3_frame_mul {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    let Y := frameY x 1 0 2 6
    det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) =
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) ^ 2 *
        (Y 5 0 * (Y 4 1 + Y 4 2 - 1) + Y 4 0 * (1 - Y 5 1 - Y 5 2)) := by
  have hsub : ∀ u v : Fin 7,
      x u - x v =
        (frameY x 1 0 2 6 u 0 - frameY x 1 0 2 6 v 0) • (x 0 - x 1) +
        (frameY x 1 0 2 6 u 1 - frameY x 1 0 2 6 v 1) • (x 2 - x 1) +
        (frameY x 1 0 2 6 u 2 - frameY x 1 0 2 6 v 2) • (x 6 - x 1) := by
    intro u v
    rw [show x u - x v = (x u - x 1) - (x v - x 1) by abel, frame_sub_eq F u, frame_sub_eq F v]
    module
  have H := facts_of_fac F hs ht hx3
  rw [hsub 5 6, hsub 2 6, hsub 4 6, det3_lincomb]
  simp only [H.hY2, H.hY6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma inner_N5_lt_iff {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (i j : Fin 7) :
    ⟪F.N 5, x i - x j⟫ < 0 ↔ frameY x 1 0 2 6 j 0 < frameY x 1 0 2 6 i 0 := by
  have hinner : ∀ v : Fin 7, ⟪F.N 5, x v - x 1⟫ = frameY x 1 0 2 6 v 0 * F.f 5 (x 0) := by
    intro v
    conv_lhs => rw [frame_sub_eq F v]
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, F.inner_sub, F.inner_sub, F.inner_sub,
      F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
    ring
  have hsub : ⟪F.N 5, x i - x j⟫ =
      (frameY x 1 0 2 6 i 0 - frameY x 1 0 2 6 j 0) * F.f 5 (x 0) := by
    rw [show x i - x j = (x i - x 1) - (x j - x 1) by abel, inner_sub_right, hinner i, hinner j]
    ring
  have hf50 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  rw [hsub, mul_neg_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · linarith
    · exact absurd h2 (not_lt.2 hf50.le)
  · intro hlt
    exact Or.inl ⟨by linarith, hf50⟩

/-- **(b2) Case 1 (`t ≤ 1`):** `¬ Q45HalfHyp` is not needed here. -/
theorem p_le_d_of_t_le_one {C : Cfg} (hs : 0 ≤ C.s) (ht : C.t ≤ 1) (ha : C.a ≤ 1) (hd : 1 ≤ C.d) :
    C.p ≤ C.d := by
  have : C.d - C.p = C.s * (1 - C.a) + (1 - C.t) * (C.d - 1) := by
    simp only [Cfg.p]; ring
  nlinarith [mul_nonneg hs (sub_nonneg.2 ha), mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 hd)]

/-- **(b2) Case 2 (`1 < t ∧ 0 < MM`):** `s`, `a ≤ 1`, and `1 ≤ d` are not needed here. -/
theorem p_le_d_of_MM_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht0 : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hq : ¬ Q45HalfHyp F s t) (ht1 : 1 < t)
    (hMM : 0 < MMframe (cfgY (frameY x 1 0 2 6) s t)) :
    (cfgY (frameY x 1 0 2 6) s t).p ≤ (cfgY (frameY x 1 0 2 6) s t).d := by
  have hd24 : (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) ^ 2 > 0 :=
    sq_pos_of_ne_zero (det3_frame_ne F)
  have hprod : 0 < det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) *
      det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
    rw [det3_frame_mul F hs ht0 hx3]
    exact mul_pos hd24 hMM
  have hn : ¬ ⟪F.N 5, x 3 - x 5⟫ < 0 := by
    intro hlt
    apply hq
    refine ⟨fun hneg => absurd hneg (not_lt.2 hprod.le), ?_, fun h0 => ?_⟩
    · intro _; exact ⟨fun ht_le => absurd ht_le (not_le.2 ht1), fun _ => hlt⟩
    · rw [h0, zero_mul] at hprod; exact absurd hprod (lt_irrefl 0)
  rw [inner_N5_lt_iff F 3 5] at hn
  have hle : frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 5 0 := not_lt.1 hn
  have H := facts_of_fac F hs ht0 hx3
  have hc := (coords_of_facts H).1
  simpa [cfgY, Cfg.p, hc] using hle

/-- **(b2) Case 3 (`MM < 0 ∧ 1 < s`):** `a ≤ 1` is deduced automatically (not assumed). -/
theorem p_le_d_of_MM_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs0 : 0 < s) (ht0 : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hq : ¬ Q45HalfHyp F s t) (hs1 : 1 < s) (hd : 1 ≤ (cfgY (frameY x 1 0 2 6) s t).d)
    (hMM : MMframe (cfgY (frameY x 1 0 2 6) s t) < 0) :
    (cfgY (frameY x 1 0 2 6) s t).p ≤ (cfgY (frameY x 1 0 2 6) s t).d := by
  have hd24 : (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) ^ 2 > 0 :=
    sq_pos_of_ne_zero (det3_frame_ne F)
  have hprod : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) *
      det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) < 0 := by
    rw [det3_frame_mul F hs0 ht0 hx3]
    exact mul_neg_of_pos_of_neg hd24 hMM
  have hn : ¬ ⟪F.N 5, x 3 - x 4⟫ < 0 := by
    intro hlt
    apply hq
    refine ⟨?_, fun hpos => absurd hpos (not_lt.2 hprod.le), fun h0 => ?_⟩
    · intro _; exact ⟨fun hs_le => absurd hs_le (not_le.2 hs1), fun _ => hlt⟩
    · rw [h0, zero_mul] at hprod; exact absurd hprod (lt_irrefl 0)
  rw [inner_N5_lt_iff F 3 4] at hn
  have hle : frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 := not_lt.1 hn
  have H := facts_of_fac F hs0 ht0 hx3
  have hc := (coords_of_facts H).1
  have hpa : (cfgY (frameY x 1 0 2 6) s t).p ≤ (cfgY (frameY x 1 0 2 6) s t).a := by
    simpa [cfgY, Cfg.p, hc] using hle
  have ha1 : (cfgY (frameY x 1 0 2 6) s t).a ≤ 1 := by
    by_contra ha
    have ha' : 1 < (cfgY (frameY x 1 0 2 6) s t).a := not_le.1 ha
    have hp_gt : (cfgY (frameY x 1 0 2 6) s t).a < (cfgY (frameY x 1 0 2 6) s t).p := by
      have hid : (cfgY (frameY x 1 0 2 6) s t).p - (cfgY (frameY x 1 0 2 6) s t).a =
          (s - 1) * ((cfgY (frameY x 1 0 2 6) s t).a - 1) +
            t * ((cfgY (frameY x 1 0 2 6) s t).d - 1) := by
        simp only [cfgY, Cfg.p]; ring
      nlinarith [mul_pos (sub_pos.2 hs1) (sub_pos.2 ha'),
        mul_nonneg ht0.le (sub_nonneg.2 hd)]
    linarith
  exact hpa.trans (ha1.trans hd)

/-- **(b2) Unified theorem:** `¬ Q45HalfHyp F s t → p ≤ d` across all three cases of Carbon A274. -/
theorem p_le_d_of_not_q45Half {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hq : ¬ Q45HalfHyp F s t) (hd : 1 ≤ (cfgY (frameY x 1 0 2 6) s t).d)
    (hcase : (t ≤ 1 ∧ (cfgY (frameY x 1 0 2 6) s t).a ≤ 1) ∨
      (1 < t ∧ 0 < MMframe (cfgY (frameY x 1 0 2 6) s t)) ∨
      (MMframe (cfgY (frameY x 1 0 2 6) s t) < 0 ∧ 1 < s)) :
    (cfgY (frameY x 1 0 2 6) s t).p ≤ (cfgY (frameY x 1 0 2 6) s t).d := by
  rcases hcase with ⟨ht1, ha1⟩ | ⟨ht1, hMM⟩ | ⟨hMM, hs1⟩
  · exact p_le_d_of_t_le_one hs.le ht1 ha1 hd
  · exact p_le_d_of_MM_pos F hs ht hx3 hq ht1 hMM
  · exact p_le_d_of_MM_neg F hs ht hx3 hq hs1 hd hMM

/-- Satisfiability for (b2): Carbon A274 point with `MM < 0`, `1 < s`, `1 < t`, `1 < d`,
`p < d`, and all 8 triangle inequalities of `NoCellIneqs`. -/
example :
    let C : Cfg := ⟨9/10, 1/5, 7/10, 11/10, 6/5, 1/10, 2, 20/17⟩
    Pos C ∧ NoCellIneqs C ∧ MMframe C < 0 ∧ 1 < C.s ∧ 1 < C.d ∧ C.p < C.d := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [NfH, NfI, NfC, Nf, Pt_0, Pt_1, Pt_2, Pt_3, Pt_4, Pt_5, Pt_6,
      NoCell24.V3.det, NoCell24.V3.cross, NoCell24.V3.sub, NoCell24.V3.smul, gG6, gF4, gH6, gD4, MMframe,
      L1, L2, L1p, L2p, Cfg.p, Cfg.q, Cfg.r]

end Minimality.SeamCorollaries
