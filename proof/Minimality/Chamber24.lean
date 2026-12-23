module

public import Minimality.Type24Chamber
public import Minimality.NoCell24
public import Minimality.Type24CornerOpen

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Minimality.T24

open scoped RealInnerProductSpace Matrix
open Minimality Minimality.H21 Minimality.T24 Minimality.T24.Cell Minimality.T24.M4
  Minimality.NoCell24 Minimality.T24.Corner Minimality.Frame Minimality.T24.SAT

/-! ### 1. The four degree-3 chamber facts of s368 (REPORT368 section 2) -/

section Degree3Facts

variable {a3 b3 c3 a4 b4 c4 a5 b5 c5 s t o3 o4 o5 : ℝ}

/-- `K0016`: `0 ≤ b3 * t + b5 * s - b5 * t`, certified by
`b4 * s * t + (s + t - 1) * b5 + b5 * (t - 1) ^ 2`. -/
private theorem k0016 (h : ChamR a3 b3 c3 a4 b4 c4 a5 b5 c5 s t o3 o4 o5) (hst : 1 < s + t) :
    0 ≤ b3 * t + b5 * s - b5 * t := by
  have id : b3 * t + b5 * s - b5 * t =
      b4 * s * t + (s + t - 1) * b5 + b5 * (t - 1) ^ 2 := by
    linear_combination t * h.qb
  rw [id]
  nlinarith [mul_pos (mul_pos h.pb4 h.ps) h.pt, mul_pos (sub_pos.2 hst) h.pb5,
    mul_nonneg h.pb5.le (sq_nonneg (t - 1))]

/-- `K0034`: `0 ≤ b5 + b3 * t - 2 * b5 * t`, certified by
`b4 * s * t + b5 * (t - 1) ^ 2`. -/
private theorem k0034 (h : ChamR a3 b3 c3 a4 b4 c4 a5 b5 c5 s t o3 o4 o5) :
    0 ≤ b5 + b3 * t - 2 * b5 * t := by
  have id : b5 + b3 * t - 2 * b5 * t = b4 * s * t + b5 * (t - 1) ^ 2 := by
    linear_combination t * h.qb
  rw [id]
  nlinarith [mul_pos (mul_pos h.pb4 h.ps) h.pt, mul_nonneg h.pb5.le (sq_nonneg (t - 1))]

/-- `K0039`: `0 ≤ t + b3 * b5 - 2 * b5 * t`, certified by
`b4 * b5 * s + t * (b5 - 1) ^ 2`. -/
private theorem k0039 (h : ChamR a3 b3 c3 a4 b4 c4 a5 b5 c5 s t o3 o4 o5) :
    0 ≤ t + b3 * b5 - 2 * b5 * t := by
  have id : t + b3 * b5 - 2 * b5 * t = b4 * b5 * s + t * (b5 - 1) ^ 2 := by
    linear_combination b5 * h.qb
  rw [id]
  nlinarith [mul_pos (mul_pos h.pb4 h.pb5) h.ps, mul_nonneg h.pt.le (sq_nonneg (b5 - 1))]

/-- `K0002`: `0 ≤ b3 * o4 - c5 * t`, certified by
`o4 * s * b4 + t * (o4 * b5 - c5)` (using `c6 : c5 < o4 * b5`). -/
private theorem k0002 (h : ChamR a3 b3 c3 a4 b4 c4 a5 b5 c5 s t o3 o4 o5) :
    0 ≤ b3 * o4 - c5 * t := by
  have id : b3 * o4 - c5 * t = o4 * s * b4 + t * (o4 * b5 - c5) := by
    linear_combination o4 * h.qb
  rw [id]
  nlinarith [mul_pos (mul_pos h.po4 h.ps) h.pb4, mul_pos h.pt (sub_pos.2 h.c6)]

end Degree3Facts

/-! ### 2. `Chamber24` structure and `chamber24_of_hole` -/

/-- The Type-24 chamber over `(x, s, t)` in frame coordinates `frameY x 1 0 2 6`:
bundles `ChamR`, `NoCell24.NoCellIneqs9`, `1 < s + t`, and the four s368 degree-3 facts. -/
structure Chamber24 (x : Fin 7 → ℝ³) (s t : ℝ) : Prop where
  hst : 1 < s + t
  cham : ChamR
    (frameY x 1 0 2 6 3 0) (frameY x 1 0 2 6 3 1) (frameY x 1 0 2 6 3 2)
    (frameY x 1 0 2 6 4 0) (frameY x 1 0 2 6 4 1) (frameY x 1 0 2 6 4 2)
    (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2)
    s t (omega3 x) (omega4 x) (omega5 x)
  noCell : NoCellIneqs9 (cfgY (frameY x 1 0 2 6) s t)
  fK0016 : 0 ≤ frameY x 1 0 2 6 3 1 * t + frameY x 1 0 2 6 5 1 * s - frameY x 1 0 2 6 5 1 * t
  fK0034 : 0 ≤ frameY x 1 0 2 6 5 1 + frameY x 1 0 2 6 3 1 * t - 2 * frameY x 1 0 2 6 5 1 * t
  fK0039 : 0 ≤ t + frameY x 1 0 2 6 3 1 * frameY x 1 0 2 6 5 1 - 2 * frameY x 1 0 2 6 5 1 * t
  fK0002 : 0 ≤ frameY x 1 0 2 6 3 1 * omega4 x - frameY x 1 0 2 6 5 2 * t

private lemma decomp_unique {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t s' t' : ℝ}
    (hx : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hx' : x 3 - x 0 = s' • (x 4 - x 0) + t' • (x 5 - x 0)) :
    s = s' ∧ t = t' := by
  have hdiff : (s - s') • (x 4 - x 0) + (t - t') • (x 5 - x 0) = 0 := by
    have : s • (x 4 - x 0) + t • (x 5 - x 0) = s' • (x 4 - x 0) + t' • (x 5 - x 0) :=
      hx.symm.trans hx'
    calc (s - s') • (x 4 - x 0) + (t - t') • (x 5 - x 0)
        = (s • (x 4 - x 0) + t • (x 5 - x 0)) - (s' • (x 4 - x 0) + t' • (x 5 - x 0)) := by module
      _ = 0 := sub_eq_zero.2 this
  have h5 : F.f 4 (x 5) - F.f 4 (x 0) = ⟪F.N 4, x 5 - x 0⟫ := F.hN 4 (x 5) (x 0)
  have h4 : F.f 4 (x 4) - F.f 4 (x 0) = ⟪F.N 4, x 4 - x 0⟫ := F.hN 4 (x 4) (x 0)
  have hz0 : F.f 4 (x 0) = 0 := F.zero 4 0 (by decide)
  have hz4 : F.f 4 (x 4) = 0 := F.zero 4 4 (by decide)
  have hn5 : F.f 4 (x 5) < 0 := F.neg 4 5 (by decide)
  have hN40 : ⟪F.N 4, x 4 - x 0⟫ = 0 := by rw [← h4, hz4, hz0, sub_zero]
  have hN50 : ⟪F.N 4, x 5 - x 0⟫ < 0 := by rw [← h5, hz0, sub_zero]; exact hn5
  have ht : t = t' := by
    have h0 : (t - t') * ⟪F.N 4, x 5 - x 0⟫ = 0 := by
      calc (t - t') * ⟪F.N 4, x 5 - x 0⟫
          = (s - s') * ⟪F.N 4, x 4 - x 0⟫ + (t - t') * ⟪F.N 4, x 5 - x 0⟫ := by
              rw [hN40, mul_zero, zero_add]
        _ = ⟪F.N 4, (s - s') • (x 4 - x 0) + (t - t') • (x 5 - x 0)⟫ := by
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        _ = 0 := by rw [hdiff, inner_zero_right]
    rcases mul_eq_zero.1 h0 with ht0 | hN
    · linarith
    · exact absurd hN hN50.ne
  have hs : s = s' := by
    rw [ht, sub_self, zero_smul, add_zero] at hdiff
    rcases smul_eq_zero.1 hdiff with hs0 | h40
    · linarith
    · have hx40 : x 4 = x 0 := sub_eq_zero.1 h40
      have hpos : 0 < oblX2 x 4 := (type24OfFac F).X2_pos (by decide)
      have hz : oblX2 x 4 = 0 := by
        simp only [oblX2, vol3, hx40, WithLp.ofLp_sub, Pi.sub_apply]
        ring
      linarith
  exact ⟨hs, ht⟩

private lemma chamR_of_decomp {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ChamR
      (frameY x 1 0 2 6 3 0) (frameY x 1 0 2 6 3 1) (frameY x 1 0 2 6 3 2)
      (frameY x 1 0 2 6 4 0) (frameY x 1 0 2 6 4 1) (frameY x 1 0 2 6 4 2)
      (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2)
      s t (omega3 x) (omega4 x) (omega5 x) := by
  have T := type24OfFac F
  have hE : (frameE x 1 0 2 6).det ≠ 0 := by
    intro h; apply T.det_ne
    simp only [frameE, det24, vol3, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      WithLp.ofLp_sub, Pi.sub_apply, Fin.isValue] at h ⊢
    linarith
  have hx3' : x 3 - x 1 = (x 0 - x 1) + s • ((x 4 - x 1) - (x 0 - x 1)) +
      t • ((x 5 - x 1) - (x 0 - x 1)) := by
    linear_combination (norm := module) hx3
  have hx3_0 : ∀ j : Fin 3, (x 3).ofLp j - (x 1).ofLp j =
      ((x 0).ofLp j - (x 1).ofLp j) + s * (((x 4).ofLp j - (x 1).ofLp j) - ((x 0).ofLp j - (x 1).ofLp j)) +
        t * (((x 5).ofLp j - (x 1).ofLp j) - ((x 0).ofLp j - (x 1).ofLp j)) := by
    intro j
    have h := congrArg (fun v : ℝ³ => v.ofLp j) hx3'
    simpa [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] using h
  have hd : det24 x ≠ 0 := T.det_ne
  have h0_0 : oblX0 x 0 = 1 := by simp only [oblX0, det24]; exact div_self hd
  have h2_0 : oblX2 x 0 = 0 := by simp only [oblX2, vol3, WithLp.ofLp_sub, Pi.sub_apply]; ring
  have h6_0 : oblX6 x 0 = 0 := by simp only [oblX6, vol3, WithLp.ofLp_sub, Pi.sub_apply]; ring
  have hqa : oblX0 x 3 - 1 = s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by
    rw [← h0_0]
    simp only [oblX0, vol3, WithLp.ofLp_sub, Pi.sub_apply, hx3_0 0, hx3_0 1, hx3_0 2]
    ring
  have hqb : oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5 := by
    simp only [oblX2, vol3, WithLp.ofLp_sub, Pi.sub_apply, hx3_0 0, hx3_0 1, hx3_0 2]
    ring
  have hqc : oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
    simp only [oblX6, vol3, WithLp.ofLp_sub, Pi.sub_apply, hx3_0 0, hx3_0 1, hx3_0 2]
    ring
  have hmul : ∀ u : Fin 7, (frameE x 1 0 2 6) *ᵥ (frameY x 1 0 2 6 u) = (x u).ofLp - (x 1).ofLp := by
    intro u
    dsimp [frameY]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hE),
      Matrix.one_mulVec]
  have hY : ∀ u : Fin 7,
      frameY x 1 0 2 6 u 0 = oblX0 x u ∧
      frameY x 1 0 2 6 u 1 = oblX2 x u ∧
      frameY x 1 0 2 6 u 2 = oblX6 x u := by
    intro u
    have hu0 : (x u).ofLp 0 - (x 1).ofLp 0 =
        ((frameE x 1 0 2 6) *ᵥ (frameY x 1 0 2 6 u)) 0 := (congrFun (hmul u) 0).symm
    have hu1 : (x u).ofLp 1 - (x 1).ofLp 1 =
        ((frameE x 1 0 2 6) *ᵥ (frameY x 1 0 2 6 u)) 1 := (congrFun (hmul u) 1).symm
    have hu2 : (x u).ofLp 2 - (x 1).ofLp 2 =
        ((frameE x 1 0 2 6) *ᵥ (frameY x 1 0 2 6 u)) 2 := (congrFun (hmul u) 2).symm
    simp only [frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, WithLp.ofLp_sub,
      Pi.sub_apply, Fin.isValue] at hu0 hu1 hu2
    have hc0 : vol3 (x u - x 1) (x 2 - x 1) (x 6 - x 1) = det24 x * frameY x 1 0 2 6 u 0 := by
      simp only [det24, vol3, WithLp.ofLp_sub, Pi.sub_apply]
      rw [hu0, hu1, hu2]; ring
    have hc2 : vol3 (x 0 - x 1) (x u - x 1) (x 6 - x 1) = det24 x * frameY x 1 0 2 6 u 1 := by
      simp only [det24, vol3, WithLp.ofLp_sub, Pi.sub_apply]
      rw [hu0, hu1, hu2]; ring
    have hc6 : vol3 (x 0 - x 1) (x 2 - x 1) (x u - x 1) = det24 x * frameY x 1 0 2 6 u 2 := by
      simp only [det24, vol3, WithLp.ofLp_sub, Pi.sub_apply]
      rw [hu0, hu1, hu2]; ring
    refine ⟨(eq_div_iff hd).2 (by rw [mul_comm, ← hc0]),
      (eq_div_iff hd).2 (by rw [mul_comm, ← hc2]),
      (eq_div_iff hd).2 (by rw [mul_comm, ← hc6])⟩
  have hΔ := hC.2.2.2
  unfold Delta24 at hΔ
  rw [(hY 3).1, (hY 3).2.1, (hY 3).2.2, (hY 4).1, (hY 4).2.1, (hY 4).2.2,
    (hY 5).1, (hY 5).2.1, (hY 5).2.2]
  exact
    { pa3 := T.X0_pos (by decide), pb3 := T.X2_pos (by decide), pc3 := T.X6_pos (by decide)
      pa4 := T.X0_pos (by decide), pb4 := T.X2_pos (by decide), pc4 := T.X6_pos (by decide)
      pa5 := T.X0_pos (by decide), pb5 := T.X2_pos (by decide), pc5 := T.X6_pos (by decide)
      ps := hs, pt := ht, po3 := hC.1, po4 := hC.2.1, po5 := hC.2.2.1, hΔ := hΔ
      e3 := T.eq3, e4 := T.eq4, e5 := T.eq5
      qa := hqa, qb := hqb, qc := hqc
      l046_3 := T.lt046 (v := 3) (by decide), l046_5 := T.lt046 (v := 5) (by decide)
      l236_4 := T.lt236 (v := 4) (by decide), l236_5 := T.lt236 (v := 5) (by decide)
      l025_3 := T.lt025 (v := 3) (by decide), l025_4 := T.lt025 (v := 4) (by decide)
      p34 := cham_omega34 hC, p45 := cham_omega45 hC, p35 := cham_omega35 hC
      c1 := cham_a3_le_b3 F hC, c2 := cham_a3_le_c3 F hC, c3' := cham_b4_le_a4 F hC
      c4' := cham_b4_le_c4 F hC, c5' := cham_c5_le_a5 F hC, c6 := cham_c5_le_b5 F hC }

/-- Every `CoreRestDomain` point satisfies `Chamber24`. -/
theorem chamber24_of_hole {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (h : CoreRestDomain x F s t) : Chamber24 x s t := by
  obtain ⟨_, hH, _, _, hs, ht, hx3, _⟩ := h
  have hC : CbarIn x := hH.1.1
  have hnf : ¬ Minimality.T24.Z0.FacetCellF F := hH.1.2.1
  obtain ⟨s', t', -, -, hst', hx3'⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  obtain ⟨rfl, rfl⟩ := decomp_unique F hx3 hx3'
  have hcham := chamR_of_decomp F hC hs ht hx3
  exact
    { hst := hst'
      cham := hcham
      noCell := noCellIneqs9_frameY F hs ht hx3 hnf
      fK0016 := k0016 hcham hst'
      fK0034 := k0034 hcham
      fK0039 := k0039 hcham
      fK0002 := k0002 hcham }

/-! ### 3. Satisfiability (`S369` point `⟨9/4, 1, 9/4, 7/4, 2, 3/2, 7/4, 3/2⟩`) -/

private noncomputable def x369 : Fin 7 → ℝ³ :=
  ![!₂[1, 0, 0], !₂[0, 0, 0], !₂[0, 1, 0], !₂[69/16, 19/4, 99/16],
    !₂[9/4, 1, 9/4], !₂[7/4, 2, 3/2], !₂[0, 0, 1]]

private lemma frameY_x369 (u : Fin 7) (j : Fin 3) :
    frameY x369 1 0 2 6 u j = (x369 u).ofLp j := by
  have hE1 : frameE x369 1 0 2 6 = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [frameE, x369]
  simp only [frameY, hE1, inv_one, Matrix.one_mulVec]
  fin_cases j <;> simp [x369]

private lemma det24_x369 : det24 x369 = 1 := by
  simp only [det24, vol3, x369, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    WithLp.ofLp_sub, Pi.sub_apply, Fin.isValue]
  norm_num

/-- Satisfiability: the `S369` point `⟨9/4, 1, 9/4, 7/4, 2, 3/2, 7/4, 3/2⟩` satisfies `Chamber24`. -/
example : Chamber24 x369 (7/4) (3/2) := by
  have hY : ∀ u : Fin 7, ∀ j : Fin 3, frameY x369 1 0 2 6 u j = (x369 u).ofLp j := frameY_x369
  have hw3 : omega3 x369 = 53 / 23 := by
    rw [omega3, oblX0, oblX2, oblX6, det24_x369]
    norm_num [vol3, x369]
  have hw4 : omega4 x369 = 7 / 2 := by
    rw [omega4, oblX0, oblX2, oblX6, det24_x369]
    norm_num [vol3, x369]
  have hw5 : omega5 x369 = 11 / 6 := by
    rw [omega5, oblX0, oblX2, oblX6, det24_x369]
    norm_num [vol3, x369]
  have hcham : ChamR
      (frameY x369 1 0 2 6 3 0) (frameY x369 1 0 2 6 3 1) (frameY x369 1 0 2 6 3 2)
      (frameY x369 1 0 2 6 4 0) (frameY x369 1 0 2 6 4 1) (frameY x369 1 0 2 6 4 2)
      (frameY x369 1 0 2 6 5 0) (frameY x369 1 0 2 6 5 1) (frameY x369 1 0 2 6 5 2)
      (7/4) (3/2) (omega3 x369) (omega4 x369) (omega5 x369) := by
    simp only [hY, hw3, hw4, hw5]
    simp only [x369, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  have hcfg : cfgY (frameY x369 1 0 2 6) (7/4) (3/2) =
      (⟨9/4, 1, 9/4, 7/4, 2, 3/2, 7/4, 3/2⟩ : Cfg) := by
    simp only [cfgY, hY]
    simp only [x369, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  have hnc : NoCellIneqs9 (cfgY (frameY x369 1 0 2 6) (7/4) (3/2)) := by
    rw [hcfg]
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        norm_num [NoCell24.NfH, NoCell24.NfI, NoCell24.NfC, NoCell24.Nf,
          NoCell24.Pt_0, NoCell24.Pt_1, NoCell24.Pt_2, NoCell24.Pt_3, NoCell24.Pt_4,
          NoCell24.Pt_5, NoCell24.Pt_6, NoCell24.V3.det, NoCell24.V3.cross, NoCell24.V3.sub,
          NoCell24.V3.smul, NoCell24.L1, NoCell24.L2, NoCell24.L1p, NoCell24.L2p,
          Cfg.p, Cfg.q, Cfg.r]
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨
        by norm_num [NoCell24.NfH, NoCell24.NfI, NoCell24.NfC, NoCell24.NfE, NoCell24.NfG, NoCell24.Nf,
          NoCell24.Pt_0, NoCell24.Pt_1, NoCell24.Pt_2, NoCell24.Pt_3, NoCell24.Pt_4,
          NoCell24.Pt_5, NoCell24.Pt_6, NoCell24.V3.det, NoCell24.V3.cross, NoCell24.V3.sub,
          NoCell24.V3.smul, NoCell24.gG6, NoCell24.gF4, NoCell24.gH6, NoCell24.gD4,
          NoCell24.L1, NoCell24.L2, NoCell24.L1p, NoCell24.L2p, Cfg.p, Cfg.q, Cfg.r],
        by norm_num [NoCell24.NfH, NoCell24.NfI, NoCell24.NfC, NoCell24.NfE, NoCell24.NfG, NoCell24.Nf,
          NoCell24.Pt_0, NoCell24.Pt_1, NoCell24.Pt_2, NoCell24.Pt_3, NoCell24.Pt_4,
          NoCell24.Pt_5, NoCell24.Pt_6, NoCell24.V3.det, NoCell24.V3.cross, NoCell24.V3.sub,
          NoCell24.V3.smul, NoCell24.gG6, NoCell24.gF4, NoCell24.gH6, NoCell24.gD4,
          NoCell24.L1, NoCell24.L2, NoCell24.L1p, NoCell24.L2p, Cfg.p, Cfg.q, Cfg.r],
        by norm_num [NoCell24.NfH, NoCell24.NfI, NoCell24.NfC, NoCell24.NfE, NoCell24.NfG, NoCell24.Nf,
          NoCell24.Pt_0, NoCell24.Pt_1, NoCell24.Pt_2, NoCell24.Pt_3, NoCell24.Pt_4,
          NoCell24.Pt_5, NoCell24.Pt_6, NoCell24.V3.det, NoCell24.V3.cross, NoCell24.V3.sub,
          NoCell24.V3.smul, NoCell24.gG6, NoCell24.gF4, NoCell24.gH6, NoCell24.gD4,
          NoCell24.L1, NoCell24.L2, NoCell24.L1p, NoCell24.L2p, Cfg.p, Cfg.q, Cfg.r],
        by norm_num [NoCell24.NfH, NoCell24.NfI, NoCell24.NfC, NoCell24.NfE, NoCell24.NfG, NoCell24.Nf,
          NoCell24.Pt_0, NoCell24.Pt_1, NoCell24.Pt_2, NoCell24.Pt_3, NoCell24.Pt_4,
          NoCell24.Pt_5, NoCell24.Pt_6, NoCell24.V3.det, NoCell24.V3.cross, NoCell24.V3.sub,
          NoCell24.V3.smul, NoCell24.gG6, NoCell24.gF4, NoCell24.gH6, NoCell24.gD4,
          NoCell24.L1, NoCell24.L2, NoCell24.L1p, NoCell24.L2p, Cfg.p, Cfg.q, Cfg.r]⟩))))
  have hst : (1 : ℝ) < 7 / 4 + 3 / 2 := by norm_num
  exact
    { hst := hst
      cham := hcham
      noCell := hnc
      fK0016 := k0016 hcham hst
      fK0034 := k0034 hcham
      fK0039 := k0039 hcham
      fK0002 := k0002 hcham }

end Minimality.T24
