module

public import Minimality.NoCell24
public import Minimality.ViewSOS
public import Minimality.Type24Z0
public import Minimality.ResidueRows
public import Minimality.Type24TailCerts

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Minimality.TailFlipFacet

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Z0
  Minimality.T24.ResidueRows Minimality.T24.TailCerts Minimality.Frame Minimality.RimCell

/-- determinants of the tail frame -/
noncomputable def aD (Y : Fin 7 → Fin 3 → ℝ) (i : Fin 7) : ℝ :=
  (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y i - Y 0]).det
noncomputable def dD (Y : Fin 7 → Fin 3 → ℝ) (i : Fin 7) : ℝ :=
  (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y i - Y 2]).det
noncomputable def LamD (Y : Fin 7 → Fin 3 → ℝ) : ℝ := Y 3 1 * aD Y 2 + (1 - Y 3 1) * aD Y 6

/-- (1) F1 -/
theorem F1_of_lam {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hLam : LamD Y < 0) :
    Y 5 1 < Y 3 1 := by
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  have hid : dD Y 0 * (Y 3 1 - Y 5 1) = Y 3 1 * dD Y 5 + s * (-LamD Y) := by
    unfold dD LamD aD
    rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      H.hY0, H.hY1, H.hY2, H.hY6]
    ring
  have hd0 : 0 < dD Y 0 := H.d0
  have hd5 : 0 < dD Y 5 := H.d5
  have hpos : 0 < dD Y 0 * (Y 3 1 - Y 5 1) := by
    rw [hid]; exact add_pos (mul_pos H.p31 hd5) (mul_pos H.hs (neg_pos.mpr hLam))
  have := (mul_pos_iff_of_pos_left hd0).mp hpos
  linarith

/-- (2) F4 -/
theorem F4_of_lam {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hLam : LamD Y < 0) :
    dD Y 5 < dD Y 0 := by
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  have hid : dD Y 0 - dD Y 5 =
      -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det + s * (aD Y 6 - aD Y 2) := by
    unfold dD aD
    rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      H.hY0, H.hY1, H.hY2, H.hY6]
    ring
  have hq : Y 3 1 * (aD Y 6 - aD Y 2) = aD Y 6 - LamD Y := by unfold LamD; ring
  have ha6 : 0 < aD Y 6 := H.a6
  have hpos : 0 < Y 3 1 * (aD Y 6 - aD Y 2) := by
    rw [hq]; linarith
  have h62 : 0 < aD Y 6 - aD Y 2 := (mul_pos_iff_of_pos_left H.p31).mp hpos
  have hc6 := H.c6
  nlinarith [mul_pos H.hs h62]

/-- Transfer of linear relations among frame coordinates to the `f k` values. -/
theorem rel_f {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (c : Fin 7 → ℝ)
    (hc : ∑ i, c i • frameY x 1 0 2 6 i = 0) (k : Fin 9) :
    ∑ i, c i * (F.f k (x i) - F.f k (x 1)) = 0 := by
  have hE := frameE_det_ne_of_fac F
  have hmul : ∀ v : Fin 7,
      WithLp.ofLp (x v - x 1) = (frameE x 1 0 2 6) *ᵥ (frameY x 1 0 2 6 v) := by
    intro v
    have hv := congrArg WithLp.ofLp (frame_eq (x := x) 1 0 2 6 hE v)
    simp only [WithLp.ofLp_add, Minimality.RimCell.emb] at hv
    rw [WithLp.ofLp_sub, hv]
    abel
  have h0 : ∑ i, c i • (x i - x 1) = 0 := by
    apply WithLp.ofLp_injective
    have : WithLp.ofLp (∑ i, c i • (x i - x 1)) =
        (frameE x 1 0 2 6) *ᵥ (∑ i, c i • frameY x 1 0 2 6 i) := by
      rw [WithLp.ofLp_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [WithLp.ofLp_smul, hmul, Matrix.mulVec_smul]
    rw [this, hc, Matrix.mulVec_zero]; rfl
  have h := congrArg (fun v => ⟪F.N k, v⟫) h0
  simp only [inner_sum, real_inner_smul_right, F.inner_sub, inner_zero_right] at h
  exact h

/-- (3) F2: `q < b` gives a facet cell at facet `E = 046` (index 4), corollary of `NoCell24`. -/
theorem facetCellF_of_q_lt_b {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hqb : frameY x 1 0 2 6 3 1 < frameY x 1 0 2 6 4 1) : FacetCellF F := by
  by_contra hno
  have hnc := Minimality.NoCell24.noCellIneqs_frameY F hs ht hx3 hno
  have hc := (Minimality.NoCell24.coords_of_facts (facts_of_fac F hs ht hx3)).2.1
  have hbq : frameY x 1 0 2 6 4 1 ≤ (Minimality.NoCell24.cfgY (frameY x 1 0 2 6) s t).q :=
    hnc.2.2.2.1
  have hq_eq : (Minimality.NoCell24.cfgY (frameY x 1 0 2 6) s t).q = frameY x 1 0 2 6 3 1 := by
    simp only [Minimality.NoCell24.cfgY, Minimality.NoCell24.Cfg.q]; linarith
  linarith

/-- (4) F3: `d0 < d4` gives a facet cell at facet `I = 346` (index 8), corollary of `NoCell24`. -/
theorem facetCellF_of_d0_lt_d4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h : dD (frameY x 1 0 2 6) 0 < dD (frameY x 1 0 2 6) 4) : FacetCellF F := by
  by_contra hno
  have hnc := Minimality.NoCell24.noCellIneqs_frameY F hs ht hx3 hno
  have hI : Minimality.NoCell24.L2p (Minimality.NoCell24.cfgY (frameY x 1 0 2 6) s t) ≤
      Minimality.NoCell24.L1p (Minimality.NoCell24.cfgY (frameY x 1 0 2 6) s t) :=
    hnc.2.2.2.2.2.2.1
  have H := facts_of_fac F hs ht hx3
  have h3 : frameY x 1 0 2 6 3 =
      s • (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0) +
        t • (frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0) + frameY x 1 0 2 6 0 :=
    eq_add_of_sub_eq H.hx3
  have hid : dD (frameY x 1 0 2 6) 0 - dD (frameY x 1 0 2 6) 4 =
      Minimality.NoCell24.L1p (Minimality.NoCell24.cfgY (frameY x 1 0 2 6) s t) -
        Minimality.NoCell24.L2p (Minimality.NoCell24.cfgY (frameY x 1 0 2 6) s t) := by
    unfold dD
    rw [h3]
    simp only [Minimality.NoCell24.L1p, Minimality.NoCell24.L2p, Minimality.NoCell24.cfgY,
      Minimality.NoCell24.Cfg.p, Minimality.NoCell24.Cfg.q, Minimality.NoCell24.Cfg.r,
      Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      H.hY0, H.hY1, H.hY2, H.hY6]
    ring
  linarith

end Minimality.TailFlipFacet
