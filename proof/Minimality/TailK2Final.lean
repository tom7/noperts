module

public import Minimality.TailK2Wire

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Minimality.TailK2Final

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.Frame Minimality.CoverOB1 Minimality.T24.ResidueRows
  Minimality.TailK2Facts Minimality.TailK2Close Minimality.TailK2Close2 Minimality.TailSplit
  Minimality.TailWire Minimality.T24.TailCerts Minimality.TailFlipFacet Minimality.TailRowsC
  Minimality.MidAssembly Minimality.T24.M4 Minimality.TailK2Wire Minimality.T24.Z0

/-- The determinant `Lam` of `q_pos_of_lam_pos` (row `R1` is valid when `0 ≤ Lam`). -/
noncomputable def LamF (x : Fin 7 → ℝ³) : ℝ :=
  (Matrix.of ![Yf x 5 - Yf x 0, Yf x 4 - Yf x 0,
    ![Yf x 3 0, 0, Yf x 3 1 + Yf x 3 2 - 1]]).det

/-! ### (1) `b <= q` from `not FacetCellF`, and `b = q => Lam < 0` -/

/-- `b ≤ q` (`Y4 y ≤ Y3 y`) from `¬ FacetCellF F`: otherwise the view
`lam (x4 - x3) + (x1 - x3)` (lam large) has facet 4 up and its neighbours 3, 8, 1 down. -/
theorem bq_le_of_not_facetCell {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h : ¬ FacetCellF F) : Yf x 4 1 ≤ Yf x 3 1 := by
  by_contra hlt
  push Not at hlt
  apply h
  have hE := frameE_det_ne_of_fac F
  have h3 : Yf x 3 1 = oblX2 x 3 := by simp [Yf, frameY_eq_obl hE 3]
  have h4 : Yf x 4 1 = oblX2 x 4 := by simp [Yf, frameY_eq_obl hE 4]
  have ev3 := fac_eval F 1 3
  have ev4 := fac_eval F 1 4
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at ev3 ev4
  have hf2 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
  have hA : 0 < ⟪F.N 4, x 4 - x 3⟫ := by
    rw [F.inner_sub, F.zero 4 4 (by decide)]
    have := F.neg 4 3 (by decide); linarith
  have hB : ⟪F.N 1, x 4 - x 3⟫ < 0 := by
    rw [F.inner_sub, ev3, ev4]
    rw [h3, h4] at hlt
    nlinarith
  have h3v : ⟪F.N 3, x 4 - x 3⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 3 (by decide)]; ring
  have h8v : ⟪F.N 8, x 4 - x 3⟫ = 0 := by
    rw [F.inner_sub, F.zero 8 4 (by decide), F.zero 8 3 (by decide)]; ring
  have h3d : ⟪F.N 3, x 1 - x 3⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 3 (by decide)]; have := F.neg 3 1 (by decide); linarith
  have h8d : ⟪F.N 8, x 1 - x 3⟫ < 0 := by
    rw [F.inner_sub, F.zero 8 3 (by decide)]; have := F.neg 8 1 (by decide); linarith
  set α := ⟪F.N 4, x 1 - x 3⟫
  set β := ⟪F.N 1, x 1 - x 3⟫
  set A := ⟪F.N 4, x 4 - x 3⟫
  set B := -⟪F.N 1, x 4 - x 3⟫ with hBdef
  have hBp : 0 < B := by rw [hBdef]; linarith
  set K := |α| + |β| + 1 with hK
  have hKp : 0 < K := by positivity
  set lam := K / A + K / B with hlam
  have hl1 : K ≤ lam * A := by
    have : K / A * A = K := div_mul_cancel₀ _ hA.ne'
    nlinarith [div_nonneg hKp.le hBp.le, mul_nonneg (div_nonneg hKp.le hBp.le) hA.le]
  have hl2 : K ≤ lam * B := by
    have : K / B * B = K := div_mul_cancel₀ _ hBp.ne'
    nlinarith [div_nonneg hKp.le hA.le, mul_nonneg (div_nonneg hKp.le hA.le) hBp.le]
  refine ⟨4, lam • (x 4 - x 3) + (x 1 - x 3), ?_, ?_⟩
  · rw [inner_add_right, inner_smul_right]
    have := neg_abs_le α
    nlinarith [abs_nonneg β]
  · intro s hs
    have : s = 3 ∨ s = 8 ∨ s = 1 := by revert s; decide
    rcases this with rfl | rfl | rfl
    · rw [inner_add_right, inner_smul_right, h3v]; linarith
    · rw [inner_add_right, inner_smul_right, h8v]; linarith
    · rw [inner_add_right, inner_smul_right]
      have := le_abs_self β
      nlinarith [abs_nonneg α]

/-- `Lam < 0` at `b = q` (`q > 1`, `D > 0`, `A > 0`, `t > 0`). -/
theorem lam_neg_of_bq {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t)
    (hb : Yf x 4 1 = Yf x 3 1) (hq : 1 < Yf x 3 1)
    (hD : 0 < Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2))
    (hA : 0 < Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2) : LamF x < 0 := by
  have h3 : Yf x 3 = s • (Yf x 4 - Yf x 0) + t • (Yf x 5 - Yf x 0) + Yf x 0 :=
    eq_add_of_sub_eq H.hx3
  have key : t * LamF x =
      (Yf x 3 0 - 1) * Yf x 4 1 * (Yf x 3 1 + Yf x 3 2 - 1)
        - Yf x 3 1 * (Yf x 4 0 - 1) * (Yf x 3 1 + Yf x 3 2 - 1)
        + Yf x 3 1 * Yf x 4 2 * Yf x 3 0 - Yf x 3 2 * Yf x 4 1 * Yf x 3 0 := by
    unfold LamF
    have e : t * (Matrix.of ![Yf x 5 - Yf x 0, Yf x 4 - Yf x 0,
        ![Yf x 3 0, 0, Yf x 3 1 + Yf x 3 2 - 1]]).det =
        (Matrix.of ![Yf x 3 - Yf x 0, Yf x 4 - Yf x 0,
        ![Yf x 3 0, 0, Yf x 3 1 + Yf x 3 2 - 1]]).det := by
      rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, H.hY0]
      simp; ring
    rw [e]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0]
    simp
  rw [hb] at key
  have hneg : t * LamF x < 0 := by
    rw [key]
    set p := Yf x 3 0
    set q := Yf x 3 1
    set r := Yf x 3 2
    set a := Yf x 4 0
    set c := Yf x 4 2
    have hid : (p - 1) * q * (q + r - 1) - q * (a - 1) * (q + r - 1) + q * c * p - r * q * p =
        -(q * (((a * (1 - r) - p * (1 - c)) + (r * a - p * c)) * (q - 1) + (r * a - p * c))) := by
      ring
    rw [hid]
    have : 0 < q * (((a * (1 - r) - p * (1 - c)) + (r * a - p * c)) * (q - 1) + (r * a - p * c)) := by
      have hq0 : 0 < q := by linarith
      positivity
    linarith
  by_contra hge
  push Not at hge
  nlinarith [H.ht]

theorem hbq_of_lam {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hC : ClassC x F) (hK : CellK2 x) (hLam : 0 ≤ LamF x) :
    Yf x 4 1 < Yf x 3 1 := by
  have H : Facts (Yf x) s t := C.facts
  have hle := bq_le_of_not_facetCell F C.hnf
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso
    have hD : 0 < Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) := by
      have := hC.hD; rwa [Dcls_eq H] at this
    have hA : 0 < Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2 := by
      have := hK.hA; rwa [Acell_eq H] at this
    have := lam_neg_of_bq H h C.hq1 hD hA
    linarith

/-- `0 < Qq` from `0 ≤ Lam`: `q Qq = b d0 + t Lam`. -/
theorem qq_pos_of_lam_nonneg {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t)
    (hLam : 0 ≤ LamF x) :
    0 < (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1) -
      t * ((Yf x 4 0 - 1) * (Yf x 5 1 + Yf x 5 2) - (Yf x 5 0 - 1) * (Yf x 4 1 + Yf x 4 2)) := by
  have hQ_id : Yf x 3 1 * ((Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1) -
      t * ((Yf x 4 0 - 1) * (Yf x 5 1 + Yf x 5 2) - (Yf x 5 0 - 1) * (Yf x 4 1 + Yf x 4 2))) =
      Yf x 4 1 * (Matrix.of ![Yf x 3 - Yf x 2, Yf x 6 - Yf x 2, Yf x 0 - Yf x 2]).det +
      t * LamF x := by
    have h3 : Yf x 3 = s • (Yf x 4 - Yf x 0) + t • (Yf x 5 - Yf x 0) + Yf x 0 :=
      eq_add_of_sub_eq H.hx3
    unfold LamF
    rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, H.hY0, H.hY2, H.hY6]; ring
  have hprod : 0 < Yf x 3 1 * ((Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1) -
      t * ((Yf x 4 0 - 1) * (Yf x 5 1 + Yf x 5 2) - (Yf x 5 0 - 1) * (Yf x 4 1 + Yf x 4 2))) := by
    rw [hQ_id]; exact add_pos_of_pos_of_nonneg (mul_pos H.p41 H.d0) (mul_nonneg H.ht.le hLam)
  exact pos_of_mul_pos_right hprod H.p31.le

/-! ### (2) the `Lam >= 0` branch -/

theorem tailK2_lampos {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hC : ClassC x F) (hK : CellK2 x) (hLam : 0 ≤ LamF x)
    (hN : 0 ≤ (Yf x 3 1 - 1) * (Yf x 4 2 - Yf x 3 2) - Yf x 3 2 * (Yf x 4 1 - Yf x 3 1)) :
    IsRupert (Finset.univ.image x) :=
  tailK2_rupert C hC hK (hbq_of_lam C hC hK hLam) hN (qq_pos_of_lam_nonneg C.facts hLam)

/-! ### (3) the `Lam < 0` branch -/

/-- The two edge-on-face rows (`EO4`, `EO5`): `⟨x6 - x0, x4 - x0⟩ = 0 = ⟨x6 - x0, x5 - x0⟩` in the
Gram form, valid for any `E` with `¬ IsRupert` (not landed in Lean; by `isRupert_or_pair_eq_zero`,
hypotheses `t > 1`, `q > 1`, `g < 0`, `Lam < 0`). -/
def EORows (x : Fin 7 → ℝ³) : Prop :=
  ∀ E : Matrix (Fin 3) (Fin 3) ℝ, 0 < E.det →
    ¬ IsRupert ((Finset.univ.image (Yf x)).image (emb E)) →
    ((Eᵀ * E) *ᵥ (Yf x 0 - Yf x 6)) ⬝ᵥ (Yf x 4 - Yf x 0) = 0 ∧
    ((Eᵀ * E) *ᵥ (Yf x 0 - Yf x 6)) ⬝ᵥ (Yf x 5 - Yf x 0) = 0

/-- `m = (Y4 - Y0) × (Y3 - Y0)` pairs with `w` positively (the literal `hmw`). -/
def MW (x : Fin 7 → ℝ³) : Prop :=
  0 < (-(Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2) + Yf x 3 2 - Yf x 4 2) *
        (Yf x 4 0 - Yf x 3 0 - (Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0)) -
      (Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2) *
        ((Yf x 4 0 - 1) * Yf x 3 1 - Yf x 4 1 * (Yf x 3 0 - 1))

theorem eo_core (g0 g1 g2 p q r a b c : ℝ)
    (hv3 : g0 * (p - 1) + g1 * q + g2 * r = 0) (hv4 : g0 * (a - 1) + g1 * b + g2 * c = 0)
    (hu : 0 < g0 - g2) (hT : 0 ≤ g1 * (a - p - (a * q - b * p)) + g2 * (c * p - a * r))
    (hmu : 0 < q * (a + c - 1) - b * (p + r - 1))
    (hmw : 0 < (-(r * a - p * c) + r - c) * (a - p - (a * q - b * p)) -
      (r * a - p * c) * ((a - 1) * q - b * (p - 1))) : False := by
  have key : (g0 - g2) * ((-(r * a - p * c) + r - c) * (a - p - (a * q - b * p)) -
      (r * a - p * c) * ((a - 1) * q - b * (p - 1))) =
      (g1 * (a - p - (a * q - b * p)) + g2 * (c * p - a * r)) *
        (-(q * (a + c - 1) - b * (p + r - 1))) := by
    linear_combination ((a - p - (a * q - b * p)) * (a - 1) - (c * p - a * r) * b +
        (a - p - (a * q - b * p)) * c) * hv3 -
      ((a - p - (a * q - b * p)) * (p - 1) - (c * p - a * r) * q +
        (a - p - (a * q - b * p)) * r) * hv4
  nlinarith [mul_pos hu hmw, mul_nonneg hT hmu.le]

theorem sym_dot447 (G : Matrix (Fin 3) (Fin 3) ℝ) (hs : Gᵀ = G) (u w : Fin 3 → ℝ) :
    (G *ᵥ w) ⬝ᵥ u = (G *ᵥ u) ⬝ᵥ w := by
  have : Matrix.vecMul u G = G *ᵥ u := by rw [← Matrix.vecMul_transpose, hs]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, this]

theorem tailK2_lamneg {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hC : ClassC x F) (hK : CellK2 x) (hLam : LamF x < 0)
    (hmw : MW x) (hEO : LamF x < 0 → EORows x) :
    IsRupert (Finset.univ.image x) := by
  have hE := frameE_det_ne_of_fac F
  have H : Facts (Yf x) s t := C.facts
  have hD : 0 < Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) := by
    have := hC.hD; rwa [Dcls_eq H] at this
  have hA : 0 < Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2 := by
    have := hK.hA; rwa [Acell_eq H] at this
  have hA4 : 0 < Yf x 4 0 + Yf x 4 2 - 1 := by linarith [C.hA4]
  have hgdet : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 6 - Yf x 0, Yf x 3 - Yf x 2]).det < 0 := C.hg
  have hpa : Yf x 3 0 ≤ Yf x 4 0 := (tailK2_pa _ _ _ _ hD hA).le
  have hb3 : 0 < Yf x 3 1 * (Yf x 4 0 + Yf x 4 2 - 1) - Yf x 4 1 * (Yf x 3 0 + Yf x 3 2 - 1) := by
    have := H.b3
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6] at this
    simp at this; nlinarith
  have hg' : Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) - (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 3 1 - 1) < 0 := by
    have e : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 6 - Yf x 0, Yf x 3 - Yf x 2]).det =
        Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) - (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 3 1 - 1) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]
      simp; ring
    linarith [hgdet]
  have hS3 := tailK2_S3 _ _ _ _ _ _ H.p30 H.p41 hA4 hA hD hg' hb3
  by_contra hnot
  obtain ⟨E, hEp, hG, hnotE⟩ : ∃ E : Matrix (Fin 3) (Fin 3) ℝ, 0 < E.det ∧
      Eᵀ * E = (frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6 ∧
      ¬ IsRupert ((Finset.univ.image (Yf x)).image (emb E)) := by
    by_contra hcon
    push Not at hcon
    exact hnot (isRupert_of_frame x 1 0 2 6 hE hcon)
  have rT := Minimality.TailRow12346.t12346_of_not_rupert H hgdet hA4 hK.hC1 hpa
    (by linarith) (by linarith) E hEp hnotE
  obtain ⟨e4, e5⟩ := hEO hLam E hEp hnotE
  have hu0 : (Yf x 0 - Yf x 6) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [H.hY0, H.hY6] at this
  have hEu : E *ᵥ (Yf x 0 - Yf x 6) ≠ 0 := fun h =>
    hu0 (Matrix.eq_zero_of_mulVec_eq_zero hEp.ne' h)
  have hpd : 0 < ((Eᵀ * E) *ᵥ (Yf x 0 - Yf x 6)) ⬝ᵥ (Yf x 0 - Yf x 6) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have h0 : 0 ≤ (E *ᵥ (Yf x 0 - Yf x 6)) ⬝ᵥ (E *ᵥ (Yf x 0 - Yf x 6)) := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rcases h0.lt_or_eq with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.mp h.symm) hEu
  rw [hG, ← Gm_eq] at e4 e5 rT hpd
  have hsym := Gm_symm x
  rw [sym_dot447 _ hsym] at rT
  obtain ⟨g, hg⟩ : ∃ g, g = Gm x *ᵥ (Yf x 0 - Yf x 6) := ⟨_, rfl⟩
  rw [← hg] at e4 e5 rT hpd
  have h3 : g ⬝ᵥ (Yf x 3 - Yf x 0) = 0 := by
    rw [H.hx3, dotProduct_add, dotProduct_smul, dotProduct_smul, e4, e5]; simp
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, H.hY0, H.hY6, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at e4 h3 rT hpd
  simp at e4 h3 rT hpd
  exact eo_core (g 0) (g 1) (g 2) _ _ _ _ _ _ (by linarith) (by linarith) (by linarith)
    (by linarith) (by nlinarith) hmw

/-! ### (4) the closer -/

theorem tailK2_all {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hC : ClassC x F) (hK : CellK2 x)
    (hN : 0 ≤ (Yf x 3 1 - 1) * (Yf x 4 2 - Yf x 3 2) - Yf x 3 2 * (Yf x 4 1 - Yf x 3 1))
    (hmw : MW x) (hEO : LamF x < 0 → EORows x) :
    IsRupert (Finset.univ.image x) := by
  by_cases h : 0 ≤ LamF x
  · exact tailK2_lampos C hC hK h hN
  · exact tailK2_lamneg C hC hK (not_le.mp h) hmw hEO

/-! ### discharge of `hN` and `hmw` (s446 identities) -/

theorem hN_pos {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t) (hq : 1 < Yf x 3 1) :
    0 < (Yf x 3 1 - 1) * (Yf x 4 2 - Yf x 3 2) - Yf x 3 2 * (Yf x 4 1 - Yf x 3 1) := by
  have h3 : Yf x 3 = s • (Yf x 4 - Yf x 0) + t • (Yf x 5 - Yf x 0) + Yf x 0 :=
    eq_add_of_sub_eq H.hx3
  have hid : (s + t - 1) * (Matrix.of ![Yf x 3 - Yf x 2, Yf x 6 - Yf x 2, Yf x 0 - Yf x 2]).det *
      ((Yf x 3 1 - 1) * (Yf x 4 2 - Yf x 3 2) - Yf x 3 2 * (Yf x 4 1 - Yf x 3 1)) =
      (s + t - 1) * Yf x 3 2 * (Matrix.of ![Yf x 3 - Yf x 2, Yf x 6 - Yf x 2, Yf x 4 - Yf x 2]).det +
      (Yf x 3 1 + Yf x 3 2 - 1) * t *
        ((Matrix.of ![Yf x 3 - Yf x 2, Yf x 5 - Yf x 2, Yf x 4 - Yf x 2]).det * (-1)) := by
    rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, H.hY0, H.hY2, H.hY6]
    simp; ring
  have hpos : 0 < (s + t - 1) * (Matrix.of ![Yf x 3 - Yf x 2, Yf x 6 - Yf x 2,
      Yf x 0 - Yf x 2]).det *
      ((Yf x 3 1 - 1) * (Yf x 4 2 - Yf x 3 2) - Yf x 3 2 * (Yf x 4 1 - Yf x 3 1)) := by
    rw [hid]
    have h1 := mul_pos (mul_pos H.hst H.p32) H.d4
    have h2 := mul_pos (mul_pos (by linarith [H.p32] : 0 < Yf x 3 1 + Yf x 3 2 - 1) H.ht) H.f4
    linarith
  exact pos_of_mul_pos_right hpos (mul_pos H.hst H.d0).le

theorem mw_of {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t)
    (hD : 0 < Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2))
    (hA : 0 < Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2) : MW x := by
  have h3 : Yf x 3 = s • (Yf x 4 - Yf x 0) + t • (Yf x 5 - Yf x 0) + Yf x 0 :=
    eq_add_of_sub_eq H.hx3
  have hid : (-(Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2) + Yf x 3 2 - Yf x 4 2) *
        (Yf x 4 0 - Yf x 3 0 - (Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0)) -
      (Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2) *
        ((Yf x 4 0 - 1) * Yf x 3 1 - Yf x 4 1 * (Yf x 3 0 - 1)) =
      t * (Matrix.of ![Yf x 4 - Yf x 0, Yf x 5 - Yf x 0, Yf x 2 - Yf x 0]).det *
        ((Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2)) +
          (Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2)) := by
    rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, H.hY0, H.hY2, H.hY6]
    simp; ring
  unfold MW
  rw [hid]
  exact mul_pos (mul_pos H.ht H.a2) (add_pos hD hA)

theorem tailK2_final {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hC : ClassC x F) (hK : CellK2 x) (hEO : LamF x < 0 → EORows x) :
    IsRupert (Finset.univ.image x) := by
  have H : Facts (Yf x) s t := C.facts
  have hD : 0 < Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) := by
    have := hC.hD; rwa [Dcls_eq H] at this
  have hA : 0 < Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2 := by
    have := hK.hA; rwa [Acell_eq H] at this
  exact tailK2_all C hC hK (hN_pos H C.hq1).le (mw_of H hD hA) hEO

end Minimality.TailK2Final
