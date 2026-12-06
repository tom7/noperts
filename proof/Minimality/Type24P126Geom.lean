module

public import Minimality.Type24TieFighterAxis

/-!
# Type24P126Geom

Exact algebraic identities for the `H` and `C` determinant walls and the parallel-facet
stratum `P126 = {quad 0345 ∥ facet 126}` (`OB1-HC-WALLS.md`).

In the corner frame `x 1 = 0, x 0 = e₁, x 2 = e₂, x 6 = e₃` with `x 3 - x 0 = s (x 4 - x 0) + t (x 5 - x 0)`
(`t ≠ 0`) and `n = (x 3 - x 0) × (x 4 - x 0)`:
* `p126H_eq`: `det3 (x 4 - x 3) (x 2 - x 1) (x 5 - x 0) = (1 - s) * n 1 / t`
* `p126C_eq`: `det3 (x 5 - x 3) (x 6 - x 1) (x 4 - x 0) = (t - 1) * n 2 / t`
* `p126_parallel_iff`: under `S0xFac 9 s0x_S24 x`, `n 1 = 0 ∧ n 2 = 0 ↔ (x 3) 0 = 1 ∧ (x 4) 0 = 1 ∧ (x 5) 0 = 1`
* `p126Wit_ok`: exact rational in-locus witness on `P126` (`CbarIn` + `S0xFac 9 s0x_S24`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.T24.A8

namespace Minimality.T24.P126

/-- Cross product in `ℝ³`. -/
noncomputable def cross3 (u v : ℝ³) : ℝ³ :=
  !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Determinant wall `H := det(x 4 - x 3, x 2 - x 1, x 5 - x 0)`. -/
noncomputable def p126H (x : Fin 7 → ℝ³) : ℝ :=
  det3 (x 4 - x 3) (x 2 - x 1) (x 5 - x 0)

/-- Determinant wall `C := det(x 5 - x 3, x 6 - x 1, x 4 - x 0)`. -/
noncomputable def p126C (x : Fin 7 → ℝ³) : ℝ :=
  det3 (x 5 - x 3) (x 6 - x 1) (x 4 - x 0)

/-- Corner frame: `x 1 = 0, x 0 = e₁, x 2 = e₂, x 6 = e₃`. -/
def P126Frame (x : Fin 7 → ℝ³) : Prop :=
  x 1 = 0 ∧ x 0 = !₂[1, 0, 0] ∧ x 2 = !₂[0, 1, 0] ∧ x 6 = !₂[0, 0, 1]

/-- Exact `H` wall identity: `H = (1 - s) * n_y / t`. -/
theorem p126H_eq {x : Fin 7 → ℝ³} (hfr : P126Frame x) {s t : ℝ} (ht : t ≠ 0)
    (hlin : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    p126H x = (1 - s) * (cross3 (x 3 - x 0) (x 4 - x 0)) 1 / t := by
  rcases hfr with ⟨hx1, hx0, hx2, _⟩
  have h0 : (x 3) 0 - (x 0) 0 = s * ((x 4) 0 - (x 0) 0) + t * ((x 5) 0 - (x 0) 0) := by
    simpa only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      congr_arg (fun v : ℝ³ => v 0) hlin
  have h1 : (x 3) 1 - (x 0) 1 = s * ((x 4) 1 - (x 0) 1) + t * ((x 5) 1 - (x 0) 1) := by
    simpa only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      congr_arg (fun v : ℝ³ => v 1) hlin
  have h2 : (x 3) 2 - (x 0) 2 = s * ((x 4) 2 - (x 0) 2) + t * ((x 5) 2 - (x 0) 2) := by
    simpa only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      congr_arg (fun v : ℝ³ => v 2) hlin
  simp only [p126H, cross3, det3_expand, PiLp.sub_apply, hx1, hx0, hx2,
    PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 ⊢
  field_simp
  linear_combination (x 4 2 - x 3 2) * h0 + (x 3 0 - x 4 0) * h2

/-- Exact `C` wall identity: `C = (t - 1) * n_z / t`. -/
theorem p126C_eq {x : Fin 7 → ℝ³} (hfr : P126Frame x) {s t : ℝ} (ht : t ≠ 0)
    (hlin : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    p126C x = (t - 1) * (cross3 (x 3 - x 0) (x 4 - x 0)) 2 / t := by
  rcases hfr with ⟨hx1, hx0, _, hx6⟩
  have h0 : (x 3) 0 - (x 0) 0 = s * ((x 4) 0 - (x 0) 0) + t * ((x 5) 0 - (x 0) 0) := by
    simpa only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      congr_arg (fun v : ℝ³ => v 0) hlin
  have h1 : (x 3) 1 - (x 0) 1 = s * ((x 4) 1 - (x 0) 1) + t * ((x 5) 1 - (x 0) 1) := by
    simpa only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      congr_arg (fun v : ℝ³ => v 1) hlin
  simp only [p126C, cross3, det3_expand, PiLp.sub_apply, hx1, hx0, hx6,
    PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 ⊢
  field_simp
  linear_combination ((x 4 1 - 0) * h0 - (x 4 0 - 1) * h1) * 1

/-- Under the type-24 facet signs, `(x 3 - x 0) × (x 4 - x 0) ≠ 0`. -/
theorem quad0345_normal_ne_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    cross3 (x 3 - x 0) (x 4 - x 0) ≠ 0 := by
  intro hn
  have h01 : (x 3 - x 0) 0 * (x 4 - x 0) 1 - (x 3 - x 0) 1 * (x 4 - x 0) 0 = 0 := by
    have := congr_arg (fun v : ℝ³ => v 2) hn
    simpa [cross3] using this
  have h12 : (x 3 - x 0) 1 * (x 4 - x 0) 2 - (x 3 - x 0) 2 * (x 4 - x 0) 1 = 0 := by
    have := congr_arg (fun v : ℝ³ => v 0) hn
    simpa [cross3] using this
  have h20 : (x 3 - x 0) 2 * (x 4 - x 0) 0 - (x 3 - x 0) 0 * (x 4 - x 0) 2 = 0 := by
    have := congr_arg (fun v : ℝ³ => v 1) hn
    simpa [cross3] using this
  have h40 : x 4 - x 0 ≠ 0 := by
    intro h
    have h4eq0 : x 4 = x 0 := sub_eq_zero.mp h
    have hz : F.f 1 (x 0) = 0 := F.zero 1 0 (by decide)
    have hneg : F.f 1 (x 4) < 0 := F.neg 1 4 (by decide)
    rw [h4eq0, hz] at hneg
    exact lt_irrefl 0 hneg
  have hcol : ∃ k : Fin 3, (x 4 - x 0) k ≠ 0 ∧
      (x 4 - x 0) k • (x 3 - x 0) = (x 3 - x 0) k • (x 4 - x 0) := by
    by_cases c0 : (x 4 - x 0) 0 ≠ 0
    · refine ⟨0, c0, ?_⟩
      ext i
      by_cases hi0 : i = 0
      · subst hi0; simp [mul_comm]
      · by_cases hi1 : i = 1
        · subst hi1; simp only [PiLp.smul_apply, smul_eq_mul]; linarith [h01]
        · have hi2 : i = 2 := by omega
          subst hi2; simp only [PiLp.smul_apply, smul_eq_mul]; linarith [h20]
    · by_cases c1 : (x 4 - x 0) 1 ≠ 0
      · refine ⟨1, c1, ?_⟩
        ext i
        by_cases hi0 : i = 0
        · subst hi0; simp only [PiLp.smul_apply, smul_eq_mul]; linarith [h01]
        · by_cases hi1 : i = 1
          · subst hi1; simp [mul_comm]
          · have hi2 : i = 2 := by omega
            subst hi2; simp only [PiLp.smul_apply, smul_eq_mul]; linarith [h12]
      · have c2 : (x 4 - x 0) 2 ≠ 0 := by
          intro c2
          apply h40
          ext i; fin_cases i <;> simp_all
        refine ⟨2, c2, ?_⟩
        ext i
        by_cases hi0 : i = 0
        · subst hi0; simp only [PiLp.smul_apply, smul_eq_mul]; linarith [h20]
        · by_cases hi1 : i = 1
          · subst hi1; simp only [PiLp.smul_apply, smul_eq_mul]; linarith [h12]
          · have hi2 : i = 2 := by omega
            subst hi2; simp [mul_comm]
  rcases hcol with ⟨k, _, hsm⟩
  have hF40 : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 4 (by decide), F.zero 4 0 (by decide), sub_self]
  have hF30 : ⟪F.N 4, x 3 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide), sub_zero]
    exact F.neg 4 3 (by decide)
  have hzero : (x 4 - x 0) k * ⟪F.N 4, x 3 - x 0⟫ = (x 3 - x 0) k * ⟪F.N 4, x 4 - x 0⟫ := by
    have := congr_arg (fun v : ℝ³ => ⟪F.N 4, v⟫) hsm
    simpa only [inner_smul_right] using this
  rw [hF40, mul_zero] at hzero
  rcases mul_eq_zero.mp hzero with hk0 | hlt0
  · exact ‹(x 4 - x 0) k ≠ 0› hk0
  · exact hF30.ne hlt0

/-- Parallel-facet characterisation: under `P126Frame`, `S0xFac 9 s0x_S24`, and
`x 3 - x 0 = s (x 4 - x 0) + t (x 5 - x 0)` (`t ≠ 0`),
`n_y = n_z = 0` iff `a₃ = a₄ = a₅ = 1` (quad `0345` parallel to facet `126 = {a = 0}`). -/
theorem p126_parallel_iff {x : Fin 7 → ℝ³} (hfr : P126Frame x) (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (ht : t ≠ 0) (hlin : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ((cross3 (x 3 - x 0) (x 4 - x 0)) 1 = 0 ∧ (cross3 (x 3 - x 0) (x 4 - x 0)) 2 = 0) ↔
      ((x 3) 0 = 1 ∧ (x 4) 0 = 1 ∧ (x 5) 0 = 1) := by
  have hx0 : x 0 = !₂[1, 0, 0] := hfr.2.1
  constructor
  · rintro ⟨hny, hnz⟩
    have hne : cross3 (x 3 - x 0) (x 4 - x 0) ≠ 0 := quad0345_normal_ne_zero F
    have hnx : (cross3 (x 3 - x 0) (x 4 - x 0)) 0 ≠ 0 := by
      intro h0
      apply hne
      ext i; fin_cases i <;> simp [h0, hny, hnz]
    simp only [cross3, PiLp.sub_apply, hx0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hnx hny hnz
    have ha3 : ((x 3) 0 - 1) * ((cross3 (x 3 - x 0) (x 4 - x 0)) 0) = 0 := by
      simp only [cross3, PiLp.sub_apply, hx0, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linear_combination -(x 3 1) * hny - (x 3 2) * hnz
    have ha4 : ((x 4) 0 - 1) * ((cross3 (x 3 - x 0) (x 4 - x 0)) 0) = 0 := by
      simp only [cross3, PiLp.sub_apply, hx0, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linear_combination -(x 4 1) * hny - (x 4 2) * hnz
    have h3 : (x 3) 0 = 1 := by
      rcases mul_eq_zero.mp ha3 with h | h
      · linarith
      · simp only [cross3, PiLp.sub_apply, hx0, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at h
        exact absurd h hnx
    have h4 : (x 4) 0 = 1 := by
      rcases mul_eq_zero.mp ha4 with h | h
      · linarith
      · simp only [cross3, PiLp.sub_apply, hx0, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at h
        exact absurd h hnx
    have h0 : (x 3) 0 - (x 0) 0 = s * ((x 4) 0 - (x 0) 0) + t * ((x 5) 0 - (x 0) 0) := by
      simpa only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        congr_arg (fun v : ℝ³ => v 0) hlin
    simp only [hx0, Matrix.cons_val_zero, h3, h4, sub_self, mul_zero, zero_add] at h0
    have h5 : (x 5) 0 = 1 := by
      rcases mul_eq_zero.mp h0.symm with h | h
      · exact absurd h ht
      · linarith
    exact ⟨h3, h4, h5⟩
  · rintro ⟨h3, h4, _⟩
    simp only [cross3, PiLp.sub_apply, hx0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, h3, h4, sub_self, mul_zero, zero_mul, sub_zero, and_self]

/-! ### Exact rational in-locus witness on P126 -/

private theorem ip3_p126 (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

/-- Exact rational shape on `P126`: `x 3 = (1, 99/100, 99/100)`, `x 4 = (1, 1/5, 9/10)`,
`x 5 = (1, 9/10, 1/5)`, with `s = 9/10, t = 9/10`. -/
noncomputable def p126WitX : Fin 7 → ℝ³ :=
  ![ !₂[1, 0, 0]
   , !₂[0, 0, 0]
   , !₂[0, 1, 0]
   , !₂[1, 99 / 100, 99 / 100]
   , !₂[1, 1 / 5, 9 / 10]
   , !₂[1, 9 / 10, 1 / 5]
   , !₂[0, 0, 1] ]

noncomputable def p126WitN : Fin 9 → ℝ³ :=
  ![ !₂[0, 0, -1]
   , !₂[0, -1, 0]
   , !₂[1 / 5, 1 / 5, -9 / 10]
   , !₂[693 / 1000, 0, 0]
   , !₂[1 / 5, -9 / 10, 1 / 5]
   , !₂[-1, 0, 0]
   , !₂[97 / 1000, 79 / 100, -9 / 100]
   , !₂[-49 / 50, 1, 1]
   , !₂[97 / 1000, -9 / 100, 79 / 100] ]

theorem p126Wit_frame : P126Frame p126WitX :=
  ⟨by ext i; fin_cases i <;> rfl, rfl, rfl, rfl⟩

/-- `p126WitX` realises `S0xFac 9 s0x_S24`. -/
noncomputable def p126WitF : S0xFac 9 s0x_S24 p126WitX where
  f t y := ⟪p126WitN t, y - p126WitX (![0, 0, 0, 0, 0, 1, 2, 2, 3] t)⟫
  N := p126WitN
  hN t y z := by simp only [inner_sub_right]; ring
  zero t i hi := by
    fin_cases t <;> fin_cases i <;>
      first
      | (exfalso; revert hi; decide)
      | simp [p126WitN, p126WitX, ip3_p126]
    all_goals norm_num
  neg t i hi := by
    fin_cases t <;> fin_cases i <;>
      first
      | (exfalso; apply hi; decide)
      | simp [p126WitN, p126WitX, ip3_p126]
    all_goals norm_num

theorem p126Wit_lin :
    p126WitX 3 - p126WitX 0 = (9 / 10 : ℝ) • (p126WitX 4 - p126WitX 0) +
      (9 / 10 : ℝ) • (p126WitX 5 - p126WitX 0) := by
  ext i; fin_cases i <;>
    simp [p126WitX, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply] <;> norm_num

theorem p126Wit_cbar :
    let om3 : ℝ := (99 / 100 + 99 / 100 - 1) / 1
    let om4 : ℝ := (1 + 9 / 10 - 1) / (1 / 5)
    let om5 : ℝ := (1 + 9 / 10 - 1) / (1 / 5)
    0 < om3 ∧ 0 < om4 ∧ 0 < om5 ∧ 0 ≤ om3 * om4 * om5 - om3 - om4 - om5 - 2 := by
  norm_num

theorem p126Wit_HC_zero : p126H p126WitX = 0 ∧ p126C p126WitX = 0 := by
  have h := (p126_parallel_iff p126Wit_frame p126WitF (by norm_num) p126Wit_lin).mpr
    ⟨rfl, rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [p126H_eq p126Wit_frame (by norm_num) p126Wit_lin, h.1]; ring
  · rw [p126C_eq p126Wit_frame (by norm_num) p126Wit_lin, h.2]; ring

end Minimality.T24.P126
