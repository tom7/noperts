module

public import Minimality.Type29.NeedleCornerA
public import Minimality.Type29.NeedleCover
public import Minimality.Type29.MainPar

@[expose] public section

set_option autoImplicit false

/-!
# Type 29: a needle has an inward motion

`Needle P`: the bounds of a needle in the parameters of the main side.  With `X = x4 - x1`, `Y = x5 - x1`, `P = x3 - x4`, let `B` and `H` be the components
of `X / l` and `P` perpendicular to `Y`.  The seven vertices then have the coordinates of `hasInwardMotion_of_cones`.
-/

open scoped RealInnerProductSpace
open Finset

namespace Minimality.H29

/-- The bounds of a needle. -/
def Needle (P : G10.Par) : Prop :=
  NeedleMotion.NeedleBounds P.Np P.Mp P.Lp P.l P.r P.q P.h P.k P.w P.x P.nu P.zA P.zO P.zQ ∧
    NeedleMotion.Sharp P.Np P.Mp P.l P.r P.q P.h P.k P.w P.zO

namespace MainPar
open NeedleMotion G10.Par

variable {x : Fin 7 → ℝ³} {N : NF29 x} {P : G10.Par}

theorem inwardMotion (h : MainPar N P) (hB : Needle P) : HasInwardMotion (univ.image x) := by
  obtain ⟨B, Sh⟩ := hB
  have hl := B.l_pos.ne'
  have C := coneBounds_of_needleBounds B Sh
  have hw := B.w_pos
  have hr : 0 < P.r := by linarith [B.r_ge]
  have hlam := Real.sqrt_pos.2 (show 0 < 9 / 25 * P.w by linarith)
  have hlam2 := Real.sq_sqrt (show 0 ≤ 9 / 25 * P.w by linarith)
  have hsig := div_mul_cancel₀ (tauOf P.Np P.Mp P.Lp P.l P.r P.q P.k * P.w) hr.ne'
  have hmu := div_mul_cancel₀ (tauOf P.Np P.Mp P.Lp P.l P.r P.q P.k * P.w / P.r + P.h * P.r * P.Np / 10) hlam.ne'
  obtain ⟨c1, cX, cQ, cO, cY, z0, z1, z2, z3⟩ := cones_of_bounds C hlam hlam2 hsig hmu
  obtain ⟨D, σ, d, h1, h2, M, S⟩ := h
  have X : ∀ i, x i - x 1 = _ := fun i => frv_crd M.L i
  have ip : ∀ u v : ℝ × ℝ × ℝ, ⟪frv x u, frv x v⟫ = _ := S.inner
  have eB : (1 / P.l) • ((x 4 - x 1) - P.nu • (x 5 - x 1)) = frv x (1 / P.l, -P.nu / P.l, 0) := by simp only [frv]; module
  have eH : (x 3 - x 4) - P.w • (x 5 - x 1) = frv x (0, -P.w, 1) := by simp only [frv]; module
  have eY : x 5 - x 1 = frv x (0, 1, 0) := by simp only [frv]; module
  refine hasInwardMotion_of_cones (B := (1 / P.l) • ((x 4 - x 1) - P.nu • (x 5 - x 1))) (H := (x 3 - x 4) - P.w • (x 5 - x 1)) (Y := x 5 - x 1) S.pos S.YY ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ rfl c1 cX cQ (B.cone_A _ _ _ hlam hlam2 hsig hmu) cO cY z0 z1 z2 z3
  · rw [eB, eY, ip]; simp only [gr]; par_simp; field_simp; ring
  · rw [eH, eY, ip]; simp only [gr]; ring
  · rw [eB, ip]; simp only [gr]; par_simp; field_simp; ring
  · rw [eB, eH, ip]; simp only [gr]; par_simp; field_simp; ring
  · rw [eH, ip]; simp only [gr]; par_simp; ring
  · have e : det3 ((1 / P.l) • ((x 4 - x 1) - P.nu • (x 5 - x 1))) ((x 3 - x 4) - P.w • (x 5 - x 1)) (x 5 - x 1) = (1 / P.l) * det3 N.E₁ N.E₂ N.E₃ := by
      simp only [N.x1, N.x3, N.x4, N.x5, Minimality.nfP, det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [e]; exact mul_ne_zero (one_div_ne_zero hl) N.hD
  all_goals
    rw [X]; simp only [frv, crd, Matrix.cons_val, Fin.isValue]
    match_scalars <;> (try par_simp) <;> (try rw [h1]) <;> (try rw [h2]) <;> field_simp <;> ring

end MainPar

end Minimality.H29
