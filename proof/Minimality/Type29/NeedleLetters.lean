module

public import Minimality.Type29.NeedleCones
public import Minimality.Type29.G10LeanDefs
public import Minimality.Type29.WallQuadRow

@[expose] public section

set_option autoImplicit false

/-!
# Type 29, the needle motion: from the normal form to the coordinates

For a solid in the normal form `NF29` let `X = x 4 - x 1`, `Y = x 5 - x 1`, `P = x 3 - x 4`, and let `B`, `H` be the components
of `X / l` and `P` orthogonal to `Y`. The seven vertices then have the coordinates of `hasInwardMotion_of_cones`. The last
section compares these numbers with the letters of the three regions `g ≥ 10`, `a ≥ 28` and `22.4 < a < 28`.
-/

open scoped RealInnerProductSpace
open Finset

namespace Minimality.H29.NeedleMotion

section defs
variable {x : Fin 7 → ℝ³} (N : NF29 x)

/-- The scale `l`: `X = l B + ν Y`. -/
noncomputable def cl : ℝ := N.h0 / (-N.a0 - N.h0)
noncomputable def cr : ℝ := (N.s - 1) * cl N
noncomputable def cq : ℝ := (-N.a2 - N.h2) * cl N
/-- `X·Y / Y·Y`. -/
noncomputable def cν (_N : NF29 x) : ℝ := ⟪x 4 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫
/-- `P·Y / Y·Y`. -/
noncomputable def cw (_N : NF29 x) : ℝ := ⟪x 3 - x 4, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫
noncomputable def cη : ℝ := (N.a2 + N.h2) * cν N + N.h2 * cw N + N.b2
noncomputable def cz : ℝ := (N.a0 + N.h0) * cν N + N.h0 * cw N + N.b0
noncomputable def cy : ℝ := N.s * cν N + N.t
/-- `B`, the component of `X / l` orthogonal to `Y`. -/
noncomputable def cB : ℝ³ := (1 / cl N) • ((x 4 - x 1) - cν N • (x 5 - x 1))
/-- `H`, the component of `P` orthogonal to `Y`. -/
noncomputable def cH : ℝ³ := (x 3 - x 4) - cw N • (x 5 - x 1)
noncomputable def cN : ℝ := ⟪cB N, cB N⟫ / ⟪x 5 - x 1, x 5 - x 1⟫
noncomputable def cM : ℝ := ⟪cB N, cH N⟫ / ⟪x 5 - x 1, x 5 - x 1⟫
noncomputable def cL : ℝ := ⟪cH N, cH N⟫ / ⟪x 5 - x 1, x 5 - x 1⟫

end defs

variable {x : Fin 7 → ℝ³} (N : NF29 x)

include N in
theorem cYY_pos : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ :=
  real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))

theorem cl_pos (hah : N.h0 < -N.a0) : 0 < cl N := div_pos N.hh0 (by linarith)

theorem cl_mul (hah : N.h0 < -N.a0) : cl N * (N.a0 + N.h0) = -N.h0 := by
  have : -N.a0 - N.h0 ≠ 0 := by linarith
  unfold cl; field_simp; ring

theorem cB_smul (hah : N.h0 < -N.a0) : x 4 - x 1 = cl N • cB N + cν N • (x 5 - x 1) := by
  rw [cB, smul_smul, mul_one_div_cancel (cl_pos N hah).ne']; module

theorem cB_Y : ⟪cB N, x 5 - x 1⟫ = 0 := by
  rw [cB, real_inner_smul_left, inner_sub_left, real_inner_smul_left, cν, div_mul_cancel₀ _ (cYY_pos N).ne',
    sub_self, mul_zero]

theorem cH_Y : ⟪cH N, x 5 - x 1⟫ = 0 := by
  rw [cH, inner_sub_left, real_inner_smul_left, cw, div_mul_cancel₀ _ (cYY_pos N).ne', sub_self]

theorem det3_BHY_ne (hah : N.h0 < -N.a0) : det3 (cB N) (cH N) (x 5 - x 1) ≠ 0 := by
  have hl := (cl_pos N hah).ne'
  have e : det3 (cB N) (cH N) (x 5 - x 1) = (1 / cl N) * det3 N.E₁ N.E₂ N.E₃ := by
    simp only [cB, cH, N.x1, N.x3, N.x4, N.x5, Minimality.nfP, det3_expand, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  rw [e]; exact mul_ne_zero (one_div_ne_zero hl) N.hD

/-- **Letters to coordinates.** The needle motion for a solid in normal form: the hypotheses are the conditions of
`hasInwardMotion_of_cones` at the coordinates defined above. -/
theorem hasInwardMotion_of_NF29 (hah : N.h0 < -N.a0) {lam tau mu sig : ℝ}
    (c1 : Cone (cN N) (cM N) (cL N) lam tau mu sig 0 0 0 (cl N + cr N) 0 (cy N) (-cq N) N.h2 (cη N))
    (cX : Cone (cN N) (cM N) (cL N) lam tau mu sig (cl N) 0 (cν N) (cl N + cr N) 0 (cy N) (-cq N) N.h2 (cη N))
    (cQ : Cone (cN N) (cM N) (cL N) lam tau mu sig (cl N + cr N) 0 (cy N) 0 0 1 (cl N) 0 (cν N))
    (cA : Cone (cN N) (cM N) (cL N) lam tau mu sig (-cq N) N.h2 (cη N) (cl N) 0 (cν N) (-N.h0) N.h0 (cz N))
    (cO : Cone (cN N) (cM N) (cL N) lam tau mu sig (-N.h0) N.h0 (cz N) (-cq N) N.h2 (cη N) 0 0 1)
    (cY : Cone (cN N) (cM N) (cL N) lam tau mu sig 0 0 1 (-N.h0) N.h0 (cz N) (cl N + cr N) 0 (cy N))
    (z0 : 0 < sdet lam (cl N + cr N - -cq N) (0 - N.h2) (cy N - cη N) (0 - -cq N) (0 - N.h2) (1 - cη N))
    (z1 : 0 < sdet lam (cl N + cr N - -cq N) (0 - N.h2) (cy N - cη N) (cl N - -cq N) (1 - N.h2)
      (cν N + cw N - cη N))
    (z2 : 0 < sdet lam (0 - (cl N + cr N)) (0 - 0) (1 - cy N) (cl N - (cl N + cr N)) (1 - 0) (cν N + cw N - cy N))
    (z3 : 0 < sdet lam (-cq N - 0) (N.h2 - 0) (cη N - 1) (cl N - 0) (1 - 0) (cν N + cw N - 1)) :
    HasInwardMotion (univ.image x) := by
  have hG := cYY_pos N
  have hX := cB_smul N hah
  have hP : x 3 - x 4 = cH N + cw N • (x 5 - x 1) := by rw [cH]; module
  have hZ : x 3 - x 1 = (x 4 - x 1) + (x 3 - x 4) := by abel
  have ho := cl_mul N hah
  have v0 : x 0 - x 1 = N.a0 • (x 4 - x 1) + N.b0 • (x 5 - x 1) + N.h0 • (x 3 - x 1) := by
    rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [Minimality.nfP]; module
  have v2 : x 2 - x 1 = N.a2 • (x 4 - x 1) + N.b2 • (x 5 - x 1) + N.h2 • (x 3 - x 1) := by
    rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [Minimality.nfP]; module
  have v6 : x 6 - x 1 = N.s • (x 4 - x 1) + N.t • (x 5 - x 1) := by
    rw [N.x6, N.x1, N.x4, N.x5]; simp only [Minimality.nfP]; module
  refine hasInwardMotion_of_cones (B := cB N) (H := cH N) hG rfl (cB_Y N) (cH_Y N) (div_mul_cancel₀ _ hG.ne').symm
    (div_mul_cancel₀ _ hG.ne').symm (div_mul_cancel₀ _ hG.ne').symm (det3_BHY_ne N hah) hX ?_ ?_ ?_ ?_ rfl
    c1 cX cQ cA cO cY z0 z1 z2 z3
  · rw [hZ, hP, hX]; module
  · rw [v2, hZ, hP, hX]; simp only [cq, cη]; module
  · rw [v0, hZ, hP, hX]
    have : -N.h0 = cl N * (N.a0 + N.h0) := ho.symm
    rw [this]; simp only [cz]; module
  · rw [v6, hX]; simp only [cr, cy]; module

/-- With the numeric bounds only the corner at `A` is left. -/
theorem hasInwardMotion_of_coneBounds (hah : N.h0 < -N.a0)
    (H : ConeBounds (cN N) (cM N) (cL N) (cl N) (cr N) (cq N) N.h0 N.h2 (cw N) (cν N) (cη N) (cz N) (cy N))
    (hA : ∀ lam mu sig : ℝ, 0 < lam → lam ^ 2 = 9 / 25 * cw N →
      sig * cr N = tauOf (cN N) (cM N) (cL N) (cl N) (cr N) (cq N) N.h2 * cw N →
      mu * lam = sig + N.h0 * cr N * cN N / 10 →
      Cone (cN N) (cM N) (cL N) lam (tauOf (cN N) (cM N) (cL N) (cl N) (cr N) (cq N) N.h2) mu sig
        (-cq N) N.h2 (cη N) (cl N) 0 (cν N) (-N.h0) N.h0 (cz N)) :
    HasInwardMotion (univ.image x) := by
  have hw := H.w0
  have hr : 0 < cr N := by linarith [H.r0]
  have h0 : 0 < 9 / 25 * cw N := by linarith
  have hlam := Real.sqrt_pos.2 h0
  have hlam2 := Real.sq_sqrt h0.le
  have hsig := div_mul_cancel₀ (tauOf (cN N) (cM N) (cL N) (cl N) (cr N) (cq N) N.h2 * cw N) hr.ne'
  have hmu := div_mul_cancel₀ (tauOf (cN N) (cM N) (cL N) (cl N) (cr N) (cq N) N.h2 * cw N / cr N +
    N.h0 * cr N * cN N / 10) hlam.ne'
  obtain ⟨c1, cX, cQ, cO, cY, z0, z1, z2, z3⟩ := cones_of_bounds H hlam hlam2 hsig hmu
  exact hasInwardMotion_of_NF29 N hah c1 cX cQ (hA _ _ _ hlam hlam2 hsig hmu) cO cY z0 z1 z2 z3

/-! ## The letters of `G10.Par` -/

section g10
open WallG10

theorem parOf_l : (parOf N).l = cl N := rfl
theorem parOf_r : (parOf N).r = cr N := rfl
theorem parOf_w : (parOf N).w = cw N := rfl

theorem parOf_q : (parOf N).q = cq N := by
  change (1 + -N.a2 - N.h2) * (N.h0 / (-N.a0 - N.h0)) - N.h0 / (-N.a0 - N.h0) = _
  unfold cq cl; ring

theorem parOf_lx (hah : N.h0 < -N.a0) : cl N * (parOf N).x = cν N + (parOf N).f := by
  have hY := (cYY_pos N).ne'
  have hl := (cl_pos N hah).ne'
  have e : (parOf N).x = ⟪(1 / cl N) • ((x 4 - x 1) + (parOf N).f • (x 5 - x 1)), x 5 - x 1⟫ /
    ⟪x 5 - x 1, x 5 - x 1⟫ := rfl
  rw [e, real_inner_smul_left, inner_add_left, real_inner_smul_left, cν]
  field_simp

theorem parOf_nu (hah : N.h0 < -N.a0) : (parOf N).nu = cν N := by
  have := parOf_lx N hah
  change cl N * (parOf N).x - (parOf N).f = _
  linarith

theorem parOf_y (hah : N.h0 < -N.a0) : (parOf N).nu + (parOf N).r * (parOf N).x + (parOf N).J = cy N := by
  have e : (parOf N).J = N.t - (N.s - 1) * (parOf N).f := rfl
  rw [parOf_nu N hah, e, parOf_r, cy, cr]
  linear_combination (N.s - 1) * parOf_lx N hah

theorem parOf_η (hah : N.h0 < -N.a0) (hck : N.h2 < -N.a2) :
    (parOf N).k * (parOf N).w - (parOf N).q * (parOf N).x - (parOf N).f = cη N := by
  have hg : 1 + -N.a2 - N.h2 ≠ 0 := by linarith
  have ef : (parOf N).f * (1 + -N.a2 - N.h2) = -N.b2 := div_mul_cancel₀ _ hg
  have ek : (parOf N).k = N.h2 := rfl
  rw [parOf_q N, parOf_w, ek, cq, cη]
  linear_combination (N.a2 + N.h2) * parOf_lx N hah - ef

theorem parOf_z (hah : N.h0 < -N.a0) :
    1 - (parOf N).δ - (parOf N).h * (parOf N).x + (parOf N).h * (parOf N).w = cz N := by
  have eδ : (parOf N).δ = 1 - N.b0 - (-N.a0 - N.h0) * (parOf N).f := rfl
  have eh : (parOf N).h = N.h0 := rfl
  rw [eδ, eh, parOf_w, cz]
  linear_combination (N.a0 + N.h0) * parOf_lx N hah - (parOf N).x * cl_mul N hah

theorem cB_eq (hah : N.h0 < -N.a0) : cB N =
    (1 / cl N) • ((x 4 - x 1) + (parOf N).f • (x 5 - x 1)) - (parOf N).x • (x 5 - x 1) := by
  have hl := (cl_pos N hah).ne'
  have e : (parOf N).x = (1 / cl N) * (cν N + (parOf N).f) := by
    rw [← parOf_lx N hah]; field_simp
  rw [e, cB]; module

private theorem inner_proj {U V Y : ℝ³} (hY : ⟪Y, Y⟫ ≠ 0) :
    ⟪U - (⟪U, Y⟫ / ⟪Y, Y⟫) • Y, V - (⟪V, Y⟫ / ⟪Y, Y⟫) • Y⟫ / ⟪Y, Y⟫ =
      ⟪U, V⟫ / ⟪Y, Y⟫ - (⟪U, Y⟫ / ⟪Y, Y⟫) * (⟪V, Y⟫ / ⟪Y, Y⟫) := by
  have c : ⟪Y, V⟫ = ⟪V, Y⟫ := real_inner_comm _ _
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, c]
  field_simp; ring

theorem parOf_Np (hah : N.h0 < -N.a0) : (parOf N).Np = cN N := by
  rw [cN, cB_eq N hah]
  refine Eq.trans ?_ (inner_proj (cYY_pos N).ne').symm
  rw [← sq]; rfl

theorem parOf_Mp (hah : N.h0 < -N.a0) : (parOf N).Mp = cM N := by
  rw [cM, cB_eq N hah]
  exact (inner_proj (cYY_pos N).ne').symm

theorem parOf_Lp : (parOf N).Lp = cL N := by
  rw [cL]
  refine Eq.trans ?_ (inner_proj (cYY_pos N).ne').symm
  rw [← sq]; rfl

end g10

/-! ## The letters of the regions with `a ≥ 22.4`

There `ε = 1 / (s - 1)`, `R = (a - h) ε / h`, and the Gram entries belong to `(s - 1) (X - ν Y)` instead of `B`. -/

section a28
open WallQuadRow

theorem eps_eq (hah : N.h0 < -N.a0) : eps_of N.s = R_of (-N.a0) N.h0 N.s * cl N := by
  have := N.hh0.ne'
  have : -N.a0 - N.h0 ≠ 0 := by linarith
  simp only [R_of, r_of, cl]; field_simp

theorem R_mul_cr (hah : N.h0 < -N.a0) (hs : 1 < N.s) : R_of (-N.a0) N.h0 N.s * cr N = 1 := by
  have h1 : N.s - 1 ≠ 0 := by linarith
  have h2 : eps_of N.s * (N.s - 1) = 1 := div_mul_cancel₀ _ h1
  rw [cr]; linear_combination h2 - (N.s - 1) * eps_eq N hah

theorem needle_u_eq (hah : N.h0 < -N.a0) :
    u_of (-N.a2) N.h2 N.s - eps_of N.s = R_of (-N.a0) N.h0 N.s * cq N := by
  simp only [u_of, g_of, cq]; linear_combination (-N.a2 - N.h2) * eps_eq N hah

private theorem smul_B (hah : N.h0 < -N.a0) (hs : 1 < N.s) :
    (N.s - 1) • ((x 4 - x 1) - cν N • (x 5 - x 1)) = cr N • cB N := by
  have hl := (cl_pos N hah).ne'
  rw [cB, smul_smul]; congr 1; rw [cr]; field_simp

/-- `N = R² N'` for the entry `N'` used with `a ≥ 22.4`. -/
theorem cN_eq (hah : N.h0 < -N.a0) (hs : 1 < N.s) : cN N = R_of (-N.a0) N.h0 N.s ^ 2 *
    (⟪(N.s - 1) • ((x 4 - x 1) - cν N • (x 5 - x 1)), (N.s - 1) • ((x 4 - x 1) - cν N • (x 5 - x 1))⟫ /
      ⟪x 5 - x 1, x 5 - x 1⟫) := by
  have h := R_mul_cr N hah hs
  rw [smul_B N hah hs, real_inner_smul_left, real_inner_smul_right, cN]
  linear_combination (-(⟪cB N, cB N⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) * (R_of (-N.a0) N.h0 N.s * cr N + 1)) * h

/-- `M = R D'`. -/
theorem cM_eq (hah : N.h0 < -N.a0) (hs : 1 < N.s) : cM N = R_of (-N.a0) N.h0 N.s *
    (⟪(N.s - 1) • ((x 4 - x 1) - cν N • (x 5 - x 1)), cH N⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) := by
  have h := R_mul_cr N hah hs
  rw [smul_B N hah hs, real_inner_smul_left, cM]
  linear_combination (-(⟪cB N, cH N⟫ / ⟪x 5 - x 1, x 5 - x 1⟫)) * h

/-- The vector whose Gram entries `k1_needle_close` uses. -/
theorem k1_vec (E : ℝ) : ((N.s - 1) • (x 4 - x 1) + E • (x 5 - x 1)) - ((N.s - 1) * cν N + E) • (x 5 - x 1) =
    (N.s - 1) • ((x 4 - x 1) - cν N • (x 5 - x 1)) := by module

/-- The vector whose Gram entries `a28_needle_close` uses. -/
theorem a28_vec (g e : ℝ) (hs : 1 < N.s) : g • (x 4 - x 1) + e • (x 5 - x 1) - (g * cν N + e) • (x 5 - x 1) =
    (g * (1 / (N.s - 1))) • ((N.s - 1) • ((x 4 - x 1) - cν N • (x 5 - x 1))) := by
  have h1 : N.s - 1 ≠ 0 := by linarith
  have : g * (1 / (N.s - 1)) * (N.s - 1) = g := by field_simp
  rw [smul_smul, this]; module

end a28

end Minimality.H29.NeedleMotion
