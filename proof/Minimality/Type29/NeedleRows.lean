module

public import Minimality.Type29.NeedleCover
public import Minimality.Type29.NeedleLetters
public import Minimality.Type29.CoreRows

@[expose] public section

set_option autoImplicit false

/-!
# Type 29: the rows of a solid in normal form give the bounds of a needle

`NeedleRows N` collects the inequalities between inner products of edges, and between the letters, that hold in the regions
`28 ≤ a` and `22.4 < a < 28`. In the coordinates `cl, cr, cq, …` of `NeedleLetters` they become the fields of
`NeedleBounds`; the numerical ranges of the regions are hypotheses.
-/

open scoped RealInnerProductSpace
open Finset Minimality.H29.Transport

namespace Minimality.H29.NeedleMotion

/-- The rows that are used. -/
structure NeedleRows {x : Fin 7 → ℝ³} (N : NF29 x) : Prop where
  hs : 1 < N.s
  hah : N.h0 < -N.a0
  hck : N.h2 < -N.a2
  hhk : N.h0 < N.h2
  hh1 : N.h0 ≤ 1
  he : 0 < -N.b2
  hK : N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2
  hδ : 0 < 1 - N.b0 - (-N.a0 - N.h0) / (1 + -N.a2 - N.h2) * -N.b2
  ht : (N.s - 1) * -N.b2 < N.t * (1 + -N.a2 - N.h2)
  ht1 : N.t < 1
  YT : ⟪x 5 - x 1, TT x (-N.a0) N.h0 (-N.a2) (-N.b2) N.h2⟫ ≤ 0
  UY : 0 ≤ ⟪x 3 - x 6, x 5 - x 1⟫
  OY : 0 ≤ ⟪x 0 - x 5, x 3 - x 4⟫
  OA : 0 ≤ ⟪x 0 - x 2, x 3 - x 4⟫
  AXn : ⟪x 4 - x 1, x 5 - x 1⟫ ≤ 0 → ⟪x 2 - x 1, x 4 - x 1⟫ ≤ 0
  AXp : 0 ≤ ⟪x 4 - x 1, x 5 - x 1⟫ → 0 ≤ ⟪x 2 - x 1,
    ⟪x 4 - x 1, x 5 - x 1⟫ • (x 5 - x 1) - ⟪x 5 - x 1, x 5 - x 1⟫ • (x 4 - x 1)⟫
  AC : 0 ≤ ⟪x 2 - x 1, x 5 - x 6⟫
  AZ : 0 ≤ ⟪x 2 - x 3, QQ x N.h0 N.h2⟫
  ZV : ⟪x 3 - x 1, (1 / N.h0) • ((x 0 - x 1) - (⟪x 0 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) • (x 5 - x 1))⟫ ≤ 0
  ZY : -N.a0 * ⟪x 3 - x 1, x 5 - x 1⟫ ≤ N.b0 * ⟪x 5 - x 1, x 5 - x 1⟫
  CP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0
  BC : ⟪x 4 - x 6, x 5 - x 6⟫ ≤ 0

variable {x : Fin 7 → ℝ³} (N : NF29 x)

/-- `CoreRowsNT` contains most of the rows. -/
theorem needleRows_of_core (hC : CoreRows.CoreRowsNT N) (hs : 1 < N.s)
    (hq : -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0) (hJ : -N.a0 * (N.h2 - 1) < N.h0 * -N.a2)
    (hm : (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2)
    (hah : N.h0 < -N.a0) (hck : N.h2 < -N.a2) (hhk : N.h0 < N.h2) (hh1 : N.h0 ≤ 1) (he : 0 < -N.b2)
    (hK : N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2)
    (hδ : 0 < 1 - N.b0 - (-N.a0 - N.h0) / (1 + -N.a2 - N.h2) * -N.b2)
    (ht : (N.s - 1) * -N.b2 < N.t * (1 + -N.a2 - N.h2)) (ht1 : N.t < 1)
    (CP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0) (BC : ⟪x 4 - x 6, x 5 - x 6⟫ ≤ 0) : NeedleRows N := by
  obtain ⟨YT, UY, OY, OA, AXn, AXp, AC, -, AZ, -, ZV, ZY, -, -⟩ := hC hs hq hJ hm
  exact ⟨hs, hah, hck, hhk, hh1, he, hK, hδ, ht, ht1, YT, UY, OY, OA, AXn, AXp, AC, AZ, ZV, ZY, CP, BC⟩

/-- The `Y`-component of `F = (X - ν Y) / l + x Y`, the direction with `X = l F - f Y`, `f = e / g`. -/
noncomputable def cx : ℝ := (cν N + -N.b2 / (1 + -N.a2 - N.h2)) / cl N

/-! ### Coordinates of the vertices -/

section coords

theorem inner_comb (a b c a' b' c' : ℝ) :
    ⟪a • cB N + b • cH N + c • (x 5 - x 1), a' • cB N + b' • cH N + c' • (x 5 - x 1)⟫ =
      (a * a' * cN N + (a * b' + b * a') * cM N + b * b' * cL N + c * c') * ⟪x 5 - x 1, x 5 - x 1⟫ := by
  have hG := (cYY_pos N).ne'
  have h1 := cB_Y N
  have h2 := cH_Y N
  have h1' : ⟪x 5 - x 1, cB N⟫ = 0 := by rw [real_inner_comm]; exact h1
  have h2' : ⟪x 5 - x 1, cH N⟫ = 0 := by rw [real_inner_comm]; exact h2
  have h3 : ⟪cH N, cB N⟫ = ⟪cB N, cH N⟫ := real_inner_comm _ _
  have eN : ⟪cB N, cB N⟫ = cN N * ⟪x 5 - x 1, x 5 - x 1⟫ := (div_mul_cancel₀ _ hG).symm
  have eM : ⟪cB N, cH N⟫ = cM N * ⟪x 5 - x 1, x 5 - x 1⟫ := (div_mul_cancel₀ _ hG).symm
  have eL : ⟪cH N, cH N⟫ = cL N * ⟪x 5 - x 1, x 5 - x 1⟫ := (div_mul_cancel₀ _ hG).symm
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h1, h2, h1', h2', h3, eN,
    eM, eL]
  ring

theorem inner_Y (a b c : ℝ) : ⟪a • cB N + b • cH N + c • (x 5 - x 1), x 5 - x 1⟫ = c * ⟪x 5 - x 1, x 5 - x 1⟫ := by
  simp only [inner_add_left, real_inner_smul_left, cB_Y, cH_Y]; ring

theorem vX (hah : N.h0 < -N.a0) : x 4 - x 1 = cl N • cB N + (0 : ℝ) • cH N + cν N • (x 5 - x 1) := by
  have := cB_smul N hah
  rw [zero_smul, add_zero]; exact this

theorem vP : x 3 - x 4 = (0 : ℝ) • cB N + (1 : ℝ) • cH N + cw N • (x 5 - x 1) := by rw [cH]; module

theorem vZ (hah : N.h0 < -N.a0) : x 3 - x 1 = cl N • cB N + (1 : ℝ) • cH N + (cν N + cw N) • (x 5 - x 1) := by
  rw [show x 3 - x 1 = (x 4 - x 1) + (x 3 - x 4) by abel, vX N hah, vP N]; module

theorem vA (hah : N.h0 < -N.a0) : x 2 - x 1 = (-cq N) • cB N + N.h2 • cH N + cη N • (x 5 - x 1) := by
  have v2 : x 2 - x 1 = N.a2 • (x 4 - x 1) + N.b2 • (x 5 - x 1) + N.h2 • (x 3 - x 1) := by
    rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [Minimality.nfP]; module
  rw [v2, vX N hah, vZ N hah]; simp only [cq, cη]; module

theorem vO (hah : N.h0 < -N.a0) : x 0 - x 1 = (-N.h0) • cB N + N.h0 • cH N + cz N • (x 5 - x 1) := by
  have v0 : x 0 - x 1 = N.a0 • (x 4 - x 1) + N.b0 • (x 5 - x 1) + N.h0 • (x 3 - x 1) := by
    rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [Minimality.nfP]; module
  have : -N.h0 = cl N * (N.a0 + N.h0) := (cl_mul N hah).symm
  rw [v0, vX N hah, vZ N hah, this]; simp only [cz]; module

theorem vQ (hah : N.h0 < -N.a0) : x 6 - x 1 = (cl N + cr N) • cB N + (0 : ℝ) • cH N + cy N • (x 5 - x 1) := by
  have v6 : x 6 - x 1 = N.s • (x 4 - x 1) + N.t • (x 5 - x 1) := by
    rw [N.x6, N.x1, N.x4, N.x5]; simp only [Minimality.nfP]; module
  rw [v6, vX N hah]; simp only [cr, cy]; module

end coords

section scalars
variable {N}

theorem cg_pos (R : NeedleRows N) : 0 < 1 + -N.a2 - N.h2 := by linarith [R.hck]

theorem cl_mul' (R : NeedleRows N) : cl N * (-N.a0 - N.h0) = N.h0 := by linarith [cl_mul N R.hah]

theorem cl_mul_a (R : NeedleRows N) : cl N * -N.a0 = N.h0 * (1 + cl N) := by linarith [cl_mul N R.hah]

theorem cl_add_cq (N : NF29 x) : cl N + cq N = (1 + -N.a2 - N.h2) * cl N := by unfold cq; ring

theorem cl_cx (R : NeedleRows N) : cl N * cx N = cν N + -N.b2 / (1 + -N.a2 - N.h2) := by
  unfold cx; rw [mul_div_cancel₀ _ (cl_pos N R.hah).ne']

theorem cr_pos (R : NeedleRows N) : 0 < cr N := mul_pos (sub_pos.2 R.hs) (cl_pos N R.hah)

theorem cq_pos (R : NeedleRows N) : 0 < cq N := mul_pos (by linarith [R.hck]) (cl_pos N R.hah)

theorem lq_lt (R : NeedleRows N) : cl N + cq N < N.h2 := by
  have hh := N.hh0
  have h1 := mul_lt_mul_of_pos_left R.hK (cl_pos N R.hah)
  have h2 := cl_mul_a R
  have h3 : N.h0 * (cl N + cq N) < N.h0 * N.h2 := by
    unfold cq; linear_combination h1 + N.h2 * h2
  exact lt_of_mul_lt_mul_left h3 hh.le

theorem η_eq' (R : NeedleRows N) : cη N = N.h2 * cw N - (cl N + cq N) * cx N + cν N := by
  have hg := (cg_pos R).ne'
  have h1 : (1 + -N.a2 - N.h2) * (-N.b2 / (1 + -N.a2 - N.h2)) = -N.b2 := mul_div_cancel₀ _ hg
  rw [cl_add_cq N, cη]
  linear_combination (1 + -N.a2 - N.h2) * cl_cx R + h1

theorem one_sub_z (R : NeedleRows N) : 1 - cz N =
    (1 - N.b0 - (-N.a0 - N.h0) / (1 + -N.a2 - N.h2) * -N.b2) + N.h0 * (cx N - cw N) := by
  have h2 : (-N.a0 - N.h0) * cl N * cx N = (-N.a0 - N.h0) * (cν N + -N.b2 / (1 + -N.a2 - N.h2)) := by
    rw [mul_assoc, cl_cx R]
  rw [cz]
  linear_combination cx N * cl_mul' R - h2

theorem y_eq (R : NeedleRows N) : cy N = cν N + cr N * cx N + (N.t - (N.s - 1) * (-N.b2 / (1 + -N.a2 - N.h2))) := by
  rw [cy, cr]; linear_combination -(N.s - 1) * cl_cx R

theorem J_pos (R : NeedleRows N) : (N.s - 1) * (-N.b2 / (1 + -N.a2 - N.h2)) < N.t := by
  rw [← mul_div_assoc, div_lt_iff₀ (cg_pos R)]; exact R.ht

/-! ### The rows in coordinates -/

private theorem sgn_nonneg {t : ℝ} (N : NF29 x) (h : 0 ≤ t * ⟪x 5 - x 1, x 5 - x 1⟫) : 0 ≤ t :=
  nonneg_of_mul_nonneg_left h (cYY_pos N)

private theorem sgn_nonpos {t : ℝ} (N : NF29 x) (h : t * ⟪x 5 - x 1, x 5 - x 1⟫ ≤ 0) : t ≤ 0 :=
  nonpos_of_mul_nonpos_left h (cYY_pos N)

theorem row_YT (R : NeedleRows N) : cw N ≤ cx N := by
  have h := R.YT
  have e : TT x (-N.a0) N.h0 (-N.a2) (-N.b2) N.h2 = (N.h0 * (1 + -N.a2 - N.h2) * cl N - -N.a0 * (1 + -N.a2 - N.h2) * cl N) • cB N +
      (N.h0 * (1 + -N.a2 - N.h2)) • cH N + (N.h0 * (1 + -N.a2 - N.h2) * (cν N + cw N) - -N.a0 * (1 + -N.a2 - N.h2) * cν N -
        -N.b2 * (-N.a0 - N.h0)) • (x 5 - x 1) := by
    unfold TT; rw [vZ N R.hah, vX N R.hah]; module
  rw [e, real_inner_comm, inner_Y] at h
  have h1 := sgn_nonpos N h
  have hg := cg_pos R
  have hh := N.hh0
  have hl := cl_pos N R.hah
  have h2 : (1 + -N.a2 - N.h2) * (-N.b2 / (1 + -N.a2 - N.h2)) = -N.b2 := mul_div_cancel₀ _ hg.ne'
  have h3 := cl_cx R
  have h4 := cl_mul' R
  have h5 : N.h0 * (1 + -N.a2 - N.h2) * cw N ≤ N.h0 * (1 + -N.a2 - N.h2) * cx N := by
    have h6 : N.h0 * (1 + -N.a2 - N.h2) * cx N = (-N.a0 - N.h0) * ((1 + -N.a2 - N.h2) * cν N + -N.b2) := by
      linear_combination -(1 + -N.a2 - N.h2) * cx N * h4 + (-N.a0 - N.h0) * (1 + -N.a2 - N.h2) * h3 + (-N.a0 - N.h0) * h2
    rw [h6]; linarith
  exact le_of_mul_le_mul_left h5 (mul_pos hh hg)

theorem row_UY (R : NeedleRows N) : cy N ≤ cν N + cw N := by
  have h := R.UY
  have e : x 3 - x 6 = (-cr N) • cB N + (1 : ℝ) • cH N + (cν N + cw N - cy N) • (x 5 - x 1) := by
    rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, vZ N R.hah, vQ N R.hah]; module
  rw [e, inner_Y] at h
  linarith [sgn_nonneg N h]

theorem row_OY (R : NeedleRows N) : cw N * (1 - cz N) ≤ N.h0 * (cL N - cM N) := by
  have h := R.OY
  have e : x 0 - x 5 = (-N.h0) • cB N + N.h0 • cH N + (cz N - 1) • (x 5 - x 1) := by
    rw [show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel, vO N R.hah]; module
  rw [e, vP N, inner_comb] at h
  linarith [sgn_nonneg N h]

theorem row_OA (R : NeedleRows N) :
    (N.h2 - cq N) * cM N + (N.h2 - N.h0) * (cL N - cM N) ≤ (cz N - cη N) * cw N := by
  have h := R.OA
  have e : x 0 - x 2 = (cq N - N.h0) • cB N + (N.h0 - N.h2) • cH N + (cz N - cη N) • (x 5 - x 1) := by
    rw [show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by abel, vO N R.hah, vA N R.hah]; module
  rw [e, vP N, inner_comb] at h
  linarith [sgn_nonneg N h]

theorem row_AXn (R : NeedleRows N) (hν : cν N ≤ 0) : cl N * (N.h2 * cM N - cq N * cN N) ≤ -cν N * cη N := by
  have h := R.AXn (by
    have := mul_nonpos_of_nonpos_of_nonneg hν (cYY_pos N).le
    rwa [cν, div_mul_cancel₀ _ (cYY_pos N).ne'] at this)
  rw [vA N R.hah, vX N R.hah, inner_comb] at h
  linarith [sgn_nonpos N h]

theorem row_AXp (R : NeedleRows N) (hν : 0 ≤ cν N) : N.h2 * cM N ≤ cq N * cN N := by
  have hG := cYY_pos N
  have e0 : ⟪x 4 - x 1, x 5 - x 1⟫ = cν N * ⟪x 5 - x 1, x 5 - x 1⟫ := by rw [cν, div_mul_cancel₀ _ hG.ne']
  have h := R.AXp (by rw [e0]; exact mul_nonneg hν hG.le)
  have e : ⟪x 4 - x 1, x 5 - x 1⟫ • (x 5 - x 1) - ⟪x 5 - x 1, x 5 - x 1⟫ • (x 4 - x 1) =
      (-(⟪x 5 - x 1, x 5 - x 1⟫ * cl N)) • cB N + (0 : ℝ) • cH N + (0 : ℝ) • (x 5 - x 1) := by
    rw [e0]; conv_lhs => rw [vX N R.hah]
    module
  rw [e, vA N R.hah, inner_comb] at h
  have h1 := sgn_nonneg N h
  have h2 : 0 ≤ ⟪x 5 - x 1, x 5 - x 1⟫ * cl N * (cq N * cN N - N.h2 * cM N) := by linarith
  linarith [nonneg_of_mul_nonneg_right h2 (mul_pos hG (cl_pos N R.hah))]

theorem row_AC (R : NeedleRows N) :
    (cl N + cr N) * (N.h2 * cM N - cq N * cN N) ≤ (1 - cy N) * cη N := by
  have h := R.AC
  have e : x 5 - x 6 = (-(cl N + cr N)) • cB N + (0 : ℝ) • cH N + (1 - cy N) • (x 5 - x 1) := by
    rw [show x 5 - x 6 = (x 5 - x 1) - (x 6 - x 1) by abel, vQ N R.hah]; module
  rw [e, vA N R.hah, inner_comb] at h
  linarith [sgn_nonneg N h]

theorem row_CP (R : NeedleRows N) : (1 - cy N) * cw N ≤ (cl N + cr N) * cM N := by
  have h := R.CP
  have e : x 5 - x 6 = (-(cl N + cr N)) • cB N + (0 : ℝ) • cH N + (1 - cy N) • (x 5 - x 1) := by
    rw [show x 5 - x 6 = (x 5 - x 1) - (x 6 - x 1) by abel, vQ N R.hah]; module
  rw [e, vP N, inner_comb] at h
  linarith [sgn_nonpos N h]

theorem row_BC (R : NeedleRows N) :
    cr N * (cl N + cr N) * cN N ≤ (cy N - cν N) * (1 - cy N) := by
  have h := R.BC
  have e : x 5 - x 6 = (-(cl N + cr N)) • cB N + (0 : ℝ) • cH N + (1 - cy N) • (x 5 - x 1) := by
    rw [show x 5 - x 6 = (x 5 - x 1) - (x 6 - x 1) by abel, vQ N R.hah]; module
  have e' : x 4 - x 6 = (-cr N) • cB N + (0 : ℝ) • cH N + (cν N - cy N) • (x 5 - x 1) := by
    rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, vQ N R.hah, vX N R.hah]; module
  rw [e, e', inner_comb] at h
  linarith [sgn_nonpos N h]

theorem row_AZ (R : NeedleRows N) : ((cl N + cq N) * cx N + (1 - N.h2) * cw N) * (N.h2 * cz N - N.h0 * cη N) ≤
    N.h0 * (N.h2 - cq N) * ((cl N + cq N) * cN N + (1 - N.h2) * cM N) := by
  have h := R.AZ
  have e : x 2 - x 3 = (-(cl N + cq N)) • cB N + (N.h2 - 1) • cH N + (cη N - cν N - cw N) • (x 5 - x 1) := by
    rw [show x 2 - x 3 = (x 2 - x 1) - (x 3 - x 1) by abel, vA N R.hah, vZ N R.hah]; module
  have e' : QQ x N.h0 N.h2 = (-(N.h0 * (N.h2 - cq N))) • cB N + (0 : ℝ) • cH N +
      (N.h2 * cz N - N.h0 * cη N) • (x 5 - x 1) := by
    unfold QQ; rw [vO N R.hah, vA N R.hah]; module
  rw [e, e', inner_comb] at h
  have h1 := sgn_nonneg N h
  have h2 := η_eq' R
  have h3 : cη N - cν N - cw N = -((cl N + cq N) * cx N + (1 - N.h2) * cw N) := by rw [h2]; ring
  rw [h3] at h1
  linarith

theorem row_ZV (R : NeedleRows N) : cL N ≤ cM N + cl N * (cN N - cM N) := by
  have h := R.ZV
  have hG := cYY_pos N
  have e0 : ⟪x 0 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ = cz N := by
    rw [vO N R.hah, inner_Y, mul_div_cancel_right₀ _ hG.ne']
  have hh := N.hh0.ne'
  have e : (1 / N.h0) • ((x 0 - x 1) - (⟪x 0 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) • (x 5 - x 1)) =
      (-1 : ℝ) • cB N + (1 : ℝ) • cH N + (0 : ℝ) • (x 5 - x 1) := by
    rw [e0, vO N R.hah]
    have : (1 / N.h0) • ((-N.h0) • cB N + N.h0 • cH N + cz N • (x 5 - x 1) - cz N • (x 5 - x 1)) =
        (1 / N.h0 * N.h0) • (-cB N + cH N) := by module
    rw [this, one_div_mul_cancel hh]; module
  rw [e, vZ N R.hah, inner_comb] at h
  linarith [sgn_nonpos N h]

theorem row_ZY (R : NeedleRows N) : N.h0 * (1 + cl N) * cw N ≤ cl N * (cz N - N.h0 * (cw N + cν N)) := by
  have h := R.ZY
  have hG := cYY_pos N
  have e0 : ⟪x 3 - x 1, x 5 - x 1⟫ = (cν N + cw N) * ⟪x 5 - x 1, x 5 - x 1⟫ := by
    rw [vZ N R.hah, inner_Y]
  rw [e0] at h
  have h1 : -N.a0 * (cν N + cw N) ≤ N.b0 := le_of_mul_le_mul_right (by linarith) hG
  have h2 := mul_le_mul_of_nonneg_left h1 (cl_pos N R.hah).le
  have h3 := cl_mul_a R
  have h4 : cl N * N.b0 = cl N * cz N + N.h0 * cν N - cl N * (N.h0 * cw N) := by
    rw [cz]; linear_combination cν N * cl_mul' R
  have h5 : cl N * (-N.a0 * (cν N + cw N)) = N.h0 * (1 + cl N) * (cν N + cw N) := by
    linear_combination (cν N + cw N) * h3
  linarith

/-! ### Consequences -/

theorem cz_lt (R : NeedleRows N) : cz N < 1 := by
  have := mul_nonneg N.hh0.le (sub_nonneg.2 (row_YT R)); linarith [one_sub_z R, R.hδ]

theorem y_gt (R : NeedleRows N) : cν N + cr N * cx N < cy N := by linarith [y_eq R, J_pos R]

theorem cw_pos (R : NeedleRows N) (hr : cr N < 1) : 0 < cw N := by
  have h1 := y_gt R
  have h2 := row_UY R
  have h3 := row_YT R
  have h4 : 0 < (1 - cr N) * cx N := by linarith
  have h5 := mul_pos (cr_pos R) (pos_of_mul_pos_right h4 (sub_pos.2 hr).le)
  linarith

theorem cM_pos (R : NeedleRows N) (hr : cr N < 1) (hν : cν N ≤ 0) (hw : cw N < 1) : 0 < cM N := by
  have h1 := row_UY R
  exact pos_of_mul_pos_right ((mul_pos (by linarith) (cw_pos R hr)).trans_le (row_CP R))
    (add_pos (cl_pos N R.hah) (cr_pos R)).le

theorem cM_le_cL (R : NeedleRows N) (hr : cr N < 1) : cM N ≤ cL N := by
  have h1 := mul_pos (cw_pos R hr) (sub_pos.2 (cz_lt R))
  have h2 := pos_of_mul_pos_right (h1.trans_le (row_OY R)) N.hh0.le
  linarith

theorem cM_le_cN (R : NeedleRows N) (hr : cr N < 1) : cM N ≤ cN N := by
  have h1 := nonneg_of_mul_nonneg_right (show 0 ≤ cl N * (cN N - cM N) by linarith [row_ZV R, cM_le_cL R hr])
    (cl_pos N R.hah)
  linarith

theorem crN_le (R : NeedleRows N) (hν : cν N ≤ 0) (hw : cw N < 1) :
    cr N * (cl N + cr N) * cN N ≤ (1 - cy N) * cw N := by
  have h1 : 0 ≤ 1 - cy N := by linarith [row_UY R]
  have := mul_le_mul_of_nonneg_right (show cy N - cν N ≤ cw N by linarith [row_UY R]) h1
  linarith [row_BC R]

theorem crN_le_M (R : NeedleRows N) (hν : cν N ≤ 0) (hw : cw N < 1) : cr N * cN N ≤ cM N := by
  refine le_of_mul_le_mul_left ?_ (add_pos (cl_pos N R.hah) (cr_pos R))
  linarith [crN_le R hν hw, row_CP R]

/-- **The rows and numerical ranges give `NeedleBounds`.** -/
theorem needleBounds_of_rows (R : NeedleRows N) (hν : cν N ≤ 0) (hk0 : 884 / 1000 ≤ N.h2) (hk1 : N.h2 ≤ 1038 / 1000)
    (hh : 436 / 1000 ≤ N.h0) (hr0 : 3 / 10 ≤ cr N) (hr1 : cr N < 1) (hl : cl N ≤ 47 / 1000)
    (hw : cw N ≤ 447 / 10000) (hq : cq N * cN N ≤ N.h2 * cM N + 79 / 1000 * cr N * cN N) :
    NeedleBounds (cN N) (cM N) (cL N) (cl N) (cr N) (cq N) N.h0 N.h2 (cw N) (cx N) (cν N) (cη N) (cz N) (cy N) := by
  have hl0 := cl_pos N R.hah
  have hw0 := cw_pos R hr1
  have hw1 : cw N < 1 := by linarith
  have hy1 : 0 < 1 - cy N := by linarith [row_UY R]
  have ha : 0 < cl N + cr N := by linarith
  have hη : -(79 / 1000 * cw N) ≤ cη N := by
    have h3 := mul_le_mul_of_nonneg_left hq ha.le
    refine le_of_mul_le_mul_left ?_ hy1
    linarith [crN_le R hν hw1, row_AC R]
  have hwl : cw N * (N.h0 * (1 + cl N)) ≤ 106 / 100 * cl N := by
    have h1 := row_ZY R
    have h2 := mul_le_mul_of_nonneg_left (row_YT R) (show 0 ≤ cl N + cq N by linarith [cq_pos R])
    have h3 := mul_le_mul_of_nonneg_right (show N.h2 - (cl N + cq N) ≤ 1038 / 1000 by linarith [cq_pos R]) hw0.le
    have h4 : -(cw N + cν N) ≤ 6 / 100 := by linarith [η_eq' R]
    have h5 : N.h0 * -(cw N + cν N) ≤ 6 / 100 := by
      have := mul_le_mul_of_nonneg_left h4 N.hh0.le; linarith [R.hh1]
    have h6 := mul_le_mul_of_nonneg_left (show cz N - N.h0 * (cw N + cν N) ≤ 106 / 100 by linarith [cz_lt R]) hl0.le
    linarith
  exact
    { l_pos := hl0, l_le := by linarith, r_ge := by linarith, r_le := hr1.le, h_ge := hh, h_le := R.hhk.le,
      h_le_one := R.hh1, k_ge := hk0, k_le := hk1, q_nonneg := (cq_pos R).le, lq_le := (lq_lt R).le, w_pos := hw0
      w_le := by linarith, w_le_k := by linarith, w_le_l := hwl, w_le_x := row_YT R, M_pos := cM_pos R hr1 hν hw1
      M_le := cM_le_cN R hr1, M_le_L := cM_le_cL R hr1, L_le := row_ZV R, ν_nonpos := hν, η_eq := η_eq' R
      ν_lt_y := y_gt R, y_le := row_UY R, z_le := (cz_lt R).le, z_ge := row_OY R, N_le := row_BC R, M_ge := row_CP R
      AX := row_AXn R hν, AQ := row_AC R, q_le := hq, OA := row_OA R
      range := Or.inl ⟨by linarith, hl, hr0⟩ }

end scalars

end Minimality.H29.NeedleMotion
